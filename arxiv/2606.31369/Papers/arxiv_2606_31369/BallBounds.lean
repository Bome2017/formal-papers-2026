module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, "Constant-factor approximation
   of maximum distance-2 independent set in graphs of bounded merge-width", arXiv:2606.31369,
   https://arxiv.org/abs/2606.31369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth
public import Papers.arxiv_2606_31369.Defs
public import Papers.arxiv_2606_31369.MergeWidth
public import Papers.arxiv_2606_31369.SetCoverGap
public import Papers.arxiv_2606_31369.VCDuality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Low-Weight Radius-2 Balls, Greedy Rounding, and Integrality Gaps

Formalizes Section 3 of Maël Dumas, *"Constant-factor approximation of maximum distance-2
independent set in graphs of bounded merge-width"* (`arXiv:2606.31369`), proved completely on
standard Lean axioms:

- **Lemma 3.1** (`exists_ball_two_weight_le_of_mergeWidth_two`,
  `exists_pos_ball_two_weight_le_of_mergeWidth_two`, `lem:mw_ball`, `main.tex:419-456`):
  low-weight radius-$2$ ball bound `w*(\Ball_G^2(x)) ≤ 6 · k · d^2 = O(k d^2)` from radius-$2$
  merge-width `k` and duality order `d`.
- **Lemma 3.2** (`exists_ball_two_weight_le_of_mergeWidth_three`, `lem:mw3_ball`,
  `main.tex:460-469`): low-weight radius-$2$ ball bound `w*(\Ball_G^2(x)) ≤ 8 · k = O(k)` from
  radius-$3$ merge-width `k`.
- **Twin-width ball bound** (`exists_ball_two_weight_le_of_twinWidth`, `main.tex:508-520`):
  `w*(\Ball_G^2(x)) ≤ k^2 + 2 k + 2 = O(k^2 + 1)` from `G.twinWidth ≤ k` (reusing
  `PaperLib.Combinatorics.StructuralDecomposition.TwinWidth`).
- **Greedy rounding** (`greedyDist2IndepSet`, `greedyDist2IndepSet_isDist2IndepSet`,
  `sum_le_mul_card_greedyDist2IndepSet`, `main.tex:482-490`): produces a valid distance-$2$
  independent set whose cardinality achieves the corresponding approximation ratio against any
  fractional $2$-independence weight function.
- **Theorem 3.3** (`miis_integrality_gap_mergeWidth`, `thm:miis_approx`, `main.tex:475-477`),
  **Corollary 3.4** (`dominationNum_le_dist2IndepNum_of_mergeWidth_two`, `main.tex:497-499`), and
  **Corollary 3.5** (`miis_integrality_gap_twinWidth`, `main.tex:508-509`).
- Non-degenerate joint-hypothesis witnesses and Formalization Note witnesses.
-/

public section

namespace Papers.arxiv_2606_31369

open SimpleGraph

/-! ### 1. Common Helpers for Fractional 2-Independence Weight Functions -/

section WeightHelpers

variable {V : Type*}

/-- Nonnegative sum monotonicity on finsets. -/
private theorem sum_le_sum_of_subset_nonneg {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (hf : ∀ i, 0 ≤ f i) : ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i :=
  Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ ↦ hf i

/-- Subadditivity of nonnegative sums over a finset `biUnion`. -/
private theorem sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
      linarith
    linarith

/-- Subadditivity of nonnegative sums over a union of two finsets. -/
private theorem sum_union_le_add {ι : Type*} [DecidableEq ι] (s t : Finset ι) {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) : ∑ i ∈ s ∪ t, f i ≤ (∑ i ∈ s, f i) + ∑ i ∈ t, f i := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ i ∈ s ∩ t, f i := Finset.sum_nonneg fun i _ ↦ hf i
  linarith

/-- Key homogeneous-completeness weight lemma used in Lemmas 3.1 and 3.2 (`main.tex:440-443`):
if `P` is homogeneous modulo `R` in `G` and `Y ⊆ V`, then the weight of
`Z = {z | (∃ y ∈ Y, G.Adj y z) ∧
  ∀ y ∈ Y, ¬ R.Adj y z}` is at most `|{A ∈ P | (A ∩ Y).Nonempty}|`. -/
private theorem sum_blue_neighbors_le_card_parts [Fintype V] [DecidableEq V]
    {G R : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel R.Adj]
    {P : Finset (Finset V)} {w : V → ℝ}
    (hP : IsFinsetPartition P) (hhom : IsHomogeneousMod G P R) (hw : IsFracDist2Indep G w)
    (Y : Finset V) :
    ∑ z ∈ Finset.univ.filter (fun z ↦ (∃ y ∈ Y, G.Adj y z) ∧ ∀ y ∈ Y, ¬ R.Adj y z), w z ≤
      ((P.filter fun A ↦ (A ∩ Y).Nonempty).card : ℝ) := by
  classical
  let hit := P.filter fun A ↦ (A ∩ Y).Nonempty
  have hrep_ex : ∀ A ∈ hit, ∃ v : V, v ∈ A ∧ v ∈ Y := fun A hA ↦ by
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hA).2
    exact ⟨v, Finset.mem_inter.mp hv⟩
  choose rep hrepA hrepY using hrep_ex
  let Z := Finset.univ.filter fun z ↦ (∃ y ∈ Y, G.Adj y z) ∧ ∀ y ∈ Y, ¬ R.Adj y z
  have hcov : Z ⊆ hit.attach.biUnion fun A ↦ closedNeighborFinset G (rep A.1 A.2) := by
    intro z hz
    obtain ⟨⟨y, hyY, hyz⟩, hnotR⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨A, hAP, hyA⟩ := Finset.mem_biUnion.mp (hP.2.2.symm ▸ Finset.mem_univ y)
    have hAhit : A ∈ hit :=
      Finset.mem_filter.mpr ⟨hAP, ⟨y, Finset.mem_inter.mpr ⟨hyA, hyY⟩⟩⟩
    refine Finset.mem_biUnion.mpr ⟨⟨A, hAhit⟩, Finset.mem_attach _ _, ?_⟩
    rw [mem_closedNeighborFinset]
    by_cases hEq : z = rep A hAhit
    · exact Or.inl hEq
    · right
      obtain ⟨Az, hAzP, hzAz⟩ := Finset.mem_biUnion.mp (hP.2.2.symm ▸ Finset.mem_univ z)
      have hne1 : y ≠ z := hyz.ne
      have hne2 : rep A hAhit ≠ z := Ne.symm hEq
      have hnotR1 : ¬ R.Adj y z := hnotR y hyY
      have hnotR2 : ¬ R.Adj (rep A hAhit) z := hnotR (rep A hAhit) (hrepY A hAhit)
      exact (hhom A hAP Az hAzP y hyA z hzAz (rep A hAhit) (hrepA A hAhit) z hzAz
        hne1 hne2 hnotR1 hnotR2).mp hyz
  calc ∑ z ∈ Z, w z
      ≤ ∑ z ∈ hit.attach.biUnion (fun A ↦ closedNeighborFinset G (rep A.1 A.2)), w z :=
        sum_le_sum_of_subset_nonneg hcov hw.1
    _ ≤ ∑ A ∈ hit.attach, ∑ z ∈ closedNeighborFinset G (rep A.1 A.2), w z :=
        sum_biUnion_le_sum_sum _ _ hw.1
    _ ≤ ∑ _A ∈ hit.attach, (1 : ℝ) := Finset.sum_le_sum fun A _ ↦ hw.2.2 (rep A.1 A.2)
    _ = (hit.card : ℝ) := by simp

/-- Given a maximal-chain merge sequence `seq` and a threshold `τ ≥ 1` with `τ < ∑ v, w v`,
there is an index `i < seq.length` and a part `X ∈ seq[i].1` such that `τ < w(X) ≤ 2 τ` and every
other part `A ∈ seq[i].1 \ {X}` satisfies `w(A) ≤ τ`. -/
private theorem exists_first_heavy_part [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {seq : List (Finset (Finset V) × SimpleGraph V)}
    (hmax : IsMaximalMergeSeq G seq) {w : V → ℝ} (hw : IsFracDist2Indep G w)
    {τ : ℝ} (hτ1 : 1 ≤ τ) (hsum : τ < ∑ v : V, w v) :
    ∃ (i : ℕ) (hi : i < seq.length) (X : Finset V),
      X ∈ seq[i].1 ∧ τ < ∑ v ∈ X, w v ∧ ∑ v ∈ X, w v ≤ 2 * τ ∧
      ∀ A ∈ seq[i].1, A ≠ X → ∑ v ∈ A, w v ≤ τ := by
  classical
  obtain ⟨⟨hne, hhd, hlast, _, _⟩, hsteps⟩ := hmax
  have hneV : Nonempty V := by
    by_contra hemp
    have : IsEmpty V := not_nonempty_iff.mp hemp
    have : ∑ v : V, w v = 0 := by simp
    linarith
  have hex : ∃ t : ℕ, ∃ (_ : t < seq.length), ∃ X ∈ seq[t].1, τ < ∑ v ∈ X, w v := by
    have hlt : seq.length - 1 < seq.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
    refine ⟨seq.length - 1, hlt, Finset.univ, ?_, hsum⟩
    have hleq : (seq[seq.length - 1]'hlt).1 = coarsePartition := by
      rw [← List.getLast_eq_getElem hne]; exact hlast
    simp [hleq, coarsePartition_eq_singleton]
  let i := Nat.find hex
  obtain ⟨hi_lt, X, hXP, hXgt⟩ := Nat.find_spec hex
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    have h0eq : seq[i].1 = singletonPartition := by
      rw [← hhd, List.head_eq_getElem_zero hne]; congr 2
    rw [h0eq] at hXP
    obtain ⟨v, rfl⟩ := mem_singletonPartition.mp hXP
    simp only [Finset.sum_singleton] at hXgt
    linarith [hw.2.1 v]
  have hprev_light : ∀ A ∈ (seq[i - 1]'(by omega)).1, ∑ v ∈ A, w v ≤ τ := by
    intro A hAP
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex (m := i - 1) (by omega) ⟨by omega, A, hAP, hgt⟩
  have hi_step := hsteps (i - 1) (by omega)
  have hstep_eq : seq[i - 1 + 1]'(by omega) = seq[i]'hi_lt := by congr 1; omega
  rw [hstep_eq] at hi_step
  obtain ⟨U, hUP, W, hWP, hUW, hQ⟩ := hi_step
  have hXeq : X = U ∪ W := by
    rcases (hQ X).mp hXP with rfl | ⟨hXprev, _, _⟩
    · rfl
    · exact absurd (hprev_light X hXprev) (not_le.mpr hXgt)
  refine ⟨i, hi_lt, X, hXP, hXgt, ?_, ?_⟩
  · rw [hXeq]
    calc ∑ v ∈ U ∪ W, w v
        ≤ (∑ v ∈ U, w v) + ∑ v ∈ W, w v := sum_union_le_add U W hw.1
      _ ≤ τ + τ := add_le_add (hprev_light U hUP) (hprev_light W hWP)
      _ = 2 * τ := by ring
  · intro A hAP hAX
    rcases (hQ A).mp hAP with rfl | ⟨hAprev, _, _⟩
    · exact absurd hXeq.symm hAX
    · exact hprev_light A hAprev

/-- Weight of a subset `S` disjoint from `X` covered by parts of `P` meeting `B`:
at most `(P.filter (meets B)).card * τ` when every part `A ∈ P \ {X}` has weight `≤ τ`. -/
private theorem sum_sdiff_le_of_cover_ball [Fintype V] [DecidableEq V]
    {P : Finset (Finset V)} {X S B : Finset V} {w : V → ℝ} {τ : ℝ}
    (hP : IsFinsetPartition P) (hw : ∀ v, 0 ≤ w v) (hτ0 : 0 ≤ τ)
    (hlight : ∀ A ∈ P, A ≠ X → ∑ v ∈ A, w v ≤ τ) (hSB : S ⊆ B) :
    ∑ v ∈ S \ X, w v ≤ ((P.filter fun A ↦ (A ∩ B).Nonempty).card : ℝ) * τ := by
  classical
  let hit := (P.filter fun A ↦ (A ∩ B).Nonempty).erase X
  have hcov : S \ X ⊆ hit.biUnion id := by
    intro v hv
    obtain ⟨hvS, hvnotX⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨A, hAP, hvA⟩ := Finset.mem_biUnion.mp (hP.2.2.symm ▸ Finset.mem_univ v)
    have hAX : A ≠ X := fun h ↦ hvnotX (h ▸ hvA)
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_erase.mpr
      ⟨hAX, Finset.mem_filter.mpr ⟨hAP, ⟨v, Finset.mem_inter.mpr ⟨hvA, hSB hvS⟩⟩⟩⟩, hvA⟩
  calc ∑ v ∈ S \ X, w v
      ≤ ∑ v ∈ hit.biUnion id, w v := sum_le_sum_of_subset_nonneg hcov hw
    _ ≤ ∑ A ∈ hit, ∑ v ∈ A, w v := sum_biUnion_le_sum_sum hit id hw
    _ ≤ ∑ _A ∈ hit, τ := Finset.sum_le_sum fun A hA ↦
        hlight A (Finset.mem_filter.mp (Finset.mem_erase.mp hA).2).1 (Finset.mem_erase.mp hA).1
    _ = (hit.card : ℝ) * τ := by simp
    _ ≤ ((P.filter fun A ↦ (A ∩ B).Nonempty).card : ℝ) * τ := by
        have hle : hit.card ≤ (P.filter fun A ↦ (A ∩ B).Nonempty).card :=
          Finset.card_le_card (Finset.erase_subset _ _)
        gcongr

/-- Refined version when `X` itself meets `B`: erasing `X` strictly drops the count by `1`. -/
private theorem sum_sdiff_le_pred_of_cover_ball [Fintype V] [DecidableEq V]
    {P : Finset (Finset V)} {X S B : Finset V} {w : V → ℝ} {τ : ℝ}
    (hP : IsFinsetPartition P) (hw : ∀ v, 0 ≤ w v)
    (hlight : ∀ A ∈ P, A ≠ X → ∑ v ∈ A, w v ≤ τ) (hSB : S ⊆ B)
    (hXP : X ∈ P) (hXB : (X ∩ B).Nonempty) :
    ∑ v ∈ S \ X, w v ≤ (((P.filter fun A ↦ (A ∩ B).Nonempty).card - 1 : ℕ) : ℝ) * τ := by
  classical
  let hit := (P.filter fun A ↦ (A ∩ B).Nonempty).erase X
  have hcov : S \ X ⊆ hit.biUnion id := by
    intro v hv
    obtain ⟨hvS, hvnotX⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨A, hAP, hvA⟩ := Finset.mem_biUnion.mp (hP.2.2.symm ▸ Finset.mem_univ v)
    have hAX : A ≠ X := fun h ↦ hvnotX (h ▸ hvA)
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_erase.mpr
      ⟨hAX, Finset.mem_filter.mpr ⟨hAP, ⟨v, Finset.mem_inter.mpr ⟨hvA, hSB hvS⟩⟩⟩⟩, hvA⟩
  have hXmem : X ∈ P.filter fun A ↦ (A ∩ B).Nonempty := Finset.mem_filter.mpr ⟨hXP, hXB⟩
  have hcard : hit.card = (P.filter fun A ↦ (A ∩ B).Nonempty).card - 1 :=
    Finset.card_erase_of_mem hXmem
  calc ∑ v ∈ S \ X, w v
      ≤ ∑ v ∈ hit.biUnion id, w v := sum_le_sum_of_subset_nonneg hcov hw
    _ ≤ ∑ A ∈ hit, ∑ v ∈ A, w v := sum_biUnion_le_sum_sum hit id hw
    _ ≤ ∑ _A ∈ hit, τ := Finset.sum_le_sum fun A hA ↦
        hlight A (Finset.mem_filter.mp (Finset.mem_erase.mp hA).2).1 (Finset.mem_erase.mp hA).1
    _ = (hit.card : ℝ) * τ := by simp
    _ = (((P.filter fun A ↦ (A ∩ B).Nonempty).card - 1 : ℕ) : ℝ) * τ := by rw [hcard]

end WeightHelpers

/-! ### 2. Lemma 3.1 (`lem:mw_ball`, `main.tex:419-456`) -/

section Lemma31

variable {V : Type*}

private theorem exists_pos_mem_of_sum_pos {X : Finset V} {w : V → ℝ}
    (hpos : 0 < ∑ v ∈ X, w v) : ∃ x ∈ X, 0 < w x := by
  by_contra hall
  push Not at hall
  have hle0 : ∑ v ∈ X, w v ≤ 0 := Finset.sum_nonpos fun v hv ↦ hall v hv
  linarith

/-- **Lemma 3.1 (positive-weight vertex form)** (`lem:mw_ball`, `main.tex:419-456`):
for any finite graph `G` with `\mw_2(G) ≤ k`, duality of order `d`, and any nonzero fractional
`2`-independence weight function `w`, there exists `x ∈ V` with `w(x) > 0` and
`w(\Ball_G^2(x)) ≤ 6 · k · d^2 = O(k d^2)`. -/
theorem exists_pos_ball_two_weight_le_of_mergeWidth_two [Fintype V] {G : SimpleGraph V}
    {k d : ℕ} (hG : mergeWidth G 2 ≤ k) (hD : HasDualityOrder G d)
    {w : V → ℝ} (hw : IsFracDist2Indep G w) (hpos : ∃ v : V, 0 < w v) :
    ∃ x : V, 0 < w x ∧ ∑ y ∈ metricBallFinset G x 2, w y ≤ 6 * (k : ℝ) * (d : ℝ) ^ 2 := by
  classical
  obtain ⟨v₀, hv₀⟩ := hpos
  have : Nonempty V := ⟨v₀⟩
  have hk1 : 1 ≤ k := (one_le_mergeWidth G 2).trans hG
  have hd1 : 1 ≤ d := one_le_of_hasDualityOrder hD
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  by_cases htot : ∑ v : V, w v ≤ (d : ℝ)
  · refine ⟨v₀, hv₀, ?_⟩
    calc ∑ y ∈ metricBallFinset G v₀ 2, w y
        ≤ ∑ v : V, w v := sum_le_sum_of_subset_nonneg (Finset.subset_univ _) hw.1
      _ ≤ (d : ℝ) := htot
      _ ≤ 6 * (k : ℝ) * (d : ℝ) ^ 2 := by nlinarith
  push Not at htot
  obtain ⟨seq0, hseq0, hw0⟩ := hasMergeWidthLe_iff.mp (mergeWidth_le_iff.mp hG)
  obtain ⟨seq, hmax, hwseq⟩ := exists_isMaximalMergeSeq_of_isMergeSeq hseq0 2
  have hwk : mergeSeqRadiusWidth seq 2 ≤ k := hwseq.trans hw0
  obtain ⟨i, hi_lt, X, hXP, hXgt, hXle, hlight⟩ := exists_first_heavy_part hmax hw hdR htot
  obtain ⟨x, hxX, hwx⟩ := exists_pos_mem_of_sum_pos (by linarith : 0 < ∑ v ∈ X, w v)
  refine ⟨x, hwx, ?_⟩
  obtain ⟨⟨hne, _, hlast, hall, htrans⟩, _⟩ := hmax
  by_cases hlast_i : i + 1 = seq.length
  · have hleq : seq[i].1 = coarsePartition := by
      rw [← hlast, List.getLast_eq_getElem hne]; congr 2; omega
    have hXuniv : X = Finset.univ := by
      rw [hleq, coarsePartition_eq_singleton] at hXP
      exact Finset.mem_singleton.mp hXP
    calc ∑ y ∈ metricBallFinset G x 2, w y
        ≤ ∑ v ∈ X, w v := by
          rw [hXuniv]; exact sum_le_sum_of_subset_nonneg (Finset.subset_univ _) hw.1
      _ ≤ 2 * (d : ℝ) := hXle
      _ ≤ 6 * (k : ℝ) * (d : ℝ) ^ 2 := by nlinarith
  have hi1_lt : i + 1 < seq.length := by omega
  have hlen2 : 2 ≤ seq.length := by omega
  have hPi : IsFinsetPartition seq[i].1 := (hall seq[i] (List.getElem_mem hi_lt)).1
  have hhom : IsHomogeneousMod G seq[i].1 seq[i + 1].2 :=
    (hall seq[i] (List.getElem_mem hi_lt)).2.mono_rel (htrans i hi1_lt).2
  have hwidth : pairRadiusWidth seq[i].1 seq[i + 1].2 2 ≤ k :=
    (mergeSeqRadiusWidth_le_iff_of_two_le hlen2).mp hwk i hi1_lt
  let P := seq[i].1
  let R := seq[i + 1].2
  have hball_card : ∀ u : V, (P.filter fun A ↦ (A ∩ metricBallFinset R u 2).Nonempty).card ≤ k := by
    intro u
    rw [← card_partitionRestriction_eq_card_filter hPi.2.1]
    exact pairRadiusWidth_le_iff.mp hwidth u
  -- Define the six neighborhood sets from `main.tex:429-436`.
  let X_R : Finset V := Finset.univ.filter fun y ↦ R.Adj x y
  let X_RR : Finset V := Finset.univ.filter fun z ↦ ∃ y ∈ X_R, R.Adj y z
  let X_RB : Finset V := Finset.univ.filter fun z ↦ (∃ y ∈ X_R, G.Adj y z) ∧ ∀ y ∈ X_R, ¬ R.Adj y z
  let X_B : Finset V := Finset.univ.filter fun y ↦ G.Adj x y ∧ ¬ R.Adj x y
  let X_BR : Finset V := Finset.univ.filter fun z ↦ ∃ y ∈ X_B, R.Adj y z
  let X_BB : Finset V := Finset.univ.filter fun z ↦ (∃ y ∈ X_B, G.Adj y z) ∧ ∀ y ∈ X_B, ¬ R.Adj y z
  have hcov : metricBallFinset G x 2 ⊆
      X ∪ (((X_R ∪ X_RR) \ X) ∪ (X_RB ∪ (((X_B ∪ X_BR) \ X) ∪ X_BB))) := by
    intro z hz
    by_cases hzX : z ∈ X
    · exact Finset.mem_union_left _ hzX
    refine Finset.mem_union_right _ ?_
    rcases mem_metricBallFinset_two_iff.mp hz with rfl | hxz | ⟨y, hxy, hyz⟩
    · exact absurd hxX hzX
    · by_cases hR : R.Adj x z
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩), hzX⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz, hR⟩), hzX⟩)))
    · by_cases hR : R.Adj x y
      · have hyR : y ∈ X_R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩
        by_cases hRR : ∃ y' ∈ X_R, R.Adj y' z
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRR⟩), hzX⟩)
        · push Not at hRR
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hyR, hyz⟩, hRR⟩))
      · have hyB : y ∈ X_B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hR⟩
        by_cases hBR : ∃ y' ∈ X_B, R.Adj y' z
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBR⟩), hzX⟩)))
        · push Not at hBR
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hyB, hyz⟩, hBR⟩)))
  -- Bound 1: `X_R ∪ X_RR ⊆ Ball_R^2(x)` gives `w((X_R ∪ X_RR) \ X) ≤ k * d`.
  have hXR_sub : X_R ∪ X_RR ⊆ metricBallFinset R x 2 := by
    intro z hz
    rw [mem_metricBallFinset_two_iff]
    rcases Finset.mem_union.mp hz with hzR | hzRR
    · exact Or.inr (Or.inl (Finset.mem_filter.mp hzR).2)
    · obtain ⟨y, hyR, hyz⟩ := (Finset.mem_filter.mp hzRR).2
      exact Or.inr (Or.inr ⟨y, (Finset.mem_filter.mp hyR).2, hyz⟩)
  have hw_RR : ∑ z ∈ (X_R ∪ X_RR) \ X, w z ≤ (k : ℝ) * (d : ℝ) := by
    calc ∑ z ∈ (X_R ∪ X_RR) \ X, w z
        ≤ ((P.filter fun A ↦ (A ∩ metricBallFinset R x 2).Nonempty).card : ℝ) * (d : ℝ) :=
          sum_sdiff_le_of_cover_ball hPi hw.1 (by positivity) hlight hXR_sub
      _ ≤ (k : ℝ) * (d : ℝ) := by exact_mod_cast Nat.mul_le_mul_right d (hball_card x)
  -- Bound 2: `w(X_RB) ≤ k`.
  have hw_RB : ∑ z ∈ X_RB, w z ≤ (k : ℝ) := by
    have hsub : (P.filter fun A ↦ (A ∩ X_R).Nonempty) ⊆
        P.filter fun A ↦ (A ∩ metricBallFinset R x 2).Nonempty := by
      intro A hA
      obtain ⟨hAP, ⟨y, hy⟩⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨hAP, ⟨y, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hy).1, hXR_sub (Finset.mem_union_left _ (Finset.mem_inter.mp hy).2)⟩⟩⟩
    calc ∑ z ∈ X_RB, w z
        ≤ ((P.filter fun A ↦ (A ∩ X_R).Nonempty).card : ℝ) :=
          sum_blue_neighbors_le_card_parts hPi hhom hw X_R
      _ ≤ ((P.filter fun A ↦ (A ∩ metricBallFinset R x 2).Nonempty).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (k : ℝ) := by exact_mod_cast hball_card x
  -- Duality step (`main.tex:445-455`): find `S ⊆ X`, `|S| ≤ d`, covering `X_B` in `Ball_R^1(S)`.
  obtain ⟨S, hScard, hSdual⟩ := hD X_B X
  have hS_anti : S ⊆ X ∧ ∀ u ∈ X_B, ∃ s ∈ S, ¬ G.Adj u s := by
    rcases hSdual with ⟨_, hdom⟩ | hanti
    · exfalso
      have hXcov : X ⊆ S.biUnion (closedNeighborFinset G) := by
        intro v hvX
        obtain ⟨s, hsS, hsv⟩ := hdom v hvX
        exact Finset.mem_biUnion.mpr ⟨s, hsS, mem_closedNeighborFinset.mpr (Or.inr hsv)⟩
      have hXle' : ∑ v ∈ X, w v ≤ (d : ℝ) := by
        calc ∑ v ∈ X, w v
            ≤ ∑ v ∈ S.biUnion (closedNeighborFinset G), w v :=
              sum_le_sum_of_subset_nonneg hXcov hw.1
          _ ≤ ∑ s ∈ S, ∑ v ∈ closedNeighborFinset G s, w v :=
              sum_biUnion_le_sum_sum S (closedNeighborFinset G) hw.1
          _ ≤ ∑ _s ∈ S, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ hw.2.2 s
          _ = (S.card : ℝ) := by simp
          _ ≤ (d : ℝ) := by exact_mod_cast hScard
      linarith
    · exact hanti
  have hXB_ball1 : ∀ u ∈ X_B, ∃ s ∈ S, u ∈ metricBallFinset R s 1 := by
    intro u huB
    obtain ⟨hux, hnotR⟩ := (Finset.mem_filter.mp huB).2
    obtain ⟨s, hsS, hns⟩ := hS_anti.2 u huB
    refine ⟨s, hsS, ?_⟩
    rw [mem_metricBallFinset, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
    by_cases hsu : s = u
    · exact Or.inr hsu
    · left
      by_contra hnotRs
      obtain ⟨Pu, hPu, huPu⟩ := Finset.mem_biUnion.mp (hPi.2.2.symm ▸ Finset.mem_univ u)
      have hiff : G.Adj x u ↔ G.Adj s u :=
        hhom X hXP Pu hPu x hxX u huPu s (hS_anti.1 hsS) u huPu hux.ne hsu hnotR hnotRs
      exact hns (hiff.mp hux).symm
  have hXBR_cov : X_B ∪ X_BR ⊆ S.biUnion fun s ↦ metricBallFinset R s 2 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzB | hzBR
    · obtain ⟨s, hsS, hzs⟩ := hXB_ball1 z hzB
      exact Finset.mem_biUnion.mpr ⟨s, hsS, metricBallFinset_mono R s (by omega) hzs⟩
    · obtain ⟨y, hyB, hyz⟩ := (Finset.mem_filter.mp hzBR).2
      obtain ⟨s, hsS, hys⟩ := hXB_ball1 y hyB
      refine Finset.mem_biUnion.mpr ⟨s, hsS, ?_⟩
      rw [mem_metricBallFinset] at hys ⊢
      calc R.edist s z ≤ R.edist s y + R.edist y z := R.edist_triangle
        _ ≤ (1 : ℕ) + 1 := add_le_add hys (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hyz))
        _ = (2 : ℕ) := by norm_num
  -- Bound 3: `w((X_B ∪ X_BR) \ X) ≤ k * d^2`.
  have hw_BR : ∑ z ∈ (X_B ∪ X_BR) \ X, w z ≤ (k : ℝ) * (d : ℝ) ^ 2 := by
    have hsub : (X_B ∪ X_BR) \ X ⊆ S.biUnion fun s ↦ (metricBallFinset R s 2) \ X := by
      intro z hz
      obtain ⟨hzU, hzX⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨s, hsS, hzs⟩ := Finset.mem_biUnion.mp (hXBR_cov hzU)
      exact Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_sdiff.mpr ⟨hzs, hzX⟩⟩
    calc ∑ z ∈ (X_B ∪ X_BR) \ X, w z
        ≤ ∑ z ∈ S.biUnion (fun s ↦ (metricBallFinset R s 2) \ X), w z :=
          sum_le_sum_of_subset_nonneg hsub hw.1
      _ ≤ ∑ s ∈ S, ∑ z ∈ (metricBallFinset R s 2) \ X, w z :=
          sum_biUnion_le_sum_sum _ _ hw.1
      _ ≤ ∑ _s ∈ S, ((k : ℝ) * (d : ℝ)) := Finset.sum_le_sum fun s _ ↦ by
          calc ∑ z ∈ (metricBallFinset R s 2) \ X, w z
              ≤ ((P.filter fun A ↦ (A ∩ metricBallFinset R s 2).Nonempty).card : ℝ) * (d : ℝ) :=
                sum_sdiff_le_of_cover_ball hPi hw.1 (by positivity) hlight Finset.Subset.rfl
            _ ≤ (k : ℝ) * (d : ℝ) := by exact_mod_cast Nat.mul_le_mul_right d (hball_card s)
      _ = (S.card : ℝ) * ((k : ℝ) * (d : ℝ)) := by simp
      _ ≤ (d : ℝ) * ((k : ℝ) * (d : ℝ)) := by gcongr
      _ = (k : ℝ) * (d : ℝ) ^ 2 := by ring
  -- Bound 4: `w(X_BB) ≤ k * d`.
  have hw_BB : ∑ z ∈ X_BB, w z ≤ (k : ℝ) * (d : ℝ) := by
    have hparts_sub : (P.filter fun A ↦ (A ∩ X_B).Nonempty) ⊆
        S.biUnion fun s ↦ P.filter fun A ↦ (A ∩ metricBallFinset R s 2).Nonempty := by
      intro A hA
      obtain ⟨hAP, ⟨u, hu⟩⟩ := Finset.mem_filter.mp hA
      obtain ⟨huA, huB⟩ := Finset.mem_inter.mp hu
      obtain ⟨s, hsS, hus⟩ := hXB_ball1 u huB
      exact Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_filter.mpr
        ⟨hAP, ⟨u, Finset.mem_inter.mpr ⟨huA, metricBallFinset_mono R s (by omega) hus⟩⟩⟩⟩
    have hparts_card : (P.filter fun A ↦ (A ∩ X_B).Nonempty).card ≤ d * k := by
      calc (P.filter fun A ↦ (A ∩ X_B).Nonempty).card
          ≤ (S.biUnion fun s ↦ P.filter fun A ↦ (A ∩ metricBallFinset R s 2).Nonempty).card :=
            Finset.card_le_card hparts_sub
        _ ≤ ∑ s ∈ S, (P.filter fun A ↦ (A ∩ metricBallFinset R s 2).Nonempty).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ S, k := Finset.sum_le_sum fun s _ ↦ hball_card s
        _ = S.card * k := by simp
        _ ≤ d * k := Nat.mul_le_mul_right k hScard
    calc ∑ z ∈ X_BB, w z
        ≤ ((P.filter fun A ↦ (A ∩ X_B).Nonempty).card : ℝ) :=
          sum_blue_neighbors_le_card_parts hPi hhom hw X_B
      _ ≤ ((d * k : ℕ) : ℝ) := by exact_mod_cast hparts_card
      _ = (k : ℝ) * (d : ℝ) := by push_cast; ring
  -- Combine all five terms!
  have hsum_cov : ∑ y ∈ metricBallFinset G x 2, w y ≤
      (∑ z ∈ X, w z) + (∑ z ∈ (X_R ∪ X_RR) \ X, w z) + (∑ z ∈ X_RB, w z) +
      (∑ z ∈ (X_B ∪ X_BR) \ X, w z) + (∑ z ∈ X_BB, w z) := by
    calc ∑ y ∈ metricBallFinset G x 2, w y
        ≤ ∑ y ∈ X ∪ (((X_R ∪ X_RR) \ X) ∪ (X_RB ∪ (((X_B ∪ X_BR) \ X) ∪ X_BB))), w y :=
          sum_le_sum_of_subset_nonneg hcov hw.1
      _ ≤ (∑ y ∈ X, w y) +
          ∑ y ∈ ((X_R ∪ X_RR) \ X) ∪ (X_RB ∪ (((X_B ∪ X_BR) \ X) ∪ X_BB)), w y :=
          sum_union_le_add _ _ hw.1
      _ ≤ (∑ y ∈ X, w y) + ((∑ y ∈ (X_R ∪ X_RR) \ X, w y) +
          ∑ y ∈ X_RB ∪ (((X_B ∪ X_BR) \ X) ∪ X_BB), w y) :=
          add_le_add le_rfl (sum_union_le_add _ _ hw.1)
      _ ≤ (∑ y ∈ X, w y) + ((∑ y ∈ (X_R ∪ X_RR) \ X, w y) + ((∑ y ∈ X_RB, w y) +
          ∑ y ∈ ((X_B ∪ X_BR) \ X) ∪ X_BB, w y)) :=
          add_le_add le_rfl (add_le_add le_rfl (sum_union_le_add _ _ hw.1))
      _ ≤ (∑ y ∈ X, w y) + ((∑ y ∈ (X_R ∪ X_RR) \ X, w y) + ((∑ y ∈ X_RB, w y) +
          ((∑ y ∈ (X_B ∪ X_BR) \ X, w y) + ∑ y ∈ X_BB, w y))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (sum_union_le_add _ _ hw.1)))
      _ = _ := by ring
  have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hkd : (k : ℝ) * (d : ℝ) ≤ (k : ℝ) * (d : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hd2 (by linarith)
  have hd_le : (d : ℝ) ≤ (k : ℝ) * (d : ℝ) ^ 2 := by nlinarith
  have hk_le : (k : ℝ) ≤ (k : ℝ) * (d : ℝ) ^ 2 := by nlinarith
  linarith

/-- **Lemma 3.1** (`lem:mw_ball`, `main.tex:419-421`):
for any nonempty finite graph `G` with `\mw_2(G) ≤ k`, duality of order `d`, and any fractional
`2`-independence weight function `w`, there exists `x ∈ V` with `w(\Ball_G^2(x)) ≤ 6 · k · d^2`. -/
theorem exists_ball_two_weight_le_of_mergeWidth_two [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {k d : ℕ} (hG : mergeWidth G 2 ≤ k) (hD : HasDualityOrder G d)
    {w : V → ℝ} (hw : IsFracDist2Indep G w) :
    ∃ x : V, ∑ y ∈ metricBallFinset G x 2, w y ≤ 6 * (k : ℝ) * (d : ℝ) ^ 2 := by
  by_cases hpos : ∃ v : V, 0 < w v
  · obtain ⟨x, _, hx⟩ := exists_pos_ball_two_weight_le_of_mergeWidth_two hG hD hw hpos
    exact ⟨x, hx⟩
  · push Not at hpos
    obtain ⟨x⟩ := ‹Nonempty V›
    refine ⟨x, ?_⟩
    have h0 : ∑ y ∈ metricBallFinset G x 2, w y ≤ 0 := Finset.sum_nonpos fun y _ ↦ hpos y
    have hnn : (0 : ℝ) ≤ 6 * (k : ℝ) * (d : ℝ) ^ 2 := by positivity
    linarith

end Lemma31

/-! ### 3. Lemma 3.2 (`lem:mw3_ball`, `main.tex:460-469`) -/

section Lemma32

variable {V : Type*}

/-- **Lemma 3.2** (`lem:mw3_ball`, `main.tex:460-469`):
for any finite graph `G` with `\mw_3(G) ≤ k` and any nonzero fractional `2`-independence weight
function `w`, there exists `x ∈ V` with `w(x) > 0` and `w(\Ball_G^2(x)) ≤ 8 · k = O(k)`. -/
theorem exists_ball_two_weight_le_of_mergeWidth_three [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hG : mergeWidth G 3 ≤ k) {w : V → ℝ} (hw : IsFracDist2Indep G w)
    (hpos : ∃ v : V, 0 < w v) :
    ∃ x : V, 0 < w x ∧ ∑ y ∈ metricBallFinset G x 2, w y ≤ 8 * (k : ℝ) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hpos
  have : Nonempty V := ⟨v₀⟩
  have hk1 : 1 ≤ k := (one_le_mergeWidth G 3).trans hG
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  by_cases htot : ∑ v : V, w v ≤ 2
  · refine ⟨v₀, hv₀, ?_⟩
    calc ∑ y ∈ metricBallFinset G v₀ 2, w y
        ≤ ∑ v : V, w v := sum_le_sum_of_subset_nonneg (Finset.subset_univ _) hw.1
      _ ≤ 2 := htot
      _ ≤ 8 * (k : ℝ) := by linarith
  push Not at htot
  obtain ⟨seq0, hseq0, hw0⟩ := hasMergeWidthLe_iff.mp (mergeWidth_le_iff.mp hG)
  obtain ⟨seq, hmax, hwseq⟩ := exists_isMaximalMergeSeq_of_isMergeSeq hseq0 3
  have hwk : mergeSeqRadiusWidth seq 3 ≤ k := hwseq.trans hw0
  obtain ⟨i, hi_lt, X, hXP, hXgt, hXle, hlight⟩ :=
    exists_first_heavy_part hmax hw (τ := 2) (by norm_num) htot
  obtain ⟨x, hxX, hwx⟩ := exists_pos_mem_of_sum_pos (by linarith : 0 < ∑ v ∈ X, w v)
  refine ⟨x, hwx, ?_⟩
  obtain ⟨⟨hne, _, hlast, hall, htrans⟩, _⟩ := hmax
  by_cases hlast_i : i + 1 = seq.length
  · have hleq : seq[i].1 = coarsePartition := by
      rw [← hlast, List.getLast_eq_getElem hne]; congr 2; omega
    have hXuniv : X = Finset.univ := by
      rw [hleq, coarsePartition_eq_singleton] at hXP
      exact Finset.mem_singleton.mp hXP
    calc ∑ y ∈ metricBallFinset G x 2, w y
        ≤ ∑ v ∈ X, w v := by
          rw [hXuniv]; exact sum_le_sum_of_subset_nonneg (Finset.subset_univ _) hw.1
      _ ≤ 2 * 2 := hXle
      _ ≤ 8 * (k : ℝ) := by linarith
  have hi1_lt : i + 1 < seq.length := by omega
  have hlen2 : 2 ≤ seq.length := by omega
  have hPi : IsFinsetPartition seq[i].1 := (hall seq[i] (List.getElem_mem hi_lt)).1
  have hhom : IsHomogeneousMod G seq[i].1 seq[i + 1].2 :=
    (hall seq[i] (List.getElem_mem hi_lt)).2.mono_rel (htrans i hi1_lt).2
  have hwidth3 : pairRadiusWidth seq[i].1 seq[i + 1].2 3 ≤ k :=
    (mergeSeqRadiusWidth_le_iff_of_two_le hlen2).mp hwk i hi1_lt
  let P := seq[i].1
  let R := seq[i + 1].2
  have hball3_card : ∀ u : V, (P.filter fun A ↦ (A ∩ metricBallFinset R u 3).Nonempty).card ≤
    k := by
    intro u
    rw [← card_partitionRestriction_eq_card_filter hPi.2.1]
    exact pairRadiusWidth_le_iff.mp hwidth3 u
  have hball2_card : ∀ u : V, (P.filter fun A ↦ (A ∩ metricBallFinset R u 2).Nonempty).card ≤
    k := by
    intro u
    have hsub : (P.filter fun A ↦ (A ∩ metricBallFinset R u 2).Nonempty) ⊆
        P.filter fun A ↦ (A ∩ metricBallFinset R u 3).Nonempty := by
      intro A hA
      obtain ⟨hAP, ⟨y, hy⟩⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨hAP, ⟨y, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hy).1, metricBallFinset_mono R u (by omega)
          (Finset.mem_inter.mp hy).2⟩⟩⟩
    exact (Finset.card_le_card hsub).trans (hball3_card u)
  let X_R : Finset V := Finset.univ.filter fun y ↦ R.Adj x y
  let X_RR : Finset V := Finset.univ.filter fun z ↦ ∃ y ∈ X_R, R.Adj y z
  let X_RB : Finset V := Finset.univ.filter fun z ↦ (∃ y ∈ X_R, G.Adj y z) ∧ ∀ y ∈ X_R, ¬ R.Adj y z
  let X_B : Finset V := Finset.univ.filter fun y ↦ G.Adj x y ∧ ¬ R.Adj x y
  let X_BR : Finset V := Finset.univ.filter fun z ↦ ∃ y ∈ X_B, R.Adj y z
  let X_BB : Finset V := Finset.univ.filter fun z ↦ (∃ y ∈ X_B, G.Adj y z) ∧ ∀ y ∈ X_B, ¬ R.Adj y z
  have hcov : metricBallFinset G x 2 ⊆
      X ∪ (((X_R ∪ X_RR) \ X) ∪ (X_RB ∪ (((X_B ∪ X_BR) \ X) ∪ X_BB))) := by
    intro z hz
    by_cases hzX : z ∈ X
    · exact Finset.mem_union_left _ hzX
    refine Finset.mem_union_right _ ?_
    rcases mem_metricBallFinset_two_iff.mp hz with rfl | hxz | ⟨y, hxy, hyz⟩
    · exact absurd hxX hzX
    · by_cases hR : R.Adj x z
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩), hzX⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz, hR⟩), hzX⟩)))
    · by_cases hR : R.Adj x y
      · have hyR : y ∈ X_R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩
        by_cases hRR : ∃ y' ∈ X_R, R.Adj y' z
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRR⟩), hzX⟩)
        · push Not at hRR
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hyR, hyz⟩, hRR⟩))
      · have hyB : y ∈ X_B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hR⟩
        by_cases hBR : ∃ y' ∈ X_B, R.Adj y' z
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBR⟩), hzX⟩)))
        · push Not at hBR
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hyB, hyz⟩, hBR⟩)))
  have hXR_sub : X_R ∪ X_RR ⊆ metricBallFinset R x 2 := by
    intro z hz
    rw [mem_metricBallFinset_two_iff]
    rcases Finset.mem_union.mp hz with hzR | hzRR
    · exact Or.inr (Or.inl (Finset.mem_filter.mp hzR).2)
    · obtain ⟨y, hyR, hyz⟩ := (Finset.mem_filter.mp hzRR).2
      exact Or.inr (Or.inr ⟨y, (Finset.mem_filter.mp hyR).2, hyz⟩)
  -- Since `x ∈ X ∩ Ball_R^2(x)`, erasing `X` leaves at most `k - 1` parts of weight `≤ 2`.
  have hw_RR : ∑ z ∈ (X_R ∪ X_RR) \ X, w z ≤ 2 * ((k : ℝ) - 1) := by
    have hXB : (X ∩ metricBallFinset R x 2).Nonempty :=
      ⟨x, Finset.mem_inter.mpr ⟨hxX, self_mem_metricBallFinset R x 2⟩⟩
    have hcard_pred : ((P.filter fun A ↦ (A ∩ metricBallFinset R x 2).Nonempty).card - 1 : ℕ) ≤
        k - 1 := Nat.sub_le_sub_right (hball2_card x) 1
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk1
    calc ∑ z ∈ (X_R ∪ X_RR) \ X, w z
        ≤ (((P.filter fun A ↦ (A ∩ metricBallFinset R x 2).Nonempty).card - 1 : ℕ) : ℝ) * 2 :=
          sum_sdiff_le_pred_of_cover_ball hPi hw.1 hlight hXR_sub hXP hXB
      _ ≤ ((k - 1 : ℕ) : ℝ) * 2 := by exact_mod_cast Nat.mul_le_mul_right 2 hcard_pred
      _ = 2 * ((k : ℝ) - 1) := by rw [hcast]; ring
  have hw_RB : ∑ z ∈ X_RB, w z ≤ (k : ℝ) := by
    have hsub : (P.filter fun A ↦ (A ∩ X_R).Nonempty) ⊆
        P.filter fun A ↦ (A ∩ metricBallFinset R x 2).Nonempty := by
      intro A hA
      obtain ⟨hAP, ⟨y, hy⟩⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨hAP, ⟨y, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hy).1, hXR_sub (Finset.mem_union_left _ (Finset.mem_inter.mp hy).2)⟩⟩⟩
    calc ∑ z ∈ X_RB, w z
        ≤ ((P.filter fun A ↦ (A ∩ X_R).Nonempty).card : ℝ) :=
          sum_blue_neighbors_le_card_parts hPi hhom hw X_R
      _ ≤ ((P.filter fun A ↦ (A ∩ metricBallFinset R x 2).Nonempty).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (k : ℝ) := by exact_mod_cast hball2_card x
  -- Crucial observation (`main.tex:467-468`): if `X_B` is nonempty with `v ∈ X_B`, then
  -- `X_B ⊆ Ball_R^2(v)` and `X_B ∪ X_BR ⊆ Ball_R^3(v)`!
  have hw_BR_BB : (∑ z ∈ (X_B ∪ X_BR) \ X, w z) + (∑ z ∈ X_BB, w z) ≤ 3 * (k : ℝ) := by
    by_cases hXB_ne : X_B.Nonempty
    · obtain ⟨v, hvB⟩ := hXB_ne
      have hXB_ball2 : X_B ⊆ metricBallFinset R v 2 := by
        intro u huB
        -- Since `w(N[v] ∪ N[u]) ≤ 2 < w(X)`, there exists `z ∈ X \ (N[v] ∪ N[u])`.
        have hz_ex : ∃ z ∈ X, z ∉ closedNeighborFinset G v ∧ z ∉ closedNeighborFinset G u := by
          by_contra hall
          push Not at hall
          have hXsub : X ⊆ closedNeighborFinset G v ∪ closedNeighborFinset G u := by
            intro z hzX
            by_cases h1 : z ∈ closedNeighborFinset G v
            · exact Finset.mem_union_left _ h1
            · exact Finset.mem_union_right _ (hall z hzX h1)
          have hXle2 : ∑ z ∈ X, w z ≤ 2 := by
            calc ∑ z ∈ X, w z
                ≤ ∑ z ∈ closedNeighborFinset G v ∪ closedNeighborFinset G u, w z :=
                  sum_le_sum_of_subset_nonneg hXsub hw.1
              _ ≤ (∑ z ∈ closedNeighborFinset G v, w z) +
                    ∑ z ∈ closedNeighborFinset G u, w z := sum_union_le_add _ _ hw.1
              _ ≤ 1 + 1 := add_le_add (hw.2.2 v) (hw.2.2 u)
              _ = 2 := by norm_num
          linarith
        obtain ⟨z, hzX, hzv, hzu⟩ := hz_ex
        have hRadj : ∀ y ∈ X_B, z ∉ closedNeighborFinset G y → R.Adj z y := by
          intro y hyB hzy
          obtain ⟨hxy, hnotR⟩ := (Finset.mem_filter.mp hyB).2
          have hne_zy : z ≠ y := fun h ↦ hzy (h ▸ self_mem_closedNeighborFinset G y)
          have hnotG_zy : ¬ G.Adj z y := fun h ↦
            hzy (mem_closedNeighborFinset.mpr (Or.inr h.symm))
          by_contra hnotRz
          obtain ⟨Py, hPy, hyPy⟩ := Finset.mem_biUnion.mp (hPi.2.2.symm ▸ Finset.mem_univ y)
          have hiff : G.Adj x y ↔ G.Adj z y :=
            hhom X hXP Py hPy x hxX y hyPy z hzX y hyPy hxy.ne hne_zy hnotR hnotRz
          exact hnotG_zy (hiff.mp hxy)
        exact mem_metricBallFinset_two_iff.mpr
          (Or.inr (Or.inr ⟨z, (hRadj v hvB hzv).symm, hRadj u huB hzu⟩))
      have hXBR_ball3 : X_B ∪ X_BR ⊆ metricBallFinset R v 3 := by
        intro z hz
        rcases Finset.mem_union.mp hz with hzB | hzBR
        · exact metricBallFinset_mono R v (by omega) (hXB_ball2 hzB)
        · obtain ⟨y, hyB, hyz⟩ := (Finset.mem_filter.mp hzBR).2
          have hyv := mem_metricBallFinset.mp (hXB_ball2 hyB)
          rw [mem_metricBallFinset]
          calc R.edist v z ≤ R.edist v y + R.edist y z := R.edist_triangle
            _ ≤ (2 : ℕ) + 1 := add_le_add hyv
                (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hyz))
            _ = (3 : ℕ) := by norm_num
      have hw_BR : ∑ z ∈ (X_B ∪ X_BR) \ X, w z ≤ 2 * (k : ℝ) := by
        calc ∑ z ∈ (X_B ∪ X_BR) \ X, w z
            ≤ ((P.filter fun A ↦ (A ∩ metricBallFinset R v 3).Nonempty).card : ℝ) * 2 :=
              sum_sdiff_le_of_cover_ball hPi hw.1 (by norm_num) hlight hXBR_ball3
          _ ≤ (k : ℝ) * 2 := by exact_mod_cast Nat.mul_le_mul_right 2 (hball3_card v)
          _ = 2 * (k : ℝ) := by ring
      have hw_BB : ∑ z ∈ X_BB, w z ≤ (k : ℝ) := by
        have hsub : (P.filter fun A ↦ (A ∩ X_B).Nonempty) ⊆
            P.filter fun A ↦ (A ∩ metricBallFinset R v 2).Nonempty := by
          intro A hA
          obtain ⟨hAP, ⟨y, hy⟩⟩ := Finset.mem_filter.mp hA
          exact Finset.mem_filter.mpr ⟨hAP, ⟨y, Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hy).1, hXB_ball2 (Finset.mem_inter.mp hy).2⟩⟩⟩
        calc ∑ z ∈ X_BB, w z
            ≤ ((P.filter fun A ↦ (A ∩ X_B).Nonempty).card : ℝ) :=
              sum_blue_neighbors_le_card_parts hPi hhom hw X_B
          _ ≤ ((P.filter fun A ↦ (A ∩ metricBallFinset R v 2).Nonempty).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ (k : ℝ) := by exact_mod_cast hball2_card v
      linarith
    · have hXB0 : X_B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXB_ne
      have hXBR0 : X_BR = ∅ := by ext z; simp [X_BR, hXB0]
      have hXBB0 : X_BB = ∅ := by ext z; simp [X_BB, hXB0]
      simp only [hXB0, hXBR0, hXBB0, Finset.union_empty, Finset.empty_sdiff, Finset.sum_empty,
        add_zero]
      positivity
  have hsum_cov : ∑ y ∈ metricBallFinset G x 2, w y ≤
      (∑ z ∈ X, w z) + (∑ z ∈ (X_R ∪ X_RR) \ X, w z) + (∑ z ∈ X_RB, w z) +
      ((∑ z ∈ (X_B ∪ X_BR) \ X, w z) + (∑ z ∈ X_BB, w z)) := by
    calc ∑ y ∈ metricBallFinset G x 2, w y
        ≤ ∑ y ∈ X ∪ (((X_R ∪ X_RR) \ X) ∪ (X_RB ∪ (((X_B ∪ X_BR) \ X) ∪ X_BB))), w y :=
          sum_le_sum_of_subset_nonneg hcov hw.1
      _ ≤ (∑ y ∈ X, w y) +
          ∑ y ∈ ((X_R ∪ X_RR) \ X) ∪ (X_RB ∪ (((X_B ∪ X_BR) \ X) ∪ X_BB)), w y :=
          sum_union_le_add _ _ hw.1
      _ ≤ (∑ y ∈ X, w y) + ((∑ y ∈ (X_R ∪ X_RR) \ X, w y) +
          ∑ y ∈ X_RB ∪ (((X_B ∪ X_BR) \ X) ∪ X_BB), w y) :=
          add_le_add le_rfl (sum_union_le_add _ _ hw.1)
      _ ≤ (∑ y ∈ X, w y) + ((∑ y ∈ (X_R ∪ X_RR) \ X, w y) + ((∑ y ∈ X_RB, w y) +
          ∑ y ∈ ((X_B ∪ X_BR) \ X) ∪ X_BB, w y)) :=
          add_le_add le_rfl (add_le_add le_rfl (sum_union_le_add _ _ hw.1))
      _ ≤ (∑ y ∈ X, w y) + ((∑ y ∈ (X_R ∪ X_RR) \ X, w y) + ((∑ y ∈ X_RB, w y) +
          ((∑ y ∈ (X_B ∪ X_BR) \ X, w y) + ∑ y ∈ X_BB, w y))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (sum_union_le_add _ _ hw.1)))
      _ = _ := by ring
  linarith

end Lemma32

/-! ### 4. Twin-Width Ball Bound (Core of Corollary 3.5, `main.tex:508-520`) -/

section TwinWidthBall

variable {V : Type*}

/-- Core ball-weight bound for Corollary 3.5 (`main.tex:511-520`):
for any finite graph `G` with `G.twinWidth ≤ k` and any nonzero fractional `2`-independence weight
function `w`, there exists `x ∈ V` with `w(x) > 0` and
`w(\Ball_G^2(x)) ≤ k^2 + 2 k + 2 = O(k^2 + 1)`. -/
theorem exists_ball_two_weight_le_of_twinWidth [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.twinWidth ≤ k) {w : V → ℝ} (hw : IsFracDist2Indep G w) (hpos : ∃ v : V, 0 < w v) :
    ∃ x : V, 0 < w x ∧
      ∑ y ∈ metricBallFinset G x 2, w y ≤ (k : ℝ) ^ 2 + 2 * (k : ℝ) + 2 := by
  classical
  obtain ⟨v₀, hv₀⟩ := hpos
  have : Nonempty V := ⟨v₀⟩
  by_cases htot : ∑ v : V, w v ≤ 1
  · refine ⟨v₀, hv₀, ?_⟩
    calc ∑ y ∈ metricBallFinset G v₀ 2, w y
        ≤ ∑ v : V, w v := sum_le_sum_of_subset_nonneg (Finset.subset_univ _) hw.1
      _ ≤ 1 := htot
      _ ≤ (k : ℝ) ^ 2 + 2 * (k : ℝ) + 2 := by
          nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
  push Not at htot
  obtain ⟨seq, hseq, hwidth⟩ :=
    (SimpleGraph.hasTwinWidthLe_iff_of_fintype ‹Fintype V› inferInstance).mp
      ((SimpleGraph.twinWidth_le_iff_of_finite (G := G)).mp hG)
  obtain ⟨hne, hhd, hall, hchain, hlast_card⟩ := hseq
  -- Extract step-by-step contraction property from `IsContractionChain seq`.
  have hsteps : ∀ t (ht : t + 1 < seq.length), IsContractionStep seq[t] seq[t + 1] := by
    clear hne hhd hall hlast_card hwidth
    induction seq with
    | nil => intro t ht; simp at ht
    | cons P tl ih =>
      cases tl with
      | nil => intro t ht; simp at ht
      | cons Q rest =>
        rw [SimpleGraph.isContractionChain_cons_cons] at hchain
        intro t ht
        cases t with
        | zero => exact hchain.1
        | succ j => exact ih hchain.2 j (by simp at ht ⊢; omega)
  -- The last partition of `seq` has cardinality `1`, hence equals `{Finset.univ}`.
  have hlast_univ : seq[seq.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
      Nat.zero_lt_one) = {Finset.univ} := by
    have hlt : seq.length - 1 < seq.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
    have hpart := hall (seq[seq.length - 1]'hlt) (List.getElem_mem hlt)
    have hle1 : (seq[seq.length - 1]'hlt).card ≤ 1 := by
      have hmem_last : seq[seq.length - 1]'hlt ∈ seq.getLast? := by
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]
        rfl
      exact hlast_card _ hmem_last
    have hpos_card : 0 < (seq[seq.length - 1]'hlt).card := by
      obtain ⟨U, hU, _⟩ := Finset.mem_biUnion.mp (hpart.2.2.symm ▸ Finset.mem_univ v₀)
      exact Finset.card_pos.mpr ⟨U, hU⟩
    have hcard1 : (seq[seq.length - 1]'hlt).card = 1 := by omega
    obtain ⟨U, hU⟩ := Finset.card_eq_one.mp hcard1
    have hUuniv : U = Finset.univ := by
      have := hpart.2.2
      rw [hU, Finset.singleton_biUnion] at this
      exact this
    rw [hU, hUuniv]
  -- Find the first index `i` with a part `X ∈ seq[i]` of weight `> 1`.
  have hex : ∃ t : ℕ, ∃ (_ : t < seq.length), ∃ X ∈ seq[t], 1 < ∑ v ∈ X, w v := by
    refine ⟨seq.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one,
      Finset.univ, ?_, htot⟩
    rw [hlast_univ]; exact Finset.mem_singleton_self _
  let i := Nat.find hex
  obtain ⟨hi_lt, X, hXP, hXgt⟩ := Nat.find_spec hex
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    have h0eq : seq[i] = Finset.univ.image (fun v : V ↦ ({v} : Finset V)) := by
      rw [← hhd, List.head_eq_getElem_zero hne]; congr 1
    rw [h0eq] at hXP
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hXP
    simp only [Finset.sum_singleton] at hXgt
    linarith [hw.2.1 v]
  have hprev_light : ∀ A ∈ seq[i - 1]'(by omega), ∑ v ∈ A, w v ≤ 1 := by
    intro A hAP
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex (m := i - 1) (by omega) ⟨by omega, A, hAP, hgt⟩
  have hi_step := hsteps (i - 1) (by omega)
  have hstep_eq : seq[i - 1 + 1]'(by omega) = seq[i]'hi_lt := by congr 1; omega
  rw [hstep_eq] at hi_step
  obtain ⟨U, hUP, W, hWP, _, hQ⟩ := hi_step
  have hXeq : X = U ∪ W := by
    rcases (hQ X).mp hXP with rfl | ⟨hXprev, _, _⟩
    · rfl
    · exact absurd (hprev_light X hXprev) (not_le.mpr hXgt)
  have hXle : ∑ v ∈ X, w v ≤ 2 := by
    rw [hXeq]
    calc ∑ v ∈ U ∪ W, w v
        ≤ (∑ v ∈ U, w v) + ∑ v ∈ W, w v := sum_union_le_add U W hw.1
      _ ≤ 1 + 1 := add_le_add (hprev_light U hUP) (hprev_light W hWP)
      _ = 2 := by norm_num
  have hlight : ∀ A ∈ seq[i], A ≠ X → ∑ v ∈ A, w v ≤ 1 := by
    intro A hAP hAX
    rcases (hQ A).mp hAP with rfl | ⟨hAprev, _, _⟩
    · exact absurd hXeq.symm hAX
    · exact hprev_light A hAprev
  obtain ⟨x, hxX, hwx⟩ := exists_pos_mem_of_sum_pos (by linarith : 0 < ∑ v ∈ X, w v)
  refine ⟨x, hwx, ?_⟩
  let P := seq[i]
  have hPpart : IsFinsetPartition P := hall P (List.getElem_mem hi_lt)
  have hPwidth : G.partitionWidth P ≤ k :=
    (SimpleGraph.contractionSeqWidth_le_iff.mp hwidth) P (List.getElem_mem hi_lt)
  have hdeg_le : ∀ A ∈ P, (G.partitionMixedNeighbors P A).card ≤ k :=
    fun A hAP ↦ (SimpleGraph.partitionWidth_le_iff G).mp hPwidth A hAP
  -- Define `𝒳_R`, `𝒳_{R,R}` and representative closed neighborhoods for `X_{R,B}` (`main.tex:516`).
  let 𝒳_R : Finset (Finset V) := G.partitionMixedNeighbors P X
  let 𝒳_RR : Finset (Finset V) := (𝒳_R.biUnion fun A ↦ G.partitionMixedNeighbors P A).erase X
  have hrep_ex : ∀ A ∈ 𝒳_R, ∃ v : V, v ∈ A := fun A hA ↦
    hPpart.1 A ((SimpleGraph.mem_partitionMixedNeighbors G).mp hA).1
  choose rep hrep_mem using hrep_ex
  let X_RB_cov : Finset V := 𝒳_R.attach.biUnion fun A ↦ closedNeighborFinset G (rep A.1 A.2)
  -- Helper: any neighbor `y` of any `a ∈ X` lies in `X ∪ 𝒳_R.biUnion id`.
  have hnbr_X : ∀ a ∈ X, ∀ y : V, G.Adj a y → y ∈ X ∪ 𝒳_R.biUnion id := by
    intro a haX y hay
    by_cases hyX : y ∈ X
    · exact Finset.mem_union_left _ hyX
    refine Finset.mem_union_right _ ?_
    obtain ⟨Py, hPy, hyPy⟩ := Finset.mem_biUnion.mp (hPpart.2.2.symm ▸ Finset.mem_univ y)
    have hPyX : Py ≠ X := fun h ↦ hyX (h ▸ hyPy)
    have hmixed : G.IsMixedPair (X : Set V) (Py : Set V) := by
      rw [SimpleGraph.isMixedPair_iff]
      refine ⟨⟨a, Finset.mem_coe.mpr haX, y, Finset.mem_coe.mpr hyPy, hay⟩, ?_⟩
      by_contra hall_adj
      push Not at hall_adj
      have hXsub : X ⊆ closedNeighborFinset G y := fun u huX ↦
        mem_closedNeighborFinset.mpr (Or.inr (hall_adj u (Finset.mem_coe.mpr huX) y
          (Finset.mem_coe.mpr hyPy)).symm)
      have hle1 : ∑ u ∈ X, w u ≤ 1 :=
        (sum_le_sum_of_subset_nonneg hXsub hw.1).trans (hw.2.2 y)
      linarith
    exact Finset.mem_biUnion.mpr
      ⟨Py, (SimpleGraph.mem_partitionMixedNeighbors G).mpr ⟨hPy, hPyX, hmixed⟩, hyPy⟩
  -- Cover `Ball_G^2(x)` by `X ∪ 𝒳_R.biUnion id ∪ 𝒳_RR.biUnion id ∪ X_RB_cov`.
  have hcov : metricBallFinset G x 2 ⊆
      X ∪ (𝒳_R.biUnion id ∪ (𝒳_RR.biUnion id ∪ X_RB_cov)) := by
    intro z hz
    by_cases hzX : z ∈ X
    · exact Finset.mem_union_left _ hzX
    rcases mem_metricBallFinset_two_iff.mp hz with rfl | hxz | ⟨y, hxy, hyz⟩
    · exact absurd hxX hzX
    · rcases Finset.mem_union.mp (hnbr_X x hxX z hxz) with hzX' | hzXR
      · exact absurd hzX' hzX
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hzXR)
    · rcases Finset.mem_union.mp (hnbr_X x hxX y hxy) with hyX | hyXR
      · rcases Finset.mem_union.mp (hnbr_X y hyX z hyz) with hzX' | hzXR
        · exact absurd hzX' hzX
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hzXR)
      · obtain ⟨A, hA_XR, hyA⟩ := Finset.mem_biUnion.mp hyXR
        have hAP : A ∈ P := ((SimpleGraph.mem_partitionMixedNeighbors G).mp hA_XR).1
        obtain ⟨Pz, hPz, hzPz⟩ := Finset.mem_biUnion.mp (hPpart.2.2.symm ▸ Finset.mem_univ z)
        by_cases hPzA : Pz = A
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨A, hA_XR, hPzA ▸ hzPz⟩))
        · by_cases hmix : G.IsMixedPair (A : Set V) (Pz : Set V)
          · have hPzX : Pz ≠ X := fun h ↦ hzX (h ▸ hzPz)
            have hPz_RR : Pz ∈ 𝒳_RR := Finset.mem_erase.mpr
              ⟨hPzX, Finset.mem_biUnion.mpr
                ⟨A, hA_XR, (SimpleGraph.mem_partitionMixedNeighbors G).mpr ⟨hPz, hPzA, hmix⟩⟩⟩
            exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Pz, hPz_RR, hzPz⟩)))
          · -- `A` and `Pz` are homogeneous and share the edge `y - z`, hence complete!
            have hcomplete : ∀ u ∈ A, G.Adj u z := by
              intro u huA
              by_contra hnot
              exact hmix (SimpleGraph.isMixedPair_iff.mpr
                ⟨⟨y, Finset.mem_coe.mpr hyA, z, Finset.mem_coe.mpr hzPz, hyz⟩,
                  ⟨u, Finset.mem_coe.mpr huA, z, Finset.mem_coe.mpr hzPz, hnot⟩⟩)
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨A, hA_XR⟩, Finset.mem_attach _ _, ?_⟩)))
            exact mem_closedNeighborFinset.mpr (Or.inr (hcomplete (rep A hA_XR) (hrep_mem A hA_XR)))
  -- Sum the four weight bounds: `2 + k + k^2 + k = k^2 + 2 k + 2`!
  have hXR_card : 𝒳_R.card ≤ k := hdeg_le X hXP
  have hw_XR : ∑ z ∈ 𝒳_R.biUnion id, w z ≤ (k : ℝ) := by
    calc ∑ z ∈ 𝒳_R.biUnion id, w z
        ≤ ∑ A ∈ 𝒳_R, ∑ z ∈ A, w z := sum_biUnion_le_sum_sum _ _ hw.1
      _ ≤ ∑ _A ∈ 𝒳_R, (1 : ℝ) := Finset.sum_le_sum fun A hA ↦
          hlight A ((SimpleGraph.mem_partitionMixedNeighbors G).mp hA).1
            ((SimpleGraph.mem_partitionMixedNeighbors G).mp hA).2.1
      _ = (𝒳_R.card : ℝ) := by simp
      _ ≤ (k : ℝ) := by exact_mod_cast hXR_card
  have hw_XRR : ∑ z ∈ 𝒳_RR.biUnion id, w z ≤ (k : ℝ) ^ 2 := by
    have hXRR_card : 𝒳_RR.card ≤ k * k := by
      calc 𝒳_RR.card
          ≤ (𝒳_R.biUnion fun A ↦ G.partitionMixedNeighbors P A).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
        _ ≤ ∑ A ∈ 𝒳_R, (G.partitionMixedNeighbors P A).card := Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ 𝒳_R, k := Finset.sum_le_sum fun A hA ↦
            hdeg_le A ((SimpleGraph.mem_partitionMixedNeighbors G).mp hA).1
        _ = 𝒳_R.card * k := by simp
        _ ≤ k * k := Nat.mul_le_mul_right k hXR_card
    calc ∑ z ∈ 𝒳_RR.biUnion id, w z
        ≤ ∑ A ∈ 𝒳_RR, ∑ z ∈ A, w z := sum_biUnion_le_sum_sum _ _ hw.1
      _ ≤ ∑ _A ∈ 𝒳_RR, (1 : ℝ) := Finset.sum_le_sum fun A hA ↦ by
          have hAX : A ≠ X := (Finset.mem_erase.mp hA).1
          obtain ⟨B, _, hAB⟩ := Finset.mem_biUnion.mp (Finset.mem_erase.mp hA).2
          exact hlight A ((SimpleGraph.mem_partitionMixedNeighbors G).mp hAB).1 hAX
      _ = (𝒳_RR.card : ℝ) := by simp
      _ ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast hXRR_card
      _ = (k : ℝ) ^ 2 := by push_cast; ring
  have hw_XRB : ∑ z ∈ X_RB_cov, w z ≤ (k : ℝ) := by
    calc ∑ z ∈ X_RB_cov, w z
        ≤ ∑ A ∈ 𝒳_R.attach, ∑ z ∈ closedNeighborFinset G (rep A.1 A.2), w z :=
          sum_biUnion_le_sum_sum _ _ hw.1
      _ ≤ ∑ _A ∈ 𝒳_R.attach, (1 : ℝ) := Finset.sum_le_sum fun A _ ↦ hw.2.2 (rep A.1 A.2)
      _ = (𝒳_R.card : ℝ) := by simp
      _ ≤ (k : ℝ) := by exact_mod_cast hXR_card
  calc ∑ y ∈ metricBallFinset G x 2, w y
      ≤ ∑ y ∈ X ∪ (𝒳_R.biUnion id ∪ (𝒳_RR.biUnion id ∪ X_RB_cov)), w y :=
        sum_le_sum_of_subset_nonneg hcov hw.1
    _ ≤ (∑ y ∈ X, w y) + ∑ y ∈ 𝒳_R.biUnion id ∪ (𝒳_RR.biUnion id ∪ X_RB_cov), w y :=
        sum_union_le_add _ _ hw.1
    _ ≤ (∑ y ∈ X, w y) + ((∑ y ∈ 𝒳_R.biUnion id, w y) +
        ∑ y ∈ 𝒳_RR.biUnion id ∪ X_RB_cov, w y) :=
        add_le_add le_rfl (sum_union_le_add _ _ hw.1)
    _ ≤ (∑ y ∈ X, w y) + ((∑ y ∈ 𝒳_R.biUnion id, w y) +
        ((∑ y ∈ 𝒳_RR.biUnion id, w y) + ∑ y ∈ X_RB_cov, w y)) :=
        add_le_add le_rfl (add_le_add le_rfl (sum_union_le_add _ _ hw.1))
    _ ≤ 2 + ((k : ℝ) + ((k : ℝ) ^ 2 + (k : ℝ))) := by linarith
    _ = (k : ℝ) ^ 2 + 2 * (k : ℝ) + 2 := by ring

end TwinWidthBall

/-! ### 5. Greedy Rounding, Theorem 3.3, Corollary 3.4, and Corollary 3.5 -/

section GreedyRounding

variable {V : Type*}

/-- Greedy distance-`2` independent set rounding procedure (`main.tex:485-486`):
iteratively selects a positive-weight vertex minimizing `w(\Ball_G^2(x))` and zeroes out
`w` on `\Ball_G^2(x)`. -/
noncomputable def greedyDist2IndepSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) : Finset V := by
  classical
  exact if h : (Finset.univ.filter fun v : V ↦ 0 < w v).Nonempty then
    let x := (Finset.exists_min_image (Finset.univ.filter fun v : V ↦ 0 < w v)
      (fun v ↦ ∑ y ∈ metricBallFinset G v 2, w y) h).choose
    let w' : V → ℝ := fun v ↦ if v ∈ metricBallFinset G x 2 then 0 else w v
    insert x (greedyDist2IndepSet G w')
  else ∅
termination_by (Finset.univ.filter fun v : V ↦ 0 < w v).card
decreasing_by
  classical
  have hxmem : x ∈ Finset.univ.filter fun v : V ↦ 0 < w v :=
    (Finset.exists_min_image (Finset.univ.filter fun v : V ↦ 0 < w v)
      (fun v ↦ ∑ y ∈ metricBallFinset G v 2, w y) h).choose_spec.1
  have hsub : (Finset.univ.filter fun v : V ↦ 0 < w' v) ⊆
      (Finset.univ.filter fun v : V ↦ 0 < w v).erase x := by
    intro v hv
    have hvpos : 0 < w' v := (Finset.mem_filter.mp hv).2
    have hvnot : v ∉ metricBallFinset G x 2 := by
      intro hmem; simp only [w', hmem, ↓reduceDIte] at hvpos; linarith
    have hvx : v ≠ x := fun hEq ↦ hvnot (hEq ▸ self_mem_metricBallFinset G x 2)
    have hvw : 0 < w v := by simpa only [w', hvnot, ↓reduceDIte] using hvpos
    exact Finset.mem_erase.mpr ⟨hvx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hxmem)

/-- Functional induction principle for `greedyDist2IndepSet G w`. -/
private theorem greedyDist2IndepSet_ind [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : (V → ℝ) → Finset V → Prop)
    (hbase : ∀ w : V → ℝ, ¬ (Finset.univ.filter fun v : V ↦ 0 < w v).Nonempty → P w ∅)
    (hstep : ∀ (w : V → ℝ) (x : V),
      0 < w x →
      (∀ y : V, 0 < w y → ∑ z ∈ metricBallFinset G x 2, w z ≤ ∑ z ∈ metricBallFinset G y 2, w z) →
      let w' : V → ℝ := fun v ↦ if v ∈ metricBallFinset G x 2 then 0 else w v
      P w' (greedyDist2IndepSet G w') → P w (insert x (greedyDist2IndepSet G w'))) :
    ∀ w : V → ℝ, P w (greedyDist2IndepSet G w) := by
  classical
  intro w
  induction hn : (Finset.univ.filter fun v : V ↦ 0 < w v).card using Nat.strong_induction_on
    generalizing w with
  | ind m ih =>
    rw [greedyDist2IndepSet]
    split_ifs with h
    · set x := (Finset.exists_min_image (Finset.univ.filter fun v : V ↦ 0 < w v)
        (fun v ↦ ∑ y ∈ metricBallFinset G v 2, w y) h).choose
      have hxspec := (Finset.exists_min_image (Finset.univ.filter fun v : V ↦ 0 < w v)
        (fun v ↦ ∑ y ∈ metricBallFinset G v 2, w y) h).choose_spec
      let w' : V → ℝ := fun v ↦ if v ∈ metricBallFinset G x 2 then 0 else w v
      have hlt : (Finset.univ.filter fun v : V ↦ 0 < w' v).card < m := by
        rw [← hn]
        have hsub : (Finset.univ.filter fun v : V ↦ 0 < w' v) ⊆
            (Finset.univ.filter fun v : V ↦ 0 < w v).erase x := by
          intro v hv
          have hvpos := (Finset.mem_filter.mp hv).2
          have hvnot : v ∉ metricBallFinset G x 2 := by
            intro hm; simp only [w', hm, ↓reduceIte] at hvpos; linarith
          exact Finset.mem_erase.mpr ⟨fun heq ↦ hvnot (heq ▸ self_mem_metricBallFinset G x 2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa only [w', hvnot, ↓reduceIte] using hvpos⟩⟩
        exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hxspec.1)
      exact hstep w x (Finset.mem_filter.mp hxspec.1).2
        (fun y hy ↦ hxspec.2 y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)) (ih _ hlt w' rfl)
    · exact hbase w h

/-- Every vertex selected by `greedyDist2IndepSet G w` has strictly positive weight `w v > 0`. -/
theorem greedyDist2IndepSet_pos_weight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) : ∀ v ∈ greedyDist2IndepSet G w, 0 < w v :=
  greedyDist2IndepSet_ind G (fun w I ↦ ∀ v ∈ I, 0 < w v)
    (fun _ _ _ hv ↦ absurd hv (Finset.notMem_empty _))
    (fun w x hwx _ ih v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hwx
      · have hpos' := ih v hv'
        by_cases hball : v ∈ metricBallFinset G x 2
        · simp only [hball, ↓reduceIte] at hpos'; linarith
        · simpa only [hball, ↓reduceIte] using hpos') w

/-- `greedyDist2IndepSet G w` always outputs a valid distance-`2` independent set
(`main.tex:488`). -/
theorem greedyDist2IndepSet_isDist2IndepSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) : IsDist2IndepSet G (greedyDist2IndepSet G w : Set V) :=
  greedyDist2IndepSet_ind G (fun _ I ↦ IsDist2IndepSet G (I : Set V))
    (fun _ _ ↦ by simp)
    (fun w x _ _ hind ↦ by
      let w' : V → ℝ := fun v ↦ if v ∈ metricBallFinset G x 2 then 0 else w v
      intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
      · exact absurd rfl huv
      · have hvpos' := greedyDist2IndepSet_pos_weight G w' v hv'
        have hvnot : v ∉ metricBallFinset G u 2 := by
          intro hm; simp only [w', hm, ↓reduceIte] at hvpos'; linarith
        by_contra hle; push Not at hle
        exact hvnot (mem_metricBallFinset.mpr hle)
      · have hupos' := greedyDist2IndepSet_pos_weight G w' u hu'
        have hunot : u ∉ metricBallFinset G v 2 := by
          intro hm; simp only [w', hm, ↓reduceIte] at hupos'; linarith
        by_contra hle; push Not at hle
        exact hunot (mem_metricBallFinset.mpr (G.edist_comm (u := u) (v := v) ▸ hle))
      · exact hind hu' hv' huv) w

/-- Greedy rounding guarantee (`main.tex:489`): if every nonzero fractional `2`-independence weight
function `w'` on `G` has a positive-weight vertex whose radius-`2` ball has weight `≤ B`, then
`∑ v, w v ≤ B · |greedyDist2IndepSet G w|` for every fractional `2`-independence weight `w`. -/
theorem sum_le_mul_card_greedyDist2IndepSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {B : ℝ}
    (hball : ∀ w' : V → ℝ, IsFracDist2Indep G w' → (∃ v : V, 0 < w' v) →
      ∃ x : V, 0 < w' x ∧ ∑ y ∈ metricBallFinset G x 2, w' y ≤ B)
    {w : V → ℝ} (hw : IsFracDist2Indep G w) :
    ∑ v : V, w v ≤ B * ((greedyDist2IndepSet G w).card : ℝ) :=
  greedyDist2IndepSet_ind G (fun w I ↦ IsFracDist2Indep G w → ∑ v : V, w v ≤ B * (I.card : ℝ))
    (fun w h hw ↦ by
      have h0 : ∀ v : V, w v = 0 := fun v ↦ le_antisymm (by
        by_contra hlt; push Not at hlt
        exact h ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩) (hw.1 v)
      simp [h0])
    (fun w x hwx hmin ih hw ↦ by
      let w' : V → ℝ := fun v ↦ if v ∈ metricBallFinset G x 2 then 0 else w v
      have hw' : IsFracDist2Indep G w' := by
        refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun u ↦ ?_⟩
        · dsimp only [w']; split_ifs
          · exact le_rfl
          · exact hw.1 v
        · dsimp only [w']; split_ifs
          · exact zero_le_one
          · exact hw.2.1 v
        · calc ∑ y ∈ closedNeighborFinset G u, w' y
              ≤ ∑ y ∈ closedNeighborFinset G u, w y := Finset.sum_le_sum fun y _ ↦ by
                  dsimp only [w']; split_ifs
                  · exact hw.1 y
                  · exact le_rfl
            _ ≤ 1 := hw.2.2 u
      have hx_not_mem : x ∉ greedyDist2IndepSet G w' := by
        intro hmem
        have hpos' := greedyDist2IndepSet_pos_weight G w' x hmem
        simp only [w', self_mem_metricBallFinset G x 2, ↓reduceIte] at hpos'
        linarith
      obtain ⟨x₀, hx₀pos, hx₀le⟩ := hball w hw ⟨x, hwx⟩
      have hx_min : ∑ y ∈ metricBallFinset G x 2, w y ≤ B := (hmin x₀ hx₀pos).trans hx₀le
      have hsplit_sum : ∑ v : V, w v = (∑ y ∈ metricBallFinset G x 2, w y) + ∑ v : V, w' v := by
        have hsum_w' : ∑ v : V, w' v = ∑ v ∈ (metricBallFinset G x 2)ᶜ, w v := by
          calc ∑ v : V, w' v
              = ∑ v ∈ Finset.univ, if v ∈ metricBallFinset G x 2 then (0 : ℝ) else w v := rfl
            _ = ∑ v ∈ Finset.univ.filter (fun v ↦ v ∉ metricBallFinset G x 2), w v := by
                rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
            _ = ∑ v ∈ (metricBallFinset G x 2)ᶜ, w v := by
                congr 1; ext v; simp
        rw [hsum_w', Finset.sum_add_sum_compl]
      have hind := ih hw'
      rw [Finset.card_insert_of_notMem hx_not_mem, Nat.cast_add, Nat.cast_one]
      linarith) w hw

/-- **Theorem 3.3** (`thm:miis_approx`, combinatorial & LP-rounding form, `main.tex:475-477`):
for every finite graph `G` with `\mw_2(G) ≤ k₂`, `\mw_3(G) ≤ k₃`, and duality of order `d`,
the greedy rounding of an optimal fractional `2`-independence weight yields a distance-`2`
independent set `I` with
`\alpha_2^*(G) ≤ \min(6 k₂ d^2, 8 k₃) · |I| ≤ \min(6 k₂ d^2, 8 k₃) · \alpha_2(G)`.
(The polynomial-time Turing-machine realization is proved in `PolyTimeApprox.lean`.) -/
theorem miis_integrality_gap_mergeWidth [Fintype V] {G : SimpleGraph V} {k₂ k₃ d : ℕ}
    (hk₂ : mergeWidth G 2 ≤ k₂) (hk₃ : mergeWidth G 3 ≤ k₃) (hD : HasDualityOrder G d) :
    ∃ I : Finset V, IsDist2IndepSet G (I : Set V) ∧
      fracDist2IndepNum G ≤ min (6 * (k₂ : ℝ) * (d : ℝ) ^ 2) (8 * (k₃ : ℝ)) * (I.card : ℝ) ∧
      fracDist2IndepNum G ≤
        min (6 * (k₂ : ℝ) * (d : ℝ) ^ 2) (8 * (k₃ : ℝ)) * (dist2IndepNum G : ℝ) := by
  classical
  obtain ⟨w, hw, hwopt⟩ := exists_opt_fracDist2Indep G
  let B := min (6 * (k₂ : ℝ) * (d : ℝ) ^ 2) (8 * (k₃ : ℝ))
  have hball : ∀ w' : V → ℝ, IsFracDist2Indep G w' → (∃ v : V, 0 < w' v) →
      ∃ x : V, 0 < w' x ∧ ∑ y ∈ metricBallFinset G x 2, w' y ≤ B := by
    intro w' hw' hpos
    by_cases hle : 6 * (k₂ : ℝ) * (d : ℝ) ^ 2 ≤ 8 * (k₃ : ℝ)
    · obtain ⟨x, hxpos, hxle⟩ := exists_pos_ball_two_weight_le_of_mergeWidth_two hk₂ hD hw' hpos
      exact ⟨x, hxpos, hxle.trans (le_min le_rfl hle)⟩
    · obtain ⟨x, hxpos, hxle⟩ := exists_ball_two_weight_le_of_mergeWidth_three hk₃ hw' hpos
      exact ⟨x, hxpos, hxle.trans (le_min (le_of_not_ge hle) le_rfl)⟩
  let I := greedyDist2IndepSet G w
  have hI : IsDist2IndepSet G (I : Set V) := greedyDist2IndepSet_isDist2IndepSet G w
  have h1 : fracDist2IndepNum G ≤ B * (I.card : ℝ) := by
    rw [← hwopt]
    exact sum_le_mul_card_greedyDist2IndepSet hball hw
  have hB0 : 0 ≤ B := le_min (by positivity) (by positivity)
  have h2 : fracDist2IndepNum G ≤ B * (dist2IndepNum G : ℝ) :=
    h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_dist2IndepNum hI) hB0)
  exact ⟨I, hI, h1, h2⟩

/-- Radius-2-only specialization of Theorem 3.3 using `\mw_2(G) ≤ k` and duality `d`. -/
theorem fracDist2IndepNum_le_of_mergeWidth_two [Fintype V] {G : SimpleGraph V} {k d : ℕ}
    (hk : mergeWidth G 2 ≤ k) (hD : HasDualityOrder G d) :
    fracDist2IndepNum G ≤ 6 * (k : ℝ) * (d : ℝ) ^ 2 * (dist2IndepNum G : ℝ) := by
  classical
  obtain ⟨w, hw, hwopt⟩ := exists_opt_fracDist2Indep G
  have h1 : fracDist2IndepNum G ≤
      6 * (k : ℝ) * (d : ℝ) ^ 2 * ((greedyDist2IndepSet G w).card : ℝ) := by
    rw [← hwopt]
    exact sum_le_mul_card_greedyDist2IndepSet
      (fun w' hw' hpos ↦ exists_pos_ball_two_weight_le_of_mergeWidth_two hk hD hw' hpos) hw
  have hI := greedyDist2IndepSet_isDist2IndepSet G w
  exact h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_dist2IndepNum hI)
    (by positivity))

/-- **Corollary 3.4** (`main.tex:497-499`):
for every finite graph `G` with `\mw_2(G) ≤ k` and duality of order `d`,
`\gamma(G) ≤ 215040 · k^2 · d^2 · \alpha_2(G) = O(k^2 d^2 · \alpha_2(G))`. -/
theorem dominationNum_le_dist2IndepNum_of_mergeWidth_two [Finite V] {G : SimpleGraph V}
    {k d : ℕ} (hk : mergeWidth G 2 ≤ k) (hD : HasDualityOrder G d) :
    (dominationNum G : ℝ) ≤ 215040 * (k : ℝ) ^ 2 * (d : ℝ) ^ 2 * (dist2IndepNum G : ℝ) := by
  have := Fintype.ofFinite V
  have h1 := dominationNum_le_of_mergeWidth_two hk
  have h2 := fracDist2IndepNum_le_of_mergeWidth_two hk hD
  rw [fracDomNum_eq_fracDist2IndepNum] at h1
  calc (dominationNum G : ℝ)
      ≤ 35840 * (k : ℝ) * fracDist2IndepNum G := h1
    _ ≤ 35840 * (k : ℝ) * (6 * (k : ℝ) * (d : ℝ) ^ 2 * (dist2IndepNum G : ℝ)) := by gcongr
    _ = 215040 * (k : ℝ) ^ 2 * (d : ℝ) ^ 2 * (dist2IndepNum G : ℝ) := by ring

/-- **Corollary 3.5** (LP-rounding & integrality-gap form, `main.tex:508-509`):
for every finite graph `G` with `G.twinWidth ≤ k`, greedy rounding produces a distance-`2`
independent set `I` with
`\alpha_2^*(G) ≤ (k^2 + 2 k + 2) · |I| ≤ (k^2 + 2 k + 2) · \alpha_2(G)`.
(The polynomial-time Turing-machine realization without a contraction sequence is proved in
`MIISApprox.lean`.) -/
theorem miis_integrality_gap_twinWidth [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.twinWidth ≤ k) :
    ∃ I : Finset V, IsDist2IndepSet G (I : Set V) ∧
      fracDist2IndepNum G ≤ ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 2) * (I.card : ℝ) ∧
      fracDist2IndepNum G ≤ ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 2) * (dist2IndepNum G : ℝ) := by
  classical
  obtain ⟨w, hw, hwopt⟩ := exists_opt_fracDist2Indep G
  let I := greedyDist2IndepSet G w
  have hI : IsDist2IndepSet G (I : Set V) := greedyDist2IndepSet_isDist2IndepSet G w
  have h1 : fracDist2IndepNum G ≤ ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 2) * (I.card : ℝ) := by
    rw [← hwopt]
    exact sum_le_mul_card_greedyDist2IndepSet
      (fun w' hw' hpos ↦ exists_ball_two_weight_le_of_twinWidth hG hw' hpos) hw
  have h2 : fracDist2IndepNum G ≤ ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 2) * (dist2IndepNum G : ℝ) :=
    h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_dist2IndepNum hI)
      (by positivity))
  exact ⟨I, hI, h1, h2⟩

end GreedyRounding

/-! ### 6. Non-Vacuity and Formalization Note Witnesses -/

section Witnesses

/-- Formalization Note witness (`main.tex:461`, Lemma 3.2): the identically-zero fractional
`2`-independence weight function `w ≡ 0` satisfies `IsFracDist2Indep G w` on any graph yet admits
no vertex `x` with `w(x) > 0`; hence Lemma 3.2 requires a nonzero weight function. -/
theorem not_exists_pos_of_zero_fracDist2Indep {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsFracDist2Indep G (fun _ ↦ 0) ∧ ¬ ∃ x : V, (0 : ℝ) < (fun _ ↦ (0 : ℝ)) x :=
  ⟨isFracDist2Indep_zero G, by simp⟩

/-- Formalization Note witness (`main.tex:346`, Theorem 2.3): at `m = 0`, any nonempty graph has
`\pi_G(0) = 1`, whereas `k · 2^{k+2} · 0 = 0`; hence `1 ≤ m` is required. -/
theorem neighborhoodComplexity_zero_gt_mul_zero {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    k * 2 ^ (k + 2) * 0 < neighborhoodComplexity G 0 := by
  rw [neighborhoodComplexity_zero]
  omega

/-- Non-degenerate joint-hypothesis non-vacuity witness on `pathGraph 4` (`P_4`):
`P_4` is a nontrivial connected graph (`4` vertices, `3` edges, not empty/complete) with
`twinWidth = 1`, `degeneracy = 1`, `mergeWidth (pathGraph 4) 1 ≤ 3`,
`mergeWidth (pathGraph 4) 2 ≤ 4`, `mergeWidth (pathGraph 4) 3 ≤ 4`,
`HasDualityOrder (pathGraph 4) (80 * vcDim (pathGraph 4) + 40)`,
a nonzero fractional `2`-independence weight, and `2 ≤ dist2IndepNum (pathGraph 4)`. -/
theorem nonvacuity_witness_pathGraph_four :
    (pathGraph 4) ≠ ⊥ ∧
    (pathGraph 4).twinWidth = 1 ∧
    (pathGraph 4).degeneracy = 1 ∧
    mergeWidth (pathGraph 4) 1 ≤ 3 ∧
    mergeWidth (pathGraph 4) 2 ≤ 4 ∧
    mergeWidth (pathGraph 4) 3 ≤ 4 ∧
    HasDualityOrder (pathGraph 4) (80 * vcDim (pathGraph 4) + 40) ∧
    (∃ w : Fin 4 → ℝ, IsFracDist2Indep (pathGraph 4) w ∧ ∃ v, 0 < w v) ∧
    2 ≤ dist2IndepNum (pathGraph 4) := by
  have hne_bot : pathGraph 4 ≠ ⊥ := by
    intro h
    have hadj : (pathGraph 4).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp [pathGraph_adj]
    rw [h] at hadj
    exact hadj
  have htww : (pathGraph 4).twinWidth = 1 := SimpleGraph.twinWidth_pathGraph_four
  have hdeg : (pathGraph 4).degeneracy = 1 :=
    (SimpleGraph.degeneracy_witness_pathGraph_four).2.1
  have hmw1 : mergeWidth (pathGraph 4) 1 ≤ 3 := by
    have := mergeWidth_one_le_degeneracy_add_two (pathGraph 4)
    omega
  have hmw2 : mergeWidth (pathGraph 4) 2 ≤ 4 :=
    mergeWidth_le_iff.mpr (hasMergeWidthLe_card (pathGraph 4) 2)
  have hmw3 : mergeWidth (pathGraph 4) 3 ≤ 4 :=
    mergeWidth_le_iff.mpr (hasMergeWidthLe_card (pathGraph 4) 3)
  have hdual := hasDualityOrder_of_vcDim (pathGraph 4)
  have hdist03 : (2 : ℕ∞) < (pathGraph 4).edist ⟨0, by omega⟩ ⟨3, by omega⟩ := by
    by_contra hle
    push Not at hle
    rcases mem_metricBallFinset_two_iff.mp (mem_metricBallFinset.mpr hle) with h0 | h1 | ⟨u, hu1,
      hu2⟩
    · simp at h0
    · simp [pathGraph_adj] at h1
    · simp only [pathGraph_adj] at hu1 hu2
      omega
  have hI : IsDist2IndepSet (pathGraph 4) (({⟨0, by omega⟩, ⟨3,
    by omega⟩} : Finset (Fin 4)) : Set _) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hdist03
    · rw [SimpleGraph.edist_comm]; exact hdist03
    · exact absurd rfl hab
  have halpha : 2 ≤ dist2IndepNum (pathGraph 4) := by
    have hcard : ({⟨0, by omega⟩, ⟨3, by omega⟩} : Finset (Fin 4)).card = 2 := by decide
    exact hcard ▸ card_le_dist2IndepNum hI
  have hw : ∃ w : Fin 4 → ℝ, IsFracDist2Indep (pathGraph 4) w ∧ ∃ v, 0 < w v := by
    refine ⟨fun v ↦ if v = ⟨0, by omega⟩ then 1 else 0, ?_, ⟨⟨0, by omega⟩, by simp⟩⟩
    refine ⟨fun v ↦ by dsimp only; split_ifs <;> norm_num,
      fun v ↦ by dsimp only; split_ifs <;> norm_num, fun x ↦ ?_⟩
    calc ∑ y ∈ closedNeighborFinset (pathGraph 4) x, (if y = ⟨0, by omega⟩ then (1 : ℝ) else 0)
        ≤ ∑ y : Fin 4, (if y = ⟨0, by omega⟩ then (1 : ℝ) else 0) :=
          sum_le_sum_of_subset_nonneg (Finset.subset_univ _) (fun _ ↦ by split_ifs <;> norm_num)
      _ = 1 := by simp
  exact ⟨hne_bot, htww, hdeg, hmw1, hmw2, hmw3, hdual, hw, halpha⟩

end Witnesses

end Papers.arxiv_2606_31369
