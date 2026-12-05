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

import Mathlib.Tactic.Linarith

/-!
# Merge Sequences and Radius-`r` Merge-Width

Formalizes merge sequences, homogeneity modulo a set of resolved pairs, radius-`r` width,
radius-`r` merge-width `\mw_r(G)` (Definition 2.1, `main.tex:306-316`), maximal-chain
refinement (`main.tex:320-322`), radius monotonicity, and hereditary monotonicity under induced
subgraphs from Maël Dumas, *"Constant-factor approximation of maximum distance-2 independent set
in graphs of bounded merge-width"* (`arXiv:2606.31369`, Section 2).
-/

public section

namespace Papers.arxiv_2606_31369

open Finset SimpleGraph

section MergeWidth

variable {V W : Type*}

/-- Restriction `\P \restriction_S = \{P \cap S \mid P \in \P\} \setminus \{\emptyset\}`
(`main.tex:297`). -/
def partitionRestriction [DecidableEq V] (P : Finset (Finset V)) (S : Finset V) :
    Finset (Finset V) :=
  (P.image fun A ↦ A ∩ S).filter Finset.Nonempty

/-- Membership characterization of `partitionRestriction`. -/
theorem mem_partitionRestriction [DecidableEq V] {P : Finset (Finset V)} {S T : Finset V} :
    T ∈ partitionRestriction P S ↔ T.Nonempty ∧ ∃ A ∈ P, A ∩ S = T := by
  simp [partitionRestriction, and_comm]

/-- For a pairwise-disjoint family `P`, the size of `P \restriction_S` equals the number of parts
of `P` intersecting `S`. -/
theorem card_partitionRestriction_eq_card_filter [DecidableEq V] {P : Finset (Finset V)}
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) (S : Finset V) :
    (partitionRestriction P S).card = (P.filter fun A ↦ (A ∩ S).Nonempty).card := by
  symm
  refine Finset.card_bij (fun A _ ↦ A ∩ S) ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter] at hA
    exact mem_partitionRestriction.mpr ⟨hA.2, A, hA.1, rfl⟩
  · intro A hA B hB hEq
    rw [Finset.mem_filter] at hA hB
    by_contra hne
    obtain ⟨x, hx⟩ := hA.2
    have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
    have hxB : x ∈ B := (Finset.mem_inter.mp (hEq ▸ hx)).1
    exact Finset.disjoint_left.mp (hdisj hA.1 hB.1 hne) hxA hxB
  · intro T hT
    obtain ⟨hTne, A, hAP, rfl⟩ := mem_partitionRestriction.mp hT
    exact ⟨A, Finset.mem_filter.mpr ⟨hAP, hTne⟩, rfl⟩

/-- Monotonicity of `|P \restriction_S|` in the set `S`. -/
theorem card_partitionRestriction_mono_set [DecidableEq V] {P : Finset (Finset V)}
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) :
    (partitionRestriction P S₁).card ≤ (partitionRestriction P S₂).card := by
  rw [card_partitionRestriction_eq_card_filter hdisj,
    card_partitionRestriction_eq_card_filter hdisj]
  refine Finset.card_le_card fun A hA ↦ ?_
  rw [Finset.mem_filter] at hA ⊢
  obtain ⟨x, hx⟩ := hA.2
  exact ⟨hA.1, ⟨x, Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hx).1, hS (Finset.mem_inter.mp hx).2⟩⟩⟩

/-- A partition `P` refines `Q` (`P \preccurlyeq Q`) if every part of `P` is contained in some
part of `Q`. -/
@[expose] def PartitionRefines (P Q : Finset (Finset V)) : Prop :=
  ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B

/-- Reflexivity of `PartitionRefines`. -/
theorem partitionRefines_refl (P : Finset (Finset V)) : PartitionRefines P P :=
  fun A hA ↦ ⟨A, hA, Finset.Subset.rfl⟩

/-- Transitivity of `PartitionRefines`. -/
theorem PartitionRefines.trans {P Q R : Finset (Finset V)}
    (hPQ : PartitionRefines P Q) (hQR : PartitionRefines Q R) : PartitionRefines P R := by
  intro A hA
  obtain ⟨B, hB, hAB⟩ := hPQ A hA
  obtain ⟨C, hC, hBC⟩ := hQR B hB
  exact ⟨C, hC, hAB.trans hBC⟩

/-- If `P` refines `Q` and both are partitions of `Finset.univ`, then `|Q \restriction_S| ≤
|P \restriction_S|`. -/
theorem card_partitionRestriction_le_of_refines [Fintype V] [DecidableEq V]
    {P Q : Finset (Finset V)} (hP : IsFinsetPartition P) (hQ : IsFinsetPartition Q)
    (hPQ : PartitionRefines P Q) (S : Finset V) :
    (partitionRestriction Q S).card ≤ (partitionRestriction P S).card := by
  rw [card_partitionRestriction_eq_card_filter hQ.2.1,
    card_partitionRestriction_eq_card_filter hP.2.1]
  have hex : ∀ B ∈ Q.filter (fun B ↦ (B ∩ S).Nonempty),
      ∃ A ∈ P.filter (fun A ↦ (A ∩ S).Nonempty), A ⊆ B := by
    intro B hB
    rw [Finset.mem_filter] at hB
    obtain ⟨x, hx⟩ := hB.2
    have hxU : x ∈ P.biUnion id := hP.2.2.symm ▸ Finset.mem_univ x
    obtain ⟨A, hAP, hxA⟩ := Finset.mem_biUnion.mp hxU
    obtain ⟨B', hB'Q, hAB'⟩ := hPQ A hAP
    have hBB' : B' = B := by
      by_contra hne
      exact Finset.disjoint_left.mp (hQ.2.1 hB'Q hB.1 hne) (hAB' hxA) (Finset.mem_inter.mp hx).1
    subst hBB'
    exact ⟨A, Finset.mem_filter.mpr ⟨hAP, ⟨x, Finset.mem_inter.mpr
      ⟨hxA, (Finset.mem_inter.mp hx).2⟩⟩⟩, hAB'⟩
  classical
  choose f hfmem hfsub using hex
  refine Finset.card_le_card_of_injOn (fun B ↦ if h : B ∈ Q.filter (fun B ↦ (B ∩ S).Nonempty)
    then f B h else ∅) ?_ ?_
  · intro B hB
    have hB' : B ∈ Q.filter (fun B ↦ (B ∩ S).Nonempty) := Finset.mem_coe.mp hB
    simp only [Finset.mem_coe, hB', ↓reduceDIte]
    exact hfmem B hB'
  · intro B₁ hB₁ B₂ hB₂ hEq
    have hB₁' : B₁ ∈ Q.filter (fun B ↦ (B ∩ S).Nonempty) := Finset.mem_coe.mp hB₁
    have hB₂' : B₂ ∈ Q.filter (fun B ↦ (B ∩ S).Nonempty) := Finset.mem_coe.mp hB₂
    simp only [hB₁', hB₂', ↓reduceDIte] at hEq
    have hA1 := hfmem B₁ hB₁'
    rw [Finset.mem_filter] at hA1
    obtain ⟨x, hx⟩ := hA1.2
    have hxB₁ : x ∈ B₁ := hfsub B₁ hB₁' (Finset.mem_inter.mp hx).1
    have hxB₂ : x ∈ B₂ := hfsub B₂ hB₂' (hEq ▸ (Finset.mem_inter.mp hx).1)
    by_contra hne
    exact Finset.disjoint_left.mp (hQ.2.1 (Finset.mem_filter.mp hB₁').1
      (Finset.mem_filter.mp hB₂').1 hne) hxB₁ hxB₂

/-- A partition `P` is homogeneous modulo `R` in `G` (`main.tex:302`): for any parts `A, B ∈ P`,
all unresolved pairs `a b ∈ A B \ R` have the same adjacency in `G`. -/
@[expose] def IsHomogeneousMod (G : SimpleGraph V) (P : Finset (Finset V)) (R : SimpleGraph V) :
    Prop :=
  ∀ A ∈ P, ∀ B ∈ P, ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B,
    a ≠ b → a' ≠ b' → ¬ R.Adj a b → ¬ R.Adj a' b' → (G.Adj a b ↔ G.Adj a' b')

/-- Monotonicity of homogeneity under adding resolved pairs `R₁ ≤ R₂`. -/
theorem IsHomogeneousMod.mono_rel {G : SimpleGraph V} {P : Finset (Finset V)}
    {R₁ R₂ : SimpleGraph V} (h : IsHomogeneousMod G P R₁) (hR : R₁ ≤ R₂) :
    IsHomogeneousMod G P R₂ :=
  fun A hA B hB a ha b hb a' ha' b' hb' hab ha'b' hnab hna'b' ↦
    h A hA B hB a ha b hb a' ha' b' hb' hab ha'b'
      (fun h1 ↦ hnab (hR h1)) (fun h1 ↦ hna'b' (hR h1))

/-- Monotonicity of homogeneity under partition refinement `P ≼ Q`. -/
theorem IsHomogeneousMod.of_refines {G : SimpleGraph V} {P Q : Finset (Finset V)}
    {R : SimpleGraph V} (hQ : IsHomogeneousMod G Q R) (hPQ : PartitionRefines P Q) :
    IsHomogeneousMod G P R := by
  intro A hA B hB a ha b hb a' ha' b' hb' hab ha'b' hnab hna'b'
  obtain ⟨A', hA', hAA'⟩ := hPQ A hA
  obtain ⟨B', hB', hBB'⟩ := hPQ B hB
  exact hQ A' hA' B' hB' a (hAA' ha) b (hBB' hb) a' (hAA' ha') b' (hBB' hb')
    hab ha'b' hnab hna'b'

/-- The singleton partition `{{v} | v ∈ V}`. -/
def singletonPartition [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.image fun v : V ↦ ({v} : Finset V)

/-- Membership characterization of `singletonPartition`. -/
theorem mem_singletonPartition [Fintype V] [DecidableEq V] {X : Finset V} :
    X ∈ (singletonPartition (V := V)) ↔ ∃ v : V, X = {v} := by
  simp [singletonPartition, eq_comm]

/-- Cardinality of `singletonPartition`. -/
theorem card_singletonPartition [Fintype V] [DecidableEq V] :
    (singletonPartition (V := V)).card = Fintype.card V := by
  rw [singletonPartition, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_univ]

/-- The coarsest partition of `V`: `{Finset.univ}` when `V` is nonempty, `∅` when empty. -/
noncomputable def coarsePartition [Fintype V] : Finset (Finset V) := by
  classical exact if (Finset.univ : Finset V).Nonempty then {Finset.univ} else ∅

/-- On a nonempty finite type, `coarsePartition = {Finset.univ}`. -/
theorem coarsePartition_eq_singleton [Fintype V] [Nonempty V] :
    coarsePartition (V := V) = {Finset.univ} := by
  classical
  simp [coarsePartition, Finset.univ_nonempty]

/-- `singletonPartition` is a valid finset partition. -/
theorem isFinsetPartition_singletonPartition [Fintype V] [DecidableEq V] :
    IsFinsetPartition (singletonPartition (V := V)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hX
    exact Finset.singleton_nonempty v
  · intro X hX Y hY hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hY
    have huv : u ≠ v := fun h ↦ hne (congrArg _ h)
    exact Finset.disjoint_singleton.mpr huv
  · ext v
    simp [singletonPartition]

/-- `coarsePartition` is a valid finset partition. -/
theorem isFinsetPartition_coarsePartition [Fintype V] [DecidableEq V] :
    IsFinsetPartition (coarsePartition (V := V)) := by
  classical
  by_cases hne : (Finset.univ : Finset V).Nonempty
  · simp only [coarsePartition, hne, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · intro X hX; rw [Finset.mem_singleton.mp hX]; exact hne
    · intro X hX Y hY hne'; exact absurd ((Finset.mem_singleton.mp hX).trans
        (Finset.mem_singleton.mp hY).symm) hne'
    · simp
  · simp only [coarsePartition, hne, ↓reduceIte]
    have hempty : (Finset.univ : Finset V) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨by simp, by simp, by simp [hempty]⟩

/-- The singleton partition is homogeneous modulo `⊥` in every graph. -/
theorem isHomogeneousMod_singletonPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsHomogeneousMod G (singletonPartition (V := V)) ⊥ := by
  intro A hA B hB a ha b hb a' ha' b' hb' _ _ _ _
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hB
  rw [Finset.mem_singleton] at ha hb ha' hb'
  subst ha; subst hb; subst ha'; subst hb'
  rfl

/-- Every partition is homogeneous modulo `⊤` (all pairs resolved). -/
theorem isHomogeneousMod_top (G : SimpleGraph V) (P : Finset (Finset V)) :
    IsHomogeneousMod G P ⊤ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hab _ hnab _
  exact absurd hab hnab

/-- Radius-`r` width of a pair `(P, R)`: `\max_{v \in V} |P \restriction_{\Ball_R^r(v)}|`
(`main.tex:304`). -/
noncomputable def pairRadiusWidth [Fintype V] [DecidableEq V] (P : Finset (Finset V))
    (R : SimpleGraph V) (r : ℕ) : ℕ :=
  Finset.univ.sup fun v : V ↦ (partitionRestriction P (metricBallFinset R v r)).card

/-- Upper-bound characterization of `pairRadiusWidth`. -/
theorem pairRadiusWidth_le_iff [Fintype V] [DecidableEq V] {P : Finset (Finset V)}
    {R : SimpleGraph V} {r k : ℕ} :
    pairRadiusWidth P R r ≤ k ↔
      ∀ v : V, (partitionRestriction P (metricBallFinset R v r)).card ≤ k := by
  simp [pairRadiusWidth]

/-- `pairRadiusWidth` is monotone in radius `r`. -/
theorem pairRadiusWidth_mono_radius [Fintype V] [DecidableEq V] {P : Finset (Finset V)}
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) (R : SimpleGraph V)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : pairRadiusWidth P R r₁ ≤ pairRadiusWidth P R r₂ := by
  rw [pairRadiusWidth_le_iff]
  intro v
  exact (card_partitionRestriction_mono_set hdisj (metricBallFinset_mono R v hr)).trans
    (Finset.le_sup (f := fun u ↦ (partitionRestriction P (metricBallFinset R u r₂)).card)
      (Finset.mem_univ v))

/-- `pairRadiusWidth` is antitone in coarsening partitions. -/
theorem pairRadiusWidth_anti_partition [Fintype V] [DecidableEq V] {P Q : Finset (Finset V)}
    (hP : IsFinsetPartition P) (hQ : IsFinsetPartition Q) (hPQ : PartitionRefines P Q)
    (R : SimpleGraph V) (r : ℕ) : pairRadiusWidth Q R r ≤ pairRadiusWidth P R r := by
  rw [pairRadiusWidth_le_iff]
  intro v
  exact (card_partitionRestriction_le_of_refines hP hQ hPQ _).trans
    (Finset.le_sup (f := fun u ↦ (partitionRestriction P (metricBallFinset R u r)).card)
      (Finset.mem_univ v))

/-- On a nonempty graph, any partition of `V` has `pairRadiusWidth ≥ 1`. -/
theorem one_le_pairRadiusWidth [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Finset (Finset V)} (hP : IsFinsetPartition P) (R : SimpleGraph V) (r : ℕ) :
    1 ≤ pairRadiusWidth P R r := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hvU : v ∈ P.biUnion id := hP.2.2.symm ▸ Finset.mem_univ v
  obtain ⟨A, hAP, hvA⟩ := Finset.mem_biUnion.mp hvU
  have hmem : A ∩ metricBallFinset R v r ∈ partitionRestriction P (metricBallFinset R v r) :=
    mem_partitionRestriction.mpr ⟨⟨v, Finset.mem_inter.mpr ⟨hvA, self_mem_metricBallFinset R v r⟩⟩,
      A, hAP, rfl⟩
  exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, hmem⟩)).trans
    (Finset.le_sup (f := fun u ↦ (partitionRestriction P (metricBallFinset R u r)).card)
      (Finset.mem_univ v))

/-- A merge sequence `(P_1, R_1), ..., (P_m, R_m)` for `G` (Definition 2.1, `main.tex:306-312`). -/
@[expose] def IsMergeSeq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (seq : List (Finset (Finset V) × SimpleGraph V)) : Prop :=
  ∃ hne : seq ≠ [],
    (seq.head hne).1 = singletonPartition ∧
    (seq.getLast hne).1 = coarsePartition ∧
    (∀ x ∈ seq, IsFinsetPartition x.1 ∧ IsHomogeneousMod G x.1 x.2) ∧
    (∀ i (hi : i + 1 < seq.length),
      PartitionRefines seq[i].1 seq[i + 1].1 ∧ seq[i].2 ≤ seq[i + 1].2)

/-- Radius-`r` width of a merge sequence (`main.tex:313-314`):
`\max_{1 \le t < m} \mathrm{width}_r(\P_t, R_{t+1})`, and `\mathrm{width}_r(\P_1, R_1)` in the
degenerate length-`1` case (which equals `1` on a 1-vertex graph and `0` on the empty graph). -/
noncomputable def mergeSeqRadiusWidth [Fintype V] [DecidableEq V]
    (seq : List (Finset (Finset V) × SimpleGraph V)) (r : ℕ) : ℕ :=
  if h1 : seq.length = 1 then
    pairRadiusWidth seq[0].1 seq[0].2 r
  else
    (Finset.range (seq.length - 1)).sup fun t ↦
      if ht : t + 1 < seq.length then pairRadiusWidth seq[t].1 seq[t + 1].2 r else 0

/-- Characterization of `mergeSeqRadiusWidth seq r ≤ k` for sequences of length `≥ 2`. -/
theorem mergeSeqRadiusWidth_le_iff_of_two_le [Fintype V] [DecidableEq V]
    {seq : List (Finset (Finset V) × SimpleGraph V)} (h2 : 2 ≤ seq.length) {r k : ℕ} :
    mergeSeqRadiusWidth seq r ≤ k ↔
      ∀ t (ht : t + 1 < seq.length), pairRadiusWidth seq[t].1 seq[t + 1].2 r ≤ k := by
  have hne1 : seq.length ≠ 1 := by omega
  simp only [mergeSeqRadiusWidth, hne1, ↓reduceDIte, Finset.sup_le_iff, Finset.mem_range]
  constructor
  · intro h t ht
    have ht' : t < seq.length - 1 := by omega
    simpa [ht] using h t ht'
  · intro h t ht
    have ht' : t + 1 < seq.length := by omega
    simpa [ht'] using h t ht'

/-- Every merge sequence of a nonempty graph has radius-`r` width at least `1`. -/
theorem one_le_mergeSeqRadiusWidth [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    {seq : List (Finset (Finset V) × SimpleGraph V)} (hseq : IsMergeSeq G seq) (r : ℕ) :
    1 ≤ mergeSeqRadiusWidth seq r := by
  obtain ⟨hne, _, _, hall, _⟩ := hseq
  have hpos : 0 < seq.length := List.length_pos_of_ne_nil hne
  by_cases h1 : seq.length = 1
  · simp only [mergeSeqRadiusWidth, h1, ↓reduceDIte]
    exact one_le_pairRadiusWidth (hall seq[0] (List.getElem_mem hpos)).1 seq[0].2 r
  · have h0 : 0 ∈ Finset.range (seq.length - 1) := Finset.mem_range.mpr (by omega)
    have h01 : 0 + 1 < seq.length := by omega
    simp only [mergeSeqRadiusWidth, h1, ↓reduceDIte]
    calc 1 ≤ pairRadiusWidth seq[0].1 seq[1].2 r :=
          one_le_pairRadiusWidth (hall seq[0] (List.getElem_mem hpos)).1 seq[1].2 r
      _ = (if ht : 0 + 1 < seq.length then pairRadiusWidth seq[0].1 seq[0 + 1].2 r else 0) := by
          simp [h01]
      _ ≤ _ := Finset.le_sup (f := fun t ↦ if ht : t + 1 < seq.length
          then pairRadiusWidth seq[t].1 seq[t + 1].2 r else 0) h0

/-- A graph `G` has radius-`r` merge-width at most `k`. -/
def HasMergeWidthLe (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∃ (_ : Fintype V) (_ : DecidableEq V) (seq : List (Finset (Finset V) × SimpleGraph V)),
    IsMergeSeq G seq ∧ mergeSeqRadiusWidth seq r ≤ k

/-- Independence of `HasMergeWidthLe` from the choice of `Fintype` and `DecidableEq` instances. -/
theorem hasMergeWidthLe_iff [instF₀ : Fintype V] [instD₀ : DecidableEq V] {G : SimpleGraph V}
    {r k : ℕ} :
    HasMergeWidthLe G r k ↔
      ∃ seq : List (Finset (Finset V) × SimpleGraph V),
        IsMergeSeq G seq ∧ mergeSeqRadiusWidth seq r ≤ k := by
  constructor
  · rintro ⟨instF, instD, seq, hseq, hw⟩
    have hF : instF = instF₀ := Subsingleton.elim _ _
    have hD : instD = instD₀ := Subsingleton.elim _ _
    subst hF; subst hD
    exact ⟨seq, hseq, hw⟩
  · rintro ⟨seq, hseq, hw⟩
    exact ⟨instF₀, instD₀, seq, hseq, hw⟩

/-- Every finite graph has a trivial merge sequence of width at most `|V|`. -/
theorem hasMergeWidthLe_card [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    HasMergeWidthLe G r (Fintype.card V) := by
  classical
  rw [hasMergeWidthLe_iff]
  let seq : List (Finset (Finset V) × SimpleGraph V) :=
    [(singletonPartition, ⊥), (coarsePartition, ⊤)]
  refine ⟨seq, ?_, ?_⟩
  · refine ⟨by simp [seq], rfl, rfl, ?_, ?_⟩
    · intro x hx
      simp only [seq, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨isFinsetPartition_singletonPartition, isHomogeneousMod_singletonPartition G⟩
      · exact ⟨isFinsetPartition_coarsePartition, isHomogeneousMod_top G _⟩
    · intro i hi
      simp only [seq, List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨?_, bot_le⟩
      intro A hA
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
      have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
      exact ⟨Finset.univ, by simp [seq, coarsePartition, hne], Finset.subset_univ _⟩
  · rw [mergeSeqRadiusWidth_le_iff_of_two_le (by simp [seq])]
    intro t ht
    simp only [seq, List.length_cons, List.length_nil] at ht
    have ht0 : t = 0 := by omega
    subst ht0
    rw [pairRadiusWidth_le_iff]
    intro v
    simp only [seq, List.getElem_cons_zero]
    rw [card_partitionRestriction_eq_card_filter isFinsetPartition_singletonPartition.2.1]
    calc ((singletonPartition (V := V)).filter _).card
        ≤ (singletonPartition (V := V)).card := Finset.card_filter_le _ _
      _ ≤ Fintype.card V := by
        simpa [singletonPartition] using (Finset.card_image_le (s := (Finset.univ : Finset V))
          (f := fun u : V ↦ ({u} : Finset V)))

/-- The radius-`r` merge-width `\mw_r(G)` of a finite simple graph (Definition 2.1,
`main.tex:315`). -/
noncomputable def mergeWidth (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | HasMergeWidthLe G r k}

/-- `mergeWidth G r ≤ k ↔ HasMergeWidthLe G r k` on finite graphs. -/
theorem mergeWidth_le_iff [Finite V] {G : SimpleGraph V} {r k : ℕ} :
    mergeWidth G r ≤ k ↔ HasMergeWidthLe G r k := by
  have := Fintype.ofFinite V
  rw [mergeWidth]
  constructor
  · intro h
    have hmem : HasMergeWidthLe G r (sInf {k : ℕ | HasMergeWidthLe G r k}) :=
      Nat.sInf_mem (s := {k : ℕ | HasMergeWidthLe G r k})
        ⟨Fintype.card V, hasMergeWidthLe_card G r⟩
    rcases hmem with ⟨instF, instD, seq, hseq, hw⟩
    exact ⟨instF, instD, seq, hseq, hw.trans h⟩
  · intro h
    exact Nat.sInf_le (s := {k : ℕ | HasMergeWidthLe G r k}) h

/-- Radius-`r` merge-width is monotone in `r`. -/
theorem mergeWidth_mono_radius [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    mergeWidth G r₁ ≤ mergeWidth G r₂ := by
  have := Fintype.ofFinite V
  classical
  rw [mergeWidth_le_iff, hasMergeWidthLe_iff]
  obtain ⟨seq, hseq, hw⟩ :=
    hasMergeWidthLe_iff.mp (mergeWidth_le_iff.mp (le_refl (mergeWidth G r₂)))
  refine ⟨seq, hseq, le_trans ?_ hw⟩
  obtain ⟨hne, _, _, hall, _⟩ := hseq
  by_cases h1 : seq.length = 1
  · simp only [mergeSeqRadiusWidth, h1, ↓reduceDIte]
    exact pairRadiusWidth_mono_radius
      (hall seq[0] (List.getElem_mem (by omega))).1.2.1 seq[0].2 hr
  · simp only [mergeSeqRadiusWidth, h1, ↓reduceDIte]
    refine Finset.sup_le fun t ht ↦ ?_
    have ht1 : t + 1 < seq.length := by rw [Finset.mem_range] at ht; omega
    simp only [ht1, ↓reduceDIte]
    exact (pairRadiusWidth_mono_radius
      (hall seq[t] (List.getElem_mem (by omega))).1.2.1 seq[t + 1].2 hr).trans
      (by
        have := Finset.le_sup (f := fun s ↦ if hs : s + 1 < seq.length
          then pairRadiusWidth seq[s].1 seq[s + 1].2 r₂ else 0) ht
        simpa [ht1] using this)

/-- Every nonempty finite graph has `1 ≤ mergeWidth G r`. -/
theorem one_le_mergeWidth [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℕ) :
    1 ≤ mergeWidth G r := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨seq, hseq, hw⟩ :=
    hasMergeWidthLe_iff.mp (mergeWidth_le_iff.mp (le_refl (mergeWidth G r)))
  exact (one_le_mergeSeqRadiusWidth hseq r).trans hw

/-- A maximal-chain merge sequence (`main.tex:320`): every consecutive transition merges exactly
two parts (using `SimpleGraph.IsContractionStep` from `TwinWidth`). -/
@[expose] def IsMaximalMergeSeq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (seq : List (Finset (Finset V) × SimpleGraph V)) : Prop :=
  IsMergeSeq G seq ∧
    ∀ i (hi : i + 1 < seq.length), IsContractionStep seq[i].1 seq[i + 1].1

/-- Helper: if `P` properly refines `Q`, there exist two distinct parts `X, Y ∈ P` contained in the
same part of `Q`. -/
private theorem exists_merge_pair_of_refines_ne [Fintype V] [DecidableEq V]
    {P Q : Finset (Finset V)} (hP : IsFinsetPartition P) (hQ : IsFinsetPartition Q)
    (hPQ : PartitionRefines P Q) (hne : P ≠ Q) :
    ∃ X ∈ P, ∃ Y ∈ P, X ≠ Y ∧
      PartitionRefines (insert (X ∪ Y) ((P.erase X).erase Y)) Q := by
  by_contra hall
  push Not at hall
  have hsub : P ⊆ Q := by
    intro X hXP
    obtain ⟨B, hBQ, hXB⟩ := hPQ X hXP
    have hBX : B ⊆ X := by
      intro y hyB
      have hyU : y ∈ P.biUnion id := hP.2.2.symm ▸ Finset.mem_univ y
      obtain ⟨Y, hYP, hyY⟩ := Finset.mem_biUnion.mp hyU
      obtain ⟨B', hB'Q, hYB'⟩ := hPQ Y hYP
      have hB'B : B' = B := by
        by_contra hneB
        exact Finset.disjoint_left.mp (hQ.2.1 hB'Q hBQ hneB) (hYB' hyY) hyB
      rw [hB'B] at hYB'
      by_cases hXY : X = Y
      · exact hXY ▸ hyY
      · exfalso
        have href : PartitionRefines (insert (X ∪ Y) ((P.erase X).erase Y)) Q := by
          intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact ⟨B, hBQ, Finset.union_subset hXB hYB'⟩
          · exact hPQ C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC'))
        exact hall X hXP Y hYP hXY href
    exact Finset.Subset.antisymm hXB hBX ▸ hBQ
  have hQsub : Q ⊆ P := by
    intro B hBQ
    obtain ⟨x, hxB⟩ := hQ.1 B hBQ
    have hxU : x ∈ P.biUnion id := hP.2.2.symm ▸ Finset.mem_univ x
    obtain ⟨X, hXP, hxX⟩ := Finset.mem_biUnion.mp hxU
    have hXQ : X ∈ Q := hsub hXP
    have hXB : X = B := by
      by_contra hne'
      exact Finset.disjoint_left.mp (hQ.2.1 hXQ hBQ hne') hxX hxB
    exact hXB ▸ hXP
  exact hne (Finset.Subset.antisymm hsub hQsub)

/-- Helper: given `P ≼ Q` with `Q` homogeneous modulo `R`, build a contraction chain from `P` to `Q`
whose every step stays homogeneous modulo `R`. -/
private theorem exists_contraction_bridge [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P Q : Finset (Finset V)} {R : SimpleGraph V} (hP : IsFinsetPartition P)
    (hQ : IsFinsetPartition Q) (hPQ : PartitionRefines P Q) (hQR : IsHomogeneousMod G Q R) :
    ∃ mid : List (Finset (Finset V)),
      ∃ hne : mid ≠ [],
        mid.head hne = P ∧
        mid.getLast hne = Q ∧
        (∀ A ∈ mid, IsFinsetPartition A ∧ PartitionRefines P A ∧ PartitionRefines A Q ∧
          IsHomogeneousMod G A R) ∧
        (∀ i (hi : i + 1 < mid.length), IsContractionStep mid[i] mid[i + 1]) := by
  classical
  induction hn : P.card using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    by_cases hEq : P = Q
    · subst hEq
      exact ⟨[P], by simp, rfl, rfl,
        fun A hA ↦ by
          rw [List.mem_singleton.mp hA]
          exact ⟨hP, partitionRefines_refl P, partitionRefines_refl P, hQR⟩,
        fun i hi ↦ by simp at hi⟩
    · obtain ⟨X, hXP, Y, hYP, hXY, href'⟩ := exists_merge_pair_of_refines_ne hP hQ hPQ hEq
      let P' := insert (X ∪ Y) ((P.erase X).erase Y)
      have hstep : IsContractionStep P P' := by
        refine ⟨X, hXP, Y, hYP, hXY, fun Z ↦ ?_⟩
        simp only [P', Finset.mem_insert, Finset.mem_erase]
        tauto
      obtain ⟨hP', hcard'⟩ := hP.of_isContractionStep hstep
      have hPP' : PartitionRefines P P' := by
        intro A hA
        by_cases hAX : A = X
        · rw [hAX]; exact ⟨X ∪ Y, Finset.mem_insert_self _ _, Finset.subset_union_left⟩
        · by_cases hAY : A = Y
          · rw [hAY]; exact ⟨X ∪ Y, Finset.mem_insert_self _ _, Finset.subset_union_right⟩
          · exact ⟨A, Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hAY, Finset.mem_erase.mpr ⟨hAX, hA⟩⟩), Finset.Subset.rfl⟩
      have hlt : P'.card < m := by omega
      obtain ⟨rest, hrest_ne, hrest_hd, hrest_last, hrest_all, hrest_steps⟩ :=
        ih P'.card hlt hP' href' rfl
      refine ⟨P :: rest, by simp, rfl, ?_, ?_, ?_⟩
      · rw [List.getLast_cons hrest_ne]
        exact hrest_last
      · intro A hA
        rcases List.mem_cons.mp hA with hAP | hA'
        · rw [hAP]; exact ⟨hP, partitionRefines_refl P, hPQ, hQR.of_refines hPQ⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hrest_all A hA'
          exact ⟨h1, hPP'.trans h2, h3, h4⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          rw [← List.head_eq_getElem_zero hrest_ne, hrest_hd]
          exact hstep
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hrest_steps j (by simp at hi; omega)

/-- Pass 1 of maximal-chain refinement: drop duplicate consecutive partitions `(P_{i+1}, R_{i+1})`
when `P_i = P_{i+1}` (`main.tex:322`). -/
private theorem exists_strict_mergeSeq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {seq : List (Finset (Finset V) × SimpleGraph V)} (hseq : IsMergeSeq G seq) (r : ℕ) :
    ∃ seq' : List (Finset (Finset V) × SimpleGraph V),
      IsMergeSeq G seq' ∧
      mergeSeqRadiusWidth seq' r ≤ mergeSeqRadiusWidth seq r ∧
      ∀ i (hi : i + 1 < seq'.length), seq'[i].1 ≠ seq'[i + 1].1 := by
  classical
  induction hn : seq.length using Nat.strong_induction_on generalizing seq with
  | ind m ih =>
    by_cases hdup : ∃ i, ∃ hi : i + 1 < seq.length, seq[i].1 = seq[i + 1].1
    · obtain ⟨i, hi, hEq⟩ := hdup
      let seq₁ := seq.eraseIdx (i + 1)
      have hlen₁ : seq₁.length = seq.length - 1 := by
        simp [seq₁, List.length_eraseIdx, hi]
      have hlen₁_lt : seq₁.length < m := by omega
      have hne₁ : seq₁ ≠ [] := by
        intro hemp; rw [hemp] at hlen₁; simp at hlen₁; omega
      obtain ⟨hne, hhd, hlast, hall, htrans⟩ := hseq
      have hget : ∀ j (hj : j < seq₁.length),
          seq₁[j] = if h : j < i + 1 then seq[j]'(by omega) else seq[j + 1]'(by omega) := by
        intro j hj
        simp only [seq₁, List.getElem_eraseIdx]
      have hseq₁ : IsMergeSeq G seq₁ := by
        refine ⟨hne₁, ?_, ?_, ?_, ?_⟩
        · rw [List.head_eq_getElem_zero hne₁, hget 0 (by omega)]
          have h0 : 0 < i + 1 := Nat.succ_pos i
          simp only [h0, ↓reduceDIte]
          rw [← List.head_eq_getElem_zero hne]
          exact hhd
        · rw [List.getLast_eq_getElem hne₁, hget (seq₁.length - 1) (by omega)]
          by_cases hlast_eq : i + 1 = seq.length - 1
          · have hlt' : seq₁.length - 1 < i + 1 := by omega
            simp only [hlt', ↓reduceDIte]
            have idx_eq : seq₁.length - 1 = i := by omega
            simp only [idx_eq, hEq]
            have idx2 : i + 1 = seq.length - 1 := hlast_eq
            simpa [idx2, List.getLast_eq_getElem hne] using hlast
          · have hge' : ¬ seq₁.length - 1 < i + 1 := by omega
            simp only [hge', ↓reduceDIte]
            have idx_eq : seq₁.length - 1 + 1 = seq.length - 1 := by omega
            simpa [idx_eq, List.getLast_eq_getElem hne] using hlast
        · intro x hx
          exact hall x (List.mem_of_mem_eraseIdx hx)
        · intro j hj
          rw [hget j (by omega), hget (j + 1) (by omega)]
          by_cases hj1 : j + 1 < i + 1
          · have hj0 : j < i + 1 := by omega
            simp only [hj0, hj1, ↓reduceDIte]
            exact htrans j (by omega)
          · by_cases hj0 : j < i + 1
            · have hji : j = i := by omega
              subst hji
              simp only [hj0, hj1, ↓reduceDIte]
              have ht1 := htrans j (by omega)
              have ht2 := htrans (j + 1) (by omega)
              exact ⟨ht1.1.trans ht2.1, ht1.2.trans ht2.2⟩
            · simp only [hj0, hj1, ↓reduceDIte]
              exact htrans (j + 1) (by omega)
      have hw₁ : mergeSeqRadiusWidth seq₁ r ≤ mergeSeqRadiusWidth seq r := by
        have h2seq : 2 ≤ seq.length := by omega
        by_cases h1 : seq₁.length = 1
        · simp only [mergeSeqRadiusWidth, h1, ↓reduceDIte]
          have hseq2 : seq.length = 2 := by omega
          have hi0 : i = 0 := by omega
          subst hi0
          have h0eq : seq₁[0]'(by omega) = seq[0]'(by omega) := by
            rw [hget 0 (by omega)]; simp
          rw [h0eq]
          have hw0 : pairRadiusWidth seq[0].1 seq[1].2 r ≤ mergeSeqRadiusWidth seq r :=
            (mergeSeqRadiusWidth_le_iff_of_two_le h2seq).mp le_rfl 0 (by omega)
          have hR01 : seq[0].2 ≤ seq[1].2 := (htrans 0 (by omega)).2
          have hP0 := (hall seq[0] (List.getElem_mem (by omega))).1
          refine (pairRadiusWidth_le_iff.mpr fun v ↦ ?_).trans hw0
          exact (card_partitionRestriction_mono_set hP0.2.1
            (metricBallFinset_mono_graph hR01 v r)).trans
            (pairRadiusWidth_le_iff.mp le_rfl v)
        · have h2seq₁ : 2 ≤ seq₁.length := by omega
          rw [mergeSeqRadiusWidth_le_iff_of_two_le h2seq₁]
          intro j hj
          rw [hget j (by omega), hget (j + 1) (by omega)]
          have hw_all := (mergeSeqRadiusWidth_le_iff_of_two_le
            (r := r) (k := mergeSeqRadiusWidth seq r) h2seq).mp le_rfl
          by_cases hj1 : j + 1 < i + 1
          · have hj0 : j < i + 1 := by omega
            simp only [hj0, hj1, ↓reduceDIte]
            exact hw_all j (by omega)
          · by_cases hj0 : j < i + 1
            · have hji : j = i := by omega
              subst hji
              simp only [hj0, hj1, ↓reduceDIte, hEq]
              exact hw_all (j + 1) (by omega)
            · simp only [hj0, hj1, ↓reduceDIte]
              exact hw_all (j + 1) (by omega)
      obtain ⟨seq', hseq', hw', hstrict'⟩ := ih seq₁.length hlen₁_lt hseq₁ rfl
      exact ⟨seq', hseq', hw'.trans hw₁, hstrict'⟩
    · push Not at hdup
      exact ⟨seq, hseq, le_rfl, hdup⟩

/-- Every merge sequence can be transformed into a maximal-chain merge sequence without increasing
its radius-`r` width (`main.tex:320-322`). -/
theorem exists_isMaximalMergeSeq_of_isMergeSeq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {seq : List (Finset (Finset V) × SimpleGraph V)} (hseq : IsMergeSeq G seq) (r : ℕ) :
    ∃ seq' : List (Finset (Finset V) × SimpleGraph V),
      IsMaximalMergeSeq G seq' ∧ mergeSeqRadiusWidth seq' r ≤ mergeSeqRadiusWidth seq r := by
  classical
  obtain ⟨seq0, hseq0, hw0, hstrict0⟩ := exists_strict_mergeSeq hseq r
  suffices hexp : ∀ (L : List (Finset (Finset V) × SimpleGraph V)) (hne : L ≠ []) (k : ℕ),
      (∀ x ∈ L, IsFinsetPartition x.1 ∧ IsHomogeneousMod G x.1 x.2) →
      (∀ i (hi : i + 1 < L.length),
        L[i].1 ≠ L[i + 1].1 ∧ PartitionRefines L[i].1 L[i + 1].1 ∧ L[i].2 ≤ L[i + 1].2 ∧
        pairRadiusWidth L[i].1 L[i + 1].2 r ≤ k) →
      (∀ hlen : L.length = 1, pairRadiusWidth (L[0]'(by omega)).1 (L[0]'(by omega)).2 r ≤ k) →
      ∃ L' : List (Finset (Finset V) × SimpleGraph V),
        ∃ hne' : L' ≠ [],
          L'.head hne' = L.head hne ∧
          L'.getLast hne' = L.getLast hne ∧
          (∀ x ∈ L', IsFinsetPartition x.1 ∧ IsHomogeneousMod G x.1 x.2) ∧
          (∀ i (hi : i + 1 < L'.length),
            IsContractionStep L'[i].1 L'[i + 1].1 ∧ L'[i].2 ≤ L'[i + 1].2 ∧
            pairRadiusWidth L'[i].1 L'[i + 1].2 r ≤ k) ∧
          (∀ hlen : L'.length = 1,
            pairRadiusWidth (L'[0]'(by omega)).1 (L'[0]'(by omega)).2 r ≤ k) by
    obtain ⟨hne0, hhd0, hlast0, hall0, htrans0⟩ := hseq0
    let k := mergeSeqRadiusWidth seq0 r
    have htr0 : ∀ i (hi : i + 1 < seq0.length),
        seq0[i].1 ≠ seq0[i + 1].1 ∧ PartitionRefines seq0[i].1 seq0[i + 1].1 ∧
        seq0[i].2 ≤ seq0[i + 1].2 ∧ pairRadiusWidth seq0[i].1 seq0[i + 1].2 r ≤ k := by
      intro i hi
      have h2 : 2 ≤ seq0.length := by omega
      exact ⟨hstrict0 i hi, (htrans0 i hi).1, (htrans0 i hi).2,
        (mergeSeqRadiusWidth_le_iff_of_two_le h2).mp le_rfl i hi⟩
    have h10 : ∀ hlen : seq0.length = 1,
        pairRadiusWidth (seq0[0]'(by omega)).1 (seq0[0]'(by omega)).2 r ≤ k := by
      intro hlen1; simp [k, mergeSeqRadiusWidth, hlen1]
    obtain ⟨L', hne', hhd', hlast', hall', hsteps', h1'⟩ := hexp seq0 hne0 k hall0 htr0 h10
    refine ⟨L', ⟨⟨hne', by rw [hhd', hhd0], by rw [hlast', hlast0], hall', fun i hi ↦ ?_⟩,
      fun i hi ↦ (hsteps' i hi).1⟩, ?_⟩
    · refine ⟨?_, (hsteps' i hi).2.1⟩
      obtain ⟨X, _, Y, _, _, hEq⟩ := (hsteps' i hi).1
      intro A hA
      by_cases hAX : A = X
      · rw [hAX]
        exact ⟨X ∪ Y, (hEq _).mpr (Or.inl rfl), Finset.subset_union_left⟩
      · by_cases hAY : A = Y
        · rw [hAY]
          exact ⟨X ∪ Y, (hEq _).mpr (Or.inl rfl), Finset.subset_union_right⟩
        · exact ⟨A, (hEq _).mpr (Or.inr ⟨hA, hAX, hAY⟩), Finset.Subset.rfl⟩
    · refine le_trans ?_ hw0
      by_cases hlen1 : L'.length = 1
      · simp only [mergeSeqRadiusWidth, hlen1, ↓reduceDIte]
        exact h1' hlen1
      · have hpos : 0 < L'.length := List.length_pos_of_ne_nil hne'
        have h2 : 2 ≤ L'.length := by omega
        rw [mergeSeqRadiusWidth_le_iff_of_two_le h2]
        exact fun i hi ↦ (hsteps' i hi).2.2
  intro L
  induction L with
  | nil => intro hne; exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil =>
      intro _ k hall _ h1
      exact ⟨[a], by simp, rfl, rfl, hall, fun i hi ↦ by simp at hi, h1⟩
    | cons b rest =>
      intro _ k hall htr _
      have hall_tl : ∀ x ∈ b :: rest, IsFinsetPartition x.1 ∧ IsHomogeneousMod G x.1 x.2 :=
        fun x hx ↦ hall x (List.mem_cons_of_mem a hx)
      have htr_tl : ∀ i (hi : i + 1 < (b :: rest).length),
          (b :: rest)[i].1 ≠ (b :: rest)[i + 1].1 ∧
          PartitionRefines (b :: rest)[i].1 (b :: rest)[i + 1].1 ∧
          (b :: rest)[i].2 ≤ (b :: rest)[i + 1].2 ∧
          pairRadiusWidth (b :: rest)[i].1 (b :: rest)[i + 1].2 r ≤ k :=
        fun i hi ↦ htr (i + 1) (by simp at hi ⊢; omega)
      have h1_tl : (b :: rest).length = 1 →
          pairRadiusWidth (b :: rest)[0].1 (b :: rest)[0].2 r ≤ k := by
        intro _
        have hab := htr 0 (by simp)
        have hPa := (hall a (List.mem_cons_self ..)).1
        have hPb := (hall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
        exact (pairRadiusWidth_anti_partition hPa hPb hab.2.1 b.2 r).trans hab.2.2.2
      obtain ⟨T, hTne, hThd, hTlast, hTall, hTsteps, _⟩ :=
        ih (by simp) k hall_tl htr_tl h1_tl
      have hab := htr 0 (by simp)
      have hPa := (hall a (List.mem_cons_self ..)).1
      have hHa := (hall a (List.mem_cons_self ..)).2
      have hPb := (hall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
      have hHb := (hall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
      obtain ⟨mid, hmid_ne, hmid_hd, hmid_last, hmid_all, hmid_steps⟩ :=
        exists_contraction_bridge hPa hPb hab.2.1 hHb
      cases mid with
      | nil => exact absurd rfl hmid_ne
      | cons m0 mrest =>
        have hm0 : m0 = a.1 := hmid_hd
        subst hm0
        cases mrest with
        | nil =>
          exact absurd (show a.1 = b.1 from hmid_last) hab.1
        | cons m1 mrest' =>
          let pref : List (Finset (Finset V) × SimpleGraph V) :=
            (a.1, a.2) :: (m1 :: mrest').dropLast.map (fun P ↦ (P, b.2))
          let L' := pref ++ T
          have hpref_ne : pref ≠ [] := by simp [pref]
          have hL'ne : L' ≠ [] := List.append_ne_nil_of_left_ne_nil hpref_ne T
          have hpref_len : pref.length = (m1 :: mrest').length := by simp [pref]
          have hmid_len : (a.1 :: m1 :: mrest').length = pref.length + 1 := by simp [pref]
          have hpref_fst : ∀ i (hi : i < pref.length),
              pref[i].1 = (a.1 :: m1 :: mrest')[i]'(by omega) := by
            intro i hi
            cases i with
            | zero => rfl
            | succ j =>
              simp only [pref, List.getElem_cons_succ, List.getElem_map, List.getElem_dropLast]
          have hpref_snd_pos : ∀ i (hi : i < pref.length), 0 < i → pref[i].2 = b.2 := by
            intro i hi hpos
            cases i with
            | zero => omega
            | succ j =>
              simp only [pref, List.getElem_cons_succ, List.getElem_map]
          have hpref_snd_le : ∀ i (hi : i < pref.length), pref[i].2 ≤ b.2 := by
            intro i hi
            cases i with
            | zero => exact hab.2.2.1
            | succ j => exact le_of_eq (hpref_snd_pos (j + 1) hi (Nat.succ_pos j))
          have hT0 : T[0]'(List.length_pos_of_ne_nil hTne) = b := by
            rw [← List.head_eq_getElem_zero hTne]; exact hThd
          have hlast_mid : (a.1 :: m1 :: mrest')[pref.length]'(by omega) = b.1 := by
            have h := List.getLast_eq_getElem hmid_ne
            rw [hmid_last] at h
            rw [h]
            congr 1
          refine ⟨L', hL'ne, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.head_append_of_ne_nil hpref_ne]; rfl
          · rw [List.getLast_append_of_ne_nil _ hTne, hTlast]; simp
          · intro x hx
            rcases List.mem_append.mp hx with hxP | hxT
            · rcases List.mem_cons.mp hxP with rfl | hxrest
              · exact ⟨hPa, hHa⟩
              · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hxrest
                have hPmem : P ∈ a.1 :: m1 :: mrest' :=
                  List.mem_cons_of_mem _ (List.dropLast_subset _ hP)
                exact ⟨(hmid_all P hPmem).1, (hmid_all P hPmem).2.2.2⟩
            · exact hTall x hxT
          · intro i hi
            by_cases hi1 : i + 1 < pref.length
            · have hi0 : i < pref.length := by omega
              rw [List.getElem_append_left hi0, List.getElem_append_left hi1,
                hpref_fst i hi0, hpref_fst (i + 1) hi1, hpref_snd_pos (i + 1) hi1 (by omega)]
              have hPmid := hmid_all (a.1 :: m1 :: mrest')[i] (List.getElem_mem (by omega))
              refine ⟨hmid_steps i (by omega), hpref_snd_le i hi0, ?_⟩
              exact (pairRadiusWidth_anti_partition hPa hPmid.1 hPmid.2.1 b.2 r).trans hab.2.2.2
            · by_cases hi0 : i < pref.length
              · have hieq : i + 1 = pref.length := by omega
                rw [List.getElem_append_left hi0, List.getElem_append_right (by omega)]
                have hsub : i + 1 - pref.length = 0 := by omega
                simp only [hsub, hT0, hpref_fst i hi0]
                have hPmid := hmid_all (a.1 :: m1 :: mrest')[i] (List.getElem_mem (by omega))
                refine ⟨?_, hpref_snd_le i hi0, ?_⟩
                · simpa [hieq, hlast_mid] using hmid_steps i (by omega)
                · exact (pairRadiusWidth_anti_partition hPa hPmid.1 hPmid.2.1 b.2 r).trans hab.2.2.2
              · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                have hsub : i + 1 - pref.length = i - pref.length + 1 := by omega
                simp only [hsub]
                exact hTsteps (i - pref.length)
                  (by simp only [L', List.length_append] at hi; omega)
          · intro hlen1
            have hposT : 0 < T.length := List.length_pos_of_ne_nil hTne
            have hposP : 0 < pref.length := List.length_pos_of_ne_nil hpref_ne
            simp only [L', List.length_append] at hlen1
            omega

/-- Radius-`r` merge-width is hereditary (closed under induced subgraphs). -/
theorem mergeWidth_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) (r : ℕ) :
    mergeWidth (G.induce S) r ≤ mergeWidth G r := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite S
  classical
  rw [mergeWidth_le_iff, hasMergeWidthLe_iff]
  obtain ⟨seq, hseq, hw⟩ :=
    hasMergeWidthLe_iff.mp (mergeWidth_le_iff.mp (le_refl (mergeWidth G r)))
  let restrictPart (P : Finset (Finset V)) : Finset (Finset S) :=
    (P.image fun A : Finset V ↦ Finset.univ.filter fun x : S ↦ (x : V) ∈ A).filter Finset.Nonempty
  let restrictSeq : List (Finset (Finset S) × SimpleGraph S) :=
    seq.map fun p ↦ (restrictPart p.1, p.2.induce S)
  have hpart : ∀ P : Finset (Finset V), IsFinsetPartition P →
      IsFinsetPartition (restrictPart P) := by
    intro P hP
    refine ⟨fun X hX ↦ (Finset.mem_filter.mp hX).2, ?_, ?_⟩
    · intro X hX Y hY hne
      obtain ⟨A, hAP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hX).1
      obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hY).1
      have hAB : A ≠ B := fun h ↦
        hne (congrArg (fun C : Finset V ↦ Finset.univ.filter fun x : S ↦ (x : V) ∈ C) h)
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
      intro x hxA hxB
      exact Finset.disjoint_left.mp (hP.2.1 hAP hBP hAB)
        (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
    · ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      have hxU : (x : V) ∈ P.biUnion id := hP.2.2.symm ▸ Finset.mem_univ (x : V)
      obtain ⟨A, hAP, hxA⟩ := Finset.mem_biUnion.mp hxU
      refine ⟨Finset.univ.filter fun y : S ↦ (y : V) ∈ A, ?_, Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, hxA⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨A, hAP, rfl⟩,
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxA⟩⟩⟩
  have hhom : ∀ P R, IsHomogeneousMod G P R →
      IsHomogeneousMod (G.induce S) (restrictPart P) (R.induce S) := by
    intro P R hH X hX Y hY a ha b hb a' ha' b' hb' hab ha'b' hnab hna'b'
    obtain ⟨A, hAP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hX).1
    obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hY).1
    exact hH A hAP B hBP a (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).2
      a' (Finset.mem_filter.mp ha').2 b' (Finset.mem_filter.mp hb').2
      (Subtype.coe_ne_coe.mpr hab) (Subtype.coe_ne_coe.mpr ha'b') hnab hna'b'
  have href : ∀ P Q, PartitionRefines P Q →
      PartitionRefines (restrictPart P) (restrictPart Q) := by
    intro P Q hPQ X hX
    obtain ⟨hXimg, hXne⟩ := Finset.mem_filter.mp hX
    obtain ⟨A, hAP, rfl⟩ := Finset.mem_image.mp hXimg
    obtain ⟨B, hBQ, hAB⟩ := hPQ A hAP
    refine ⟨Finset.univ.filter fun y : S ↦ (y : V) ∈ B, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨B, hBQ, rfl⟩, ?_⟩
      obtain ⟨x, hx⟩ := hXne
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hAB (Finset.mem_filter.mp hx).2⟩⟩
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hAB (Finset.mem_filter.mp hx).2⟩
  have hball_sub : ∀ (R : SimpleGraph V) (v : S) (w : S),
      w ∈ metricBallFinset (R.induce S) v r → (w : V) ∈ metricBallFinset R (v : V) r := by
    intro R v w hw
    rw [mem_metricBallFinset, ← SimpleGraph.mem_metricBall_iff,
      SimpleGraph.mem_metricBall_iff_exists_walk] at hw ⊢
    obtain ⟨p, hp⟩ := hw
    have hlen : (p.map (Embedding.induce S).toHom).length = p.length := Walk.length_map _ _
    exact ⟨p.map (Embedding.induce S).toHom, hlen.le.trans hp⟩
  have hwidth : ∀ (P : Finset (Finset V)) (R : SimpleGraph V), IsFinsetPartition P →
      pairRadiusWidth (restrictPart P) (R.induce S) r ≤ pairRadiusWidth P R r := by
    intro P R hP
    rw [pairRadiusWidth_le_iff]
    intro v
    rw [card_partitionRestriction_eq_card_filter (hpart P hP).2.1]
    have hPR := pairRadiusWidth_le_iff.mp (le_refl (pairRadiusWidth P R r)) (v : V)
    rw [card_partitionRestriction_eq_card_filter hP.2.1] at hPR
    refine le_trans ?_ hPR
    have hex : ∀ X ∈ (restrictPart P).filter
        (fun X ↦ (X ∩ metricBallFinset (R.induce S) v r).Nonempty),
        ∃ A ∈ P.filter (fun A ↦ (A ∩ metricBallFinset R (v : V) r).Nonempty),
          X = Finset.univ.filter fun y : S ↦ (y : V) ∈ A := by
      intro X hX
      obtain ⟨hXmem, ⟨w, hw⟩⟩ := Finset.mem_filter.mp hX
      obtain ⟨A, hAP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hXmem).1
      rw [Finset.mem_inter] at hw
      refine ⟨A, Finset.mem_filter.mpr ⟨hAP, ⟨(w : V), Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hw.1).2, hball_sub R v w hw.2⟩⟩⟩, rfl⟩
    choose f hfmem hfeq using hex
    refine Finset.card_le_card_of_injOn (fun X ↦ if h : X ∈ (restrictPart P).filter
        (fun X ↦ (X ∩ metricBallFinset (R.induce S) v r).Nonempty) then f X h else ∅) ?_ ?_
    · intro X hX
      have hX' := Finset.mem_coe.mp hX
      simp only [Finset.mem_coe, hX', ↓reduceDIte]
      exact hfmem X hX'
    · intro X₁ hX₁ X₂ hX₂ hEq
      have hX₁' := Finset.mem_coe.mp hX₁
      have hX₂' := Finset.mem_coe.mp hX₂
      simp only [hX₁', hX₂', ↓reduceDIte] at hEq
      rw [hfeq X₁ hX₁', hfeq X₂ hX₂', hEq]
  obtain ⟨hne, hhd, hlast, hall, htrans⟩ := hseq
  have hne' : restrictSeq ≠ [] := by simp [restrictSeq, hne]
  refine ⟨restrictSeq, ⟨hne', ?_, ?_, ?_, ?_⟩, le_trans ?_ hw⟩
  · rw [List.head_eq_getElem_zero hne']
    have h0 : (restrictSeq[0]'(List.length_pos_of_ne_nil hne')).1 =
        restrictPart (seq.head hne).1 := by
      simp [restrictSeq, List.head_eq_getElem_zero hne]
    rw [h0, hhd]
    ext X
    simp only [restrictPart, singletonPartition, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, ⟨v, rfl⟩, rfl⟩, ⟨x, hx⟩⟩
      have hxv : (x : V) = v := Finset.mem_singleton.mp (Finset.mem_filter.mp hx).2
      refine ⟨x, ?_⟩
      ext y
      simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, ← hxv,
        Subtype.ext_iff]
    · rintro ⟨x, rfl⟩
      refine ⟨⟨{(x : V)}, ⟨(x : V), rfl⟩, ?_⟩, Finset.singleton_nonempty x⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Subtype.ext_iff]
  · rw [List.getLast_eq_getElem hne']
    have hl : (restrictSeq[restrictSeq.length - 1]'(by simp [restrictSeq,
        List.length_pos_of_ne_nil hne])).1 = restrictPart (seq.getLast hne).1 := by
      simp [restrictSeq, List.getLast_eq_getElem hne]
    rw [hl, hlast]
    ext X
    by_cases hSne : (Finset.univ : Finset S).Nonempty
    · have ⟨s0, _⟩ := hSne
      have hVne : (Finset.univ : Finset V).Nonempty := ⟨(s0 : V), Finset.mem_univ _⟩
      simp only [restrictPart, coarsePartition, hSne, hVne, ↓reduceIte, Finset.image_singleton,
        Finset.mem_filter, Finset.mem_singleton]
      have hfilt : (Finset.univ.filter fun x : S ↦ (x : V) ∈ (Finset.univ : Finset V)) =
          Finset.univ := by simp
      rw [hfilt]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hSne⟩⟩
    · have hSemp : (Finset.univ : Finset S) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      simp only [restrictPart, coarsePartition, hSne, ↓reduceIte, Finset.notMem_empty, iff_false,
        Finset.mem_filter, not_and]
      intro hmem
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hmem
      simp [hSemp]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ⟨hpart p.1 (hall p hp).1, hhom p.1 p.2 (hall p hp).2⟩
  · intro i hi
    simp only [restrictSeq, List.length_map] at hi
    simp only [restrictSeq, List.getElem_map]
    refine ⟨href _ _ (htrans i hi).1, ?_⟩
    intro u v huv
    exact (htrans i hi).2 huv
  · by_cases h1 : seq.length = 1
    · have h1' : restrictSeq.length = 1 := by simp [restrictSeq, h1]
      simp only [mergeSeqRadiusWidth, h1, h1', ↓reduceDIte]
      simp only [restrictSeq, List.getElem_map]
      exact hwidth seq[0].1 seq[0].2 (hall seq[0] (List.getElem_mem (by omega))).1
    · simp only [mergeSeqRadiusWidth, h1, ↓reduceDIte, restrictSeq, List.length_map]
      refine Finset.sup_le fun t ht ↦ ?_
      have ht1 : t + 1 < seq.length := by rw [Finset.mem_range] at ht; omega
      simp only [ht1, ↓reduceDIte, List.getElem_map]
      exact (hwidth seq[t].1 seq[t + 1].2 (hall seq[t] (List.getElem_mem (by omega))).1).trans
        (by
          have := Finset.le_sup (f := fun s ↦ if hs : s + 1 < seq.length
            then pairRadiusWidth seq[s].1 seq[s + 1].2 r else 0) ht
          simpa [ht1] using this)

private theorem mergeWidth_le_of_iso [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (r : ℕ) : mergeWidth G r ≤ mergeWidth H r := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  rw [mergeWidth_le_iff, hasMergeWidthLe_iff]
  obtain ⟨seq, hseq, hw⟩ :=
    hasMergeWidthLe_iff.mp (mergeWidth_le_iff.mp (le_refl (mergeWidth H r)))
  let mapPart (P : Finset (Finset W)) : Finset (Finset V) :=
    P.image fun X ↦ X.image f.symm
  let mapRel (R : SimpleGraph W) : SimpleGraph V := R.comap f
  let seq' := seq.map fun p ↦ (mapPart p.1, mapRel p.2)
  have hpart : ∀ P, IsFinsetPartition P → IsFinsetPartition (mapPart P) := by
    intro P hP
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      obtain ⟨Y, hYP, rfl⟩ := Finset.mem_image.mp hX
      exact (hP.1 Y hYP).image f.symm
    · intro X hX Y hY hne
      obtain ⟨X', hX', rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨Y', hY', rfl⟩ := Finset.mem_image.mp hY
      have hne' : X' ≠ Y' := fun h ↦ hne (congrArg _ h)
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
      intro a haX haY
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp haX
      obtain ⟨b₂, hb₂, hEq⟩ := Finset.mem_image.mp haY
      have hb : b₁ = b₂ := f.symm.injective hEq.symm
      exact Finset.disjoint_left.mp (hP.2.1 hX' hY' hne') hb₁ (hb ▸ hb₂)
    · ext a
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      have hfa : f a ∈ P.biUnion id := hP.2.2.symm ▸ Finset.mem_univ (f a)
      obtain ⟨Y, hYP, hfaY⟩ := Finset.mem_biUnion.mp hfa
      exact ⟨Y.image f.symm, Finset.mem_image.mpr ⟨Y, hYP, rfl⟩,
        Finset.mem_image.mpr ⟨f a, hfaY, f.symm_apply_apply a⟩⟩
  have hhom : ∀ P R, IsHomogeneousMod H P R → IsHomogeneousMod G (mapPart P) (mapRel R) := by
    intro P R hH X hX Y hY a ha b hb a' ha' b' hb' hab ha'b' hnab hna'b'
    obtain ⟨X', hX', rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨Y', hY', rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨yb, hyb, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨xa', hxa', rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨yb', hyb', rfl⟩ := Finset.mem_image.mp hb'
    have h1 : H.Adj xa yb ↔ H.Adj xa' yb' :=
      hH X' hX' Y' hY' xa hxa yb hyb xa' hxa' yb' hyb'
        (fun h ↦ hab (congrArg _ h)) (fun h ↦ ha'b' (congrArg _ h))
        (by simpa [mapRel] using hnab) (by simpa [mapRel] using hna'b')
    simpa only [← f.symm.map_adj_iff] using h1
  have href : ∀ P Q, PartitionRefines P Q → PartitionRefines (mapPart P) (mapPart Q) := by
    intro P Q hPQ X hX
    obtain ⟨X', hX', rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨Y', hY', hXY⟩ := hPQ X' hX'
    exact ⟨Y'.image f.symm, Finset.mem_image.mpr ⟨Y', hY', rfl⟩, Finset.image_subset_image hXY⟩
  have hwidth : ∀ P R, IsFinsetPartition P →
      pairRadiusWidth (mapPart P) (mapRel R) r ≤ pairRadiusWidth P R r := by
    intro P R hP
    rw [pairRadiusWidth_le_iff]
    intro a
    rw [card_partitionRestriction_eq_card_filter (hpart P hP).2.1]
    have hPR := pairRadiusWidth_le_iff.mp (le_refl (pairRadiusWidth P R r)) (f a)
    rw [card_partitionRestriction_eq_card_filter hP.2.1] at hPR
    refine le_trans ?_ hPR
    have heq : (mapPart P).filter (fun X ↦ (X ∩ metricBallFinset (mapRel R) a r).Nonempty) =
        (P.filter (fun Y ↦ (Y ∩ metricBallFinset R (f a) r).Nonempty)).image
          (fun Y ↦ Y.image f.symm) := by
      ext X
      simp only [mapPart, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨Y, hYP, rfl⟩, ⟨u, hu⟩⟩
        rw [Finset.mem_inter] at hu
        obtain ⟨b, hbY, rfl⟩ := Finset.mem_image.mp hu.1
        refine ⟨Y, ⟨hYP, ⟨b, Finset.mem_inter.mpr ⟨hbY, ?_⟩⟩⟩, rfl⟩
        let hIso : mapRel R ≃g R :=
          { toEquiv := f.toEquiv, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
        have hd : R.edist (f a) b = (mapRel R).edist a (f.symm b) := by
          have h := hIso.edist_eq a (f.symm b)
          change R.edist (f a) (f (f.symm b)) = (mapRel R).edist a (f.symm b) at h
          rwa [f.apply_symm_apply] at h
        rw [mem_metricBallFinset] at hu ⊢
        exact hd ▸ hu.2
      · rintro ⟨Y, ⟨hYP, ⟨b, hb⟩⟩, rfl⟩
        rw [Finset.mem_inter] at hb
        refine ⟨⟨Y, hYP, rfl⟩,
          ⟨f.symm b, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨b, hb.1, rfl⟩, ?_⟩⟩⟩
        let hIso : mapRel R ≃g R :=
          { toEquiv := f.toEquiv, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
        have hd : R.edist (f a) b = (mapRel R).edist a (f.symm b) := by
          have h := hIso.edist_eq a (f.symm b)
          change R.edist (f a) (f (f.symm b)) = (mapRel R).edist a (f.symm b) at h
          rwa [f.apply_symm_apply] at h
        rw [mem_metricBallFinset] at hb ⊢
        exact hd.symm ▸ hb.2
    rw [heq]
    exact Finset.card_image_le
  obtain ⟨hne, hhd, hlast, hall, htrans⟩ := hseq
  have hne' : seq' ≠ [] := by simp [seq', hne]
  refine ⟨seq', ⟨hne', ?_, ?_, ?_, ?_⟩, le_trans ?_ hw⟩
  · rw [List.head_eq_getElem_zero hne']
    have h0 : (seq'[0]'(List.length_pos_of_ne_nil hne')).1 = mapPart (seq.head hne).1 := by
      simp [seq', List.head_eq_getElem_zero hne]
    rw [h0, hhd]
    ext X
    simp only [mapPart, singletonPartition, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨f.symm b, by simp⟩
    · rintro ⟨a, rfl⟩; exact ⟨{f a}, ⟨f a, rfl⟩, by simp⟩
  · rw [List.getLast_eq_getElem hne']
    have hl : (seq'[seq'.length - 1]'(by simp [seq', List.length_pos_of_ne_nil hne])).1 =
        mapPart (seq.getLast hne).1 := by
      simp [seq', List.getLast_eq_getElem hne]
    rw [hl, hlast]
    ext X
    by_cases hAne : (Finset.univ : Finset V).Nonempty
    · have ⟨a0, _⟩ := hAne
      have hBne : (Finset.univ : Finset W).Nonempty := ⟨f a0, Finset.mem_univ _⟩
      simp only [mapPart, coarsePartition, hAne, hBne, ↓reduceIte, Finset.image_singleton,
        Finset.mem_singleton]
      have himg : (Finset.univ : Finset W).image f.symm = Finset.univ := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨f a, f.symm_apply_apply a⟩
      rw [himg]
    · have hBne : ¬ (Finset.univ : Finset W).Nonempty :=
        fun ⟨b, _⟩ ↦ hAne ⟨f.symm b, Finset.mem_univ _⟩
      simp [mapPart, coarsePartition, hAne, hBne]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ⟨hpart p.1 (hall p hp).1, hhom p.1 p.2 (hall p hp).2⟩
  · intro i hi
    simp only [seq', List.length_map] at hi
    simp only [seq', List.getElem_map]
    exact ⟨href _ _ (htrans i hi).1, fun u v huv ↦ (htrans i hi).2 huv⟩
  · by_cases h1 : seq.length = 1
    · have h1' : seq'.length = 1 := by simp [seq', h1]
      simp only [mergeSeqRadiusWidth, h1, h1', ↓reduceDIte, seq', List.getElem_map]
      exact hwidth seq[0].1 seq[0].2 (hall seq[0] (List.getElem_mem (by omega))).1
    · simp only [mergeSeqRadiusWidth, h1, ↓reduceDIte, seq', List.length_map]
      refine Finset.sup_le fun t ht ↦ ?_
      have ht1 : t + 1 < seq.length := by rw [Finset.mem_range] at ht; omega
      simp only [ht1, ↓reduceDIte, List.getElem_map]
      exact (hwidth seq[t].1 seq[t + 1].2 (hall seq[t] (List.getElem_mem (by omega))).1).trans
        (by
          have := Finset.le_sup (f := fun s ↦ if hs : s + 1 < seq.length
            then pairRadiusWidth seq[s].1 seq[s + 1].2 r else 0) ht
          simpa [ht1] using this)

/-- Graph isomorphism preserves radius-`r` merge-width. -/
theorem Iso.mergeWidth_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : mergeWidth G r = mergeWidth H r :=
  le_antisymm (mergeWidth_le_of_iso e r) (mergeWidth_le_of_iso e.symm r)

end MergeWidth

end Papers.arxiv_2606_31369
