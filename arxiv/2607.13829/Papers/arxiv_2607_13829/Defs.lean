module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "The inversion number of a
   path-reversed tournament: Resolving a conjecture of Belkhechine, Bouaziz, Boudabbous, and
   Pouzet", arXiv:2607.13829, https://arxiv.org/abs/2607.13829. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.TournamentInversion

/-!
# Path-Reversed Tournaments, Decycling Families, and Fixed-Order Inversion Numbers

This module establishes the foundational definitions and finite-family inversion API for the
path-reversed tournament $Q_n$ on $n$ vertices:

1. **Path-reversed tournaments $Q_n$**:
   `pathReversedTournament` on `Fin n` and `pathReversedTournamentIcc` on
   `{i : ℕ // 1 ≤ i ∧ i ≤ n}`, defined by reversing the consecutive arcs `(i, i + 1)` of the
   standard transitive tournament while keeping all nonconsecutive forward arcs `i → j`
   (`i + 1 < j`); adjacency API (`pathReversedTournament_adj`,
   `pathReversedTournament_adj_of_add_one_lt`, `pathReversedTournament_adj_succ`,
   `not_pathReversedTournament_adj_succ`), tournament verification
   (`isTournament_pathReversedTournament`), explicit consecutive-pair realization
   (`consecPairList`, `consecPairList_length`, `invertList_consecPairList_ofLinearOrder`), and
   canonical isomorphism (`pathReversedTournamentIsoIcc`, `isTournament_pathReversedTournamentIcc`,
   `invNum_pathReversedTournamentIcc_eq`).
2. **Decycling `Finset` families and fixed-order inversion numbers**:
   simultaneous inversion `invertFinset` along a finite subset family `ℱ : Finset (Set V)` by
   flip-count parity, `invertFinset_empty`, `invertFinset_insert`,
   `invertList_eq_invertFinset_of_nodup`, and deduplication (`exists_finset_card_le_invertList_eq`);
   decycling families `IsDecyclingFinset` and `invNum` characterization
   (`isInvertibleIn_iff_exists_finset_card_le`, `invNum_eq_sInf_finset`,
   `isTrans_invertList_iff_quiverIsAcyclic`); and the fixed-order inversion number
   `fixedOrderInvNum D σ` minimizing the inversion count over sequences transforming `D` into
   `Digraph.ofLinearOrder σ`, with reachability (`exists_invertList_eq_of_isTournament`,
   `exists_invertList_eq_ofLinearOrder`, `exists_invertList_fixedOrderInvNum`), threshold and
   finset characterizations (`fixedOrderInvNum_le_iff`, `fixedOrderInvNum_eq_sInf_finset`), and
   the minimization link (`invNum_le_fixedOrderInvNum`, `exists_fixedOrderInvNum_le_invNum`).
3. **Small-$n$ witnesses**:
   exact values `invNum_pathReversedTournament_one`, `invNum_pathReversedTournament_two`,
   `invNum_pathReversedTournament_three`, and `invNum_pathReversedTournament_four`.
-/

@[expose] public section

namespace Papers.arxiv_2607_13829

/-! ### 1. Simultaneous Finset Inversion and Decycling Families -/

section FinsetInversion

/-- Simultaneous subset inversion `invertFinset D ℱ` of a digraph `D` along a finite family
`ℱ : Finset (Set V)`, reversing `(u, v)` if and only if an odd number of sets in `ℱ` contain
both `u` and `v`. -/
noncomputable def invertFinset {V : Type*} (D : Digraph V) (ℱ : Finset (Set V)) :
    Digraph V where
  Adj u v :=
    @ite _ (Odd (@Finset.filter (Set V) (fun X ↦ u ∈ X ∧ v ∈ X)
      (Classical.decPred _) ℱ).card) (Classical.dec _) (D.Adj v u) (D.Adj u v)

/-- Definitional unfolding of `invertFinset`. -/
lemma invertFinset_def {V : Type*} (D : Digraph V) (ℱ : Finset (Set V)) :
    invertFinset D ℱ =
      ⟨fun u v ↦
        @ite _ (Odd (@Finset.filter (Set V) (fun X ↦ u ∈ X ∧ v ∈ X)
          (Classical.decPred _) ℱ).card) (Classical.dec _) (D.Adj v u) (D.Adj u v)⟩ :=
  rfl

/-- Adjacency characterization for `invertFinset D ℱ`. -/
@[simp, grind =] theorem invertFinset_adj {V : Type*} (D : Digraph V) (ℱ : Finset (Set V))
    (u v : V) [DecidablePred fun X : Set V ↦ u ∈ X ∧ v ∈ X] :
    (invertFinset D ℱ).Adj u v ↔
      if Odd (ℱ.filter fun X ↦ u ∈ X ∧ v ∈ X).card then D.Adj v u else D.Adj u v := by
  have hsub : (Classical.decPred fun X : Set V ↦ u ∈ X ∧ v ∈ X) = ‹_› :=
    Subsingleton.elim _ _
  change @ite _ (Odd (@Finset.filter (Set V) (fun X ↦ u ∈ X ∧ v ∈ X)
    (Classical.decPred _) ℱ).card) (Classical.dec _) (D.Adj v u) (D.Adj u v) ↔ _
  rw [hsub]
  split_ifs <;> rfl

/-- Inverting the empty family leaves `D` unchanged. -/
@[simp] theorem invertFinset_empty {V : Type*} (D : Digraph V) : invertFinset D ∅ = D := by
  classical
  ext u v
  simp

/-- Inserting a fresh subset `X ∉ ℱ` into `ℱ` composes `invertFinset D ℱ` with `invertSet X`. -/
theorem invertFinset_insert {V : Type*} [DecidableEq (Set V)] (D : Digraph V)
    (X : Set V) (ℱ : Finset (Set V)) (hX : X ∉ ℱ) :
    invertFinset D (insert X ℱ) = (invertFinset D ℱ).invertSet X := by
  classical
  ext u v
  have hsymm :
      (ℱ.filter fun Y ↦ v ∈ Y ∧ u ∈ Y).card = (ℱ.filter fun Y ↦ u ∈ Y ∧ v ∈ Y).card := by
    congr 1
    exact Finset.filter_congr fun Y _ ↦ by simp only [and_comm]
  by_cases huv : u ∈ X ∧ v ∈ X
  · rw [Digraph.invertSet_adj_of_mem huv.1 huv.2, invertFinset_adj, invertFinset_adj]
    have hfilt :
        (insert X ℱ).filter (fun Y ↦ u ∈ Y ∧ v ∈ Y) =
          insert X (ℱ.filter fun Y ↦ u ∈ Y ∧ v ∈ Y) := by
      simp [Finset.filter_insert, huv]
    have hnot : X ∉ ℱ.filter (fun Y ↦ u ∈ Y ∧ v ∈ Y) := fun h ↦
      hX (Finset.mem_filter.mp h).1
    rw [hfilt, Finset.card_insert_of_notMem hnot]
    simp only [Nat.odd_add_one, hsymm]
    split_ifs <;> simp_all
  · rw [Digraph.invertSet_adj_of_not_mem huv, invertFinset_adj, invertFinset_adj]
    have hfilt :
        (insert X ℱ).filter (fun Y ↦ u ∈ Y ∧ v ∈ Y) =
          ℱ.filter (fun Y ↦ u ∈ Y ∧ v ∈ Y) := by
      simp [Finset.filter_insert, huv]
    rw [hfilt]

/-- Inverting a singleton family `{X}` agrees with `D.invertSet X`. -/
@[simp] theorem invertFinset_singleton {V : Type*} (D : Digraph V) (X : Set V) :
    invertFinset D {X} = D.invertSet X := by
  classical
  ext u v
  rw [invertFinset_adj, Finset.filter_singleton]
  by_cases huv : u ∈ X ∧ v ∈ X
  · simp [huv]
  · rw [Digraph.invertSet_adj_of_not_mem huv]
    simp [huv]

/-- Iterated inversion along a duplicate-free list `L` equals `invertFinset D L.toFinset`. -/
theorem invertList_eq_invertFinset_of_nodup {V : Type*} [DecidableEq (Set V)]
    (D : Digraph V) {L : List (Set V)} (hL : L.Nodup) :
    D.invertList L = invertFinset D L.toFinset := by
  induction L with
  | nil =>
    simp
  | cons X L ih =>
    obtain ⟨hX, hL'⟩ := List.nodup_cons.mp hL
    rw [Digraph.invertList_cons, Digraph.invertList_invertSet_comm, ih hL',
      List.toFinset_cons, invertFinset_insert D X L.toFinset (List.mem_toFinset.not.mpr hX)]

/-- Any list `L` of subset inversions can be reduced to a finite set `ℱ` of cardinality at most
`L.length` producing the same inverted digraph. -/
theorem exists_finset_card_le_invertList_eq {V : Type*} (D : Digraph V) (L : List (Set V)) :
    ∃ ℱ : Finset (Set V), ℱ.card ≤ L.length ∧ D.invertList L = invertFinset D ℱ := by
  classical
  induction L with
  | nil =>
    exact ⟨∅, le_rfl, by simp⟩
  | cons X L ih =>
    obtain ⟨ℱ, hcard, hℱ⟩ := ih
    rw [Digraph.invertList_cons, Digraph.invertList_invertSet_comm, hℱ]
    by_cases hX : X ∈ ℱ
    · refine ⟨ℱ.erase X, ?_, ?_⟩
      · have hle : (ℱ.erase X).card ≤ ℱ.card := Finset.card_erase_le
        exact hle.trans (hcard.trans (Nat.le_succ L.length))
      · have hins : insert X (ℱ.erase X) = ℱ := Finset.insert_erase hX
        have hnot : X ∉ ℱ.erase X := Finset.notMem_erase X ℱ
        have hstep :
            invertFinset D ℱ = (invertFinset D (ℱ.erase X)).invertSet X := by
          conv_lhs => rw [← hins]
          exact invertFinset_insert D X (ℱ.erase X) hnot
        rw [hstep, Digraph.invertSet_invertSet]
    · refine ⟨insert X ℱ, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hX, List.length_cons]
        exact Nat.succ_le_succ hcard
      · exact (invertFinset_insert D X ℱ hX).symm

/-- A finite family `ℱ : Finset (Set V)` is a decycling family for `D` if `invertFinset D ℱ` has
transitive adjacency. -/
def IsDecyclingFinset {V : Type*} (D : Digraph V) (ℱ : Finset (Set V)) : Prop :=
  IsTrans V (invertFinset D ℱ).Adj

/-- Definitional unfolding of `IsDecyclingFinset`. -/
lemma isDecyclingFinset_def {V : Type*} (D : Digraph V) (ℱ : Finset (Set V)) :
    IsDecyclingFinset D ℱ = IsTrans V (invertFinset D ℱ).Adj :=
  rfl

/-- The empty family is decycling for `D` if and only if `D` is transitive. -/
@[simp] theorem isDecyclingFinset_empty {V : Type*} (D : Digraph V) :
    IsDecyclingFinset D ∅ ↔ IsTrans V D.Adj := by
  rw [isDecyclingFinset_def, invertFinset_empty]

/-- A digraph `D` is `k`-invertible if and only if it admits a decycling `Finset` of cardinality
at most `k`. -/
theorem isInvertibleIn_iff_exists_finset_card_le {V : Type*} (D : Digraph V) (k : ℕ) :
    D.IsInvertibleIn k ↔ ∃ ℱ : Finset (Set V), ℱ.card ≤ k ∧ IsDecyclingFinset D ℱ := by
  rw [Digraph.isInvertibleIn_def]
  constructor
  · rintro ⟨L, hlen, htrans⟩
    obtain ⟨ℱ, hcard, hℱ⟩ := exists_finset_card_le_invertList_eq D L
    refine ⟨ℱ, hcard.trans hlen, ?_⟩
    rw [isDecyclingFinset_def, ← hℱ]
    exact htrans
  · rintro ⟨ℱ, hcard, hdec⟩
    classical
    refine ⟨ℱ.toList, by simpa using hcard, ?_⟩
    have hto : ℱ.toList.toFinset = ℱ := by ext Y; simp
    rw [invertList_eq_invertFinset_of_nodup D (Finset.nodup_toList ℱ), hto]
    exact hdec

/-- The inversion number `D.invNum` equals the infimum of `k` over all decycling `Finset`
families of cardinality at most `k`. -/
theorem invNum_eq_sInf_finset {V : Type*} (D : Digraph V) :
    D.invNum = sInf {k : ℕ | ∃ ℱ : Finset (Set V), ℱ.card ≤ k ∧ IsDecyclingFinset D ℱ} := by
  rw [Digraph.invNum_def]
  congr 1
  ext k
  exact isInvertibleIn_iff_exists_finset_card_le D k

/-- For a tournament `D` and any inversion list `L`, `D.invertList L` has transitive adjacency if
and only if its adjacency quiver is acyclic. -/
theorem isTrans_invertList_iff_quiverIsAcyclic {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) (L : List (Set V)) :
    IsTrans V (D.invertList L).Adj ↔ @TauCeti.Quiver.IsAcyclic V ⟨(D.invertList L).AdjHom⟩ :=
  (hD.invertList L).isTrans_iff_quiverIsAcyclic

end FinsetInversion

/-! ### 2. Fixed-Order Inversion Number -/

section FixedOrderInversion

/-- The fixed-order inversion number `fixedOrderInvNum D σ` of a digraph `D` relative to a target
linear order `σ`, defined as the least `k : ℕ` for which some list `L` of length `≤ k` satisfies
`D.invertList L = Digraph.ofLinearOrder σ`. -/
noncomputable def fixedOrderInvNum {V : Type*} (D : Digraph V) (σ : LinearOrder V) : ℕ :=
  sInf {k : ℕ | ∃ L : List (Set V), L.length ≤ k ∧ D.invertList L = Digraph.ofLinearOrder σ}

/-- Definitional unfolding of `fixedOrderInvNum`. -/
lemma fixedOrderInvNum_def {V : Type*} (D : Digraph V) (σ : LinearOrder V) :
    fixedOrderInvNum D σ =
      sInf {k : ℕ | ∃ L : List (Set V),
        L.length ≤ k ∧ D.invertList L = Digraph.ofLinearOrder σ} :=
  rfl

/-- Helper induction transforming one finite tournament into another by flipping disagreeing
pairs. -/
private lemma exists_invertList_eq_of_card_diff {V : Type*} [Fintype V]
    (D₂ : Digraph V) [DecidableRel D₂.Adj] (h₂ : D₂.IsTournament) (m : ℕ) :
    ∀ (D₁ : Digraph V) [DecidableRel D₁.Adj], D₁.IsTournament →
      (Finset.univ.filter fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ ¬ D₂.Adj p.1 p.2).card ≤ m →
        ∃ L : List (Set V), D₁.invertList L = D₂ := by
  classical
  induction m with
  | zero =>
    intro D₁ _ h₁ hle
    have hle' :
        (Finset.univ.filter fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ ¬ D₂.Adj p.1 p.2).card ≤ 0 := by
      convert hle
    have hcard0 :
        (Finset.univ.filter fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ ¬ D₂.Adj p.1 p.2).card = 0 :=
      Nat.eq_zero_of_le_zero hle'
    have hempty :
        (Finset.univ.filter fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ ¬ D₂.Adj p.1 p.2) = ∅ :=
      Finset.card_eq_zero.mp hcard0
    refine ⟨[], ?_⟩
    rw [Digraph.invertList_nil]
    ext u v
    constructor
    · intro huv
      by_contra hn
      have hmem : (u, v) ∈
          Finset.univ.filter (fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ ¬ D₂.Adj p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv, hn⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty (u, v) hmem
    · intro huv
      have hne : u ≠ v := h₂.isLoopless.ne_of_adj huv
      have hnvu : ¬ D₂.Adj v u := h₂.isOriented.not_adj_symm huv
      refine (h₁.adj_or_adj hne).resolve_right fun hvu ↦ ?_
      have hmem : (v, u) ∈
          Finset.univ.filter (fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ ¬ D₂.Adj p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (v, u), hvu, hnvu⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty (v, u) hmem
  | succ m ih =>
    intro D₁ _ h₁ hle
    set S₁ := Finset.univ.filter fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ ¬ D₂.Adj p.1 p.2
    have hle' : S₁.card ≤ m + 1 := by convert hle
    by_cases hzero : S₁.card = 0
    · exact ih D₁ h₁ (by convert (by omega : S₁.card ≤ m))
    · have hne_S : S₁.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      obtain ⟨⟨a, b⟩, hab_mem⟩ := hne_S
      obtain ⟨-, hab₁, hnab₂⟩ := Finset.mem_filter.mp hab_mem
      have hab_ne : a ≠ b := h₁.isLoopless.ne_of_adj hab₁
      have hnba₁ : ¬ D₁.Adj b a := h₁.isOriented.not_adj_symm hab₁
      have hba₂ : D₂.Adj b a := (h₂.adj_iff_not_adj hab_ne.symm).mpr hnab₂
      let D₁' : Digraph V := D₁.invertSet {a, b}
      have h₁' : D₁'.IsTournament := h₁.invertSet {a, b}
      let S₁' := Finset.univ.filter fun p : V × V ↦ D₁'.Adj p.1 p.2 ∧ ¬ D₂.Adj p.1 p.2
      have hsub : S₁' ⊆ S₁.erase (a, b) := by
        intro ⟨u, v⟩ huv_mem
        obtain ⟨-, huv₁', hnuv₂⟩ := Finset.mem_filter.mp huv_mem
        have huv_ne_ab : (u, v) ≠ (a, b) := by
          rintro ⟨rfl, rfl⟩
          have hadj : D₁'.Adj a b := huv₁'
          rw [Digraph.invertSet_adj_of_mem (Set.mem_insert a _) (Set.mem_insert_of_mem a rfl)]
            at hadj
          exact hnba₁ hadj
        have huv_ne_ba : (u, v) ≠ (b, a) := by
          rintro ⟨rfl, rfl⟩
          exact hnuv₂ hba₂
        have huv₁ : D₁.Adj u v := by
          by_cases hmem_pair : u ∈ ({a, b} : Set V) ∧ v ∈ ({a, b} : Set V)
          · rcases hmem_pair with ⟨rfl | rfl, rfl | rfl⟩
            · exact (h₁'.isLoopless.not_adj_self _ huv₁').elim
            · exact (huv_ne_ab rfl).elim
            · exact (huv_ne_ba rfl).elim
            · exact (h₁'.isLoopless.not_adj_self _ huv₁').elim
          · exact (Digraph.invertSet_adj_of_not_mem hmem_pair).mp huv₁'
        exact Finset.mem_erase.mpr
          ⟨huv_ne_ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₁, hnuv₂⟩⟩
      have hcard_lt : S₁'.card < S₁.card := by
        calc
          S₁'.card ≤ (S₁.erase (a, b)).card := Finset.card_le_card hsub
          _ = S₁.card - 1 := Finset.card_erase_of_mem hab_mem
          _ < S₁.card := Nat.sub_lt (Nat.pos_of_ne_zero hzero) Nat.one_pos
      obtain ⟨L, hL⟩ := ih D₁' h₁' (by convert (by omega : S₁'.card ≤ m))
      exact ⟨{a, b} :: L, by rw [Digraph.invertList_cons]; exact hL⟩

/-- Any two finite tournaments on `V` are related by a finite list of subset inversions. -/
theorem exists_invertList_eq_of_isTournament {V : Type*} [Finite V]
    {D₁ D₂ : Digraph V} (h₁ : D₁.IsTournament) (h₂ : D₂.IsTournament) :
    ∃ L : List (Set V), D₁.invertList L = D₂ := by
  classical
  cases nonempty_fintype V
  exact exists_invertList_eq_of_card_diff D₂ h₂ _ D₁ h₁ le_rfl

/-- Every finite tournament `D` can be transformed into `Digraph.ofLinearOrder σ` by a finite
list of subset inversions. -/
theorem exists_invertList_eq_ofLinearOrder {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (σ : LinearOrder V) :
    ∃ L : List (Set V), D.invertList L = Digraph.ofLinearOrder σ :=
  exists_invertList_eq_of_isTournament hD (Digraph.isTournament_ofLinearOrder σ)

/-- For a finite tournament `D` and any linear order `σ`, there exists an inversion sequence of
length at most `fixedOrderInvNum D σ` transforming `D` into `Digraph.ofLinearOrder σ`. -/
theorem exists_invertList_fixedOrderInvNum {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (σ : LinearOrder V) :
    ∃ L : List (Set V),
      L.length ≤ fixedOrderInvNum D σ ∧ D.invertList L = Digraph.ofLinearOrder σ := by
  obtain ⟨L, hL⟩ := exists_invertList_eq_ofLinearOrder hD σ
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ M : List (Set V), M.length ≤ k ∧ D.invertList M = Digraph.ofLinearOrder σ})
    ⟨L.length, L, le_rfl, hL⟩

/-- For a finite tournament `D` and linear order `σ`, `fixedOrderInvNum D σ ≤ k` holds if and
only if some list of length `≤ k` transforms `D` into `Digraph.ofLinearOrder σ`. -/
theorem fixedOrderInvNum_le_iff {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (σ : LinearOrder V) {k : ℕ} :
    fixedOrderInvNum D σ ≤ k ↔
      ∃ L : List (Set V), L.length ≤ k ∧ D.invertList L = Digraph.ofLinearOrder σ := by
  refine ⟨fun hle ↦ ?_, fun hk ↦ Nat.sInf_le hk⟩
  obtain ⟨L, hlen, hL⟩ := exists_invertList_fixedOrderInvNum hD σ
  exact ⟨L, hlen.trans hle, hL⟩

/-- Characterization of `fixedOrderInvNum D σ` as the infimum of `k` over all finite families
`ℱ : Finset (Set V)` of cardinality `≤ k` with `invertFinset D ℱ = Digraph.ofLinearOrder σ`. -/
theorem fixedOrderInvNum_eq_sInf_finset {V : Type*} (D : Digraph V) (σ : LinearOrder V) :
    fixedOrderInvNum D σ =
      sInf {k : ℕ | ∃ ℱ : Finset (Set V),
        ℱ.card ≤ k ∧ invertFinset D ℱ = Digraph.ofLinearOrder σ} := by
  rw [fixedOrderInvNum_def]
  congr 1
  ext k
  constructor
  · rintro ⟨L, hlen, hL⟩
    obtain ⟨ℱ, hcard, hℱ⟩ := exists_finset_card_le_invertList_eq D L
    exact ⟨ℱ, hcard.trans hlen, hℱ ▸ hL⟩
  · rintro ⟨ℱ, hcard, hℱ⟩
    classical
    refine ⟨ℱ.toList, by simpa using hcard, ?_⟩
    have hto : ℱ.toList.toFinset = ℱ := by ext Y; simp
    rw [invertList_eq_invertFinset_of_nodup D (Finset.nodup_toList ℱ), hto]
    exact hℱ

/-- For any finite tournament `D` and linear order `σ`, `D.invNum ≤ fixedOrderInvNum D σ`. -/
theorem invNum_le_fixedOrderInvNum {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (σ : LinearOrder V) :
    D.invNum ≤ fixedOrderInvNum D σ := by
  obtain ⟨L, hlen, hL⟩ := exists_invertList_fixedOrderInvNum hD σ
  refine hD.invNum_le_iff.mpr ⟨L, hlen, ?_⟩
  rw [hL]
  exact Digraph.isTrans_ofLinearOrder σ

/-- Every finite tournament `D` admits a linear order `σ` with
`fixedOrderInvNum D σ ≤ D.invNum`. -/
theorem exists_fixedOrderInvNum_le_invNum {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) :
    ∃ σ : LinearOrder V, fixedOrderInvNum D σ ≤ D.invNum := by
  obtain ⟨L, hlen, htrans⟩ := hD.isInvertibleIn_invNum
  have hDL : (D.invertList L).IsTournament := hD.invertList L
  let σ : LinearOrder V := hDL.toLinearOrder htrans
  refine ⟨σ, (fixedOrderInvNum_le_iff hD σ).mpr ⟨L, hlen, ?_⟩⟩
  ext u v
  rw [Digraph.ofLinearOrder_adj, hDL.toLinearOrder_lt htrans]

end FixedOrderInversion

/-! ### 3. Path-Reversed Tournaments $Q_n$ and Small-$n$ Witnesses -/

section PathReversedTournament

/-- The path-reversed tournament $Q_n$ on `Fin n`, obtained from the standard linear order
`0 < 1 < ⋯ < n - 1` by reversing each consecutive pair `{i, i + 1}` (`0 ≤ i < n - 1`). -/
def pathReversedTournament (n : ℕ) : Digraph (Fin n) where
  Adj i j := (i : ℕ) + 1 < (j : ℕ) ∨ (i : ℕ) = (j : ℕ) + 1

/-- Definitional unfolding of `pathReversedTournament`. -/
lemma pathReversedTournament_def (n : ℕ) :
    pathReversedTournament n =
      ⟨fun i j ↦ (i : ℕ) + 1 < (j : ℕ) ∨ (i : ℕ) = (j : ℕ) + 1⟩ :=
  rfl

/-- Adjacency characterization for `pathReversedTournament n`. -/
@[simp, grind =] theorem pathReversedTournament_adj (n : ℕ) (i j : Fin n) :
    (pathReversedTournament n).Adj i j ↔
      (i : ℕ) + 1 < (j : ℕ) ∨ (i : ℕ) = (j : ℕ) + 1 :=
  .rfl

/-- Decidable adjacency instance for `pathReversedTournament n`. -/
instance instDecidableRelPathReversedTournamentAdj (n : ℕ) :
    DecidableRel (pathReversedTournament n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i : ℕ) + 1 < (j : ℕ) ∨ (i : ℕ) = (j : ℕ) + 1))

/-- Nonconsecutive vertices `i, j : Fin n` with `i + 1 < j` keep the forward arc `i → j` in
`pathReversedTournament n`. -/
theorem pathReversedTournament_adj_of_add_one_lt {n : ℕ} {i j : Fin n}
    (h : (i : ℕ) + 1 < (j : ℕ)) : (pathReversedTournament n).Adj i j :=
  .inl h

/-- Consecutive vertices `(i, i + 1)` have the reversed arc `i + 1 → i` in
`pathReversedTournament n`. -/
theorem pathReversedTournament_adj_succ {n : ℕ} {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    (pathReversedTournament n).Adj ⟨(i : ℕ) + 1, hi⟩ i :=
  .inr rfl

/-- Consecutive vertices `(i, i + 1)` do not have the forward arc `i → i + 1` in
`pathReversedTournament n`. -/
theorem not_pathReversedTournament_adj_succ {n : ℕ} {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    ¬ (pathReversedTournament n).Adj i ⟨(i : ℕ) + 1, hi⟩ := by
  rw [pathReversedTournament_adj]
  dsimp only
  omega

/-- For every `n : ℕ`, `pathReversedTournament n` is a tournament on `Fin n`. -/
theorem isTournament_pathReversedTournament (n : ℕ) :
    (pathReversedTournament n).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun i ↦ ?_, fun i j hne ↦ ?_⟩
  · rw [pathReversedTournament_adj]
    omega
  · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hne
    rw [pathReversedTournament_adj, pathReversedTournament_adj]
    omega

/-- The list of consecutive vertex pairs `{i, i + 1}` in `Fin n` for `0 ≤ i < n - 1`. -/
def consecPairList (n : ℕ) : List (Set (Fin n)) :=
  (List.finRange (n - 1)).map fun i ↦
    ({⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} : Set (Fin n))

/-- Definitional unfolding of `consecPairList`. -/
lemma consecPairList_def (n : ℕ) :
    consecPairList n =
      (List.finRange (n - 1)).map fun i ↦
        ({⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} : Set (Fin n)) :=
  rfl

/-- The list `consecPairList n` has length `n - 1`. -/
@[simp] theorem consecPairList_length (n : ℕ) : (consecPairList n).length = n - 1 := by
  simp [consecPairList]

/-- The map `i ↦ {i, i + 1}` on `Fin (n - 1)` is injective. -/
private lemma consecPair_injective (n : ℕ) :
    Function.Injective (fun i : Fin (n - 1) ↦
      ({⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} : Set (Fin n))) := by
  intro i j hij
  dsimp only at hij
  have hi : (⟨i.1, by omega⟩ : Fin n) ∈ ({⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩} : Set (Fin n)) := by
    rw [← hij]
    exact Set.mem_insert _ _
  have hj : (⟨j.1, by omega⟩ : Fin n) ∈ ({⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} : Set (Fin n)) := by
    rw [hij]
    exact Set.mem_insert _ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff] at hi hj
  exact Fin.ext (by omega)

/-- Inverting `consecPairList n` on the standard linear order tournament on `Fin n` yields
`pathReversedTournament n`. -/
theorem invertList_consecPairList_ofLinearOrder (n : ℕ) :
    (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))).invertList
      (consecPairList n) = pathReversedTournament n := by
  classical
  have hnodup : (consecPairList n).Nodup :=
    (List.nodup_finRange (n - 1)).map (consecPair_injective n)
  rw [invertList_eq_invertFinset_of_nodup _ hnodup]
  ext u v
  rw [invertFinset_adj, Digraph.ofLinearOrder_adj, Digraph.ofLinearOrder_adj,
    pathReversedTournament_adj]
  by_cases huv : u = v
  · subst v
    simp
  · set ℱ := (consecPairList n).toFinset
    have hmem_iff : ∀ X ∈ ℱ, (u ∈ X ∧ v ∈ X) ↔
        ∃ i : Fin (n - 1), X = {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} ∧
          ((u.1 = i.1 ∧ v.1 = i.1 + 1) ∨ (u.1 = i.1 + 1 ∧ v.1 = i.1)) := by
      intro X hX
      rw [List.mem_toFinset, consecPairList, List.mem_map] at hX
      obtain ⟨i, -, rfl⟩ := hX
      refine ⟨fun ⟨huX, hvX⟩ ↦ ⟨i, rfl, ?_⟩, fun ⟨j, hj, hcond⟩ ↦ ?_⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff] at huX hvX
        have huv_val : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
        omega
      · rw [hj]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
        omega
    have hfilt_card_one : ∀ i₀ : Fin (n - 1),
        (u.1 = i₀.1 ∧ v.1 = i₀.1 + 1) ∨ (u.1 = i₀.1 + 1 ∧ v.1 = i₀.1) →
        (ℱ.filter fun X ↦ u ∈ X ∧ v ∈ X).card = 1 := by
      intro i₀ hi₀
      let X₀ : Set (Fin n) := {⟨i₀.1, by omega⟩, ⟨i₀.1 + 1, by omega⟩}
      have hfilt : ℱ.filter (fun X ↦ u ∈ X ∧ v ∈ X) = {X₀} := by
        ext X
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hX, huX, hvX⟩
          obtain ⟨j, rfl, hj⟩ := (hmem_iff X hX).mp ⟨huX, hvX⟩
          have hij : j = i₀ := Fin.ext (by omega)
          rw [hij]
        · rintro rfl
          have hX₀ : X₀ ∈ ℱ := by
            rw [List.mem_toFinset, consecPairList, List.mem_map]
            exact ⟨i₀, List.mem_finRange _, rfl⟩
          exact ⟨hX₀, (hmem_iff X₀ hX₀).mpr ⟨i₀, rfl, hi₀⟩⟩
      rw [hfilt, Finset.card_singleton]
    have hfilt_card_zero : (u.1 + 1 < v.1 ∨ v.1 + 1 < u.1) →
        (ℱ.filter fun X ↦ u ∈ X ∧ v ∈ X).card = 0 := by
      intro hfar
      have hfilt : ℱ.filter (fun X ↦ u ∈ X ∧ v ∈ X) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro X hX ⟨huX, hvX⟩
        obtain ⟨j, -, hj⟩ := (hmem_iff X hX).mp ⟨huX, hvX⟩
        omega
      rw [hfilt, Finset.card_empty]
    have hodd1 : Odd 1 := by decide
    have hnodd0 : ¬ Odd 0 := by decide
    rcases lt_trichotomy u.1 v.1 with huv_lt | huv_eq | hvu_lt
    · by_cases hv_succ : v.1 = u.1 + 1
      · rw [hfilt_card_one ⟨u.1, by omega⟩ (.inl ⟨rfl, hv_succ⟩)]
        simp only [hodd1, ↓reduceIte]
        change v.1 < u.1 ↔ u.1 + 1 < v.1 ∨ u.1 = v.1 + 1
        omega
      · rw [hfilt_card_zero (.inl (by omega))]
        simp only [hnodd0, ↓reduceIte]
        change u.1 < v.1 ↔ u.1 + 1 < v.1 ∨ u.1 = v.1 + 1
        omega
    · exact (huv (Fin.ext huv_eq)).elim
    · by_cases hu_succ : u.1 = v.1 + 1
      · rw [hfilt_card_one ⟨v.1, by omega⟩ (.inr ⟨hu_succ, rfl⟩)]
        simp only [hodd1, ↓reduceIte]
        change v.1 < u.1 ↔ u.1 + 1 < v.1 ∨ u.1 = v.1 + 1
        omega
      · rw [hfilt_card_zero (.inr (by omega))]
        simp only [hnodd0, ↓reduceIte]
        change u.1 < v.1 ↔ u.1 + 1 < v.1 ∨ u.1 = v.1 + 1
        omega

/-- The 1-based path-reversed tournament $Q_n$ on `{i : ℕ // 1 ≤ i ∧ i ≤ n}`. -/
def pathReversedTournamentIcc (n : ℕ) : Digraph {i : ℕ // 1 ≤ i ∧ i ≤ n} where
  Adj i j := i.1 + 1 < j.1 ∨ i.1 = j.1 + 1

/-- Definitional unfolding of `pathReversedTournamentIcc`. -/
lemma pathReversedTournamentIcc_def (n : ℕ) :
    pathReversedTournamentIcc n =
      ⟨fun i j ↦ i.1 + 1 < j.1 ∨ i.1 = j.1 + 1⟩ :=
  rfl

/-- Adjacency characterization for `pathReversedTournamentIcc n`. -/
@[simp, grind =] theorem pathReversedTournamentIcc_adj (n : ℕ)
    (i j : {i : ℕ // 1 ≤ i ∧ i ≤ n}) :
    (pathReversedTournamentIcc n).Adj i j ↔ i.1 + 1 < j.1 ∨ i.1 = j.1 + 1 :=
  .rfl

/-- Canonical digraph isomorphism between `pathReversedTournament n` on `Fin n` and
`pathReversedTournamentIcc n` on `{i : ℕ // 1 ≤ i ∧ i ≤ n}` via `i ↦ i + 1`. -/
def pathReversedTournamentIsoIcc (n : ℕ) :
    (pathReversedTournament n).Iso (pathReversedTournamentIcc n) where
  toEquiv :=
    { toFun := fun i ↦ ⟨i.1 + 1, Nat.succ_pos i.1, i.2⟩
      invFun := fun i ↦ ⟨i.1 - 1, by omega⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun i ↦ Subtype.ext (by dsimp only; omega) }
  map_rel_iff' := by
    intro i j
    simp only [pathReversedTournamentIcc_adj, pathReversedTournament_adj]
    change (i.1 + 1) + 1 < (j.1 + 1) ∨ (i.1 + 1) = (j.1 + 1) + 1 ↔
      i.1 + 1 < j.1 ∨ i.1 = j.1 + 1
    omega

/-- Forward evaluation of `pathReversedTournamentIsoIcc n`. -/
@[simp] theorem pathReversedTournamentIsoIcc_apply (n : ℕ) (i : Fin n) :
    pathReversedTournamentIsoIcc n i = ⟨i.1 + 1, Nat.succ_pos i.1, i.2⟩ :=
  rfl

/-- Inverse evaluation of `pathReversedTournamentIsoIcc n`. -/
@[simp] theorem pathReversedTournamentIsoIcc_symm_apply (n : ℕ)
    (i : {i : ℕ // 1 ≤ i ∧ i ≤ n}) :
    (pathReversedTournamentIsoIcc n).symm i = ⟨i.1 - 1, by omega⟩ :=
  rfl

/-- For every `n : ℕ`, `pathReversedTournamentIcc n` is a tournament. -/
theorem isTournament_pathReversedTournamentIcc (n : ℕ) :
    (pathReversedTournamentIcc n).IsTournament :=
  (pathReversedTournamentIsoIcc n).isTournament_iff.mp (isTournament_pathReversedTournament n)

/-- The 1-based and 0-based path-reversed tournaments on `n` vertices have equal inversion
number. -/
theorem invNum_pathReversedTournamentIcc_eq (n : ℕ) :
    (pathReversedTournamentIcc n).invNum = (pathReversedTournament n).invNum := by
  have hfin : Finite {i : ℕ // 1 ≤ i ∧ i ≤ n} :=
    Finite.of_equiv (Fin n) (pathReversedTournamentIsoIcc n).toEquiv
  exact ((pathReversedTournamentIsoIcc n).invNum_eq (isTournament_pathReversedTournament n)).symm

/-- For `n = 1`, `pathReversedTournament 1` has inversion number `0`. -/
theorem invNum_pathReversedTournament_one : (pathReversedTournament 1).invNum = 0 := by
  rw [(isTournament_pathReversedTournament 1).invNum_eq_zero_iff]
  refine ⟨fun u v w huv hvw ↦ ?_⟩
  have hu := u.isLt
  have hv := v.isLt
  rw [pathReversedTournament_adj] at huv
  omega

/-- For `n = 2`, `pathReversedTournament 2` has inversion number `0`. -/
theorem invNum_pathReversedTournament_two : (pathReversedTournament 2).invNum = 0 := by
  rw [(isTournament_pathReversedTournament 2).invNum_eq_zero_iff]
  refine ⟨fun u v w huv hvw ↦ ?_⟩
  have hu := u.isLt
  have hv := v.isLt
  have hw := w.isLt
  rw [pathReversedTournament_adj] at huv hvw ⊢
  omega

/-- For `n = 3`, `pathReversedTournament 3` has inversion number `1`. -/
theorem invNum_pathReversedTournament_three : (pathReversedTournament 3).invNum = 1 := by
  have hT := isTournament_pathReversedTournament 3
  have hle : (pathReversedTournament 3).invNum ≤ 1 := by
    refine hT.invNum_le_iff.mpr ⟨[{0, 2}], le_rfl, ⟨fun u v w huv hvw ↦ ?_⟩⟩
    have hu := u.isLt
    have hv := v.isLt
    have hw := w.isLt
    simp only [Digraph.invertList_cons, Digraph.invertList_nil, Digraph.invertSet_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero,
      pathReversedTournament_adj] at huv hvw ⊢
    omega
  have hne : (pathReversedTournament 3).invNum ≠ 0 := by
    intro h0
    have htrans := hT.invNum_eq_zero_iff.mp h0
    have h02 : (pathReversedTournament 3).Adj 0 2 :=
      pathReversedTournament_adj_of_add_one_lt (by decide)
    have h21 : (pathReversedTournament 3).Adj 2 1 :=
      pathReversedTournament_adj_succ (i := (1 : Fin 3)) (by decide)
    exact not_pathReversedTournament_adj_succ (i := (0 : Fin 3)) (by decide)
      (htrans.trans 0 2 1 h02 h21)
  omega

/-- For `n = 4`, `pathReversedTournament 4` has inversion number `1`. -/
theorem invNum_pathReversedTournament_four : (pathReversedTournament 4).invNum = 1 := by
  have hT := isTournament_pathReversedTournament 4
  have hle : (pathReversedTournament 4).invNum ≤ 1 := by
    refine hT.invNum_le_iff.mpr ⟨[{1, 2}], le_rfl, ⟨fun u v w huv hvw ↦ ?_⟩⟩
    have hu := u.isLt
    have hv := v.isLt
    have hw := w.isLt
    simp only [Digraph.invertList_cons, Digraph.invertList_nil, Digraph.invertSet_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_one,
      pathReversedTournament_adj] at huv hvw ⊢
    omega
  have hne : (pathReversedTournament 4).invNum ≠ 0 := by
    intro h0
    have htrans := hT.invNum_eq_zero_iff.mp h0
    have h02 : (pathReversedTournament 4).Adj 0 2 :=
      pathReversedTournament_adj_of_add_one_lt (by decide)
    have h21 : (pathReversedTournament 4).Adj 2 1 :=
      pathReversedTournament_adj_succ (i := (1 : Fin 4)) (by decide)
    exact not_pathReversedTournament_adj_succ (i := (0 : Fin 4)) (by decide)
      (htrans.trans 0 2 1 h02 h21)
  omega

end PathReversedTournament

end Papers.arxiv_2607_13829
