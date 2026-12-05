module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badih Ghazi, Cristóbal Guzmán, Pritish
   Kamath, Alexander Knop, Ravi Kumar, Pasin Manurangsi, "Fixed-Parameter Tractability of
   Private Synthetic Data Generation", arXiv:2606.11283, https://arxiv.org/abs/2606.11283.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11283.ROBDD
public import TauCeti.Data.Finset.Laminar
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import CslibFrontier.Privacy.DifferentialPrivacy.Packing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Complete Bipartite Treewidth and Hierarchical Queries (arXiv:2606.11283)

Formalization of Section 7.1 (`section:examples`, `main.tex:816-849`) of Ghazi, Guzmán, Kamath,
Knop, Kumar, and Manurangsi (`arXiv:2606.11283`), together with the auxiliary treewidth formula
`tw(K_{a, b}) = min a b` used in both Section 7.1 and Section 7.2 (`Applications.lean`).

## Main definitions

* `completeBipartite`: complete bipartite graph `K_{a, b}` on `Fin a ⊕ Fin b`.
* `IsLaminar`, `laminarDepth`, `hierarchicalQueries`, `singletonLaminar`: laminar set systems and
  their monotone disjunction queries (`main.tex:820`).

## Main results

* `treewidth_completeBipartite`: `tw(K_{a, b}) = min a b`.
* `treewidth_laminar_le_depth`, `treewidth_laminar_tight`: **Proposition (`prop:treewidth_laminar`,
  `main.tex:823-833`)** bounding hierarchical query treewidth by laminar depth and proving
  worst-case tightness.
* `card_laminar_le`: `|S| ≤ 2 d - 1` for nonempty laminar families on `Fin d` (`main.tex:835`).
* `not_noisy_LP_hierarchical_queries`, `hierarchical_singleton_standing_witness`: **Case-2 public
  refutation of `thm:noisy_LP_hierarchical_queries` (`main.tex:837-842`)** on `{0, 1}^d` via
  `Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals`, together with its
  standing-hypothesis witness on the depth-1 singleton laminar family.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_2606_11283

/-! ### Complete Bipartite Graph Treewidth (`tw(K_{a, b}) = min a b`) -/

/-- Complete bipartite graph `K_{a, b}` on `Fin a ⊕ Fin b`. -/
@[expose] def completeBipartite (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun u h ↦ by rcases u with _ | _ <;> simp at h⟩

@[simp] theorem completeBipartite_adj_inl_inl {a b : ℕ} (i j : Fin a) :
    ¬(completeBipartite a b).Adj (Sum.inl i) (Sum.inl j) := by
  simp [completeBipartite]

@[simp] theorem completeBipartite_adj_inr_inr {a b : ℕ} (i j : Fin b) :
    ¬(completeBipartite a b).Adj (Sum.inr i) (Sum.inr j) := by
  simp [completeBipartite]

private instance (a b : ℕ) : DecidableRel (completeBipartite a b).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))

private theorem treewidth_completeBipartite_le_left (a b : ℕ) :
    (completeBipartite a b).treewidth ≤ a := by
  let leftBag : Finset (Fin a ⊕ Fin b) := Finset.univ.image Sum.inl
  let bagFn : Fin (b + 1) → Finset (Fin a ⊕ Fin b) := fun t ↦
    if ht : t.val = 0 then leftBag else insert (Sum.inr ⟨t.val - 1, by omega⟩) leftBag
  let R : (completeBipartite a b).RootedTreeDecomposition b :=
    { parent := fun _ ↦ 0
      parent_zero := rfl
      parent_lt := fun i hi ↦ Fin.pos_iff_ne_zero.mpr hi
      bag := bagFn
      exists_mem_bag := fun v ↦ by
        rcases v with i | j
        · exact ⟨0, by dsimp [bagFn]; simp [leftBag]⟩
        · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
          dsimp only [bagFn]
          rw [dite_eq_right (by omega)]
          simp
      exists_adj_mem_bag := fun u v huv ↦ by
        rcases u with i | j <;> rcases v with i' | j'
        · simp [completeBipartite] at huv
        · refine ⟨⟨j'.val + 1, by omega⟩, ?_, ?_⟩
          · dsimp only [bagFn]; rw [dite_eq_right (by omega)]; simp [leftBag]
          · dsimp only [bagFn]; rw [dite_eq_right (by omega)]; simp
        · refine ⟨⟨j.val + 1, by omega⟩, ?_, ?_⟩
          · dsimp only [bagFn]; rw [dite_eq_right (by omega)]; simp
          · dsimp only [bagFn]; rw [dite_eq_right (by omega)]; simp [leftBag]
        · simp [completeBipartite] at huv
      top_unique := fun v i j hi hit hj hjt ↦ by
        rcases v with x | y
        · have hx0 : Sum.inl x ∈ bagFn 0 := by dsimp [bagFn]; simp [leftBag]
          have hi0 : i = 0 := by
            rcases hit with rfl | hni
            · rfl
            · exact absurd hx0 hni
          have hj0 : j = 0 := by
            rcases hjt with rfl | hnj
            · rfl
            · exact absurd hx0 hnj
          exact hi0.trans hj0.symm
        · have hchar : ∀ t : Fin (b + 1), Sum.inr y ∈ bagFn t → t.val = y.val + 1 := by
            intro t ht
            dsimp only [bagFn] at ht
            split_ifs at ht with ht0
            · simp [leftBag] at ht
            · simp only [Finset.mem_insert, Sum.inr.injEq, leftBag, Finset.mem_image,
                reduceCtorEq, and_false, exists_false, or_false] at ht
              have hval := congrArg Fin.val ht
              dsimp at hval
              omega
          exact Fin.ext ((hchar i hi).trans (hchar j hj).symm) }
  refine SimpleGraph.treewidth_le_iff_exists_rooted.mpr ⟨b, R, ?_⟩
  rw [SimpleGraph.RootedTreeDecomposition.width_le_iff]
  intro t
  dsimp only [R, bagFn]
  split_ifs with ht0
  · calc leftBag.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_image_le
      _ = a := by simp
      _ ≤ a + 1 := Nat.le_succ _
  · calc (insert _ leftBag).card ≤ leftBag.card + 1 := Finset.card_insert_le _ _
      _ ≤ a + 1 := Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1

private def completeBipartiteSymm (a b : ℕ) :
    completeBipartite a b ≃g completeBipartite b a where
  toEquiv := Equiv.sumComm (Fin a) (Fin b)
  map_rel_iff' := by
    intro u v
    rcases u with i | j <;> rcases v with i' | j' <;> simp [completeBipartite]

/-- Treewidth of the complete bipartite graph `K_{a, b}` equals `min a b`. -/
theorem treewidth_completeBipartite (a b : ℕ) :
    (completeBipartite a b).treewidth = min a b := by
  apply le_antisymm
  · refine le_min (treewidth_completeBipartite_le_left a b) ?_
    rw [(completeBipartiteSymm a b).treewidth_eq]
    exact treewidth_completeBipartite_le_left b a
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    have : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inl ⟨0, ha⟩⟩
    refine (SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun u ↦ ?_).trans
      SimpleGraph.minDegree_le_treewidth
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rcases u with i | j
    · have hnb : (completeBipartite a b).neighborFinset (Sum.inl i) =
          Finset.univ.image Sum.inr := by
        ext v; rw [SimpleGraph.mem_neighborFinset]
        rcases v with _ | _ <;> simp [completeBipartite]
      rw [hnb, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin]
      exact min_le_right a b
    · have hnb : (completeBipartite a b).neighborFinset (Sum.inr j) =
          Finset.univ.image Sum.inl := by
        ext v; rw [SimpleGraph.mem_neighborFinset]
        rcases v with _ | _ <;> simp [completeBipartite]
      rw [hnb, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin]
      exact min_le_left a b

/-! ### Section 7.1: Hierarchical (Laminar) Queries -/

/-- A finite set system `S` over `α` is *laminar* if every pair of members is nested or
disjoint (`TauCeti.Data.Finset.Laminar.NestedOrDisjoint`, `main.tex:820`). -/
@[expose] def IsLaminar {α : Type*} (S : Finset (Finset α)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, Finset.NestedOrDisjoint A B

/-- Depth of the tree representation of a laminar family `S`: the length of the longest inclusion
chain in `S` (`main.tex:820`). -/
noncomputable def laminarDepth {α : Type*} (S : Finset (Finset α)) : ℕ := by
  classical
  exact (S.powerset.filter fun C ↦ ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A).sup Finset.card

theorem card_le_laminarDepth {α : Type*} {S C : Finset (Finset α)}
    (hsub : C ⊆ S) (hchain : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) :
    C.card ≤ laminarDepth S := by
  classical
  unfold laminarDepth
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hsub, hchain⟩

/-- Hierarchical query family induced by a set system `S` over `Fin d`: each `A ∈ S` defines the
monotone disjunction `f_A(x) = ⋁_{i ∈ A} x_i` (`main.tex:820`). -/
@[expose] def hierarchicalQueries {d : ℕ} (S : Finset (Finset (Fin d))) :
    {A // A ∈ S} → BoolQuery d :=
  fun A ↦ monotoneDisj A.1

private theorem exists_min_of_chain {α : Type*} {C : Finset (Finset α)}
    (hne : C.Nonempty) (hchain : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) :
    ∃ M ∈ C, ∀ B ∈ C, M ⊆ B := by
  obtain ⟨M, hMC, hmin⟩ := Finset.exists_min_image C Finset.card hne
  refine ⟨M, hMC, fun B hBC ↦ ?_⟩
  rcases hchain M hMC B hBC with hMB | hBM
  · exact hMB
  · have hle : M.card ≤ B.card := hmin B hBC
    exact (Finset.eq_of_subset_of_card_le hBM hle).symm.subset

/-- **Proposition (`prop:treewidth_laminar`, upper bound, `main.tex:823-831`)**: for any laminar
family `S` over `Fin d`, the treewidth of the incidence graph of `hierarchicalQueries S` is at most
`laminarDepth S`. -/
theorem treewidth_laminar_le_depth {d : ℕ} {S : Finset (Finset (Fin d))} (hlam : IsLaminar S) :
    familyTreewidth (hierarchicalQueries S) ≤ laminarDepth S := by
  classical
  let Sne : Finset (Finset (Fin d)) := S.filter Finset.Nonempty
  let eFin := Fintype.equivFin (Finset (Fin d))
  let Npow : ℕ := Fintype.card (Finset (Fin d)) + 1
  let key : Finset (Fin d) → ℕ := fun A ↦ (d - A.card) * Npow + (eFin A).val
  have hkey_inj : Function.Injective key := by
    intro A B hAB
    have hltA : (eFin A).val < Npow := Nat.lt_succ_of_lt (eFin A).isLt
    have hltB : (eFin B).val < Npow := Nat.lt_succ_of_lt (eFin B).isLt
    have hmod : (eFin A).val = (eFin B).val := by
      have h1 := congrArg (· % Npow) hAB
      simp only [key, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hltA,
        Nat.mod_eq_of_lt hltB] at h1
      exact h1
    exact eFin.injective (Fin.ext hmod)
  have hkey_ssub : ∀ {A B : Finset (Fin d)}, A ⊂ B → key B < key A := by
    intro A B hAB
    have hcard : A.card < B.card := Finset.card_lt_card hAB
    have hBd : B.card ≤ d := by simpa using Finset.card_le_univ B
    have hlt : d - B.card < d - A.card := by omega
    have hltA : (eFin A).val < Npow := Nat.lt_succ_of_lt (eFin A).isLt
    have hltB : (eFin B).val < Npow := Nat.lt_succ_of_lt (eFin B).isLt
    dsimp only [key]
    have hmul : (d - B.card + 1) * Npow ≤ (d - A.card) * Npow :=
      Nat.mul_le_mul_right Npow hlt
    linarith
  let r : Finset (Fin d) → Finset (Fin d) → Prop := fun A B ↦ key A ≤ key B
  have : IsTrans (Finset (Fin d)) r := ⟨fun _ _ _ ↦ le_trans⟩
  have : Std.Antisymm r := ⟨fun _ _ h1 h2 ↦ hkey_inj (le_antisymm h1 h2)⟩
  have : Std.Total r := ⟨fun _ _ ↦ le_total _ _⟩
  let L : List (Finset (Fin d)) := Sne.sort r
  let m : ℕ := L.length
  have hL_nodup : L.Nodup := Sne.sort_nodup r
  have hL_mem : ∀ A, A ∈ L ↔ A ∈ Sne := fun A ↦ Sne.mem_sort r
  have hL_sorted : L.Pairwise r := Sne.pairwise_sort r
  have hL_lt : ∀ {k₁ k₂ : Fin m}, key (L[k₁.val]) < key (L[k₂.val]) → k₁.val < k₂.val := by
    intro k₁ k₂ hlt
    by_contra hge
    have hle : k₂.val ≤ k₁.val := Nat.le_of_not_lt hge
    rcases lt_or_eq_of_le hle with h21 | h21
    · have hr := (List.pairwise_iff_getElem.mp hL_sorted) k₂.val k₁.val k₂.isLt k₁.isLt h21
      exact absurd hlt (not_lt_of_ge hr)
    · have heq : k₂ = k₁ := Fin.ext h21; subst heq; exact lt_irrefl _ hlt
  have hex_idx : ∀ {A : Finset (Fin d)}, A ∈ Sne → ∃ k : Fin m, L[k.val] = A := by
    intro A hA
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp ((hL_mem A).mpr hA)
    exact ⟨⟨k, hk⟩, heq⟩
  let idxOf : ∀ {A : Finset (Fin d)}, A ∈ Sne → Fin m := fun hA ↦ (hex_idx hA).choose
  have hidxOf_spec : ∀ {A : Finset (Fin d)} (hA : A ∈ Sne), L[(idxOf hA).val] = A :=
    fun hA ↦ (hex_idx hA).choose_spec
  have hchain_sup : ∀ {A : Finset (Fin d)}, A.Nonempty →
      ∀ B ∈ S.filter (fun B ↦ A ⊆ B), ∀ C ∈ S.filter (fun B ↦ A ⊆ B), B ⊆ C ∨ C ⊆ B := by
    intro A ⟨x, hxA⟩ B hB C hC
    simp only [Finset.mem_filter] at hB hC
    rcases Finset.nestedOrDisjoint_def.mp (hlam B hB.1 C hC.1) with h1 | h2 | hdisj
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd (hC.2 hxA) (Finset.disjoint_left.mp hdisj (hB.2 hxA))
  have hchain_mem : ∀ (i : Fin d),
      ∀ B ∈ S.filter (fun B ↦ i ∈ B), ∀ C ∈ S.filter (fun B ↦ i ∈ B), B ⊆ C ∨ C ⊆ B := by
    intro i B hB C hC
    simp only [Finset.mem_filter] at hB hC
    rcases Finset.nestedOrDisjoint_def.mp (hlam B hB.1 C hC.1) with h1 | h2 | hdisj
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd hC.2 (Finset.disjoint_left.mp hdisj hB.2)
  let strictSup : Finset (Fin d) → Finset (Finset (Fin d)) := fun A ↦ Sne.filter (fun B ↦ A ⊂ B)
  have hmin_strictSup : ∀ {A : Finset (Fin d)}, A.Nonempty → (strictSup A).Nonempty →
      ∃ P ∈ strictSup A, ∀ B ∈ strictSup A, P ⊆ B := by
    intro A hAne hne
    refine exists_min_of_chain hne fun B hB C hC ↦ ?_
    simp only [strictSup, Sne, Finset.mem_filter] at hB hC
    exact hchain_sup hAne B (Finset.mem_filter.mpr ⟨hB.1.1, hB.2.subset⟩)
      C (Finset.mem_filter.mpr ⟨hC.1.1, hC.2.subset⟩)
  let contSet : Fin d → Finset (Finset (Fin d)) := fun i ↦ Sne.filter (fun B ↦ i ∈ B)
  have hmin_contSet : ∀ (i : Fin d), (contSet i).Nonempty →
      ∃ M ∈ contSet i, ∀ B ∈ contSet i, M ⊆ B := by
    intro i hne
    refine exists_min_of_chain hne fun B hB C hC ↦ ?_
    simp only [contSet, Sne, Finset.mem_filter] at hB hC
    exact hchain_mem i B (Finset.mem_filter.mpr ⟨hB.1.1, hB.2⟩)
      C (Finset.mem_filter.mpr ⟨hC.1.1, hC.2⟩)
  let N : ℕ := m + d + 1
  let parentFn : Fin (N + 1) → Fin (N + 1) := fun t ↦
    if ht0 : t.val = 0 then 0
    else if htm : t.val ≤ m then
      let A := L[t.val - 1]'(by omega)
      have hAne : A.Nonempty := (Finset.mem_filter.mp ((hL_mem A).mp (List.getElem_mem _))).2
      if hss : (strictSup A).Nonempty then
        let P := (hmin_strictSup hAne hss).choose
        have hP : P ∈ Sne := (Finset.mem_filter.mp (hmin_strictSup hAne hss).choose_spec.1).1
        ⟨(idxOf hP).val + 1, by omega⟩
      else 0
    else if htd : t.val ≤ m + d then
      let i : Fin d := ⟨t.val - m - 1, by omega⟩
      if hci : (contSet i).Nonempty then
        let M := (hmin_contSet i hci).choose
        have hM : M ∈ Sne := (Finset.mem_filter.mp (hmin_contSet i hci).choose_spec.1).1
        ⟨(idxOf hM).val + 1, by omega⟩
      else 0
    else 0
  let bagFn : Fin (N + 1) → Finset (Fin d ⊕ {A // A ∈ S}) := fun t ↦
    if ht0 : t.val = 0 then ∅
    else if htm : t.val ≤ m then
      let A := L[t.val - 1]'(by omega)
      (Finset.univ.filter fun B : {B // B ∈ S} ↦ A ⊆ B.1).image Sum.inr
    else if htd : t.val ≤ m + d then
      let i : Fin d := ⟨t.val - m - 1, by omega⟩
      insert (Sum.inl i) ((Finset.univ.filter fun B : {B // B ∈ S} ↦ i ∈ B.1).image Sum.inr)
    else
      if h0 : ∅ ∈ S then {Sum.inr ⟨∅, h0⟩} else ∅
  have hbag_feat : ∀ i : Fin d,
      bagFn ⟨m + i.val + 1, by omega⟩ =
        insert (Sum.inl i) ((Finset.univ.filter fun B : {B // B ∈ S} ↦ i ∈ B.1).image Sum.inr) := by
    intro i
    dsimp only [bagFn]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    have hi_eq : (⟨m + i.val + 1 - m - 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
    rw [hi_eq]
  let R : (incidenceGraph (hierarchicalQueries S)).RootedTreeDecomposition N :=
    { parent := parentFn
      parent_zero := by simp [parentFn]
      parent_lt := fun t ht ↦ by
        have ht0 : t.val ≠ 0 := fun h ↦ ht (Fin.ext h)
        dsimp only [parentFn]
        rw [dite_eq_right ht0]
        split_ifs with htm hss htd hci
        · let A := L[t.val - 1]'(by omega)
          have hAne : A.Nonempty := (Finset.mem_filter.mp ((hL_mem A).mp (List.getElem_mem _))).2
          set P := (hmin_strictSup hAne hss).choose
          have hPspec := (hmin_strictSup hAne hss).choose_spec.1
          have hP : P ∈ Sne := (Finset.mem_filter.mp hPspec).1
          have hAP : A ⊂ P := (Finset.mem_filter.mp hPspec).2
          have hkey_lt : key L[(idxOf hP).val] < key L[t.val - 1] := by
            rw [hidxOf_spec hP]; exact hkey_ssub hAP
          have hidx_lt : (idxOf hP).val < t.val - 1 :=
            hL_lt (k₁ := idxOf hP) (k₂ := ⟨t.val - 1, by omega⟩) hkey_lt
          exact Fin.mk_lt_mk.mpr (by omega)
        · exact Fin.pos_iff_ne_zero.mpr ht
        · exact Fin.mk_lt_mk.mpr (by omega)
        · exact Fin.pos_iff_ne_zero.mpr ht
        · exact Fin.pos_iff_ne_zero.mpr ht
      bag := bagFn
      exists_mem_bag := fun v ↦ by
        rcases v with i | ⟨B, hBS⟩
        · exact ⟨⟨m + i.val + 1, by omega⟩, by rw [hbag_feat]; exact Finset.mem_insert_self _ _⟩
        · by_cases hBne : B.Nonempty
          · have hBSne : B ∈ Sne := Finset.mem_filter.mpr ⟨hBS, hBne⟩
            refine ⟨⟨(idxOf hBSne).val + 1, by omega⟩, ?_⟩
            dsimp only [bagFn]
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            simp only [Nat.add_sub_cancel, hidxOf_spec hBSne, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨⟨B, hBS⟩, Finset.Subset.rfl, rfl⟩
          · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
            subst hB0
            refine ⟨⟨N, by omega⟩, ?_⟩
            dsimp only [bagFn]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_left hBS]
            exact Finset.mem_singleton_self _
      exists_adj_mem_bag := fun u v huv ↦ by
        rcases u with i | ⟨B, hBS⟩ <;> rcases v with j | ⟨C, hCS⟩
        · exact absurd huv (incidenceGraph_adj_inl_inl _ _ _)
        · rw [incidenceGraph_adj_inl_inr] at huv
          have hiC : i ∈ C := by simpa [hierarchicalQueries, scope_monotoneDisj] using huv
          refine ⟨⟨m + i.val + 1, by omega⟩, ?_, ?_⟩
          · rw [hbag_feat]; exact Finset.mem_insert_self _ _
          · rw [hbag_feat]
            exact Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨⟨C, hCS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC⟩, rfl⟩)
        · rw [incidenceGraph_adj_inr_inl] at huv
          have hjB : j ∈ B := by simpa [hierarchicalQueries, scope_monotoneDisj] using huv
          refine ⟨⟨m + j.val + 1, by omega⟩, ?_, ?_⟩
          · rw [hbag_feat]
            exact Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨⟨B, hBS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjB⟩, rfl⟩)
          · rw [hbag_feat]; exact Finset.mem_insert_self _ _
        · exact absurd huv (incidenceGraph_adj_inr_inr _ _ _)
      top_unique := fun v t₁ t₂ ht₁ htop₁ ht₂ htop₂ ↦ by
        rcases v with i | ⟨B, hBS⟩
        · have hchar : ∀ t : Fin (N + 1), Sum.inl i ∈ bagFn t → t.val = m + i.val + 1 := by
            intro t ht
            dsimp only [bagFn] at ht
            split_ifs at ht with ht0 htm htd h0
            · exact absurd ht (Finset.notMem_empty _)
            · simp at ht
            · simp only [Finset.mem_insert, Sum.inl.injEq, Finset.mem_image,
                reduceCtorEq, and_false, exists_false, or_false] at ht
              have := congrArg Fin.val ht
              dsimp at this; omega
            · simp at ht
            · exact absurd ht (Finset.notMem_empty _)
          exact Fin.ext ((hchar t₁ ht₁).trans (hchar t₂ ht₂).symm)
        · by_cases hBne : B.Nonempty
          · have hBSne : B ∈ Sne := Finset.mem_filter.mpr ⟨hBS, hBne⟩
            have hchar : ∀ t : Fin (N + 1), Sum.inr ⟨B, hBS⟩ ∈ bagFn t →
                (t = 0 ∨ Sum.inr ⟨B, hBS⟩ ∉ bagFn (parentFn t)) →
                t.val = (idxOf hBSne).val + 1 := by
              intro t ht htop
              dsimp only [bagFn] at ht
              split_ifs at ht with ht0 htm htd h0
              · exact absurd ht (Finset.notMem_empty _)
              · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Sum.inr.injEq, Subtype.ext_iff] at ht
                rcases ht with ⟨⟨B', hB'⟩, hAB', hBB'⟩
                dsimp at hAB' hBB'; rw [hBB'] at hAB'
                let A := L[t.val - 1]'(by omega)
                by_cases hAB : A = B
                · have hk : idxOf hBSne = ⟨t.val - 1, by omega⟩ := by
                    have h1 : L[(idxOf hBSne).val] = L[t.val - 1] :=
                      (hidxOf_spec hBSne).trans hAB.symm
                    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp h1)
                  have := congrArg Fin.val hk
                  dsimp at this; omega
                · exfalso
                  have hAssB : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hAB', hAB⟩
                  have hss : (strictSup A).Nonempty := ⟨B, Finset.mem_filter.mpr ⟨hBSne, hAssB⟩⟩
                  have hAne : A.Nonempty :=
                    (Finset.mem_filter.mp ((hL_mem A).mp (List.getElem_mem _))).2
                  rcases htop with rfl | hnotp
                  · exact ht0 rfl
                  · apply hnotp
                    dsimp only [parentFn]
                    rw [dite_eq_right ht0, dite_eq_left htm, dite_eq_left hss]
                    set P := (hmin_strictSup hAne hss).choose
                    have hPspec := (hmin_strictSup hAne hss).choose_spec
                    have hP : P ∈ Sne := (Finset.mem_filter.mp hPspec.1).1
                    have hPB : P ⊆ B := hPspec.2 B (Finset.mem_filter.mpr ⟨hBSne, hAssB⟩)
                    dsimp only [bagFn]
                    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                    simp only [Nat.add_sub_cancel, hidxOf_spec hP, Finset.mem_image,
                      Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨⟨B, hBS⟩, hPB, rfl⟩
              · exfalso
                simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
                  Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
                  Subtype.ext_iff] at ht
                rcases ht with ⟨⟨B', hB'⟩, hiB', hBB'⟩
                dsimp at hiB' hBB'; rw [hBB'] at hiB'
                let i : Fin d := ⟨t.val - m - 1, by omega⟩
                have hci : (contSet i).Nonempty := ⟨B, Finset.mem_filter.mpr ⟨hBSne, hiB'⟩⟩
                rcases htop with rfl | hnotp
                · exact ht0 rfl
                · apply hnotp
                  dsimp only [parentFn]
                  rw [dite_eq_right ht0, dite_eq_right htm, dite_eq_left htd, dite_eq_left hci]
                  set M := (hmin_contSet i hci).choose
                  have hMspec := (hmin_contSet i hci).choose_spec
                  have hM : M ∈ Sne := (Finset.mem_filter.mp hMspec.1).1
                  have hMB : M ⊆ B := hMspec.2 B (Finset.mem_filter.mpr ⟨hBSne, hiB'⟩)
                  dsimp only [bagFn]
                  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                  simp only [Nat.add_sub_cancel, hidxOf_spec hM, Finset.mem_image,
                    Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨⟨B, hBS⟩, hMB, rfl⟩
              · simp only [Finset.mem_singleton, Sum.inr.injEq, Subtype.ext_iff] at ht
                exact absurd ht (Finset.nonempty_iff_ne_empty.mp hBne)
              · exact absurd ht (Finset.notMem_empty _)
            exact Fin.ext ((hchar t₁ ht₁ htop₁).trans (hchar t₂ ht₂ htop₂).symm)
          · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
            subst hB0
            have hchar : ∀ t : Fin (N + 1), Sum.inr ⟨∅, hBS⟩ ∈ bagFn t → t.val = N := by
              intro t ht
              dsimp only [bagFn] at ht
              split_ifs at ht with ht0 htm htd
              · exact absurd ht (Finset.notMem_empty _)
              · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Sum.inr.injEq, Subtype.ext_iff] at ht
                rcases ht with ⟨⟨B', _⟩, hsub, rfl⟩
                have hAne := (Finset.mem_filter.mp ((hL_mem L[t.val - 1]).mp
                  (List.getElem_mem _))).2
                exact absurd (Finset.subset_empty.mp hsub) (Finset.nonempty_iff_ne_empty.mp hAne)
              · simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
                  Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
                  Subtype.ext_iff] at ht
                rcases ht with ⟨⟨B', _⟩, hmem, rfl⟩
                exact absurd hmem (Finset.notMem_empty _)
              · omega
            exact Fin.ext ((hchar t₁ ht₁).trans (hchar t₂ ht₂).symm) }
  refine SimpleGraph.treewidth_le_iff_exists_rooted.mpr ⟨N, R, ?_⟩
  rw [SimpleGraph.RootedTreeDecomposition.width_le_iff]
  intro t
  dsimp only [R, bagFn]
  split_ifs with ht0 htm htd h0
  · exact Nat.zero_le _
  · set A := L[t.val - 1]'(by omega)
    have hAne : A.Nonempty := (Finset.mem_filter.mp ((hL_mem A).mp (List.getElem_mem _))).2
    let C : Finset (Finset (Fin d)) := S.filter (fun B ↦ A ⊆ B)
    have hcard_eq : ((Finset.univ.filter fun B : {B // B ∈ S} ↦ A ⊆ B.1).image
        (Sum.inr : {B // B ∈ S} → Fin d ⊕ {B // B ∈ S})).card ≤ C.card := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
      intro ⟨B, hBS⟩ hB
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hBS, hB⟩)
    have hC_le : C.card ≤ laminarDepth S :=
      card_le_laminarDepth (Finset.filter_subset _ S) (hchain_sup hAne)
    exact (hcard_eq.trans hC_le).trans (Nat.le_succ _)
  · let i : Fin d := ⟨t.val - m - 1, by omega⟩
    let C : Finset (Finset (Fin d)) := S.filter (fun B ↦ i ∈ B)
    have hcard_eq : ((Finset.univ.filter fun B : {B // B ∈ S} ↦ i ∈ B.1).image
        (Sum.inr : {B // B ∈ S} → Fin d ⊕ {B // B ∈ S})).card ≤ C.card := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
      intro ⟨B, hBS⟩ hB
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hBS, hB⟩)
    have hC_le : C.card ≤ laminarDepth S :=
      card_le_laminarDepth (Finset.filter_subset _ S) (hchain_mem i)
    calc (insert (Sum.inl i) ((Finset.univ.filter fun B : {B // B ∈ S} ↦ i ∈ B.1).image
          (Sum.inr : {B // B ∈ S} → Fin d ⊕ {B // B ∈ S}))).card
        ≤ ((Finset.univ.filter fun B : {B // B ∈ S} ↦ i ∈ B.1).image
          (Sum.inr : {B // B ∈ S} → Fin d ⊕ {B // B ∈ S})).card + 1 := Finset.card_insert_le _ _
      _ ≤ laminarDepth S + 1 := Nat.add_le_add_right (hcard_eq.trans hC_le) 1
  · simp
  · exact Nat.zero_le _

/-- **Proposition (`prop:treewidth_laminar`, tightness, `main.tex:832-833`)**: for every `w : ℕ`,
there exists a laminar family `S` over `Fin (2 * w)` with `laminarDepth S = w` and
`familyTreewidth (hierarchicalQueries S) = w`. -/
theorem treewidth_laminar_tight (w : ℕ) :
    ∃ S : Finset (Finset (Fin (2 * w))),
      IsLaminar S ∧
      laminarDepth S = w ∧
      familyTreewidth (hierarchicalQueries S) = w := by
  let prefixSet : Fin w → Finset (Fin (2 * w)) :=
    fun ℓ ↦ Finset.univ.filter fun i : Fin (2 * w) ↦ i.val < w + ℓ.val + 1
  have hprefix_mono : ∀ {a b : Fin w}, a ≤ b → prefixSet a ⊆ prefixSet b := by
    intro a b hab i hi
    simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hprefix_inj : Function.Injective prefixSet := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (⟨w + b.val, by omega⟩ : Fin (2 * w)) ∈ prefixSet b := by
        simp [prefixSet]
      rw [← hab] at hmem
      simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      omega
    · have hmem : (⟨w + a.val, by omega⟩ : Fin (2 * w)) ∈ prefixSet a := by
        simp [prefixSet]
      rw [hab] at hmem
      simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      omega
  let S : Finset (Finset (Fin (2 * w))) := Finset.univ.image prefixSet
  have hlam : IsLaminar S := by
    intro A hA B hB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
    rcases le_total a b with hab | hba
    · exact Finset.NestedOrDisjoint.of_subset (hprefix_mono hab)
    · exact Finset.NestedOrDisjoint.of_superset (hprefix_mono hba)
  have hScard : S.card = w := by
    rw [Finset.card_image_of_injective _ hprefix_inj, Finset.card_univ, Fintype.card_fin]
  have hdepth : laminarDepth S = w := by
    apply le_antisymm
    · classical
      unfold laminarDepth
      rw [Finset.sup_le_iff]
      intro C hC
      simp only [Finset.mem_filter, Finset.mem_powerset] at hC
      exact (Finset.card_le_card hC.1).trans_eq hScard
    · calc w = S.card := hScard.symm
        _ ≤ laminarDepth S := card_le_laminarDepth Finset.Subset.rfl fun A hA B hB ↦ by
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
            rcases le_total a b with hab | hba
            · exact Or.inl (hprefix_mono hab)
            · exact Or.inr (hprefix_mono hba)
  refine ⟨S, hlam, hdepth, le_antisymm ?_ ?_⟩
  · exact (treewidth_laminar_le_depth hlam).trans_eq hdepth
  · let f : completeBipartite w w →g incidenceGraph (hierarchicalQueries S) :=
      { toFun := fun u ↦ match u with
          | Sum.inl i => Sum.inl ⟨i.val, by omega⟩
          | Sum.inr ℓ => Sum.inr ⟨prefixSet ℓ, Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)⟩
        map_rel' := by
          intro u v huv
          rcases u with i | ℓ <;> rcases v with i' | ℓ'
          · simp [completeBipartite] at huv
          · rw [incidenceGraph_adj_inl_inr]
            simp only [hierarchicalQueries, scope_monotoneDisj, prefixSet, Finset.mem_filter,
              Finset.mem_univ, true_and]
            omega
          · rw [incidenceGraph_adj_inr_inl]
            simp only [hierarchicalQueries, scope_monotoneDisj, prefixSet, Finset.mem_filter,
              Finset.mem_univ, true_and]
            omega
          · simp [completeBipartite] at huv }
    have hf_inj : Function.Injective f := by
      intro u v huv
      rcases u with i | ℓ <;> rcases v with i' | ℓ'
      · change (Sum.inl ⟨i.val, _⟩ : Fin (2 * w) ⊕ {A // A ∈ S}) = Sum.inl ⟨i'.val, _⟩ at huv
        injection huv with h; exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val h))
      · simp [f] at huv
      · simp [f] at huv
      · change (Sum.inr ⟨prefixSet ℓ, _⟩ : Fin (2 * w) ⊕ {A // A ∈ S}) =
            Sum.inr ⟨prefixSet ℓ', _⟩ at huv
        injection huv with h; exact congrArg Sum.inr (hprefix_inj (congrArg Subtype.val h))
    have hK := SimpleGraph.treewidth_le_of_hom f hf_inj
    rw [treewidth_completeBipartite, min_self] at hK
    exact hK

private theorem card_laminar_le_of_subset {α : Type*} :
    ∀ (n : ℕ) (U : Finset α) (S : Finset (Finset α)),
      U.card = n → (∀ A ∈ S, A ⊆ U ∧ A.Nonempty) → IsLaminar S → S.card ≤ 2 * n - 1 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U S hU hsub hlam
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hU0 : U = ∅ := Finset.card_eq_zero.mp hU
      have hS0 : S = ∅ := by
        ext A; simp only [Finset.notMem_empty, iff_false]
        intro hA
        obtain ⟨hAU, hAne⟩ := hsub A hA
        rw [hU0, Finset.subset_empty] at hAU
        exact Finset.nonempty_iff_ne_empty.mp hAne hAU
      simp [hS0]
    · let S' : Finset (Finset α) := S.erase U
      have hScard : S.card ≤ S'.card + 1 := by
        have hsubU : S ⊆ insert U S' := fun A hA ↦ by
          by_cases hAU : A = U
          · rw [hAU]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hAU, hA⟩)
        exact (Finset.card_le_card hsubU).trans (Finset.card_insert_le _ _)
      by_cases hS'ne : S'.Nonempty
      · obtain ⟨M, hMS', hMmax⟩ := Finset.exists_max_image S' Finset.card hS'ne
        have hMS : M ∈ S := Finset.mem_of_mem_erase hMS'
        have hMneU : M ≠ U := (Finset.mem_erase.mp hMS').1
        have hMU : M ⊆ U := (hsub M hMS).1
        have hMne : M.Nonempty := (hsub M hMS).2
        have hMssU : M ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hMU, hMneU⟩
        have hMlt : M.card < n := hU ▸ Finset.card_lt_card hMssU
        have hMpos : 0 < M.card := Finset.card_pos.mpr hMne
        have hUMcard : (U \ M).card = n - M.card := by
          rw [Finset.card_sdiff_of_subset hMU, hU]
        have hUMlt : (U \ M).card < n := by omega
        let S₁ : Finset (Finset α) := S'.filter (· ⊆ M)
        let S₂ : Finset (Finset α) := S'.filter (Disjoint · M)
        have hdisj12 : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro A hA1 hA2
          simp only [S₁, S₂, Finset.mem_filter] at hA1 hA2
          have hAne := (hsub A (Finset.mem_of_mem_erase hA1.1)).2
          have hA0 : A = ∅ := disjoint_self.mp (hA2.2.mono_right hA1.2)
          exact Finset.nonempty_iff_ne_empty.mp hAne hA0
        have hunion : S' ⊆ S₁ ∪ S₂ := by
          intro A hA
          rw [Finset.mem_union]
          rcases Finset.nestedOrDisjoint_def.mp (hlam A (Finset.mem_of_mem_erase hA) M hMS) with
              hAM | hMA | hdisj
          · exact Or.inl (Finset.mem_filter.mpr ⟨hA, hAM⟩)
          · have hle : A.card ≤ M.card := hMmax A hA
            have heq : M = A := Finset.eq_of_subset_of_card_le hMA hle
            exact Or.inl (Finset.mem_filter.mpr ⟨hA, heq.symm.subset⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hA, hdisj⟩)
        have hS'le : S'.card ≤ S₁.card + S₂.card := by
          rw [← Finset.card_union_of_disjoint hdisj12]
          exact Finset.card_le_card hunion
        have h1 := ih M.card hMlt M S₁ rfl
          (fun A hA ↦ ⟨(Finset.mem_filter.mp hA).2,
            (hsub A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)).2⟩)
          (fun A hA B hB ↦ hlam A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
            B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1))
        have h2 := ih (U \ M).card hUMlt (U \ M) S₂ rfl
          (fun A hA ↦ by
            have hA' := Finset.mem_filter.mp hA
            have hAS := Finset.mem_of_mem_erase hA'.1
            exact ⟨Finset.subset_sdiff.mpr ⟨(hsub A hAS).1, hA'.2⟩, (hsub A hAS).2⟩)
          (fun A hA B hB ↦ hlam A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
            B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1))
        omega
      · have hS'0 : S' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS'ne
        rw [hS'0, Finset.card_empty] at hScard
        omega

/-- Cardinality bound for nonempty laminar families on `Fin d` (`main.tex:835`):
`|S| ≤ 2 d - 1`. -/
theorem card_laminar_le {d : ℕ} {S : Finset (Finset (Fin d))}
    (hne : ∀ A ∈ S, A.Nonempty) (hlam : IsLaminar S) :
    S.card ≤ 2 * d - 1 :=
  card_laminar_le_of_subset d Finset.univ S (by simp)
    (fun A hA ↦ ⟨Finset.subset_univ A, hne A hA⟩) hlam

/-! ### Case-2 Public Refutation of `thm:noisy_LP_hierarchical_queries` (`main.tex:837-842`) -/

/-- Depth-1 singleton laminar family `{{0}, {1}, ..., {d - 1}}` on `Fin d`. -/
@[expose] def singletonLaminar (d : ℕ) : Finset (Finset (Fin d)) :=
  Finset.univ.image fun i : Fin d ↦ ({i} : Finset (Fin d))

/-- **Standing-hypothesis non-vacuity witness** for the refutation of
`thm:noisy_LP_hierarchical_queries`: for every `d ≥ 1`, `singletonLaminar d` is a nonempty
laminar family of cardinality `d`, depth `h = 1`, and treewidth `1`. -/
theorem hierarchical_singleton_standing_witness {d : ℕ} (hd : 0 < d) :
    IsLaminar (singletonLaminar d) ∧
    (∀ A ∈ singletonLaminar d, A.Nonempty) ∧
    (singletonLaminar d).card = d ∧
    laminarDepth (singletonLaminar d) = 1 ∧
    familyTreewidth (hierarchicalQueries (singletonLaminar d)) = 1 := by
  have hlam : IsLaminar (singletonLaminar d) := by
    intro A hA B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    by_cases hij : i = j
    · subst hij; exact Finset.NestedOrDisjoint.of_subset Finset.Subset.rfl
    · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_singleton.mpr hij)
  have hne : ∀ A ∈ singletonLaminar d, A.Nonempty := by
    intro A hA; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact Finset.singleton_nonempty i
  have hcard : (singletonLaminar d).card = d := by
    rw [singletonLaminar, Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.card_univ, Fintype.card_fin]
  have hdepth : laminarDepth (singletonLaminar d) = 1 := by
    apply le_antisymm
    · classical
      unfold laminarDepth
      rw [Finset.sup_le_iff]
      intro C hC
      simp only [Finset.mem_filter, Finset.mem_powerset] at hC
      refine Finset.card_le_one.mpr fun A hA B hB ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hC.1 hA)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hC.1 hB)
      rcases hC.2 {i} hA {j} hB with hij | hji
      · rw [Finset.singleton_subset_iff, Finset.mem_singleton] at hij; rw [hij]
      · rw [Finset.singleton_subset_iff, Finset.mem_singleton] at hji; rw [hji]
    · let s0 : Finset (Fin d) := {⟨0, hd⟩}
      have hmem : s0 ∈ singletonLaminar d := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have := card_le_laminarDepth (C := ({s0} : Finset (Finset (Fin d))))
        (Finset.singleton_subset_iff.mpr hmem) (fun A hA B hB ↦ by
          rw [Finset.mem_singleton] at hA hB; subst hA; subst hB; exact Or.inl Finset.Subset.rfl)
      simpa using this
  have htw_ge : 1 ≤ familyTreewidth (hierarchicalQueries (singletonLaminar d)) := by
    by_contra hlt
    have h0 : familyTreewidth (hierarchicalQueries (singletonLaminar d)) = 0 := by omega
    have hbot := SimpleGraph.treewidth_eq_zero_iff.mp h0
    have hmem : ({⟨0, hd⟩} : Finset (Fin d)) ∈ singletonLaminar d :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hadj : (incidenceGraph (hierarchicalQueries (singletonLaminar d))).Adj
        (Sum.inl ⟨0, hd⟩) (Sum.inr ⟨{⟨0, hd⟩}, hmem⟩) := by
      rw [incidenceGraph_adj_inl_inr]
      simp [hierarchicalQueries, scope_monotoneDisj]
    rw [hbot] at hadj
    exact hadj
  exact ⟨hlam, hne, hcard, hdepth,
    le_antisymm ((treewidth_laminar_le_depth hlam).trans_eq hdepth) htw_ge⟩

private theorem sq_le_two_pow_of_four_le : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
    calc (k + 1) * (k + 1) ≤ 2 * (k * k) := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

/-- **Case-2 Public Refutation of `thm:noisy_LP_hierarchical_queries` (`main.tex:837-842`)**:
for EVERY constant `C > 0`, there exist a dimension `d ≥ 2`, sample size `n ≥ 1`, and depth-1
laminar family `S = singletonLaminar d` (`|S| = d`, `h = 1`, `ε = 1`, `δ = 0`) for which NO
`(1, 0)`-differentially private synthetic data generator `M : Dataset n d → PMF (List (Domain d))`
achieves expected `ℓ∞`-error `≤ C · (1 · ln d) / (n · 1)`. Proved unconditionally on standard Lean
axioms via `Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals`. -/
theorem not_noisy_LP_hierarchical_queries (C : ℝ) (hC : 0 < C) :
    ∃ (d n : ℕ) (_ : 2 ≤ d) (_ : 1 ≤ n),
      IsLaminar (singletonLaminar d) ∧
      laminarDepth (singletonLaminar d) = 1 ∧
      (singletonLaminar d).card = d ∧
      ∀ M : Dataset n d → PMF (List (Domain d)),
        DifferentiallyPrivate HammingAdjacent M 1 0 →
        ∃ X : Dataset n d,
          C * (1 * Real.log (d : ℝ)) / ((n : ℝ) * 1) <
            expectedListQueryError (hierarchicalQueries (singletonLaminar d)) X (M X) := by
  let k : ℕ := Nat.ceil (20 * C) + 10
  let d : ℕ := 2 ^ k
  have hk_ge : 10 ≤ k := by omega
  have hd_ge : 2 ≤ d := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [d] using this
  have hd_pos : 0 < d := by omega
  let n : ℕ := Nat.ceil (5 * C * Real.log (d : ℝ)) + 1
  have hn_ge : 1 ≤ n := by omega
  have hwit := hierarchical_singleton_standing_witness hd_pos
  refine ⟨d, n, hd_ge, hn_ge, hwit.1, hwit.2.2.2.1, hwit.2.2.1, fun M hM ↦ ?_⟩
  by_contra h_all
  push Not at h_all
  have hlogd_eq : Real.log (d : ℝ) = (k : ℝ) * Real.log 2 := by
    dsimp only [d]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogd_pos : 0 < Real.log (d : ℝ) := by rw [hlogd_eq]; positivity
  have hbound_lt : C * (1 * Real.log (d : ℝ)) / ((n : ℝ) * 1) < 1 / 4 := by
    have hn_gt : 5 * C * Real.log (d : ℝ) < (n : ℝ) := by
      have hceil : 5 * C * Real.log (d : ℝ) ≤ (Nat.ceil (5 * C * Real.log (d : ℝ)) : ℝ) :=
        Nat.le_ceil _
      have hn_cast : (n : ℝ) = (Nat.ceil (5 * C * Real.log (d : ℝ)) : ℝ) + 1 := by
        dsimp only [n]; push_cast; rfl
      linarith only [hceil, hn_cast]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hprod_pos : 0 < C * Real.log (d : ℝ) := mul_pos hC hlogd_pos
    rw [mul_one, one_mul, div_lt_iff₀ hn_pos]
    linarith only [hn_gt, hprod_pos]
  let post : List (Domain d) → (Fin d → ℝ) :=
    fun Y i ↦ (n : ℝ) * listQueryAvg (fun x ↦ x i) Y
  let A : Dataset n d → PMF (Fin d → ℝ) := fun X ↦ (M X).map post
  have hA_dp : DifferentiallyPrivate HammingAdjacent A 1 0 := by
    intro X X' hXX' E
    change ((M X).map post).toOuterMeasure E ≤ _
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    exact hM hXX' (post ⁻¹' E)
  have hA_acc : ∀ X : Dataset n d,
      2⁻¹ ≤ (A X).toOuterMeasure (Cslib.Privacy.accurateMarginals X) := by
    intro X
    let F := hierarchicalQueries (singletonLaminar d)
    let Good : Set (List (Domain d)) := {Y | listQueryError F X Y < 1 / 2}
    let Bad : Set (List (Domain d)) := Goodᶜ
    have hGood_sub : Good ⊆ post ⁻¹' Cslib.Privacy.accurateMarginals X := by
      intro Y hY
      rw [Set.mem_preimage, Cslib.Privacy.mem_accurateMarginals]
      intro i
      have hmem : ({i} : Finset (Fin d)) ∈ singletonLaminar d :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      let q : {S // S ∈ singletonLaminar d} := ⟨{i}, hmem⟩
      have hfq : F q = fun x ↦ x i := by
        ext x; apply Bool.eq_iff_iff.mpr
        simp [F, hierarchicalQueries, monotoneDisj_eq_true_iff, q]
      have hq_le : |listQueryAvg (F q) Y - queryAvg (F q) X| ≤ listQueryError F X Y := by
        rw [abs_sub_comm]
        exact abs_sub_le_listQueryError F X Y q
      have herr_lt : |listQueryAvg (fun x ↦ x i) Y - queryAvg (fun x ↦ x i) X| < 1 / 2 := by
        rw [← hfq]; exact lt_of_le_of_lt hq_le hY
      have hmarg : Cslib.Privacy.oneWayMarginals X i = (n : ℝ) * queryAvg (fun x ↦ x i) X := by
        rw [Cslib.Privacy.oneWayMarginals_apply, queryAvg_eq_sum_div]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ hn0]
        have hsum : (∑ j : Fin n, boolToReal (X j i)) =
            ((Finset.univ.filter fun j : Fin n ↦ X j i = true).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          cases X j i <;> simp
        exact hsum.symm
      rw [hmarg]
      dsimp only [post]
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [← mul_sub, abs_mul, abs_of_pos hn_pos, Fintype.card_fin]
      have hmul := mul_lt_mul_of_pos_left herr_lt hn_pos
      linarith only [hmul]
    have hExp_lt : expectedListQueryError F X (M X) < 1 / 4 :=
      lt_of_le_of_lt (h_all X) hbound_lt
    have hBad_lt : ((M X).toOuterMeasure Bad).toReal < 1 / 2 := by
      have hsum_pmf : Summable fun Y : List (Domain d) ↦ (M X Y).toReal :=
        ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
      have hsum_bad : Summable fun Y : List (Domain d) ↦
          if Y ∈ Bad then (M X Y).toReal else 0 :=
        hsum_pmf.of_nonneg_of_le
          (fun Y ↦ by by_cases h : Y ∈ Bad <;> simp [h, ENNReal.toReal_nonneg])
          (fun Y ↦ by by_cases h : Y ∈ Bad <;> simp [h, ENNReal.toReal_nonneg])
      have hsum_err : Summable fun Y : List (Domain d) ↦
          (M X Y).toReal * listQueryError F X Y :=
        hsum_pmf.of_nonneg_of_le
          (fun Y ↦ mul_nonneg ENNReal.toReal_nonneg (listQueryError_nonneg F X Y))
          (fun Y ↦ by
            have hle1 : listQueryError F X Y ≤ 1 := listQueryError_le_one F X Y
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg)
      have hBad_eq : ((M X).toOuterMeasure Bad).toReal =
          ∑' Y : List (Domain d), if Y ∈ Bad then (M X Y).toReal else 0 := by
        rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun Y ↦ by
          by_cases h : Y ∈ Bad <;> simp [h, PMF.apply_ne_top])]
        refine tsum_congr fun Y ↦ ?_
        by_cases h : Y ∈ Bad <;> simp [h]
      have hmarkov : (1 / 2 : ℝ) * ((M X).toOuterMeasure Bad).toReal ≤
          expectedListQueryError F X (M X) := by
        rw [hBad_eq, expectedListQueryError_eq_tsum, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun Y ↦ ?_) (hsum_bad.mul_left _) hsum_err
        by_cases hY : Y ∈ Bad
        · rw [ite_eq_left hY, mul_comm]
          exact mul_le_mul_of_nonneg_left (not_lt.mp hY) ENNReal.toReal_nonneg
        · rw [ite_eq_right hY, mul_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (listQueryError_nonneg F X Y)
      linarith only [hmarkov, hExp_lt]
    have hcomp : (M X).toOuterMeasure Good + (M X).toOuterMeasure Bad = 1 := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
      calc ∑' Y, (Good.indicator (M X) Y + Bad.indicator (M X) Y)
          = ∑' Y, M X Y := tsum_congr fun Y ↦ by by_cases h : Y ∈ Good <;> simp [Bad, h]
        _ = 1 := PMF.tsum_coe (M X)
    have hGood_ge : (2⁻¹ : ℝ≥0∞) ≤ (M X).toOuterMeasure Good := by
      have hBad_ne : (M X).toOuterMeasure Bad ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hcomp]; exact le_add_self)
      have hGood_ne : (M X).toOuterMeasure Good ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hcomp]; exact le_self_add)
      have hsum_real :
          ((M X).toOuterMeasure Good).toReal + ((M X).toOuterMeasure Bad).toReal = 1 := by
        rw [← ENNReal.toReal_add hGood_ne hBad_ne, hcomp, ENNReal.toReal_one]
      have hGood_real : (1 / 2 : ℝ) ≤ ((M X).toOuterMeasure Good).toReal :=
        by linarith only [hsum_real, hBad_lt]
      have h12 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [h12, ← ENNReal.ofReal_toReal hGood_ne]
      exact ENNReal.ofReal_le_ofReal hGood_real
    calc (2⁻¹ : ℝ≥0∞) ≤ (M X).toOuterMeasure Good := hGood_ge
      _ ≤ (M X).toOuterMeasure (post ⁻¹' Cslib.Privacy.accurateMarginals X) :=
          ((M X).toOuterMeasure).mono hGood_sub
      _ = (A X).toOuterMeasure (Cslib.Privacy.accurateMarginals X) := by
          dsimp only [A]; rw [PMF.toOuterMeasure_map_apply]
  have hpack := hA_dp.log_two_mul_le_of_oneWayMarginals hA_acc
  simp only [Fintype.card_fin, mul_one] at hpack
  have hn_le : (n : ℝ) ≤ 5 * C * ((k : ℝ) * Real.log 2) + 2 := by
    have hceil : (Nat.ceil (5 * C * Real.log (d : ℝ)) : ℝ) < 5 * C * Real.log (d : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hn_cast : (n : ℝ) = (Nat.ceil (5 * C * Real.log (d : ℝ)) : ℝ) + 1 := by
      dsimp only [n]; push_cast; rfl
    rw [hlogd_eq] at hceil hn_cast
    linarith only [hceil, hn_cast]
  have hsq : (k : ℝ) * (k : ℝ) ≤ (d : ℝ) := by
    have := sq_le_two_pow_of_four_le k (by omega)
    exact_mod_cast this
  have hk_ge_C : 20 * C + 10 ≤ (k : ℝ) := by
    have h1 : 20 * C ≤ (Nat.ceil (20 * C) : ℝ) := Nat.le_ceil _
    have h2 : (k : ℝ) = (Nat.ceil (20 * C) : ℝ) + 10 := by dsimp only [k]; push_cast; rfl
    linarith only [h1, h2]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith only [this]
  have hk_pos : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have h1 : 5 * C * (k : ℝ) + 4 < (d : ℝ) - 1 := by
    nlinarith only [hsq, hk_ge_C, hk_pos, hC]
  have h2 : (5 * C * (k : ℝ) + 4) * Real.log 2 < ((d : ℝ) - 1) * Real.log 2 :=
    mul_lt_mul_of_pos_right h1 hlog2_pos
  have h3 : 2 < 4 * Real.log 2 := by linarith only [hlog2_gt]
  linarith only [hpack, hn_le, h2, h3]

end Papers.arxiv_2606_11283
