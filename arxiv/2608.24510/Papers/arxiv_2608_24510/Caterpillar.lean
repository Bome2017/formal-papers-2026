module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Caterpillar Layout Theory

Establishes the equivalence between graph-theoretic caterpillars (`IsCaterpillar`) and
constructive spine-and-legs layouts (`CaterpillarLayout`), proves exact distance and degree
formulas (`dist_toSimpleGraph`, `degree_toSimpleGraph_of_isLeg`,
`degree_toSimpleGraph_spineVert`), acyclicity and treehood (`toSimpleGraph_isTree`,
`toSimpleGraph_isCaterpillar`), converse layout existence
(`exists_nonleaf_layout_of_isCaterpillar`, `exists_layout_of_isCaterpillar`,
`exists_layout_len_ge_two_of_isCaterpillar`), and layout surgery operations (`reverse`,
`mapEquiv`, `swapVerts`, `moveLeg`).
-/

public section

namespace Papers.arxiv_2608_24510

namespace CaterpillarLayout

/-! ### Basic properties of `CaterpillarLayout` -/

theorem spine_length_pos {V : Type*} (L : CaterpillarLayout V) : 0 < L.spine.length :=
  List.length_pos_of_ne_nil L.spine_ne_nil

theorem nonempty_of_layout {V : Type*} (L : CaterpillarLayout V) : Nonempty V :=
  ⟨L.spineVert ⟨0, L.spine_length_pos⟩⟩

theorem spineVert_injective {V : Type*} (L : CaterpillarLayout V) :
    Function.Injective L.spineVert := by
  intro i j h
  exact (List.Nodup.get_inj_iff L.spine_nodup).mp h

theorem segIdx_spineVert {V : Type*} (L : CaterpillarLayout V) (i : Fin L.spine.length) :
    L.segIdx (L.spineVert i) = i :=
  L.segIdx_spine i

theorem isSpine_spineVert {V : Type*} (L : CaterpillarLayout V) (i : Fin L.spine.length) :
    L.IsSpine (L.spineVert i) :=
  (L.isSpine_iff _).mpr (by rw [L.segIdx_spineVert])

theorem not_isLeg_spineVert {V : Type*} (L : CaterpillarLayout V) (i : Fin L.spine.length) :
    ¬L.IsLeg (L.spineVert i) := by
  rw [L.isLeg_iff_not_isSpine]
  exact not_not.mpr (L.isSpine_spineVert i)

theorem isSpine_iff_mem_spine {V : Type*} (L : CaterpillarLayout V) (v : V) :
    L.IsSpine v ↔ v ∈ L.spine := by
  rw [L.isSpine_iff]
  constructor
  · intro h
    rw [← h]
    exact List.get_mem _ _
  · intro h
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
    exact (L.isSpine_iff _).mp (L.isSpine_spineVert i)

theorem isSpine_or_isLeg {V : Type*} (L : CaterpillarLayout V) (v : V) :
    L.IsSpine v ∨ L.IsLeg v := by
  rw [L.isLeg_iff_not_isSpine]
  exact em _

theorem mem_legs_iff_isLeg {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) (v : V) :
    v ∈ L.legs i ↔ L.segIdx v = i ∧ L.IsLeg v := by
  rw [L.mem_legs, L.isLeg_iff]
  constructor
  · rintro ⟨hseg, hne⟩
    refine ⟨hseg, fun hsp ↦ hne ?_⟩
    rw [hseg] at hsp
    exact hsp.symm
  · rintro ⟨hseg, hleg⟩
    refine ⟨hseg, fun heq ↦ hleg ?_⟩
    rw [hseg, heq]

theorem segVerts_eq_insert_legs {V : Type*} [Fintype V] [DecidableEq V]
    (L : CaterpillarLayout V) (i : Fin L.spine.length) :
    L.segVerts i = insert (L.spineVert i) (L.legs i) := by
  ext v
  simp only [mem_segVerts, Finset.mem_insert, mem_legs]
  constructor
  · intro h
    by_cases hv : v = L.spineVert i
    · exact Or.inl hv
    · exact Or.inr ⟨h, hv⟩
  · rintro (rfl | ⟨h, -⟩)
    · exact L.segIdx_spineVert i
    · exact h

theorem spineVert_notMem_legs {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) :
    L.spineVert i ∉ L.legs i := by
  simp [mem_legs]

theorem card_segVerts_eq_card_legs_add_one {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) :
    (L.segVerts i).card = (L.legs i).card + 1 := by
  classical
  rw [L.segVerts_eq_insert_legs i, Finset.card_insert_of_notMem (L.spineVert_notMem_legs i)]

theorem sum_card_segVerts_eq_card {V : Type*} [Fintype V] (L : CaterpillarLayout V) :
    ∑ i : Fin L.spine.length, (L.segVerts i).card = Fintype.card V := by
  classical
  have hpart : ∀ v : V, v ∈ Finset.univ → L.segIdx v ∈ Finset.univ := fun _ _ ↦ Finset.mem_univ _
  have h := Finset.card_eq_sum_card_fiberwise (f := L.segIdx) (s := Finset.univ) (t := Finset.univ)
    hpart
  rw [Finset.card_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ext v
  simp [mem_segVerts]

theorem sum_card_legs_add_spine_eq_card {V : Type*} [Fintype V] (L : CaterpillarLayout V) :
    (∑ i : Fin L.spine.length, (L.legs i).card) + L.spine.length = Fintype.card V := by
  have h := L.sum_card_segVerts_eq_card
  simp only [card_segVerts_eq_card_legs_add_one, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact h

/-! ### Exact distance formula on `L.toSimpleGraph` -/

/-- Closed-form distance formula for a caterpillar layout `L`. -/
noncomputable def distFormula {V : Type*} (L : CaterpillarLayout V) (u v : V) : ℕ := by
  classical
  exact if u = v then 0 else
    Int.natAbs ((L.segIdx u : ℤ) - (L.segIdx v : ℤ)) +
      (if L.IsLeg u then 1 else 0) + (if L.IsLeg v then 1 else 0)

theorem adj_spineVert {V : Type*} (L : CaterpillarLayout V)
    (i j : Fin L.spine.length) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    L.toSimpleGraph.Adj (L.spineVert i) (L.spineVert j) :=
  (L.toSimpleGraph_adj _ _).mpr <| Or.inl ⟨L.isSpine_spineVert i, L.isSpine_spineVert j, by
    simpa only [L.segIdx_spineVert] using h⟩

theorem adj_leg_spineVert {V : Type*} (L : CaterpillarLayout V)
    {v : V} (hv : L.IsLeg v) :
    L.toSimpleGraph.Adj v (L.spineVert (L.segIdx v)) :=
  (L.toSimpleGraph_adj _ _).mpr <|
    Or.inr (Or.inr ⟨hv, L.isSpine_spineVert _, (L.segIdx_spineVert _).symm⟩)

private theorem exists_walk_spine {V : Type*} (L : CaterpillarLayout V)
    (i j : Fin L.spine.length) :
    ∃ p : L.toSimpleGraph.Walk (L.spineVert i) (L.spineVert j),
      p.length = Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  suffices ∀ d (a b : Fin L.spine.length), a.val + d = b.val →
      ∃ p : L.toSimpleGraph.Walk (L.spineVert a) (L.spineVert b), p.length = d by
    rcases le_total i.val j.val with hij | hji
    · obtain ⟨p, hp⟩ := this (j.val - i.val) i j (Nat.add_sub_of_le hij)
      refine ⟨p, ?_⟩; omega
    · obtain ⟨p, hp⟩ := this (i.val - j.val) j i (Nat.add_sub_of_le hji)
      refine ⟨p.reverse, ?_⟩
      simp only [SimpleGraph.Walk.length_reverse]; omega
  intro d
  induction d with
  | zero =>
    intro a b hab
    have h : a = b := Fin.ext (by omega)
    subst h
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ d ih =>
    intro a b hab
    let a' : Fin L.spine.length := ⟨a.val + 1, by omega⟩
    have hadj : L.toSimpleGraph.Adj (L.spineVert a) (L.spineVert a') :=
      L.adj_spineVert a a' (Or.inl rfl)
    obtain ⟨q, hq⟩ := ih a' b (by simp [a']; omega)
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

private theorem exists_walk_distFormula {V : Type*} (L : CaterpillarLayout V) (u v : V) :
    ∃ p : L.toSimpleGraph.Walk u v, p.length = L.distFormula u v := by
  classical
  by_cases huv : u = v
  · subst huv
    exact ⟨SimpleGraph.Walk.nil, by simp [distFormula]⟩
  obtain ⟨q, hq⟩ := L.exists_walk_spine (L.segIdx u) (L.segIdx v)
  by_cases hu : L.IsLeg u <;> by_cases hv : L.IsLeg v
  · have h1 : L.toSimpleGraph.Adj u (L.spineVert (L.segIdx u)) := L.adj_leg_spineVert hu
    have h2 : L.toSimpleGraph.Adj (L.spineVert (L.segIdx v)) v := (L.adj_leg_spineVert hv).symm
    refine ⟨SimpleGraph.Walk.cons h1 (q.concat h2), ?_⟩
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, hq, distFormula,
      huv, hu, hv, ↓reduceIte]
  · have hvsp : L.spineVert (L.segIdx v) = v := (L.isSpine_iff v).mp (by
      rw [L.isLeg_iff_not_isSpine] at hv; exact not_not.mp hv)
    have h1 : L.toSimpleGraph.Adj u (L.spineVert (L.segIdx u)) := L.adj_leg_spineVert hu
    refine ⟨SimpleGraph.Walk.cons h1 (q.copy rfl hvsp), ?_⟩
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hq, distFormula,
      huv, hu, hv, ↓reduceIte, add_zero]
  · have husp : L.spineVert (L.segIdx u) = u := (L.isSpine_iff u).mp (by
      rw [L.isLeg_iff_not_isSpine] at hu; exact not_not.mp hu)
    have h2 : L.toSimpleGraph.Adj (L.spineVert (L.segIdx v)) v := (L.adj_leg_spineVert hv).symm
    refine ⟨(q.copy husp rfl).concat h2, ?_⟩
    simp only [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_copy, hq, distFormula,
      huv, hu, hv, ↓reduceIte, add_zero]
  · have husp : L.spineVert (L.segIdx u) = u := (L.isSpine_iff u).mp (by
      rw [L.isLeg_iff_not_isSpine] at hu; exact not_not.mp hu)
    have hvsp : L.spineVert (L.segIdx v) = v := (L.isSpine_iff v).mp (by
      rw [L.isLeg_iff_not_isSpine] at hv; exact not_not.mp hv)
    refine ⟨q.copy husp hvsp, ?_⟩
    simp only [SimpleGraph.Walk.length_copy, hq, distFormula, huv, hu, hv, ↓reduceIte, add_zero]

private theorem distFormula_le_succ_of_adj {V : Type*} (L : CaterpillarLayout V)
    {u v : V} (h : L.toSimpleGraph.Adj u v) (w : V) :
    L.distFormula u w ≤ L.distFormula v w + 1 := by
  classical
  rw [L.toSimpleGraph_adj] at h
  by_cases huw : u = w
  · subst huw; simp [distFormula]
  by_cases hvw : v = w
  · subst hvw
    rcases h with ⟨hu, hv, hstep⟩ | ⟨hu, hv, hseg⟩ | ⟨hu, hv, hseg⟩
    · have hlu : ¬L.IsLeg u := fun hl ↦ (L.isLeg_iff_not_isSpine u).mp hl hu
      have hlv : ¬L.IsLeg v := fun hl ↦ (L.isLeg_iff_not_isSpine v).mp hl hv
      simp only [distFormula, huw, hlu, hlv, ↓reduceIte]
      omega
    · have hlu : ¬L.IsLeg u := fun hl ↦ (L.isLeg_iff_not_isSpine u).mp hl hu
      simp only [distFormula, huw, hlu, hv, hseg, ↓reduceIte]
      omega
    · have hlv : ¬L.IsLeg v := fun hl ↦ (L.isLeg_iff_not_isSpine v).mp hl hv
      simp only [distFormula, huw, hu, hlv, hseg, ↓reduceIte]
      omega
  rcases h with ⟨hu, hv, hstep⟩ | ⟨hu, hv, hseg⟩ | ⟨hu, hv, hseg⟩
  · have hlu : ¬L.IsLeg u := fun hl ↦ (L.isLeg_iff_not_isSpine u).mp hl hu
    have hlv : ¬L.IsLeg v := fun hl ↦ (L.isLeg_iff_not_isSpine v).mp hl hv
    simp only [distFormula, huw, hvw, hlu, hlv, ↓reduceIte]
    omega
  · have hlu : ¬L.IsLeg u := fun hl ↦ (L.isLeg_iff_not_isSpine u).mp hl hu
    simp only [distFormula, huw, hvw, hlu, hv, hseg, ↓reduceIte]
    omega
  · have hlv : ¬L.IsLeg v := fun hl ↦ (L.isLeg_iff_not_isSpine v).mp hl hv
    simp only [distFormula, huw, hvw, hu, hlv, hseg, ↓reduceIte]
    omega

theorem dist_toSimpleGraph_eq_distFormula {V : Type*} (L : CaterpillarLayout V) (u v : V) :
    L.toSimpleGraph.dist u v = L.distFormula u v := by
  obtain ⟨p, hp⟩ := L.exists_walk_distFormula u v
  have hle : L.toSimpleGraph.dist u v ≤ L.distFormula u v := hp ▸ L.toSimpleGraph.dist_le p
  have hreach : L.toSimpleGraph.Reachable u v := ⟨p⟩
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  have hge : L.distFormula u v ≤ q.length := by
    clear hle hreach hq p hp
    induction q with
    | nil => simp [distFormula]
    | @cons a b c hab r ih =>
      have hstep := L.distFormula_le_succ_of_adj hab c
      simp only [SimpleGraph.Walk.length_cons]
      omega
  omega

theorem dist_toSimpleGraph {V : Type*} (L : CaterpillarLayout V) {u v : V} (huv : u ≠ v) :
    L.toSimpleGraph.dist u v =
      Int.natAbs ((L.segIdx u : ℤ) - (L.segIdx v : ℤ)) +
        (by classical exact if L.IsLeg u then 1 else 0) +
        (by classical exact if L.IsLeg v then 1 else 0) := by
  classical
  rw [L.dist_toSimpleGraph_eq_distFormula, distFormula]
  simp only [huv, ↓reduceIte]

theorem toSimpleGraph_connected {V : Type*} (L : CaterpillarLayout V) :
    L.toSimpleGraph.Connected :=
  have : Nonempty V := L.nonempty_of_layout
  SimpleGraph.Connected.mk fun u v ↦
    let ⟨p, _⟩ := L.exists_walk_distFormula u v
    ⟨p⟩

/-! ### Exact degree formula on `L.toSimpleGraph` -/

theorem adj_iff_of_isLeg {V : Type*} (L : CaterpillarLayout V) {u : V} (hu : L.IsLeg u) (v : V) :
    L.toSimpleGraph.Adj u v ↔ v = L.spineVert (L.segIdx u) := by
  rw [L.toSimpleGraph_adj]
  constructor
  · rintro (⟨hsp, -, -⟩ | ⟨hsp, -, -⟩ | ⟨-, hv, hseg⟩)
    · exact absurd hsp ((L.isLeg_iff_not_isSpine u).mp hu)
    · exact absurd hsp ((L.isLeg_iff_not_isSpine u).mp hu)
    · rw [← (L.isSpine_iff v).mp hv, hseg]
  · rintro rfl
    exact (L.toSimpleGraph_adj _ _).mp (L.adj_leg_spineVert hu)

theorem degree_toSimpleGraph_of_isLeg {V : Type*} (L : CaterpillarLayout V)
    {u : V} (hu : L.IsLeg u) [Fintype (L.toSimpleGraph.neighborSet u)] :
    L.toSimpleGraph.degree u = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : L.toSimpleGraph.neighborFinset u = {L.spineVert (L.segIdx u)} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, L.adj_iff_of_isLeg hu]
  rw [hset, Finset.card_singleton]

theorem degree_toSimpleGraph_spineVert {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) [Fintype (L.toSimpleGraph.neighborSet (L.spineVert i))] :
    L.toSimpleGraph.degree (L.spineVert i) =
      (L.legs i).card + (if 0 < i.val then 1 else 0) +
        (if i.val + 1 < L.spine.length then 1 else 0) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let leftS : Finset V :=
    if h : 0 < i.val then {L.spineVert ⟨i.val - 1, by omega⟩} else ∅
  let rightS : Finset V :=
    if h : i.val + 1 < L.spine.length then {L.spineVert ⟨i.val + 1, h⟩} else ∅
  have hcardL : leftS.card = if 0 < i.val then 1 else 0 := by
    by_cases h : 0 < i.val <;> simp [leftS, h]
  have hcardR : rightS.card = if i.val + 1 < L.spine.length then 1 else 0 := by
    by_cases h : i.val + 1 < L.spine.length <;> simp [rightS, h]
  have hdisj1 : Disjoint (L.legs i) leftS := by
    rw [Finset.disjoint_left]
    intro v hv hvl
    by_cases h : 0 < i.val
    · simp only [leftS, h, ↓reduceDIte, Finset.mem_singleton] at hvl
      subst hvl
      have hseg := ((L.mem_legs i _).mp hv).1
      rw [L.segIdx_spineVert] at hseg
      have : i.val - 1 = i.val := congrArg Fin.val hseg
      omega
    · simp [leftS, h] at hvl
  have hdisj2 : Disjoint (L.legs i ∪ leftS) rightS := by
    rw [Finset.disjoint_left]
    intro v hv hvr
    by_cases h : i.val + 1 < L.spine.length
    · simp only [rightS, h, ↓reduceDIte, Finset.mem_singleton] at hvr
      subst hvr
      rcases Finset.mem_union.mp hv with hvleg | hvl
      · have hseg := ((L.mem_legs i _).mp hvleg).1
        rw [L.segIdx_spineVert] at hseg
        have : i.val + 1 = i.val := congrArg Fin.val hseg
        omega
      · by_cases hl : 0 < i.val
        · simp only [leftS, hl, ↓reduceDIte, Finset.mem_singleton] at hvl
          have heq := L.spineVert_injective hvl
          have : i.val + 1 = i.val - 1 := congrArg Fin.val heq
          omega
        · simp [leftS, hl] at hvl
    · simp [rightS, h] at hvr
  have hunion : L.toSimpleGraph.neighborFinset (L.spineVert i) =
      (L.legs i ∪ leftS) ∪ rightS := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, mem_legs]
    constructor
    · intro hadj
      rw [L.toSimpleGraph_adj] at hadj
      rcases hadj with ⟨-, hvsp, hstep⟩ | ⟨-, hvleg, hseg⟩ | ⟨hleg, -, -⟩
      · rw [L.segIdx_spineVert] at hstep
        rcases hstep with h1 | h2
        · refine Or.inr ?_
          have hlt : i.val + 1 < L.spine.length := by omega
          simp only [rightS, hlt, ↓reduceDIte, Finset.mem_singleton]
          have hidx : L.segIdx v = ⟨i.val + 1, hlt⟩ := Fin.ext (by dsimp only; omega)
          rw [← (L.isSpine_iff v).mp hvsp, hidx]
        · refine Or.inl (Or.inr ?_)
          have hpos : 0 < i.val := by omega
          simp only [leftS, hpos, ↓reduceDIte, Finset.mem_singleton]
          have hidx : L.segIdx v = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [← (L.isSpine_iff v).mp hvsp, hidx]
      · rw [L.segIdx_spineVert] at hseg
        refine Or.inl (Or.inl ⟨hseg.symm, fun heq ↦ (L.isLeg_iff v).mp hvleg ?_⟩)
        rw [← hseg, heq]
      · exact absurd (L.isSpine_spineVert i) ((L.isLeg_iff_not_isSpine _).mp hleg)
    · rintro ((⟨hseg, hne⟩ | hvl) | hvr)
      · refine (L.toSimpleGraph_adj _ _).mpr <| Or.inr (Or.inl ⟨L.isSpine_spineVert i,
          (L.isLeg_iff v).mpr fun hsp ↦ hne ?_, by rw [L.segIdx_spineVert, hseg]⟩)
        rw [hseg] at hsp
        exact hsp.symm
      · by_cases h : 0 < i.val
        · simp only [leftS, h, ↓reduceDIte, Finset.mem_singleton] at hvl
          subst hvl
          exact L.adj_spineVert i ⟨i.val - 1, by omega⟩ (Or.inr (by dsimp only; omega))
        · simp [leftS, h] at hvl
      · by_cases h : i.val + 1 < L.spine.length
        · simp only [rightS, h, ↓reduceDIte, Finset.mem_singleton] at hvr
          subst hvr
          exact L.adj_spineVert i ⟨i.val + 1, h⟩ (Or.inl rfl)
        · simp [rightS, h] at hvr
  rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hcardL, hcardR]

/-! ### Acyclicity, treehood, and caterpillar characterization -/

theorem toSimpleGraph_isAcyclic {V : Type*} (L : CaterpillarLayout V) :
    L.toSimpleGraph.IsAcyclic := by
  classical
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  have hallSpine : ∀ x ∈ c.support, L.IsSpine x := by
    intro x hx
    by_contra hnotsp
    have hleg : L.IsLeg x := (L.isLeg_iff_not_isSpine x).mpr hnotsp
    have hnot : ∀ a b, L.toSimpleGraph.Adj x a → L.toSimpleGraph.Adj x b → a = b := by
      intro a b ha hb
      rw [L.adj_iff_of_isLeg hleg] at ha hb
      exact ha.trans hb.symm
    let c' := c.rotate x hx
    have hc' : c'.IsCycle := hc.rotate hx
    cases hc'_eq : c' with
    | nil => exact hc'.ne_nil hc'_eq
    | @cons _ y _ hxy p =>
      cases hp_eq : p with
      | nil => exact SimpleGraph.ne_of_adj _ hxy rfl
      | @cons _ z _ hyz q =>
        have hpen_adj : L.toSimpleGraph.Adj x c'.penultimate :=
          (c'.adj_penultimate hc'.not_nil).symm
        have hpen_eq : c'.penultimate = y :=
          (hnot y c'.penultimate hxy hpen_adj).symm
        have hnodup : c'.edges.Nodup := hc'.edges_nodup
        have h1 : s(x, y) = s(c'.penultimate, x) := by rw [hpen_eq, Sym2.eq_swap]
        have htail : c'.edges = s(x, y) :: p.edges := by rw [hc'_eq]; rfl
        have hp_ne : ¬p.Nil := by rw [hp_eq]; simp
        have hp_edges_ne : p.edges ≠ [] := by rw [hp_eq]; simp
        have hpen_p : c'.penultimate = p.penultimate := by
          rw [hc'_eq]; cases hp_eq; rfl
        have hpen_mem : s(c'.penultimate, x) ∈ p.edges := by
          rw [hpen_p]
          have hlast_gen : ∀ {u w : V} (r : L.toSimpleGraph.Walk u w) (hre : r.edges ≠ []),
              r.edges.getLast hre = s(r.penultimate, w) := by
            intro u w r
            induction r with
            | nil => intro hre; exact absurd rfl hre
            | @cons a b d hab r ih =>
              intro hre
              cases r with
              | nil => rfl
              | @cons _ e _ hbe s =>
                have hih := ih (by simp)
                simpa [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.penultimate] using hih
          rw [← hlast_gen p hp_edges_ne]
          exact List.getLast_mem _
        rw [htail, List.nodup_cons] at hnodup
        exact hnodup.1 (h1 ▸ hpen_mem)
  have hmap : ∀ (a b : V) (w : L.toSimpleGraph.Walk a b),
      (∀ x ∈ w.support, L.IsSpine x) →
      ∃ w' : (SimpleGraph.pathGraph L.spine.length).Walk (L.segIdx a) (L.segIdx b),
        w'.length = w.length ∧ w'.edges = w.edges.map (Sym2.map L.segIdx) ∧
        w'.support = w.support.map L.segIdx := by
    intro a b w
    induction w with
    | nil =>
      intro _
      exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
    | @cons a b d hab r ih =>
      intro hall
      have ha : L.IsSpine a := hall a (by simp)
      have hb : L.IsSpine b := hall b (by simp)
      have hstep : (SimpleGraph.pathGraph L.spine.length).Adj (L.segIdx a) (L.segIdx b) := by
        rw [L.toSimpleGraph_adj] at hab
        rcases hab with ⟨-, -, hs⟩ | ⟨-, hlb, -⟩ | ⟨hla, -, -⟩
        · exact SimpleGraph.pathGraph_adj.mpr hs
        · exact absurd hb ((L.isLeg_iff_not_isSpine b).mp hlb)
        · exact absurd ha ((L.isLeg_iff_not_isSpine a).mp hla)
      obtain ⟨r', hlen, hedges, hsupp⟩ := ih (fun x hx ↦ hall x (by simp [hx]))
      refine ⟨SimpleGraph.Walk.cons hstep r', by simp [hlen], by simp [hedges], by simp [hsupp]⟩
  obtain ⟨c', hlen, hedges, hsupp⟩ := hmap v v c hallSpine
  have hc'_cyc : c'.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [hedges]
      refine hc.edges_nodup.map_on ?_
      intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have ha₁ := (L.isSpine_iff a₁).mp (hallSpine a₁ (c.fst_mem_support_of_mem_edges he₁))
          have hb₁ := (L.isSpine_iff b₁).mp (hallSpine b₁ (c.snd_mem_support_of_mem_edges he₁))
          have ha₂ := (L.isSpine_iff a₂).mp (hallSpine a₂ (c.fst_mem_support_of_mem_edges he₂))
          have hb₂ := (L.isSpine_iff b₂).mp (hallSpine b₂ (c.snd_mem_support_of_mem_edges he₂))
          change s(L.segIdx a₁, L.segIdx b₁) = s(L.segIdx a₂, L.segIdx b₂) at heq
          rw [Sym2.eq_iff] at heq ⊢
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by rw [← ha₁, ← ha₂, h1], by rw [← hb₁, ← hb₂, h2]⟩
          · exact Or.inr ⟨by rw [← ha₁, ← hb₂, h1], by rw [← hb₁, ← ha₂, h2]⟩
    · intro hnil
      have : c'.length = 0 := by rw [hnil]; rfl
      have := hc.three_le_length
      omega
    · have htail : c'.support.tail = c.support.tail.map L.segIdx := by
        rw [hsupp, List.map_tail]
      rw [htail]
      refine hc.support_nodup.map_on ?_
      intro x hx y hy hxy
      have hxs := (L.isSpine_iff x).mp (hallSpine x (List.mem_of_mem_tail hx))
      have hys := (L.isSpine_iff y).mp (hallSpine y (List.mem_of_mem_tail hy))
      rw [← hxs, ← hys, hxy]
  exact (SimpleGraph.isAcyclic_iff_forall_not_isCycle.mp
    (SimpleGraph.isAcyclic_pathGraph L.spine.length)) c' hc'_cyc

theorem toSimpleGraph_isTree {V : Type*} (L : CaterpillarLayout V) :
    L.toSimpleGraph.IsTree :=
  ⟨L.toSimpleGraph_connected, L.toSimpleGraph_isAcyclic⟩

theorem toSimpleGraph_isCaterpillar {V : Type*} [Fintype V] (L : CaterpillarLayout V) :
    IsCaterpillar L.toSimpleGraph := by
  classical
  rw [isCaterpillar_iff]
  refine ⟨L.toSimpleGraph_isTree, ?_⟩
  have hkpos : 0 < L.spine.length := L.spine_length_pos
  by_cases hk1 : L.spine.length = 1
  · let i0 : Fin L.spine.length := ⟨0, hkpos⟩
    by_cases hleg1 : (L.legs i0).card = 1
    · refine ⟨0, ⟨?_⟩⟩
      have hempty : ∀ v : V, v ∉ nonLeafSet L.toSimpleGraph := by
        intro v hv
        rw [mem_nonLeafSet_iff] at hv
        by_cases hsp : L.IsSpine v
        · have hidx : L.segIdx v = i0 := Fin.ext (by dsimp only [i0]; omega)
          have hv0 : v = L.spineVert i0 := by rw [← (L.isSpine_iff v).mp hsp, hidx]
          subst hv0
          rw [L.degree_toSimpleGraph_spineVert i0] at hv
          simp [i0, hk1, hleg1] at hv
        · exact hv (L.degree_toSimpleGraph_of_isLeg ((L.isLeg_iff_not_isSpine v).mpr hsp))
      exact
        { toFun := fun x ↦ absurd x.2 (hempty x.1)
          invFun := fun i ↦ Fin.elim0 i
          left_inv := fun x ↦ absurd x.2 (hempty x.1)
          right_inv := fun i ↦ Fin.elim0 i
          map_rel_iff' := fun {a _} ↦ absurd a.2 (hempty a.1) }
    · refine ⟨1, ⟨?_⟩⟩
      have honly : ∀ v : V, v ∈ nonLeafSet L.toSimpleGraph ↔ v = L.spineVert i0 := by
        intro v
        rw [mem_nonLeafSet_iff]
        by_cases hsp : L.IsSpine v
        · have hidx : L.segIdx v = i0 := Fin.ext (by dsimp only [i0]; omega)
          have hveq : v = L.spineVert i0 := by rw [← (L.isSpine_iff v).mp hsp, hidx]
          subst hveq
          rw [L.degree_toSimpleGraph_spineVert i0]
          have h0 : (if 0 < i0.val then 1 else 0) = 0 := rfl
          have h1 : (if i0.val + 1 < L.spine.length then 1 else 0) = 0 := by simp [i0, hk1]
          rw [h0, h1, add_zero, add_zero]
          exact ⟨fun _ ↦ rfl, fun _ ↦ hleg1⟩
        · have hdeg := L.degree_toSimpleGraph_of_isLeg ((L.isLeg_iff_not_isSpine v).mpr hsp)
          refine ⟨fun h ↦ absurd hdeg h, fun heq ↦ absurd ?_ hsp⟩
          rw [heq]; exact L.isSpine_spineVert i0
      exact
        { toFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
          invFun := fun _ ↦ ⟨L.spineVert i0, (honly _).mpr rfl⟩
          left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext ((honly v).mp hv).symm
          right_inv := fun i ↦ Fin.ext (by omega)
          map_rel_iff' := fun {a b} ↦ by
            have ha : a.1 = L.spineVert i0 := (honly a.1).mp a.2
            have hb : b.1 = L.spineVert i0 := (honly b.1).mp b.2
            simp [ha, hb] }
  · have hk2 : 2 ≤ L.spine.length := by omega
    let i0 : Fin L.spine.length := ⟨0, hkpos⟩
    let ilast : Fin L.spine.length := ⟨L.spine.length - 1, by omega⟩
    let a : ℕ := if (L.legs i0).card = 0 then 1 else 0
    let b : ℕ := if (L.legs ilast).card = 0 then L.spine.length - 1 else L.spine.length
    have hab_le : a ≤ b := by
      dsimp only [a, b]
      split_ifs <;> omega
    have hbk : b ≤ L.spine.length := by dsimp only [b]; split_ifs <;> omega
    have hmem : ∀ v : V, v ∈ nonLeafSet L.toSimpleGraph ↔
        L.IsSpine v ∧ a ≤ (L.segIdx v).val ∧ (L.segIdx v).val < b := by
      intro v
      rw [mem_nonLeafSet_iff]
      by_cases hsp : L.IsSpine v
      · have hdeg := L.degree_toSimpleGraph_spineVert (L.segIdx v)
        rw [(L.isSpine_iff v).mp hsp] at hdeg
        rw [hdeg]
        have hlt : (L.segIdx v).val < L.spine.length := (L.segIdx v).isLt
        constructor
        · intro hne
          refine ⟨hsp, ?_, ?_⟩
          · dsimp only [a]
            split_ifs with h0
            · by_contra hlt1
              have hz : L.segIdx v = i0 := Fin.ext (by dsimp only [i0]; omega)
              rw [hz, h0] at hne
              have hi0 : i0.val = 0 := rfl
              rw [hi0] at hne
              have h01 : 0 + 1 < L.spine.length := by omega
              simp [h01] at hne
            · omega
          · dsimp only [b]
            split_ifs with hl
            · by_contra hge
              have hz : L.segIdx v = ilast := Fin.ext (by dsimp only [ilast]; omega)
              rw [hz, hl] at hne
              have hpos : 0 < ilast.val := by dsimp [ilast]; omega
              have hnot : ¬ilast.val + 1 < L.spine.length := by dsimp [ilast]; omega
              simp [hpos, hnot] at hne
            · exact hlt
        · rintro ⟨-, ha, hb⟩
          by_cases h0 : (L.segIdx v).val = 0
          · have hleg_pos : 0 < (L.legs (L.segIdx v)).card := by
              have hz : L.segIdx v = i0 := Fin.ext h0
              rw [hz]
              dsimp only [a] at ha
              split_ifs at ha with hzero <;> omega
            have hnext : (L.segIdx v).val + 1 < L.spine.length := by omega
            simp only [h0, lt_self_iff_false, ↓reduceIte, add_zero]
            have h01 : 0 + 1 < L.spine.length := by omega
            simp only [h01, ↓reduceIte]
            omega
          · by_cases hlast : (L.segIdx v).val = L.spine.length - 1
            · have hleg_pos : 0 < (L.legs (L.segIdx v)).card := by
                have hz : L.segIdx v = ilast := Fin.ext hlast
                rw [hz]
                dsimp only [b] at hb
                split_ifs at hb with hzero <;> omega
              have hpos : 0 < (L.segIdx v).val := by omega
              simp only [hpos, ↓reduceIte]
              omega
            · have hpos : 0 < (L.segIdx v).val := by omega
              have hnext : (L.segIdx v).val + 1 < L.spine.length := by omega
              simp only [hpos, hnext, ↓reduceIte]
              omega
      · have hdeg := L.degree_toSimpleGraph_of_isLeg ((L.isLeg_iff_not_isSpine v).mpr hsp)
        simp [hdeg, hsp]
    refine ⟨b - a, ⟨?_⟩⟩
    let eqv : (nonLeafSet L.toSimpleGraph) ≃ Fin (b - a) :=
      { toFun := fun x ↦
          let hx := (hmem x.1).mp x.2
          ⟨(L.segIdx x.1).val - a, by omega⟩
        invFun := fun i ↦
          ⟨L.spineVert ⟨i.val + a, by omega⟩, (hmem _).mpr ⟨L.isSpine_spineVert _, by
            simp only [L.segIdx_spineVert]; omega, by
            simp only [L.segIdx_spineVert]; omega⟩⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          have h := (hmem v).mp hv
          apply Subtype.ext
          dsimp only
          have hidx : (⟨(L.segIdx v).val - a + a, by omega⟩ : Fin L.spine.length) = L.segIdx v :=
            Fin.ext (by dsimp only; omega)
          rw [hidx]
          exact (L.isSpine_iff v).mp h.1
        right_inv := fun i ↦ by
          apply Fin.ext
          simp only [L.segIdx_spineVert]
          omega }
    exact
      { toEquiv := eqv
        map_rel_iff' := fun {x y} ↦ by
          have hx := (hmem x.1).mp x.2
          have hy := (hmem y.1).mp y.2
          simp only [SimpleGraph.pathGraph_adj, SimpleGraph.induce_adj, L.toSimpleGraph_adj,
            eqv, Equiv.coe_fn_mk]
          constructor
          · intro hstep
            refine Or.inl ⟨hx.1, hy.1, ?_⟩
            omega
          · rintro (⟨-, -, hstep⟩ | ⟨-, hleg, -⟩ | ⟨hleg, -, -⟩)
            · omega
            · exact absurd hy.1 ((L.isLeg_iff_not_isSpine _).mp hleg)
            · exact absurd hx.1 ((L.isLeg_iff_not_isSpine _).mp hleg) }

theorem toSimpleGraph_isDegreeCaterpillar {V : Type*} [Fintype V] {Δ : ℕ}
    (L : CaterpillarLayout V) (hΔ : L.HasMaxDegree Δ) (hΔ1 : 1 ≤ Δ ∨ Fintype.card V = 1) :
    IsDegreeCaterpillar Δ L.toSimpleGraph := by
  classical
  rw [isDegreeCaterpillar_iff]
  refine ⟨L.toSimpleGraph_isCaterpillar, fun v ↦ ?_⟩
  by_cases hsp : L.IsSpine v
  · have hdeg := L.degree_toSimpleGraph_spineVert (L.segIdx v)
    rw [(L.isSpine_iff v).mp hsp] at hdeg
    rw [hdeg]
    exact (L.hasMaxDegree_iff Δ).mp hΔ (L.segIdx v)
  · have hdeg := L.degree_toSimpleGraph_of_isLeg ((L.isLeg_iff_not_isSpine v).mpr hsp)
    rw [hdeg]
    rcases hΔ1 with h1 | hc1
    · exact h1
    · exfalso
      have hne : v ≠ L.spineVert (L.segIdx v) := fun heq ↦
        hsp ((L.isSpine_iff v).mpr heq.symm)
      have hcard : 2 ≤ Fintype.card V :=
        Fintype.one_lt_card_iff.mpr ⟨v, L.spineVert (L.segIdx v), hne⟩
      omega

/-- A layout `L` is **non-leaf** if every spine vertex of `L` lies in `nonLeafSet L.toSimpleGraph`
(equivalently, when `L.spine.length ≥ 2`, both outermost spine vertices have at least one leg). -/
def IsNonLeaf {V : Type*} [Fintype V] (L : CaterpillarLayout V) : Prop :=
  ∀ i : Fin L.spine.length, L.spineVert i ∈ nonLeafSet L.toSimpleGraph

theorem isNonLeaf_iff {V : Type*} [Fintype V] {L : CaterpillarLayout V} :
    L.IsNonLeaf ↔ ∀ i : Fin L.spine.length, L.spineVert i ∈ nonLeafSet L.toSimpleGraph :=
  Iff.rfl

theorem leafNeighborCount_spineVert_of_isNonLeaf {V : Type*} [Fintype V]
    (L : CaterpillarLayout V) (hNL : L.IsNonLeaf) (i : Fin L.spine.length) :
    leafNeighborCount L.toSimpleGraph (L.spineVert i) = (L.legs i).card := by
  classical
  rw [leafNeighborCount_eq]
  congr 1
  ext u
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, L.mem_legs]
  constructor
  · rintro ⟨hadj, hdeg1⟩
    have hleg : L.IsLeg u := (L.isLeg_iff_not_isSpine u).mpr fun hsp ↦ by
      have hmem := hNL (L.segIdx u)
      rw [(L.isSpine_iff u).mp hsp, mem_nonLeafSet_iff] at hmem
      exact hmem hdeg1
    have hu_adj := (L.adj_iff_of_isLeg hleg (L.spineVert i)).mp hadj.symm
    have hidx : L.segIdx u = i := L.spineVert_injective hu_adj.symm
    exact ⟨hidx, fun heq ↦ (L.isLeg_iff u).mp hleg (by rw [hidx, heq])⟩
  · rintro ⟨hidx, hne⟩
    have hleg : L.IsLeg u := (L.isLeg_iff u).mpr fun hsp ↦ hne (by rw [hidx] at hsp; exact hsp.symm)
    refine ⟨?_, L.degree_toSimpleGraph_of_isLeg hleg⟩
    have := L.adj_leg_spineVert hleg
    rw [hidx] at this
    exact this.symm

theorem toSimpleGraph_isLeggedCaterpillar {V : Type*} [Fintype V] {Δ : ℕ}
    (L : CaterpillarLayout V) (hNL : L.IsNonLeaf) (hΔ : L.HasMaxLegs Δ) :
    IsLeggedCaterpillar Δ L.toSimpleGraph := by
  classical
  rw [isLeggedCaterpillar_iff]
  refine ⟨L.toSimpleGraph_isCaterpillar, fun v hv ↦ ?_⟩
  have hsp : L.IsSpine v := by
    by_contra hnotsp
    rw [mem_nonLeafSet_iff] at hv
    exact hv (L.degree_toSimpleGraph_of_isLeg ((L.isLeg_iff_not_isSpine v).mpr hnotsp))
  have hcnt := L.leafNeighborCount_spineVert_of_isNonLeaf hNL (L.segIdx v)
  rw [(L.isSpine_iff v).mp hsp] at hcnt
  rw [hcnt]
  exact (L.hasMaxLegs_iff Δ).mp hΔ (L.segIdx v)

theorem toSimpleGraph_isLeggedCaterpillar_of_hasMaxLegs {V : Type*} [Fintype V] {Δ : ℕ}
    (L : CaterpillarLayout V) (hΔ : L.HasMaxLegs Δ)
    (hEnds : L.spine.length = 1 ∨
      (0 < (L.legs ⟨0, L.spine_length_pos⟩).card ∧
       0 < (L.legs ⟨L.spine.length - 1, Nat.sub_lt L.spine_length_pos (by omega)⟩).card)) :
    IsLeggedCaterpillar Δ L.toSimpleGraph := by
  classical
  rw [isLeggedCaterpillar_iff]
  refine ⟨L.toSimpleGraph_isCaterpillar, fun v hv ↦ ?_⟩
  have hsp : L.IsSpine v := by
    by_contra hnotsp
    rw [mem_nonLeafSet_iff] at hv
    exact hv (L.degree_toSimpleGraph_of_isLeg ((L.isLeg_iff_not_isSpine v).mpr hnotsp))
  by_cases hk1 : L.spine.length = 1
  · have hdeg := L.degree_toSimpleGraph_spineVert (L.segIdx v)
    rw [(L.isSpine_iff v).mp hsp] at hdeg
    have hle : leafNeighborCount L.toSimpleGraph v ≤ L.toSimpleGraph.degree v := by
      rw [leafNeighborCount_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_filter_le _ _
    have hz : (L.segIdx v).val = 0 := by omega
    have h1 : (if 0 < (L.segIdx v).val then 1 else 0) = 0 := by simp [hz]
    have h2 : (if (L.segIdx v).val + 1 < L.spine.length then 1 else 0) = 0 := by simp [hz, hk1]
    rw [hdeg, h1, h2, add_zero, add_zero] at hle
    exact hle.trans ((L.hasMaxLegs_iff Δ).mp hΔ (L.segIdx v))
  · have hlen2 : 2 ≤ L.spine.length := by have := L.spine_length_pos; omega
    obtain ⟨h0, hlast⟩ := hEnds.resolve_left hk1
    have hNL : L.IsNonLeaf := by
      intro i
      rw [mem_nonLeafSet_iff, L.degree_toSimpleGraph_spineVert i]
      by_cases hi0 : i.val = 0
      · have heq : i = ⟨0, L.spine_length_pos⟩ := Fin.ext hi0
        rw [heq]
        simp only [lt_self_iff_false, ↓reduceIte, add_zero]
        have hlt : 0 + 1 < L.spine.length := by omega
        simp only [hlt, ↓reduceIte]
        omega
      · by_cases hil : i.val = L.spine.length - 1
        · have heq : i = ⟨L.spine.length - 1, Nat.sub_lt L.spine_length_pos (by omega)⟩ :=
            Fin.ext hil
          rw [heq]
          have hpos : 0 < L.spine.length - 1 := by omega
          simp only [hpos, ↓reduceIte]
          omega
        · have hpos : 0 < i.val := by omega
          have hlt : i.val + 1 < L.spine.length := by omega
          simp only [hpos, hlt, ↓reduceIte]
          omega
    exact ((isLeggedCaterpillar_iff).mp (L.toSimpleGraph_isLeggedCaterpillar hNL hΔ)).2 v hv

/-! ### Converse: every `IsCaterpillar C` admits a `CaterpillarLayout V` -/

private theorem not_adj_of_both_degree_one {V : Type*} [Fintype V] {C : SimpleGraph V}
    (hconn : C.Connected) (hcard : 3 ≤ Fintype.card V) {u v : V}
    [Fintype (C.neighborSet u)] [Fintype (C.neighborSet v)]
    (hu : C.degree u = 1) (hv : C.degree v = 1) : ¬C.Adj u v := by
  intro hadj
  have huniq_u : ∀ x, C.Adj u x → x = v := fun x hx ↦ by
    obtain ⟨w, hw, hwu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
    exact (hwu x hx).trans (hwu v hadj).symm
  have huniq_v : ∀ x, C.Adj v x → x = u := fun x hx ↦ by
    obtain ⟨w, hw, hwu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
    exact (hwu x hx).trans (hwu u hadj.symm).symm
  have hex : ∃ z : V, z ≠ u ∧ z ≠ v := by
    classical
    have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
      have hle : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]; omega
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨z, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz; exact hz⟩
  obtain ⟨z, hzu, hzv⟩ := hex
  obtain ⟨p⟩ := hconn u z
  have hclosed : ∀ a b : V, (a = u ∨ a = v) → C.Walk a b → b = u ∨ b = v := by
    intro a b ha q
    induction q with
    | nil => exact ha
    | @cons x y w hxy r ih =>
      apply ih
      rcases ha with rfl | rfl
      · exact Or.inr (huniq_u y hxy)
      · exact Or.inl (huniq_v y hxy)
  rcases hclosed u z (Or.inl rfl) p with rfl | rfl
  · exact hzu rfl
  · exact hzv rfl

theorem exists_nonleaf_layout_of_isCaterpillar {V : Type*} [Fintype V] {C : SimpleGraph V}
    (hcat : IsCaterpillar C) (hcard : 3 ≤ Fintype.card V) :
    ∃ L : CaterpillarLayout V, L.toSimpleGraph = C ∧ L.IsNonLeaf := by
  classical
  rcases (isCaterpillar_iff).mp hcat with ⟨htree, k, ⟨e⟩⟩
  have hkpos : 0 < k := by
    by_contra hk0
    have hk : k = 0 := by omega
    have hall1 : ∀ v : V, C.degree v = 1 := by
      intro v
      by_contra hne
      have hv : v ∈ nonLeafSet C := (mem_nonLeafSet_iff).mpr hne
      have hi := (e ⟨v, hv⟩).isLt
      omega
    have hsum := C.sum_degrees_eq_twice_card_edges
    have hcardE : C.edgeFinset.card + 1 = Fintype.card V := by
      have h := htree.card_edgeFinset
      omega
    have hsum1 : ∑ v : V, C.degree v = Fintype.card V := by
      simp [hall1]
    omega
  let spineList : List V := List.ofFn fun i : Fin k ↦ (e.symm i).1
  have hlen : spineList.length = k := List.length_ofFn
  have hget : ∀ i : Fin spineList.length,
      spineList.get i = (e.symm ⟨i.val, hlen ▸ i.isLt⟩).1 := fun i ↦ by
    simp [spineList]
  have hnodup : spineList.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    rw [hget, hget] at hij
    have hsub : e.symm ⟨i.val, hlen ▸ i.isLt⟩ = e.symm ⟨j.val, hlen ▸ j.isLt⟩ :=
      Subtype.ext hij
    have hfin := e.symm.injective hsub
    exact Fin.ext (congrArg (Fin.val (n := k)) hfin)
  have hne_nil : spineList ≠ [] := by
    intro h
    have : spineList.length = 0 := by simp [h]
    omega
  have hleaf_nbr : ∀ v : V, v ∉ nonLeafSet C →
      ∃! w : V, C.Adj v w ∧ w ∈ nonLeafSet C := by
    intro v hv
    have hdeg1 : C.degree v = 1 := by
      rw [mem_nonLeafSet_iff] at hv
      exact not_not.mp hv
    obtain ⟨w, hw, hwu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg1
    have hwnl : w ∈ nonLeafSet C := by
      rw [mem_nonLeafSet_iff]
      intro hw1
      exact not_adj_of_both_degree_one htree.connected hcard hdeg1 hw1 hw
    exact ⟨w, ⟨hw, hwnl⟩, fun w' ⟨hw', _⟩ ↦ hwu w' hw'⟩
  let segFn : V → Fin spineList.length := fun v ↦
    if hv : v ∈ nonLeafSet C then
      ⟨(e ⟨v, hv⟩).val, hlen.symm ▸ (e ⟨v, hv⟩).isLt⟩
    else
      let w := (hleaf_nbr v hv).choose
      let hw := (hleaf_nbr v hv).choose_spec.1.2
      ⟨(e ⟨w, hw⟩).val, hlen.symm ▸ (e ⟨w, hw⟩).isLt⟩
  have hseg_spine : ∀ i : Fin spineList.length, segFn (spineList.get i) = i := by
    intro i
    have hmem : spineList.get i ∈ nonLeafSet C := by
      rw [hget]
      exact (e.symm ⟨i.val, hlen ▸ i.isLt⟩).2
    simp only [segFn, hmem, ↓reduceDIte]
    apply Fin.ext
    have hsub : (⟨spineList.get i, hmem⟩ : nonLeafSet C) =
        e.symm ⟨i.val, hlen ▸ i.isLt⟩ := Subtype.ext (hget i)
    rw [hsub, e.apply_symm_apply]
  let L : CaterpillarLayout V :=
    { spine := spineList
      segIdx := segFn
      spine_ne_nil := hne_nil
      spine_nodup := hnodup
      segIdx_spine := hseg_spine }
  have hisSpine_iff : ∀ v : V, L.IsSpine v ↔ v ∈ nonLeafSet C := by
    intro v
    rw [L.isSpine_iff_mem_spine]
    constructor
    · intro hv
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
      rw [hget]
      exact (e.symm ⟨i.val, hlen ▸ i.isLt⟩).2
    · intro hv
      let i : Fin spineList.length := ⟨(e ⟨v, hv⟩).val, hlen.symm ▸ (e ⟨v, hv⟩).isLt⟩
      have heq : spineList.get i = v := by
        rw [hget]
        have : (⟨i.val, hlen ▸ i.isLt⟩ : Fin k) = e ⟨v, hv⟩ := Fin.ext rfl
        rw [this, e.symm_apply_apply]
      rw [← heq]
      exact List.get_mem _ _
  have hspineVert_segIdx_of_leaf : ∀ v : V, (hv : v ∉ nonLeafSet C) →
      L.spineVert (L.segIdx v) = (hleaf_nbr v hv).choose := by
    intro v hv
    rw [CaterpillarLayout.spineVert_eq_get]
    dsimp only [L]
    rw [hget]
    simp only [segFn, hv, ↓reduceDIte]
    have hfin : (⟨(e ⟨(hleaf_nbr v hv).choose, (hleaf_nbr v hv).choose_spec.1.2⟩).val,
        (e ⟨(hleaf_nbr v hv).choose, (hleaf_nbr v hv).choose_spec.1.2⟩).isLt⟩ : Fin k) =
      e ⟨(hleaf_nbr v hv).choose, (hleaf_nbr v hv).choose_spec.1.2⟩ := Fin.ext rfl
    rw [hfin, e.symm_apply_apply]
  have hgraph : L.toSimpleGraph = C := by
    ext u v
    rw [L.toSimpleGraph_adj]
    by_cases hu : u ∈ nonLeafSet C <;> by_cases hv : v ∈ nonLeafSet C
    · have hus : L.IsSpine u := (hisSpine_iff u).mpr hu
      have hvs : L.IsSpine v := (hisSpine_iff v).mpr hv
      have hlu : ¬L.IsLeg u := fun h ↦ (L.isLeg_iff_not_isSpine u).mp h hus
      have hlv : ¬L.IsLeg v := fun h ↦ (L.isLeg_iff_not_isSpine v).mp h hvs
      simp only [hus, hvs, hlu, hlv, true_and, false_and, or_false]
      have h1 : (L.segIdx u).val = (e ⟨u, hu⟩).val := by simp [L, segFn, hu]
      have h2 : (L.segIdx v).val = (e ⟨v, hv⟩).val := by simp [L, segFn, hv]
      rw [h1, h2, ← SimpleGraph.pathGraph_adj, e.map_rel_iff]
      rfl
    · have hus : L.IsSpine u := (hisSpine_iff u).mpr hu
      have hvl : L.IsLeg v := (L.isLeg_iff_not_isSpine v).mpr fun h ↦ hv ((hisSpine_iff v).mp h)
      have hlu : ¬L.IsLeg u := fun h ↦ (L.isLeg_iff_not_isSpine u).mp h hus
      have hvs : ¬L.IsSpine v := (L.isLeg_iff_not_isSpine v).mp hvl
      simp only [hus, hvl, hlu, hvs, true_and, false_and, false_or, or_false]
      constructor
      · intro hseg
        have hu_eq : u = (hleaf_nbr v hv).choose := by
          rw [← (L.isSpine_iff u).mp hus, hseg, hspineVert_segIdx_of_leaf v hv]
        rw [hu_eq]
        exact (hleaf_nbr v hv).choose_spec.1.1.symm
      · intro hadj
        have hu_eq : u = (hleaf_nbr v hv).choose :=
          (hleaf_nbr v hv).choose_spec.2 u ⟨hadj.symm, hu⟩
        rw [hu_eq]
        have hsp := hspineVert_segIdx_of_leaf v hv
        rw [← hsp, L.segIdx_spineVert]
    · have hul : L.IsLeg u := (L.isLeg_iff_not_isSpine u).mpr fun h ↦ hu ((hisSpine_iff u).mp h)
      have hvs : L.IsSpine v := (hisSpine_iff v).mpr hv
      have hus : ¬L.IsSpine u := (L.isLeg_iff_not_isSpine u).mp hul
      have hlv : ¬L.IsLeg v := fun h ↦ (L.isLeg_iff_not_isSpine v).mp h hvs
      simp only [hul, hvs, hus, hlv, true_and, false_and, false_or]
      constructor
      · intro hseg
        have hv_eq : v = (hleaf_nbr u hu).choose := by
          rw [← (L.isSpine_iff v).mp hvs, ← hseg, hspineVert_segIdx_of_leaf u hu]
        rw [hv_eq]
        exact (hleaf_nbr u hu).choose_spec.1.1
      · intro hadj
        have hv_eq : v = (hleaf_nbr u hu).choose :=
          (hleaf_nbr u hu).choose_spec.2 v ⟨hadj, hv⟩
        rw [hv_eq]
        have hsp := hspineVert_segIdx_of_leaf u hu
        rw [← hsp, L.segIdx_spineVert]
    · have hul : L.IsLeg u := (L.isLeg_iff_not_isSpine u).mpr fun h ↦ hu ((hisSpine_iff u).mp h)
      have hvl : L.IsLeg v := (L.isLeg_iff_not_isSpine v).mpr fun h ↦ hv ((hisSpine_iff v).mp h)
      have hus : ¬L.IsSpine u := (L.isLeg_iff_not_isSpine u).mp hul
      have hvs : ¬L.IsSpine v := (L.isLeg_iff_not_isSpine v).mp hvl
      simp only [hus, hvs, false_and, and_false, or_self, false_iff]
      rw [mem_nonLeafSet_iff] at hu hv
      exact not_adj_of_both_degree_one htree.connected hcard (not_not.mp hu) (not_not.mp hv)
  refine ⟨L, hgraph, fun i ↦ ?_⟩
  rw [hgraph]
  exact (hisSpine_iff (L.spineVert i)).mp (L.isSpine_spineVert i)

theorem exists_layout_of_isCaterpillar {V : Type*} [Fintype V] {C : SimpleGraph V}
    (hcat : IsCaterpillar C) :
    ∃ L : CaterpillarLayout V, L.toSimpleGraph = C := by
  classical
  by_cases hcard3 : 3 ≤ Fintype.card V
  · obtain ⟨L, hL, -⟩ := exists_nonleaf_layout_of_isCaterpillar hcat hcard3
    exact ⟨L, hL⟩
  have hne : Nonempty V := ((isCaterpillar_iff).mp hcat).1.connected.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  by_cases hc1 : Fintype.card V = 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let v0 : V := Classical.arbitrary V
    let L : CaterpillarLayout V :=
      { spine := [v0]
        segIdx := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
        spine_ne_nil := List.cons_ne_nil _ _
        spine_nodup := List.nodup_singleton _
        segIdx_spine := fun i ↦
          Fin.ext (by dsimp only; have hi : i.val < 1 := i.isLt; omega) }
    refine ⟨L, ?_⟩
    ext u v
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp
  · have hc2 : Fintype.card V = 2 := by omega
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    have hall : ∀ x : V, x = u ∨ x = v := by
      intro x
      have hcard_uv : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
      have heq : ({u, v} : Finset V) = Finset.univ :=
        Finset.eq_univ_of_card _ (by omega)
      have hx : x ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_univ x
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
    have hadj : C.Adj u v := by
      obtain ⟨p⟩ := ((isCaterpillar_iff).mp hcat).1.connected u v
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ w _ huw q =>
        rcases hall w with rfl | rfl
        · exact absurd rfl (C.ne_of_adj huw)
        · exact huw
    let L : CaterpillarLayout V :=
      { spine := [u, v]
        segIdx := fun x ↦ if x = u then ⟨0, Nat.zero_lt_two⟩ else ⟨1, Nat.one_lt_two⟩
        spine_ne_nil := List.cons_ne_nil _ _
        spine_nodup := by simp [huv]
        segIdx_spine := fun i ↦ by
          fin_cases i
          · simp
          · simp [Ne.symm huv] }
    refine ⟨L, ?_⟩
    ext a b
    rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
    · simp
    · constructor
      · intro _; exact hadj
      · intro _
        exact L.adj_spineVert ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ (Or.inl rfl)
    · constructor
      · intro _; exact hadj.symm
      · intro _
        exact L.adj_spineVert ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ (Or.inr rfl)
    · simp

theorem exists_layout_len_ge_two_of_isCaterpillar {V : Type*} [Fintype V] {C : SimpleGraph V}
    (hcat : IsCaterpillar C) (hcard : 2 ≤ Fintype.card V) :
    ∃ L : CaterpillarLayout V, L.toSimpleGraph = C ∧ 2 ≤ L.spine.length := by
  classical
  obtain ⟨L, hL⟩ := exists_layout_of_isCaterpillar hcat
  by_cases h2 : 2 ≤ L.spine.length
  · exact ⟨L, hL, h2⟩
  have h1 : L.spine.length = 1 := by have := L.spine_length_pos; omega
  let c : V := L.spineVert ⟨0, L.spine_length_pos⟩
  have hlegs_ne : (L.legs ⟨0, L.spine_length_pos⟩).Nonempty := by
    have hsum := L.sum_card_legs_add_spine_eq_card
    have h0 : ∑ i : Fin L.spine.length, (L.legs i).card =
        (L.legs ⟨0, L.spine_length_pos⟩).card := by
      have hfin : (Finset.univ : Finset (Fin L.spine.length)) = {⟨0, L.spine_length_pos⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
      rw [hfin, Finset.sum_singleton]
    rw [h0] at hsum
    exact Finset.card_pos.mp (by omega)
  obtain ⟨l0, hl0⟩ := hlegs_ne
  have hl0_ne : l0 ≠ c := ((L.mem_legs _ _).mp hl0).2
  let L' : CaterpillarLayout V :=
    { spine := [l0, c]
      segIdx := fun x ↦ if x = l0 then ⟨0, Nat.zero_lt_two⟩ else ⟨1, Nat.one_lt_two⟩
      spine_ne_nil := List.cons_ne_nil _ _
      spine_nodup := by simp [hl0_ne]
      segIdx_spine := fun i ↦ by
        fin_cases i
        · simp
        · simp [hl0_ne.symm] }
  refine ⟨L', ?_, by simp [L']⟩
  rw [← hL]
  ext a b
  have hL_adj : ∀ x y : V, L.toSimpleGraph.Adj x y ↔ (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c) := by
    intro x y
    rw [L.toSimpleGraph_adj]
    constructor
    · rintro (⟨hx, hy, hstep⟩ | ⟨hx, hly, -⟩ | ⟨hlx, hy, -⟩)
      · have : (L.segIdx x).val = 0 := by omega
        have : (L.segIdx y).val = 0 := by omega
        omega
      · have hxc : x = c := by
          have : L.segIdx x = ⟨0, L.spine_length_pos⟩ := Fin.ext (by omega)
          rw [← (L.isSpine_iff x).mp hx, this]
        exact Or.inl ⟨hxc, fun hyc ↦ (L.isLeg_iff_not_isSpine y).mp hly (by
          rw [hyc]; exact L.isSpine_spineVert ⟨0, L.spine_length_pos⟩)⟩
      · have hyc : y = c := by
          have : L.segIdx y = ⟨0, L.spine_length_pos⟩ := Fin.ext (by omega)
          rw [← (L.isSpine_iff y).mp hy, this]
        exact Or.inr ⟨hyc, fun hxc ↦ (L.isLeg_iff_not_isSpine x).mp hlx (by
          rw [hxc]; exact L.isSpine_spineVert ⟨0, L.spine_length_pos⟩)⟩
    · rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩)
      · have hleg : L.IsLeg y := (L.isLeg_iff_not_isSpine y).mpr fun hsp ↦ hne (by
          have : L.segIdx y = ⟨0, L.spine_length_pos⟩ := Fin.ext (by omega)
          rw [← (L.isSpine_iff y).mp hsp, this])
        have := (L.adj_leg_spineVert hleg).symm
        have hidx : L.segIdx y = ⟨0, L.spine_length_pos⟩ := Fin.ext (by omega)
        rw [hidx] at this
        exact (L.toSimpleGraph_adj _ _).mp this
      · have hleg : L.IsLeg x := (L.isLeg_iff_not_isSpine x).mpr fun hsp ↦ hne (by
          have : L.segIdx x = ⟨0, L.spine_length_pos⟩ := Fin.ext (by omega)
          rw [← (L.isSpine_iff x).mp hsp, this])
        have := L.adj_leg_spineVert hleg
        have hidx : L.segIdx x = ⟨0, L.spine_length_pos⟩ := Fin.ext (by omega)
        rw [hidx] at this
        exact (L.toSimpleGraph_adj _ _).mp this
  rw [hL_adj, L'.toSimpleGraph_adj]
  have hsp' : ∀ x : V, L'.IsSpine x ↔ x = l0 ∨ x = c := by
    intro x
    rw [L'.isSpine_iff_mem_spine]
    simp [L']
  constructor
  · rintro (⟨ha, hb, hstep⟩ | ⟨ha, hlb, hseg⟩ | ⟨hla, hb, hseg⟩)
    · rcases (hsp' a).mp ha with rfl | rfl <;> rcases (hsp' b).mp hb with rfl | rfl
      · simp [L'] at hstep
      · exact Or.inr ⟨rfl, hl0_ne⟩
      · exact Or.inl ⟨rfl, hl0_ne⟩
      · simp [L', hl0_ne.symm] at hstep
    · have hbl0 : b ≠ l0 := fun h ↦
        (L'.isLeg_iff_not_isSpine b).mp hlb ((hsp' b).mpr (Or.inl h))
      have hbc : b ≠ c := fun h ↦
        (L'.isLeg_iff_not_isSpine b).mp hlb ((hsp' b).mpr (Or.inr h))
      rcases (hsp' a).mp ha with rfl | rfl
      · simp [L', hbl0] at hseg
      · exact Or.inl ⟨rfl, hbc⟩
    · have hal0 : a ≠ l0 := fun h ↦
        (L'.isLeg_iff_not_isSpine a).mp hla ((hsp' a).mpr (Or.inl h))
      have hac : a ≠ c := fun h ↦
        (L'.isLeg_iff_not_isSpine a).mp hla ((hsp' a).mpr (Or.inr h))
      rcases (hsp' b).mp hb with rfl | rfl
      · simp [L', hal0] at hseg
      · exact Or.inr ⟨rfl, hac⟩
  · rintro (⟨rfl, hbc⟩ | ⟨rfl, hac⟩)
    · by_cases hbl0 : b = l0
      · subst hbl0
        exact (L'.toSimpleGraph_adj _ _).mp
          (L'.adj_spineVert ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ (Or.inr rfl))
      · refine Or.inr (Or.inl ⟨(hsp' c).mpr (Or.inr rfl),
          (L'.isLeg_iff_not_isSpine b).mpr fun h ↦ ?_, by simp [L', hl0_ne.symm, hbl0]⟩)
        rcases (hsp' b).mp h with h1 | h2
        · exact hbl0 h1
        · exact hbc h2
    · by_cases hal0 : a = l0
      · subst hal0
        exact (L'.toSimpleGraph_adj _ _).mp
          (L'.adj_spineVert ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ (Or.inl rfl))
      · refine Or.inr (Or.inr ⟨(L'.isLeg_iff_not_isSpine a).mpr fun h ↦ ?_,
          (hsp' c).mpr (Or.inr rfl), by simp [L', hl0_ne.symm, hal0]⟩)
        rcases (hsp' a).mp h with h1 | h2
        · exact hal0 h1
        · exact hac h2

/-! ### Layout transformations: `reverse`, `mapEquiv`, `swapVerts`, `moveLeg` -/

/-- Reverse the spine orientation of a caterpillar layout. -/
@[expose] def reverse {V : Type*} (L : CaterpillarLayout V) : CaterpillarLayout V where
  spine := L.spine.reverse
  segIdx := fun v ↦
    ⟨L.spine.length - 1 - (L.segIdx v).val, by rw [List.length_reverse]; omega⟩
  spine_ne_nil := by simp [L.spine_ne_nil]
  spine_nodup := List.nodup_reverse.mpr L.spine_nodup
  segIdx_spine := fun i ↦ by
    apply Fin.ext
    dsimp only
    have hi : i.val < L.spine.length := by simpa [List.length_reverse] using i.isLt
    have hget : L.spine.reverse.get i =
        L.spine.get ⟨L.spine.length - 1 - i.val, by omega⟩ := by
      simp [List.get_eq_getElem, List.getElem_reverse]
    rw [hget, L.segIdx_spine]
    dsimp only
    omega

/-- The spine list of `L.reverse` is `L.spine.reverse`. -/
theorem reverse_spine {V : Type*} (L : CaterpillarLayout V) :
    L.reverse.spine = L.spine.reverse :=
  rfl

/-- The spine length of `L.reverse` equals `L.spine.length`. -/
theorem reverse_spine_length {V : Type*} (L : CaterpillarLayout V) :
    L.reverse.spine.length = L.spine.length :=
  List.length_reverse

/-- Segment index value under `L.reverse`. -/
theorem reverse_segIdx_val {V : Type*} (L : CaterpillarLayout V) (v : V) :
    (L.reverse.segIdx v).val = L.spine.length - 1 - (L.segIdx v).val :=
  rfl

/-- Spine vertex at index `i` of `L.reverse`. -/
theorem reverse_spineVert_eq {V : Type*} (L : CaterpillarLayout V)
    (i : Fin L.reverse.spine.length) :
    L.reverse.spineVert i =
      L.spineVert ⟨L.spine.length - 1 - i.val, by
        have hi : i.val < L.spine.length := by rw [← L.reverse_spine_length]; exact i.isLt
        omega⟩ := by
  have hi : i.val < L.spine.length := by rw [← L.reverse_spine_length]; exact i.isLt
  rw [CaterpillarLayout.spineVert_eq_get, CaterpillarLayout.spineVert_eq_get,
    List.get_eq_getElem, List.get_eq_getElem]
  simp [reverse, List.getElem_reverse]

theorem reverse_toSimpleGraph {V : Type*} (L : CaterpillarLayout V) :
    L.reverse.toSimpleGraph = L.toSimpleGraph := by
  have hsp : ∀ v : V, L.reverse.IsSpine v ↔ L.IsSpine v := fun v ↦ by
    rw [L.reverse.isSpine_iff_mem_spine, L.isSpine_iff_mem_spine]
    simp [reverse]
  have hleg : ∀ v : V, L.reverse.IsLeg v ↔ L.IsLeg v := fun v ↦ by
    rw [L.reverse.isLeg_iff_not_isSpine, L.isLeg_iff_not_isSpine]
    exact not_congr (hsp v)
  have hseg : ∀ u v : V, L.reverse.segIdx u = L.reverse.segIdx v ↔ L.segIdx u = L.segIdx v := by
    intro u v
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simp only [reverse] at hv
      exact Fin.ext (by omega)
    · intro h
      apply Fin.ext
      simp only [reverse, h]
  ext u v
  rw [L.reverse.toSimpleGraph_adj, L.toSimpleGraph_adj]
  simp only [hsp, hleg, hseg]
  have hstep : ((L.reverse.segIdx u).val + 1 = (L.reverse.segIdx v).val ∨
      (L.reverse.segIdx v).val + 1 = (L.reverse.segIdx u).val) ↔
      ((L.segIdx u).val + 1 = (L.segIdx v).val ∨
      (L.segIdx v).val + 1 = (L.segIdx u).val) := by
    simp only [reverse]
    omega
  rw [hstep]

/-- Transport a caterpillar layout along a bijection `e : V ≃ W`. -/
@[expose] def mapEquiv {V W : Type*} (e : V ≃ W) (L : CaterpillarLayout V) :
    CaterpillarLayout W where
  spine := L.spine.map e
  segIdx := fun w ↦ ⟨(L.segIdx (e.symm w)).val, by rw [List.length_map]; exact (L.segIdx _).isLt⟩
  spine_ne_nil := by simp [L.spine_ne_nil]
  spine_nodup := L.spine_nodup.map e.injective
  segIdx_spine := fun i ↦ by
    apply Fin.ext
    have hi : i.val < L.spine.length := by simpa [List.length_map] using i.isLt
    simp only [List.get_eq_getElem, List.getElem_map, Equiv.symm_apply_apply]
    exact congrArg Fin.val (L.segIdx_spine ⟨i.val, hi⟩)

/-- Spine list of `L.mapEquiv e`. -/
theorem mapEquiv_spine {V W : Type*} (e : V ≃ W) (L : CaterpillarLayout V) :
    (L.mapEquiv e).spine = L.spine.map e :=
  rfl

/-- Spine length of `L.mapEquiv e`. -/
theorem mapEquiv_spine_length {V W : Type*} (e : V ≃ W) (L : CaterpillarLayout V) :
    (L.mapEquiv e).spine.length = L.spine.length :=
  List.length_map _

/-- Segment index value under `L.mapEquiv e`. -/
theorem mapEquiv_segIdx_val {V W : Type*} (e : V ≃ W) (L : CaterpillarLayout V) (w : W) :
    ((L.mapEquiv e).segIdx w).val = (L.segIdx (e.symm w)).val :=
  rfl

/-- Graph isomorphism induced by `CaterpillarLayout.mapEquiv`. -/
def mapEquivIso {V W : Type*} (e : V ≃ W) (L : CaterpillarLayout V) :
    L.toSimpleGraph ≃g (L.mapEquiv e).toSimpleGraph := by
  have hsp : ∀ v : V, (L.mapEquiv e).IsSpine (e v) ↔ L.IsSpine v := fun v ↦ by
    rw [(L.mapEquiv e).isSpine_iff_mem_spine, L.isSpine_iff_mem_spine]
    simp [mapEquiv]
  have hleg : ∀ v : V, (L.mapEquiv e).IsLeg (e v) ↔ L.IsLeg v := fun v ↦ by
    rw [(L.mapEquiv e).isLeg_iff_not_isSpine, L.isLeg_iff_not_isSpine]
    exact not_congr (hsp v)
  have hseg : ∀ u v : V,
      (L.mapEquiv e).segIdx (e u) = (L.mapEquiv e).segIdx (e v) ↔ L.segIdx u = L.segIdx v := by
    intro u v
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simp only [mapEquiv, Equiv.symm_apply_apply] at hv
      exact Fin.ext hv
    · intro h
      apply Fin.ext
      simp only [mapEquiv, Equiv.symm_apply_apply, h]
  have hval : ∀ v : V, ((L.mapEquiv e).segIdx (e v)).val = (L.segIdx v).val := fun v ↦ by
    simp only [mapEquiv, Equiv.symm_apply_apply]
  exact
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        rw [(L.mapEquiv e).toSimpleGraph_adj, L.toSimpleGraph_adj]
        simp only [hsp, hleg, hseg, hval] }

theorem mapEquivIso_apply {V W : Type*} (e : V ≃ W) (L : CaterpillarLayout V) (v : V) :
    L.mapEquivIso e v = e v := by
  unfold mapEquivIso
  rfl

theorem dist_mapEquiv {V W : Type*} (e : V ≃ W) (L : CaterpillarLayout V) (u v : V) :
    (L.mapEquiv e).toSimpleGraph.dist (e u) (e v) = L.toSimpleGraph.dist u v :=
  (L.mapEquivIso e).dist_eq u v

/-- Relabel a caterpillar layout by swapping two vertices `u` and `v`. -/
@[expose] noncomputable def swapVerts {V : Type*} (u v : V) (L : CaterpillarLayout V) :
    CaterpillarLayout V := by
  classical
  exact L.mapEquiv (Equiv.swap u v)

/-- `swapVerts` is `mapEquiv` along `Equiv.swap u v`. -/
theorem swapVerts_eq_mapEquiv {V : Type*} [DecidableEq V] (u v : V) (L : CaterpillarLayout V) :
    L.swapVerts u v = L.mapEquiv (Equiv.swap u v) := by
  unfold swapVerts
  congr 1
  ext x
  exact congrFun (congrArg DFunLike.coe
    (show @Equiv.swap V (Classical.decEq V) u v = @Equiv.swap V _ u v by
      congr 1; exact Subsingleton.elim _ _)) x

/-- Spine length of `L.swapVerts u v`. -/
theorem swapVerts_spine_length {V : Type*} (u v : V) (L : CaterpillarLayout V) :
    (L.swapVerts u v).spine.length = L.spine.length := by
  classical
  rw [L.swapVerts_eq_mapEquiv, L.mapEquiv_spine_length]

/-- Segment index value under `L.swapVerts u v`. -/
theorem swapVerts_segIdx_val {V : Type*} [DecidableEq V] (u v : V) (L : CaterpillarLayout V)
    (w : V) :
    ((L.swapVerts u v).segIdx w).val = (L.segIdx (Equiv.swap u v w)).val := by
  rw [L.swapVerts_eq_mapEquiv, L.mapEquiv_segIdx_val, Equiv.symm_swap]

/-- Spine membership under `L.swapVerts u v`. -/
theorem swapVerts_isSpine_iff {V : Type*} [DecidableEq V] (u v : V) (L : CaterpillarLayout V)
    (w : V) :
    (L.swapVerts u v).IsSpine w ↔ L.IsSpine (Equiv.swap u v w) := by
  rw [L.swapVerts_eq_mapEquiv, isSpine_iff_mem_spine, isSpine_iff_mem_spine, mapEquiv_spine,
    List.mem_map]
  constructor
  · rintro ⟨x, hx, hxw⟩
    have hEq : Equiv.swap u v w = x := by
      rw [← hxw, Equiv.swap_apply_self]
    rwa [hEq]
  · intro hx
    exact ⟨Equiv.swap u v w, hx, Equiv.swap_apply_self _ _ _⟩

/-- Distance identity under `L.swapVerts u v`. -/
theorem dist_swapVerts {V : Type*} [DecidableEq V] (u v : V) (L : CaterpillarLayout V)
    (a b : V) :
    (L.swapVerts u v).toSimpleGraph.dist a b =
      L.toSimpleGraph.dist (Equiv.swap u v a) (Equiv.swap u v b) := by
  rw [L.swapVerts_eq_mapEquiv]
  have h := L.dist_mapEquiv (Equiv.swap u v) (Equiv.swap u v a) (Equiv.swap u v b)
  simpa only [Equiv.swap_apply_self] using h

/-- Swapping a vertex with itself leaves the underlying graph unchanged. -/
theorem swapVerts_self_toSimpleGraph {V : Type*} (u : V) (L : CaterpillarLayout V) :
    (L.swapVerts u u).toSimpleGraph = L.toSimpleGraph := by
  classical
  rw [L.swapVerts_eq_mapEquiv]
  ext a b
  have hi := (L.mapEquivIso (Equiv.swap u u)).map_rel_iff (a := a) (b := b)
  simpa [mapEquivIso_apply] using hi

/-- Graph isomorphism induced by `CaterpillarLayout.swapVerts`. -/
noncomputable def swapVertsIso {V : Type*} (u v : V) (L : CaterpillarLayout V) :
    L.toSimpleGraph ≃g (L.swapVerts u v).toSimpleGraph := by
  classical
  exact L.mapEquivIso (Equiv.swap u v)

/-- Move a leg `v` of `L` to segment `j`. -/
@[expose] noncomputable def moveLeg {V : Type*} (L : CaterpillarLayout V) (v : V) (hv : L.IsLeg v)
    (j : Fin L.spine.length) : CaterpillarLayout V := by
  classical
  exact
    { spine := L.spine
      segIdx := Function.update L.segIdx v j
      spine_ne_nil := L.spine_ne_nil
      spine_nodup := L.spine_nodup
      segIdx_spine := fun i ↦ by
        have hne : L.spine.get i ≠ v := fun heq ↦
          (L.isLeg_iff_not_isSpine v).mp hv (by rw [← heq]; exact L.isSpine_spineVert i)
        change Function.update L.segIdx v j (L.spine.get i) = i
        rw [Function.update_of_ne hne, L.segIdx_spine i] }

theorem moveLeg_isLeg {V : Type*} (L : CaterpillarLayout V) {v : V} (hv : L.IsLeg v)
    (j : Fin L.spine.length) (x : V) :
    (L.moveLeg v hv j).IsLeg x ↔ L.IsLeg x := by
  classical
  simp only [isLeg_iff_not_isSpine, isSpine_iff_mem_spine, moveLeg]

theorem moveLeg_segIdx_of_ne {V : Type*} (L : CaterpillarLayout V) {v : V} (hv : L.IsLeg v)
    (j : Fin L.spine.length) {x : V} (hx : x ≠ v) :
    (L.moveLeg v hv j).segIdx x = L.segIdx x := by
  classical
  change Function.update L.segIdx v j x = L.segIdx x
  exact Function.update_of_ne hx _ _

theorem moveLeg_segIdx_self {V : Type*} (L : CaterpillarLayout V) {v : V} (hv : L.IsLeg v)
    (j : Fin L.spine.length) :
    (L.moveLeg v hv j).segIdx v = j := by
  classical
  change Function.update L.segIdx v j v = j
  exact Function.update_self _ _ _

end CaterpillarLayout

end Papers.arxiv_2608_24510
