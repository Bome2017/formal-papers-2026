module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, Leeja R,
   "Hardness and Tractability of T_{h+1}-Free Edge Deletion", arXiv:2602.00644,
   https://arxiv.org/abs/2602.00644, DOI: https://doi.org/10.1016/j.tcs.2026.116312. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00644.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 5: FPT Parameterized by Neighborhood Diversity and `h` via ILP

This file formalizes Theorem 9 (Section 5, `sec3`) of Gaikwad, Maity, and Leeja R,
*"Hardness and Tractability of `T_{h+1}`-Free Edge Deletion"* (arXiv:2602.00644), reusing
`SimpleGraph.IsTwinPartition`, `SimpleGraph.neighborhoodDiversity`, and
`SimpleGraph.exists_isTwinPartition_neighborhoodDiversity` from
`PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity`:

* **Component types `𝒜`** (`ndTypeSet`): vectors `a : Fin t → ℕ` with `a i ≤ |P_i|` and
  `1 ≤ ∑_i a_i ≤ h`.
* **Exact ILP formulation** (`NDILPFeasible`, `ndTypeEdges`, `ndILPKeptEdges`, `ndILPObjective`):
  minimize `|E(G)| - ∑_{a ∈ 𝒜} x_a * (∑_i c_i * choose(a_i, 2) + ∑_{i < j} z_{i,j} a_i a_j)`
  subject to `∑_{a ∈ 𝒜} a_i * x_a = |P_i|` for every `i ∈ Fin t` and `x_a ∈ ℕ`.
* **Exact equivalence** (`theorem9_ilp_to_solution`, `theorem9_solution_to_ilp`,
  `theorem9_ilp_characterization`, `theorem9_neighborhoodDiversity_ilp`): for any twin partition
  `P : Fin t → Set V` (and in particular an optimal twin partition of size
  `t = G.neighborhoodDiversity`), `HasTFreeEdgeDeletion G k h` holds if and only if there exists
  a feasible ILP assignment `x` with objective `≤ k`.
* **ILP size and parameter bounds** (`theorem9_type_count_le`, `theorem9_var_bound`,
  `theorem9_objective_bound`): `|𝒜| ≤ Nat.choose (h + t) t` (stars-and-bars), every variable
  satisfies `x_a ≤ n`, and the objective value is bounded by `|E(G)| ≤ n^2`.
-/

@[expose] public section

namespace Papers.arxiv_2602_00644

open SimpleGraph Finset

section StarsAndBars

/-- Hockey-stick identity: `∑_{m=0}^{h} choose(m + t, t) = choose(h + t + 1, t + 1)`. -/
private lemma sum_range_choose_add (t h : ℕ) :
    ∑ m ∈ Finset.range (h + 1), Nat.choose (m + t) t = Nat.choose (h + t + 1) (t + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : h + 1 + t + 1 = (h + t + 1) + 1 := by omega
    have h2 : h + 1 + t = h + t + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (h + t + 1) t, Nat.add_comm]

/-- Stars-and-bars cardinality: the set of tuples `a : Fin t → ℕ` with `∑ i, a i ≤ h` has exact
cardinality `Nat.choose (h + t) t`. -/
theorem card_tuples_sum_le (t h : ℕ) :
    ((Fintype.piFinset fun _ : Fin t ↦ Finset.range (h + 1)).filter
      fun a ↦ ∑ i : Fin t, a i ≤ h).card = Nat.choose (h + t) t := by
  induction t generalizing h with
  | zero =>
    have hfilt : ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (h + 1)).filter
        fun a ↦ ∑ i : Fin 0, a i ≤ h) = {Fin.elim0} := by
      ext a
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact i.elim0
      · rintro rfl; exact ⟨fun i ↦ i.elim0, by simp⟩
    rw [hfilt, Finset.card_singleton]
    simp
  | succ t ih =>
    let S (n : ℕ) :=
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (h + 1)).filter
        fun a ↦ ∑ i : Fin n, a i ≤ h
    change (S (t + 1)).card = Nat.choose (h + (t + 1)) (t + 1)
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun a : Fin (t + 1) → ℕ ↦ a 0) (s := S (t + 1)) (t := Finset.range (h + 1))
      (fun a ha ↦ (Finset.mem_filter.mp ha).1 |> Fintype.mem_piFinset.mp |> (· 0))
    rw [hfib]
    have hterm : ∀ k ∈ Finset.range (h + 1),
        ((S (t + 1)).filter fun a ↦ a 0 = k).card = Nat.choose (h - k + t) t := by
      intro k hk
      have hkle : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← ih (h - k)]
      refine Finset.card_bij (fun a _ ↦ fun i : Fin t ↦ a i.succ) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haS, ha0⟩ := Finset.mem_filter.mp ha
        have hsum : a 0 + ∑ i : Fin t, a i.succ ≤ h := by
          rw [← Fin.sum_univ_succ]; exact (Finset.mem_filter.mp haS).2
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, by dsimp only; omega⟩
        have hle : a i.succ ≤ ∑ j : Fin t, a j.succ :=
          Finset.single_le_sum (f := fun j : Fin t ↦ a j.succ)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        exact Finset.mem_range.mpr (by omega)
      · intro a₁ ha₁ a₂ ha₂ heq
        ext i
        cases i using Fin.cases with
        | zero =>
          exact (Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm
        | succ j => exact congrFun heq j
      · intro b hb
        obtain ⟨hb_mem, hb_sum⟩ := Finset.mem_filter.mp hb
        let a : Fin (t + 1) → ℕ := Fin.cases k b
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · refine Fintype.mem_piFinset.mpr fun i ↦ ?_
          cases i using Fin.cases with
          | zero => exact hk
          | succ j =>
            have hj := Finset.mem_range.mp (Fintype.mem_piFinset.mp hb_mem j)
            exact Finset.mem_range.mpr (by change b j < h + 1; omega)
        · rw [Fin.sum_univ_succ]
          change k + ∑ i : Fin t, b i ≤ h
          omega
        · ext j; rfl
    rw [Finset.sum_congr rfl hterm]
    -- Reindex `k ↦ h - k` on `Finset.range (h + 1)`
    have hrev : ∑ k ∈ Finset.range (h + 1), Nat.choose (h - k + t) t =
        ∑ m ∈ Finset.range (h + 1), Nat.choose (m + t) t := by
      refine Finset.sum_bij (fun k _ ↦ h - k) ?_ ?_ ?_ ?_
      · intro k hk
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
        have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
        omega
      · intro m hm
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact ⟨h - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrev, sum_range_choose_add]
    have heq : h + t + 1 = h + (t + 1) := by omega
    rw [heq]

end StarsAndBars

section NDILP

variable {V : Type*}

/-- Finite set of vertices in twin class `P i`. -/
noncomputable def ndClassFinset [Fintype V] {t : ℕ} (P : Fin t → Set V) (i : Fin t) : Finset V :=
  let _ : ∀ v, Decidable (v ∈ P i) := fun _ ↦ Classical.propDecidable _
  Finset.univ.filter fun v : V ↦ v ∈ P i

/-- Clique indicator `c_i ∈ {0, 1}` of twin class `P i`: `1` iff `P i` contains at least one
edge (equivalently, `P i` is a clique of size `≥ 2`). -/
noncomputable def ndCliqueInd {t : ℕ} (G : SimpleGraph V) (P : Fin t → Set V) (i : Fin t) : ℕ :=
  let _ := Classical.propDecidable (∃ u ∈ P i, ∃ v ∈ P i, G.Adj u v)
  if ∃ u ∈ P i, ∃ v ∈ P i, G.Adj u v then 1 else 0

/-- Cross-class adjacency indicator `z_{i,j} ∈ {0, 1}`: `1` iff there is an edge between `P i`
and `P j` (equivalently, all edges between `P i` and `P j` are present). -/
noncomputable def ndAdjInd {t : ℕ} (G : SimpleGraph V) (P : Fin t → Set V)
    (i j : Fin t) : ℕ :=
  let _ := Classical.propDecidable (∃ u ∈ P i, ∃ v ∈ P j, G.Adj u v)
  if ∃ u ∈ P i, ∃ v ∈ P j, G.Adj u v then 1 else 0

/-- The finite set `𝒜` of component types `a : Fin t → ℕ` with `a i ≤ |P i|` and
`1 ≤ ∑ i, a i ≤ h`. -/
noncomputable def ndTypeSet [Fintype V] {t : ℕ} (P : Fin t → Set V) (h : ℕ) :
    Finset (Fin t → ℕ) :=
  (Fintype.piFinset fun _ : Fin t ↦ Finset.range (h + 1)).filter fun a ↦
    (∀ i : Fin t, a i ≤ (ndClassFinset P i).card) ∧
    1 ≤ (∑ i : Fin t, a i) ∧
    (∑ i : Fin t, a i) ≤ h

/-- Number of edges of `G` inside a vertex subset of type `a : Fin t → ℕ`:
`∑_i c_i * choose(a_i, 2) + ∑_{i < j} z_{i,j} * a_i * a_j`. -/
noncomputable def ndTypeEdges {t : ℕ} (G : SimpleGraph V) (P : Fin t → Set V)
    (a : Fin t → ℕ) : ℕ :=
  (∑ i : Fin t, ndCliqueInd G P i * Nat.choose (a i) 2) +
  (∑ i : Fin t, ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ i < j),
    ndAdjInd G P i j * (a i * a j))

/-- Total edges retained inside components under ILP multiplicity vector `x : (Fin t → ℕ) → ℕ`. -/
noncomputable def ndILPKeptEdges [Fintype V] {t : ℕ} (G : SimpleGraph V) (P : Fin t → Set V)
    (h : ℕ) (x : (Fin t → ℕ) → ℕ) : ℕ :=
  ∑ a ∈ ndTypeSet P h, x a * ndTypeEdges G P a

/-- ILP objective `|E(G)| - ∑_{a ∈ 𝒜} x_a * ndTypeEdges G P a` (number of deleted edges). -/
noncomputable def ndILPObjective [Fintype V] {t : ℕ} (G : SimpleGraph V) (P : Fin t → Set V)
    (h : ℕ) (x : (Fin t → ℕ) → ℕ) : ℕ :=
  let _ := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  G.edgeFinset.card - ndILPKeptEdges G P h x

/-- ILP feasibility constraints: `∑_{a ∈ 𝒜} a_i * x_a = |P_i|` for every `i ∈ Fin t`. -/
def NDILPFeasible [Fintype V] {t : ℕ} (P : Fin t → Set V) (h : ℕ)
    (x : (Fin t → ℕ) → ℕ) : Prop :=
  ∀ i : Fin t, ∑ a ∈ ndTypeSet P h, a i * x a = (ndClassFinset P i).card

/-- Exact edge count of `G` inside any vertex subset `S : Finset V`, in terms of its intersection
vector `a(i) := |S ∩ P_i|`. -/
private lemma card_edges_within_eq_ndTypeEdges [Fintype V] {t : ℕ} {G : SimpleGraph V}
    {P : Fin t → Set V} (hP : G.IsTwinPartition P) (S : Finset V) :
    let _ := Classical.decEq V
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    (G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ S).card =
      ndTypeEdges G P (fun i ↦ (S ∩ ndClassFinset P i).card) := by
  classical
  let E_S := G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ S
  let cls (v : V) : Fin t := (hP.exists_unique_mem v).exists.choose
  have hcls_mem : ∀ v : V, v ∈ P (cls v) := fun v ↦ (hP.exists_unique_mem v).exists.choose_spec
  have hcls_iff : ∀ (v : V) (i : Fin t), cls v = i ↔ v ∈ P i := fun v i ↦
    ⟨fun h ↦ h ▸ hcls_mem v, fun hv ↦ hP.eq_of_mem (hcls_mem v) hv⟩
  let Si (i : Fin t) : Finset V := S ∩ ndClassFinset P i
  have hSi_mem : ∀ (i : Fin t) (v : V), v ∈ Si i ↔ v ∈ S ∧ cls v = i := fun i v ↦ by
    simp only [Si, ndClassFinset, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      hcls_iff]
  -- Split `E_S` into intra-class edges `E_intra` and inter-class edges `E_inter`
  let E_intra := E_S.filter fun e ↦ ∃ i : Fin t, ∀ w ∈ e, cls w = i
  let E_inter := E_S.filter fun e ↦ ¬ ∃ i : Fin t, ∀ w ∈ e, cls w = i
  have hdisj_ie : Disjoint E_intra E_inter := Finset.disjoint_left.mpr fun e h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion_ie : E_S = E_intra ∪ E_inter := by
    ext e; simp only [E_intra, E_inter, Finset.mem_union, Finset.mem_filter]; tauto
  -- 1. Count intra-class edges
  have h_intra : E_intra.card = ∑ i : Fin t, ndCliqueInd G P i * Nat.choose (Si i).card 2 := by
    let partE (i : Fin t) : Finset (Sym2 V) := E_S.filter fun e ↦ ∀ w ∈ e, cls w = i
    have hpart_disj :
        Set.PairwiseDisjoint ((Finset.univ : Finset (Fin t)) : Set (Fin t)) partE := by
      intro i _ j _ hne
      change Disjoint (partE i) (partE j)
      rw [Finset.disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with
      | _ u v =>
        have hi := (Finset.mem_filter.mp h1).2 u (Sym2.mem_mk_left u v)
        have hj := (Finset.mem_filter.mp h2).2 u (Sym2.mem_mk_left u v)
        exact hne (hi.symm.trans hj)
    have hpart_union : E_intra = Finset.univ.biUnion partE := by
      ext e
      simp only [E_intra, partE, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      tauto
    rw [hpart_union, Finset.card_biUnion hpart_disj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold ndCliqueInd
    by_cases hclq : ∃ u ∈ P i, ∃ v ∈ P i, G.Adj u v
    · simp only [hclq, ↓reduceIte, one_mul]
      have hall : ∀ u ∈ P i, ∀ v ∈ P i, u ≠ v → G.Adj u v := by
        rcases (hP.isTwinClass i).adj_all_or_none with hall | hnone
        · exact fun u hu v hv hne ↦ hall hu hv hne
        · obtain ⟨u, hu, v, hv, hadj⟩ := hclq
          exact (hnone hu hv hadj).elim
      -- `partE i` is in bijection with `powersetCard 2 (Si i)`
      rw [← Finset.card_powersetCard 2 (Si i)]
      refine Finset.card_bij
        (fun e _ ↦ Finset.univ.filter fun w : V ↦ w ∈ e) ?_ ?_ ?_
      · intro e he
        obtain ⟨heS, hcls_e⟩ := Finset.mem_filter.mp he
        obtain ⟨heG, hwS⟩ := Finset.mem_filter.mp heS
        induction e using Sym2.ind with
        | _ u v =>
          have hne : u ≠ v := G.ne_of_adj (mem_edgeFinset.mp heG)
          have hpair : (Finset.univ.filter fun w : V ↦ w ∈ s(u, v)) = {u, v} := by
            ext w; simp [Sym2.mem_iff]
          rw [hpair, Finset.mem_powersetCard]
          refine ⟨?_, Finset.card_pair hne⟩
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact (hSi_mem i w).mpr
              ⟨hwS w (Sym2.mem_mk_left w v), hcls_e w (Sym2.mem_mk_left w v)⟩
          · rw [Finset.mem_singleton.mp hw']
            exact (hSi_mem i v).mpr
              ⟨hwS v (Sym2.mem_mk_right u v), hcls_e v (Sym2.mem_mk_right u v)⟩
      · intro e₁ _ e₂ _ heq
        ext w
        have := Finset.ext_iff.mp heq w
        simpa using this
      · intro B hB
        obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
        obtain ⟨u, v, hne, rfl⟩ := Finset.card_eq_two.mp hBcard
        have hu := (hSi_mem i u).mp (hBsub (Finset.mem_insert_self u {v}))
        have hv := (hSi_mem i v).mp (hBsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
        have hadj : G.Adj u v := hall u ((hcls_iff u i).mp hu.2) v ((hcls_iff v i).mp hv.2) hne
        refine ⟨s(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨mem_edgeFinset.mpr hadj, fun w hw ↦ ?_⟩, fun w hw ↦ ?_⟩, ?_⟩
        · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact hu.1; exact hv.1]
        · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact hu.2; exact hv.2]
        · ext w; simp [Sym2.mem_iff]
    · simp only [hclq, ↓reduceIte, zero_mul]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun e he ↦ ?_)
      obtain ⟨heS, hcls_e⟩ := Finset.mem_filter.mp he
      have heG := mem_edgeFinset.mp (Finset.mem_filter.mp heS).1
      induction e using Sym2.ind with
      | _ u v =>
        exact hclq ⟨u, (hcls_iff u i).mp (hcls_e u (Sym2.mem_mk_left u v)),
          v, (hcls_iff v i).mp (hcls_e v (Sym2.mem_mk_right u v)), heG⟩
  -- 2. Count inter-class edges
  have h_inter : E_inter.card =
      ∑ i : Fin t, ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ i < j),
        ndAdjInd G P i j * ((Si i).card * (Si j).card) := by
    let pairs : Finset (Fin t × Fin t) :=
      Finset.univ.biUnion fun i : Fin t ↦
        (Finset.univ.filter fun j : Fin t ↦ i < j).image fun j ↦ (i, j)
    let partPair (ij : Fin t × Fin t) : Finset (Sym2 V) :=
      E_S.filter fun e ↦ ∃ u ∈ Si ij.1, ∃ v ∈ Si ij.2, e = s(u, v)
    have hdisj_pair : Set.PairwiseDisjoint (pairs : Set (Fin t × Fin t)) partPair := by
      rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hne
      simp only [Finset.mem_coe, pairs, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_filter] at h1 h2
      obtain ⟨i₁', j₁', hlt1, hp1⟩ := h1
      obtain ⟨i₂', j₂', hlt2, hp2⟩ := h2
      rcases Prod.mk.inj hp1.symm with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hp2.symm with ⟨rfl, rfl⟩
      change Disjoint (partPair (i₁, j₁)) (partPair (i₂, j₂))
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨_, u₁, hu₁, v₁, hv₁, rfl⟩ := Finset.mem_filter.mp he1
      obtain ⟨_, u₂, hu₂, v₂, hv₂, heq⟩ := Finset.mem_filter.mp he2
      have hu₁c := ((hSi_mem i₁ u₁).mp hu₁).2
      have hv₁c := ((hSi_mem j₁ v₁).mp hv₁).2
      have hu₂c := ((hSi_mem i₂ u₂).mp hu₂).2
      have hv₂c := ((hSi_mem j₂ v₂).mp hv₂).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (Prod.ext (hu₁c.symm.trans hu₂c) (hv₁c.symm.trans hv₂c))
      · have hlt2' : j₁ < i₁ := by rw [← hv₁c, hu₂c, ← hu₁c, hv₂c]; exact hlt2
        exact lt_asymm hlt1 hlt2'
    have hunion_pair : E_inter = pairs.biUnion partPair := by
      ext e
      simp only [E_inter, pairs, partPair, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨heS, hnot⟩
        have hwS := (Finset.mem_filter.mp heS).2
        induction e using Sym2.ind with
        | _ u v =>
          have hne : cls u ≠ cls v := fun heq ↦ hnot ⟨cls u, fun w hw ↦ by
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · rfl
            · exact heq.symm⟩
          have huS := hwS u (Sym2.mem_mk_left u v)
          have hvS := hwS v (Sym2.mem_mk_right u v)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨(cls u, cls v), ⟨cls u, cls v, hlt, rfl⟩, heS,
              u, (hSi_mem _ u).mpr ⟨huS, rfl⟩, v, (hSi_mem _ v).mpr ⟨hvS, rfl⟩, rfl⟩
          · exact ⟨(cls v, cls u), ⟨cls v, cls u, hgt, rfl⟩, heS,
              v, (hSi_mem _ v).mpr ⟨hvS, rfl⟩, u, (hSi_mem _ u).mpr ⟨huS, rfl⟩, Sym2.eq_swap⟩
      · rintro ⟨⟨i, j⟩, ⟨i', j', hlt, hp⟩, heS, u, hu, v, hv, rfl⟩
        rcases Prod.mk.inj hp.symm with ⟨rfl, rfl⟩
        refine ⟨heS, fun ⟨c, hc⟩ ↦ ?_⟩
        have hi : i = c := ((hSi_mem i u).mp hu).2.symm.trans (hc u (Sym2.mem_mk_left u v))
        have hj : j = c := ((hSi_mem j v).mp hv).2.symm.trans (hc v (Sym2.mem_mk_right u v))
        exact (ne_of_lt hlt) (hi.trans hj.symm)
    rw [hunion_pair, Finset.card_biUnion hdisj_pair]
    have hdisj_idx : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin t)) : Set (Fin t))
        (fun i : Fin t ↦ (Finset.univ.filter fun j : Fin t ↦ i < j).image fun j ↦ (i, j)) := by
      intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      obtain ⟨_, _, hp1⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, hp2⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj hp1).1.trans (Prod.mk.inj hp2).1.symm)
    rw [Finset.sum_biUnion hdisj_idx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ (Prod.mk.inj h).2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    unfold ndAdjInd
    by_cases hadj : ∃ u ∈ P i, ∃ v ∈ P j, G.Adj u v
    · simp only [hadj, ↓reduceIte, one_mul]
      have hall : ∀ u ∈ P i, ∀ v ∈ P j, G.Adj u v := by
        rcases (hP.isTwinClass i).adj_between_disjoint (hP.isTwinClass j) (hP.disjoint hij) with
          h1 | h2
        · exact fun u hu v hv ↦ h1 hu hv
        · obtain ⟨u, hu, v, hv, h0⟩ := hadj
          exact (h2 hu hv h0).elim
      rw [← Finset.card_product]
      symm
      refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
      · rintro ⟨u, v⟩ huv
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        have hu' := (hSi_mem i u).mp hu
        have hv' := (hSi_mem j v).mp hv
        have huv_adj : G.Adj u v := hall u ((hcls_iff u i).mp hu'.2) v ((hcls_iff v j).mp hv'.2)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨mem_edgeFinset.mpr huv_adj, fun w hw ↦ ?_⟩, u, hu, v, hv, rfl⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact hu'.1; exact hv'.1]
      · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        obtain ⟨hu₁, hv₁⟩ := Finset.mem_product.mp h1
        obtain ⟨hu₂, hv₂⟩ := Finset.mem_product.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exfalso
          have h1c := ((hSi_mem i u₁).mp hu₁).2
          have h2c := ((hSi_mem j u₁).mp hv₂).2
          exact hij (h1c.symm.trans h2c)
      · intro e he
        obtain ⟨_, u, hu, v, hv, rfl⟩ := Finset.mem_filter.mp he
        exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    · simp only [hadj, ↓reduceIte, zero_mul]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun e he ↦ ?_)
      obtain ⟨heS, u, hu, v, hv, rfl⟩ := Finset.mem_filter.mp he
      have heG := mem_edgeFinset.mp (Finset.mem_filter.mp heS).1
      exact hadj ⟨u, (hcls_iff u i).mp ((hSi_mem i u).mp hu).2,
        v, (hcls_iff v j).mp ((hSi_mem j v).mp hv).2, heG⟩
  change E_S.card = _
  rw [hunion_ie, Finset.card_union_of_disjoint hdisj_ie, h_intra, h_inter]
  rfl

/-- Partitioning a finite set `A` across an arbitrary finite index set `I` with multiplicities
summing to `A.card`. -/
private lemma exists_finset_partition_indexed {I : Type*} [Fintype I]
    (A : Finset V) (m : I → ℕ) (hsum : ∑ b : I, m b = A.card) :
    ∃ B : I → Finset V,
      (∀ b : I, (B b).card = m b) ∧
      (∀ b₁ b₂ : I, b₁ ≠ b₂ → Disjoint (B b₁) (B b₂)) ∧
      (∀ b : I, B b ⊆ A) ∧
      (∀ v ∈ A, ∃ b : I, v ∈ B b) := by
  classical
  have hgen : ∀ (s : Finset I) (A : Finset V), ∑ b ∈ s, m b = A.card →
      ∃ B : I → Finset V,
        (∀ b ∈ s, (B b).card = m b) ∧
        (∀ b ∉ s, B b = ∅) ∧
        (∀ b₁ ∈ s, ∀ b₂ ∈ s, b₁ ≠ b₂ → Disjoint (B b₁) (B b₂)) ∧
        (∀ b ∈ s, B b ⊆ A) ∧
        (∀ v ∈ A, ∃ b ∈ s, v ∈ B b) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hsum
      have hA : A = ∅ := Finset.card_eq_zero.mp (by simpa using hsum.symm)
      subst hA
      exact ⟨fun _ ↦ ∅, by simp, by simp, by simp, by simp, by simp⟩
    | @insert b₀ s hb₀ ih =>
      intro A hsum
      rw [Finset.sum_insert hb₀] at hsum
      have hm0 : m b₀ ≤ A.card := by omega
      obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq hm0
      have hrem : ∑ b ∈ s, m b = (A \ A₀).card := by
        rw [Finset.card_sdiff_of_subset hA₀_sub, hA₀_card]
        omega
      obtain ⟨B', hB'_card, hB'_out, hB'_disj, hB'_sub, hB'_cov⟩ := ih (A \ A₀) hrem
      let B : I → Finset V := fun b ↦ if b = b₀ then A₀ else B' b
      refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · simp [B, hA₀_card]
        · have hne : b ≠ b₀ := fun h ↦ hb₀ (h ▸ hbs)
          simp [B, hne, hB'_card b hbs]
      · intro b hb
        have hne : b ≠ b₀ := fun h ↦ hb (h ▸ Finset.mem_insert_self b₀ s)
        have hns : b ∉ s := fun h ↦ hb (Finset.mem_insert_of_mem h)
        simp [B, hne, hB'_out b hns]
      · intro b₁ hb₁ b₂ hb₂ hne
        rcases Finset.mem_insert.mp hb₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hb₂ with rfl | h2
        · exact (hne rfl).elim
        · have hne2 : b₂ ≠ b₁ := Ne.symm hne
          simp only [B, ↓reduceIte, hne2]
          exact Disjoint.mono_right (hB'_sub b₂ h2) disjoint_sdiff_self_right
        · simp only [B, ↓reduceIte, hne]
          exact Disjoint.mono_left (hB'_sub b₁ h1) Finset.sdiff_disjoint
        · have hne1 : b₁ ≠ b₀ := fun h ↦ hb₀ (h ▸ h1)
          have hne2 : b₂ ≠ b₀ := fun h ↦ hb₀ (h ▸ h2)
          simp only [B, hne1, hne2, ↓reduceIte]
          exact hB'_disj b₁ h1 b₂ h2 hne
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · simp [B, hA₀_sub]
        · have hne : b ≠ b₀ := fun h ↦ hb₀ (h ▸ hbs)
          simp only [B, hne, ↓reduceIte]
          exact (hB'_sub b hbs).trans Finset.sdiff_subset
      · intro v hv
        by_cases hv0 : v ∈ A₀
        · exact ⟨b₀, Finset.mem_insert_self _ _, by simp [B, hv0]⟩
        · obtain ⟨b, hbs, hvb⟩ := hB'_cov v (Finset.mem_sdiff.mpr ⟨hv, hv0⟩)
          have hne : b ≠ b₀ := fun h ↦ hb₀ (h ▸ hbs)
          exact ⟨b, Finset.mem_insert_of_mem hbs, by simp [B, hne, hvb]⟩
  obtain ⟨B, hcard, _, hdisj, hsub, hcov⟩ := hgen Finset.univ A hsum
  exact ⟨B, fun b ↦ hcard b (Finset.mem_univ b),
    fun b₁ b₂ hne ↦ hdisj b₁ (Finset.mem_univ _) b₂ (Finset.mem_univ _) hne,
    fun b ↦ hsub b (Finset.mem_univ _),
    fun v hv ↦ by obtain ⟨b, _, hvb⟩ := hcov v hv; exact ⟨b, hvb⟩⟩

/-- **Theorem 9 (ILP to graph solution)**: Every feasible ILP assignment `x` yields a feasible
`T_{h+1}`-Free Edge Deletion set `F` of cardinality `ndILPObjective G P h x`. -/
theorem theorem9_ilp_to_solution [Fintype V] {t h : ℕ} {G : SimpleGraph V}
    {P : Fin t → Set V} (hP : G.IsTwinPartition P) {x : (Fin t → ℕ) → ℕ}
    (hfeas : NDILPFeasible P h x) :
    ∃ F : Finset (Sym2 V), IsTFreeEdgeDeletionSet G h F ∧
      F.card = ndILPObjective G P h x := by
  classical
  -- Index all blocks by `Blk := Σ a : {a // a ∈ ndTypeSet P h}, Fin (x a.1)`
  let Blk := Σ a : {a : Fin t → ℕ // a ∈ ndTypeSet P h}, Fin (x a.1)
  have hsum_blk : ∀ i : Fin t, ∑ b : Blk, b.1.1 i = (ndClassFinset P i).card := by
    intro i
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.univ_eq_attach]
    calc
      ∑ a ∈ (ndTypeSet P h).attach, x a.1 * a.1 i
        = ∑ a ∈ ndTypeSet P h, a i * x a := by
            rw [← Finset.sum_attach (ndTypeSet P h) (fun a ↦ a i * x a)]
            exact Finset.sum_congr rfl fun a _ ↦ Nat.mul_comm _ _
      _ = (ndClassFinset P i).card := hfeas i
  -- For each class `i : Fin t`, partition `ndClassFinset P i` into blocks `B i b` of size `b.1.1 i`
  have hpart_i : ∀ i : Fin t, ∃ B : Blk → Finset V,
      (∀ b : Blk, (B b).card = b.1.1 i) ∧
      (∀ b₁ b₂ : Blk, b₁ ≠ b₂ → Disjoint (B b₁) (B b₂)) ∧
      (∀ b : Blk, B b ⊆ ndClassFinset P i) ∧
      (∀ v ∈ ndClassFinset P i, ∃ b : Blk, v ∈ B b) := fun i ↦
    exists_finset_partition_indexed (ndClassFinset P i) (fun b : Blk ↦ b.1.1 i) (hsum_blk i)
  let Bi (i : Fin t) : Blk → Finset V := (hpart_i i).choose
  have hBi_card : ∀ i b, (Bi i b).card = b.1.1 i := fun i ↦ (hpart_i i).choose_spec.1
  have hBi_disj : ∀ i b₁ b₂, b₁ ≠ b₂ → Disjoint (Bi i b₁) (Bi i b₂) :=
    fun i ↦ (hpart_i i).choose_spec.2.1
  have hBi_sub : ∀ i b, Bi i b ⊆ ndClassFinset P i := fun i ↦ (hpart_i i).choose_spec.2.2.1
  have hBi_cov : ∀ i v, v ∈ ndClassFinset P i → ∃ b : Blk, v ∈ Bi i b :=
    fun i ↦ (hpart_i i).choose_spec.2.2.2
  -- Assemble each block `Q b := ⋃_i Bi i b`
  let Q (b : Blk) : Finset V := Finset.univ.biUnion fun i : Fin t ↦ Bi i b
  have hdisj_class : ∀ i j : Fin t, i ≠ j → Disjoint (ndClassFinset P i) (ndClassFinset P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact Set.disjoint_left.mp (hP.disjoint hij)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hQ_inter : ∀ (b : Blk) (i : Fin t), Q b ∩ ndClassFinset P i = Bi i b := by
    intro b i
    ext v
    simp only [Q, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hvj⟩, hvi⟩
      by_cases hij : j = i
      · exact hij ▸ hvj
      · exact (Finset.disjoint_left.mp (hdisj_class j i hij) (hBi_sub j b hvj) hvi).elim
    · intro hvi
      exact ⟨⟨i, hvi⟩, hBi_sub i b hvi⟩
  have hQ_card : ∀ b : Blk, (Q b).card = ∑ i : Fin t, b.1.1 i := by
    intro b
    have hpd : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin t)) : Set (Fin t))
        (fun i : Fin t ↦ Bi i b) := by
      intro i _ j _ hij
      change Disjoint (Bi i b) (Bi j b)
      exact Disjoint.mono (hBi_sub i b) (hBi_sub j b) (hdisj_class i j hij)
    rw [Finset.card_biUnion hpd]
    exact Finset.sum_congr rfl fun i _ ↦ hBi_card i b
  have hQ_le_h : ∀ b : Blk, (Q b).card ≤ h := by
    intro b
    rw [hQ_card b]
    exact (Finset.mem_filter.mp b.1.2).2.2.2
  have hQ_disj : ∀ b₁ b₂ : Blk, b₁ ≠ b₂ → Disjoint (Q b₁) (Q b₂) := by
    intro b₁ b₂ hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨i₁, _, hv₁⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨i₂, _, hv₂⟩ := Finset.mem_biUnion.mp h2
    by_cases hij : i₁ = i₂
    · subst hij
      exact Finset.disjoint_left.mp (hBi_disj i₁ b₁ b₂ hne) hv₁ hv₂
    · exact Finset.disjoint_left.mp (hdisj_class i₁ i₂ hij) (hBi_sub i₁ b₁ hv₁) (hBi_sub i₂ b₂ hv₂)
  have hQ_cov : ∀ v : V, ∃ b : Blk, v ∈ Q b := by
    intro v
    obtain ⟨i, hi⟩ := (hP.exists_unique_mem v).exists
    obtain ⟨b, hvb⟩ := hBi_cov i v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hi⟩)
    exact ⟨b, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvb⟩⟩
  -- Define `F` as all edges of `G` NOT contained in a single `Q b`
  let E_in (b : Blk) : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ Q b
  let E_kept : Finset (Sym2 V) := Finset.univ.biUnion E_in
  let F : Finset (Sym2 V) := G.edgeFinset \ E_kept
  have hE_kept_sub : E_kept ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨b, _, hbe⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp hbe).1
  have hE_in_disj : Set.PairwiseDisjoint ((Finset.univ : Finset Blk) : Set Blk) E_in := by
    intro b₁ _ b₂ _ hne
    change Disjoint (E_in b₁) (E_in b₂)
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      exact Finset.disjoint_left.mp (hQ_disj b₁ b₂ hne)
        ((Finset.mem_filter.mp h1).2 u (Sym2.mem_mk_left u v))
        ((Finset.mem_filter.mp h2).2 u (Sym2.mem_mk_left u v))
  have hE_kept_card : E_kept.card = ndILPKeptEdges G P h x := by
    rw [Finset.card_biUnion hE_in_disj]
    have hE_in_card : ∀ b : Blk, (E_in b).card = ndTypeEdges G P b.1.1 := by
      intro b
      rw [card_edges_within_eq_ndTypeEdges hP (Q b)]
      have hvec : (fun i : Fin t ↦ (Q b ∩ ndClassFinset P i).card) = b.1.1 := by
        ext i; rw [hQ_inter b i, hBi_card i b]
      rw [hvec]
    rw [Finset.sum_congr rfl fun b _ ↦ hE_in_card b]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.univ_eq_attach]
    unfold ndILPKeptEdges
    exact Finset.sum_attach (ndTypeSet P h) (fun a ↦ x a * ndTypeEdges G P a)
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    exact mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp he)).1
  · let Gdel := G.deleteEdges (F : Set (Sym2 V))
    have hstay_adj : ∀ (b : Blk) {u v : V}, Gdel.Adj u v → u ∈ Q b → v ∈ Q b := by
      intro b u v huv hu
      obtain ⟨hadj, hnotF⟩ := deleteEdges_adj.mp huv
      have hkept : s(u, v) ∈ E_kept := by
        by_contra hnot
        exact hnotF (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hadj, hnot⟩))
      obtain ⟨b', _, hb'⟩ := Finset.mem_biUnion.mp hkept
      have hu' : u ∈ Q b' := (Finset.mem_filter.mp hb').2 u (Sym2.mem_mk_left u v)
      have hv' : v ∈ Q b' := (Finset.mem_filter.mp hb').2 v (Sym2.mem_mk_right u v)
      have hbb' : b = b' := by
        by_contra hne
        exact Finset.disjoint_left.mp (hQ_disj b b' hne) hu hu'
      exact hbb' ▸ hv'
    have hstay_walk : ∀ (b : Blk) {u v : V}, Gdel.Walk u v → u ∈ Q b → v ∈ Q b := by
      intro b u v w
      induction w with
      | nil => exact id
      | cons h _ ih => intro hu; exact ih (hstay_adj b h hu)
    rw [hasBoundedComponents_iff_card_filter]
    intro v
    obtain ⟨b, hvb⟩ := hQ_cov v
    have hsub : (Finset.univ.filter fun w : V ↦ Gdel.Reachable v w) ⊆ Q b := by
      intro w hw
      obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
      exact hstay_walk b p hvb
    exact (Finset.card_le_card hsub).trans (hQ_le_h b)
  · rw [Finset.card_sdiff_of_subset hE_kept_sub, hE_kept_card]
    rfl

/-- **Theorem 9 (graph solution to ILP)**: Every optimal `T_{h+1}`-Free Edge Deletion set `F`
induces a feasible ILP assignment `x` whose objective equals `F.card`. -/
theorem theorem9_solution_to_ilp [Fintype V] {t h : ℕ} {G : SimpleGraph V}
    {P : Fin t → Set V} (hP : G.IsTwinPartition P) {F : Finset (Sym2 V)}
    (hFopt : IsOptimalTFreeEdgeDeletionSet G h F) :
    ∃ x : (Fin t → ℕ) → ℕ, NDILPFeasible P h x ∧ ndILPObjective G P h x = F.card := by
  classical
  let G' := G.deleteEdges (F : Set (Sym2 V))
  let compOf (v : V) : Finset V := Finset.univ.filter fun w : V ↦ G'.Reachable v w
  let Comps : Finset (Finset V) := Finset.univ.image compOf
  let typeOf (C : Finset V) : Fin t → ℕ := fun i ↦ (C ∩ ndClassFinset P i).card
  let x : (Fin t → ℕ) → ℕ := fun a ↦ (Comps.filter fun C ↦ typeOf C = a).card
  -- Basic partition properties of `Comps`
  have hC_disj : Set.PairwiseDisjoint (Comps : Set (Finset V)) id := by
    intro C₁ h1 C₂ h2 hne
    change Disjoint C₁ C₂
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp h2
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hr12 : G'.Reachable v₁ v₂ :=
      (Finset.mem_filter.mp hw1).2.trans (Finset.mem_filter.mp hw2).2.symm
    apply hne
    ext z
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr ↦ hr12.symm.trans hr, fun hr ↦ hr12.trans hr⟩
  have hC_cov : ∀ v : V, ∃ C ∈ Comps, v ∈ C := fun v ↦
    ⟨compOf v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, Reachable.refl v⟩⟩
  have hdisj_class : ∀ i j : Fin t, i ≠ j → Disjoint (ndClassFinset P i) (ndClassFinset P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact Set.disjoint_left.mp (hP.disjoint hij)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hC_sum_eq : ∀ C : Finset V, ∑ i : Fin t, typeOf C i = C.card := by
    intro C
    have hunion : C = Finset.univ.biUnion fun i : Fin t ↦ C ∩ ndClassFinset P i := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, ndClassFinset,
        Finset.mem_filter]
      constructor
      · intro hv
        obtain ⟨i, hi⟩ := (hP.exists_unique_mem v).exists
        exact ⟨i, hv, hi⟩
      · rintro ⟨_, hv, _⟩; exact hv
    have hpd : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin t)) : Set (Fin t))
        (fun i : Fin t ↦ C ∩ ndClassFinset P i) := by
      intro i _ j _ hij
      change Disjoint _ _
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj_class i j hij)
    conv_rhs => rw [hunion]
    rw [Finset.card_biUnion hpd]
  have htype_mem : ∀ C ∈ Comps, typeOf C ∈ ndTypeSet P h := by
    intro C hC
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
    have hcard_le : (compOf v).card ≤ h := (hasBoundedComponents_iff_card_filter.mp hFopt.1.2) v
    have hcard_pos : 1 ≤ (compOf v).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Reachable.refl v⟩⟩
    have hsum : ∑ i : Fin t, typeOf (compOf v) i = (compOf v).card := hC_sum_eq (compOf v)
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_, by omega, by omega⟩
    · have hle : typeOf (compOf v) i ≤ (compOf v).card :=
        Finset.card_le_card Finset.inter_subset_left
      exact Finset.mem_range.mpr (by omega)
    · intro i; exact Finset.card_le_card Finset.inter_subset_right
  -- 1. Check `NDILPFeasible P h x`
  have hfeas : NDILPFeasible P h x := by
    intro i
    have hsum_comps : ∑ C ∈ Comps, typeOf C i = (ndClassFinset P i).card := by
      have hunion : ndClassFinset P i = Comps.biUnion fun C ↦ C ∩ ndClassFinset P i := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · intro hv
          obtain ⟨C, hC, hvC⟩ := hC_cov v
          exact ⟨C, hC, hvC, hv⟩
        · rintro ⟨_, _, _, hv⟩; exact hv
      have hpd : Set.PairwiseDisjoint (Comps : Set (Finset V))
          (fun C ↦ C ∩ ndClassFinset P i) := fun C₁ h1 C₂ h2 hne ↦ by
        change Disjoint _ _
        exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hC_disj h1 h2 hne)
      conv_rhs => rw [hunion]
      rw [Finset.card_biUnion hpd]
    rw [← hsum_comps]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Comps) (t := ndTypeSet P h)
      (g := typeOf) (f := fun C ↦ typeOf C i) htype_mem
    rw [← hfib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc
      a i * x a = ∑ _C ∈ Comps.filter (fun C ↦ typeOf C = a), a i := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ = ∑ C ∈ Comps.filter (fun C ↦ typeOf C = a), typeOf C i :=
        Finset.sum_congr rfl fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2]
  -- 2. Check `ndILPObjective G P h x = F.card`
  have hobj : ndILPObjective G P h x = F.card := by
    let E_in (C : Finset V) : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ C
    let E_kept : Finset (Sym2 V) := Comps.biUnion E_in
    -- Because `F` is optimal, `F = G.edgeFinset \ E_kept` (no edge of `F` lies inside a component)
    have hE_kept_eq : E_kept = G.edgeFinset \ F := by
      ext e
      simp only [E_kept, E_in, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨C, hC, heG, hall⟩
        refine ⟨heG, fun heF ↦ ?_⟩
        obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hC
        induction e using Sym2.ind with
        | _ u v =>
          have hu : G'.Reachable v₀ u := (Finset.mem_filter.mp (hall u (Sym2.mem_mk_left u v))).2
          have hv : G'.Reachable v₀ v := (Finset.mem_filter.mp (hall v (Sym2.mem_mk_right u v))).2
          exact hFopt.not_reachable_of_mem heF (hu.symm.trans hv)
      · rintro ⟨heG, hnotF⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G'.Adj u v := deleteEdges_adj.mpr
            ⟨mem_edgeFinset.mp heG, fun hm ↦ hnotF (Finset.mem_coe.mp hm)⟩
          refine ⟨compOf u, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩, heG, fun w hw ↦ ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, Reachable.refl w⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj.reachable⟩
    have hE_disj : Set.PairwiseDisjoint (Comps : Set (Finset V)) E_in := by
      intro C₁ h1 C₂ h2 hne
      change Disjoint (E_in C₁) (E_in C₂)
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        exact Finset.disjoint_left.mp (hC_disj h1 h2 hne)
          ((Finset.mem_filter.mp he1).2 u (Sym2.mem_mk_left u v))
          ((Finset.mem_filter.mp he2).2 u (Sym2.mem_mk_left u v))
    have hE_kept_card : E_kept.card = ndILPKeptEdges G P h x := by
      rw [Finset.card_biUnion hE_disj]
      have hcard_in : ∀ C ∈ Comps, (E_in C).card = ndTypeEdges G P (typeOf C) := fun C _ ↦
        card_edges_within_eq_ndTypeEdges hP C
      rw [Finset.sum_congr rfl hcard_in]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Comps) (t := ndTypeSet P h)
        (g := typeOf) (f := fun C ↦ ndTypeEdges G P (typeOf C)) htype_mem
      rw [← hfib]
      unfold ndILPKeptEdges
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      calc
        ∑ C ∈ Comps.filter (fun C ↦ typeOf C = a), ndTypeEdges G P (typeOf C)
          = ∑ _C ∈ Comps.filter (fun C ↦ typeOf C = a), ndTypeEdges G P a :=
            Finset.sum_congr rfl fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2]
        _ = x a * ndTypeEdges G P a := by rw [Finset.sum_const, smul_eq_mul]
    have hFsub : F ⊆ G.edgeFinset := fun e he ↦
      mem_edgeFinset.mpr (hFopt.1.1 (Finset.mem_coe.mpr he))
    have hF_le : F.card ≤ G.edgeFinset.card := Finset.card_le_card hFsub
    unfold ndILPObjective
    dsimp only
    rw [← hE_kept_card, hE_kept_eq, Finset.card_sdiff_of_subset hFsub]
    omega
  exact ⟨x, hfeas, hobj⟩

/-- **Theorem 9 (exact ILP characterization)**: For any twin partition `P : Fin t → Set V` of `G`
and `1 ≤ h`, `HasTFreeEdgeDeletion G k h` holds if and only if there exists a feasible ILP
assignment `x` with `ndILPObjective G P h x ≤ k`. -/
theorem theorem9_ilp_characterization [Fintype V] {t k h : ℕ} {G : SimpleGraph V}
    {P : Fin t → Set V} (hP : G.IsTwinPartition P) (hh : 1 ≤ h) :
    HasTFreeEdgeDeletion G k h ↔
      ∃ x : (Fin t → ℕ) → ℕ, NDILPFeasible P h x ∧ ndILPObjective G P h x ≤ k := by
  constructor
  · intro hYes
    obtain ⟨F, hFopt⟩ := exists_isOptimalTFreeEdgeDeletionSet G hh
    have hFcard : F.card ≤ k := by rw [hFopt.card_eq]; exact Nat.sInf_le hYes
    obtain ⟨x, hfeas, hobj⟩ := theorem9_solution_to_ilp hP hFopt
    exact ⟨x, hfeas, hobj.trans_le hFcard⟩
  · rintro ⟨x, hfeas, hobj_le⟩
    obtain ⟨F, hFfeas, hFcard⟩ := theorem9_ilp_to_solution hP hfeas
    exact ⟨F, hFfeas, hFcard ▸ hobj_le⟩

/-- **Theorem 9, variable-count bound**: The number of ILP variables `|𝒜|` is at most
`Nat.choose (h + t) t`. -/
theorem theorem9_type_count_le [Fintype V] {t : ℕ} (P : Fin t → Set V) (h : ℕ) :
    (ndTypeSet P h).card ≤ Nat.choose (h + t) t := by
  classical
  rw [← card_tuples_sum_le t h]
  refine Finset.card_le_card fun a ha ↦ ?_
  obtain ⟨hmem, _, _, hsum⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hmem, hsum⟩

/-- **Theorem 9, variable-value bound**: Every variable `x a` (`a ∈ 𝒜`) of any feasible ILP
assignment is bounded by `n = Fintype.card V`. -/
theorem theorem9_var_bound [Fintype V] {t h : ℕ} {P : Fin t → Set V} {x : (Fin t → ℕ) → ℕ}
    (hfeas : NDILPFeasible P h x) {a : Fin t → ℕ} (ha : a ∈ ndTypeSet P h) :
    x a ≤ Fintype.card V := by
  classical
  have hsum_pos : 1 ≤ ∑ i : Fin t, a i := (Finset.mem_filter.mp ha).2.2.1
  have hex : ∃ i : Fin t, 1 ≤ a i := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin t, a i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hall i)
    omega
  obtain ⟨i, hi⟩ := hex
  calc
    x a = 1 * x a := (Nat.one_mul _).symm
    _ ≤ a i * x a := Nat.mul_le_mul_right _ hi
    _ ≤ ∑ b ∈ ndTypeSet P h, b i * x b :=
        Finset.single_le_sum (f := fun b ↦ b i * x b) (fun _ _ ↦ Nat.zero_le _) ha
    _ = (ndClassFinset P i).card := hfeas i
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- **Theorem 9, objective-value bound**: The ILP objective is bounded by `|E(G)| ≤ n^2`. -/
theorem theorem9_objective_bound [Fintype V] {t h : ℕ} (G : SimpleGraph V) (P : Fin t → Set V)
    (x : (Fin t → ℕ) → ℕ) :
    ndILPObjective G P h x ≤ (Fintype.card V) ^ 2 := by
  classical
  have h1 : ndILPObjective G P h x ≤ G.edgeFinset.card := Nat.sub_le _ _
  -- Every edge `e = s(u, v)` is the image of `(u, v) ∈ univ ×ˢ univ`
  have h2 : G.edgeFinset.card ≤ (Fintype.card V) ^ 2 := by
    let toSym (p : V × V) : Sym2 V := s(p.1, p.2)
    have hsub : G.edgeFinset ⊆ (Finset.univ ×ˢ Finset.univ).image toSym := by
      intro e _
      induction e using Sym2.ind with
      | _ u v => exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
          ⟨Finset.mem_univ u, Finset.mem_univ v⟩, rfl⟩
    calc
      G.edgeFinset.card ≤ ((Finset.univ ×ˢ Finset.univ).image toSym).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ ×ˢ Finset.univ : Finset (V × V)).card := Finset.card_image_le
      _ = (Fintype.card V) ^ 2 := by
          rw [Finset.card_product, Finset.card_univ, sq]
  exact h1.trans h2

/-- **Theorem 9 (combined with `G.neighborhoodDiversity`)**: Every finite graph `G` admits an
optimal twin partition `P : Fin G.neighborhoodDiversity → Set V` such that
`HasTFreeEdgeDeletion G k h` is equivalent to the exact ILP with at most
`Nat.choose (h + G.neighborhoodDiversity) G.neighborhoodDiversity` variables,
`G.neighborhoodDiversity` constraints, variable upper bound `Fintype.card V`, and objective upper
bound `(Fintype.card V)^2`. -/
theorem theorem9_neighborhoodDiversity_ilp [Fintype V] (G : SimpleGraph V) {k h : ℕ}
    (hh : 1 ≤ h) :
    ∃ P : Fin G.neighborhoodDiversity → Set V,
      G.IsTwinPartition P ∧
      (ndTypeSet P h).card ≤ Nat.choose (h + G.neighborhoodDiversity) G.neighborhoodDiversity ∧
      (HasTFreeEdgeDeletion G k h ↔
        ∃ x : (Fin G.neighborhoodDiversity → ℕ) → ℕ,
          NDILPFeasible P h x ∧ ndILPObjective G P h x ≤ k) := by
  obtain ⟨P, hP, _⟩ := G.exists_isTwinPartition_neighborhoodDiversity
  exact ⟨P, hP, theorem9_type_count_le P h, theorem9_ilp_characterization hP hh⟩

end NDILP

end Papers.arxiv_2602_00644
