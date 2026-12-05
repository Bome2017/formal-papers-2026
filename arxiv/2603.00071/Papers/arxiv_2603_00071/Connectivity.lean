module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manohar Choudhary, Triloki Nath, Ram K.
   Pandey, "A Generalized Heron-Waist Problem: Optimality Conditions and Convergence Analysis",
   arXiv:2603.00071, https://arxiv.org/abs/2603.00071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2603_00071.Defs

/-!
# Generalized Heron–Waist Problem: Connectivity Structure and General Position

Formalization of the Section 3 graph connectivity bridge theorems (Terminology (I)–(IV)) and
general position geometry (`Definition 3.1`) for the Generalized Heron–Waist Problem (GHWP) from
`Heron_Waist_Final.tex` (`arXiv:2603.00071`).

## Main declarations

- **Connectivity bridge theorems**:
  `Papers.arxiv_2603_00071.isHubConnectedComponent_iff_reachable`,
  `Papers.arxiv_2603_00071.IsPolygonalChainWithHub.connected`,
  `Papers.arxiv_2603_00071.IsPolygonalChainWithHub.isHubConnectedComponent_univ`,
  `Papers.arxiv_2603_00071.IsChainConnectedComponent.not_reachable_hub`,
  `Papers.arxiv_2603_00071.isChainConnectedComponent_iff_reachable`,
  `Papers.arxiv_2603_00071.IsPolygonalChainWithoutHub.reachable_inl_inl`,
  `Papers.arxiv_2603_00071.IsPolygonalChainWithoutHub.isChainConnectedComponent_univ`,
  `Papers.arxiv_2603_00071.mem_hubOrChainComponent_of_nondegenerate`.
- **General position geometry**:
  `Papers.arxiv_2603_00071.IsGeneralPosition.disjoint_chain`,
  `Papers.arxiv_2603_00071.IsGeneralPosition.disjoint_hub`,
  `Papers.arxiv_2603_00071.IsGeneralPosition.not_collinear_three`,
  `Papers.arxiv_2603_00071.IsGeneralPosition.not_collinear`,
  `Papers.arxiv_2603_00071.IsSymmetricGeneralPosition.notMem_segment`.
-/

public section

namespace Papers.arxiv_2603_00071

/-! ### Connectivity bridge theorems (Terminology (I)–(IV)) -/

section Connectivity

private def chainAdjOn {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) (K : Set (Fin m))
    (u v : Fin m) : Prop :=
  u ∈ K ∧ v ∈ K ∧ ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v))

private lemma reachable_inl_of_chainAdjOn {m : ℕ} [NeZero m] {ρ ω : Fin m → ℝ} {K : Set (Fin m)}
    {u v : Fin m} (h : Relation.ReflTransGen (chainAdjOn ρ K) u v) :
    (ghwpGraph ρ ω).Reachable (Sum.inl u) (Sum.inl v) := by
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail b c _ hbc ih =>
    refine ih.trans ?_
    by_cases hEq : b = c
    · subst hEq; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by simp [hEq, hbc.2.2])

private lemma walk_inl_to_inr_has_chain_step {m : ℕ} [NeZero m] {ρ ω : Fin m → ℝ}
    {i : Fin m} (w : (ghwpGraph ρ ω).Walk (Sum.inl i) (Sum.inr ())) :
    ∃ j : Fin m, 0 < ω j ∧
      Relation.ReflTransGen (chainAdjOn ρ Set.univ) i j := by
  suffices h : ∀ (u v : Fin m ⊕ Unit) (p : (ghwpGraph ρ ω).Walk u v),
      ∀ i : Fin m, u = Sum.inl i → v = Sum.inr () →
      ∃ j : Fin m, 0 < ω j ∧ Relation.ReflTransGen (chainAdjOn ρ Set.univ) i j from
    h (Sum.inl i) (Sum.inr ()) w i rfl rfl
  intro u v p
  induction p with
  | nil => intro i hu hv; rw [hu] at hv; cases hv
  | @cons u z v hadj p ih =>
    intro i hu hv
    subst hu hv
    rcases z with j | ⟨⟨⟩⟩
    · obtain ⟨k, hωk, hstep⟩ := ih j rfl rfl
      refine ⟨k, hωk, Relation.ReflTransGen.head ?_ hstep⟩
      simp only [ghwpGraph_adj_inl_inl] at hadj
      exact ⟨trivial, trivial, hadj.2⟩
    · simp only [ghwpGraph_adj_inl_inr] at hadj
      exact ⟨i, hadj, Relation.ReflTransGen.refl⟩

private lemma chainAdjOn_mono_of_closed {m : ℕ} [NeZero m] {ρ : Fin m → ℝ} {K : Set (Fin m)}
    (hclosed : ∀ u ∈ K, ∀ v : Fin m,
      ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v)) → v ∈ K)
    {u v : Fin m} (hu : u ∈ K) (h : Relation.ReflTransGen (chainAdjOn ρ Set.univ) u v) :
    Relation.ReflTransGen (chainAdjOn ρ K) u v ∧ v ∈ K := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hu⟩
  | @tail b c _ hbc ih =>
    have hc : c ∈ K := hclosed b ih.2 c hbc.2.2
    exact ⟨ih.1.tail ⟨ih.2, hc, hbc.2.2⟩, hc⟩

private lemma chainAdjOn_symm {m : ℕ} [NeZero m] {ρ : Fin m → ℝ} {K : Set (Fin m)} :
    ∀ {u v}, chainAdjOn ρ K u v → chainAdjOn ρ K v u := by
  intro u v ⟨hu, hv, huv⟩
  exact ⟨hv, hu, huv.symm⟩

private lemma chainAdjOn_reachable_rev {m : ℕ} [NeZero m] {ρ : Fin m → ℝ} {K : Set (Fin m)}
    {u v : Fin m} (h : Relation.ReflTransGen (chainAdjOn ρ K) u v) :
    Relation.ReflTransGen (chainAdjOn ρ K) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (chainAdjOn_symm hbc)) ih

/-- Bridge theorem characterizing `IsHubConnectedComponent` via `(ghwpGraph ρ ω).Reachable` to the
hub `Sum.inr ()`. -/
theorem isHubConnectedComponent_iff_reachable {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ)
    (K : Set (Fin m)) :
    IsHubConnectedComponent ρ ω K ↔
      (∃ k ∈ K, 0 < ω k) ∧
      (∀ k : Fin m, k ∈ K ↔ (ghwpGraph ρ ω).Reachable (Sum.inl k) (Sum.inr ())) := by
  constructor
  · rintro ⟨hkω, hconn, hclosed, hhub⟩
    refine ⟨hkω, fun k ↦ ⟨fun hk ↦ ?_, fun hreach ↦ ?_⟩⟩
    · obtain ⟨j, _, hωj, hkj⟩ := hconn k hk
      refine (reachable_inl_of_chainAdjOn hkj).trans ?_
      exact SimpleGraph.Adj.reachable (by simp only [ghwpGraph_adj_inl_inr]; exact hωj)
    · obtain ⟨w⟩ := hreach
      obtain ⟨j, hωj, hij⟩ := walk_inl_to_inr_has_chain_step w
      have hjK : j ∈ K := hhub j hωj
      exact (chainAdjOn_mono_of_closed hclosed hjK (chainAdjOn_reachable_rev hij)).2
  · rintro ⟨hkω, hiff⟩
    refine ⟨hkω, fun k hk ↦ ?_, fun u hu v huv ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨w⟩ := (hiff k).mp hk
      obtain ⟨j, hωj, hkj⟩ := walk_inl_to_inr_has_chain_step w
      have hjK : j ∈ K := (hiff j).mpr (SimpleGraph.Adj.reachable
        (by simp only [ghwpGraph_adj_inl_inr]; exact hωj))
      have hrev := chainAdjOn_reachable_rev hkj
      have hclosed : ∀ u ∈ K, ∀ v : Fin m,
          ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v)) → v ∈ K := fun u hu v huv ↦ by
        rw [hiff]
        by_cases heq : u = v
        · subst heq; exact (hiff u).mp hu
        · exact ((SimpleGraph.Adj.reachable (by simp [heq, huv])).symm).trans ((hiff u).mp hu)
      exact ⟨j, hjK, hωj, chainAdjOn_reachable_rev (chainAdjOn_mono_of_closed hclosed hjK hrev).1⟩
    · rw [hiff]
      by_cases heq : u = v
      · subst heq; exact (hiff u).mp hu
      · exact ((SimpleGraph.Adj.reachable (by simp [heq, huv])).symm).trans ((hiff u).mp hu)
    · exact (hiff v).mpr (SimpleGraph.Adj.reachable (by simp [hv]))

/-- In a polygonal chain of sets with hub, every vertex is reachable from the hub and the
interaction graph `ghwpGraph ρ ω` is connected. -/
theorem IsPolygonalChainWithHub.connected {m : ℕ} [NeZero m] {ρ ω : Fin m → ℝ}
    (h : IsPolygonalChainWithHub ρ ω) : (ghwpGraph ρ ω).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hhub : ∀ x : Fin m ⊕ Unit, (ghwpGraph ρ ω).Reachable x (Sum.inr ()) := by
    rintro (i | ⟨⟨⟩⟩)
    · exact SimpleGraph.Adj.reachable (by simp [(h i).2])
    · exact SimpleGraph.Reachable.rfl
  exact (hhub u).trans (hhub v).symm

/-- In a polygonal chain of sets with hub, `Set.univ` is a hub-connected component. -/
theorem IsPolygonalChainWithHub.isHubConnectedComponent_univ {m : ℕ} [NeZero m]
    {ρ ω : Fin m → ℝ} (h : IsPolygonalChainWithHub ρ ω) :
    IsHubConnectedComponent ρ ω Set.univ := by
  rw [isHubConnectedComponent_iff_reachable]
  refine ⟨⟨0, Set.mem_univ _, (h 0).2⟩, fun k ↦ ⟨fun _ ↦ h.connected.preconnected _ _,
    fun _ ↦ Set.mem_univ _⟩⟩

private lemma walk_in_chain_of_not_hub {m : ℕ} [NeZero m] {ρ ω : Fin m → ℝ} {K : Set (Fin m)}
    (hω : ∀ k ∈ K, ω k = 0)
    (hclosed : ∀ u ∈ K, ∀ v : Fin m,
      ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v)) → v ∈ K)
    {u : Fin m} {v : Fin m ⊕ Unit} (hu : u ∈ K)
    (p : (ghwpGraph ρ ω).Walk (Sum.inl u) v) :
    ∃ w : Fin m, v = Sum.inl w ∧ w ∈ K ∧ Relation.ReflTransGen (chainAdjOn ρ K) u w := by
  suffices h : ∀ (x y : Fin m ⊕ Unit) (p : (ghwpGraph ρ ω).Walk x y),
      ∀ u ∈ K, x = Sum.inl u →
      ∃ w : Fin m, y = Sum.inl w ∧ w ∈ K ∧ Relation.ReflTransGen (chainAdjOn ρ K) u w from
    h (Sum.inl u) v p u hu rfl
  intro x y p
  induction p with
  | nil =>
    intro u hu hx
    exact ⟨u, hx, hu, Relation.ReflTransGen.refl⟩
  | @cons x z _ hadj p ih =>
    intro u hu hx
    subst hx
    rcases z with z | ⟨⟨⟩⟩
    · simp only [ghwpGraph_adj_inl_inl] at hadj
      have hzK : z ∈ K := hclosed u hu z hadj.2
      obtain ⟨w, hy, hwK, hzw⟩ := ih z hzK rfl
      exact ⟨w, hy, hwK, Relation.ReflTransGen.head ⟨hu, hzK, hadj.2⟩ hzw⟩
    · simp only [ghwpGraph_adj_inl_inr] at hadj
      linarith [hω u hu]

/-- Every member of a chain connected component is disconnected from the hub in `ghwpGraph ρ ω`. -/
theorem IsChainConnectedComponent.not_reachable_hub {m : ℕ} [NeZero m] {ρ ω : Fin m → ℝ}
    {K : Set (Fin m)} (hK : IsChainConnectedComponent ρ ω K) {k : Fin m} (hk : k ∈ K) :
    ¬ (ghwpGraph ρ ω).Reachable (Sum.inl k) (Sum.inr ()) := by
  rintro ⟨p⟩
  obtain ⟨w, hw, _⟩ := walk_in_chain_of_not_hub hK.2.1 hK.2.2.2 hk p
  cases hw

/-- Bridge theorem characterizing `IsChainConnectedComponent` via `(ghwpGraph ρ ω).Reachable`. -/
theorem isChainConnectedComponent_iff_reachable {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ)
    (K : Set (Fin m)) :
    IsChainConnectedComponent ρ ω K ↔
      (∃ k₁ ∈ K, ∃ k₂ ∈ K, k₁ ≠ k₂) ∧
      (∀ k ∈ K, ω k = 0) ∧
      (∀ u ∈ K, ∀ v : Fin m, (ghwpGraph ρ ω).Reachable (Sum.inl u) (Sum.inl v) ↔ v ∈ K) := by
  constructor
  · intro hK
    refine ⟨hK.1, hK.2.1, fun u hu v ↦ ⟨fun ⟨p⟩ ↦ ?_, fun hv ↦ ?_⟩⟩
    · obtain ⟨w, hw, hwK, _⟩ := walk_in_chain_of_not_hub hK.2.1 hK.2.2.2 hu p
      cases hw
      exact hwK
    · exact reachable_inl_of_chainAdjOn (hK.2.2.1 u hu v hv)
  · rintro ⟨hcard, hω, hreach⟩
    have hclosed : ∀ u ∈ K, ∀ v : Fin m,
        ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v)) → v ∈ K := fun u hu v huv ↦ by
      by_cases heq : u = v
      · subst heq; exact hu
      · exact (hreach u hu v).mp (SimpleGraph.Adj.reachable (by simp [heq, huv]))
    refine ⟨hcard, hω, fun u hu v hv ↦ ?_, hclosed⟩
    obtain ⟨p⟩ := (hreach u hu v).mpr hv
    obtain ⟨w, hw, _, hstep⟩ := walk_in_chain_of_not_hub hω hclosed hu p
    cases hw
    exact hstep

/-- In a polygonal chain without hub, every chain vertex is disconnected from the hub and all
chain vertices are mutually reachable in `ghwpGraph ρ ω`. -/
theorem IsPolygonalChainWithoutHub.reachable_inl_inl {m : ℕ} [NeZero m] {ρ ω : Fin m → ℝ}
    (h : IsPolygonalChainWithoutHub ρ ω) (i j : Fin m) :
    (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl j) := by
  have hstep : ∀ k : Fin m, (ghwpGraph ρ ω).Reachable (Sum.inl k) (Sum.inl (k + 1)) := by
    intro k
    by_cases heq : k = k + 1
    · rw [← heq]
    · exact SimpleGraph.Adj.reachable (by simp [heq, (h k).2])
  have hwalk : ∀ n : ℕ, ∀ k : Fin m,
      (ghwpGraph ρ ω).Reachable (Sum.inl k) (Sum.inl (k + (Fin.ofNat m n))) := by
    intro n
    induction n with
    | zero => intro k; change (ghwpGraph ρ ω).Reachable (Sum.inl k) (Sum.inl (k + 0)); simp
    | succ n ih =>
      intro k
      have hnext := (ih k).trans (hstep (k + Fin.ofNat m n))
      have hcast : k + Fin.ofNat m (n + 1) = k + Fin.ofNat m n + 1 := by
        ext
        simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod,
          Nat.add_assoc]
      rwa [hcast]
  have hrep : j = i + Fin.ofNat m (j - i).val := by
    rw [Fin.ofNat_eq_cast, Fin.cast_val_eq_self, add_sub_cancel]
  rw [hrep]
  exact hwalk (j - i).val i

/-- In a polygonal chain without hub with `2 ≤ m`, `Set.univ` is a chain connected component. -/
theorem IsPolygonalChainWithoutHub.isChainConnectedComponent_univ {m : ℕ} [NeZero m]
    (hm : 2 ≤ m) {ρ ω : Fin m → ℝ} (h : IsPolygonalChainWithoutHub ρ ω) :
    IsChainConnectedComponent ρ ω Set.univ := by
  rw [isChainConnectedComponent_iff_reachable]
  have h01 : (0 : Fin m) ≠ 1 := by
    intro h01
    have hval := congrArg Fin.val h01
    rw [Fin.val_zero, Fin.val_one' m, Nat.mod_eq_of_lt (by omega)] at hval
    exact absurd hval (by decide)
  exact ⟨⟨0, Set.mem_univ _, 1, Set.mem_univ _, h01⟩, fun k _ ↦ (h k).1,
    fun u _ v ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ h.reachable_inl_inl u v⟩⟩

/-- Every chain vertex `i` under nondegenerate nonnegative weights lies either in the hub
connected component or in a chain connected component (when `2 ≤ m`). -/
theorem mem_hubOrChainComponent_of_nondegenerate {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {ρ ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i) (hnd : IsNondegenerateWeights ρ ω) (i : Fin m) :
    (∃ K : Set (Fin m), i ∈ K ∧ IsHubConnectedComponent ρ ω K) ∨
      (∃ K : Set (Fin m), i ∈ K ∧ IsChainConnectedComponent ρ ω K) := by
  by_cases hhub : (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inr ())
  · refine Or.inl ⟨{k : Fin m | (ghwpGraph ρ ω).Reachable (Sum.inl k) (Sum.inr ())}, hhub, ?_⟩
    rw [isHubConnectedComponent_iff_reachable]
    obtain ⟨w⟩ := hhub
    obtain ⟨j, hωj, _⟩ := walk_inl_to_inr_has_chain_step w
    exact ⟨⟨j, SimpleGraph.Adj.reachable (by simp [hωj]), hωj⟩, fun _ ↦ Iff.rfl⟩
  · refine Or.inr ⟨{k : Fin m | (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl k)},
      SimpleGraph.Reachable.rfl, ?_⟩
    rw [isChainConnectedComponent_iff_reachable]
    have hno : ∀ k, (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl k) →
        ¬ (ghwpGraph ρ ω).Reachable (Sum.inl k) (Sum.inr ()) :=
      fun k hik hkh ↦ hhub (hik.trans hkh)
    have hω0 : ∀ k, (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl k) → ω k = 0 := by
      intro k hik
      have hnadj : ¬ (ghwpGraph ρ ω).Adj (Sum.inl k) (Sum.inr ()) :=
        fun hadj ↦ hno k hik hadj.reachable
      simp only [ghwpGraph_adj_inl_inr, not_lt] at hnadj
      exact le_antisymm hnadj (hω k)
    have h01 : (1 : Fin m) ≠ 0 := by
      intro h10
      have hval := congrArg Fin.val h10
      rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
      exact absurd hval (by decide)
    have hstep : ∃ j : Fin m, j ≠ i ∧ (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl j) := by
      have hωi : ω i = 0 := hω0 i SimpleGraph.Reachable.rfl
      have hpos : 0 < ρ (i - 1) + ρ i := by linarith [hnd i]
      rcases lt_or_ge 0 (ρ i) with hρi | hρi
      · have hne : i ≠ i + 1 := fun heq ↦
          h01 (add_left_cancel (a := i) (heq.symm.trans (add_zero i).symm))
        exact ⟨i + 1, hne.symm, SimpleGraph.Adj.reachable (by
          rw [ghwpGraph_adj_inl_inl]
          exact ⟨hne, Or.inl ⟨rfl, hρi⟩⟩)⟩
      · have hρprev : 0 < ρ (i - 1) := by linarith
        have hne : i ≠ i - 1 := fun heq ↦ by
          apply h01
          have := congrArg (· + (1 : Fin m)) heq
          simpa using this.symm
        exact ⟨i - 1, hne.symm, SimpleGraph.Adj.reachable (by
          simp only [ghwpGraph_adj_inl_inl]
          exact ⟨hne, Or.inr ⟨(sub_add_cancel i 1).symm, hρprev⟩⟩)⟩
    obtain ⟨j, hjne, hij⟩ := hstep
    refine ⟨⟨i, SimpleGraph.Reachable.rfl, j, hij, hjne.symm⟩, hω0, fun u hu v ↦ ?_⟩
    exact ⟨fun huv ↦ hu.trans huv, fun hiv ↦ hu.symm.trans hiv⟩

end Connectivity

/-! ### General position geometry (Definition 3.1) -/

section GeneralPosition

/-- Under general position, distinct chain constraint sets `C i` and `C j` are disjoint. -/
theorem IsGeneralPosition.disjoint_chain {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Fin m → Set E} {S : Set E} (hgp : IsGeneralPosition C S) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (C i) (C j) := by
  have hsub : C j ⊆ exclConvexHull C S i := by
    refine Set.Subset.trans ?_ (subset_convexHull ℝ _)
    exact Set.subset_union_of_subset_left (Set.subset_biUnion_of_mem hij.symm) S
  exact (hgp i).mono_right hsub

/-- Under general position, each chain constraint set `C i` is disjoint from the hub set `S`. -/
theorem IsGeneralPosition.disjoint_hub {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Fin m → Set E} {S : Set E} (hgp : IsGeneralPosition C S) (i : Fin m) :
    Disjoint (C i) S := by
  have hsub : S ⊆ exclConvexHull C S i :=
    Set.Subset.trans Set.subset_union_right (subset_convexHull ℝ _)
  exact (hgp i).mono_right hsub

/-- Under general position, for any choice `a i ∈ C i` and indices `i ≠ k`, `j ≠ k`, `a k`
cannot lie on the closed segment between `a i` and `a j`. -/
theorem IsGeneralPosition.not_collinear_three {m : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {C : Fin m → Set E} {S : Set E} (hgp : IsGeneralPosition C S)
    {a : Fin m → E} (ha : ∀ i, a i ∈ C i) {i j k : Fin m} (hik : i ≠ k) (hjk : j ≠ k) :
    a k ∉ segment ℝ (a i) (a j) := by
  intro hmem
  have hai : a i ∈ exclConvexHull C S k :=
    subset_convexHull ℝ _ (Or.inl (Set.mem_biUnion hik (ha i)))
  have haj : a j ∈ exclConvexHull C S k :=
    subset_convexHull ℝ _ (Or.inl (Set.mem_biUnion hjk (ha j)))
  have hseg : segment ℝ (a i) (a j) ⊆ exclConvexHull C S k :=
    (convex_convexHull ℝ _).segment_subset hai haj
  exact (hgp k).notMem_of_mem_left (ha k) (hseg hmem)

/-- Under general position, any three points chosen from distinct chain constraint sets are not
collinear. -/
theorem IsGeneralPosition.not_collinear {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Fin m → Set E} {S : Set E} (hgp : IsGeneralPosition C S)
    {a : Fin m → E} (ha : ∀ i, a i ∈ C i) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({a i, a j, a k} : Set E) := by
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert (a i) _)).mp hcol
  obtain ⟨r, hr⟩ := hv (a j) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨s, hs⟩ := hv (a k) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hr0 : r ≠ 0 := by
    intro h0
    subst h0
    rw [zero_smul, zero_vadd] at hr
    exact (hgp.disjoint_chain hij).notMem_of_mem_left (ha i) (hr ▸ ha j)
  have ht : a k = (1 - s / r) • a i + (s / r) • a j := by
    have hsub : a k - a i = (s / r) • (a j - a i) := by
      have hrv : r • v = a j - a i := by simpa [vadd_eq_add] using eq_sub_of_add_eq hr.symm
      have hsv : s • v = a k - a i := by simpa [vadd_eq_add] using eq_sub_of_add_eq hs.symm
      calc
        a k - a i = s • v := hsv.symm
        _ = (s / r) • (r • v) := by rw [smul_smul, div_mul_cancel₀ _ hr0]
        _ = (s / r) • (a j - a i) := by rw [hrv]
    calc
      a k = a i + (a k - a i) := (add_sub_cancel _ _).symm
      _ = a i + (s / r) • (a j - a i) := by rw [hsub]
      _ = (1 - s / r) • a i + (s / r) • a j := by rw [sub_smul, one_smul, smul_sub]; abel
  set t := s / r
  rcases le_or_gt t 0 with ht0 | ht0
  · refine hgp.not_collinear_three ha hik.symm hij.symm ?_
    refine ⟨1 / (1 - t), (-t) / (1 - t), div_nonneg zero_le_one (by linarith),
      div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · field_simp [show (1 : ℝ) - t ≠ 0 by linarith]
      ring
    have ht1 : (1 : ℝ) - t ≠ 0 := by linarith
    have hsmul : (1 - t) • a i = a k - t • a j := by
      have := congrArg (· - t • a j) ht
      simpa using this.symm
    calc
      (1 / (1 - t)) • a k + ((-t) / (1 - t)) • a j
          = (1 - t)⁻¹ • a k + (-((1 - t)⁻¹ * t)) • a j := by
        congr 2
        · exact one_div _
        · ring
      _ = (1 - t)⁻¹ • (a k - t • a j) := by
        rw [smul_sub, neg_smul, mul_smul]
        abel
      _ = (1 - t)⁻¹ • ((1 - t) • a i) := by rw [hsmul]
      _ = a i := by rw [smul_smul, inv_mul_cancel₀ ht1, one_smul]
  · rcases le_or_gt t 1 with ht1 | ht1
    · exact hgp.not_collinear_three ha hik hjk ⟨1 - t, t, sub_nonneg.mpr ht1, ht0.le,
        sub_add_cancel _ _, ht.symm⟩
    · refine hgp.not_collinear_three ha hij hjk.symm ?_
      refine ⟨(t - 1) / t, 1 / t, div_nonneg (by linarith) ht0.le,
        div_nonneg zero_le_one ht0.le, by field_simp [ht0.ne']; ring, ?_⟩
      have hsmul : t • a j = a k - (1 - t) • a i := by
        have := congrArg (· - (1 - t) • a i) ht
        simpa using this.symm
      calc
        ((t - 1) / t) • a i + (1 / t) • a k = t⁻¹ • (a k - (1 - t) • a i) := by
          rw [smul_sub, one_div, div_eq_inv_mul, mul_smul, sub_smul, one_smul, sub_smul, one_smul,
            smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
          abel
        _ = t⁻¹ • (t • a j) := by rw [hsmul]
        _ = a j := by rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]

/-- Under symmetric general position, no hub point lies on the closed segment between two chain
points. -/
theorem IsSymmetricGeneralPosition.notMem_segment {m : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {C : Fin m → Set E} {S : Set E} (hgp : IsSymmetricGeneralPosition C S)
    {a : Fin m → E} (ha : ∀ k, a k ∈ C k) {i j : Fin m} {x : E} (hx : x ∈ S) :
    x ∉ segment ℝ (a i) (a j) := by
  intro hmem
  have hai : a i ∈ convexHull ℝ (⋃ k : Fin m, C k) :=
    subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨i, ha i⟩)
  have haj : a j ∈ convexHull ℝ (⋃ k : Fin m, C k) :=
    subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨j, ha j⟩)
  have hseg : segment ℝ (a i) (a j) ⊆ convexHull ℝ (⋃ k : Fin m, C k) :=
    (convex_convexHull ℝ _).segment_subset hai haj
  exact hgp.2.notMem_of_mem_left hx (hseg hmem)

end GeneralPosition

end Papers.arxiv_2603_00071
