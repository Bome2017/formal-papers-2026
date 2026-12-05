module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yılmaz Arslanoğlu, "A Structural Equivalence of Symmetric TSP to a Constrained Group Steiner Tree
Problem", arXiv:2602.05773 (v1), https://arxiv.org/abs/2602.05773v1. Original paper copyright (c)
2026 Yılmaz Arslanoğlu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2602_05773.Defs

/-!
# Cycle Subdivision Lemmas for Ear-Peeling Induction

This module proves the combinatorial cycle-subdivision lemmas used in the ear-peeling proof of
Lemma 2 (Soundness) of `arXiv:2602.05773v1`: a single triangle bounds a 3-cycle, and subdividing a
boundary edge $e_0 \in C$ of a simple cycle $C$ on $A$ by attaching an ear triangle $t_0 = e_0 \cup
\{w\}$ with a fresh vertex $w \notin A$ yields a simple cycle on $A \cup \{w\}$.

## Main declarations

- `Papers.arxiv_2602_05773.isCycleOn_incidentEdges`: the 3 edges of a single triangle $t_0$ form
  a simple cycle on $t_0$.
- `Papers.arxiv_2602_05773.IsCycleOn.subdivide_of_triangle`: subdividing an edge $e_0 \in C$ of a
  simple cycle $C$ on $A$ by a triangle $t_0 = \mathrm{insert}\ w\ e_0$ with $w \notin A$ yields a
  simple cycle on $\mathrm{insert}\ w\ A$.
-/

public section

namespace Papers.arxiv_2602_05773

section CycleSubdivision

private def cycleRot {m : ℕ} (hm : 3 ≤ m) (k i : Fin m) : Fin m :=
  ⟨(k.1 + 1 + i.1) % m, Nat.mod_lt _ (by omega)⟩

private lemma cycleRot_injective {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    Function.Injective (cycleRot hm k) := by
  intro i j h
  have hval : (k.1 + 1 + i.1) % m = (k.1 + 1 + j.1) % m := congrArg Fin.val h
  ext
  have hk := k.2
  have hi := i.2
  have hj := j.2
  by_cases hi' : k.1 + 1 + i.1 < m <;> by_cases hj' : k.1 + 1 + j.1 < m
  · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hval
    omega
  · have hj'' : k.1 + 1 + j.1 - m < m := by omega
    rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hj''] at hval
    omega
  · have hi'' : k.1 + 1 + i.1 - m < m := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hi'', Nat.mod_eq_of_lt hj'] at hval
    omega
  · have hi'' : k.1 + 1 + i.1 - m < m := by omega
    have hj'' : k.1 + 1 + j.1 - m < m := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hi'',
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hj''] at hval
    omega

private lemma cycleRot_surjective {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    Function.Surjective (cycleRot hm k) :=
  Finite.surjective_of_injective (cycleRot_injective hm k)

private lemma cycleRot_cycleStep {m : ℕ} (hm : 3 ≤ m) (k i : Fin m) :
    cycleRot hm k (cycleStep hm i) = cycleStep hm (cycleRot hm k i) := by
  ext
  rw [cycleStep_val]
  dsimp only [cycleRot]
  rw [cycleStep_val, Nat.add_mod (k.1 + 1), Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc,
    Nat.mod_add_mod]

private lemma cycleRot_zero {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    cycleRot hm k ⟨0, by omega⟩ = cycleStep hm k := by
  ext
  rw [cycleStep_val]
  dsimp only [cycleRot]

private lemma cycleRot_last {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    cycleRot hm k ⟨m - 1, by omega⟩ = k := by
  ext
  dsimp only [cycleRot]
  have hk := k.2
  have heq : k.1 + 1 + (m - 1) = k.1 + m := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

private def extendCycle {V : Type*} {m : ℕ} (σ : Fin m → V) (w : V) (i : Fin (m + 1)) : V :=
  if h : i.1 < m then σ ⟨i.1, h⟩ else w

private lemma extendCycle_lt {V : Type*} {m : ℕ} (σ : Fin m → V) (w : V)
    (i : Fin (m + 1)) (h : i.1 < m) :
    extendCycle σ w i = σ ⟨i.1, h⟩ := by
  simp [extendCycle, h]

private lemma extendCycle_last {V : Type*} {m : ℕ} (σ : Fin m → V) (w : V) :
    extendCycle σ w ⟨m, Nat.lt_succ_self m⟩ = w := by
  simp [extendCycle]

variable {V : Type*} [DecidableEq V]

private lemma mem_cycleEdgesOfInj_iff {m : ℕ} (hm : 3 ≤ m) (σ : Fin m → V)
    (hσ : Function.Injective σ) {e : EdgeNode V} :
    e ∈ cycleEdgesOfInj hm σ hσ ↔
      ∃ i : Fin m,
        mkEdgeNode (σ i) (σ (cycleStep hm i)) (hσ.ne (cycleStep_ne_self hm i).symm) = e := by
  rw [cycleEdgesOfInj_def]
  simp

private lemma image_comp_cycleRot {m : ℕ} (hm : 3 ≤ m) (σ : Fin m → V) (k : Fin m) :
    Finset.univ.image (σ ∘ cycleRot hm k) = Finset.univ.image σ := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨cycleRot hm k i, rfl⟩
  · rintro ⟨j, rfl⟩
    rcases cycleRot_surjective hm k j with ⟨i, rfl⟩
    exact ⟨i, rfl⟩

private lemma cycleEdgesOfInj_comp_cycleRot {m : ℕ} (hm : 3 ≤ m) (σ : Fin m → V)
    (hσ : Function.Injective σ) (k : Fin m) :
    cycleEdgesOfInj hm (σ ∘ cycleRot hm k) (hσ.comp (cycleRot_injective hm k)) =
      cycleEdgesOfInj hm σ hσ := by
  ext e
  simp only [mem_cycleEdgesOfInj_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨cycleRot hm k i, ?_⟩
    ext x
    simp [cycleRot_cycleStep]
  · rintro ⟨j, rfl⟩
    rcases cycleRot_surjective hm k j with ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext x
    simp [cycleRot_cycleStep]

private lemma extendCycle_injective {m : ℕ} {σ : Fin m → V} (hσ : Function.Injective σ)
    {w : V} (hw : w ∉ Finset.univ.image σ) :
    Function.Injective (extendCycle σ w) := by
  intro i j hij
  dsimp only [extendCycle] at hij
  split_ifs at hij with hi hj hj
  · have h := hσ hij
    exact Fin.ext (congrArg (fun x : Fin m ↦ x.1) h)
  · exfalso
    exact hw (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hij⟩)
  · exfalso
    exact hw (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, hij.symm⟩)
  · have hi_lt := i.2
    have hj_lt := j.2
    ext
    omega

private lemma image_extendCycle {m : ℕ} (σ : Fin m → V) (w : V) :
    Finset.univ.image (extendCycle σ w) = insert w (Finset.univ.image σ) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 < m
    · exact Or.inr ⟨⟨i.1, hi⟩, (extendCycle_lt σ w i hi).symm⟩
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := by
        have := i.2
        ext
        dsimp only
        omega
      rw [him, extendCycle_last]
      exact Or.inl rfl
  · rintro (h | ⟨i, rfl⟩)
    · subst h
      exact ⟨⟨m, Nat.lt_succ_self m⟩, extendCycle_last σ x⟩
    · exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, extendCycle_lt σ w _ i.2⟩

private lemma cycleEdge_ne_last_of_lt {m : ℕ} (hm : 3 ≤ m) {σ : Fin m → V}
    (hσ : Function.Injective σ) {i : Fin m} (hi : i.1 < m - 1)
    (huv : σ ⟨m - 1, by omega⟩ ≠ σ ⟨0, by omega⟩) :
    mkEdgeNode (σ i) (σ (cycleStep hm i)) (hσ.ne (cycleStep_ne_self hm i).symm) ≠
      mkEdgeNode (σ ⟨m - 1, by omega⟩) (σ ⟨0, by omega⟩) huv := by
  intro h
  have hset : ({σ i, σ (cycleStep hm i)} : Finset V) = {σ ⟨m - 1, by omega⟩, σ ⟨0, by omega⟩} := by
    simpa using congrArg Subtype.val h
  have h1 : σ i ∈ ({σ ⟨m - 1, by omega⟩, σ ⟨0, by omega⟩} : Finset V) := by
    rw [← hset]
    simp
  have h2 : σ (cycleStep hm i) ∈ ({σ ⟨m - 1, by omega⟩, σ ⟨0, by omega⟩} : Finset V) := by
    rw [← hset]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have hstep : (cycleStep hm i).1 = i.1 + 1 := by
    rw [cycleStep_val, Nat.mod_eq_of_lt (by omega)]
  rcases h1 with h1 | h1
  · have := congrArg (fun x : Fin m ↦ x.1) (hσ h1)
    dsimp only at this
    omega
  · have hi0 : i.1 = 0 := congrArg (fun x : Fin m ↦ x.1) (hσ h1)
    rcases h2 with h2 | h2
    · have := congrArg (fun x : Fin m ↦ x.1) (hσ h2)
      dsimp only at this
      omega
    · have := congrArg (fun x : Fin m ↦ x.1) (hσ h2)
      dsimp only at this
      omega

private lemma cycleEdgesOfInj_extendCycle {m : ℕ} (hm : 3 ≤ m) (σ : Fin m → V)
    (hσ : Function.Injective σ) {w : V} (hw : w ∉ Finset.univ.image σ)
    (huv : σ ⟨m - 1, by omega⟩ ≠ σ ⟨0, by omega⟩)
    (huw : σ ⟨m - 1, by omega⟩ ≠ w) (hwv : w ≠ σ ⟨0, by omega⟩) :
    cycleEdgesOfInj (by omega : 3 ≤ m + 1) (extendCycle σ w) (extendCycle_injective hσ hw) =
      ((cycleEdgesOfInj hm σ hσ).erase
          (mkEdgeNode (σ ⟨m - 1, by omega⟩) (σ ⟨0, by omega⟩) huv)) ∪
        {mkEdgeNode (σ ⟨m - 1, by omega⟩) w huw, mkEdgeNode w (σ ⟨0, by omega⟩) hwv} := by
  have hm1 : 3 ≤ m + 1 := by omega
  ext e
  simp only [mem_cycleEdgesOfInj_iff, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j.1 < m - 1
    · left
      have hjm : j.1 < m := by omega
      have hstep_val : (cycleStep hm1 j).1 = j.1 + 1 := by
        rw [cycleStep_val, Nat.mod_eq_of_lt (by omega)]
      have hstep_lt : (cycleStep hm1 j).1 < m := by omega
      have hstep_eq : (⟨(cycleStep hm1 j).1, hstep_lt⟩ : Fin m) = cycleStep hm ⟨j.1, hjm⟩ := by
        ext
        dsimp only
        rw [hstep_val, cycleStep_val]
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]
      have hedge_eq :
          mkEdgeNode (extendCycle σ w j) (extendCycle σ w (cycleStep hm1 j))
            ((extendCycle_injective hσ hw).ne (cycleStep_ne_self hm1 j).symm) =
          mkEdgeNode (σ ⟨j.1, hjm⟩) (σ (cycleStep hm ⟨j.1, hjm⟩))
            (hσ.ne (cycleStep_ne_self hm ⟨j.1, hjm⟩).symm) := by
        ext x
        rw [mkEdgeNode_val, mkEdgeNode_val, extendCycle_lt σ w j hjm,
          extendCycle_lt σ w (cycleStep hm1 j) hstep_lt, hstep_eq]
      rw [hedge_eq]
      exact ⟨cycleEdge_ne_last_of_lt hm hσ hj huv, ⟨j.1, hjm⟩, rfl⟩
    · right
      by_cases hj' : j.1 = m - 1
      · left
        have hjm : j.1 < m := by omega
        have hj_eq : (⟨j.1, hjm⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
          ext
          exact hj'
        have hstep_eq : cycleStep hm1 j = ⟨m, Nat.lt_succ_self m⟩ := by
          ext
          rw [cycleStep_val]
          dsimp only
          have : j.1 + 1 = m := by omega
          rw [this, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
        ext x
        rw [mkEdgeNode_val, mkEdgeNode_val, extendCycle_lt σ w j hjm, hj_eq, hstep_eq,
          extendCycle_last]
      · right
        have hjm : j = ⟨m, Nat.lt_succ_self m⟩ := by
          have := j.2
          ext
          dsimp only
          omega
        have hstep_eq : cycleStep hm1 j = ⟨0, by omega⟩ := by
          ext
          rw [cycleStep_val, hjm]
          dsimp only
          exact Nat.mod_self (m + 1)
        have h0 : extendCycle σ w ⟨0, by omega⟩ = σ ⟨0, by omega⟩ :=
          extendCycle_lt σ w ⟨0, by omega⟩ (by dsimp only; omega)
        ext x
        rw [mkEdgeNode_val, mkEdgeNode_val, hstep_eq, hjm, extendCycle_last, h0]
  · rintro (⟨hne, i, rfl⟩ | rfl | rfl)
    · have hi : i.1 < m - 1 := by
        by_contra hge
        have him : i = ⟨m - 1, by omega⟩ := by
          have := i.2
          ext
          dsimp only
          omega
        have hstep_last : cycleStep hm ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := by
          ext
          rw [cycleStep_val]
          dsimp only
          have : m - 1 + 1 = m := by omega
          rw [this, Nat.mod_self]
        apply hne
        ext x
        simp [him, hstep_last]
      let j : Fin (m + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      have h1 : extendCycle σ w j = σ i := extendCycle_lt σ w j i.2
      have hstep_val : (cycleStep hm1 j).1 = i.1 + 1 := by
        rw [cycleStep_val]
        dsimp only [j]
        rw [Nat.mod_eq_of_lt (by omega)]
      have hstep_lt : (cycleStep hm1 j).1 < m := by omega
      have hstep_eq : (⟨(cycleStep hm1 j).1, hstep_lt⟩ : Fin m) = cycleStep hm i := by
        ext
        dsimp only
        rw [hstep_val, cycleStep_val, Nat.mod_eq_of_lt (by omega)]
      have h2 : extendCycle σ w (cycleStep hm1 j) = σ (cycleStep hm i) := by
        rw [extendCycle_lt σ w (cycleStep hm1 j) hstep_lt, hstep_eq]
      refine ⟨j, ?_⟩
      ext x
      rw [mkEdgeNode_val, mkEdgeNode_val, h1, h2]
    · let j : Fin (m + 1) := ⟨m - 1, by omega⟩
      have h1 : extendCycle σ w j = σ ⟨m - 1, by omega⟩ :=
        extendCycle_lt σ w j (by dsimp only [j]; omega)
      have hstep_eq : cycleStep hm1 j = ⟨m, Nat.lt_succ_self m⟩ := by
        ext
        rw [cycleStep_val]
        dsimp only [j]
        have : m - 1 + 1 = m := by omega
        rw [this, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
      refine ⟨j, ?_⟩
      ext x
      rw [mkEdgeNode_val, mkEdgeNode_val, h1, hstep_eq, extendCycle_last]
    · have hstep_eq : cycleStep hm1 ⟨m, Nat.lt_succ_self m⟩ = ⟨0, by omega⟩ := by
        ext
        rw [cycleStep_val]
        dsimp only
        exact Nat.mod_self (m + 1)
      have h0 : extendCycle σ w ⟨0, by omega⟩ = σ ⟨0, by omega⟩ :=
        extendCycle_lt σ w ⟨0, by omega⟩ (by dsimp only; omega)
      refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_⟩
      ext x
      rw [mkEdgeNode_val, mkEdgeNode_val, hstep_eq, extendCycle_last, h0]

variable [Fintype V]

private lemma incidentEdges_erase_eq_pair {t₀ : TriangleNode V} {e₀ : EdgeNode V}
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (he₀ : e₀.1 = {u, v}) (ht₀ : t₀.1 = insert w {u, v}) :
    (incidentEdges t₀).erase e₀ = {mkEdgeNode u w huw, mkEdgeNode w v hwv} := by
  have he₀_mem : e₀ ∈ incidentEdges t₀ := by
    rw [mem_incidentEdges, isIncident_iff, he₀, ht₀]
    exact Finset.subset_insert w {u, v}
  have huw_mem : mkEdgeNode u w huw ∈ (incidentEdges t₀).erase e₀ := by
    rw [Finset.mem_erase, mem_incidentEdges, isIncident_iff]
    refine ⟨?_, ?_⟩
    · intro h
      have hw_in : w ∈ e₀.1 := by rw [← h, mkEdgeNode_val]; simp
      rw [he₀] at hw_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl
      · exact huw rfl
      · exact hwv rfl
    · rw [mkEdgeNode_val, ht₀]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hwv_mem : mkEdgeNode w v hwv ∈ (incidentEdges t₀).erase e₀ := by
    rw [Finset.mem_erase, mem_incidentEdges, isIncident_iff]
    refine ⟨?_, ?_⟩
    · intro h
      have hw_in : w ∈ e₀.1 := by rw [← h, mkEdgeNode_val]; simp
      rw [he₀] at hw_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl
      · exact huw rfl
      · exact hwv rfl
    · rw [mkEdgeNode_val, ht₀]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  have hne_pair : mkEdgeNode u w huw ≠ mkEdgeNode w v hwv := by
    intro h
    have hu_in : u ∈ (mkEdgeNode w v hwv).1 := by rw [← h, mkEdgeNode_val]; simp
    rw [mkEdgeNode_val] at hu_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with rfl | rfl
    · exact huw rfl
    · exact huv rfl
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact huw_mem
    · exact hwv_mem
  · rw [Finset.card_erase_of_mem he₀_mem, card_incidentEdges, Finset.card_pair hne_pair]

/-- The 3 edges of a single triangle node $t_0 \in \binom{V}{3}$ form a simple cycle on $t_0$. -/
theorem isCycleOn_incidentEdges (t₀ : TriangleNode V) :
    IsCycleOn t₀.1 (incidentEdges t₀) := by
  rw [isCycleOn_def]
  rcases Finset.card_eq_three.mp t₀.2 with ⟨w, v, u, hwv, hwu, hvu, ht₀⟩
  let σ : Fin 3 → V := fun i ↦
    match i.1 with
    | 0 => u
    | 1 => w
    | _ => v
  have hσ : Function.Injective σ := by
    intro i j hij
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      dsimp only [σ] at hij <;> first | rfl | omega | exfalso
    · exact hwu hij.symm
    · exact hvu hij.symm
    · exact hwu hij
    · exact hwv hij
    · exact hvu hij
    · exact hwv hij.symm
  have himg : Finset.univ.image σ = t₀.1 := by
    rw [ht₀]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_ | _ | _ | i, hi⟩, rfl⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨0, by decide⟩, rfl⟩
  refine ⟨3, le_rfl, σ, hσ, himg, ?_⟩
  have ht₀' : t₀.1 = insert w {u, v} := by rw [ht₀, Finset.pair_comm v u]
  have he₀_mem : mkEdgeNode v u hvu ∈ incidentEdges t₀ := by
    rw [mem_incidentEdges, isIncident_iff, mkEdgeNode_val, ht₀]
    exact Finset.subset_insert w {v, u}
  have hinc :
      incidentEdges t₀ =
        insert (mkEdgeNode v u hvu) {mkEdgeNode u w hwu.symm, mkEdgeNode w v hwv} := by
    rw [← Finset.insert_erase he₀_mem,
      incidentEdges_erase_eq_pair hvu.symm hwu.symm hwv (by rw [mkEdgeNode_val, Finset.pair_comm])
        ht₀']
  have hstep0 : cycleStep (le_rfl : 3 ≤ 3) ⟨0, by decide⟩ = ⟨1, by decide⟩ := by
    ext; simp [cycleStep_val]
  have hstep1 : cycleStep (le_rfl : 3 ≤ 3) ⟨1, by decide⟩ = ⟨2, by decide⟩ := by
    ext; simp [cycleStep_val]
  have hstep2 : cycleStep (le_rfl : 3 ≤ 3) ⟨2, by decide⟩ = ⟨0, by decide⟩ := by
    ext; simp [cycleStep_val]
  rw [hinc]
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton, mem_cycleEdgesOfInj_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨2, by decide⟩, Subtype.ext ?_⟩
      rw [mkEdgeNode_val, mkEdgeNode_val, hstep2]
      rfl
    · refine ⟨⟨0, by decide⟩, Subtype.ext ?_⟩
      rw [mkEdgeNode_val, mkEdgeNode_val, hstep0]
      rfl
    · refine ⟨⟨1, by decide⟩, Subtype.ext ?_⟩
      rw [mkEdgeNode_val, mkEdgeNode_val, hstep1]
      rfl
  · rintro ⟨⟨_ | _ | _ | i, hi⟩, rfl⟩
    · refine Or.inr (Or.inl (Subtype.ext ?_))
      have hi0 : (⟨0, hi⟩ : Fin 3) = ⟨0, by decide⟩ := rfl
      rw [hi0, mkEdgeNode_val, mkEdgeNode_val, hstep0]
      rfl
    · refine Or.inr (Or.inr (Subtype.ext ?_))
      have hi1 : (⟨1, hi⟩ : Fin 3) = ⟨1, by decide⟩ := rfl
      rw [hi1, mkEdgeNode_val, mkEdgeNode_val, hstep1]
      rfl
    · refine Or.inl (Subtype.ext ?_)
      have hi2 : (⟨2, hi⟩ : Fin 3) = ⟨2, by decide⟩ := rfl
      rw [hi2, mkEdgeNode_val, mkEdgeNode_val, hstep2]
      rfl
    · omega

/-- Subdividing an edge $e_0 \in C$ of a simple cycle $C$ on $A$ by attaching an ear triangle
$t_0 = \mathrm{insert}\ w\ e_0$ with a fresh vertex $w \notin A$ yields a simple cycle on
$\mathrm{insert}\ w\ A$. -/
theorem IsCycleOn.subdivide_of_triangle {A : Finset V} {C : Finset (EdgeNode V)}
    (hC : IsCycleOn A C) {t₀ : TriangleNode V} {e₀ : EdgeNode V} (he₀ : e₀ ∈ C)
    {w : V} (hw : w ∉ A) (ht₀ : t₀.1 = insert w e₀.1) :
    IsCycleOn (insert w A) ((C.erase e₀) ∪ ((incidentEdges t₀).erase e₀)) := by
  rw [isCycleOn_def] at hC ⊢
  rcases hC with ⟨m, hm, σ, hσ, hA, rfl⟩
  rcases (mem_cycleEdgesOfInj_iff hm σ hσ).mp he₀ with ⟨k, hk⟩
  let σ' : Fin m → V := σ ∘ cycleRot hm k
  have hσ' : Function.Injective σ' := hσ.comp (cycleRot_injective hm k)
  have hA' : Finset.univ.image σ' = A := by rw [image_comp_cycleRot, hA]
  have hC' : cycleEdgesOfInj hm σ hσ = cycleEdgesOfInj hm σ' hσ' :=
    (cycleEdgesOfInj_comp_cycleRot hm σ hσ k).symm
  have hw' : w ∉ Finset.univ.image σ' := by rw [hA']; exact hw
  let u := σ' ⟨m - 1, by omega⟩
  let v := σ' ⟨0, by omega⟩
  have hu_eq : u = σ k := by dsimp only [u, σ', Function.comp_apply]; rw [cycleRot_last]
  have hv_eq : v = σ (cycleStep hm k) := by
    dsimp only [v, σ', Function.comp_apply]; rw [cycleRot_zero]
  have huv : u ≠ v := by rw [hu_eq, hv_eq]; exact hσ.ne (cycleStep_ne_self hm k).symm
  have he₀_val : e₀.1 = {u, v} := by rw [← hk, mkEdgeNode_val, hu_eq, hv_eq]
  have he₀_eq : e₀ = mkEdgeNode u v huv := Subtype.ext (by simpa using he₀_val)
  have huw : u ≠ w := fun h ↦
    hw' (Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, h⟩)
  have hwv : w ≠ v := fun h ↦
    hw' (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩)
  have ht₀_uv : t₀.1 = insert w {u, v} := by rw [ht₀, he₀_val]
  refine ⟨m + 1, by omega, extendCycle σ' w, extendCycle_injective hσ' hw', ?_, ?_⟩
  · rw [image_extendCycle, hA']
  · rw [incidentEdges_erase_eq_pair huv huw hwv he₀_val ht₀_uv, hC', he₀_eq,
      cycleEdgesOfInj_extendCycle hm σ' hσ' hw' huv huw hwv]

end CycleSubdivision

end Papers.arxiv_2602_05773
end
