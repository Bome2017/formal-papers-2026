module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Ghannam, Ambros Gleixner, Gioni
   Mexi, Edward Lam, "A Numerically-safe Branch-Price-and-Cut Algorithm for the
   Length-Constrained Cycle Partition Problem", arXiv:2607.15837 (v1),
   https://arxiv.org/abs/2607.15837v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15837.MasterProblem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exploiting the Triangle Inequality (Section 3)

Per-node detection ($V_{\mathrm{trieq}}$), node shortcutting, counterexample and repair of Lemma 2
(`lemma:tri-eq`), preemptive pruning, mixed cover/partition LP duality via `StrongDuality`, and
post-processing deduplication from Section 3 of
Ghannam, Gleixner, Mexi, and Lam, `arXiv:2607.15837v1`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization notes
In `arXiv:2607.15837v1` (`\label{lemma:tri-eq}`, L581–596), Lemma 2 omits the case where the
unique optimal pricing cycle is `(i)` and `∀ j ≠ i, π j < 0` (`exists_counterexample_lemma_triEq`);
adding `2 ≤ C*.nodes.card ∨ ∃ j ≠ i, 0 ≤ π j` repairs it
(`exists_isPricingOptimal_notMem_of_trieq`).
-/

public section

namespace Papers.arxiv_2607_15837

open scoped Matrix List

/-! ### 1. Per-Node Triangle Inequality Detection (`V_trieq`) -/

section PerNodeDetection
variable {V : Type*}

/-- Node `i` satisfies the triangle inequality if every `j — i — k` (`j ≠ k`) has edge `G.Adj j k`
and `t j k ≤ t j i + t i k`. -/
def SatisfiesTriangleIneqAt (G : SimpleGraph V) (t : V → V → ℝ) (i : V) : Prop :=
  ∀ j k : V, G.Adj j i → G.Adj i k → j ≠ k → G.Adj j k ∧ t j k ≤ t j i + t i k

lemma satisfiesTriangleIneqAt_def (G : SimpleGraph V) (t : V → V → ℝ) (i : V) :
    SatisfiesTriangleIneqAt G t i =
      (∀ j k : V, G.Adj j i → G.Adj i k → j ≠ k → G.Adj j k ∧ t j k ≤ t j i + t i k) := by rfl

@[simp, grind =] lemma satisfiesTriangleIneqAt_iff {G : SimpleGraph V} {t : V → V → ℝ} {i : V} :
    SatisfiesTriangleIneqAt G t i ↔
      ∀ j k : V, G.Adj j i → G.Adj i k → j ≠ k → G.Adj j k ∧ t j k ≤ t j i + t i k := by rfl

theorem SatisfiesTriangleIneqAt.adj {G : SimpleGraph V} {t : V → V → ℝ} {i : V}
    (h : SatisfiesTriangleIneqAt G t i) {j k : V} (hji : G.Adj j i) (hik : G.Adj i k)
    (hne : j ≠ k) : G.Adj j k := (h j k hji hik hne).1

theorem SatisfiesTriangleIneqAt.le {G : SimpleGraph V} {t : V → V → ℝ} {i : V}
    (h : SatisfiesTriangleIneqAt G t i) {j k : V} (hji : G.Adj j i) (hik : G.Adj i k)
    (hne : j ≠ k) : t j k ≤ t j i + t i k := (h j k hji hik hne).2

/-- Subset $V_{\mathrm{trieq}} \subseteq V$ of vertices satisfying the triangle inequality. -/
noncomputable def trieqNodes [Fintype V] (G : SimpleGraph V) (t : V → V → ℝ) : Finset V :=
  @Finset.filter V (fun i ↦ SatisfiesTriangleIneqAt G t i) (Classical.decPred _) Finset.univ

lemma trieqNodes_def [Fintype V] (G : SimpleGraph V) (t : V → V → ℝ) : trieqNodes G t =
    @Finset.filter V (fun i ↦ SatisfiesTriangleIneqAt G t i) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =] lemma mem_trieqNodes_iff [Fintype V] {G : SimpleGraph V} {t : V → V → ℝ} {i : V} :
    i ∈ trieqNodes G t ↔ SatisfiesTriangleIneqAt G t i := by simp [trieqNodes]

theorem trieqNodes_eq_univ_iff [Fintype V] {G : SimpleGraph V} {t : V → V → ℝ} :
    trieqNodes G t = Finset.univ ↔ ∀ i : V, SatisfiesTriangleIneqAt G t i := by
  simp [Finset.eq_univ_iff_forall]

theorem satisfiesTriangleIneqAt_of_complete {G : SimpleGraph V} {t : V → V → ℝ}
    (hcomp : ∀ {u v : V}, u ≠ v → G.Adj u v) (htri : ∀ j i k : V, j ≠ k → t j k ≤ t j i + t i k)
    (i : V) : SatisfiesTriangleIneqAt G t i := fun j k _ _ hne ↦ ⟨hcomp hne, htri j i k hne⟩

/-- On `⊤ : SimpleGraph V`, metric travel times place every vertex in `trieqNodes ⊤ t`. -/
theorem trieqNodes_top_eq_univ [Fintype V] {t : V → V → ℝ}
    (htri : ∀ j i k : V, j ≠ k → t j k ≤ t j i + t i k) :
    trieqNodes (⊤ : SimpleGraph V) t = Finset.univ :=
  trieqNodes_eq_univ_iff.mpr <| satisfiesTriangleIneqAt_of_complete (fun hne ↦ hne) htri

end PerNodeDetection

/-! ### 2. Shortcut / Node Removal Operator on `PreCycle` and `ElementaryCycle` -/

section NodeRemoval
variable {V : Type*} {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}

private lemma erase_isRotated_of_isRotated {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hrot : l₁ ~r l₂) (i : α) : l₂.erase i ~r l₁.erase i := by
  obtain ⟨m, hm, rfl⟩ := List.isRotated_iff_mod.mp hrot
  rw [(List.nodup_rotate.mpr hnd).erase_eq_filter, hnd.erase_eq_filter,
    List.rotate_eq_drop_append_take hm, List.filter_append]
  conv_rhs => rw [← List.take_append_drop m l₁, List.filter_append]
  exact List.isRotated_append

private lemma erase_reverse_eq {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup) (i : α) :
    l.reverse.erase i = (l.erase i).reverse := by
  rw [(List.nodup_reverse.mpr hnd).erase_eq_filter, hnd.erase_eq_filter, List.filter_reverse]

private lemma getElem_congr_idx {α : Type*} (l : List α) {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (hab : a = b) : l[a]'ha = l[b]'hb := by subst hab; rfl

private lemma getElem_congr_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (k : ℕ)
    (h1 : k < l₁.length) (h2 : k < l₂.length) : l₁[k]'h1 = l₂[k]'h2 := by subst h; rfl

private lemma append_rotate_erase_spec {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {i : α} (hi : i ∈ l) : ∃ s t' : List α, l ~r i :: (t' ++ s) ∧ (i :: (t' ++ s)).Nodup ∧
      l.erase i = s ++ t' ∧ (t' ++ s).length = l.length - 1 := by
  obtain ⟨s, t', hst⟩ := List.append_of_mem hi
  have hrot : l ~r i :: (t' ++ s) := by rw [hst, ← List.cons_append]; exact List.isRotated_append
  have hns : i ∉ s := fun hm ↦ ((List.nodup_append.mp (hst ▸ hnd)).2.2 i hm i (by simp) rfl)
  exact ⟨s, t', hrot, hrot.perm.nodup_iff.mp hnd,
    by rw [hst, List.erase_append_right (i :: t') hns, List.erase_cons_head],
    by have := hrot.perm.length_eq; rw [List.length_cons] at this; omega⟩

private lemma adj_cyclic_of_isRotated {l₁ l₂ : List V} (hrot : l₁ ~r l₂) (h2 : 2 ≤ l₂.length)
    (hadj : 2 ≤ l₁.length → ∀ k : Fin l₁.length, G.Adj l₁[k.1]
      (l₁[(k.1 + 1) % l₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)))) : ∀ k : Fin l₂.length,
    G.Adj l₂[k.1] (l₂[(k.1 + 1) % l₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2))) := by
  obtain ⟨n, rfl⟩ := hrot
  have hlen : (l₁.rotate n).length = l₁.length := List.length_rotate l₁ n
  intro ⟨j, hj⟩
  have hmod : ((j + 1) % (l₁.rotate n).length + n) % l₁.length =
      ((j + n) % l₁.length + 1) % l₁.length := by
    rw [hlen, Nat.mod_add_mod, show j + 1 + n = j + n + 1 by omega, ← Nat.mod_add_mod]
  rw [List.getElem_rotate l₁ n j hj, List.getElem_rotate l₁ n _ (Nat.mod_lt _ (by omega)),
    getElem_congr_idx l₁ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hmod]
  exact hadj (hlen ▸ h2) ⟨(j + n) % l₁.length, Nat.mod_lt _ (by omega)⟩

private lemma tail_adj_cyclic {i : V} {rest : List V} (hnd : (i :: rest).Nodup)
    (hadj : ∀ k : Fin (i :: rest).length, G.Adj ((i :: rest)[k.1])
      ((i :: rest)[(k.1 + 1) % (i :: rest).length]'(Nat.mod_lt _ (by simp))))
    (htri : SatisfiesTriangleIneqAt G t i) (h2 : 2 ≤ rest.length) (k : Fin rest.length) :
    G.Adj (rest[k.1]) (rest[(k.1 + 1) % rest.length]'(Nat.mod_lt _ (by omega))) := by
  by_cases hk1 : k.1 + 1 < rest.length
  · have h := hadj ⟨k.1 + 1, by simp⟩
    rw [getElem_congr_idx (i :: rest) _ (by simp; omega) (Nat.mod_eq_of_lt (by simp; omega))] at h
    simpa [Nat.mod_eq_of_lt hk1] using h
  · have hkeq : k.1 + 1 = rest.length := by omega
    have hadj_ki : G.Adj (rest[k.1]) i := by
      have h := hadj ⟨k.1 + 1, by simp⟩
      have hm : (k.1 + 1 + 1) % (i :: rest).length = 0 := by simp [List.length_cons, hkeq]
      rw [getElem_congr_idx (i :: rest) (Nat.mod_lt _ (by simp))
        (by simp : 0 < (i :: rest).length) hm] at h; simpa using h
    have hadj_i0 : G.Adj i (rest[0]'(by omega)) := by
      have h := hadj ⟨0, by simp⟩
      rw [getElem_congr_idx (i :: rest) _ (by simp; omega) (Nat.mod_eq_of_lt (by simp; omega))] at h
      simpa using h
    have hne : rest[k.1] ≠ rest[0]'(by omega) := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff (List.nodup_cons.mp hnd).2).mp h; omega
    rw [getElem_congr_idx rest (Nat.mod_lt _ (by omega)) (by omega : 0 < rest.length)
      (by rw [hkeq, Nat.mod_self])]
    exact htri.adj hadj_ki hadj_i0 hne

private lemma symmTravelTime_eq_sum_zipWith (t : V → V → ℝ) (c : PreCycle G)
    (h2 : 2 ≤ c.verts.length) : c.symmTravelTime t =
      (c.verts.zipWith (fun u v ↦ (t u v + t v u) / 2) (c.verts.rotate 1)).sum := by
  rw [PreCycle.symmTravelTime_def, ite_eq_right_iff.mpr (by omega), ← List.sum_ofFn]
  congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

variable [DecidableEq V]

/-- Rooted shortcut operator removing `i` from `c : PreCycle G`. -/
def removeNodeFromPreCycle (c : PreCycle G) (i : V) (hi : i ∈ c.verts)
    (h2 : 2 ≤ c.verts.length) (htri : SatisfiesTriangleIneqAt G t i) : PreCycle G where
  verts := c.verts.erase i
  verts_ne_nil := by rw [← List.length_pos_iff, List.length_erase_of_mem hi]; omega
  nodup := c.nodup.erase i
  adj_cyclic h2' := by
    obtain ⟨s, t', hrot, hnd_cons, herase, hlen_rest⟩ := append_rotate_erase_spec c.nodup hi
    have hadj_cons := adj_cyclic_of_isRotated hrot (by rw [List.length_cons]; omega) c.adj_cyclic
    exact adj_cyclic_of_isRotated (by rw [herase]; exact List.isRotated_append) h2'
      (fun _ ↦ tail_adj_cyclic hnd_cons hadj_cons htri (by omega))

@[simp, grind =] lemma removeNodeFromPreCycle_verts (c : PreCycle G) (i : V) (hi : i ∈ c.verts)
    (h2 : 2 ≤ c.verts.length) (htri : SatisfiesTriangleIneqAt G t i) :
    (removeNodeFromPreCycle c i hi h2 htri).verts = c.verts.erase i := by rfl

theorem removeNodeFromPreCycle_length (c : PreCycle G) (i : V) (hi : i ∈ c.verts)
    (h2 : 2 ≤ c.verts.length) (htri : SatisfiesTriangleIneqAt G t i) :
    (removeNodeFromPreCycle c i hi h2 htri).verts.length = c.verts.length - 1 := by
  rw [removeNodeFromPreCycle_verts, List.length_erase_of_mem hi]

theorem removeNodeFromPreCycle_equiv_of_equiv {c₁ c₂ : PreCycle G} (h : c₁ ≈ c₂) (i : V)
    (hi₁ : i ∈ c₁.verts) (h2₁ : 2 ≤ c₁.verts.length) (hi₂ : i ∈ c₂.verts)
    (h2₂ : 2 ≤ c₂.verts.length) (htri : SatisfiesTriangleIneqAt G t i) :
    removeNodeFromPreCycle c₁ i hi₁ h2₁ htri ≈
      removeNodeFromPreCycle c₂ i hi₂ h2₂ htri := by
  rw [PreCycle.equiv_iff_dihedralEquiv, PreCycle.dihedralEquiv_iff,
    removeNodeFromPreCycle_verts, removeNodeFromPreCycle_verts]
  rcases PreCycle.dihedralEquiv_iff.mp (PreCycle.equiv_iff_dihedralEquiv.mp h) with hrot | hrev
  · exact Or.inl (erase_isRotated_of_isRotated c₁.nodup hrot i).symm
  · rw [← erase_reverse_eq c₁.verts c₁.nodup i]
    exact Or.inr (erase_isRotated_of_isRotated (List.nodup_reverse.mpr c₁.nodup) hrev i).symm

theorem symmTravelTime_removeNodeFromPreCycle_le_of_three_le (c : PreCycle G) (i : V)
    (hi : i ∈ c.verts) (h3 : 3 ≤ c.verts.length) (htri : SatisfiesTriangleIneqAt G t i) :
    (removeNodeFromPreCycle c i hi (by omega) htri).symmTravelTime t ≤ c.symmTravelTime t := by
  obtain ⟨s, t', hrot, hnd_cons, herase, hlen_rest⟩ := append_rotate_erase_spec c.nodup hi
  have h2_rest : 2 ≤ (t' ++ s).length := by omega
  have hadj_cons := adj_cyclic_of_isRotated hrot (by rw [List.length_cons]; omega) c.adj_cyclic
  let c₀ : PreCycle G := ⟨i :: (t' ++ s), List.cons_ne_nil _ _, hnd_cons, fun _ ↦ hadj_cons⟩
  let c₁ : PreCycle G := ⟨t' ++ s, List.ne_nil_of_length_pos (by omega),
    (List.nodup_cons.mp hnd_cons).2, fun _ ↦ tail_adj_cyclic hnd_cons hadj_cons htri h2_rest⟩
  have heq0 : c.symmTravelTime t = c₀.symmTravelTime t := PreCycle.symmTravelTime_eq_of_equiv t
    (PreCycle.equiv_iff_dihedralEquiv.mpr (PreCycle.dihedralEquiv_iff.mpr (Or.inl hrot)))
  have heq1 : (removeNodeFromPreCycle c i hi (by omega) htri).symmTravelTime t =
      c₁.symmTravelTime t := PreCycle.symmTravelTime_eq_of_equiv t
    (PreCycle.equiv_iff_dihedralEquiv.mpr (PreCycle.dihedralEquiv_iff.mpr (by
      rw [removeNodeFromPreCycle_verts, herase]; exact Or.inl List.isRotated_append)))
  let w : V → V → ℝ := fun a b ↦ (t a b + t b a) / 2
  rw [heq0, heq1, symmTravelTime_eq_sum_zipWith t c₁ h2_rest,
    symmTravelTime_eq_sum_zipWith t c₀ (by rw [List.length_cons]; omega)]
  change ((t' ++ s).zipWith w ((t' ++ s).rotate 1)).sum ≤
    ((i :: (t' ++ s)).zipWith w ((i :: (t' ++ s)).rotate 1)).sum
  obtain ⟨u, mid, hrest⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < (t' ++ s).length))
  have hmid : mid ≠ [] := by
    have := congrArg List.length hrest; rw [List.length_cons] at this
    exact List.ne_nil_of_length_pos (by omega)
  let v := mid.getLast hmid; let mid₀ := mid.dropLast
  have hmid_eq : mid = mid₀ ++ [v] := (List.dropLast_append_getLast hmid).symm
  have hlen : (u :: mid₀).length = (mid₀ ++ [v]).length := by simp
  have hz0 : (i :: u :: mid).zipWith w ((i :: u :: mid).rotate 1) =
      w i u :: (List.zipWith w (u :: mid₀) (mid₀ ++ [v]) ++ [w v i]) := by
    rw [hmid_eq, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
      List.zipWith_cons_cons, ← List.cons_append, List.zipWith_append hlen]; simp
  have hz1 : (u :: mid).zipWith w ((u :: mid).rotate 1) =
      List.zipWith w (u :: mid₀) (mid₀ ++ [v]) ++ [w v u] := by
    rw [hmid_eq, List.rotate_cons_succ, List.rotate_zero, ← List.cons_append,
      List.zipWith_append hlen]; simp
  rw [hrest, hz0, hz1, List.sum_cons, List.sum_append, List.sum_append, List.sum_singleton,
    List.sum_singleton]
  have huv_ne : v ≠ u := fun h ↦
    (List.nodup_cons.mp (hmid_eq ▸ (List.nodup_cons.mp (hrest ▸ hnd_cons)).2)).1 (h ▸ by simp)
  have hadj_iu : G.Adj i u := by
    have h := hadj_cons ⟨0, by simp⟩
    rw [getElem_congr_idx (i :: (t' ++ s)) (Nat.mod_lt _ (by simp))
      (by simp [hrest] : 1 < (i :: (t' ++ s)).length) (Nat.mod_eq_of_lt (by simp [hrest])),
      getElem_congr_list (by rw [hrest]) 1 (by simp [hrest]) (by simp),
      getElem_congr_list (by rw [hrest]) 0 (by simp [hrest]) (by simp)] at h; simpa using h
  have hadj_vi : G.Adj v i := by
    have heq_list : i :: (t' ++ s) = (i :: u :: mid₀) ++ [v] := by rw [hrest, hmid_eq]; simp
    have h := hadj_cons ⟨(i :: u :: mid₀).length, by rw [heq_list]; simp⟩
    have hm : ((i :: u :: mid₀).length + 1) % (i :: (t' ++ s)).length = 0 := by
      rw [congrArg List.length heq_list]; simp
    rw [getElem_congr_idx (i :: (t' ++ s)) (Nat.mod_lt _ (by simp))
      (by simp : 0 < (i :: (t' ++ s)).length) hm,
      getElem_congr_list heq_list (i :: u :: mid₀).length (by rw [heq_list]; simp) (by simp),
      getElem_congr_list heq_list 0 (by simp) (by simp)] at h; simpa using h
  dsimp only [w] at *
  linarith [htri.le hadj_vi hadj_iu huv_ne, htri.le hadj_iu.symm hadj_vi.symm huv_ne.symm]

theorem symmTravelTime_removeNodeFromPreCycle_le (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v)
    (c : PreCycle G) (i : V) (hi : i ∈ c.verts) (h2 : 2 ≤ c.verts.length)
    (htri : SatisfiesTriangleIneqAt G t i) :
    (removeNodeFromPreCycle c i hi h2 htri).symmTravelTime t ≤ c.symmTravelTime t := by
  by_cases h3 : 3 ≤ c.verts.length
  · exact symmTravelTime_removeNodeFromPreCycle_le_of_three_le c i hi h3 htri
  · have hlen1 : (removeNodeFromPreCycle c i hi h2 htri).verts.length ≤ 1 := by
      rw [removeNodeFromPreCycle_length]; omega
    rw [PreCycle.symmTravelTime_def, ite_eq_left_iff.mpr (by omega),
      ← ElementaryCycle.travelTime_mk]
    exact ElementaryCycle.travelTime_nonneg ht_nonneg (ElementaryCycle.mk c)

/-- Undirected shortcut operator removing `i` from `C : ElementaryCycle G`. -/
noncomputable def removeNodeFromCycle (C : ElementaryCycle G) (i : V) (hi : i ∈ C.nodes)
    (h2 : 2 ≤ C.nodes.card) (htri : SatisfiesTriangleIneqAt G t i) : ElementaryCycle G :=
  ElementaryCycle.mk (removeNodeFromPreCycle (Classical.choose C.exists_rep) i
    (ElementaryCycle.mem_nodes_mk.mp ((Classical.choose_spec C.exists_rep).symm ▸ hi))
    (by have := ElementaryCycle.card_nodes_mk (Classical.choose C.exists_rep)
        rw [Classical.choose_spec C.exists_rep] at this; omega) htri)

@[simp, grind =] lemma removeNodeFromCycle_mk (c : PreCycle G) (i : V)
    (hi : i ∈ (ElementaryCycle.mk c).nodes) (h2 : 2 ≤ (ElementaryCycle.mk c).nodes.card)
    (htri : SatisfiesTriangleIneqAt G t i) :
    removeNodeFromCycle (ElementaryCycle.mk c) i hi h2 htri =
      ElementaryCycle.mk (removeNodeFromPreCycle c i (ElementaryCycle.mem_nodes_mk.mp hi)
        (by rw [ElementaryCycle.card_nodes_mk] at h2; exact h2) htri) := by
  unfold removeNodeFromCycle
  rw [ElementaryCycle.mk_eq_mk_iff, ← PreCycle.equiv_iff_dihedralEquiv]
  exact removeNodeFromPreCycle_equiv_of_equiv (PreCycle.equiv_iff_dihedralEquiv.mpr
    (ElementaryCycle.mk_eq_mk_iff.mp (Classical.choose_spec (ElementaryCycle.mk c).exists_rep)))
    i _ _ _ _ htri

/-- Node removal erases `i` from `C.nodes`. -/
@[simp, grind =] theorem nodes_removeNode_eq_erase (C : ElementaryCycle G) (i : V)
    (hi : i ∈ C.nodes) (h2 : 2 ≤ C.nodes.card) (htri : SatisfiesTriangleIneqAt G t i) :
    (removeNodeFromCycle C i hi h2 htri).nodes = C.nodes.erase i := by
  obtain ⟨c, rfl⟩ := C.exists_rep
  rw [removeNodeFromCycle_mk, ElementaryCycle.nodes_mk, removeNodeFromPreCycle_verts,
    ElementaryCycle.nodes_mk, c.nodup.erase_eq_filter]
  ext x; simp [Finset.mem_erase, and_comm]

theorem notMem_nodes_removeNode (C : ElementaryCycle G) (i : V) (hi : i ∈ C.nodes)
    (h2 : 2 ≤ C.nodes.card) (htri : SatisfiesTriangleIneqAt G t i) :
    i ∉ (removeNodeFromCycle C i hi h2 htri).nodes := by
  rw [nodes_removeNode_eq_erase]; exact Finset.notMem_erase i C.nodes

theorem card_nodes_removeNode (C : ElementaryCycle G) (i : V) (hi : i ∈ C.nodes)
    (h2 : 2 ≤ C.nodes.card) (htri : SatisfiesTriangleIneqAt G t i) :
    (removeNodeFromCycle C i hi h2 htri).nodes.card = C.nodes.card - 1 := by
  rw [nodes_removeNode_eq_erase, Finset.card_erase_of_mem hi]

/-- Node removal does not increase travel time when `0 ≤ t` on edges of `G`. -/
theorem travelTime_removeNode_le (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v)
    (C : ElementaryCycle G) (i : V) (hi : i ∈ C.nodes) (h2 : 2 ≤ C.nodes.card)
    (htri : SatisfiesTriangleIneqAt G t i) :
    (removeNodeFromCycle C i hi h2 htri).travelTime t ≤ C.travelTime t := by
  obtain ⟨c, rfl⟩ := C.exists_rep
  rw [removeNodeFromCycle_mk, ElementaryCycle.travelTime_mk, ElementaryCycle.travelTime_mk]
  exact symmTravelTime_removeNodeFromPreCycle_le ht_nonneg c i _ _ htri

/-- Node removal does not decrease critical time. -/
theorem le_critTime_removeNode (C : ElementaryCycle G) (i : V) (hi : i ∈ C.nodes)
    (h2 : 2 ≤ C.nodes.card) (htri : SatisfiesTriangleIneqAt G t i) :
    C.critTime q ≤ (removeNodeFromCycle C i hi h2 htri).critTime q := by
  rw [ElementaryCycle.le_critTime_iff]; intro j hj; rw [nodes_removeNode_eq_erase] at hj
  exact ElementaryCycle.critTime_le_of_mem q (Finset.erase_subset i C.nodes hj)

/-- Node removal preserves length feasibility when `0 ≤ t` on edges of `G`. -/
theorem isLengthFeasible_removeNode (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v)
    {C : ElementaryCycle G} (hC : C.IsLengthFeasible t q) (i : V) (hi : i ∈ C.nodes)
    (h2 : 2 ≤ C.nodes.card) (htri : SatisfiesTriangleIneqAt G t i) :
    (removeNodeFromCycle C i hi h2 htri).IsLengthFeasible t q := by
  rw [ElementaryCycle.isLengthFeasible_iff] at hC ⊢
  exact (travelTime_removeNode_le ht_nonneg C i hi h2 htri).trans
    (hC.trans (le_critTime_removeNode C i hi h2 htri))

/-- Node-removal operator lifted to `FeasibleCycle G t q`. -/
noncomputable def removeNodeFromFeasibleCycle (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v)
    (C : FeasibleCycle G t q) (i : V) (hi : i ∈ C.1.nodes) (h2 : 2 ≤ C.1.nodes.card)
    (htri : SatisfiesTriangleIneqAt G t i) : FeasibleCycle G t q :=
  ⟨removeNodeFromCycle C.1 i hi h2 htri, isLengthFeasible_removeNode ht_nonneg C.2 i hi h2 htri⟩

@[simp, grind =] lemma removeNodeFromFeasibleCycle_val (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v)
    (C : FeasibleCycle G t q) (i : V) (hi : i ∈ C.1.nodes) (h2 : 2 ≤ C.1.nodes.card)
    (htri : SatisfiesTriangleIneqAt G t i) :
    (removeNodeFromFeasibleCycle ht_nonneg C i hi h2 htri).1 =
      removeNodeFromCycle C.1 i hi h2 htri := by rfl

/-- Reduced-cost change under node removal. -/
theorem reducedCost_removeNode (π : V → ℝ) (C : ElementaryCycle G) (i : V) (hi : i ∈ C.nodes)
    (h2 : 2 ≤ C.nodes.card) (htri : SatisfiesTriangleIneqAt G t i) :
    reducedCost π (removeNodeFromCycle C i hi h2 htri) = reducedCost π C + π i := by
  rw [reducedCost_apply, nodes_removeNode_eq_erase, Finset.sum_erase_eq_sub hi, reducedCost_apply]
  ring

end NodeRemoval

/-! ### 3. Lemma 2 (`lemma:tri-eq`): Counterexample and Faithful Repair -/

section LemmaTriEq

/-- **Counterexample to literal Lemma 2 (`lemma:tri-eq`, `main.tex` L581–596)**:
on `K_3` with `t = 1`, `q = 3`, `i = 0 ∈ trieqNodes`, and `(MP)`-dual-feasible `π = ![0, -1, -1]`,
every feasible cycle avoiding `0` has `reducedCost ≥ 2`, while `(0)` has `reducedCost = 1`. -/
theorem exists_counterexample_lemma_triEq :
    ∃ (G : SimpleGraph (Fin 3)) (t : Fin 3 → Fin 3 → ℝ) (q π : Fin 3 → ℝ) (i : Fin 3),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 ≤ t u v) ∧ (∀ v, 0 < q v) ∧
        i ∈ trieqNodes G t ∧ π i = 0 ∧
        LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1) π ∧
        (∃ Cstar : FeasibleCycle G t q, IsPricingOptimal G t q π Cstar) ∧
        ∀ C : FeasibleCycle G t q, i ∉ C.1.nodes → ¬ IsPricingOptimal G t q π C := by
  let G : SimpleGraph (Fin 3) := ⊤
  let t : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
  let q : Fin 3 → ℝ := fun _ ↦ 3
  let π : Fin 3 → ℝ := ![0, -1, -1]
  have hπ_le : ∀ v : Fin 3, π v ≤ 0 := fun v ↦ by fin_cases v <;> norm_num [π]
  have hC_sum : ∀ C : ElementaryCycle G, ∑ v ∈ C.nodes, π v ≤ 0 :=
    fun C ↦ Finset.sum_nonpos fun v _ ↦ hπ_le v
  refine ⟨G, t, q, π, 0, fun _ _ ↦ rfl, fun _ _ _ ↦ zero_le_one, fun _ ↦ by norm_num,
    mem_trieqNodes_iff.mpr (satisfiesTriangleIneqAt_of_complete (fun h ↦ h)
      (fun _ _ _ _ ↦ by norm_num [t]) 0), by norm_num [π],
    isDualFeasible_mpMatrix_iff.mpr fun C ↦ (hC_sum C.1).trans zero_le_one,
    ⟨FeasibleCycle.singleton G t q 0 (by norm_num [q]), isPricingOptimal_iff.mpr fun C ↦ by
      rw [FeasibleCycle.singleton_val, reducedCost_singleton, reducedCost_apply]
      linarith [hC_sum C.1, show π 0 = 0 by norm_num [π]]⟩, fun C h0not hopt ↦ ?_⟩
  obtain ⟨u, hu⟩ := C.1.nodes_nonempty
  have hπu : π u = -1 := by
    fin_cases u <;> [exact absurd hu h0not; norm_num [π]; norm_num [π]]
  have hsum : ∑ v ∈ C.1.nodes, π v ≤ -1 := by
    rw [← Finset.add_sum_erase C.1.nodes π hu, hπu]
    linarith [Finset.sum_nonpos fun v (_ : v ∈ C.1.nodes.erase u) ↦ hπ_le v]
  have hle := isPricingOptimal_iff.mp hopt (FeasibleCycle.singleton G t q 0 (by norm_num [q]))
  rw [reducedCost_apply, FeasibleCycle.singleton_val, reducedCost_singleton] at hle
  linarith [show π 0 = 0 by norm_num [π]]

/-- **Repaired Lemma 2 (`lemma:tri-eq`)**: if `i ∈ V_trieq`, `π i = 0`, `Cstar` is pricing-optimal,
and either `2 ≤ Cstar.1.nodes.card` or `∃ j ≠ i, 0 ≤ π j`, then an optimal cycle avoids `i`. -/
theorem exists_isPricingOptimal_notMem_of_trieq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {t : V → V → ℝ} {q π : V → ℝ} {i : V}
    (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v) (hq_nonneg : ∀ v, 0 ≤ q v)
    (htri : SatisfiesTriangleIneqAt G t i) (hπ : π i = 0)
    {Cstar : FeasibleCycle G t q} (hopt : IsPricingOptimal G t q π Cstar)
    (hcond : 2 ≤ Cstar.1.nodes.card ∨ ∃ j : V, j ≠ i ∧ 0 ≤ π j) :
    ∃ C : FeasibleCycle G t q, i ∉ C.1.nodes ∧
      reducedCost π C.1 ≤ reducedCost π Cstar.1 ∧ IsPricingOptimal G t q π C := by
  by_cases hi : i ∈ Cstar.1.nodes
  · by_cases h2 : 2 ≤ Cstar.1.nodes.card
    · have hrc : reducedCost π (removeNodeFromFeasibleCycle ht_nonneg Cstar i hi h2 htri).1 =
          reducedCost π Cstar.1 := by
        rw [removeNodeFromFeasibleCycle_val, reducedCost_removeNode π Cstar.1 i hi h2 htri, hπ,
          add_zero]
      exact ⟨removeNodeFromFeasibleCycle ht_nonneg Cstar i hi h2 htri,
        notMem_nodes_removeNode Cstar.1 i hi h2 htri, hrc.le,
        isPricingOptimal_iff.mpr fun C' ↦ hrc ▸ isPricingOptimal_iff.mp hopt C'⟩
    · rcases hcond with h2' | ⟨j, hji, hjπ⟩
      · exact absurd h2' h2
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp
          (by have := Cstar.1.one_le_card_nodes; omega : Cstar.1.nodes.card = 1)
        have hui : i = u := by simpa [hu] using hi
        have hrc_le : reducedCost π (FeasibleCycle.singleton G t q j (hq_nonneg j)).1 ≤
            reducedCost π Cstar.1 := by
          rw [FeasibleCycle.singleton_val, reducedCost_singleton, reducedCost_apply, hu,
            Finset.sum_singleton, ← hui, hπ, sub_zero]; linarith
        exact ⟨FeasibleCycle.singleton G t q j (hq_nonneg j), by simp [hji.symm], hrc_le,
          isPricingOptimal_iff.mpr fun C' ↦ hrc_le.trans (isPricingOptimal_iff.mp hopt C')⟩
  · exact ⟨Cstar, hi, le_rfl, hopt⟩

/-- When `2 ≤ Fintype.card V`, `i ∈ trieqNodes G t`, `π i = 0`, and `∀ j ≠ i, 0 ≤ π j`, an
optimal pricing cycle avoiding `i` unconditionally exists. -/
theorem exists_isPricingOptimal_notMem_of_trieq_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : V → V → ℝ} {q π : V → ℝ} {i : V}
    (hcard : 2 ≤ Fintype.card V) (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v)
    (hq_pos : ∀ v, 0 < q v) (hi : i ∈ trieqNodes G t) (hπ : π i = 0)
    (hπ_nonneg : ∀ j : V, j ≠ i → 0 ≤ π j) :
    ∃ C : FeasibleCycle G t q, i ∉ C.1.nodes ∧ IsPricingOptimal G t q π C := by
  obtain ⟨Cstar, _, hmin⟩ := Finset.univ.exists_min_image
    (fun C : FeasibleCycle G t q ↦ reducedCost π C.1)
    ⟨FeasibleCycle.singleton G t q i (hq_pos i).le, Finset.mem_univ _⟩
  have hex_j : ∃ j : V, j ≠ i := by
    by_contra hall; push Not at hall
    have : Fintype.card V ≤ 1 := by
      rw [← Finset.card_univ]
      exact Finset.card_le_one.mpr fun a _ b _ ↦ (hall a).trans (hall b).symm
    omega
  obtain ⟨j, hji⟩ := hex_j
  obtain ⟨C, hnot, _, hCopt⟩ := exists_isPricingOptimal_notMem_of_trieq ht_nonneg
    (fun v ↦ (hq_pos v).le) (mem_trieqNodes_iff.mp hi) hπ
    (isPricingOptimal_iff.mpr fun C' ↦ hmin C' (Finset.mem_univ _))
    (Or.inr ⟨j, hji, hπ_nonneg j hji⟩)
  exact ⟨C, hnot, hCopt⟩

end LemmaTriEq

/-! ### 4. Preemptive Return-to-Start Pruning -/

section PreemptivePruning
variable {V : Type*}

/-- Accumulated path travel time $t(L)$ along a vertex list `l`. -/
def pathTravelTime (t : V → V → ℝ) : List V → ℝ
  | [] | [_] => 0
  | u :: v :: rest => t u v + pathTravelTime t (v :: rest)

@[simp, grind =] lemma pathTravelTime_singleton (t : V → V → ℝ) (s : V) :
    pathTravelTime t [s] = 0 := by rfl

@[simp, grind =] lemma pathTravelTime_cons_cons (t : V → V → ℝ) (u v : V) (rest : List V) :
    pathTravelTime t (u :: v :: rest) = t u v + pathTravelTime t (v :: rest) := by rfl

/-- Minimum critical time $q(L)$ along a nonempty vertex list `l`. -/
def pathCritTime [DecidableEq V] (q : V → ℝ) (l : List V) (hne : l ≠ []) : ℝ :=
  l.toFinset.inf' (by simpa using hne) q

private lemma pathTravelTime_eq_sum_zipWith (t : V → V → ℝ) :
    ∀ l : List V, pathTravelTime t l = (l.zipWith t l.tail).sum
  | [] | [_] => by simp [pathTravelTime]
  | u :: v :: rest => by simp [pathTravelTime, pathTravelTime_eq_sum_zipWith t (v :: rest)]

private lemma travelTime_append_singleton_of_symm {G : SimpleGraph V} {t : V → V → ℝ}
    (ht_symm : ∀ u v, t u v = t v u) (c : PreCycle G) (pref : List V) (hpref : pref ≠ [])
    (j : V) (hverts : c.verts = pref ++ [j]) : (ElementaryCycle.mk c).travelTime t =
      pathTravelTime t pref + t (pref.getLast hpref) j + t j (pref.head hpref) := by
  have h2 : 2 ≤ c.verts.length := by
    rw [hverts, List.length_append, List.length_singleton]
    have := List.length_pos_iff.mpr hpref; omega
  rw [ElementaryCycle.travelTime_mk, symmTravelTime_eq_sum_zipWith t c h2]
  have hw : (fun u v ↦ (t u v + t v u) / 2) = t := by ext u v; rw [ht_symm v u]; ring
  rw [hw, pathTravelTime_eq_sum_zipWith]
  obtain ⟨s, mid, rfl⟩ := List.exists_cons_of_ne_nil hpref
  rcases eq_or_ne mid [] with rfl | hmid
  · simp [hverts]
  · let v := mid.getLast hmid; let mid₀ := mid.dropLast
    have hmid_eq : mid = mid₀ ++ [v] := (List.dropLast_append_getLast hmid).symm
    have hlen : (s :: mid₀).length = (mid₀ ++ [v]).length := by simp
    have hz_c : c.verts.zipWith t (c.verts.rotate 1) =
        List.zipWith t (s :: mid₀) (mid₀ ++ [v]) ++ [t v j, t j s] := by
      rw [hverts, hmid_eq, List.cons_append, List.rotate_cons_succ, List.rotate_zero,
        ← List.cons_append, show (s :: (mid₀ ++ [v])) ++ [j] = (s :: mid₀) ++ [v, j] by simp,
        show ((mid₀ ++ [v]) ++ [j]) ++ [s] = (mid₀ ++ [v]) ++ [j, s] by simp,
        List.zipWith_append hlen]; simp
    have hz_p : (s :: mid).zipWith t (s :: mid).tail =
        List.zipWith t (s :: mid₀) (mid₀ ++ [v]) := by
      rw [hmid_eq, List.tail_cons, show s :: (mid₀ ++ [v]) = (s :: mid₀) ++ [v] by simp,
        show mid₀ ++ [v] = (mid₀ ++ [v]) ++ [] by simp, List.zipWith_append hlen]; simp
    rw [hz_c, hz_p, List.sum_append, List.sum_cons, List.sum_singleton,
      List.getLast_cons hmid, List.head_cons]; ring

/-- Shortcutting all `trieq` suffix vertices `w ∈ suff` reduces `(pref ++ j :: suff)` to
`(pref ++ [j])` without increasing travel time or decreasing critical time. -/
theorem removeSuffix_of_trieq [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (pref : List V) (hpref : pref ≠ []) (j : V) : ∀ (suff : List V) (c : PreCycle G),
      c.verts = pref ++ j :: suff → (∀ w ∈ suff, SatisfiesTriangleIneqAt G t w) →
      ∃ c' : PreCycle G, c'.verts = pref ++ [j] ∧
        (ElementaryCycle.mk c').travelTime t ≤ (ElementaryCycle.mk c).travelTime t ∧
        (ElementaryCycle.mk c).critTime q ≤ (ElementaryCycle.mk c').critTime q
  | [], c, hverts, _ => ⟨c, hverts, le_rfl, le_rfl⟩
  | w :: suff, c, hverts, hsuff => by
    have hlen_c : 3 ≤ c.verts.length := by
      have hp : 1 ≤ pref.length := List.length_pos_iff.mpr hpref
      rw [hverts, List.length_append]; simp; omega
    let c₁ := removeNodeFromPreCycle c w (by rw [hverts]; simp) (by omega) (hsuff w (by simp))
    have hw_not_pre : w ∉ pref ++ [j] := by
      have hnd := c.nodup
      rw [hverts, show pref ++ j :: w :: suff = (pref ++ [j]) ++ w :: suff by simp,
        List.nodup_append] at hnd
      exact fun hm ↦ hnd.2.2 w hm w (by simp) rfl
    have hc₁_verts : c₁.verts = pref ++ j :: suff := by
      rw [removeNodeFromPreCycle_verts, hverts,
        show pref ++ j :: w :: suff = (pref ++ [j]) ++ w :: suff by simp,
        List.erase_append_right (w :: suff) hw_not_pre, List.erase_cons_head]; simp
    obtain ⟨c', hc'v, hc't, hc'q⟩ :=
      removeSuffix_of_trieq pref hpref j suff c₁ hc₁_verts fun u hu ↦ hsuff u (by simp [hu])
    refine ⟨c', hc'v, hc't.trans ?_, le_trans ?_ hc'q⟩
    · rw [ElementaryCycle.travelTime_mk, ElementaryCycle.travelTime_mk]
      exact symmTravelTime_removeNodeFromPreCycle_le_of_three_le c w _ hlen_c _
    · rw [ElementaryCycle.le_critTime_iff]; intro u hu
      apply ElementaryCycle.critTime_le_of_mem q
      rw [ElementaryCycle.mem_nodes_mk] at hu ⊢; rw [hc₁_verts] at hu; rw [hverts]
      simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto

/-- **Preemptive return-to-start pruning (`main.tex` L600–603)**: if
`pathTravelTime t pref + t v j + t j s > min (pathCritTime q pref) (q j)`, no feasible cycle
extending `(pref, j)` can close back to `s` through `trieq` vertices. -/
theorem no_feasible_completion_of_preemptive_pruning [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} (ht_symm : ∀ u v, t u v = t v u) {q : V → ℝ} (pref : List V)
    (hpref : pref ≠ []) (j : V)
    (hprune : min (pathCritTime q pref hpref) (q j) <
      pathTravelTime t pref + t (pref.getLast hpref) j + t j (pref.head hpref))
    (suff : List V) (c : PreCycle G) (hverts : c.verts = pref ++ j :: suff)
    (hsuff : ∀ w ∈ suff, SatisfiesTriangleIneqAt G t w) :
    ¬ (ElementaryCycle.mk c).IsLengthFeasible t q := by
  intro hfeas
  obtain ⟨c', hc'v, hc't, hc'q⟩ := removeSuffix_of_trieq pref hpref j suff c hverts hsuff
  have hlen := travelTime_append_singleton_of_symm ht_symm c' pref hpref j hc'v
  have hcrit : (ElementaryCycle.mk c').critTime q = min (pathCritTime q pref hpref) (q j) := by
    apply le_antisymm
    · refine le_min (Finset.le_inf' _ _ fun v hv ↦ ElementaryCycle.critTime_le_of_mem q ?_)
        (ElementaryCycle.critTime_le_of_mem q ?_)
      · rw [ElementaryCycle.mem_nodes_mk, hc'v]; simp [List.mem_toFinset.mp hv]
      · rw [ElementaryCycle.mem_nodes_mk, hc'v]; simp
    · refine ElementaryCycle.le_critTime_iff.mpr fun v hv ↦ ?_
      rw [ElementaryCycle.mem_nodes_mk, hc'v, List.mem_append, List.mem_singleton] at hv
      exact hv.elim (fun h ↦ min_le_of_left_le (Finset.inf'_le _ (List.mem_toFinset.mpr h)))
        fun h ↦ h ▸ min_le_right _ _
  rw [ElementaryCycle.isLengthFeasible_iff] at hfeas; linarith

/-- Without `SatisfiesTriangleIneqAt` on intermediate suffix nodes, preemptive pruning can falsely
reject a feasible 3-cycle on `K_3` with positive symmetric travel times. -/
theorem exists_counterexample_preemptive_pruning_nonTrieq :
    ∃ (G : SimpleGraph (Fin 3)) (t : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ)
      (pref suff : List (Fin 3)) (hpref : pref ≠ []) (j : Fin 3) (c : PreCycle G),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 ≤ t u v) ∧ (∀ v, 0 < q v) ∧
      min (pathCritTime q pref hpref) (q j) <
        pathTravelTime t pref + t (pref.getLast hpref) j + t j (pref.head hpref) ∧
      c.verts = pref ++ j :: suff ∧ (ElementaryCycle.mk c).IsLengthFeasible t q := by
  let t : Fin 3 → Fin 3 → ℝ := fun u v ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 5 else 1
  let q : Fin 3 → ℝ := fun _ ↦ 7
  let c : PreCycle (⊤ : SimpleGraph (Fin 3)) :=
    ⟨[0, 1, 2], by simp, by decide, fun _ k ↦ by fin_cases k <;> decide⟩
  refine ⟨⊤, t, q, [0], [2], by simp, 1, c, fun u v ↦ by fin_cases u <;> fin_cases v <;> rfl,
    fun u v _ ↦ by fin_cases u <;> fin_cases v <;> norm_num [t], fun _ ↦ by norm_num,
    by norm_num [pathCritTime, pathTravelTime, q, t], rfl, ?_⟩
  rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_mk,
    symmTravelTime_eq_sum_zipWith t c (by decide), ElementaryCycle.critTime_def, Finset.inf'_const]
  norm_num [c, t]

/-- When direct return edge `{j, s}` is missing in `G`, preemptive pruning can falsely reject a
feasible 4-cycle through an intermediate node. -/
theorem exists_counterexample_preemptive_pruning_missingEdge :
    ∃ (G : SimpleGraph (Fin 4)) (t : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ)
      (pref suff : List (Fin 4)) (hpref : pref ≠ []) (j : Fin 4) (c : PreCycle G),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 ≤ t u v) ∧ (∀ v, 0 < q v) ∧
      ¬ G.Adj j (pref.head hpref) ∧
      min (pathCritTime q pref hpref) (q j) <
        pathTravelTime t pref + t (pref.getLast hpref) j + t j (pref.head hpref) ∧
      c.verts = pref ++ j :: suff ∧ (ElementaryCycle.mk c).IsLengthFeasible t q := by
  let adj4 : Fin 4 → Fin 4 → Bool
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 0 | 0, 3 => true | _, _ => false
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ adj4 u v = true
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [adj4]⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp [adj4] at h⟩ }
  let t : Fin 4 → Fin 4 → ℝ := fun u v ↦ if G.Adj u v then 1 else 10
  let q : Fin 4 → ℝ := fun _ ↦ 4
  let c : PreCycle G := ⟨[0, 1, 2, 3], by simp, by decide, fun _ k ↦ by
    fin_cases k <;> simp [G, adj4]⟩
  refine ⟨G, t, q, [0, 1], [3], by simp, 2, c, fun u v ↦ by simp only [t, G.adj_comm],
    fun u v huv ↦ by simp [t, huv], fun _ ↦ by norm_num, by simp [G, adj4], ?_, rfl, ?_⟩
  · have hcrit : pathCritTime q [0, 1] (by simp) = 4 := by
      rw [pathCritTime]; exact Finset.inf'_const _ _
    have hlast : ([0, 1] : List (Fin 4)).getLast (by simp) = 1 := rfl
    have hhead : ([0, 1] : List (Fin 4)).head (by simp) = 0 := rfl
    rw [hcrit, hlast, hhead]; simp only [q, pathTravelTime, t, G, adj4]; norm_num
  · rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_mk,
      symmTravelTime_eq_sum_zipWith t c (by decide), ElementaryCycle.critTime_def,
      Finset.inf'_const]
    simp only [c, t, G, adj4]; norm_num

end PreemptivePruning

/-! ### 5. Mixed Set-Covering / Set-Partitioning LP and Post-Processing Deduplication -/

section MixedCoverPartitionLP
variable {V : Type*}

/-- Inequality-form matrix for the mixed set-covering (`S_cov`) / set-partitioning LP. -/
def mixedCoverPartMatrix [DecidableEq V] (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ)
    (S_cov : Finset V) : Matrix (V ⊕ {i : V // i ∉ S_cov}) (FeasibleCycle G t q) ℝ :=
  Matrix.of fun r C ↦ match r with
    | .inl i => cycleIncidence i C.1
    | .inr i => -cycleIncidence i.1 C.1

@[simp, grind =] lemma mixedCoverPartMatrix_inl [DecidableEq V] (G : SimpleGraph V)
    (t : V → V → ℝ) (q : V → ℝ) (S_cov : Finset V) (i : V) (C : FeasibleCycle G t q) :
    mixedCoverPartMatrix G t q S_cov (.inl i) C = cycleIncidence i C.1 := by rfl

@[simp, grind =] lemma mixedCoverPartMatrix_inr [DecidableEq V] (G : SimpleGraph V)
    (t : V → V → ℝ) (q : V → ℝ) (S_cov : Finset V) (i : {i : V // i ∉ S_cov})
    (C : FeasibleCycle G t q) :
    mixedCoverPartMatrix G t q S_cov (.inr i) C = -cycleIncidence i.1 C.1 := by rfl

/-- Right-hand side vector for `mixedCoverPartMatrix S_cov` (`1` on `.inl`, `-1` on `.inr`). -/
def mixedCoverPartRHS (S_cov : Finset V) : (V ⊕ {i : V // i ∉ S_cov}) → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

@[simp, grind =] lemma mixedCoverPartRHS_inl (S_cov : Finset V) (i : V) :
    mixedCoverPartRHS S_cov (.inl i) = 1 := by rfl

@[simp, grind =] lemma mixedCoverPartRHS_inr (S_cov : Finset V) (i : {i : V // i ∉ S_cov}) :
    mixedCoverPartRHS S_cov (.inr i) = -1 := by rfl

/-- Primal feasibility for the mixed set-covering (`S_cov`) / set-partitioning LP. -/
def IsMixedCoverPartPrimalFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : V → V → ℝ) (q : V → ℝ) (S_cov : Finset V) (x : FeasibleCycle G t q → ℝ) : Prop :=
  (∀ C, 0 ≤ x C) ∧ (∀ i ∈ S_cov, 1 ≤ (mpMatrix G t q *ᵥ x) i) ∧
    (∀ i ∉ S_cov, (mpMatrix G t q *ᵥ x) i = 1)

@[simp, grind =] lemma isMixedCoverPartPrimalFeasible_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ} {S_cov : Finset V}
    {x : FeasibleCycle G t q → ℝ} :
    IsMixedCoverPartPrimalFeasible G t q S_cov x ↔ (∀ C, 0 ≤ x C) ∧
      (∀ i ∈ S_cov, 1 ≤ (mpMatrix G t q *ᵥ x) i) ∧
      (∀ i ∉ S_cov, (mpMatrix G t q *ᵥ x) i = 1) := by rfl

/-- Dual feasibility for the mixed LP (`0 ≤ π i` on `S_cov`, unrestricted off `S_cov`). -/
def IsMixedCoverPartDualFeasible [DecidableEq V] (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ)
    (S_cov : Finset V) (π : V → ℝ) : Prop :=
  (∀ i ∈ S_cov, 0 ≤ π i) ∧ ∀ C : FeasibleCycle G t q, 0 ≤ reducedCost π C.1

@[simp, grind =] lemma isMixedCoverPartDualFeasible_iff [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {S_cov : Finset V} {π : V → ℝ} :
    IsMixedCoverPartDualFeasible G t q S_cov π ↔
      (∀ i ∈ S_cov, 0 ≤ π i) ∧ ∀ C : FeasibleCycle G t q, 0 ≤ reducedCost π C.1 := by rfl

/-- Primal optimality for the mixed set-covering / set-partitioning LP. -/
def IsMixedCoverPartPrimalOptimal [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : V → V → ℝ) (q : V → ℝ) (S_cov : Finset V) (x : FeasibleCycle G t q → ℝ) : Prop :=
  IsMixedCoverPartPrimalFeasible G t q S_cov x ∧
    ∀ x', IsMixedCoverPartPrimalFeasible G t q S_cov x' →
      (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ x ≤ (fun _ ↦ 1) ⬝ᵥ x'

/-- Dual optimality for the mixed set-covering / set-partitioning LP. -/
def IsMixedCoverPartDualOptimal [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : V → V → ℝ) (q : V → ℝ) (S_cov : Finset V) (π : V → ℝ) : Prop :=
  IsMixedCoverPartDualFeasible G t q S_cov π ∧
    ∀ π', IsMixedCoverPartDualFeasible G t q S_cov π' → ∑ i : V, π' i ≤ ∑ i : V, π i

theorem isIneqPrimalFeasible_mixedCoverPartMatrix_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ} {S_cov : Finset V}
    {x : FeasibleCycle G t q → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible (mixedCoverPartMatrix G t q S_cov)
        (mixedCoverPartRHS S_cov) x ↔ IsMixedCoverPartPrimalFeasible G t q S_cov x := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isMixedCoverPartPrimalFeasible_iff]
  refine ⟨fun ⟨hrow, hx0⟩ ↦ ⟨hx0,
    fun i _ ↦ by simpa [Matrix.mulVec, dotProduct] using hrow (.inl i),
    fun i hi ↦ le_antisymm ?_ (by simpa [Matrix.mulVec, dotProduct] using hrow (.inl i))⟩, ?_⟩
  · have h := hrow (.inr ⟨i, hi⟩)
    simp only [Matrix.mulVec, dotProduct, mixedCoverPartMatrix_inr, neg_mul,
      Finset.sum_neg_distrib, mixedCoverPartRHS_inr] at h
    simpa [Matrix.mulVec, dotProduct] using neg_le_neg_iff.mp h
  · rintro ⟨hx0, hcov, hpart⟩; refine ⟨fun r ↦ ?_, hx0⟩
    rcases r with i | ⟨i, hi⟩
    · by_cases hiS : i ∈ S_cov
      · simpa [Matrix.mulVec, dotProduct] using hcov i hiS
      · simpa [Matrix.mulVec, dotProduct] using (hpart i hiS).ge
    · simp only [Matrix.mulVec, dotProduct, mixedCoverPartMatrix_inr, neg_mul,
        Finset.sum_neg_distrib, mixedCoverPartRHS_inr]
      exact neg_le_neg_iff.mpr (by simpa [Matrix.mulVec, dotProduct] using (hpart i hi).le)

private def mixedDualFromIneq [DecidableEq V] (S_cov : Finset V)
    (y : (V ⊕ {i : V // i ∉ S_cov}) → ℝ) : V → ℝ :=
  fun i ↦ if hi : i ∈ S_cov then y (.inl i) else y (.inl i) - y (.inr ⟨i, hi⟩)

private def ineqDualFromMixed [DecidableEq V] (S_cov : Finset V) (π : V → ℝ) :
    (V ⊕ {i : V // i ∉ S_cov}) → ℝ :=
  Sum.elim (fun i ↦ if i ∈ S_cov then π i else max (π i) 0) (fun i ↦ max (-π i.1) 0)

private lemma sum_subtype_notMem [Fintype V] [DecidableEq V] (S_cov : Finset V)
    (f : {i : V // i ∉ S_cov} → ℝ) :
    (∑ i : {i : V // i ∉ S_cov}, f i) = ∑ i : V, if hi : i ∈ S_cov then 0 else f ⟨i, hi⟩ := by
  let g : V → ℝ := fun i ↦ if hi : i ∈ S_cov then 0 else f ⟨i, hi⟩
  rw [show (∑ i : {i : V // i ∉ S_cov}, f i) = ∑ i : {i : V // i ∉ S_cov}, g i.1 from
      Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [g, hi],
    ← Finset.sum_subtype (Finset.univ.filter (· ∉ S_cov)) (by simp) g, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S_cov <;> simp [g, hi]

private lemma mixedCoverPartMatrix_transpose_mulVec [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ} (S_cov : Finset V)
    (y : (V ⊕ {i : V // i ∉ S_cov}) → ℝ) (C : FeasibleCycle G t q) :
    ((mixedCoverPartMatrix G t q S_cov)ᵀ *ᵥ y) C =
      ∑ i ∈ C.1.nodes, mixedDualFromIneq S_cov y i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    mixedCoverPartMatrix_inl, mixedCoverPartMatrix_inr, neg_mul, Finset.sum_neg_distrib]
  rw [sum_subtype_notMem S_cov (fun i ↦ cycleIncidence i.1 C.1 * y (.inr i)), ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib, ← sum_cycleIncidence_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : i ∈ S_cov <;> simp [mixedDualFromIneq, hi, mul_sub]

private lemma dotProduct_mixedCoverPartRHS_eq [Fintype V] [DecidableEq V]
    (S_cov : Finset V) (y : (V ⊕ {i : V // i ∉ S_cov}) → ℝ) :
    mixedCoverPartRHS S_cov ⬝ᵥ y = ∑ i : V, mixedDualFromIneq S_cov y i := by
  simp only [dotProduct, Fintype.sum_sum_type, mixedCoverPartRHS_inl, mixedCoverPartRHS_inr,
    one_mul, neg_one_mul, Finset.sum_neg_distrib]
  rw [sum_subtype_notMem S_cov (fun i ↦ y (.inr i)), ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S_cov <;> simp [mixedDualFromIneq, hi]

private lemma mixedDualFromIneq_ineqDualFromMixed [DecidableEq V] (S_cov : Finset V) (π : V → ℝ) :
    mixedDualFromIneq S_cov (ineqDualFromMixed S_cov π) = π := by
  ext i; by_cases hi : i ∈ S_cov <;>
    simp [mixedDualFromIneq, ineqDualFromMixed, hi, max_zero_sub_max_neg_zero_eq_self]

private lemma isIneqDualFeasible_ineqDualFromMixed [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {S_cov : Finset V} {π : V → ℝ}
    (hπ : IsMixedCoverPartDualFeasible G t q S_cov π) :
    LinearProgramming.IsIneqDualFeasible (mixedCoverPartMatrix G t q S_cov) (fun _ ↦ 1)
      (ineqDualFromMixed S_cov π) := by
  rw [LinearProgramming.isIneqDualFeasible_iff]
  refine ⟨fun C ↦ ?_, fun r ↦ ?_⟩
  · rw [mixedCoverPartMatrix_transpose_mulVec, mixedDualFromIneq_ineqDualFromMixed,
      ← sub_nonneg, ← reducedCost_apply]; exact hπ.2 C
  · rcases r with i | ⟨i, _⟩
    · by_cases hi : i ∈ S_cov <;> simp [ineqDualFromMixed, hi, hπ.1]
    · simp [ineqDualFromMixed]

/-- Every `(MP)`-feasible vector is feasible for the mixed cover/partition LP. -/
theorem isMixedCoverPartPrimalFeasible_of_isPrimalFeasible_mpMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ} (S_cov : Finset V)
    {x : FeasibleCycle G t q → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x) :
    IsMixedCoverPartPrimalFeasible G t q S_cov x :=
  ⟨hx.nonneg, fun i _ ↦ (congrFun hx.mulVec_eq i).ge, fun i _ ↦ congrFun hx.mulVec_eq i⟩

/-- Weak duality for the mixed cover/partition LP. -/
theorem mixedCoverPart_weak_duality [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {S_cov : Finset V} {x : FeasibleCycle G t q → ℝ} {π : V → ℝ}
    (hx : IsMixedCoverPartPrimalFeasible G t q S_cov x)
    (hπ : IsMixedCoverPartDualFeasible G t q S_cov π) :
    ∑ i : V, π i ≤ (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ x := by
  have hwd := LinearProgramming.ineq_weak_duality
    (isIneqPrimalFeasible_mixedCoverPartMatrix_iff.mpr hx) (isIneqDualFeasible_ineqDualFromMixed hπ)
  rwa [dotProduct_mixedCoverPartRHS_eq, mixedDualFromIneq_ineqDualFromMixed] at hwd

/-- **Strong duality for the mixed set-covering / set-partitioning LP**: derived via
`LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`, yielding optimal
primal `x` and dual `π` with equal objective and `0 ≤ π i` for all `i ∈ S_cov`. -/
theorem exists_mixedCoverPart_primal_dual_optimal [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : V → V → ℝ) (q : V → ℝ) (hq : ∀ i : V, 0 ≤ q i) (S_cov : Finset V) :
    ∃ (x : FeasibleCycle G t q → ℝ) (π : V → ℝ),
      IsMixedCoverPartPrimalOptimal G t q S_cov x ∧
        IsMixedCoverPartDualOptimal G t q S_cov π ∧
        (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ x = ∑ i : V, π i := by
  have hx0 : LinearProgramming.IsIneqPrimalFeasible (mixedCoverPartMatrix G t q S_cov)
      (mixedCoverPartRHS S_cov) (cyclePartitionIndicator (singletonCyclePartition G t q hq)) :=
    isIneqPrimalFeasible_mixedCoverPartMatrix_iff.mpr
      (isMixedCoverPartPrimalFeasible_of_isPrimalFeasible_mpMatrix S_cov
        (isSPBinaryFeasible_iff.mp (isSPBinaryFeasible_cyclePartitionIndicator
          (isCyclePartition_singletonCyclePartition G t q hq).1)).1)
  have hy0 : LinearProgramming.IsIneqDualFeasible (mixedCoverPartMatrix G t q S_cov)
      (fun _ ↦ 1) 0 := by
    rw [LinearProgramming.isIneqDualFeasible_iff]; exact ⟨fun _ ↦ by simp, fun _ ↦ le_rfl⟩
  obtain ⟨x, y, hxopt, hyopt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible ⟨_, hx0⟩ ⟨0, hy0⟩
  refine ⟨x, mixedDualFromIneq S_cov y,
    ⟨isIneqPrimalFeasible_mixedCoverPartMatrix_iff.mp hxopt.isIneqPrimalFeasible,
      fun x' hx' ↦ hxopt.le_dotProduct (isIneqPrimalFeasible_mixedCoverPartMatrix_iff.mpr hx')⟩,
    ⟨⟨fun i hi ↦ by simpa [mixedDualFromIneq, hi] using hyopt.isIneqDualFeasible.nonneg (.inl i),
      fun C ↦ by
        rw [reducedCost_apply, sub_nonneg, ← mixedCoverPartMatrix_transpose_mulVec]
        exact hyopt.isIneqDualFeasible.le C⟩, fun π' hπ' ↦ ?_⟩, ?_⟩
  · rw [← mixedDualFromIneq_ineqDualFromMixed S_cov π', ← dotProduct_mixedCoverPartRHS_eq,
      ← dotProduct_mixedCoverPartRHS_eq]
    exact hyopt.dotProduct_le (isIneqDualFeasible_ineqDualFromMixed hπ')
  · rw [← dotProduct_mixedCoverPartRHS_eq, hEq]

/-- Every `(MP)`-feasible vector has objective at least the mixed cover/partition LP optimum. -/
theorem mixedCoverPart_opt_le_mp_opt [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {S_cov : Finset V} {x_mix x_mp : FeasibleCycle G t q → ℝ}
    (hmix : IsMixedCoverPartPrimalOptimal G t q S_cov x_mix)
    (hmp : LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x_mp) :
    (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ x_mix ≤ (fun _ ↦ 1) ⬝ᵥ x_mp :=
  hmix.2 x_mp (isMixedCoverPartPrimalFeasible_of_isPrimalFeasible_mpMatrix S_cov hmp)

end MixedCoverPartitionLP

/-! ### 6. Post-Processing Deduplication (`recoverCyclePartition`) -/

section PostProcessing
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}

private lemma recoverCyclePartition_aux (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v) :
    ∀ (N : ℕ) (P : Finset (FeasibleCycle G t q)),
      (∑ C ∈ P, C.1.nodes.card) ≤ N → (∀ i : V, ∃ C ∈ P, i ∈ C.1.nodes) →
      (∀ i : V, ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → i ∈ C₁.1.nodes → i ∈ C₂.1.nodes →
        i ∈ trieqNodes G t) →
      ∃ P' : Finset (FeasibleCycle G t q), IsCyclePartition P' ∧ P'.card ≤ P.card := by
  intro N; induction N using Nat.strongRecOn with
  | ind N ih =>
    intro P hN hcov hdup
    by_cases hdisj : (P : Set (FeasibleCycle G t q)).PairwiseDisjoint (fun C ↦ C.1.nodes)
    · refine ⟨P, isCyclePartition_iff.mpr ⟨hdisj, ?_⟩, le_rfl⟩
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]; exact hcov i
    · simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, not_forall] at hdisj
      obtain ⟨C₁, hC₁, C₂, hC₂, hne, hnd⟩ := hdisj
      obtain ⟨i, hi₁, hi₂⟩ := Finset.not_disjoint_iff.mp hnd
      change i ∈ C₁.1.nodes at hi₁; change i ∈ C₂.1.nodes at hi₂
      have htri := mem_trieqNodes_iff.mp (hdup i C₁ hC₁ C₂ hC₂ hne hi₁ hi₂)
      have hsum_P : (∑ C ∈ P, C.1.nodes.card) =
          C₁.1.nodes.card + ∑ C ∈ P.erase C₁, C.1.nodes.card :=
        (Finset.add_sum_erase P (fun C ↦ C.1.nodes.card) hC₁).symm
      by_cases h2 : 2 ≤ C₁.1.nodes.card
      · let C₁' := removeNodeFromFeasibleCycle ht_nonneg C₁ i hi₁ h2 htri
        let P₁ := insert C₁' (P.erase C₁)
        have hC₁'n : C₁'.1.nodes = C₁.1.nodes.erase i := by
          rw [removeNodeFromFeasibleCycle_val, nodes_removeNode_eq_erase]
        have hP₁_sum : ∑ C ∈ P₁, C.1.nodes.card < ∑ C ∈ P, C.1.nodes.card := by
          dsimp only [P₁]
          by_cases hmem : C₁' ∈ P.erase C₁
          · rw [Finset.insert_eq_of_mem hmem, hsum_P]; omega
          · rw [Finset.sum_insert hmem, hsum_P, hC₁'n, Finset.card_erase_of_mem hi₁]; omega
        obtain ⟨P', hP'part, hP'card⟩ :=
          ih (∑ C ∈ P₁, C.1.nodes.card) (hP₁_sum.trans_le hN) P₁ le_rfl
            (fun v ↦ by
              obtain ⟨C, hCP, hvC⟩ := hcov v
              by_cases hCC₁ : C = C₁
              · subst hCC₁; by_cases hvi : v = i
                · exact ⟨C₂, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hC₂⟩),
                    hvi ▸ hi₂⟩
                · exact ⟨C₁', Finset.mem_insert_self _ _, hC₁'n ▸ Finset.mem_erase.mpr ⟨hvi, hvC⟩⟩
              · exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCC₁, hCP⟩), hvC⟩)
            (fun u A hAP B hBP hAB huA huB ↦ by
              rcases Finset.mem_insert.mp hAP with rfl | hAe <;>
                rcases Finset.mem_insert.mp hBP with rfl | hBe
              · exact absurd rfl hAB
              · exact hdup u C₁ hC₁ B (Finset.erase_subset _ _ hBe)
                  (Finset.ne_of_mem_erase hBe).symm
                  (Finset.erase_subset i C₁.1.nodes (hC₁'n ▸ huA)) huB
              · exact hdup u A (Finset.erase_subset _ _ hAe) C₁ hC₁ (Finset.ne_of_mem_erase hAe)
                  huA (Finset.erase_subset i C₁.1.nodes (hC₁'n ▸ huB))
              · exact hdup u A (Finset.erase_subset _ _ hAe) B (Finset.erase_subset _ _ hBe)
                  hAB huA huB)
        exact ⟨P', hP'part, hP'card.trans
          ((Finset.card_insert_le _ _).trans_eq (Finset.card_erase_add_one hC₁))⟩
      · have hcard1 : C₁.1.nodes.card = 1 := by have := C₁.1.one_le_card_nodes; omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
        have hC₁_eq : C₁.1.nodes = {i} := by
          have hiu : i = u := by rw [hu, Finset.mem_singleton] at hi₁; exact hi₁
          rw [hu, hiu]
        obtain ⟨P', hP'part, hP'card⟩ :=
          ih (∑ C ∈ P.erase C₁, C.1.nodes.card) (by rw [hsum_P, hcard1] at hN; omega)
            (P.erase C₁) le_rfl
            (fun v ↦ by
              obtain ⟨C, hCP, hvC⟩ := hcov v
              by_cases hCC₁ : C = C₁
              · subst hCC₁; rw [hC₁_eq, Finset.mem_singleton] at hvC; subst hvC
                exact ⟨C₂, Finset.mem_erase.mpr ⟨hne.symm, hC₂⟩, hi₂⟩
              · exact ⟨C, Finset.mem_erase.mpr ⟨hCC₁, hCP⟩, hvC⟩)
            (fun u A hAP B hBP ↦
              hdup u A (Finset.erase_subset _ _ hAP) B (Finset.erase_subset _ _ hBP))
        exact ⟨P', hP'part, hP'card.trans Finset.card_erase_le⟩

/-- **Post-processing deduplication theorem (`main.tex` L605–608)**: given any covering family
`P : Finset (FeasibleCycle G t q)` whose shared nodes lie in `trieqNodes G t`, iterative
shortcutting yields a valid `IsCyclePartition P'` with `P'.card ≤ P.card`. -/
theorem recoverCyclePartition (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v)
    (P : Finset (FeasibleCycle G t q)) (hcov : ∀ i : V, ∃ C ∈ P, i ∈ C.1.nodes)
    (hdup : ∀ i : V, ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → i ∈ C₁.1.nodes → i ∈ C₂.1.nodes →
      i ∈ trieqNodes G t) :
    ∃ P' : Finset (FeasibleCycle G t q), IsCyclePartition P' ∧ P'.card ≤ P.card :=
  recoverCyclePartition_aux ht_nonneg (∑ C ∈ P, C.1.nodes.card) P le_rfl hcov hdup

/-- If `P` has minimum cardinality among covering families and shared nodes lie in `trieqNodes G t`,
the recovered partition `P'` has `P'.card = P.card` and is optimal for `(SP)`. -/
theorem recoverCyclePartition_optimal_of_cover_optimal (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v)
    (P : Finset (FeasibleCycle G t q)) (hcov : ∀ i : V, ∃ C ∈ P, i ∈ C.1.nodes)
    (hdup : ∀ i : V, ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → i ∈ C₁.1.nodes → i ∈ C₂.1.nodes →
      i ∈ trieqNodes G t)
    (hopt : ∀ Q : Finset (FeasibleCycle G t q), (∀ i : V, ∃ C ∈ Q, i ∈ C.1.nodes) →
      P.card ≤ Q.card) :
    ∃ P' : Finset (FeasibleCycle G t q), IsCyclePartition P' ∧ P'.card = P.card ∧
      ∀ Q : Finset (FeasibleCycle G t q), IsCyclePartition Q → P'.card ≤ Q.card := by
  obtain ⟨P', hP'part, hP'le⟩ := recoverCyclePartition ht_nonneg P hcov hdup
  have hP'eq : P'.card = P.card := le_antisymm hP'le (hopt P' fun i ↦ by
    obtain ⟨C, ⟨hC, hi⟩, _⟩ := isCyclePartition_iff_existsUnique.mp hP'part i; exact ⟨C, hC, hi⟩)
  refine ⟨P', hP'part, hP'eq, fun Q hQ ↦ hP'eq ▸ hopt Q fun i ↦ ?_⟩
  obtain ⟨C, ⟨hCQ, hiC⟩, _⟩ := isCyclePartition_iff_existsUnique.mp hQ i; exact ⟨C, hCQ, hiC⟩

/-- Post-processing applied directly to any integer mixed cover/partition feasible family `P`
when `S_cov ⊆ trieqNodes G t`. -/
theorem recoverCyclePartition_of_mixedCoverPartPrimalFeasible
    (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v) {S_cov : Finset V} (hS : S_cov ⊆ trieqNodes G t)
    {P : Finset (FeasibleCycle G t q)}
    (hfeas : IsMixedCoverPartPrimalFeasible G t q S_cov (cyclePartitionIndicator P)) :
    ∃ P' : Finset (FeasibleCycle G t q), IsCyclePartition P' ∧ P'.card ≤ P.card := by
  have hmul : ∀ i : V, (mpMatrix G t q *ᵥ cyclePartitionIndicator P) i =
      ((P.filter fun C ↦ i ∈ C.1.nodes).card : ℝ) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, mpMatrix_apply, cycleIncidence_apply,
      cyclePartitionIndicator_apply]
    rw [← Finset.sum_subset (Finset.subset_univ P) (fun C _ hC ↦ by simp [hC]),
      show (∑ C ∈ P, (if i ∈ C.1.nodes then (1 : ℝ) else 0) * (if C ∈ P then 1 else 0)) =
        ∑ C ∈ P, if i ∈ C.1.nodes then (1 : ℝ) else 0 from
        Finset.sum_congr rfl fun C hC ↦ by simp [hC], Finset.sum_boole]
  refine recoverCyclePartition ht_nonneg P (fun i ↦ ?_) fun i C₁ hC₁ C₂ hC₂ hne hi₁ hi₂ ↦ ?_
  · have hge : (1 : ℝ) ≤ ((P.filter fun C ↦ i ∈ C.1.nodes).card : ℝ) := by
      rw [← hmul i]; by_cases hi : i ∈ S_cov <;> [exact hfeas.2.1 i hi; exact (hfeas.2.2 i hi).ge]
    have hpos : 0 < (P.filter fun C ↦ i ∈ C.1.nodes).card := by
      have : 1 ≤ (P.filter fun C ↦ i ∈ C.1.nodes).card := by exact_mod_cast hge
      omega
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
    exact ⟨C, (Finset.mem_filter.mp hC).1, (Finset.mem_filter.mp hC).2⟩
  · by_contra hnot
    have heq1 : (P.filter fun C ↦ i ∈ C.1.nodes).card = 1 := by
      exact_mod_cast (hmul i).symm.trans (hfeas.2.2 i fun h ↦ hnot (hS h))
    exact hne (Finset.card_le_one.mp heq1.le C₁ (Finset.mem_filter.mpr ⟨hC₁, hi₁⟩)
      C₂ (Finset.mem_filter.mpr ⟨hC₂, hi₂⟩))

end PostProcessing

end Papers.arxiv_2607_15837
