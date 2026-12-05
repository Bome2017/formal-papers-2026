module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayman Badawi, "On the $m$-graph of a finite
   Abelian Group", arXiv:2601.10830, https://arxiv.org/abs/2601.10830. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10830.CyclicDiameter

/-!
# Tree Realizations and Non-Realizability for Cyclic $m$-Graphs

Formalization of Theorems `\label{Tree1}`, and `\label{Tree2}`, with repaired
statements and concrete counterexamples to the unguarded source formulations, from Ayman Badawi,
*On the $m$-graph of a finite Abelian Group* (`arXiv:2601.10830`).

## Main declarations

* `SimpleGraph.isTree_iso_mGraph_of_degree_eq`: repaired `\label{Tree1}` characterizing trees
  with root `v₀` of degree `d ≥ 1` having no leaf neighbor and `d` vertices of degree `d + 2` as
  `(d + 1)-G(ZMod ((d + 1) ^ 2))`, with diameter `2` (`d = 1`) or `4` (`d ≠ 1`).
* `SimpleGraph.tree1CounterexampleMap`, `SimpleGraph.tree1CounterexampleMap_def`,
  `SimpleGraph.tree1_counterexample_fin_16`: `16`-vertex tree refuting the literal `\label{Tree1}`
  hypothesis that `v₀` is merely "not adjacent to every vertex of degree `1`".
* `SimpleGraph.not_exists_iso_mGraph_zero_of_degree_two_pow_sub_one`: rooted repair of
  `\label{NoTree}` ruling out cyclic $m$-graph isomorphisms sending `v₀` to `0`.
* `SimpleGraph.not_exists_iso_mGraph_of_three_le_of_no_deg_sub_three`: unrooted repair of
  `\label{NoTree}` for `3 ≤ d` when no vertex has degree `2 ^ d - 3`.
* `ZMod.noTree_counterexample_d1_zmod_6`, `ZMod.noTree_counterexample_d3_zmod_24`: unrooted
  counterexamples to `\label{NoTree}` on `ZMod 6` (`d = 1, b = 3`) and `ZMod 24` (`d = 3, b = 3`).
* `SimpleGraph.isTree_iso_mGraph_two_mul_sq`: repaired `\label{Tree2}` characterizing trees with
  even `k ≥ 4`, root `v₀` of degree `k - 1` adjacent only to degree-`k + 1` vertices, `2k - 1`
  vertices of degree `k + 1`, and a neighbor `a` of `v₀` adjacent to `k` other degree-`k + 1`
  vertices as `k-G(ZMod (2 * k ^ 2))` of diameter `5`.
* `SimpleGraph.tree2CounterexampleMap`, `SimpleGraph.tree2CounterexampleMap_def`,
  `SimpleGraph.tree2_counterexample_fin_32`: `32`-vertex tree refuting the literal `\label{Tree2}`
  statement when `a ∈ F` with `k` neighbors in `F` is not adjacent to `v₀`.

## Source correspondence

* `Badawi_m_graph_finite_abelian_group.tex`:
  * `\label{Tree1}`: `SimpleGraph.isTree_iso_mGraph_of_degree_eq`.
  * `\label{NoTree}`: `SimpleGraph.not_exists_iso_mGraph_zero_of_degree_two_pow_sub_one`,
    `SimpleGraph.not_exists_iso_mGraph_of_three_le_of_no_deg_sub_three`.
  * `\label{Tree2}`: `SimpleGraph.isTree_iso_mGraph_two_mul_sq`.

## Formalization notes

* `\label{Tree1}` assumes $v_0$ is "not adjacent to every vertex of degree $1$"; the proof needs
  $v_0$ to have no neighbor of degree $1$. Otherwise (`d = 3`), a `16`-vertex tree has `diam ≥ 5`
  and is not isomorphic to `4-G(ZMod 16)` (`SimpleGraph.tree1_counterexample_fin_16`).
* `\label{NoTree}` implicitly assumes an isomorphism maps $v_0 \mapsto 0$; without fixing
  $v_0 \mapsto 0$ or excluding degree $2^d - 3$ (`3 ≤ d`), it fails at `d = 1, b = 3` via
  `6-G(ZMod 6)` and at `d = 3, b = 3` via `6-G(ZMod 24)`. Both repairs hold without `Odd d`.
* `\label{Tree2}` omits `T.Adj v₀ a` for the vertex `a ∈ F` with `k` neighbors in `F`; without it
  (`k = 4`), a `32`-vertex tree has `diam ≥ 6` (`SimpleGraph.tree2_counterexample_fin_32`).
-/

@[expose] public section

namespace Papers.arxiv_2601_10830

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### Shared tree-structure and `ZMod` helper lemmas -/

private lemma not_adj_of_adj_adj_isAcyclic {V : Type*} {T : SimpleGraph V}
    (hacyc : T.IsAcyclic) {r u v : V} (hru : T.Adj r u) (hrv : T.Adj r v) : ¬ T.Adj u v := by
  intro huv
  let p : T.Walk r u := Walk.cons hru Walk.nil
  let q : T.Walk r u := Walk.cons hrv (Walk.cons huv.symm Walk.nil)
  have hp : p.IsPath := Walk.IsPath.nil.cons (by simp [hru.ne])
  have hq : q.IsPath :=
    (Walk.IsPath.nil.cons (by simp [huv.ne.symm])).cons (by simp [hrv.ne, hru.ne])
  have hlen := congrArg Walk.length
    (Subtype.ext_iff.mp ((hacyc.subsingleton_path r u).elim ⟨p, hp⟩ ⟨q, hq⟩))
  simp [p, q] at hlen

private lemma not_adj_path_four_isAcyclic {V : Type*} {T : SimpleGraph V}
    (hacyc : T.IsAcyclic) {v₀ a b c : V} (hv₀a : T.Adj v₀ a) (hv₀b : T.Adj v₀ b)
    (hac : T.Adj a c) (hvc : v₀ ≠ c) (hab : a ≠ b) : ¬ T.Adj c b := by
  intro hcb
  let p : T.Walk v₀ b := Walk.cons hv₀b Walk.nil
  let q : T.Walk v₀ b := Walk.cons hv₀a (Walk.cons hac (Walk.cons hcb Walk.nil))
  have hp : p.IsPath := Walk.IsPath.nil.cons (by simp [hv₀b.ne])
  have hq : q.IsPath := ((Walk.IsPath.nil.cons (by simp [hcb.ne])).cons
    (by simp [hac.ne, hab])).cons (by simp [hv₀a.ne, hvc, hv₀b.ne])
  have hlen := congrArg Walk.length
    (Subtype.ext_iff.mp ((hacyc.subsingleton_path v₀ b).elim ⟨p, hp⟩ ⟨q, hq⟩))
  simp [p, q] at hlen

private lemma not_adj_of_degree_eq_one_of_three_le_card {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hconn : T.Connected)
    (hcard : 3 ≤ Fintype.card V) {x y : V} (hx : T.degree x = 1) (hy : T.degree y = 1) :
    ¬ T.Adj x y := by
  classical
  intro hadj
  obtain ⟨_, _, hx_uniq⟩ := (T.degree_eq_one_iff_existsUnique_adj).mp hx
  obtain ⟨_, _, hy_uniq⟩ := (T.degree_eq_one_iff_existsUnique_adj).mp hy
  have hcov : ∀ w : V, w = x ∨ w = y := fun w ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_isPath x w
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ b _ hxb q =>
      have hby : b = y := (hx_uniq b hxb).trans (hx_uniq y hadj).symm
      subst hby
      cases q with
      | nil => exact Or.inr rfl
      | @cons _ c _ hbc r =>
        have hcx : c = x := (hy_uniq c hbc).trans (hy_uniq x hadj.symm).symm
        subst hcx
        exact False.elim (((Walk.cons_isPath_iff hxb (Walk.cons hbc r)).mp hp).2
          (List.mem_cons_of_mem b r.start_mem_support))
  have hsub : (Finset.univ : Finset V) ⊆ {x, y} := fun w _ ↦ by
    rcases hcov w with rfl | rfl <;> simp
  have hle : Fintype.card V ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

private lemma card_filter_dvd_val {m n q : ℕ} [NeZero n] (hm_pos : 0 < m)
    (hn_eq : n = q * m) :
    (Finset.univ.filter fun a : ZMod n ↦ m ∣ a.val).card = q := by
  rw [← Fintype.card_fin q, ← Finset.card_univ]
  refine Finset.card_bij (fun a _ ↦ (⟨a.val / m, by
    rw [Nat.div_lt_iff_lt_mul hm_pos, ← hn_eq]; exact a.val_lt⟩ : Fin q))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    have hval : a₁.val / m = a₂.val / m := congrArg Fin.val heq
    exact _root_.ZMod.val_injective n (by
      rw [← Nat.div_mul_cancel ha₁, ← Nat.div_mul_cancel ha₂, hval])
  · intro i _
    have hlt : i.1 * m < n := by rw [hn_eq]; exact Nat.mul_lt_mul_of_pos_right i.2 hm_pos
    have hval : (((i.1 * m : ℕ) : ZMod n)).val = i.1 * m := by
      rw [_root_.ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    refine ⟨(((i.1 * m : ℕ) : ZMod n)), ?_, by
      ext; dsimp only; rw [hval, Nat.mul_div_cancel _ hm_pos]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval]
    exact dvd_mul_left m i.1

private lemma card_filter_mul_eq_of_dvd {m n : ℕ} [NeZero n] (hn_pos : 0 < n) (hm_dvd : m ∣ n)
    {a : ZMod n} (ha : m ∣ a.val) :
    (Finset.univ.filter fun x : ZMod n ↦ (m : ZMod n) * x = a).card = m := by
  have hgcd : Nat.gcd m n = m := Nat.gcd_eq_left hm_dvd
  have hc := ZMod.natCard_mul_eq (m := m) hn_pos (a := a) (by rwa [hgcd])
  rwa [hgcd, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc

private lemma sigma_subtype_ext {α β : Type*} (p : α → Finset β) {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ : p a₁} {b₂ : p a₂} (hb : (b₁ : β) = (b₂ : β)) :
    (⟨a₁, b₁⟩ : Σ a : α, p a) = ⟨a₂, b₂⟩ := by
  subst ha; congr 1; exact Subtype.ext hb

private lemma iso_ncard_neighborSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : V) : (H.neighborSet (e x)).ncard = (G.neighborSet x).ncard := by
  have hset : H.neighborSet (e x) = e '' G.neighborSet x := by
    ext y
    simp only [mem_neighborSet, Set.mem_image]
    exact ⟨fun hadj ↦ ⟨e.symm y, e.map_rel_iff.mp (by simpa using hadj), e.apply_symm_apply y⟩,
      fun ⟨z, hz, hy⟩ ↦ hy ▸ e.map_rel_iff.mpr hz⟩
  rw [hset, Set.ncard_image_of_injective _ e.injective]

/-! ### First tree-realization theorem and counterexample -/

private def tree1CanonAdj {α : Type*} {β : α → Type*} :
    (Unit ⊕ α ⊕ (Σ a : α, β a)) → (Unit ⊕ α ⊕ (Σ a : α, β a)) → Prop
  | Sum.inl (), Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inl _), Sum.inl () => True
  | Sum.inr (Sum.inl a₁), Sum.inr (Sum.inr ⟨a₂, _⟩) => a₁ = a₂
  | Sum.inr (Sum.inr ⟨a₁, _⟩), Sum.inr (Sum.inl a₂) => a₁ = a₂
  | _, _ => False

private lemma tree1CanonAdj_symm {α : Type*} {β : α → Type*}
    (x y : Unit ⊕ α ⊕ (Σ a : α, β a)) : tree1CanonAdj x y ↔ tree1CanonAdj y x := by
  rcases x with _ | a₁ | ⟨a₁, b₁⟩ <;> rcases y with _ | a₂ | ⟨a₂, b₂⟩ <;>
    simp [tree1CanonAdj, eq_comm]

private def tree1CanonGraph (α : Type*) (β : α → Type*) :
    SimpleGraph (Unit ⊕ α ⊕ (Σ a : α, β a)) where
  Adj := tree1CanonAdj
  symm := ⟨fun _ _ h ↦ (tree1CanonAdj_symm _ _).mp h⟩
  loopless := ⟨fun x h ↦ by rcases x with _ | _ | ⟨_, _⟩ <;> simp [tree1CanonAdj] at h⟩

private def tree1CanonIso {α₁ α₂ : Type*} {β₁ : α₁ → Type*} {β₂ : α₂ → Type*}
    (eα : α₁ ≃ α₂) (eβ : ∀ a, β₁ a ≃ β₂ (eα a)) :
    tree1CanonGraph α₁ β₁ ≃g tree1CanonGraph α₂ β₂ where
  toEquiv := Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr eα (Equiv.sigmaCongr eα eβ))
  map_rel_iff' := by
    intro x y
    have hfst : ∀ (a : α₁) (b : β₁ a), (Equiv.sigmaCongr eα eβ ⟨a, b⟩).1 = eα a := fun _ _ ↦ rfl
    rcases x with _ | a₁ | ⟨a₁, b₁⟩ <;> rcases y with _ | a₂ | ⟨a₂, b₂⟩ <;>
      simp [tree1CanonGraph, tree1CanonAdj, Equiv.sumCongr_apply, hfst]

private lemma tree1_structure {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d) {v₀ : V} (hv₀ : T.degree v₀ = d)
    (hno_leaf : ∀ u, T.Adj v₀ u → T.degree u ≠ 1)
    (hF : (Finset.univ.filter fun v : V ↦ T.degree v = d + 2).card = d)
    (hother : ∀ v : V, v ≠ v₀ → T.degree v ≠ d + 2 → T.degree v = 1) :
    let F := Finset.univ.filter fun v : V ↦ T.degree v = d + 2
    v₀ ∉ F ∧ T.neighborFinset v₀ = F ∧
      (∀ f₁ ∈ F, ∀ f₂ ∈ F, ¬ T.Adj f₁ f₂) ∧ 3 ≤ Fintype.card V ∧
      (∀ u ∉ insert v₀ F, T.degree u = 1 ∧ ∃! f, f ∈ F ∧ T.Adj f u) ∧
      (∀ f ∈ F, ((T.neighborFinset f).erase v₀).card = d + 1) ∧
      Fintype.card V = (d + 1) ^ 2 := by
  let F : Finset V := Finset.univ.filter fun v : V ↦ T.degree v = d + 2
  change F.card = d at hF
  have hv₀_not_F : v₀ ∉ F := by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hnbr_v₀ : T.neighborFinset v₀ = F := Finset.eq_of_subset_of_card_le (fun u hu ↦ by
    rw [mem_neighborFinset] at hu
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hne
    exact hno_leaf u hu (hother u hu.ne.symm hne)) (by rw [card_neighborFinset_eq_degree, hv₀, hF])
  have hF_indep : ∀ f₁ ∈ F, ∀ f₂ ∈ F, ¬ T.Adj f₁ f₂ := fun f₁ hf₁ f₂ hf₂ ↦ by
    rw [← hnbr_v₀, mem_neighborFinset] at hf₁ hf₂
    exact not_adj_of_adj_adj_isAcyclic hT.isAcyclic hf₁ hf₂
  have hcard_ge : 3 ≤ Fintype.card V := by
    obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    have hcard_ins : (insert f₀ (T.neighborFinset f₀)).card = d + 3 := by
      rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]),
        card_neighborFinset_eq_degree, (Finset.mem_filter.mp hf₀).2]
    have hle := Finset.card_le_card (Finset.subset_univ (insert f₀ (T.neighborFinset f₀)))
    rw [hcard_ins, Finset.card_univ] at hle; omega
  have hleaf_nbr : ∀ u : V, u ∉ insert v₀ F →
      T.degree u = 1 ∧ ∃! f : V, f ∈ F ∧ T.Adj f u := fun u hu ↦ by
    simp only [Finset.mem_insert, not_or] at hu
    have hdeg_u : T.degree u = 1 := hother u hu.1 (fun heq ↦
      hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
    obtain ⟨w, hwu, hw_uniq⟩ := (T.degree_eq_one_iff_existsUnique_adj).mp hdeg_u
    have hw_ne_v₀ : w ≠ v₀ := fun hwv₀ ↦
      hu.2 (by rw [← hnbr_v₀, mem_neighborFinset, ← hwv₀]; exact hwu.symm)
    have hw_in_F : w ∈ F := by
      by_contra hwF
      exact not_adj_of_degree_eq_one_of_three_le_card hT.connected hcard_ge hdeg_u
        (hother w hw_ne_v₀ (fun heq ↦ hwF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))) hwu
    exact ⟨hdeg_u, w, ⟨hw_in_F, hwu.symm⟩, fun f ⟨_, hfu⟩ ↦ hw_uniq f hfu.symm⟩
  have hbiU : F.biUnion (fun f ↦ (T.neighborFinset f).erase v₀) = Finset.univ \ insert v₀ F := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_erase, mem_neighborFinset, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    exact ⟨fun ⟨f, hf, huv₀, hfu⟩ ↦ ⟨huv₀, fun huf ↦ hF_indep f hf u huf hfu⟩,
      fun hu ↦ let ⟨_, f, ⟨hf, hfu⟩, _⟩ := hleaf_nbr u (by simp [hu.1, hu.2])
        ⟨f, hf, hu.1, hfu⟩⟩
  have hdisj : (F : Set V).PairwiseDisjoint (fun f ↦ (T.neighborFinset f).erase v₀) :=
    fun f₁ hf₁ f₂ hf₂ hne ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
      rw [Finset.mem_erase, mem_neighborFinset] at hu₁ hu₂
      have hu_not : u ∉ insert v₀ F := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hu₁.1, fun huF ↦ hF_indep f₁ hf₁ u huF hu₁.2⟩
      obtain ⟨_, _, _, huniq⟩ := hleaf_nbr u hu_not
      exact hne ((huniq f₁ ⟨hf₁, hu₁.2⟩).trans (huniq f₂ ⟨hf₂, hu₂.2⟩).symm)
  have hcard_fiber : ∀ f ∈ F, ((T.neighborFinset f).erase v₀).card = d + 1 := fun f hf ↦ by
    have hv₀_mem : v₀ ∈ T.neighborFinset f := by
      rw [mem_neighborFinset, adj_comm, ← mem_neighborFinset, hnbr_v₀]; exact hf
    rw [Finset.card_erase_of_mem hv₀_mem, card_neighborFinset_eq_degree,
      (Finset.mem_filter.mp hf).2]; omega
  have hcard_sdiff : (Finset.univ \ insert v₀ F).card = d * (d + 1) := by
    rw [← hbiU, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_fiber,
      Finset.sum_const, smul_eq_mul, hF]
  have hcard_V : Fintype.card V = (d + 1) ^ 2 := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert v₀ F))
    rw [Finset.card_univ, Finset.card_insert_of_notMem hv₀_not_F, hF, hcard_sdiff] at hsum
    nlinarith
  exact ⟨hv₀_not_F, hnbr_v₀, hF_indep, hcard_ge, hleaf_nbr, hcard_fiber, hcard_V⟩

private noncomputable def tree1PartT {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d) {v₀ : V} (hv₀ : T.degree v₀ = d)
    (hno_leaf : ∀ u, T.Adj v₀ u → T.degree u ≠ 1)
    (hF : (Finset.univ.filter fun v : V ↦ T.degree v = d + 2).card = d)
    (hother : ∀ v : V, v ≠ v₀ → T.degree v ≠ d + 2 → T.degree v = 1) :
    let F := Finset.univ.filter fun v : V ↦ T.degree v = d + 2
    tree1CanonGraph (↥F) (fun f ↦ ↥((T.neighborFinset f.1).erase v₀)) ≃g T := by
  intro F
  obtain ⟨hv₀_not_F, hnbr_v₀, hF_indep, hcard_ge, hleaf_nbr, _, _⟩ :=
    tree1_structure hT hd hv₀ hno_leaf hF hother
  let leafNbr : ∀ u : V, u ∉ insert v₀ F → F := fun u hu ↦
    ⟨Classical.choose (hleaf_nbr u hu).2, (Classical.choose_spec (hleaf_nbr u hu).2).1.1⟩
  have hleafNbr_spec : ∀ (u : V) (hu : u ∉ insert v₀ F),
      T.Adj (leafNbr u hu).1 u ∧ u ∈ (T.neighborFinset (leafNbr u hu).1).erase v₀ := fun u hu ↦
    let hadj : T.Adj (leafNbr u hu).1 u := (Classical.choose_spec (hleaf_nbr u hu).2).1.2
    ⟨hadj, Finset.mem_erase.mpr ⟨fun heq ↦ hu (by simp [heq]), (mem_neighborFinset T _ _).mpr hadj⟩⟩
  have hT_leaf_not : ∀ (f : F) (u : (T.neighborFinset f.1).erase v₀), u.1 ∉ insert v₀ F :=
    fun f u ↦ by
      have hu := Finset.mem_erase.mp u.2
      simp only [Finset.mem_insert, not_or]
      exact ⟨hu.1, fun h ↦ hF_indep f.1 f.2 u.1 h ((mem_neighborFinset T _ _).mp hu.2)⟩
  let toPartT : V ≃ Unit ⊕ ↥F ⊕ (Σ f : ↥F, ↥((T.neighborFinset f.1).erase v₀)) :=
    { toFun := fun v ↦
        if hv0 : v = v₀ then Sum.inl ()
        else if hvF : v ∈ F then Sum.inr (Sum.inl ⟨v, hvF⟩)
        else Sum.inr (Sum.inr ⟨leafNbr v (by simp [hv0, hvF]),
          ⟨v, (hleafNbr_spec v (by simp [hv0, hvF])).2⟩⟩)
      invFun := fun s ↦ match s with
        | Sum.inl () => v₀ | Sum.inr (Sum.inl f) => f.1 | Sum.inr (Sum.inr ⟨_, u⟩) => u.1
      left_inv := fun v ↦ by
        by_cases hv0 : v = v₀
        · simp [hv0]
        · by_cases hvF : v ∈ F <;> simp [hv0, hvF]
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | f | ⟨f, u⟩
        · simp
        · have hne : f.1 ≠ v₀ := fun h ↦ hv₀_not_F (h ▸ f.2)
          simp [hne, f.2]
        · have hu_not := hT_leaf_not f u
          have hu_mem := Finset.mem_erase.mp u.2
          have hv0 : u.1 ≠ v₀ := hu_mem.1
          have hvF : u.1 ∉ F := fun h ↦ hu_not (Finset.mem_insert_of_mem h)
          have hu_not' : u.1 ∉ insert v₀ F := by simp [hv0, hvF]
          have huniq : leafNbr u.1 hu_not' = f := by
            obtain ⟨_, _, _, huniq⟩ := hleaf_nbr u.1 hu_not
            exact Subtype.ext ((huniq _ ⟨(leafNbr u.1 hu_not').2,
              (hleafNbr_spec u.1 hu_not').1⟩).trans
              (huniq f.1 ⟨f.2, (mem_neighborFinset T _ _).mp hu_mem.2⟩).symm)
          simp only [dite_eq_right_of_eq_false (eq_false hv0),
            dite_eq_right_of_eq_false (eq_false hvF), Sum.inr.injEq]
          exact sigma_subtype_ext (fun f : ↥F ↦ (T.neighborFinset f.1).erase v₀) huniq rfl }
  refine ⟨toPartT.symm, fun {s₁ s₂} ↦ ?_⟩
  have h01 : ∀ f : F, T.Adj v₀ f.1 ↔ True := fun f ↦
    iff_true_intro ((mem_neighborFinset T v₀ f.1).mp (hnbr_v₀ ▸ f.2))
  have h02 : ∀ (f : F) (u : (T.neighborFinset f.1).erase v₀), T.Adj v₀ u.1 ↔ False := fun f u ↦
    iff_false_intro fun hadj ↦ hT_leaf_not f u (Finset.mem_insert_of_mem
      (Eq.mp (congrArg (u.1 ∈ ·) hnbr_v₀) ((mem_neighborFinset T v₀ u.1).mpr hadj)))
  have h12 : ∀ (f₁ f₂ : F) (u₂ : (T.neighborFinset f₂.1).erase v₀),
      T.Adj f₁.1 u₂.1 ↔ f₁ = f₂ := fun f₁ f₂ u₂ ↦ by
    have hadj₂ : T.Adj f₂.1 u₂.1 := (mem_neighborFinset T _ _).mp (Finset.mem_erase.mp u₂.2).2
    refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ hadj₂⟩
    obtain ⟨_, _, _, huniq⟩ := hleaf_nbr u₂.1 (hT_leaf_not f₂ u₂)
    exact Subtype.ext ((huniq _ ⟨f₁.2, hadj⟩).trans (huniq _ ⟨f₂.2, hadj₂⟩).symm)
  rcases s₁ with ⟨⟩ | f₁ | ⟨f₁, u₁⟩ <;> rcases s₂ with ⟨⟩ | f₂ | ⟨f₂, u₂⟩ <;>
    simp only [toPartT, Equiv.coe_fn_symm_mk, tree1CanonGraph, tree1CanonAdj]
  · simp
  · exact h01 f₂
  · exact h02 f₂ u₂
  · rw [adj_comm]; exact h01 f₁
  · simp [hF_indep f₁.1 f₁.2 f₂.1 f₂.2]
  · exact h12 f₁ f₂ u₂
  · rw [adj_comm]; exact h02 f₁ u₁
  · rw [adj_comm, eq_comm]; exact h12 f₂ f₁ u₁
  · exact iff_false_intro (not_adj_of_degree_eq_one_of_three_le_card hT.connected hcard_ge
      (hleaf_nbr u₁.1 (hT_leaf_not f₁ u₁)).1 (hleaf_nbr u₂.1 (hT_leaf_not f₂ u₂)).1)

private noncomputable def tree1PartZ (d : ℕ) (hd : 1 ≤ d) :
    let m := d + 1
    let n := (d + 1) ^ 2
    let F_Z := Finset.univ.filter fun y : ZMod n ↦ y ≠ 0 ∧ m ∣ y.val
    let L_Z : ↥F_Z → Finset (ZMod n) := fun y ↦
      Finset.univ.filter fun x : ZMod n ↦ (m : ZMod n) * x = y.1
    tree1CanonGraph (↥F_Z) (fun y ↦ ↥(L_Z y)) ≃g AddGroup.mGraph (ZMod n) m := by
  intro m n F_Z L_Z
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := Nat.pow_pos hm_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hn_eq_mm : n = m * m := by simp [n, m, sq]
  have hm_dvd_n : m ∣ n := ⟨m, hn_eq_mm⟩
  have hmul_zero_iff : ∀ x : ZMod n, (m : ZMod n) * x = 0 ↔ m ∣ x.val := fun x ↦ by
    conv_lhs =>
      rw [← _root_.ZMod.natCast_zmod_val x, ← Nat.cast_mul, _root_.ZMod.natCast_eq_zero_iff]
    rw [congrArg (· ∣ m * x.val) hn_eq_mm]
    exact Nat.mul_dvd_mul_iff_left hm_pos
  have hmul_in_F_Z : ∀ x : ZMod n, ¬ m ∣ x.val → (m : ZMod n) * x ∈ F_Z := fun x hx ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hx ((hmul_zero_iff x).mp h0), ?_⟩
    rw [← ZMod.exists_nsmul_eq_iff_dvd_val_of_dvd hm_dvd_n]; exact ⟨x, by rw [nsmul_eq_mul]⟩
  have hL_Z_ndvd : ∀ (y : F_Z) {x : ZMod n}, x ∈ L_Z y → ¬ m ∣ x.val := fun y x hx hm_x ↦ by
    simp only [L_Z, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact (Finset.mem_filter.mp y.2).2.1 (hx.symm.trans ((hmul_zero_iff x).mpr hm_x))
  let toPartZ : ZMod n ≃ Unit ⊕ ↥F_Z ⊕ (Σ y : ↥F_Z, ↥(L_Z y)) :=
    { toFun := fun x ↦
        if hx0 : x = 0 then Sum.inl ()
        else if hxm : m ∣ x.val then
          Sum.inr (Sum.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hxm⟩⟩)
        else Sum.inr (Sum.inr ⟨⟨(m : ZMod n) * x, hmul_in_F_Z x hxm⟩,
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩)
      invFun := fun s ↦ match s with
        | Sum.inl () => 0 | Sum.inr (Sum.inl y) => y.1 | Sum.inr (Sum.inr ⟨_, x⟩) => x.1
      left_inv := fun x ↦ by
        by_cases hx0 : x = 0
        · simp [hx0]
        · by_cases hxm : m ∣ x.val <;> simp [hx0, hxm]
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | y | ⟨y, x⟩
        · simp
        · have hy := (Finset.mem_filter.mp y.2).2; simp [hy.1, hy.2]
        · have hx_ndvd : ¬ m ∣ x.1.val := hL_Z_ndvd y x.2
          have hx0 : x.1 ≠ 0 := fun h ↦ hx_ndvd (by simp [h])
          have hmul : (m : ZMod n) * x.1 = y.1 := (Finset.mem_filter.mp x.2).2
          simp only [dite_eq_right_of_eq_false (eq_false hx0),
            dite_eq_right_of_eq_false (eq_false hx_ndvd), Sum.inr.injEq]
          exact sigma_subtype_ext L_Z (Subtype.ext hmul) rfl }
  refine ⟨toPartZ.symm, fun {s₁ s₂} ↦ ?_⟩
  have h01 : ∀ z : F_Z, (AddGroup.mGraph (ZMod n) m).Adj 0 z.1 ↔ True := fun z ↦ by
    have hz := (Finset.mem_filter.mp z.2).2
    simp [nsmul_eq_mul, hmul_zero_iff, hz, hz.1.symm]
  have h02 : ∀ (z : F_Z) (w : L_Z z), (AddGroup.mGraph (ZMod n) m).Adj 0 w.1 ↔ False :=
    fun z w ↦ by simp [nsmul_eq_mul, hmul_zero_iff, hL_Z_ndvd z w.2]
  have h12 : ∀ (z₁ z₂ : F_Z) (w₂ : L_Z z₂),
      (AddGroup.mGraph (ZMod n) m).Adj z₁.1 w₂.1 ↔ z₁ = z₂ := fun z₁ z₂ w₂ ↦ by
    have hz₁ := (Finset.mem_filter.mp z₁.2).2
    have hw₂_ndvd : ¬ m ∣ w₂.1.val := hL_Z_ndvd z₂ w₂.2
    have hmul₂ : (m : ZMod n) * w₂.1 = z₂.1 := (Finset.mem_filter.mp w₂.2).2
    simp only [AddGroup.mGraph_adj, nsmul_eq_mul, (hmul_zero_iff z₁.1).mpr hz₁.2, hmul₂]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h0 ↦ absurd h0 (fun h' ↦ hw₂_ndvd (h' ▸ by simp)))
      (fun h ↦ Subtype.ext h.symm), by
        rintro rfl; exact ⟨fun h' ↦ hw₂_ndvd (h' ▸ hz₁.2), Or.inr rfl⟩⟩
  rcases s₁ with ⟨⟩ | y₁ | ⟨y₁, x₁⟩ <;> rcases s₂ with ⟨⟩ | y₂ | ⟨y₂, x₂⟩ <;>
    simp only [toPartZ, Equiv.coe_fn_symm_mk, tree1CanonGraph, tree1CanonAdj]
  · simp
  · exact h01 y₂
  · exact h02 y₂ x₂
  · rw [adj_comm]; exact h01 y₁
  · have hy₁ := (Finset.mem_filter.mp y₁.2).2
    have hy₂ := (Finset.mem_filter.mp y₂.2).2
    simp only [AddGroup.mGraph_adj, nsmul_eq_mul, (hmul_zero_iff y₁.1).mpr hy₁.2,
      (hmul_zero_iff y₂.1).mpr hy₂.2]
    exact iff_false_intro fun ⟨_, h⟩ ↦ h.elim (fun h0 ↦ hy₂.1 h0.symm) (fun h0 ↦ hy₁.1 h0.symm)
  · exact h12 y₁ y₂ x₂
  · rw [adj_comm]; exact h02 y₁ x₁
  · rw [adj_comm, eq_comm]; exact h12 y₂ y₁ x₁
  · have hmul₁ : (m : ZMod n) * x₁.1 = y₁.1 := (Finset.mem_filter.mp x₁.2).2
    have hmul₂ : (m : ZMod n) * x₂.1 = y₂.1 := (Finset.mem_filter.mp x₂.2).2
    simp only [AddGroup.mGraph_adj, nsmul_eq_mul, hmul₁, hmul₂]
    exact iff_false_intro fun ⟨_, h⟩ ↦ h.elim
      (fun h' ↦ hL_Z_ndvd y₂ x₂.2 (h' ▸ (Finset.mem_filter.mp y₁.2).2.2))
      (fun h' ↦ hL_Z_ndvd y₁ x₁.2 (h' ▸ (Finset.mem_filter.mp y₂.2).2.2))

private noncomputable def tree1Iso {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d) {v₀ : V}
    (hv₀ : T.degree v₀ = d) (hno_leaf : ∀ u, T.Adj v₀ u → T.degree u ≠ 1)
    (hF : (Finset.univ.filter fun v : V ↦ T.degree v = d + 2).card = d)
    (hother : ∀ v : V, v ≠ v₀ → T.degree v ≠ d + 2 → T.degree v = 1) :
    AddGroup.mGraph (ZMod ((d + 1) ^ 2)) (d + 1) ≃g T := by
  let F : Finset V := Finset.univ.filter fun v : V ↦ T.degree v = d + 2
  have hcard_fiber := (tree1_structure hT hd hv₀ hno_leaf hF hother).2.2.2.2.2.1
  change F.card = d at hF
  let m := d + 1; let n := (d + 1) ^ 2
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := Nat.pow_pos hm_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hn_eq_mm : n = m * m := by simp [n, m, sq]
  let F_Z : Finset (ZMod n) := Finset.univ.filter fun y : ZMod n ↦ y ≠ 0 ∧ m ∣ y.val
  have hF_Z_card : F_Z.card = d := by
    let S := Finset.univ.filter fun y : ZMod n ↦ m ∣ y.val
    have hS : S.card = m := card_filter_dvd_val hm_pos hn_eq_mm
    have hEq : F_Z = S.erase 0 := by ext y; simp [F_Z, S, Finset.mem_erase]
    rw [hEq, Finset.card_erase_of_mem (by simp [S]), hS]; omega
  let eF : ↥F_Z ≃ ↥F := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hF_Z_card, hF])
  let L_Z : ↥F_Z → Finset (ZMod n) := fun y ↦
    Finset.univ.filter fun x : ZMod n ↦ (m : ZMod n) * x = y.1
  have hL_Z_card : ∀ y : ↥F_Z, (L_Z y).card = d + 1 := fun y ↦
    card_filter_mul_eq_of_dvd hn_pos ⟨m, hn_eq_mm⟩ (Finset.mem_filter.mp y.2).2.2
  let eL : ∀ y : ↥F_Z, ↥(L_Z y) ≃ ↥((T.neighborFinset (eF y).1).erase v₀) := fun y ↦
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, hL_Z_card y, hcard_fiber (eF y).1 (eF y).2])
  exact (tree1PartZ d hd).symm.trans
    ((tree1CanonIso eF eL).trans (tree1PartT hT hd hv₀ hno_leaf hF hother))

/-- Let `T` be a finite tree with a vertex `v₀` of degree `d ≥ 1` such that `v₀` has no neighbor
of degree `1`, `T` has exactly `d` vertices of degree `d + 2`, and every vertex `v ≠ v₀` of
degree `≠ d + 2` has degree `1`. Then `Fintype.card V = (d + 1) ^ 2`,
`Nonempty (T ≃g (d + 1)-G(ZMod ((d + 1) ^ 2)))`, `T.diam = 2` if `d = 1`, and `T.diam = 4` if
`d ≠ 1`. -/
theorem isTree_iso_mGraph_of_degree_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d) {v₀ : V} (hv₀ : T.degree v₀ = d)
    (hno_leaf : ∀ u, T.Adj v₀ u → T.degree u ≠ 1)
    (hF : (Finset.univ.filter fun v : V ↦ T.degree v = d + 2).card = d)
    (hother : ∀ v : V, v ≠ v₀ → T.degree v ≠ d + 2 → T.degree v = 1) :
    Fintype.card V = (d + 1) ^ 2 ∧
      Nonempty (T ≃g AddGroup.mGraph (ZMod ((d + 1) ^ 2)) (d + 1)) ∧
      (d = 1 → T.diam = 2) ∧
      (d ≠ 1 → T.diam = 4) := by
  classical
  have hcard_V : Fintype.card V = (d + 1) ^ 2 :=
    (tree1_structure hT hd hv₀ hno_leaf hF hother).2.2.2.2.2.2
  let eIso := tree1Iso hT hd hv₀ hno_leaf hF hother
  refine ⟨hcard_V, ⟨eIso.symm⟩, ?_, ?_⟩
  · rintro rfl
    have hdiam_eq : T.diam = (AddGroup.mGraph (ZMod 4) 2).diam := SimpleGraph.Iso.diam_eq eIso
    have hprime : ∀ p : ℕ, p.Prime → p ∣ 4 → p ∣ 2 := fun p hp hp4 ↦
      hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by exact hp4)
    have hres := ZMod.diam_mGraph_of_gcd_eq_two (m := 2) (n := 4)
      (by decide) (by decide) hprime (by decide) (by decide)
    have hw : powNilIndex 4 (Nat.gcd 2 4) = 2 := by
      rw [show Nat.gcd 2 4 = 2 by decide, powNilIndex_eq_iff (by decide) (by decide)]; decide
    rw [hdiam_eq, hres.2.1, hw]
  · intro hd1
    have hprime : ∀ p : ℕ, p.Prime → p ∣ (d + 1) ^ 2 → p ∣ d + 1 := fun p hp hpn ↦
      hp.dvd_of_dvd_pow hpn
    have hgcd : Nat.gcd (d + 1) ((d + 1) ^ 2) = d + 1 :=
      Nat.gcd_eq_left (dvd_pow_self (d + 1) two_ne_zero)
    have hres := (ZMod.diam_mGraph_of_eq_gcd_pow (m := d + 1) (n := (d + 1) ^ 2) (w := 2)
      (by nlinarith) (by omega) hprime (by rw [hgcd]; omega) (by decide) (by rw [hgcd])).1
    rw [SimpleGraph.Iso.diam_eq eIso, hres]

/-- Explicit orbit map on `Fin 16` whose orbit tree has `0` of degree `3` (neighbors `1, 4, 5`),
a path `1 - 2 - 3` of three degree-`5` vertices, and twelve degree-`1` vertices. -/
def tree1CounterexampleMap (x : Fin 16) : Fin 16 :=
  if x.1 ≤ 1 then 0 else if x.1 ≤ 3 then ⟨x.1 - 1, by omega⟩
  else if x.1 ≤ 5 then 0 else if x.1 ≤ 8 then 1
  else if x.1 ≤ 11 then 2 else 3

/-- Definitional expansion of `SimpleGraph.tree1CounterexampleMap`. -/
lemma tree1CounterexampleMap_def (x : Fin 16) :
    tree1CounterexampleMap x =
      if x.1 ≤ 1 then 0 else if x.1 ≤ 3 then ⟨x.1 - 1, by omega⟩
      else if x.1 ≤ 5 then 0 else if x.1 ≤ 8 then 1
      else if x.1 ≤ 11 then 2 else 3 := rfl

/-- On `Fin 16`, `T := orbitGraph tree1CounterexampleMap` is a tree with `T.degree 0 = 3`,
`¬ ∀ u, T.degree u = 1 → T.Adj 0 u`, three vertices of degree `5`, and all other vertices of
degree `1`, yet `5 ≤ T.diam` (`T.diam ≠ 4`) and `IsEmpty (T ≃g 4-G(ZMod 16))`. -/
theorem tree1_counterexample_fin_16 :
    let T := orbitGraph tree1CounterexampleMap
    T.IsTree ∧
      Fintype.card (Fin 16) = (3 + 1) ^ 2 ∧
      T.degree 0 = 3 ∧
      (¬ ∀ u : Fin 16, T.degree u = 1 → T.Adj 0 u) ∧
      (Finset.univ.filter fun v : Fin 16 ↦ T.degree v = 3 + 2).card = 3 ∧
      (∀ v : Fin 16, v ≠ 0 → T.degree v ≠ 3 + 2 → T.degree v = 1) ∧
      5 ≤ T.diam ∧ T.diam ≠ 4 ∧
      IsEmpty (T ≃g AddGroup.mGraph (ZMod 16) 4) := by
  intro T
  have hT : T.IsTree := orbitGraph_isTree_of_forall_iterate tree1CounterexampleMap 0
    (fun x ↦ ⟨4, by fin_cases x <;> rfl⟩) rfl
  let p : T.Walk (4 : Fin 16) (12 : Fin 16) :=
    Walk.cons (v := 0) (by decide) (Walk.cons (v := 1) (by decide)
      (Walk.cons (v := 2) (by decide) (Walk.cons (v := 3) (by decide)
        (Walk.cons (v := 12) (by decide) Walk.nil))))
  have hp : p.IsPath := Walk.IsPath.mk' (by decide)
  have h5le : 5 ≤ T.diam := by
    simpa [p] using SimpleGraph.IsTree.isPath_length_le_diam hT hp
  have hiso_empty : IsEmpty (T ≃g AddGroup.mGraph (ZMod 16) 4) := ⟨fun e ↦ by
    have hprime : ∀ p : ℕ, p.Prime → p ∣ 16 → p ∣ 4 := fun q hq hq16 ↦
      hq.dvd_of_dvd_pow (show q ∣ 4 ^ 2 by exact hq16)
    have hdiam4 := (ZMod.diam_mGraph_of_eq_gcd_pow (m := 4) (n := 16) (w := 2)
      (by decide) (by decide) hprime (by decide) (by decide) (by decide)).1
    have heq := SimpleGraph.Iso.diam_eq e; omega⟩
  exact ⟨hT, by decide, by decide, by decide, by decide, by decide, h5le, by omega, hiso_empty⟩

/-! ### Non-realizability repairs and counterexamples -/

/-- If `T` is a finite tree with `Fintype.card V = 2 ^ d * b` (`1 ≤ d`, `Odd b`, `3 ≤ b`) and
`T.degree v₀ = 2 ^ d - 1`, then there is no isomorphism `e : T ≃g m-G(H)` (`m : ℕ`) to the
$m$-graph of a finite cyclic group `H` with `e v₀ = 0`. -/
theorem not_exists_iso_mGraph_zero_of_degree_two_pow_sub_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {d b : ℕ} (hd : 1 ≤ d)
    (hb_odd : Odd b) (hb3 : 3 ≤ b) (hcard : Fintype.card V = 2 ^ d * b) (v₀ : V)
    (hv₀ : T.degree v₀ = 2 ^ d - 1) (H : Type*) [AddCommGroup H] [Finite H] [IsAddCyclic H]
    (m : ℕ) :
    ¬ ∃ e : T ≃g AddGroup.mGraph H m, e v₀ = 0 := by
  rintro ⟨e, he0⟩
  have hncard_v₀ : (T.neighborSet v₀).ncard = 2 ^ d - 1 := by rw [T.ncard_neighborSet, hv₀]
  have : Fintype H := Fintype.ofFinite H
  classical
  have hcard_H : Fintype.card H = 2 ^ d * b := by
    rw [← hcard]; exact Fintype.card_congr e.symm.toEquiv
  have hcard_nat : Nat.card H = 2 ^ d * b := by rw [Nat.card_eq_fintype_card, hcard_H]
  have hconn : (AddGroup.mGraph H m).Connected := e.connected_iff.mp hT.connected
  have h2d : 2 ≤ 2 ^ d := calc
    2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have h1_H : 1 < Fintype.card H := by rw [hcard_H]; nlinarith
  have hdeg0 := AddGroup.degree_mGraph_zero_of_isAddCyclic (H := H) (m := m) h1_H
  have hdeg_eq : (AddGroup.mGraph H m).degree 0 = 2 ^ d - 1 := by
    rw [← (AddGroup.mGraph H m).ncard_neighborSet, ← he0, iso_ncard_neighborSet e v₀, hncard_v₀]
  have hgcd : Nat.gcd m (Fintype.card H) = 2 ^ d := by omega
  set p := b.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_b : p ∣ b := Nat.minFac_dvd b
  have hp_dvd_gcd : p ∣ Nat.gcd m (Nat.card H) :=
    (AddGroup.connected_mGraph_iff H m).mp hconn p hp_prime
      (hcard_nat ▸ hp_dvd_b.trans (dvd_mul_left b (2 ^ d)))
  rw [Nat.card_eq_fintype_card, hgcd] at hp_dvd_gcd
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp
    (hp_prime.dvd_of_dvd_pow hp_dvd_gcd)).resolve_left hp_prime.ne_one
  exact (Nat.not_even_iff_odd.mpr hb_odd) (even_iff_two_dvd.mpr (hp2 ▸ hp_dvd_b))

/-- If `T` is a finite tree with `Fintype.card V = 2 ^ d * b` (`3 ≤ d`, `Odd b`, `3 ≤ b`),
`T.degree v₀ = 2 ^ d - 1`, and no vertex of `T` has degree `2 ^ d - 3`, then `T` is not
isomorphic to `m-G(H)` for any finite cyclic group `H` and `m : ℕ`. -/
theorem not_exists_iso_mGraph_of_three_le_of_no_deg_sub_three {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {d b : ℕ} (hd : 3 ≤ d)
    (hb_odd : Odd b) (hb3 : 3 ≤ b) (hcard : Fintype.card V = 2 ^ d * b) (v₀ : V)
    (hv₀ : T.degree v₀ = 2 ^ d - 1) (hno : ∀ u : V, T.degree u ≠ 2 ^ d - 3)
    (H : Type*) [AddCommGroup H] [Finite H] [IsAddCyclic H] (m : ℕ) :
    IsEmpty (T ≃g AddGroup.mGraph H m) := by
  refine ⟨fun e ↦ ?_⟩
  by_cases he0 : e v₀ = 0
  · exact not_exists_iso_mGraph_zero_of_degree_two_pow_sub_one hT (by omega) hb_odd hb3 hcard
      v₀ hv₀ H m ⟨e, he0⟩
  · have hncard_v₀ : (T.neighborSet v₀).ncard = 2 ^ d - 1 := by rw [T.ncard_neighborSet, hv₀]
    have hncard_symm : (T.neighborSet (e.symm 0)).ncard = T.degree (e.symm 0) :=
      T.ncard_neighborSet (e.symm 0)
    have : Fintype H := Fintype.ofFinite H
    classical
    have hcard_H : Fintype.card H = 2 ^ d * b := by
      rw [← hcard]; exact Fintype.card_congr e.symm.toEquiv
    have hconn : (AddGroup.mGraph H m).Connected := e.connected_iff.mp hT.connected
    have h8 : 8 ≤ 2 ^ d := calc
      8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    have h1_H : 1 < Fintype.card H := by rw [hcard_H]; nlinarith
    have hdeg_ev₀ : (AddGroup.mGraph H m).degree (e v₀) = 2 ^ d - 1 := by
      rw [← (AddGroup.mGraph H m).ncard_neighborSet, iso_ncard_neighborSet e v₀, hncard_v₀]
    have hdeg_gt1 : (AddGroup.mGraph H m).degree (e v₀) ≠ 1 := by omega
    have hex : ∃ x : H, Nat.gcd m (Fintype.card H) • x = e v₀ := by
      by_contra hnot
      exact hdeg_gt1 (AddGroup.degree_mGraph_of_not_exists_nsmul (H := H) h1_H hconn hnot)
    have hdeg_succ := AddGroup.degree_mGraph_of_exists_nsmul (H := H) h1_H hconn he0 hex
    have hgcd : Nat.gcd m (Fintype.card H) = 2 ^ d - 2 := by omega
    have hdeg0 := AddGroup.degree_mGraph_zero_of_isAddCyclic (H := H) (m := m) h1_H
    have hdeg_u : T.degree (e.symm 0) = 2 ^ d - 3 := by
      have h1 := iso_ncard_neighborSet e (e.symm 0)
      rw [e.apply_symm_apply 0, (AddGroup.mGraph H m).ncard_neighborSet, hncard_symm] at h1
      rw [← h1, hdeg0, hgcd]; omega
    exact hno (e.symm 0) hdeg_u

end SimpleGraph

namespace ZMod

open _root_.ZMod

/-- On `ZMod 6`, `6-G(ZMod 6)` is a cyclic $6$-graph tree of order `6 = 2 ^ 1 * 3` (`Odd 1`,
`Odd 3`) in which `1 : ZMod 6` has degree `1 = 2 ^ 1 - 1`, witnessing a cyclic $m$-graph
realization (`m ≥ 2`). -/
theorem noTree_counterexample_d1_zmod_6 :
    (AddGroup.mGraph (ZMod 6) 6).IsTree ∧
      IsAddCyclic (ZMod 6) ∧
      Fintype.card (ZMod 6) = 2 ^ 1 * 3 ∧
      Odd 1 ∧ Odd 3 ∧
      (AddGroup.mGraph (ZMod 6) 6).degree (1 : ZMod 6) = 2 ^ 1 - 1 ∧
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (_ : IsAddCyclic H) (m : ℕ),
        2 ≤ m ∧ Nonempty (AddGroup.mGraph (ZMod 6) 6 ≃g AddGroup.mGraph H m) := by
  have htree := AddGroup.isTree_mGraph_of_connected
    (connected_mGraph_of_forall_prime_dvd (m := 6) (n := 6) fun _ _ h ↦ h)
  exact ⟨htree, inferInstance, by decide, ⟨0, rfl⟩, ⟨1, rfl⟩, by decide,
    ⟨ZMod 6, inferInstance, inferInstance, inferInstance, 6, by decide,
      ⟨_root_.SimpleGraph.Iso.refl⟩⟩⟩

/-- On `ZMod 24`, `6-G(ZMod 24)` is a cyclic $6$-graph tree of order `24 = 2 ^ 3 * 3` (`Odd 3`) in
which `6 : ZMod 24` has degree `7 = 2 ^ 3 - 1`, `0 : ZMod 24` has degree `5 = 2 ^ 3 - 3`,
witnessing a cyclic $m$-graph realization (`m ≥ 2`). -/
theorem noTree_counterexample_d3_zmod_24 :
    (AddGroup.mGraph (ZMod 24) 6).IsTree ∧
      IsAddCyclic (ZMod 24) ∧
      Fintype.card (ZMod 24) = 2 ^ 3 * 3 ∧
      Odd 3 ∧
      (AddGroup.mGraph (ZMod 24) 6).degree (6 : ZMod 24) = 2 ^ 3 - 1 ∧
      (AddGroup.mGraph (ZMod 24) 6).degree (0 : ZMod 24) = 2 ^ 3 - 3 ∧
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (_ : IsAddCyclic H) (m : ℕ),
        2 ≤ m ∧ Nonempty (AddGroup.mGraph (ZMod 24) 6 ≃g AddGroup.mGraph H m) := by
  have hprime : ∀ p : ℕ, p.Prime → p ∣ 24 → p ∣ 6 := fun p hp hp24 ↦ by
    have hle : p ≤ 24 := Nat.le_of_dvd (by decide) hp24
    interval_cases p <;> first | (exfalso; revert hp hp24; decide) | decide
  exact ⟨AddGroup.isTree_mGraph_of_connected (connected_mGraph_of_forall_prime_dvd hprime),
    inferInstance, by decide, ⟨1, rfl⟩, by decide, by decide,
    ⟨ZMod 24, inferInstance, inferInstance, inferInstance, 6, by decide,
      ⟨_root_.SimpleGraph.Iso.refl⟩⟩⟩

end ZMod

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### Second tree-realization theorem and counterexample -/

private def tree2CanonAdj {α : Type*} {β : α → Type*} (isA : α → Prop) :
    (Unit ⊕ Unit ⊕ α ⊕ (Σ a : α, β a)) → (Unit ⊕ Unit ⊕ α ⊕ (Σ a : α, β a)) → Prop
  | Sum.inl (), Sum.inr (Sum.inl ()) => True
  | Sum.inr (Sum.inl ()), Sum.inl () => True
  | Sum.inl (), Sum.inr (Sum.inr (Sum.inl b)) => isA b
  | Sum.inr (Sum.inr (Sum.inl b)), Sum.inl () => isA b
  | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr (Sum.inl b)) => ¬ isA b
  | Sum.inr (Sum.inr (Sum.inl b)), Sum.inr (Sum.inl ()) => ¬ isA b
  | Sum.inr (Sum.inr (Sum.inl b₁)), Sum.inr (Sum.inr (Sum.inr ⟨b₂, _⟩)) => b₁ = b₂
  | Sum.inr (Sum.inr (Sum.inr ⟨b₁, _⟩)), Sum.inr (Sum.inr (Sum.inl b₂)) => b₁ = b₂
  | _, _ => False

private lemma tree2CanonAdj_symm {α : Type*} {β : α → Type*} (isA : α → Prop)
    (x y : Unit ⊕ Unit ⊕ α ⊕ (Σ a : α, β a)) :
    tree2CanonAdj isA x y ↔ tree2CanonAdj isA y x := by
  rcases x with _ | _ | b₁ | ⟨b₁, l₁⟩ <;> rcases y with _ | _ | b₂ | ⟨b₂, l₂⟩ <;>
    simp [tree2CanonAdj, eq_comm]

private def tree2CanonGraph {α : Type*} (β : α → Type*) (isA : α → Prop) :
    SimpleGraph (Unit ⊕ Unit ⊕ α ⊕ (Σ a : α, β a)) where
  Adj := tree2CanonAdj isA
  symm := ⟨fun _ _ h ↦ (tree2CanonAdj_symm isA _ _).mp h⟩
  loopless := ⟨fun x h ↦ by rcases x with _ | _ | _ | ⟨_, _⟩ <;> simp [tree2CanonAdj] at h⟩

private def tree2CanonIso {α₁ α₂ : Type*} {β₁ : α₁ → Type*} {β₂ : α₂ → Type*}
    {isA₁ : α₁ → Prop} {isA₂ : α₂ → Prop} (eα : α₁ ≃ α₂)
    (heA : ∀ a, isA₂ (eα a) ↔ isA₁ a) (eβ : ∀ a, β₁ a ≃ β₂ (eα a)) :
    tree2CanonGraph β₁ isA₁ ≃g tree2CanonGraph β₂ isA₂ where
  toEquiv := Equiv.sumCongr (Equiv.refl Unit)
    (Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr eα (Equiv.sigmaCongr eα eβ)))
  map_rel_iff' := by
    intro x y
    have hfst : ∀ (a : α₁) (b : β₁ a), (Equiv.sigmaCongr eα eβ ⟨a, b⟩).1 = eα a := fun _ _ ↦ rfl
    rcases x with _ | _ | b₁ | ⟨b₁, l₁⟩ <;> rcases y with _ | _ | b₂ | ⟨b₂, l₂⟩ <;>
      simp [tree2CanonGraph, tree2CanonAdj, Equiv.sumCongr_apply, hfst, heA]

private lemma tree2_fiber_not_mem {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {v₀ a : V} (F A B : Finset V)
    (hA_def : A = (T.neighborFinset v₀).erase a) (hB_def : B = T.neighborFinset a ∩ F)
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = F.erase a)
    (hFa_indep : ∀ b ∈ F.erase a, ∀ c ∈ F.erase a, ¬ T.Adj b c)
    {b u : V} (hb : b ∈ F.erase a) (hup : u ≠ if b ∈ A then v₀ else a) (hbu : T.Adj b u) :
    u ∉ insert v₀ F := by
  have hb_cases : b ∈ A ∨ b ∈ B := Finset.mem_union.mp (by rw [hAB_union]; exact hb)
  simp only [Finset.mem_insert, not_or]
  refine ⟨fun huv₀ ↦ ?_, fun huF ↦ ?_⟩
  · rw [huv₀] at hup hbu
    rcases hb_cases with hbA | hbB
    · exact hup (by simp [hbA])
    · exact (Finset.disjoint_right.mp hAB_disj hbB) (hA_def ▸ Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hb).1, (mem_neighborFinset T v₀ b).mpr hbu.symm⟩)
  · by_cases hua : u = a
    · rw [hua] at hup hbu
      rcases hb_cases with hbA | hbB
      · exact (Finset.disjoint_left.mp hAB_disj hbA) (hB_def ▸ Finset.mem_inter.mpr
          ⟨(mem_neighborFinset T a b).mpr hbu.symm, (Finset.mem_erase.mp hb).2⟩)
      · have hnotA : b ∉ A := Finset.disjoint_right.mp hAB_disj hbB
        exact hup (by simp [hnotA])
    · exact hFa_indep b hb u (Finset.mem_erase.mpr ⟨hua, huF⟩) hbu

private lemma tree2_core_partition {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hk4 : 4 ≤ k) {v₀ : V}
    (hv₀ : T.degree v₀ = k - 1)
    (hF : (Finset.univ.filter fun v : V ↦ T.degree v = k + 1).card = 2 * k - 1)
    (hdeg_nbr : ∀ u, T.Adj v₀ u → T.degree u = k + 1)
    (hother : ∀ v : V, v ≠ v₀ → T.degree v ≠ k + 1 → T.degree v = 1)
    {a : V} (haF : a ∈ Finset.univ.filter fun v : V ↦ T.degree v = k + 1) (hv₀a : T.Adj v₀ a)
    (ha_inter : (T.neighborFinset a ∩
      (Finset.univ.filter fun v : V ↦ T.degree v = k + 1)).card = k) :
    let F := Finset.univ.filter fun v : V ↦ T.degree v = k + 1
    let A := (T.neighborFinset v₀).erase a
    let B := T.neighborFinset a ∩ F
    v₀ ∉ F ∧ A.card = k - 2 ∧ B.card = k ∧ A ⊆ F.erase a ∧ B ⊆ F.erase a ∧
      Disjoint A B ∧ A ∪ B = F.erase a ∧ T.neighborFinset a = insert v₀ B ∧
      (∀ b ∈ F.erase a, ∀ c ∈ F.erase a, ¬ T.Adj b c) ∧ 3 ≤ Fintype.card V ∧
      (∀ u ∉ insert v₀ F, T.degree u = 1 ∧ ∃! b, b ∈ F.erase a ∧ T.Adj b u) := by
  let F : Finset V := Finset.univ.filter fun v : V ↦ T.degree v = k + 1
  change F.card = 2 * k - 1 at hF; change a ∈ F at haF
  change (T.neighborFinset a ∩ F).card = k at ha_inter
  have hv₀_not_F : v₀ ∉ F := by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  let A : Finset V := (T.neighborFinset v₀).erase a
  let B : Finset V := T.neighborFinset a ∩ F
  have hA_card : A.card = k - 2 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset T v₀ a).mpr hv₀a),
      card_neighborFinset_eq_degree, hv₀]; omega
  have hA_sub : A ⊆ F.erase a := fun u hu ↦ by
    rw [Finset.mem_erase] at hu ⊢
    exact ⟨hu.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hdeg_nbr u ((mem_neighborFinset T v₀ u).mp hu.2)⟩⟩
  have hB_sub : B ⊆ F.erase a := fun u hu ↦ by
    rw [Finset.mem_inter, mem_neighborFinset] at hu
    exact Finset.mem_erase.mpr ⟨hu.1.ne.symm, hu.2⟩
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB ↦ by
    rw [Finset.mem_erase, mem_neighborFinset] at huA
    rw [Finset.mem_inter, mem_neighborFinset] at huB
    exact not_adj_of_adj_adj_isAcyclic hT.isAcyclic hv₀a.symm huB.1 huA.2
  have hAB_union : A ∪ B = F.erase a := Finset.eq_of_subset_of_card_le
    (Finset.union_subset hA_sub hB_sub) (by
      rw [Finset.card_union_of_disjoint hAB_disj, hA_card, ha_inter,
        Finset.card_erase_of_mem haF, hF]; omega)
  have ha_deg : T.degree a = k + 1 := (Finset.mem_filter.mp haF).2
  have hnbr_a : T.neighborFinset a = insert v₀ B := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨(mem_neighborFinset T a v₀).mpr hv₀a.symm,
      Finset.inter_subset_left⟩)
    (by
      have hv₀_not_B : v₀ ∉ B := fun h ↦ hv₀_not_F (Finset.mem_inter.mp h).2
      rw [Finset.card_insert_of_notMem hv₀_not_B, ha_inter,
        card_neighborFinset_eq_degree, ha_deg])).symm
  have hFa_indep : ∀ b ∈ F.erase a, ∀ c ∈ F.erase a, ¬ T.Adj b c := fun b hb c hc hbc ↦ by
    rw [← hAB_union, Finset.mem_union] at hb hc
    rcases hb with hbA | hbB <;> rcases hc with hcA | hcB
    · rw [Finset.mem_erase, mem_neighborFinset] at hbA hcA
      exact not_adj_of_adj_adj_isAcyclic hT.isAcyclic hbA.2 hcA.2 hbc
    · rw [Finset.mem_erase, mem_neighborFinset] at hbA
      rw [Finset.mem_inter, mem_neighborFinset] at hcB
      exact not_adj_path_four_isAcyclic hT.isAcyclic hv₀a hbA.2 hcB.1
        (fun h ↦ hv₀_not_F (h ▸ hcB.2)) hbA.1.symm hbc.symm
    · rw [Finset.mem_inter, mem_neighborFinset] at hbB
      rw [Finset.mem_erase, mem_neighborFinset] at hcA
      exact not_adj_path_four_isAcyclic hT.isAcyclic hv₀a hcA.2 hbB.1
        (fun h ↦ hv₀_not_F (h ▸ hbB.2)) hcA.1.symm hbc
    · rw [Finset.mem_inter, mem_neighborFinset] at hbB hcB
      exact not_adj_of_adj_adj_isAcyclic hT.isAcyclic hbB.1 hcB.1 hbc
  have hcard_ge : 3 ≤ Fintype.card V := by
    have hcard_ins : (insert a (T.neighborFinset a)).card = k + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]),
        card_neighborFinset_eq_degree, ha_deg]
    have hle := Finset.card_le_card (Finset.subset_univ (insert a (T.neighborFinset a)))
    rw [hcard_ins, Finset.card_univ] at hle; omega
  have hleaf_nbr : ∀ u : V, u ∉ insert v₀ F →
      T.degree u = 1 ∧ ∃! b : V, b ∈ F.erase a ∧ T.Adj b u := fun u hu ↦ by
    simp only [Finset.mem_insert, not_or] at hu
    have hdeg_u : T.degree u = 1 := hother u hu.1 (fun heq ↦
      hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
    obtain ⟨w, hwu, hw_uniq⟩ := (T.degree_eq_one_iff_existsUnique_adj).mp hdeg_u
    have hw_ne_v₀ : w ≠ v₀ := fun hwv₀ ↦ by
      rw [hwv₀] at hwu; have := hdeg_nbr u hwu.symm; omega
    have hw_ne_a : w ≠ a := fun hwa ↦ by
      rw [hwa] at hwu
      have hw_mem : u ∈ T.neighborFinset a := (mem_neighborFinset T a u).mpr hwu.symm
      rw [hnbr_a, Finset.mem_insert] at hw_mem
      rcases hw_mem with rfl | huB
      · exact hu.1 rfl
      · exact hu.2 (Finset.mem_inter.mp huB).2
    have hw_in_F : w ∈ F := by
      by_contra hwF
      exact not_adj_of_degree_eq_one_of_three_le_card hT.connected hcard_ge hdeg_u
        (hother w hw_ne_v₀ (fun heq ↦ hwF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))) hwu
    exact ⟨hdeg_u, w, ⟨Finset.mem_erase.mpr ⟨hw_ne_a, hw_in_F⟩, hwu.symm⟩, fun b ⟨_, hbu⟩ ↦
      hw_uniq b hbu.symm⟩
  exact ⟨hv₀_not_F, hA_card, ha_inter, hA_sub, hB_sub, hAB_disj, hAB_union, hnbr_a,
    hFa_indep, hcard_ge, hleaf_nbr⟩

private lemma tree2_structure {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hk4 : 4 ≤ k) {v₀ : V}
    (hv₀ : T.degree v₀ = k - 1)
    (hF : (Finset.univ.filter fun v : V ↦ T.degree v = k + 1).card = 2 * k - 1)
    (hdeg_nbr : ∀ u, T.Adj v₀ u → T.degree u = k + 1)
    (hother : ∀ v : V, v ≠ v₀ → T.degree v ≠ k + 1 → T.degree v = 1)
    {a : V} (haF : a ∈ Finset.univ.filter fun v : V ↦ T.degree v = k + 1) (hv₀a : T.Adj v₀ a)
    (ha_inter : (T.neighborFinset a ∩
      (Finset.univ.filter fun v : V ↦ T.degree v = k + 1)).card = k) :
    let F := Finset.univ.filter fun v : V ↦ T.degree v = k + 1
    let A := (T.neighborFinset v₀).erase a
    let B := T.neighborFinset a ∩ F
    let parent : V → V := fun b ↦ if b ∈ A then v₀ else a
    v₀ ∉ F ∧ A.card = k - 2 ∧ B.card = k ∧ A ⊆ F.erase a ∧ B ⊆ F.erase a ∧
      Disjoint A B ∧ A ∪ B = F.erase a ∧ T.neighborFinset a = insert v₀ B ∧
      (∀ b ∈ F.erase a, ∀ c ∈ F.erase a, ¬ T.Adj b c) ∧ 3 ≤ Fintype.card V ∧
      (∀ u ∉ insert v₀ F, T.degree u = 1 ∧ ∃! b, b ∈ F.erase a ∧ T.Adj b u) ∧
      (∀ b ∈ F.erase a, ((T.neighborFinset b).erase (parent b)).card = k) ∧
      Fintype.card V = 2 * k ^ 2 := by
  intro F A B parent
  obtain ⟨hv₀_not_F, hA_card, hB_card, hA_sub, hB_sub, hAB_disj, hAB_union, hnbr_a,
    hFa_indep, hcard_ge, hleaf_nbr⟩ :=
    tree2_core_partition hT hk4 hv₀ hF hdeg_nbr hother haF hv₀a ha_inter
  change F.card = 2 * k - 1 at hF; change a ∈ F at haF
  have hparent_adj : ∀ b ∈ F.erase a, T.Adj (parent b) b := fun b hb ↦ by
    have hb_u : b ∈ A ∨ b ∈ B := Finset.mem_union.mp (by rw [hAB_union]; exact hb)
    rcases hb_u with hbA | hbB
    · have hbA' : b ∈ A := hbA; simp only [parent, hbA', ↓reduceIte]
      exact (mem_neighborFinset T v₀ b).mp (Finset.mem_erase.mp hbA).2
    · have hnotA : b ∉ A := Finset.disjoint_right.mp hAB_disj hbB
      have hnotA' : b ∉ A := hnotA; simp only [parent, hnotA', ↓reduceIte]
      exact (mem_neighborFinset T a b).mp (Finset.mem_inter.mp hbB).1
  have hbiU : (F.erase a).biUnion (fun b ↦ (T.neighborFinset b).erase (parent b)) =
      Finset.univ \ insert v₀ F := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_erase, mem_neighborFinset, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    refine ⟨fun ⟨b, hb_pair, hup, hbu⟩ ↦ by
      simpa [Finset.mem_insert, not_or] using tree2_fiber_not_mem F A B rfl rfl hAB_disj
        hAB_union hFa_indep (Finset.mem_erase.mpr hb_pair) hup hbu, fun hu ↦ by
      have hu2 : u ∉ Finset.univ.filter (fun v : V ↦ T.degree v = k + 1) := hu.2
      obtain ⟨_, b, ⟨hb, hbu⟩, _⟩ := hleaf_nbr u (by simp [hu.1, hu2])
      refine ⟨b, Finset.mem_erase.mp hb, fun hup ↦ ?_, hbu⟩
      by_cases hbA : b ∈ A
      · simp only [parent, hbA, ↓reduceIte] at hup; exact hu.1 hup
      · simp only [parent, hbA, ↓reduceIte] at hup; exact hu.2 (hup ▸ haF)⟩
  have hdisj : ((F.erase a : Finset V) : Set V).PairwiseDisjoint
      (fun b ↦ (T.neighborFinset b).erase (parent b)) := fun b₁ hb₁ b₂ hb₂ hne ↦
    Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
      have hu_not : u ∉ insert v₀ F := by
        have hmem : u ∈ (F.erase a).biUnion (fun b ↦ (T.neighborFinset b).erase (parent b)) :=
          Finset.mem_biUnion.mpr ⟨b₁, hb₁, hu₁⟩
        rw [hbiU] at hmem; exact (Finset.mem_sdiff.mp hmem).2
      rw [Finset.mem_erase, mem_neighborFinset] at hu₁ hu₂
      obtain ⟨_, _, _, huniq⟩ := hleaf_nbr u hu_not
      exact hne ((huniq b₁ ⟨hb₁, hu₁.2⟩).trans (huniq b₂ ⟨hb₂, hu₂.2⟩).symm)
  have hcard_fiber : ∀ b ∈ F.erase a,
      ((T.neighborFinset b).erase (parent b)).card = k := fun b hb ↦ by
    have hp_mem : parent b ∈ T.neighborFinset b :=
      (mem_neighborFinset T b (parent b)).mpr (hparent_adj b hb).symm
    rw [Finset.card_erase_of_mem hp_mem, card_neighborFinset_eq_degree,
      (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2]; omega
  have hcard_sdiff : (Finset.univ \ insert v₀ F).card = (2 * k - 2) * k := by
    rw [← hbiU, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_fiber,
      Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem haF, hF,
      show 2 * k - 1 - 1 = 2 * k - 2 by omega]
  have hcard_V : Fintype.card V = 2 * k ^ 2 := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert v₀ F))
    rw [Finset.card_univ, Finset.card_insert_of_notMem hv₀_not_F, hF, hcard_sdiff] at hsum
    have h1 : (2 * k - 2) * k + (1 + (2 * k - 1)) = 2 * k ^ 2 := by
      zify [show 1 ≤ k by omega, show 2 ≤ 2 * k by omega, show 1 ≤ 2 * k by omega]; ring
    omega
  exact ⟨hv₀_not_F, hA_card, hB_card, hA_sub, hB_sub, hAB_disj, hAB_union, hnbr_a,
    hFa_indep, hcard_ge, hleaf_nbr, hcard_fiber, hcard_V⟩

private lemma tree2_zmod_facts {k : ℕ} [NeZero (2 * k ^ 2)] (hk_even : Even k) (hk4 : 4 ≤ k) :
    let n := 2 * k ^ 2
    let a_Z : ZMod n := ((k ^ 2 : ℕ) : ZMod n)
    let A_Z : Finset (ZMod n) := Finset.univ.filter fun x ↦ x ≠ 0 ∧ x ≠ a_Z ∧ 2 * k ∣ x.val
    let B_Z : Finset (ZMod n) := Finset.univ.filter fun x ↦ k ∣ x.val ∧ ¬ 2 * k ∣ x.val
    a_Z.val = k ^ 2 ∧ a_Z ≠ 0 ∧
      (∀ x : ZMod n, (k : ZMod n) * x = 0 ↔ 2 * k ∣ x.val) ∧
      2 * k ∣ a_Z.val ∧ (k : ZMod n) * a_Z = 0 ∧
      (∀ x : ZMod n, (k : ZMod n) * x = a_Z ↔ k ∣ x.val ∧ ¬ 2 * k ∣ x.val) ∧
      A_Z.card = k - 2 ∧ B_Z.card = k ∧ Disjoint A_Z B_Z ∧
      (∀ x : ZMod n, x ∈ A_Z ∪ B_Z ↔ x ≠ 0 ∧ x ≠ a_Z ∧ k ∣ x.val) ∧
      (∀ x : ZMod n, ¬ k ∣ x.val → (k : ZMod n) * x ∈ A_Z ∪ B_Z) ∧
      (∀ b ∈ A_Z ∪ B_Z, (Finset.univ.filter fun x : ZMod n ↦ (k : ZMod n) * x = b).card = k) := by
  intro n a_Z A_Z B_Z
  have hk_pos : 0 < k := by omega
  have hn_pos : 0 < n := Nat.mul_pos (by decide) (Nat.pow_pos hk_pos)
  have hn_eq_2k : n = k * (2 * k) := by dsimp [n]; ring
  have hk_dvd_n : k ∣ n := ⟨2 * k, hn_eq_2k⟩
  have ha_Z_lt : k ^ 2 < n := by have : 0 < k ^ 2 := Nat.pow_pos hk_pos; dsimp [n]; omega
  have ha_Z_val : a_Z.val = k ^ 2 := by rw [_root_.ZMod.val_natCast, Nat.mod_eq_of_lt ha_Z_lt]
  have ha_Z_ne0 : a_Z ≠ 0 := fun h0 ↦ by
    have h := congrArg _root_.ZMod.val h0; rw [ha_Z_val, _root_.ZMod.val_zero] at h
    exact (Nat.pow_pos hk_pos).ne' h
  have hmul_zero_iff : ∀ x : ZMod n, (k : ZMod n) * x = 0 ↔ 2 * k ∣ x.val := fun x ↦ by
    conv_lhs =>
      rw [← _root_.ZMod.natCast_zmod_val x, ← Nat.cast_mul, _root_.ZMod.natCast_eq_zero_iff]
    rw [congrArg (· ∣ k * x.val) hn_eq_2k]; exact Nat.mul_dvd_mul_iff_left hk_pos
  have ha_Z_2k : 2 * k ∣ a_Z.val := by
    rw [ha_Z_val]; obtain ⟨r, hr⟩ := hk_even; exact ⟨r, by rw [hr]; ring⟩
  have hmul_a_Z : (k : ZMod n) * a_Z = 0 := (hmul_zero_iff a_Z).mpr ha_Z_2k
  have hmul_eq_a_Z_iff : ∀ x : ZMod n, (k : ZMod n) * x = a_Z ↔ k ∣ x.val ∧ ¬ 2 * k ∣ x.val :=
    fun x ↦ ⟨fun hx ↦ by
      have hndvd : ¬ 2 * k ∣ x.val := fun h2k ↦
        ha_Z_ne0 (hx.symm.trans ((hmul_zero_iff x).mpr h2k))
      have hmod : k * x.val ≡ k ^ 2 [MOD n] := by
        rw [← _root_.ZMod.natCast_eq_natCast_iff]
        simpa [_root_.ZMod.natCast_zmod_val, a_Z] using hx
      have hmod_k2 : k * x.val % k ^ 2 = k ^ 2 % k ^ 2 := hmod.of_dvd ⟨2, by ring⟩
      have hk2_dvd_kx : k ^ 2 ∣ k * x.val :=
        Nat.dvd_of_mod_eq_zero (hmod_k2.trans (Nat.mod_self (k ^ 2)))
      rw [sq] at hk2_dvd_kx; exact ⟨(Nat.mul_dvd_mul_iff_left hk_pos).mp hk2_dvd_kx, hndvd⟩,
    fun ⟨⟨c, hxc⟩, hndvd⟩ ↦ by
      obtain ⟨t, ht⟩ : Odd c := Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr fun ⟨t, ht⟩ ↦
        hndvd ⟨t, by rw [hxc, ht]; ring⟩)
      have hkx : k * x.val = t * n + k ^ 2 := by rw [hxc, ht]; dsimp [n]; ring
      rw [← _root_.ZMod.natCast_zmod_val x, ← Nat.cast_mul, hkx, Nat.cast_add, Nat.cast_mul,
        _root_.ZMod.natCast_self, mul_zero, zero_add]⟩
  have hA_Z_card : A_Z.card = k - 2 := by
    let S := Finset.univ.filter fun x : ZMod n ↦ 2 * k ∣ x.val
    have hS : S.card = k := card_filter_dvd_val (by omega) (by dsimp [n]; ring)
    have ha_er : a_Z ∈ S.erase 0 :=
      Finset.mem_erase.mpr ⟨ha_Z_ne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_Z_2k⟩⟩
    have hEq : A_Z = (S.erase 0).erase a_Z := by
      ext x; simp only [A_Z, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    rw [hEq, Finset.card_erase_of_mem ha_er, Finset.card_erase_of_mem (by simp [S]), hS]; omega
  have hB_Z_card : B_Z.card = k := by
    have hEq : B_Z = Finset.univ.filter fun x : ZMod n ↦ (k : ZMod n) * x = a_Z := by
      ext x; simp only [B_Z, Finset.mem_filter, Finset.mem_univ, true_and, hmul_eq_a_Z_iff]
    rw [hEq]; exact card_filter_mul_eq_of_dvd hn_pos hk_dvd_n
      (by rw [ha_Z_val]; exact dvd_pow_self k two_ne_zero)
  have hAB_Z_disj : Disjoint A_Z B_Z := Finset.disjoint_left.mpr fun _ hxA hxB ↦
    (Finset.mem_filter.mp hxB).2.2 (Finset.mem_filter.mp hxA).2.2.2
  have hAB_Z_mem : ∀ x : ZMod n, x ∈ A_Z ∪ B_Z ↔ x ≠ 0 ∧ x ≠ a_Z ∧ k ∣ x.val := fun x ↦ by
    simp only [Finset.mem_union, A_Z, B_Z, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim (fun ⟨hx0, hxa, h2k⟩ ↦ ⟨hx0, hxa, (dvd_mul_left k 2).trans h2k⟩)
      (fun ⟨hkx, hndvd⟩ ↦ ⟨fun h0 ↦ hndvd (by simp [h0]), fun ha ↦ hndvd (ha ▸ ha_Z_2k), hkx⟩),
      fun ⟨hx0, hxa, hkx⟩ ↦ if h2k : 2 * k ∣ x.val then Or.inl ⟨hx0, hxa, h2k⟩
        else Or.inr ⟨hkx, h2k⟩⟩
  have hmul_in : ∀ x : ZMod n, ¬ k ∣ x.val → (k : ZMod n) * x ∈ A_Z ∪ B_Z := fun x hxk ↦ by
    rw [hAB_Z_mem]
    refine ⟨fun h0 ↦ hxk ((dvd_mul_left k 2).trans ((hmul_zero_iff x).mp h0)),
      fun ha ↦ hxk ((hmul_eq_a_Z_iff x).mp ha).1, ?_⟩
    rw [← ZMod.exists_nsmul_eq_iff_dvd_val_of_dvd hk_dvd_n]; exact ⟨x, by rw [nsmul_eq_mul]⟩
  exact ⟨ha_Z_val, ha_Z_ne0, hmul_zero_iff, ha_Z_2k, hmul_a_Z, hmul_eq_a_Z_iff, hA_Z_card,
    hB_Z_card, hAB_Z_disj, hAB_Z_mem, hmul_in, fun b hb ↦
      card_filter_mul_eq_of_dvd hn_pos hk_dvd_n ((hAB_Z_mem b).mp hb).2.2⟩

private noncomputable def tree2PartT {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hk4 : 4 ≤ k) {v₀ : V}
    (hv₀ : T.degree v₀ = k - 1)
    (hF : (Finset.univ.filter fun v : V ↦ T.degree v = k + 1).card = 2 * k - 1)
    (hdeg_nbr : ∀ u, T.Adj v₀ u → T.degree u = k + 1)
    (hother : ∀ v : V, v ≠ v₀ → T.degree v ≠ k + 1 → T.degree v = 1)
    {a : V} (haF : a ∈ Finset.univ.filter fun v : V ↦ T.degree v = k + 1) (hv₀a : T.Adj v₀ a)
    (ha_inter : (T.neighborFinset a ∩
      (Finset.univ.filter fun v : V ↦ T.degree v = k + 1)).card = k) :
    let F := Finset.univ.filter fun v : V ↦ T.degree v = k + 1
    let A := (T.neighborFinset v₀).erase a
    let parent : V → V := fun b ↦ if b ∈ A then v₀ else a
    tree2CanonGraph (fun b : ↥(F.erase a) ↦ ↥((T.neighborFinset b.1).erase (parent b.1)))
      (fun b ↦ b.1 ∈ A) ≃g T := by
  intro F A parent
  let B : Finset V := T.neighborFinset a ∩ F
  obtain ⟨hv₀_not_F, _, _, _, _, hAB_disj, hAB_union, hnbr_a,
    hFa_indep, hcard_ge, hleaf_nbr, _, _⟩ :=
    tree2_structure hT hk4 hv₀ hF hdeg_nbr hother haF hv₀a ha_inter
  change F.card = 2 * k - 1 at hF; change a ∈ F at haF
  let leafNbr : ∀ u : V, u ∉ insert v₀ F → F.erase a := fun u hu ↦
    ⟨Classical.choose (hleaf_nbr u hu).2, (Classical.choose_spec (hleaf_nbr u hu).2).1.1⟩
  have hleafNbr_spec : ∀ (u : V) (hu : u ∉ insert v₀ F),
      T.Adj (leafNbr u hu).1 u ∧
        u ∈ (T.neighborFinset (leafNbr u hu).1).erase (parent (leafNbr u hu).1) := fun u hu ↦
    let hadj : T.Adj (leafNbr u hu).1 u := (Classical.choose_spec (hleaf_nbr u hu).2).1.2
    ⟨hadj, Finset.mem_erase.mpr ⟨fun heq ↦ by
      by_cases hA : (leafNbr u hu).1 ∈ A
      · simp only [parent, hA, ↓reduceIte] at heq; exact hu (heq ▸ Finset.mem_insert_self v₀ F)
      · simp only [parent, hA, ↓reduceIte] at heq; exact hu (heq ▸ Finset.mem_insert_of_mem haF),
      (mem_neighborFinset T _ _).mpr hadj⟩⟩
  have hT_leaf_not : ∀ (b : ↥(F.erase a)) (u : ↥((T.neighborFinset b.1).erase (parent b.1))),
      u.1 ∉ insert v₀ F := fun b u ↦ by
    have hu := Finset.mem_erase.mp u.2
    exact tree2_fiber_not_mem F A B rfl rfl hAB_disj hAB_union hFa_indep b.2 hu.1
      ((mem_neighborFinset T _ _).mp hu.2)
  let toPartT : V ≃ Unit ⊕ Unit ⊕ ↥(F.erase a) ⊕
      (Σ b : ↥(F.erase a), ↥((T.neighborFinset b.1).erase (parent b.1))) :=
    { toFun := fun v ↦
        if hv0 : v = v₀ then Sum.inl ()
        else if hva : v = a then Sum.inr (Sum.inl ())
        else if hvF : v ∈ F then Sum.inr (Sum.inr (Sum.inl ⟨v, Finset.mem_erase.mpr ⟨hva, hvF⟩⟩))
        else Sum.inr (Sum.inr (Sum.inr ⟨leafNbr v (by simp [hv0, hvF]),
          ⟨v, (hleafNbr_spec v (by simp [hv0, hvF])).2⟩⟩))
      invFun := fun s ↦ match s with
        | Sum.inl () => v₀ | Sum.inr (Sum.inl ()) => a
        | Sum.inr (Sum.inr (Sum.inl b)) => b.1 | Sum.inr (Sum.inr (Sum.inr ⟨_, u⟩)) => u.1
      left_inv := fun v ↦ by
        by_cases hv0 : v = v₀
        · simp [hv0]
        · by_cases hva : v = a
          · have ha0 : a ≠ v₀ := fun h ↦ hv₀_not_F (h ▸ haF); simp [hva, ha0]
          · by_cases hvF : v ∈ F <;> simp [hv0, hva, hvF]
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | ⟨⟩ | b | ⟨b, u⟩
        · simp
        · have ha0 : a ≠ v₀ := fun h ↦ hv₀_not_F (h ▸ haF); simp [ha0]
        · have hbm := Finset.mem_erase.mp b.2
          have hb0 : b.1 ≠ v₀ := fun h ↦ hv₀_not_F (h ▸ hbm.2); simp [hb0, hbm.1, hbm.2]
        · have hu_not := hT_leaf_not b u
          have hadj := (mem_neighborFinset T _ _).mp (Finset.mem_erase.mp u.2).2
          have hv0 : u.1 ≠ v₀ := fun h ↦ hu_not (by simp [h])
          have hva : u.1 ≠ a := fun h ↦ hu_not (by simp [h, haF])
          have hvF : u.1 ∉ F := fun h ↦ hu_not (by simp [h])
          have hu_not' : u.1 ∉ insert v₀ F := by simp [hv0, hvF]
          have huniq : leafNbr u.1 hu_not' = b := by
            obtain ⟨_, _, _, huniq⟩ := hleaf_nbr u.1 hu_not
            exact Subtype.ext ((huniq _ ⟨(leafNbr u.1 hu_not').2,
              (hleafNbr_spec u.1 hu_not').1⟩).trans (huniq b.1 ⟨b.2, hadj⟩).symm)
          simp only [dite_eq_right_of_eq_false (eq_false hv0),
            dite_eq_right_of_eq_false (eq_false hva),
            dite_eq_right_of_eq_false (eq_false hvF), Sum.inr.injEq]
          exact sigma_subtype_ext
            (fun b : ↥(F.erase a) ↦ (T.neighborFinset b.1).erase (parent b.1)) huniq rfl }
  refine ⟨toPartT.symm, fun {s₁ s₂} ↦ ?_⟩
  have h02 : ∀ b : ↥(F.erase a), T.Adj v₀ b.1 ↔ b.1 ∈ A := fun b ↦
    ⟨fun h ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp b.2).1,
      (mem_neighborFinset T v₀ _).mpr h⟩,
      fun h ↦ (mem_neighborFinset T v₀ _).mp (Finset.mem_erase.mp h).2⟩
  have h03 : ∀ (b : ↥(F.erase a)) (u : ↥((T.neighborFinset b.1).erase (parent b.1))),
      T.Adj v₀ u.1 ↔ False := fun b u ↦ iff_false_intro fun hadj ↦
    hT_leaf_not b u (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hdeg_nbr _ hadj⟩))
  have h12 : ∀ b : ↥(F.erase a), T.Adj a b.1 ↔ ¬ b.1 ∈ A := fun b ↦ by
    have hB_iff : b.1 ∈ B ↔ b.1 ∉ A := ⟨fun h ↦ Finset.disjoint_right.mp hAB_disj h,
      fun h ↦ (Finset.mem_union.mp (by rw [hAB_union]; exact b.2)).resolve_left h⟩
    rw [← hB_iff]
    exact ⟨fun h ↦ Finset.mem_inter.mpr ⟨(mem_neighborFinset T a _).mpr h,
      (Finset.mem_erase.mp b.2).2⟩, fun h ↦ (mem_neighborFinset T a _).mp (Finset.mem_inter.mp h).1⟩
  have h13 : ∀ (b : ↥(F.erase a)) (u : ↥((T.neighborFinset b.1).erase (parent b.1))),
      T.Adj a u.1 ↔ False := fun b u ↦ iff_false_intro fun hadj ↦ by
    have hmem := (mem_neighborFinset T a _).mpr hadj; rw [hnbr_a, Finset.mem_insert] at hmem
    rcases hmem with h0 | hB
    · exact hT_leaf_not b u (by simp [h0])
    · exact hT_leaf_not b u (Finset.mem_insert_of_mem (Finset.mem_inter.mp hB).2)
  have h23 : ∀ (b₁ b₂ : ↥(F.erase a)) (u₂ : ↥((T.neighborFinset b₂.1).erase (parent b₂.1))),
      T.Adj b₁.1 u₂.1 ↔ b₁ = b₂ := fun b₁ b₂ u₂ ↦ by
    have hadj₂ : T.Adj b₂.1 u₂.1 := (mem_neighborFinset T _ _).mp (Finset.mem_erase.mp u₂.2).2
    refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ hadj₂⟩
    obtain ⟨_, _, _, huniq⟩ := hleaf_nbr u₂.1 (hT_leaf_not b₂ u₂)
    exact Subtype.ext ((huniq _ ⟨b₁.2, hadj⟩).trans (huniq _ ⟨b₂.2, hadj₂⟩).symm)
  rcases s₁ with ⟨⟩ | ⟨⟩ | b₁ | ⟨b₁, u₁⟩ <;> rcases s₂ with ⟨⟩ | ⟨⟩ | b₂ | ⟨b₂, u₂⟩ <;>
    simp only [toPartT, Equiv.coe_fn_symm_mk, tree2CanonGraph, tree2CanonAdj]
  · simp
  · simp [hv₀a]
  · exact h02 b₂
  · exact h03 b₂ u₂
  · simp [hv₀a.symm]
  · simp
  · exact h12 b₂
  · exact h13 b₂ u₂
  · rw [adj_comm]; exact h02 b₁
  · rw [adj_comm]; exact h12 b₁
  · simp [hFa_indep b₁.1 b₁.2 b₂.1 b₂.2]
  · exact h23 b₁ b₂ u₂
  · rw [adj_comm]; exact h03 b₁ u₁
  · rw [adj_comm]; exact h13 b₁ u₁
  · rw [adj_comm, eq_comm]; exact h23 b₂ b₁ u₁
  · exact iff_false_intro (not_adj_of_degree_eq_one_of_three_le_card hT.connected hcard_ge
      (hleaf_nbr u₁.1 (hT_leaf_not b₁ u₁)).1 (hleaf_nbr u₂.1 (hT_leaf_not b₂ u₂)).1)

private noncomputable def tree2PartZ {k : ℕ} [NeZero (2 * k ^ 2)] (hk_even : Even k)
    (hk4 : 4 ≤ k) :
    let n := 2 * k ^ 2
    let a_Z : ZMod n := ((k ^ 2 : ℕ) : ZMod n)
    let A_Z : Finset (ZMod n) := Finset.univ.filter fun x ↦ x ≠ 0 ∧ x ≠ a_Z ∧ 2 * k ∣ x.val
    let B_Z : Finset (ZMod n) := Finset.univ.filter fun x ↦ k ∣ x.val ∧ ¬ 2 * k ∣ x.val
    let L_Z : ↥(A_Z ∪ B_Z) → Finset (ZMod n) := fun b ↦
      Finset.univ.filter fun x : ZMod n ↦ (k : ZMod n) * x = b.1
    tree2CanonGraph (fun b ↦ ↥(L_Z b)) (fun b : ↥(A_Z ∪ B_Z) ↦ b.1 ∈ A_Z) ≃g
      AddGroup.mGraph (ZMod n) k := by
  intro n a_Z A_Z B_Z L_Z
  obtain ⟨ha_Z_val, ha_Z_ne0, hmul_zero_iff, _, hmul_a_Z, hmul_eq_a_Z_iff,
    _, _, _, hAB_Z_mem, hmul_in_AB_Z, _⟩ := tree2_zmod_facts hk_even hk4
  have ha_Z_ne0' : a_Z ≠ 0 := ha_Z_ne0
  have hmul_a_Z' : (k : ZMod n) * a_Z = 0 := hmul_a_Z
  have hmul_mem : ∀ b ∈ A_Z ∪ B_Z,
      ((k : ZMod n) * b = 0 ∧ b ∈ A_Z) ∨ ((k : ZMod n) * b = a_Z ∧ b ∉ A_Z) := fun b hb ↦ by
    have hbm := (hAB_Z_mem b).mp hb
    by_cases h2k : 2 * k ∣ b.val
    · exact Or.inl ⟨(hmul_zero_iff b).mpr h2k,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbm.1, hbm.2.1, h2k⟩⟩
    · exact Or.inr ⟨(hmul_eq_a_Z_iff b).mpr ⟨hbm.2.2, h2k⟩,
        fun hA ↦ h2k (Finset.mem_filter.mp hA).2.2.2⟩
  have hL_Z_ndvd : ∀ (b : ↥(A_Z ∪ B_Z)) {x : ZMod n}, x ∈ L_Z b → ¬ k ∣ x.val := fun b x hx hkx ↦ by
    simp only [L_Z, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hb_mem := (hAB_Z_mem b.1).mp b.2
    by_cases h2k : 2 * k ∣ x.val
    · exact hb_mem.1 (hx.symm.trans ((hmul_zero_iff x).mpr h2k))
    · exact hb_mem.2.1 (hx.symm.trans ((hmul_eq_a_Z_iff x).mpr ⟨hkx, h2k⟩))
  let toPartZ : ZMod n ≃ Unit ⊕ Unit ⊕ ↥(A_Z ∪ B_Z) ⊕ (Σ b : ↥(A_Z ∪ B_Z), ↥(L_Z b)) :=
    { toFun := fun x ↦
        if hx0 : x = 0 then Sum.inl ()
        else if hxa : x = a_Z then Sum.inr (Sum.inl ())
        else if hxk : k ∣ x.val then
          Sum.inr (Sum.inr (Sum.inl ⟨x, (hAB_Z_mem x).mpr ⟨hx0, hxa, hxk⟩⟩))
        else Sum.inr (Sum.inr (Sum.inr ⟨⟨(k : ZMod n) * x, hmul_in_AB_Z x hxk⟩,
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩))
      invFun := fun s ↦ match s with
        | Sum.inl () => 0 | Sum.inr (Sum.inl ()) => a_Z
        | Sum.inr (Sum.inr (Sum.inl b)) => b.1 | Sum.inr (Sum.inr (Sum.inr ⟨_, x⟩)) => x.1
      left_inv := fun x ↦ by
        by_cases hx0 : x = 0
        · simp [hx0]
        · by_cases hxa : x = a_Z
          · simp [hxa, ha_Z_ne0']
          · by_cases hxk : k ∣ x.val <;> simp [hx0, hxa, hxk]
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | ⟨⟩ | b | ⟨b, x⟩
        · simp
        · simp [ha_Z_ne0']
        · have hbm := (hAB_Z_mem b.1).mp b.2; have hba : b.1 ≠ a_Z := hbm.2.1
          simp [hbm.1, hba, hbm.2.2]
        · have hx_ndvd : ¬ k ∣ x.1.val := hL_Z_ndvd b x.2
          have hx0 : x.1 ≠ 0 := fun h ↦ hx_ndvd (by simp [h])
          have hxa : x.1 ≠ a_Z := fun h ↦
            hx_ndvd (by rw [h, ha_Z_val]; exact dvd_pow_self k two_ne_zero)
          have hmul : (k : ZMod n) * x.1 = b.1 := (Finset.mem_filter.mp x.2).2
          simp only [dite_eq_right_of_eq_false (eq_false hx0),
            dite_eq_right_of_eq_false (eq_false hxa),
            dite_eq_right_of_eq_false (eq_false hx_ndvd), Sum.inr.injEq]
          exact sigma_subtype_ext L_Z (Subtype.ext hmul) rfl }
  refine ⟨toPartZ.symm, fun {s₁ s₂} ↦ ?_⟩
  have h02 : ∀ b : ↥(A_Z ∪ B_Z), (AddGroup.mGraph (ZMod n) k).Adj 0 b.1 ↔ b.1 ∈ A_Z := fun b ↦ by
    have hb := (hAB_Z_mem b.1).mp b.2; have hba : b.1 ≠ a_Z := hb.2.1
    simp [nsmul_eq_mul, hmul_zero_iff, A_Z, hb.1, hba, hb.1.symm]
  have h03 : ∀ (b : ↥(A_Z ∪ B_Z)) (w : ↥(L_Z b)),
      (AddGroup.mGraph (ZMod n) k).Adj 0 w.1 ↔ False := fun b w ↦ by
    simp only [AddGroup.mGraph_zero_adj, nsmul_eq_mul, hmul_zero_iff, iff_false, not_and]
    exact fun _ h2k ↦ hL_Z_ndvd b w.2 ((dvd_mul_left k 2).trans h2k)
  have h12 : ∀ b : ↥(A_Z ∪ B_Z), (AddGroup.mGraph (ZMod n) k).Adj a_Z b.1 ↔ b.1 ∉ A_Z := fun b ↦ by
    have hb1 : b.1 ≠ 0 := ((hAB_Z_mem b.1).mp b.2).1
    have hba : b.1 ≠ a_Z := ((hAB_Z_mem b.1).mp b.2).2.1
    rcases hmul_mem b.1 b.2 with ⟨hm0, hbA⟩ | ⟨hma, hnotA⟩
    · simp [AddGroup.mGraph_adj, nsmul_eq_mul, hmul_a_Z', hba.symm, hb1.symm, hm0, hbA,
        ha_Z_ne0'.symm]
    · simp [AddGroup.mGraph_adj, nsmul_eq_mul, hmul_a_Z', hba.symm, hma, hnotA]
  have h13 : ∀ (b : ↥(A_Z ∪ B_Z)) (w : ↥(L_Z b)),
      (AddGroup.mGraph (ZMod n) k).Adj a_Z w.1 ↔ False := fun b w ↦ by
    simp only [AddGroup.mGraph_adj, nsmul_eq_mul, hmul_a_Z', iff_false, not_and]
    rintro _ (h0 | h)
    · exact hL_Z_ndvd b w.2 (by rw [← h0]; simp)
    · exact hL_Z_ndvd b w.2 ((hmul_eq_a_Z_iff w.1).mp h).1
  have h23 : ∀ (b₁ b₂ : ↥(A_Z ∪ B_Z)) (w₂ : ↥(L_Z b₂)),
      (AddGroup.mGraph (ZMod n) k).Adj b₁.1 w₂.1 ↔ b₁ = b₂ := fun b₁ b₂ w₂ ↦ by
    have hmul₂ : (k : ZMod n) * w₂.1 = b₂.1 := (Finset.mem_filter.mp w₂.2).2
    simp only [AddGroup.mGraph_adj, nsmul_eq_mul, hmul₂]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun hxy ↦ ?_) (fun hyx ↦ Subtype.ext hyx.symm), by
      rintro rfl; exact ⟨fun heq ↦ hL_Z_ndvd b₁ w₂.2 (heq ▸ ((hAB_Z_mem b₁.1).mp b₁.2).2.2),
        Or.inr rfl⟩⟩
    exfalso
    rcases hmul_mem b₁.1 b₁.2 with ⟨hm0, _⟩ | ⟨hma, _⟩
    · exact hL_Z_ndvd b₂ w₂.2 (by rw [← hxy, hm0]; simp)
    · exact hL_Z_ndvd b₂ w₂.2 (by rw [← hxy, hma, ha_Z_val]; exact dvd_pow_self k two_ne_zero)
  rcases s₁ with ⟨⟩ | ⟨⟩ | b₁ | ⟨b₁, x₁⟩ <;> rcases s₂ with ⟨⟩ | ⟨⟩ | b₂ | ⟨b₂, x₂⟩ <;>
    simp only [toPartZ, Equiv.coe_fn_symm_mk, tree2CanonGraph, tree2CanonAdj]
  · simp
  · simp [nsmul_eq_mul, hmul_a_Z', ha_Z_ne0'.symm]
  · exact h02 b₂
  · exact h03 b₂ x₂
  · simp [nsmul_eq_mul, ha_Z_ne0', hmul_a_Z']
  · simp
  · exact h12 b₂
  · exact h13 b₂ x₂
  · rw [adj_comm]; exact h02 b₁
  · rw [adj_comm]; exact h12 b₁
  · have hno : ∀ b ∈ A_Z ∪ B_Z, ∀ c ∈ A_Z ∪ B_Z, (k : ZMod n) * b ≠ c := fun b hb c hc heq ↦ by
      have hcm := (hAB_Z_mem c).mp hc
      rcases hmul_mem b hb with ⟨hm0, _⟩ | ⟨hma, _⟩
      · exact hcm.1 (heq.symm.trans hm0)
      · exact hcm.2.1 (heq.symm.trans hma)
    simp only [AddGroup.mGraph_adj, nsmul_eq_mul]
    exact iff_false_intro fun ⟨_, h⟩ ↦ h.elim (hno b₁.1 b₁.2 b₂.1 b₂.2) (hno b₂.1 b₂.2 b₁.1 b₁.2)
  · exact h23 b₁ b₂ x₂
  · rw [adj_comm]; exact h03 b₁ x₁
  · rw [adj_comm]; exact h13 b₁ x₁
  · rw [adj_comm, eq_comm]; exact h23 b₂ b₁ x₁
  · have hmul₁ : (k : ZMod n) * x₁.1 = b₁.1 := (Finset.mem_filter.mp x₁.2).2
    have hmul₂ : (k : ZMod n) * x₂.1 = b₂.1 := (Finset.mem_filter.mp x₂.2).2
    simp only [AddGroup.mGraph_adj, nsmul_eq_mul, hmul₁, hmul₂]
    exact iff_false_intro fun ⟨_, h⟩ ↦ h.elim
      (fun h' ↦ hL_Z_ndvd b₂ x₂.2 (h' ▸ ((hAB_Z_mem b₁.1).mp b₁.2).2.2))
      (fun h' ↦ hL_Z_ndvd b₁ x₁.2 (h' ▸ ((hAB_Z_mem b₂.1).mp b₂.2).2.2))

private noncomputable def tree2Iso {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hk_even : Even k)
    (hk4 : 4 ≤ k) {v₀ : V} (hv₀ : T.degree v₀ = k - 1)
    (hF : (Finset.univ.filter fun v : V ↦ T.degree v = k + 1).card = 2 * k - 1)
    (hdeg_nbr : ∀ u, T.Adj v₀ u → T.degree u = k + 1)
    (hother : ∀ v : V, v ≠ v₀ → T.degree v ≠ k + 1 → T.degree v = 1)
    {a : V} (haF : a ∈ Finset.univ.filter fun v : V ↦ T.degree v = k + 1) (hv₀a : T.Adj v₀ a)
    (ha_inter : (T.neighborFinset a ∩
      (Finset.univ.filter fun v : V ↦ T.degree v = k + 1)).card = k) :
    AddGroup.mGraph (ZMod (2 * k ^ 2)) k ≃g T := by
  let F : Finset V := Finset.univ.filter fun v : V ↦ T.degree v = k + 1
  let A : Finset V := (T.neighborFinset v₀).erase a
  let B : Finset V := T.neighborFinset a ∩ F
  let parent : V → V := fun b ↦ if b ∈ A then v₀ else a
  obtain ⟨_, hA_card, hB_card, hA_sub, hB_sub, hAB_disj, hAB_union, _,
    _, _, _, hcard_fiber, _⟩ :=
    tree2_structure hT hk4 hv₀ hF hdeg_nbr hother haF hv₀a ha_inter
  let n := 2 * k ^ 2
  have hk_pos : 0 < k := by omega
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.pow_pos hk_pos))⟩
  let a_Z : ZMod n := ((k ^ 2 : ℕ) : ZMod n)
  let A_Z : Finset (ZMod n) := Finset.univ.filter fun x ↦ x ≠ 0 ∧ x ≠ a_Z ∧ 2 * k ∣ x.val
  let B_Z : Finset (ZMod n) := Finset.univ.filter fun x ↦ k ∣ x.val ∧ ¬ 2 * k ∣ x.val
  obtain ⟨_, _, _, _, _, _, hA_Z_card, hB_Z_card, hAB_Z_disj, _, _, hL_Z_card⟩ :=
    tree2_zmod_facts hk_even hk4
  let eA : ↥A_Z ≃ ↥A := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hA_Z_card, hA_card])
  let eB : ↥B_Z ≃ ↥B := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hB_Z_card, hB_card])
  let eAB : ↥(A_Z ∪ B_Z) ≃ ↥(F.erase a) :=
    { toFun := fun x ↦
        if hxA : x.1 ∈ A_Z then ⟨(eA ⟨x.1, hxA⟩).1, hA_sub (eA ⟨x.1, hxA⟩).2⟩
        else ⟨(eB ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hxA⟩).1,
          hB_sub (eB ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hxA⟩).2⟩
      invFun := fun y ↦
        if hyA : y.1 ∈ A then ⟨(eA.symm ⟨y.1, hyA⟩).1, Finset.mem_union_left _ (eA.symm _).2⟩
        else ⟨(eB.symm ⟨y.1, (Finset.mem_union.mp (hAB_union.symm ▸ y.2)).resolve_left hyA⟩).1,
          Finset.mem_union_right _ (eB.symm _).2⟩
      left_inv := fun x ↦ by
        by_cases hxA : x.1 ∈ A_Z
        · simp [hxA, (eA ⟨x.1, hxA⟩).2]
        · have hnotA : (eB ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hxA⟩).1 ∉ A :=
            Finset.disjoint_right.mp hAB_disj (eB _).2
          simp [hxA, hnotA]
      right_inv := fun y ↦ by
        by_cases hyA : y.1 ∈ A
        · simp [hyA, (eA.symm ⟨y.1, hyA⟩).2]
        · have hnotA : (eB.symm ⟨y.1, (Finset.mem_union.mp
              (hAB_union.symm ▸ y.2)).resolve_left hyA⟩).1 ∉ A_Z :=
            Finset.disjoint_right.mp hAB_Z_disj (eB.symm _).2
          simp [hyA, hnotA] }
  have heAB_mem_A : ∀ x : ↥(A_Z ∪ B_Z), (eAB x).1 ∈ A ↔ x.1 ∈ A_Z := fun x ↦ by
    dsimp only [eAB]
    by_cases hxA : x.1 ∈ A_Z
    · simp [hxA, (eA ⟨x.1, hxA⟩).2]
    · have hnotA : (eB ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hxA⟩).1 ∉ A :=
        Finset.disjoint_right.mp hAB_disj (eB _).2
      simp [hxA, hnotA]
  let L_Z : ↥(A_Z ∪ B_Z) → Finset (ZMod n) := fun b ↦
    Finset.univ.filter fun x : ZMod n ↦ (k : ZMod n) * x = b.1
  let eL : ∀ b : ↥(A_Z ∪ B_Z),
      ↥(L_Z b) ≃ ↥((T.neighborFinset (eAB b).1).erase (parent (eAB b).1)) := fun b ↦
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, hL_Z_card b.1 b.2,
        hcard_fiber (eAB b).1 (eAB b).2])
  exact (tree2PartZ hk_even hk4).symm.trans ((tree2CanonIso eAB heAB_mem_A eL).trans
    (tree2PartT hT hk4 hv₀ hF hdeg_nbr hother haF hv₀a ha_inter))

/-- Let `T` be a finite tree, `k ≥ 4` be even, and `v₀` be a vertex of degree `k - 1` whose
neighbors all have degree `k + 1`. Suppose `F = {v | T.degree v = k + 1}` has cardinality
`2 * k - 1`, some `a ∈ F` satisfies `T.Adj v₀ a` and `(T.neighborFinset a ∩ F).card = k`, and
every `v ≠ v₀` outside `F` has degree `1`. Then `Fintype.card V = 2 * k ^ 2`,
`Nonempty (T ≃g k-G(ZMod (2 * k ^ 2)))`, and `T.diam = 5`. -/
theorem isTree_iso_mGraph_two_mul_sq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hk_even : Even k)
    (hk4 : 4 ≤ k) {v₀ : V} (hv₀ : T.degree v₀ = k - 1)
    (hF : (Finset.univ.filter fun v : V ↦ T.degree v = k + 1).card = 2 * k - 1)
    (ha : ∃ a ∈ Finset.univ.filter fun v : V ↦ T.degree v = k + 1,
      T.Adj v₀ a ∧
      (T.neighborFinset a ∩ (Finset.univ.filter fun v : V ↦ T.degree v = k + 1)).card = k)
    (hdeg_nbr : ∀ u, T.Adj v₀ u → T.degree u = k + 1)
    (hother : ∀ v : V, v ≠ v₀ → T.degree v ≠ k + 1 → T.degree v = 1) :
    Fintype.card V = 2 * k ^ 2 ∧
      Nonempty (T ≃g AddGroup.mGraph (ZMod (2 * k ^ 2)) k) ∧
      T.diam = 5 := by
  obtain ⟨a, haF, hv₀a, ha_inter⟩ := ha
  have hcard_V : Fintype.card V = 2 * k ^ 2 :=
    (tree2_structure hT hk4 hv₀ hF hdeg_nbr hother haF hv₀a ha_inter).2.2.2.2.2.2.2.2.2.2.2.2
  let eIso := tree2Iso hT hk_even hk4 hv₀ hF hdeg_nbr hother haF hv₀a ha_inter
  have hprime : ∀ p : ℕ, p.Prime → p ∣ 2 * k ^ 2 → p ∣ k := fun p hp hpn ↦
    (hp.dvd_mul.mp hpn).elim (fun hp2 ↦ hp2.trans (even_iff_two_dvd.mp hk_even))
      (fun hpk ↦ hp.dvd_of_dvd_pow hpk)
  have hk_pos : 0 < k := by omega
  have : NeZero (2 * k ^ 2) := ⟨by positivity⟩
  have hcdim := (ZMod.diam_mGraph_of_greatest_pow_dvd (n := 2 * k ^ 2) (k := k) (i := 2) (q := 2)
    (by nlinarith) ⟨2 * k, by ring⟩ hprime (by decide) rfl (by omega)
    (even_iff_two_dvd.mp hk_even)).2.2.1 rfl
  exact ⟨hcard_V, ⟨eIso.symm⟩, by rw [SimpleGraph.Iso.diam_eq eIso, hcdim.2]⟩

/-- Explicit orbit map on `Fin 32` whose orbit tree has `0` of degree `3`, `4` of degree `5`
adjacent to four other degree-`5` vertices (`3, 5, 6, 7`) and one leaf (`8`), `3` adjacent to
three leaves, and `1, 2, 5, 6, 7` each adjacent to four leaves. -/
def tree2CounterexampleMap (x : Fin 32) : Fin 32 :=
  if x.1 ≤ 3 then 0 else if x.1 = 4 then 3 else if x.1 ≤ 8 then 4
  else if x.1 ≤ 11 then 3 else if x.1 ≤ 15 then 1 else if x.1 ≤ 19 then 2
  else if x.1 ≤ 23 then 5 else if x.1 ≤ 27 then 6 else 7

/-- Definitional expansion of `SimpleGraph.tree2CounterexampleMap`. -/
lemma tree2CounterexampleMap_def (x : Fin 32) :
    tree2CounterexampleMap x =
      if x.1 ≤ 3 then 0 else if x.1 = 4 then 3 else if x.1 ≤ 8 then 4
      else if x.1 ≤ 11 then 3 else if x.1 ≤ 15 then 1 else if x.1 ≤ 19 then 2
      else if x.1 ≤ 23 then 5 else if x.1 ≤ 27 then 6 else 7 := rfl

/-- On `Fin 32`, `T := orbitGraph tree2CounterexampleMap` is a tree with `T.degree 0 = 4 - 1`,
`F = {v | T.degree v = 5}` of cardinality `7`, some `a ∈ F` (`a = 4`, not adjacent to `0`) having
`4` neighbors in `F`, all neighbors of `0` in `F`, and all other vertices of degree `1`, yet
`6 ≤ T.diam` (`T.diam ≠ 5`) and `IsEmpty (T ≃g 4-G(ZMod 32))`. -/
theorem tree2_counterexample_fin_32 :
    let T := orbitGraph tree2CounterexampleMap
    let F := Finset.univ.filter fun v : Fin 32 ↦ T.degree v = 4 + 1
    T.IsTree ∧
      Fintype.card (Fin 32) = 2 * 4 ^ 2 ∧
      Even 4 ∧ 3 ≤ T.degree 0 ∧ T.degree 0 = 4 - 1 ∧
      F.card = 2 * 4 - 1 ∧
      (∃ a ∈ F, (T.neighborFinset a ∩ F).card = 4) ∧
      (∀ u : Fin 32, T.Adj 0 u → T.degree u = 4 + 1) ∧
      (∀ v : Fin 32, v ≠ 0 → T.degree v ≠ 4 + 1 → T.degree v = 1) ∧
      6 ≤ T.diam ∧ T.diam ≠ 5 ∧
      IsEmpty (T ≃g AddGroup.mGraph (ZMod 32) 4) := by
  intro T F
  have hT : T.IsTree := orbitGraph_isTree_of_forall_iterate tree2CounterexampleMap 0
    (fun x ↦ ⟨4, by fin_cases x <;> rfl⟩) rfl
  let p : T.Walk (12 : Fin 32) (20 : Fin 32) :=
    Walk.cons (v := 1) (by decide) (Walk.cons (v := 0) (by decide)
      (Walk.cons (v := 3) (by decide) (Walk.cons (v := 4) (by decide)
        (Walk.cons (v := 5) (by decide) (Walk.cons (v := 20) (by decide) Walk.nil)))))
  have hp : p.IsPath := Walk.IsPath.mk' (by decide)
  have h6le : 6 ≤ T.diam := by
    simpa [p] using SimpleGraph.IsTree.isPath_length_le_diam hT hp
  have hiso_empty : IsEmpty (T ≃g AddGroup.mGraph (ZMod 32) 4) := ⟨fun e ↦ by
    have hprime : ∀ p : ℕ, p.Prime → p ∣ 32 → p ∣ 4 := fun q hq hq32 ↦
      (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 5 by exact hq32)).trans (by decide)
    have hdiam5 := ((ZMod.diam_mGraph_of_greatest_pow_dvd (n := 32) (k := 4) (i := 2) (q := 2)
      (by decide) (by decide) hprime (by decide) (by decide) (by decide)
      (by decide)).2.2.1 rfl).2
    have heq := SimpleGraph.Iso.diam_eq e; omega⟩
  exact ⟨hT, by decide, ⟨2, rfl⟩, by decide, by decide, by decide, ⟨4, by decide, by decide⟩,
    by decide, by decide, h6le, by omega, hiso_empty⟩

end SimpleGraph

end Papers.arxiv_2601_10830
