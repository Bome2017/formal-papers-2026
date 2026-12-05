module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daheng Ju, "A new kind of anti-foundation
   axioms", arXiv:2608.21682 (v1), https://arxiv.org/abs/2608.21682v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21682.Defs

/-!
# Standard Graph Families ($Q_n$, $G_\varnothing$, $J_1$, $J_2$) and Uniform Definability

Concrete pointed graphs and syntactic first-order formulas for Sections 4–6 of `arXiv:2608.21682`:
$Q_n$ / $Q_m$ (`qEdge`, `qGraph`, `qNat`), $G_\varnothing$ (`gEmpty`), $J_1$ (`j1Graph`),
$J_2$ (`j2Graph`), their APG/descendant/separation properties, and syntactic definability exports
(`eqNatEmbedB`, `isQEdgeB2`, `eqQGraphB`, `eqQNatB`, `eqGEmptyB`, `eqJ1GraphB`, `eqJ2GraphB`,
`uniformFODef_eq_*`).

## Source correspondence

* `main.tex` (`arXiv:2608.21682`): Section 4 (`355–404`, Fig. 1),
  Section 5 (`438–455`, Fig. 2; `530–557`, Fig. 3).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2608_21682

open FirstOrder FirstOrder.Language

/-! ### 1. Finite sets, `natEmbed` helpers, induction, and cardinality -/

section Helpers

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Explicit finite set `{x | x ∈ xs}` inside `V ⊨ zfcMinusTheory`. -/
noncomputable def finSet : List V → V
  | [] => emptySet hV
  | x :: xs => insertSet hV x (finSet xs)

theorem finSet_nil : finSet hV [] = emptySet hV := by rw [finSet]
theorem finSet_cons (x : V) (xs : List V) :
    finSet hV (x :: xs) = insertSet hV x (finSet hV xs) := by rw [finSet]
@[simp] theorem setMem_finSet_iff {xs : List V} {z : V} : z ∈ₛ finSet hV xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [finSet_nil, not_setMem_emptySet hV]
  | cons x xs ih => simp [finSet_cons, setMem_insertSet_iff, ih]

/-- Edge set `{(i^V, j^V) | (i, j) ∈ es}` inside `V ⊨ zfcMinusTheory`. -/
noncomputable def natEdgeList (es : List (ℕ × ℕ)) : V :=
  finSet hV (es.map fun ab ↦ kuratowskiPair hV (natEmbed hV ab.1) (natEmbed hV ab.2))

@[simp] theorem kuratowskiPair_mem_natEdgeList_iff {es : List (ℕ × ℕ)} {u w : V} :
    kuratowskiPair hV u w ∈ₛ natEdgeList hV es ↔
      ∃ ab ∈ es, u = natEmbed hV ab.1 ∧ w = natEmbed hV ab.2 := by
  rw [natEdgeList, setMem_finSet_iff, List.mem_map]
  exact ⟨fun ⟨ab, hab, h⟩ ↦
      let ⟨h1, h2⟩ := (kuratowskiPair_inj hV).mp h; ⟨ab, hab, h1.symm, h2.symm⟩,
    fun ⟨ab, hab, hu, hw⟩ ↦ ⟨ab, hab, hu ▸ hw ▸ rfl⟩⟩

@[simp] theorem natEmbed_mem_iff_lt {i j : ℕ} : natEmbed hV i ∈ₛ natEmbed hV j ↔ i < j :=
  ⟨fun h ↦ let ⟨_, hk, heq⟩ := (mem_natEmbed_iff hV).mp h; natEmbed_injective hV heq ▸ hk,
   fun h ↦ (mem_natEmbed_iff hV).mpr ⟨i, h, rfl⟩⟩

theorem natEmbed_mem_or_eq_iff_le {i j : ℕ} :
    (natEmbed hV i ∈ₛ natEmbed hV j ∨ natEmbed hV i = natEmbed hV j) ↔ i ≤ j := by
  rw [natEmbed_mem_iff_lt, (natEmbed_injective hV).eq_iff]
  exact ⟨fun h ↦ h.elim Nat.le_of_lt le_of_eq, Nat.lt_or_eq_of_le⟩

theorem natEmbed_one : natEmbed hV 1 = singletonSet hV (emptySet hV) :=
  ext_of_model hV fun z ↦ by
    rw [natEmbed_succ, natEmbed_zero, setMem_succSet_iff, setMem_singletonSet_iff,
      or_iff_right_iff_imp]
    exact fun hz ↦ (not_setMem_emptySet hV z hz).elim

private lemma natEmbed_ne_empty_of_pos {m : ℕ} (hm : 1 ≤ m) : natEmbed hV m ≠ emptySet hV :=
  fun h0 ↦ Nat.ne_of_gt hm (natEmbed_injective hV (h0.trans (natEmbed_zero hV).symm))

private lemma natEdgeList_isAPG_star {N : ℕ} {es : List (ℕ × ℕ)} (hN : 0 < N)
    (hb : ∀ ab ∈ es, ab.1 < N ∧ ab.2 < N) (hstar : ∀ k, 0 < k → k < N → (0, k) ∈ es) :
    IsAPG hV (mkGraph hV (natEmbed hV N) (natEdgeList hV es) (natEmbed hV 0)) := by
  have hv : ∀ i < N, natEmbed hV i ∈ₛ graphVert hV
      (mkGraph hV (natEmbed hV N) (natEdgeList hV es) (natEmbed hV 0)) := fun _ hi ↦
    (graphVert_mkGraph hV _ _ _).symm ▸ (natEmbed_mem_iff_lt hV).mpr hi
  refine isAPG_mkGraph hV ((isRelOn_iff hV).mpr fun p hp ↦ by
      rw [natEdgeList, setMem_finSet_iff, List.mem_map] at hp
      obtain ⟨_, hab, rfl⟩ := hp
      exact ⟨_, _, (natEmbed_mem_iff_lt hV).mpr (hb _ hab).1,
        (natEmbed_mem_iff_lt hV).mpr (hb _ hab).2, rfl⟩)
    ((natEmbed_mem_iff_lt hV).mpr hN) fun _ ha ↦ ?_
  obtain ⟨k, hk, rfl⟩ := (mem_natEmbed_iff hV).mp ha
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact reachableInGraph_self hV (hv 0 hN)
  · exact reachableInGraph_of_edge hV (hv 0 hN) (hv k hk) (by
      rw [graphEdge_mkGraph, kuratowskiPair_mem_natEdgeList_iff]
      exact ⟨(0, k), hstar k hpos hk, rfl, rfl⟩)

private lemma natEdgeList_mem_children_iff {N : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ ab ∈ es, ab.2 < N) {i : ℕ} {b : V} :
    b ∈ₛ graphChildren hV (mkGraph hV (natEmbed hV N) (natEdgeList hV es) (natEmbed hV 0))
        (natEmbed hV i) ↔ ∃ j : ℕ, (i, j) ∈ es ∧ b = natEmbed hV j := by
  rw [setMem_graphChildren_iff, graphVert_mkGraph, graphEdge_mkGraph,
    kuratowskiPair_mem_natEdgeList_iff]
  exact ⟨fun ⟨_, ⟨_, j⟩, hab, hi, hbj⟩ ↦ ⟨j, natEmbed_injective hV hi ▸ hab, hbj⟩,
    fun ⟨j, hij, hbj⟩ ↦ ⟨hbj ▸ (natEmbed_mem_iff_lt hV).mpr (hb _ hij), (i, j), hij, rfl, hbj⟩⟩

private lemma hasParent_descSubgraph_of_edge (g a p : V) (ha : a ∈ₛ graphVert hV g)
    (hp : p ∈ₛ graphVert hV (descSubgraph hV g a))
    (hpa : kuratowskiPair hV p a ∈ₛ graphEdge hV g) :
    HasParent hV (descSubgraph hV g a) (graphPoint hV (descSubgraph hV g a)) :=
  ⟨p, hp, by rw [graphPoint_descSubgraph, kuratowskiPair_mem_graphEdge_descSubgraph_iff]
             exact ⟨hpa, hp, (setMem_graphVert_descSubgraph_iff hV).mpr
               ⟨ha, reachableInGraph_self hV ha⟩⟩⟩

private lemma child_descSubgraph_of_mem {g a c : V} (hg : IsDirectedGraph hV g)
    (ha : a ∈ₛ graphVert hV g) (hc : c ∈ₛ graphChildren hV g a) :
    c ∈ₛ graphChildren hV (descSubgraph hV g a) (graphPoint hV (descSubgraph hV g a)) ∧
      descSubgraph hV (descSubgraph hV g a) c = descSubgraph hV g c := by
  have ha_sub : a ∈ₛ graphVert hV (descSubgraph hV g a) :=
    (setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha, reachableInGraph_self hV ha⟩
  obtain ⟨hcv, hed⟩ := (setMem_graphChildren_iff hV).mp hc
  exact ⟨by rwa [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha_sub],
    descSubgraph_descSubgraph hV hg ha
      ((setMem_graphVert_descSubgraph_iff hV).mpr ⟨hcv, reachableInGraph_of_edge hV ha hcv hed⟩)⟩

private lemma emptySet_mem_omega_of_ne {n : V} (hn : n ∈ₛ omegaSet hV) (hne : n ≠ emptySet hV) :
    emptySet hV ∈ₛ n := by
  rcases mem_omegaSet_trichotomy hV (emptySet_mem_omegaSet hV) hn with h | h | h
  exacts [h, (hne h.symm).elim, (not_setMem_emptySet hV _ h).elim]

private lemma reachableInGraph_induction {g a b p : V} {P : (Fin 2 → V) → Prop} (hP : FODefOn V P)
    (hbase : P ![p, a]) (hstep : ∀ x y : V, x ∈ₛ graphVert hV g →
      kuratowskiPair hV x y ∈ₛ graphEdge hV g → y ∈ₛ graphVert hV g → P ![p, x] → P ![p, y])
    (hr : ReachableInGraph hV g a b) : P ![p, b] := by
  obtain ⟨m, v, hm, hvMap, hv0, hvm, hvEdge⟩ := hr
  let R : (Fin 5 → V) → Prop := fun ys ↦ P (fun i : Fin 2 ↦ ys (![1, 4] i))
  have hR : ∀ (xs : Fin 4 → V) (y : V), R (Fin.snoc xs y) ↔ P ![xs 1, y] := fun _ _ ↦
    iff_of_eq (congrArg P (by ext i; fin_cases i <;> rfl))
  let Q : (Fin 4 → V) → Prop := fun xs ↦
    xs 3 ∈ₛ xs 2 → ∃ y : V, kuratowskiPair hV (xs 3) y ∈ₛ xs 0 ∧ R (Fin.snoc xs y)
  have hQ : FODefOn V Q := (FODefOn.of_mem 3 2).imp
    (((FODefOn.mem_kuratowskiPair hV 0 3 4).and (hP.relabel ![1, 4])).ex)
  have hsm : m ∈ₛ succSet hV m := (setMem_succSet_iff hV).mpr (Or.inr rfl)
  obtain ⟨y, hy_mem, hRy⟩ := omegaSet_induction hV hQ ![v, p, succSet hV m]
    (fun _ ↦ ⟨fnApp hV v (emptySet hV),
      (fnApp_mem_of_isMapInto hV hvMap (omegaSet_zero_mem_succ hV hm)).1,
      (hR _ _).mpr (hv0.symm ▸ hbase)⟩)
    (fun j _ ih hsj ↦ by
      have hjm : j ∈ₛ m := ((setMem_succSet_iff hV).mp hsj).elim
        (fun h ↦ (mem_omegaSet_isTransitiveSet hV hm).mem_trans h
          ((setMem_succSet_iff hV).mpr (Or.inr rfl)))
        (· ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl))
      have hjs : j ∈ₛ succSet hV m := (setMem_succSet_iff hV).mpr (Or.inl hjm)
      obtain ⟨y, hy, hRy⟩ := ih hjs; change kuratowskiPair hV j y ∈ₛ v at hy
      exact ⟨_, (fnApp_mem_of_isMapInto hV hvMap hsj).1, (hR _ _).mpr <|
        hstep _ _ (fnApp_mem_of_isMapInto hV hvMap hjs).2 (hvEdge j hjm)
          (fnApp_mem_of_isMapInto hV hvMap hsj).2
          ((fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hy).symm ▸ (hR _ y).mp hRy)⟩)
    m hm hsm
  change kuratowskiPair hV m y ∈ₛ v at hy_mem
  exact ((fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hy_mem).symm.trans hvm) ▸ (hR _ y).mp hRy

private lemma descSubgraph_vert_singleton_of_children {g a : V} (ha : a ∈ₛ graphVert hV g)
    (hch : ∀ y : V, y ∈ₛ graphChildren hV g a → y = a) :
    graphVert hV (descSubgraph hV g a) = singletonSet hV a := ext_of_model hV fun _ ↦ by
  rw [setMem_graphVert_descSubgraph_iff, setMem_singletonSet_iff]
  exact ⟨fun ⟨_, hr⟩ ↦ reachableInGraph_induction hV (FODefOn.of_eq 1 0) rfl
      (fun x _ _ hed hy hx ↦ by
        change x = a at hx; subst hx; exact hch _ ((setMem_graphChildren_iff hV).mpr ⟨hy, hed⟩))
      hr,
    fun h ↦ by subst h; exact ⟨ha, reachableInGraph_self hV ha⟩⟩

/-- An internal bijection between sets enumerated by `Fin n₁` and `Fin n₂` forces `n₁ = n₂`. -/
theorem nat_eq_of_isBijInto_enum {n₁ n₂ : ℕ} {f s₁ s₂ : V}
    (φ₁ : Fin n₁ → V) (h₁_mem : ∀ i, φ₁ i ∈ₛ s₁) (h₁_inj : Function.Injective φ₁)
    (h₁_surj : ∀ x, x ∈ₛ s₁ → ∃ i, φ₁ i = x)
    (φ₂ : Fin n₂ → V) (h₂_mem : ∀ j, φ₂ j ∈ₛ s₂) (h₂_inj : Function.Injective φ₂)
    (h₂_surj : ∀ y, y ∈ₛ s₂ → ∃ j, φ₂ j = y) (hf : IsBijInto hV f s₁ s₂) : n₁ = n₂ := by
  classical
  have le_of : ∀ {k₁ k₂ : ℕ} (P : Fin k₁ → Fin k₂ → Prop), (∀ i, ∃ j, P i j) →
      (∀ i₁ i₂ j, P i₁ j → P i₂ j → i₁ = i₂) → k₁ ≤ k₂ := fun P htot hinj ↦ by
    let g : Fin _ → Fin _ := fun i ↦ Classical.choose (htot i)
    simpa using Fintype.card_le_of_injective g fun i₁ i₂ h ↦
      hinj i₁ i₂ (g i₂) (h ▸ Classical.choose_spec (htot i₁)) (Classical.choose_spec (htot i₂))
  exact Nat.le_antisymm
    (le_of (fun i j ↦ fnApp hV f (φ₁ i) = φ₂ j)
      (fun i ↦ let ⟨j, hj⟩ := h₂_surj _ (fnApp_mem_of_isMapInto hV hf.isMapInto (h₁_mem i)).2
        ⟨j, hj.symm⟩)
      (fun i₁ i₂ _ h1 h2 ↦ h₁_inj <| (isInjOn_iff_fnApp hV hf.isMapInto).mp hf.isInjOn _ _
        (h₁_mem i₁) (h₁_mem i₂) (h1.trans h2.symm)))
    (le_of (fun j i ↦ fnApp hV f (φ₁ i) = φ₂ j)
      (fun j ↦ let ⟨x, hx, hfx⟩ :=
          (isSurjOnto_iff_fnApp hV hf.isMapInto).mp hf.isSurjOnto _ (h₂_mem j)
        let ⟨i, hi⟩ := h₁_surj x hx; ⟨i, hi.symm ▸ hfx⟩)
      (fun _ _ _ h1 h2 ↦ h₂_inj (h1.symm.trans h2)))

theorem eq_of_isBijInto_natEmbed {f : V} {m₁ m₂ : ℕ}
    (hf : IsBijInto hV f (natEmbed hV m₁) (natEmbed hV m₂)) : m₁ = m₂ :=
  nat_eq_of_isBijInto_enum hV
    (fun i : Fin m₁ ↦ natEmbed hV i.1) (fun i ↦ (natEmbed_mem_iff_lt hV).mpr i.2)
    (fun _ _ h ↦ Fin.ext (natEmbed_injective hV h))
    (fun _ hx ↦ let ⟨k, hk, h⟩ := (mem_natEmbed_iff hV).mp hx; ⟨⟨k, hk⟩, h.symm⟩)
    (fun j : Fin m₂ ↦ natEmbed hV j.1) (fun j ↦ (natEmbed_mem_iff_lt hV).mpr j.2)
    (fun _ _ h ↦ Fin.ext (natEmbed_injective hV h))
    (fun _ hy ↦ let ⟨k, hk, h⟩ := (mem_natEmbed_iff hV).mp hy; ⟨⟨k, hk⟩, h.symm⟩) hf

private noncomputable def rootExtEnum (m : ℕ) (i : Fin (m + 1)) : V :=
  if i.1 < m then natEmbed hV i.1 else freshElem hV (natEmbed hV m)

private lemma rootExtEnum_inj (m : ℕ) : Function.Injective (rootExtEnum hV m) := by
  intro i₁ i₂ heq; dsimp only [rootExtEnum] at heq; split_ifs at heq with h1 h2 h2
  · exact Fin.ext (natEmbed_injective hV heq)
  · exact (freshElem_not_setMem hV (natEmbed hV m) (heq ▸ (natEmbed_mem_iff_lt hV).mpr h1)).elim
  · exact (freshElem_not_setMem hV (natEmbed hV m)
      (heq.symm ▸ (natEmbed_mem_iff_lt hV).mpr h2)).elim
  · exact Fin.ext (by omega)

/-- Graph isomorphism preserves whether the root has a parent. -/
theorem hasParent_point_iff_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g') :
    HasParent hV g (graphPoint hV g) ↔ HasParent hV g' (graphPoint hV g') := by
  obtain ⟨hg, hg', f, hf⟩ := hiso
  refine ⟨fun ⟨u, hu, hed⟩ ↦ ⟨fnApp hV f u, (fnApp_mem_of_isMapInto hV hf.1.isMapInto hu).2,
      hf.2.1 ▸ (hf.2.2 u (graphPoint hV g) hu hg.point_mem).mp hed⟩, fun ⟨u', hu', hed'⟩ ↦ ?_⟩
  obtain ⟨u, hu, hfu⟩ := (isSurjOnto_iff_fnApp hV hf.1.isMapInto).mp hf.1.isSurjOnto u' hu'
  exact ⟨u, hu, (hf.2.2 u (graphPoint hV g) hu hg.point_mem).mpr (by rwa [hfu, hf.2.1])⟩

/-- Graph isomorphism preserves having a parentless point. -/
theorem hasParentlessPoint_iff_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g') :
    HasParentlessPoint hV g ↔ HasParentlessPoint hV g' := by
  simp only [hasParentlessPoint_iff]; exact not_congr (hasParent_point_iff_of_isGraphIso hV hiso)

end Helpers

/-! ### 2. The chain-of-loops family $Q_n$ and $Q_m$ -/

section QFamily

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Edge set of the chain-of-loops graph `qGraph hV n`. -/
noncomputable def qEdge (n : V) : V :=
  let φ : Language.set.BoundedFormula Empty 3 :=
    BoundedFormula.bdExB 0 (BoundedFormula.bdExB 0
      (isPairB (Fin.last 2).castSucc.castSucc (Fin.last 3).castSucc (Fin.last 4) ⊓
        (beq (Fin.last 4) (Fin.last 3).castSucc ⊔
          BoundedFormula.isSuccB (Fin.last 4) (Fin.last 3).castSucc)))
  sepFormulaSet hV φ ![n] (cartProd hV n n)

theorem setMem_qEdge_iff {n p : V} :
    p ∈ₛ qEdge hV n ↔ ∃ i j : V, i ∈ₛ n ∧ j ∈ₛ n ∧ p = kuratowskiPair hV i j ∧
      (j = i ∨ j = succSet hV i) := by
  dsimp only [qEdge]; rw [setMem_sepFormulaSet_iff, setMem_cartProd_iff]
  simp only [BoundedFormula.realize_bdExB, BoundedFormula.realize_inf,
    realize_isPairB_iff_isKuratowskiPair, BoundedFormula.realize_sup,
    BoundedFormula.realize_isSuccB, realize_beq, Fin.snoc_last, Fin.snoc_castSucc,
    isKuratowskiPair_iff_eq hV]
  exact ⟨fun ⟨_, i, hi, j, hj, hp, h⟩ ↦ ⟨i, j, hi, hj, hp, h.elim Or.inl
      (fun hs ↦ Or.inr (ext_of_model hV fun z ↦ (hs z).trans (setMem_succSet_iff hV).symm))⟩,
    fun ⟨i, j, hi, hj, hp, h⟩ ↦ ⟨⟨i, j, hi, hj, hp⟩, i, hi, j, hj, hp,
      h.elim Or.inl (fun h' ↦ Or.inr fun _ ↦ h' ▸ setMem_succSet_iff hV)⟩⟩

@[simp] theorem kuratowskiPair_mem_qEdge_iff {n i j : V} :
    kuratowskiPair hV i j ∈ₛ qEdge hV n ↔ i ∈ₛ n ∧ j ∈ₛ n ∧ (j = i ∨ j = succSet hV i) := by
  rw [setMem_qEdge_iff]
  exact ⟨fun ⟨_, _, hi, hj, heq, h⟩ ↦
      let ⟨h1, h2⟩ := (kuratowskiPair_inj hV).mp heq; ⟨h1 ▸ hi, h2 ▸ hj, h1 ▸ h2 ▸ h⟩,
    fun ⟨hi, hj, h⟩ ↦ ⟨i, j, hi, hj, rfl, h⟩⟩

/-- Pointed graph $Q_n$ on von Neumann ordinal `n` with point `0` and edges
`(i, j)` for `j = i ∨ j = succSet hV i`. -/
noncomputable def qGraph (n : V) : V := mkGraph hV n (qEdge hV n) (emptySet hV)
theorem qGraph_def (n : V) :
    qGraph hV n = mkGraph hV n (qEdge hV n) (emptySet hV) := by rw [qGraph]
/-- Standard finite graph $Q_m := Q_{m^V}$ for `m : ℕ`. -/
noncomputable def qNat (m : ℕ) : V := qGraph hV (natEmbed hV m)
theorem qNat_def (m : ℕ) : qNat hV m = qGraph hV (natEmbed hV m) := by rw [qNat]
@[simp] theorem graphVert_qGraph (n : V) : graphVert hV (qGraph hV n) = n := by
  rw [qGraph_def, graphVert_mkGraph]
@[simp] theorem graphEdge_qGraph (n : V) : graphEdge hV (qGraph hV n) = qEdge hV n := by
  rw [qGraph_def, graphEdge_mkGraph]
@[simp] theorem graphPoint_qGraph (n : V) : graphPoint hV (qGraph hV n) = emptySet hV := by
  rw [qGraph_def, graphPoint_mkGraph]
@[simp] theorem graphVert_qNat (m : ℕ) :
    graphVert hV (qNat hV m) = natEmbed hV m := graphVert_qGraph hV _
@[simp] theorem graphEdge_qNat (m : ℕ) :
    graphEdge hV (qNat hV m) = qEdge hV (natEmbed hV m) := graphEdge_qGraph hV _
@[simp] theorem graphPoint_qNat (m : ℕ) :
    graphPoint hV (qNat hV m) = emptySet hV := graphPoint_qGraph hV _

theorem isAPG_qGraph {n : V} (hn : n ∈ₛ omegaSet hV) (hne : n ≠ emptySet hV) :
    IsAPG hV (qGraph hV n) := by
  refine qGraph_def hV n ▸ isAPG_mkGraph hV ((isRelOn_iff hV).mpr fun p hp ↦
      let ⟨i, j, hi, hj, heq, _⟩ := (setMem_qEdge_iff hV).mp hp; ⟨i, j, hi, hj, heq⟩)
    (emptySet_mem_omega_of_ne hV hn hne) fun k hk ↦ ?_
  have hk_om := isTransitiveSet_omegaSet hV n hn k hk
  have hsub : ∀ j : V, j ∈ₛ succSet hV k → j ∈ₛ n := fun j hj ↦ ((setMem_succSet_iff hV).mp
    hj).elim (fun hjk ↦ (mem_omegaSet_isTransitiveSet hV hn).mem_trans hk hjk) (· ▸ hk)
  refine ⟨k, idFn hV (succSet hV k), hk_om, ?_, fnApp_idFn hV (omegaSet_zero_mem_succ hV hk_om),
    fnApp_idFn hV ((setMem_succSet_iff hV).mpr (Or.inr rfl)), fun j hj ↦ ?_⟩
  · rw [graphVert_mkGraph]; refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (setMem_idFn_iff hV).mp hp; exact ⟨x, x, hx, hsub x hx, rfl⟩
    · refine ⟨x, (setMem_idFn_iff hV).mpr ⟨x, hx, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨_, _, heq⟩ := (setMem_idFn_iff hV).mp hy
      exact ((kuratowskiPair_inj hV).mp heq).2.trans ((kuratowskiPair_inj hV).mp heq).1.symm
  · have hj_s : j ∈ₛ succSet hV k := (setMem_succSet_iff hV).mpr (Or.inl hj)
    have hsj_s := (omegaSet_succ_mem_or_eq hV hk_om hj).elim
      (fun h ↦ (setMem_succSet_iff hV).mpr (Or.inl h))
      (fun h ↦ (setMem_succSet_iff hV).mpr (Or.inr h))
    rw [graphEdge_mkGraph, fnApp_idFn hV hj_s, fnApp_idFn hV hsj_s, kuratowskiPair_mem_qEdge_iff]
    exact ⟨hsub j hj_s, hsub _ hsj_s, Or.inr rfl⟩

theorem isAPG_qNat {m : ℕ} (hm : 1 ≤ m) : IsAPG hV (qNat hV m) :=
  isAPG_qGraph hV (natEmbed_mem_omegaSet hV m) (natEmbed_ne_empty_of_pos hV hm)

theorem hasParent_qGraph_point {n : V} (hn : n ∈ₛ omegaSet hV) (hne : n ≠ emptySet hV) :
    HasParent hV (qGraph hV n) (graphPoint hV (qGraph hV n)) :=
  have h0 := emptySet_mem_omega_of_ne hV hn hne
  ⟨emptySet hV, (graphVert_qGraph hV n).symm ▸ h0, by
    rw [graphPoint_qGraph, graphEdge_qGraph, kuratowskiPair_mem_qEdge_iff]
    exact ⟨h0, h0, Or.inl rfl⟩⟩

theorem not_hasParentlessPoint_qGraph {n : V} (hn : n ∈ₛ omegaSet hV) (hne : n ≠ emptySet hV) :
    ¬ HasParentlessPoint hV (qGraph hV n) :=
  fun hp ↦ (hasParentlessPoint_iff hV).mp hp (hasParent_qGraph_point hV hn hne)

theorem hasParent_qNat_point {m : ℕ} (hm : 1 ≤ m) :
    HasParent hV (qNat hV m) (graphPoint hV (qNat hV m)) :=
  hasParent_qGraph_point hV (natEmbed_mem_omegaSet hV m) (natEmbed_ne_empty_of_pos hV hm)

theorem not_hasParentlessPoint_qNat {m : ℕ} (hm : 1 ≤ m) : ¬ HasParentlessPoint hV (qNat hV m) :=
  fun hp ↦ (hasParentlessPoint_iff hV).mp hp (hasParent_qNat_point hV hm)

theorem hasParentlessPoint_rootExt_qNat {m : ℕ} (hm : 1 ≤ m) :
    HasParentlessPoint hV (rootExt hV (qNat hV m)) :=
  hasParentlessPoint_rootExt hV (isAPG_qNat hV hm)

theorem setMem_graphChildren_qGraph_iff {n k b : V} :
    b ∈ₛ graphChildren hV (qGraph hV n) k ↔ k ∈ₛ n ∧ b ∈ₛ n ∧ (b = k ∨ b = succSet hV k) := by
  rw [setMem_graphChildren_iff, graphVert_qGraph, graphEdge_qGraph, kuratowskiPair_mem_qEdge_iff]
  exact ⟨fun ⟨hb, hk, _, h⟩ ↦ ⟨hk, hb, h⟩, fun ⟨hk, hb, h⟩ ↦ ⟨hb, hk, hb, h⟩⟩

theorem graphVert_qNat_one :
    graphVert hV (qNat hV 1) = singletonSet hV (emptySet hV) := by
  rw [graphVert_qNat, natEmbed_one]

theorem graphChildren_qNat_one :
    graphChildren hV (qNat hV 1) (emptySet hV) = singletonSet hV (emptySet hV) :=
  ext_of_model hV fun _ ↦ by
    rw [qNat_def, setMem_graphChildren_qGraph_iff, natEmbed_one, setMem_singletonSet_iff,
      setMem_singletonSet_iff]
    exact ⟨fun ⟨_, hb, _⟩ ↦ hb, fun h ↦ ⟨rfl, h, Or.inl h⟩⟩

theorem graphVert_descSubgraph_qGraph {n k b : V} (hn : n ∈ₛ omegaSet hV) (hk : k ∈ₛ n) :
    b ∈ₛ graphVert hV (descSubgraph hV (qGraph hV n) k) ↔ b ∈ₛ n ∧ (k ∈ₛ b ∨ k = b) := by
  rw [setMem_graphVert_descSubgraph_iff, graphVert_qGraph]
  have hn_tr := mem_omegaSet_isTransitiveSet hV hn
  refine ⟨fun ⟨hb, hr⟩ ↦ ⟨hb, ?_⟩, fun ⟨hb, hkb⟩ ↦ ⟨hb, ?_⟩⟩
  · refine reachableInGraph_induction hV ((FODefOn.of_mem 0 1).or (FODefOn.of_eq 0 1))
      (Or.inr rfl) (fun x y _ hed _ hkx ↦ ?_) hr
    rw [graphEdge_qGraph, kuratowskiPair_mem_qEdge_iff] at hed
    exact hed.2.2.elim (· ▸ hkx) (· ▸ Or.inl ((setMem_succSet_iff hV).mpr hkx))
  · rcases hkb with hlt | rfl
    · have hreachF : FODefOn V (fun xs : Fin 4 → V ↦
          (xs 1 ∈ₛ xs 3 ∧ xs 3 ∈ₛ xs 2) → ReachableInGraph hV (xs 0) (xs 1) (xs 3)) :=
        ((FODefOn.of_mem 1 3).and (FODefOn.of_mem 3 2)).imp
          ((FODefOn.of_formula (BoundedFormula.reachableInGraphB 0 1 3)).congr fun xs ↦
            BoundedFormula.realize_reachableInGraphB hV 0 1 3 Empty.elim xs)
      exact omegaSet_induction hV hreachF ![qGraph hV n, k, n]
        (fun h ↦ (not_setMem_emptySet hV k h.1).elim) (fun b' _ ih hpair ↦ by
          change (k ∈ₛ b' ∧ b' ∈ₛ n → ReachableInGraph hV (qGraph hV n) k b') at ih
          change (k ∈ₛ succSet hV b' ∧ succSet hV b' ∈ₛ n) at hpair
          change ReachableInGraph hV (qGraph hV n) k (succSet hV b')
          obtain ⟨hkb', hsb⟩ := hpair
          have hb'_n := hn_tr.mem_trans hsb ((setMem_succSet_iff hV).mpr (Or.inr rfl))
          have hed : kuratowskiPair hV b' (succSet hV b') ∈ₛ graphEdge hV (qGraph hV n) := by
            rw [graphEdge_qGraph, kuratowskiPair_mem_qEdge_iff]; exact ⟨hb'_n, hsb, Or.inr rfl⟩
          exact ((setMem_succSet_iff hV).mp hkb').elim
            (fun hlt' ↦ reachableInGraph_step hV (ih ⟨hlt', hb'_n⟩)
              ((graphVert_qGraph hV n).symm ▸ hsb) hed)
            (fun hkb_eq ↦ by
              rw [hkb_eq]; exact reachableInGraph_of_edge hV
                ((graphVert_qGraph hV n).symm ▸ hb'_n) ((graphVert_qGraph hV n).symm ▸ hsb) hed))
        b (isTransitiveSet_omegaSet hV n hn b hb) ⟨hlt, hb⟩
    · exact reachableInGraph_self hV ((graphVert_qGraph hV n).symm ▸ hk)

/-- Explicit shift bijection `(i + t) ↦ t` for `t < k` in `V`. -/
noncomputable def natShiftFn (i : ℕ) : ℕ → V
  | 0 => emptySet hV
  | k + 1 => insertSet hV (kuratowskiPair hV (natEmbed hV (i + k)) (natEmbed hV k))
      (natShiftFn i k)

theorem mem_natShiftFn_iff {i k : ℕ} {p : V} :
    p ∈ₛ natShiftFn hV i k ↔
      ∃ t < k, p = kuratowskiPair hV (natEmbed hV (i + t)) (natEmbed hV t) := by
  induction k with
  | zero => simp [natShiftFn, not_setMem_emptySet hV]
  | succ k ih =>
    rw [natShiftFn, setMem_insertSet_iff, ih]
    exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨k, Nat.lt_succ_self k, heq⟩)
        (fun ⟨t, ht, hp⟩ ↦ ⟨t, Nat.lt_succ_of_lt ht, hp⟩),
      fun ⟨t, ht, hp⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp ht).elim
        (fun hlt ↦ Or.inr ⟨t, hlt, hp⟩) (fun hkt ↦ Or.inl (hkt ▸ hp))⟩

theorem graphVert_descSubgraph_qNat_iff {m i : ℕ} (hi : i < m) {b : V} :
    b ∈ₛ graphVert hV (descSubgraph hV (qNat hV m) (natEmbed hV i)) ↔
      ∃ t < m - i, b = natEmbed hV (i + t) := by
  rw [qNat_def, graphVert_descSubgraph_qGraph hV (natEmbed_mem_omegaSet hV m)
    ((natEmbed_mem_iff_lt hV).mpr hi)]
  exact ⟨fun ⟨hb, hib⟩ ↦ let ⟨j, hj, he⟩ := (mem_natEmbed_iff hV).mp hb
      let hij := (natEmbed_mem_or_eq_iff_le hV).mp (he ▸ hib)
      ⟨j - i, Nat.sub_lt_sub_right hij hj, he.trans (by rw [Nat.add_sub_cancel' hij])⟩,
    fun ⟨t, ht, he⟩ ↦ ⟨he ▸ (natEmbed_mem_iff_lt hV).mpr (by omega),
      he ▸ (natEmbed_mem_or_eq_iff_le hV).mpr (Nat.le_add_right i t)⟩⟩

theorem isGraphIso_descSubgraph_qNat {m i : ℕ} (hi : i < m) :
    IsGraphIso hV (descSubgraph hV (qNat hV m) (natEmbed hV i)) (qNat hV (m - i)) := by
  let f := natShiftFn hV i (m - i)
  have hv₁ : ∀ b, b ∈ₛ graphVert hV (descSubgraph hV (qNat hV m) (natEmbed hV i)) ↔
      ∃ t < m - i, b = natEmbed hV (i + t) := fun _ ↦ graphVert_descSubgraph_qNat_iff hV hi
  have hf_map : IsMapInto hV f (graphVert hV (descSubgraph hV (qNat hV m) (natEmbed hV i)))
      (graphVert hV (qNat hV (m - i))) := (isMapInto_iff hV).mpr ⟨fun p hp ↦ by
      obtain ⟨t, ht, rfl⟩ := (mem_natShiftFn_iff hV).mp hp
      exact ⟨_, _, (hv₁ _).mpr ⟨t, ht, rfl⟩,
        (graphVert_qNat hV _).symm ▸ (natEmbed_mem_iff_lt hV).mpr ht, rfl⟩,
    fun x hx ↦ by
      obtain ⟨t, ht, rfl⟩ := (hv₁ x).mp hx
      refine ⟨natEmbed hV t, (mem_natShiftFn_iff hV).mpr ⟨t, ht, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨t', _, heq⟩ := (mem_natShiftFn_iff hV).mp hy
      obtain ⟨hi_eq, hy_eq⟩ := (kuratowskiPair_inj hV).mp heq
      rw [hy_eq, Nat.add_left_cancel (natEmbed_injective hV hi_eq)]⟩
  have hf_app : ∀ t < m - i, fnApp hV f (natEmbed hV (i + t)) = natEmbed hV t := fun t ht ↦
    fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) ((mem_natShiftFn_iff hV).mpr ⟨t, ht, rfl⟩)
  refine ⟨isAPG_descSubgraph hV (isAPG_qNat hV (by omega)).isDirectedGraph
      ((graphVert_qNat hV m).symm ▸ (natEmbed_mem_iff_lt hV).mpr hi),
    isAPG_qNat hV (Nat.sub_pos_of_lt hi), f, (isBijInto_iff_fnApp hV).mpr ⟨hf_map,
      fun x₁ x₂ hx₁ hx₂ heq ↦ by
        obtain ⟨t₁, ht₁, rfl⟩ := (hv₁ x₁).mp hx₁; obtain ⟨t₂, ht₂, rfl⟩ := (hv₁ x₂).mp hx₂
        rw [hf_app t₁ ht₁, hf_app t₂ ht₂] at heq; rw [natEmbed_injective hV heq],
      fun y hy ↦ by
        rw [graphVert_qNat] at hy; obtain ⟨t, ht, rfl⟩ := (mem_natEmbed_iff hV).mp hy
        exact ⟨_, (hv₁ _).mpr ⟨t, ht, rfl⟩, hf_app t ht⟩⟩,
    by rw [graphPoint_descSubgraph, graphPoint_qNat, ← natEmbed_zero hV, ← Nat.add_zero i]
       exact hf_app 0 (Nat.sub_pos_of_lt hi),
    fun a b ha hb ↦ by
      obtain ⟨t₁, ht₁, rfl⟩ := (hv₁ a).mp ha; obtain ⟨t₂, ht₂, rfl⟩ := (hv₁ b).mp hb
      rw [hf_app t₁ ht₁, hf_app t₂ ht₂, kuratowskiPair_mem_graphEdge_descSubgraph_iff,
        graphEdge_qNat, kuratowskiPair_mem_qEdge_iff, graphEdge_qNat,
        kuratowskiPair_mem_qEdge_iff, ← natEmbed_succ, ← natEmbed_succ]
      simp only [(natEmbed_injective hV).eq_iff, natEmbed_mem_iff_lt]
      exact ⟨fun ⟨⟨_, _, h⟩, _, _⟩ ↦ ⟨ht₁, ht₂, by omega⟩,
        fun ⟨_, _, h⟩ ↦ ⟨⟨by omega, by omega, by omega⟩, ha, hb⟩⟩⟩

theorem not_isGraphIso_qNat_of_ne {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    ¬ IsGraphIso hV (qNat hV m₁) (qNat hV m₂) := fun ⟨_, _, _, hf⟩ ↦
  hne (eq_of_isBijInto_natEmbed hV (by have h := hf.1; rwa [graphVert_qNat, graphVert_qNat] at h))

private lemma rootExt_qNat_mem_and_surj {m : ℕ} (hm : 1 ≤ m) :
    (∀ i : Fin (m + 1), rootExtEnum hV m i ∈ₛ graphVert hV (rootExt hV (qNat hV m))) ∧
    (∀ x, x ∈ₛ graphVert hV (rootExt hV (qNat hV m)) →
      ∃ i : Fin (m + 1), rootExtEnum hV m i = x) := by
  have hp := hasParent_qNat_point hV hm; refine ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
  · rw [rootExt_of_hasParent hV hp]; dsimp only
    rw [graphVert_mkGraph, setMem_unionSet_iff, setMem_singletonSet_iff, graphVert_qNat]
    dsimp only [rootExtEnum]; split_ifs with hi
    exacts [Or.inl ((natEmbed_mem_iff_lt hV).mpr hi), Or.inr rfl]
  · rw [rootExt_of_hasParent hV hp] at hx; dsimp only at hx
    rw [graphVert_mkGraph, setMem_unionSet_iff, setMem_singletonSet_iff, graphVert_qNat] at hx
    rcases hx with h | rfl
    · obtain ⟨k, hk, rfl⟩ := (mem_natEmbed_iff hV).mp h
      exact ⟨⟨k, Nat.lt_succ_of_lt hk⟩, by simp [rootExtEnum, hk]⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, by simp [rootExtEnum]⟩

theorem not_isGraphIso_rootExt_qNat_of_ne {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hne : m₁ ≠ m₂) :
    ¬ IsGraphIso hV (rootExt hV (qNat hV m₁)) (rootExt hV (qNat hV m₂)) := fun ⟨_, _, _, hf⟩ ↦
  hne (Nat.succ.inj (nat_eq_of_isBijInto_enum hV
    (rootExtEnum hV m₁) (rootExt_qNat_mem_and_surj hV hm₁).1 (rootExtEnum_inj hV m₁)
    (rootExt_qNat_mem_and_surj hV hm₁).2 (rootExtEnum hV m₂) (rootExt_qNat_mem_and_surj hV hm₂).1
    (rootExtEnum_inj hV m₂) (rootExt_qNat_mem_and_surj hV hm₂).2 hf.1))

theorem not_isGraphIso_qNat_rootExt {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ¬ IsGraphIso hV (qNat hV m₁) (rootExt hV (qNat hV m₂)) := fun hiso ↦
  (hasParentlessPoint_iff hV).mp (hasParentlessPoint_rootExt_qNat hV hm₂)
    ((hasParent_point_iff_of_isGraphIso hV hiso).mp (hasParent_qNat_point hV hm₁))

theorem not_starIso_qNat_of_ne {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hne : m₁ ≠ m₂) :
    ¬ starIso hV (qNat hV m₁) (qNat hV m₂) := fun h ↦
  not_isGraphIso_rootExt_qNat_of_ne hV hm₁ hm₂ hne h.2.2

theorem isGraphSimExt_starIso_qNat {m : ℕ} (hm : 1 ≤ m) :
    IsGraphSimExt hV (starIso hV) (qNat hV m) := by
  refine ⟨isAPG_qNat hV hm, fun a₁ a₂ ha₁ ha₂ hstar ↦ ?_⟩
  rw [graphVert_qNat] at ha₁ ha₂
  obtain ⟨i₁, hi₁, rfl⟩ := (mem_natEmbed_iff hV).mp ha₁
  obtain ⟨i₂, hi₂, rfl⟩ := (mem_natEmbed_iff hV).mp ha₂
  have hreg := isRegularGraphRel_starIso hV
  have h12 := hreg.trans (hreg.symm (hreg.of_isGraphIso (isGraphIso_descSubgraph_qNat hV hi₁)))
    (hreg.trans hstar (hreg.of_isGraphIso (isGraphIso_descSubgraph_qNat hV hi₂)))
  have heq : m - i₁ = m - i₂ := by_contra fun hne ↦
    not_starIso_qNat_of_ne hV (Nat.sub_pos_of_lt hi₁) (Nat.sub_pos_of_lt hi₂) hne h12
  rw [show i₁ = i₂ by omega]

theorem not_isGraphExt_rootExt_qNat_one : ¬ IsGraphExt hV (rootExt hV (qNat hV 1)) := by
  intro hext; have hp := hasParent_qNat_point hV (le_refl 1)
  have h1 : ∀ w, w ∈ₛ natEmbed hV 1 ↔ w = emptySet hV := fun w ↦ by
    rw [natEmbed_one, setMem_singletonSet_iff]
  have hpS_ne : freshElem hV (natEmbed hV 1) ≠ emptySet hV :=
    fun h ↦ freshElem_not_setMem hV (natEmbed hV 1) (h ▸ (h1 _).mpr rfl)
  have hch : ∀ w, w = freshElem hV (natEmbed hV 1) ∨ w = emptySet hV →
      graphChildren hV (rootExt hV (qNat hV 1)) w = singletonSet hV (emptySet hV) :=
    fun w hw ↦ ext_of_model hV fun _ ↦ by
      rw [setMem_graphChildren_iff, setMem_singletonSet_iff, rootExt_of_hasParent hV hp]
      dsimp only
      rw [graphVert_mkGraph, graphEdge_mkGraph, setMem_unionSet_iff, setMem_unionSet_iff,
        setMem_singletonSet_iff, setMem_cartProd_iff, graphVert_qNat, graphPoint_qNat,
        graphChildren_qNat_one, graphEdge_qNat, kuratowskiPair_mem_qEdge_iff, h1, h1]
      refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, hu, _⟩ ↦ hu) fun ⟨_, _, _, hy, heq⟩ ↦
          ((kuratowskiPair_inj hV).mp heq).2 ▸ ((setMem_singletonSet_iff hV).mp hy),
        fun hu ↦ by subst hu; refine ⟨Or.inl rfl, hw.elim (fun h ↦ h ▸ Or.inr ⟨_, _,
          (setMem_singletonSet_iff hV).mpr rfl, (setMem_singletonSet_iff hV).mpr rfl, rfl⟩)
          (fun h ↦ h ▸ Or.inl ⟨rfl, rfl, Or.inl rfl⟩)⟩⟩
  have hv : ∀ w, w = freshElem hV (natEmbed hV 1) ∨ w = emptySet hV →
      w ∈ₛ graphVert hV (rootExt hV (qNat hV 1)) := fun w hw ↦ by
    rw [rootExt_of_hasParent hV hp]; dsimp only
    rw [graphVert_mkGraph, setMem_unionSet_iff, setMem_singletonSet_iff, graphVert_qNat, h1]
    exact hw.symm
  exact hpS_ne (hext.2 _ _ (hv _ (Or.inl rfl)) (hv _ (Or.inr rfl))
    ((hch _ (Or.inl rfl)).trans (hch _ (Or.inr rfl)).symm))

theorem isQuasiSimExt_rootExt_qNat_one (sim : V → V → Prop) :
    IsQuasiSimExt hV sim (rootExt hV (qNat hV 1)) := by
  have hp := hasParent_qNat_point hV (le_refl 1)
  refine ⟨isAPG_rootExt hV (isAPG_qNat hV (le_refl 1)), fun a₁ a₂ ha₁ h1 ha₂ h2 _ ↦ ?_⟩
  rw [rootExt_of_hasParent hV hp] at ha₁ h1 ha₂ h2; dsimp only at ha₁ h1 ha₂ h2
  rw [graphPoint_mkGraph, graphVert_qNat_one] at h1 h2
  rw [graphVert_mkGraph, setMem_unionSet_iff, setMem_singletonSet_iff, graphVert_qNat_one,
    setMem_singletonSet_iff] at ha₁ ha₂
  rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl
  exacts [rfl, (h2 rfl).elim, (h1 rfl).elim, (h1 rfl).elim]

theorem descSubgraph_rootExt_qNat_mem {m : ℕ} (hm : 1 ≤ m) {a : V}
    (ha : a ∈ₛ graphVert hV (rootExt hV (qNat hV m))) :
    a = graphPoint hV (rootExt hV (qNat hV m)) ∨
      ∃ i < m, a = natEmbed hV i ∧
        descSubgraph hV (rootExt hV (qNat hV m)) a =
          descSubgraph hV (qNat hV m) (natEmbed hV i) := by
  have hp := hasParent_qNat_point hV hm
  have ha' := ha; rw [rootExt_of_hasParent hV hp] at ha'; dsimp only at ha'
  rw [graphVert_mkGraph, setMem_unionSet_iff, setMem_singletonSet_iff, graphVert_qNat] at ha'
  rcases ha' with ha_m | rfl
  · obtain ⟨i, hi, rfl⟩ := (mem_natEmbed_iff hV).mp ha_m
    exact Or.inr ⟨i, hi, rfl,
      descSubgraph_rootExt_of_mem hV (isAPG_qNat hV hm) ((graphVert_qNat hV m).symm ▸ ha_m) hp⟩
  · exact Or.inl <| by
      rw [rootExt_of_hasParent hV hp]; dsimp only; rw [graphPoint_mkGraph, graphVert_qNat]

end QFamily

/-! ### 3. The empty canonical picture $G_\varnothing$ -/

section GEmptySection

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- The 1-vertex loopless canonical picture
$G_\varnothing := \mathrm{canonicalPic}(\varnothing)$. -/
noncomputable def gEmpty : V := canonicalPic hV (emptySet hV)
theorem gEmpty_def : gEmpty hV = canonicalPic hV (emptySet hV) := by rw [gEmpty]
theorem isAPG_gEmpty : IsAPG hV (gEmpty hV) := isAPG_canonicalPic hV (emptySet hV)
theorem isExactPic_gEmpty : IsExactPic hV (gEmpty hV) := isExactPic_canonicalPic hV (emptySet hV)
theorem isGraphExt_gEmpty : IsGraphExt hV (gEmpty hV) :=
  isGraphExt_canonicalPic hV (emptySet hV)
@[simp] theorem graphPoint_gEmpty : graphPoint hV (gEmpty hV) = emptySet hV := by
  rw [gEmpty_def, graphPoint_canonicalPic]
@[simp] theorem graphVert_gEmpty : graphVert hV (gEmpty hV) = singletonSet hV (emptySet hV) := by
  rw [gEmpty_def, graphVert_canonicalPic, trcl_singletonSet, trcl_emptySet]
  exact ext_of_model hV fun z ↦ by
    rw [setMem_unionSet_iff, or_iff_left_iff_imp]
    exact fun hz ↦ (not_setMem_emptySet hV z hz).elim
@[simp] theorem graphEdge_gEmpty : graphEdge hV (gEmpty hV) = emptySet hV :=
  ext_of_model hV fun p ↦ ⟨fun hp ↦ by
      obtain ⟨a, _, ha, -, rfl⟩ := ((isRelOn_iff hV).mp (isAPG_gEmpty hV).edge_isRelOn) p hp
      rw [gEmpty_def, kuratowskiPair_mem_graphEdge_canonicalPic_iff] at hp
      rw [graphVert_gEmpty, setMem_singletonSet_iff] at ha
      exact (not_setMem_emptySet hV _ (ha ▸ hp.2.2)).elim,
    fun hp ↦ (not_setMem_emptySet hV p hp).elim⟩
@[simp] theorem graphChildren_gEmpty :
    graphChildren hV (gEmpty hV) (emptySet hV) = emptySet hV :=
  ext_of_model hV fun b ↦ ⟨fun hb ↦
      (not_setMem_emptySet hV _
        (graphEdge_gEmpty hV ▸ ((setMem_graphChildren_iff hV).mp hb).2)).elim,
    fun hb ↦ (not_setMem_emptySet hV b hb).elim⟩

theorem hasParentlessPoint_gEmpty : HasParentlessPoint hV (gEmpty hV) := by
  rw [hasParentlessPoint_iff, hasParent_iff]
  rintro ⟨_, -, hed⟩; rw [graphEdge_gEmpty] at hed; exact not_setMem_emptySet hV _ hed

@[simp] theorem descSubgraphSet_gEmpty :
    descSubgraphSet hV (gEmpty hV) = singletonSet hV (gEmpty hV) :=
  ext_of_model hV fun h ↦ by
    rw [setMem_descSubgraphSet_iff, setMem_singletonSet_iff, graphVert_gEmpty]
    refine ⟨fun ⟨a, ha, hh⟩ ↦ ?_, fun hh ↦ ?_⟩
    · rw [setMem_singletonSet_iff] at ha; subst ha
      rw [hh, ← graphPoint_gEmpty hV, descSubgraph_point hV (isAPG_gEmpty hV)]
    · subst hh; exact ⟨emptySet hV, (setMem_singletonSet_iff hV).mpr rfl,
        (graphPoint_gEmpty hV ▸ descSubgraph_point hV (isAPG_gEmpty hV)).symm⟩

theorem not_isGraphIso_gEmpty_qNat {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsGraphIso hV (gEmpty hV) (qNat hV m) := fun hiso ↦
  not_hasParentlessPoint_qNat hV hm
    ((hasParentlessPoint_iff_of_isGraphIso hV hiso).mp (hasParentlessPoint_gEmpty hV))

theorem not_approxRel_gEmpty_qNat {m : ℕ} (hm : 1 ≤ m) :
    ¬ approxRel hV (gEmpty hV) (qNat hV m) := fun ⟨_, _, _, hbwd⟩ ↦ by
  have h0_ch : emptySet hV ∈ₛ graphChildren hV (qNat hV m) (graphPoint hV (qNat hV m)) := by
    rw [graphPoint_qNat, qNat_def, setMem_graphChildren_qGraph_iff]
    exact ⟨(natEmbed_mem_iff_lt hV).mpr hm, (natEmbed_mem_iff_lt hV).mpr hm, Or.inl rfl⟩
  obtain ⟨a, ha, _⟩ := hbwd _ h0_ch
  rw [graphPoint_gEmpty, graphChildren_gEmpty] at ha; exact not_setMem_emptySet hV a ha

theorem not_isGraphIso_gEmpty_rootExt_qNat {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsGraphIso hV (gEmpty hV) (rootExt hV (qNat hV m)) := fun ⟨_, _, _, hf⟩ ↦ by
  have heq := nat_eq_of_isBijInto_enum hV
    (fun _ : Fin 1 ↦ emptySet hV) (fun _ ↦ by rw [graphVert_gEmpty, setMem_singletonSet_iff])
    (fun a b _ ↦ Subsingleton.elim a b)
    (fun _ hx ↦ ⟨0, ((graphVert_gEmpty hV ▸ setMem_singletonSet_iff hV).mp hx).symm⟩)
    (rootExtEnum hV m) (rootExt_qNat_mem_and_surj hV hm).1 (rootExtEnum_inj hV m)
    (rootExt_qNat_mem_and_surj hV hm).2 hf.1
  omega

theorem not_starIso_gEmpty_qNat {m : ℕ} (hm : 1 ≤ m) :
    ¬ starIso hV (gEmpty hV) (qNat hV m) := fun ⟨_, _, hiso⟩ ↦ by
  rw [rootExt_of_not_hasParent hV ((hasParentlessPoint_iff hV).mp (hasParentlessPoint_gEmpty hV))]
    at hiso
  exact not_isGraphIso_gEmpty_rootExt_qNat hV hm hiso

end GEmptySection

/-! ### 4. The 2-vertex counterexample $J_1$ -/

section J1Section

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Edge set of the 2-vertex graph $J_1$ (`0 → 0`, `0 → 1`, `1 → 0`). -/
noncomputable def j1Edge : V := natEdgeList hV [(0, 0), (0, 1), (1, 0)]
theorem j1Edge_def : j1Edge hV = natEdgeList hV [(0, 0), (0, 1), (1, 0)] := by rw [j1Edge]
/-- The 2-vertex graph $J_1$ with vertices `{0, 1}`, point `0`, and
edges `(0,0), (0,1), (1,0)`. -/
noncomputable def j1Graph : V := mkGraph hV (natEmbed hV 2) (j1Edge hV) (natEmbed hV 0)
theorem j1Graph_def : j1Graph hV = mkGraph hV (natEmbed hV 2) (j1Edge hV) (natEmbed hV 0) := by
  rw [j1Graph]
@[simp] theorem graphVert_j1Graph : graphVert hV (j1Graph hV) = natEmbed hV 2 := by
  rw [j1Graph_def, graphVert_mkGraph]
@[simp] theorem graphEdge_j1Graph : graphEdge hV (j1Graph hV) = j1Edge hV := by
  rw [j1Graph_def, graphEdge_mkGraph]
@[simp] theorem graphPoint_j1Graph : graphPoint hV (j1Graph hV) = natEmbed hV 0 := by
  rw [j1Graph_def, graphPoint_mkGraph]

@[simp] theorem kuratowskiPair_mem_j1Edge_iff {u w : V} :
    kuratowskiPair hV u w ∈ₛ j1Edge hV ↔
      (u = natEmbed hV 0 ∧ w = natEmbed hV 0) ∨ (u = natEmbed hV 0 ∧ w = natEmbed hV 1) ∨
        (u = natEmbed hV 1 ∧ w = natEmbed hV 0) := by
  rw [j1Edge_def, kuratowskiPair_mem_natEdgeList_iff]; simp [List.mem_cons]

theorem isAPG_j1Graph : IsAPG hV (j1Graph hV) := by
  rw [j1Graph_def, j1Edge_def]
  exact natEdgeList_isAPG_star hV (by decide) (by decide) fun k _ hk ↦ by
    obtain rfl : k = 1 := by omega
    decide

theorem graphChildren_j1Graph_zero :
    graphChildren hV (j1Graph hV) (natEmbed hV 0) = finSet hV [natEmbed hV 0, natEmbed hV 1] :=
  ext_of_model hV fun _ ↦ by
    rw [j1Graph_def, j1Edge_def, natEdgeList_mem_children_iff hV (by decide), setMem_finSet_iff]
    simp [List.mem_cons]

theorem graphChildren_j1Graph_one :
    graphChildren hV (j1Graph hV) (natEmbed hV 1) = singletonSet hV (natEmbed hV 0) :=
  ext_of_model hV fun _ ↦ by
    rw [j1Graph_def, j1Edge_def, natEdgeList_mem_children_iff hV (by decide),
      setMem_singletonSet_iff]
    simp [List.mem_cons]

theorem graphVert_descSubgraph_j1Graph {a : V} (ha : a ∈ₛ graphVert hV (j1Graph hV)) :
    graphVert hV (descSubgraph hV (j1Graph hV) a) = natEmbed hV 2 := ext_of_model hV fun b ↦ by
  rw [setMem_graphVert_descSubgraph_iff, graphVert_j1Graph]
  refine ⟨fun h ↦ h.1, fun hb ↦ ⟨hb, ?_⟩⟩
  rw [graphVert_j1Graph] at ha; obtain ⟨i, hi, rfl⟩ := (mem_natEmbed_iff hV).mp ha
  obtain ⟨j, hj, rfl⟩ := (mem_natEmbed_iff hV).mp hb
  have hv : ∀ k < 2, natEmbed hV k ∈ₛ graphVert hV (j1Graph hV) := fun _ hk ↦
    (graphVert_j1Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr hk
  by_cases hij : i = j
  · subst hij; exact reachableInGraph_self hV (hv i hi)
  · refine reachableInGraph_of_edge hV (hv i hi) (hv j hj) ?_
    rw [graphEdge_j1Graph, kuratowskiPair_mem_j1Edge_iff]
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)]

theorem hasParent_descSubgraph_j1Graph {a : V} (ha : a ∈ₛ graphVert hV (j1Graph hV)) :
    HasParent hV (descSubgraph hV (j1Graph hV) a)
      (graphPoint hV (descSubgraph hV (j1Graph hV) a)) := by
  have ha' := ha; rw [graphVert_j1Graph] at ha'
  obtain ⟨k, hk, rfl⟩ := (mem_natEmbed_iff hV).mp ha'
  refine hasParent_descSubgraph_of_edge hV _ _ _ ha
    ((graphVert_descSubgraph_j1Graph hV ha).symm ▸
      (natEmbed_mem_iff_lt hV).mpr (by decide : 0 < 2)) ?_
  rw [graphEdge_j1Graph, kuratowskiPair_mem_j1Edge_iff]
  exact (by omega : k = 0 ∨ k = 1).elim (fun h ↦ Or.inl ⟨rfl, h ▸ rfl⟩)
    (fun h ↦ Or.inr (Or.inl ⟨rfl, h ▸ rfl⟩))

theorem hasParent_j1Graph_point : HasParent hV (j1Graph hV) (graphPoint hV (j1Graph hV)) := by
  have hp := hasParent_descSubgraph_j1Graph hV
    ((graphVert_j1Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide : 0 < 2))
  rwa [← graphPoint_j1Graph hV, descSubgraph_point hV (isAPG_j1Graph hV)] at hp

theorem not_hasParentlessPoint_descSubgraph_j1Graph {a : V}
    (ha : a ∈ₛ graphVert hV (j1Graph hV)) :
    ¬ HasParentlessPoint hV (descSubgraph hV (j1Graph hV) a) :=
  fun hp ↦ (hasParentlessPoint_iff hV).mp hp (hasParent_descSubgraph_j1Graph hV ha)

theorem not_isGraphIso_descSubgraph_j1Graph_gEmpty {a : V}
    (ha : a ∈ₛ graphVert hV (j1Graph hV)) :
    ¬ IsGraphIso hV (descSubgraph hV (j1Graph hV) a) (gEmpty hV) := fun hiso ↦
  not_hasParentlessPoint_descSubgraph_j1Graph hV ha
    ((hasParentlessPoint_iff_of_isGraphIso hV hiso).mpr (hasParentlessPoint_gEmpty hV))

theorem not_isGraphIso_j1Graph_gEmpty : ¬ IsGraphIso hV (j1Graph hV) (gEmpty hV) := fun hiso ↦
  (hasParentlessPoint_iff hV).mp (hasParentlessPoint_gEmpty hV)
    ((hasParent_point_iff_of_isGraphIso hV hiso).mp (hasParent_j1Graph_point hV))

theorem not_isGraphIso_descSubgraph_j1Graph_qNat_one {a : V}
    (ha : a ∈ₛ graphVert hV (j1Graph hV)) :
    ¬ IsGraphIso hV (descSubgraph hV (j1Graph hV) a) (qNat hV 1) := fun ⟨_, _, _, hf⟩ ↦
  (by decide : 2 ≠ 1) (eq_of_isBijInto_natEmbed hV (by
    have h := hf.1; rwa [graphVert_descSubgraph_j1Graph hV ha, graphVert_qNat] at h))

theorem not_isGraphIso_j1Graph_qNat_one : ¬ IsGraphIso hV (j1Graph hV) (qNat hV 1) := by
  have h := not_isGraphIso_descSubgraph_j1Graph_qNat_one hV
    ((graphVert_j1Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide : 0 < 2))
  rwa [← graphPoint_j1Graph hV, descSubgraph_point hV (isAPG_j1Graph hV)] at h

theorem not_isGraphIso_j1Graph_rootExt_qNat {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsGraphIso hV (j1Graph hV) (rootExt hV (qNat hV m)) := fun hiso ↦
  (hasParentlessPoint_iff hV).mp (hasParentlessPoint_rootExt_qNat hV hm)
    ((hasParent_point_iff_of_isGraphIso hV hiso).mp (hasParent_j1Graph_point hV))

theorem not_isGraphIso_descSubgraph_j1Graph :
    ¬ IsGraphIso hV (descSubgraph hV (j1Graph hV) (natEmbed hV 0))
      (descSubgraph hV (j1Graph hV) (natEmbed hV 1)) := by
  intro ⟨_, _, f, hf⟩
  have h0_v : natEmbed hV 0 ∈ₛ graphVert hV (j1Graph hV) :=
    (graphVert_j1Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide)
  have h0s : natEmbed hV 0 ∈ₛ graphVert hV (descSubgraph hV (j1Graph hV) (natEmbed hV 0)) :=
    (setMem_graphVert_descSubgraph_iff hV).mpr ⟨h0_v, reachableInGraph_self hV h0_v⟩
  have hed := (hf.2.2 _ _ h0s h0s).mp ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr
    ⟨by rw [graphEdge_j1Graph, kuratowskiPair_mem_j1Edge_iff]; exact Or.inl ⟨rfl, rfl⟩, h0s, h0s⟩)
  have hf0 := hf.2.1; rw [graphPoint_descSubgraph, graphPoint_descSubgraph] at hf0
  rw [hf0, kuratowskiPair_mem_graphEdge_descSubgraph_iff, graphEdge_j1Graph,
    kuratowskiPair_mem_j1Edge_iff] at hed
  rcases hed.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;>
    exact (by decide : 1 ≠ 0) (natEmbed_injective hV h)

theorem descSubgraphSet_j1Graph :
    descSubgraphSet hV (j1Graph hV) =
      finSet hV [descSubgraph hV (j1Graph hV) (natEmbed hV 0),
        descSubgraph hV (j1Graph hV) (natEmbed hV 1)] := ext_of_model hV fun _ ↦ by
  rw [setMem_descSubgraphSet_iff, graphVert_j1Graph, setMem_finSet_iff, List.mem_cons,
    List.mem_singleton]
  exact ⟨fun ⟨a, ha, he⟩ ↦ let ⟨k, hk, h⟩ := (mem_natEmbed_iff hV).mp ha
      (by omega : k = 0 ∨ k = 1).elim (fun h0 ↦ Or.inl (he.trans (h0 ▸ h ▸ rfl)))
        (fun h1 ↦ Or.inr (he.trans (h1 ▸ h ▸ rfl))),
    fun h ↦ h.elim (· ▸ ⟨_, (natEmbed_mem_iff_lt hV).mpr (by decide), rfl⟩)
      (· ▸ ⟨_, (natEmbed_mem_iff_lt hV).mpr (by decide), rfl⟩)⟩

end J1Section

/-! ### 5. The 4-vertex counterexample $J_2$ -/

section J2Section

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Edge set of the 4-vertex graph $J_2$ on `{0, 1, 2, 3}` (`a, b, c, d`). -/
noncomputable def j2Edge : V := natEdgeList hV [(0, 1), (0, 2), (0, 3), (1, 0), (1, 3), (2, 2)]
theorem j2Edge_def :
    j2Edge hV = natEdgeList hV [(0, 1), (0, 2), (0, 3), (1, 0), (1, 3), (2, 2)] := by rw [j2Edge]
/-- The 4-vertex graph $J_2$ with vertices `{0, 1, 2, 3}`, point `0`, and
edges `0 → 1, 0 → 2, 0 → 3, 1 → 0, 1 → 3, 2 → 2`. -/
noncomputable def j2Graph : V := mkGraph hV (natEmbed hV 4) (j2Edge hV) (natEmbed hV 0)
theorem j2Graph_def : j2Graph hV = mkGraph hV (natEmbed hV 4) (j2Edge hV) (natEmbed hV 0) := by
  rw [j2Graph]
@[simp] theorem graphVert_j2Graph : graphVert hV (j2Graph hV) = natEmbed hV 4 := by
  rw [j2Graph_def, graphVert_mkGraph]
@[simp] theorem graphEdge_j2Graph : graphEdge hV (j2Graph hV) = j2Edge hV := by
  rw [j2Graph_def, graphEdge_mkGraph]
@[simp] theorem graphPoint_j2Graph : graphPoint hV (j2Graph hV) = natEmbed hV 0 := by
  rw [j2Graph_def, graphPoint_mkGraph]

@[simp] theorem kuratowskiPair_mem_j2Edge_iff {u w : V} :
    kuratowskiPair hV u w ∈ₛ j2Edge hV ↔
      (u = natEmbed hV 0 ∧ (w = natEmbed hV 1 ∨ w = natEmbed hV 2 ∨ w = natEmbed hV 3)) ∨
        (u = natEmbed hV 1 ∧ (w = natEmbed hV 0 ∨ w = natEmbed hV 3)) ∨
        (u = natEmbed hV 2 ∧ w = natEmbed hV 2) := by
  rw [j2Edge_def, kuratowskiPair_mem_natEdgeList_iff]; simp [List.mem_cons]; tauto

theorem isAPG_j2Graph : IsAPG hV (j2Graph hV) := by
  rw [j2Graph_def, j2Edge_def]
  exact natEdgeList_isAPG_star hV (by decide) (by decide) fun k _ hk ↦ by
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> decide

theorem setMem_graphChildren_j2Graph_zero_iff {b : V} :
    b ∈ₛ graphChildren hV (j2Graph hV) (natEmbed hV 0) ↔
      b = natEmbed hV 1 ∨ b = natEmbed hV 2 ∨ b = natEmbed hV 3 := by
  rw [j2Graph_def, j2Edge_def, natEdgeList_mem_children_iff hV (by decide)]; simp [List.mem_cons]

theorem setMem_graphChildren_j2Graph_one_iff {b : V} :
    b ∈ₛ graphChildren hV (j2Graph hV) (natEmbed hV 1) ↔
      b = natEmbed hV 0 ∨ b = natEmbed hV 3 := by
  rw [j2Graph_def, j2Edge_def, natEdgeList_mem_children_iff hV (by decide)]; simp [List.mem_cons]

theorem setMem_graphChildren_j2Graph_two_iff {b : V} :
    b ∈ₛ graphChildren hV (j2Graph hV) (natEmbed hV 2) ↔ b = natEmbed hV 2 := by
  rw [j2Graph_def, j2Edge_def, natEdgeList_mem_children_iff hV (by decide)]; simp [List.mem_cons]

theorem graphChildren_j2Graph_three :
    graphChildren hV (j2Graph hV) (natEmbed hV 3) = emptySet hV := ext_of_model hV fun b ↦ by
  rw [j2Graph_def, j2Edge_def, natEdgeList_mem_children_iff hV (by decide)]
  simp [List.mem_cons, not_setMem_emptySet hV]

theorem graphVert_descSubgraph_j2Graph_zero :
    graphVert hV (descSubgraph hV (j2Graph hV) (natEmbed hV 0)) = natEmbed hV 4 := by
  rw [← graphPoint_j2Graph hV, descSubgraph_point hV (isAPG_j2Graph hV), graphVert_j2Graph]

theorem graphVert_descSubgraph_j2Graph_one :
    graphVert hV (descSubgraph hV (j2Graph hV) (natEmbed hV 1)) = natEmbed hV 4 :=
  ext_of_model hV fun _ ↦ by
    rw [setMem_graphVert_descSubgraph_iff, graphVert_j2Graph]
    refine ⟨fun h ↦ h.1, fun hb ↦ ⟨hb, ?_⟩⟩
    obtain ⟨k, hk, rfl⟩ := (mem_natEmbed_iff hV).mp hb
    have hv : ∀ i < 4, natEmbed hV i ∈ₛ graphVert hV (j2Graph hV) := fun _ hi ↦
      (graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr hi
    have h10 : ReachableInGraph hV (j2Graph hV) (natEmbed hV 1) (natEmbed hV 0) :=
      reachableInGraph_of_edge hV (hv 1 (by decide)) (hv 0 (by decide))
        (by rw [graphEdge_j2Graph, kuratowskiPair_mem_j2Edge_iff]; simp)
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    exacts [h10, reachableInGraph_self hV (hv 1 (by decide)),
      reachableInGraph_step hV h10 (hv 2 (by decide))
        (by rw [graphEdge_j2Graph, kuratowskiPair_mem_j2Edge_iff]; simp),
      reachableInGraph_of_edge hV (hv 1 (by decide)) (hv 3 (by decide))
        (by rw [graphEdge_j2Graph, kuratowskiPair_mem_j2Edge_iff]; simp)]

theorem graphVert_descSubgraph_j2Graph_two :
    graphVert hV (descSubgraph hV (j2Graph hV) (natEmbed hV 2)) =
      singletonSet hV (natEmbed hV 2) :=
  descSubgraph_vert_singleton_of_children hV
    ((graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide))
    fun _ ↦ (setMem_graphChildren_j2Graph_two_iff hV).mp

theorem graphVert_descSubgraph_j2Graph_three :
    graphVert hV (descSubgraph hV (j2Graph hV) (natEmbed hV 3)) =
      singletonSet hV (natEmbed hV 3) :=
  descSubgraph_vert_singleton_of_children hV
    ((graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide))
    fun y hy ↦ ((not_setMem_emptySet hV y) (graphChildren_j2Graph_three hV ▸ hy)).elim

theorem hasParent_descSubgraph_j2Graph_zero :
    HasParent hV (descSubgraph hV (j2Graph hV) (natEmbed hV 0))
      (graphPoint hV (descSubgraph hV (j2Graph hV) (natEmbed hV 0))) :=
  hasParent_descSubgraph_of_edge hV (j2Graph hV) (natEmbed hV 0) (natEmbed hV 1)
    ((graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide))
    ((graphVert_descSubgraph_j2Graph_zero hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide))
    (by rw [graphEdge_j2Graph, kuratowskiPair_mem_j2Edge_iff]; simp)

theorem hasParent_descSubgraph_j2Graph_one :
    HasParent hV (descSubgraph hV (j2Graph hV) (natEmbed hV 1))
      (graphPoint hV (descSubgraph hV (j2Graph hV) (natEmbed hV 1))) :=
  hasParent_descSubgraph_of_edge hV (j2Graph hV) (natEmbed hV 1) (natEmbed hV 0)
    ((graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide))
    ((graphVert_descSubgraph_j2Graph_one hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide))
    (by rw [graphEdge_j2Graph, kuratowskiPair_mem_j2Edge_iff]; simp)

theorem hasParent_descSubgraph_j2Graph_two :
    HasParent hV (descSubgraph hV (j2Graph hV) (natEmbed hV 2))
      (graphPoint hV (descSubgraph hV (j2Graph hV) (natEmbed hV 2))) :=
  hasParent_descSubgraph_of_edge hV (j2Graph hV) (natEmbed hV 2) (natEmbed hV 2)
    ((graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide))
    ((graphVert_descSubgraph_j2Graph_two hV).symm ▸ (setMem_singletonSet_iff hV).mpr rfl)
    (by rw [graphEdge_j2Graph, kuratowskiPair_mem_j2Edge_iff]; simp)

theorem hasParentlessPoint_descSubgraph_j2Graph_three :
    HasParentlessPoint hV (descSubgraph hV (j2Graph hV) (natEmbed hV 3)) := by
  rw [hasParentlessPoint_iff, hasParent_iff, graphPoint_descSubgraph]
  rintro ⟨u, hu, hed⟩
  rw [graphVert_descSubgraph_j2Graph_three, setMem_singletonSet_iff] at hu; subst hu
  have hed' := ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp hed).1
  rw [graphEdge_j2Graph, kuratowskiPair_mem_j2Edge_iff] at hed'
  rcases hed' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
    exact False.elim (by have := natEmbed_injective hV h; omega)

private lemma j2_not_bisim_lt {sim : V → V → Prop} (hb : IsBisimGraphRel hV sim)
    {i j : ℕ} (hij : i < j) (hj4 : j < 4) :
    ¬ sim (descSubgraph hV (j2Graph hV) (natEmbed hV i))
      (descSubgraph hV (j2Graph hV) (natEmbed hV j)) := by
  have hmem : ∀ k < 4, natEmbed hV k ∈ₛ graphVert hV (j2Graph hV) := fun _ hk ↦
    (graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr hk
  have hpt_ch : ∀ k < 4, graphChildren hV (descSubgraph hV (j2Graph hV) (natEmbed hV k))
        (graphPoint hV (descSubgraph hV (j2Graph hV) (natEmbed hV k))) =
      graphChildren hV (j2Graph hV) (natEmbed hV k) := fun _ hk ↦ by
    rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV
      ((setMem_graphVert_descSubgraph_iff hV).mpr
        ⟨hmem _ hk, reachableInGraph_self hV (hmem _ hk)⟩)]
  have hch := fun {k : ℕ} (hk : k < 4) c
      (hc : c ∈ₛ graphChildren hV (j2Graph hV) (natEmbed hV k)) ↦
    child_descSubgraph_of_mem hV (isAPG_j2Graph hV).isDirectedGraph (hmem k hk) hc
  have hnd : ∀ {s : V → V → Prop}, IsBisimGraphRel hV s → ∀ k < 3,
      ¬ s (descSubgraph hV (j2Graph hV) (natEmbed hV k))
        (descSubgraph hV (j2Graph hV) (natEmbed hV 3)) := fun hb' k hk hsim ↦ by
    have hc : ∃ c, c ∈ₛ graphChildren hV (j2Graph hV) (natEmbed hV k) := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      exacts [⟨_, (setMem_graphChildren_j2Graph_zero_iff hV).mpr (Or.inl rfl)⟩,
        ⟨_, (setMem_graphChildren_j2Graph_one_iff hV).mpr (Or.inl rfl)⟩,
        ⟨_, (setMem_graphChildren_j2Graph_two_iff hV).mpr rfl⟩]
    obtain ⟨c, hc⟩ := hc; obtain ⟨x, hx, _⟩ := (hb'.2 _ _ hsim).1 c (hch (by omega) c hc).1
    rw [hpt_ch 3 (by decide), graphChildren_j2Graph_three] at hx
    exact not_setMem_emptySet hV x hx
  have hn2 : ∀ {s : V → V → Prop}, IsBisimGraphRel hV s → ∀ k < 2,
      ¬ s (descSubgraph hV (j2Graph hV) (natEmbed hV k))
        (descSubgraph hV (j2Graph hV) (natEmbed hV 2)) := fun hb' k hk hsim ↦ by
    have h3k : natEmbed hV 3 ∈ₛ graphChildren hV (j2Graph hV) (natEmbed hV k) :=
      (by omega : k = 0 ∨ k = 1).elim
        (· ▸ (setMem_graphChildren_j2Graph_zero_iff hV).mpr (Or.inr (Or.inr rfl)))
        (· ▸ (setMem_graphChildren_j2Graph_one_iff hV).mpr (Or.inr rfl))
    obtain ⟨x, hx, hsub_sim⟩ := (hb'.2 _ _ hsim).1 _ (hch (by omega) _ h3k).1
    rw [hpt_ch 2 (by decide), setMem_graphChildren_j2Graph_two_iff] at hx; subst hx
    rw [(hch (by omega) _ h3k).2,
      (hch (by decide) _ ((setMem_graphChildren_j2Graph_two_iff hV).mpr rfl)).2] at hsub_sim
    exact hnd hb'.symm 2 (by decide) hsub_sim
  rcases (by omega : j = 3 ∨ (j = 2 ∧ i < 2) ∨ (i = 0 ∧ j = 1)) with rfl | ⟨rfl, hi⟩ | ⟨rfl, rfl⟩
  · exact hnd hb i (by omega)
  · exact hn2 hb i hi
  · intro hsim
    have h20 : natEmbed hV 2 ∈ₛ graphChildren hV (j2Graph hV) (natEmbed hV 0) :=
      (setMem_graphChildren_j2Graph_zero_iff hV).mpr (Or.inr (Or.inl rfl))
    obtain ⟨y, hy, hsub_sim⟩ := (hb.2 _ _ hsim).1 _ (hch (by decide) _ h20).1
    rw [hpt_ch 1 (by decide), setMem_graphChildren_j2Graph_one_iff] at hy
    rcases hy with rfl | rfl
    · rw [(hch (by decide) _ h20).2, (hch (by decide) _
        ((setMem_graphChildren_j2Graph_one_iff hV).mpr (Or.inl rfl))).2] at hsub_sim
      exact hn2 hb.symm 0 (by decide) hsub_sim
    · rw [(hch (by decide) _ h20).2, (hch (by decide) _
        ((setMem_graphChildren_j2Graph_one_iff hV).mpr (Or.inr rfl))).2] at hsub_sim
      exact hnd hb 2 (by decide) hsub_sim

/-- Any bisimulation relation `sim` separates all 4 descendant subgraphs of $J_2$, hence $J_2$ is
`sim`-extensional. -/
theorem isGraphSimExt_j2Graph_of_isBisimGraphRel {sim : V → V → Prop}
    (hbisim : IsBisimGraphRel hV sim) : IsGraphSimExt hV sim (j2Graph hV) := by
  refine ⟨isAPG_j2Graph hV, fun a₁ a₂ ha₁ ha₂ hsim ↦ ?_⟩
  rw [graphVert_j2Graph] at ha₁ ha₂
  obtain ⟨i, hi, rfl⟩ := (mem_natEmbed_iff hV).mp ha₁
  obtain ⟨j, hj, rfl⟩ := (mem_natEmbed_iff hV).mp ha₂
  rcases lt_trichotomy i j with hij | rfl | hji
  exacts [(j2_not_bisim_lt hV hbisim hij hj hsim).elim, rfl,
    (j2_not_bisim_lt hV hbisim.symm hji hi hsim).elim]

theorem isGraphIsoExt_j2Graph : IsGraphIsoExt hV (j2Graph hV) :=
  ⟨isAPG_j2Graph hV,
    (isGraphSimExt_j2Graph_of_isBisimGraphRel hV (isBisimGraphRel_isGraphIso hV)).2⟩

theorem isGraphExt_j2Graph : IsGraphExt hV (j2Graph hV) :=
  (isGraphExt_iff_approxExt hV).mpr
    (isGraphSimExt_j2Graph_of_isBisimGraphRel hV (isBisimGraphRel_approxRel hV))

theorem isGraphSimExt_starIso_j2Graph : IsGraphSimExt hV (starIso hV) (j2Graph hV) :=
  isGraphSimExt_j2Graph_of_isBisimGraphRel hV (isBisimGraphRel_starIso hV)

theorem not_bisim_descSubgraph_j2Graph {sim : V → V → Prop} (hbisim : IsBisimGraphRel hV sim)
    {i j : ℕ} (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    ¬ sim (descSubgraph hV (j2Graph hV) (natEmbed hV i))
      (descSubgraph hV (j2Graph hV) (natEmbed hV j)) := fun h ↦
  hne (natEmbed_injective hV ((isGraphSimExt_j2Graph_of_isBisimGraphRel hV hbisim).2 _ _
    ((graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr hi)
    ((graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr hj) h))

theorem not_isGraphIso_descSubgraph_j2Graph {i j : ℕ} (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    ¬ IsGraphIso hV (descSubgraph hV (j2Graph hV) (natEmbed hV i))
      (descSubgraph hV (j2Graph hV) (natEmbed hV j)) :=
  not_bisim_descSubgraph_j2Graph hV (isBisimGraphRel_isGraphIso hV) hi hj hne

theorem not_approxRel_descSubgraph_j2Graph {i j : ℕ} (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    ¬ approxRel hV (descSubgraph hV (j2Graph hV) (natEmbed hV i))
      (descSubgraph hV (j2Graph hV) (natEmbed hV j)) :=
  not_bisim_descSubgraph_j2Graph hV (isBisimGraphRel_approxRel hV) hi hj hne

theorem not_starIso_descSubgraph_j2Graph {i j : ℕ} (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    ¬ starIso hV (descSubgraph hV (j2Graph hV) (natEmbed hV i))
      (descSubgraph hV (j2Graph hV) (natEmbed hV j)) :=
  not_bisim_descSubgraph_j2Graph hV (isBisimGraphRel_starIso hV) hi hj hne

end J2Section

/-! ### 6. Syntactic `BoundedFormula` and `UniformFODef` builders -/

section Formulas

open BoundedFormula

private lemma realize_isEmptyB_eq {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (e : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isEmptyB e).Realize v xs ↔ xs e = emptySet hV := by
  rw [realize_isEmptyB]
  exact ⟨fun h ↦ ext_of_model hV fun z ↦ ⟨fun hz ↦ (h z hz).elim,
      fun hz ↦ (not_setMem_emptySet hV z hz).elim⟩, fun h z ↦ h ▸ not_setMem_emptySet hV z⟩

private lemma realize_isSuccB_eq {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (s x : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isSuccB s x).Realize v xs ↔ xs s = succSet hV (xs x) := by
  rw [realize_isSuccB]
  exact ⟨fun h ↦ ext_of_model hV fun z ↦ (h z).trans (setMem_succSet_iff hV).symm,
    fun h z ↦ h ▸ setMem_succSet_iff hV⟩

/-- Syntactic formula asserting `xs x = natEmbed hV m` for standard `m : ℕ`. -/
def eqNatEmbedB : ℕ → {n : ℕ} → Fin n → Language.set.BoundedFormula Empty n
  | 0, _, x => isEmptyB x
  | m + 1, _, x => letExistsB (eqNatEmbedB m (Fin.last _)) (isSuccB x.castSucc (Fin.last _))

@[simp] theorem realize_eqNatEmbedB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (m : ℕ) {n : ℕ} (x : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqNatEmbedB m x).Realize v xs ↔ xs x = natEmbed hV m := by
  induction m generalizing n with
  | zero => simp [eqNatEmbedB, natEmbed_zero, realize_isEmptyB_eq hV]
  | succ m ih =>
    simp only [eqNatEmbedB, realize_letExistsB, ih, realize_isSuccB_eq hV,
      Fin.snoc_last, Fin.snoc_castSucc, natEmbed_succ]
    exact ⟨fun ⟨_, hy, hx⟩ ↦ hx.trans (hy ▸ rfl), fun h ↦ ⟨_, rfl, h⟩⟩

/-- Syntactic 2-variable formula asserting `xs 0 = qEdge hV (xs 1)`. -/
def isQEdgeB2 : Language.set.BoundedFormula Empty 2 :=
  let memPair : Language.set.BoundedFormula Empty 5 :=
    isPairB (Fin.last 2).castSucc.castSucc (Fin.last 3).castSucc (Fin.last 4) ⊓
      (beq (Fin.last 4) (Fin.last 3).castSucc ⊔ isSuccB (Fin.last 4) (Fin.last 3).castSucc)
  ((bmem (Fin.last 2) (0 : Fin 2).castSucc).iff
    (bdExB (1 : Fin 2).castSucc (bdExB (1 : Fin 2).castSucc.castSucc memPair))).all

@[simp] theorem realize_isQEdgeB2 {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (v : Empty → V) (xs : Fin 2 → V) :
    isQEdgeB2.Realize v xs ↔ xs 0 = qEdge hV (xs 1) := by
  simp only [isQEdgeB2, realize_all, realize_iff, realize_bmem, realize_bdExB, realize_inf,
    realize_isPairB_iff_isKuratowskiPair, realize_sup, realize_beq, realize_isSuccB_eq hV,
    Fin.snoc_last, Fin.snoc_castSucc, isKuratowskiPair_iff_eq hV]
  refine ⟨fun h ↦ ext_of_model hV fun p ↦ (h p).trans ?_,
    fun h p ↦ by rw [h]; simp [setMem_qEdge_iff]⟩
  rw [setMem_qEdge_iff]; exact ⟨fun ⟨i, hi, j, hj, hp, h'⟩ ↦ ⟨i, j, hi, hj, hp, h'⟩,
    fun ⟨i, j, hi, hj, hp, h'⟩ ↦ ⟨i, hi, j, hj, hp, h'⟩⟩

/-- Syntactic formula asserting `xs q = qGraph hV (xs m)`. -/
def eqQGraphB {n : ℕ} (q m : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 (letExistsB (isEmptyB (Fin.last 2))
    (letExistsB (plug2 isQEdgeB2 (Fin.last 3) (1 : Fin 2).castSucc.castSucc)
      (isTripleB (0 : Fin 2).castSucc.castSucc (1 : Fin 2).castSucc.castSucc
        (Fin.last 3) (Fin.last 2).castSucc))) q m

@[simp] theorem realize_eqQGraphB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (q m : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqQGraphB q m).Realize v xs ↔ xs q = qGraph hV (xs m) := by
  simp only [eqQGraphB, realize_plug2, realize_letExistsB, realize_isEmptyB_eq hV,
    realize_isQEdgeB2 hV, realize_isTripleB, isKuratowskiPair_iff_eq hV, Fin.snoc_last,
    Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one, qGraph_def, mkGraph_def]
  exact ⟨fun ⟨_, rfl, _, rfl, _, rfl, hq⟩ ↦ hq, fun h ↦ ⟨_, rfl, _, rfl, _, rfl, h⟩⟩

/-- Syntactic formula asserting `xs q = qNat hV m` for standard `m : ℕ`. -/
def eqQNatB (m : ℕ) {n : ℕ} (q : Fin n) : Language.set.BoundedFormula Empty n :=
  letExistsB (eqNatEmbedB m (Fin.last n)) (eqQGraphB q.castSucc (Fin.last n))

@[simp] theorem realize_eqQNatB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (m : ℕ) {n : ℕ} (q : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqQNatB m q).Realize v xs ↔ xs q = qNat hV m := by
  simp only [eqQNatB, realize_letExistsB, realize_eqNatEmbedB hV, realize_eqQGraphB hV,
    Fin.snoc_last, Fin.snoc_castSucc, qNat_def]
  exact ⟨fun ⟨_, rfl, hq⟩ ↦ hq, fun h ↦ ⟨_, rfl, h⟩⟩

/-- Syntactic formula asserting `xs g = gEmpty hV`. -/
def eqGEmptyB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  letExistsB (isEmptyB (Fin.last n)) (eqCanonicalPicB g.castSucc (Fin.last n))

@[simp] theorem realize_eqGEmptyB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqGEmptyB g).Realize v xs ↔ xs g = gEmpty hV := by
  simp only [eqGEmptyB, realize_letExistsB, realize_isEmptyB_eq hV, realize_eqCanonicalPicB hV,
    Fin.snoc_last, Fin.snoc_castSucc, gEmpty_def]
  exact ⟨fun ⟨_, rfl, hg⟩ ↦ hg, fun h ↦ ⟨_, rfl, h⟩⟩

private def memEdgeListB {m : ℕ} (p : Fin m) :
    List (ℕ × ℕ) → Language.set.BoundedFormula Empty m
  | [] => ⊥
  | (a, b) :: es =>
    letExistsB (eqNatEmbedB a (Fin.last m))
      (letExistsB (eqNatEmbedB b (Fin.last (m + 1)))
        (isPairB p.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m + 1)))) ⊔
      memEdgeListB p es

private lemma realize_memEdgeListB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {m : ℕ} (p : Fin m) (es : List (ℕ × ℕ)) (v : Empty → V)
    (xs : Fin m → V) :
    (memEdgeListB p es).Realize v xs ↔
      ∃ ab ∈ es, xs p = kuratowskiPair hV (natEmbed hV ab.1) (natEmbed hV ab.2) := by
  induction es with
  | nil => simp [memEdgeListB]
  | cons ab es ih =>
    simp only [memEdgeListB, realize_sup, realize_letExistsB, realize_eqNatEmbedB hV,
      realize_isPairB_iff_isKuratowskiPair, isKuratowskiPair_iff_eq hV, Fin.snoc_last,
      Fin.snoc_castSucc, ih, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun ⟨_, rfl, _, rfl, hp⟩ ↦ ⟨ab, Or.inl rfl, hp⟩)
        (fun ⟨ab', hmem, hp⟩ ↦ ⟨ab', Or.inr hmem, hp⟩),
      fun ⟨ab', hmem, hp⟩ ↦ hmem.elim (fun heq ↦ Or.inl ⟨_, rfl, _, rfl, heq ▸ hp⟩)
        (fun hmem' ↦ Or.inr ⟨ab', hmem', hp⟩)⟩

private def eqFinNatGraphB (N : ℕ) (es : List (ℕ × ℕ)) {n : ℕ} (g : Fin n) :
    Language.set.BoundedFormula Empty n :=
  plug1 (letExistsB (eqNatEmbedB N (Fin.last 1))
    (letExistsB (eqNatEmbedB 0 (Fin.last 2))
      (letExistsB (((bmem (Fin.last 4) (Fin.last 3).castSucc).iff
          (memEdgeListB (Fin.last 4) es)).all)
        (isTripleB (0 : Fin 1).castSucc.castSucc.castSucc
          (Fin.last 1).castSucc.castSucc (Fin.last 3) (Fin.last 2).castSucc)))) g

private lemma realize_eqFinNatGraphB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (N : ℕ) (es : List (ℕ × ℕ)) {n : ℕ} (g : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (eqFinNatGraphB N es g).Realize v xs ↔
      xs g = mkGraph hV (natEmbed hV N) (natEdgeList hV es) (natEmbed hV 0) := by
  simp only [eqFinNatGraphB, realize_plug1, realize_letExistsB, realize_eqNatEmbedB hV,
    realize_all, realize_iff, realize_bmem, realize_memEdgeListB hV, realize_isTripleB,
    isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero]
  have hE : ∀ p, p ∈ₛ natEdgeList hV es ↔
      ∃ ab ∈ es, p = kuratowskiPair hV (natEmbed hV ab.1) (natEmbed hV ab.2) := fun p ↦ by
    simp only [natEdgeList, setMem_finSet_iff, List.mem_map, eq_comm]
  refine ⟨?_, fun h ↦ ⟨_, rfl, _, rfl, natEdgeList hV es, hE, _, rfl, by rwa [← mkGraph_def]⟩⟩
  rintro ⟨_, rfl, _, rfl, e, he, _, rfl, hg⟩
  rwa [ext_of_model hV (fun p ↦ (he p).trans (hE p).symm), ← mkGraph_def] at hg

/-- Syntactic formula asserting `xs g = j1Graph hV`. -/
def eqJ1GraphB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  eqFinNatGraphB 2 [(0, 0), (0, 1), (1, 0)] g

@[simp] theorem realize_eqJ1GraphB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqJ1GraphB g).Realize v xs ↔ xs g = j1Graph hV := by
  rw [eqJ1GraphB, realize_eqFinNatGraphB hV, j1Graph_def, j1Edge_def]

/-- Syntactic formula asserting `xs g = j2Graph hV`. -/
def eqJ2GraphB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  eqFinNatGraphB 4 [(0, 1), (0, 2), (0, 3), (1, 0), (1, 3), (2, 2)] g

@[simp] theorem realize_eqJ2GraphB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqJ2GraphB g).Realize v xs ↔ xs g = j2Graph hV := by
  rw [eqJ2GraphB, realize_eqFinNatGraphB hV, j2Graph_def, j2Edge_def]

theorem uniformFODef_eq_natEmbed (m : ℕ) {n : ℕ} (x : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs x = natEmbed hV m) :=
  (UniformFODef.of_formula _).congr fun _ _ hV _ ↦ realize_eqNatEmbedB hV m x _ _
theorem uniformFODef_eq_qGraph {n : ℕ} (q m : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs q = qGraph hV (xs m)) :=
  (UniformFODef.of_formula _).congr fun _ _ hV _ ↦ realize_eqQGraphB hV q m _ _
theorem uniformFODef_eq_qNat (m : ℕ) {n : ℕ} (q : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs q = qNat hV m) :=
  (UniformFODef.of_formula _).congr fun _ _ hV _ ↦ realize_eqQNatB hV m q _ _
theorem uniformFODef_eq_gEmpty {n : ℕ} (g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs g = gEmpty hV) :=
  (UniformFODef.of_formula _).congr fun _ _ hV _ ↦ realize_eqGEmptyB hV g _ _
theorem uniformFODef_eq_j1Graph {n : ℕ} (g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs g = j1Graph hV) :=
  (UniformFODef.of_formula _).congr fun _ _ hV _ ↦ realize_eqJ1GraphB hV g _ _
theorem uniformFODef_eq_j2Graph {n : ℕ} (g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs g = j2Graph hV) :=
  (UniformFODef.of_formula _).congr fun _ _ hV _ ↦ realize_eqJ2GraphB hV g _ _

end Formulas

end Papers.arxiv_2608_21682
