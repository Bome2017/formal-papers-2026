module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Eugenio Orlandelli, "Nested
   Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability
   Rules", arXiv:2604.18403 (v1), https://arxiv.org/abs/2604.18403v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18403.ShiftOps

/-!
# Local Commutations for `shiftChild`

Multiset commutations of `shiftChild` with `addForm`, `addTerm`, and fresh `addChild` up to
`NodeEqv` (`arXiv:2604.18403v1`, Section 4).

## Main declarations

- `Papers.arxiv_2604_18403.NestedSequent.nodeEqv_addForm_shiftChild`: `addForm` commutes with
  `shiftChild` up to `NodeEqv` via `k ↦ if k = u₁ then v else k`.
- `Papers.arxiv_2604_18403.NestedSequent.nodeEqv_addTerm_shiftChild`: `addTerm` commutes with
  `shiftChild` up to `NodeEqv` via `k ↦ if k = u₁ then v else k`.
- `Papers.arxiv_2604_18403.NestedSequent.nodeEqv_addChild_shiftChild`: fresh `addChild` commutes
  with `shiftChild` up to `NodeEqv` via `k ↦ if k = u₁ then v else k`.

## Source correspondence

- `body-proof-prop2.tex:299-357` (`lem:shift-admiss`): local commutation lemmas for shifting a
  boxed child `H` from `w` to `v`.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section ShiftCommutations

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem eq_node_self (H : NestedSequent Name Var Con Rel) :
    H = .node H.name H.sig H.forms H.children := by
  cases H; simp

private theorem list_filter_map_name_eq
    (g : NestedSequent Name Var Con Rel → NestedSequent Name Var Con Rel)
    (hg : ∀ M, (g M).name = M.name) (p : Name → Bool) :
    ∀ cs : List (NestedSequent Name Var Con Rel),
      (cs.map g).filter (fun M ↦ p M.name) = (cs.filter (fun M ↦ p M.name)).map g
  | [] => rfl
  | M :: rest => by
    rw [List.map_cons, List.filter_cons, List.filter_cons, hg M]
    cases p M.name <;> simp [list_filter_map_name_eq g hg p rest]

private theorem list_filter_map_of_mem {u₁ k : Name}
    (g : NestedSequent Name Var Con Rel → NestedSequent Name Var Con Rel)
    (hg_name : ∀ M, (g M).name = M.name)
    (hg_notMem : ∀ M, k ∉ M.names → g M = M)
    (p : Name → Bool) (hp : ∀ x, p x = true ↔ x ≠ u₁) :
    ∀ {cs : List (NestedSequent Name Var Con Rel)},
      (cs.flatMap NestedSequent.names).Nodup →
      ∀ {H}, H ∈ cs → H.name = u₁ → k ∈ H.names →
      (cs.map g).filter (fun M ↦ p M.name) = cs.filter (fun M ↦ p M.name)
  | [], _, _, hH, _, _ => by cases hH
  | M :: rest, hnd, H, hH, hHu, hkH => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rw [List.map_cons, List.filter_cons, List.filter_cons, hg_name M]
    rcases List.mem_cons.mp hH with rfl | hH_rest
    · have hpF : p H.name = false := by
        cases h : p H.name with
        | false => rfl
        | true => exact absurd hHu ((hp H.name).mp h)
      have hdisj : ∀ A ∈ rest, k ∉ A.names := fun A hA hkA ↦
        hnd.2.2 k hkH k (List.mem_flatMap.mpr ⟨A, hA, hkA⟩) rfl
      have hrest : rest.map g = rest :=
        (List.map_congr_left fun A hA ↦ hg_notMem A (hdisj A hA)).trans (List.map_id' rest)
      simp only [hpF, Bool.false_eq_true, ↓reduceIte, hrest]
    · have hkM : k ∉ M.names := fun hkM ↦
        hnd.2.2 k hkM k (List.mem_flatMap.mpr ⟨H, hH_rest, hkH⟩) rfl
      rw [hg_notMem M hkM, list_filter_map_of_mem g hg_name hg_notMem p hp hnd.2.1 hH_rest hHu hkH]

private theorem nodeEqv_mergeInto_cons_form [DecidableEq Name] (v : Name)
    (sg' : List (Term Var Con)) (φ : Formula Var Con Rel 0) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel)) :
    ∀ G : NestedSequent Name Var Con Rel,
      NodeEqv (G.mergeInto v sg' (φ :: fs') cs') ((G.addForm v φ).mergeInto v sg' fs' cs')
  | .node a sg fs cs => by
    have ih : ∀ K ∈ cs,
        NodeEqv (K.mergeInto v sg' (φ :: fs') cs') ((K.addForm v φ).mergeInto v sg' fs' cs') :=
      fun K _ ↦ nodeEqv_mergeInto_cons_form v sg' φ fs' cs' K
    by_cases hav : a = v
    · subst hav
      rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self,
        NestedSequent.addForm_def, NestedSequent.mapLocal_node_self,
        NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self]
      dsimp only
      exact NodeEqv.node a List.Perm.rfl List.perm_middle
        (List.forall₂_same.mpr fun K _ ↦ NodeEqv.refl K) List.Perm.rfl
    · rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne hav,
        NestedSequent.addForm_def, NestedSequent.mapLocal_node_ne hav,
        NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne hav, List.map_map]
      refine NodeEqv.node a List.Perm.rfl List.Perm.rfl ?_ List.Perm.rfl
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun K hK ↦ by
        dsimp only [Function.comp_apply]
        rw [← NestedSequent.mergeInto_def, ← NestedSequent.addForm_def,
          ← NestedSequent.mergeInto_def]
        exact ih K hK

private theorem nodeEqv_mergeInto_cons_term [DecidableEq Name] (v : Name) (r : Term Var Con)
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel)) :
    ∀ G : NestedSequent Name Var Con Rel,
      NodeEqv (G.mergeInto v (r :: sg') fs' cs') ((G.addTerm v r).mergeInto v sg' fs' cs')
  | .node a sg fs cs => by
    have ih : ∀ K ∈ cs,
        NodeEqv (K.mergeInto v (r :: sg') fs' cs') ((K.addTerm v r).mergeInto v sg' fs' cs') :=
      fun K _ ↦ nodeEqv_mergeInto_cons_term v r sg' fs' cs' K
    by_cases hav : a = v
    · subst hav
      rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self,
        NestedSequent.addTerm_def, NestedSequent.mapLocal_node_self,
        NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self]
      dsimp only
      exact NodeEqv.node a List.perm_middle List.Perm.rfl
        (List.forall₂_same.mpr fun K _ ↦ NodeEqv.refl K) List.Perm.rfl
    · rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne hav,
        NestedSequent.addTerm_def, NestedSequent.mapLocal_node_ne hav,
        NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne hav, List.map_map]
      refine NodeEqv.node a List.Perm.rfl List.Perm.rfl ?_ List.Perm.rfl
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun K hK ↦ by
        dsimp only [Function.comp_apply]
        rw [← NestedSequent.mergeInto_def, ← NestedSequent.addTerm_def,
          ← NestedSequent.mergeInto_def]
        exact ih K hK

private theorem nodeEqv_mergeInto_cons_child [DecidableEq Name] (v : Name)
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (K : NestedSequent Name Var Con Rel) (cs' : List (NestedSequent Name Var Con Rel)) :
    ∀ G : NestedSequent Name Var Con Rel,
      NodeEqv (G.mergeInto v sg' fs' (K :: cs')) ((G.addChild v K).mergeInto v sg' fs' cs')
  | .node a sg fs cs => by
    have ih : ∀ M ∈ cs,
        NodeEqv (M.mergeInto v sg' fs' (K :: cs')) ((M.addChild v K).mergeInto v sg' fs' cs') :=
      fun M _ ↦ nodeEqv_mergeInto_cons_child v sg' fs' K cs' M
    by_cases hav : a = v
    · subst hav
      rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self,
        NestedSequent.addChild_node_self, NestedSequent.mergeInto_def,
        NestedSequent.mapNode_node_self]
      dsimp only
      exact NodeEqv.node a List.Perm.rfl List.Perm.rfl
        (List.forall₂_same.mpr fun M _ ↦ NodeEqv.refl M) List.perm_middle
    · rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne hav,
        NestedSequent.addChild_node_ne hav, NestedSequent.mergeInto_def,
        NestedSequent.mapNode_node_ne hav, List.map_map]
      refine NodeEqv.node a List.Perm.rfl List.Perm.rfl ?_ List.Perm.rfl
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun M hM ↦ by
        dsimp only [Function.comp_apply]
        rw [← NestedSequent.mergeInto_def, ← NestedSequent.mergeInto_def]
        exact ih M hM

private theorem mapLocal_removeChild_of_notMem [DecidableEq Name] {w u₁ k : Name}
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0)) :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ∀ {sg₀ fs₀ cs₀ H}, G.findNode? w = some (sg₀, fs₀, cs₀) → H ∈ cs₀ → H.name = u₁ →
      k ∉ H.names → (G.mapLocal k f).removeChild w u₁ = (G.removeChild w u₁).mapLocal k f
  | .node u sg fs cs, hwn, sg₀, fs₀, cs₀, H, hfind, hH, hHu, hkH => by
    have ih : ∀ K ∈ cs, K.WellNamed → ∀ {sg₀ fs₀ cs₀ H},
        K.findNode? w = some (sg₀, fs₀, cs₀) → H ∈ cs₀ → H.name = u₁ →
        k ∉ H.names → (K.mapLocal k f).removeChild w u₁ = (K.removeChild w u₁).mapLocal k f :=
      fun K _ ↦ mapLocal_removeChild_of_notMem f
    by_cases huk : u = k
    · subst huk
      by_cases huw : u = w
      · subst huw
        rw [NestedSequent.mapLocal_node_self, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_self, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_self, NestedSequent.mapLocal_node_self]
      · rw [NestedSequent.mapLocal_node_self, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_ne huw, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_ne huw, NestedSequent.mapLocal_node_self]
    · by_cases huw : u = w
      · subst huw
        rw [NestedSequent.mapLocal_node_ne huk, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_self, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_self, NestedSequent.mapLocal_node_ne huk]
        dsimp only; congr 1
        exact list_filter_map_name_eq (NestedSequent.mapLocal k f)
          (fun M ↦ M.name_mapLocal k f) (fun x ↦ decide (x ≠ u₁)) cs
      · rw [NestedSequent.findNode?_node_ne huw] at hfind
        obtain ⟨K₀, hK₀, hK₀w⟩ := NestedSequent.findNodeList?_eq_some_mem hfind
        rw [NestedSequent.mapLocal_node_ne huk, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_ne huw, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_ne huw, NestedSequent.mapLocal_node_ne huk,
          List.map_map, List.map_map]
        congr 1; refine List.map_congr_left fun K hK ↦ ?_
        dsimp only [Function.comp_apply]
        rw [← NestedSequent.removeChild_def, ← NestedSequent.removeChild_def]
        by_cases hKK₀ : K = K₀
        · subst hKK₀; exact ih K hK (hwn.children K hK) hK₀w hH hHu hkH
        · have hwK : w ∉ K.names := by
            rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hwn
            exact NestedSequent.WellNamed.child_notMem_names_of_ne hwn.2 hK₀ hK (Ne.symm hKK₀)
              (NestedSequent.fst_mem_names_of_mem_vertices (K₀.findNode?_mem_vertices hK₀w))
          rw [NestedSequent.removeChild_eq_self_of_not_mem_edges fun he ↦ hwK
              ((NestedSequent.names_mapLocal k f K ▸
                (K.mapLocal k f).mem_names_of_mem_edges he).1),
            NestedSequent.removeChild_eq_self_of_not_mem_edges fun he ↦
              hwK (K.mem_names_of_mem_edges he).1]

private theorem mapLocal_removeChild_of_mem [DecidableEq Name] {w u₁ k : Name}
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0)) :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ∀ {sg₀ fs₀ cs₀ H}, G.findNode? w = some (sg₀, fs₀, cs₀) → H ∈ cs₀ → H.name = u₁ →
      k ∈ H.names → (G.mapLocal k f).removeChild w u₁ = G.removeChild w u₁
  | .node u sg fs cs, hwn, sg₀, fs₀, cs₀, H, hfind, hH, hHu, hkH => by
    have ih : ∀ K ∈ cs, K.WellNamed → ∀ {sg₀ fs₀ cs₀ H},
        K.findNode? w = some (sg₀, fs₀, cs₀) → H ∈ cs₀ → H.name = u₁ →
        k ∈ H.names → (K.mapLocal k f).removeChild w u₁ = K.removeChild w u₁ :=
      fun K _ ↦ mapLocal_removeChild_of_mem f
    have hwn_orig := hwn
    rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hwn
    by_cases huw : u = w
    · subst huw
      simp only [NestedSequent.findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      have huk : u ≠ k := fun heq ↦ hwn.1 (List.mem_flatMap.mpr ⟨H, hH, heq ▸ hkH⟩)
      rw [NestedSequent.mapLocal_node_ne huk, NestedSequent.removeChild_def,
        NestedSequent.mapNode_node_self, NestedSequent.removeChild_def,
        NestedSequent.mapNode_node_self]
      dsimp only; congr 1
      exact list_filter_map_of_mem (NestedSequent.mapLocal k f) (fun M ↦ M.name_mapLocal k f)
        (fun M hkM ↦ NestedSequent.mapLocal_eq_self_of_notMem f hkM) (fun x ↦ decide (x ≠ u₁))
        (fun x ↦ by simp) hwn.2 hH hHu hkH
    · rw [NestedSequent.findNode?_node_ne huw] at hfind
      obtain ⟨K₀, hK₀, hK₀w⟩ := NestedSequent.findNodeList?_eq_some_mem hfind
      have hkK₀ : k ∈ K₀.names :=
        NestedSequent.findNode?_mem_children_names_subset hK₀w H hH k hkH
      have huk : u ≠ k := fun heq ↦ hwn.1 (List.mem_flatMap.mpr ⟨K₀, hK₀, heq ▸ hkK₀⟩)
      rw [NestedSequent.mapLocal_node_ne huk, NestedSequent.removeChild_def,
        NestedSequent.mapNode_node_ne huw, NestedSequent.removeChild_def,
        NestedSequent.mapNode_node_ne huw, List.map_map]
      congr 1; refine List.map_congr_left fun K hK ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← NestedSequent.removeChild_def, ← NestedSequent.removeChild_def]
      by_cases hKK₀ : K = K₀
      · subst hKK₀; exact ih K hK (hwn_orig.children K hK) hK₀w hH hHu hkH
      · have hkK : k ∉ K.names :=
          NestedSequent.WellNamed.child_notMem_names_of_ne hwn.2 hK₀ hK (Ne.symm hKK₀) hkK₀
        rw [NestedSequent.mapLocal_eq_self_of_notMem f hkK]

private theorem mapLocal_mergeInto_of_notMem [DecidableEq Name] {v k : Name}
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel))
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (hkv : k ≠ v) (hkcs : ∀ K ∈ cs', k ∉ K.names) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.mergeInto v sg' fs' cs').mapLocal k f = (G.mapLocal k f).mergeInto v sg' fs' cs'
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs,
        (K.mergeInto v sg' fs' cs').mapLocal k f = (K.mapLocal k f).mergeInto v sg' fs' cs' :=
      fun K _ ↦ mapLocal_mergeInto_of_notMem sg' fs' cs' f hkv hkcs K
    by_cases huv : u = v
    · subst huv
      have huk : u ≠ k := Ne.symm hkv
      rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self,
        NestedSequent.mapLocal_node_ne huk, NestedSequent.mapLocal_node_ne huk,
        NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self]
      dsimp only; rw [List.map_append]; congr 2
      exact (List.map_congr_left fun K hK ↦
        NestedSequent.mapLocal_eq_self_of_notMem f (hkcs K hK)).trans (List.map_id' cs')
    · by_cases huk : u = k
      · subst huk
        rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv,
          NestedSequent.mapLocal_node_self, NestedSequent.mapLocal_node_self,
          NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv]
      · rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv,
          NestedSequent.mapLocal_node_ne huk, NestedSequent.mapLocal_node_ne huk,
          NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv,
          List.map_map, List.map_map]
        congr 1; refine List.map_congr_left fun K hK ↦ ?_
        dsimp only [Function.comp_apply]
        rw [← NestedSequent.mergeInto_def, ← NestedSequent.mergeInto_def]
        exact ih K hK

private theorem mapLocal_mergeInto_of_mem_cs [DecidableEq Name] {v k : Name}
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel))
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0)) :
    ∀ {G : NestedSequent Name Var Con Rel}, k ∉ G.names →
      (G.mergeInto v sg' fs' cs').mapLocal k f =
        G.mergeInto v sg' fs' (cs'.map (NestedSequent.mapLocal k f))
  | .node u sg fs cs, hkG => by
    have ih : ∀ K ∈ cs, k ∉ K.names →
        (K.mergeInto v sg' fs' cs').mapLocal k f =
          K.mergeInto v sg' fs' (cs'.map (NestedSequent.mapLocal k f)) :=
      fun K _ ↦ mapLocal_mergeInto_of_mem_cs sg' fs' cs' f
    have huk : u ≠ k := fun heq ↦ hkG (by simp [heq])
    have hkcs : ∀ K ∈ cs, k ∉ K.names := fun K hK hm ↦ hkG <| by
      rw [NestedSequent.names_node]
      exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨K, hK, hm⟩)
    by_cases huv : u = v
    · subst huv
      rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self,
        NestedSequent.mapLocal_node_ne huk, NestedSequent.mergeInto_def,
        NestedSequent.mapNode_node_self]
      dsimp only; rw [List.map_append]; congr 2
      exact (List.map_congr_left fun K hK ↦
        NestedSequent.mapLocal_eq_self_of_notMem f (hkcs K hK)).trans (List.map_id' cs)
    · rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv,
        NestedSequent.mapLocal_node_ne huk, NestedSequent.mergeInto_def,
        NestedSequent.mapNode_node_ne huv, List.map_map]
      congr 1; refine List.map_congr_left fun K hK ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← NestedSequent.mergeInto_def, ← NestedSequent.mergeInto_def]
      exact ih K hK (hkcs K hK)

private theorem mapLocal_mergeInto_self [DecidableEq Name] (v : Name)
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel))
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (hf : ∀ sg fs, f (sg ++ sg') (fs ++ fs') = ((f sg fs).1 ++ sg', (f sg fs).2 ++ fs'))
    (hvcs : ∀ K ∈ cs', v ∉ K.names) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.mergeInto v sg' fs' cs').mapLocal v f = (G.mapLocal v f).mergeInto v sg' fs' cs'
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs,
        (K.mergeInto v sg' fs' cs').mapLocal v f = (K.mapLocal v f).mergeInto v sg' fs' cs' :=
      fun K _ ↦ mapLocal_mergeInto_self v sg' fs' cs' f hf hvcs K
    by_cases huv : u = v
    · subst huv
      rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self,
        NestedSequent.mapLocal_node_self, NestedSequent.mapLocal_node_self,
        NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self]
      dsimp only; rw [hf]
    · rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv,
        NestedSequent.mapLocal_node_ne huv, NestedSequent.mapLocal_node_ne huv,
        NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv,
        List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun K hK ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← NestedSequent.mergeInto_def, ← NestedSequent.mergeInto_def]
      exact ih K hK

private theorem mapLocal_shiftChild_ne [DecidableEq Name] {w u₁ v k : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvH : v ∉ H.names) (hku : k ≠ u₁)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (hf : ∀ sg fs, f (sg ++ H.sig) (fs ++ H.forms) =
      ((f sg fs).1 ++ H.sig, (f sg fs).2 ++ H.forms)) :
    (G.mapLocal k f).shiftChild w u₁ v = (G.shiftChild w u₁ v).mapLocal k f := by
  have hfu₁ := NestedSequent.findNode?_child_unique hwn hfind hH hHu
  have huk : u₁ ≠ k := Ne.symm hku
  have hfind_map : (G.mapLocal k f).findNode? u₁ =
      some (H.sig, H.forms, H.children.map (NestedSequent.mapLocal k f)) := by
    rw [G.findNode?_mapLocal_ne huk f hwn, hfu₁]; rfl
  have hcs_not_v : ∀ K ∈ H.children, v ∉ K.names := fun K hK hvK ↦
    hvH <| by
      rw [eq_node_self H, NestedSequent.names_node]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨K, hK, hvK⟩)
  have hk_not_rem : k ∈ H.names → k ∉ (G.removeChild w u₁).names := fun hkH hm ↦
    ((G.mem_names_removeChild_iff hwn hfind hH hHu).mp hm).2 hkH
  rw [NestedSequent.shiftChild_eq_of_child hwn hfind hH hHu,
    NestedSequent.shiftChild_eq_of_findNode? hfind_map]
  by_cases hkH : k ∈ H.names
  · rw [mapLocal_removeChild_of_mem f hwn hfind hH hHu hkH,
      mapLocal_mergeInto_of_mem_cs H.sig H.forms H.children f (hk_not_rem hkH)]
  · rw [mapLocal_removeChild_of_notMem f hwn hfind hH hHu hkH]
    have hcs_not_k : ∀ K ∈ H.children, k ∉ K.names := fun K hK hm ↦
      hkH <| by
        rw [eq_node_self H, NestedSequent.names_node]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨K, hK, hm⟩)
    have hcs_eq : H.children.map (NestedSequent.mapLocal k f) = H.children :=
      (List.map_congr_left fun K hK ↦
        NestedSequent.mapLocal_eq_self_of_notMem f (hcs_not_k K hK)).trans
        (List.map_id' H.children)
    rw [hcs_eq]
    by_cases hkv : k = v
    · subst hkv
      exact (mapLocal_mergeInto_self k H.sig H.forms H.children f hf hcs_not_v _).symm
    · exact (mapLocal_mergeInto_of_notMem H.sig H.forms H.children f hkv hcs_not_k _).symm

private theorem findNodeList?_map_addChild [DecidableEq Name]
    (g : NestedSequent Name Var Con Rel → NestedSequent Name Var Con Rel) (u₁ : Name)
    (m : List (Term Var Con) × List (Formula Var Con Rel 0) ×
        List (NestedSequent Name Var Con Rel) →
      List (Term Var Con) × List (Formula Var Con Rel 0) ×
        List (NestedSequent Name Var Con Rel)) :
    ∀ {cs : List (NestedSequent Name Var Con Rel)},
      (∀ M ∈ cs, (g M).findNode? u₁ = (M.findNode? u₁).map m) →
      NestedSequent.findNodeList? u₁ (cs.map g) = (NestedSequent.findNodeList? u₁ cs).map m
  | [], _ => by
    rw [List.map_nil, NestedSequent.findNodeList?_nil]; rfl
  | M :: rest, hih => by
    rw [List.map_cons, NestedSequent.findNodeList?_cons, NestedSequent.findNodeList?_cons]
    have hM := hih M List.mem_cons_self
    cases hMu₁ : M.findNode? u₁ with
    | some p => rw [hMu₁, Option.map_some] at hM; rw [hM]; rfl
    | none =>
      rw [hMu₁, Option.map_none] at hM
      rw [hM]
      exact findNodeList?_map_addChild g u₁ m fun A hA ↦ hih A (List.mem_cons_of_mem M hA)

private theorem findNode?_addChild_disjoint [DecidableEq Name] (k u₁ : Name)
    (K : NestedSequent Name Var Con Rel) (hu₁K : u₁ ∉ K.names) :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      (G.addChild k K).findNode? u₁ =
        (G.findNode? u₁).map fun p ↦
          if u₁ = k then (p.1, p.2.1, K :: p.2.2) else (p.1, p.2.1, p.2.2.map (·.addChild k K))
  | .node a sg fs cs, hwn => by
    have ih : ∀ M ∈ cs, M.WellNamed →
        (M.addChild k K).findNode? u₁ =
          (M.findNode? u₁).map fun p ↦
            if u₁ = k then (p.1, p.2.1, K :: p.2.2)
            else (p.1, p.2.1, p.2.2.map (·.addChild k K)) :=
      fun M _ ↦ findNode?_addChild_disjoint k u₁ K hu₁K
    by_cases hau : a = u₁
    · subst hau
      by_cases hak : a = k
      · subst hak; simp
      · simp [NestedSequent.addChild_node_ne hak, hak]
    · by_cases hak : a = k
      · subst hak
        have hua : u₁ ≠ a := Ne.symm hau
        rw [NestedSequent.addChild_node_self, NestedSequent.findNode?_node_ne hau,
          NestedSequent.findNode?_node_ne hau, NestedSequent.findNodeList?_cons,
          (K.findNode?_eq_none_iff_notMem u₁).mpr hu₁K]
        simp only [hua, ↓reduceIte]
        rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hwn
        have hnone : ∀ M ∈ cs, a ∉ M.names := fun M hM hm ↦
          hwn.1 (List.mem_flatMap.mpr ⟨M, hM, hm⟩)
        cases hfl : NestedSequent.findNodeList? u₁ cs with
        | none => simp
        | some p =>
          obtain ⟨M, hM, hMu⟩ := NestedSequent.findNodeList?_eq_some_mem hfl
          have hsub : ∀ C ∈ p.2.2, a ∉ C.names := fun C hC hc ↦
            hnone M hM (NestedSequent.findNode?_mem_children_names_subset hMu C hC a hc)
          have hmap : p.2.2.map (·.addChild a K) = p.2.2 :=
            (List.map_congr_left fun C hC ↦ by
              rw [NestedSequent.addChild_def]
              exact NestedSequent.mapNode_eq_self_of_notMem _ (hsub C hC)).trans
              (List.map_id' p.2.2)
          simp [hmap]
      · rw [NestedSequent.addChild_node_ne hak, NestedSequent.findNode?_node_ne hau,
          NestedSequent.findNode?_node_ne hau]
        exact findNodeList?_map_addChild (·.addChild k K) u₁ _
          fun M hM ↦ ih M hM (hwn.children M hM)

private theorem addChild_removeChild_of_notMem [DecidableEq Name] {w u₁ k : Name}
    (K : NestedSequent Name Var Con Rel) (hwK : w ∉ K.names) (hu₁K : u₁ ∉ K.names) :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ∀ {sg₀ fs₀ cs₀ H}, G.findNode? w = some (sg₀, fs₀, cs₀) → H ∈ cs₀ → H.name = u₁ →
      k ∉ H.names → (G.addChild k K).removeChild w u₁ = (G.removeChild w u₁).addChild k K
  | .node u sg fs cs, hwn, sg₀, fs₀, cs₀, H, hfind, hH, hHu, hkH => by
    have ih : ∀ M ∈ cs, M.WellNamed → ∀ {sg₀ fs₀ cs₀ H},
        M.findNode? w = some (sg₀, fs₀, cs₀) → H ∈ cs₀ → H.name = u₁ →
        k ∉ H.names → (M.addChild k K).removeChild w u₁ = (M.removeChild w u₁).addChild k K :=
      fun M _ ↦ addChild_removeChild_of_notMem K hwK hu₁K
    have hKne : K.name ≠ u₁ := fun heq ↦ hu₁K (heq ▸ K.name_mem_names)
    by_cases huk : u = k
    · subst huk
      by_cases huw : u = w
      · subst huw
        rw [NestedSequent.addChild_node_self, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_self, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_self, NestedSequent.addChild_node_self]
        dsimp only
        simp only [List.filter_cons, decide_eq_true hKne, ↓reduceIte]
      · rw [NestedSequent.addChild_node_self, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_ne huw, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_ne huw, NestedSequent.addChild_node_self, List.map_cons]
        congr 2; rw [← NestedSequent.removeChild_def]
        exact NestedSequent.removeChild_eq_self_of_not_mem_edges fun hed ↦
          hwK (K.mem_names_of_mem_edges hed).1
    · by_cases huw : u = w
      · subst huw
        rw [NestedSequent.addChild_node_ne huk, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_self, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_self, NestedSequent.addChild_node_ne huk]
        dsimp only; congr 1
        exact list_filter_map_name_eq (·.addChild k K)
          (fun M ↦ M.name_addChild k K) (fun x ↦ decide (x ≠ u₁)) cs
      · rw [NestedSequent.findNode?_node_ne huw] at hfind
        obtain ⟨K₀, hK₀, hK₀w⟩ := NestedSequent.findNodeList?_eq_some_mem hfind
        rw [NestedSequent.addChild_node_ne huk, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_ne huw, NestedSequent.removeChild_def,
          NestedSequent.mapNode_node_ne huw, NestedSequent.addChild_node_ne huk,
          List.map_map, List.map_map]
        congr 1; refine List.map_congr_left fun M hM ↦ ?_
        dsimp only [Function.comp_apply]
        rw [← NestedSequent.removeChild_def, ← NestedSequent.removeChild_def]
        by_cases hMK₀ : M = K₀
        · subst hMK₀; exact ih M hM (hwn.children M hM) hK₀w hH hHu hkH
        · have hwM : w ∉ M.names := by
            rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hwn
            exact NestedSequent.WellNamed.child_notMem_names_of_ne hwn.2 hK₀ hM (Ne.symm hMK₀)
              (NestedSequent.fst_mem_names_of_mem_vertices (K₀.findNode?_mem_vertices hK₀w))
          have hwMK : w ∉ (M.addChild k K).names := fun hm ↦ by
            rw [NestedSequent.mem_names_addChild] at hm
            exact hm.elim hwM fun h ↦ hwK h.2
          rw [NestedSequent.removeChild_eq_self_of_not_mem_edges fun he ↦
              hwMK ((M.addChild k K).mem_names_of_mem_edges he).1,
            NestedSequent.removeChild_eq_self_of_not_mem_edges fun he ↦
              hwM (M.mem_names_of_mem_edges he).1]

private theorem addChild_removeChild_of_mem [DecidableEq Name] {w u₁ k : Name}
    (K : NestedSequent Name Var Con Rel) :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ∀ {sg₀ fs₀ cs₀ H}, G.findNode? w = some (sg₀, fs₀, cs₀) → H ∈ cs₀ → H.name = u₁ →
      k ∈ H.names → (G.addChild k K).removeChild w u₁ = G.removeChild w u₁
  | .node u sg fs cs, hwn, sg₀, fs₀, cs₀, H, hfind, hH, hHu, hkH => by
    have ih : ∀ M ∈ cs, M.WellNamed → ∀ {sg₀ fs₀ cs₀ H},
        M.findNode? w = some (sg₀, fs₀, cs₀) → H ∈ cs₀ → H.name = u₁ →
        k ∈ H.names → (M.addChild k K).removeChild w u₁ = M.removeChild w u₁ :=
      fun M _ ↦ addChild_removeChild_of_mem K
    have hwn_orig := hwn
    rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hwn
    by_cases huw : u = w
    · subst huw
      simp only [NestedSequent.findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      have huk : u ≠ k := fun heq ↦ hwn.1 (List.mem_flatMap.mpr ⟨H, hH, heq ▸ hkH⟩)
      rw [NestedSequent.addChild_node_ne huk, NestedSequent.removeChild_def,
        NestedSequent.mapNode_node_self, NestedSequent.removeChild_def,
        NestedSequent.mapNode_node_self]
      dsimp only; congr 1
      exact list_filter_map_of_mem (·.addChild k K) (fun M ↦ M.name_addChild k K)
        (fun M hkM ↦ by
          rw [NestedSequent.addChild_def]; exact NestedSequent.mapNode_eq_self_of_notMem _ hkM)
        (fun x ↦ decide (x ≠ u₁)) (fun x ↦ by simp) hwn.2 hH hHu hkH
    · rw [NestedSequent.findNode?_node_ne huw] at hfind
      obtain ⟨K₀, hK₀, hK₀w⟩ := NestedSequent.findNodeList?_eq_some_mem hfind
      have hkK₀ : k ∈ K₀.names :=
        NestedSequent.findNode?_mem_children_names_subset hK₀w H hH k hkH
      have huk : u ≠ k := fun heq ↦ hwn.1 (List.mem_flatMap.mpr ⟨K₀, hK₀, heq ▸ hkK₀⟩)
      rw [NestedSequent.addChild_node_ne huk, NestedSequent.removeChild_def,
        NestedSequent.mapNode_node_ne huw, NestedSequent.removeChild_def,
        NestedSequent.mapNode_node_ne huw, List.map_map]
      congr 1; refine List.map_congr_left fun M hM ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← NestedSequent.removeChild_def, ← NestedSequent.removeChild_def]
      by_cases hMK₀ : M = K₀
      · subst hMK₀; exact ih M hM (hwn_orig.children M hM) hK₀w hH hHu hkH
      · have hkM : k ∉ M.names :=
          NestedSequent.WellNamed.child_notMem_names_of_ne hwn.2 hK₀ hM (Ne.symm hMK₀) hkK₀
        rw [NestedSequent.addChild_def, NestedSequent.mapNode_eq_self_of_notMem _ hkM]

private theorem addChild_mergeInto_of_notMem [DecidableEq Name] {v k : Name}
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel)) (K : NestedSequent Name Var Con Rel)
    (hkv : k ≠ v) (hvK : v ∉ K.names) (hkcs : ∀ M ∈ cs', k ∉ M.names) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.mergeInto v sg' fs' cs').addChild k K = (G.addChild k K).mergeInto v sg' fs' cs'
  | .node u sg fs cs => by
    have ih : ∀ M ∈ cs,
        (M.mergeInto v sg' fs' cs').addChild k K = (M.addChild k K).mergeInto v sg' fs' cs' :=
      fun M _ ↦ addChild_mergeInto_of_notMem sg' fs' cs' K hkv hvK hkcs M
    by_cases huv : u = v
    · subst huv
      have huk : u ≠ k := Ne.symm hkv
      rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self,
        NestedSequent.addChild_node_ne huk, NestedSequent.addChild_node_ne huk,
        NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self]
      dsimp only; rw [List.map_append]; congr 2
      exact (List.map_congr_left fun M hM ↦ by
        rw [NestedSequent.addChild_def]
        exact NestedSequent.mapNode_eq_self_of_notMem _ (hkcs M hM)).trans (List.map_id' cs')
    · by_cases huk : u = k
      · subst huk
        rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv,
          NestedSequent.addChild_node_self, NestedSequent.addChild_node_self,
          NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv, List.map_cons]
        congr 2
        rw [← NestedSequent.mergeInto_def, NestedSequent.mergeInto_def]
        exact (NestedSequent.mapNode_eq_self_of_notMem _ hvK).symm
      · rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv,
          NestedSequent.addChild_node_ne huk, NestedSequent.addChild_node_ne huk,
          NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv,
          List.map_map, List.map_map]
        congr 1; refine List.map_congr_left fun M hM ↦ ?_
        dsimp only [Function.comp_apply]
        rw [← NestedSequent.mergeInto_def, ← NestedSequent.mergeInto_def]
        exact ih M hM

private theorem addChild_mergeInto_of_mem_cs [DecidableEq Name] {v k : Name}
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel)) (K : NestedSequent Name Var Con Rel) :
    ∀ {G : NestedSequent Name Var Con Rel}, k ∉ G.names →
      (G.mergeInto v sg' fs' cs').addChild k K =
        G.mergeInto v sg' fs' (cs'.map (·.addChild k K))
  | .node u sg fs cs, hkG => by
    have ih : ∀ M ∈ cs, k ∉ M.names →
        (M.mergeInto v sg' fs' cs').addChild k K =
          M.mergeInto v sg' fs' (cs'.map (·.addChild k K)) :=
      fun M _ ↦ addChild_mergeInto_of_mem_cs sg' fs' cs' K
    have huk : u ≠ k := fun heq ↦ hkG (by simp [heq])
    have hkcs : ∀ M ∈ cs, k ∉ M.names := fun M hM hm ↦ hkG <| by
      rw [NestedSequent.names_node]
      exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨M, hM, hm⟩)
    by_cases huv : u = v
    · subst huv
      rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self,
        NestedSequent.addChild_node_ne huk, NestedSequent.mergeInto_def,
        NestedSequent.mapNode_node_self]
      dsimp only; rw [List.map_append]; congr 2
      exact (List.map_congr_left fun M hM ↦ by
        rw [NestedSequent.addChild_def]
        exact NestedSequent.mapNode_eq_self_of_notMem _ (hkcs M hM)).trans (List.map_id' cs)
    · rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv,
        NestedSequent.addChild_node_ne huk, NestedSequent.mergeInto_def,
        NestedSequent.mapNode_node_ne huv, List.map_map]
      congr 1; refine List.map_congr_left fun M hM ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← NestedSequent.mergeInto_def, ← NestedSequent.mergeInto_def]
      exact ih M hM (hkcs M hM)

private theorem addChild_mergeInto_self [DecidableEq Name] (v : Name)
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel)) (K : NestedSequent Name Var Con Rel)
    (hvcs : ∀ M ∈ cs', v ∉ M.names) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.mergeInto v sg' fs' cs').addChild v K = (G.addChild v K).mergeInto v sg' fs' cs'
  | .node u sg fs cs => by
    have ih : ∀ M ∈ cs,
        (M.mergeInto v sg' fs' cs').addChild v K = (M.addChild v K).mergeInto v sg' fs' cs' :=
      fun M _ ↦ addChild_mergeInto_self v sg' fs' cs' K hvcs M
    by_cases huv : u = v
    · subst huv
      rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self,
        NestedSequent.addChild_node_self, NestedSequent.addChild_node_self,
        NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self]
      dsimp only; rw [List.cons_append]
    · rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv,
        NestedSequent.addChild_node_ne huv, NestedSequent.addChild_node_ne huv,
        NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv,
        List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun M hM ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← NestedSequent.mergeInto_def, ← NestedSequent.mergeInto_def]
      exact ih M hM

public section

/-- Local formula addition commutes with `shiftChild` up to `NodeEqv` via `k ↦ if k = u₁ then v
else k`. -/
theorem NestedSequent.nodeEqv_addForm_shiftChild [DecidableEq Name] {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvH : v ∉ H.names) (k : Name) (φ : Formula Var Con Rel 0) :
    NodeEqv ((G.addForm k φ).shiftChild w u₁ v)
      ((G.shiftChild w u₁ v).addForm (if k = u₁ then v else k) φ) := by
  have hfu₁ := findNode?_child_unique hwn hfind hH hHu
  by_cases hku : k = u₁
  · subst k
    have hfind_add : (G.addForm u₁ φ).findNode? u₁ =
        some (H.sig, φ :: H.forms, H.children) := by
      rw [addForm_def, G.findNode?_mapLocal_self, hfu₁]; rfl
    have hcs_not_v : ∀ K ∈ H.children, v ∉ K.names := fun K hK hvK ↦
      hvH <| by
        rw [eq_node_self H, names_node]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨K, hK, hvK⟩)
    simp only [ite_true]
    rw [shiftChild_eq_of_child hwn hfind hH hHu, shiftChild_eq_of_findNode? hfind_add,
      addForm_def, mapLocal_removeChild_of_mem _ hwn hfind hH hHu (hHu ▸ H.name_mem_names),
      addForm_def, mapLocal_mergeInto_self v H.sig H.forms H.children _ (fun _ _ ↦ rfl) hcs_not_v,
      ← addForm_def]
    exact nodeEqv_mergeInto_cons_form v H.sig φ H.forms H.children (G.removeChild w u₁)
  · simp only [hku, ↓reduceIte]
    rw [addForm_def, addForm_def,
      mapLocal_shiftChild_ne hwn hfind hH hHu hvH hku _ (fun _ _ ↦ rfl)]
    exact NodeEqv.refl _

/-- Local term addition commutes with `shiftChild` up to `NodeEqv` via `k ↦ if k = u₁ then v
else k`. -/
theorem NestedSequent.nodeEqv_addTerm_shiftChild [DecidableEq Name] {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvH : v ∉ H.names) (k : Name) (r : Term Var Con) :
    NodeEqv ((G.addTerm k r).shiftChild w u₁ v)
      ((G.shiftChild w u₁ v).addTerm (if k = u₁ then v else k) r) := by
  have hfu₁ := findNode?_child_unique hwn hfind hH hHu
  by_cases hku : k = u₁
  · subst k
    have hfind_add : (G.addTerm u₁ r).findNode? u₁ =
        some (r :: H.sig, H.forms, H.children) := by
      rw [addTerm_def, G.findNode?_mapLocal_self, hfu₁]; rfl
    have hcs_not_v : ∀ K ∈ H.children, v ∉ K.names := fun K hK hvK ↦
      hvH <| by
        rw [eq_node_self H, names_node]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨K, hK, hvK⟩)
    simp only [ite_true]
    rw [shiftChild_eq_of_child hwn hfind hH hHu, shiftChild_eq_of_findNode? hfind_add,
      addTerm_def, mapLocal_removeChild_of_mem _ hwn hfind hH hHu (hHu ▸ H.name_mem_names),
      addTerm_def, mapLocal_mergeInto_self v H.sig H.forms H.children _ (fun _ _ ↦ rfl) hcs_not_v,
      ← addTerm_def]
    exact nodeEqv_mergeInto_cons_term v r H.sig H.forms H.children (G.removeChild w u₁)
  · simp only [hku, ↓reduceIte]
    rw [addTerm_def, addTerm_def,
      mapLocal_shiftChild_ne hwn hfind hH hHu hvH hku _ (fun _ _ ↦ rfl)]
    exact NodeEqv.refl _

/-- Fresh child addition commutes with `shiftChild` up to `NodeEqv` via `k ↦ if k = u₁ then v
else k`, provided `v ∉ K.names`. -/
theorem NestedSequent.nodeEqv_addChild_shiftChild [DecidableEq Name] {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvH : v ∉ H.names) (k : Name)
    (K : NestedSequent Name Var Con Rel) (hdisj : ∀ z ∈ K.names, z ∉ G.names)
    (hvK : v ∉ K.names) :
    NodeEqv ((G.addChild k K).shiftChild w u₁ v)
      ((G.shiftChild w u₁ v).addChild (if k = u₁ then v else k) K) := by
  have hfu₁ := findNode?_child_unique hwn hfind hH hHu
  have hwK : w ∉ K.names := fun hm ↦
    hdisj w hm (fst_mem_names_of_mem_vertices (G.findNode?_mem_vertices hfind))
  have hu₁K : u₁ ∉ K.names := fun hm ↦
    hdisj u₁ hm (findNode?_mem_children_names_subset hfind H hH u₁ (hHu ▸ H.name_mem_names))
  have hfind_add := findNode?_addChild_disjoint k u₁ K hu₁K hwn
  rw [hfu₁, Option.map_some] at hfind_add
  dsimp only at hfind_add
  have hcs_not_v : ∀ M ∈ H.children, v ∉ M.names := fun M hM hvM ↦
    hvH <| by
      rw [eq_node_self H, names_node]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨M, hM, hvM⟩)
  have hk_not_rem : k ∈ H.names → k ∉ (G.removeChild w u₁).names := fun hkH hm ↦
    ((mem_names_removeChild_iff hwn hfind hH hHu).mp hm).2 hkH
  rw [shiftChild_eq_of_child hwn hfind hH hHu]
  by_cases hku : k = u₁
  · subst k
    simp only [ite_true] at hfind_add ⊢
    rw [shiftChild_eq_of_findNode? hfind_add,
      addChild_removeChild_of_mem K hwn hfind hH hHu (hHu ▸ H.name_mem_names),
      addChild_mergeInto_self v H.sig H.forms H.children K hcs_not_v]
    exact nodeEqv_mergeInto_cons_child v H.sig H.forms K H.children (G.removeChild w u₁)
  · have huk : u₁ ≠ k := Ne.symm hku
    simp only [hku, huk, ↓reduceIte] at hfind_add ⊢
    rw [shiftChild_eq_of_findNode? hfind_add]
    by_cases hkH : k ∈ H.names
    · rw [addChild_removeChild_of_mem K hwn hfind hH hHu hkH,
        addChild_mergeInto_of_mem_cs H.sig H.forms H.children K (hk_not_rem hkH)]
      exact NodeEqv.refl _
    · rw [addChild_removeChild_of_notMem K hwK hu₁K hwn hfind hH hHu hkH]
      have hcs_not_k : ∀ M ∈ H.children, k ∉ M.names := fun M hM hm ↦
        hkH <| by
          rw [eq_node_self H, names_node]
          exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨M, hM, hm⟩)
      have hcs_eq : H.children.map (·.addChild k K) = H.children :=
        (List.map_congr_left fun M hM ↦ by
          rw [addChild_def]; exact mapNode_eq_self_of_notMem _ (hcs_not_k M hM)).trans
          (List.map_id' H.children)
      rw [hcs_eq]
      by_cases hkv : k = v
      · subst k
        rw [addChild_mergeInto_self v H.sig H.forms H.children K hcs_not_v]
        exact NodeEqv.refl _
      · rw [addChild_mergeInto_of_notMem H.sig H.forms H.children K hkv hvK hcs_not_k]
        exact NodeEqv.refl _

end

end ShiftCommutations

end Papers.arxiv_2604_18403
