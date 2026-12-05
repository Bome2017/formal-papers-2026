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

public import Papers.arxiv_2604_18403.Contraction
public import Papers.arxiv_2604_18403.Soundness

/-!
# Height-Preserving Shift Admissibility, Errata 3a–3b, and Extended Barcan Rule (`EBR`)

Formalization of height-preserving shift admissibility (`lem:shift-admiss`,
`body-proof-prop2.tex:299-357`), Errata 3a and 3b counterwitness theorems, and admissibility of
the Extended Barcan Rule (`EBR`, `body-proof-prop2.tex:365-408`) in `NQ°.K(C)`
(`arXiv:2604.18403v1`, Section 4.1).

## Main declarations

- `Papers.arxiv_2604_18403.lem_shift_admiss`, `lem_shift_admiss_box_child`: height-preserving
  admissibility of `shiftChild` in `DpMode.repaired` under the conclusion reachability condition
  (Erratum 3a repair).
- `Papers.arxiv_2604_18403.erratum3a_premise_shift_unsound`: refutation of `shift` under
  premise-only reachability in `{gpc 1 0, gpc 0 2}`.
- `Papers.arxiv_2604_18403.erratum3b_closure_not_dd_of_id_gpc11`: refutation of Remark 2.1's
  claim that `S4 ∪ S(G) = S5` forces `dd ∈ closure C` on `{id, gpc 1 1}`.
- `Papers.arxiv_2604_18403.theoremEBR`: Extended Barcan Rule admissibility over `boxedChain` in
  `NQ°.K(C)` for all `C` and `mode`.

## Source correspondence

- `body-proof-prop2.tex:299-357` (`lem:shift-admiss`): `lem_shift_admiss`,
  `lem_shift_admiss_box_child`.
- `body-prelims2.tex:66`, `body-proof-prop2.tex:365-408`: `boxedChain`, `theoremEBR`.

## Formalization Notes

- Erratum 3a (`body-proof-prop2.tex:303-357`): premise reachability `w ~>^{L_{S(G)}(fwd)} v` is
  unsound when shifting `u₁` removes `(w, u₁)`; proved in `erratum3a_premise_shift_unsound` and
  repaired in `lem_shift_admiss` using conclusion reachability.
- Erratum 3b (`body-proof-prop2.tex:351-352`, Remark 2.1): grammar collapse `S4 ∪ S(G) = S5`
  does not imply `dd ∈ closure C`; proved in `erratum3b_closure_not_dd_of_id_gpc11`.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section ShiftHelpers

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private def ShiftCond [DecidableEq Name] (C : Set FrameCond) (w u₁ v : Name)
    (G : NestedSequent Name Var Con Rel) : Prop :=
  ∃ (sg₀ : List (Term Var Con)) (fs₀ : List (Formula Var Con Rel 0))
    (cs₀ : List (NestedSequent Name Var Con Rel)) (H : NestedSequent Name Var Con Rel),
    G.findNode? w = some (sg₀, fs₀, cs₀) ∧ H ∈ cs₀ ∧ H.name = u₁ ∧
    v ∈ G.names ∧ v ∉ H.names ∧
    (G.shiftChild w u₁ v).PropPathLang w
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v

private theorem ShiftCond.mem_names_map [DecidableEq Name] {C : Set FrameCond} {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) (hs : ShiftCond C w u₁ v G)
    {z : Name} (hz : z ∈ G.names) :
    (if z = u₁ then v else z) ∈ (G.shiftChild w u₁ v).names := by
  obtain ⟨_, _, _, _, hfind, hH, hHu, hvG, hvH, _⟩ := hs
  exact NestedSequent.mem_names_shiftChild_map hwn hfind hH hHu hvG hvH hz

private theorem ShiftCond.notMem_names [DecidableEq Name] {C : Set FrameCond} {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) (hs : ShiftCond C w u₁ v G)
    {z : Name} (hz : z ∉ G.names) :
    z ∉ (G.shiftChild w u₁ v).names := by
  obtain ⟨_, _, _, _, hfind, hH, hHu, hvG, hvH, _⟩ := hs
  rw [NestedSequent.mem_names_shiftChild_iff hwn hfind hH hHu hvG hvH]
  exact fun h ↦ hz h.1

private theorem ShiftCond.wellNamed_shiftChild [DecidableEq Name] {C : Set FrameCond}
    {w u₁ v : Name} {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (hs : ShiftCond C w u₁ v G) : (G.shiftChild w u₁ v).WellNamed := by
  obtain ⟨_, _, _, _, hfind, hH, hHu, _, _, _⟩ := hs
  exact NestedSequent.WellNamed.shiftChild hwn hfind hH hHu

private theorem ShiftCond.nodeEqv_addForm [DecidableEq Name] {C : Set FrameCond} {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) (hs : ShiftCond C w u₁ v G)
    (k : Name) (φ : Formula Var Con Rel 0) :
    NodeEqv ((G.addForm k φ).shiftChild w u₁ v)
      ((G.shiftChild w u₁ v).addForm (if k = u₁ then v else k) φ) := by
  obtain ⟨_, _, _, _, hfind, hH, hHu, _, hvH, _⟩ := hs
  exact NestedSequent.nodeEqv_addForm_shiftChild hwn hfind hH hHu hvH k φ

private theorem ShiftCond.nodeEqv_addTerm [DecidableEq Name] {C : Set FrameCond} {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) (hs : ShiftCond C w u₁ v G)
    (k : Name) (t : Term Var Con) :
    NodeEqv ((G.addTerm k t).shiftChild w u₁ v)
      ((G.shiftChild w u₁ v).addTerm (if k = u₁ then v else k) t) := by
  obtain ⟨_, _, _, _, hfind, hH, hHu, _, hvH, _⟩ := hs
  exact NestedSequent.nodeEqv_addTerm_shiftChild hwn hfind hH hHu hvH k t

private theorem ShiftCond.nodeEqv_addChild [DecidableEq Name] {C : Set FrameCond} {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) (hs : ShiftCond C w u₁ v G)
    (k : Name) (K : NestedSequent Name Var Con Rel) (hdisj : ∀ z ∈ K.names, z ∉ G.names) :
    NodeEqv ((G.addChild k K).shiftChild w u₁ v)
      ((G.shiftChild w u₁ v).addChild (if k = u₁ then v else k) K) := by
  obtain ⟨_, _, _, _, hfind, hH, hHu, hvG, hvH, _⟩ := hs
  exact NestedSequent.nodeEqv_addChild_shiftChild hwn hfind hH hHu hvH k K hdisj
    (fun hm ↦ hdisj v hm hvG)

private theorem exists_mem_of_forall₂ {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (hf : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction hf with
  | nil => simp at ha
  | @cons x y r₁ r₂ hxy _ ih =>
    rcases List.mem_cons.mp ha with rfl | hr
    · exact ⟨y, List.mem_cons_self, hxy⟩
    · obtain ⟨b, hb, hab⟩ := ih hr
      exact ⟨b, List.mem_cons_of_mem y hb, hab⟩

private theorem ShiftCond.nodeEqv [DecidableEq Name] {C : Set FrameCond} {w u₁ v : Name}
    {G₁ G₂ : NestedSequent Name Var Con Rel} (hwn : G₁.WellNamed) (heqv : NodeEqv G₁ G₂)
    (hs : ShiftCond C w u₁ v G₁) : ShiftCond C w u₁ v G₂ := by
  obtain ⟨sg₀, fs₀, cs₀, H, hfind, hH, hHu, hvG, hvH, hshift⟩ := hs
  rcases NodeEqv.findNode? w hwn heqv with
    ⟨h1, _⟩ | ⟨sg₁, fs₁, cs₁, sg₂, fs₂, cs₂, cs₁', h1, h2, _, _, hcs, hperm⟩
  · exact absurd (hfind.symm.trans h1) (by simp)
  · rw [hfind, Option.some.injEq] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩
    obtain ⟨H₂, hH₂', hEqH⟩ := exists_mem_of_forall₂ hcs hH
    have hH₂ : H₂ ∈ cs₂ := hperm.mem_iff.mp hH₂'
    refine ⟨sg₂, fs₂, cs₂, H₂, h2, hH₂, hEqH.name.symm.trans hHu,
      heqv.names_perm.mem_iff.mp hvG,
      fun hm ↦ hvH (hEqH.names_perm.mem_iff.mpr hm), ?_⟩
    exact (NestedSequent.propPathLang_nodeEqv (NodeEqv.shiftChild w u₁ v hwn heqv) w v _).mp
      hshift

private theorem ShiftCond.of_addForm [DecidableEq Name] {C : Set FrameCond} {w u₁ v k : Name}
    {base : NestedSequent Name Var Con Rel} {φ : Formula Var Con Rel 0}
    (hwn : base.WellNamed) (hs : ShiftCond C w u₁ v (base.addForm k φ)) :
    ShiftCond C w u₁ v base := by
  obtain ⟨sg₀, fs₀, cs₀, H, hfind, hH, hHu, hvG, hvH, hshift⟩ := hs
  have hw_b : w ∈ base.names := by
    have hm := (base.addForm k φ).fst_mem_names_of_mem_vertices
      ((base.addForm k φ).findNode?_mem_vertices hfind)
    rwa [NestedSequent.names_addForm] at hm
  obtain ⟨⟨sg₁, fs₁, cs₁⟩, hfind_b⟩ :=
    Option.isSome_iff_exists.mp ((base.findNode?_isSome_iff_mem_names w).mpr hw_b)
  have hv_b : v ∈ base.names := by rwa [NestedSequent.names_addForm] at hvG
  obtain ⟨H₁, hH₁, hHu₁, hvH₁⟩ :
      ∃ H₁ ∈ cs₁, H₁.name = u₁ ∧ v ∉ H₁.names := by
    rw [NestedSequent.addForm_def] at hfind
    by_cases hwk : w = k
    · subst hwk
      rw [base.findNode?_mapLocal_self w _, hfind_b] at hfind
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨_, _, rfl⟩
      exact ⟨H, hH, hHu, hvH⟩
    · rw [base.findNode?_mapLocal_ne hwk _ hwn, hfind_b] at hfind
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨_, _, hcs⟩
      rw [← hcs] at hH
      obtain ⟨H₁, hH₁, rfl⟩ := List.mem_map.mp hH
      exact ⟨H₁, hH₁, by simpa using hHu, by simpa using hvH⟩
  have heqv := NestedSequent.nodeEqv_addForm_shiftChild hwn hfind_b hH₁ hHu₁ hvH₁ k φ
  have hshift' := (NestedSequent.propPathLang_nodeEqv heqv w v _).mp hshift
  rw [NestedSequent.addForm_def, NestedSequent.propPathLang_mapLocal] at hshift'
  exact ⟨sg₁, fs₁, cs₁, H₁, hfind_b, hH₁, hHu₁, hv_b, hvH₁, hshift'⟩

private theorem ShiftCond.addForm [DecidableEq Name] {C : Set FrameCond} {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) (hs : ShiftCond C w u₁ v G)
    (k : Name) (φ : Formula Var Con Rel 0) :
    ShiftCond C w u₁ v (G.addForm k φ) := by
  obtain ⟨sg₀, fs₀, cs₀, H, hfind, hH, hHu, hvG, hvH, hshift⟩ := hs
  have heqv := NestedSequent.nodeEqv_addForm_shiftChild hwn hfind hH hHu hvH k φ
  have hshift' : ((G.addForm k φ).shiftChild w u₁ v).PropPathLang w
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v := by
    refine (NestedSequent.propPathLang_nodeEqv heqv w v _).mpr ?_
    rw [NestedSequent.addForm_def, NestedSequent.propPathLang_mapLocal]
    exact hshift
  by_cases hwk : w = k
  · subst hwk
    have hfind' : (G.addForm w φ).findNode? w = some (sg₀, φ :: fs₀, cs₀) := by
      rw [NestedSequent.addForm_def, G.findNode?_mapLocal_self w _, hfind]; rfl
    exact ⟨sg₀, φ :: fs₀, cs₀, H, hfind', hH, hHu, by simp [hvG], hvH, hshift'⟩
  · have hfind' : (G.addForm k φ).findNode? w =
        some (sg₀, fs₀, cs₀.map (NestedSequent.mapLocal k (fun sg fs ↦ (sg, φ :: fs)))) := by
      rw [NestedSequent.addForm_def, G.findNode?_mapLocal_ne hwk _ hwn, hfind]; rfl
    exact ⟨sg₀, fs₀, _, H.mapLocal k (fun sg fs ↦ (sg, φ :: fs)), hfind',
      List.mem_map_of_mem hH, by simp [hHu], by simp [hvG], by simp [hvH], hshift'⟩

private theorem ShiftCond.addTerm [DecidableEq Name] {C : Set FrameCond} {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) (hs : ShiftCond C w u₁ v G)
    (k : Name) (t : Term Var Con) :
    ShiftCond C w u₁ v (G.addTerm k t) := by
  obtain ⟨sg₀, fs₀, cs₀, H, hfind, hH, hHu, hvG, hvH, hshift⟩ := hs
  have heqv := NestedSequent.nodeEqv_addTerm_shiftChild hwn hfind hH hHu hvH k t
  have hshift' : ((G.addTerm k t).shiftChild w u₁ v).PropPathLang w
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v := by
    refine (NestedSequent.propPathLang_nodeEqv heqv w v _).mpr ?_
    rw [NestedSequent.addTerm_def, NestedSequent.propPathLang_mapLocal]
    exact hshift
  by_cases hwk : w = k
  · subst hwk
    have hfind' : (G.addTerm w t).findNode? w = some (t :: sg₀, fs₀, cs₀) := by
      rw [NestedSequent.addTerm_def, G.findNode?_mapLocal_self w _, hfind]; rfl
    exact ⟨t :: sg₀, fs₀, cs₀, H, hfind', hH, hHu, by simp [hvG], hvH, hshift'⟩
  · have hfind' : (G.addTerm k t).findNode? w =
        some (sg₀, fs₀, cs₀.map (NestedSequent.mapLocal k (fun sg fs ↦ (t :: sg, fs)))) := by
      rw [NestedSequent.addTerm_def, G.findNode?_mapLocal_ne hwk _ hwn, hfind]; rfl
    exact ⟨sg₀, fs₀, _, H.mapLocal k (fun sg fs ↦ (t :: sg, fs)), hfind',
      List.mem_map_of_mem hH, by simp [hHu], by simp [hvG], by simp [hvH], hshift'⟩

private theorem findNode?_addChild_of_mem [DecidableEq Name] {w k u₁ v : Name}
    (K : NestedSequent Name Var Con Rel) (hwK : w ∉ K.names) (hvK : v ∉ K.names) :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ∀ {sg₀ fs₀ cs₀ H}, G.findNode? w = some (sg₀, fs₀, cs₀) → H ∈ cs₀ →
      H.name = u₁ → v ∉ H.names →
      ∃ sg' fs' cs' H', (G.addChild k K).findNode? w = some (sg', fs', cs') ∧
        H' ∈ cs' ∧ H'.name = u₁ ∧ v ∉ H'.names
  | .node a sg fs cs, hwn, sg₀, fs₀, cs₀, H, hfind, hH, hHu, hvH => by
    have ih : ∀ M ∈ cs, M.WellNamed → ∀ {sg₀ fs₀ cs₀ H},
        M.findNode? w = some (sg₀, fs₀, cs₀) → H ∈ cs₀ → H.name = u₁ → v ∉ H.names →
        ∃ sg' fs' cs' H', (M.addChild k K).findNode? w = some (sg', fs', cs') ∧
          H' ∈ cs' ∧ H'.name = u₁ ∧ v ∉ H'.names :=
      fun M _ ↦ findNode?_addChild_of_mem K hwK hvK
    by_cases haw : a = w
    · subst haw
      simp only [NestedSequent.findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      by_cases hak : a = k
      · subst hak
        rw [NestedSequent.addChild_node_self, NestedSequent.findNode?_node_self]
        exact ⟨sg, fs, K :: cs, H, rfl, List.mem_cons_of_mem K hH, hHu, hvH⟩
      · rw [NestedSequent.addChild_node_ne hak, NestedSequent.findNode?_node_self]
        refine ⟨sg, fs, cs.map (·.addChild k K), H.addChild k K, rfl,
          List.mem_map_of_mem hH, by simp [hHu], ?_⟩
        rw [NestedSequent.mem_names_addChild]
        rintro (hm | ⟨_, hm⟩)
        · exact hvH hm
        · exact hvK hm
    · rw [NestedSequent.findNode?_node_ne haw] at hfind
      obtain ⟨M, hM, hMw⟩ := NestedSequent.findNodeList?_eq_some_mem hfind
      have hwM : w ∈ M.names :=
        NestedSequent.fst_mem_names_of_mem_vertices (M.findNode?_mem_vertices hMw)
      by_cases hak : a = k
      · subst hak
        rw [NestedSequent.addChild_node_self, NestedSequent.findNode?_node_ne haw,
          NestedSequent.findNodeList?_cons, (K.findNode?_eq_none_iff_notMem w).mpr hwK]
        exact ⟨sg₀, fs₀, cs₀, H, hfind, hH, hHu, hvH⟩
      · rw [NestedSequent.addChild_node_ne hak, NestedSequent.findNode?_node_ne haw]
        obtain ⟨sg', fs', cs', H', hM', hH', hHu', hvH'⟩ :=
          ih M hM (hwn.children M hM) hMw hH hHu hvH
        refine ⟨sg', fs', cs', H', ?_, hH', hHu', hvH'⟩
        rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hwn
        have hnd := hwn.2
        clear ih hwn haw hak hfind hH hHu hvH
        induction cs with
        | nil => simp at hM
        | cons A rest ih_c =>
          rw [List.map_cons, NestedSequent.findNodeList?_cons]
          rw [List.flatMap_cons, List.nodup_append] at hnd
          rcases List.mem_cons.mp hM with rfl | hMr
          · rw [hM']
          · have hwA : w ∉ A.names := fun hwA ↦
              hnd.2.2 w hwA w (List.mem_flatMap.mpr ⟨M, hMr, hwM⟩) rfl
            have hwAK : w ∉ (A.addChild k K).names := by
              rw [NestedSequent.mem_names_addChild]
              rintro (hm | ⟨_, hm⟩)
              · exact hwA hm
              · exact hwK hm
            rw [((A.addChild k K).findNode?_eq_none_iff_notMem w).mpr hwAK]
            exact ih_c hMr hnd.2.1

private theorem ShiftCond.addChild [DecidableEq Name] {C : Set FrameCond} {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) (hs : ShiftCond C w u₁ v G)
    {k : Name} (hk : k ∈ G.names) (K : NestedSequent Name Var Con Rel)
    (hdisj : ∀ z ∈ K.names, z ∉ G.names) :
    ShiftCond C w u₁ v (G.addChild k K) := by
  obtain ⟨sg₀, fs₀, cs₀, H, hfind, hH, hHu, hvG, hvH, hshift⟩ := hs
  have hwG : w ∈ G.names := G.fst_mem_names_of_mem_vertices (G.findNode?_mem_vertices hfind)
  have hwK : w ∉ K.names := fun hm ↦ hdisj w hm hwG
  have hvK : v ∉ K.names := fun hm ↦ hdisj v hm hvG
  obtain ⟨sg', fs', cs', H', hfind', hH', hHu', hvH'⟩ :=
    findNode?_addChild_of_mem K hwK hvK hwn hfind hH hHu hvH
  have heqv := NestedSequent.nodeEqv_addChild_shiftChild hwn hfind hH hHu hvH k K hdisj hvK
  have hk_s : (if k = u₁ then v else k) ∈ (G.shiftChild w u₁ v).names :=
    NestedSequent.mem_names_shiftChild_map hwn hfind hH hHu hvG hvH hk
  have hshift' : ((G.addChild k K).shiftChild w u₁ v).PropPathLang w
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v := by
    refine (NestedSequent.propPathLang_nodeEqv heqv w v _).mpr ?_
    rw [NestedSequent.propPathLang_def] at hshift ⊢
    obtain ⟨s, hs_lang, hps⟩ := hshift
    exact ⟨s, hs_lang, NestedSequent.propPath_addChild (if k = u₁ then v else k) hk_s hps⟩
  exact ⟨sg', fs', cs', H', hfind', hH', hHu',
    (NestedSequent.mem_names_addChild k K G).mpr (Or.inl hvG), hvH', hshift'⟩

private theorem findNode?_addChild_self_mem [DecidableEq Name] {w : Name}
    (H : NestedSequent Name Var Con Rel) (hwH : w ∉ H.names) :
    ∀ {base : NestedSequent Name Var Con Rel}, w ∈ base.names →
      ∃ sg₀ fs₀ cs₀, (base.addChild w H).findNode? w = some (sg₀, fs₀, H :: cs₀)
  | .node a sg fs cs, hw => by
    have ih : ∀ K ∈ cs, w ∈ K.names →
        ∃ sg₀ fs₀ cs₀, (K.addChild w H).findNode? w = some (sg₀, fs₀, H :: cs₀) :=
      fun K _ ↦ findNode?_addChild_self_mem H hwH
    by_cases haw : a = w
    · subst haw
      rw [NestedSequent.addChild_node_self, NestedSequent.findNode?_node_self]
      exact ⟨sg, fs, cs, rfl⟩
    · rw [NestedSequent.addChild_node_ne haw, NestedSequent.findNode?_node_ne haw]
      rw [NestedSequent.names_node, List.mem_cons] at hw
      have hwcs : ∃ K ∈ cs, w ∈ K.names := List.mem_flatMap.mp (hw.resolve_left (Ne.symm haw))
      clear haw hw
      induction cs with
      | nil => simp at hwcs
      | cons K rest ih_c =>
        rw [List.map_cons, NestedSequent.findNodeList?_cons]
        by_cases hwK : w ∈ K.names
        · obtain ⟨sg₀, fs₀, cs₀, hfindK⟩ := ih K List.mem_cons_self hwK
          rw [hfindK]
          exact ⟨sg₀, fs₀, cs₀, rfl⟩
        · have hnot : w ∉ (K.addChild w H).names := by
            rw [NestedSequent.mem_names_addChild]
            rintro (hm | ⟨_, hm⟩)
            · exact hwK hm
            · exact hwH hm
          rw [((K.addChild w H).findNode?_eq_none_iff_notMem w).mpr hnot]
          obtain ⟨A, hA, hwA⟩ := hwcs
          rcases List.mem_cons.mp hA with rfl | hAr
          · exact absurd hwA hwK
          · exact ih_c (fun B hB ↦ ih B (List.mem_cons_of_mem K hB)) ⟨A, hAr, hwA⟩

end ShiftHelpers

section ShiftAdmissibility

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem shift_aux [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} :
    ∀ {h : ℕ} {w u₁ v : Name} {G : NestedSequent Name Var Con Rel},
      ShiftCond C w u₁ v G → Derivable C .repaired h G →
      Derivable C .repaired h (G.shiftChild w u₁ v)
  | 0, w, u₁, v, G, hs, d => by
    cases d with
    | ax w' sg fs φ hwn hv hφ hlit hneg =>
      have hs' := hs
      obtain ⟨_, _, _, _, hfind, hH, hHu, hvG, hvH, _⟩ := hs'
      obtain ⟨sg', fs', hv', _, hsub⟩ :=
        NestedSequent.mem_vertices_shiftChild_map hwn hfind hH hHu hvG hvH hv
      exact Derivable.ax (if w' = u₁ then v else w') sg' fs' φ (hs.wellNamed_shiftChild hwn) hv'
        (hsub φ hφ) hlit (hsub φ.neg hneg)
  | h + 1, w, u₁, v, G, hs, d => by
    have hwnG := d.wellNamed
    have hwn_s := hs.wellNamed_shiftChild hwnG
    let f : Name → Name := fun z ↦ if z = u₁ then v else z
    cases d with
    | ax w' sg fs φ hwn hv hφ hlit hneg =>
      obtain ⟨_, _, _, _, hfind, hH, hHu, hvG, hvH, _⟩ := hs
      obtain ⟨sg', fs', hv', _, hsub⟩ :=
        NestedSequent.mem_vertices_shiftChild_map hwn hfind hH hHu hvG hvH hv
      exact Derivable.ax (f w') sg' fs' φ hwn_s hv' (hsub φ hφ) hlit (hsub φ.neg hneg)
    | or w' φ ψ base _ hw' heqv dprem =>
      have hwn_b : base.WellNamed :=
        (base.wellNamed_addForm_iff w' _).mp (heqv.wellNamed_iff.mp hwnG)
      have hs_b := (hs.nodeEqv hwnG heqv).of_addForm hwn_b
      have heqv_s := (NodeEqv.shiftChild w u₁ v hwnG heqv).trans
        (hs_b.nodeEqv_addForm hwn_b w' (φ.or ψ))
      have hs_1 := hs_b.addForm hwn_b w' φ
      have hs_2 := hs_1.addForm (by simp [hwn_b]) w' ψ
      have ih := shift_aux hs_2 dprem
      have ih' := ih.nodeEqv
        ((hs_1.nodeEqv_addForm (by simp [hwn_b]) w' ψ).trans
          (NodeEqv.addForm (f w') ψ (hs_b.nodeEqv_addForm hwn_b w' φ)))
      exact Derivable.or (f w') φ ψ (base.shiftChild w u₁ v) (G.shiftChild w u₁ v)
        (hs_b.mem_names_map hwn_b hw') heqv_s ih'
    | and w' φ ψ base _ hw' heqv d₁ d₂ =>
      have hwn_b : base.WellNamed :=
        (base.wellNamed_addForm_iff w' _).mp (heqv.wellNamed_iff.mp hwnG)
      have hs_b := (hs.nodeEqv hwnG heqv).of_addForm hwn_b
      have heqv_s := (NodeEqv.shiftChild w u₁ v hwnG heqv).trans
        (hs_b.nodeEqv_addForm hwn_b w' (φ.and ψ))
      have ih₁ := (shift_aux (hs_b.addForm hwn_b w' φ) d₁).nodeEqv
        (hs_b.nodeEqv_addForm hwn_b w' φ)
      have ih₂ := (shift_aux (hs_b.addForm hwn_b w' ψ) d₂).nodeEqv
        (hs_b.nodeEqv_addForm hwn_b w' ψ)
      exact Derivable.and (f w') φ ψ (base.shiftChild w u₁ v) (G.shiftChild w u₁ v)
        (hs_b.mem_names_map hwn_b hw') heqv_s ih₁ ih₂
    | ex w' sg fs t ψ _ hv ht hex dprem =>
      have ⟨_, _, _, _, hfind, hH, hHu, hvG, hvH, _⟩ := hs
      obtain ⟨sg', fs', hv', hsub_t, hsub_f⟩ :=
        NestedSequent.mem_vertices_shiftChild_map hwnG hfind hH hHu hvG hvH hv
      have ih := (shift_aux (hs.addForm hwnG w' (ψ.open0 t)) dprem).nodeEqv
        (hs.nodeEqv_addForm hwnG w' (ψ.open0 t))
      exact Derivable.ex (f w') sg' fs' t ψ (G.shiftChild w u₁ v)
        hv' (hsub_t t ht) (hsub_f _ hex) ih
    | all w' y ψ base _ hw' heqv hy dprem =>
      have hwn_b : base.WellNamed :=
        (base.wellNamed_addForm_iff w' _).mp (heqv.wellNamed_iff.mp hwnG)
      have hs_b := (hs.nodeEqv hwnG heqv).of_addForm hwn_b
      have heqv_s := (NodeEqv.shiftChild w u₁ v hwnG heqv).trans
        (hs_b.nodeEqv_addForm hwn_b w' ψ.all)
      have hs_t := hs_b.addTerm hwn_b w' (.fvar y)
      have hs_tf := hs_t.addForm (by simp [hwn_b]) w' (ψ.open0 (.fvar y))
      have ih := (shift_aux hs_tf dprem).nodeEqv
        ((hs_t.nodeEqv_addForm (by simp [hwn_b]) w' (ψ.open0 (.fvar y))).trans
          (NodeEqv.addForm (f w') (ψ.open0 (.fvar y))
            (hs_b.nodeEqv_addTerm hwn_b w' (.fvar y))))
      have hy' : y ∉ (G.shiftChild w u₁ v).freeVars :=
        fun hm ↦ hy (G.freeVars_shiftChild_subset w u₁ v hm)
      exact Derivable.all (f w') y ψ (base.shiftChild w u₁ v) (G.shiftChild w u₁ v)
        (hs_b.mem_names_map hwn_b hw') heqv_s hy' ih
    | dia w' u sg fs φ _ hv hdia hu hpath dprem =>
      have ⟨_, _, _, _, hfind, hH, hHu, hvG, hvH, hshift⟩ := hs
      obtain ⟨sg', fs', hv', _, hsub_f⟩ :=
        NestedSequent.mem_vertices_shiftChild_map hwnG hfind hH hHu hvG hvH hv
      have ih := (shift_aux (hs.addForm hwnG u φ) dprem).nodeEqv
        (hs.nodeEqv_addForm hwnG u φ)
      have hpath' := NestedSequent.propPathLang_shiftChild
        hwnG hfind hH hHu hvG hvH hshift hpath
      exact Derivable.dia (f w') (f u) sg' fs' φ (G.shiftChild w u₁ v)
        hv' (hsub_f _ hdia) (hs.mem_names_map hwnG hu) hpath' ih
    | box w' u' φ base _ hw' heqv hu' dprem =>
      have hwn_b : base.WellNamed :=
        (base.wellNamed_addForm_iff w' _).mp (heqv.wellNamed_iff.mp hwnG)
      have hs_b := (hs.nodeEqv hwnG heqv).of_addForm hwn_b
      have heqv_s := (NodeEqv.shiftChild w u₁ v hwnG heqv).trans
        (hs_b.nodeEqv_addForm hwn_b w' φ.box)
      have hdisj : ∀ z ∈ (NestedSequent.node u' [] [φ] [] :
          NestedSequent Name Var Con Rel).names, z ∉ base.names := fun z hz ↦ by
        simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
        exact hz ▸ hu'
      have hs_c := hs_b.addChild hwn_b hw' (.node u' [] [φ] []) hdisj
      have ih := (shift_aux hs_c dprem).nodeEqv
        (hs_b.nodeEqv_addChild hwn_b w' (.node u' [] [φ] []) hdisj)
      exact Derivable.box (f w') u' φ (base.shiftChild w u₁ v) (G.shiftChild w u₁ v)
        (hs_b.mem_names_map hwn_b hw') heqv_s (hs_b.notMem_names hwn_b hu') ih
    | nidref w' t _ hw' dprem =>
      have ih := (shift_aux (hs.addForm hwnG w' (.neq (.free t) (.free t))) dprem).nodeEqv
        (hs.nodeEqv_addForm hwnG w' (.neq (.free t) (.free t)))
      exact Derivable.nidref (f w') t (G.shiftChild w u₁ v) (hs.mem_names_map hwnG hw') ih
    | idrep w' sg fs t s N _ hv hneq hneg hN dprem =>
      have ⟨_, _, _, _, hfind, hH, hHu, hvG, hvH, _⟩ := hs
      obtain ⟨sg', fs', hv', _, hsub_f⟩ :=
        NestedSequent.mem_vertices_shiftChild_map hwnG hfind hH hHu hvG hvH hv
      have ih := (shift_aux (hs.addForm hwnG w' (N.open0 s)) dprem).nodeEqv
        (hs.nodeEqv_addForm hwnG w' (N.open0 s))
      exact Derivable.idrep (f w') sg' fs' t s N (G.shiftChild w u₁ v)
        hv' (hsub_f _ hneq) hneg (hsub_f _ hN) ih
    | drep w' sg fs t s _ hv ht hneq dprem =>
      have ⟨_, _, _, _, hfind, hH, hHu, hvG, hvH, _⟩ := hs
      obtain ⟨sg', fs', hv', hsub_t, hsub_f⟩ :=
        NestedSequent.mem_vertices_shiftChild_map hwnG hfind hH hHu hvG hvH hv
      have ih := (shift_aux (hs.addTerm hwnG w' s) dprem).nodeEqv
        (hs.nodeEqv_addTerm hwnG w' s)
      exact Derivable.drep (f w') sg' fs' t s (G.shiftChild w u₁ v)
        hv' (hsub_t t ht) (hsub_f _ hneq) ih
    | idrig w' u sg fs s t _ hv hneq hu _ dprem =>
      have ⟨_, _, _, _, hfind, hH, hHu, hvG, hvH, _⟩ := hs
      obtain ⟨sg', fs', hv', _, hsub_f⟩ :=
        NestedSequent.mem_vertices_shiftChild_map hwnG hfind hH hHu hvG hvH hv
      have ih := (shift_aux (hs.addForm hwnG u (.neq (.free s) (.free t))) dprem).nodeEqv
        (hs.nodeEqv_addForm hwnG u (.neq (.free s) (.free t)))
      by_cases hfeq : f w' = f u
      · change (f w', sg', fs') ∈ (G.shiftChild w u₁ v).vertices at hv'
        rw [hfeq] at hv'
        exact Derivable.weaken_height (Nat.le_succ h)
          (lem_ctr_admiss_of_mem hwn_s hv' (hsub_f _ hneq) ih)
      · exact Derivable.idrig (f w') (f u) sg' fs' s t (G.shiftChild w u₁ v)
          hv' (hsub_f _ hneq) (hs.mem_names_map hwnG hu) hfeq ih
    | dp w' u sg fs t _ hdom hv ht hu _ hsc dprem =>
      have ⟨_, _, _, _, hfind, hH, hHu, hvG, hvH, hshift⟩ := hs
      obtain ⟨sg', fs', hv', hsub_t, _⟩ :=
        NestedSequent.mem_vertices_shiftChild_map hwnG hfind hH hHu hvG hvH hv
      have ih := (shift_aux (hs.addTerm hwnG u t) dprem).nodeEqv
        (hs.nodeEqv_addTerm hwnG u t)
      by_cases hfeq : f w' = f u
      · change (f w', sg', fs') ∈ (G.shiftChild w u₁ v).vertices at hv'
        rw [hfeq] at hv'
        exact Derivable.weaken_height (Nat.le_succ h)
          (lem_tc_admiss_of_mem hwn_s hv' (hsub_t t ht) ih)
      · exact Derivable.dp (f w') (f u) sg' fs' t (G.shiftChild w u₁ v)
          hdom hv' (hsub_t t ht) (hs.mem_names_map hwnG hu) hfeq
          (dpSideCond_shiftChild hwnG hfind hH hHu hvG hvH hshift hsc) ih
    | d w' u' _ hser hw' hu' dprem =>
      have hdisj : ∀ z ∈ (NestedSequent.node u' [] [] [] :
          NestedSequent Name Var Con Rel).names, z ∉ G.names := fun z hz ↦ by
        simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
        exact hz ▸ hu'
      have hs_c := hs.addChild hwnG hw' (.node u' [] [] []) hdisj
      have ih := (shift_aux hs_c dprem).nodeEqv
        (hs.nodeEqv_addChild hwnG w' (.node u' [] [] []) hdisj)
      exact Derivable.d (f w') u' (G.shiftChild w u₁ v) hser
        (hs.mem_names_map hwnG hw') (hs.notMem_names hwnG hu') ih
    | ne w' y _ hne_C hw' hy dprem =>
      have ih := (shift_aux (hs.addTerm hwnG w' (.fvar y)) dprem).nodeEqv
        (hs.nodeEqv_addTerm hwnG w' (.fvar y))
      have hy' : y ∉ (G.shiftChild w u₁ v).freeVars :=
        fun hm ↦ hy (G.freeVars_shiftChild_subset w u₁ v hm)
      exact Derivable.ne (f w') y (G.shiftChild w u₁ v) hne_C
        (hs.mem_names_map hwnG hw') hy' ih
    | cd w' t _ hcd hw' dprem =>
      have ih := (shift_aux (hs.addTerm hwnG w' t) dprem).nodeEqv
        (hs.nodeEqv_addTerm hwnG w' t)
      exact Derivable.cd (f w') t (G.shiftChild w u₁ v) hcd
        (hs.mem_names_map hwnG hw') ih

public section

/-- **Lemma (`lem:shift-admiss`)**: height-preserving admissibility of `shiftChild` in
`NQ°.K(C)` (`DpMode.repaired`) under the repaired conclusion reachability condition
`(G.shiftChild w u₁ v).PropPathLang w ((ofGpcSet (gpcSet C)).lang [.fwd]) v`
(Erratum 3a repair, `body-proof-prop2.tex:299-357`). -/
theorem lem_shift_admiss [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h : ℕ} {w u₁ v : Name} {G : NestedSequent Name Var Con Rel}
    {sg₀ : List (Term Var Con)} {fs₀ : List (Formula Var Con Rel 0)}
    {cs₀ : List (NestedSequent Name Var Con Rel)} {H : NestedSequent Name Var Con Rel}
    (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀) (hHu : H.name = u₁)
    (hvG : v ∈ G.names) (hvH : v ∉ H.names)
    (hshift : (G.shiftChild w u₁ v).PropPathLang w
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v)
    (d : Derivable C .repaired h G) :
    Derivable C .repaired h (G.shiftChild w u₁ v) :=
  shift_aux ⟨sg₀, fs₀, cs₀, H, hfind, hH, hHu, hvG, hvH, hshift⟩ d

/-- Convenience wrapper for `lem_shift_admiss`: shifting a fresh singleton child `[φ]_{u₁}`
attached at `w` into any reachable component `v ∈ base.names` preserves height in
`DpMode.repaired`. -/
theorem lem_shift_admiss_box_child [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h : ℕ} {w u₁ v : Name} {base : NestedSequent Name Var Con Rel}
    {φ : Formula Var Con Rel 0}
    (hw : w ∈ base.names) (hu₁ : u₁ ∉ base.names) (hv : v ∈ base.names)
    (hpath : base.PropPathLang w ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v)
    (d : Derivable C .repaired h (base.addChild w (.node u₁ [] [φ] []))) :
    Derivable C .repaired h (base.addForm v φ) := by
  let H : NestedSequent Name Var Con Rel := .node u₁ [] [φ] []
  have hwu : w ≠ u₁ := fun heq ↦ hu₁ (heq ▸ hw)
  have hvu : v ≠ u₁ := fun heq ↦ hu₁ (heq ▸ hv)
  have hwH : w ∉ H.names := by simp [H, hwu]
  have hvH : v ∉ H.names := by simp [H, hvu]
  obtain ⟨sg₀, fs₀, cs₀, hfind⟩ := findNode?_addChild_self_mem H hwH hw
  have heqv := NestedSequent.nodeEqv_shiftChild_addChild_node (v := v) hu₁ hw φ
  have hshift : ((base.addChild w H).shiftChild w u₁ v).PropPathLang w
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v := by
    refine (NestedSequent.propPathLang_nodeEqv heqv w v _).mpr ?_
    rw [NestedSequent.addForm_def, NestedSequent.propPathLang_mapLocal]
    exact hpath
  exact (lem_shift_admiss hfind List.mem_cons_self (by simp [H])
    ((NestedSequent.mem_names_addChild w H base).mpr (Or.inl hv)) hvH hshift d).nodeEqv heqv

end

end ShiftAdmissibility

section Errata3aAnd3b

private theorem erratum3a_derivable (C : Set FrameCond) :
    let φ : Formula Empty Unit (fun _ ↦ Unit) 0 :=
      .or (.pred () Fin.elim0) (.npred () Fin.elim0)
    let H : NestedSequent ℕ Empty Unit (fun _ ↦ Unit) := .node 1 [] [] []
    let G₀ : NestedSequent ℕ Empty Unit (fun _ ↦ Unit) := .node 0 [] [φ.dia] [H]
    Derivable C .repaired 2 G₀ := by
  intro φ H G₀
  let p : Formula Empty Unit (fun _ ↦ Unit) 0 := .pred () Fin.elim0
  let np : Formula Empty Unit (fun _ ↦ Unit) 0 := .npred () Fin.elim0
  let G₁ : NestedSequent ℕ Empty Unit (fun _ ↦ Unit) := .node 0 [] [φ.dia] [.node 1 [] [φ] []]
  let G₂ : NestedSequent ℕ Empty Unit (fun _ ↦ Unit) :=
    .node 0 [] [φ.dia] [.node 1 [] [np, p] []]
  have hax : Derivable C .repaired 0 G₂ :=
    Derivable.ax 1 [] [np, p] p (by rw [NestedSequent.wellNamed_iff]; simp [G₂])
      (by simp [G₂]) (by simp) (by simp [p]) (by simp [p, np])
  have hprem_or : ((G₀.addForm 1 p).addForm 1 np) = G₂ := by
    simp [G₀, H, G₂, φ, p, np, NestedSequent.addForm_def,
      NestedSequent.mapLocal_node_ne (by decide : (0 : ℕ) ≠ 1)]
  have hor_concl : G₁ = G₀.addForm 1 φ := by
    simp [G₀, H, G₁, NestedSequent.addForm_def,
      NestedSequent.mapLocal_node_ne (by decide : (0 : ℕ) ≠ 1)]
  have hor : Derivable C .repaired 1 G₁ :=
    Derivable.or 1 p np G₀ G₁ (by simp [G₀, H]) (hor_concl ▸ NodeEqv.refl _)
      (hprem_or ▸ hax)
  have hpath : G₀.PropPathLang 0 ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) 1 := by
    rw [NestedSequent.propPathLang_def]
    refine ⟨[.fwd], SetRel.PathGrammar.self_mem_lang _ _, ?_⟩
    rw [G₀.propPath_singleton_iff, SetRel.letterRel_fwd, NestedSequent.mem_edges_node]
    exact Or.inl ⟨rfl, H, List.mem_cons_self, by simp [H]⟩
  exact Derivable.dia 0 1 [] [φ.dia] φ G₀ (by simp [G₀]) (by simp) (by simp [G₀, H]) hpath
    (hor_concl ▸ hor)

public section

/-- **Erratum 3a (`body-proof-prop2.tex:303-357`)**: under `C := {.gpc 1 0, .gpc 0 2}`,
`G₀ := [◇(P ∨ ¬̇P), [∅]₁]₀` is well-named, derivable at height `2`, and satisfies the **premise**
reachability condition `0 ~>^{L_{S(G₀)}(fwd)} 0` via `[.fwd, .bwd]`, yet its shifted sequent
`G₀.shiftChild 0 1 0 = [◇(P ∨ ¬̇P)]₀` is invalid on `FrameClass C` and unprovable in
`DpMode.repaired`. -/
theorem erratum3a_premise_shift_unsound :
    let C : Set FrameCond := {.gpc 1 0, .gpc 0 2}
    let φ : Formula Empty Unit (fun _ ↦ Unit) 0 :=
      .or (.pred () Fin.elim0) (.npred () Fin.elim0)
    let H : NestedSequent ℕ Empty Unit (fun _ ↦ Unit) := .node 1 [] [] []
    let G₀ : NestedSequent ℕ Empty Unit (fun _ ↦ Unit) := .node 0 [] [φ.dia] [H]
    G₀.WellNamed ∧
      G₀.findNode? 0 = some ([], [φ.dia], [H]) ∧ H.name = 1 ∧ 0 ∈ G₀.names ∧ 0 ∉ H.names ∧
      G₀.PropPathLang 0 ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) 0 ∧
      Derivable C .repaired 2 G₀ ∧
      ¬ SeqValid.{0, 0, 0, 0, 0, 0} C (G₀.shiftChild 0 1 0) ∧
      ¬ Provable C .repaired (G₀.shiftChild 0 1 0) := by
  intro C φ H G₀
  have hwn : G₀.WellNamed := by rw [NestedSequent.wellNamed_iff]; simp [G₀, H]
  have hfind : G₀.findNode? 0 = some ([], [φ.dia], [H]) := by simp [G₀]
  have hHname : H.name = 1 := by simp [H]
  have h0G : 0 ∈ G₀.names := by simp [G₀]
  have h0H : 0 ∉ H.names := by simp [H]
  have hpath0 : G₀.PropPathLang 0 ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) 0 := by
    rw [NestedSequent.propPathLang_def]
    refine ⟨[.fwd, .bwd], ?_, ?_⟩
    · rw [SetRel.PathGrammar.mem_lang_iff]
      have h02 : (SetRel.PathGrammar.ofGpcSet (gpcSet C)).Derives [.fwd] [.fwd, .fwd] :=
        Relation.ReflTransGen.single
          (SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, [.fwd, .fwd]⟩)
            (SetRel.PathGrammar.mem_ofGpcSet_iff.mpr ⟨[.fwd, .fwd],
              mem_gpcSet_iff.mpr ⟨0, 2, Or.inr rfl, by rw [FrameCond.gpcWord_def]; rfl⟩,
              Or.inl rfl⟩))
      have h10 : (SetRel.PathGrammar.ofGpcSet (gpcSet C)).Derives [.fwd] [.bwd] :=
        Relation.ReflTransGen.single
          (SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, [.bwd]⟩)
            (SetRel.PathGrammar.mem_ofGpcSet_iff.mpr ⟨[.bwd],
              mem_gpcSet_iff.mpr ⟨1, 0, Or.inl rfl, by rw [FrameCond.gpcWord_def]; rfl⟩,
              Or.inl rfl⟩))
      exact h02.trans (by
        simpa using SetRel.PathGrammar.Derives.append (Relation.ReflTransGen.refl (a := [.fwd]))
          h10)
    · rw [show ([.fwd, .bwd] : SetRel.PathWord) = [.fwd] ++ [.bwd] from rfl,
        G₀.propPath_append_iff]
      refine ⟨1, ?_, ?_⟩
      · rw [G₀.propPath_singleton_iff, SetRel.letterRel_fwd, NestedSequent.mem_edges_node]
        exact Or.inl ⟨rfl, H, List.mem_cons_self, hHname⟩
      · rw [G₀.propPath_singleton_iff, SetRel.letterRel_bwd, SetRel.mem_inv,
          NestedSequent.mem_edges_node]
        exact Or.inl ⟨rfl, H, List.mem_cons_self, hHname⟩
  have hder : Derivable C .repaired 2 G₀ := erratum3a_derivable C
  have hshift_eq : G₀.shiftChild 0 1 0 = .node 0 [] [φ.dia] [] := by
    rw [G₀.shiftChild_eq_of_child hwn hfind List.mem_cons_self hHname]
    simp only [G₀, H, NestedSequent.removeChild_def, NestedSequent.mergeInto_def,
      NestedSequent.mapNode_node_self, NestedSequent.sig_node, NestedSequent.forms_node,
      NestedSequent.children_node, List.append_nil, List.filter_cons, hHname,
      ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
  have hnval : ¬ SeqValid.{0, 0, 0, 0, 0, 0} C (G₀.shiftChild 0 1 0) := by
    intro hval
    let M : Model.{0, 0} Unit (fun _ ↦ Unit) :=
      { W := Fin 2, w_nonempty := ⟨0⟩, R := ∅, U := Fin 1, u_nonempty := ⟨0⟩,
        D := fun _ ↦ Set.univ, predInterp := fun _ _ _ ↦ ∅,
        constInterp := fun _ _ ↦ 0, constInterp_rigid := fun _ h ↦ False.elim h }
    have hM : M.toFrame ∈ FrameClass.{0, 0} C := by
      rw [mem_frameClass_iff]
      rintro c (rfl | rfl)
      · rw [Frame.satisfiesCond_gpc, gpcSatisfied_gpcWord_iff]
        intro a b _ hab _
        simp only [relPow_succ, relPow_zero, SetRel.comp_id] at hab
        exact False.elim hab
      · rw [Frame.satisfiesCond_gpc, gpcSatisfied_gpcWord_iff]
        intro a b _ _ hbc
        simp only [relPow_succ] at hbc
        obtain ⟨_, h, _⟩ := hbc
        exact False.elim h
    have hsat := (seqValid_iff C _).mp hval M hM Empty.elim (fun _ ↦ 0)
    rw [hshift_eq] at hsat
    have hn : ¬ M.SeqSatisfies Empty.elim (fun _ ↦ 0) (.node 0 [] [φ.dia] []) := by
      rw [Model.not_seqSatisfies_iff]
      refine ⟨fun a b hab ↦ ?_, fun u sg fs t hv ht ↦ ?_, fun u sg fs ψ hv hψ ↦ ?_⟩
      · rw [NestedSequent.mem_edges_node] at hab
        rcases hab with ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> exact absurd h List.not_mem_nil
      · simp only [NestedSequent.mem_vertices_node, Prod.mk.injEq, List.not_mem_nil, false_and,
          exists_false, or_false] at hv
        rcases hv with ⟨_, rfl, _⟩
        simp at ht
      · simp only [NestedSequent.mem_vertices_node, Prod.mk.injEq, List.not_mem_nil, false_and,
          exists_false, or_false] at hv
        rcases hv with ⟨rfl, rfl, rfl⟩
        rw [List.mem_singleton] at hψ
        subst hψ
        simp [Model.satisfies_def, M]
    exact hn hsat
  exact ⟨hwn, hfind, hHname, h0G, h0H, hpath0, hder, hnval,
    fun hp ↦ hnval (provable_repaired_sound hp)⟩

/-- **Erratum 3b (`body-proof-prop2.tex:351-352`, Remark 2.1)**: for `C := {.id, .gpc 1 1}`, the
grammar `S4 ∪ S(G)` collapses to `S5` (`(s4 ∪ ofGpcSet (gpcSet C)).lang [.fwd] = s5.lang [.fwd]`),
yet `FrameCond.dd ∉ FrameCond.closure.{0, 0} C`. -/
theorem erratum3b_closure_not_dd_of_id_gpc11 :
    let C : Set FrameCond := {.id, .gpc 1 1}
    (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] = s5.lang [.fwd] ∧
      FrameCond.dd ∉ FrameCond.closure.{0, 0} C := by
  intro C
  constructor
  · have hbwd : [.bwd] ∈ (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] := by
      rw [SetRel.PathGrammar.mem_lang_iff]
      have hs1 : (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).Step [.fwd] [.bwd, .fwd] :=
        SetRel.PathGrammar.Step.mono Set.subset_union_right
          (SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, [.bwd, .fwd]⟩)
            (SetRel.PathGrammar.mem_ofGpcSet_iff.mpr ⟨[.bwd, .fwd],
              mem_gpcSet_iff.mpr ⟨1, 1, Or.inr rfl, by rw [FrameCond.gpcWord_def]; rfl⟩,
              Or.inl rfl⟩))
      exact (Relation.ReflTransGen.single hs1).tail
        ⟨[.bwd], [], ⟨.fwd, []⟩, Or.inl (by simp), rfl, rfl⟩
    rcases s4_union_ofGpcSet_lang_eq (gpcSet C) .fwd with heq | heq
    · rw [heq, mem_s4_lang_iff] at hbwd
      exact absurd (hbwd .bwd List.mem_cons_self) (by decide)
    · exact heq
  · intro hdd
    rw [FrameCond.mem_closure_iff] at hdd
    let F : Frame.{0, 0} :=
      { W := Fin 2, w_nonempty := ⟨0⟩, R := {(0, 1), (1, 1)}, U := Fin 1,
        u_nonempty := ⟨0⟩, D := fun w ↦ if w = 0 then ∅ else Set.univ }
    have hF : F ∈ FrameClass.{0, 0} C := by
      rw [mem_frameClass_iff]
      rintro c (rfl | rfl)
      · rw [Frame.satisfiesCond_id, Frame.isIncreasing_iff]
        rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x hx <;> simp_all [F]
      · rw [Frame.satisfiesCond_gpc, gpcSatisfied_gpcWord_iff]
        intro a b c hab hac
        simp only [relPow_succ, relPow_zero, SetRel.comp_id, Set.mem_insert_iff,
          Set.mem_singleton_iff, Prod.mk.injEq, F] at hab hac ⊢
        rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hac with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hdec := (Frame.satisfiesCond_dd F).mp (hdd F hF)
    rw [Frame.isDecreasing_iff] at hdec
    have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ F.R := Or.inl rfl
    have hmem : (0 : Fin 1) ∈ F.D 0 := hdec h01 (by simp [F])
    simp [F] at hmem

end

end Errata3aAnd3b

section ExtendedBarcanRule

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem addChild_addForm_singleton [DecidableEq Name] {w u : Name}
    (φ : Formula Var Con Rel 0) :
    ∀ {G : NestedSequent Name Var Con Rel}, w ∈ G.names → u ∉ G.names →
      G.addChild w (.node u [] [φ] []) = (G.addChild w (.node u [] [] [])).addForm u φ
  | .node a sg fs cs, hw, hu => by
    have ih : ∀ K ∈ cs, w ∈ K.names → u ∉ K.names →
        K.addChild w (.node u [] [φ] []) = (K.addChild w (.node u [] [] [])).addForm u φ :=
      fun K _ ↦ addChild_addForm_singleton φ
    have hua : a ≠ u := fun heq ↦ hu (heq ▸ by simp)
    have hucs : ∀ K ∈ cs, u ∉ K.names := fun K hK hm ↦ hu <| by
      rw [NestedSequent.names_node]
      exact List.mem_cons_of_mem a (List.mem_flatMap.mpr ⟨K, hK, hm⟩)
    by_cases haw : a = w
    · subst haw
      rw [NestedSequent.addChild_node_self, NestedSequent.addChild_node_self,
        NestedSequent.addForm_def, NestedSequent.mapLocal_node_ne hua, List.map_cons,
        NestedSequent.mapLocal_node_self]
      congr 1; congr 1
      refine ((List.map_congr_left fun K hK ↦
        NestedSequent.mapLocal_eq_self_of_notMem _ (hucs K hK)).trans (List.map_id' cs)).symm
    · rw [NestedSequent.addChild_node_ne haw, NestedSequent.addChild_node_ne haw,
        NestedSequent.addForm_def, NestedSequent.mapLocal_node_ne hua, List.map_map]
      congr 1
      refine List.map_congr_left fun K hK ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← NestedSequent.addForm_def]
      by_cases hwK : w ∈ K.names
      · exact ih K hK hwK (hucs K hK)
      · simp only [NestedSequent.addChild_def, NestedSequent.mapNode_eq_self_of_notMem _ hwK,
          NestedSequent.addForm_def, NestedSequent.mapLocal_eq_self_of_notMem _ (hucs K hK)]

private theorem all_abs0_addForm_admiss [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {base : NestedSequent Name Var Con Rel}
    {w : Name} (ψ : Formula Var Con Rel 0) (x : Var)
    (hw : w ∈ base.names) (hx : x ∉ base.freeVars)
    (d : Derivable C mode h (base.addForm w ψ)) :
    Derivable C mode (h + 1) (base.addForm w (ψ.abs0 x).all) :=
  rmk_all_rule_subsumes_EBR C mode w x ψ base hw hx
    ((NestedSequent.addForm_addTerm_comm w w ψ (.fvar x) base) ▸ lem_tw_admiss w (.fvar x) d)

private theorem box_lift_admiss [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {base : NestedSequent Name Var Con Rel}
    {w : Name} {α β : Formula Var Con Rel 0}
    (hw : w ∈ base.names)
    (hstep : ∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} {u : Name},
      u ∈ G.names → G.freeVars ⊆ base.freeVars →
      Derivable C mode h (G.addForm u α) → Provable C mode (G.addForm u β))
    (hp : Provable C mode (base.addForm w α.box)) :
    Provable C mode (base.addForm w β.box) := by
  classical
  obtain ⟨h, d⟩ := hp
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset base.names.toFinset
  rw [List.mem_toFinset] at hu
  have d₁ := lem_box_inver hw (NodeEqv.refl _) hu d
  let base' := base.addChild w (.node u [] [] [])
  have hu_in : u ∈ base'.names :=
    (NestedSequent.mem_names_addChild w (.node u [] [] []) base).mpr (Or.inr ⟨hw, by simp⟩)
  have hfv' : base'.freeVars ⊆ base.freeVars := fun z hm ↦
    (NestedSequent.freeVars_addChild_subset w (.node u [] [] []) base hm).elim id (by simp)
  have hα : base'.addForm u α = base.addChild w (.node u [] [α] []) :=
    (addChild_addForm_singleton α hw hu).symm
  obtain ⟨h', d₂⟩ := hstep hu_in hfv' (hα ▸ d₁)
  have hβ : base'.addForm u β = base.addChild w (.node u [] [β] []) :=
    (addChild_addForm_singleton β hw hu).symm
  exact ⟨h' + 1,
    Derivable.box w u β base (base.addForm w β.box) hw (NodeEqv.refl _) hu (hβ ▸ d₂)⟩

private theorem imp_lift_admiss [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {base : NestedSequent Name Var Con Rel}
    {w : Name} {φ α β : Formula Var Con Rel 0} (x : Var)
    (hw : w ∈ base.names) (hx : x ∉ base.freeVars) (hxφ : x ∉ φ.freeVars)
    (hstep : ∀ {G : NestedSequent Name Var Con Rel},
      w ∈ G.names → x ∉ G.freeVars →
      Provable C mode (G.addForm w α) → Provable C mode (G.addForm w β))
    (hp : Provable C mode (base.addForm w (φ.imp α))) :
    Provable C mode (base.addForm w (φ.imp β)) := by
  obtain ⟨h, d⟩ := hp
  rw [Formula.imp_def] at d
  have d₁ := lem_or_inver hw (NodeEqv.refl _) d
  have hx₁ : x ∉ (base.addForm w φ.neg).freeVars := fun hm ↦
    (base.freeVars_addForm_subset w φ.neg hm).elim hx (by simp [hxφ])
  obtain ⟨h', d₂⟩ := hstep (by simp [hw]) hx₁ ⟨h, d₁⟩
  rw [Formula.imp_def]
  exact ⟨h' + 1, Derivable.or w φ.neg β base (base.addForm w (φ.neg.or β)) hw (NodeEqv.refl _) d₂⟩

private theorem boxedChain_addForm_admiss [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} :
    ∀ (xs : List (Formula Var Con Rel 0)) {base : NestedSequent Name Var Con Rel} {w : Name}
      (ψ : Formula Var Con Rel 0) (x : Var),
      w ∈ base.names → x ∉ base.freeVars → (∀ φ ∈ xs, x ∉ φ.freeVars) →
      Provable C mode (base.addForm w (boxedChain xs ψ)) →
      Provable C mode (base.addForm w (boxedChain xs (ψ.abs0 x).all))
  | [], base, w, ψ, x, hw, hx, _, hp => by
    rw [boxedChain_nil] at hp ⊢
    exact box_lift_admiss hw
      (fun hu hsub d ↦ ⟨_, all_abs0_addForm_admiss ψ x hu (fun hm ↦ hx (hsub hm)) d⟩) hp
  | [φ], base, w, ψ, x, hw, hx, hfree, hp => by
    rw [boxedChain_singleton] at hp ⊢
    exact imp_lift_admiss x hw hx (hfree φ List.mem_cons_self)
      (fun hw' hx' hp' ↦ box_lift_admiss hw'
        (fun hu hsub d ↦ ⟨_, all_abs0_addForm_admiss ψ x hu (fun hm ↦ hx' (hsub hm)) d⟩) hp')
      hp
  | φ₁ :: φ₂ :: rest, base, w, ψ, x, hw, hx, hfree, hp => by
    rw [boxedChain_cons_cons] at hp ⊢
    exact imp_lift_admiss x hw hx (hfree φ₁ List.mem_cons_self)
      (fun hw' hx' hp' ↦ box_lift_admiss hw'
        (fun hu hsub d ↦ boxedChain_addForm_admiss (φ₂ :: rest) ψ x hu
          (fun hm ↦ hx' (hsub hm)) (fun ξ hξ ↦ hfree ξ (List.mem_cons_of_mem φ₁ hξ)) ⟨_, d⟩)
        hp')
      hp

public section

/-- **Extended Barcan Rule (`EBR`, `body-proof-prop2.tex:365-408`)**: for every `C : Set FrameCond`
and `mode : DpMode`, if `boxedChain xs ψ` is provable at `w` and `x ∉ φ.freeVars` for every
`φ ∈ xs`, then `boxedChain xs (∀ x ψ)` is provable at `w`. -/
theorem theoremEBR [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} (w : Name)
    (xs : List (Formula Var Con Rel 0)) (ψ : Formula Var Con Rel 0) (x : Var)
    (hfree : ∀ φ ∈ xs, x ∉ φ.freeVars)
    (hp : Provable C mode (.node w [] [boxedChain xs ψ] [])) :
    Provable C mode (.node w [] [boxedChain xs (ψ.abs0 x).all] []) := by
  let base : NestedSequent Name Var Con Rel := .node w [] [] []
  have hadd : ∀ χ : Formula Var Con Rel 0, base.addForm w χ = .node w [] [χ] [] := fun χ ↦ by
    simp [base, NestedSequent.addForm_def]
  rw [← hadd] at hp ⊢
  exact boxedChain_addForm_admiss xs ψ x (by simp [base]) (by simp [base]) hfree hp

end

end ExtendedBarcanRule

end Papers.arxiv_2604_18403
