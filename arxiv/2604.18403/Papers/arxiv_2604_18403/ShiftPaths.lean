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

public import Papers.arxiv_2604_18403.ShiftComm

/-!
# Path Lifting and Repaired `dp` Side-Condition Lifting for `shiftChild`

Propagation-path and repaired domain-propagation lifting across `shiftChild`
(`arXiv:2604.18403v1`, Section 4).

## Main declarations

- `Papers.arxiv_2604_18403.NestedSequent.propPathLang_shiftChild`,
  `propPathLang_kleeneFwd_shiftChild`, `propPathLang_kleeneBwd_shiftChild`: path-language lifting
  through `shiftChild` assuming a conclusion propagation path `w ~>^{L_{S(G)}(fwd)} v`.
- `Papers.arxiv_2604_18403.dpSideCond_shiftChild`: repaired `dp` side-condition lifting through
  `shiftChild`.

## Source correspondence

- `body-proof-prop2.tex:299-357` (`lem:shift-admiss`): repaired path lifting for `shift`.

## Formalization Notes

- Erratum 3a (`body-proof-prop2.tex:303-357`): path lifting through `shiftChild` takes the
  reachability condition `w ~>^{L_{S(G)}(fwd)} v` in the **conclusion** `G.shiftChild w u₁ v`
  rather than the premise `G`, avoiding the unsound use of removed edge `(w, u₁)`.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section ShiftPathLifting

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem derives_bind_of_forall₂ {S : SetRel.PathGrammar} :
    ∀ {β : SetRel.PathWord} {ws : List SetRel.PathWord},
      List.Forall₂ (fun q p ↦ S.Derives [q] p) β ws → S.Derives β ws.flatten
  | [], [], .nil => Relation.ReflTransGen.refl
  | _ :: _, _ :: _, .cons hqp hrest =>
    SetRel.PathGrammar.Derives.append hqp (derives_bind_of_forall₂ hrest)

private theorem lift_word_shiftChild [DecidableEq Name] {C : Set FrameCond} {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvG : v ∈ G.names) (hvH : v ∉ H.names)
    (hshift : (G.shiftChild w u₁ v).PropPathLang w
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v) :
    ∀ {s : SetRel.PathWord} {a b : Name}, G.PropPath a s b →
      ∃ ws : List SetRel.PathWord,
        List.Forall₂ (fun q p ↦ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).Derives [q] p) s ws ∧
        (G.shiftChild w u₁ v).PropPath
          (if a = u₁ then v else a) ws.flatten (if b = u₁ then v else b) := by
  have hw_ne_u₁ : w ≠ u₁ := by
    have hwn_w := NestedSequent.wellNamed_of_findNode? hwn hfind
    rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hwn_w
    exact fun heq ↦ hwn_w.1 (List.mem_flatMap.mpr ⟨H, hH, heq ▸ hHu ▸ H.name_mem_names⟩)
  have hbwd : (G.shiftChild w u₁ v).PropPathLang v
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.bwd]) w :=
    (lem_reversing_paths (gpcSet C) (G.shiftChild w u₁ v) .fwd w v).mp hshift
  rw [NestedSequent.propPathLang_def] at hshift hbwd
  obtain ⟨rw_f, hrw_f_lang, hrw_f_path⟩ := hshift
  obtain ⟨rw_b, hrw_b_lang, hrw_b_path⟩ := hbwd
  rw [SetRel.PathGrammar.mem_lang_iff] at hrw_f_lang hrw_b_lang
  let f : Name → Name := fun z ↦ if z = u₁ then v else z
  have hfw : f w = w := by simp [f, hw_ne_u₁]
  have hfu : f u₁ = v := by simp [f]
  intro s
  induction s with
  | nil =>
    intro a b hp
    rw [NestedSequent.propPath_nil_iff] at hp
    rcases hp with ⟨haG, rfl⟩
    refine ⟨[], .nil, ?_⟩
    rw [List.flatten_nil, NestedSequent.propPath_nil_iff]
    exact ⟨NestedSequent.mem_names_shiftChild_map hwn hfind hH hHu hvG hvH haG, rfl⟩
  | cons q rest ih =>
    intro a b hp
    rw [show q :: rest = [q] ++ rest from rfl, NestedSequent.propPath_append_iff] at hp
    obtain ⟨mid, hqm, hrest⟩ := hp
    obtain ⟨ws_r, hfor_r, hpath_r⟩ := ih hrest
    have hq_lift : ∃ p, (SetRel.PathGrammar.ofGpcSet (gpcSet C)).Derives [q] p ∧
        (G.shiftChild w u₁ v).PropPath (f a) p (f mid) := by
      rw [NestedSequent.propPath_singleton_iff] at hqm
      cases q
      · rw [SetRel.letterRel_fwd] at hqm
        by_cases heq : (a, mid) = (w, u₁)
        · obtain ⟨haw, hmidu₁⟩ := Prod.mk.inj heq
          rw [haw, hmidu₁, hfw, hfu]
          exact ⟨rw_f, hrw_f_lang, hrw_f_path⟩
        · refine ⟨[.fwd], Relation.ReflTransGen.refl, ?_⟩
          rw [NestedSequent.propPath_singleton_iff, SetRel.letterRel_fwd]
          exact NestedSequent.mem_edges_shiftChild_of_ne hwn hfind hH hHu hvG hvH hqm heq
      · rw [SetRel.letterRel_bwd, SetRel.mem_inv] at hqm
        by_cases heq : (mid, a) = (w, u₁)
        · obtain ⟨hmidw, hau₁⟩ := Prod.mk.inj heq
          rw [hmidw, hau₁, hfu, hfw]
          exact ⟨rw_b, hrw_b_lang, hrw_b_path⟩
        · refine ⟨[.bwd], Relation.ReflTransGen.refl, ?_⟩
          rw [NestedSequent.propPath_singleton_iff, SetRel.letterRel_bwd, SetRel.mem_inv]
          exact NestedSequent.mem_edges_shiftChild_of_ne hwn hfind hH hHu hvG hvH hqm heq
    obtain ⟨p, hp_der, hp_path⟩ := hq_lift
    refine ⟨p :: ws_r, .cons hp_der hfor_r, ?_⟩
    rw [List.flatten_cons, NestedSequent.propPath_append_iff]
    exact ⟨f mid, hp_path, hpath_r⟩

public section

/-- Language propagation paths in `L_{S(G)}(q)` lift through `shiftChild w u₁ v` whenever the
conclusion `G.shiftChild w u₁ v` satisfies `w ~>^{L_{S(G)}(fwd)} v` (Erratum 3a repair). -/
theorem NestedSequent.propPathLang_shiftChild [DecidableEq Name] {C : Set FrameCond}
    {w u₁ v : Name} {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvG : v ∈ G.names) (hvH : v ∉ H.names)
    (hshift : (G.shiftChild w u₁ v).PropPathLang w
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v)
    {q : SetRel.PathLetter} {a b : Name}
    (hp : G.PropPathLang a ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [q]) b) :
    (G.shiftChild w u₁ v).PropPathLang (if a = u₁ then v else a)
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [q]) (if b = u₁ then v else b) := by
  rw [propPathLang_def] at hp ⊢
  obtain ⟨s, hs, hps⟩ := hp
  rw [SetRel.PathGrammar.mem_lang_iff] at hs
  obtain ⟨ws, hfor, hpath⟩ := lift_word_shiftChild hwn hfind hH hHu hvG hvH hshift hps
  refine ⟨ws.flatten, ?_, hpath⟩
  rw [SetRel.PathGrammar.mem_lang_iff]
  exact hs.trans (derives_bind_of_forall₂ hfor)

/-- Repaired `kleeneFwd` propagation paths lift through `shiftChild`. -/
theorem NestedSequent.propPathLang_kleeneFwd_shiftChild [DecidableEq Name] {C : Set FrameCond}
    {w u₁ v : Name} {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvG : v ∈ G.names) (hvH : v ∉ H.names)
    (hshift : (G.shiftChild w u₁ v).PropPathLang w
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v)
    {a b : Name} (hp : G.PropPathLang a (kleeneFwd C) b) :
    (G.shiftChild w u₁ v).PropPathLang (if a = u₁ then v else a) (kleeneFwd C)
      (if b = u₁ then v else b) := by
  rw [propPathLang_def] at hp ⊢
  obtain ⟨s, hs, hps⟩ := hp
  rw [mem_kleeneFwd_iff] at hs
  obtain ⟨ps, hps_mem, rfl⟩ := hs
  have aux : ∀ {qs : List SetRel.PathWord} {x y : Name},
      (∀ p ∈ qs, p ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) →
      G.PropPath x qs.flatten y →
      ∃ qs' : List SetRel.PathWord,
        (∀ p ∈ qs', p ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) ∧
        (G.shiftChild w u₁ v).PropPath (if x = u₁ then v else x) qs'.flatten
          (if y = u₁ then v else y) := by
    intro qs
    induction qs with
    | nil =>
      intro x y _ hpxy
      rw [List.flatten_nil, propPath_nil_iff] at hpxy
      rcases hpxy with ⟨hx, rfl⟩
      refine ⟨[], fun _ h ↦ by simp at h, ?_⟩
      rw [List.flatten_nil, propPath_nil_iff]
      exact ⟨mem_names_shiftChild_map hwn hfind hH hHu hvG hvH hx, rfl⟩
    | cons p rest ih =>
      intro x y hmem hpxy
      rw [List.flatten_cons, propPath_append_iff] at hpxy
      obtain ⟨mid, hpxm, hpmxy⟩ := hpxy
      have hp' := propPathLang_shiftChild hwn hfind hH hHu hvG hvH hshift
        (by rw [propPathLang_def]; exact ⟨p, hmem p List.mem_cons_self, hpxm⟩)
      rw [propPathLang_def] at hp'
      obtain ⟨p', hp'mem, hp'path⟩ := hp'
      obtain ⟨qs', hqs'mem, hqs'path⟩ := ih (fun q hq ↦ hmem q (List.mem_cons_of_mem p hq)) hpmxy
      refine ⟨p' :: qs', fun q hq ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hqr
        · exact hp'mem
        · exact hqs'mem q hqr
      · rw [List.flatten_cons, propPath_append_iff]
        exact ⟨if mid = u₁ then v else mid, hp'path, hqs'path⟩
  obtain ⟨qs', hqs'mem, hqs'path⟩ := aux hps_mem hps
  exact ⟨qs'.flatten, mem_kleeneFwd_iff.mpr ⟨qs', hqs'mem, rfl⟩, hqs'path⟩

/-- Repaired `kleeneBwd` propagation paths lift through `shiftChild`. -/
theorem NestedSequent.propPathLang_kleeneBwd_shiftChild [DecidableEq Name] {C : Set FrameCond}
    {w u₁ v : Name} {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvG : v ∈ G.names) (hvH : v ∉ H.names)
    (hshift : (G.shiftChild w u₁ v).PropPathLang w
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v)
    {a b : Name} (hp : G.PropPathLang a (kleeneBwd C) b) :
    (G.shiftChild w u₁ v).PropPathLang (if a = u₁ then v else a) (kleeneBwd C)
      (if b = u₁ then v else b) := by
  rw [propPathLang_def] at hp ⊢
  obtain ⟨s, hs, hps⟩ := hp
  rw [mem_kleeneBwd_iff] at hs
  obtain ⟨ps, hps_mem, rfl⟩ := hs
  have aux : ∀ {qs : List SetRel.PathWord} {x y : Name},
      (∀ p ∈ qs, p ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.bwd]) →
      G.PropPath x qs.flatten y →
      ∃ qs' : List SetRel.PathWord,
        (∀ p ∈ qs', p ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.bwd]) ∧
        (G.shiftChild w u₁ v).PropPath (if x = u₁ then v else x) qs'.flatten
          (if y = u₁ then v else y) := by
    intro qs
    induction qs with
    | nil =>
      intro x y _ hpxy
      rw [List.flatten_nil, propPath_nil_iff] at hpxy
      rcases hpxy with ⟨hx, rfl⟩
      refine ⟨[], fun _ h ↦ by simp at h, ?_⟩
      rw [List.flatten_nil, propPath_nil_iff]
      exact ⟨mem_names_shiftChild_map hwn hfind hH hHu hvG hvH hx, rfl⟩
    | cons p rest ih =>
      intro x y hmem hpxy
      rw [List.flatten_cons, propPath_append_iff] at hpxy
      obtain ⟨mid, hpxm, hpmxy⟩ := hpxy
      have hp' := propPathLang_shiftChild hwn hfind hH hHu hvG hvH hshift
        (by rw [propPathLang_def]; exact ⟨p, hmem p List.mem_cons_self, hpxm⟩)
      rw [propPathLang_def] at hp'
      obtain ⟨p', hp'mem, hp'path⟩ := hp'
      obtain ⟨qs', hqs'mem, hqs'path⟩ := ih (fun q hq ↦ hmem q (List.mem_cons_of_mem p hq)) hpmxy
      refine ⟨p' :: qs', fun q hq ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hqr
        · exact hp'mem
        · exact hqs'mem q hqr
      · rw [List.flatten_cons, propPath_append_iff]
        exact ⟨if mid = u₁ then v else mid, hp'path, hqs'path⟩
  obtain ⟨qs', hqs'mem, hqs'path⟩ := aux hps_mem hps
  exact ⟨qs'.flatten, mem_kleeneBwd_iff.mpr ⟨qs', hqs'mem, rfl⟩, hqs'path⟩

/-- Repaired `dpSideCond` lifts through `shiftChild w u₁ v` assuming the conclusion reachability
side condition `w ~>^{L_{S(G)}(fwd)} v` (avoiding Remark 2.1 in `lem:shift-admiss`). -/
theorem dpSideCond_shiftChild [DecidableEq Name] {C : Set FrameCond}
    {w u₁ v : Name} {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvG : v ∈ G.names) (hvH : v ∉ H.names)
    (hshift : (G.shiftChild w u₁ v).PropPathLang w
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v)
    {a b : Name} (h : dpSideCond C .repaired G a b) :
    dpSideCond C .repaired (G.shiftChild w u₁ v)
      (if a = u₁ then v else a) (if b = u₁ then v else b) := by
  rw [dpSideCond_def] at h ⊢
  rcases h with ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩
  · refine Or.inl ⟨hid, hdd, ?_⟩
    rw [NestedSequent.propPathLang_def] at hp ⊢
    obtain ⟨s, _, hps⟩ := hp
    rw [NestedSequent.propPath_def] at hps
    obtain ⟨s', hs'⟩ := (G.shiftChild w u₁ v).exists_propPath_of_mem_names
      (NestedSequent.mem_names_shiftChild_map hwn hfind hH hHu hvG hvH hps.1)
      (NestedSequent.mem_names_shiftChild_map hwn hfind hH hHu hvG hvH hps.2.1)
    exact ⟨s', by rw [s5_union_ofGpcSet_lang_eq_univ]; trivial, hs'⟩
  · exact Or.inr (Or.inl ⟨hid, hdd,
      NestedSequent.propPathLang_kleeneFwd_shiftChild hwn hfind hH hHu hvG hvH hshift hp⟩)
  · exact Or.inr (Or.inr ⟨hid, hdd,
      NestedSequent.propPathLang_kleeneBwd_shiftChild hwn hfind hH hHu hvG hvH hshift hp⟩)

end

end ShiftPathLifting

end Papers.arxiv_2604_18403
