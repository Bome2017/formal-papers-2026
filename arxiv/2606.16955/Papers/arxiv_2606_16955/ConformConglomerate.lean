module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.CleanPartite

import Papers.arxiv_2606_16955.SubgraphHelpers

/-!
# Conform Ramsey Conglomerates

Formalization of Section 6 (and the main conglomerate proposition of Section 2) of
Azócar Carvajal–Basu–Reiher–Rödl–Santos–Schacht, *Canonical Ramsey theorem for graphs with clean
intersections* (`arXiv:2606.16955`), verified under standard Lean axioms.

## Main declarations

* `amalg_nInduced_of_amalg`: preservation of `n`-inducedness of `F`-copies across picture
  amalgamation when `n ≥ 2` and the base conglomerate has `(n - 1)`-induced copies with clean
  intersections.
* `amalg_eoddGirth_ge`: preservation of extended odd girth bounds `2n + 1` across picture
  amalgamation when `og(G) ≥ 2n - 1` and `G` has `(n - 1)`-induced `F`-copies.
* `exists_clean_partite_conglomerate_nInduced`: strengthening of the Clean Partite Lemma
  preserving `n`-inducedness of `F`-copies.
* `exists_ups_conglomerate`: inductive partite construction producing a clean ordered
  conglomerate with `n`-induced copies, preserved clique number, and extended odd girth at least
  `min(2n + 1, og(B))`.
* `exists_conform_ordered_conglomerate`: main conform ordered Ramsey conglomerate existence
  proposition.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

private theorem weakConglomerate_ext {W V₁ V₂ : Type*} {F : SimpleGraph W}
    {B : SimpleGraph V₁} {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)}
    {c₁ c₂ : WeakConglomerate F B G ℬ_F}
    (hF : c₁.copiesF = c₂.copiesF) (hB : c₁.copiesB = c₂.copiesB) : c₁ = c₂ := by
  rcases c₁ with ⟨f₁, b₁, _⟩
  rcases c₂ with ⟨f₂, b₂, _⟩
  dsimp at hF hB
  subst hF
  subst hB
  rfl

/-! ### 1. Walk Pullbacks and Amalgamation Walk Helpers -/

section AmalgWalkHelpers

/-- Decompose a walk of length at least `1` by peeling off its final step. -/
private theorem walk_eq_concat_of_pos {α : Type*} {G : SimpleGraph α} :
    ∀ {a v : α} (p : G.Walk a v), 1 ≤ p.length →
      ∃ (b : α) (q : G.Walk a b) (h : G.Adj b v), p = q.concat h
  | _, _, .nil, hlen => by simp at hlen
  | a, _, @Walk.cons _ _ _ _ _ hadj .nil, _ => ⟨a, .nil, hadj, rfl⟩
  | a, _, @Walk.cons _ _ _ _ _ hadj (@Walk.cons _ _ _ _ _ hadj' p'), _ => by
    obtain ⟨b, q, h, hq⟩ := walk_eq_concat_of_pos (Walk.cons hadj' p') (by simp)
    exact ⟨b, Walk.cons hadj q, h, by simp [hq]⟩

/-- Decompose a walk of length at least `2` into its first step, inner walk, and final step. -/
private theorem walk_decomp_inner {α : Type*} {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (hlen : 2 ≤ p.length) :
    ∃ (a b : α) (h₁ : G.Adj u a) (q : G.Walk a b) (h₂ : G.Adj b v),
      p = Walk.cons h₁ (q.concat h₂) := by
  cases p with
  | nil => simp at hlen
  | @cons _ a _ h₁ p₁ =>
    obtain ⟨b, q, h₂, rfl⟩ := walk_eq_concat_of_pos p₁ (by simp at hlen; omega)
    exact ⟨a, b, h₁, q, h₂, rfl⟩

private theorem support_eq_singleton_of_length_eq_zero {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} {p : G.Walk u v}, p.length = 0 → u = v ∧ p.support = [u]
  | _, _, .nil, _ => ⟨rfl, rfl⟩
  | _, _, .cons _ _, h => by simp at h

private theorem ne_of_isPath_of_length_ne_zero {α : Type*} {G : SimpleGraph α} {u v : α}
    {p : G.Walk u v} (hp : p.IsPath) (hlen : p.length ≠ 0) : u ≠ v := by
  intro huv
  subst huv
  cases p with
  | nil => exact hlen rfl
  | @cons _ _ _ _ q => exact (List.nodup_cons.mp hp.support_nodup).1 (Walk.end_mem_support q)

private theorem two_le_length_of_mem_support_ne {α : Type*} {G : SimpleGraph α} :
    ∀ {u v w : α} (p : G.Walk u v), w ∈ p.support → w ≠ u → w ≠ v → 2 ≤ p.length
  | _, _, _, .nil, hw, hwu, _ => by
    rw [Walk.support_nil, List.mem_singleton] at hw; exact (hwu hw).elim
  | _, _, _, .cons _ .nil, hw, hwu, hwv => by
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (hwu rfl).elim
    · exact (hwv rfl).elim
  | _, _, _, .cons _ (.cons _ _), _, _, _ => by simp

private theorem two_le_length_of_out {W α : Type*} {F : SimpleGraph W} {G : SimpleGraph α}
    (f : F ↪g G) {x y : W} (hxy : x ≠ y) (p : G.Walk (f x) (f y))
    (hout : ∃ w ∈ p.support, w ∉ Set.range f) : 2 ≤ p.length := by
  obtain ⟨w, hw, hwnot⟩ := hout
  generalize hu : f x = u, hv : f y = v at p
  cases p with
  | nil => exact (hxy (f.injective (hu.trans hv.symm))).elim
  | @cons _ _ _ _ p₁ =>
    cases p₁ with
    | nil =>
      rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (hwnot ⟨x, hu⟩).elim
      · exact (hwnot ⟨y, hv⟩).elim
    | cons _ _ => simp

/-- Pull back a walk along an induced graph embedding `e : G₁ ↪g G₂` whenever its support lies
in `Set.range e`. -/
private theorem exists_walk_of_support_subset_range {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ↪g G₂) :
    ∀ {u v : V₂} (p : G₂.Walk u v) {x y : V₁}, e x = u → e y = v →
      (∀ w ∈ p.support, w ∈ Set.range e) →
      ∃ q : G₁.Walk x y, q.length = p.length ∧ q.support.map e = p.support
  | _, _, .nil, x, y, hx, hy, _ => by
    have hxy : x = y := e.injective (hx.trans hy.symm)
    subst hxy
    exact ⟨.nil, rfl, by simp [hx]⟩
  | _, _, @Walk.cons _ _ _ w₁ _ hadj p', x, y, hx, hy, hsupp => by
    obtain ⟨z, hz⟩ : w₁ ∈ Set.range e := hsupp w₁ (by simp)
    have hadj' : G₁.Adj x z := e.map_adj_iff.mp (hx.symm ▸ hz.symm ▸ hadj)
    have hsupp' : ∀ w ∈ p'.support, w ∈ Set.range e := fun w hw =>
      hsupp w (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hw)
    obtain ⟨q', hqlen, hqsupp⟩ := exists_walk_of_support_subset_range e p' hz hy hsupp'
    exact ⟨Walk.cons hadj' q', by simp [hqlen], by simp [hx, hqsupp]⟩

variable {W V₁ V₂ VP VH : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁}
  {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)} {cg : WeakConglomerate F B G ℬ_F}
  {P : Picture cg VP} {g : F ↪g G} {H : PartiteGraph F VH}
  {cong : PartiteConglomerate (P.constituentSys g) H}

private theorem inlCopyF_compFCopy_eq (ι : cong.copiesL)
    (c : PartiteFCopy F (P.constituentGraph g)) :
    inlCopyF P g H cong (ι.1.compFCopy c) =
      (stdEmb P g H cong ι).comp (P.fromConstituentFCopy g c) :=
  DFunLike.ext _ _ fun x => (stdEmbed_of_mem ι (c x).2).symm

/-- A vertex of `amalgGraph P g H cong` lies in `Set.range Sum.inl` iff its projection in `G`
lies in `Set.range g`. -/
private theorem amalgGraph_mem_range_inl_iff (w : AmalgVert P g H cong) :
    w ∈ Set.range (Sum.inl : VH → AmalgVert P g H cong) ↔
      (amalgGraph P g H cong).part w ∈ Set.range g := by
  cases w with
  | inl h =>
    simp only [Set.mem_range, Sum.inl.injEq, exists_eq, true_iff, amalgGraph_part_inl]
    exact Set.mem_range_self (H.part h)
  | inr s =>
    simp only [Set.mem_range, reduceCtorEq, exists_false, false_iff, amalgGraph_part_inr]
    exact s.2.2

/-- Any vertex outside `Set.range Sum.inl` in `Set.range (stdEmb P g H cong ι)` has the form
`Sum.inr ⟨ι, _⟩`. -/
private theorem eq_inr_of_mem_range_stdEmb_of_notMem_inl {ι : cong.copiesL}
    {u : AmalgVert P g H cong} (hu : u ∈ Set.range (stdEmb P g H cong ι))
    (hnot : u ∉ Set.range (Sum.inl : VH → AmalgVert P g H cong)) :
    ∃ w : { v : VP // P.graph.part v ∉ Set.range g }, u = Sum.inr ⟨ι, w⟩ := by
  obtain ⟨v, rfl⟩ := hu
  by_cases hv : P.graph.part v ∈ Set.range g
  · exfalso
    apply hnot
    rw [stdEmb_apply, stdEmbed_of_mem ι hv]
    exact ⟨_, rfl⟩
  · exact ⟨⟨v, hv⟩, stdEmbed_of_notMem ι hv⟩

/-- Any neighbor of `Sum.inr ⟨ι, w⟩` in `amalgGraph P g H cong` belongs to the `ι`-th standard
copy. -/
private theorem mem_range_stdEmb_of_adj_inr {ι : cong.copiesL}
    {w : { v : VP // P.graph.part v ∉ Set.range g }} {u : AmalgVert P g H cong}
    (hadj : (amalgGraph P g H cong).graph.Adj (Sum.inr ⟨ι, w⟩) u) :
    u ∈ Set.range (stdEmb P g H cong ι) := by
  rcases (amalgGraph_adj P g H cong _ _).mp hadj with
    ⟨_, _, hcontra, _, _⟩ | ⟨ι', a, b, ha, hb, _⟩
  · cases hcontra
  · by_cases hpa : P.graph.part a ∈ Set.range g
    · rw [stdEmbed_of_mem ι' hpa] at ha
      cases ha
    · rw [stdEmbed_of_notMem ι' hpa] at ha
      cases Sum.inr.inj ha
      exact ⟨b, hb.symm⟩

/-- A walk starting at `Sum.inr ⟨ι, w⟩` that never visits `Set.range Sum.inl` stays inside
`Set.range (stdEmb P g H cong ι)`. -/
private theorem walk_subset_stdEmb_of_notMem_inl {ι : cong.copiesL} :
    ∀ {a b : AmalgVert P g H cong} (q : (amalgGraph P g H cong).graph.Walk a b)
      (w : { v : VP // P.graph.part v ∉ Set.range g }),
      a = Sum.inr ⟨ι, w⟩ →
      (∀ z ∈ q.support, z ∉ Set.range (Sum.inl : VH → AmalgVert P g H cong)) →
      ∀ z ∈ q.support, z ∈ Set.range (stdEmb P g H cong ι)
  | _, _, .nil, w, ha, _, z, hz => by
    rw [Walk.support_nil, List.mem_singleton] at hz
    rw [hz, ha]
    exact ⟨w.1, stdEmbed_of_notMem ι w.2⟩
  | _, _, @Walk.cons _ _ _ c _ hadj q', w, ha, hnot, z, hz => by
    have hc_mem : c ∈ Set.range (stdEmb P g H cong ι) := mem_range_stdEmb_of_adj_inr (ha ▸ hadj)
    have hc_not : c ∉ Set.range (Sum.inl : VH → AmalgVert P g H cong) :=
      hnot c (by simp)
    obtain ⟨wc, hwc⟩ := eq_inr_of_mem_range_stdEmb_of_notMem_inl hc_mem hc_not
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · rw [ha]
      exact ⟨w.1, stdEmbed_of_notMem ι w.2⟩
    · exact walk_subset_stdEmb_of_notMem_inl q' wc hwc
        (fun t ht => hnot t (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ ht)) z hz'

/-- A `q.concat h` walk starting at `Sum.inr ⟨ι, w⟩` with `q` outside `Set.range Sum.inl` stays
inside `Set.range (stdEmb P g H cong ι)`. -/
private theorem concat_subset_stdEmb_of_notMem_inl {ι : cong.copiesL}
    {a b' c : AmalgVert P g H cong} (q : (amalgGraph P g H cong).graph.Walk a b')
    (h : (amalgGraph P g H cong).graph.Adj b' c)
    (w : { v : VP // P.graph.part v ∉ Set.range g }) (ha : a = Sum.inr ⟨ι, w⟩)
    (hnot : ∀ z ∈ q.support, z ∉ Set.range (Sum.inl : VH → AmalgVert P g H cong)) :
    ∀ z ∈ (q.concat h).support, z ∈ Set.range (stdEmb P g H cong ι) := by
  have hq := walk_subset_stdEmb_of_notMem_inl q w ha hnot
  have hb'_mem : b' ∈ Set.range (stdEmb P g H cong ι) := hq b' (Walk.end_mem_support q)
  obtain ⟨wb', hwb'⟩ :=
    eq_inr_of_mem_range_stdEmb_of_notMem_inl hb'_mem (hnot b' (Walk.end_mem_support q))
  have hc_mem : c ∈ Set.range (stdEmb P g H cong ι) :=
    mem_range_stdEmb_of_adj_inr (hwb' ▸ h)
  intro z hz
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | rfl
  · exact hq z hz
  · exact hc_mem

/-- Pull back a walk supported in `Set.range (stdEmb P g H cong ι)` to use `n`-inducedness in `P`.
-/
private theorem edist_lt_of_subset_stdEmb {ι : cong.copiesL} {f₀ : F ↪g P.graph.graph} {n : ℕ}
    (hf₀ : IsNInduced f₀ n) {x y : W}
    (p : (amalgGraph P g H cong).graph.Walk
      ((stdEmb P g H cong ι).comp f₀ x) ((stdEmb P g H cong ι).comp f₀ y))
    (hsupp : ∀ z ∈ p.support, z ∈ Set.range (stdEmb P g H cong ι))
    (hout : ∃ w ∈ p.support, w ∉ Set.range ((stdEmb P g H cong ι).comp f₀))
    (hlen : p.length ≤ n) :
    F.edist x y < p.length := by
  obtain ⟨q, hqlen, hqsupp⟩ :=
    exists_walk_of_support_subset_range (stdEmb P g H cong ι) p rfl rfl hsupp
  obtain ⟨w, hw, hwnot⟩ := hout
  rw [← hqsupp, List.mem_map] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  have hznot : z ∉ Set.range f₀ := fun ⟨a, ha⟩ => hwnot ⟨a, congrArg (stdEmb P g H cong ι) ha⟩
  exact hqlen ▸ (isNInduced_iff_walk f₀ n).mp hf₀ q ⟨z, hz, hznot⟩ (hqlen.symm ▸ hlen)

end AmalgWalkHelpers

/-! ### 2. Amalgamation `n`-Inducedness and Odd-Girth Lemma -/

section Lemma61

variable {W V₁ V₂ VP VH : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁}
  {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)} {cg : WeakConglomerate F B G ℬ_F}

/-- Helper for projecting a walk of length `≤ n - 1` between vertices over `g` in `amalgGraph`. -/
private theorem edist_le_and_lt_of_proj_walk (P : Picture cg VP) (g : F ↪g G)
    (H : PartiteGraph F VH) (cong : PartiteConglomerate (P.constituentSys g) H) {n : ℕ}
    (hg_ind : IsNInduced g (n - 1)) {a b : AmalgVert P g H cong} {xa xb : W}
    (ha : (amalgGraph P g H cong).part a = g xa)
    (hb : (amalgGraph P g H cong).part b = g xb)
    (q : (amalgGraph P g H cong).graph.Walk a b) (hqlen : q.length ≤ n - 1) :
    F.edist xa xb ≤ q.length ∧
      ((∃ w ∈ q.support, w ∉ Set.range (Sum.inl : VH → AmalgVert P g H cong)) →
        F.edist xa xb < q.length) := by
  let π := (amalgGraph P g H cong).proj
  have ha' : π a = g xa := ha
  have hb' : π b = g xb := hb
  let qG : G.Walk (g xa) (g xb) := (q.map π).copy ha' hb'
  have hqG_len : qG.length = q.length := (Walk.length_copy _ _ _).trans (q.length_map π)
  have hlt_of_out :
      (∃ w ∈ q.support, w ∉ Set.range (Sum.inl : VH → AmalgVert P g H cong)) →
      F.edist xa xb < q.length := by
    rintro ⟨w, hw, hwnot⟩
    have hwG : π w ∈ qG.support := by
      dsimp only [qG]
      rw [Walk.support_copy, Walk.support_map]
      exact List.mem_map_of_mem hw
    have hwnotG : π w ∉ Set.range g :=
      fun hmem => hwnot ((amalgGraph_mem_range_inl_iff w).mpr hmem)
    exact hqG_len ▸ (isNInduced_iff_walk g (n - 1)).mp hg_ind qG ⟨π w, hwG, hwnotG⟩
      (hqG_len.symm ▸ hqlen)
  refine ⟨?_, hlt_of_out⟩
  by_cases hout : ∃ w ∈ q.support, w ∉ Set.range (Sum.inl : VH → AmalgVert P g H cong)
  · exact (hlt_of_out hout).le
  · push Not at hout
    have hsuppG : ∀ t ∈ qG.support, t ∈ Set.range g := by
      intro t ht
      dsimp only [qG] at ht
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at ht
      obtain ⟨w, hw, rfl⟩ := ht
      exact (amalgGraph_mem_range_inl_iff w).mp (hout w hw)
    exact hqG_len ▸ edist_le_length_of_support_subset_range g hsuppG

/-- Picture amalgamation preserves `n`-inducedness of `F`-copies for `n ≥ 2`. -/
theorem amalg_nInduced_of_amalg (P : Picture cg VP) (g : F ↪g G) (hg : g ∈ cg.copiesF)
    [Finite W] (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF)
    (H : PartiteGraph F VH) (cong : PartiteConglomerate (P.constituentSys g) H)
    (n : ℕ) (hn : 2 ≤ n)
    (hHdip : ∀ ι ∈ cong.copiesL, IsDistancePreserving ι.toEmbedding)
    (hGn1 : ∀ f ∈ cg.copiesF, IsNInduced f (n - 1))
    (hPn : ∀ f ∈ P.copiesF, IsNInduced f n)
    (hHn : ∀ k ∈ cong.copiesF, IsNInduced k.toEmbedding n)
    (hGclean : cg.copiesF.Pairwise fun f₁ f₂ =>
      HasCleanIntersection G (Set.range f₁) (Set.range f₂))
    (hHBF : ∀ ι ∈ cong.copiesL, ∀ k ∈ cong.copiesF,
      (¬ ∃ c ∈ (P.constituentSys g).copies, ι.compFCopy c = k) →
      HasCleanIntersection H.graph (Set.range ι) (Set.range k)) :
    ∀ f ∈ (P.amalg g hg hru H cong).copiesF, IsNInduced f n := by
  classical
  let Pamalg := P.amalg g hg hru H cong
  let S_H : Set (AmalgVert P g H cong) := Set.range Sum.inl
  intro fs hfs x y hxy p hp hout hplen
  change F ↪g (amalgGraph P g H cong).graph at fs
  change (amalgGraph P g H cong).graph.Walk (fs x) (fs y) at p
  change p.length ≤ n at hplen
  change F.edist x y < ↑p.length
  have hp' : p.IsPath := hp
  have hout' : ∃ w ∈ p.support, w ∉ Set.range fs := hout
  have hp2 : 2 ≤ p.length := two_le_length_of_out fs hxy p hout'
  by_cases hproj_g : Pamalg.projF fs hfs = g
  · -- First case: `F' = g` (`fs = inlCopyF k₀`).
    obtain ⟨k₀, hk₀, hfs_eq⟩ := (amalg_projF_eq_iff P g hg hru H cong fs hfs).mp hproj_g
    obtain ⟨a, b, h₁, qin, h₂, hp_eq⟩ := walk_decomp_inner p hp2
    by_cases hinner : ∃ z ∈ qin.support, z ∈ S_H
    · -- An inner vertex `z` of `p` belongs to `H`.
      obtain ⟨z, hz_qin, hz, rfl⟩ := hinner
      have hnodup : (fs x :: (qin.support ++ [fs y])).Nodup := by
        have h := hp'.support_nodup
        rw [hp_eq, Walk.support_cons, Walk.support_concat] at h
        exact h
      have hz_mem_p : (Sum.inl hz : AmalgVert P g H cong) ∈ p.support := by
        rw [hp_eq, Walk.support_cons, Walk.support_concat]
        simp [hz_qin]
      have hz_ne_x : (Sum.inl hz : AmalgVert P g H cong) ≠ fs x := by
        intro heq
        exact (List.nodup_cons.mp hnodup).1 (heq ▸ List.mem_append_left _ hz_qin)
      have hz_ne_y : (Sum.inl hz : AmalgVert P g H cong) ≠ fs y := by
        intro heq
        have hnd2 := (List.nodup_cons.mp hnodup).2
        rw [List.nodup_append] at hnd2
        exact hnd2.2.2 _ hz_qin _ (List.mem_singleton.mpr rfl) heq
      let p₁ := p.takeUntil (Sum.inl hz) hz_mem_p
      let p₂ := p.dropUntil (Sum.inl hz) hz_mem_p
      have hp_split : p₁.append p₂ = p := p.take_spec hz_mem_p
      have hp_len_eq : p₁.length + p₂.length = p.length := by
        rw [← Walk.length_append, hp_split]
      have hp₁_pos : 1 ≤ p₁.length := Nat.pos_of_ne_zero fun h0 =>
        hz_ne_x (support_eq_singleton_of_length_eq_zero h0).1.symm
      have hp₂_pos : 1 ≤ p₂.length := Nat.pos_of_ne_zero fun h0 =>
        hz_ne_y (support_eq_singleton_of_length_eq_zero h0).1
      let z₀ : W := H.part hz
      have hpart_x : (amalgGraph P g H cong).part (fs x) = g x := by rw [← hfs_eq]; simp
      have hpart_z : (amalgGraph P g H cong).part (Sum.inl hz) = g z₀ := rfl
      have hpart_y : (amalgGraph P g H cong).part (fs y) = g y := by rw [← hfs_eq]; simp
      have hsum_le : p₁.length + p₂.length ≤ n := hp_len_eq.trans_le hplen
      obtain ⟨hle₁, hlt₁⟩ := edist_le_and_lt_of_proj_walk P g H cong (hGn1 g hg)
        hpart_x hpart_z p₁ (by omega)
      obtain ⟨hle₂, hlt₂⟩ := edist_le_and_lt_of_proj_walk P g H cong (hGn1 g hg)
        hpart_z hpart_y p₂ (by omega)
      by_cases hout₁ : ∃ w ∈ p₁.support, w ∉ S_H
      · have hlt := hlt₁ hout₁
        have hne1 : F.edist x z₀ ≠ ⊤ := ne_top_of_lt hlt
        have hne2 : F.edist z₀ y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle₂
        lift F.edist x z₀ to ℕ using hne1 with d₁ hd₁
        lift F.edist z₀ y to ℕ using hne2 with d₂ hd₂
        have hd₁_lt : d₁ < p₁.length := ENat.natCast_lt_natCast.mp (hd₁ ▸ hlt)
        have hd₂_le : d₂ ≤ p₂.length := ENat.natCast_le_natCast.mp (hd₂ ▸ hle₂)
        refine (F.edist_triangle (u := x) (v := z₀) (w := y)).trans_lt ?_
        rw [← hd₁, ← hd₂, ← Nat.cast_add, ENat.natCast_lt_natCast, ← hp_len_eq]
        omega
      · by_cases hout₂ : ∃ w ∈ p₂.support, w ∉ S_H
        · have hlt := hlt₂ hout₂
          have hne1 : F.edist x z₀ ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle₁
          have hne2 : F.edist z₀ y ≠ ⊤ := ne_top_of_lt hlt
          lift F.edist x z₀ to ℕ using hne1 with d₁ hd₁
          lift F.edist z₀ y to ℕ using hne2 with d₂ hd₂
          have hd₁_le : d₁ ≤ p₁.length := ENat.natCast_le_natCast.mp (hd₁ ▸ hle₁)
          have hd₂_lt : d₂ < p₂.length := ENat.natCast_lt_natCast.mp (hd₂ ▸ hlt)
          refine (F.edist_triangle (u := x) (v := z₀) (w := y)).trans_lt ?_
          rw [← hd₁, ← hd₂, ← Nat.cast_add, ENat.natCast_lt_natCast, ← hp_len_eq]
          omega
        · -- Both `p₁` and `p₂` lie inside `H`.
          push Not at hout₁ hout₂
          have hsuppH : ∀ w ∈ p.support, w ∈ Set.range (inlEmb P g H cong) := by
            intro w hw
            rw [← hp_split] at hw
            rcases (Walk.mem_support_append_iff _ _).mp hw with hw₁ | hw₂
            · exact hout₁ w hw₁
            · exact hout₂ w hw₂
          have hx_inl : inlEmb P g H cong (k₀ x) = fs x := by rw [← hfs_eq]; rfl
          have hy_inl : inlEmb P g H cong (k₀ y) = fs y := by rw [← hfs_eq]; rfl
          obtain ⟨qH, hqH_len, hqH_supp⟩ :=
            exists_walk_of_support_subset_range (inlEmb P g H cong) p hx_inl hy_inl hsuppH
          obtain ⟨w, hw, hwnot⟩ := hout'
          rw [← hqH_supp, List.mem_map] at hw
          obtain ⟨wH, hwH, rfl⟩ := hw
          have hwH_not : wH ∉ Set.range k₀ := fun ⟨t, ht⟩ =>
            hwnot ⟨t, by rw [← hfs_eq]; exact congrArg (inlEmb P g H cong) ht⟩
          exact hqH_len ▸ (isNInduced_iff_walk k₀.toEmbedding n).mp (hHn k₀ hk₀) qH
            ⟨wH, hwH, hwH_not⟩ (hqH_len.symm ▸ hplen)
    · -- No inner vertex of `p` belongs to `H`: `p` lies in a single standard copy `ι`.
      push Not at hinner
      have ha_not : a ∉ S_H := hinner a (Walk.start_mem_support qin)
      rcases ha_eq : a with ha_inl | ⟨ι, wa⟩
      · exact (ha_not ⟨ha_inl, ha_eq.symm⟩).elim
      · have htail_sub : ∀ z ∈ (qin.concat h₂).support, z ∈ Set.range (stdEmb P g H cong ι) :=
          concat_subset_stdEmb_of_notMem_inl qin h₂ wa ha_eq hinner
        have hx_sub : fs x ∈ Set.range (stdEmb P g H cong ι) :=
          mem_range_stdEmb_of_adj_inr ((ha_eq ▸ h₁).symm)
        have hp_sub : ∀ z ∈ p.support, z ∈ Set.range (stdEmb P g H cong ι) := by
          intro z hz
          rw [hp_eq, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hx_sub
          · exact htail_sub z hz
        by_cases hex : ∃ c ∈ (P.constituentSys g).copies, ι.1.compFCopy c = k₀
        · obtain ⟨c, hc, rfl⟩ := hex
          have heq := inlCopyF_compFCopy_eq (P := P) (g := g) (H := H) (cong := cong) ι c
          have hfs_comp : fs = (stdEmb P g H cong ι).comp (P.fromConstituentFCopy g c) :=
            hfs_eq.symm.trans heq
          let f₀ := P.fromConstituentFCopy g c
          have hf₀ : f₀ ∈ P.copiesF := (P.fromConstituentFCopy_mem_iff g c).mpr hc
          let p' : (amalgGraph P g H cong).graph.Walk
              ((stdEmb P g H cong ι).comp f₀ x) ((stdEmb P g H cong ι).comp f₀ y) :=
            p.copy (DFunLike.congr_fun hfs_comp x) (DFunLike.congr_fun hfs_comp y)
          have hp'_sub : ∀ z ∈ p'.support, z ∈ Set.range (stdEmb P g H cong ι) := by
            intro z hz; rw [Walk.support_copy] at hz; exact hp_sub z hz
          obtain ⟨w, hw, hwnot⟩ := hout'
          have hw' : w ∈ p'.support := by rwa [Walk.support_copy]
          have hwnot' : w ∉ Set.range ((stdEmb P g H cong ι).comp f₀) := by
            rwa [← hfs_comp]
          have hp'_len : p'.length = p.length := Walk.length_copy _ _ _
          exact hp'_len ▸ edist_lt_of_subset_stdEmb (hPn f₀ hf₀) p' hp'_sub ⟨w, hw', hwnot'⟩
            (hp'_len.symm ▸ hplen)
        · have hclean := hHBF ι.1 ι.2 k₀ hk₀ hex
          have hx_inl : Sum.inl (k₀ x) = fs x := by rw [← hfs_eq]; rfl
          have hy_inl : Sum.inl (k₀ y) = fs y := by rw [← hfs_eq]; rfl
          have hkx_mem : k₀ x ∈ Set.range ι.1 ∩ Set.range k₀ := by
            have hin : Sum.inl (k₀ x) ∈ Set.range (stdEmbed P g H cong ι) ∩ Set.range Sum.inl :=
              ⟨hx_inl.symm ▸ hx_sub, ⟨k₀ x, rfl⟩⟩
            rw [stdEmbed_range_inter_inl] at hin
            obtain ⟨h', hh', heq⟩ := hin
            exact ⟨Sum.inl.inj heq ▸ hh', ⟨x, rfl⟩⟩
          have hky_mem : k₀ y ∈ Set.range ι.1 ∩ Set.range k₀ := by
            have hy_sub : fs y ∈ Set.range (stdEmb P g H cong ι) :=
              hp_sub _ (Walk.end_mem_support p)
            have hin : Sum.inl (k₀ y) ∈ Set.range (stdEmbed P g H cong ι) ∩ Set.range Sum.inl :=
              ⟨hy_inl.symm ▸ hy_sub, ⟨k₀ y, rfl⟩⟩
            rw [stdEmbed_range_inter_inl] at hin
            obtain ⟨h', hh', heq⟩ := hin
            exact ⟨Sum.inl.inj heq ▸ hh', ⟨y, rfl⟩⟩
          have hkxy_ne : k₀ x ≠ k₀ y := fun h => hxy (k₀.injective h)
          rcases hclean with hsub | ⟨u, v, huv, hinter⟩
          · exact (hkxy_ne (hsub hkx_mem hky_mem)).elim
          · rw [hinter] at hkx_mem hky_mem
            have hadjH : H.graph.Adj (k₀ x) (k₀ y) := by
              rcases hkx_mem with h1 | h1 <;> rcases hky_mem with h2 | h2
              · exact (hkxy_ne (h1.trans h2.symm)).elim
              · rw [h1, h2]; exact huv
              · rw [h1, h2]; exact huv.symm
              · exact (hkxy_ne (h1.trans h2.symm)).elim
            have hadjF : F.Adj x y := k₀.map_adj_iff.mp hadjH
            have hed : F.edist x y ≤ 1 := by
              simpa using (Walk.cons hadjF .nil).edist_le
            exact hed.trans_lt (by exact_mod_cast hp2)
  · -- Second case: `F' ≠ g`.
    have hstd : ∃ (ι : cong.copiesL) (f₀ : F ↪g P.graph.graph),
        f₀ ∈ P.copiesF ∧ (stdEmb P g H cong ι).comp f₀ = fs := by
      rcases hfs with h | ⟨k₀, hk₀, rfl⟩
      · exact h
      · exact (hproj_g (amalg_projF_inl_eq P g hg hru H cong k₀ hk₀)).elim
    obtain ⟨ι, f₀, hf₀, rfl⟩ := hstd
    let F' := P.projF f₀ hf₀
    have hF'_mem : F' ∈ cg.copiesF := P.projF_mem_copies f₀ hf₀
    have hF'_eq : Pamalg.projF ((stdEmb P g H cong ι).comp f₀) hfs = F' :=
      (stdCopy P g hg hru H cong ι).projF_comp hf₀
    have hF'_ne : F' ≠ g := hF'_eq ▸ hproj_g
    rcases findFirstMem S_H p with hnoH | ⟨u, huH, p₁, pRest, hp₁_eq, hp₁_left⟩
    · -- `p` never visits `H`: `p` stays inside `stdEmb ι`.
      obtain ⟨wx, hwx⟩ := eq_inr_of_mem_range_stdEmb_of_notMem_inl
        ⟨f₀ x, rfl⟩ (hnoH _ (Walk.start_mem_support p))
      have hp_sub : ∀ z ∈ p.support, z ∈ Set.range (stdEmb P g H cong ι) :=
        walk_subset_stdEmb_of_notMem_inl p wx hwx hnoH
      exact edist_lt_of_subset_stdEmb (hPn f₀ hf₀) p hp_sub hout hplen
    · have hp₁_sub : ∀ z ∈ p₁.support, z ∈ Set.range (stdEmb P g H cong ι) := by
        rcases hp₁_left with hlen0 | ⟨b', hb', q, rfl, hq⟩
        · intro z hz
          have hnil : p₁.Nil := Walk.length_eq_zero_iff.mp hlen0
          cases hnil
          rw [Walk.support_nil, List.mem_singleton] at hz
          subst hz
          exact ⟨f₀ x, rfl⟩
        · obtain ⟨wx, hwx⟩ := eq_inr_of_mem_range_stdEmb_of_notMem_inl
            ⟨f₀ x, rfl⟩ (hq _ (Walk.start_mem_support q))
          exact concat_subset_stdEmb_of_notMem_inl q hb' wx hwx hq
      rcases findLastMem S_H pRest with hnoRest | ⟨v, hvH, p₂, p₃, hpRest_eq, hp₃_right⟩
      · exact (hnoRest u (Walk.start_mem_support pRest) huH).elim
      · have hp₃_sub : ∀ z ∈ p₃.support, z ∈ Set.range (stdEmb P g H cong ι) := by
          rcases hp₃_right with hlen0 | ⟨b', hb', q, rfl, hq⟩
          · intro z hz
            have hnil : p₃.Nil := Walk.length_eq_zero_iff.mp hlen0
            cases hnil
            rw [Walk.support_nil, List.mem_singleton] at hz
            subst hz
            exact ⟨f₀ y, rfl⟩
          · obtain ⟨wy, hwy⟩ := eq_inr_of_mem_range_stdEmb_of_notMem_inl
              ⟨f₀ y, rfl⟩ (hq _ (Walk.end_mem_support q))
            have hq_rev : ∀ z ∈ q.reverse.support, z ∉ S_H := by
              intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact hq z hz
            have hsub_rev := concat_subset_stdEmb_of_notMem_inl q.reverse hb'.symm wy hwy hq_rev
            intro z hz
            have hz_rev : z ∈ (q.reverse.concat hb'.symm).support := by
              rw [Walk.support_cons, List.mem_cons] at hz
              rw [Walk.support_concat, Walk.support_reverse, List.mem_append,
                List.mem_singleton, List.mem_reverse]
              exact hz.symm
            exact hsub_rev z hz_rev
        have hp_decomp : p = p₁.append (p₂.append p₃) := hp₁_eq.trans (by rw [hpRest_eq])
        have hp_len_sum : p₁.length + p₂.length + p₃.length = p.length := by
          rw [hp_decomp, Walk.length_append, Walk.length_append, Nat.add_assoc]
        by_cases hp₂_zero : p₂.length = 0
        · -- `u = v`, so `p` crosses `H` in at most one vertex and stays inside `stdEmb ι`.
          cases p₂ with
          | nil =>
            have hp_sub : ∀ z ∈ p.support, z ∈ Set.range (stdEmb P g H cong ι) := by
              intro z hz
              rw [hp_decomp, Walk.nil_append] at hz
              rcases (Walk.mem_support_append_iff _ _).mp hz with hz₁ | hz₃
              · exact hp₁_sub z hz₁
              · exact hp₃_sub z hz₃
            exact edist_lt_of_subset_stdEmb (hPn f₀ hf₀) p hp_sub hout hplen
          | cons _ _ => simp [Walk.length_cons] at hp₂_zero
        · -- `p₂.length ≥ 1`, and `u ≠ v` because `p` is a path.
          have huv_ne : u ≠ v := by
            intro huv
            subst huv
            cases p₂ with
            | nil => exact hp₂_zero rfl
            | @cons _ _ _ hadj q' =>
              have hp₂_path : (Walk.cons hadj q').IsPath := by
                have h1 := hp
                rw [hp_decomp] at h1
                exact (h1.of_append_right).of_append_left
              exact (List.nodup_cons.mp hp₂_path.support_nodup).1 (Walk.end_mem_support q')
          by_cases hp₂_inH : ∀ w ∈ p₂.support, w ∈ S_H
          · -- `p₂ ⊆ H`: replace `p₂` using distance preservation of `ι` in `H`.
            have hu_inter : u ∈ Set.range (stdEmbed P g H cong ι) ∩ Set.range Sum.inl :=
              ⟨hp₁_sub u (Walk.end_mem_support p₁), huH⟩
            have hv_inter : v ∈ Set.range (stdEmbed P g H cong ι) ∩ Set.range Sum.inl :=
              ⟨hp₃_sub v (Walk.start_mem_support p₃), hvH⟩
            rw [stdEmbed_range_inter_inl] at hu_inter hv_inter
            obtain ⟨_, ⟨u₀, rfl⟩, hu_eq⟩ := hu_inter
            obtain ⟨_, ⟨v₀, rfl⟩, hv_eq⟩ := hv_inter
            have hu_std : stdEmb P g H cong ι u₀.1 = u :=
              (stdEmbed_of_mem ι u₀.2).trans hu_eq
            have hv_std : stdEmb P g H cong ι v₀.1 = v :=
              (stdEmbed_of_mem ι v₀.2).trans hv_eq
            obtain ⟨qH, hqH_len, _⟩ := exists_walk_of_support_subset_range (inlEmb P g H cong)
              p₂ hu_eq hv_eq hp₂_inH
            have hedC : (P.constituentGraph g).graph.edist u₀ v₀ ≤ p₂.length := by
              rw [← hHdip ι.1 ι.2 u₀ v₀]
              exact qH.edist_le.trans_eq (by simp [hqH_len])
            obtain ⟨qC, hqC_len⟩ := exists_walk_of_edist_ne_top
              (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hedC)
            have hqC_le : qC.length ≤ p₂.length := ENat.natCast_le_natCast.mp (hqC_len ▸ hedC)
            let qP₂ : P.graph.graph.Walk u₀.1 v₀.1 := qC.map (P.constituentEmb g).toHom
            obtain ⟨qP₁, hqP₁_len, hqP₁_supp⟩ :=
              exists_walk_of_support_subset_range (stdEmb P g H cong ι) p₁ rfl hu_std hp₁_sub
            obtain ⟨qP₃, hqP₃_len, hqP₃_supp⟩ :=
              exists_walk_of_support_subset_range (stdEmb P g H cong ι) p₃ hv_std rfl hp₃_sub
            let qP : P.graph.graph.Walk (f₀ x) (f₀ y) := qP₁.append (qP₂.append qP₃)
            have hqP₂_len : qP₂.length = qC.length := qC.length_map _
            have hqP_len : qP.length = p₁.length + qC.length + p₃.length := by
              simp [qP, Walk.length_append, hqP₁_len, hqP₂_len, hqP₃_len, Nat.add_assoc]
            have hqP_le_p : qP.length ≤ p.length := by
              rw [hqP_len, ← hp_len_sum]
              exact Nat.add_le_add_right (Nat.add_le_add_left hqC_le _) _
            have hqP_le_n : qP.length ≤ n := hqP_le_p.trans hplen
            by_cases hqP_out : ∃ z ∈ qP.support, z ∉ Set.range f₀
            · exact ((isNInduced_iff_walk f₀ n).mp (hPn f₀ hf₀) qP hqP_out hqP_le_n).trans_le
                (ENat.natCast_le_natCast.mpr hqP_le_p)
            · push Not at hqP_out
              have hu₀_f : u₀.1 ∈ Set.range f₀ :=
                hqP_out u₀.1
                  ((Walk.mem_support_append_iff _ _).mpr (Or.inl (Walk.end_mem_support qP₁)))
              have hv₀_f : v₀.1 ∈ Set.range f₀ :=
                hqP_out v₀.1 ((Walk.mem_support_append_iff _ _).mpr (Or.inr
                  ((Walk.mem_support_append_iff _ _).mpr (Or.inr (Walk.start_mem_support qP₃)))))
              obtain ⟨ax, hax⟩ := hu₀_f
              obtain ⟨ay, hay⟩ := hv₀_f
              have haxy_ne : ax ≠ ay := fun h =>
                huv_ne (hu_std.symm.trans ((congrArg (stdEmb P g H cong ι)
                  (hax.symm.trans (h ▸ hay))).trans hv_std))
              have hF'ax : F' ax ∈ Set.range F' ∩ Set.range g :=
                ⟨⟨ax, rfl⟩, by dsimp [F']; rw [P.projF_apply, hax]; exact u₀.2⟩
              have hF'ay : F' ay ∈ Set.range F' ∩ Set.range g :=
                ⟨⟨ay, rfl⟩, by dsimp [F']; rw [P.projF_apply, hay]; exact v₀.2⟩
              have hF'ne_xy : F' ax ≠ F' ay := fun h => haxy_ne (F'.injective h)
              rcases hGclean hF'_mem hg hF'_ne with hsub | ⟨ug, vg, huvg, hinter⟩
              · exact (hF'ne_xy (hsub hF'ax hF'ay)).elim
              · rw [hinter] at hF'ax hF'ay
                have hadjG : G.Adj (F' ax) (F' ay) := by
                  rcases hF'ax with h1 | h1 <;> rcases hF'ay with h2 | h2
                  · exact (hF'ne_xy (h1.trans h2.symm)).elim
                  · rw [h1, h2]; exact huvg
                  · rw [h1, h2]; exact huvg.symm
                  · exact (hF'ne_xy (h1.trans h2.symm)).elim
                have hadjC : (P.constituentGraph g).graph.Adj u₀ v₀ := by
                  change P.graph.graph.Adj u₀.1 v₀.1
                  rw [← hax, ← hay]
                  exact f₀.map_adj_iff.mpr (F'.map_adj_iff.mp hadjG)
                have hqC_le1 : qC.length ≤ 1 := by
                  have hed1 : (P.constituentGraph g).graph.edist u₀ v₀ ≤ 1 := by
                    simpa using (Walk.cons hadjC .nil).edist_le
                  exact ENat.natCast_le_natCast.mp (hqC_len ▸ hed1)
                have hp₂_ge2 : 2 ≤ p₂.length := by
                  obtain ⟨w, hw, hwnot⟩ := hout
                  rw [hp_decomp] at hw
                  have hnot₁ : w ∉ p₁.support := by
                    intro hw₁
                    rw [← hqP₁_supp, List.mem_map] at hw₁
                    obtain ⟨z, hz, rfl⟩ := hw₁
                    obtain ⟨a, rfl⟩ := hqP_out z
                      ((Walk.mem_support_append_iff _ _).mpr (Or.inl hz))
                    exact hwnot ⟨a, rfl⟩
                  have hnot₃ : w ∉ p₃.support := by
                    intro hw₃
                    rw [← hqP₃_supp, List.mem_map] at hw₃
                    obtain ⟨z, hz, rfl⟩ := hw₃
                    obtain ⟨a, rfl⟩ := hqP_out z ((Walk.mem_support_append_iff _ _).mpr
                      (Or.inr ((Walk.mem_support_append_iff _ _).mpr (Or.inr hz))))
                    exact hwnot ⟨a, rfl⟩
                  have hw₂ : w ∈ p₂.support := by
                    rcases (Walk.mem_support_append_iff _ _).mp hw with hw₁ | hw₂₃
                    · exact (hnot₁ hw₁).elim
                    · rcases (Walk.mem_support_append_iff _ _).mp hw₂₃ with hw₂ | hw₃
                      · exact hw₂
                      · exact (hnot₃ hw₃).elim
                  cases h2 : p₂ with
                  | nil => exact (hp₂_zero (by simp [h2])).elim
                  | @cons _ _ _ _ r₂ =>
                    cases h3 : r₂ with
                    | nil =>
                      rw [h2, h3] at hw₂
                      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                        List.not_mem_nil, or_false] at hw₂
                      rcases hw₂ with rfl | rfl
                      · exact (hnot₁ (Walk.end_mem_support p₁)).elim
                      · exact (hnot₃ (Walk.start_mem_support p₃)).elim
                    | cons _ _ => simp
                have hqP_lt : qP.length < p.length := by omega
                exact (edist_le_length_of_support_subset_range f₀ hqP_out).trans_lt
                  (ENat.natCast_lt_natCast.mpr hqP_lt)
          · -- `p₂ ⊈ H`.
            push Not at hp₂_inH
            by_cases houter0 : p₁.length + p₃.length = 0
            · have hp₁_nil : p₁.length = 0 := by omega
              have hp₃_nil : p₃.length = 0 := by omega
              have hux : (stdEmb P g H cong ι).comp f₀ x = u := by
                have hnil : p₁.Nil := Walk.length_eq_zero_iff.mp hp₁_nil
                cases hnil; rfl
              have hvy : v = (stdEmb P g H cong ι).comp f₀ y := by
                have hnil : p₃.Nil := Walk.length_eq_zero_iff.mp hp₃_nil
                cases hnil; rfl
              have hF'x : F' x ∈ Set.range F' ∩ Set.range g := by
                refine ⟨⟨x, rfl⟩, ?_⟩
                have hxH : (stdEmb P g H cong ι).comp f₀ x ∈ S_H := hux ▸ huH
                have hpart := (amalgGraph_mem_range_inl_iff _).mp hxH
                simpa [F', Picture.projF_apply] using hpart
              have hF'y : F' y ∈ Set.range F' ∩ Set.range g := by
                refine ⟨⟨y, rfl⟩, ?_⟩
                have hyH : (stdEmb P g H cong ι).comp f₀ y ∈ S_H := hvy ▸ hvH
                have hpart := (amalgGraph_mem_range_inl_iff _).mp hyH
                simpa [F', Picture.projF_apply] using hpart
              have hF'xy_ne : F' x ≠ F' y := fun h => hxy (F'.injective h)
              rcases hGclean hF'_mem hg hF'_ne with hsub | ⟨ug, vg, huvg, hinter⟩
              · exact (hF'xy_ne (hsub hF'x hF'y)).elim
              · rw [hinter] at hF'x hF'y
                have hadjG : G.Adj (F' x) (F' y) := by
                  rcases hF'x with h1 | h1 <;> rcases hF'y with h2 | h2
                  · exact (hF'xy_ne (h1.trans h2.symm)).elim
                  · rw [h1, h2]; exact huvg
                  · rw [h1, h2]; exact huvg.symm
                  · exact (hF'xy_ne (h1.trans h2.symm)).elim
                have hadjF : F.Adj x y := F'.map_adj_iff.mp hadjG
                have hed : F.edist x y ≤ 1 := by
                  simpa using (Walk.cons hadjF .nil).edist_le
                exact hed.trans_lt (by exact_mod_cast hp2)
            · have hsum_le : p₁.length + p₂.length + p₃.length ≤ n := hp_len_sum.trans_le hplen
              have hp₂_le_n1 : p₂.length ≤ n - 1 := by omega
              obtain ⟨xu, hxu⟩ := (amalgGraph_mem_range_inl_iff u).mp huH
              obtain ⟨xv, hxv⟩ := (amalgGraph_mem_range_inl_iff v).mp hvH
              obtain ⟨_, hlt₂⟩ := edist_le_and_lt_of_proj_walk P g H cong (hGn1 g hg)
                hxu.symm hxv.symm p₂ hp₂_le_n1
              have hed_lt := hlt₂ hp₂_inH
              obtain ⟨r₀, hr₀_len⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hed_lt)
              have hr₀_lt : r₀.length < p₂.length := ENat.natCast_lt_natCast.mp (hr₀_len ▸ hed_lt)
              let π := (amalgGraph P g H cong).proj
              have hxu' : g.toHom xu = π u := hxu
              have hxv' : g.toHom xv = π v := hxv
              let rG : G.Walk (π u) (π v) := (r₀.map g.toHom).copy hxu' hxv'
              have hpx : π ((stdEmb P g H cong ι).comp f₀ x) = F' x := by
                change (amalgGraph P g H cong).part (stdEmbed P g H cong ι (f₀ x)) = F' x
                rw [amalgGraph_part_stdEmbed]; exact (P.projF_apply f₀ hf₀ x).symm
              have hpy : π ((stdEmb P g H cong ι).comp f₀ y) = F' y := by
                change (amalgGraph P g H cong).part (stdEmbed P g H cong ι (f₀ y)) = F' y
                rw [amalgGraph_part_stdEmbed]; exact (P.projF_apply f₀ hf₀ y).symm
              let wG : G.Walk (F' x) (F' y) :=
                ((p₁.map π).append (rG.append (p₃.map π))).copy hpx hpy
              have hrG_len : rG.length = r₀.length :=
                (Walk.length_copy _ _ _).trans (r₀.length_map _)
              have hwG_len : wG.length = p₁.length + r₀.length + p₃.length := by
                dsimp only [wG]
                rw [Walk.length_copy, Walk.length_append, Walk.length_append, Walk.length_map,
                  Walk.length_map, hrG_len, Nat.add_assoc]
              have hwG_lt : wG.length < p.length := by
                rw [hwG_len, ← hp_len_sum]
                omega
              have hwG_le : wG.length ≤ n - 1 := by
                have hlt : wG.length < n := hwG_lt.trans_le hplen
                omega
              by_cases hwG_out : ∃ z ∈ wG.support, z ∉ Set.range F'
              · exact ((isNInduced_iff_walk F' (n - 1)).mp (hGn1 F' hF'_mem) wG
                  hwG_out hwG_le).trans (ENat.natCast_lt_natCast.mpr hwG_lt)
              · push Not at hwG_out
                exact (edist_le_length_of_support_subset_range F' hwG_out).trans_lt
                  (ENat.natCast_lt_natCast.mpr hwG_lt)

/-- Short-arc claim in a closed walk `U.append V` of length `2n - 1`: if `U` connects vertices of
`H` and `U.length ≤ n - 1`, then `U` stays inside `H`. -/
private theorem amalg_short_arc_subset_inl (P : Picture cg VP) (g : F ↪g G) (hg : g ∈ cg.copiesF)
    (H : PartiteGraph F VH) (cong : PartiteConglomerate (P.constituentSys g) H)
    {n : ℕ} (hn : 2 ≤ n) (hGn1 : ∀ f ∈ cg.copiesF, IsNInduced f (n - 1))
    (hGgirth : ((2 * n - 1 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    {a b : AmalgVert P g H cong}
    (ha : a ∈ Set.range (Sum.inl : VH → AmalgVert P g H cong))
    (hb : b ∈ Set.range (Sum.inl : VH → AmalgVert P g H cong))
    (U : (amalgGraph P g H cong).graph.Walk a b)
    (V : (amalgGraph P g H cong).graph.Walk b a)
    (hsum : U.length + V.length = 2 * n - 1) (hUlen : U.length ≤ n - 1) :
    ∀ z ∈ U.support, z ∈ Set.range (Sum.inl : VH → AmalgVert P g H cong) := by
  by_contra hout
  push Not at hout
  obtain ⟨xa, hxa⟩ := (amalgGraph_mem_range_inl_iff a).mp ha
  obtain ⟨xb, hxb⟩ := (amalgGraph_mem_range_inl_iff b).mp hb
  obtain ⟨_, hlt⟩ := edist_le_and_lt_of_proj_walk P g H cong (hGn1 g hg) hxa.symm hxb.symm U hUlen
  have hed_lt := hlt hout
  obtain ⟨qF, hqF_len⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hed_lt)
  have hqF_lt : qF.length < U.length := ENat.natCast_lt_natCast.mp (hqF_len ▸ hed_lt)
  let π := (amalgGraph P g H cong).proj
  have hxa' : g.toHom xa = π a := hxa
  have hxb' : g.toHom xb = π b := hxb
  let RG : G.Walk (π a) (π b) := (qF.map g.toHom).copy hxa' hxb'
  have hRG_len : RG.length = qF.length := (Walk.length_copy _ _ _).trans (qF.length_map _)
  let W₁ : G.Walk (π a) (π a) := RG.append (V.map π)
  let W₂ : G.Walk (π a) (π a) := (U.map π).append RG.reverse
  have hW₁_len : W₁.length = qF.length + V.length := by
    dsimp only [W₁]
    rw [Walk.length_append, Walk.length_map, hRG_len]
  have hW₂_len : W₂.length = U.length + qF.length := by
    dsimp only [W₂]
    rw [Walk.length_append, Walk.length_map, Walk.length_reverse, hRG_len]
  have hodd_or : Odd W₁.length ∨ Odd W₂.length := by
    rcases Nat.even_or_odd W₁.length with ⟨k₁, hk₁⟩ | h₁
    · rcases Nat.even_or_odd W₂.length with ⟨k₂, hk₂⟩ | h₂
      · exfalso; omega
      · exact Or.inr h₂
    · exact Or.inl h₁
  rcases hodd_or with hodd₁ | hodd₂
  · have hle := hGgirth.trans (Walk.eoddGirth_le_length_of_odd hodd₁)
    have hle_nat : 2 * n - 1 ≤ W₁.length := ENat.natCast_le_natCast.mp hle
    omega
  · have hle := hGgirth.trans (Walk.eoddGirth_le_length_of_odd hodd₂)
    have hle_nat : 2 * n - 1 ≤ W₂.length := ENat.natCast_le_natCast.mp hle
    omega

/-- Picture amalgamation preserves extended odd girth lower bounds `2n + 1` when `n ≥ 2`,
`og(G) ≥ 2n - 1`, and `cg.copiesF` is `(n - 1)`-induced in `G`. -/
theorem amalg_eoddGirth_ge (P : Picture cg VP) (g : F ↪g G) (hg : g ∈ cg.copiesF)
    [Finite W] (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF)
    (H : PartiteGraph F VH) (cong : PartiteConglomerate (P.constituentSys g) H)
    (n : ℕ) (hn : 2 ≤ n)
    (hHdip : ∀ ι ∈ cong.copiesL, IsDistancePreserving ι.toEmbedding)
    (hGn1 : ∀ f ∈ cg.copiesF, IsNInduced f (n - 1))
    (hGgirth : ((2 * n - 1 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    (hPgirth : ((2 * n + 1 : ℕ) : ℕ∞) ≤ P.graph.graph.eoddGirth)
    (hHgirth : ((2 * n + 1 : ℕ) : ℕ∞) ≤ H.graph.eoddGirth) :
    ((2 * n + 1 : ℕ) : ℕ∞) ≤ (P.amalg g hg hru H cong).graph.graph.eoddGirth := by
  classical
  let S_H : Set (AmalgVert P g H cong) := Set.range Sum.inl
  rw [SimpleGraph.le_eoddGirth]
  intro a₀ C _ hC_odd
  change (amalgGraph P g H cong).graph.Walk a₀ a₀ at C
  by_contra hlt_top
  have hC_lt : C.length < 2 * n + 1 := ENat.natCast_lt_natCast.mp (lt_of_not_ge hlt_top)
  have hC_ge : 2 * n - 1 ≤ C.length := by
    let D := C.map (amalgGraph P g H cong).proj
    have hD_len : D.length = C.length := C.length_map _
    have hle := hGgirth.trans (Walk.eoddGirth_le_length_of_odd (hD_len ▸ hC_odd))
    exact ENat.natCast_le_natCast.mp (hD_len ▸ hle)
  have hC_eq : C.length = 2 * n - 1 := by
    have hodd : C.length % 2 = 1 := Nat.odd_iff.mp hC_odd
    have hle : C.length ≤ 2 * n := Nat.lt_succ_iff.mp hC_lt
    omega
  by_cases hC_inH : ∀ w ∈ C.support, w ∈ S_H
  · obtain ⟨h₀, hh₀⟩ := hC_inH a₀ (Walk.start_mem_support C)
    obtain ⟨cH, hcH_len, _⟩ :=
      exists_walk_of_support_subset_range (inlEmb P g H cong) C hh₀ hh₀ hC_inH
    have hle := hHgirth.trans (Walk.eoddGirth_le_length_of_odd (hcH_len.symm ▸ hC_odd))
    have hle_nat : 2 * n + 1 ≤ cH.length := ENat.natCast_le_natCast.mp hle
    omega
  · push Not at hC_inH
    obtain ⟨w₀, hw₀_mem, hw₀_not⟩ := hC_inH
    let W₀ := (C.dropUntil w₀ hw₀_mem).append (C.takeUntil w₀ hw₀_mem)
    have hW₀_len : W₀.length = 2 * n - 1 := by
      calc W₀.length = (C.dropUntil w₀ hw₀_mem).length + (C.takeUntil w₀ hw₀_mem).length :=
            Walk.length_append _ _
        _ = (C.takeUntil w₀ hw₀_mem).length + (C.dropUntil w₀ hw₀_mem).length := Nat.add_comm _ _
        _ = ((C.takeUntil w₀ hw₀_mem).append (C.dropUntil w₀ hw₀_mem)).length :=
            (Walk.length_append _ _).symm
        _ = C.length := congrArg Walk.length (C.take_spec hw₀_mem)
        _ = 2 * n - 1 := hC_eq
    rcases hw₀_eq : w₀ with hw₀_inl | ⟨ι, ww₀⟩
    · exact (hw₀_not ⟨hw₀_inl, hw₀_eq.symm⟩).elim
    · rcases findFirstMem S_H W₀ with hnoH | ⟨y, hyH, p₁, pRest, hW₀_eq, hp₁_left⟩
      · have hW₀_sub : ∀ z ∈ W₀.support, z ∈ Set.range (stdEmb P g H cong ι) :=
          walk_subset_stdEmb_of_notMem_inl W₀ ww₀ hw₀_eq hnoH
        have hw₀_std : stdEmb P g H cong ι ww₀.1 = w₀ :=
          (stdEmbed_of_notMem ι ww₀.2).trans hw₀_eq.symm
        obtain ⟨cP, hcP_len, _⟩ :=
          exists_walk_of_support_subset_range (stdEmb P g H cong ι) W₀ hw₀_std hw₀_std hW₀_sub
        have hcP_odd : Odd cP.length := hcP_len.symm ▸ hW₀_len.symm ▸ hC_eq ▸ hC_odd
        have hle := hPgirth.trans (Walk.eoddGirth_le_length_of_odd hcP_odd)
        have hle_nat : 2 * n + 1 ≤ cP.length := ENat.natCast_le_natCast.mp hle
        omega
      · have hp₁_sub : ∀ z ∈ p₁.support, z ∈ Set.range (stdEmb P g H cong ι) := by
          rcases hp₁_left with hlen0 | ⟨b', hb', q, rfl, hq⟩
          · cases p₁ with
            | nil => exact (hw₀_not (hw₀_eq ▸ hyH)).elim
            | cons _ _ => simp [Walk.length_cons] at hlen0
          · exact concat_subset_stdEmb_of_notMem_inl q hb' ww₀ hw₀_eq hq
        rcases findLastMem S_H pRest with hnoRest | ⟨x, hxH, Q, p₂, hpRest_eq, hp₂_right⟩
        · exact (hnoRest y (Walk.start_mem_support pRest) hyH).elim
        · have hp₂_sub : ∀ z ∈ p₂.support, z ∈ Set.range (stdEmb P g H cong ι) := by
            rcases hp₂_right with hlen0 | ⟨b', hb', q, rfl, hq⟩
            · cases p₂ with
              | nil => exact (hw₀_not (hw₀_eq ▸ hxH)).elim
              | cons _ _ => simp [Walk.length_cons] at hlen0
            · have hq_rev : ∀ z ∈ q.reverse.support, z ∉ S_H := by
                intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact hq z hz
              have hsub_rev := concat_subset_stdEmb_of_notMem_inl q.reverse hb'.symm ww₀
                hw₀_eq hq_rev
              intro z hz
              have hz_rev : z ∈ (q.reverse.concat hb'.symm).support := by
                rw [Walk.support_cons, List.mem_cons] at hz
                rw [Walk.support_concat, Walk.support_reverse, List.mem_append,
                  List.mem_singleton, List.mem_reverse]
                exact hz.symm
              exact hsub_rev z hz_rev
          let Parc := p₂.append p₁
          have hPQ_sum : Parc.length + Q.length = 2 * n - 1 := by
            have h1 : p₁.length + (Q.length + p₂.length) = 2 * n - 1 := by
              rw [← hW₀_len, hW₀_eq, hpRest_eq, Walk.length_append, Walk.length_append]
            have h2 : Parc.length = p₂.length + p₁.length := Walk.length_append _ _
            omega
          have hParc_ge : n ≤ Parc.length := by
            by_contra hlt_n
            have hsub := amalg_short_arc_subset_inl P g hg H cong hn hGn1 hGgirth hxH hyH
              Parc Q hPQ_sum (by omega)
            have hw₀_Parc : w₀ ∈ Parc.support :=
              (Walk.mem_support_append_iff _ _).mpr
                (Or.inr (hw₀_eq ▸ Walk.start_mem_support p₁))
            exact hw₀_not (hsub w₀ hw₀_Parc)
          have hQ_le : Q.length ≤ n - 1 := by omega
          have hQ_sub : ∀ z ∈ Q.support, z ∈ S_H :=
            amalg_short_arc_subset_inl P g hg H cong hn hGn1 hGgirth hyH hxH
              Q Parc (by omega) hQ_le
          have hx_inter : x ∈ Set.range (stdEmbed P g H cong ι) ∩ Set.range Sum.inl :=
            ⟨hp₂_sub x (Walk.start_mem_support p₂), hxH⟩
          have hy_inter : y ∈ Set.range (stdEmbed P g H cong ι) ∩ Set.range Sum.inl :=
            ⟨hp₁_sub y (Walk.end_mem_support p₁), hyH⟩
          rw [stdEmbed_range_inter_inl] at hx_inter hy_inter
          obtain ⟨_, ⟨x₀, rfl⟩, hx_eq⟩ := hx_inter
          obtain ⟨_, ⟨y₀, rfl⟩, hy_eq⟩ := hy_inter
          have hx_std : stdEmb P g H cong ι x₀.1 = x :=
            (stdEmbed_of_mem ι x₀.2).trans hx_eq
          have hy_std : stdEmb P g H cong ι y₀.1 = y :=
            (stdEmbed_of_mem ι y₀.2).trans hy_eq
          obtain ⟨qH, hqH_len, _⟩ :=
            exists_walk_of_support_subset_range (inlEmb P g H cong) Q hy_eq hx_eq hQ_sub
          have hedC : (P.constituentGraph g).graph.edist x₀ y₀ ≤ Q.length := by
            rw [← hHdip ι.1 ι.2 x₀ y₀, H.graph.edist_comm]
            exact qH.edist_le.trans_eq (by simp [hqH_len])
          obtain ⟨rC, hrC_len⟩ := exists_walk_of_edist_ne_top
            (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hedC)
          have hrC_le : rC.length ≤ Q.length := ENat.natCast_le_natCast.mp (hrC_len ▸ hedC)
          let rH : H.graph.Walk (ι.1 x₀) (ι.1 y₀) := rC.map ι.1.toEmbedding.toHom
          let rP : P.graph.graph.Walk x₀.1 y₀.1 :=
            (rC.map (P.constituentEmb g).toHom).copy
              (P.constituentEmb_apply g x₀) (P.constituentEmb_apply g y₀)
          have hParc_sub : ∀ z ∈ Parc.support, z ∈ Set.range (stdEmb P g H cong ι) := by
            intro z hz
            rcases (Walk.mem_support_append_iff _ _).mp hz with hz₂ | hz₁
            · exact hp₂_sub z hz₂
            · exact hp₁_sub z hz₁
          obtain ⟨pP, hpP_len, _⟩ :=
            exists_walk_of_support_subset_range (stdEmb P g H cong ι) Parc hx_std hy_std hParc_sub
          let cH : H.graph.Walk (ι.1 x₀) (ι.1 x₀) := rH.append qH
          let cP : P.graph.graph.Walk x₀.1 x₀.1 := pP.append rP.reverse
          have hcH_len : cH.length = rC.length + Q.length := by
            simp [cH, rH, Walk.length_append, Walk.length_map, hqH_len]
          have hrP_len : rP.length = rC.length :=
            (Walk.length_copy _ _ _).trans (rC.length_map _)
          have hcP_len : cP.length = Parc.length + rC.length := by
            dsimp only [cP]
            rw [Walk.length_append, Walk.length_reverse, hpP_len, hrP_len]
          have hodd_or : Odd cH.length ∨ Odd cP.length := by
            rcases Nat.even_or_odd cH.length with ⟨k₁, hk₁⟩ | h₁
            · rcases Nat.even_or_odd cP.length with ⟨k₂, hk₂⟩ | h₂
              · exfalso; omega
              · exact Or.inr h₂
            · exact Or.inl h₁
          rcases hodd_or with hoddH | hoddP
          · have hle := hHgirth.trans (Walk.eoddGirth_le_length_of_odd hoddH)
            have hle_nat : 2 * n + 1 ≤ cH.length := ENat.natCast_le_natCast.mp hle
            omega
          · have hle := hPgirth.trans (Walk.eoddGirth_le_length_of_odd hoddP)
            have hle_nat : 2 * n + 1 ≤ cP.length := ENat.natCast_le_natCast.mp hle
            omega

end Lemma61

/-! ### 3. Tower Invariants and Clean Partite Lemma with `n`-Inducedness -/

section CleanPartiteNInduced

private theorem pictureZeroFin_nInduced {W V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)}
    (cg : WeakConglomerate F B G ℬ_F) {m : ℕ}
    (hm : ∀ f ∈ ℬ_F, IsNInduced f m) :
    ∀ g ∈ (pictureZeroFin cg).copiesF, IsNInduced g m := by
  rintro _ ⟨f, hf, rfl⟩
  exact isNInduced_comp_of_iso ((pictureZero cg).graph.isoMapEquiv _)
    (pictureZero_nInduced hm f hf)

private theorem pictureZeroFin_eoddGirth {W V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)}
    {cg : WeakConglomerate F B G ℬ_F} (hne : cg.copiesB.Nonempty) :
    (pictureZeroFin cg).graph.graph.eoddGirth = B.eoddGirth :=
  ((pictureZero cg).graph.isoMapEquiv _).symm.eoddGirth_eq.trans (pictureZero_eoddGirth hne)

namespace IsAmalgClosure

variable {W V₁ V₂ : Type*} [Finite W] [Finite V₁] [Finite V₂]
  {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)}
  {cg : WeakConglomerate F B G ℬ_F}
  {hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF}
  {r : ℕ} {StepSpec : AmalgStepSpec cg}

/-- Preservation of `n`-inducedness of `F`-copies along `IsAmalgClosure` for `n ≥ 2`. -/
theorem nInduced {VP : Type} {P : Picture cg VP} {S : Set (F ↪g G)}
    (h : IsAmalgClosure cg hru r StepSpec VP P S) {n : ℕ} (hn : 2 ≤ n)
    (hℬind : ∀ f ∈ ℬ_F, IsNInduced f n)
    (hcgInd : ∀ f ∈ cg.copiesF, IsNInduced f (n - 1))
    (hcgCleanF : cg.copiesF.Pairwise fun f₁ f₂ =>
      HasCleanIntersection G (Set.range f₁) (Set.range f₂))
    (hstepInd : ∀ {VP₀ : Type} {P₀ : Picture cg VP₀} {S₀ : Set (F ↪g G)},
      IsAmalgClosure cg hru r StepSpec VP₀ P₀ S₀ →
      ∀ (g : F ↪g G) (hg : g ∈ cg.copiesF) {VH : Type} (H : PartiteGraph F VH)
        (cong : PartiteConglomerate (P₀.constituentSys g) H),
        (∀ f ∈ P₀.copiesF, IsNInduced f n) → StepSpec.pred P₀ g hg H cong →
        (∀ ι ∈ cong.copiesL, IsDistancePreserving ι.toEmbedding) ∧
        (∀ k ∈ cong.copiesF, IsNInduced k.toEmbedding n) ∧
        (∀ ι ∈ cong.copiesL, ∀ k ∈ cong.copiesF,
          (¬ ∃ c ∈ (P₀.constituentSys g).copies, ι.compFCopy c = k) →
          HasCleanIntersection H.graph (Set.range ι) (Set.range k))) :
    ∀ f ∈ P.copiesF, IsNInduced f n := by
  induction h with
  | base => exact pictureZeroFin_nInduced cg hℬind
  | step hP g hg _ H cong _ _ _ hstep ih =>
    obtain ⟨hdip, hHind, hHBF⟩ := hstepInd hP g hg H cong ih hstep
    exact amalg_nInduced_of_amalg _ g hg hru H cong n hn hdip hcgInd ih hHind hcgCleanF hHBF

/-- Preservation of extended odd girth lower bounds `2m + 1` along `IsAmalgClosure` for `m ≥ 2`. -/
theorem eoddGirth_ge {VP : Type} {P : Picture cg VP} {S : Set (F ↪g G)}
    (h : IsAmalgClosure cg hru r StepSpec VP P S) (hBne : cg.copiesB.Nonempty)
    {m : ℕ} (hm : 2 ≤ m)
    (hGgirth : ((2 * m - 1 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    (hBgirth : ((2 * m + 1 : ℕ) : ℕ∞) ≤ B.eoddGirth)
    (hcgInd : ∀ f ∈ cg.copiesF, IsNInduced f (m - 1))
    (hstepGirth : ∀ {VP₀ : Type} (P₀ : Picture cg VP₀) (g : F ↪g G) (hg : g ∈ cg.copiesF)
      {VH : Type} (H : PartiteGraph F VH) (cong : PartiteConglomerate (P₀.constituentSys g) H),
      StepSpec.pred P₀ g hg H cong →
      (∀ ι ∈ cong.copiesL, IsDistancePreserving ι.toEmbedding) ∧
      H.graph.eoddGirth = (P₀.constituentGraph g).graph.eoddGirth) :
    ((2 * m + 1 : ℕ) : ℕ∞) ≤ P.graph.graph.eoddGirth := by
  induction h with
  | base => exact (pictureZeroFin_eoddGirth hBne).symm ▸ hBgirth
  | step _ g hg _ H cong _ _ _ hstep ih =>
    obtain ⟨hdip, hHgirth_eq⟩ := hstepGirth _ g hg H cong hstep
    have hHgirth : ((2 * m + 1 : ℕ) : ℕ∞) ≤ H.graph.eoddGirth := by
      rw [hHgirth_eq]
      exact ih.trans (eoddGirth_le_eoddGirth_induce _ _)
    exact amalg_eoddGirth_ge _ g hg hru H cong m hm hdip hcgInd hGgirth ih hHgirth

end IsAmalgClosure

/-- Clean Partite Lemma with `n`-inducedness: if every copy in a finite clean
partite `F`-system `(L, ℒ_F)` is `n`-induced in `L`, then the clean partite conglomerate can be
chosen so that every copy in `𝒩_F` is `n`-induced in `N`. -/
theorem exists_clean_partite_conglomerate_nInduced {W V₁ : Type*} [Finite W] [Finite V₁]
    {F : SimpleGraph W} {L : PartiteGraph F V₁} (sys : PartiteFSystem F L)
    (hclean : sys.HasCleanIntersections) (n r : ℕ)
    (hind : ∀ f ∈ sys.copies, IsNInduced f.toEmbedding n) :
    ∃ (V₂ : Type) (_ : Fintype V₂) (N : PartiteGraph F V₂)
      (cong : PartiteConglomerate sys N),
      cong.copiesL.Nonempty ∧
      cong.toWeakConglomerate.IsClean ∧
      PartiteMonoArrow cong r ∧
      (∀ ι ∈ cong.copiesL, IsDistancePreserving ι.toEmbedding) ∧
      N.graph.cliqueNum = L.graph.cliqueNum ∧
      N.graph.eoddGirth = L.graph.eoddGirth ∧
      (∀ f ∈ cong.copiesF, IsNInduced f.toEmbedding n) := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨VG, hVGfin, G, congG, hGne, hGmono, hGdist, hGclq, hGgirth, hGind, hGcleanF,
      hGcleanBF⟩ := exists_hj_conglomerate_fin sys r
    let cg : WeakConglomerate F L.graph G.graph sys.toFSystem.copies := congG.toWeakConglomerate
    have hℬclean : sys.toFSystem.copies.Pairwise fun f₁ f₂ =>
        HasCleanIntersection L.graph (Set.range f₁) (Set.range f₂) :=
      sys.toFSystem_hasCleanIntersections_iff.mpr hclean
    have hℬind : ∀ f ∈ sys.toFSystem.copies, IsNInduced f n := by
      rintro _ ⟨f, hf, rfl⟩; exact hind f hf
    have hcgF : cg.copiesF.Pairwise fun f₁ f₂ =>
        HasCleanIntersection G.graph (Set.range f₁) (Set.range f₂) :=
      congG.toWeakConglomerate_cleanF_iff.mpr (hGcleanF hclean)
    have hcgBF : ∀ j ∈ cg.copiesB, ∀ fs ∈ cg.copiesF,
        (¬ ∃ f ∈ sys.toFSystem.copies, j.comp f = fs) →
        HasCleanIntersection G.graph (Set.range j) (Set.range fs) :=
      congG.toWeakConglomerate_cleanBF_iff.mpr (hGcleanBF hclean)
    have hcgInd : ∀ g ∈ cg.copiesF, IsNInduced g (n - 1) := by
      rintro _ ⟨f, hf, rfl⟩
      exact (hGind n hind f hf).mono (by omega)
    have hcgRu : Set.InjOn (fun g : F ↪g G.graph => Set.range g) cg.copiesF :=
      congG.rangeUnique
    have hcgBne : cg.copiesB.Nonempty := hGne.image _
    have hcgMono : WeakMonoArrow cg r := by
      intro φ
      obtain ⟨ι, hι, hιmono⟩ := hGmono fun ⟨k, hk⟩ => φ ⟨k.toEmbedding, ⟨k, hk, rfl⟩⟩
      refine ⟨ι.toEmbedding, ⟨ι, hι, rfl⟩, ?_⟩
      rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
      exact hιmono f₁ hf₁ f₂ hf₂
    let StepSpec : AmalgStepSpec cg :=
      ⟨fun {VP} P g _ {VH} H cong =>
        (∀ ι ∈ cong.copiesL, IsDistancePreserving ι.toEmbedding) ∧
        (P.IsClean →
          (cong.copiesF.Pairwise fun k₁ k₂ =>
            HasCleanIntersection H.graph (Set.range k₁) (Set.range k₂)) ∧
          (∀ ι ∈ cong.copiesL, ∀ k ∈ cong.copiesF,
            (¬ ∃ c ∈ (P.constituentSys g).copies, ι.compFCopy c = k) →
            HasCleanIntersection H.graph (Set.range ι) (Set.range k))) ∧
        ((∀ f ∈ P.copiesF, IsNInduced f n) →
          ∀ k ∈ cong.copiesF, IsNInduced k.toEmbedding n)⟩
    obtain ⟨VP, P, hclosed⟩ := exists_amalgClosure cg hcgRu r StepSpec fun P g _ => by
      obtain ⟨VH, _, H, cong, hne, hmono, hdip, hclq, _, hindH, hcleanF, hcleanBF⟩ :=
        exists_hj_conglomerate_fin (P.constituentSys g) r
      refine ⟨VH, inferInstance, H, cong, hne, hmono, hclq, ⟨hdip, fun hP => ?_, fun hPi => ?_⟩⟩
      · have hsc := P.constituentSys_hasCleanIntersections g hP
        exact ⟨hcleanF hsc, hcleanBF hsc⟩
      · exact hindH n (P.constituentSys_nInduced g hPi)
    have : Finite VP := hclosed.finite
    have hAllClean : ∀ {VP₀ : Type} {P₀ : Picture cg VP₀} {S₀ : Set (F ↪g G.graph)},
        IsAmalgClosure cg hcgRu r StepSpec VP₀ P₀ S₀ → P₀.IsClean := fun hP₀ =>
      hP₀.isClean_of_weak hℬclean hcgF hcgBF fun {_} _ _ _ {_} _ _ hP hsp => (hsp.2.1 hP).1
    have hPBne : P.copiesB.Nonempty := hclosed.copiesB_nonempty hcgBne
    have hPclean : P.IsClean := hAllClean hclosed
    have hPclq : P.graph.graph.cliqueNum = L.graph.cliqueNum := hclosed.cliqueNum_eq hcgBne
    have hPmono : WeakMonoArrow P.toWeakConglomerate r := hclosed.weakMonoArrow hcgBne hcgMono
    have hPind : ∀ f ∈ P.copiesF, IsNInduced f n :=
      hclosed.nInduced hn2 hℬind hcgInd hcgF fun {_} {_} {_} hP₀ _ _ {_} _ _ hPi hsp =>
        ⟨hsp.1, hsp.2.2 hPi, (hsp.2.1 (hAllClean hP₀)).2⟩
    let N : PartiteGraph F VP :=
      { graph := P.graph.graph
        part := fun v => G.part (P.graph.part v)
        map_adj := fun {_ _} h => G.map_adj (P.graph.map_adj h) }
    let cong : PartiteConglomerate sys N :=
      { copiesF := { f : PartiteFCopy F N | f.toEmbedding ∈ P.copiesF }
        copiesL := { ι : PartiteEmbedding L N | ι.toEmbedding ∈ P.copiesB }
        isInducedSubsystem := fun ι hι f =>
          (P.isInducedSubsystem ι.toEmbedding hι f.toEmbedding).trans
            PartiteFCopy.toEmbedding_injective.mem_set_image }
    have hliftF : ∀ {f : F ↪g P.graph.graph} (hf : f ∈ P.copiesF),
        ∃ f' : PartiteFCopy F N, f' ∈ cong.copiesF ∧ f'.toEmbedding = f := by
      intro f hf
      obtain ⟨k₀, _, hk₀⟩ := P.projF_mem_copies f hf
      refine ⟨⟨f, fun x => ?_⟩, hf, rfl⟩
      change G.part (P.graph.part (f x)) = x
      rw [← P.projF_apply f hf x, ← hk₀]
      exact k₀.part_coe x
    have hliftB : ∀ {j : L.graph ↪g P.graph.graph} (hj : j ∈ P.copiesB),
        ∃ (ι : PartiteEmbedding L N) (ι₀ : PartiteEmbedding L G),
          ι ∈ cong.copiesL ∧ ι₀ ∈ congG.copiesL ∧
            ι.toEmbedding = j ∧ P.projB j hj = ι₀.toEmbedding := by
      intro j hj
      obtain ⟨ι₀, hι₀, hι₀eq⟩ := P.projB_mem_copies j hj
      refine ⟨⟨j, fun v => ?_⟩, ι₀, hj, hι₀, rfl, hι₀eq.symm⟩
      change G.part (P.graph.part (j v)) = L.part v
      rw [← P.projB_apply j hj v, ← hι₀eq]
      exact ι₀.part_coe v
    have hweakEq : cong.toWeakConglomerate = P.toWeakConglomerate := by
      refine weakConglomerate_ext ?_ ?_
      · ext f
        refine ⟨?_, fun hf => ?_⟩
        · rintro ⟨f', hf', rfl⟩; exact hf'
        · obtain ⟨f', hf', rfl⟩ := hliftF hf
          exact ⟨f', hf', rfl⟩
      · ext j
        refine ⟨?_, fun hj => ?_⟩
        · rintro ⟨ι, hι, rfl⟩; exact hι
        · obtain ⟨ι, _, hι, _, rfl, _⟩ := hliftB hj
          exact ⟨ι, hι, rfl⟩
    refine ⟨VP, Fintype.ofFinite VP, N, cong, ?_, hweakEq ▸ hPclean, ?_, ?_, hPclq, ?_,
      fun f hf => hPind f.toEmbedding hf⟩
    · obtain ⟨j₀, hj₀⟩ := hPBne
      obtain ⟨ι, _, hι, _, _, _⟩ := hliftB hj₀
      exact ⟨ι, hι⟩
    · intro φ
      let ψ : P.copiesF → Fin r := fun ⟨f, hf⟩ =>
        let f' := Classical.choose (hliftF hf)
        φ ⟨f', (Classical.choose_spec (hliftF hf)).1⟩
      have hψ_eq : ∀ (f' : PartiteFCopy F N) (hf' : f' ∈ cong.copiesF),
          ψ ⟨f'.toEmbedding, hf'⟩ = φ ⟨f', hf'⟩ := fun f' hf' =>
        congrArg φ (Subtype.ext (PartiteFCopy.toEmbedding_injective
          (Classical.choose_spec (hliftF hf')).2))
      obtain ⟨j, hj, hjmono⟩ := hPmono ψ
      obtain ⟨ι, _, hι, _, rfl, _⟩ := hliftB hj
      refine ⟨ι, hι, fun f₁ hf₁ f₂ hf₂ => ?_⟩
      rw [← hψ_eq _ ((cong.isInducedSubsystem ι hι f₁).mpr hf₁),
        ← hψ_eq _ ((cong.isInducedSubsystem ι hι f₂).mpr hf₂)]
      exact hjmono f₁.toEmbedding ⟨f₁, hf₁, rfl⟩ f₂.toEmbedding ⟨f₂, hf₂, rfl⟩
    · intro ι hι u v
      obtain ⟨ι₀, hι₀, hproj⟩ := P.projB_mem_copies ι.toEmbedding hι
      have hdist0 : G.graph.edist (ι₀ u) (ι₀ v) = L.graph.edist u v := hGdist ι₀ hι₀ u v
      have hle1 : N.graph.edist (ι u) (ι v) ≤ L.graph.edist u v :=
        ι.toEmbedding.toHom.edist_le u v
      have hle2 : G.graph.edist (P.graph.part (ι u)) (P.graph.part (ι v)) ≤
          N.graph.edist (ι u) (ι v) :=
        P.graph.proj.edist_le (ι u) (ι v)
      have hpart_eq : ∀ w : V₁, P.graph.part (ι w) = ι₀ w := fun w => by
        change P.graph.part (ι.toEmbedding w) = ι₀ w
        rw [← P.projB_apply ι.toEmbedding hι w, ← hproj]; rfl
      rw [hpart_eq u, hpart_eq v, hdist0] at hle2
      exact le_antisymm hle1 hle2
    · obtain ⟨j₀, hj₀⟩ := hPBne
      obtain ⟨ι, _, _, _, rfl, _⟩ := hliftB hj₀
      exact le_antisymm ι.toEmbedding.isContained.eoddGirth_le
        (hGgirth ▸ eoddGirth_le_of_hom P.graph.proj)
  · obtain ⟨V₂, hfin, N, cong, hne, hcl, hmono, hdip, hclq, hgirth⟩ :=
      exists_clean_partite_conglomerate sys hclean r
    refine ⟨V₂, hfin, N, cong, hne, hcl, hmono, hdip, hclq, hgirth, fun f _ => ?_⟩
    exact (isNInduced_one f.toEmbedding).mono (by omega)

end CleanPartiteNInduced

/-! ### 4. Conform Ordered Conglomerates -/

section UpsAndFinal

/-- Inductive construction `Υ^{(n)}_r`: for every finite ordered `F`-system
`(B, ℬ_F)` with clean intersections and `n`-induced copies (`n ≥ 1`), and every `r : ℕ`, there
exists a finite clean ordered `(B, ℬ_F)`-conglomerate `(H, ℋ_B, ℋ_F)` with the monochromaticity
arrow, `n`-induced `F`-copies, `ω(H) = ω(B)`, and `og(H) ≥ min(2n + 1, og(B))`. -/
theorem exists_ups_conglomerate {W V₁ : Type*} [Finite W] [LinearOrder W]
    [Finite V₁] [LinearOrder V₁] {F : SimpleGraph W} {B : SimpleGraph V₁}
    (sys : OrderedFSystem F B) (hclean : sys.toFSystem.HasCleanIntersections)
    (n r : ℕ) (hn : 1 ≤ n)
    (hind : ∀ f ∈ sys.copies, IsNInduced f.toGraphEmbedding n) :
    ∃ (V₂ : Type) (_ : Fintype V₂) (_ : LinearOrder V₂) (H : SimpleGraph V₂)
      (cong : OrderedConglomerate F B H sys.copies),
      cong.copiesB.Nonempty ∧
      MonoArrow cong r ∧
      (∀ f ∈ cong.copiesF, IsNInduced f.toGraphEmbedding n) ∧
      H.cliqueNum = B.cliqueNum ∧
      min ((2 * n + 1 : ℕ) : ℕ∞) B.eoddGirth ≤ H.eoddGirth ∧
      IsCleanConglomerate cong := by
  revert hind
  induction n with
  | zero => omega
  | succ k ih =>
    intro hind
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨V₂, hfin, hord, H, cong, hBne, hcl, hmono, hclq⟩ :=
        exists_clean_ordered_conglomerate_warmup sys hclean r
      refine ⟨V₂, hfin, hord, H, cong, hBne, hmono,
        fun f _ => isNInduced_one f.toGraphEmbedding, hclq, ?_, hcl⟩
      exact (min_le_left (3 : ℕ∞) B.eoddGirth).trans H.three_le_eoddGirth
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hn2 : 2 ≤ k + 1 := by omega
      obtain ⟨VG, hVGfin, hVGord, G, congG, hGBne, hGmono, hGind, _, hGgirth, hGclean⟩ :=
        ih hk1 fun f hf => (hind f hf).mono (Nat.le_succ k)
      let cg : WeakConglomerate F B G sys.toFSystem.copies := congG.toWeakConglomerate
      have hℬclean : sys.toFSystem.copies.Pairwise fun f₁ f₂ =>
          HasCleanIntersection B (Set.range f₁) (Set.range f₂) := hclean
      have hℬind : ∀ f ∈ sys.toFSystem.copies, IsNInduced f (k + 1) := by
        rintro _ ⟨f, hf, rfl⟩; exact hind f hf
      have hcgClean : cg.IsClean := congG.isClean_iff.mpr hGclean
      have hcgInd : ∀ g ∈ cg.copiesF, IsNInduced g k := by
        rintro _ ⟨f, hf, rfl⟩; exact hGind f hf
      have hcgRu : Set.InjOn (fun g : F ↪g G => Set.range g) cg.copiesF := congG.rangeUnique
      have hcgBne : cg.copiesB.Nonempty := hGBne.image _
      have hcgMono : WeakMonoArrow cg r := by
        intro φ
        obtain ⟨ι, hι, hιmono⟩ := hGmono fun ⟨f, hf⟩ => φ ⟨f.toGraphEmbedding, ⟨f, hf, rfl⟩⟩
        refine ⟨ι.toGraphEmbedding, ⟨ι, hι, rfl⟩, ?_⟩
        rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
        exact hιmono f₁ hf₁ f₂ hf₂
      let StepSpec : AmalgStepSpec cg :=
        ⟨fun {VP} P g _ {VH} H cong =>
          (∀ ι ∈ cong.copiesL, IsDistancePreserving ι.toEmbedding) ∧
          H.graph.eoddGirth = (P.constituentGraph g).graph.eoddGirth ∧
          (P.IsClean → cong.toWeakConglomerate.IsClean) ∧
          (P.IsClean → (∀ f ∈ P.copiesF, IsNInduced f (k + 1)) →
            ∀ f ∈ cong.copiesF, IsNInduced f.toEmbedding (k + 1))⟩
      obtain ⟨VP, P, hclosed⟩ := exists_amalgClosure cg hcgRu r StepSpec fun P g _ => by
        by_cases hP : P.IsClean
        · by_cases hPi : ∀ f ∈ P.copiesF, IsNInduced f (k + 1)
          · obtain ⟨VH, _, H, cong, hne, hclH, hmonoH, hdipH, hclqH, hgirthH, hindH⟩ :=
              exists_clean_partite_conglomerate_nInduced (P.constituentSys g)
                (P.constituentSys_hasCleanIntersections g hP) (k + 1) r
                (P.constituentSys_nInduced g hPi)
            exact ⟨VH, inferInstance, H, cong, hne, hmonoH, hclqH,
              ⟨hdipH, hgirthH, fun _ => hclH, fun _ _ => hindH⟩⟩
          · obtain ⟨VH, _, H, cong, hne, hclH, hmonoH, hdipH, hclqH, hgirthH⟩ :=
              exists_clean_partite_conglomerate (P.constituentSys g)
                (P.constituentSys_hasCleanIntersections g hP) r
            exact ⟨VH, inferInstance, H, cong, hne, hmonoH, hclqH,
              ⟨hdipH, hgirthH, fun _ => hclH, fun _ hPi' => (hPi hPi').elim⟩⟩
        · obtain ⟨VH, _, H, cong, hne, hmonoH, hdipH, hclqH, hgirthH, _, _, _⟩ :=
            exists_hj_conglomerate_fin (P.constituentSys g) r
          exact ⟨VH, inferInstance, H, cong, hne, hmonoH, hclqH,
            ⟨hdipH, hgirthH, fun hP' => (hP hP').elim, fun hP' _ => (hP hP').elim⟩⟩
      have : Finite VP := hclosed.finite
      have : Fintype VP := Fintype.ofFinite VP
      have hAllClean : ∀ {VP₀ : Type} {P₀ : Picture cg VP₀} {S₀ : Set (F ↪g G)},
          IsAmalgClosure cg hcgRu r StepSpec VP₀ P₀ S₀ → P₀.IsClean := fun hP₀ =>
        hP₀.isClean_of_clean_cong hℬclean fun {_} _ _ _ {_} _ _ hP hsp => hsp.2.2.1 hP
      have hPBne : P.copiesB.Nonempty := hclosed.copiesB_nonempty hcgBne
      have hPclean : P.IsClean := hAllClean hclosed
      have hPclq : P.graph.graph.cliqueNum = B.cliqueNum := hclosed.cliqueNum_eq hcgBne
      have hPmono : WeakMonoArrow P.toWeakConglomerate r := hclosed.weakMonoArrow hcgBne hcgMono
      have hPind : ∀ f ∈ P.copiesF, IsNInduced f (k + 1) :=
        hclosed.nInduced hn2 hℬind hcgInd hcgClean.cleanF
          fun {_} {_} {_} hP₀ _ _ {_} _ cong hPi hsp =>
            ⟨hsp.1, hsp.2.2.2 (hAllClean hP₀) hPi,
              cong.toWeakConglomerate_cleanBF_iff.mp (hsp.2.2.1 (hAllClean hP₀)).cleanBF⟩
      have hPgirth : min ((2 * (k + 1) + 1 : ℕ) : ℕ∞) B.eoddGirth ≤ P.graph.graph.eoddGirth := by
        by_cases hbip : B.IsBipartite
        · have hBtop : B.eoddGirth = ⊤ := B.eoddGirth_eq_top.mpr hbip
          rw [hBtop, min_eq_left le_top]
          have hGg : ((2 * (k + 1) - 1 : ℕ) : ℕ∞) ≤ G.eoddGirth := by
            have heq : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
            rw [heq]
            simpa [hBtop] using hGgirth
          exact hclosed.eoddGirth_ge hcgBne hn2 hGg (hBtop ▸ le_top) hcgInd
            fun {_} _ _ _ {_} _ _ hsp => ⟨hsp.1, hsp.2.1⟩
        · have hBcast : (B.oddGirth : ℕ∞) = B.eoddGirth := B.natCast_oddGirth_eq_eoddGirth hbip
          have hBodd : Odd B.oddGirth := B.odd_oddGirth hbip
          have hB3 : 3 ≤ B.oddGirth := B.three_le_oddGirth hbip
          by_cases hB5 : 5 ≤ B.oddGirth
          · let b : ℕ := (B.oddGirth - 1) / 2
            let m : ℕ := min (k + 1) b
            rcases hBodd with ⟨t, ht⟩
            have hb_eq : 2 * b + 1 = B.oddGirth := by omega
            have hm2 : 2 ≤ m := by omega
            have hGg : ((2 * m - 1 : ℕ) : ℕ∞) ≤ G.eoddGirth := by
              refine le_trans (le_min ?_ ?_) hGgirth
              · exact ENat.natCast_le_natCast.mpr (by omega)
              · rw [← hBcast]; exact ENat.natCast_le_natCast.mpr (by omega)
            have hBg : ((2 * m + 1 : ℕ) : ℕ∞) ≤ B.eoddGirth := by
              rw [← hBcast]; exact ENat.natCast_le_natCast.mpr (by omega)
            have hcgInd_m : ∀ g ∈ cg.copiesF, IsNInduced g (m - 1) :=
              fun g hg => (hcgInd g hg).mono (by omega)
            have hPm := hclosed.eoddGirth_ge hcgBne hm2 hGg hBg hcgInd_m
              fun {_} _ _ _ {_} _ _ hsp => ⟨hsp.1, hsp.2.1⟩
            refine le_trans ?_ hPm
            rw [← hBcast]
            rcases le_total (k + 1) b with h | h
            · exact min_le_of_left_le (ENat.natCast_le_natCast.mpr (by omega))
            · exact min_le_of_right_le (ENat.natCast_le_natCast.mpr (by omega))
          · have hBeq3 : B.oddGirth = 3 := by rcases hBodd with ⟨t, ht⟩; omega
            have hBeodd3 : B.eoddGirth = 3 := by rw [← hBcast, hBeq3]; rfl
            rw [hBeodd3]
            exact (min_le_right _ _).trans P.graph.graph.three_le_eoddGirth
      let eVP : VP ≃ Fin (Fintype.card VP) := Fintype.equivFin VP
      let ordKey : VP → VG ×ₗ Fin (Fintype.card VP) := fun v => toLex (P.graph.part v, eVP v)
      have hordInj : Function.Injective ordKey := fun u v h =>
        eVP.injective (Prod.mk.inj (ofLex.injective h)).2
      let instVPOrd : LinearOrder VP := LinearOrder.lift' ordKey hordInj
      let _ : LinearOrder VP := instVPOrd
      let cong : OrderedConglomerate F B P.graph.graph sys.copies :=
        { copiesF := { f : OrderedIndCopy F P.graph.graph | f.toGraphEmbedding ∈ P.copiesF }
          copiesB := { ι : OrderedIndCopy B P.graph.graph | ι.toGraphEmbedding ∈ P.copiesB }
          isInducedSubsystem := fun ι hι f =>
            (P.isInducedSubsystem ι.toGraphEmbedding hι f.toGraphEmbedding).trans
              OrderedIndCopy.toGraphEmbedding_injective.mem_set_image }
      have hliftF : ∀ {f : F ↪g P.graph.graph} (hf : f ∈ P.copiesF),
          ∃ f' : OrderedIndCopy F P.graph.graph, f' ∈ cong.copiesF ∧ f'.toGraphEmbedding = f := by
        intro f hf
        obtain ⟨f₀, _, hf₀⟩ := P.projF_mem_copies f hf
        refine ⟨⟨f, fun x y hxy => ?_⟩, hf, rfl⟩
        have hpart : P.graph.part (f x) < P.graph.part (f y) := by
          rw [← P.projF_apply f hf x, ← P.projF_apply f hf y, ← hf₀]
          exact f₀.strictMono hxy
        exact Prod.Lex.left _ _ hpart
      have hliftB : ∀ {j : B ↪g P.graph.graph} (hj : j ∈ P.copiesB),
          ∃ ι : OrderedIndCopy B P.graph.graph, ι ∈ cong.copiesB ∧ ι.toGraphEmbedding = j := by
        intro j hj
        obtain ⟨ι₀, _, hι₀⟩ := P.projB_mem_copies j hj
        refine ⟨⟨j, fun u v huv => ?_⟩, hj, rfl⟩
        have hpart : P.graph.part (j u) < P.graph.part (j v) := by
          rw [← P.projB_apply j hj u, ← P.projB_apply j hj v, ← hι₀]
          exact ι₀.strictMono huv
        exact Prod.Lex.left _ _ hpart
      have hweakEq : cong.toWeakConglomerate = P.toWeakConglomerate := by
        refine weakConglomerate_ext ?_ ?_
        · ext f
          refine ⟨?_, fun hf => ?_⟩
          · rintro ⟨f', hf', rfl⟩; exact hf'
          · obtain ⟨f', hf', rfl⟩ := hliftF hf
            exact ⟨f', hf', rfl⟩
        · ext j
          refine ⟨?_, fun hj => ?_⟩
          · rintro ⟨ι, hι, rfl⟩; exact hι
          · obtain ⟨ι, hι, rfl⟩ := hliftB hj
            exact ⟨ι, hι, rfl⟩
      refine ⟨VP, inferInstance, instVPOrd, P.graph.graph, cong, ?_, ?_,
        fun f hf => hPind f.toGraphEmbedding hf, hPclq, hPgirth, ?_⟩
      · obtain ⟨j₀, hj₀⟩ := hPBne
        obtain ⟨ι, hι, _⟩ := hliftB hj₀
        exact ⟨ι, hι⟩
      · intro φ
        let ψ : P.copiesF → Fin r := fun ⟨f, hf⟩ =>
          let f' := Classical.choose (hliftF hf)
          φ ⟨f', (Classical.choose_spec (hliftF hf)).1⟩
        have hψ_eq : ∀ (f' : OrderedIndCopy F P.graph.graph) (hf' : f' ∈ cong.copiesF),
            ψ ⟨f'.toGraphEmbedding, hf'⟩ = φ ⟨f', hf'⟩ := fun f' hf' =>
          congrArg φ (Subtype.ext (OrderedIndCopy.toGraphEmbedding_injective
            (Classical.choose_spec (hliftF hf')).2))
        obtain ⟨j, hj, hjmono⟩ := hPmono ψ
        obtain ⟨ι, hι, rfl⟩ := hliftB hj
        refine ⟨ι, hι, fun f₁ hf₁ f₂ hf₂ => ?_⟩
        rw [← hψ_eq _ ((cong.isInducedSubsystem ι hι f₁).mpr hf₁),
          ← hψ_eq _ ((cong.isInducedSubsystem ι hι f₂).mpr hf₂)]
        exact hjmono f₁.toGraphEmbedding ⟨f₁, hf₁, rfl⟩ f₂.toGraphEmbedding ⟨f₂, hf₂, rfl⟩
      · rw [← cong.isClean_iff, hweakEq]
        exact hPclean

/-- Main conform ordered conglomerate proposition: for every finite ordered
`n`-conform `F`-system `(B, ℬ_F)` with `n ≥ 1` and every `r : ℕ`, there exists a finite clean
ordered `(B, ℬ_F)`-conglomerate `(H, ℋ_B, ℋ_F)` satisfying `ℋ_B ⟶ (B, ℬ_F)^F_r` such that
`(H, ℋ_F)` is an `n`-conform `F`-system. -/
theorem exists_conform_ordered_conglomerate {W V₁ : Type*} [Finite W] [LinearOrder W]
    [Finite V₁] [LinearOrder V₁] {F : SimpleGraph W} {B : SimpleGraph V₁}
    (sys : OrderedFSystem F B) (n r : ℕ) (hn : 1 ≤ n)
    (hconf : IsConform F B sys.copies n) :
    ∃ (V₂ : Type) (_ : Fintype V₂) (_ : LinearOrder V₂) (H : SimpleGraph V₂)
      (cong : OrderedConglomerate F B H sys.copies),
      cong.copiesB.Nonempty ∧
      MonoArrow cong r ∧
      IsConform F H cong.copiesF n ∧
      IsCleanConglomerate cong := by
  have hclean : sys.toFSystem.HasCleanIntersections :=
    sys.toFSystem_hasCleanIntersections_iff.mpr hconf.clean
  obtain ⟨V₂, hfin, hord, H, cong, hBne, hmono, hHind, hHclq, hHgirth, hHclean⟩ :=
    exists_ups_conglomerate sys hclean n r hn hconf.nInduced
  refine ⟨V₂, hfin, hord, H, cong, hBne, hmono, ?_, hHclean⟩
  refine ⟨hHclean.cleanF, hHclq.trans hconf.cliqueNum_eq, ?_, hHind⟩
  exact (le_min (min_le_right _ _) hconf.eoddGirth_ge).trans hHgirth

end UpsAndFinal

end Papers.arxiv_2606_16955
