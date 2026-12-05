module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39269.Defs
import Mathlib.Data.List.Infix
import Mathlib.Data.Finset.Card

/-!
# Basic Characterisations of Implementability and Representability

This module formalizes the foundational characterisations of SND implementability and R-SND
representability via the dispatch-node graph $D_S$ from `sections/snd.tex` and
`sections/ddd-algo.tex`, under standard Lean axioms only.

## Main declarations

- `SNDSolution.IsImplementableWith.mem_dispatchInterval`: every dispatch time of an implementable
  solution lies in $I_k(a)$.
- `SNDSolution.IsImplementable.isRepresentable`, `SNDSolution.isRepresentable_full_iff`:
  R-SND is a relaxation of SND and is tight for the full discretisation.
- `SNDSolution.inNeighborSet_dispatchGraph_origin`,
  `SNDSolution.inNeighborSet_dispatchGraph_of_ne_origin`,
  `SNDSolution.outNeighborSet_dispatchGraph_dest`,
  `SNDSolution.outNeighborSet_dispatchGraph_of_ne_dest`: in- and out-neighbourhoods in $D_S$.
- `SNDSolution.isImplementable_iff_no_tooLong`: $S$ is implementable iff $D_S$ has no too-long
  path.
- `SNDInstance.IsEliminated.of_infix`, `SNDInstance.IsEliminated.of_extension`: extensions of
  eliminated walks remain eliminated.
- `SNDSolution.exists_minimalTooLong_subwalk`, `SNDSolution.isImplementable_iff_no_minimalTooLong`:
  implementability via minimal too-long paths.
- `SNDSolution.IsRepresentable.hasValidArcs`, `SNDSolution.IsRepresentable.no_relaxedTooLong`,
  `SNDSolution.isRepresentable_iff_hasValidArcs_and_no_relaxedTooLong`,
  `SNDSolution.isRepresentable_iff_no_relaxedTooLong_of_hasValidArcs`:
  forward direction and sharp repair of the $\mathcal{T}$-representability characterisation.
- `SNDInstance.isEliminated_of_isRelaxedTooLong`: every $\mathcal{T}$-relaxed too-long walk is
  eliminated by $\mathcal{T}$.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

universe u v

/-! ### Private Walk Helpers -/

section WalkHelpers

variable {V : Type u}

private lemma exists_walk_split_of_mem_walkArcPairs {D : Digraph V} {a b x y : V}
    (p : ArrowWalk D.AdjHom a b) (h : (x, y) ∈ walkArcPairs p) :
    ∃ (p₁ : ArrowWalk D.AdjHom a x) (e : D.AdjHom x y) (p₂ : ArrowWalk D.AdjHom y b),
      p = p₁.comp (((ArrowWalk.nil x).cons e).comp p₂) := by
  let : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil => simp at h
  | cons q e' ih =>
    change (x, y) ∈ walkArcPairs (ArrowWalk.cons q e') at h
    rw [walkArcPairs_cons, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨p₁, e, p₂, hq⟩ := ih h
      exact ⟨p₁, e, ArrowWalk.cons p₂ e', by change ArrowWalk.cons q e' = _; rw [hq]; rfl⟩
    · cases h
      refine ⟨q, e', ArrowWalk.nil _, ?_⟩
      change ArrowWalk.cons q e' = q.comp (((ArrowWalk.nil _).cons e').comp (ArrowWalk.nil _))
      simp [Quiver.Path.comp_nil]

private lemma not_mem_walkArcPairs_source {D : Digraph V} {a b : V}
    {p : ArrowWalk D.AdjHom a b} (hp : p.IsPath) (x : V) :
    (x, a) ∉ walkArcPairs p := by
  let : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil => simp
  | cons q e ih =>
    intro h
    change (x, a) ∈ walkArcPairs (ArrowWalk.cons q e) at h
    rw [walkArcPairs_cons, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact ih (ArrowWalk.IsPath.of_cons hp) h
    · cases h
      have hmem : a ∈ ArrowWalk.vertices (Q := D.AdjHom) q := by
        rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.mem_cons_self
      exact ArrowWalk.IsPath.target_notMem_vertices_of_cons hp hmem

private lemma not_mem_walkArcPairs_target {D : Digraph V} {a b : V}
    {p : ArrowWalk D.AdjHom a b} (hp : p.IsPath) (y : V) :
    (b, y) ∉ walkArcPairs p := by
  let : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil => simp
  | cons q e _ =>
    intro h
    change (_, y) ∈ walkArcPairs (ArrowWalk.cons q e) at h
    rw [walkArcPairs_cons, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact ArrowWalk.IsPath.target_notMem_vertices_of_cons hp
        (mem_vertices_of_mem_walkArcPairs h).1
    · cases h
      exact ArrowWalk.IsPath.target_notMem_vertices_of_cons hp
        (List.mem_of_getLast? (ArrowWalk.vertices_getLast? (Q := D.AdjHom) q))

private lemma existsUnique_pred_of_mem_vertices {D : Digraph V} {a b : V}
    {p : ArrowWalk D.AdjHom a b} (hp : p.IsPath) {v : V}
    (hv : v ∈ p.vertices) (hne : v ≠ a) :
    ∃! x : V, (x, v) ∈ walkArcPairs p := by
  let : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil =>
    change v ∈ (ArrowWalk.nil (Q := D.AdjHom) a).vertices at hv
    simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hv
    exact absurd hv hne
  | cons q e ih =>
    rename_i t z
    change v ∈ (ArrowWalk.cons q e).vertices at hv
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
    have hq : ArrowWalk.IsPath (Q := D.AdjHom) q := ArrowWalk.IsPath.of_cons hp
    have hz : z ∉ ArrowWalk.vertices (Q := D.AdjHom) q :=
      ArrowWalk.IsPath.target_notMem_vertices_of_cons hp
    rcases hv with hv | rfl
    · obtain ⟨x, hx, huniq⟩ := ih hq hv
      refine ⟨x, ?_, fun w hw => ?_⟩
      · change (x, v) ∈ walkArcPairs (ArrowWalk.cons q e)
        rw [walkArcPairs_cons, List.mem_append]; exact Or.inl hx
      · change (w, v) ∈ walkArcPairs (ArrowWalk.cons q e) at hw
        rw [walkArcPairs_cons, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | hw
        · exact huniq w hw
        · exact absurd (Prod.mk.inj hw).2 (fun h => hz (h ▸ hv))
    · refine ⟨t, ?_, fun w hw => ?_⟩
      · change (t, v) ∈ walkArcPairs (ArrowWalk.cons q e)
        rw [walkArcPairs_cons, List.mem_append, List.mem_singleton]; exact Or.inr rfl
      · change (w, v) ∈ walkArcPairs (ArrowWalk.cons q e) at hw
        rw [walkArcPairs_cons, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | hw
        · exact absurd (mem_vertices_of_mem_walkArcPairs hw).2 hz
        · exact (Prod.mk.inj hw).1

private lemma existsUnique_succ_of_mem_vertices {D : Digraph V} {a b : V}
    {p : ArrowWalk D.AdjHom a b} (hp : p.IsPath) {v : V}
    (hv : v ∈ p.vertices) (hne : v ≠ b) :
    ∃! y : V, (v, y) ∈ walkArcPairs p := by
  let : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil =>
    change v ∈ (ArrowWalk.nil (Q := D.AdjHom) a).vertices at hv
    simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hv
    exact absurd hv hne
  | cons q e ih =>
    rename_i t z
    change v ∈ (ArrowWalk.cons q e).vertices at hv
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
    have hq : ArrowWalk.IsPath (Q := D.AdjHom) q := ArrowWalk.IsPath.of_cons hp
    rcases hv with hv | rfl
    · by_cases hvt : v = t
      · subst hvt
        refine ⟨z, ?_, fun w hw => ?_⟩
        · change (v, z) ∈ walkArcPairs (ArrowWalk.cons q e)
          rw [walkArcPairs_cons, List.mem_append, List.mem_singleton]; exact Or.inr rfl
        · change (v, w) ∈ walkArcPairs (ArrowWalk.cons q e) at hw
          rw [walkArcPairs_cons, List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | hw
          · exact absurd hw (not_mem_walkArcPairs_target hq w)
          · exact (Prod.mk.inj hw).2
      · obtain ⟨y, hy, huniq⟩ := ih hq hv hvt
        refine ⟨y, ?_, fun w hw => ?_⟩
        · change (v, y) ∈ walkArcPairs (ArrowWalk.cons q e)
          rw [walkArcPairs_cons, List.mem_append]; exact Or.inl hy
        · change (v, w) ∈ walkArcPairs (ArrowWalk.cons q e) at hw
          rw [walkArcPairs_cons, List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | hw
          · exact huniq w hw
          · exact absurd (Prod.mk.inj hw).1 hvt
    · exact absurd rfl hne

private lemma walk_vertices_infix_comp {D : Digraph V} {s a b t : V}
    (p₁ : ArrowWalk D.AdjHom s a) (W : ArrowWalk D.AdjHom a b)
    (p₂ : ArrowWalk D.AdjHom b t) :
    W.vertices <:+: ((p₁.comp W).comp p₂).vertices := by
  refine ⟨p₁.vertices.dropLast, p₂.vertices.tail, ?_⟩
  have hWne : W.vertices ≠ [] := by
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.cons_ne_nil _ _
  have hWlast : W.vertices.dropLast ++ [b] = W.vertices :=
    List.dropLast_append_getLast? b (Option.mem_def.mpr (ArrowWalk.vertices_getLast? W))
  have hp2 : p₂.vertices = b :: p₂.vertices.tail := by
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; rfl
  rw [ArrowWalk.vertices_comp, ArrowWalk.vertices_comp,
    List.dropLast_append_of_ne_nil hWne, hp2]
  change p₁.vertices.dropLast ++ W.vertices ++ p₂.vertices.tail =
    p₁.vertices.dropLast ++ W.vertices.dropLast ++ (b :: p₂.vertices.tail)
  simp only [List.append_assoc]
  congr 1
  conv_lhs => rw [← hWlast]
  rw [List.append_assoc, List.singleton_append]

end WalkHelpers

/-! ### Main Results for General SND Instances -/

section GeneralResults

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

/-! ### 1. Dispatch Intervals of Implementable Solutions (`sections/snd.tex`) -/

namespace SNDSolution

private lemma cons_src_mem_dispatchVertices {I : SNDInstance V K} {S : SNDSolution I}
    {c : Consolidation V K} (hc : c ∈ S.consolidations) {k : K} (hk : k ∈ c.commodities) :
    (c.src, k) ∈ S.dispatchVertices := by
  rw [mem_dispatchVertices_iff]
  exact (mem_vertices_of_mem_walkArcPairs (S.mem_path_of_cons c hc k hk)).1

private lemma cons_dst_mem_dispatchVertices {I : SNDInstance V K} {S : SNDSolution I}
    {c : Consolidation V K} (hc : c ∈ S.consolidations) {k : K} (hk : k ∈ c.commodities) :
    (c.dst, k) ∈ S.dispatchVertices := by
  rw [mem_dispatchVertices_iff]
  exact (mem_vertices_of_mem_walkArcPairs (S.mem_path_of_cons c hc k hk)).2

private lemma lower_bound_along_prefix {I : SNDInstance V K} {S : SNDSolution I}
    {t : Consolidation V K → ℕ} (ht : S.IsImplementableWith t) {k : K} :
    ∀ {x : V} (p : ArrowWalk I.network.AdjHom (I.origin k) x),
      (∀ pair ∈ walkArcPairs p, pair ∈ walkArcPairs (S.path k)) →
      ∀ c ∈ S.consolidations, k ∈ c.commodities → c.src = x →
      I.release k + I.netWalkDuration p ≤ t c := by
  let : Quiver V := ⟨I.network.AdjHom⟩
  rw [isImplementableWith_def] at ht
  intro x p
  induction p with
  | nil =>
    intro _ c hc hk hsrc
    rw [SNDInstance.netWalkDuration_nil, Nat.add_zero]
    exact ht.1 c hc k hk hsrc
  | cons q e ih =>
    rename_i y z
    intro hsub c hc hk hsrc
    have hyz : (y, z) ∈ walkArcPairs (S.path k) := hsub (y, z) (by
      change (y, z) ∈ walkArcPairs (ArrowWalk.cons q e)
      rw [walkArcPairs_cons, List.mem_append, List.mem_singleton]; exact Or.inr rfl)
    have hqsub : ∀ pair ∈ walkArcPairs q, pair ∈ walkArcPairs (S.path k) := fun pair hp =>
      hsub pair (by
        change pair ∈ walkArcPairs (ArrowWalk.cons q e)
        rw [walkArcPairs_cons, List.mem_append]; exact Or.inl hp)
    let c' := S.consolidationOf k y z hyz
    obtain ⟨hc', hc'src, hc'dst, hk'⟩ := S.consolidationOf_spec k y z hyz
    have h1 := ih hqsub c' hc' hk' hc'src
    have h2 := ht.2.1 c' hc' c hc k hk' hk (hc'dst.trans hsrc.symm)
    rw [hc'src, hc'dst] at h2
    change I.release k + I.netWalkDuration (ArrowWalk.cons q e) ≤ t c
    rw [SNDInstance.netWalkDuration_cons]
    omega

private lemma upper_bound_along_suffix {I : SNDInstance V K} {S : SNDSolution I}
    {t : Consolidation V K → ℕ} (ht : S.IsImplementableWith t) {k : K} {x : V} :
    ∀ {y : V} (p : ArrowWalk I.network.AdjHom x y),
      (∀ pair ∈ walkArcPairs p, pair ∈ walkArcPairs (S.path k)) →
      ∀ c ∈ S.consolidations, k ∈ c.commodities → c.dst = x →
      ∃ c' ∈ S.consolidations, k ∈ c'.commodities ∧ c'.dst = y ∧
        t c + I.travelTime c.src c.dst + I.netWalkDuration p ≤
          t c' + I.travelTime c'.src c'.dst := by
  let : Quiver V := ⟨I.network.AdjHom⟩
  rw [isImplementableWith_def] at ht
  intro y p
  induction p with
  | nil => intro _ c hc hk hdst; exact ⟨c, hc, hk, hdst, by simp⟩
  | cons q e ih =>
    rename_i w z
    intro hsub c hc hk hdst
    have hwz : (w, z) ∈ walkArcPairs (S.path k) := hsub (w, z) (by
      change (w, z) ∈ walkArcPairs (ArrowWalk.cons q e)
      rw [walkArcPairs_cons, List.mem_append, List.mem_singleton]; exact Or.inr rfl)
    have hqsub : ∀ pair ∈ walkArcPairs q, pair ∈ walkArcPairs (S.path k) := fun pair hp =>
      hsub pair (by
        change pair ∈ walkArcPairs (ArrowWalk.cons q e)
        rw [walkArcPairs_cons, List.mem_append]; exact Or.inl hp)
    obtain ⟨c₁, hc₁, hk₁, hc₁dst, hle₁⟩ := ih hqsub c hc hk hdst
    let c₂ := S.consolidationOf k w z hwz
    obtain ⟨hc₂, hc₂src, hc₂dst, hk₂⟩ := S.consolidationOf_spec k w z hwz
    have hlink := ht.2.1 c₁ hc₁ c₂ hc₂ k hk₁ hk₂ (hc₁dst.trans hc₂src.symm)
    refine ⟨c₂, hc₂, hk₂, hc₂dst, ?_⟩
    change t c + I.travelTime c.src c.dst + I.netWalkDuration (ArrowWalk.cons q e) ≤
      t c₂ + I.travelTime c₂.src c₂.dst
    rw [SNDInstance.netWalkDuration_cons, hc₂src, hc₂dst]
    omega

/-- Observation `intervals-implementable-dt`: every dispatch time in an implementable solution
lies in the feasible dispatch interval $I_k(a)$ for all $k \in \kappa$. -/
theorem IsImplementableWith.mem_dispatchInterval {I : SNDInstance V K} {S : SNDSolution I}
    {t : Consolidation V K → ℕ} (ht : S.IsImplementableWith t)
    {c : Consolidation V K} (hc : c ∈ S.consolidations)
    {k : K} (hk : k ∈ c.commodities) :
    t c ∈ I.dispatchInterval k c.src c.dst := by
  have hmem := S.mem_path_of_cons c hc k hk
  obtain ⟨p₁, e, p₂, hpath⟩ := exists_walk_split_of_mem_walkArcPairs (S.path k) hmem
  have hp₁sub : ∀ pair ∈ walkArcPairs p₁, pair ∈ walkArcPairs (S.path k) := fun pair hp => by
    rw [hpath, walkArcPairs_comp]; exact List.mem_append_left _ hp
  have hp₂sub : ∀ pair ∈ walkArcPairs p₂, pair ∈ walkArcPairs (S.path k) := fun pair hp => by
    rw [hpath, walkArcPairs_comp, walkArcPairs_comp]
    exact List.mem_append_right _ (List.mem_append_right _ hp)
  have hlow := lower_bound_along_prefix ht p₁ hp₁sub c hc hk rfl
  have hd₁ := I.dist_le_netWalkDuration p₁
  obtain ⟨c', hc', hk', hc'dst, hup⟩ := upper_bound_along_suffix ht p₂ hp₂sub c hc hk rfl
  have hd₂ := I.dist_le_netWalkDuration p₂
  have hdead : t c' + I.travelTime c'.src c'.dst ≤ I.deadline k := by
    rw [isImplementableWith_def] at ht; exact ht.2.2 c' hc' k hk' hc'dst
  rw [SNDInstance.mem_dispatchInterval_iff, I.edt_def, I.ldt_def]
  omega

/-- Every dispatch time in an implementable solution is strictly below the time horizon $H$. -/
theorem IsImplementableWith.lt_horizon {I : SNDInstance V K} {S : SNDSolution I}
    {t : Consolidation V K → ℕ} (ht : S.IsImplementableWith t)
    {c : Consolidation V K} (hc : c ∈ S.consolidations) :
    t c < I.horizon := by
  obtain ⟨k, hk⟩ := S.cons_nonempty c hc
  have hmem := (SNDInstance.mem_dispatchInterval_iff _ _ _ _ _).mp (ht.mem_dispatchInterval hc hk)
  have hlt := I.ldt_lt_horizon k c.dst
  omega

/-- Every implementable solution traverses only arcs with nonempty dispatch intervals. -/
theorem IsImplementable.hasValidArcs {I : SNDInstance V K} {S : SNDSolution I}
    (h : S.IsImplementable) : S.HasValidArcs := by
  rw [isImplementable_iff] at h
  obtain ⟨t, ht⟩ := h
  rw [hasValidArcs_iff]
  exact fun c hc k hk => (I.dispatchInterval_nonempty_iff k c.src c.dst).mp
    ⟨t c, ht.mem_dispatchInterval hc hk⟩

/-! ### 2. R-SND Relaxation and Tightness -/

/-- R-SND is a relaxation of SND: every implementable solution is $\mathcal{T}$-representable
for every time discretisation $\mathcal{T}$. -/
theorem IsImplementable.isRepresentable {I : SNDInstance V K} {S : SNDSolution I}
    (h : S.IsImplementable) (T : TimeDiscretisation I) : S.IsRepresentable T := by
  classical
  rw [isImplementable_iff] at h
  obtain ⟨t, ht⟩ := h
  rw [isRepresentable_iff]
  refine ⟨fun c =>
    if hc : c ∈ S.consolidations then
      (T.roundDown c.src c.dst (t c), T.intervalUpper c.src c.dst (t c) (ht.lt_horizon hc))
    else (0, 0), ?_⟩
  rw [isRepresentableWith_def]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [hc, ↓reduceDIte]
    exact (T.isInterval_roundDown_intervalUpper c.src c.dst (ht.lt_horizon hc)).1
  · intro c hc k hk
    simp only [hc, ↓reduceDIte]
    have hI := T.isInterval_roundDown_intervalUpper c.src c.dst (ht.lt_horizon hc)
    exact ⟨t c, ht.mem_dispatchInterval hc hk, hI.2.1, hI.2.2⟩
  · intro c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst
    simp only [hc₁, hc₂, ↓reduceDIte]
    have hI₁ := T.isInterval_roundDown_intervalUpper c₁.src c₁.dst (ht.lt_horizon hc₁)
    have hI₂ := T.isInterval_roundDown_intervalUpper c₂.src c₂.dst (ht.lt_horizon hc₂)
    rw [isImplementableWith_def] at ht
    have hlink := ht.2.1 c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst
    omega

/-- For the full discretisation, R-SND is tight: $\mathcal{T}$-representability coincides with
implementability. -/
theorem isRepresentable_full_iff {I : SNDInstance V K} (S : SNDSolution I) :
    S.IsRepresentable (TimeDiscretisation.full I) ↔ S.IsImplementable := by
  constructor
  · intro hrep0
    rw [isRepresentable_iff] at hrep0
    obtain ⟨h, hrep⟩ := hrep0
    rw [isRepresentableWith_def] at hrep
    obtain ⟨hInt, hMem, hLink⟩ := hrep
    rw [isImplementable_iff]
    refine ⟨fun c => (h c).1, ?_⟩
    rw [isImplementableWith_def]
    have hlen : ∀ c ∈ S.consolidations, (h c).2 = (h c).1 + 1 := fun c hc =>
      (TimeDiscretisation.isInterval_full_iff.mp (hInt c hc)).1
    have hmem' : ∀ c ∈ S.consolidations, ∀ k ∈ c.commodities,
        (h c).1 ∈ I.dispatchInterval k c.src c.dst := by
      intro c hc k hk
      obtain ⟨t, ht, hlo, hhi⟩ := hMem c hc k hk
      have h2 := hlen c hc
      have hteq : t = (h c).1 := by omega
      rwa [← hteq]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc k hk hsrc
      have hm := hmem' c hc k hk
      rw [SNDInstance.mem_dispatchInterval_iff, hsrc, SNDInstance.edt_origin] at hm
      exact hm.1
    · intro c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst
      have hl := hLink c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst
      have h2 := hlen c₂ hc₂
      omega
    · intro c hc k hk hdst
      have hm := hmem' c hc k hk
      rw [SNDInstance.mem_dispatchInterval_iff, hdst, SNDInstance.ldt_dest] at hm
      rw [hdst]
      omega
  · exact fun h => h.isRepresentable (TimeDiscretisation.full I)

/-! ### 3. Neighbourhoods in the Dispatch-Node Graph -/

/-- Exact in-neighbourhood of `(v, k)` in $D_S$ along a known incoming arc `(v', v) ∈ P_k`. -/
theorem inNeighborSet_dispatchGraph_eq {I : SNDInstance V K} (S : SNDSolution I)
    {v' v : V} {k : K} (h : (v', v) ∈ walkArcPairs (S.path k)) :
    S.dispatchGraph.inNeighborSet (v, k) =
      {(v', k') | k' ∈ (S.consolidationOf k v' v h).commodities} := by
  ext ⟨w, k'⟩
  rw [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, dispatchGraph_adj_iff]
  constructor
  · rintro ⟨c, hc, hsrc, hdst, hk', hk⟩
    have hwv : (w, v) ∈ walkArcPairs (S.path k) := by
      have hp := S.mem_path_of_cons c hc k hk; rwa [hsrc, hdst] at hp
    have hvne : v ≠ I.origin k := fun heq =>
      not_mem_walkArcPairs_source (S.path_isPath k) v' (heq ▸ h)
    obtain ⟨_, -, huniq⟩ := existsUnique_pred_of_mem_vertices (S.path_isPath k)
      (mem_vertices_of_mem_walkArcPairs h).2 hvne
    have hweq : w = v' := (huniq w hwv).trans (huniq v' h).symm
    have hceq := S.consolidationOf_eq h hc (hsrc.trans hweq) hdst hk
    exact ⟨k', hceq ▸ hk', Prod.ext hweq.symm rfl⟩
  · rintro ⟨k'', hk'', heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hc, hsrc, hdst, hk⟩ := S.consolidationOf_spec k v' v h
    exact ⟨S.consolidationOf k v' v h, hc, hsrc, hdst, hk'', hk⟩

/-- Exact out-neighbourhood of `(v, k)` in $D_S$ along a known outgoing arc `(v, v') ∈ P_k`. -/
theorem outNeighborSet_dispatchGraph_eq {I : SNDInstance V K} (S : SNDSolution I)
    {v v' : V} {k : K} (h : (v, v') ∈ walkArcPairs (S.path k)) :
    S.dispatchGraph.outNeighborSet (v, k) =
      {(v', k') | k' ∈ (S.consolidationOf k v v' h).commodities} := by
  ext ⟨w, k'⟩
  rw [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, dispatchGraph_adj_iff]
  constructor
  · rintro ⟨c, hc, hsrc, hdst, hk, hk'⟩
    have hvw : (v, w) ∈ walkArcPairs (S.path k) := by
      have hp := S.mem_path_of_cons c hc k hk; rwa [hsrc, hdst] at hp
    have hvne : v ≠ I.dest k := fun heq =>
      not_mem_walkArcPairs_target (S.path_isPath k) v' (heq ▸ h)
    obtain ⟨_, -, huniq⟩ := existsUnique_succ_of_mem_vertices (S.path_isPath k)
      (mem_vertices_of_mem_walkArcPairs h).1 hvne
    have hweq : w = v' := (huniq w hvw).trans (huniq v' h).symm
    have hceq := S.consolidationOf_eq h hc hsrc (hdst.trans hweq) hk
    exact ⟨k', hceq ▸ hk', Prod.ext hweq.symm rfl⟩
  · rintro ⟨k'', hk'', heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hc, hsrc, hdst, hk⟩ := S.consolidationOf_spec k v v' h
    exact ⟨S.consolidationOf k v v' h, hc, hsrc, hdst, hk, hk''⟩

/-- Observation `ndg-in-out` (in-neighbourhood for non-origins): if `(v, k) ∈ V(D_S)` with
`v ≠ o_k`, then `v` has a unique predecessor `v'` on `P_k` and
`N⁻(v, k) = {(v', k') | k' ∈ κ(c(v'v, k))}`. -/
theorem inNeighborSet_dispatchGraph_of_ne_origin {I : SNDInstance V K} (S : SNDSolution I)
    {v : V} {k : K} (hu : (v, k) ∈ S.dispatchVertices) (hne : v ≠ I.origin k) :
    ∃! v' : V, ∃ h : (v', v) ∈ walkArcPairs (S.path k),
      S.dispatchGraph.inNeighborSet (v, k) =
        {(v', k') | k' ∈ (S.consolidationOf k v' v h).commodities} := by
  obtain ⟨v', hv', huniq⟩ :=
    existsUnique_pred_of_mem_vertices (S.path_isPath k) ((mem_dispatchVertices_iff _ _).mp hu) hne
  exact ⟨v', ⟨hv', S.inNeighborSet_dispatchGraph_eq hv'⟩, fun w ⟨hw, _⟩ => huniq w hw⟩

/-- Observation `ndg-in-out` (in-neighbourhood at origins): a vertex `u ∈ V(D_S)` has empty
in-neighbourhood iff `u.1 = o_{u.2}`. -/
theorem inNeighborSet_dispatchGraph_origin {I : SNDInstance V K} (S : SNDSolution I)
    {u : V × K} (hu : u ∈ S.dispatchVertices) :
    S.dispatchGraph.inNeighborSet u = ∅ ↔ u.1 = I.origin u.2 := by
  constructor
  · intro hemp
    by_contra hne
    obtain ⟨v', ⟨hv', heq⟩, -⟩ := S.inNeighborSet_dispatchGraph_of_ne_origin hu hne
    have hk := (S.consolidationOf_spec u.2 v' u.1 hv').2.2.2
    have hmem : (v', u.2) ∈ S.dispatchGraph.inNeighborSet u := by
      rw [heq]; exact ⟨u.2, hk, rfl⟩
    rw [hemp] at hmem; exact hmem
  · intro horig
    ext ⟨w, k'⟩
    simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, dispatchGraph_adj_iff,
      Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro c hc hsrc hdst _ hk
    have hp := S.mem_path_of_cons c hc u.2 hk
    rw [hsrc, hdst, horig] at hp
    exact not_mem_walkArcPairs_source (S.path_isPath u.2) w hp

/-- Observation `ndg-in-out` (out-neighbourhood for non-destinations): if `(v, k) ∈ V(D_S)` with
`v ≠ d_k`, then `v` has a unique successor `v'` on `P_k` and
`N⁺(v, k) = {(v', k') | k' ∈ κ(c(vv', k))}`. -/
theorem outNeighborSet_dispatchGraph_of_ne_dest {I : SNDInstance V K} (S : SNDSolution I)
    {v : V} {k : K} (hu : (v, k) ∈ S.dispatchVertices) (hne : v ≠ I.dest k) :
    ∃! v' : V, ∃ h : (v, v') ∈ walkArcPairs (S.path k),
      S.dispatchGraph.outNeighborSet (v, k) =
        {(v', k') | k' ∈ (S.consolidationOf k v v' h).commodities} := by
  obtain ⟨v', hv', huniq⟩ :=
    existsUnique_succ_of_mem_vertices (S.path_isPath k) ((mem_dispatchVertices_iff _ _).mp hu) hne
  exact ⟨v', ⟨hv', S.outNeighborSet_dispatchGraph_eq hv'⟩, fun w ⟨hw, _⟩ => huniq w hw⟩

/-- Observation `ndg-in-out` (out-neighbourhood at destinations): a vertex `u ∈ V(D_S)` has empty
out-neighbourhood iff `u.1 = d_{u.2}`. -/
theorem outNeighborSet_dispatchGraph_dest {I : SNDInstance V K} (S : SNDSolution I)
    {u : V × K} (hu : u ∈ S.dispatchVertices) :
    S.dispatchGraph.outNeighborSet u = ∅ ↔ u.1 = I.dest u.2 := by
  constructor
  · intro hemp
    by_contra hne
    obtain ⟨v', ⟨hv', heq⟩, -⟩ := S.outNeighborSet_dispatchGraph_of_ne_dest hu hne
    have hk := (S.consolidationOf_spec u.2 u.1 v' hv').2.2.2
    have hmem : (v', u.2) ∈ S.dispatchGraph.outNeighborSet u := by
      rw [heq]; exact ⟨u.2, hk, rfl⟩
    rw [hemp] at hmem; exact hmem
  · intro hdest
    ext ⟨w, k'⟩
    simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, dispatchGraph_adj_iff,
      Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro c hc hsrc hdst hk _
    have hp := S.mem_path_of_cons c hc u.2 hk
    rw [hsrc, hdst, hdest] at hp
    exact not_mem_walkArcPairs_target (S.path_isPath u.2) w hp

/-! ### 4. Characterisation of Implementability -/

private lemma edt_le_ldt_of_hasValidArcs {I : SNDInstance V K} {S : SNDSolution I}
    (hValid : S.HasValidArcs) {u : V × K} (hu : u ∈ S.dispatchVertices) :
    (I.edt u.2 u.1 : ℤ) ≤ I.ldt u.2 u.1 := by
  rw [hasValidArcs_iff] at hValid
  by_cases hdest : u.1 = I.dest u.2
  · have hne : u.1 ≠ I.origin u.2 := fun h => I.origin_ne_dest u.2 (h.symm.trans hdest)
    obtain ⟨v', hv', -⟩ := existsUnique_pred_of_mem_vertices (S.path_isPath u.2)
      ((mem_dispatchVertices_iff _ _).mp hu) hne
    obtain ⟨hc, hsrc, hdst, hk⟩ := S.consolidationOf_spec u.2 v' u.1 hv'
    have hfeas := hValid _ hc u.2 hk
    rw [SNDInstance.mem_feasibleCommodities_iff, hsrc, hdst] at hfeas
    have hedt := I.edt_le_add_of_adj u.2 (adj_of_mem_walkArcPairs hv')
    omega
  · obtain ⟨v', hv', -⟩ := existsUnique_succ_of_mem_vertices (S.path_isPath u.2)
      ((mem_dispatchVertices_iff _ _).mp hu) hdest
    obtain ⟨hc, hsrc, hdst, hk⟩ := S.consolidationOf_spec u.2 u.1 v' hv'
    have hfeas := hValid _ hc u.2 hk
    rw [SNDInstance.mem_feasibleCommodities_iff, hsrc, hdst] at hfeas
    have hldt := I.ldt_sub_le_ldt_of_adj u.2 (adj_of_mem_walkArcPairs hv')
    omega

private lemma realArrivalTime_le_cons_of_isImplementableWith {I : SNDInstance V K}
    {S : SNDSolution I} {t : Consolidation V K → ℕ} (ht : S.IsImplementableWith t)
    {u : V × K} :
    ∀ {x : V × K} (p : ArrowWalk S.dispatchGraph.AdjHom u x)
      {c : Consolidation V K}, c ∈ S.consolidations → c.src = x.1 → x.2 ∈ c.commodities →
      I.realArrivalTime p ≤ t c := by
  let : Quiver (V × K) := ⟨S.dispatchGraph.AdjHom⟩
  intro x p
  induction p with
  | nil =>
    intro c hc hsrc hk
    rw [SNDInstance.realArrivalTime_nil, ← hsrc]
    exact ((SNDInstance.mem_dispatchInterval_iff _ _ _ _ _).mp
      (ht.mem_dispatchInterval hc hk)).1
  | cons q e ih =>
    rename_i y z
    intro c hc hsrc hk
    obtain ⟨c₁, hc₁, hsrc₁, hdst₁, hy₁, hz₁⟩ := (dispatchGraph_adj_iff S y z).mp e.down
    have h1 := ih hc₁ hsrc₁ hy₁
    rw [isImplementableWith_def] at ht
    have h2 := ht.2.1 c₁ hc₁ c hc z.2 hz₁ hk (hdst₁.trans hsrc.symm)
    rw [hsrc₁, hdst₁] at h2
    change I.realArrivalTime (ArrowWalk.cons q e) ≤ t c
    rw [SNDInstance.realArrivalTime_cons]
    omega

/-- Theorem `characterisation:implementable` (forward): if $S$ is implementable, then $D_S$
contains no too-long walk. -/
theorem IsImplementable.no_tooLong {I : SNDInstance V K} {S : SNDSolution I}
    (h : S.IsImplementable) ⦃u v : V × K⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u v)
    (hW : S.IsDispatchWalk W) : ¬ I.IsTooLong W := by
  cases W with
  | nil =>
    rw [isDispatchWalk_iff] at hW
    rw [SNDInstance.isTooLong_iff, SNDInstance.realArrivalTime_nil]
    have hle := edt_le_ldt_of_hasValidArcs h.hasValidArcs hW
    omega
  | cons p e =>
    rw [isImplementable_iff] at h
    obtain ⟨t, ht⟩ := h
    obtain ⟨c, hc, hsrc, hdst, hx, hv⟩ := (dispatchGraph_adj_iff S _ _).mp e.down
    have hle := realArrivalTime_le_cons_of_isImplementableWith ht p hc hsrc hx
    have hmem := ht.mem_dispatchInterval hc hv
    rw [SNDInstance.mem_dispatchInterval_iff, hsrc, hdst] at hmem
    change ¬ I.IsTooLong (ArrowWalk.cons p e)
    rw [SNDInstance.isTooLong_iff, SNDInstance.realArrivalTime_cons]
    omega

private def walkPow {D : Digraph (V × K)} {u : V × K}
    (p : ArrowWalk D.AdjHom u u) : ℕ → ArrowWalk D.AdjHom u u
  | 0 => ArrowWalk.nil u
  | n + 1 => (walkPow p n).comp p

private lemma realArrivalTime_walkPow {I : SNDInstance V K} {D : Digraph (V × K)} {u : V × K}
    (p : ArrowWalk D.AdjHom u u) (n : ℕ) :
    I.realArrivalTime (walkPow p n) = I.edt u.2 u.1 + n * I.walkDuration p := by
  induction n with
  | zero => simp [walkPow]
  | succ n ih =>
    simp only [walkPow, SNDInstance.realArrivalTime_comp, ih, Nat.succ_mul, Nat.add_assoc]

private lemma walkDuration_pos_of_length_pos {I : SNDInstance V K} {S : SNDSolution I}
    {u v : V × K} (p : ArrowWalk S.dispatchGraph.AdjHom u v) (hlen : 0 < p.length) :
    0 < I.walkDuration p := by
  cases p with
  | nil => simp at hlen
  | cons q e =>
    change 0 < I.walkDuration (ArrowWalk.cons q e)
    rw [SNDInstance.walkDuration_cons]
    have hpos := I.travelTime_pos _ _ (S.dispatchGraph_adj_network e.down)
    omega

private lemma source_mem_dispatchVertices_of_length_pos {I : SNDInstance V K} {S : SNDSolution I}
    {u v : V × K} (p : ArrowWalk S.dispatchGraph.AdjHom u v) (hlen : 0 < p.length) :
    u ∈ S.dispatchVertices := by
  let : Quiver (V × K) := ⟨S.dispatchGraph.AdjHom⟩
  induction p with
  | nil => simp at hlen
  | cons q e ih =>
    cases q with
    | nil => exact S.dispatchGraph_adj_mem_left e.down
    | cons _ _ => exact ih (Nat.succ_pos _)

/-- If $D_S$ contains no too-long walk, then $D_S$ is acyclic. -/
theorem dispatchGraph_isAcyclic_of_no_tooLong {I : SNDInstance V K} {S : SNDSolution I}
    (h : ∀ ⦃u v : V × K⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u v),
      S.IsDispatchWalk W → ¬ I.IsTooLong W) :
    S.dispatchGraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]
  intro u p
  by_contra hne
  have hlen : 0 < p.length := Nat.pos_of_ne_zero hne
  have hu := source_mem_dispatchVertices_of_length_pos p hlen
  have hdur := walkDuration_pos_of_length_pos p hlen
  let n := I.deadline u.2 + 1
  have hnot := h (walkPow p n) ((isDispatchWalk_iff S _).mpr hu)
  rw [SNDInstance.isTooLong_iff, realArrivalTime_walkPow] at hnot
  have hldt := I.ldt_le_deadline u.2 u.1
  have hmul : n ≤ n * I.walkDuration p := Nat.le_mul_of_pos_right n hdur
  omega

private noncomputable def topoNodeTime {I : SNDInstance V K} (S : SNDSolution I)
    [DecidableRel S.dispatchGraph.Adj]
    (σ : (V × K) ≃ Fin (Fintype.card (V × K)))
    (hσ : ∀ ⦃u v⦄, S.dispatchGraph.Adj u v → σ u < σ v)
    (u : V × K) : ℕ :=
  let preds := Finset.univ.filter (fun u' : V × K => S.dispatchGraph.Adj u' u)
  if hne : preds.Nonempty then
    (preds.attach.image fun ⟨u', hu'⟩ =>
      have : (σ u').val < (σ u).val := hσ (Finset.mem_filter.mp hu').2
      topoNodeTime S σ hσ u' + I.travelTime u'.1 u.1).max' (hne.attach.image _)
  else
    I.release u.2
termination_by (σ u).val

private lemma topoNodeTime_eq_release {I : SNDInstance V K} (S : SNDSolution I)
    [DecidableRel S.dispatchGraph.Adj]
    (σ : (V × K) ≃ Fin (Fintype.card (V × K)))
    (hσ : ∀ ⦃u v⦄, S.dispatchGraph.Adj u v → σ u < σ v)
    {u : V × K} (hemp : S.dispatchGraph.inNeighborSet u = ∅) :
    topoNodeTime S σ hσ u = I.release u.2 := by
  rw [topoNodeTime]
  have hnot : ¬ (Finset.univ.filter (fun u' : V × K => S.dispatchGraph.Adj u' u)).Nonempty := by
    rintro ⟨u', hu'⟩
    have hmem : u' ∈ S.dispatchGraph.inNeighborSet u := by
      rw [Digraph.inNeighborSet_def]; exact (Finset.mem_filter.mp hu').2
    rw [hemp] at hmem; exact hmem
  simp [hnot]

private lemma le_topoNodeTime_of_adj {I : SNDInstance V K} (S : SNDSolution I)
    [DecidableRel S.dispatchGraph.Adj]
    (σ : (V × K) ≃ Fin (Fintype.card (V × K)))
    (hσ : ∀ ⦃u v⦄, S.dispatchGraph.Adj u v → σ u < σ v)
    {u' u : V × K} (hadj : S.dispatchGraph.Adj u' u) :
    topoNodeTime S σ hσ u' + I.travelTime u'.1 u.1 ≤ topoNodeTime S σ hσ u := by
  have hu' : u' ∈ Finset.univ.filter (fun w : V × K => S.dispatchGraph.Adj w u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
  have hne : (Finset.univ.filter (fun w : V × K => S.dispatchGraph.Adj w u)).Nonempty := ⟨u', hu'⟩
  conv_rhs => rw [topoNodeTime]
  simp only [hne, ↓reduceDIte]
  refine Finset.le_max' _ _ ?_
  exact Finset.mem_image.mpr ⟨⟨u', hu'⟩, Finset.mem_attach _ _, rfl⟩

private lemma exists_pred_topoNodeTime_eq {I : SNDInstance V K} (S : SNDSolution I)
    [DecidableRel S.dispatchGraph.Adj]
    (σ : (V × K) ≃ Fin (Fintype.card (V × K)))
    (hσ : ∀ ⦃u v⦄, S.dispatchGraph.Adj u v → σ u < σ v)
    {u : V × K} (hne : (S.dispatchGraph.inNeighborSet u).Nonempty) :
    ∃ u' : V × K, S.dispatchGraph.Adj u' u ∧
      topoNodeTime S σ hσ u = topoNodeTime S σ hσ u' + I.travelTime u'.1 u.1 := by
  obtain ⟨u₀, hu₀⟩ := hne
  rw [Digraph.inNeighborSet_def] at hu₀
  have hne' : (Finset.univ.filter (fun w : V × K => S.dispatchGraph.Adj w u)).Nonempty :=
    ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
  let f : {x // x ∈ Finset.univ.filter (fun w : V × K => S.dispatchGraph.Adj w u)} → ℕ :=
    fun ⟨u', _⟩ => topoNodeTime S σ hσ u' + I.travelTime u'.1 u.1
  have hval : topoNodeTime S σ hσ u =
      ((Finset.univ.filter (fun w : V × K => S.dispatchGraph.Adj w u)).attach.image f).max'
        (hne'.attach.image f) := by
    conv_lhs => rw [topoNodeTime]
    simp only [hne', ↓reduceDIte]; rfl
  rcases Finset.mem_image.mp (Finset.max'_mem _ (hne'.attach.image f)) with ⟨⟨u', hu'⟩, -, heq⟩
  exact ⟨u', (Finset.mem_filter.mp hu').2, hval.trans heq.symm⟩

private lemma exists_walk_ge_topoNodeTime {I : SNDInstance V K} (S : SNDSolution I)
    [DecidableRel S.dispatchGraph.Adj]
    (σ : (V × K) ≃ Fin (Fintype.card (V × K)))
    (hσ : ∀ ⦃u v⦄, S.dispatchGraph.Adj u v → σ u < σ v) :
    ∀ (n : ℕ) (u : V × K), (σ u).val = n → u ∈ S.dispatchVertices →
      ∃ (u' : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom u' u),
        S.IsDispatchWalk W ∧ topoNodeTime S σ hσ u ≤ I.realArrivalTime W := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu
    by_cases hemp : S.dispatchGraph.inNeighborSet u = ∅
    · have horig := (S.inNeighborSet_dispatchGraph_origin hu).mp hemp
      refine ⟨u, ArrowWalk.nil u, (isDispatchWalk_iff S _).mpr hu, ?_⟩
      rw [topoNodeTime_eq_release S σ hσ hemp, SNDInstance.realArrivalTime_nil,
        horig, SNDInstance.edt_origin]
    · obtain ⟨u'', hadj, heq⟩ :=
        exists_pred_topoNodeTime_eq S σ hσ (Set.nonempty_iff_ne_empty.mpr hemp)
      obtain ⟨u', W', hW', hle⟩ :=
        ih (σ u'').val (hn ▸ hσ hadj) u'' rfl (S.dispatchGraph_adj_mem_left hadj)
      refine ⟨u', W'.cons ⟨hadj⟩,
        (isDispatchWalk_iff S _).mpr ((isDispatchWalk_iff S _).mp hW'), ?_⟩
      rw [heq, SNDInstance.realArrivalTime_cons]
      omega

/-- Theorem `characterisation:implementable`: a solution $S$ is implementable iff $D_S$
contains no too-long walk. -/
theorem isImplementable_iff_no_tooLong {I : SNDInstance V K} (S : SNDSolution I) :
    S.IsImplementable ↔
      ∀ ⦃u v : V × K⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u v),
        S.IsDispatchWalk W → ¬ I.IsTooLong W := by
  constructor
  · exact IsImplementable.no_tooLong
  · intro hno
    classical
    obtain ⟨σ, hσ⟩ :=
      Digraph.isAcyclic_iff_exists_equiv_fin.mp (dispatchGraph_isAcyclic_of_no_tooLong hno)
    let tNode := topoNodeTime S σ hσ
    let tCons : Consolidation V K → ℕ := fun c =>
      if hne : c.commodities.Nonempty then
        (c.commodities.image fun k => tNode (c.src, k)).max' (hne.image _)
      else 0
    have hle_tCons : ∀ c ∈ S.consolidations, ∀ k ∈ c.commodities, tNode (c.src, k) ≤ tCons c := by
      intro c hc k hk
      have hne := S.cons_nonempty c hc
      simp only [tCons, hne, ↓reduceDIte]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun k' => tNode (c.src, k')) hk)
    have htNode_dst : ∀ c ∈ S.consolidations, ∀ k ∈ c.commodities,
        tNode (c.dst, k) = tCons c + I.travelTime c.src c.dst := by
      intro c hc k hk
      have hne := S.cons_nonempty c hc
      have hpath := S.mem_path_of_cons c hc k hk
      have hin := S.inNeighborSet_dispatchGraph_eq hpath
      rw [← S.consolidationOf_eq hpath hc rfl rfl hk] at hin
      refine le_antisymm ?_ ?_
      · have hne' : (S.dispatchGraph.inNeighborSet (c.dst, k)).Nonempty := by
          rw [hin]; exact ⟨(c.src, k), k, hk, rfl⟩
        obtain ⟨u', hadj, heq⟩ := exists_pred_topoNodeTime_eq S σ hσ hne'
        have hu'mem : u' ∈ S.dispatchGraph.inNeighborSet (c.dst, k) := by
          rw [Digraph.inNeighborSet_def]; exact hadj
        rw [hin] at hu'mem
        rcases hu'mem with ⟨k', hk', rfl⟩
        have h1 := hle_tCons c hc k' hk'
        change tNode (c.dst, k) = tNode (c.src, k') + I.travelTime c.src c.dst at heq
        omega
      · simp only [tCons, hne, ↓reduceDIte]
        rcases Finset.mem_image.mp (Finset.max'_mem _ (hne.image fun k' => tNode (c.src, k')))
          with ⟨k', hk', heq⟩
        have hadj : S.dispatchGraph.Adj (c.src, k') (c.dst, k) := by
          rw [dispatchGraph_adj_iff]; exact ⟨c, hc, rfl, rfl, hk', hk⟩
        have hle := le_topoNodeTime_of_adj S σ hσ hadj
        change tNode (c.src, k') + I.travelTime c.src c.dst ≤ tNode (c.dst, k) at hle
        omega
    rw [isImplementable_iff]
    refine ⟨tCons, ?_⟩
    rw [isImplementableWith_def]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc k hk hsrc
      have hemp := (S.inNeighborSet_dispatchGraph_origin (cons_src_mem_dispatchVertices hc hk)).mpr
        hsrc
      have hrel := topoNodeTime_eq_release S σ hσ hemp
      have hle := hle_tCons c hc k hk
      change tNode (c.src, k) = I.release k at hrel
      omega
    · intro c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst
      have h1 := htNode_dst c₁ hc₁ k hk₁
      have h2 := hle_tCons c₂ hc₂ k hk₂
      rw [← hdst] at h2
      omega
    · intro c hc k hk hdst
      have h1 := htNode_dst c hc k hk
      obtain ⟨u', W, hW, hle⟩ :=
        exists_walk_ge_topoNodeTime S σ hσ _ (c.dst, k) rfl (cons_dst_mem_dispatchVertices hc hk)
      have hnot := hno W hW
      rw [SNDInstance.isTooLong_iff] at hnot
      dsimp only at hnot
      have hldt : I.ldt k c.dst = I.deadline k := by rw [hdst, SNDInstance.ldt_dest]
      change tNode (c.dst, k) ≤ I.realArrivalTime W at hle
      omega

end SNDSolution

/-! ### 5. Elimination of Extensions -/

namespace SNDInstance

/-- Observation `obs:elimination_of_extensions`: if a nonempty node sequence $L_1$ is eliminated
by $\mathcal{T}$, then every super-sequence $L_2$ containing $L_1$ as a contiguous infix is also
eliminated by $\mathcal{T}$. -/
theorem IsEliminated.of_infix {I : SNDInstance V K} {T : TimeDiscretisation I}
    {L₁ L₂ : List (V × K)} (hinf : L₁ <:+: L₂) (hne : L₁ ≠ [])
    (h : I.IsEliminated T L₁) : I.IsEliminated T L₂ := by
  rw [isEliminated_iff] at h ⊢
  intro S' hrep hApp
  rw [appearsIn_iff] at hApp
  obtain ⟨-, hverts, hchain⟩ := hApp
  apply h S' hrep
  rw [appearsIn_iff]
  refine ⟨hne, fun u hu => hverts u (hinf.subset hu), ?_⟩
  rcases hinf with ⟨s, t, rfl⟩
  exact ((List.isChain_append.mp hchain).1 |> List.isChain_append.mp).2.1

/-- Walk-level corollary of Observation `obs:elimination_of_extensions`: if walk $W$ is eliminated
by $\mathcal{T}$, then any extension $W' = (p_1 \circ W) \circ p_2$ is also eliminated. -/
theorem IsEliminated.of_extension {I : SNDInstance V K} {T : TimeDiscretisation I}
    {D : Digraph (V × K)} {s u v t : V × K}
    {p₁ : ArrowWalk D.AdjHom s u} {W : ArrowWalk D.AdjHom u v}
    {p₂ : ArrowWalk D.AdjHom v t} {W' : ArrowWalk D.AdjHom s t}
    (hW' : W' = (p₁.comp W).comp p₂)
    (h : I.IsEliminated T W.vertices) : I.IsEliminated T W'.vertices := by
  subst hW'
  have hne : W.vertices ≠ [] := by
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.cons_ne_nil _ _
  exact h.of_infix (walk_vertices_infix_comp p₁ W p₂) hne

end SNDInstance

/-! ### 6. Implementability via Minimal Too-Long Paths -/

namespace SNDSolution

/-- Every too-long dispatch walk contains a minimal too-long subwalk. -/
theorem exists_minimalTooLong_subwalk {I : SNDInstance V K} {S : SNDSolution I}
    {u v : V × K} {W : ArrowWalk S.dispatchGraph.AdjHom u v}
    (hW : S.IsDispatchWalk W) (htl : I.IsTooLong W) :
    ∃ (x y : V × K) (p₁ : ArrowWalk S.dispatchGraph.AdjHom u x)
      (q : ArrowWalk S.dispatchGraph.AdjHom x y)
      (p₂ : ArrowWalk S.dispatchGraph.AdjHom y v),
      W = (p₁.comp q).comp p₂ ∧ S.IsMinimalTooLong q := by
  suffices ∀ (n : ℕ) ⦃u v : V × K⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u v),
      W.length = n → S.IsDispatchWalk W → I.IsTooLong W →
      ∃ (x y : V × K) (p₁ : ArrowWalk S.dispatchGraph.AdjHom u x)
        (q : ArrowWalk S.dispatchGraph.AdjHom x y)
        (p₂ : ArrowWalk S.dispatchGraph.AdjHom y v),
        W = (p₁.comp q).comp p₂ ∧ S.IsMinimalTooLong q from
    this W.length W rfl hW htl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v W hlen hW htl
    by_cases hmin : S.IsMinimalTooLong W
    · exact ⟨u, v, ArrowWalk.nil u, W, ArrowWalk.nil v,
        by simp [Quiver.Path.nil_comp, Quiver.Path.comp_nil], hmin⟩
    · rw [isMinimalTooLong_def] at hmin
      push Not at hmin
      obtain ⟨x, y, p₁, q, p₂, hWeq, hqlt, hqtl⟩ := hmin hW htl
      have hqdisp : S.IsDispatchWalk q := by
        rw [isDispatchWalk_iff]
        have hx : x ∈ q.vertices := by
          rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.mem_cons_self
        exact S.mem_dispatchVertices_of_mem_vertices hW
          (hWeq ▸ (walk_vertices_infix_comp p₁ q p₂).subset hx)
      obtain ⟨x', y', r₁, q', r₂, hqeq, hmin'⟩ := ih q.length (hlen ▸ hqlt) q rfl hqdisp hqtl
      exact ⟨x', y', p₁.comp r₁, q', r₂.comp p₂, by rw [hWeq, hqeq]; simp [Quiver.Path.comp_assoc],
        hmin'⟩

/-- Implementability via minimal too-long paths: a solution $S$ is implementable iff $D_S$
contains no minimal too-long path. -/
theorem isImplementable_iff_no_minimalTooLong {I : SNDInstance V K} (S : SNDSolution I) :
    S.IsImplementable ↔
      ∀ ⦃u v : V × K⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u v), ¬ S.IsMinimalTooLong W := by
  rw [S.isImplementable_iff_no_tooLong]
  constructor
  · intro h u v W hmin
    rw [isMinimalTooLong_def] at hmin
    exact h W hmin.1 hmin.2.1
  · intro h u v W hW htl
    obtain ⟨_, _, _, q, _, -, hmin⟩ := exists_minimalTooLong_subwalk hW htl
    exact h q hmin

/-! ### 7. Characterisation of Representability and Sharp Repair -/

/-- Forward necessity of `HasValidArcs`: every $\mathcal{T}$-representable solution uses only
arcs with nonempty dispatch intervals $I_k(a)$. -/
theorem IsRepresentable.hasValidArcs {I : SNDInstance V K} {S : SNDSolution I}
    {T : TimeDiscretisation I} (h : S.IsRepresentable T) : S.HasValidArcs := by
  rw [isRepresentable_iff] at h
  obtain ⟨hf, hrep⟩ := h
  rw [isRepresentableWith_def] at hrep
  rw [hasValidArcs_iff]
  intro c hc k hk
  obtain ⟨t, ht, -, -⟩ := hrep.2.1 c hc k hk
  exact (I.dispatchInterval_nonempty_iff k c.src c.dst).mp ⟨t, ht⟩

private lemma relaxedArrivalTime_le_upper_pred {I : SNDInstance V K} {S : SNDSolution I}
    {T : TimeDiscretisation I} {hf : Consolidation V K → ℕ × ℕ}
    (hrep : S.IsRepresentableWith T hf) {u : V × K} :
    ∀ {x : V × K} (p : ArrowWalk S.dispatchGraph.AdjHom u x)
      {c : Consolidation V K}, c ∈ S.consolidations → c.src = x.1 → x.2 ∈ c.commodities →
      I.relaxedArrivalTime T p ≤ (hf c).2 - 1 := by
  let : Quiver (V × K) := ⟨S.dispatchGraph.AdjHom⟩
  rw [isRepresentableWith_def] at hrep
  obtain ⟨hInt, hMem, hLink⟩ := hrep
  intro x p
  induction p with
  | nil =>
    intro c hc hsrc hk
    obtain ⟨t, ht, -, hhi⟩ := hMem c hc u.2 hk
    rw [SNDInstance.mem_dispatchInterval_iff, hsrc] at ht
    rw [SNDInstance.relaxedArrivalTime_nil]
    omega
  | cons q e ih =>
    rename_i y z
    intro c hc hsrc hk
    obtain ⟨c₁, hc₁, hsrc₁, hdst₁, hy₁, hz₁⟩ := (dispatchGraph_adj_iff S y z).mp e.down
    have h1 := ih hc₁ hsrc₁ hy₁
    have hrd : T.roundDown y.1 z.1 (I.relaxedArrivalTime T q) ≤ (hf c₁).1 :=
      (T.roundDown_mono y.1 z.1 h1).trans_eq (by
        have hI₁ := hInt c₁ hc₁
        rw [hsrc₁, hdst₁] at hI₁
        exact T.roundDown_pred_eq_of_isInterval hI₁)
    have h2 := hLink c₁ hc₁ c hc z.2 hz₁ hk (hdst₁.trans hsrc.symm)
    rw [hsrc₁, hdst₁] at h2
    change I.relaxedArrivalTime T (ArrowWalk.cons q e) ≤ (hf c).2 - 1
    rw [SNDInstance.relaxedArrivalTime_cons]
    omega

/-- Theorem `characterisation:representable` (forward): if $S$ is $\mathcal{T}$-representable,
then $D_S$ contains no $\mathcal{T}$-relaxed too-long walk. -/
theorem IsRepresentable.no_relaxedTooLong {I : SNDInstance V K} {S : SNDSolution I}
    {T : TimeDiscretisation I} (h : S.IsRepresentable T)
    ⦃u v : V × K⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u v)
    (hW : S.IsDispatchWalk W) : ¬ I.IsRelaxedTooLong T W := by
  cases W with
  | nil =>
    rw [isDispatchWalk_iff] at hW
    rw [SNDInstance.isRelaxedTooLong_iff, SNDInstance.relaxedArrivalTime_nil]
    have hle := edt_le_ldt_of_hasValidArcs h.hasValidArcs hW
    omega
  | cons p e =>
    rename_i y
    rw [isRepresentable_iff] at h
    obtain ⟨hf, hrep⟩ := h
    obtain ⟨c, hc, hsrc, hdst, hx, hv⟩ := (dispatchGraph_adj_iff S y v).mp e.down
    have h1 := relaxedArrivalTime_le_upper_pred hrep p hc hsrc hx
    rw [isRepresentableWith_def] at hrep
    have hrd : T.roundDown y.1 v.1 (I.relaxedArrivalTime T p) ≤ (hf c).1 :=
      (T.roundDown_mono y.1 v.1 h1).trans_eq (by
        have hIc := hrep.1 c hc
        rw [hsrc, hdst] at hIc
        exact T.roundDown_pred_eq_of_isInterval hIc)
    obtain ⟨t, ht, hlo, -⟩ := hrep.2.1 c hc v.2 hv
    rw [SNDInstance.mem_dispatchInterval_iff, hsrc, hdst] at ht
    change ¬ I.IsRelaxedTooLong T (ArrowWalk.cons p e)
    rw [SNDInstance.isRelaxedTooLong_iff, SNDInstance.relaxedArrivalTime_cons]
    omega

/-- Sharp repair of Theorem `characterisation:representable`: a solution $S$ is
$\mathcal{T}$-representable iff `S.HasValidArcs` holds and $D_S$ contains no
$\mathcal{T}$-relaxed too-long walk. -/
theorem isRepresentable_iff_hasValidArcs_and_no_relaxedTooLong {I : SNDInstance V K}
    (S : SNDSolution I) (T : TimeDiscretisation I) :
    S.IsRepresentable T ↔
      S.HasValidArcs ∧
        ∀ ⦃u v : V × K⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u v),
          S.IsDispatchWalk W → ¬ I.IsRelaxedTooLong T W := by
  constructor
  · exact fun h => ⟨h.hasValidArcs, h.no_relaxedTooLong⟩
  · rintro ⟨hValid, hno⟩
    classical
    let achieved : V × K → Finset ℕ := fun u =>
      (Finset.Iic I.horizon).filter fun s =>
        ∃ (u₀ : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom u₀ u),
          S.IsDispatchWalk W ∧ I.relaxedArrivalTime T W = s
    have hmem_ach : ∀ {u₀ u : V × K} (W : ArrowWalk S.dispatchGraph.AdjHom u₀ u),
        S.IsDispatchWalk W → I.relaxedArrivalTime T W ∈ achieved u := by
      intro u₀ u W hW
      have hnot := hno W hW
      rw [SNDInstance.isRelaxedTooLong_iff] at hnot
      have hlt := I.ldt_lt_horizon u.2 u.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), u₀, W, hW, rfl⟩
    have hne_ach : ∀ u ∈ S.dispatchVertices, (achieved u).Nonempty := fun u hu =>
      ⟨I.edt u.2 u.1, by
        simpa [SNDInstance.relaxedArrivalTime_nil] using
          hmem_ach (ArrowWalk.nil u) ((isDispatchWalk_iff S _).mpr hu)⟩
    let tNode : V × K → ℕ := fun u =>
      if hne : (achieved u).Nonempty then (achieved u).max' hne else 0
    have hrat_le_tNode : ∀ {u₀ u : V × K} (W : ArrowWalk S.dispatchGraph.AdjHom u₀ u),
        S.IsDispatchWalk W → I.relaxedArrivalTime T W ≤ tNode u := by
      intro u₀ u W hW
      have hm := hmem_ach W hW
      have hne : (achieved u).Nonempty := ⟨_, hm⟩
      simp only [tNode, hne, ↓reduceDIte]
      exact Finset.le_max' _ _ hm
    have hedt_le_tNode : ∀ u ∈ S.dispatchVertices, I.edt u.2 u.1 ≤ tNode u := fun u hu => by
      simpa [SNDInstance.relaxedArrivalTime_nil] using
        hrat_le_tNode (ArrowWalk.nil u) ((isDispatchWalk_iff S _).mpr hu)
    have hex_walk : ∀ u ∈ S.dispatchVertices,
        ∃ (u₀ : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom u₀ u),
          S.IsDispatchWalk W ∧ I.relaxedArrivalTime T W = tNode u := by
      intro u hu
      have hne := hne_ach u hu
      simpa only [tNode, hne, ↓reduceDIte] using (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    let tCons : Consolidation V K → ℕ := fun c =>
      if hne : c.commodities.Nonempty then
        (c.commodities.image fun k => tNode (c.src, k)).max' (hne.image _)
      else 0
    have hle_tCons : ∀ c ∈ S.consolidations, ∀ k ∈ c.commodities,
        tNode (c.src, k) ≤ tCons c := by
      intro c hc k hk
      have hne := S.cons_nonempty c hc
      simp only [tCons, hne, ↓reduceDIte]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun k' => tNode (c.src, k')) hk)
    have hex_k : ∀ c ∈ S.consolidations,
        ∃ k' ∈ c.commodities, tCons c = tNode (c.src, k') := by
      intro c hc
      have hne := S.cons_nonempty c hc
      rcases Finset.mem_image.mp (Finset.max'_mem _ (hne.image fun k => tNode (c.src, k)))
        with ⟨k', hk', heq⟩
      exact ⟨k', hk', by simp only [tCons, hne, ↓reduceDIte, heq]⟩
    have htCons_lt : ∀ c ∈ S.consolidations, tCons c < I.horizon := by
      intro c hc
      obtain ⟨k', hk', heq⟩ := hex_k c hc
      obtain ⟨u₀, W, hW, hrat⟩ := hex_walk _ (cons_src_mem_dispatchVertices hc hk')
      have hnot := hno W hW
      rw [SNDInstance.isRelaxedTooLong_iff, hrat, ← heq] at hnot
      have hlt := I.ldt_lt_horizon k' c.src
      dsimp only at hnot
      omega
    have hstep : ∀ c ∈ S.consolidations, ∀ k ∈ c.commodities,
        T.roundDown c.src c.dst (tCons c) + I.travelTime c.src c.dst ≤ tNode (c.dst, k) := by
      intro c hc k hk
      obtain ⟨k', hk', heq⟩ := hex_k c hc
      obtain ⟨u₀, W, hW, hrat⟩ := hex_walk _ (cons_src_mem_dispatchVertices hc hk')
      have hadj : S.dispatchGraph.Adj (c.src, k') (c.dst, k) := by
        rw [dispatchGraph_adj_iff]; exact ⟨c, hc, rfl, rfl, hk', hk⟩
      have hle := hrat_le_tNode (W.cons ⟨hadj⟩)
        ((isDispatchWalk_iff S _).mpr ((isDispatchWalk_iff S _).mp hW))
      rw [SNDInstance.relaxedArrivalTime_cons, hrat, ← heq] at hle
      exact hle
    rw [isRepresentable_iff]
    refine ⟨fun c =>
      if hc : c ∈ S.consolidations then
        (T.roundDown c.src c.dst (tCons c),
         T.intervalUpper c.src c.dst (tCons c) (htCons_lt c hc))
      else (0, 0), ?_⟩
    rw [isRepresentableWith_def]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [hc, ↓reduceDIte]
      exact (T.isInterval_roundDown_intervalUpper c.src c.dst (htCons_lt c hc)).1
    · intro c hc k hk
      simp only [hc, ↓reduceDIte]
      have hI := T.isInterval_roundDown_intervalUpper c.src c.dst (htCons_lt c hc)
      have hedt_lt : I.edt k c.src < T.intervalUpper c.src c.dst (tCons c) (htCons_lt c hc) := by
        have h1 := hedt_le_tNode (c.src, k) (cons_src_mem_dispatchVertices hc hk)
        have h2 := hle_tCons c hc k hk
        have h3 := hI.2.2
        dsimp only at h1
        omega
      have hrd_le_ldt : (T.roundDown c.src c.dst (tCons c) : ℤ) ≤
          I.ldt k c.dst - I.travelTime c.src c.dst := by
        have h1 := hstep c hc k hk
        obtain ⟨u₀, W, hW, hrat⟩ := hex_walk (c.dst, k) (cons_dst_mem_dispatchVertices hc hk)
        have hnot := hno W hW
        rw [SNDInstance.isRelaxedTooLong_iff, hrat] at hnot
        dsimp only at hnot
        omega
      rw [hasValidArcs_iff] at hValid
      have hfeas := (SNDInstance.mem_feasibleCommodities_iff _ _ _ _).mp (hValid c hc k hk)
      refine ⟨max (T.roundDown c.src c.dst (tCons c)) (I.edt k c.src), ?_,
        le_max_left _ _, max_lt (lt_of_le_of_lt hI.2.1 hI.2.2) hedt_lt⟩
      rw [SNDInstance.mem_dispatchInterval_iff]
      exact ⟨le_max_right _ _, by omega⟩
    · intro c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst
      simp only [hc₁, hc₂, ↓reduceDIte]
      have h1 := hstep c₁ hc₁ k hk₁
      have h2 := hle_tCons c₂ hc₂ k hk₂
      have hI₂ := T.isInterval_roundDown_intervalUpper c₂.src c₂.dst (htCons_lt c₂ hc₂)
      rw [← hdst] at h2
      omega

/-- Corollary of the sharp repair: assuming `S.HasValidArcs`, $S$ is $\mathcal{T}$-representable
iff $D_S$ contains no $\mathcal{T}$-relaxed too-long walk. -/
theorem isRepresentable_iff_no_relaxedTooLong_of_hasValidArcs {I : SNDInstance V K}
    {S : SNDSolution I} (hValid : S.HasValidArcs) (T : TimeDiscretisation I) :
    S.IsRepresentable T ↔
      ∀ ⦃u v : V × K⦄ (W : ArrowWalk S.dispatchGraph.AdjHom u v),
        S.IsDispatchWalk W → ¬ I.IsRelaxedTooLong T W := by
  rw [S.isRepresentable_iff_hasValidArcs_and_no_relaxedTooLong T]
  exact and_iff_right hValid

end SNDSolution

/-! ### 8. Relaxed Too-Long Walks Are Eliminated -/

namespace SNDInstance

private noncomputable def relaxedArrivalTimeRev (I : SNDInstance V K)
    (T : TimeDiscretisation I) : List (V × K) → ℕ
  | [] => 0
  | [u] => I.edt u.2 u.1
  | x :: t :: rest =>
      T.roundDown t.1 x.1 (relaxedArrivalTimeRev I T (t :: rest)) + I.travelTime t.1 x.1

private lemma relaxedArrivalTime_eq_rev (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v) :
    I.relaxedArrivalTime T W = relaxedArrivalTimeRev I T W.vertices.reverse := by
  let : Quiver (V × K) := ⟨D.AdjHom⟩
  induction W with
  | nil => simp [relaxedArrivalTimeRev]
  | cons p e ih =>
    change I.relaxedArrivalTime T (ArrowWalk.cons p e) =
      relaxedArrivalTimeRev I T (ArrowWalk.cons p e).vertices.reverse
    rw [SNDInstance.relaxedArrivalTime_cons, ih, ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append,
      ArrowWalk.reverse_vertices p]
    rfl

private lemma relaxedArrivalTime_eq_of_vertices_eq (I : SNDInstance V K)
    (T : TimeDiscretisation I) {D₁ D₂ : Digraph (V × K)} {u₁ v₁ u₂ v₂ : V × K}
    {W₁ : ArrowWalk D₁.AdjHom u₁ v₁} {W₂ : ArrowWalk D₂.AdjHom u₂ v₂}
    (hv : W₁.vertices = W₂.vertices) :
    I.relaxedArrivalTime T W₁ = I.relaxedArrivalTime T W₂ := by
  rw [relaxedArrivalTime_eq_rev I T W₁, relaxedArrivalTime_eq_rev I T W₂, hv]

/-- Observation `obs:eliminated_if_rtl`: every $\mathcal{T}$-relaxed too-long walk $W$ is
eliminated by $\mathcal{T}$. -/
theorem isEliminated_of_isRelaxedTooLong {I : SNDInstance V K} {S : SNDSolution I}
    {T : TimeDiscretisation I} {u v : V × K}
    {W : ArrowWalk S.dispatchGraph.AdjHom u v}
    (hW : I.IsRelaxedTooLong T W) : I.IsEliminated T W.vertices := by
  rw [isEliminated_iff]
  intro S' hrep hApp
  rw [appearsIn_iff] at hApp
  obtain ⟨-, hverts, hchain⟩ := hApp
  have hhead : W.vertices.head? = some u := by
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; rfl
  have hlast : W.vertices.getLast? = some v := ArrowWalk.vertices_getLast? W
  let W' : ArrowWalk S'.dispatchGraph.AdjHom u v :=
    (Digraph.arrowWalkEquiv S'.dispatchGraph u v).symm ⟨W.vertices, hchain, hhead, hlast⟩
  have hW'v : W'.vertices = W.vertices :=
    Digraph.vertices_arrowWalkEquiv_symm_apply ⟨W.vertices, hchain, hhead, hlast⟩
  have hW'disp : S'.IsDispatchWalk W' := by
    rw [SNDSolution.isDispatchWalk_iff]
    exact hverts u (by rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.mem_cons_self)
  have hnot := hrep.no_relaxedTooLong W' hW'disp
  rw [isRelaxedTooLong_iff, relaxedArrivalTime_eq_of_vertices_eq I T hW'v] at hnot
  rw [isRelaxedTooLong_iff] at hW
  exact hnot hW

end SNDInstance

end GeneralResults

end Papers.arxiv_2609_39269
