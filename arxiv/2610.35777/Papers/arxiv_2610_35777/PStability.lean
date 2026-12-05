/-
Formalization of "P-stable degree sequence regions for bipartite and directed graphs"
by Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Source: https://arxiv.org/abs/2610.35777
Copyright (c) 2026 Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Modifications: adapted and formalized in Lean 4 (AI-generated formalization).
This formalization is provided without warranties of any kind, and no endorsement
by the original authors or copyright holders is implied.
-/

module

public import Papers.arxiv_2610_35777.DownwardTwist

/-!
# `(n m)^5` Perturbation Bound and `P`-Stability of Fully Graphic Regions

This module completes Section 4 of `paper2-arXiv.tex` by proving
the `(n m)^5` perturbation bound and its union extensions to simple, very simple, and
general `P`-stable region families:

1. **Flipping along an edge-abundant alternating path (`L1708-1715`)**:
   `altPathNonEdges`, `AltPathToggle`, and `flipAltPath`, proving that `flipAltPath` is a strict
   involution (`flipAltPath_flipAltPath`) that maps any
   `G ∈ fFreeRealizations (C + e_u) (D + e_w) F` along an `IsEdgeAbundantAltPath G F u w pairs`
   into `fFreeRealizations C D F`.
2. **Injective `5`-tuple path padding (`L1716-1728`)**:
   `padFive` and `padFive_injective`, encoding any `9`-witness path uniquely into
   `(Fin 5 → U) × (Fin 5 → W)` and recovering the path, its endpoints, and the pre-flipped graph.
3. **Theorem `\ref{tm:main}` / `\ref{th:stable}` and union extensions (`L639-653`, `L1729-1737`)**:
   the sharp `(n * m)^5` perturbation ratio bound and `(X : Polynomial ℝ) ^ 10` polynomial
   stability on `basicRegion`, `basicFFreeRegion`, `basicBipartiteRegion`, `simpleFFreeRegion`,
   `verySimpleFFreeRegion`, `verySimpleBipartiteRegion`, arbitrary unions of fully graphic basic
   regions, and `IsPStable` families, together with a concrete non-degenerate intended-domain
   sanity witness on `Fin 6 × Fin 5`.

### Formalization conventions

- In the `(n m)^5` stability theorem, the prose states `n ≥ m` by symmetry and assumes `F` is a
  partial matching; because the downward-twist and path-padding arguments are symmetric in `(U, W)`
  and any `(C, D)` in a fully `F`-free graphic region already has `IsPartialMatching F` via its
  realizations, we prove the `(n * m)^5` bound without requiring `m ≤ n` or a separate matching
  hypothesis on `basicRegion` / `basicFFreeRegion`.

## Main declarations

In `namespace Papers.«arxiv-2610.35777»`:
- `altPathNonEdges`, `AltPathToggle`, `flipAltPath`, `flipAltPath_flipAltPath`,
  `isFFreeBipartite_flipAltPath`, `leftDeg_flipAltPath`, `rightDeg_flipAltPath`,
  `flipAltPath_mem_fFreeRealizations`
- `length_bounds_of_isWitnessPath9`, `padFive`, `padFive_injective`,
  `eq_of_flipAltPath_and_padFive_eq`
- `perturbationRatio_le_of_isFullyFFreeGraphicOn_basicRegion`, `isPolyStableOn_basicRegion`,
  `perturbationRatio_le_of_isFullyFFreeGraphicOn_basicFFreeRegion`,
  `isPolyStableOn_basicFFreeRegion`,
  `bipartitePerturbationRatio_le_of_isFullyBipartiteGraphic_basicBipartiteRegion`,
  `isPolyStableOn_basicBipartiteRegion`
- `perturbationRatio_le_of_isFullyFFreeGraphic_simpleFFreeRegion`,
  `isPolyStableWith_simpleFFreeRegion`,
  `perturbationRatio_le_of_isFullyFFreeGraphic_verySimpleFFreeRegion`,
  `isPolyStableWith_verySimpleFFreeRegion`,
  `bipartitePerturbationRatio_le_of_isFullyBipartiteGraphic_verySimpleBipartiteRegion`,
  `isPolyStableOn_verySimpleBipartiteRegion`
- `isPStable_of_subset_fullyFFreeGraphic_basicRegions`, `fullyFFreeGraphicSimpleFamily`,
  `isPStable_fullyFFreeGraphicSimpleFamily`, `fullyFFreeGraphicVerySimpleFamily`,
  `isPStable_fullyFFreeGraphicVerySimpleFamily`, `tm_main_nonvacuous_fin6_fin5`

## Source correspondence

- `paper2-arXiv.tex`, Section 4 (`\label{sec:forbid}`):
  - Theorem `\label{tm:main}` / `\label{th:stable}` (`L639-651`, proof `L1688-1737`):
    `flipAltPath`, `padFive`, `padFive_injective`,
    `perturbationRatio_le_of_isFullyFFreeGraphicOn_basicRegion`,
    `perturbationRatio_le_of_isFullyFFreeGraphicOn_basicFFreeRegion`.
  - Union extension to simple and very simple regions (`L637`, `L652`):
    `perturbationRatio_le_of_isFullyFFreeGraphic_simpleFFreeRegion`,
    `isPolyStableWith_simpleFFreeRegion`,
    `perturbationRatio_le_of_isFullyFFreeGraphic_verySimpleFFreeRegion`,
    `isPolyStableWith_verySimpleFFreeRegion`,
    `isPStable_of_subset_fullyFFreeGraphic_basicRegions`,
    `isPStable_fullyFFreeGraphicSimpleFamily`,
    `isPStable_fullyFFreeGraphicVerySimpleFamily`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_35777

open SimpleGraph

/-! ### 1. Flipping Along an Edge-Abundant Alternating Path -/

/-- Consecutive non-edge pairs `(u_{i+1}, w_i)` along an edge-abundant alternating walk `pairs`. -/
def altPathNonEdges {U W : Type*} (pairs : List (U × W)) : List (U × W) :=
  pairs.zipWith (fun a b ↦ (b.1, a.2)) pairs.tail

lemma altPathNonEdges_def {U W : Type*} (pairs : List (U × W)) :
    altPathNonEdges pairs = pairs.zipWith (fun a b ↦ (b.1, a.2)) pairs.tail := by
  unfold altPathNonEdges; rfl

@[simp] theorem altPathNonEdges_nil {U W : Type*} :
    altPathNonEdges ([] : List (U × W)) = [] := by
  unfold altPathNonEdges; rfl

@[simp] theorem altPathNonEdges_singleton {U W : Type*} (p : U × W) :
    altPathNonEdges [p] = [] := by
  unfold altPathNonEdges; rfl

@[simp] theorem altPathNonEdges_cons_cons {U W : Type*} (a b : U × W) (t : List (U × W)) :
    altPathNonEdges (a :: b :: t) = (b.1, a.2) :: altPathNonEdges (b :: t) := by
  unfold altPathNonEdges; rfl

/-- Every pair in `altPathNonEdges pairs` is a non-edge of `(G, F)` when `pairs` satisfies the
alternating chain condition. -/
theorem isNonEdge_of_mem_altPathNonEdges {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} : ∀ {pairs : List (U × W)},
    pairs.IsChain (fun a b ↦ IsNonEdge G F b.1 a.2) →
    ∀ {q : U × W}, q ∈ altPathNonEdges pairs → IsNonEdge G F q.1 q.2
  | [], _, _, hq => by simp at hq
  | [_], _, _, hq => by simp at hq
  | a :: b :: t, hchain, q, hq => by
    rw [List.isChain_cons_cons] at hchain
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hchain.1
    · exact isNonEdge_of_mem_altPathNonEdges hchain.2 hq'

private lemma map_fst_altPathNonEdges {U W : Type*} : ∀ (pairs : List (U × W)),
    (altPathNonEdges pairs).map Prod.fst = pairs.tail.map Prod.fst
  | [] => by simp
  | [_] => by simp
  | _ :: b :: t => by
    simp only [altPathNonEdges_cons_cons, List.map_cons, List.tail_cons]
    exact congrArg (b.1 :: ·) (map_fst_altPathNonEdges (b :: t))

private lemma map_snd_altPathNonEdges {U W : Type*} : ∀ (pairs : List (U × W)),
    (altPathNonEdges pairs).map Prod.snd = pairs.dropLast.map Prod.snd
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    simp only [altPathNonEdges_cons_cons, List.map_cons,
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t)]
    exact congrArg (a.2 :: ·) (map_snd_altPathNonEdges (b :: t))

/-- Predicate selecting bipartite pairs `(u, w)` toggled when flipping along `pairs`. -/
def AltPathToggle {U W : Type*} (pairs : List (U × W)) (u : U) (w : W) : Prop :=
  (u, w) ∈ pairs ∨ (u, w) ∈ altPathNonEdges pairs

lemma altPathToggle_def {U W : Type*} (pairs : List (U × W)) (u : U) (w : W) :
    AltPathToggle pairs u w ↔ (u, w) ∈ pairs ∨ (u, w) ∈ altPathNonEdges pairs := by
  unfold AltPathToggle; rfl

/-- Graph obtained by flipping adjacency on all edge pairs and consecutive non-edge pairs of
`pairs`. -/
def flipAltPath {U W : Type*} (G : SimpleGraph (U ⊕ W)) (pairs : List (U × W)) :
    SimpleGraph (U ⊕ W) where
  Adj x y := match x, y with
    | .inl u, .inr w => ¬ (G.Adj (.inl u) (.inr w) ↔ AltPathToggle pairs u w)
    | .inr w, .inl u => ¬ (G.Adj (.inl u) (.inr w) ↔ AltPathToggle pairs u w)
    | .inl u₁, .inl u₂ => G.Adj (.inl u₁) (.inl u₂)
    | .inr w₁, .inr w₂ => G.Adj (.inr w₁) (.inr w₂)
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact G.loopless.irrefl _ h⟩

@[simp] theorem flipAltPath_adj_inl_inr {U W : Type*} (G : SimpleGraph (U ⊕ W))
    (pairs : List (U × W)) (u : U) (w : W) :
    (flipAltPath G pairs).Adj (.inl u) (.inr w) ↔
      ¬ (G.Adj (.inl u) (.inr w) ↔ AltPathToggle pairs u w) := by
  unfold flipAltPath; rfl

/-- Flipping twice along the same list `pairs` recovers the original graph `G`. -/
@[simp] theorem flipAltPath_flipAltPath {U W : Type*} (G : SimpleGraph (U ⊕ W))
    (pairs : List (U × W)) : flipAltPath (flipAltPath G pairs) pairs = G := by
  ext x y
  cases x <;> cases y
  · unfold flipAltPath; rfl
  · unfold flipAltPath; dsimp only; tauto
  · rw [G.adj_comm]; unfold flipAltPath; dsimp only; tauto
  · unfold flipAltPath; rfl

/-- `flipAltPath` preserves bipartiteness on `(U, W)`. -/
theorem isBipartiteOn_flipAltPath {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    (hG : IsBipartiteOn G) (pairs : List (U × W)) : IsBipartiteOn (flipAltPath G pairs) := by
  rw [isBipartiteOn_iff]
  exact ⟨fun u₁ u₂ h ↦ hG.not_adj_inl u₁ u₂ (by simpa [flipAltPath] using h),
    fun w₁ w₂ h ↦ hG.not_adj_inr w₁ w₂ (by simpa [flipAltPath] using h)⟩

/-- Along an edge-abundant alternating path `pairs`, `flipAltPath G pairs` removes the edges in
`pairs` and adds the non-edges in `altPathNonEdges pairs`. -/
theorem flipAltPath_adj_inl_inr_of_altPath {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} {pairs : List (U × W)}
    (hp : IsEdgeAbundantAltPath G F u_p w_q pairs) (u : U) (w : W) :
    (flipAltPath G pairs).Adj (.inl u) (.inr w) ↔
      (G.Adj (.inl u) (.inr w) ∧ (u, w) ∉ pairs) ∨ (u, w) ∈ altPathNonEdges pairs := by
  have h1 : (u, w) ∈ pairs → G.Adj (.inl u) (.inr w) := fun h ↦ hp.adj_of_mem h
  have h2 : (u, w) ∈ altPathNonEdges pairs → ¬ G.Adj (.inl u) (.inr w) :=
    fun h ↦ (isNonEdge_of_mem_altPathNonEdges hp.isChain h).not_adj
  simp only [flipAltPath_adj_inl_inr, altPathToggle_def]
  tauto

/-- Flipping an `F`-free bipartite graph `G` along an edge-abundant alternating path preserves
`IsFFreeBipartite`. -/
theorem isFFreeBipartite_flipAltPath {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} {pairs : List (U × W)}
    (hGF : IsFFreeBipartite G F) (hp : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    IsFFreeBipartite (flipAltPath G pairs) F := by
  rw [isFFreeBipartite_iff]
  refine ⟨isBipartiteOn_flipAltPath hGF.isBipartiteOn pairs, hGF.isPartialMatching,
    fun u w huw hadj ↦ ?_⟩
  rcases (flipAltPath_adj_inl_inr_of_altPath hp u w).mp hadj with ⟨hadjG, _⟩ | hnon
  · exact hGF.not_adj_of_mem huw hadjG
  · exact (isNonEdge_of_mem_altPathNonEdges hp.isChain hnon).not_mem huw

private lemma inj_on_of_nodup_map {α β : Type*} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ ⦃x⦄, x ∈ l → ∀ ⦃y⦄, y ∈ l → f x = f y → x = y
  | [], _, _, hx, _, _, _ => by cases hx
  | a :: t, hnodup, x, hx, y, hy, hfeq => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
    · rfl
    · exact absurd (hfeq ▸ List.mem_map_of_mem hyt) hnodup.1
    · exact absurd (hfeq.symm ▸ List.mem_map_of_mem hxt) hnodup.1
    · exact inj_on_of_nodup_map hnodup.2 hxt hyt hfeq

private lemma ncard_fiber_fst_of_nodup {U W : Type*} (l : List (U × W))
    (hnodup : (l.map Prod.fst).Nodup) (u : U) [Decidable (u ∈ l.map Prod.fst)] :
    {w : W | (u, w) ∈ l}.ncard = if u ∈ l.map Prod.fst then 1 else 0 := by
  split_ifs with hu
  · obtain ⟨⟨u', w₀⟩, hmem, heq⟩ := List.mem_map.mp hu
    dsimp only at heq; subst heq
    have hset : {w : W | (u', w) ∈ l} = {w₀} := Set.ext fun w ↦
      ⟨fun hw ↦ (Prod.mk.inj (inj_on_of_nodup_map hnodup hw hmem rfl)).2,
       fun hw ↦ (Set.mem_singleton_iff.mp hw).symm ▸ hmem⟩
    rw [hset, Set.ncard_singleton]
  · have hset : {w : W | (u, w) ∈ l} = ∅ := Set.ext fun w ↦
      ⟨fun hw ↦ absurd (List.mem_map_of_mem (f := Prod.fst) hw) hu, False.elim⟩
    rw [hset, Set.ncard_empty]

private lemma ncard_fiber_snd_of_nodup {U W : Type*} (l : List (U × W))
    (hnodup : (l.map Prod.snd).Nodup) (w : W) [Decidable (w ∈ l.map Prod.snd)] :
    {u : U | (u, w) ∈ l}.ncard = if w ∈ l.map Prod.snd then 1 else 0 := by
  split_ifs with hw
  · obtain ⟨⟨u₀, w'⟩, hmem, heq⟩ := List.mem_map.mp hw
    dsimp only at heq; subst heq
    have hset : {u : U | (u, w') ∈ l} = {u₀} := Set.ext fun u ↦
      ⟨fun hu ↦ (Prod.mk.inj (inj_on_of_nodup_map hnodup hu hmem rfl)).1,
       fun hu ↦ (Set.mem_singleton_iff.mp hu).symm ▸ hmem⟩
    rw [hset, Set.ncard_singleton]
  · have hset : {u : U | (u, w) ∈ l} = ∅ := Set.ext fun u ↦
      ⟨fun hu ↦ absurd (List.mem_map_of_mem (f := Prod.snd) hu) hw, False.elim⟩
    rw [hset, Set.ncard_empty]

private lemma nodup_append_singleton_iff {α : Type*} :
    ∀ (l : List α) (x : α), (l ++ [x]).Nodup ↔ l.Nodup ∧ x ∉ l
  | [], x => by simp
  | a :: t, x => by
    simp only [List.cons_append, List.nodup_cons, List.mem_append,
      List.mem_cons, nodup_append_singleton_iff t x]
    tauto

/-- Flipping `G` along an edge-abundant alternating path from `u_p` to `w_q` decrements
`leftDeg G u_p` by `1` and leaves all other left-class degrees unchanged. -/
theorem leftDeg_flipAltPath {U W : Type*} [Finite W] [DecidableEq U]
    {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {C : U → ℕ} {u_p : U} {w_q : W}
    {pairs : List (U × W)} (hleft : leftDeg G = perturbSeq C u_p)
    (hp : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    leftDeg (flipAltPath G pairs) = C := by
  classical
  ext u
  let NG : Set W := {w | G.Adj (.inl u) (.inr w)}
  let NF : Set W := {w | (flipAltPath G pairs).Adj (.inl u) (.inr w)}
  let Eu : Set W := {w | (u, w) ∈ pairs}
  let Au : Set W := {w | (u, w) ∈ altPathNonEdges pairs}
  have hNF_eq : NF = (NG \ Eu) ∪ Au :=
    Set.ext fun w ↦ flipAltPath_adj_inl_inr_of_altPath hp u w
  have hNG_eq : NG = (NG \ Eu) ∪ Eu := Set.ext fun w ↦
    ⟨fun h ↦ by by_cases he : (u, w) ∈ pairs <;> [exact .inr he; exact .inl ⟨h, he⟩],
      fun h ↦ h.elim And.left fun he ↦ hp.adj_of_mem he⟩
  have hdisj_A : Disjoint (NG \ Eu) Au := Set.disjoint_left.mpr fun w hwG hwA ↦
    (isNonEdge_of_mem_altPathNonEdges hp.isChain hwA).not_adj hwG.1
  have hcard_NF : NF.ncard = (NG \ Eu).ncard + Au.ncard := by
    rw [hNF_eq, Set.ncard_union_eq hdisj_A (Set.toFinite _) (Set.toFinite _)]
  have hcard_NG : NG.ncard = (NG \ Eu).ncard + Eu.ncard := by
    conv_lhs => rw [hNG_eq]
    exact Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _)
  have hbal : leftDeg (flipAltPath G pairs) u + Eu.ncard = leftDeg G u + Au.ncard := by
    change NF.ncard + Eu.ncard = NG.ncard + Au.ncard; omega
  have hfst := hp.nodup_fst
  have hhead := hp.head_fst
  cases pairs with
  | nil => exact absurd rfl hp.ne_nil
  | cons p₀ t =>
    simp only [List.head_cons] at hhead
    rw [List.map_cons, hhead, List.nodup_cons] at hfst
    have hAu_map : (altPathNonEdges (p₀ :: t)).map Prod.fst = t.map Prod.fst :=
      map_fst_altPathNonEdges (p₀ :: t)
    have hEu : Eu.ncard = if u ∈ u_p :: t.map Prod.fst then 1 else 0 := by
      simpa only [List.map_cons, hhead] using ncard_fiber_fst_of_nodup (p₀ :: t) hp.nodup_fst u
    have hAu : Au.ncard = if u ∈ t.map Prod.fst then 1 else 0 := by
      have h := ncard_fiber_fst_of_nodup (altPathNonEdges (p₀ :: t)) (hAu_map ▸ hfst.2) u
      simpa only [hAu_map] using h
    by_cases hu : u = u_p
    · subst hu
      rw [hleft, perturbSeq_self] at hbal
      simp only [List.mem_cons, true_or, ↓reduceIte, hfst.1] at hEu hAu
      omega
    · rw [hleft, perturbSeq_of_ne _ hu] at hbal
      simp only [List.mem_cons, hu, false_or] at hEu
      omega

/-- Flipping `G` along an edge-abundant alternating path from `u_p` to `w_q` decrements
`rightDeg G w_q` by `1` and leaves all other right-class degrees unchanged. -/
theorem rightDeg_flipAltPath {U W : Type*} [Finite U] [DecidableEq W]
    {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {D : W → ℕ} {u_p : U} {w_q : W}
    {pairs : List (U × W)} (hright : rightDeg G = perturbSeq D w_q)
    (hp : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    rightDeg (flipAltPath G pairs) = D := by
  classical
  ext w
  let NG : Set U := {u | G.Adj (.inl u) (.inr w)}
  let NF : Set U := {u | (flipAltPath G pairs).Adj (.inl u) (.inr w)}
  let Ew : Set U := {u | (u, w) ∈ pairs}
  let Aw : Set U := {u | (u, w) ∈ altPathNonEdges pairs}
  have hNF_eq : NF = (NG \ Ew) ∪ Aw :=
    Set.ext fun u ↦ flipAltPath_adj_inl_inr_of_altPath hp u w
  have hNG_eq : NG = (NG \ Ew) ∪ Ew := Set.ext fun u ↦
    ⟨fun h ↦ by by_cases he : (u, w) ∈ pairs <;> [exact .inr he; exact .inl ⟨h, he⟩],
      fun h ↦ h.elim And.left fun he ↦ hp.adj_of_mem he⟩
  have hdisj_A : Disjoint (NG \ Ew) Aw := Set.disjoint_left.mpr fun u huG huA ↦
    (isNonEdge_of_mem_altPathNonEdges hp.isChain huA).not_adj huG.1
  have hcard_NF : NF.ncard = (NG \ Ew).ncard + Aw.ncard := by
    rw [hNF_eq, Set.ncard_union_eq hdisj_A (Set.toFinite _) (Set.toFinite _)]
  have hcard_NG : NG.ncard = (NG \ Ew).ncard + Ew.ncard := by
    conv_lhs => rw [hNG_eq]
    exact Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _)
  have hbal : rightDeg (flipAltPath G pairs) w + Ew.ncard = rightDeg G w + Aw.ncard := by
    change NF.ncard + Ew.ncard = NG.ncard + Aw.ncard; omega
  have hp_split : pairs.dropLast ++ [pairs.getLast hp.ne_nil] = pairs :=
    List.dropLast_append_getLast hp.ne_nil
  have hsnd_map : pairs.map Prod.snd = (pairs.dropLast.map Prod.snd) ++ [w_q] := by
    conv_lhs => rw [← hp_split]
    simp [hp.getLast_snd]
  have hsnd_nodup : (pairs.dropLast.map Prod.snd).Nodup ∧ w_q ∉ pairs.dropLast.map Prod.snd :=
    (nodup_append_singleton_iff _ _).mp (hsnd_map ▸ hp.nodup_snd)
  have hAw_map : (altPathNonEdges pairs).map Prod.snd = pairs.dropLast.map Prod.snd :=
    map_snd_altPathNonEdges pairs
  have hEw : Ew.ncard = if w ∈ (pairs.dropLast.map Prod.snd) ++ [w_q] then 1 else 0 := by
    have h := ncard_fiber_snd_of_nodup pairs hp.nodup_snd w
    simpa only [hsnd_map] using h
  have hAw : Aw.ncard = if w ∈ pairs.dropLast.map Prod.snd then 1 else 0 := by
    have h := ncard_fiber_snd_of_nodup (altPathNonEdges pairs) (hAw_map ▸ hsnd_nodup.1) w
    simpa only [hAw_map] using h
  by_cases hw : w = w_q
  · subst hw
    rw [hright, perturbSeq_self] at hbal
    simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte, hsnd_nodup.2] at hEw hAw
    omega
  · rw [hright, perturbSeq_of_ne _ hw] at hbal
    simp only [List.mem_append, List.mem_singleton, hw, or_false] at hEw
    omega

/-- Flipping any `G ∈ fFreeRealizations (perturbSeq C u_p) (perturbSeq D w_q) F` along an
edge-abundant alternating path from `u_p` to `w_q` yields an `F`-free realization of `(C, D)`. -/
theorem flipAltPath_mem_fFreeRealizations {U W : Type*} [Finite U] [Finite W]
    [DecidableEq U] [DecidableEq W] {C : U → ℕ} {D : W → ℕ} {F : Set (U × W)}
    {u_p : U} {w_q : W} {G : SimpleGraph (U ⊕ W)} {pairs : List (U × W)}
    (hG : G ∈ fFreeRealizations (perturbSeq C u_p) (perturbSeq D w_q) F)
    (hp : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    flipAltPath G pairs ∈ fFreeRealizations C D F := by
  obtain ⟨hGF, hleft, hright⟩ := mem_fFreeRealizations_iff.mp hG
  exact mem_fFreeRealizations_iff.mpr ⟨isFFreeBipartite_flipAltPath hGF hp,
    leftDeg_flipAltPath hleft hp, rightDeg_flipAltPath hright hp⟩

/-! ### 2. Injective `5`-Tuple Padding of `9`-Witness Paths -/

/-- Any `9`-witness path `pairs` satisfies `1 ≤ pairs.length ∧ pairs.length ≤ 5`. -/
theorem length_bounds_of_isWitnessPath9 {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} {pairs : List (U × W)}
    (hp : IsWitnessPath G F 9 u_p w_q pairs) :
    1 ≤ pairs.length ∧ pairs.length ≤ 5 := by
  have hpos := List.length_pos_of_ne_nil hp.1.ne_nil
  have hle := hp.2
  rw [altTrailLength_def] at hle
  omega

/-- Pads a nonempty list `l` to a `5`-tuple `Fin 5 → α` by repeating `l.getLast hne`.
-/
def padFive {α : Type*} (l : List α) (hne : l ≠ []) : Fin 5 → α :=
  fun i ↦ if h : i.1 < l.length then l[i.1] else l.getLast hne

lemma padFive_def {α : Type*} (l : List α) (hne : l ≠ []) (i : Fin 5) :
    padFive l hne i = if h : i.1 < l.length then l[i.1] else l.getLast hne := by
  unfold padFive; rfl

private lemma getLast_eq_getElem_sub_one {α : Type*} :
    ∀ (l : List α) (hne : l ≠ []),
      l.getLast hne = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
  | [_], _ => rfl
  | _ :: b :: t, _ => getLast_eq_getElem_sub_one (b :: t) (List.cons_ne_nil b t)

private lemma eq_of_nodup_getElem {α : Type*} : ∀ {l : List α}, l.Nodup →
    ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: _, hnodup, 0, _ + 1, _, _, heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq ▸ List.getElem_mem _) (List.nodup_cons.mp hnodup).1
  | _ :: _, hnodup, _ + 1, 0, _, _, heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq.symm ▸ List.getElem_mem _) (List.nodup_cons.mp hnodup).1
  | _ :: _, hnodup, i + 1, j + 1, hi, hj, heq => by
    simp only [List.getElem_cons_succ] at heq
    exact congrArg (· + 1) (eq_of_nodup_getElem (List.nodup_cons.mp hnodup).2
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private lemma length_le_of_padFive_eq {α : Type*} {l₁ l₂ : List α}
    {hne₁ : l₁ ≠ []} {hne₂ : l₂ ≠ []} (hl₂ : l₂.length ≤ 5) (hnodup₂ : l₂.Nodup)
    (hpad : padFive l₁ hne₁ = padFive l₂ hne₂) : l₂.length ≤ l₁.length := by
  by_contra hlt
  have hpos₁ : 1 ≤ l₁.length := List.length_pos_of_ne_nil hne₁
  let k := l₁.length - 1
  have hk₁ : k < l₁.length := by omega
  have hk₂ : k < l₂.length := by omega
  have hk₂' : k + 1 < l₂.length := by omega
  have hnk₁ : ¬ k + 1 < l₁.length := by omega
  have heq1 := congrFun hpad ⟨k, by omega⟩
  simp only [padFive_def, hk₁, hk₂, ↓reduceDIte] at heq1
  rw [← getLast_eq_getElem_sub_one l₁ hne₁] at heq1
  have heq2 := congrFun hpad ⟨k + 1, by omega⟩
  simp only [padFive_def, hnk₁, hk₂', ↓reduceDIte] at heq2
  have hidx := eq_of_nodup_getElem hnodup₂ hk₂ hk₂' (heq1.symm.trans heq2)
  omega

/-- Repeating the last entry to pad nonempty duplicate-free lists of length at most `5` is
injective. -/
theorem padFive_injective {α : Type*} {l₁ l₂ : List α} {hne₁ : l₁ ≠ []} {hne₂ : l₂ ≠ []}
    (hl₁ : l₁.length ≤ 5) (hl₂ : l₂.length ≤ 5) (hnodup₁ : l₁.Nodup) (hnodup₂ : l₂.Nodup)
    (hpad : padFive l₁ hne₁ = padFive l₂ hne₂) : l₁ = l₂ := by
  have hlen : l₁.length = l₂.length := le_antisymm
    (length_le_of_padFive_eq hl₁ hnodup₁ hpad.symm)
    (length_le_of_padFive_eq hl₂ hnodup₂ hpad)
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hi := congrFun hpad ⟨i, hi₁.trans_le hl₁⟩
  simpa only [padFive_def, hi₁, hi₂, ↓reduceDIte] using hi

private lemma zip_map_fst_snd {U W : Type*} : ∀ (pairs : List (U × W)),
    List.zip (pairs.map Prod.fst) (pairs.map Prod.snd) = pairs
  | [] => rfl
  | (u, w) :: t => congrArg ((u, w) :: ·) (zip_map_fst_snd t)

private lemma map_ne_nil {α β : Type*} (f : α → β) {l : List α} (h : l ≠ []) : l.map f ≠ [] :=
  fun hm ↦ h (List.map_eq_nil_iff.mp hm)

/-- From the flipped graph `flipAltPath G pairs` and the two `5`-tuple paddings of `pairs`, one
uniquely recovers `pairs`, its endpoints `(u_p, w_q)`, and the original graph `G`. -/
theorem eq_of_flipAltPath_and_padFive_eq {U W : Type*} {F : Set (U × W)}
    {G₁ G₂ : SimpleGraph (U ⊕ W)} {u₁ u₂ : U} {w₁ w₂ : W} {P₁ P₂ : List (U × W)}
    (hp₁ : IsWitnessPath G₁ F 9 u₁ w₁ P₁) (hp₂ : IsWitnessPath G₂ F 9 u₂ w₂ P₂)
    {hneU₁ : P₁.map Prod.fst ≠ []} {hneU₂ : P₂.map Prod.fst ≠ []}
    {hneW₁ : P₁.map Prod.snd ≠ []} {hneW₂ : P₂.map Prod.snd ≠ []}
    (hflip : flipAltPath G₁ P₁ = flipAltPath G₂ P₂)
    (hpadU : padFive (P₁.map Prod.fst) hneU₁ = padFive (P₂.map Prod.fst) hneU₂)
    (hpadW : padFive (P₁.map Prod.snd) hneW₁ = padFive (P₂.map Prod.snd) hneW₂) :
    P₁ = P₂ ∧ u₁ = u₂ ∧ w₁ = w₂ ∧ G₁ = G₂ := by
  have hb₁ := (length_bounds_of_isWitnessPath9 hp₁).2
  have hb₂ := (length_bounds_of_isWitnessPath9 hp₂).2
  have hfst_eq : P₁.map Prod.fst = P₂.map Prod.fst :=
    padFive_injective (by simpa using hb₁) (by simpa using hb₂) hp₁.1.nodup_fst hp₂.1.nodup_fst
      hpadU
  have hsnd_eq : P₁.map Prod.snd = P₂.map Prod.snd :=
    padFive_injective (by simpa using hb₁) (by simpa using hb₂) hp₁.1.nodup_snd hp₂.1.nodup_snd
      hpadW
  have hP : P₁ = P₂ := by rw [← zip_map_fst_snd P₁, ← zip_map_fst_snd P₂, hfst_eq, hsnd_eq]
  subst hP
  have hu : u₁ = u₂ := Option.some.inj (hp₁.1.2.1.symm.trans hp₂.1.2.1)
  have hw : w₁ = w₂ := Option.some.inj (hp₁.1.2.2.1.symm.trans hp₂.1.2.2.1)
  have hG : G₁ = G₂ := by
    rw [← flipAltPath_flipAltPath G₁ P₁, hflip, flipAltPath_flipAltPath]
  exact ⟨rfl, hu, hw, hG⟩

/-! ### 3. Theorem `tm:main` / `th:stable` and Union Extensions -/

private lemma card_prod_pow_five_le_eval_X_pow_ten (n m : ℕ) :
    ((n * m : ℕ) : ℝ) ^ 5 ≤ ((Polynomial.X : Polynomial ℝ) ^ 10).eval ((n + m : ℕ) : ℝ) := by
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  have hnm : (n * m : ℕ) ≤ (n + m) ^ 2 := by nlinarith
  have hpow : ((n * m : ℕ) ^ 5 : ℕ) ≤ ((n + m) ^ 10 : ℕ) :=
    calc (n * m) ^ 5 ≤ ((n + m) ^ 2) ^ 5 := Nat.pow_le_pow_left hnm 5
      _ = (n + m) ^ 10 := by ring
  exact_mod_cast hpow

/-- **The `(n m)^5` perturbation theorem (polymorphic `basicRegion` form)**: if
`basicRegion s γ₁ γ₂ δ₁ δ₂` on finite vertex classes `(U, W)` is fully `F`-free graphic, then every
`(C, D) ∈ basicRegion s γ₁ γ₂ δ₁ δ₂` satisfies
`perturbationRatio C D F ≤ ((Fintype.card U * Fintype.card W : ℕ) : ℝ) ^ 5`. -/
theorem perturbationRatio_le_of_isFullyFFreeGraphicOn_basicRegion {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {s γ₁ γ₂ δ₁ δ₂ : ℕ}
    {C : U → ℕ} {D : W → ℕ} {F : Set (U × W)}
    (hfull : IsFullyFFreeGraphicOn (basicRegion s γ₁ γ₂ δ₁ δ₂) F)
    (hmem : (C, D) ∈ basicRegion s γ₁ γ₂ δ₁ δ₂) :
    perturbationRatio C D F ≤ ((Fintype.card U * Fintype.card W : ℕ) : ℝ) ^ 5 := by
  classical
  have hgraphic : IsFFreeGraphic C D F := hfull (C, D) hmem
  rw [perturbationRatio_le_iff hgraphic]
  suffices hnat :
      (∑ u : U, ∑ w : W, (fFreeRealizations (perturbSeq C u) (perturbSeq D w) F).ncard) ≤
        (Fintype.card U * Fintype.card W) ^ 5 * (fFreeRealizations C D F).ncard by
    exact_mod_cast hnat
  by_cases hU : Nonempty U
  · by_cases hW : Nonempty W
    · obtain ⟨u₀⟩ := hU; obtain ⟨w₀⟩ := hW
      let S : U → W → Finset (SimpleGraph (U ⊕ W)) := fun u w ↦
        (fFreeRealizations_finite (perturbSeq C u) (perturbSeq D w) F).toFinset
      let T : Finset (SimpleGraph (U ⊕ W)) := (fFreeRealizations_finite C D F).toFinset
      let Omega : Finset (Σ p : U × W, SimpleGraph (U ⊕ W)) :=
        (univ : Finset (U × W)).sigma fun p ↦ S p.1 p.2
      let Target : Finset (SimpleGraph (U ⊕ W) × (Fin 5 → U) × (Fin 5 → W)) :=
        T ×ˢ (univ : Finset (Fin 5 → U)) ×ˢ (univ : Finset (Fin 5 → W))
      have hOmega_mem : ∀ x ∈ Omega,
          x.2 ∈ fFreeRealizations (perturbSeq C x.1.1) (perturbSeq D x.1.2) F := fun x hx ↦
        (Set.Finite.mem_toFinset _).mp (Finset.mem_sigma.mp hx).2
      let enc : (Σ p : U × W, SimpleGraph (U ⊕ W)) →
          SimpleGraph (U ⊕ W) × (Fin 5 → U) × (Fin 5 → W) := fun x ↦
        if hx : x ∈ Omega then
          let hwit := exists_witnessPath9_of_isFullyFFreeGraphicOn_basicRegion hfull hmem
            (hOmega_mem x hx)
          let P := hwit.choose
          have hP : IsWitnessPath x.2 F 9 x.1.1 x.1.2 P := hwit.choose_spec
          (flipAltPath x.2 P,
            padFive (P.map Prod.fst) (map_ne_nil Prod.fst hP.1.ne_nil),
            padFive (P.map Prod.snd) (map_ne_nil Prod.snd hP.1.ne_nil))
        else (x.2, fun _ ↦ u₀, fun _ ↦ w₀)
      have henc_maps : ∀ x ∈ Omega, enc x ∈ Target := fun x hx ↦ by
        simp only [enc, hx, ↓reduceDIte, Target, mem_product, mem_univ, and_true, T,
          Set.Finite.mem_toFinset]
        exact flipAltPath_mem_fFreeRealizations (hOmega_mem x hx)
          (exists_witnessPath9_of_isFullyFFreeGraphicOn_basicRegion hfull hmem
            (hOmega_mem x hx)).choose_spec.1
      have henc_inj : ∀ x₁ ∈ Omega, ∀ x₂ ∈ Omega, enc x₁ = enc x₂ → x₁ = x₂ := by
        rintro ⟨⟨u₁, w₁⟩, G₁⟩ hx₁ ⟨⟨u₂, w₂⟩, G₂⟩ hx₂ heq
        simp only [enc, hx₁, hx₂, ↓reduceDIte, Prod.mk.injEq] at heq
        obtain ⟨_, rfl, rfl, rfl⟩ := eq_of_flipAltPath_and_padFive_eq
          (exists_witnessPath9_of_isFullyFFreeGraphicOn_basicRegion hfull hmem
            (hOmega_mem _ hx₁)).choose_spec
          (exists_witnessPath9_of_isFullyFFreeGraphicOn_basicRegion hfull hmem
            (hOmega_mem _ hx₂)).choose_spec
          heq.1 heq.2.1 heq.2.2
        rfl
      have hcard_le : Omega.card ≤ Target.card :=
        Finset.card_le_card_of_injOn enc henc_maps henc_inj
      have hOmega_card : Omega.card =
          ∑ u : U, ∑ w : W, (fFreeRealizations (perturbSeq C u) (perturbSeq D w) F).ncard := by
        rw [Finset.card_sigma, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        exact (Set.ncard_eq_toFinset_card _ _).symm
      have hTarget_card : Target.card =
          (Fintype.card U * Fintype.card W) ^ 5 * (fFreeRealizations C D F).ncard := by
        simp only [Target, Finset.card_product, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, T]
        rw [← Set.ncard_eq_toFinset_card _ (fFreeRealizations_finite C D F)]
        ring
      rwa [hOmega_card, hTarget_card] at hcard_le
    · have : IsEmpty W := not_nonempty_iff.mp hW
      simp
  · have : IsEmpty U := not_nonempty_iff.mp hU
    simp

/-- Concrete `(X : Polynomial ℝ) ^ 10` polynomial stability of any fully `F`-free graphic
`basicRegion`. -/
theorem isPolyStableOn_basicRegion {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {s γ₁ γ₂ δ₁ δ₂ : ℕ} {F : Set (U × W)}
    (hfull : IsFullyFFreeGraphicOn (basicRegion s γ₁ γ₂ δ₁ δ₂) F) :
    IsPolyStableOn (basicRegion s γ₁ γ₂ δ₁ δ₂) F ((Polynomial.X : Polynomial ℝ) ^ 10) :=
  fun _ hmem _ ↦ (perturbationRatio_le_of_isFullyFFreeGraphicOn_basicRegion hfull hmem).trans
    (card_prod_pow_five_le_eval_X_pow_ten (Fintype.card U) (Fintype.card W))

/-- **Union extension on `(U, W)`**: if every triple `(C, D, F)` in a region `R` belongs
to some fully `F`-free graphic `basicRegion`, then `perturbationRatio C D F ≤ (|U| * |W|)^5` on `R`
and `R` is `(X ^ 10)`-polynomially stable. -/
theorem isPolyStableWith_of_subset_fullyFFreeGraphic_basicRegion {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {R : Set ((U → ℕ) × (W → ℕ) × Set (U × W))}
    (hR : ∀ t ∈ R, ∃ s γ₁ γ₂ δ₁ δ₂ : ℕ,
      (t.1, t.2.1) ∈ basicRegion s γ₁ γ₂ δ₁ δ₂ ∧
        IsFullyFFreeGraphicOn (basicRegion s γ₁ γ₂ δ₁ δ₂) t.2.2) :
    IsPolyStableWith R ((Polynomial.X : Polynomial ℝ) ^ 10) := fun t ht _ ↦ by
  obtain ⟨s, γ₁, γ₂, δ₁, δ₂, hmem, hfull⟩ := hR t ht
  exact (perturbationRatio_le_of_isFullyFFreeGraphicOn_basicRegion hfull hmem).trans
    (card_prod_pow_five_le_eval_X_pow_ten (Fintype.card U) (Fintype.card W))

/-- **The `(n m)^5` perturbation theorem (`basicFFreeRegion` form on `Fin n`, `Fin m`)**:
if `basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F` is fully `F`-free graphic, then every
`(C, D) ∈ basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F` satisfies
`perturbationRatio C D F ≤ ((n * m : ℕ) : ℝ) ^ 5`. -/
theorem perturbationRatio_le_of_isFullyFFreeGraphicOn_basicFFreeRegion
    {s n γ₁ γ₂ m δ₁ δ₂ : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ} {F : Set (Fin n × Fin m)}
    (hfull : IsFullyFFreeGraphicOn (basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F) F)
    (hmem : (C, D) ∈ basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F) :
    perturbationRatio C D F ≤ ((n * m : ℕ) : ℝ) ^ 5 := by
  obtain ⟨hγ, hδ, hbip⟩ := hmem
  rw [basicFFreeRegion_eq_basicBipartiteRegion hγ hδ F, basicBipartiteRegion_eq_basicRegion]
    at hfull
  simpa only [Fintype.card_fin] using
    perturbationRatio_le_of_isFullyFFreeGraphicOn_basicRegion hfull hbip

/-- Concrete `(X : Polynomial ℝ) ^ 10` polynomial stability of any fully `F`-free graphic
`basicFFreeRegion`. -/
theorem isPolyStableOn_basicFFreeRegion {s n γ₁ γ₂ m δ₁ δ₂ : ℕ} {F : Set (Fin n × Fin m)}
    (hfull : IsFullyFFreeGraphicOn (basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F) F) :
    IsPolyStableOn (basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F) F ((Polynomial.X : Polynomial ℝ) ^ 10) :=
  fun _ hmem _ ↦
    (perturbationRatio_le_of_isFullyFFreeGraphicOn_basicFFreeRegion hfull hmem).trans
      (by simpa only [Fintype.card_fin] using card_prod_pow_five_le_eval_X_pow_ten n m)

/-- **Bipartite specialization (`F = ∅`) of the `(n m)^5` perturbation theorem on
`basicBipartiteRegion`**: if `basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂` is fully bipartite graphic,
then every `(C, D)` in it satisfies `bipartitePerturbationRatio C D ≤ ((n * m : ℕ) : ℝ) ^ 5`. -/
theorem bipartitePerturbationRatio_le_of_isFullyBipartiteGraphic_basicBipartiteRegion
    {s n γ₁ γ₂ m δ₁ δ₂ : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ}
    (hfull : IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂))
    (hmem : (C, D) ∈ basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) :
    bipartitePerturbationRatio C D ≤ ((n * m : ℕ) : ℝ) ^ 5 := by
  rw [← isFullyFFreeGraphicOn_empty_right, basicBipartiteRegion_eq_basicRegion] at hfull
  simpa only [perturbationRatio_empty, Fintype.card_fin] using
    perturbationRatio_le_of_isFullyFFreeGraphicOn_basicRegion hfull hmem

/-- Concrete `(X : Polynomial ℝ) ^ 10` polynomial stability of any fully bipartite graphic
`basicBipartiteRegion`. -/
theorem isPolyStableOn_basicBipartiteRegion {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hfull : IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂)) :
    IsPolyStableOn (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) ∅
      ((Polynomial.X : Polynomial ℝ) ^ 10) := by
  rw [← isFullyFFreeGraphicOn_empty_right, basicBipartiteRegion_eq_basicRegion] at hfull
  exact isPolyStableOn_basicRegion hfull

/-- **Union extension to `simpleFFreeRegion`**: if
`simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f` is fully `F`-free graphic, then every
`(C, D, F) ∈ simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f` satisfies
`perturbationRatio C D F ≤ ((n * m : ℕ) : ℝ) ^ 5`. -/
theorem perturbationRatio_le_of_isFullyFFreeGraphic_simpleFFreeRegion
    {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ} {F : Set (Fin n × Fin m)}
    (hfull : IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f))
    (hmem : (C, D, F) ∈ simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) :
    perturbationRatio C D F ≤ ((n * m : ℕ) : ℝ) ^ 5 := by
  obtain ⟨hPM, hcard, hbasic⟩ := mem_simpleFFreeRegion_iff.mp hmem
  exact perturbationRatio_le_of_isFullyFFreeGraphicOn_basicFFreeRegion
    ((isFullyFFreeGraphic_simpleFFreeRegion_iff s n γ₁ γ₂ m δ₁ δ₂ f).mp hfull F hPM hcard) hbasic

/-- Concrete `(X : Polynomial ℝ) ^ 10` polynomial stability of any fully `F`-free graphic
`simpleFFreeRegion`. -/
theorem isPolyStableWith_simpleFFreeRegion {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hfull : IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f)) :
    IsPolyStableWith (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f)
      ((Polynomial.X : Polynomial ℝ) ^ 10) :=
  fun _ hmem _ ↦
    (perturbationRatio_le_of_isFullyFFreeGraphic_simpleFFreeRegion hfull hmem).trans
      (by simpa only [Fintype.card_fin] using card_prod_pow_five_le_eval_X_pow_ten n m)

/-- **Union extension to `verySimpleFFreeRegion`**: if
`verySimpleFFreeRegion n γ₁ γ₂ m δ₁ δ₂ f` is fully `F`-free graphic, then every
`(C, D, F) ∈ verySimpleFFreeRegion n γ₁ γ₂ m δ₁ δ₂ f` satisfies
`perturbationRatio C D F ≤ ((n * m : ℕ) : ℝ) ^ 5`. -/
theorem perturbationRatio_le_of_isFullyFFreeGraphic_verySimpleFFreeRegion
    {n γ₁ γ₂ m δ₁ δ₂ f : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ} {F : Set (Fin n × Fin m)}
    (hfull : IsFullyFFreeGraphic (verySimpleFFreeRegion n γ₁ γ₂ m δ₁ δ₂ f))
    (hmem : (C, D, F) ∈ verySimpleFFreeRegion n γ₁ γ₂ m δ₁ δ₂ f) :
    perturbationRatio C D F ≤ ((n * m : ℕ) : ℝ) ^ 5 := by
  obtain ⟨s, hs, hsimple⟩ := mem_verySimpleFFreeRegion_iff.mp hmem
  have hfull_s : IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) :=
    fun t ht ↦ hfull t (mem_verySimpleFFreeRegion_iff.mpr ⟨s, hs, ht⟩)
  exact perturbationRatio_le_of_isFullyFFreeGraphic_simpleFFreeRegion hfull_s hsimple

/-- Concrete `(X : Polynomial ℝ) ^ 10` polynomial stability of any fully `F`-free graphic
`verySimpleFFreeRegion`. -/
theorem isPolyStableWith_verySimpleFFreeRegion {n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hfull : IsFullyFFreeGraphic (verySimpleFFreeRegion n γ₁ γ₂ m δ₁ δ₂ f)) :
    IsPolyStableWith (verySimpleFFreeRegion n γ₁ γ₂ m δ₁ δ₂ f)
      ((Polynomial.X : Polynomial ℝ) ^ 10) :=
  fun _ hmem _ ↦
    (perturbationRatio_le_of_isFullyFFreeGraphic_verySimpleFFreeRegion hfull hmem).trans
      (by simpa only [Fintype.card_fin] using card_prod_pow_five_le_eval_X_pow_ten n m)

/-- **Union extension to `verySimpleBipartiteRegion` (`F = ∅`)**: if
`verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂` is fully bipartite graphic, then every `(C, D)` in it
satisfies `bipartitePerturbationRatio C D ≤ ((n * m : ℕ) : ℝ) ^ 5`. -/
theorem bipartitePerturbationRatio_le_of_isFullyBipartiteGraphic_verySimpleBipartiteRegion
    {n γ₁ γ₂ m δ₁ δ₂ : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ}
    (hfull : IsFullyBipartiteGraphic (verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂))
    (hmem : (C, D) ∈ verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂) :
    bipartitePerturbationRatio C D ≤ ((n * m : ℕ) : ℝ) ^ 5 := by
  obtain ⟨s, hs, hbasic⟩ := mem_verySimpleBipartiteRegion_iff.mp hmem
  have hfull_s : IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) :=
    fun p hp ↦ hfull p (mem_verySimpleBipartiteRegion_iff.mpr ⟨s, hs, hp⟩)
  exact bipartitePerturbationRatio_le_of_isFullyBipartiteGraphic_basicBipartiteRegion hfull_s hbasic

/-- Concrete `(X : Polynomial ℝ) ^ 10` polynomial stability of any fully bipartite graphic
`verySimpleBipartiteRegion`. -/
theorem isPolyStableOn_verySimpleBipartiteRegion {n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hfull : IsFullyBipartiteGraphic (verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂)) :
    IsPolyStableOn (verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂) ∅
      ((Polynomial.X : Polynomial ℝ) ^ 10) :=
  fun _ hmem _ ↦
    (bipartitePerturbationRatio_le_of_isFullyBipartiteGraphic_verySimpleBipartiteRegion hfull
      hmem).trans
      (by simpa only [Fintype.card_fin] using card_prod_pow_five_le_eval_X_pow_ten n m)

/-- **General `P`-stability theorem**: any family `ℱ` of `(n, m)`
bidegree triples `(C, D, F)` in which every member belongs to some fully `F`-free graphic basic
region is `P`-stable (with universal witness polynomial `X ^ 10`). -/
theorem isPStable_of_subset_fullyFFreeGraphic_basicRegions
    {ℱ : Set (Σ n m : ℕ, (Fin n → ℕ) × (Fin m → ℕ) × Set (Fin n × Fin m))}
    (hℱ : ∀ x ∈ ℱ, ∃ s γ₁ γ₂ δ₁ δ₂ : ℕ,
      (x.2.2.1, x.2.2.2.1) ∈ basicRegion s γ₁ γ₂ δ₁ δ₂ ∧
        IsFullyFFreeGraphicOn (basicRegion s γ₁ γ₂ δ₁ δ₂) x.2.2.2.2) :
    IsPStable ℱ := by
  refine ⟨(Polynomial.X : Polynomial ℝ) ^ 10, fun x hx _ ↦ ?_⟩
  obtain ⟨s, γ₁, γ₂, δ₁, δ₂, hmem, hfull⟩ := hℱ x hx
  exact (perturbationRatio_le_of_isFullyFFreeGraphicOn_basicRegion hfull hmem).trans
    (by simpa only [Fintype.card_fin] using card_prod_pow_five_le_eval_X_pow_ten x.1 x.2.1)

/-- Universal family of all triples `(C, D, F)` belonging to any fully `F`-free graphic
`simpleFFreeRegion` across all dimensions `(n, m)` and degree/sum/matching parameters. -/
def fullyFFreeGraphicSimpleFamily :
    Set (Σ n m : ℕ, (Fin n → ℕ) × (Fin m → ℕ) × Set (Fin n × Fin m)) :=
  {x | ∃ s γ₁ γ₂ δ₁ δ₂ f : ℕ,
    IsFullyFFreeGraphic (simpleFFreeRegion s x.1 γ₁ γ₂ x.2.1 δ₁ δ₂ f) ∧
      x.2.2 ∈ simpleFFreeRegion s x.1 γ₁ γ₂ x.2.1 δ₁ δ₂ f}

/-- **Universal simple-region `P`-stability**: the class of all fully `F`-free graphic
simple regions is `P`-stable. -/
theorem isPStable_fullyFFreeGraphicSimpleFamily : IsPStable fullyFFreeGraphicSimpleFamily := by
  refine isPStable_of_subset_fullyFFreeGraphic_basicRegions fun ⟨n, m, _, _, F⟩ hx ↦ ?_
  obtain ⟨s, γ₁, γ₂, δ₁, δ₂, f, hfull, hmem⟩ := hx
  obtain ⟨hPM, hcard, hγ, hδ, hbip⟩ := hmem
  have hfull_on :=
    (isFullyFFreeGraphic_simpleFFreeRegion_iff s n γ₁ γ₂ m δ₁ δ₂ f).mp hfull F hPM hcard
  rw [basicFFreeRegion_eq_basicBipartiteRegion hγ hδ F, basicBipartiteRegion_eq_basicRegion]
    at hfull_on
  exact ⟨s, γ₁, γ₂, δ₁, δ₂, hbip, hfull_on⟩

/-- Universal family of all triples `(C, D, F)` belonging to any fully `F`-free graphic
`verySimpleFFreeRegion` across all dimensions `(n, m)` and degree/matching parameters. -/
def fullyFFreeGraphicVerySimpleFamily :
    Set (Σ n m : ℕ, (Fin n → ℕ) × (Fin m → ℕ) × Set (Fin n × Fin m)) :=
  {x | ∃ γ₁ γ₂ δ₁ δ₂ f : ℕ,
    IsFullyFFreeGraphic (verySimpleFFreeRegion x.1 γ₁ γ₂ x.2.1 δ₁ δ₂ f) ∧
      x.2.2 ∈ verySimpleFFreeRegion x.1 γ₁ γ₂ x.2.1 δ₁ δ₂ f}

/-- The class of all fully `F`-free graphic very simple regions is `P`-stable. -/
theorem isPStable_fullyFFreeGraphicVerySimpleFamily :
    IsPStable fullyFFreeGraphicVerySimpleFamily := by
  refine ⟨(Polynomial.X : Polynomial ℝ) ^ 10, fun ⟨n, m, _⟩ hx _ ↦ ?_⟩
  obtain ⟨γ₁, γ₂, δ₁, δ₂, f, hfull, hmem⟩ := hx
  exact (perturbationRatio_le_of_isFullyFFreeGraphic_verySimpleFFreeRegion hfull hmem).trans
    (card_prod_pow_five_le_eval_X_pow_ten n m)

/-! ### 4. Non-Degenerate Intended-Domain Sanity Witness -/

/-- Non-degenerate rectangular witness on `Fin 6 × Fin 5` (`n = 6 > m = 5`, non-constant sequences
`C = ![3, 2, 2, 2, 1, 1]` and `D = ![3, 2, 2, 2, 2]` with common sum `s = 11`, strict bounds `0 <
γ₂ < γ₁ < m` and `0 < δ₂ < δ₁ < n`, and nonempty partial matching `F` of size `3`) jointly
satisfying the hypotheses and `(n * m)^5` perturbation bound of the `(n m)^5` perturbation
theorem. -/
theorem tm_main_nonvacuous_fin6_fin5 :
    ∃ (C : Fin 6 → ℕ) (D : Fin 5 → ℕ) (F : Set (Fin 6 × Fin 5)),
      IsPartialMatching F ∧ F.ncard = 3 ∧
      (C, D) ∈ basicFFreeRegion 11 6 4 1 5 4 2 F ∧
      (C, D, F) ∈ simpleFFreeRegion 11 6 4 1 5 4 2 3 ∧
      IsFullyFFreeGraphic (simpleFFreeRegion 11 6 4 1 5 4 2 3) ∧
      IsFullyFFreeGraphicOn (basicFFreeRegion 11 6 4 1 5 4 2 F) F ∧
      IsFFreeGraphic C D F ∧
      perturbationRatio C D F ≤ ((6 * 5 : ℕ) : ℝ) ^ 5 := by
  let C : Fin 6 → ℕ := ![3, 2, 2, 2, 1, 1]
  let D : Fin 5 → ℕ := ![3, 2, 2, 2, 2]
  let F : Set (Fin 6 × Fin 5) := canonicalMatching 6 5 3
  have hPM : IsPartialMatching F := isPartialMatching_canonicalMatching 6 5 3
  have hcard : F.ncard = 3 := ncard_canonicalMatching (by decide : 3 ≤ min 6 5)
  have hbasic : (C, D) ∈ basicFFreeRegion 11 6 4 1 5 4 2 F := by
    rw [mem_basicFFreeRegion_iff]
    refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro j; fin_cases j <;> decide
    · decide
    · decide
  have hsimple : (C, D, F) ∈ simpleFFreeRegion 11 6 4 1 5 4 2 3 := ⟨hPM, hcard, hbasic⟩
  have hleg : IsFFreeGraphic (legSeq 6 4 1 11) (legSeq 5 4 2 11) F :=
    isFFreeGraphic_legTriple_of_legAlpha_lt_delta₂ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by rw [legAlpha_def]; decide)
  have hfull_simple : IsFullyFFreeGraphic (simpleFFreeRegion 11 6 4 1 5 4 2 3) :=
    (isFullyFFreeGraphic_simpleFFreeRegion_iff_leg (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).mpr hleg
  have hfull_basic : IsFullyFFreeGraphicOn (basicFFreeRegion 11 6 4 1 5 4 2 F) F :=
    (isFullyFFreeGraphic_simpleFFreeRegion_iff 11 6 4 1 5 4 2 3).mp hfull_simple F hPM hcard
  exact ⟨C, D, F, hPM, hcard, hbasic, hsimple, hfull_simple, hfull_basic,
    hfull_basic (C, D) hbasic,
    perturbationRatio_le_of_isFullyFFreeGraphicOn_basicFFreeRegion hfull_basic hbasic⟩

end Papers.arxiv_2610_35777
