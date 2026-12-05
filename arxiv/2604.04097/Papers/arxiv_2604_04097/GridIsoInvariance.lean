module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.BlockSignotopeUSO
import Mathlib.Tactic.FinCases

/-!
# Grid Isomorphism Invariance of Dimensions, USOs, and Admissibility

This module formalizes the invariance of polytope dimension, grid dimension, USOs, Holt–Klee
paths, admissibility, and subgrid containment under dimension-preserving grid isomorphisms
`GridIso` from Sections 1 and 2 of Sandro M. Roch, *Signotopes Induce Unique Sink Orientations on
Grids* (`arXiv:2604.04097v1`).

## Main declarations

* `Papers.arxiv_2604_04097.Subgrid.card_filter_gridAdj_eq_polytopeDim`,
  `Papers.arxiv_2604_04097.GridIso.polytopeDim_eq`,
  `Papers.arxiv_2604_04097.GridIso.gridDim_eq`: invariance of dimensions.
* `Papers.arxiv_2604_04097.GridIso.mapSubgrid`,
  `Papers.arxiv_2604_04097.GridIso.restrictSubgrid`:
  forward transfer of subgrids along `GridIso`.
* `Papers.arxiv_2604_04097.GridIso.hasHoltKleePaths_iff`,
  `Papers.arxiv_2604_04097.GridIso.isUSO_iff`,
  `Papers.arxiv_2604_04097.GridIso.isAdmissibleUSO_iff`,
  `Papers.arxiv_2604_04097.GridIso.containsOrientation_iff`,
  `Papers.arxiv_2604_04097.IsAdmissibleUSO.not_containsOrientation_doubleTwist`: invariance.
  Holt–Klee paths, USOs, admissibility, and subgrid containment.

## Source correspondence

* Section 1, lines 81–92.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-! ### 1. Grid isomorphism invariance of dimensions, USOs, and Holt–Klee paths -/
/-- File-local decidability instance for `AdjInDim`. -/
local instance instDecidableAdjInDimGridIsoInvariance {r : ℕ} (i : Fin r) (u v : Fin r → ℕ) :
    Decidable (AdjInDim i u v) :=
  inferInstanceAs (Decidable (u i ≠ v i ∧ ∀ j : Fin r, j ≠ i → u j = v j))
/-- File-local decidability instance for `GridAdj`. -/
local instance instDecidableGridAdjGridIsoInvariance {r : ℕ} (u v : Fin r → ℕ) :
    Decidable (GridAdj u v) :=
  inferInstanceAs (Decidable (∃ i : Fin r, AdjInDim i u v))
/-- File-local decidability instance for `SameDim`. -/
local instance instDecidableSameDimGridIsoInvariance {r : ℕ} (u v u' v' : Fin r → ℕ) :
    Decidable (SameDim u v u' v') :=
  inferInstanceAs (Decidable (∃ i : Fin r, AdjInDim i u v ∧ AdjInDim i u' v'))
/-- File-local decidability instance for `doubleTwist.arc`. -/
local instance instDecidableDoubleTwistArcGridIsoInvariance (u v : Fin 2 → ℕ) :
    Decidable (doubleTwist.arc u v) :=
  inferInstanceAs (Decidable ((AdjInDim 1 u v ∧ u 1 < v 1) ∨
    (AdjInDim 0 u v ∧ if u 1 = 1 then v 0 < u 0 else u 0 < v 0)))
/-- In any subgrid $S$ and for any vertex $v \in S$, the set of neighbors of $v$ in dimension $i$
within $S$ is the image of $(S_i).\mathrm{erase}\ (v_i)$ under coordinate update at $i$. -/
theorem Subgrid.filter_adjInDim_eq_image {r : ℕ} (S : Subgrid r) {v : Fin r → ℕ}
    (hv : v ∈ S.verts) (i : Fin r) :
    {w ∈ S.verts | AdjInDim i v w} = ((S.blocks i).erase (v i)).image (Function.update v i) := by
  ext w; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
  refine ⟨fun ⟨hw, hadj⟩ ↦ ⟨w i, ⟨hadj.1.symm, Subgrid.mem_verts.mp hw i⟩, hadj.eq_update.symm⟩,
    fun ⟨c, ⟨hne, hc⟩, hEq⟩ ↦ ?_⟩
  subst hEq; refine ⟨Subgrid.mem_verts.mpr fun j ↦ ?_, adjInDim_update_right hne.symm⟩
  obtain rfl | hji := eq_or_ne j i
  · simpa using hc
  · simpa [hji] using Subgrid.mem_verts.mp hv j
/-- For any vertex $v \in S$, the number of grid neighbors of $v$ in $S$ in dimension $i$ is
$|S_i| - 1$. -/
theorem Subgrid.card_filter_adjInDim {r : ℕ} (S : Subgrid r) {v : Fin r → ℕ}
    (hv : v ∈ S.verts) (i : Fin r) : #{w ∈ S.verts | AdjInDim i v w} = #(S.blocks i) - 1 := by
  rw [S.filter_adjInDim_eq_image hv i, Finset.card_image_of_injective,
    Finset.card_erase_of_mem (Subgrid.mem_verts.mp hv i)]
  intro c₁ c₂ hEq
  have h1 : Function.update v i c₁ i = c₁ := Function.update_self i c₁ v
  have h2 : Function.update v i c₂ i = c₂ := Function.update_self i c₂ v
  rw [← h1, ← h2, hEq]
/-- For any vertex $v \in S$, the degree of $v$ in the grid graph of $S$ equals
$\mathrm{polytopeDim}(S) = \sum_{i=1}^r (|S_i| - 1)$. -/
theorem Subgrid.card_filter_gridAdj_eq_polytopeDim {r : ℕ} (S : Subgrid r) {v : Fin r → ℕ}
    (hv : v ∈ S.verts) : #{w ∈ S.verts | GridAdj v w} = S.polytopeDim := by
  have hbi : {w ∈ S.verts | GridAdj v w} =
      Finset.univ.biUnion (fun i : Fin r ↦ {w ∈ S.verts | AdjInDim i v w}) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      gridAdj_def, exists_and_left]
  rw [hbi, Finset.card_biUnion, Subgrid.polytopeDim_def]
  · exact Finset.sum_congr rfl fun i _ ↦ S.card_filter_adjInDim hv i
  · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
    intro w hwi hwj; simp only [Finset.mem_filter] at hwi hwj
    exact hij (hwi.2.eq_of_adjInDim hwj.2)
/-- Any dimension-preserving grid isomorphism preserves the polytope dimension of the subgrids. -/
theorem GridIso.polytopeDim_eq {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂) :
    S₁.polytopeDim = S₂.polytopeDim := by
  rcases S₁.verts_nonempty with ⟨v, hv⟩; let u : S₁.verts := ⟨v, hv⟩
  rw [← S₁.card_filter_gridAdj_eq_polytopeDim u.2,
    ← S₂.card_filter_gridAdj_eq_polytopeDim (e.toEquiv u).2]
  refine Finset.card_bij (fun w hw ↦ (e.toEquiv ⟨w, (Finset.mem_filter.mp hw).1⟩).1) ?_ ?_ ?_
  · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
    exact Finset.mem_filter.mpr ⟨(e.toEquiv ⟨w, hwS⟩).2, (e.gridAdj_iff u ⟨w, hwS⟩).mp hadj⟩
  · intro w₁ _ w₂ _ hEq; exact congrArg Subtype.val (e.toEquiv.injective (Subtype.ext hEq))
  · intro w' hw'; rcases Finset.mem_filter.mp hw' with ⟨hw'S, hadj'⟩
    let w := e.toEquiv.symm ⟨w', hw'S⟩
    have hw_apply : e.toEquiv w = ⟨w', hw'S⟩ := e.toEquiv.apply_symm_apply ⟨w', hw'S⟩
    exact ⟨w.1, Finset.mem_filter.mpr ⟨w.2, (e.gridAdj_iff u w).mpr (hw_apply.symm ▸ hadj')⟩,
      congrArg Subtype.val hw_apply⟩
/-- Total extension of the vertex map of a grid isomorphism $e$, mapping $v \in S_1$ to $e(v)$
and vertices outside $S_1$ to $0$. -/
noncomputable def GridIso.mapVert {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂)
    (v : Fin r₁ → ℕ) : Fin r₂ → ℕ := if hv : v ∈ S₁.verts then (e.toEquiv ⟨v, hv⟩).1 else 0
theorem GridIso.mapVert_of_mem {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂)
    {v : Fin r₁ → ℕ} (hv : v ∈ S₁.verts) : e.mapVert v = (e.toEquiv ⟨v, hv⟩).1 := by
  simp [GridIso.mapVert, hv]
theorem GridIso.mapVert_mem_verts {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂)
    {v : Fin r₁ → ℕ} (hv : v ∈ S₁.verts) : e.mapVert v ∈ S₂.verts := by
  rw [e.mapVert_of_mem hv]; exact (e.toEquiv ⟨v, hv⟩).2
theorem GridIso.mapVert_injOn {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂)
    {u v : Fin r₁ → ℕ} (hu : u ∈ S₁.verts) (hv : v ∈ S₁.verts)
    (hEq : e.mapVert u = e.mapVert v) : u = v := by
  rw [e.mapVert_of_mem hu, e.mapVert_of_mem hv] at hEq
  exact congrArg Subtype.val (e.toEquiv.injective (Subtype.ext hEq))
theorem isChain_map_of_forall {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} {L : List α} {P : α → Prop} (hP : ∀ x ∈ L, P x)
    (hR : ∀ x y, P x → P y → R x y → S (f x) (f y)) (hchain : L.IsChain R) :
    (L.map f).IsChain S := by
  induction hchain with
  | nil => exact List.IsChain.nil
  | singleton a => exact List.IsChain.singleton (f a)
  | cons_cons hab hbc ih =>
    exact List.IsChain.cons_cons
      (hR _ _ (hP _ List.mem_cons_self) (hP _ (List.mem_cons_of_mem _ List.mem_cons_self)) hab)
      (ih fun x hx ↦ hP x (List.mem_cons_of_mem _ hx))
/-- Transport a simple directed path along a dimension-preserving grid isomorphism. -/
noncomputable def GridIso.mapDirPath {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂)
    {s t : S₁.verts} (p : DirPath O₁ S₁ s.1 t.1) :
    DirPath O₂ S₂ (e.toEquiv s).1 (e.toEquiv t).1 where
  support := p.support.map e.mapVert
  nodup := (List.nodup_map_iff_inj_on p.nodup).mpr fun x hx y hy ↦
    e.mapVert_injOn (p.subset_verts x hx) (p.subset_verts y hy)
  head? := by rw [List.head?_map, p.head?, Option.map_some, e.mapVert_of_mem s.2]
  getLast? := by rw [List.getLast?_map, p.getLast?, Option.map_some, e.mapVert_of_mem t.2]
  subset_verts w hw := by
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact e.mapVert_mem_verts (p.subset_verts v hv)
  isChain := isChain_map_of_forall p.subset_verts (fun u v hu hv harc ↦ by
    rw [e.mapVert_of_mem hu, e.mapVert_of_mem hv]
    exact (e.arc_iff ⟨u, hu⟩ ⟨v, hv⟩).mp harc) p.isChain
private lemma list_eq_of_map_eq_of_injOn {α β : Type*} {f : α → β} {L₁ L₂ : List α}
    {P : α → Prop} (h₁ : ∀ x ∈ L₁, P x) (h₂ : ∀ x ∈ L₂, P x)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y) (hEq : L₁.map f = L₂.map f) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> simp_all
  | cons a L₁' ih =>
    cases L₂ with
    | nil => simp at hEq
    | cons b L₂' =>
      simp only [List.map_cons, List.cons.injEq] at hEq
      exact congrArg₂ List.cons (hinj a b (h₁ a List.mem_cons_self) (h₂ b List.mem_cons_self) hEq.1)
        (ih (fun x hx ↦ h₁ x (List.mem_cons_of_mem a hx))
          (fun x hx ↦ h₂ x (List.mem_cons_of_mem b hx)) hEq.2)
/-- `GridIso.mapDirPath` is injective. -/
theorem GridIso.mapDirPath_injective {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂) {s t : S₁.verts} :
    Function.Injective (e.mapDirPath (s := s) (t := t)) := fun p q hEq ↦
  DirPath.ext (list_eq_of_map_eq_of_injOn p.subset_verts q.subset_verts
    (fun _ _ hx hy ↦ e.mapVert_injOn hx hy) (congrArg DirPath.support hEq))
/-- `GridIso.mapDirPath` preserves internal disjointness of directed paths. -/
theorem GridIso.mapDirPath_internallyDisjoint {r₁ r₂ : ℕ}
    {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁} {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂}
    (e : GridIso O₁ S₁ O₂ S₂) {s t : S₁.verts} {p q : DirPath O₁ S₁ s.1 t.1}
    (hdisj : p.InternallyDisjoint q) : (e.mapDirPath p).InternallyDisjoint (e.mapDirPath q) := by
  intro w hwp hwq
  rcases List.mem_map.mp hwp with ⟨u, hup, rfl⟩; rcases List.mem_map.mp hwq with ⟨v, hvq, hEq⟩
  have huv : u = v := e.mapVert_injOn (p.subset_verts u hup) (q.subset_verts v hvq) hEq.symm
  subst huv; rcases hdisj u hup hvq with rfl | rfl
  · exact Or.inl (e.mapVert_of_mem s.2)
  · exact Or.inr (e.mapVert_of_mem t.2)
/-- A dimension-preserving grid isomorphism transports the Holt–Klee path condition forward. -/
theorem GridIso.hasHoltKleePaths {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂)
    (h : HasHoltKleePaths O₁ S₁) : HasHoltKleePaths O₂ S₂ := by
  rcases h with ⟨s, t, hs, ht, P, hinj, hdisj⟩
  let s' : S₁.verts := ⟨s, hs.1⟩; let t' : S₁.verts := ⟨t, ht.1⟩
  let castIdx : Fin S₂.polytopeDim ≃ Fin S₁.polytopeDim := finCongr e.polytopeDim_eq.symm
  refine ⟨(e.toEquiv s').1, (e.toEquiv t').1,
    (e.isSourceIn_iff s').mp hs, (e.isSinkIn_iff t').mp ht,
    fun i ↦ e.mapDirPath (P (castIdx i)),
    fun i j hEq ↦ castIdx.injective (hinj (e.mapDirPath_injective hEq)),
    fun i j hij ↦ e.mapDirPath_internallyDisjoint (hdisj (castIdx.injective.ne hij))⟩
/-- A dimension-preserving grid isomorphism preserves the Holt–Klee path condition. -/
theorem GridIso.hasHoltKleePaths_iff {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂) :
    HasHoltKleePaths O₁ S₁ ↔ HasHoltKleePaths O₂ S₂ := ⟨e.hasHoltKleePaths, e.symm.hasHoltKleePaths⟩
/-- If an edge $(u_0, v_0)$ in $S_1$ of dimension $i$ maps under $e$ to an edge of dimension $j$
in $S_2$, then for all vertices $u, v \in S_1$, $(u, v)$ is an edge of dimension $i$ if and only
if $(e(u), e(v))$ is an edge of dimension $j$. -/
theorem GridIso.adjInDim_iff_of_adjInDim {r₁ r₂ : ℕ}
    {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁} {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂}
    (e : GridIso O₁ S₁ O₂ S₂) {i : Fin r₁} {j : Fin r₂} {u₀ v₀ : S₁.verts}
    (hi₀ : AdjInDim i u₀.1 v₀.1) (hj₀ : AdjInDim j (e.toEquiv u₀).1 (e.toEquiv v₀).1)
    (u v : S₁.verts) : AdjInDim i u.1 v.1 ↔ AdjInDim j (e.toEquiv u).1 (e.toEquiv v).1 := by
  refine ⟨fun hi ↦ ?_, fun hj ↦ ?_⟩
  · rcases (e.sameDim_iff u₀ v₀ u v).mp ⟨i, hi₀, hi⟩ with ⟨j', hj'₀, hj'⟩
    exact (hj₀.eq_of_adjInDim hj'₀) ▸ hj'
  · rcases (e.sameDim_iff u₀ v₀ u v).mpr ⟨j, hj₀, hj⟩ with ⟨i', hi'₀, hi'⟩
    exact (hi₀.eq_of_adjInDim hi'₀) ▸ hi'
private lemma GridIso.apply_eq_of_apply_eq_of_adjInDim_iff {r₁ r₂ : ℕ}
    {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁} {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂}
    (e : GridIso O₁ S₁ O₂ S₂) {i : Fin r₁} {j : Fin r₂}
    (hij : ∀ u v : S₁.verts, AdjInDim i u.1 v.1 ↔ AdjInDim j (e.toEquiv u).1 (e.toEquiv v).1) :
    ∀ u v : S₁.verts, u.1 i = v.1 i → (e.toEquiv u).1 j = (e.toEquiv v).1 j := by
  have hstep : ∀ {u v : S₁.verts} {i' : Fin r₁}, i' ≠ i → AdjInDim i' u.1 v.1 →
      (e.toEquiv u).1 j = (e.toEquiv v).1 j := by
    intro u v i' hi' hadj'
    have hnot_j : ¬AdjInDim j (e.toEquiv u).1 (e.toEquiv v).1 :=
      mt (hij u v).mpr (fun hi ↦ hi' (hadj'.eq_of_adjInDim hi))
    rcases (e.gridAdj_iff u v).mp hadj'.gridAdj with ⟨j', hj'⟩
    exact hj'.2 j (fun hEq ↦ hnot_j (hEq ▸ hj'))
  have hmain : ∀ n : ℕ, ∀ u v : S₁.verts, hammingDist u.1 v.1 = n →
      u.1 i = v.1 i → (e.toEquiv u).1 j = (e.toEquiv v).1 j := by
    intro n; induction n with
    | zero => intro u v hdist _; rw [Subtype.ext (hammingDist_eq_zero_iff.mp hdist)]
    | succ n ih =>
      intro u v hdist hui
      have hpos : 0 < #(diffCoords u.1 v.1) := by rw [← hammingDist_def, hdist]; omega
      rcases Finset.card_pos.mp hpos with ⟨i', hi'⟩
      have hi'_ne : i' ≠ i := fun hEq ↦ mem_diffCoords.mp hi' (hEq ▸ hui)
      let w : S₁.verts := ⟨Function.update u.1 i' (v.1 i'), Subgrid.mem_verts.mpr fun k ↦ by
        obtain rfl | hki' := eq_or_ne k i'
        · simpa using Subgrid.mem_verts.mp v.2 k
        · simpa [hki'] using Subgrid.mem_verts.mp u.2 k⟩
      have hdiff : diffCoords w.1 v.1 = (diffCoords u.1 v.1).erase i' := by
        ext k; simp only [mem_diffCoords, Finset.mem_erase, w]
        obtain rfl | hki' := eq_or_ne k i'
        · simp
        · simp [hki']
      have hdist_wv : hammingDist w.1 v.1 = n := by
        rw [hammingDist_def, hdiff, Finset.card_erase_of_mem hi']
        change hammingDist u.1 v.1 - 1 = n; omega
      have hwi : w.1 i = v.1 i := by
        change Function.update u.1 i' (v.1 i') i = v.1 i
        rw [Function.update_of_ne hi'_ne.symm, hui]
      exact (hstep hi'_ne (adjInDim_update_right (mem_diffCoords.mp hi'))).trans
        (ih w v hdist_wv hwi)
  exact fun u v ↦ hmain (hammingDist u.1 v.1) u v rfl
@[simp] theorem GridIso.symm_toEquiv {r₁ r₂ : ℕ}
    {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁} {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂}
    (e : GridIso O₁ S₁ O₂ S₂) : e.symm.toEquiv = e.toEquiv.symm := rfl
/-- If an active coordinate $i$ of $S_1$ and a coordinate $j$ of $S_2$ satisfy
$\mathrm{AdjInDim}\ i\ u\ v \leftrightarrow \mathrm{AdjInDim}\ j\ (e(u))\ (e(v))$ on $S_1$, then
two vertices in $S_1$ agree in coordinate $i$ if and only if their images agree in coordinate $j$.
-/
theorem GridIso.apply_eq_iff_of_adjInDim_iff {r₁ r₂ : ℕ}
    {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁} {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂}
    (e : GridIso O₁ S₁ O₂ S₂) {i : Fin r₁} {j : Fin r₂}
    (hij : ∀ u v : S₁.verts, AdjInDim i u.1 v.1 ↔ AdjInDim j (e.toEquiv u).1 (e.toEquiv v).1)
    (u v : S₁.verts) : u.1 i = v.1 i ↔ (e.toEquiv u).1 j = (e.toEquiv v).1 j := by
  refine ⟨e.apply_eq_of_apply_eq_of_adjInDim_iff hij u v, fun hEq ↦ ?_⟩
  have hij_symm : ∀ w₁ w₂ : S₂.verts,
      AdjInDim j w₁.1 w₂.1 ↔ AdjInDim i (e.symm.toEquiv w₁).1 (e.symm.toEquiv w₂).1 :=
    fun w₁ w₂ ↦ by simpa using (hij (e.toEquiv.symm w₁) (e.toEquiv.symm w₂)).symm
  simpa using e.symm.apply_eq_of_apply_eq_of_adjInDim_iff hij_symm (e.toEquiv u) (e.toEquiv v) hEq
/-- For every active coordinate $i \in S_1.\mathrm{activeCoords}$, there exists an active
coordinate $j \in S_2.\mathrm{activeCoords}$ such that edges of dimension $i$ in $S_1$ correspond
under $e$ to edges of dimension $j$ in $S_2$. -/
theorem GridIso.exists_activeCoords_partner {r₁ r₂ : ℕ}
    {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁} {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂}
    (e : GridIso O₁ S₁ O₂ S₂) {i : Fin r₁} (hi : i ∈ S₁.activeCoords) : ∃ j ∈ S₂.activeCoords,
      (∀ u v : S₁.verts, AdjInDim i u.1 v.1 ↔ AdjInDim j (e.toEquiv u).1 (e.toEquiv v).1) ∧
      (∀ u v : S₁.verts, u.1 i = v.1 i ↔ (e.toEquiv u).1 j = (e.toEquiv v).1 j) := by
  rcases S₁.verts_nonempty with ⟨u₀_val, hu₀⟩
  rcases Finset.exists_mem_ne (S₁.mem_activeCoords.mp hi) (u₀_val i) with ⟨c, hc, hne⟩
  let u₀ : S₁.verts := ⟨u₀_val, hu₀⟩
  let v₀ : S₁.verts := ⟨Function.update u₀_val i c, Subgrid.mem_verts.mpr fun k ↦ by
    obtain rfl | hki := eq_or_ne k i
    · simpa using hc
    · simpa [hki] using Subgrid.mem_verts.mp hu₀ k⟩
  have hadj₀ : AdjInDim i u₀.1 v₀.1 := adjInDim_update_right hne.symm
  rcases (e.gridAdj_iff u₀ v₀).mp hadj₀.gridAdj with ⟨j, hj₀⟩
  have hij := e.adjInDim_iff_of_adjInDim hadj₀ hj₀
  exact ⟨j, S₂.mem_activeCoords_of_adjInDim (e.toEquiv u₀).2 (e.toEquiv v₀).2 hj₀,
    hij, e.apply_eq_iff_of_adjInDim_iff hij⟩
/-- Any dimension-preserving grid isomorphism preserves the grid dimension $\dim S$. -/
theorem GridIso.gridDim_eq {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂) :
    S₁.gridDim = S₂.gridDim := by
  have hle : ∀ {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
      {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂),
      S₁.gridDim ≤ S₂.gridDim := by
    intro r₁ r₂ O₁ S₁ O₂ S₂ e
    rcases S₁.verts_nonempty with ⟨u₀_val, hu₀⟩; let u₀ : S₁.verts := ⟨u₀_val, hu₀⟩
    rw [← Subgrid.card_activeCoords, ← Subgrid.card_activeCoords, ← Finset.card_attach]
    have hrel : ∀ i : S₁.activeCoords, ∃ j ∈ S₂.activeCoords,
        ∀ u v : S₁.verts, AdjInDim i.1 u.1 v.1 ↔ AdjInDim j (e.toEquiv u).1 (e.toEquiv v).1 :=
      fun i ↦ let ⟨j, hj, hij, _⟩ := e.exists_activeCoords_partner i.2; ⟨j, hj, hij⟩
    choose f hf_mem hf_adj using hrel
    refine Finset.card_le_card_of_injOn f (fun i _ ↦ hf_mem i) (fun i₁ _ i₂ _ hEq ↦ ?_)
    rcases Finset.exists_mem_ne (S₁.mem_activeCoords.mp i₁.2) (u₀.1 i₁.1) with ⟨c, hc, hne⟩
    let v₀ : S₁.verts := ⟨Function.update u₀.1 i₁.1 c, Subgrid.mem_verts.mpr fun k ↦ by
      obtain rfl | hki := eq_or_ne k i₁.1
      · simpa using hc
      · simpa [hki] using Subgrid.mem_verts.mp u₀.2 k⟩
    have hadj₁ : AdjInDim i₁.1 u₀.1 v₀.1 := adjInDim_update_right hne.symm
    have hadj₂ : AdjInDim i₂.1 u₀.1 v₀.1 :=
      (hf_adj i₂ u₀ v₀).mpr (hEq ▸ (hf_adj i₁ u₀ v₀).mp hadj₁)
    exact Subtype.ext (hadj₁.eq_of_adjInDim hadj₂)
  exact le_antisymm (hle e) (hle e.symm)
/-- The image of a subgrid $S' \le S_1$ under a dimension-preserving grid isomorphism
$e : \mathrm{GridIso}\ O_1\ S_1\ O_2\ S_2$. -/
def GridIso.mapSubgrid {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂)
    (S' : Subgrid r₁) (hS' : S' ≤ S₁) : Subgrid r₂ where
  blocks j := S'.verts.attach.image (fun u ↦ (e.toEquiv ⟨u.1, Subgrid.verts_mono hS' u.2⟩).1 j)
  nonempty j := by
    rcases S'.verts_nonempty with ⟨u, hu⟩
    exact ⟨(e.toEquiv ⟨u, Subgrid.verts_mono hS' hu⟩).1 j,
      Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩⟩
/-- The image subgrid `e.mapSubgrid S' hS'` is a subgrid of $S_2$. -/
theorem GridIso.mapSubgrid_le {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂)
    (S' : Subgrid r₁) (hS' : S' ≤ S₁) : e.mapSubgrid S' hS' ≤ S₂ := by
  intro j c hc; rcases Finset.mem_image.mp hc with ⟨u, _, rfl⟩
  exact Subgrid.mem_verts.mp (e.toEquiv ⟨u.1, Subgrid.verts_mono hS' u.2⟩).2 j
/-- A vertex $u \in S_1$ belongs to a subgrid $S' \le S_1$ if and only if its image $e(u)$ belongs
to `e.mapSubgrid S' hS'`. -/
theorem GridIso.mem_mapSubgrid_verts_iff {r₁ r₂ : ℕ}
    {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁} {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂}
    (e : GridIso O₁ S₁ O₂ S₂) (S' : Subgrid r₁) (hS' : S' ≤ S₁) (u : S₁.verts) :
    (e.toEquiv u).1 ∈ (e.mapSubgrid S' hS').verts ↔ u.1 ∈ S'.verts := by
  rw [Subgrid.mem_verts, Subgrid.mem_verts]
  refine ⟨fun h i ↦ ?_, fun h j ↦
    Finset.mem_image.mpr ⟨⟨u.1, Subgrid.mem_verts.mpr h⟩, Finset.mem_attach _ _, rfl⟩⟩
  by_cases hi : i ∈ S₁.activeCoords
  · rcases e.exists_activeCoords_partner hi with ⟨j, _, _, heq_iff⟩
    rcases Finset.mem_image.mp (h j) with ⟨u', _, hjEq⟩
    exact ((heq_iff ⟨u'.1, Subgrid.verts_mono hS' u'.2⟩ u).mpr hjEq) ▸ Subgrid.mem_verts.mp u'.2 i
  · have hinact : i ∈ S₁.inactiveCoords := S₁.mem_inactiveCoords_iff_notMem_activeCoords.mpr hi
    rcases S'.verts_nonempty with ⟨u', hu'⟩
    exact (S₁.eq_of_mem_blocks_of_mem_inactiveCoords hinact (Subgrid.mem_verts.mp u.2 i)
      (hS' i (Subgrid.mem_verts.mp hu' i))) ▸ Subgrid.mem_verts.mp hu' i
/-- The restricted vertex equivalence between $S' \le S_1$ and `e.mapSubgrid S' hS'`. -/
def GridIso.restrictEquiv {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂)
    (S' : Subgrid r₁) (hS' : S' ≤ S₁) : S'.verts ≃ (e.mapSubgrid S' hS').verts where
  toFun u := ⟨(e.toEquiv ⟨u.1, Subgrid.verts_mono hS' u.2⟩).1,
    (e.mem_mapSubgrid_verts_iff S' hS' ⟨u.1, Subgrid.verts_mono hS' u.2⟩).mpr u.2⟩
  invFun w :=
    let u := e.toEquiv.symm ⟨w.1, Subgrid.verts_mono (e.mapSubgrid_le S' hS') w.2⟩
    ⟨u.1, (e.mem_mapSubgrid_verts_iff S' hS' u).mp (by
      have hw : (e.toEquiv u).1 = w.1 :=
        congrArg Subtype.val (e.toEquiv.apply_symm_apply
          ⟨w.1, Subgrid.verts_mono (e.mapSubgrid_le S' hS') w.2⟩)
      exact hw.symm ▸ w.2)⟩
  left_inv u := Subtype.ext (by
    dsimp only
    exact congrArg Subtype.val (e.toEquiv.symm_apply_apply ⟨u.1, Subgrid.verts_mono hS' u.2⟩))
  right_inv w := Subtype.ext (by
    dsimp only
    exact congrArg Subtype.val
      (e.toEquiv.apply_symm_apply ⟨w.1, Subgrid.verts_mono (e.mapSubgrid_le S' hS') w.2⟩))
@[simp]
theorem GridIso.restrictEquiv_apply_val {r₁ r₂ : ℕ}
    {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁} {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂}
    (e : GridIso O₁ S₁ O₂ S₂) (S' : Subgrid r₁) (hS' : S' ≤ S₁) (u : S'.verts) :
    (e.restrictEquiv S' hS' u).1 = (e.toEquiv ⟨u.1, Subgrid.verts_mono hS' u.2⟩).1 := rfl
/-- Restriction of a dimension-preserving grid isomorphism `e : GridIso O₁ S₁ O₂ S₂` to any subgrid
$S' \le S_1$. -/
def GridIso.restrictSubgrid {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂)
    (S' : Subgrid r₁) (hS' : S' ≤ S₁) : GridIso O₁ S' O₂ (e.mapSubgrid S' hS') where
  toEquiv := e.restrictEquiv S' hS'
  arc_iff u v := by
    rw [e.restrictEquiv_apply_val, e.restrictEquiv_apply_val]
    exact e.arc_iff ⟨u.1, Subgrid.verts_mono hS' u.2⟩ ⟨v.1, Subgrid.verts_mono hS' v.2⟩
  sameDim_iff u v u' v' := by
    rw [e.restrictEquiv_apply_val, e.restrictEquiv_apply_val,
      e.restrictEquiv_apply_val, e.restrictEquiv_apply_val]
    exact e.sameDim_iff ⟨u.1, Subgrid.verts_mono hS' u.2⟩ ⟨v.1, Subgrid.verts_mono hS' v.2⟩
      ⟨u'.1, Subgrid.verts_mono hS' u'.2⟩ ⟨v'.1, Subgrid.verts_mono hS' v'.2⟩
/-- A dimension-preserving grid isomorphism preserves the unique sink orientation property. -/
theorem GridIso.isUSO_iff {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂) :
    IsUSO O₁ S₁ ↔ IsUSO O₂ S₂ := by
  have hdir : ∀ {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
      {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂),
      IsUSO O₂ S₂ → IsUSO O₁ S₁ := by
    intro r₁ r₂ O₁ S₁ O₂ S₂ e hUSO₂ S' hS'
    let e' := e.restrictSubgrid S' hS'
    rcases hUSO₂ (e.mapSubgrid S' hS') (e.mapSubgrid_le S' hS') with ⟨w, hw, hw_uniq⟩
    let u := e'.toEquiv.symm ⟨w, hw.1⟩
    have hu_apply : (e'.toEquiv u).1 = w :=
      congrArg Subtype.val (e'.toEquiv.apply_symm_apply ⟨w, hw.1⟩)
    refine ⟨u.1, (e'.isSinkIn_iff u).mpr (hu_apply.symm ▸ hw), fun v hv ↦ ?_⟩
    have hEq : (e'.toEquiv ⟨v, hv.1⟩).1 = (e'.toEquiv u).1 :=
      (hw_uniq _ ((e'.isSinkIn_iff ⟨v, hv.1⟩).mp hv)).trans hu_apply.symm
    exact congrArg Subtype.val (e'.toEquiv.injective (Subtype.ext hEq))
  exact ⟨hdir e.symm, hdir e⟩
/-- A dimension-preserving grid isomorphism preserves admissibility of unique sink orientations. -/
theorem GridIso.isAdmissibleUSO_iff {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂) :
    IsAdmissibleUSO O₁ S₁ ↔ IsAdmissibleUSO O₂ S₂ := by
  have hdir : ∀ {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
      {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂),
      IsAdmissibleUSO O₂ S₂ → IsAdmissibleUSO O₁ S₁ := by
    intro r₁ r₂ O₁ S₁ O₂ S₂ e ⟨hUSO₂, hHK₂⟩
    exact ⟨e.isUSO_iff.mpr hUSO₂, fun S' hS' ↦
      (e.restrictSubgrid S' hS').hasHoltKleePaths_iff.mpr
        (hHK₂ (e.mapSubgrid S' hS') (e.mapSubgrid_le S' hS'))⟩
  exact ⟨hdir e.symm, hdir e⟩
/-- Subgrid containment of grid orientations is preserved under `GridIso`. -/
theorem GridIso.containsOrientation_iff {r₁ r₂ r' : ℕ}
    {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁} {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂}
    {O' : GridOrientation r'} {S' : Subgrid r'} (e : GridIso O₁ S₁ O₂ S₂) :
    ContainsOrientation O₁ S₁ O' S' ↔ ContainsOrientation O₂ S₂ O' S' :=
  ⟨fun ⟨S, hS, hiso⟩ ↦ ⟨e.mapSubgrid S hS, e.mapSubgrid_le S hS,
      IsGridIso.trans ⟨(e.restrictSubgrid S hS).symm⟩ hiso⟩,
   fun ⟨S, hS, hiso⟩ ↦ ⟨e.symm.mapSubgrid S hS, e.symm.mapSubgrid_le S hS,
      IsGridIso.trans ⟨(e.symm.restrictSubgrid S hS).symm⟩ hiso⟩⟩
/-- An admissible unique sink orientation in any dimension cannot contain the double twist
$\mathrm{DT}$ (`doubleTwist` on `dtSubgrid`, Section 1, lines 85–92). -/
theorem IsAdmissibleUSO.not_containsOrientation_doubleTwist {r : ℕ}
    {O : GridOrientation r} {S₀ : Subgrid r} (h : IsAdmissibleUSO O S₀) :
    ¬ContainsOrientation O S₀ doubleTwist dtSubgrid := by
  rintro ⟨S, hS, ⟨e⟩⟩
  exact not_isAdmissibleUSO_doubleTwist (e.isAdmissibleUSO_iff.mp (h.mono hS))

end Papers.arxiv_2604_04097
