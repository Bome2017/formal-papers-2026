module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Dobák, Eion Mulrenin, "Recursive
   upper bounds for the vertex online Ramsey game with applications to hypergraph Ramsey
   numbers", arXiv:2605.16607, https://arxiv.org/abs/2605.16607. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.VertexOnline

/-!
# Core Definitions for Builder's Recursive Subroutine Strategy

Foundational labels, active-vertex selection, index-lifting maps, round transcripts, subroutine
execution traces, and the auxiliary sub-game Painter used in Section 2 of `arXiv:2605.16607`,
verified under standard Lean axioms.

## Main declarations

- `vertexLabel`: vertex color word $\Phi(v_i)$ assigned from round histories.
- `nextActiveVertex?`: minimal previously revealed vertex matching a target prefix word.
- `liftActiveSubset`, `liftIndexSubset`: injective and total index-to-vertex set maps.
- `IsSubRoundTranscript`, `IsPartialTranscript`: complete and partial `VertexOnlineRound` traces.
- `subPastToSubEdges`, `SubroutineTrace`: $(k - 1)$-edge reconstruction and subroutine state.
- `evalSubRound`, `auxSubPainter`: round-tree evaluator and auxiliary sub-game Painter $\Delta_j$.

## Source correspondence

Corresponds to the recursive labeling $\Phi$, active-set construction $R(v_j)$, and auxiliary
coloring $\Delta_j$ in Section 2 of `paper.tex` (`arXiv:2605.16607`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16607

/-! ### 1. Vertex Color Words and Minimal Active-Vertex Selection -/

/-- Color word $\Phi(v_i)$ assigned to vertex `i` after round history `past`: empty for the first
`k - 1` vertices (`i < k - 1`), and otherwise the colors assigned during round `i`. -/
def vertexLabel (k : ℕ) {κ : Type*} (past : List (List (Finset ℕ × κ))) (i : ℕ) : List κ :=
  if i < k - 1 then [] else (past.getD i []).map Prod.snd

/-- Definitional unfolding of `vertexLabel`. -/
lemma vertexLabel_def (k : ℕ) {κ : Type*} (past : List (List (Finset ℕ × κ))) (i : ℕ) :
    vertexLabel k past i = if i < k - 1 then [] else (past.getD i []).map Prod.snd := by rfl

/-- Initial vertices `i < k - 1` receive the empty color word `[]`. -/
@[simp, grind =]
lemma vertexLabel_of_lt {k : ℕ} {κ : Type*} (past : List (List (Finset ℕ × κ))) {i : ℕ}
    (hi : i < k - 1) : vertexLabel k past i = [] := by simp [vertexLabel, hi]

/-- Vertices `i ≥ k - 1` receive the color sequence recorded in `past.getD i []`. -/
lemma vertexLabel_of_ge {k : ℕ} {κ : Type*} (past : List (List (Finset ℕ × κ))) {i : ℕ}
    (hi : k - 1 ≤ i) : vertexLabel k past i = (past.getD i []).map Prod.snd := by
  simp [vertexLabel, Nat.not_lt.mpr hi]

/-- For `k - 1 ≤ i` and `i < past.length`, `vertexLabel` reads `past[i]`. -/
lemma vertexLabel_of_ge_of_lt_length {k : ℕ} {κ : Type*} (past : List (List (Finset ℕ × κ)))
    {i : ℕ} (hi : k - 1 ≤ i) (hlen : i < past.length) :
    vertexLabel k past i = past[i].map Prod.snd := by
  rw [vertexLabel_of_ge past hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl

/-- Appending `cur` at round `past.length ≥ k - 1` assigns `cur.map Prod.snd` to `past.length`. -/
lemma vertexLabel_append_self {k : ℕ} {κ : Type*} (past : List (List (Finset ℕ × κ)))
    (cur : List (Finset ℕ × κ)) (hi : k - 1 ≤ past.length) :
    vertexLabel k (past ++ [cur]) past.length = cur.map Prod.snd := by
  rw [vertexLabel_of_ge_of_lt_length (past ++ [cur]) hi (by simp),
    List.getElem_append_right le_rfl]; simp

/-- Extending `past₁` to `past₂` preserves `vertexLabel` on all `i < past₁.length`. -/
lemma vertexLabel_prefix (k : ℕ) {κ : Type*} {past₁ past₂ : List (List (Finset ℕ × κ))}
    (hp : past₁ <+: past₂) {i : ℕ} (hi : i < past₁.length) :
    vertexLabel k past₂ i = vertexLabel k past₁ i := by
  by_cases hlt : i < k - 1
  · simp [hlt]
  · have hge := Nat.le_of_not_lt hlt; have hi₂ := lt_of_lt_of_le hi hp.length_le
    rcases hp with ⟨_, rfl⟩
    rw [vertexLabel_of_ge_of_lt_length _ hge hi₂, vertexLabel_of_ge_of_lt_length _ hge hi,
      List.getElem_append_left hi]

/-- Selects the minimum vertex `i < past.length` outside `active` with
`vertexLabel k past i = word`, or `none` if none exists. -/
noncomputable def nextActiveVertex? (k : ℕ) {κ : Type*} (past : List (List (Finset ℕ × κ)))
    (active : List ℕ) (word : List κ) : Option ℕ :=
  ((List.range past.length).filter fun i ↦
    @decide (i ∉ active ∧ vertexLabel k past i = word) (Classical.propDecidable _)).head?

/-- Definitional unfolding of `nextActiveVertex?`. -/
lemma nextActiveVertex?_def (k : ℕ) {κ : Type*} (past : List (List (Finset ℕ × κ)))
    (active : List ℕ) (word : List κ) :
    nextActiveVertex? k past active word =
      ((List.range past.length).filter fun i ↦ @decide
        (i ∉ active ∧ vertexLabel k past i = word) (Classical.propDecidable _)).head? := by rfl

private lemma head?_filter_range_eq_some_iff {n : ℕ} (p : ℕ → Bool) {i : ℕ} :
    ((List.range n).filter p).head? = some i ↔ i < n ∧ p i = true ∧ ∀ i' < i, p i' = false := by
  have hgen : ∀ (l : List ℕ), l.Pairwise (· < ·) →
      ((l.filter p).head? = some i ↔ i ∈ l ∧ p i = true ∧ ∀ i' ∈ l, i' < i → p i' = false) := by
    intro l hl; induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.pairwise_cons] at hl; rw [List.filter_cons]
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, ih hl.2, List.mem_cons]
        exact ⟨fun ⟨him, hpi, hmin⟩ ↦ ⟨Or.inr him, hpi, fun i' hi' hlt ↦
            hi'.elim (fun h ↦ h ▸ hpa) (fun h ↦ hmin i' h hlt)⟩,
          fun ⟨him, hpi, hmin⟩ ↦ him.elim (fun h ↦ absurd (h ▸ hpi) (by simp [hpa]))
            fun h ↦ ⟨h, hpi, fun i' hi' hlt ↦ hmin i' (Or.inr hi') hlt⟩⟩
      · simp only [↓reduceIte, List.head?_cons, Option.some.injEq, List.mem_cons]
        exact ⟨fun h ↦ h ▸ ⟨Or.inl rfl, hpa, fun i' hi' hlt ↦ hi'.elim
            (fun h' ↦ absurd (h' ▸ hlt) (Nat.lt_irrefl _))
            (fun h' ↦ absurd hlt (Nat.not_lt.mpr (Nat.le_of_lt (hl.1 i' h'))))⟩,
          fun ⟨him, _, hmin⟩ ↦ him.elim Eq.symm fun h ↦
            absurd hpa (by simp [hmin a (Or.inl rfl) (hl.1 i h)])⟩
  rw [hgen (List.range n) List.pairwise_lt_range]; simp only [List.mem_range]
  exact ⟨fun ⟨hi, hp, hm⟩ ↦ ⟨hi, hp, fun i' hi' ↦ hm i' (lt_trans hi' hi) hi'⟩,
    fun ⟨hi, hp, hm⟩ ↦ ⟨hi, hp, fun i' _ hi' ↦ hm i' hi'⟩⟩

/-- Complete characterization of `nextActiveVertex? k past active word = some i`. -/
theorem nextActiveVertex?_eq_some_iff {k : ℕ} {κ : Type*} {past : List (List (Finset ℕ × κ))}
    {active : List ℕ} {word : List κ} {i : ℕ} :
    nextActiveVertex? k past active word = some i ↔
      i < past.length ∧ i ∉ active ∧ vertexLabel k past i = word ∧
        ∀ i' < i, i' ∈ active ∨ vertexLabel k past i' ≠ word := by
  rw [nextActiveVertex?_def, head?_filter_range_eq_some_iff]
  simp only [@decide_eq_true_iff _ (Classical.propDecidable _),
    @decide_eq_false_iff_not _ (Classical.propDecidable _), not_and_or, Classical.not_not]; tauto

/-- Complete characterization of `nextActiveVertex? k past active word = none`. -/
@[simp]
theorem nextActiveVertex?_eq_none_iff {k : ℕ} {κ : Type*} {past : List (List (Finset ℕ × κ))}
    {active : List ℕ} {word : List κ} :
    nextActiveVertex? k past active word = none ↔
      ∀ i < past.length, i ∉ active → vertexLabel k past i ≠ word := by
  rw [nextActiveVertex?_def, List.head?_eq_none_iff, List.filter_eq_nil_iff]
  simp only [List.mem_range, @decide_eq_true_iff _ (Classical.propDecidable _), not_and]

/-- For `f < k - 1` and `f < past.length`,
`nextActiveVertex? k past (List.range f) [] = some f`. -/
theorem nextActiveVertex?_range_of_lt {k : ℕ} {κ : Type*} (past : List (List (Finset ℕ × κ)))
    {f : ℕ} (hf_k : f < k - 1) (hf_len : f < past.length) :
    nextActiveVertex? k past (List.range f) [] = some f := by
  rw [nextActiveVertex?_eq_some_iff]
  exact ⟨hf_len, by simp, vertexLabel_of_lt past hf_k, fun _ hi' ↦ Or.inl (List.mem_range.mpr hi')⟩

/-! ### 2. Active-Set Index Lifting -/

/-- Maps `subBase ⊆ Finset.range active.length` injectively into `Finset ℕ` via
`idx ↦ active[idx]`. -/
def liftActiveSubset (active : List ℕ) (hact_nodup : active.Nodup)
    (subBase : Finset ℕ) (hsub : subBase ⊆ Finset.range active.length) : Finset ℕ :=
  subBase.attach.map
    ⟨fun x ↦ active[x.1]'(Finset.mem_range.mp (hsub x.2)),
      fun _ _ hxy ↦ Subtype.ext ((List.Nodup.getElem_inj_iff hact_nodup).mp hxy)⟩

/-- Definitional unfolding of `liftActiveSubset`. -/
lemma liftActiveSubset_def (active : List ℕ) (hact_nodup : active.Nodup)
    (subBase : Finset ℕ) (hsub : subBase ⊆ Finset.range active.length) :
    liftActiveSubset active hact_nodup subBase hsub =
      subBase.attach.map
        ⟨fun x ↦ active[x.1]'(Finset.mem_range.mp (hsub x.2)),
          fun _ _ hxy ↦ Subtype.ext ((List.Nodup.getElem_inj_iff hact_nodup).mp hxy)⟩ := by rfl

/-- Membership characterization for `liftActiveSubset`. -/
@[simp]
theorem mem_liftActiveSubset {active : List ℕ} {hact_nodup : active.Nodup}
    {subBase : Finset ℕ} {hsub : subBase ⊆ Finset.range active.length} {v : ℕ} :
    v ∈ liftActiveSubset active hact_nodup subBase hsub ↔
      ∃ (idx : ℕ) (hidx : idx < active.length), idx ∈ subBase ∧ active[idx]'hidx = v := by
  rw [liftActiveSubset_def]; simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨idx, hm, hv⟩ ↦ ⟨idx, Finset.mem_range.mp (hsub hm), hm, hv⟩,
    fun ⟨idx, _, hm, hv⟩ ↦ ⟨idx, hm, hv⟩⟩

/-- Indexing into `liftActiveSubset` at `idx < active.length`. -/
theorem getElem_mem_liftActiveSubset_iff {active : List ℕ} {hact_nodup : active.Nodup}
    {subBase : Finset ℕ} {hsub : subBase ⊆ Finset.range active.length} {idx : ℕ}
    (hidx : idx < active.length) :
    active[idx]'hidx ∈ liftActiveSubset active hact_nodup subBase hsub ↔ idx ∈ subBase := by
  rw [mem_liftActiveSubset]
  exact ⟨fun ⟨_, _, hm, he⟩ ↦ ((List.Nodup.getElem_inj_iff hact_nodup).mp he) ▸ hm,
    fun hm ↦ ⟨idx, hidx, hm, rfl⟩⟩

/-- `liftActiveSubset` preserves cardinality. -/
@[simp]
theorem card_liftActiveSubset (active : List ℕ) (hact_nodup : active.Nodup)
    (subBase : Finset ℕ) (hsub : subBase ⊆ Finset.range active.length) :
    (liftActiveSubset active hact_nodup subBase hsub).card = subBase.card := by
  rw [liftActiveSubset_def, Finset.card_map, Finset.card_attach]

/-- Every vertex in `liftActiveSubset` belongs to `active.toFinset`. -/
theorem liftActiveSubset_subset_toFinset (active : List ℕ) (hact_nodup : active.Nodup)
    (subBase : Finset ℕ) (hsub : subBase ⊆ Finset.range active.length) :
    liftActiveSubset active hact_nodup subBase hsub ⊆ active.toFinset := fun _ hv ↦ by
  rcases mem_liftActiveSubset.mp hv with ⟨_, hidx, _, rfl⟩
  exact List.mem_toFinset.mpr (List.getElem_mem hidx)

/-- If every element of `active` is `< r`, then `liftActiveSubset` lies in `Finset.range r`. -/
theorem liftActiveSubset_subset_range {active : List ℕ} {hact_nodup : active.Nodup}
    {subBase : Finset ℕ} {hsub : subBase ⊆ Finset.range active.length} {r : ℕ}
    (hr : ∀ x ∈ active, x < r) :
    liftActiveSubset active hact_nodup subBase hsub ⊆ Finset.range r := fun _ hv ↦ by
  rcases mem_liftActiveSubset.mp hv with ⟨_, hidx, _, rfl⟩
  exact Finset.mem_range.mpr (hr _ (List.getElem_mem hidx))

/-- `liftActiveSubset` is injective in `subBase`. -/
theorem liftActiveSubset_injective {active : List ℕ} (hact_nodup : active.Nodup)
    {b₁ b₂ : Finset ℕ} {hb₁ : b₁ ⊆ Finset.range active.length}
    {hb₂ : b₂ ⊆ Finset.range active.length}
    (heq : liftActiveSubset active hact_nodup b₁ hb₁ =
      liftActiveSubset active hact_nodup b₂ hb₂) : b₁ = b₂ := by
  ext idx; by_cases hidx : idx < active.length
  · rw [← getElem_mem_liftActiveSubset_iff (hact_nodup := hact_nodup) (hsub := hb₁) hidx,
      ← getElem_mem_liftActiveSubset_iff (hact_nodup := hact_nodup) (hsub := hb₂) hidx, heq]
  · exact ⟨fun h ↦ absurd (Finset.mem_range.mp (hb₁ h)) hidx,
      fun h ↦ absurd (Finset.mem_range.mp (hb₂ h)) hidx⟩

/-- Equality of lifted subsets is equivalent to equality of index subsets. -/
@[simp]
theorem liftActiveSubset_inj {active : List ℕ} {hact_nodup : active.Nodup}
    {b₁ b₂ : Finset ℕ} {hb₁ : b₁ ⊆ Finset.range active.length}
    {hb₂ : b₂ ⊆ Finset.range active.length} :
    liftActiveSubset active hact_nodup b₁ hb₁ = liftActiveSubset active hact_nodup b₂ hb₂ ↔
      b₁ = b₂ := ⟨liftActiveSubset_injective hact_nodup, fun h ↦ by subst h; rfl⟩

/-- `liftActiveSubset` commutes with `insert`. -/
theorem liftActiveSubset_insert {active : List ℕ} (hact_nodup : active.Nodup)
    {idx : ℕ} (hidx : idx < active.length) {subBase : Finset ℕ}
    (hsub : insert idx subBase ⊆ Finset.range active.length) :
    liftActiveSubset active hact_nodup (insert idx subBase) hsub =
      insert (active[idx]'hidx) (liftActiveSubset active hact_nodup subBase
        ((Finset.subset_insert idx subBase).trans hsub)) := by
  ext v; simp only [mem_liftActiveSubset, Finset.mem_insert]
  exact ⟨fun ⟨j, hj, hm, he⟩ ↦ hm.elim (fun h ↦ Or.inl (he ▸ by subst h; rfl))
      fun h ↦ Or.inr ⟨j, hj, h, he⟩,
    fun h ↦ h.elim (fun hv ↦ ⟨idx, hidx, Or.inl rfl, hv.symm⟩)
      fun ⟨j, hj, hm, he⟩ ↦ ⟨j, hj, Or.inr hm, he⟩⟩

/-- Extending `active` on the right preserves `liftActiveSubset` on subsets of the prefix. -/
theorem liftActiveSubset_append_of_subset {active₁ active₂ : List ℕ}
    (h1 : active₁.Nodup) (h12 : (active₁ ++ active₂).Nodup) {subBase : Finset ℕ}
    (hsub : subBase ⊆ Finset.range active₁.length) :
    liftActiveSubset (active₁ ++ active₂) h12 subBase
        (hsub.trans (Finset.range_mono (by simp))) =
      liftActiveSubset active₁ h1 subBase hsub := by
  ext v; simp only [mem_liftActiveSubset]
  exact ⟨fun ⟨idx, _, hm, hv⟩ ↦ ⟨idx, Finset.mem_range.mp (hsub hm), hm,
      (List.getElem_append_left (Finset.mem_range.mp (hsub hm))).symm.trans hv⟩,
    fun ⟨idx, hlt, hm, hv⟩ ↦ ⟨idx, lt_of_lt_of_le hlt (by simp), hm,
      (List.getElem_append_left hlt).trans hv⟩⟩

/-- Taking a prefix `active.take f` agrees with `liftActiveSubset` on `Finset.range f`. -/
theorem liftActiveSubset_take_of_subset {active : List ℕ} (hact : active.Nodup)
    {f : ℕ} (hf : f ≤ active.length) {subBase : Finset ℕ} (hsub : subBase ⊆ Finset.range f) :
    liftActiveSubset (active.take f) hact.take subBase (by simpa [Nat.min_eq_left hf] using hsub) =
      liftActiveSubset active hact subBase (hsub.trans (Finset.range_mono hf)) := by
  ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rcases mem_liftActiveSubset.mp hv with ⟨idx, hltf, hm, hv'⟩
    exact mem_liftActiveSubset.mpr ⟨idx, lt_of_lt_of_le (Finset.mem_range.mp (hsub hm)) hf, hm,
      (List.getElem_take (h := hltf)).symm.trans hv'⟩
  · rcases mem_liftActiveSubset.mp hv with ⟨idx, _, hm, hv'⟩
    have hltf : idx < (active.take f).length := by
      rw [List.length_take_of_le hf]; exact Finset.mem_range.mp (hsub hm)
    exact mem_liftActiveSubset.mpr ⟨idx, hltf, hm, (List.getElem_take (h := hltf)).trans hv'⟩

/-- Any subset `e ⊆ liftActiveSubset active hact_nodup U_idx hU` pulls back to `e_idx ⊆ U_idx`. -/
theorem exists_liftActiveSubset_eq_of_subset {active : List ℕ} (hact_nodup : active.Nodup)
    {U_idx : Finset ℕ} (hU : U_idx ⊆ Finset.range active.length) {e : Finset ℕ}
    (he : e ⊆ liftActiveSubset active hact_nodup U_idx hU) :
    ∃ (e_idx : Finset ℕ) (he_idx : e_idx ⊆ U_idx),
      e_idx.card = e.card ∧ liftActiveSubset active hact_nodup e_idx (he_idx.trans hU) = e := by
  let e_idx := U_idx.filter fun idx ↦ active.getD idx 0 ∈ e
  have he_idx : e_idx ⊆ U_idx := Finset.filter_subset _ _
  have heq : liftActiveSubset active hact_nodup e_idx (he_idx.trans hU) = e := by
    ext v; simp only [mem_liftActiveSubset, e_idx, Finset.mem_filter]
    exact ⟨fun ⟨idx, hidx, ⟨_, hve⟩, hv⟩ ↦ hv ▸ by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using hve,
      fun hve ↦ let ⟨idx, hidx, hU', hv⟩ := mem_liftActiveSubset.mp (he hve)
        ⟨idx, hidx, ⟨hU', by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, hv] using hve⟩, hv⟩⟩
  exact ⟨e_idx, he_idx, by rw [← heq, card_liftActiveSubset], heq⟩

/-- Total index-subset image via `List.getD` used in unguarded edge mappings. -/
def liftIndexSubset (active : List ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.image fun idx ↦ active.getD idx 0

/-- Definitional unfolding of `liftIndexSubset`. -/
lemma liftIndexSubset_def (active : List ℕ) (s : Finset ℕ) :
    liftIndexSubset active s = s.image fun idx ↦ active.getD idx 0 := by rfl

/-- On subsets of `Finset.range active.length`, `liftIndexSubset` agrees with
`liftActiveSubset`. -/
theorem liftIndexSubset_eq_liftActiveSubset {active : List ℕ} (hact : active.Nodup)
    {s : Finset ℕ} (hs : s ⊆ Finset.range active.length) :
    liftIndexSubset active s = liftActiveSubset active hact s hs := by
  ext v; simp only [liftIndexSubset_def, Finset.mem_image, mem_liftActiveSubset]
  exact ⟨fun ⟨idx, hm, hv⟩ ↦ let hidx := Finset.mem_range.mp (hs hm)
      ⟨idx, hidx, hm, by simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hidx] using hv⟩,
    fun ⟨idx, hidx, hm, hv⟩ ↦ ⟨idx, hm, by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using hv⟩⟩

/-- Extending `active` on the right preserves `liftIndexSubset` on prefix index subsets. -/
theorem liftIndexSubset_append_of_subset {active₁ active₂ : List ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range active₁.length) :
    liftIndexSubset (active₁ ++ active₂) s = liftIndexSubset active₁ s := by
  rw [liftIndexSubset_def, liftIndexSubset_def]
  exact Finset.image_congr fun idx hidx ↦ by
    have hlt := Finset.mem_range.mp (hs hidx)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

/-! ### 3. Round Transcripts, Subroutine Traces, and Auxiliary Sub-Game Evaluator -/

/-- Root-to-`.stop` query transcript `(base, color)` of a `VertexOnlineRound` decision tree. -/
inductive IsSubRoundTranscript {r k : ℕ} {κ : Type*} :
    ∀ {seen : Finset (Finset ℕ)},
      Finset.VertexOnlineRound r k κ seen → List (Finset ℕ × κ) → Prop where
  | stop {seen : Finset (Finset ℕ)} : IsSubRoundTranscript (.stop (seen := seen)) []
  | ask {seen : Finset (Finset ℕ)} (base : Finset ℕ) (hsub : base ⊆ Finset.range r)
      (hcard : base.card = k - 1) (hfresh : base ∉ seen)
      (next : κ → Finset.VertexOnlineRound r k κ (insert base seen))
      (c : κ) (tail : List (Finset ℕ × κ)) (htail : IsSubRoundTranscript (next c) tail) :
      IsSubRoundTranscript (.ask base hsub hcard hfresh next) ((base, c) :: tail)

/-- Deterministic replay: two complete transcripts of the same `VertexOnlineRound` whose color
projections agree as prefixes of a common color sequence are equal. -/
theorem IsSubRoundTranscript.eq_of_colors_append_eq {r k : ℕ} {κ : Type*}
    {seen : Finset (Finset ℕ)} {rnd : Finset.VertexOnlineRound r k κ seen}
    {cur₁ cur₂ : List (Finset ℕ × κ)} {rest₁ rest₂ : List κ}
    (h₁ : IsSubRoundTranscript rnd cur₁) (h₂ : IsSubRoundTranscript rnd cur₂)
    (hcol : cur₁.map Prod.snd ++ rest₁ = cur₂.map Prod.snd ++ rest₂) :
    cur₁ = cur₂ ∧ rest₁ = rest₂ := by
  induction h₁ generalizing cur₂ with
  | stop => cases h₂; simpa using hcol
  | ask _ _ _ _ _ _ _ _ ih =>
    cases h₂ with
    | ask _ _ _ _ _ _ _ htail₂ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hcol
      rcases hcol with ⟨rfl, hcol_tl⟩; obtain ⟨rfl, rfl⟩ := ih htail₂ hcol_tl; exact ⟨rfl, rfl⟩

/-- A transcript of a non-`.stop` round tree is nonempty. -/
theorem IsSubRoundTranscript.nonempty_of_ne_stop {r k : ℕ} {κ : Type*}
    {seen : Finset (Finset ℕ)} {rnd : Finset.VertexOnlineRound r k κ seen}
    {cur : List (Finset ℕ × κ)} (htr : IsSubRoundTranscript rnd cur) (hne : rnd ≠ .stop) :
    cur ≠ [] := by cases htr <;> [exact absurd rfl hne; simp]

/-- When `r < k - 1`, any transcript of `rnd : VertexOnlineRound r k κ seen` is `[]`. -/
theorem IsSubRoundTranscript.eq_nil_of_lt {r k : ℕ} {κ : Type*}
    {seen : Finset (Finset ℕ)} {rnd : Finset.VertexOnlineRound r k κ seen}
    {cur : List (Finset ℕ × κ)} (htr : IsSubRoundTranscript rnd cur) (hlt : r < k - 1) :
    cur = [] := by
  have hstop := Finset.VertexOnlineRound.eq_stop_of_lt hlt rnd; subst hstop; cases htr; rfl

/-- Non-empty partial query transcript ending mid-round inside a `VertexOnlineRound` tree. -/
inductive IsPartialTranscript {r k : ℕ} {κ : Type*} :
    ∀ {seen : Finset (Finset ℕ)},
      Finset.VertexOnlineRound r k κ seen → List (Finset ℕ × κ) → Prop where
  | single {seen : Finset (Finset ℕ)} (base : Finset ℕ) (hsub : base ⊆ Finset.range r)
      (hcard : base.card = k - 1) (hfresh : base ∉ seen)
      (next : κ → Finset.VertexOnlineRound r k κ (insert base seen)) (c : κ) :
      IsPartialTranscript (.ask base hsub hcard hfresh next) [(base, c)]
  | step {seen : Finset (Finset ℕ)} (base : Finset ℕ) (hsub : base ⊆ Finset.range r)
      (hcard : base.card = k - 1) (hfresh : base ∉ seen)
      (next : κ → Finset.VertexOnlineRound r k κ (insert base seen)) (c : κ)
      (tail : List (Finset ℕ × κ)) (htail : IsPartialTranscript (next c) tail) :
      IsPartialTranscript (.ask base hsub hcard hfresh next) ((base, c) :: tail)

/-- Any partial transcript is nonempty and comes from a non-`.stop` round tree. -/
theorem IsPartialTranscript.nonempty {r k : ℕ} {κ : Type*} {seen : Finset (Finset ℕ)}
    {rnd : Finset.VertexOnlineRound r k κ seen} {cur : List (Finset ℕ × κ)}
    (hp : IsPartialTranscript rnd cur) : cur ≠ [] ∧ rnd ≠ .stop := by cases hp <;> simp

private def subPastToSubEdgesAux {κ : Type*} :
    ℕ → List (List (Finset ℕ × κ)) → List (Finset ℕ × κ)
  | _, [] => []
  | idx, cur :: rest =>
    cur.map (fun p ↦ (insert idx p.1, p.2)) ++ subPastToSubEdgesAux (idx + 1) rest

private lemma subPastToSubEdgesAux_append {κ : Type*} (idx : ℕ)
    (l₁ l₂ : List (List (Finset ℕ × κ))) :
    subPastToSubEdgesAux idx (l₁ ++ l₂) =
      subPastToSubEdgesAux idx l₁ ++ subPastToSubEdgesAux (idx + l₁.length) l₂ := by
  induction l₁ generalizing idx with
  | nil => simp [subPastToSubEdgesAux]
  | cons _ tl ih =>
    simp only [List.cons_append, subPastToSubEdgesAux, ih (idx + 1), List.append_assoc,
      List.length_cons]
    rw [show idx + 1 + tl.length = idx + (tl.length + 1) by omega]

private lemma not_subset_range_of_mem_subPastToSubEdgesAux {κ : Type*} {idx f : ℕ}
    (hf : f ≤ idx) {rest : List (List (Finset ℕ × κ))} {e : Finset ℕ} {c : κ}
    (hmem : (e, c) ∈ subPastToSubEdgesAux idx rest) : ¬ e ⊆ Finset.range f := by
  induction rest generalizing idx with
  | nil => simp [subPastToSubEdgesAux] at hmem
  | cons _ _ ih =>
    simp only [subPastToSubEdgesAux, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨⟨b, _⟩, _, heq⟩ | htl
    · rcases Prod.mk.inj heq with ⟨rfl, _⟩
      exact fun hsub ↦ by have := Finset.mem_range.mp (hsub (Finset.mem_insert_self idx b)); omega
    · exact ih (by omega) htl

/-- Converts `(k - 1)`-uniform round histories `subPast` into colored `(k - 1)`-edges. -/
def subPastToSubEdges {κ : Type*} (subPast : List (List (Finset ℕ × κ))) :
    List (Finset ℕ × κ) := subPastToSubEdgesAux 0 subPast

@[simp]
theorem subPastToSubEdges_nil {κ : Type*} :
    subPastToSubEdges ([] : List (List (Finset ℕ × κ))) = [] := by rfl

@[simp]
theorem subPastToSubEdges_append_singleton {κ : Type*}
    (subPast : List (List (Finset ℕ × κ))) (cur : List (Finset ℕ × κ)) :
    subPastToSubEdges (subPast ++ [cur]) =
      subPastToSubEdges subPast ++ cur.map (fun p ↦ (insert subPast.length p.1, p.2)) := by
  simpa [subPastToSubEdges, subPastToSubEdgesAux] using subPastToSubEdgesAux_append 0 subPast [cur]

/-- Prefix monotonicity of `subPastToSubEdges` under `List.take`. -/
theorem subPastToSubEdges_take_prefix {κ : Type*}
    (subPast : List (List (Finset ℕ × κ))) (f : ℕ) :
    subPastToSubEdges (subPast.take f) <+: subPastToSubEdges subPast := by
  conv_rhs =>
    rw [← List.take_append_drop f subPast, subPastToSubEdges, subPastToSubEdgesAux_append]
  exact List.prefix_append _ _

/-- Membership in `subPastToSubEdges subPast` restricted to subsets of `Finset.range f`. -/
theorem mem_subPastToSubEdges_take_iff {κ : Type*}
    (subPast : List (List (Finset ℕ × κ))) {f : ℕ} (hf : f ≤ subPast.length)
    {e_sub : Finset ℕ} (he_sub : e_sub ⊆ Finset.range f) (c : κ) :
    (e_sub, c) ∈ subPastToSubEdges subPast ↔ (e_sub, c) ∈ subPastToSubEdges (subPast.take f) := by
  conv_lhs =>
    rw [← List.take_append_drop f subPast, subPastToSubEdges, subPastToSubEdgesAux_append,
      List.mem_append, zero_add, List.length_take_of_le hf]
  exact ⟨fun h ↦ h.elim id fun hr ↦
    absurd he_sub (not_subset_range_of_mem_subPastToSubEdgesAux le_rfl hr), Or.inl⟩

/-- Execution trace of Builder's `(k - 1)`-uniform subroutine during a single `k`-uniform round. -/
@[ext]
structure SubroutineTrace (κ : Type*) where
  /-- Ordered list of previously revealed vertices selected in this round. -/
  active : List ℕ
  /-- Completed round histories of the `(k - 1)`-uniform subroutine. -/
  subPast : List (List (Finset ℕ × κ))
  /-- Chronological colored `(k - 1)`-edges queried on `Finset.range active.length`. -/
  subEdges : List (Finset ℕ × κ)
  /-- Chronological `(base, color)` queries made in the current `k`-uniform round. -/
  cur : List (Finset ℕ × κ)
  /-- Updated global colored `k`-edge list. -/
  edges : List (Finset ℕ × κ)
  /-- Whether a monochromatic target `k`-clique appeared during the round. -/
  won : Bool

/-- Single-subround evaluator for the `(k - 1)`-uniform strategy `subRnd` lifted along `active`
and `i` at global round `r`. -/
noncomputable def evalSubRound (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (r : ℕ) (active : List ℕ) (hact_nodup : active.Nodup)
    (i : ℕ) {subLen : ℕ} (hlen : subLen = active.length) :
    ∀ {subSeen : Finset (Finset ℕ)},
      Finset.VertexOnlineRound subLen (k - 1) κ subSeen →
      List (Finset ℕ × κ) → List (Finset ℕ × κ) → List (Finset ℕ × κ) →
      List (Finset ℕ × κ) × List (Finset ℕ × κ) × List (Finset ℕ × κ) × Bool
  | _, .stop, edges, cur, subCur => (edges, cur, subCur, false)
  | _, .ask subBase hsub_range _ _ subNext, edges, cur, subCur =>
    let base := insert i (liftActiveSubset active hact_nodup subBase (hlen ▸ hsub_range))
    let e := insert r base; let c := P edges e
    let edges' := edges ++ [(e, c)]; let cur' := cur ++ [(base, c)]
    let subCur' := subCur ++ [(subBase, c)]
    let _inst : Decidable (Finset.HasMonoClique k t (r + 1) edges') := Classical.propDecidable _
    if Finset.HasMonoClique k t (r + 1) edges' then (edges', cur', subCur', true)
    else evalSubRound k t P r active hact_nodup i hlen (subNext c) edges' cur' subCur'

@[simp]
lemma evalSubRound_stop (k : ℕ) {κ : Type*} (t : κ → ℕ) (P : Finset.OnlinePainter κ)
    (r : ℕ) (active : List ℕ) (hact_nodup : active.Nodup) (i : ℕ)
    {subLen : ℕ} (hlen : subLen = active.length) {subSeen : Finset (Finset ℕ)}
    (edges cur subCur : List (Finset ℕ × κ)) :
    evalSubRound k t P r active hact_nodup i hlen
        (.stop : Finset.VertexOnlineRound subLen (k - 1) κ subSeen) edges cur subCur =
      (edges, cur, subCur, false) := by simp [evalSubRound]

lemma evalSubRound_ask (k : ℕ) {κ : Type*} (t : κ → ℕ) (P : Finset.OnlinePainter κ)
    (r : ℕ) (active : List ℕ) (hact_nodup : active.Nodup) (i : ℕ)
    {subLen : ℕ} (hlen : subLen = active.length) {subSeen : Finset (Finset ℕ)}
    (subBase : Finset ℕ) (hsub_range : subBase ⊆ Finset.range subLen)
    (hsub_card : subBase.card = k - 1 - 1) (hsub_fresh : subBase ∉ subSeen)
    (subNext : κ → Finset.VertexOnlineRound subLen (k - 1) κ (insert subBase subSeen))
    (edges cur subCur : List (Finset ℕ × κ)) :
    evalSubRound k t P r active hact_nodup i hlen
        (.ask subBase hsub_range hsub_card hsub_fresh subNext) edges cur subCur =
      (let base := insert i (liftActiveSubset active hact_nodup subBase (hlen ▸ hsub_range))
      let e := insert r base; let c := P edges e
      let edges' := edges ++ [(e, c)]; let cur' := cur ++ [(base, c)]
      let subCur' := subCur ++ [(subBase, c)]
      let _inst : Decidable (Finset.HasMonoClique k t (r + 1) edges') := Classical.propDecidable _
      if Finset.HasMonoClique k t (r + 1) edges' then (edges', cur', subCur', true)
      else evalSubRound k t P r active hact_nodup i hlen (subNext c) edges' cur' subCur') := by
  rw [evalSubRound]

/-- Structural transcript, lifted-edge, and non-winning prefix invariants of `evalSubRound`. -/
theorem evalSubRound_props {k : ℕ} {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (r : ℕ) (active : List ℕ) (hact_nodup : active.Nodup)
    (i : ℕ) {subLen : ℕ} (hlen : subLen = active.length) {subSeen : Finset (Finset ℕ)}
    (subRnd : Finset.VertexOnlineRound subLen (k - 1) κ subSeen)
    (edges cur subCur : List (Finset ℕ × κ)) :
    let res := evalSubRound k t P r active hact_nodup i hlen subRnd edges cur subCur
    let mapCur := fun (p : Finset ℕ × κ) ↦ (insert i (liftIndexSubset active p.1), p.2)
    let mapEdge := fun (p : Finset ℕ × κ) ↦
      (insert r (insert i (liftIndexSubset active p.1)), p.2)
    ∃ added : List (Finset ℕ × κ),
      res.2.2.1 = subCur ++ added ∧
      (∀ p ∈ added, p.1 ⊆ Finset.range active.length ∧ p.1.card = k - 2 ∧ p.1 ∉ subSeen) ∧
      (added.map Prod.fst).Nodup ∧
      res.2.1 = cur ++ added.map mapCur ∧ res.1 = edges ++ added.map mapEdge ∧
      (res.2.2.2 = false → IsSubRoundTranscript subRnd added ∧
        (¬ Finset.HasMonoClique k t (r + 1) edges →
          ∀ pfx, pfx <+: added → ¬ Finset.HasMonoClique k t (r + 1) (edges ++ pfx.map mapEdge))) ∧
      (res.2.2.2 = true → IsPartialTranscript subRnd added ∧
        (¬ Finset.HasMonoClique k t (r + 1) edges →
          ∀ pfx, pfx <+: added → pfx ≠ added →
            ¬ Finset.HasMonoClique k t (r + 1) (edges ++ pfx.map mapEdge))) := by
  induction subRnd generalizing edges cur subCur with
  | stop =>
    refine ⟨[], by simp [evalSubRound], by simp, List.nodup_nil, by simp [evalSubRound],
      by simp [evalSubRound], fun _ ↦ ⟨.stop, fun hno pfx hpfx ↦ ?_⟩,
      fun h ↦ by simp [evalSubRound] at h⟩
    rw [List.prefix_nil.mp hpfx]; simpa using hno
  | ask subBase hsub_range hsub_card hsub_fresh subNext ih =>
    unfold evalSubRound
    have hsb : subBase ⊆ Finset.range active.length := hlen ▸ hsub_range
    have hcard_k2 : subBase.card = k - 2 := by omega
    have hlift : liftActiveSubset active hact_nodup subBase hsb =
        liftIndexSubset active subBase :=
      (liftIndexSubset_eq_liftActiveSubset hact_nodup hsb).symm
    set base := insert i (liftActiveSubset active hact_nodup subBase hsb)
    set e := insert r base; set c := P edges e
    have hbase_eq : base = insert i (liftIndexSubset active subBase) := by rw [← hlift]
    have he_eq : e = insert r (insert i (liftIndexSubset active subBase)) := by rw [← hbase_eq]
    have hc_eq : P edges (insert r base) = c := rfl
    dsimp only; split_ifs with hmono
    · refine ⟨[(subBase, c)], by simp [hc_eq], fun p hp ↦ ?_, List.nodup_singleton _,
        by rw [List.map_singleton, ← hbase_eq], by rw [List.map_singleton, ← he_eq],
        fun h ↦ by simp at h, fun _ ↦ ⟨.single .., ?_⟩⟩
      · rw [List.mem_singleton.mp hp]; exact ⟨hsb, hcard_k2, hsub_fresh⟩
      · intro hno pfx hpfx hne; rcases pfx with _ | ⟨hd, tl⟩
        · simpa using hno
        · rw [List.cons_prefix_cons] at hpfx; rcases hpfx with ⟨rfl, htl⟩
          exact absurd (List.prefix_nil.mp htl ▸ rfl) hne
    · obtain ⟨tail, hsc, hmem_tl, hnodup_tl, hcur, hed, hfalse, htrue⟩ :=
        ih c (edges ++ [(e, c)]) (cur ++ [(base, c)]) (subCur ++ [(subBase, c)])
      refine ⟨(subBase, c) :: tail, by rw [hsc, List.append_assoc]; rfl, ?_, ?_,
        by rw [hcur, List.map_cons, ← hbase_eq, List.append_assoc]; rfl,
        by rw [hed, List.map_cons, ← he_eq, List.append_assoc]; rfl, ?_, ?_⟩
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hptl
        · exact ⟨hsb, hcard_k2, hsub_fresh⟩
        · obtain ⟨h1, h2, h3⟩ := hmem_tl p hptl
          exact ⟨h1, h2, fun hm ↦ h3 (Finset.mem_insert_of_mem hm)⟩
      · rw [List.map_cons, List.nodup_cons]; refine ⟨fun hmem_f ↦ ?_, hnodup_tl⟩
        rcases List.mem_map.mp hmem_f with ⟨p, hp_tl, hpf⟩
        exact (hmem_tl p hp_tl).2.2 (hpf ▸ Finset.mem_insert_self _ _)
      · intro hwon_f; obtain ⟨htr_tl, hno_tl⟩ := hfalse hwon_f
        refine ⟨.ask subBase hsub_range hsub_card hsub_fresh subNext c tail htr_tl,
          fun hno pfx hpfx ↦ ?_⟩
        rcases pfx with _ | ⟨_, pfx_tl⟩
        · simpa using hno
        · rw [List.cons_prefix_cons] at hpfx; rcases hpfx with ⟨rfl, hpfx_tl⟩
          have hgoal := hno_tl hmono pfx_tl hpfx_tl
          rwa [List.append_assoc, show (e, c) = (insert r
            (insert i (liftIndexSubset active subBase)), c) by rw [he_eq]] at hgoal
      · intro hwon_t; obtain ⟨hptr_tl, hno_tl⟩ := htrue hwon_t
        refine ⟨.step subBase hsub_range hsub_card hsub_fresh subNext c tail hptr_tl,
          fun hno pfx hpfx hne ↦ ?_⟩
        rcases pfx with _ | ⟨_, pfx_tl⟩
        · simpa using hno
        · rw [List.cons_prefix_cons] at hpfx; rcases hpfx with ⟨rfl, hpfx_tl⟩
          have hgoal := hno_tl hmono pfx_tl hpfx_tl (fun h ↦ hne (by subst h; rfl))
          rwa [List.append_assoc, show (e, c) = (insert r
            (insert i (liftIndexSubset active subBase)), c) by rw [he_eq]] at hgoal

/-- Auxiliary `(k - 1)`-uniform Painter $\Delta_j$ replaying recorded `(k - 1)`-edge colors from
`subEdges` and returning `defaultColor` outside `subEdges`. -/
def auxSubPainter {κ : Type*} (defaultColor : κ)
    (subEdges : List (Finset ℕ × κ)) : Finset.OnlinePainter κ := fun _ e ↦
  match subEdges.find? (fun p ↦ decide (p.1 = e)) with | some p => p.2 | none => defaultColor

/-- Definitional unfolding of `auxSubPainter`. -/
lemma auxSubPainter_def {κ : Type*} (defaultColor : κ) (subEdges : List (Finset ℕ × κ)) :
    auxSubPainter defaultColor subEdges = fun _ e ↦
      match subEdges.find? (fun p ↦ decide (p.1 = e)) with
      | some p => p.2 | none => defaultColor := by rfl

/-- On any `(e, c) ∈ subEdges` of a duplicate-free edge list, `auxSubPainter` returns `c`. -/
theorem auxSubPainter_apply_of_mem {κ : Type*} (defaultColor : κ)
    {subEdges : List (Finset ℕ × κ)} (hnodup : (subEdges.map Prod.fst).Nodup)
    (hist : List (Finset ℕ × κ)) {e : Finset ℕ} {c : κ} (hmem : (e, c) ∈ subEdges) :
    auxSubPainter defaultColor subEdges hist e = c := by
  unfold auxSubPainter
  induction subEdges with
  | nil => simp at hmem
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup; rw [List.find?_cons]
    by_cases hhd : hd.1 = e
    · simp only [hhd, decide_true]
      rcases List.mem_cons.mp hmem with rfl | htl
      · rfl
      · exact absurd (List.mem_map.mpr ⟨(e, c), htl, rfl⟩) (hhd ▸ hnodup.1)
    · simp only [hhd, decide_false]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact absurd rfl hhd
      · exact ih hnodup.2 htl

end Papers.arxiv_2605_16607
