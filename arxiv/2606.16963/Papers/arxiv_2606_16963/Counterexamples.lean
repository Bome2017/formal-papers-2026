module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Hellmuth, Anna Lindeberg, Vincent
   Moulton, "Encoding Phylogenetic Networks with Least Common Ancestor Constraints",
   arXiv:2606.16963 (v1), https://arxiv.org/abs/2606.16963v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16963.TripleEncoding

/-!
# Counterexamples for Pairwise LCA Encodings (`\label{cor:relIFFsrel}`, Figures 1, 3, and 4)

This module provides reusable decidable verification helpers for concrete finite DAGs on `ℕ` and
formalizes the pairwise-LCA counterexamples and separation witnesses from Sections 1–5 of
Marc Hellmuth, Anna Lindeberg, and Vincent Moulton, *Encoding Phylogenetic Networks with Least
Common Ancestor Constraints* (`arXiv:2606.16963v1`):

1. **Edgeless DAGs without fixed leaf set**:
   `edgelessOneDAG` and `edgelessTwoDAG` (`edgelessPair_encodedByRel_not_strictRel`).
2. **Figure 1 — Non-encodability of general DAGs and networks by $\trianglelefteq$**:
   `fig1G1`, `fig1G2`, `fig1G3`, and `fig1G4` (`fig1_noEncode`), matching the exact graphs in
   `encoding-figs/no-encode.pdf`.
3. **Figure 3 — 2-Regularization and canonical DAGs vs. $\trianglelefteq_G$**:
   `fig3G` and `fig3H` (`fig3_canonG_relG`), matching `encoding-figs/canonG-relG.pdf`.
4. **Figure 4 — Non-encodability of unrestricted normal networks by $\trianglelefteq$ and
   $\trianglelefteq^3$**:
   `fig4N` and `fig4N'` (`fig4_normal_not_encoded`), matching `encoding-figs/normal.pdf`.

Triple-encoding counterexamples (Figures 5, 6, and 7), Figure 2 strict subclass-inclusion witnesses,
diagram errata disproofs, and joint intended-domain non-vacuity witnesses are proved in
`Papers.arxiv_2606_16963.TripleCounterexamples`.

## Source correspondence

- `main_Encoding.tex` (`arXiv:2606.16963v1`):
  `\label{fig:noEncode}`,
  `\label{fig:normal}`.

## Formalization Notes

None for the items in this module; see `README.md` and
`Papers.arxiv_2606_16963.TripleCounterexamples` for diagram notes on Figures 2 and 5.
-/

@[expose] public section

namespace Papers.arxiv_2606_16963
open Finset Relation

section Counterexamples

/-! ### 1. General Helpers for Concrete Finite DAGs and Fast Boolean Verification -/

theorem DAG.Iso.v_card_eq {V : Type*} {G H : DAG V} (h : G.Iso H) : G.V.card = H.V.card := by
  rcases h with ⟨_, φ, _, _⟩
  exact Finset.card_bij
    (fun x hx ↦ (φ ⟨x, hx⟩).1)
    (fun x hx ↦ (φ ⟨x, hx⟩).2)
    (fun x₁ _ x₂ _ hEq ↦ congrArg Subtype.val (φ.injective (Subtype.ext hEq)))
    (fun y hy ↦ ⟨(φ.symm ⟨y, hy⟩).1, (φ.symm ⟨y, hy⟩).2,
      congrArg Subtype.val (Equiv.apply_symm_apply φ ⟨y, hy⟩)⟩)

theorem DAG.Iso.e_card_eq {V : Type*} {G H : DAG V} (h : G.Iso H) : G.E.card = H.E.card := by
  rcases h with ⟨_, φ, hadj, _⟩
  refine Finset.card_bij
    (fun e he ↦ ((φ ⟨e.1, G.fst_mem_V he⟩).1, (φ ⟨e.2, G.snd_mem_V he⟩).1))
    (fun e he ↦ (hadj ⟨e.1, G.fst_mem_V he⟩ ⟨e.2, G.snd_mem_V he⟩).mp he)
    (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
    (fun e' he' ↦ ?_)
  · rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨h1, h2⟩
    have h1' := congrArg (fun z : G.V ↦ z.1) (φ.injective (Subtype.ext h1))
    have h2' := congrArg (fun z : G.V ↦ z.1) (φ.injective (Subtype.ext h2))
    exact Prod.ext h1' h2'
  · let u₀ : G.V := φ.symm ⟨e'.1, H.fst_mem_V he'⟩
    let v₀ : G.V := φ.symm ⟨e'.2, H.snd_mem_V he'⟩
    have hφu : φ u₀ = ⟨e'.1, H.fst_mem_V he'⟩ := Equiv.apply_symm_apply φ _
    have hφv : φ v₀ = ⟨e'.2, H.snd_mem_V he'⟩ := Equiv.apply_symm_apply φ _
    have he₀ : (u₀.1, v₀.1) ∈ G.E := (hadj u₀ v₀).mpr (by rwa [hφu, hφv])
    exact ⟨(u₀.1, v₀.1), he₀, Prod.ext (congrArg Subtype.val hφu) (congrArg Subtype.val hφv)⟩

/-- Any network containing at most one hybrid vertex in total is level-1. -/
theorem DAG.isLevelOne_of_subsingleton_hybrids {V : Type*} [DecidableEq V] {N : DAG V}
    (hNet : N.IsNetwork) (hSub : ∀ h₁ h₂, N.IsHybrid h₁ → N.IsHybrid h₂ → h₁ = h₂) :
    N.IsLevelOne :=
  ⟨hNet, fun _ _ _ _ h₁ _ h₂ _ hH₁ hH₂ ↦ hSub h₁ h₂ hH₁ hH₂⟩

/-- Constructor for finite DAGs on `ℕ` from vertex and arc lists whose arcs are strictly
increasing (`e.1 < e.2`), ensuring acyclicity automatically. -/
def mkListDAG (vl : List ℕ) (el : List (ℕ × ℕ))
    (hV : vl ≠ []) (hE : ∀ e ∈ el, e.1 ∈ vl ∧ e.2 ∈ vl ∧ e.1 < e.2) : DAG ℕ where
  V := vl.toFinset
  E := el.toFinset
  v_nonempty := by
    cases vl with
    | nil => exact (hV rfl).elim
    | cons a l => exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩
  edges_valid := fun e he ↦ by
    have he' := hE e (List.mem_toFinset.mp he)
    exact ⟨List.mem_toFinset.mpr he'.1, List.mem_toFinset.mpr he'.2.1⟩
  acyclic := by
    have hlt : ∀ a b, TransGen (fun u w ↦ (u, w) ∈ el.toFinset) a b → a < b := by
      intro a b htr
      induction htr with
      | single hab => exact (hE _ (List.mem_toFinset.mp hab)).2.2
      | tail _ hbc ih => exact Nat.lt_trans ih (hE _ (List.mem_toFinset.mp hbc)).2.2
    exact fun v _ htr ↦ Nat.lt_irrefl v (hlt v v htr)

@[simp]
theorem mkListDAG_V (vl : List ℕ) (el : List (ℕ × ℕ)) (hV) (hE) :
    (mkListDAG vl el hV hE).V = vl.toFinset := rfl

@[simp]
theorem mkListDAG_E (vl : List ℕ) (el : List (ℕ × ℕ)) (hV) (hE) :
    (mkListDAG vl el hV hE).E = el.toFinset := rfl

/-- In-degree of vertex `v` in a list-specified DAG `(vl, el)`. -/
def listInDeg (vl : List ℕ) (el : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (vl.dedup.filter (fun u ↦ decide ((u, v) ∈ el))).length

/-- Out-degree of vertex `v` in a list-specified DAG `(vl, el)`. -/
def listOutDeg (vl : List ℕ) (el : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (vl.dedup.filter (fun u ↦ decide ((v, u) ∈ el))).length

theorem mkListDAG_indeg_eq (vl : List ℕ) (el : List (ℕ × ℕ)) (hV) (hE) (v : ℕ) :
    (mkListDAG vl el hV hE).indeg v = listInDeg vl el v := by
  have hEq : (mkListDAG vl el hV hE).inNeighbors v =
      (vl.dedup.filter (fun u ↦ decide ((u, v) ∈ el))).toFinset := by
    ext u
    simp only [DAG.mem_inNeighbors, mkListDAG_E, List.mem_toFinset, List.mem_filter,
      List.mem_dedup, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨(hE _ h).1, h⟩, fun h ↦ h.2⟩
  rw [DAG.indeg_def, hEq, List.toFinset_card_of_nodup (vl.nodup_dedup.filter _)]
  rfl

theorem mkListDAG_outdeg_eq (vl : List ℕ) (el : List (ℕ × ℕ)) (hV) (hE) (v : ℕ) :
    (mkListDAG vl el hV hE).outdeg v = listOutDeg vl el v := by
  have hEq : (mkListDAG vl el hV hE).outNeighbors v =
      (vl.dedup.filter (fun u ↦ decide ((v, u) ∈ el))).toFinset := by
    ext u
    simp only [DAG.mem_outNeighbors, mkListDAG_E, List.mem_toFinset, List.mem_filter,
      List.mem_dedup, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨(hE _ h).2.1, h⟩, fun h ↦ h.2⟩
  rw [DAG.outdeg_def, hEq, List.toFinset_card_of_nodup (vl.nodup_dedup.filter _)]
  rfl

theorem mkListDAG_leaves_eq (vl : List ℕ) (el : List (ℕ × ℕ)) (hV) (hE) :
    (mkListDAG vl el hV hE).leaves =
      (vl.filter (fun v ↦ listOutDeg vl el v == 0)).toFinset := by
  ext v
  simp [DAG.mem_leaves, DAG.isLeaf_def, mkListDAG_outdeg_eq]

theorem mkListDAG_isNetwork_iff (vl : List ℕ) (el : List (ℕ × ℕ)) (hV) (hE) :
    (mkListDAG vl el hV hE).IsNetwork ↔
      (vl.dedup.filter (fun v ↦ listInDeg vl el v == 0)).length == 1 := by
  have hEq : (mkListDAG vl el hV hE).roots =
      (vl.dedup.filter (fun v ↦ listInDeg vl el v == 0)).toFinset := by
    ext v
    simp [DAG.mem_roots, DAG.isRoot_def, mkListDAG_indeg_eq]
  rw [DAG.isNetwork_def, hEq, List.toFinset_card_of_nodup (vl.nodup_dedup.filter _)]
  simp

theorem mkListDAG_isTree_iff (vl : List ℕ) (el : List (ℕ × ℕ)) (hV) (hE) :
    (mkListDAG vl el hV hE).IsTree ↔
      (mkListDAG vl el hV hE).IsNetwork ∧ ∀ v ∈ vl, listInDeg vl el v < 2 := by
  rw [DAG.isTree_def]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have hv' : v ∈ (mkListDAG vl el hV hE).V := List.mem_toFinset.mpr hv
    have hn := h v hv'
    rw [DAG.isHybrid_iff, mkListDAG_indeg_eq, and_iff_right hv'] at hn
    omega
  · rw [DAG.isHybrid_iff, mkListDAG_indeg_eq]
    have hlt := h v (List.mem_toFinset.mp hv)
    omega

theorem mkListDAG_isPhylogenetic_iff (vl : List ℕ) (el : List (ℕ × ℕ)) (hV) (hE) :
    (mkListDAG vl el hV hE).IsPhylogenetic ↔
      ∀ v ∈ vl, ¬ (listOutDeg vl el v = 1 ∧ listInDeg vl el v ≤ 1) := by
  rw [DAG.isPhylogenetic_def]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · simpa [mkListDAG_outdeg_eq, mkListDAG_indeg_eq] using h v (List.mem_toFinset.mpr hv)
  · simpa [mkListDAG_outdeg_eq, mkListDAG_indeg_eq] using h v (List.mem_toFinset.mp hv)

theorem mkListDAG_isStrongPhylogenetic_iff (vl : List ℕ) (el : List (ℕ × ℕ)) (hV) (hE) :
    (mkListDAG vl el hV hE).IsStrongPhylogenetic ↔
      ∀ v ∈ vl, listOutDeg vl el v ≠ 1 := by
  rw [DAG.isStrongPhylogenetic_def]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · simpa [mkListDAG_outdeg_eq] using h v (List.mem_toFinset.mpr hv)
  · simpa [mkListDAG_outdeg_eq] using h v (List.mem_toFinset.mp hv)

theorem mkListDAG_isSeparated_iff (vl : List ℕ) (el : List (ℕ × ℕ)) (hV) (hE) :
    (mkListDAG vl el hV hE).IsSeparated ↔
      ∀ v ∈ vl, 2 ≤ listInDeg vl el v → listOutDeg vl el v = 1 := by
  rw [DAG.isSeparated_def]
  refine ⟨fun h v hv hin ↦ ?_, fun h v hv hHyb ↦ ?_⟩
  · have hv' : v ∈ (mkListDAG vl el hV hE).V := List.mem_toFinset.mpr hv
    rw [← mkListDAG_outdeg_eq vl el hV hE]
    exact h v hv' ⟨hv', by rwa [mkListDAG_indeg_eq]⟩
  · rw [mkListDAG_outdeg_eq]
    exact h v (List.mem_toFinset.mp hv) (by rw [← mkListDAG_indeg_eq vl el hV hE]; exact hHyb.2)

theorem mkListDAG_isBinary_iff (vl : List ℕ) (el : List (ℕ × ℕ)) (hV) (hE) :
    (mkListDAG vl el hV hE).IsBinary ↔
      (∀ v ∈ vl, listInDeg vl el v ≤ 1 → listOutDeg vl el v = 0 ∨ listOutDeg vl el v = 2) ∧
      (∀ v ∈ vl, 2 ≤ listInDeg vl el v → listInDeg vl el v = 2 ∧ listOutDeg vl el v = 1) := by
  rw [DAG.isBinary_def]
  refine and_congr ⟨fun h v hv hin ↦ ?_, fun h v hv htv ↦ ?_⟩
      ⟨fun h v hv hin ↦ ?_, fun h v hv hhyb ↦ ?_⟩
  · have hv' : v ∈ (mkListDAG vl el hV hE).V := List.mem_toFinset.mpr hv
    rcases h v hv' ⟨hv', by rwa [mkListDAG_indeg_eq]⟩ with hL | h2
    · exact Or.inl (by rw [← mkListDAG_outdeg_eq vl el hV hE]; exact hL.2)
    · exact Or.inr (by rwa [← mkListDAG_outdeg_eq vl el hV hE])
  · rcases h v (List.mem_toFinset.mp hv) (by rw [← mkListDAG_indeg_eq vl el hV hE]; exact htv.2)
      with h0 | h2
    · exact Or.inl ⟨hv, by rwa [mkListDAG_outdeg_eq]⟩
    · exact Or.inr (by rwa [mkListDAG_outdeg_eq])
  · have hv' : v ∈ (mkListDAG vl el hV hE).V := List.mem_toFinset.mpr hv
    have res := h v hv' ⟨hv', by rwa [mkListDAG_indeg_eq]⟩
    rwa [mkListDAG_indeg_eq, mkListDAG_outdeg_eq] at res
  · rw [mkListDAG_indeg_eq, mkListDAG_outdeg_eq]
    exact h v (List.mem_toFinset.mp hv) (by rw [← mkListDAG_indeg_eq vl el hV hE]; exact hhyb.2)

theorem mkListDAG_isTreeChild_iff (vl : List ℕ) (el : List (ℕ × ℕ)) (hV) (hE) :
    (mkListDAG vl el hV hE).IsTreeChild ↔
      ∀ v ∈ vl, listOutDeg vl el v ≠ 0 →
        ∃ u ∈ vl, (v, u) ∈ el ∧ listInDeg vl el u = 1 := by
  rw [DAG.isTreeChild_def]
  refine ⟨fun h v hv hne ↦ ?_, fun h v hv hnl ↦ ?_⟩
  · have hv' : v ∈ (mkListDAG vl el hV hE).V := List.mem_toFinset.mpr hv
    have hnl : v ∉ (mkListDAG vl el hV hE).leaves := fun hL ↦ by
      have h0 := (DAG.mem_leaves.mp hL).2
      rw [mkListDAG_outdeg_eq] at h0
      exact hne h0
    rcases h v hv' hnl with ⟨u, hvu, hin⟩
    have hvu' := List.mem_toFinset.mp hvu
    rw [mkListDAG_indeg_eq] at hin
    exact ⟨u, (hE _ hvu').2.1, hvu', hin⟩
  · have hne : listOutDeg vl el v ≠ 0 := fun h0 ↦
      hnl (DAG.mem_leaves.mpr ⟨hv, by rwa [mkListDAG_outdeg_eq]⟩)
    rcases h v (List.mem_toFinset.mp hv) hne with ⟨u, _, hvu, hin⟩
    exact ⟨u, List.mem_toFinset.mpr hvu, by rwa [mkListDAG_indeg_eq]⟩

/-- Single forward-reachability step over `List.range n`. -/
def rangeStep (el : List (ℕ × ℕ)) (n : ℕ) (fr : List ℕ) : List ℕ :=
  (List.range n).filter (fun x ↦ decide (x ∈ fr) || el.any (fun e ↦ decide (e.1 ∈ fr) && e.2 == x))

/-- Fast kernel-decidable reachability test in `mkListDAG`. -/
def listReach (el : List (ℕ × ℕ)) (n b a : ℕ) : Bool :=
  decide (a ∈ (rangeStep el n)^[n] [b])

private lemma mem_rangeStep {el : List (ℕ × ℕ)} {n : ℕ} {fr : List ℕ} {x : ℕ} :
    x ∈ rangeStep el n fr ↔ x < n ∧ (x ∈ fr ∨ ∃ e ∈ el, e.1 ∈ fr ∧ e.2 = x) := by
  simp [rangeStep]

theorem mkListDAG_anc_iff_listReach {vl : List ℕ} {el : List (ℕ × ℕ)} {hV} {hE}
    (n : ℕ) (hBound : ∀ v ∈ vl, v < n) {a b : ℕ} :
    (mkListDAG vl el hV hE).Anc a b ↔
      a ∈ vl ∧ b ∈ vl ∧ listReach el n b a = true := by
  have hStep_sub : ∀ fr : List ℕ, (∀ z ∈ fr, z < n) →
      ∀ z, z ∈ fr → z ∈ rangeStep el n fr := fun fr hfr z hz ↦
    mem_rangeStep.mpr ⟨hfr z hz, Or.inl hz⟩
  have hIter_lt : ∀ k, b < n → ∀ z ∈ (rangeStep el n)^[k] [b], z < n := by
    intro k hb
    induction k with
    | zero =>
      intro z hz; rw [Function.iterate_zero_apply, List.mem_singleton] at hz; exact hz ▸ hb
    | succ k _ =>
      intro z hz; rw [Function.iterate_succ_apply'] at hz; exact (mem_rangeStep.mp hz).1
  have hStep_path : ∀ k x, x ∈ (rangeStep el n)^[k] [b] →
      ReflTransGen (fun u w ↦ (u, w) ∈ el.toFinset) b x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [Function.iterate_zero_apply, List.mem_singleton] at hx
      exact hx ▸ ReflTransGen.refl
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', mem_rangeStep] at hx
      rcases hx.2 with hx' | ⟨e, he, he1, rfl⟩
      · exact ih x hx'
      · exact (ih e.1 he1).tail (List.mem_toFinset.mpr he)
  have hPath_le : ∀ x y, ReflTransGen (fun u w ↦ (u, w) ∈ el.toFinset) x y → x ≤ y := by
    intro x y hp
    induction hp with
    | refl => exact le_rfl
    | tail _ h ih => have := (hE _ (List.mem_toFinset.mp h)).2.2; omega
  have hPath_mem : ∀ x y, x < n → ReflTransGen (fun u w ↦ (u, w) ∈ el.toFinset) x y →
      ∃ k ≤ y - x, y ∈ (rangeStep el n)^[k] [x] := by
    intro x y hxn hp
    induction hp with
    | refl => exact ⟨0, by omega, by simp⟩
    | @tail y z hxy hyz ih =>
      rcases ih with ⟨k, hk, hyk⟩
      have hyz' := List.mem_toFinset.mp hyz
      have hxy_le := hPath_le x y hxy
      have hlt := (hE _ hyz').2.2
      have hzn : z < n := hBound z (hE _ hyz').2.1
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', mem_rangeStep]
      exact ⟨hzn, Or.inr ⟨(y, z), hyz', hyk, rfl⟩⟩
  have hIter_mono : ∀ i j, b < n → i ≤ j →
      ∀ z, z ∈ (rangeStep el n)^[i] [b] → z ∈ (rangeStep el n)^[j] [b] := by
    intro i j hbn hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => intro z hz; exact hz
    | succ d ih =>
      intro z hz
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact hStep_sub _ (hIter_lt (i + d) hbn) z (ih (Nat.le_add_right i d) z hz)
  rw [DAG.anc_iff, mkListDAG_V, mkListDAG_E, List.mem_toFinset, List.mem_toFinset]
  refine and_congr_right fun ha ↦ and_congr_right fun hb ↦ ?_
  simp only [listReach, decide_eq_true_eq]
  refine ⟨fun hp ↦ ?_, hStep_path n a⟩
  have hbn := hBound b hb
  have han := hBound a ha
  rcases hPath_mem b a hbn hp with ⟨k, hk, hak⟩
  exact hIter_mono k n hbn (by omega) a hak

/-- Pure `Bool` test for `IsShortcutFree` on `mkListDAG`. -/
def listIsShortcutFree (vl : List ℕ) (el : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  el.all fun e ↦ vl.all fun z ↦
    !((listReach el n z e.2 && decide (e.2 ≠ z)) && (listReach el n e.1 z && decide (z ≠ e.1)))

theorem mkListDAG_isShortcutFree_iff {vl : List ℕ} {el : List (ℕ × ℕ)} {hV} {hE}
    (n : ℕ) (hBound : ∀ v ∈ vl, v < n) :
    (mkListDAG vl el hV hE).IsShortcutFree ↔ listIsShortcutFree vl el n = true := by
  rw [DAG.isShortcutFree_def]
  simp only [listIsShortcutFree, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, not_not]
  refine ⟨fun h e he z hz ↦ ?_, fun h u w ⟨huw, z, hzV, hwz, hzu⟩ ↦ ?_⟩
  · by_contra hall
    push Not at hall
    rcases hall with ⟨⟨h1, hne2⟩, h2, hne1⟩
    have hz' : z ∈ (mkListDAG vl el hV hE).V := List.mem_toFinset.mpr hz
    refine h e.1 e.2 ⟨List.mem_toFinset.mpr he, z, hz', ?_, ?_⟩
    · rw [DAG.strictAnc_iff, mkListDAG_anc_iff_listReach n hBound]
      exact ⟨⟨(hE e he).2.1, hz, by simpa using h1⟩, hne2⟩
    · rw [DAG.strictAnc_iff, mkListDAG_anc_iff_listReach n hBound]
      exact ⟨⟨hz, (hE e he).1, by simpa using h2⟩, hne1⟩
  · have huw' := List.mem_toFinset.mp huw
    have hz' := List.mem_toFinset.mp hzV
    rw [DAG.strictAnc_iff, mkListDAG_anc_iff_listReach n hBound] at hwz hzu
    rcases h (u, w) huw' z hz' with (h1 | h2) | (h3 | h4)
    · rw [hwz.1.2.2] at h1; cases h1
    · exact hwz.2 h2
    · rw [hzu.1.2.2] at h3; cases h3
    · exact hzu.2 h4

/-- Pure `Bool` test for `IsUniqueLCA x y u` on `mkListDAG`. -/
def listIsUniqueLCA (vl : List ℕ) (el : List (ℕ × ℕ)) (n x y u : ℕ) : Bool :=
  decide (u ∈ vl) && listReach el n u x && listReach el n u y &&
    vl.all fun v ↦ !(listReach el n v x && listReach el n v y) || listReach el n v u

theorem mkListDAG_isUniqueLCA_iff {vl : List ℕ} {el : List (ℕ × ℕ)} {hV} {hE}
    (n : ℕ) (hBound : ∀ v ∈ vl, v < n) {x y u : ℕ} (hx : x ∈ vl) (hy : y ∈ vl) :
    (mkListDAG vl el hV hE).IsUniqueLCA x y u ↔ listIsUniqueLCA vl el n x y u = true := by
  let G := mkListDAG vl el hV hE
  rw [G.isUniqueLCA_iff_least]
  simp only [listIsUniqueLCA, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, decide_eq_true_eq, and_assoc]
  refine ⟨fun ⟨⟨hxu, hyu⟩, hleast⟩ ↦ ?_, fun ⟨huV, hxu, hyu, hleast⟩ ↦ ?_⟩
  · rcases (mkListDAG_anc_iff_listReach n hBound).mp hxu with ⟨_, huV, hxu'⟩
    rcases (mkListDAG_anc_iff_listReach n hBound).mp hyu with ⟨_, _, hyu'⟩
    refine ⟨huV, hxu', hyu', fun v hvV ↦ ?_⟩
    by_cases hca : listReach el n v x = true ∧ listReach el n v y = true
    · refine Or.inr ?_
      have huv := hleast v
        ⟨(mkListDAG_anc_iff_listReach n hBound).mpr ⟨hx, hvV, hca.1⟩,
         (mkListDAG_anc_iff_listReach n hBound).mpr ⟨hy, hvV, hca.2⟩⟩
      exact ((mkListDAG_anc_iff_listReach n hBound).mp huv).2.2
    · refine Or.inl ?_
      cases hrx : listReach el n v x <;> cases hry : listReach el n v y <;> simp_all
  · refine ⟨⟨(mkListDAG_anc_iff_listReach n hBound).mpr ⟨hx, huV, hxu⟩,
        (mkListDAG_anc_iff_listReach n hBound).mpr ⟨hy, huV, hyu⟩⟩, fun v ⟨hxv, hyv⟩ ↦ ?_⟩
    rcases (mkListDAG_anc_iff_listReach n hBound).mp hxv with ⟨_, hvV, hxv'⟩
    rcases (mkListDAG_anc_iff_listReach n hBound).mp hyv with ⟨_, _, hyv'⟩
    rcases hleast v hvV with hfalse | huv'
    · rw [hxv', hyv'] at hfalse; cases hfalse
    · exact (mkListDAG_anc_iff_listReach n hBound).mpr ⟨huV, hvV, huv'⟩

/-- Pure `Bool` test for `IsTwoLCARelevant` on `mkListDAG`. -/
def listIsTwoLCARelevant (vl xl : List ℕ) (el : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  vl.all fun u ↦ xl.any fun x ↦ xl.any fun y ↦ listIsUniqueLCA vl el n x y u

theorem mkListDAG_isTwoLCARelevant_iff {vl xl : List ℕ} {el : List (ℕ × ℕ)} {hV} {hE}
    (n : ℕ) (hBound : ∀ v ∈ vl, v < n)
    (hL : (mkListDAG vl el hV hE).leaves = xl.toFinset) :
    (mkListDAG vl el hV hE).IsTwoLCARelevant ↔ listIsTwoLCARelevant vl xl el n = true := by
  let G := mkListDAG vl el hV hE
  rw [G.isTwoLCARelevant_def, mkListDAG_V, hL]
  simp only [listIsTwoLCARelevant, List.all_eq_true, List.any_eq_true, List.mem_toFinset]
  refine forall₂_congr fun u _ ↦ exists_congr fun x ↦ and_congr_right fun hxX ↦
    exists_congr fun y ↦ and_congr_right fun hyX ↦ ?_
  have hxV : x ∈ vl :=
    List.mem_toFinset.mp (G.leaves_subset_V (hL.symm ▸ List.mem_toFinset.mpr hxX))
  have hyV : y ∈ vl :=
    List.mem_toFinset.mp (G.leaves_subset_V (hL.symm ▸ List.mem_toFinset.mpr hyX))
  exact mkListDAG_isUniqueLCA_iff n hBound hxV hyV

/-- Pure `Bool` test for `HasTwoLCAProperty` on `mkListDAG`. -/
def listHasTwoLCAProperty (vl xl : List ℕ) (el : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  xl.all fun x ↦ xl.all fun y ↦ vl.any fun u ↦ listIsUniqueLCA vl el n x y u

theorem mkListDAG_hasTwoLCAProperty_iff {vl xl : List ℕ} {el : List (ℕ × ℕ)} {hV} {hE}
    (n : ℕ) (hBound : ∀ v ∈ vl, v < n)
    (hL : (mkListDAG vl el hV hE).leaves = xl.toFinset) :
    (mkListDAG vl el hV hE).HasTwoLCAProperty ↔ listHasTwoLCAProperty vl xl el n = true := by
  let G := mkListDAG vl el hV hE
  rw [G.hasTwoLCAProperty_def, hL]
  simp only [listHasTwoLCAProperty, List.all_eq_true, List.any_eq_true, List.mem_toFinset]
  refine forall₂_congr fun x hxX ↦ forall₂_congr fun y hyX ↦ ?_
  have hxV : x ∈ vl :=
    List.mem_toFinset.mp (G.leaves_subset_V (hL.symm ▸ List.mem_toFinset.mpr hxX))
  have hyV : y ∈ vl :=
    List.mem_toFinset.mp (G.leaves_subset_V (hL.symm ▸ List.mem_toFinset.mpr hyX))
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, List.mem_toFinset.mp hu.1.1.1.2.1,
      (mkListDAG_isUniqueLCA_iff n hBound hxV hyV).mp hu⟩,
    fun ⟨u, _, hu⟩ ↦ ⟨u, (mkListDAG_isUniqueLCA_iff n hBound hxV hyV).mpr hu⟩⟩

/-- Pure `Bool` test for `(pairSet a b, pairSet c d) ∈ G.lcaRel` on `mkListDAG`. -/
def listPairLcaRel (vl : List ℕ) (el : List (ℕ × ℕ)) (n a b c d : ℕ) : Bool :=
  vl.any fun u ↦ vl.any fun v ↦
    listIsUniqueLCA vl el n a b u && listIsUniqueLCA vl el n c d v && listReach el n v u

theorem mkListDAG_pairSet_mem_lcaRel_iff {vl xl : List ℕ} {el : List (ℕ × ℕ)} {hV} {hE}
    (n : ℕ) (hBound : ∀ v ∈ vl, v < n)
    (hL : (mkListDAG vl el hV hE).leaves = xl.toFinset)
    {a b c d : ℕ} (ha : a ∈ xl) (hb : b ∈ xl) (hc : c ∈ xl) (hd : d ∈ xl) :
    (pairSet a b, pairSet c d) ∈ (mkListDAG vl el hV hE).lcaRel ↔
      listPairLcaRel vl el n a b c d = true := by
  let G := mkListDAG vl el hV hE
  have haL : a ∈ G.leaves := hL.symm ▸ List.mem_toFinset.mpr ha
  have hbL : b ∈ G.leaves := hL.symm ▸ List.mem_toFinset.mpr hb
  have hcL : c ∈ G.leaves := hL.symm ▸ List.mem_toFinset.mpr hc
  have hdL : d ∈ G.leaves := hL.symm ▸ List.mem_toFinset.mpr hd
  have haV : a ∈ vl := List.mem_toFinset.mp (G.leaves_subset_V haL)
  have hbV : b ∈ vl := List.mem_toFinset.mp (G.leaves_subset_V hbL)
  have hcV : c ∈ vl := List.mem_toFinset.mp (G.leaves_subset_V hcL)
  have hdV : d ∈ vl := List.mem_toFinset.mp (G.leaves_subset_V hdL)
  rw [G.pairSet_mem_lcaRel haL hbL hcL hdL]
  simp only [listPairLcaRel, List.any_eq_true, Bool.and_eq_true, and_assoc]
  refine ⟨fun ⟨u, v, hu, hv, huv⟩ ↦ ?_, fun ⟨u, huV, v, hvV, hu, hv, huv⟩ ↦ ?_⟩
  · rcases (mkListDAG_anc_iff_listReach n hBound).mp huv with ⟨huV, hvV, huv'⟩
    exact ⟨u, huV, v, hvV,
      (mkListDAG_isUniqueLCA_iff n hBound haV hbV).mp hu,
      (mkListDAG_isUniqueLCA_iff n hBound hcV hdV).mp hv, huv'⟩
  · exact ⟨u, v,
      (mkListDAG_isUniqueLCA_iff n hBound haV hbV).mpr hu,
      (mkListDAG_isUniqueLCA_iff n hBound hcV hdV).mpr hv,
      (mkListDAG_anc_iff_listReach n hBound).mpr ⟨huV, hvV, huv⟩⟩

theorem mkListDAG_lca2Verts_eq {vl xl ul : List ℕ} {el : List (ℕ × ℕ)} {hV} {hE}
    (n : ℕ) (hBound : ∀ v ∈ vl, v < n)
    (hL : (mkListDAG vl el hV hE).leaves = xl.toFinset)
    (hCheck : (vl.all fun v ↦
      (xl.any fun x ↦ xl.any fun y ↦ listIsUniqueLCA vl el n x y v) ==
        decide (v ∈ ul)) = true)
    (hSubU : ∀ v ∈ ul, v ∈ vl) :
    (mkListDAG vl el hV hE).lca2Verts = ul.toFinset := by
  let G := mkListDAG vl el hV hE
  ext v
  rw [DAG.mem_lca2Verts, hL, List.mem_toFinset]
  by_cases hv : v ∈ vl
  · have hvEq := beq_iff_eq.mp (List.all_eq_true.mp hCheck v hv)
    rw [Bool.eq_iff_iff] at hvEq
    simp only [List.any_eq_true, decide_eq_true_eq] at hvEq
    rw [← hvEq]
    simp only [List.mem_toFinset]
    refine exists_congr fun x ↦ and_congr_right fun hx ↦
      exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
    have hxV : x ∈ vl :=
      List.mem_toFinset.mp (G.leaves_subset_V (hL.symm ▸ List.mem_toFinset.mpr hx))
    have hyV : y ∈ vl :=
      List.mem_toFinset.mp (G.leaves_subset_V (hL.symm ▸ List.mem_toFinset.mpr hy))
    exact mkListDAG_isUniqueLCA_iff n hBound hxV hyV
  · refine ⟨fun ⟨x, _, y, _, hu⟩ ↦ (hv (List.mem_toFinset.mp hu.1.1.1.2.1)).elim,
      fun h ↦ (hv (hSubU v h)).elim⟩

theorem lcaRel_eq_of_pairSet_iff {V : Type*} {G H : DAG V} {X : Finset V}
    (hLG : G.leaves = X) (hLH : H.leaves = X)
    (hPt : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      ((pairSet a b, pairSet c d) ∈ G.lcaRel ↔ (pairSet a b, pairSet c d) ∈ H.lcaRel)) :
    G.lcaRel = H.lcaRel := by
  ext ⟨p, q⟩
  by_cases hp : p ∈ pairs2 X
  · by_cases hq : q ∈ pairs2 X
    · rcases mem_pairs2.mp hp with ⟨a, ha, b, hb, rfl⟩
      rcases mem_pairs2.mp hq with ⟨c, hc, d, hd, rfl⟩
      exact hPt a ha b hb c hc d hd
    · exact ⟨fun h ↦ (hq (hLG ▸ (DAG.mem_lcaRel.mp h).2.1)).elim,
        fun h ↦ (hq (hLH ▸ (DAG.mem_lcaRel.mp h).2.1)).elim⟩
  · exact ⟨fun h ↦ (hp (hLG ▸ (DAG.mem_lcaRel.mp h).1)).elim,
      fun h ↦ (hp (hLH ▸ (DAG.mem_lcaRel.mp h).1)).elim⟩

theorem lcaRel_eq_of_listPairLcaRel_eq {vl₁ vl₂ xl : List ℕ}
    {el₁ el₂ : List (ℕ × ℕ)} {hV₁} {hE₁} {hV₂} {hE₂}
    (n : ℕ) (hB₁ : ∀ v ∈ vl₁, v < n) (hB₂ : ∀ v ∈ vl₂, v < n)
    (hL₁ : (mkListDAG vl₁ el₁ hV₁ hE₁).leaves = xl.toFinset)
    (hL₂ : (mkListDAG vl₂ el₂ hV₂ hE₂).leaves = xl.toFinset)
    (hCheck : (xl.all fun a ↦ xl.all fun b ↦ xl.all fun c ↦ xl.all fun d ↦
      listPairLcaRel vl₁ el₁ n a b c d == listPairLcaRel vl₂ el₂ n a b c d) = true) :
    (mkListDAG vl₁ el₁ hV₁ hE₁).lcaRel = (mkListDAG vl₂ el₂ hV₂ hE₂).lcaRel := by
  refine lcaRel_eq_of_pairSet_iff hL₁ hL₂ fun a ha b hb c hc d hd ↦ ?_
  have ha' := List.mem_toFinset.mp ha
  have hb' := List.mem_toFinset.mp hb
  have hc' := List.mem_toFinset.mp hc
  have hd' := List.mem_toFinset.mp hd
  rw [mkListDAG_pairSet_mem_lcaRel_iff n hB₁ hL₁ ha' hb' hc' hd',
    mkListDAG_pairSet_mem_lcaRel_iff n hB₂ hL₂ ha' hb' hc' hd']
  simp only [List.all_eq_true, beq_iff_eq] at hCheck
  rw [hCheck a ha' b hb' c hc' d hd']

theorem lcaRel3_eq_of_lcaRel_eq {V : Type*} {G H : DAG V}
    (hL : G.leaves = H.leaves) (hRel : G.lcaRel = H.lcaRel) :
    G.lcaRel3 = H.lcaRel3 := by
  ext ⟨p, q⟩
  simp only [DAG.mem_lcaRel3, hL, hRel]

theorem isEncodedByRel_pair {V : Type*} {G₁ G₂ : DAG V} (hRelNe : G₁.lcaRel ≠ G₂.lcaRel) :
    IsEncodedByRel ({G₁, G₂} : Set (DAG V)) := by
  have hnIso : ¬ G₁.Iso G₂ := fun h ↦ hRelNe h.lcaRel_eq
  rintro G (rfl | rfl) H (rfl | rfl)
  · exact ⟨fun _ ↦ rfl, fun _ ↦ DAG.Iso.refl _⟩
  · exact ⟨fun h ↦ (hnIso h).elim, fun h ↦ (hRelNe h).elim⟩
  · exact ⟨fun h ↦ (hnIso h.symm).elim, fun h ↦ (hRelNe h.symm).elim⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ DAG.Iso.refl _⟩

theorem isEncodedByRel3_pair {V : Type*} {G₁ G₂ : DAG V} (hRel3Ne : G₁.lcaRel3 ≠ G₂.lcaRel3) :
    IsEncodedByRel3 ({G₁, G₂} : Set (DAG V)) := by
  have hnIso : ¬ G₁.Iso G₂ := fun h ↦ hRel3Ne h.lcaRel3_eq
  rintro G (rfl | rfl) H (rfl | rfl)
  · exact ⟨fun _ ↦ rfl, fun _ ↦ DAG.Iso.refl _⟩
  · exact ⟨fun h ↦ (hnIso h).elim, fun h ↦ (hRel3Ne h).elim⟩
  · exact ⟨fun h ↦ (hnIso h.symm).elim, fun h ↦ (hRel3Ne h.symm).elim⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ DAG.Iso.refl _⟩

/-! ### 2. Edgeless DAGs Without Fixed Leaf Set -/

/-- The edgeless DAG $(S, \emptyset)$ on a non-empty finite vertex set $S$. -/
def edgelessDAG {V : Type*} (S : Finset V) (hS : S.Nonempty) : DAG V where
  V := S
  E := ∅
  v_nonempty := hS
  edges_valid := fun e he ↦ (notMem_empty e he).elim
  acyclic := fun _ _ htr ↦ notMem_empty _ (TransGen.head'_iff.mp htr).choose_spec.1

@[simp] theorem edgelessDAG_V {V : Type*} (S : Finset V) (hS : S.Nonempty) :
    (edgelessDAG S hS).V = S := rfl
@[simp] theorem edgelessDAG_E {V : Type*} (S : Finset V) (hS : S.Nonempty) :
    (edgelessDAG S hS).E = ∅ := rfl

@[simp]
theorem edgelessDAG_leaves {V : Type*} (S : Finset V) (hS : S.Nonempty) :
    (edgelessDAG S hS).leaves = S := by ext v; simp [DAG.mem_leaves, DAG.isLeaf_iff]

theorem edgelessDAG_anc_iff {V : Type*} {S : Finset V} {hS : S.Nonempty} {u v : V} :
    (edgelessDAG S hS).Anc u v ↔ u ∈ S ∧ v = u := by
  rw [DAG.anc_iff, edgelessDAG_V, edgelessDAG_E]
  refine ⟨fun ⟨hu, _, hpath⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, rfl⟩ ↦ ⟨hu, hu, ReflTransGen.refl⟩⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hpath with rfl | htr
  · rfl
  · exact (notMem_empty _ (TransGen.head'_iff.mp htr).choose_spec.1).elim

theorem edgelessDAG_isCommonAnc_iff {V : Type*} {S : Finset V} {hS : S.Nonempty} {x y w : V} :
    (edgelessDAG S hS).IsCommonAnc x y w ↔ x ∈ S ∧ w = x ∧ y = x := by
  rw [DAG.isCommonAnc_def, edgelessDAG_anc_iff, edgelessDAG_anc_iff]
  exact ⟨fun ⟨⟨hx, hwx⟩, _, hwy⟩ ↦ ⟨hx, hwx, hwy.symm.trans hwx⟩,
    fun ⟨hx, hw, hy⟩ ↦ by subst hw; subst hy; exact ⟨⟨hx, rfl⟩, hx, rfl⟩⟩

theorem edgelessDAG_isTwoLCARelevant {V : Type*} (S : Finset V) (hS : S.Nonempty) :
    (edgelessDAG S hS).IsTwoLCARelevant := fun v hv ↦
  ⟨v, (edgelessDAG_leaves S hS).symm ▸ hv, v, (edgelessDAG_leaves S hS).symm ▸ hv,
    (edgelessDAG S hS).isUniqueLCA_self hv⟩

@[simp]
theorem edgelessDAG_strictLcaRel {V : Type*} (S : Finset V) (hS : S.Nonempty) :
    (edgelessDAG S hS).strictLcaRel = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun ⟨p, q⟩ h ↦ ?_
  rcases DAG.mem_strictLcaRel.mp h with ⟨_, _, u, v, _, _, ⟨huv, hne⟩⟩
  exact hne (edgelessDAG_anc_iff.mp huv).2.symm

@[simp]
theorem edgelessDAG_lcaRel3 {V : Type*} (S : Finset V) (hS : S.Nonempty) :
    (edgelessDAG S hS).lcaRel3 = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun ⟨p, q⟩ h ↦ ?_
  rcases DAG.mem_lcaRel3.mp h with ⟨hrel, a, ha, b, hb, c, hc, hab, _, _, rfl, rfl⟩
  rcases (DAG.pairSet_mem_lcaRel ha hb ha hc).mp hrel with ⟨u, _, hu, _, _⟩
  exact hab (edgelessDAG_isCommonAnc_iff.mp hu.1.1).2.2.symm

@[simp]
theorem edgelessDAG_strictLcaRel3 {V : Type*} (S : Finset V) (hS : S.Nonempty) :
    (edgelessDAG S hS).strictLcaRel3 = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun ⟨p, q⟩ h ↦ ?_
  exact notMem_empty (p, q) (edgelessDAG_strictLcaRel S hS ▸ (DAG.mem_strictLcaRel3.mp h).1)

/-- 1-vertex edgeless DAG $(\{0\}, \emptyset)$. -/
def edgelessOneDAG : DAG ℕ := edgelessDAG {0} (singleton_nonempty 0)

/-- 2-vertex edgeless DAG $(\{0, 1\}, \emptyset)$. -/
def edgelessTwoDAG : DAG ℕ := edgelessDAG {0, 1} (insert_nonempty 0 {1})

/-- Sharpness of the fixed-leaf-set hypothesis in `\label{cor:relIFFsrel}`: the class
$\mathcal{C} = \{(\{0\}, \emptyset), (\{0, 1\}, \emptyset)\}$ with distinct leaf sets is encoded
by $\trianglelefteq$, whereas $\blacktriangleleft_G = \emptyset = \blacktriangleleft_H$ so
$\mathcal{C}$ is not encoded by $\blacktriangleleft$. -/
theorem edgelessPair_encodedByRel_not_strictRel :
    edgelessOneDAG.leaves ≠ edgelessTwoDAG.leaves ∧
      IsEncodedByRel ({edgelessOneDAG, edgelessTwoDAG} : Set (DAG ℕ)) ∧
      edgelessOneDAG.strictLcaRel = ∅ ∧ edgelessTwoDAG.strictLcaRel = ∅ ∧
      ¬ IsEncodedByStrictRel ({edgelessOneDAG, edgelessTwoDAG} : Set (DAG ℕ)) := by
  have hL1 : edgelessOneDAG.leaves = {0} := edgelessDAG_leaves _ _
  have hL2 : edgelessTwoDAG.leaves = {0, 1} := edgelessDAG_leaves _ _
  have hLne : edgelessOneDAG.leaves ≠ edgelessTwoDAG.leaves := by rw [hL1, hL2]; decide
  have h1mem : (pairSet 1 1, pairSet 1 1) ∈ edgelessTwoDAG.lcaRel := by
    have h1L : (1 : ℕ) ∈ edgelessTwoDAG.leaves := by rw [hL2]; decide
    have h1V : (1 : ℕ) ∈ edgelessTwoDAG.V := by change 1 ∈ ({0, 1} : Finset ℕ); decide
    exact (DAG.pairSet_mem_lcaRel h1L h1L h1L h1L).mpr ⟨1, 1, edgelessTwoDAG.isUniqueLCA_self h1V,
      edgelessTwoDAG.isUniqueLCA_self h1V, edgelessTwoDAG.anc_refl h1V⟩
  have h1not : (pairSet 1 1, pairSet 1 1) ∉ edgelessOneDAG.lcaRel := by
    intro h
    have hp := hL1 ▸ (DAG.mem_lcaRel.mp h).1
    rcases mem_pairs2.mp hp with ⟨a, ha, b, _, heq⟩
    have h0 : (1 : ℕ) ∈ pairSet 0 b := (mem_singleton.mp ha ▸ heq).symm ▸ by simp
    rcases mem_pairSet.mp h0 with h10 | rfl
    · omega
    · revert ‹1 ∈ ({0} : Finset ℕ)›; decide
  have hs1 : edgelessOneDAG.strictLcaRel = ∅ := edgelessDAG_strictLcaRel _ _
  have hs2 : edgelessTwoDAG.strictLcaRel = ∅ := edgelessDAG_strictLcaRel _ _
  exact ⟨hLne, isEncodedByRel_pair (fun h ↦ h1not (h ▸ h1mem)), hs1, hs2, fun hEncS ↦
    hLne ((hEncS edgelessOneDAG (Or.inl rfl) edgelessTwoDAG (Or.inr rfl)).mpr
      (hs1.trans hs2.symm)).1⟩

/-! ### 3. Figure 1: Non-Encodability by $\trianglelefteq$ -/

/-- Phylogenetic binary tree $G_1$ from Figure 1 (`\label{fig:noEncode}`,
`encoding-figs/no-encode.pdf`) on leaves $\{7, 8, 9\}$ (`7=x, 8=y, 9=z, 1=u, 0=v`):
`0 → 1, 9` and `1 → 7, 8`. -/
def fig1G1 : DAG ℕ :=
  mkListDAG [0, 1, 7, 8, 9] [(0, 1), (0, 9), (1, 7), (1, 8)] (by decide) (by decide)

/-- Network $G_2$ from Figure 1 (`\label{fig:noEncode}`, `encoding-figs/no-encode.pdf`):
obtained from $G_1$ by adding the shortcut $(v, x) = (0, 7)$, so $G_2$ is 2-lca-relevant on
$\{7, 8, 9\}$ but not shortcut-free. -/
def fig1G2 : DAG ℕ :=
  mkListDAG [0, 1, 7, 8, 9] [(0, 1), (0, 7), (0, 9), (1, 7), (1, 8)] (by decide) (by decide)

/-- Shortcut-free 8-vertex network $G_3$ from Figure 1 (`\label{fig:noEncode}`,
`encoding-figs/no-encode.pdf`) on $\{7, 8, 9\}$ (`3=v, 4=u`): `0 → 1, 2; 1 → 3; 2 → 3;
3 → 4, 9; 4 → 7, 8`. -/
def fig1G3 : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 4, 7, 8, 9]
    [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (3, 9), (4, 7), (4, 8)] (by decide) (by decide)

/-- Non-shortcut-free 7-vertex network $G_4$ from Figure 1 (`\label{fig:noEncode}`,
`encoding-figs/no-encode.pdf`) on $\{7, 8, 9\}$ (`2=v, 3=u`): `0 → 1, 2; 1 → 2, 3;
2 → 3, 9; 3 → 7, 8`. -/
def fig1G4 : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 7, 8, 9]
    [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 9), (3, 7), (3, 8)] (by decide) (by decide)

/-- Figure 1 counterexample: $G_1, G_2, G_3, G_4$ are four pairwise
non-isomorphic networks on $X = \{7, 8, 9\}$ sharing
$\trianglelefteq_{G_1} = \trianglelefteq_{G_2} = \trianglelefteq_{G_3} = \trianglelefteq_{G_4}$,
all having the 2-lca-property with $u = \mathrm{lca}(xy)$,
$v = \mathrm{lca}(xz) = \mathrm{lca}(yz)$, and $\mathfrak{lca}_2(G_i) = X \cup \{u, v\}$, where
$G_1, G_2$ are 2-lca-relevant ($G_3, G_4$ are not) and $G_1, G_3$ are shortcut-free ($G_2, G_4$
are not). -/
theorem fig1_noEncode :
    fig1G1.IsOn {7, 8, 9} ∧ fig1G2.IsOn {7, 8, 9} ∧
      fig1G3.IsOn {7, 8, 9} ∧ fig1G4.IsOn {7, 8, 9} ∧
      fig1G1.IsTree ∧ fig1G1.IsPhylogenetic ∧
        fig1G1.IsTwoLCARelevant ∧ fig1G1.HasTwoLCAProperty ∧ fig1G1.IsShortcutFree ∧
      fig1G2.IsNetwork ∧ fig1G2.IsTwoLCARelevant ∧ fig1G2.HasTwoLCAProperty ∧
        ¬ fig1G2.IsShortcutFree ∧
      fig1G3.IsNetwork ∧ fig1G3.IsShortcutFree ∧ fig1G3.HasTwoLCAProperty ∧
        ¬ fig1G3.IsTwoLCARelevant ∧
      fig1G4.IsNetwork ∧ fig1G4.HasTwoLCAProperty ∧ ¬ fig1G4.IsTwoLCARelevant ∧
        ¬ fig1G4.IsShortcutFree ∧
      (fig1G1.IsUniqueLCA 7 8 1 ∧ fig1G1.IsUniqueLCA 7 9 0 ∧ fig1G1.IsUniqueLCA 8 9 0 ∧
        fig1G1.lca2Verts = {0, 1, 7, 8, 9}) ∧
      (fig1G2.IsUniqueLCA 7 8 1 ∧ fig1G2.IsUniqueLCA 7 9 0 ∧ fig1G2.IsUniqueLCA 8 9 0 ∧
        fig1G2.lca2Verts = {0, 1, 7, 8, 9}) ∧
      (fig1G3.IsUniqueLCA 7 8 4 ∧ fig1G3.IsUniqueLCA 7 9 3 ∧ fig1G3.IsUniqueLCA 8 9 3 ∧
        fig1G3.lca2Verts = {3, 4, 7, 8, 9}) ∧
      (fig1G4.IsUniqueLCA 7 8 3 ∧ fig1G4.IsUniqueLCA 7 9 2 ∧ fig1G4.IsUniqueLCA 8 9 2 ∧
        fig1G4.lca2Verts = {2, 3, 7, 8, 9}) ∧
      fig1G1.lcaRel = fig1G2.lcaRel ∧
      fig1G1.lcaRel = fig1G3.lcaRel ∧
      fig1G1.lcaRel = fig1G4.lcaRel ∧
      ¬ fig1G1.Iso fig1G2 ∧ ¬ fig1G1.Iso fig1G3 ∧ ¬ fig1G1.Iso fig1G4 ∧
      ¬ fig1G2.Iso fig1G3 ∧ ¬ fig1G2.Iso fig1G4 ∧ ¬ fig1G3.Iso fig1G4 ∧
      ¬ IsEncodedByRel ({fig1G1, fig1G2, fig1G3, fig1G4} : Set (DAG ℕ)) := by
  have hSetEq : ([7, 8, 9] : List ℕ).toFinset = {7, 8, 9} := by decide
  have h1L : fig1G1.leaves = [7, 8, 9].toFinset := by rw [fig1G1, mkListDAG_leaves_eq]; decide
  have h2L : fig1G2.leaves = [7, 8, 9].toFinset := by rw [fig1G2, mkListDAG_leaves_eq]; decide
  have h3L : fig1G3.leaves = [7, 8, 9].toFinset := by rw [fig1G3, mkListDAG_leaves_eq]; decide
  have h4L : fig1G4.leaves = [7, 8, 9].toFinset := by rw [fig1G4, mkListDAG_leaves_eq]; decide
  have h1Tree : fig1G1.IsTree := by
    rw [fig1G1, mkListDAG_isTree_iff, mkListDAG_isNetwork_iff]; decide
  have h1Phylo : fig1G1.IsPhylogenetic := by rw [fig1G1, mkListDAG_isPhylogenetic_iff]; decide
  have h1Rel : fig1G1.IsTwoLCARelevant := by
    rw [fig1G1, mkListDAG_isTwoLCARelevant_iff 10 (by decide) h1L]; decide
  have h1Two : fig1G1.HasTwoLCAProperty := by
    rw [fig1G1, mkListDAG_hasTwoLCAProperty_iff 10 (by decide) h1L]; decide
  have h2Net : fig1G2.IsNetwork := by rw [fig1G2, mkListDAG_isNetwork_iff]; decide
  have h2Rel : fig1G2.IsTwoLCARelevant := by
    rw [fig1G2, mkListDAG_isTwoLCARelevant_iff 10 (by decide) h2L]; decide
  have h2Two : fig1G2.HasTwoLCAProperty := by
    rw [fig1G2, mkListDAG_hasTwoLCAProperty_iff 10 (by decide) h2L]; decide
  have h2NotSF : ¬ fig1G2.IsShortcutFree := by
    rw [fig1G2, mkListDAG_isShortcutFree_iff 10 (by decide)]; decide
  have h3Net : fig1G3.IsNetwork := by rw [fig1G3, mkListDAG_isNetwork_iff]; decide
  have h3SF : fig1G3.IsShortcutFree := by
    rw [fig1G3, mkListDAG_isShortcutFree_iff 10 (by decide)]; decide
  have h3Two : fig1G3.HasTwoLCAProperty := by
    rw [fig1G3, mkListDAG_hasTwoLCAProperty_iff 10 (by decide) h3L]; decide
  have h3Not2Rel : ¬ fig1G3.IsTwoLCARelevant := by
    rw [fig1G3, mkListDAG_isTwoLCARelevant_iff 10 (by decide) h3L]; decide
  have h4Net : fig1G4.IsNetwork := by rw [fig1G4, mkListDAG_isNetwork_iff]; decide
  have h4Two : fig1G4.HasTwoLCAProperty := by
    rw [fig1G4, mkListDAG_hasTwoLCAProperty_iff 10 (by decide) h4L]; decide
  have h4Not2Rel : ¬ fig1G4.IsTwoLCARelevant := by
    rw [fig1G4, mkListDAG_isTwoLCARelevant_iff 10 (by decide) h4L]; decide
  have h4NotSF : ¬ fig1G4.IsShortcutFree := by
    rw [fig1G4, mkListDAG_isShortcutFree_iff 10 (by decide)]; decide
  have hLca1 : fig1G1.IsUniqueLCA 7 8 1 ∧ fig1G1.IsUniqueLCA 7 9 0 ∧ fig1G1.IsUniqueLCA 8 9 0 ∧
      fig1G1.lca2Verts = {0, 1, 7, 8, 9} :=
    ⟨by rw [fig1G1, mkListDAG_isUniqueLCA_iff 10 (by decide) (by decide) (by decide)]; decide,
     by rw [fig1G1, mkListDAG_isUniqueLCA_iff 10 (by decide) (by decide) (by decide)]; decide,
     by rw [fig1G1, mkListDAG_isUniqueLCA_iff 10 (by decide) (by decide) (by decide)]; decide,
     (mkListDAG_lca2Verts_eq 10 (by decide) h1L (ul := [0, 1, 7, 8, 9])
       (by decide) (by decide)).trans (by decide)⟩
  have hLca2 : fig1G2.IsUniqueLCA 7 8 1 ∧ fig1G2.IsUniqueLCA 7 9 0 ∧ fig1G2.IsUniqueLCA 8 9 0 ∧
      fig1G2.lca2Verts = {0, 1, 7, 8, 9} :=
    ⟨by rw [fig1G2, mkListDAG_isUniqueLCA_iff 10 (by decide) (by decide) (by decide)]; decide,
     by rw [fig1G2, mkListDAG_isUniqueLCA_iff 10 (by decide) (by decide) (by decide)]; decide,
     by rw [fig1G2, mkListDAG_isUniqueLCA_iff 10 (by decide) (by decide) (by decide)]; decide,
     (mkListDAG_lca2Verts_eq 10 (by decide) h2L (ul := [0, 1, 7, 8, 9])
       (by decide) (by decide)).trans (by decide)⟩
  have hLca3 : fig1G3.IsUniqueLCA 7 8 4 ∧ fig1G3.IsUniqueLCA 7 9 3 ∧ fig1G3.IsUniqueLCA 8 9 3 ∧
      fig1G3.lca2Verts = {3, 4, 7, 8, 9} :=
    ⟨by rw [fig1G3, mkListDAG_isUniqueLCA_iff 10 (by decide) (by decide) (by decide)]; decide,
     by rw [fig1G3, mkListDAG_isUniqueLCA_iff 10 (by decide) (by decide) (by decide)]; decide,
     by rw [fig1G3, mkListDAG_isUniqueLCA_iff 10 (by decide) (by decide) (by decide)]; decide,
     (mkListDAG_lca2Verts_eq 10 (by decide) h3L (ul := [3, 4, 7, 8, 9])
       (by decide) (by decide)).trans (by decide)⟩
  have hLca4 : fig1G4.IsUniqueLCA 7 8 3 ∧ fig1G4.IsUniqueLCA 7 9 2 ∧ fig1G4.IsUniqueLCA 8 9 2 ∧
      fig1G4.lca2Verts = {2, 3, 7, 8, 9} :=
    ⟨by rw [fig1G4, mkListDAG_isUniqueLCA_iff 10 (by decide) (by decide) (by decide)]; decide,
     by rw [fig1G4, mkListDAG_isUniqueLCA_iff 10 (by decide) (by decide) (by decide)]; decide,
     by rw [fig1G4, mkListDAG_isUniqueLCA_iff 10 (by decide) (by decide) (by decide)]; decide,
     (mkListDAG_lca2Verts_eq 10 (by decide) h4L (ul := [2, 3, 7, 8, 9])
       (by decide) (by decide)).trans (by decide)⟩
  have hRel12 : fig1G1.lcaRel = fig1G2.lcaRel :=
    lcaRel_eq_of_listPairLcaRel_eq 10 (by decide) (by decide) h1L h2L (by decide)
  have hRel13 : fig1G1.lcaRel = fig1G3.lcaRel :=
    lcaRel_eq_of_listPairLcaRel_eq 10 (by decide) (by decide) h1L h3L (by decide)
  have hRel14 : fig1G1.lcaRel = fig1G4.lcaRel :=
    lcaRel_eq_of_listPairLcaRel_eq 10 (by decide) (by decide) h1L h4L (by decide)
  have hn12 : ¬ fig1G1.Iso fig1G2 := fun h ↦ by have hc := h.e_card_eq; revert hc; decide
  have hn13 : ¬ fig1G1.Iso fig1G3 := fun h ↦ by have hc := h.v_card_eq; revert hc; decide
  have hn14 : ¬ fig1G1.Iso fig1G4 := fun h ↦ by have hc := h.v_card_eq; revert hc; decide
  have hn23 : ¬ fig1G2.Iso fig1G3 := fun h ↦ by have hc := h.v_card_eq; revert hc; decide
  have hn24 : ¬ fig1G2.Iso fig1G4 := fun h ↦ by have hc := h.v_card_eq; revert hc; decide
  have hn34 : ¬ fig1G3.Iso fig1G4 := fun h ↦ by have hc := h.v_card_eq; revert hc; decide
  refine ⟨h1L.trans hSetEq, h2L.trans hSetEq, h3L.trans hSetEq, h4L.trans hSetEq,
    h1Tree, h1Phylo, h1Rel, h1Two, h1Tree.isShortcutFree,
    h2Net, h2Rel, h2Two, h2NotSF,
    h3Net, h3SF, h3Two, h3Not2Rel,
    h4Net, h4Two, h4Not2Rel, h4NotSF,
    hLca1, hLca2, hLca3, hLca4,
    hRel12, hRel13, hRel14, hn12, hn13, hn14, hn23, hn24, hn34, fun hEnc ↦
      hn12 ((hEnc fig1G1 (Or.inl rfl) fig1G2 (Or.inr (Or.inl rfl))).mpr hRel12)⟩

/-! ### 4. Figure 3: 2-Regularization vs. Non-2-LCA-Relevant Vertices -/

/-- Tree $G$ from Figure 3 (`\label{fig:canonG-relG}`, `encoding-figs/canonG-relG.pdf`):
3-leaf star tree on $X = \{3, 4, 5\}$ with root $0$. -/
def fig3G : DAG ℕ :=
  mkListDAG [0, 3, 4, 5] [(0, 3), (0, 4), (0, 5)] (by decide) (by decide)

/-- Network $H$ from Figure 3 (`\label{fig:canonG-relG}`, `encoding-figs/canonG-relG.pdf`):
on $X = \{3, 4, 5\}$ with root $0$ and two incomparable common ancestors $1, 2$ of $\{3, 4\}$. -/
def fig3H : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 4, 5] [(0, 1), (0, 2), (0, 5), (1, 3), (1, 4), (2, 3), (2, 4)]
    (by decide) (by decide)

private lemma fig3_reg₂_clusters_eq
    (hGL : fig3G.leaves = [3, 4, 5].toFinset) (hHL : fig3H.leaves = [3, 4, 5].toFinset)
    (hGreg : fig3G.reg₂ = fig3G) :
    fig3G.reg₂.clusters = fig3H.reg₂.clusters := by
  have hHlcaV : fig3H.lca2Verts = [0, 3, 4, 5].toFinset :=
    mkListDAG_lca2Verts_eq 6 (by decide) hHL (ul := [0, 3, 4, 5]) (by decide) (by decide)
  have hReachEq : ∀ u ∈ [0, 3, 4, 5], ∀ x ∈ [3, 4, 5],
      ((x ∈ [0, 3, 4, 5] ∧ u ∈ [0, 3, 4, 5] ∧
          listReach [(0, 3), (0, 4), (0, 5)] 6 u x = true) ↔
        (x ∈ [0, 1, 2, 3, 4, 5] ∧ u ∈ [0, 1, 2, 3, 4, 5] ∧
          listReach [(0, 1), (0, 2), (0, 5), (1, 3), (1, 4), (2, 3), (2, 4)] 6 u x = true)) := by
    decide
  have hClEq : ∀ u ∈ [0, 3, 4, 5], fig3G.cluster u = fig3H.cluster u := by
    intro u hu
    ext x
    rw [DAG.mem_cluster, DAG.mem_cluster, hGL, hHL, List.mem_toFinset,
      fig3G, mkListDAG_anc_iff_listReach 6 (by decide),
      fig3H, mkListDAG_anc_iff_listReach 6 (by decide)]
    by_cases hx : x ∈ [3, 4, 5]
    · exact and_congr_right fun _ ↦ hReachEq u hu x hx
    · exact iff_of_false (fun h ↦ hx h.1) (fun h ↦ hx h.1)
  have hV3G : fig3G.V = [0, 3, 4, 5].toFinset := rfl
  ext C
  rw [hGreg, DAG.reg₂_clusters, DAG.mem_clusters, DAG.mem_lca2Clusters, hHlcaV, hV3G]
  simp only [List.mem_toFinset]
  exact ⟨fun ⟨u, hu, hCu⟩ ↦ ⟨u, hu, (hClEq u hu).symm.trans hCu⟩,
    fun ⟨u, hu, hCu⟩ ↦ ⟨u, hu, (hClEq u hu).trans hCu⟩⟩

/-- Figure 3 counterexample: $G$ and $H$ are non-isomorphic networks
on $\{3, 4, 5\}$ with $\trianglelefteq_G \neq \trianglelefteq_H$ (since $\mathrm{lca}_H(3, 4)$ is
undefined) while $G = \mathrm{Reg}_2(G) \simeq \mathrm{Reg}_2(H) \simeq
\mathscr{G}_{\trianglelefteq_G} \simeq \mathscr{G}_{\trianglelefteq_H}$, where $H$ has neither the
2-lca-property nor 2-lca-relevance. -/
theorem fig3_canonG_relG :
    fig3G.IsOn {3, 4, 5} ∧ fig3H.IsOn {3, 4, 5} ∧
      fig3G.IsTree ∧ fig3G.IsPhylogenetic ∧
      ¬ fig3H.HasTwoLCAProperty ∧ ¬ fig3H.IsTwoLCARelevant ∧
      fig3G.lcaRel ≠ fig3H.lcaRel ∧
      fig3G.reg₂ = fig3G ∧
      fig3G.reg₂.Iso fig3H.reg₂ ∧
      fig3G.Iso (canonicalDAG fig3G.lcaRel) ∧
      (canonicalDAG fig3G.lcaRel).Iso (canonicalDAG fig3H.lcaRel) ∧
      ¬ fig3G.Iso fig3H := by
  have hSetEq : ([3, 4, 5] : List ℕ).toFinset = {3, 4, 5} := by decide
  have hGL : fig3G.leaves = [3, 4, 5].toFinset := by rw [fig3G, mkListDAG_leaves_eq]; decide
  have hHL : fig3H.leaves = [3, 4, 5].toFinset := by rw [fig3H, mkListDAG_leaves_eq]; decide
  have hGTree : fig3G.IsTree := by
    rw [fig3G, mkListDAG_isTree_iff, mkListDAG_isNetwork_iff]; decide
  have hGPhylo : fig3G.IsPhylogenetic := by rw [fig3G, mkListDAG_isPhylogenetic_iff]; decide
  have hHNot2 : ¬ fig3H.HasTwoLCAProperty := by
    rw [fig3H, mkListDAG_hasTwoLCAProperty_iff 6 (by decide) hHL]; decide
  have hHNot2Rel : ¬ fig3H.IsTwoLCARelevant := by
    rw [fig3H, mkListDAG_isTwoLCARelevant_iff 6 (by decide) hHL]; decide
  have hmemG : (pairSet 3 3, pairSet 3 4) ∈ fig3G.lcaRel := by
    rw [fig3G, mkListDAG_pairSet_mem_lcaRel_iff 6 (by decide) hGL
      (by decide) (by decide) (by decide) (by decide)]
    decide
  have hnotmemH : (pairSet 3 3, pairSet 3 4) ∉ fig3H.lcaRel := by
    rw [fig3H, mkListDAG_pairSet_mem_lcaRel_iff 6 (by decide) hHL
      (by decide) (by decide) (by decide) (by decide)]
    decide
  have hRelNe : fig3G.lcaRel ≠ fig3H.lcaRel := fun h ↦ hnotmemH (h ▸ hmemG)
  have hGreg : fig3G.reg₂ = fig3G :=
    ((fig3G.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp
      ⟨hGTree.isTwoLCARelevant_of_isPhylogenetic hGPhylo, hGTree.isShortcutFree⟩).symm
  have hRegIso : fig3G.reg₂.Iso fig3H.reg₂ :=
    DAG.iso_of_isRegular_of_clusters_eq
      fig3G.reg₂_isRegular fig3H.reg₂_isRegular (fig3_reg₂_clusters_eq hGL hHL hGreg)
  have hCanG : fig3G.Iso (canonicalDAG fig3G.lcaRel) := by
    have h := fig3G.reg₂_iso_canonicalDAG_lcaRel; rwa [hGreg] at h
  have hCanGH : (canonicalDAG fig3G.lcaRel).Iso (canonicalDAG fig3H.lcaRel) :=
    fig3G.reg₂_iso_canonicalDAG_lcaRel.symm.trans (hRegIso.trans fig3H.reg₂_iso_canonicalDAG_lcaRel)
  have hnIso : ¬ fig3G.Iso fig3H := fun h ↦ by have hc := h.v_card_eq; revert hc; decide
  exact ⟨hGL.trans hSetEq, hHL.trans hSetEq, hGTree, hGPhylo, hHNot2, hHNot2Rel,
    hRelNe, hGreg, hRegIso, hCanG, hCanGH, hnIso⟩

/-! ### 5. Figure 4: Normal Networks Not Encoded by $\trianglelefteq$ -/

/-- Network $N$ from Figure 4 (`\label{fig:normal}`, `encoding-figs/normal.pdf`): regular,
strong-phylogenetic, 2-lca-relevant, level-1 normal network on $X = \{4, 5, 6\}$
(`0 → 1, 2; 1 → 4, 5; 2 → 5, 6`). -/
def fig4N : DAG ℕ :=
  mkListDAG [0, 1, 2, 4, 5, 6] [(0, 1), (0, 2), (1, 4), (1, 5), (2, 5), (2, 6)]
    (by decide) (by decide)

/-- Network $N'$ from Figure 4 (`\label{fig:normal}`, `encoding-figs/normal.pdf`): binary,
separated, phylogenetic, shortcut-free level-1 normal network on $X = \{4, 5, 6\}$ obtained by
inserting hybrid vertex $3$ above leaf $5$. -/
def fig4N' : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 4, 5, 6] [(0, 1), (0, 2), (1, 4), (1, 3), (2, 3), (2, 6), (3, 5)]
    (by decide) (by decide)

/-- Figure 4 counterexample: $N$ is a regular, strong-phylogenetic,
2-lca-relevant level-1 normal network; $N'$ is a binary, separated, phylogenetic, shortcut-free
level-1 normal network with $N = \mathrm{Reg}_2(N) = \mathrm{Reg}_2(N') \neq N'$ and not
2-lca-relevant; both have the 2-lca-property, $\trianglelefteq_N = \trianglelefteq_{N'}$ and
$\trianglelefteq_N^3 = \trianglelefteq_{N'}^3$, while $N \not\simeq N'$, so the class of all
normal networks is encoded neither by $\trianglelefteq$ nor by $\trianglelefteq^3$. -/
theorem fig4_normal_not_encoded :
    fig4N.IsOn {4, 5, 6} ∧ fig4N'.IsOn {4, 5, 6} ∧
      fig4N.IsNetwork ∧ fig4N.IsRegular ∧ fig4N.IsLevelOne ∧
      fig4N.IsStrongPhylogenetic ∧ fig4N.IsNormal ∧
      fig4N.IsTwoLCARelevant ∧ fig4N.HasTwoLCAProperty ∧
      fig4N'.IsNetwork ∧ fig4N'.IsBinary ∧ fig4N'.IsLevelOne ∧
      fig4N'.IsSeparated ∧ fig4N'.IsPhylogenetic ∧ fig4N'.IsNormal ∧
      ¬ fig4N'.IsTwoLCARelevant ∧ fig4N'.HasTwoLCAProperty ∧
      fig4N.reg₂ = fig4N ∧ fig4N'.reg₂ = fig4N ∧ fig4N' ≠ fig4N'.reg₂ ∧
      fig4N.lcaRel = fig4N'.lcaRel ∧
      fig4N.lcaRel3 = fig4N'.lcaRel3 ∧
      ¬ fig4N.Iso fig4N' ∧
      ¬ IsEncodedByRel {N : DAG ℕ | N.IsNetwork ∧ N.IsNormal} ∧
      ¬ IsEncodedByRel3 {N : DAG ℕ | N.IsNetwork ∧ N.IsNormal} := by
  have hSetEq : ([4, 5, 6] : List ℕ).toFinset = {4, 5, 6} := by decide
  have hNL : fig4N.leaves = [4, 5, 6].toFinset := by rw [fig4N, mkListDAG_leaves_eq]; decide
  have hN'L : fig4N'.leaves = [4, 5, 6].toFinset := by rw [fig4N', mkListDAG_leaves_eq]; decide
  have hNNet : fig4N.IsNetwork := by rw [fig4N, mkListDAG_isNetwork_iff]; decide
  have hNSP : fig4N.IsStrongPhylogenetic := by
    rw [fig4N, mkListDAG_isStrongPhylogenetic_iff]; decide
  have hNSF : fig4N.IsShortcutFree := by
    rw [fig4N, mkListDAG_isShortcutFree_iff 7 (by decide)]; decide
  have hNTC : fig4N.IsTreeChild := by rw [fig4N, mkListDAG_isTreeChild_iff]; decide
  have hNNorm : fig4N.IsNormal := ⟨hNTC, hNSF⟩
  have hNL1 : fig4N.IsLevelOne := by
    have hSub : ∀ h₁ ∈ [0, 1, 2, 4, 5, 6], ∀ h₂ ∈ [0, 1, 2, 4, 5, 6],
        2 ≤ listInDeg [0, 1, 2, 4, 5, 6]
          [(0, 1), (0, 2), (1, 4), (1, 5), (2, 5), (2, 6)] h₁ →
        2 ≤ listInDeg [0, 1, 2, 4, 5, 6]
          [(0, 1), (0, 2), (1, 4), (1, 5), (2, 5), (2, 6)] h₂ →
        h₁ = h₂ := by decide
    refine DAG.isLevelOne_of_subsingleton_hybrids hNNet fun h₁ h₂ hH₁ hH₂ ↦ ?_
    rw [DAG.isHybrid_iff, fig4N, mkListDAG_V, mkListDAG_indeg_eq, List.mem_toFinset] at hH₁ hH₂
    exact hSub h₁ hH₁.1 h₂ hH₂.1 hH₁.2 hH₂.2
  have hNReg : fig4N.IsRegular :=
    DAG.isRegular_of_isStrongPhylogenetic_isShortcutFree_isTreeChild hNSP hNSF hNTC
  have hN2Rel : fig4N.IsTwoLCARelevant := by
    rw [fig4N, mkListDAG_isTwoLCARelevant_iff 7 (by decide) hNL]; decide
  have hN2 : fig4N.HasTwoLCAProperty := by
    rw [fig4N, mkListDAG_hasTwoLCAProperty_iff 7 (by decide) hNL]; decide
  have hNRegSelf : fig4N.reg₂ = fig4N :=
    ((fig4N.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp ⟨hN2Rel, hNSF⟩).symm
  have hN'Net : fig4N'.IsNetwork := by rw [fig4N', mkListDAG_isNetwork_iff]; decide
  have hN'Bin : fig4N'.IsBinary := by rw [fig4N', mkListDAG_isBinary_iff]; decide
  have hN'Sep : fig4N'.IsSeparated := hN'Bin.isSeparated
  have hN'Phylo : fig4N'.IsPhylogenetic := hN'Bin.isPhylogenetic
  have hN'SF : fig4N'.IsShortcutFree := by
    rw [fig4N', mkListDAG_isShortcutFree_iff 7 (by decide)]; decide
  have hN'Norm : fig4N'.IsNormal :=
    ⟨by rw [fig4N', mkListDAG_isTreeChild_iff]; decide, hN'SF⟩
  have hN'L1 : fig4N'.IsLevelOne := by
    have hSub : ∀ h₁ ∈ [0, 1, 2, 3, 4, 5, 6], ∀ h₂ ∈ [0, 1, 2, 3, 4, 5, 6],
        2 ≤ listInDeg [0, 1, 2, 3, 4, 5, 6]
          [(0, 1), (0, 2), (1, 4), (1, 3), (2, 3), (2, 6), (3, 5)] h₁ →
        2 ≤ listInDeg [0, 1, 2, 3, 4, 5, 6]
          [(0, 1), (0, 2), (1, 4), (1, 3), (2, 3), (2, 6), (3, 5)] h₂ →
        h₁ = h₂ := by decide
    refine DAG.isLevelOne_of_subsingleton_hybrids hN'Net fun h₁ h₂ hH₁ hH₂ ↦ ?_
    rw [DAG.isHybrid_iff, fig4N', mkListDAG_V, mkListDAG_indeg_eq, List.mem_toFinset] at hH₁ hH₂
    exact hSub h₁ hH₁.1 h₂ hH₂.1 hH₁.2 hH₂.2
  have hN'Not2Rel : ¬ fig4N'.IsTwoLCARelevant := by
    rw [fig4N', mkListDAG_isTwoLCARelevant_iff 7 (by decide) hN'L]; decide
  have hN'2 : fig4N'.HasTwoLCAProperty := by
    rw [fig4N', mkListDAG_hasTwoLCAProperty_iff 7 (by decide) hN'L]; decide
  have hNotLca3 : fig4N'.notLca2Verts = {3} := by
    rw [hN'Norm.notLca2Verts_eq_filter_outdeg_one]
    ext v
    rw [mem_filter, fig4N', mkListDAG_V, mkListDAG_outdeg_eq, List.mem_toFinset, mem_singleton]
    by_cases hv : v ∈ [0, 1, 2, 3, 4, 5, 6]
    · revert v hv; decide
    · refine ⟨fun h ↦ (hv h.1).elim, fun h ↦ ?_⟩
      subst h; exact (hv (by decide)).elim
  have hRegEq : fig4N'.reg₂ = fig4N := by
    have hVSub : ∀ x ∈ [0, 1, 2, 4, 5, 6], x ∈ [0, 1, 2, 3, 4, 5, 6] := by decide
    have hVBool : ∀ x ∈ [0, 1, 2, 3, 4, 5, 6],
        (x ≠ 3 ↔ x ∈ [0, 1, 2, 4, 5, 6]) := by decide
    have hEValid : ∀ e ∈ [(0, 1), (0, 2), (1, 4), (1, 5), (2, 5), (2, 6)],
        e.1 ∈ [0, 1, 2, 3, 4, 5, 6] ∧ e.2 ∈ [0, 1, 2, 3, 4, 5, 6] := by decide
    have hEBool : ([0, 1, 2, 3, 4, 5, 6].all fun p ↦ [0, 1, 2, 3, 4, 5, 6].all fun q ↦
        (((decide (p ≠ 3) && decide (q ≠ 3)) &&
            (decide ((p, q) ∈ [(0, 1), (0, 2), (1, 4), (1, 3), (2, 3), (2, 6), (3, 5)]) ||
              (decide ((p, 3) ∈ [(0, 1), (0, 2), (1, 4), (1, 3), (2, 3), (2, 6), (3, 5)]) &&
               decide ((3, q) ∈ [(0, 1), (0, 2), (1, 4), (1, 3), (2, 3), (2, 6), (3, 5)])))) ==
          decide ((p, q) ∈ [(0, 1), (0, 2), (1, 4), (1, 5), (2, 5), (2, 6)]))) = true := by
      decide
    ext x
    · rw [DAG.reg₂_V]
      have hSub := fig4N'.lca2Verts_subset_V
      have hMemiff : x ∈ fig4N'.lca2Verts ↔ x ∈ fig4N'.V ∧ x ∉ fig4N'.notLca2Verts := by
        rw [DAG.mem_notLca2Verts]
        exact ⟨fun h ↦ ⟨hSub h, fun h2 ↦ h2.2 h⟩, fun ⟨hV, h2⟩ ↦ by_contra fun h ↦ h2 ⟨hV, h⟩⟩
      rw [hMemiff, hNotLca3, fig4N', fig4N, mkListDAG_V, mkListDAG_V,
        List.mem_toFinset, List.mem_toFinset, mem_singleton]
      by_cases hx : x ∈ [0, 1, 2, 3, 4, 5, 6]
      · rw [and_iff_right hx]; exact hVBool x hx
      · exact ⟨fun h ↦ (hx h.1).elim, fun h ↦ (hx (hVSub x h)).elim⟩
    · rcases x with ⟨p, q⟩
      rw [hN'Norm.mem_reg₂_E_iff_of_isSeparated hN'Phylo hN'Sep, hNotLca3]
      simp only [fig4N', fig4N, mkListDAG_V, mkListDAG_E, List.mem_toFinset, mem_singleton,
        exists_eq_left]
      by_cases hp : p ∈ [0, 1, 2, 3, 4, 5, 6]
      · by_cases hq : q ∈ [0, 1, 2, 3, 4, 5, 6]
        · rw [and_iff_right hp, and_iff_right hq, ← and_assoc]
          have hpq := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hEBool p hp) q hq)
          rw [Bool.eq_iff_iff] at hpq
          simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hpq
        · exact ⟨fun h ↦ (hq h.2.1.1).elim, fun h ↦ (hq (hEValid (p, q) h).2).elim⟩
      · exact ⟨fun h ↦ (hp h.1.1).elim, fun h ↦ (hp (hEValid (p, q) h).1).elim⟩
  have hNeReg : fig4N' ≠ fig4N'.reg₂ := fun hEq ↦
    hN'Not2Rel ((fig4N'.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mpr hEq).1
  have hRel : fig4N.lcaRel = fig4N'.lcaRel :=
    lcaRel_eq_of_listPairLcaRel_eq 7 (by decide) (by decide) hNL hN'L (by decide)
  have hRel3 : fig4N.lcaRel3 = fig4N'.lcaRel3 :=
    lcaRel3_eq_of_lcaRel_eq (hNL.trans hN'L.symm) hRel
  have hnIso : ¬ fig4N.Iso fig4N' := fun h ↦ by have hc := h.v_card_eq; revert hc; decide
  exact ⟨hNL.trans hSetEq, hN'L.trans hSetEq, hNNet, hNReg, hNL1, hNSP, hNNorm, hN2Rel, hN2,
    hN'Net, hN'Bin, hN'L1, hN'Sep, hN'Phylo, hN'Norm, hN'Not2Rel, hN'2,
    hNRegSelf, hRegEq, hNeReg, hRel, hRel3, hnIso,
    fun hEnc ↦ hnIso ((hEnc fig4N ⟨hNNet, hNNorm⟩ fig4N' ⟨hN'Net, hN'Norm⟩).mpr hRel),
    fun hEnc3 ↦ hnIso ((hEnc3 fig4N ⟨hNNet, hNNorm⟩ fig4N' ⟨hN'Net, hN'Norm⟩).mpr hRel3)⟩

end Counterexamples

end Papers.arxiv_2606_16963
