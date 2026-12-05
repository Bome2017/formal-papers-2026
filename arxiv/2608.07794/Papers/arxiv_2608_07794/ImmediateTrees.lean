module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_07794.ImmediateSimplices

import Papers.arxiv_2608_07794.GridReduction

/-!
# Immediate Witness Tree Repair, Coordinate Permutations, and Sufficiently Fine Grids

Establishes synchronized averaging, root-immediacy repair, coordinate permutation invariance, and
existence of immediate gridded witness trees and sufficiently fine grids when every coordinate
summand $W_i$ is one-dimensional:

1. **Synchronized averaging and root-immediacy repair**: synchronized averaging of immediate
   subtrees and root-immediacy repair
   (`Lamination.Decomp.exists_immediateGriddedWitnessTree_of_lower_immediate`,
   `Lamination.Decomp.exists_immediateGridded_projGrid_of_lower_immediate`).
2. **Coordinate permutation invariance**: swapping prescribed non-grid coordinate orders
   (`Lamination.Decomp.exists_immediateGriddedWitnessTree_of_perm`,
   `Lamination.Decomp.exists_immediateGridded_projGrid_of_perm`,
   `Lamination.Decomp.exists_immediateGriddedWitnessTree_of_equivPerm`).
3. **Existence of immediate gridded witness trees and sufficiently fine grids**: height induction
   constructing $(\Pi, \mathcal{G})$-gridded immediate witness trees for every point of the
   lamination hull (`Lamination.Decomp.exists_immediateGriddedWitnessTree`) and sufficiency of the
   product projection grid $\pi_1(S) \times \cdots \times \pi_k(S)$
   (`Lamination.Decomp.isSufficientlyFineGrid_projGrid`).

## Main declarations

- `Lamination.Decomp.exists_immediateGriddedWitnessTree_of_lower_immediate`,
  `Lamination.Decomp.exists_immediateGridded_projGrid_of_lower_immediate`
- `Lamination.Decomp.exists_immediateGriddedWitnessTree_of_perm`,
  `Lamination.Decomp.exists_immediateGridded_projGrid_of_perm`,
  `Lamination.Decomp.exists_immediateGriddedWitnessTree_of_equivPerm`
- `Lamination.Decomp.exists_immediateGriddedWitnessTree`,
  `Lamination.Decomp.isSufficientlyFineGrid_projGrid`

## Source correspondence

- `arxiv-laminar.tex` (`arXiv:2608.07794v1`, Subsection
  `\label{subsec:existence-of-grid}`, lines 1190–2310):
  - `\label{lem:root-immediacy-repair}`:
    `Lamination.Decomp.exists_immediateGriddedWitnessTree_of_lower_immediate`,
    `Lamination.Decomp.exists_immediateGridded_projGrid_of_lower_immediate`.
  - `\label{lem:permute}`: `Lamination.Decomp.exists_immediateGriddedWitnessTree_of_perm`,
    `Lamination.Decomp.exists_immediateGridded_projGrid_of_perm`,
    `Lamination.Decomp.exists_immediateGriddedWitnessTree_of_equivPerm`.
  - `\label{prop:gridded-witness}`: `Lamination.Decomp.exists_immediateGriddedWitnessTree`.
  - `\label{prop:existence-of-grid}`: `Lamination.Decomp.isSufficientlyFineGrid_projGrid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07794
open Set Finset

namespace Lamination

/-! ### 1. Synchronized Averaging and Root-Immediacy Repair -/

section SyncAvgAndRootRepair

private lemma list_sum_fst_eq_finset {W : Type*} {children : List (ℝ × W)} :
    (children.map Prod.fst).sum = ∑ r : Fin children.length, (children.get r).1 := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ ↦ by simp).symm

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (L : List α) (f : α → List β) :
    (L.flatMap f).sum = (L.map (fun a ↦ (f a).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

private lemma allInGrid_of_isGridded {D : Decomp V k} {G : Fin k → Set V} {order : List (Fin k)}
    {T : WitnessTree V k} (h : D.IsGridded G order T) : D.AllInGrid G order T.val := by
  simpa using (((D.isGridded_iff_nodesAtDepth G order T).mp h) 0 T (by simp)).1

private lemma list_sum_smul_val_eq_finset {children : List (ℝ × WitnessTree V k)} :
    (children.map (fun p ↦ p.1 • p.2.val)).sum =
      ∑ r : Fin children.length, (children.get r).1 • (children.get r).2.val := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ ↦ by simp).symm

private lemma conv_of_wit_grid {D : Decomp V k} {G : Fin k → Set V} {S : Set V}
    (hSG : D.projTotal '' S ⊆ D.gridSet G) {T₀ : WitnessTree V k} (h₀ : D.IsWitnessTree S T₀)
    (i : Fin k) : D.projW i T₀.val ∈ convexHull ℝ (G i) :=
  convexHull_mono (by
    rintro _ ⟨s, hs, rfl⟩; rw [← D.projW_projTotal i s]
    exact (D.mem_gridSet_iff.mp (hSG (Set.mem_image_of_mem _ hs))).2 i)
    (D.projW_mem_convexHull_image_of_isWitnessTree h₀ i)

private lemma nodeImmediate_child_decomp_eq {D : Decomp V k} {G : Fin k → Set V} {S : Set V}
    {i : Fin k} {v w : V} {E : Finset V} {children : List (ℝ × WitnessTree V k)}
    (hwit : D.IsWitnessTree S (.node v i children)) (himm : D.IsNodeImmediate G i v children)
    (hw : D.projW i v = w) (hE : D.immediateSimplex G i w = E) :
    ∃ (idxOf : ↥E ≃ Fin children.length),
      (∀ e, D.projW i (children.get (idxOf e)).2.val = e.1) ∧
      (∀ e, 0 < (children.get (idxOf e)).1) ∧
      ∑ e, (children.get (idxOf e)).1 = 1 ∧
      ∑ e, (children.get (idxOf e)).1 • (children.get (idxOf e)).2.val = v ∧
      ∑ e, (children.get (idxOf e)).1 • (e.1 : V) = w := by
  subst hw; subst hE
  obtain ⟨-, hpos, hsum1, hcombo, -, -⟩ := (D.isWitnessTree_node_iff S v i children).mp hwit
  obtain ⟨_, hbij⟩ := (D.isNodeImmediate_iff_bijective G i v children).mp himm
  let fwd := Equiv.ofBijective _ hbij; let idxOf := fwd.symm
  have hproj : ∀ e, D.projW i (children.get (idxOf e)).2.val = e.1 := fun e ↦
    congrArg Subtype.val (fwd.apply_symm_apply e)
  have hsum_wt : ∑ e, (children.get (idxOf e)).1 = 1 := by
    rw [Equiv.sum_comp idxOf (fun r ↦ (children.get r).1), ← list_sum_fst_eq_finset, hsum1]
  have hsum_val : ∑ e, (children.get (idxOf e)).1 • (children.get (idxOf e)).2.val = v := by
    rw [Equiv.sum_comp idxOf (fun r ↦ (children.get r).1 • (children.get r).2.val),
      ← list_sum_smul_val_eq_finset, hcombo]
  refine ⟨idxOf, hproj, fun e ↦ hpos _ (List.get_mem _ _), hsum_wt, hsum_val, ?_⟩
  calc ∑ e, (children.get (idxOf e)).1 • (e.1 : V)
      = ∑ e, (children.get (idxOf e)).1 • D.projW i (children.get (idxOf e)).2.val :=
        Finset.sum_congr rfl fun e _ ↦ by rw [hproj e]
    _ = D.projW i (∑ e, (children.get (idxOf e)).1 • (children.get (idxOf e)).2.val) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun e _ ↦ (map_smul _ _ _).symm
    _ = D.projW i v := by rw [hsum_val]

private lemma eq_of_barycentric_on_finset {E : Finset V}
    (haff : AffineIndependent ℝ (fun x : E ↦ (x : V))) {w : V} {β₁ β₂ : ↥E → ℝ}
    (hs₁ : ∑ e, β₁ e = 1) (hc₁ : ∑ e, β₁ e • (e.1 : V) = w)
    (hs₂ : ∑ e, β₂ e = 1) (hc₂ : ∑ e, β₂ e • (e.1 : V) = w) (e : ↥E) : β₁ e = β₂ e :=
  haff.eq_of_sum_eq_sum (hs₁.trans hs₂.symm) (hc₁.trans hc₂.symm) e (Finset.mem_univ e)

private lemma scale_children_sums (c : ℝ) {v : V} {chr : List (ℝ × WitnessTree V k)}
    (hs1 : (chr.map Prod.fst).sum = 1) (hcv : (chr.map (fun p ↦ p.1 • p.2.val)).sum = v) :
    ((chr.map (fun p ↦ (c * p.1, p.2))).map Prod.fst).sum = c ∧
      ((chr.map (fun p ↦ (c * p.1, p.2))).map (fun p ↦ p.1 • p.2.val)).sum = c • v := by
  refine ⟨?_, ?_⟩
  · rw [List.map_map]
    have hm : chr.map (Prod.fst ∘ fun p : ℝ × WitnessTree V k ↦ (c * p.1, p.2)) =
        (chr.map Prod.fst).map (c * ·) := by simp [Function.comp_def]
    rw [hm, List.sum_map_mul_left, List.map_id', hs1, mul_one]
  · rw [List.map_map]
    have hm : chr.map ((fun p : ℝ × WitnessTree V k ↦ p.1 • p.2.val) ∘
          fun q : ℝ × WitnessTree V k ↦ (c * q.1, q.2)) =
        chr.map (LinearMap.lsmul ℝ V c ∘ fun q : ℝ × WitnessTree V k ↦ q.1 • q.2.val) :=
      List.map_congr_left fun q _ ↦ by dsimp [Function.comp_def]; rw [mul_smul]
    rw [hm, ← List.map_map, ← map_list_sum, hcv]; rfl

private lemma isNodeImmediate_map_toList {D : Decomp V k} {G : Fin k → Set V} {d : Fin k}
    {v : V} {E : Finset V}
    (hE : D.immediateSimplex G d (D.projW d v) = E)
    (β : ↥E → ℝ) (T : ↥E → WitnessTree V k) (hproj : ∀ e : ↥E, D.projW d (T e).val = e.1) :
    D.IsNodeImmediate G d v ((Finset.univ : Finset ↥E).toList.map fun e ↦ (β e, T e)) := by
  rw [D.isNodeImmediate_iff_mem, hE]
  have hm : ((Finset.univ : Finset ↥E).toList.map fun e : ↥E ↦ (β e, T e)).map
      (fun p ↦ D.projW d p.2.val) = (Finset.univ : Finset ↥E).toList.map Subtype.val := by
    rw [List.map_map]; exact List.map_congr_left fun e _ ↦ hproj e
  rw [hm]
  refine ⟨(Finset.nodup_toList _).map Subtype.val_injective, fun x ↦ ⟨?_, ?_⟩⟩
  · intro hx; obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx; exact e.2
  · intro hx; exact List.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

private lemma isWitnessTree_map_toList {D : Decomp V k} {S : Set V} {d : Fin k} {v : V}
    {E : Finset V} (hne : E.Nonempty) (β : ↥E → ℝ) (T : ↥E → WitnessTree V k)
    (hpos : ∀ e, 0 < β e) (hsum1 : ∑ e, β e = 1) (hcomb : ∑ e, β e • (T e).val = v)
    (hproj : ∀ e, ∀ q ≠ d, D.projW q (T e).val = D.projW q v)
    (hwit : ∀ e, D.IsWitnessTree S (T e)) :
    D.IsWitnessTree S (.node v d ((Finset.univ : Finset ↥E).toList.map fun e ↦ (β e, T e))) := by
  rw [D.isWitnessTree_node_iff]
  obtain ⟨e₀, he₀⟩ := hne; let eSub₀ : ↥E := ⟨e₀, he₀⟩
  refine ⟨fun hemp ↦ ?_, fun p hp ↦ ?_, ?_, ?_, fun p hp q hq ↦ ?_, fun p hp ↦ ?_⟩
  · have hmem : (β eSub₀, T eSub₀) ∈ (Finset.univ : Finset ↥E).toList.map (fun e ↦ (β e, T e)) :=
      List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ eSub₀))
    rw [hemp] at hmem; cases hmem
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp; exact hpos e
  · rw [List.map_map, show (Prod.fst ∘ fun e : ↥E ↦ (β e, T e)) = β from rfl,
      Finset.sum_map_toList, hsum1]
  · rw [List.map_map, show ((fun p : ℝ × WitnessTree V k ↦ p.1 • p.2.val) ∘
      fun e : ↥E ↦ (β e, T e)) = (fun e : ↥E ↦ β e • (T e).val) from rfl,
      Finset.sum_map_toList, hcomb]
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp; exact hproj e q hq
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp; exact hwit e

private lemma exists_syncAvgTree (D : Decomp V k) (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1)
    {G : Fin k → Set V} (hG : ∀ i, (G i).Finite ∧ G i ⊆ D.W i) {S : Set V} {i₀ : Fin k} :
    ∀ (rest : List (Fin k)), (i₀ :: rest).Nodup →
      ∀ {κ : Type*} [Fintype κ] [Nonempty κ] (F : κ → WitnessTree V k) (μ : κ → ℝ),
        (∀ r, 0 < μ r) → ∑ r, μ r = 1 → (∀ r, D.IsWitnessTree S (F r)) →
        (∀ r, D.IsImmediateGridded G rest (F r) ∨ D.IsImmediateGridded G (rest ++ [i₀]) (F r)) →
        (∀ q ≠ i₀, ∀ r s, D.projW q (F r).val = D.projW q (F s).val) →
        (∀ q ∈ rest, ∀ r, D.projW q (F r).val ∈ convexHull ℝ (G q)) →
        ∑ r, μ r • D.projW i₀ (F r).val ∈ G i₀ →
        ∃ T : WitnessTree V k,
          T.val = ∑ r, μ r • (F r).val ∧ D.IsWitnessTree S T ∧ D.IsImmediateGridded G rest T
  | [], _, κ, _, _, F, μ, hμ_pos, hμ_sum, hF_wit, hF_imm, hagree, _, havg_i0 => by
    classical
    let r₀ : κ := Classical.arbitrary κ; set z : V := ∑ r, μ r • (F r).val
    let rList : List κ := Finset.univ.toList
    let flatFor (r : κ) : List (ℝ × WitnessTree V k) :=
      if D.IsGridded G [] (F r) then [(μ r, F r)]
      else match F r with
        | .leaf u => [(μ r, .leaf u)]
        | .node _ _ chr => chr.map (fun c ↦ (μ r * c.1, c.2))
    have hflat (r : κ) : flatFor r ≠ [] ∧
        (∀ p ∈ flatFor r, 0 < p.1 ∧ D.IsWitnessTree S p.2 ∧ D.IsGridded G [] p.2 ∧
          ∀ q ≠ i₀, D.projW q p.2.val = D.projW q (F r).val) ∧
        ((flatFor r).map Prod.fst).sum = μ r ∧
        ((flatFor r).map (fun p ↦ p.1 • p.2.val)).sum = μ r • (F r).val := by
      by_cases hgr : D.IsGridded G [] (F r)
      · rw [show flatFor r = [(μ r, F r)] from ite_eq_left hgr]
        refine ⟨List.cons_ne_nil _ _, fun p hp ↦ ?_, by simp, by simp⟩
        rw [List.mem_singleton] at hp; subst hp; exact ⟨hμ_pos r, hF_wit r, hgr, fun _ _ ↦ rfl⟩
      · have himm_i0 : D.IsImmediateGridded G [i₀] (F r) :=
          (hF_imm r).elim (fun h1 ↦ (hgr ((D.isImmediateGridded_nil_iff G _).mp h1)).elim) id
        cases hFr : F r with
        | leaf u =>
          exact False.elim ((D.isImmediateGridded_cons_leaf_iff G i₀ [] u).mp (hFr ▸ himm_i0))
        | node vr dir chr =>
          have hdef : flatFor r = chr.map (fun c ↦ (μ r * c.1, c.2)) := by
            dsimp only [flatFor]; rw [ite_eq_right hgr, hFr]
          obtain ⟨-, rfl, -, hch_imm⟩ :=
            (D.isImmediateGridded_cons_node_iff G i₀ [] vr dir chr).mp (hFr ▸ himm_i0)
          obtain ⟨hc_ne, hc_pos, hc_s1, hc_cv, hc_pr, hc_wit⟩ :=
            (D.isWitnessTree_node_iff S vr dir chr).mp (hFr ▸ hF_wit r)
          have hsc := scale_children_sums (μ r) hc_s1 hc_cv
          rw [hdef, WitnessTree.val_node]
          refine ⟨by simpa using hc_ne, fun p hp ↦ ?_, hsc.1, hsc.2⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
          exact ⟨mul_pos (hμ_pos r) (hc_pos c hc), hc_wit c hc,
            (D.isImmediateGridded_nil_iff G c.2).mp (hch_imm c hc), fun q hq ↦ hc_pr c hc q hq⟩
    let allCh := rList.flatMap flatFor
    have hz_proj_ne : ∀ q ≠ i₀, D.projW q z = D.projW q (F r₀).val := fun q hq ↦ by
      dsimp [z]; rw [map_sum]
      calc ∑ r : κ, D.projW q (μ r • (F r).val)
          = ∑ r : κ, μ r • D.projW q (F r₀).val :=
            Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, hagree q hq r r₀]
        _ = D.projW q (F r₀).val := by rw [← Finset.sum_smul, hμ_sum, one_smul]
    refine ⟨.node z i₀ allCh, rfl, (D.isWitnessTree_node_iff S z i₀ allCh).mpr
      ⟨fun hemp ↦ ?_, fun p hp ↦ ?_, ?_, ?_, fun p hp q hq ↦ ?_, fun p hp ↦ ?_⟩,
      (D.isImmediateGridded_nil_iff G _).mpr ((D.isGridded_nil_node_iff G z i₀ allCh).mpr
        ⟨fun q _ ↦ ?_, fun p hp ↦ ?_⟩)⟩
    · obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil _ (hflat r₀).1
      have hmem : p₀ ∈ allCh := List.mem_flatMap.mpr
        ⟨r₀, Finset.mem_toList.mpr (Finset.mem_univ r₀), hp₀⟩
      rw [hemp] at hmem; cases hmem
    · obtain ⟨r, -, hpr⟩ := List.mem_flatMap.mp hp; exact ((hflat r).2.1 p hpr).1
    · rw [List.map_flatMap, list_sum_flatMap,
        congrArg List.sum (List.map_congr_left fun r _ ↦ (hflat r).2.2.1),
        Finset.sum_map_toList, hμ_sum]
    · rw [List.map_flatMap, list_sum_flatMap,
        congrArg List.sum (List.map_congr_left fun r _ ↦ (hflat r).2.2.2), Finset.sum_map_toList]
    · obtain ⟨r, -, hpr⟩ := List.mem_flatMap.mp hp
      rw [((hflat r).2.1 p hpr).2.2.2 q hq, hagree q hq r r₀, hz_proj_ne q hq]
    · obtain ⟨r, -, hpr⟩ := List.mem_flatMap.mp hp; exact ((hflat r).2.1 p hpr).2.1
    · by_cases hqi : q = i₀
      · subst hqi
        have hpz : D.projW q z = ∑ r : κ, μ r • D.projW q (F r).val := by
          dsimp [z]; rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ map_smul _ _ _
        rwa [hpz]
      · rw [hz_proj_ne q hqi]
        exact (hF_imm r₀).elim
          (fun h1 ↦ (allInGrid_of_isGridded ((D.isImmediateGridded_nil_iff G _).mp h1)) q (by simp))
          (fun h2 ↦ (allInGrid_of_isGridded h2.isGridded) q (by simp [hqi]))
    · obtain ⟨r, -, hpr⟩ := List.mem_flatMap.mp hp; exact ((hflat r).2.1 p hpr).2.2.1
  | d :: rest', hnd, κ, _, _, F, μ, hμ_pos, hμ_sum, hF_wit, hF_imm,
      hagree, hconv_rest, havg_i0 => by
    classical
    let r₀ : κ := Classical.arbitrary κ; set z : V := ∑ r, μ r • (F r).val
    have hnd_pair := List.nodup_cons.mp hnd
    have hdi0 : d ≠ i₀ := fun h ↦ hnd_pair.1 (h ▸ List.mem_cons_self)
    have hnd_sub : (i₀ :: rest').Nodup :=
      List.nodup_cons.mpr ⟨fun hi ↦ hnd_pair.1 (List.mem_cons_of_mem d hi),
        (List.nodup_cons.mp hnd_pair.2).2⟩
    have hz_proj_ne : ∀ q ≠ i₀, D.projW q z = D.projW q (F r₀).val := fun q hq ↦ by
      dsimp [z]; rw [map_sum]
      calc ∑ r : κ, D.projW q (μ r • (F r).val)
          = ∑ r : κ, μ r • D.projW q (F r₀).val :=
            Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, hagree q hq r r₀]
        _ = D.projW q (F r₀).val := by rw [← Finset.sum_smul, hμ_sum, one_smul]
    set wd : V := D.projW d (F r₀).val
    set E : Finset V := D.immediateSimplex G d wd
    obtain ⟨hE_grid0, -, -⟩ :=
      D.immediateSimplex_spec (hdim d) (hG d).1 (hG d).2 (hconv_rest d List.mem_cons_self r₀)
    have hE_grid := (D.isGridSimplex_iff G d E).mp hE_grid0
    have hFr_root (r : κ) : ∃ chr : List (ℝ × WitnessTree V k),
        F r = .node (F r).val d chr ∧ D.IsNodeImmediate G d (F r).val chr ∧
        (∀ c ∈ chr, D.IsImmediateGridded G rest' c.2 ∨
          D.IsImmediateGridded G (rest' ++ [i₀]) c.2) := by
      rcases hF_imm r with h1 | h2
      · cases hFr : F r with
        | leaf u =>
          exact False.elim ((D.isImmediateGridded_cons_leaf_iff G d rest' u).mp (hFr ▸ h1))
        | node vr dir chr =>
          obtain ⟨-, rfl, himm, hch⟩ :=
            (D.isImmediateGridded_cons_node_iff G d rest' vr dir chr).mp (hFr ▸ h1)
          exact ⟨chr, rfl, himm, fun c hc ↦ Or.inl (hch c hc)⟩
      · cases hFr : F r with
        | leaf u =>
          rw [hFr, List.cons_append] at h2
          exact False.elim ((D.isImmediateGridded_cons_leaf_iff G d (rest' ++ [i₀]) u).mp h2)
        | node vr dir chr =>
          rw [hFr, List.cons_append] at h2
          obtain ⟨-, rfl, himm, hch⟩ :=
            (D.isImmediateGridded_cons_node_iff G d (rest' ++ [i₀]) vr dir chr).mp h2
          exact ⟨chr, rfl, himm, fun c hc ↦ Or.inr (hch c hc)⟩
    choose chrOf hFr_eq hchr_imm hchr_sub using hFr_root
    have hnode_wit (r : κ) : D.IsWitnessTree S (.node (F r).val d (chrOf r)) :=
      (hFr_eq r) ▸ hF_wit r
    choose idxOf hchild_projd hchild_pos hchild_sum1 hchild_sumv hchild_bary using fun r ↦
      nodeImmediate_child_decomp_eq (hnode_wit r) (hchr_imm r) (hagree d hdi0 r r₀) rfl
    let β (e : ↥E) : ℝ := ((chrOf r₀).get (idxOf r₀ e)).1
    have hβ_eq (r : κ) (e : ↥E) : ((chrOf r).get (idxOf r e)).1 = β e :=
      eq_of_barycentric_on_finset hE_grid.2.2 (hchild_sum1 r) (hchild_bary r)
        (hchild_sum1 r₀) (hchild_bary r₀) e
    let childTree (e : ↥E) (r : κ) : WitnessTree V k := ((chrOf r).get (idxOf r e)).2
    have hchild_wit (e : ↥E) (r : κ) : D.IsWitnessTree S (childTree e r) :=
      ((D.isWitnessTree_node_iff S (F r).val d (chrOf r)).mp (hnode_wit r)).2.2.2.2.2 _
        (List.get_mem _ _)
    have hchild_proj_ne (e : ↥E) (r : κ) (q : Fin k) (hqd : q ≠ d) :
        D.projW q (childTree e r).val = D.projW q (F r).val :=
      ((D.isWitnessTree_node_iff S (F r).val d (chrOf r)).mp (hnode_wit r)).2.2.2.2.1 _
        (List.get_mem _ _) q hqd
    have hrec_all (e : ↥E) : ∃ Te : WitnessTree V k,
        Te.val = ∑ r, μ r • (childTree e r).val ∧
        D.IsWitnessTree S Te ∧ D.IsImmediateGridded G rest' Te :=
      exists_syncAvgTree D hdim hG rest' hnd_sub (childTree e) μ hμ_pos hμ_sum
        (hchild_wit e) (fun r ↦ hchr_sub r _ (List.get_mem _ _))
        (fun q hqi r s ↦ by
          by_cases hqd : q = d
          · subst hqd; rw [hchild_projd r e, hchild_projd s e]
          · rw [hchild_proj_ne e r q hqd, hchild_proj_ne e s q hqd, hagree q hqi r s])
        (fun q hq r ↦ by
          rw [hchild_proj_ne e r q fun h ↦ (List.nodup_cons.mp hnd_pair.2).1 (h ▸ hq)]
          exact hconv_rest q (List.mem_cons_of_mem d hq) r)
        (by
          rwa [show ∑ r : κ, μ r • D.projW i₀ (childTree e r).val =
            ∑ r : κ, μ r • D.projW i₀ (F r).val from
              Finset.sum_congr rfl fun r _ ↦ by rw [hchild_proj_ne e r i₀ hdi0.symm]])
    choose Tsub hTsub_val hTsub_wit hTsub_imm using hrec_all
    have hTsub_projd (e : ↥E) : D.projW d (Tsub e).val = e.1 := by
      rw [hTsub_val e, map_sum]
      calc ∑ r : κ, D.projW d (μ r • (childTree e r).val)
          = ∑ r : κ, μ r • e.1 := Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, hchild_projd r e]
        _ = e.1 := by rw [← Finset.sum_smul, hμ_sum, one_smul]
    refine ⟨.node z d (Finset.univ.toList.map fun e ↦ (β e, Tsub e)), rfl,
      isWitnessTree_map_toList hE_grid.1 β Tsub (hchild_pos r₀) (hchild_sum1 r₀) ?_ ?_ hTsub_wit,
      (D.isImmediateGridded_cons_node_iff G d rest' z d _).mpr ⟨fun q hq ↦ ?_, rfl,
        isNodeImmediate_map_toList (by rw [hz_proj_ne d hdi0]) β Tsub hTsub_projd,
        fun p hp ↦ ?_⟩⟩
    · calc ∑ e : ↥E, β e • (Tsub e).val
          = ∑ e : ↥E, ∑ r : κ, μ r • (β e • (childTree e r).val) :=
            Finset.sum_congr rfl fun e _ ↦ by
              rw [hTsub_val e, Finset.smul_sum]
              exact Finset.sum_congr rfl fun r _ ↦ smul_comm (β e) (μ r) _
        _ = ∑ r : κ, μ r • ∑ e : ↥E, ((chrOf r).get (idxOf r e)).1 • (childTree e r).val := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ by
              rw [← Finset.smul_sum]
              exact congrArg (μ r • ·) (Finset.sum_congr rfl fun e _ ↦ by rw [hβ_eq r e])
        _ = z := Finset.sum_congr rfl fun r _ ↦ by rw [hchild_sumv r]
    · intro e q hqd; rw [hTsub_val e, map_sum]
      exact (Finset.sum_congr rfl fun r _ ↦ by
        rw [map_smul, map_smul, hchild_proj_ne e r q hqd]).trans (map_sum (D.projW q) _ _).symm
    · by_cases hqi : q = i₀
      · subst hqi
        have hpz : D.projW q z = ∑ r : κ, μ r • D.projW q (F r).val := by
          dsimp [z]; rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ map_smul _ _ _
        rwa [hpz]
      · rw [hz_proj_ne q hqi]
        refine (hF_imm r₀).elim (fun h1 ↦ (allInGrid_of_isGridded h1.isGridded) q hq) fun h2 ↦
          (allInGrid_of_isGridded h2.isGridded) q ?_
        rw [List.mem_append, List.mem_singleton]; push Not; exact ⟨hq, hqi⟩
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp; exact hTsub_imm e

/-- **Root-immediacy repair** (general grid form): if every coordinate summand $W_i$ has dimension
$1$, $T$ is a $(\Pi, \mathcal{G})$-gridded witness tree for $v$ relative to $S$, and every node at
depth $0 < d < |\Pi|$ is already $\Pi_d$-immediate, then $v$ admits a $(\Pi, \mathcal{G})$-gridded
immediate witness tree relative to $S$. -/
theorem Decomp.exists_immediateGriddedWitnessTree_of_lower_immediate [FiniteDimensional ℝ V]
    (D : Decomp V k) (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1)
    {G : Fin k → Set V} (hG : ∀ i, (G i).Finite ∧ G i ⊆ D.W i)
    {S : Set V} (hSG : D.projTotal '' S ⊆ D.gridSet G)
    {order : List (Fin k)} {T : WitnessTree V k} {v : V}
    (hT : D.IsGriddedWitnessTreeFor G order S T v)
    (hlower : ∀ d : ℕ, 0 < d → (hd : d < order.length) → ∀ N ∈ T.nodesAtDepth d,
      ∃ u ch, N = .node u (order[d]'hd) ch ∧ D.IsNodeImmediate G (order[d]'hd) u ch) :
    ∃ T' : WitnessTree V k, D.IsImmediateGriddedWitnessTreeFor G order S T' v := by
  classical
  obtain ⟨⟨hTval, hTwit⟩, hnd, hset, hTgrid⟩ :=
    (D.isGriddedWitnessTreeFor_iff G order S T v).mp hT
  cases order with
  | nil =>
    exact ⟨T, (D.isImmediateGriddedWitnessTreeFor_iff G [] S T v).mpr
      ⟨hT, (D.isImmediateGridded_nil_iff G T).mpr hTgrid⟩⟩
  | cons i₀ rest =>
    cases T with
    | leaf u => exact False.elim ((D.isGridded_cons_leaf_iff G i₀ rest u).mp hTgrid)
    | node u dir children =>
      rw [WitnessTree.val_node] at hTval; subst u
      obtain ⟨hall0, rfl, hch_grid⟩ :=
        (D.isGridded_cons_node_iff G i₀ rest v dir children).mp hTgrid
      obtain ⟨hch_ne, hch_pos, hch_sum1, hch_combo, hch_proj, hch_wit⟩ :=
        (D.isWitnessTree_node_iff S v dir children).mp hTwit
      have hch_imm : ∀ p ∈ children, D.IsImmediateGridded G rest p.2 := fun p hp ↦
        (D.isImmediateGridded_iff_nodesAtDepth G rest p.2).mpr ⟨hch_grid p hp, fun d hd N hN ↦
          hlower (d + 1) (Nat.succ_pos d) (Nat.succ_lt_succ hd) N
            (List.mem_flatMap.mpr ⟨p, hp, hN⟩)⟩
      let M := Fin children.length
      let aWt (m : M) : ℝ := (children.get m).1
      let xTree (m : M) : WitnessTree V k := (children.get m).2
      let yPt (m : M) : V := D.projW dir (xTree m).val
      have ha_pos : ∀ m : M, 0 < aWt m := fun m ↦ hch_pos _ (List.get_mem _ _)
      have ha_sum : ∑ m : M, aWt m = 1 := list_sum_fst_eq_finset.symm.trans hch_sum1
      have hv_sum : ∑ m : M, aWt m • (xTree m).val = v :=
        list_sum_smul_val_eq_finset.symm.trans hch_combo
      have hy_mem_G : ∀ m : M, yPt m ∈ G dir := fun m ↦
        (allInGrid_of_isGridded (hch_grid _ (List.get_mem _ _))) dir (List.nodup_cons.mp hnd).1
      let w₁ : V := D.projW dir v
      have hw₁_notG : w₁ ∉ G dir :=
        D.mem_nonGridCoords_iff.mp (hset ▸ List.mem_toFinset.mpr List.mem_cons_self)
      have hw₁_sum : ∑ m : M, aWt m • yPt m = w₁ := by
        dsimp [yPt, w₁]; rw [← hv_sum, map_sum]
        exact Finset.sum_congr rfl fun m _ ↦ (map_smul _ _ _).symm
      have hw₁_conv : w₁ ∈ convexHull ℝ (G dir) := conv_of_wit_grid hSG hTwit dir
      let E₁ : Finset V := D.immediateSimplex G dir w₁
      obtain ⟨hE₁_grid0, hw₁_open, -⟩ :=
        D.immediateSimplex_spec (hdim dir) (hG dir).1 (hG dir).2 hw₁_conv
      have hE₁_grid := (D.isGridSimplex_iff G dir E₁).mp hE₁_grid0
      have hE₁_card : E₁.card = 2 :=
        D.card_immediateSimplex_eq_two_of_notMem (hdim dir) (hG dir).1 (hG dir).2 hw₁_conv hw₁_notG
      obtain ⟨e₁, e₂, he₁₂, hE₁_eq⟩ := Finset.card_eq_two.mp hE₁_card
      obtain ⟨-, μE, hμE_pos, hμE_sum1, hμE_comb⟩ := mem_openConvHull_iff.mp hw₁_open
      change ∑ x ∈ E₁, μE x = 1 at hμE_sum1; change ∑ x ∈ E₁, μE x • x = w₁ at hμE_comb
      change ∀ x ∈ E₁, 0 < μE x at hμE_pos
      rw [hE₁_eq, Finset.sum_pair he₁₂] at hμE_sum1 hμE_comb
      let μ₁ := μE e₁; let μ₂ := μE e₂
      have he₁E : e₁ ∈ E₁ := hE₁_eq ▸ Finset.mem_insert_self e₁ {e₂}
      have he₂E : e₂ ∈ E₁ := hE₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
      let pWi (m : M) : D.W dir := ⟨yPt m, (hG dir).2 (hy_mem_G m)⟩
      have hp_comb : ∑ m : M, aWt m • pWi m = ⟨w₁, D.projW_mem_W dir v⟩ := Subtype.ext (by
        have hmap := map_sum (D.W dir).subtype (fun m : M ↦ aWt m • pWi m) Finset.univ
        exact hmap.trans hw₁_sum)
      obtain ⟨σs, t, bary, hσs, ht0, ht1, ha_decomp⟩ :=
        exists_convexComb_barycentric_eq pWi (fun m ↦ (ha_pos m).le) ha_sum hp_comb
      have hσ_end (σ : Finset M) (hσmem : σ ∈ σs) (e : V) (heE : e ∈ E₁) :
          ∃ b : M → ℝ, (∀ m ∉ σ, b m = 0) ∧ (∀ m ∈ σ, 0 ≤ b m) ∧
            ∑ m ∈ σ, b m = 1 ∧ ∑ m ∈ σ, b m • yPt m = e := by
        obtain ⟨haff_Wi, -, hbpos, hbsum1, hbcomb_Wi⟩ := hσs σ hσmem
        have hbcomb : ∑ m ∈ σ, bary σ m • yPt m = w₁ := by
          simpa [pWi] using congrArg Subtype.val hbcomb_Wi
        have hσ_ne : σ.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hbsum1
        have haff_V : AffineIndependent ℝ (fun j : ↥σ ↦ yPt j.1) :=
          haff_Wi.map' (D.W dir).subtype.toAffineMap Subtype.val_injective
        let yEmb : ↥σ ↪ V := ⟨fun j : ↥σ ↦ yPt j.1, haff_V.injective⟩
        have hyEmb_apply : ∀ j : ↥σ, yEmb j = yPt j.1 := fun _ ↦ rfl
        let σV : Finset V := σ.attach.map yEmb
        have hσV_grid : D.IsGridSimplex G dir σV := by
          rw [D.isGridSimplex_iff]
          refine ⟨by simpa [σV] using hσ_ne, fun x hx ↦ ?_, ?_⟩
          · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx; exact hy_mem_G j.1
          · let eMap : ↥σ ≃ ↥σV :=
              { toFun := fun j ↦ ⟨yEmb j, Finset.mem_map.mpr ⟨j, Finset.mem_attach _ j, rfl⟩⟩
                invFun := fun x ↦ (Finset.mem_map.mp x.2).choose
                left_inv := fun j ↦ yEmb.injective (Finset.mem_map.mp
                  (Finset.mem_map.mpr ⟨j, Finset.mem_attach _ j, rfl⟩)).choose_spec.2
                right_inv := fun x ↦ Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2 }
            have hcomp := haff_V.comp_embedding eMap.symm.toEmbedding
            rwa [show ((fun j : ↥σ ↦ yPt j.1) ∘ ⇑eMap.symm.toEmbedding) =
              (fun x : ↥σV ↦ (x.1 : V)) from funext fun x ↦ (Finset.mem_map.mp x.2).choose_spec.2]
              at hcomp
        have hw₁_σV : w₁ ∈ openConvHull σV := by
          rw [mem_openConvHull_iff]
          refine ⟨((D.isGridSimplex_iff G dir σV).mp hσV_grid).1,
            fun x ↦ if hx : ∃ j : ↥σ, yPt j.1 = x then bary σ hx.choose.1 else 0,
            fun x hx ↦ ?_, ?_, ?_⟩
          · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx
            have hex : ∃ j' : ↥σ, yPt j'.1 = yPt j.1 := ⟨j, rfl⟩
            dsimp only; rw [hyEmb_apply, dite_eq_left hex, haff_V.injective hex.choose_spec]
            exact hbpos j.1 j.2
          · rw [Finset.sum_map]
            refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
              ((Finset.sum_attach σ (bary σ)).trans hbsum1)
            have hex : ∃ j' : ↥σ, yPt j'.1 = yPt j.1 := ⟨j, rfl⟩
            rw [hyEmb_apply, dite_eq_left hex, haff_V.injective hex.choose_spec]
          · rw [Finset.sum_map]
            refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
              ((Finset.sum_attach σ (fun m ↦ bary σ m • yPt m)).trans hbcomb)
            have hex : ∃ j' : ↥σ, yPt j'.1 = yPt j.1 := ⟨j, rfl⟩
            rw [hyEmb_apply]; dsimp only
            rw [dite_eq_left hex, haff_V.injective hex.choose_spec]
        have he_sub :=
          D.immediateSimplex_subset_convexHull (hdim dir) (hG dir).1 (hG dir).2 hσV_grid hw₁_σV heE
        obtain ⟨w, hw0, hw1, hwe⟩ := Finset.mem_convexHull'.mp he_sub
        refine ⟨fun m ↦ if m ∈ σ then w (yPt m) else 0, fun m hm ↦ ite_eq_right hm, fun m hm ↦ ?_,
          ?_, ?_⟩
        · dsimp only; rw [ite_eq_left hm]
          exact hw0 (yPt m) (Finset.mem_map.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩)
        · rw [Finset.sum_congr rfl fun m hm ↦ ite_eq_left hm,
            ← Finset.sum_attach σ (fun m ↦ w (yPt m))]
          exact (Finset.sum_map σ.attach yEmb w).symm.trans hw1
        · rw [Finset.sum_congr rfl fun m hm ↦ show (if m ∈ σ then w (yPt m) else 0) • yPt m =
              w (yPt m) • yPt m by rw [ite_eq_left hm],
            ← Finset.sum_attach σ (fun m ↦ w (yPt m) • yPt m)]
          exact (Finset.sum_map σ.attach yEmb (fun x ↦ w x • x)).symm.trans hwe
      choose b₁Of hb₁_spec using fun σ hσ ↦ hσ_end σ hσ e₁ he₁E
      choose b₂Of hb₂_spec using fun σ hσ ↦ hσ_end σ hσ e₂ he₂E
      have hbary_lin (σ : Finset M) (hσ : σ ∈ σs) (m : M) :
          bary σ m = μ₁ * b₁Of σ hσ m + μ₂ * b₂Of σ hσ m := by
        obtain ⟨haff_Wi, hzero, -, hbsum1, hbcomb_Wi⟩ := hσs σ hσ
        obtain ⟨hb₁0, _, hb₁s, hb₁c⟩ := hb₁_spec σ hσ
        obtain ⟨hb₂0, _, hb₂s, hb₂c⟩ := hb₂_spec σ hσ
        by_cases hm : m ∈ σ
        · have h1sum : ∑ j : ↥σ, bary σ j.1 =
              ∑ j : ↥σ, (μ₁ * b₁Of σ hσ j.1 + μ₂ * b₂Of σ hσ j.1) := by
            rw [Finset.sum_coe_sort σ (bary σ),
              Finset.sum_coe_sort σ (fun n ↦ μ₁ * b₁Of σ hσ n + μ₂ * b₂Of σ hσ n),
              Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              hbsum1, hb₁s, hb₂s, mul_one, mul_one, hμE_sum1]
          have hvsum : ∑ j : ↥σ, bary σ j.1 • pWi j.1 =
              ∑ j : ↥σ, (μ₁ * b₁Of σ hσ j.1 + μ₂ * b₂Of σ hσ j.1) • pWi j.1 := by
            apply Subtype.ext
            have hlhs : (∑ j : ↥σ, bary σ j.1 • pWi j.1).1 = w₁ := by
              have hmap := map_sum (D.W dir).subtype (fun j : ↥σ ↦ bary σ j.1 • pWi j.1) Finset.univ
              change (∑ j : ↥σ, bary σ j.1 • pWi j.1).1 = ∑ j : ↥σ, bary σ j.1 • yPt j.1 at hmap
              rw [hmap, Finset.sum_coe_sort σ (fun n ↦ bary σ n • yPt n)]
              simpa [pWi] using congrArg Subtype.val hbcomb_Wi
            have hrhs : (∑ j : ↥σ, (μ₁ * b₁Of σ hσ j.1 + μ₂ * b₂Of σ hσ j.1) • pWi j.1).1 = w₁ := by
              have hmap := map_sum (D.W dir).subtype
                (fun j : ↥σ ↦ (μ₁ * b₁Of σ hσ j.1 + μ₂ * b₂Of σ hσ j.1) • pWi j.1) Finset.univ
              change (∑ j : ↥σ, (μ₁ * b₁Of σ hσ j.1 + μ₂ * b₂Of σ hσ j.1) • pWi j.1).1 =
                ∑ j : ↥σ, (μ₁ * b₁Of σ hσ j.1 + μ₂ * b₂Of σ hσ j.1) • yPt j.1 at hmap
              rw [hmap, Finset.sum_coe_sort σ
                (fun n ↦ (μ₁ * b₁Of σ hσ n + μ₂ * b₂Of σ hσ n) • yPt n)]
              simp_rw [add_smul, mul_smul]
              rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hb₁c, hb₂c,
                hμE_comb]
            rw [hlhs, hrhs]
          exact haff_Wi.eq_of_sum_eq_sum h1sum hvsum ⟨m, hm⟩ (Finset.mem_univ _)
        · rw [hzero m hm, hb₁0 m hm, hb₂0 m hm]; ring
      let νOf (bOf : ∀ σ ∈ σs, M → ℝ) (m : M) : ℝ := ∑ σ ∈ σs.attach, t σ.1 * bOf σ.1 σ.2 m
      have hν_branch (bOf : ∀ σ ∈ σs, M → ℝ) (e : V) (heG : e ∈ G dir)
          (hspec : ∀ σ (hσ : σ ∈ σs), (∀ m ∉ σ, bOf σ hσ m = 0) ∧ (∀ m ∈ σ, 0 ≤ bOf σ hσ m) ∧
            ∑ m ∈ σ, bOf σ hσ m = 1 ∧ ∑ m ∈ σ, bOf σ hσ m • yPt m = e) :
          ∃ Tb : WitnessTree V k,
            Tb.val = ∑ m : M, νOf bOf m • (xTree m).val ∧ D.projW dir Tb.val = e ∧
            (∀ q ≠ dir, D.projW q Tb.val = D.projW q v) ∧
            D.IsWitnessTree S Tb ∧ D.IsImmediateGridded G rest Tb := by
        let ν := νOf bOf
        have hν_nn (m : M) : 0 ≤ ν m := Finset.sum_nonneg fun σ _ ↦ mul_nonneg (ht0 σ.1 σ.2)
          (if hm : m ∈ σ.1 then (hspec σ.1 σ.2).2.1 m hm else by rw [(hspec σ.1 σ.2).1 m hm])
        have hν_sum : ∑ m : M, ν m = 1 := by
          dsimp [ν, νOf]; rw [Finset.sum_comm]
          calc ∑ σ ∈ σs.attach, ∑ m : M, t σ.1 * bOf σ.1 σ.2 m
              = ∑ σ ∈ σs.attach, t σ.1 * ∑ m ∈ σ.1, bOf σ.1 σ.2 m :=
                Finset.sum_congr rfl fun σ _ ↦ by
                  rw [← Finset.mul_sum]; exact congrArg (t σ.1 * ·)
                    (Finset.sum_subset (Finset.subset_univ σ.1)
                      fun m _ hm ↦ (hspec σ.1 σ.2).1 m hm).symm
            _ = 1 := (Finset.sum_congr rfl fun σ _ ↦ by
                rw [(hspec σ.1 σ.2).2.2.1, mul_one]).trans ((Finset.sum_attach σs t).trans ht1)
        have hν_y : ∑ m : M, ν m • yPt m = e := by
          dsimp [ν, νOf]; simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
          calc ∑ σ ∈ σs.attach, ∑ m : M, (t σ.1 * bOf σ.1 σ.2 m) • yPt m
              = ∑ σ ∈ σs.attach, t σ.1 • ∑ m ∈ σ.1, bOf σ.1 σ.2 m • yPt m :=
                Finset.sum_congr rfl fun σ _ ↦ by
                  have hsub : ∑ m : M, (t σ.1 * bOf σ.1 σ.2 m) • yPt m =
                      ∑ m ∈ σ.1, (t σ.1 * bOf σ.1 σ.2 m) • yPt m :=
                    (Finset.sum_subset (Finset.subset_univ σ.1) fun m _ hm ↦ by
                      rw [(hspec σ.1 σ.2).1 m hm, mul_zero, zero_smul]).symm
                  rw [hsub, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _
            _ = e := by
                rw [Finset.sum_congr rfl fun σ _ ↦ by rw [(hspec σ.1 σ.2).2.2.2],
                  ← Finset.sum_smul, (Finset.sum_attach σs t).trans ht1, one_smul]
        let supp : Finset M := Finset.univ.filter fun m ↦ 0 < ν m
        have hsupp_zero (m : M) (hm : m ∉ supp) : ν m = 0 :=
          le_antisymm (not_lt.mp fun hp ↦
            hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hp⟩)) (hν_nn m)
        have hsupp_sum : ∑ m ∈ supp, ν m = 1 :=
          (Finset.sum_subset (Finset.subset_univ supp) fun m _ hm ↦ hsupp_zero m hm).trans hν_sum
        have hsupp_ne : supp.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hsupp_sum
        have hne_sub : Nonempty ↥supp := hsupp_ne.to_subtype
        have hcoe_sum : ∑ m : ↥supp, ν m.1 = 1 := (Finset.sum_coe_sort supp ν).trans hsupp_sum
        have hcoe_y : ∑ m : ↥supp, ν m.1 • D.projW dir (xTree m.1).val = e := by
          rw [Finset.sum_coe_sort supp (fun m ↦ ν m • yPt m)]
          exact (Finset.sum_subset (Finset.subset_univ supp) fun m _ hm ↦ by
            rw [hsupp_zero m hm, zero_smul]).trans hν_y
        obtain ⟨Tb, hTb_val, hTb_wit, hTb_imm⟩ :=
          exists_syncAvgTree D hdim hG rest hnd (fun m : ↥supp ↦ xTree m.1) (fun m : ↥supp ↦ ν m.1)
            (fun m ↦ (Finset.mem_filter.mp m.2).2) hcoe_sum (fun m ↦ hch_wit _ (List.get_mem _ _))
            (fun m ↦ Or.inl (hch_imm _ (List.get_mem _ _)))
            (fun q hq r s ↦ by
              rw [hch_proj _ (List.get_mem _ _) q hq, hch_proj _ (List.get_mem _ _) q hq])
            (fun q _ r ↦ conv_of_wit_grid hSG (hch_wit _ (List.get_mem _ _)) q) (hcoe_y ▸ heG)
        refine ⟨Tb, ?_, ?_, fun q hq ↦ ?_, hTb_wit, hTb_imm⟩
        · rw [hTb_val, Finset.sum_coe_sort supp (fun m ↦ ν m • (xTree m).val)]
          exact Finset.sum_subset (Finset.subset_univ supp) fun m _ hm ↦ by
            rw [hsupp_zero m hm, zero_smul]
        · rw [hTb_val, map_sum]; exact (Finset.sum_congr rfl fun m _ ↦ map_smul _ _ _).trans hcoe_y
        · rw [hTb_val, map_sum]
          calc ∑ m : ↥supp, D.projW q (ν m.1 • (xTree m.1).val)
              = ∑ m : ↥supp, ν m.1 • D.projW q v := Finset.sum_congr rfl fun m _ ↦ by
                rw [map_smul, hch_proj _ (List.get_mem _ _) q hq]
            _ = D.projW q v := by rw [← Finset.sum_smul, hcoe_sum, one_smul]
      obtain ⟨T₁, hT₁_val, hT₁_pd, hT₁_pne, hT₁_wit, hT₁_imm⟩ :=
        hν_branch b₁Of e₁ (hE₁_grid.2.1 he₁E) hb₁_spec
      obtain ⟨T₂, hT₂_val, hT₂_pd, hT₂_pne, hT₂_wit, hT₂_imm⟩ :=
        hν_branch b₂Of e₂ (hE₁_grid.2.1 he₂E) hb₂_spec
      have ha_ν (m : M) : aWt m = μ₁ * νOf b₁Of m + μ₂ * νOf b₂Of m := by
        rw [ha_decomp m, ← Finset.sum_attach σs (fun σ ↦ t σ * bary σ m)]
        dsimp [νOf]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [hbary_lin σ.1 σ.2 m]; ring
      let rootCh : List (ℝ × WitnessTree V k) := [(μ₁, T₁), (μ₂, T₂)]
      have hroot_wit : D.IsWitnessTree S (.node v dir rootCh) := by
        rw [D.isWitnessTree_node_iff]
        refine ⟨by simp [rootCh], ?_, by simpa [rootCh] using hμE_sum1, ?_, ?_, ?_⟩
        · rintro p hp; rcases List.mem_cons.mp hp with rfl | hp2
          · exact hμE_pos e₁ he₁E
          · rcases List.mem_singleton.mp hp2 with rfl; exact hμE_pos e₂ he₂E
        · simp only [rootCh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hT₁_val, hT₂_val, Finset.smul_sum, ← Finset.sum_add_distrib]
          exact (Finset.sum_congr rfl fun m _ ↦ by
            rw [smul_smul, smul_smul, ← add_smul, ← ha_ν m]).trans hv_sum
        · rintro p hp q hq; rcases List.mem_cons.mp hp with rfl | hp2
          · exact hT₁_pne q hq
          · rcases List.mem_singleton.mp hp2 with rfl; exact hT₂_pne q hq
        · rintro p hp; rcases List.mem_cons.mp hp with rfl | hp2
          · exact hT₁_wit
          · rcases List.mem_singleton.mp hp2 with rfl; exact hT₂_wit
      have hroot_imm : D.IsImmediateGridded G (dir :: rest) (.node v dir rootCh) := by
        rw [D.isImmediateGridded_cons_node_iff]
        refine ⟨hall0, rfl, ?_, fun p hp ↦ ?_⟩
        · rw [D.isNodeImmediate_iff]
          rw [show rootCh.map (fun p ↦ D.projW dir p.2.val) = [e₁, e₂] by
            simp [rootCh, hT₁_pd, hT₂_pd]]
          refine ⟨by simp [he₁₂], ?_⟩
          ext x; change x ∈ ([e₁, e₂] : List V).toFinset ↔ x ∈ E₁; simp [hE₁_eq]
        · rcases List.mem_cons.mp hp with rfl | hp2
          · exact hT₁_imm
          · rcases List.mem_singleton.mp hp2 with rfl; exact hT₂_imm
      exact ⟨.node v dir rootCh, (D.isImmediateGriddedWitnessTreeFor_iff G _ S _ v).mpr
        ⟨⟨⟨rfl, hroot_wit⟩, hnd, hset, hroot_imm.isGridded⟩, hroot_imm⟩⟩

/-- **Root-immediacy repair** specialized to the canonical projection grid `D.projGrid S` of a
finite seed set $S \subseteq V$. -/
theorem Decomp.exists_immediateGridded_projGrid_of_lower_immediate [FiniteDimensional ℝ V]
    (D : Decomp V k) (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1) {S : Set V} (hS : S.Finite)
    {order : List (Fin k)} {T : WitnessTree V k} {v : V}
    (hT : D.IsGriddedWitnessTreeFor (D.projGrid S) order S T v)
    (hlower : ∀ d : ℕ, 0 < d → (hd : d < order.length) → ∀ N ∈ T.nodesAtDepth d,
      ∃ u ch, N = .node u (order[d]'hd) ch ∧ D.IsNodeImmediate (D.projGrid S) (order[d]'hd) u ch) :
    ∃ T' : WitnessTree V k,
      D.IsImmediateGriddedWitnessTreeFor (D.projGrid S) order S T' v :=
  D.exists_immediateGriddedWitnessTree_of_lower_immediate hdim
    (fun i ↦ ⟨D.finite_projGrid hS i, D.projGrid_subset_W S i⟩)
    (D.image_projTotal_subset_gridSet_projGrid S) hT hlower

end SyncAvgAndRootRepair

/-! ### 2. Coordinate Permutation Invariance -/

section PermuteImmediateTrees

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

private lemma exists_immediateGridded_swap_head (D : Decomp V k)
    (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1)
    {G : Fin k → Set V} (hG : ∀ i, (G i).Finite ∧ G i ⊆ D.W i)
    {S : Set V} (hSG : D.projTotal '' S ⊆ D.gridSet G)
    {p q : Fin k} (hpq : p ≠ q) {rest : List (Fin k)} {T : WitnessTree V k}
    (hwit : D.IsWitnessTree S T) (himm : D.IsImmediateGridded G (p :: q :: rest) T) :
    ∃ T' : WitnessTree V k,
      T'.val = T.val ∧ D.IsWitnessTree S T' ∧ D.IsImmediateGridded G (q :: p :: rest) T' := by
  classical
  cases T with
  | leaf v => exact False.elim ((D.isImmediateGridded_cons_leaf_iff G p (q :: rest) v).mp himm)
  | node v dir chp =>
    obtain ⟨hall_root, rfl, himm_p, hchp_imm⟩ :=
      (D.isImmediateGridded_cons_node_iff G p (q :: rest) v dir chp).mp himm
    obtain ⟨-, -, -, -, hchp_proj, hchp_wit⟩ := (D.isWitnessTree_node_iff S v dir chp).mp hwit
    set wp : V := D.projW dir v; set wq : V := D.projW q v
    set Ep : Finset V := D.immediateSimplex G dir wp
    set Eq : Finset V := D.immediateSimplex G q wq
    obtain ⟨hEp_grid0, -, -⟩ :=
      D.immediateSimplex_spec (hdim dir) (hG dir).1 (hG dir).2 (conv_of_wit_grid hSG hwit dir)
    have hEp_grid := (D.isGridSimplex_iff G dir Ep).mp hEp_grid0
    obtain ⟨hEq_grid0, -, -⟩ :=
      D.immediateSimplex_spec (hdim q) (hG q).1 (hG q).2 (conv_of_wit_grid hSG hwit q)
    have hEq_grid := (D.isGridSimplex_iff G q Eq).mp hEq_grid0
    obtain ⟨idxP, hp_proj, hp_pos, hp_sum1, hp_sumv, hp_bary⟩ :=
      nodeImmediate_child_decomp_eq hwit himm_p rfl rfl
    let nJ (a : ↥Ep) : WitnessTree V k := (chp.get (idxP a)).2
    let A (a : ↥Ep) : ℝ := (chp.get (idxP a)).1
    have hnJ_wit (a : ↥Ep) : D.IsWitnessTree S (nJ a) := hchp_wit _ (List.get_mem _ _)
    have hnJ_proj_ne (a : ↥Ep) (r : Fin k) (hr : r ≠ dir) :
        D.projW r (nJ a).val = D.projW r v := hchp_proj _ (List.get_mem _ _) r hr
    have hnJ_decomp (a : ↥Ep) : ∃ chq : List (ℝ × WitnessTree V k),
        nJ a = .node (nJ a).val q chq ∧ D.IsNodeImmediate G q (nJ a).val chq ∧
        (∀ c ∈ chq, D.IsImmediateGridded G rest c.2) := by
      have hi := hchp_imm _ (List.get_mem _ (idxP a))
      cases hn : nJ a with
      | leaf u => exact False.elim ((D.isImmediateGridded_cons_leaf_iff G q rest u).mp (hn ▸ hi))
      | node u dq chq =>
        obtain ⟨-, rfl, himmq, hsub⟩ :=
          (D.isImmediateGridded_cons_node_iff G q rest u dq chq).mp (hn ▸ hi)
        exact ⟨chq, rfl, himmq, hsub⟩
    choose chqOf hnJ_eq hchq_imm hchq_sub using hnJ_decomp
    have hnJ_node_wit (a : ↥Ep) : D.IsWitnessTree S (.node (nJ a).val q (chqOf a)) :=
      (hnJ_eq a) ▸ hnJ_wit a
    choose idxQ hgc_projq hgc_pos hgc_sum1 hgc_sumv hgc_bary using fun a ↦
      nodeImmediate_child_decomp_eq (hnJ_node_wit a) (hchq_imm a) (hnJ_proj_ne a q hpq.symm) rfl
    obtain ⟨a₀, ha₀⟩ := hEp_grid.1; let aSub₀ : ↥Ep := ⟨a₀, ha₀⟩
    let B (b : ↥Eq) : ℝ := ((chqOf aSub₀).get (idxQ aSub₀ b)).1
    have hB_eq (a : ↥Ep) (b : ↥Eq) : ((chqOf a).get (idxQ a b)).1 = B b :=
      eq_of_barycentric_on_finset hEq_grid.2.2 (hgc_sum1 a) (hgc_bary a)
        (hgc_sum1 aSub₀) (hgc_bary aSub₀) b
    let gcTree (a : ↥Ep) (b : ↥Eq) : WitnessTree V k := ((chqOf a).get (idxQ a b)).2
    have hgc_wit (a : ↥Ep) (b : ↥Eq) : D.IsWitnessTree S (gcTree a b) :=
      ((D.isWitnessTree_node_iff S (nJ a).val q (chqOf a)).mp (hnJ_node_wit a)).2.2.2.2.2 _
        (List.get_mem _ _)
    have hgc_proj_ne (a : ↥Ep) (b : ↥Eq) (r : Fin k) (hrq : r ≠ q) :
        D.projW r (gcTree a b).val = D.projW r (nJ a).val :=
      ((D.isWitnessTree_node_iff S (nJ a).val q (chqOf a)).mp (hnJ_node_wit a)).2.2.2.2.1 _
        (List.get_mem _ _) r hrq
    let midVal (b : ↥Eq) : V := ∑ a : ↥Ep, A a • (gcTree a b).val
    let midNode (b : ↥Eq) : WitnessTree V k :=
      .node (midVal b) dir (Finset.univ.toList.map fun a ↦ (A a, gcTree a b))
    have hmid_proj_p (b : ↥Eq) : D.projW dir (midVal b) = wp := by
      dsimp [midVal]; rw [map_sum]
      exact (Finset.sum_congr rfl fun a _ ↦ by
        rw [map_smul, hgc_proj_ne a b dir hpq, hp_proj a]).trans hp_bary
    have hmid_proj_q (b : ↥Eq) : D.projW q (midVal b) = b.1 := by
      dsimp [midVal]; rw [map_sum]
      calc ∑ a : ↥Ep, D.projW q (A a • (gcTree a b).val)
          = ∑ a : ↥Ep, A a • b.1 := Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, hgc_projq a b]
        _ = b.1 := by rw [← Finset.sum_smul, hp_sum1, one_smul]
    have hmid_proj_other (b : ↥Eq) (r : Fin k) (hrq : r ≠ q) (hrp : r ≠ dir) :
        D.projW r (midVal b) = D.projW r v := by
      dsimp [midVal]; rw [map_sum]
      calc ∑ a : ↥Ep, D.projW r (A a • (gcTree a b).val)
          = ∑ a : ↥Ep, A a • D.projW r v := Finset.sum_congr rfl fun a _ ↦ by
            rw [map_smul, hgc_proj_ne a b r hrq, hnJ_proj_ne a r hrp]
        _ = D.projW r v := by rw [← Finset.sum_smul, hp_sum1, one_smul]
    have hmid_wit (b : ↥Eq) : D.IsWitnessTree S (midNode b) :=
      isWitnessTree_map_toList hEp_grid.1 A (fun a ↦ gcTree a b) hp_pos hp_sum1 rfl
        (fun a r hrp ↦ by
          by_cases hrq : r = q
          · subst hrq; rw [hgc_projq a b, hmid_proj_q b]
          · rw [hgc_proj_ne a b r hrq, hnJ_proj_ne a r hrp, hmid_proj_other b r hrq hrp])
        (fun a ↦ hgc_wit a b)
    have hmid_imm (b : ↥Eq) : D.IsImmediateGridded G (dir :: rest) (midNode b) :=
      (D.isImmediateGridded_cons_node_iff G dir rest (midVal b) dir _).mpr
        ⟨fun r hr ↦ by
          by_cases hrq : r = q
          · subst hrq; rw [hmid_proj_q b]; exact hEq_grid.2.1 b.2
          · have hrp : r ≠ dir := fun h ↦ hr (h ▸ List.mem_cons_self)
            have hr_rest : r ∉ rest := fun h ↦ hr (List.mem_cons_of_mem dir h)
            rw [hmid_proj_other b r hrq hrp]
            exact hall_root r (by simp [hrp, hrq, hr_rest]),
        rfl,
        isNodeImmediate_map_toList (by rw [hmid_proj_p b]) A (fun a ↦ gcTree a b)
          (fun a ↦ by rw [hgc_proj_ne a b dir hpq, hp_proj a]),
        fun c hc ↦ by
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc
          exact hchq_sub a ((chqOf a).get (idxQ a b)) (List.get_mem _ _)⟩
    refine ⟨.node v q (Finset.univ.toList.map fun b ↦ (B b, midNode b)), rfl,
      isWitnessTree_map_toList hEq_grid.1 B midNode (hgc_pos aSub₀) (hgc_sum1 aSub₀) ?_ ?_ hmid_wit,
      (D.isImmediateGridded_cons_node_iff G q (dir :: rest) v q _).mpr ⟨fun r hr ↦ ?_, rfl,
        isNodeImmediate_map_toList rfl B midNode hmid_proj_q, fun c hc ↦ ?_⟩⟩
    · calc ∑ b : ↥Eq, B b • midVal b
          = ∑ b : ↥Eq, ∑ a : ↥Ep, A a • (B b • (gcTree a b).val) :=
            Finset.sum_congr rfl fun b _ ↦ by
              dsimp [midVal]; rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ smul_comm (B b) (A a) _
        _ = ∑ a : ↥Ep, A a • ∑ b : ↥Eq, ((chqOf a).get (idxQ a b)).1 • (gcTree a b).val := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by
              rw [← Finset.smul_sum]
              exact congrArg (A a • ·) (Finset.sum_congr rfl fun b _ ↦ by rw [hB_eq a b])
        _ = v := (Finset.sum_congr rfl fun a _ ↦ by rw [hgc_sumv a]).trans hp_sumv
    · intro b r hrq; dsimp [midNode]
      by_cases hrp : r = dir
      · subst hrp; exact hmid_proj_p b
      · exact hmid_proj_other b r hrq hrp
    · exact hall_root r fun hm ↦ hr (by
        rcases List.mem_cons.mp hm with rfl | h2
        · exact List.mem_cons_of_mem q List.mem_cons_self
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem q (List.mem_cons_of_mem dir h3))
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc; exact hmid_imm b

private lemma exists_immediateGridded_of_perm_aux (D : Decomp V k)
    (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1)
    {G : Fin k → Set V} (hG : ∀ i, (G i).Finite ∧ G i ⊆ D.W i)
    {S : Set V} (hSG : D.projTotal '' S ⊆ D.gridSet G)
    {l₁ l₂ : List (Fin k)} (hperm : l₁.Perm l₂) (hnd : l₁.Nodup) :
    ∀ {T : WitnessTree V k}, D.IsWitnessTree S T → D.IsImmediateGridded G l₁ T →
      ∃ T' : WitnessTree V k,
        T'.val = T.val ∧ D.IsWitnessTree S T' ∧ D.IsImmediateGridded G l₂ T' := by
  induction hperm with
  | nil => intro T hwit himm; exact ⟨T, rfl, hwit, himm⟩
  | @cons d l₁' l₂' hp ih =>
    intro T hwit himm
    cases T with
    | leaf v => exact False.elim ((D.isImmediateGridded_cons_leaf_iff G d l₁' v).mp himm)
    | node v dir children =>
      obtain ⟨hall, rfl, himm0, hch_imm⟩ :=
        (D.isImmediateGridded_cons_node_iff G d l₁' v dir children).mp himm
      obtain ⟨hne, hpos, hsum1, hcombo, hproj, hch_wit⟩ :=
        (D.isWitnessTree_node_iff S v dir children).mp hwit
      choose Tr hTr_val hTr_wit hTr_imm using fun r : Fin children.length ↦
        ih (List.nodup_cons.mp hnd).2 (hch_wit _ (List.get_mem _ r)) (hch_imm _ (List.get_mem _ r))
      let newCh := List.ofFn fun r : Fin children.length ↦ ((children.get r).1, Tr r)
      have hnewCh_ne : newCh ≠ [] := fun hemp ↦ hne (List.length_eq_zero_iff.mp (by
        have hlen := congrArg List.length hemp; rwa [List.length_ofFn, List.length_nil] at hlen))
      have hmf : newCh.map Prod.fst = children.map Prod.fst :=
        List.ext_getElem (by simp [newCh]) fun _ _ _ ↦ by simp [newCh]
      have hms : newCh.map (fun p ↦ p.1 • p.2.val) = children.map (fun p ↦ p.1 • p.2.val) :=
        List.ext_getElem (by simp [newCh]) fun _ _ _ ↦ by simp [newCh, hTr_val]
      have hmp : newCh.map (fun p ↦ D.projW dir p.2.val) =
          children.map (fun p ↦ D.projW dir p.2.val) :=
        List.ext_getElem (by simp [newCh]) fun _ _ _ ↦ by simp [newCh, hTr_val]
      refine ⟨.node v dir newCh, rfl, (D.isWitnessTree_node_iff S v dir newCh).mpr
        ⟨hnewCh_ne, fun p hp ↦ ?_, by rw [hmf, hsum1], by rw [hms, hcombo], fun p hp q hqd ↦ ?_,
          fun p hp ↦ ?_⟩,
        (D.isImmediateGridded_cons_node_iff G dir l₂' v dir newCh).mpr
          ⟨fun q hq ↦ hall q fun hm ↦ hq ((hp.cons dir).subset hm), rfl, ?_, fun p hp ↦ ?_⟩⟩
      · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hp
        exact hpos (children.get r) (List.get_mem children r)
      · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hp
        dsimp only; rw [hTr_val r]; exact hproj (children.get r) (List.get_mem children r) q hqd
      · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hp; exact hTr_wit r
      · rw [D.isNodeImmediate_iff_mem] at himm0 ⊢; rwa [hmp]
      · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hp; exact hTr_imm r
  | @swap q p rest =>
    intro T hwit himm
    have hpq : p ≠ q := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    exact exists_immediateGridded_swap_head D hdim hG hSG hpq hwit himm
  | @trans _ _ _ hp₁₂ _ ih₁₂ ih₂₃ =>
    intro T hwit himm
    obtain ⟨T₁, hv₁, hw₁, hi₁⟩ := ih₁₂ hnd hwit himm
    obtain ⟨T₂, hv₂, hw₂, hi₂⟩ := ih₂₃ (hp₁₂.nodup_iff.mp hnd) hw₁ hi₁
    exact ⟨T₂, hv₂.trans hv₁, hw₂, hi₂⟩

/-- **Swap Lemma** (general grid `List.Perm` form): if every coordinate summand $W_i$ has dimension
$1$, $v$ admits a $(\Pi, \mathcal{G})$-gridded immediate witness tree relative to $S$, and $\Pi'$ is
any permutation of $\Pi$, then $v$ admits a $(\Pi', \mathcal{G})$-gridded immediate witness tree
relative to $S$. -/
theorem Decomp.exists_immediateGriddedWitnessTree_of_perm (D : Decomp V k)
    (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1)
    {G : Fin k → Set V} (hG : ∀ i, (G i).Finite ∧ G i ⊆ D.W i)
    {S : Set V} (hSG : D.projTotal '' S ⊆ D.gridSet G)
    {order order' : List (Fin k)} (hperm : order'.Perm order)
    {T : WitnessTree V k} {v : V} (hT : D.IsImmediateGriddedWitnessTreeFor G order S T v) :
    ∃ T' : WitnessTree V k, D.IsImmediateGriddedWitnessTreeFor G order' S T' v := by
  classical
  obtain ⟨⟨⟨hTval, hTwit⟩, hnd, hset, -⟩, himm⟩ :=
    (D.isImmediateGriddedWitnessTreeFor_iff G order S T v).mp hT
  obtain ⟨T', hT'val, hT'wit, hT'imm⟩ :=
    exists_immediateGridded_of_perm_aux D hdim hG hSG hperm.symm hnd hTwit himm
  have hset' : order'.toFinset = order.toFinset := by ext x; simp [hperm.mem_iff]
  refine ⟨T', (D.isImmediateGriddedWitnessTreeFor_iff G order' S T' v).mpr
    ⟨⟨⟨hT'val.trans hTval, hT'wit⟩, hperm.nodup_iff.mpr hnd, hset'.trans hset,
      hT'imm.isGridded⟩, hT'imm⟩⟩

/-- **Swap Lemma** specialized to `D.projGrid S` for a finite seed set $S \subseteq V$. -/
theorem Decomp.exists_immediateGridded_projGrid_of_perm (D : Decomp V k)
    (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1) {S : Set V} (hS : S.Finite)
    {order order' : List (Fin k)} (hperm : order'.Perm order) {T : WitnessTree V k} {v : V}
    (hT : D.IsImmediateGriddedWitnessTreeFor (D.projGrid S) order S T v) :
    ∃ T' : WitnessTree V k,
      D.IsImmediateGriddedWitnessTreeFor (D.projGrid S) order' S T' v :=
  D.exists_immediateGriddedWitnessTree_of_perm hdim
    (fun i ↦ ⟨D.finite_projGrid hS i, D.projGrid_subset_W S i⟩)
    (D.image_projTotal_subset_gridSet_projGrid S) hperm hT

/-- **Swap Lemma** (`Equiv.Perm` action form): permuting the indices of $\Pi = (i_1, \dots, i_\ell)$
by any $\sigma \in \mathfrak{S}_\ell$ preserves existence of a $(\Pi, \mathcal{G})$-gridded
immediate witness tree on `D.projGrid S`. -/
theorem Decomp.exists_immediateGriddedWitnessTree_of_equivPerm (D : Decomp V k)
    (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1) {S : Set V} (hS : S.Finite)
    {order : List (Fin k)} (σ : Equiv.Perm (Fin order.length)) {T : WitnessTree V k} {v : V}
    (hT : D.IsImmediateGriddedWitnessTreeFor (D.projGrid S) order S T v) :
    ∃ T' : WitnessTree V k,
      D.IsImmediateGriddedWitnessTreeFor (D.projGrid S)
        (List.ofFn (fun j : Fin order.length ↦ order.get (σ j))) S T' v := by
  have hperm : (List.ofFn (fun j : Fin order.length ↦ order.get (σ j))).Perm order := by
    have hmap : List.ofFn (fun j : Fin order.length ↦ order.get (σ j)) =
        ((List.finRange order.length).map σ).map order.get := by
      rw [List.map_map]; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    have hfin_perm : ((List.finRange order.length).map σ).Perm (List.finRange order.length) :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective)
        (List.nodup_finRange _)).mpr fun j ↦ by
          simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
          exact ⟨σ.symm j, σ.apply_symm_apply j⟩
    have hget : (List.finRange order.length).map order.get = order :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    rw [hmap]; conv_rhs => rw [← hget]
    exact hfin_perm.map order.get
  exact D.exists_immediateGridded_projGrid_of_perm hdim hS hperm hT

end PermuteImmediateTrees

/-! ### 3. Existence of Immediate Gridded Witness Trees and Sufficiently Fine Grids -/

section ExistenceOfGrid

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- Every point $v \in G_\Lambda^{(\infty)}(S)$ of a finite seed set $S \subseteq V$ admits a
$(\Pi, \mathcal{G})$-gridded immediate witness tree on the projection grid
$\mathcal{G} = (\pi_i(S))_{i=1}^k$ for every duplicate-free ordering $\Pi$ of the non-grid
coordinates $\mathcal{I}_{\mathcal{G}}(v)$ when $\dim_{\mathbb{R}} W_i = 1$ for all $i$. -/
theorem Decomp.exists_immediateGriddedWitnessTree [FiniteDimensional ℝ V]
    (D : Decomp V k) (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1)
    {S : Set V} (hS : S.Finite) {v : V} (hv : v ∈ hull D.admissibleDirs S)
    (order : List (Fin k)) (hnd : order.Nodup)
    (hset : order.toFinset = D.nonGridCoords (D.projGrid S) v) :
    ∃ T : WitnessTree V k,
      D.IsImmediateGriddedWitnessTreeFor (D.projGrid S) order S T v := by
  classical
  set G := D.projGrid S
  have hG : ∀ i, (G i).Finite ∧ G i ⊆ D.W i := fun i ↦
    ⟨D.finite_projGrid hS i, D.projGrid_subset_W S i⟩
  obtain ⟨T₀, hT₀⟩ := mem_hull_iff_exists_witnessTree.mp hv
  suffices hmain : ∀ (n : ℕ) (T : WitnessTree V k), T.height ≤ n →
      ∀ (u : V), D.IsWitnessTreeFor S T u →
      ∀ (ord : List (Fin k)), ord.Nodup → ord.toFinset = D.nonGridCoords G u →
        ∃ T' : WitnessTree V k, D.IsImmediateGriddedWitnessTreeFor G ord S T' u from
    hmain T₀.height T₀ le_rfl v hT₀ order hnd hset
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hht u hTu ord hord_nd hord_set
    obtain ⟨hTval, hTwit⟩ := (D.isWitnessTreeFor_iff S T u).mp hTu
    cases T with
    | leaf x =>
      rw [WitnessTree.val_leaf] at hTval; subst x
      have huS : u ∈ S := (D.isWitnessTree_leaf_iff S u).mp hTwit
      have hcoords_emp : D.nonGridCoords G u = ∅ := by
        ext i; simp only [D.mem_nonGridCoords_iff, Finset.notMem_empty, iff_false, not_not, G,
          D.projGrid_apply]
        exact Set.mem_image_of_mem _ huS
      have hord_nil : ord = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi ↦
        Finset.notMem_empty i (hord_set.trans hcoords_emp ▸ List.mem_toFinset.mpr hi)
      subst hord_nil
      have hall : D.AllInGrid G [] u := fun i _ ↦ by
        dsimp only [G]; rw [D.projGrid_apply]; exact Set.mem_image_of_mem _ huS
      exact ⟨.leaf u, (D.isImmediateGriddedWitnessTreeFor_iff G [] S (.leaf u) u).mpr
        ⟨⟨⟨rfl, hTwit⟩, List.nodup_nil, hord_set, (D.isGridded_nil_leaf_iff G u).mpr hall⟩,
          (D.isImmediateGridded_nil_iff G _).mpr ((D.isGridded_nil_leaf_iff G u).mpr hall)⟩⟩
    | node x dir children =>
      rw [WitnessTree.val_node] at hTval; subst x
      obtain ⟨hch_ne, hch_pos, hch_sum1, hch_combo, hch_proj, hch_wit⟩ :=
        (D.isWitnessTree_node_iff S u dir children).mp hTwit
      have hchild_ih : ∀ (p : ℝ × WitnessTree V k), p ∈ children →
          ∀ (ord' : List (Fin k)), ord'.Nodup → ord'.toFinset = D.nonGridCoords G p.2.val →
            ∃ Tp : WitnessTree V k, D.IsImmediateGriddedWitnessTreeFor G ord' S Tp p.2.val :=
        fun p hp ord' hnd' hset' ↦ ih p.2.height ((WitnessTree.child_height_lt hp).trans_le hht)
          p.2 le_rfl p.2.val ⟨rfl, hch_wit p hp⟩ ord' hnd' hset'
      by_cases hdir_in : dir ∈ D.nonGridCoords G u
      · let rest := ord.erase dir
        have hperm_ord : ord.Perm (dir :: rest) :=
          List.perm_cons_erase (List.mem_toFinset.mp (hord_set.symm ▸ hdir_in))
        have hnd_dr : (dir :: rest).Nodup := hperm_ord.nodup_iff.mp hord_nd
        have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd_dr).2
        have hset_dr : (dir :: rest).toFinset = D.nonGridCoords G u := by
          have hp_eq : (dir :: rest).toFinset = ord.toFinset := by
            ext q; simp only [List.mem_toFinset]; exact hperm_ord.symm.mem_iff
          exact hp_eq.trans hord_set
        have hset_rest : rest.toFinset = (D.nonGridCoords G u).erase dir := by
          ext q; simp only [List.mem_toFinset, Finset.mem_erase, ← hset_dr, List.mem_cons]
          exact ⟨fun hq ↦ ⟨fun h ↦ (List.nodup_cons.mp hnd_dr).1 (h ▸ hq), Or.inr hq⟩,
            fun ⟨hne, hq⟩ ↦ hq.resolve_left hne⟩
        let M := Fin children.length
        have hchild_flat (m : M) : ∃ flatM : List (ℝ × WitnessTree V k), flatM ≠ [] ∧
            (∀ c ∈ flatM, 0 < c.1 ∧ D.IsWitnessTree S c.2 ∧ D.IsImmediateGridded G rest c.2 ∧
              ∀ q ≠ dir, D.projW q c.2.val = D.projW q u) ∧
            (flatM.map Prod.fst).sum = (children.get m).1 ∧
            (flatM.map (fun c ↦ c.1 • c.2.val)).sum =
              (children.get m).1 • (children.get m).2.val := by
          let pm := children.get m; have hpm_mem := List.get_mem children m
          by_cases hm_dir : dir ∈ D.nonGridCoords G pm.2.val
          · have hm_set : (dir :: rest).toFinset = D.nonGridCoords G pm.2.val := by
              ext q; by_cases hqd : q = dir
              · subst hqd; simp [hm_dir]
              · simp only [hset_dr, D.mem_nonGridCoords_iff]; rw [hch_proj pm hpm_mem q hqd]
            obtain ⟨Tm, hTm⟩ := hchild_ih pm hpm_mem _ hnd_dr hm_set
            obtain ⟨⟨⟨hTm_val, hTm_wit⟩, -, -, -⟩, hTm_imm⟩ :=
              (D.isImmediateGriddedWitnessTreeFor_iff G (dir :: rest) S Tm pm.2.val).mp hTm
            cases Tm with
            | leaf w =>
              exact False.elim ((D.isImmediateGridded_cons_leaf_iff G dir rest w).mp hTm_imm)
            | node w d0 chm =>
              rw [WitnessTree.val_node] at hTm_val; subst w
              obtain ⟨-, rfl, -, hchm_imm⟩ :=
                (D.isImmediateGridded_cons_node_iff G dir rest pm.2.val d0 chm).mp hTm_imm
              obtain ⟨hc_ne, hc_pos, hc_s1, hc_cv, hc_pr, hc_wit⟩ :=
                (D.isWitnessTree_node_iff S pm.2.val d0 chm).mp hTm_wit
              have hsc := scale_children_sums pm.1 hc_s1 hc_cv
              refine ⟨chm.map (fun c ↦ (pm.1 * c.1, c.2)), by simpa using hc_ne, fun c' hc' ↦ ?_,
                hsc.1, hsc.2⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
              refine ⟨mul_pos (hch_pos pm hpm_mem) (hc_pos c hc), hc_wit c hc, hchm_imm c hc,
                fun q hqd ↦ by rw [hc_pr c hc q hqd, hch_proj pm hpm_mem q hqd]⟩
          · have hm_set : rest.toFinset = D.nonGridCoords G pm.2.val := by
              rw [hset_rest]; ext q; by_cases hqd : q = dir
              · subst hqd; simp [hm_dir]
              · simp only [Finset.mem_erase, ne_eq, hqd, not_false_eq_true, true_and,
                  D.mem_nonGridCoords_iff]; rw [hch_proj pm hpm_mem q hqd]
            obtain ⟨Tm, hTm⟩ := hchild_ih pm hpm_mem rest hnd_rest hm_set
            obtain ⟨⟨⟨hTm_val, hTm_wit⟩, -, -, -⟩, hTm_imm⟩ :=
              (D.isImmediateGriddedWitnessTreeFor_iff G rest S Tm pm.2.val).mp hTm
            refine ⟨[(pm.1, Tm)], List.cons_ne_nil _ _, fun c hc ↦ ?_, by simp [pm],
              by simp [pm, hTm_val]⟩
            rw [List.mem_singleton] at hc; subst hc
            exact ⟨hch_pos pm hpm_mem, hTm_wit, hTm_imm, fun q hqd ↦ by
              rw [hTm_val, hch_proj pm hpm_mem q hqd]⟩
        choose flatOf hflat using hchild_flat
        let mList : List M := Finset.univ.toList; let newCh := mList.flatMap flatOf
        have hnewCh_ne : newCh ≠ [] := fun hemp ↦ by
          let m₀ : M := ⟨0, List.length_pos_of_ne_nil hch_ne⟩
          obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil _ (hflat m₀).1
          have hmem : c₀ ∈ newCh := List.mem_flatMap.mpr
            ⟨m₀, Finset.mem_toList.mpr (Finset.mem_univ m₀), hc₀⟩
          rw [hemp] at hmem; cases hmem
        let Tpre : WitnessTree V k := .node u dir newCh
        have hTpre_wit : D.IsWitnessTree S Tpre := by
          rw [D.isWitnessTree_node_iff]
          refine ⟨hnewCh_ne, fun c hc ↦ ?_, ?_, ?_, fun c hc q hqd ↦ ?_, fun c hc ↦ ?_⟩
          · obtain ⟨m, -, hcm⟩ := List.mem_flatMap.mp hc; exact ((hflat m).2.1 c hcm).1
          · rw [List.map_flatMap, list_sum_flatMap,
              congrArg List.sum (List.map_congr_left fun m _ ↦ (hflat m).2.2.1),
              Finset.sum_map_toList, ← list_sum_fst_eq_finset, hch_sum1]
          · rw [List.map_flatMap, list_sum_flatMap,
              congrArg List.sum (List.map_congr_left fun m _ ↦ (hflat m).2.2.2),
              Finset.sum_map_toList, ← list_sum_smul_val_eq_finset, hch_combo]
          · obtain ⟨m, -, hcm⟩ := List.mem_flatMap.mp hc; exact ((hflat m).2.1 c hcm).2.2.2 q hqd
          · obtain ⟨m, -, hcm⟩ := List.mem_flatMap.mp hc; exact ((hflat m).2.1 c hcm).2.1
        have hTpre_grid : D.IsGridded G (dir :: rest) Tpre := by
          rw [D.isGridded_cons_node_iff]
          refine ⟨fun q hq ↦ ?_, rfl, fun c hc ↦ ?_⟩
          · by_contra hnot
            exact hq (List.mem_toFinset.mp (hset_dr.symm ▸ D.mem_nonGridCoords_iff.mpr hnot))
          · obtain ⟨m, -, hcm⟩ := List.mem_flatMap.mp hc
            exact (((hflat m).2.1 c hcm).2.2.1).isGridded
        obtain ⟨Tdr, hTdr⟩ := D.exists_immediateGridded_projGrid_of_lower_immediate hdim hS
          ⟨⟨rfl, hTpre_wit⟩, hnd_dr, hset_dr, hTpre_grid⟩ fun d hdpos hd N hN ↦ by
            cases d with
            | zero => omega
            | succ d' =>
              obtain ⟨c, hc, hNc⟩ := List.mem_flatMap.mp hN
              obtain ⟨m, -, hcm⟩ := List.mem_flatMap.mp hc
              exact ((D.isImmediateGridded_iff_nodesAtDepth G rest c.2).mp
                ((hflat m).2.1 c hcm).2.2.1).2 d' (by simpa using hd) N hNc
        exact D.exists_immediateGridded_projGrid_of_perm hdim hS hperm_ord hTdr
      · have hu_dirG : D.projW dir u ∈ G dir := by
          by_contra hnot; exact hdir_in (D.mem_nonGridCoords_iff.mpr hnot)
        have hdir_not_ord : dir ∉ ord := fun hm ↦ hdir_in (hord_set ▸ List.mem_toFinset.mpr hm)
        let M := Fin children.length
        have hne_M : Nonempty M := ⟨⟨0, List.length_pos_of_ne_nil hch_ne⟩⟩
        let aWt (m : M) : ℝ := (children.get m).1
        have hu_sum : ∑ m : M, aWt m • (children.get m).2.val = u :=
          list_sum_smul_val_eq_finset.symm.trans hch_combo
        have hchild_tree (m : M) : ∃ Tm : WitnessTree V k,
            Tm.val = (children.get m).2.val ∧ D.IsWitnessTree S Tm ∧
            (D.IsImmediateGridded G ord Tm ∨ D.IsImmediateGridded G (ord ++ [dir]) Tm) := by
          let pm := children.get m; have hpm_mem := List.get_mem children m
          by_cases hm_dir : dir ∈ D.nonGridCoords G pm.2.val
          · have hnd_app : (ord ++ [dir]).Nodup := List.nodup_append.mpr
              ⟨hord_nd, List.nodup_singleton dir, fun q hq _ hqd h ↦
                hdir_not_ord ((List.mem_singleton.mp hqd ▸ h) ▸ hq)⟩
            have hm_set : (ord ++ [dir]).toFinset = D.nonGridCoords G pm.2.val := by
              ext q; rw [List.mem_toFinset, List.mem_append, List.mem_singleton,
                ← List.mem_toFinset, hord_set]
              by_cases hqd : q = dir
              · subst hqd; simp [hm_dir]
              · simp only [hqd, or_false, D.mem_nonGridCoords_iff]; rw [hch_proj pm hpm_mem q hqd]
            obtain ⟨Tm, hTm⟩ := hchild_ih pm hpm_mem (ord ++ [dir]) hnd_app hm_set
            obtain ⟨⟨⟨hval, hwit⟩, -, -, -⟩, himm⟩ :=
              (D.isImmediateGriddedWitnessTreeFor_iff G (ord ++ [dir]) S Tm pm.2.val).mp hTm
            exact ⟨Tm, hval, hwit, Or.inr himm⟩
          · have hm_set : ord.toFinset = D.nonGridCoords G pm.2.val := by
              rw [hord_set]; ext q; by_cases hqd : q = dir
              · subst hqd; simp [hdir_in, hm_dir]
              · simp only [D.mem_nonGridCoords_iff]; rw [hch_proj pm hpm_mem q hqd]
            obtain ⟨Tm, hTm⟩ := hchild_ih pm hpm_mem ord hord_nd hm_set
            obtain ⟨⟨⟨hval, hwit⟩, -, -, -⟩, himm⟩ :=
              (D.isImmediateGriddedWitnessTreeFor_iff G ord S Tm pm.2.val).mp hTm
            exact ⟨Tm, hval, hwit, Or.inl himm⟩
        choose F hF_val hF_wit hF_imm using hchild_tree
        have havg_dir : ∑ m : M, aWt m • D.projW dir (F m).val ∈ G dir := by
          have heq : ∑ m : M, aWt m • D.projW dir (F m).val = D.projW dir u := calc
            ∑ m : M, aWt m • D.projW dir (F m).val
              = ∑ m : M, D.projW dir (aWt m • (children.get m).2.val) :=
                Finset.sum_congr rfl fun m _ ↦ by rw [hF_val m, map_smul]
            _ = D.projW dir u := by rw [← map_sum, hu_sum]
          rwa [heq]
        obtain ⟨T', hT'_val, hT'_wit, hT'_imm⟩ :=
          exists_syncAvgTree D hdim hG ord (List.nodup_cons.mpr ⟨hdir_not_ord, hord_nd⟩) F aWt
            (fun m ↦ hch_pos _ (List.get_mem _ m)) (list_sum_fst_eq_finset.symm.trans hch_sum1)
            hF_wit hF_imm
            (fun q hqd r s ↦ by
              rw [hF_val r, hF_val s, hch_proj _ (List.get_mem _ r) q hqd,
                hch_proj _ (List.get_mem _ s) q hqd])
            (fun q _ r ↦ by
              dsimp only [G]; rw [D.projGrid_apply]
              exact D.projW_mem_convexHull_image_of_isWitnessTree (hF_wit r) q) havg_dir
        have hT'_u : T'.val = u :=
          hT'_val.trans ((Finset.sum_congr rfl fun m _ ↦ by rw [hF_val m]).trans hu_sum)
        exact ⟨T', (D.isImmediateGriddedWitnessTreeFor_iff G ord S T' u).mpr
          ⟨⟨⟨hT'_u, hT'_wit⟩, hord_nd, hord_set, hT'_imm.isGridded⟩, hT'_imm⟩⟩

/-- When every coordinate summand $W_i$ has dimension $1$ and $S \subseteq V$ is finite, the
product projection grid $\mathcal{G} = \pi_1(S) \times \cdots \times \pi_k(S)$ is a sufficiently
fine grid for $S$. -/
theorem Decomp.isSufficientlyFineGrid_projGrid [FiniteDimensional ℝ V]
    (D : Decomp V k) (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1)
    {S : Set V} (hS : S.Finite) :
    D.IsSufficientlyFineGrid (D.projGrid S) S := by
  classical
  rw [D.isSufficientlyFineGrid_iff]
  refine ⟨fun i ↦ ⟨D.finite_projGrid hS i, D.projGrid_subset_W S i⟩,
    D.image_projTotal_subset_gridSet_projGrid S, fun v hv ↦ ?_⟩
  let order := (D.nonGridCoords (D.projGrid S) v).toList
  obtain ⟨T, hT⟩ := D.exists_immediateGriddedWitnessTree hdim hS hv order
    (Finset.nodup_toList _) (Finset.toList_toFinset _)
  exact (D.admitsGriddedWitnessTree_iff (D.projGrid S) S v).mpr
    ⟨order, T, ((D.isImmediateGriddedWitnessTreeFor_iff (D.projGrid S) order S T v).mp hT).1⟩

end ExistenceOfGrid

end Lamination
end Papers.arxiv_2608_07794
