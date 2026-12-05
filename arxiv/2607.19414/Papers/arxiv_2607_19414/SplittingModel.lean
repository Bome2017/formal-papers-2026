module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Gyenis, "Two questions of
   Kowalski-Słomczyńska", arXiv:2607.19414, https://arxiv.org/abs/2607.19414. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19414.VarietyMembership

/-!
# Splitting Quasi-Identity Model $\mathbf{A} \in \mathrm{Mod}(\mathbf{qb}_3)$ (Gyenis, Lemma 3)

Proof of Lemma 3 (`\label{lemma:3}`) and the membership $\mathbf{A} \in \mathsf{Pa}_3^-$ in
Zalán Gyenis, "Two questions of Kowalski–Słomczyńska" (`arXiv:2607.19414`): the eight-element
dual distributive $p$-algebra `GyenisAlgebra` satisfies the third splitting quasi-identity
`FirstOrder.Language.splittingQuasiIdentity 3` ($\mathbf{A} \in \mathrm{Mod}(\mathbf{qb}_3)$) and
therefore belongs to `FirstOrder.Language.paMinus 3`
($\mathbf{A} \in \mathsf{Pa}_3^- = \mathsf{Pa}_3 \cap \mathrm{Mod}(\mathbf{qb}_3)$).

Following the paper's proof directly under standard Lean axioms:
1. Every triple `{u, v, w}` of pairwise distinct maximal elements of `GyenisPoset` occurs as
   `Order.maxAbove t` for one of the four minimal elements `t_abc`, `t_abd`, `t_acd`, `t_bcd`
   (`GyenisPoset.exists_maxAbove_eq_triple`).
2. No surjective $\mathrm{pp}$-morphism `GyenisPoset →ₚₚ LeePoset 3` exists
   (`not_exists_surjective_ppMorphism_leePoset3`): any $\mathrm{pp}$-morphism maps the `4` maximal
   elements of `GyenisPoset` into the `3` maximal elements of `LeePoset 3`, identifying two
   distinct maximal elements `u ≠ v`; surjectivity onto maximal elements yields a third maximal
   element `w` with `f w ≠ f u`; then the minimal element `t` with `Order.maxAbove t = {u, v, w}`
   would satisfy `Order.maxAbove (f t) = {f u, f w}` of cardinality `2`, contradicting
   `LeePoset.card_maxAboveFinset_leePoset 3 (f t)` (`1` or `3`).
3. By Kowalski–Słomczyńska Lemma 2.3
   (`holds_splittingQuasiIdentity_iff_not_exists_surjective_ppMorphism`), `GyenisAlgebra`
   satisfies `splittingQuasiIdentity 3` (`gyenisAlgebra_holds_splittingQuasiIdentity3`), models
   `qbQuasivariety 3` (`gyenisAlgebra_models_qbQuasivariety3`), and—combined with
   `gyenisAlgebra_models_leeVariety3`—models `paMinus 3` (`gyenisAlgebra_models_paMinus3`).

## Main declarations

- `Papers.«arxiv-2607.19414».GyenisPoset.exists_maxAbove_eq_triple`
- `Papers.«arxiv-2607.19414».not_exists_surjective_ppMorphism_leePoset3`
- `Papers.«arxiv-2607.19414».gyenisAlgebra_holds_splittingQuasiIdentity3`
- `Papers.«arxiv-2607.19414».gyenisAlgebra_models_qbQuasivariety3`
- `Papers.«arxiv-2607.19414».gyenisAlgebra_models_paMinus3`

## Source correspondence

- `to-share.tex`, `\label{lemma:3}` and line 160
  (`arXiv:2607.19414`): `GyenisPoset.exists_maxAbove_eq_triple`,
  `not_exists_surjective_ppMorphism_leePoset3`, `gyenisAlgebra_holds_splittingQuasiIdentity3`,
  `gyenisAlgebra_models_qbQuasivariety3`, and `gyenisAlgebra_models_paMinus3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19414

open FirstOrder.Language
open ComplPseudocomplementedLattice (LeePoset PPMorphism)
open scoped ComplPseudocomplementedLattice

namespace GyenisPoset

private lemma triple_finset_eq {u v w : GyenisPoset}
    (hu : IsMax u) (hv : IsMax v) (hw : IsMax w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ({u, v, w} : Finset GyenisPoset) = {.a, .b, .c} ∨
      ({u, v, w} : Finset GyenisPoset) = {.a, .b, .d} ∨
      ({u, v, w} : Finset GyenisPoset) = {.a, .c, .d} ∨
      ({u, v, w} : Finset GyenisPoset) = {.b, .c, .d} := by
  rcases (isMax_iff u).mp hu with rfl | rfl | rfl | rfl <;>
    rcases (isMax_iff v).mp hv with rfl | rfl | rfl | rfl <;>
    rcases (isMax_iff w).mp hw with rfl | rfl | rfl | rfl <;>
    first | contradiction | decide

/-- For any three pairwise distinct maximal elements `u`, `v`, `w` of `GyenisPoset`, there exists
an element `t : GyenisPoset` whose set of maximal majorants `Order.maxAbove t` is `{u, v, w}`. -/
theorem exists_maxAbove_eq_triple {u v w : GyenisPoset}
    (hu : IsMax u) (hv : IsMax v) (hw : IsMax w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ t : GyenisPoset, Order.maxAbove t = {u, v, w} := by
  have hcoe : ∀ s : Finset GyenisPoset,
      ({u, v, w} : Finset GyenisPoset) = s →
        ({u, v, w} : Set GyenisPoset) = (s : Set GyenisPoset) := by
    intro s hs
    have h := congrArg (fun q : Finset GyenisPoset ↦ (q : Set GyenisPoset)) hs
    simpa only [Finset.coe_insert, Finset.coe_singleton] using h
  rcases triple_finset_eq hu hv hw huv huw hvw with habc | habd | hacd | hbcd
  · refine ⟨.t_abc, ?_⟩
    rw [← Order.coe_maxAboveFinset, maxAboveFinset_t_abc, (hcoe _ habc).symm]
  · refine ⟨.t_abd, ?_⟩
    rw [← Order.coe_maxAboveFinset, maxAboveFinset_t_abd, (hcoe _ habd).symm]
  · refine ⟨.t_acd, ?_⟩
    rw [← Order.coe_maxAboveFinset, maxAboveFinset_t_acd, (hcoe _ hacd).symm]
  · refine ⟨.t_bcd, ?_⟩
    rw [← Order.coe_maxAboveFinset, maxAboveFinset_t_bcd, (hcoe _ hbcd).symm]

end GyenisPoset

private lemma isMax_leePoset3_iff (w : LeePoset 3) :
    IsMax w ↔ w = .atom 0 ∨ w = .atom 1 ∨ w = .atom 2 := by
  cases w with
  | bot =>
    simp [LeePoset.not_isMax_bot (by decide : 1 ≤ 3)]
  | atom i =>
    fin_cases i <;> simp [LeePoset.isMax_atom]

private lemma maxFinset_leePoset3 :
    Order.maxFinset (LeePoset 3) = {.atom 0, .atom 1, .atom 2} := by
  ext w
  rw [Order.mem_maxFinset, isMax_leePoset3_iff]
  simp [Finset.mem_insert, Finset.mem_singleton]

private lemma card_maxFinset_leePoset3 :
    (Order.maxFinset (LeePoset 3)).card = 3 := by
  rw [maxFinset_leePoset3]
  decide

private lemma exists_ne_isMax_map_eq (f : GyenisPoset →ₚₚ LeePoset 3) :
    ∃ u v : GyenisPoset, IsMax u ∧ IsMax v ∧ u ≠ v ∧ f u = f v := by
  have hmaps : Set.MapsTo f (Order.maxFinset GyenisPoset) (Order.maxFinset (LeePoset 3)) := by
    intro x hx
    rw [Finset.mem_coe, Order.mem_maxFinset] at hx ⊢
    exact f.map_isMax hx
  have hlt : (Order.maxFinset (LeePoset 3)).card < (Order.maxFinset GyenisPoset).card := by
    rw [card_maxFinset_leePoset3, GyenisPoset.card_maxFinset]
    decide
  obtain ⟨u, hu, v, hv, huv, hfuv⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  exact ⟨u, v, Order.mem_maxFinset.mp hu, Order.mem_maxFinset.mp hv, huv, hfuv⟩

private lemma exists_isMax_leePoset3_ne (z : LeePoset 3) :
    ∃ y : LeePoset 3, IsMax y ∧ y ≠ z := by
  by_cases hz : z = .atom 0
  · subst hz
    exact ⟨.atom 1, LeePoset.isMax_atom 1, by decide⟩
  · exact ⟨.atom 0, LeePoset.isMax_atom 0, Ne.symm hz⟩

private lemma exists_isMax_map_eq_of_surjective {X Y : Type*} [Preorder X] [Preorder Y]
    {f : X →ₚₚ Y} (hf : Function.Surjective f) {y : Y} (hy : IsMax y) :
    ∃ w : X, IsMax w ∧ f w = y := by
  obtain ⟨x, rfl⟩ := hf y
  have hmem : f x ∈ f '' Order.maxAbove x := by
    rw [f.map_maxAbove]
    exact Order.mem_maxAbove_self_iff.mpr hy
  obtain ⟨w, hw, hfw⟩ := hmem
  exact ⟨w, (Order.mem_maxAbove_iff.mp hw).2, hfw⟩

/-- There is no surjective $\mathrm{pp}$-morphism from `GyenisPoset` onto `LeePoset 3`. -/
theorem not_exists_surjective_ppMorphism_leePoset3 :
    ¬ ∃ f : GyenisPoset →ₚₚ LeePoset 3, Function.Surjective f := by
  rintro ⟨f, hf⟩
  obtain ⟨u, v, hu, hv, huv, hfuv⟩ := exists_ne_isMax_map_eq f
  obtain ⟨y, hy, hy_ne⟩ := exists_isMax_leePoset3_ne (f u)
  obtain ⟨w, hw, hfw⟩ := exists_isMax_map_eq_of_surjective hf hy
  have hfw_ne : f u ≠ f w := fun h ↦ hy_ne (hfw.symm.trans h.symm)
  have huw : u ≠ w := fun h ↦ hfw_ne (congrArg f h)
  have hvw : v ≠ w := fun h ↦ hfw_ne (hfuv.trans (congrArg f h))
  obtain ⟨t, ht⟩ := GyenisPoset.exists_maxAbove_eq_triple hu hv hw huv huw hvw
  have hmax_ft : Order.maxAbove (f t) = {f u, f w} := by
    rw [← f.map_maxAbove t, ht, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      hfuv, Set.insert_idem]
  have hfin : Order.maxAboveFinset (f t) = {f u, f w} := by
    apply Finset.coe_inj.mp
    rw [Order.coe_maxAboveFinset, hmax_ft, Finset.coe_insert, Finset.coe_singleton]
  have hcard : (Order.maxAboveFinset (f t)).card = 2 := by
    rw [hfin, Finset.card_pair hfw_ne]
  rcases LeePoset.card_maxAboveFinset_leePoset 3 (f t) with h1 | h3 <;> omega

/-- The dual distributive $p$-algebra `GyenisAlgebra` satisfies the third splitting
quasi-identity `FirstOrder.Language.splittingQuasiIdentity 3`
($\mathbf{A} \models \mathbf{qb}_3$). -/
theorem gyenisAlgebra_holds_splittingQuasiIdentity3 :
    (FirstOrder.Language.splittingQuasiIdentity 3).Holds GyenisAlgebra :=
  (holds_splittingQuasiIdentity_iff_not_exists_surjective_ppMorphism
    (X := GyenisPoset) (by decide : 1 ≤ 3)).mpr not_exists_surjective_ppMorphism_leePoset3

/-- The dual distributive $p$-algebra `GyenisAlgebra` belongs to the quasivariety
`FirstOrder.Language.qbQuasivariety 3` ($\mathbf{A} \in \mathrm{Mod}(\mathbf{qb}_3)$). -/
theorem gyenisAlgebra_models_qbQuasivariety3 :
    (FirstOrder.Language.qbQuasivariety 3).Models GyenisAlgebra :=
  (FirstOrder.Language.models_qbQuasivariety_iff 3 GyenisAlgebra).mpr
    gyenisAlgebra_holds_splittingQuasiIdentity3

/-- The dual distributive $p$-algebra `GyenisAlgebra` belongs to the quasivariety
`FirstOrder.Language.paMinus 3`
($\mathbf{A} \in \mathsf{Pa}_3^- = \mathsf{Pa}_3 \cap \mathrm{Mod}(\mathbf{qb}_3)$). -/
theorem gyenisAlgebra_models_paMinus3 :
    (FirstOrder.Language.paMinus 3).Models GyenisAlgebra :=
  (FirstOrder.Language.models_paMinus_iff 3 GyenisAlgebra).mpr
    ⟨gyenisAlgebra_models_leeVariety3, gyenisAlgebra_holds_splittingQuasiIdentity3⟩

end Papers.arxiv_2607_19414
