module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2609_40291.MuruaBootstrap
public import Papers.arxiv_2609_40291.MuruaChainAndStar
public import Papers.arxiv_2609_40291.MuruaTreeCoefficients
public import Papers.arxiv_2609_40291.TreeContraction
public import Papers.arxiv_2609_40291.TreePosets

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_40291.ConvolutionLogarithm
import Papers.arxiv_2609_40291.EulerianProjector
import Papers.arxiv_2609_40291.FriedrichsCriterion
import Papers.arxiv_2609_40291.LoopMuruaAndMagicIdentity
import Papers.arxiv_2609_40291.MuruaTreeCoefficientsBase
import Papers.arxiv_2609_40291.SolomonIdempotent
import Papers.arxiv_2609_40291.WordAlgebra

/-!
# Edge-Contraction Rule and Wilson-Web Poset Bridge for Tree Murua Coefficients

This module formalizes the edge-contraction rule, global reversal invariance, and Wilson-line web
poset bridge from Sections 5.6 and 5.7 of `arXiv:2609.40291v1`, proved under standard Lean axioms:

- **Single-vertex normalization and edge-contraction rule (`Sec 5.6`, `eq:edgecontraction`)**:
  `treeMurua_one`, `treeMurua_contraction_rule`, `isTreeMuruaSystem_treeMurua`, and global arrow
  reversal invariance `treeMurua_reverseOrientation_treeMurua` via `MuruaBootstrap`.
- **Wilson-line web poset functional bridge (`Sec 5.7`, `eq:murua-web-comparison`)**:
  `posetEulerianFunctional_graphPoset_eq_treeMurua` and `posetEulerianFunctional_tree_eq_treeMurua`.

## Main declarations

- `Papers.«arxiv-2609.40291».treeMurua_one`,
  `Papers.«arxiv-2609.40291».treeMurua_contraction_rule`,
  `Papers.«arxiv-2609.40291».isTreeMuruaSystem_treeMurua`,
  `Papers.«arxiv-2609.40291».treeMurua_reverseOrientation_treeMurua`.
- `Papers.«arxiv-2609.40291».posetEulerianFunctional_graphPoset_eq_treeMurua`,
  `Papers.«arxiv-2609.40291».posetEulerianFunctional_tree_eq_treeMurua`.

## Source correspondence

- `arXiv:2609.40291v1`, Section 5.6 (`eq:edgecontraction`, reversal invariance) and Section 5.7
  (`eq:murua-web-comparison`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open scoped BigOperators

/-! ### Edge-contraction rule for `treeMurua` (`Sec 5.6`, `eq:edgecontraction`) -/

/-- On any `1`-vertex oriented graph, `treeMurua g = 1`. -/
@[simp]
theorem treeMurua_one (g : OrientedMultigraph 1) : treeMurua g = 1 := by
  have h1 : (1 : Equiv.Perm (Fin 1)) ∈ linearExtensionFinset g := by
    rw [mem_linearExtensionFinset, isGraphLinearExtension_iff]
    intro i j hij
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    exact absurd hij (OrientedMultigraph.not_hasArc_self g 0)
  have hle : linearExtensionFinset g = {1} := by
    ext ρ
    rw [Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim ρ 1, fun h ↦ h ▸ h1⟩
  rw [treeMurua_eq_sum_eulerianWeight_of_id le_rfl h1, hle, Finset.sum_singleton,
    Equiv.Perm.descentCount_perm_one, eulerianWeight_def]
  norm_num

private lemma lift_wordBasis_ofList' {R A B : Type*} [CommRing R] (f : B → FreeAlgebra R A) :
    ∀ L : List B, FreeAlgebra.lift R f (wordBasis R (FreeMonoid.ofList L)) = (L.map f).prod
  | [] => by
    have h1 : (FreeMonoid.ofList ([] : List B) : FreeMonoid B) = 1 := rfl
    simp [h1]
  | b :: bs => by
    have h1 : FreeMonoid.ofList (b :: bs) = FreeMonoid.of b * FreeMonoid.ofList bs := rfl
    rw [h1, wordBasis_mul, wordBasis_of, map_mul, FreeAlgebra.lift_ι_apply,
      lift_wordBasis_ofList' f bs, List.map_cons, List.prod_cons]

private lemma wordBasis_ofList_eq_prod' {R A : Type*} [CommRing R] :
    ∀ L : List A, wordBasis R (FreeMonoid.ofList L) = (L.map (FreeAlgebra.ι R)).prod
  | [] => by
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    simp [h1]
  | a :: as => by
    have h1 : FreeMonoid.ofList (a :: as) = FreeMonoid.of a * FreeMonoid.ofList as := rfl
    rw [h1, wordBasis_mul, wordBasis_of, wordBasis_ofList_eq_prod' as,
      List.map_cons, List.prod_cons]

private lemma list_ofFn_split' {α : Type*} {m : ℕ} (g : Fin m → α) (p : Fin m) :
    List.ofFn g =
      (List.ofFn fun i : Fin p.1 ↦ g ⟨i.1, by omega⟩) ++
        g p :: (List.ofFn fun i : Fin (m - 1 - p.1) ↦ g ⟨p.1 + 1 + i.1, by omega⟩) := by
  have hp := p.isLt
  refine List.ext_getElem (by simp; omega) fun k hk _ ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.getElem_cons, List.length_ofFn]
  by_cases hkp : k < p.1
  · simp [hkp]
  · rw [dite_eq_right hkp]
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hkp) with rfl | hpk
    · simp
    · have hnz : k - p.1 ≠ 0 := by omega
      simp only [hnz, dite_false]
      congr 1; ext; dsimp only; omega

private lemma list_ofFn_split2' {α : Type*} {m : ℕ} (g : Fin (m + 1) → α) {p : Fin m} :
    List.ofFn g =
      (List.ofFn fun i : Fin p.1 ↦ g ⟨i.1, by omega⟩) ++
        g p.castSucc :: g p.succ ::
          (List.ofFn fun i : Fin (m - 1 - p.1) ↦ g ⟨p.1 + 2 + i.1, by omega⟩) := by
  have hp := p.isLt
  refine List.ext_getElem (by simp; omega) fun k hk _ ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.getElem_cons, List.length_ofFn]
  by_cases hkp : k < p.1
  · simp [hkp]
  · rw [dite_eq_right hkp]
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hkp) with rfl | hpk
    · simp; rfl
    · have hnz : k - p.1 ≠ 0 := by omega
      simp only [hnz, dite_false]
      by_cases hkp1 : k = p.1 + 1
      · have hz1 : k - p.1 - 1 = 0 := by omega
        simp only [hz1, dite_true]
        congr 1; exact Fin.ext hkp1
      · have hnz1 : k - p.1 - 1 ≠ 0 := by omega
        simp only [hnz1, dite_false]
        congr 1; ext; dsimp only; omega

private lemma succAbove_contractMergedVertex' {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) :
    v.succAbove (contractMergedVertex u v huv) = u := by
  have hlt : (contractMergedVertex u v huv).castSucc < v := by
    rw [Fin.lt_def, contractMergedVertex_def]; exact huv
  rw [Fin.succAbove_of_castSucc_lt v _ hlt]
  ext; simp [contractMergedVertex_def]

private lemma contractVertexMap_u' {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) :
    contractVertexMap u v huv u = contractMergedVertex u v huv := by
  have hval : (contractVertexMap u v huv u : ℕ) = (contractMergedVertex u v huv : ℕ) := by
    rw [contractVertexMap_def, contractMergedVertex_def,
      dite_eq_right huv.ne, dite_eq_left huv]
  exact Fin.ext hval

private lemma contractVertexMap_v' {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) :
    contractVertexMap u v huv v = contractMergedVertex u v huv := by
  rw [contractVertexMap_def, dite_eq_left rfl]

private lemma contractVertexMap_succAbove' {n : ℕ} (u v : Fin (n + 1)) (huv : u < v)
    (a : Fin n) : contractVertexMap u v huv (v.succAbove a) = a := by
  have hne : v.succAbove a ≠ v := Fin.succAbove_ne v a
  by_cases hlt : a.castSucc < v
  · have hsv : v.succAbove a = a.castSucc := Fin.succAbove_of_castSucc_lt v a hlt
    have hne' : a.castSucc ≠ v := hsv ▸ hne
    rw [hsv]
    have hval : (contractVertexMap u v huv a.castSucc : ℕ) = a.1 := by
      rw [contractVertexMap_def, dite_eq_right hne', dite_eq_left hlt]
      simp
    exact Fin.ext hval
  · have hsv : v.succAbove a = a.succ := Fin.succAbove_of_le_castSucc v a (not_lt.mp hlt)
    have hne' : a.succ ≠ v := hsv ▸ hne
    have hnotlt : ¬ a.succ < v := by
      have : v ≤ a.castSucc := not_lt.mp hlt
      rw [Fin.lt_def, Fin.le_def] at *; simp at *; omega
    rw [hsv]
    have hval : (contractVertexMap u v huv a.succ : ℕ) = a.1 := by
      rw [contractVertexMap_def, dite_eq_right hne', dite_eq_right hnotlt]
      simp
    exact Fin.ext hval

private lemma contractVertexMap_eq_merged_iff' {n : ℕ} (u v : Fin (n + 1)) (huv : u < v)
    (x : Fin (n + 1)) :
    contractVertexMap u v huv x = contractMergedVertex u v huv ↔ x = u ∨ x = v := by
  by_cases hxv : x = v
  · subst hxv; simp [contractVertexMap_v']
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxv
    rw [contractVertexMap_succAbove']
    constructor
    · intro ha; subst ha; exact Or.inl (succAbove_contractMergedVertex' u v huv)
    · rintro (hu | hv)
      · exact Fin.succAbove_right_injective
          (hu.trans (succAbove_contractMergedVertex' u v huv).symm)
      · exact absurd hv hxv

private lemma contractVertexMap_eq_of_ne' {n : ℕ} (u v : Fin (n + 1)) (huv : u < v)
    (x : Fin (n + 1)) {a : Fin n} (ha : a ≠ contractMergedVertex u v huv) :
    contractVertexMap u v huv x = a ↔ x = v.succAbove a := by
  by_cases hxv : x = v
  · subst hxv
    rw [contractVertexMap_v']
    exact ⟨fun h ↦ absurd h.symm ha, fun h ↦ absurd h.symm (Fin.succAbove_ne x a)⟩
  · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hxv
    rw [contractVertexMap_succAbove']
    exact ⟨fun h ↦ congrArg v.succAbove h, fun h ↦ Fin.succAbove_right_injective h⟩

private lemma succAbove_lt_castSucc_iff {k : ℕ} (p q : Fin k) (hq : q ≠ p) :
    p.castSucc.succAbove q < p.castSucc ↔ q < p := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · rw [Fin.succAbove_castSucc_of_lt p q hlt]
    have hlt1 : q.castSucc < p.castSucc := by rw [Fin.lt_def] at hlt ⊢; exact hlt
    exact iff_of_true hlt1 hlt
  · rw [Fin.succAbove_castSucc_of_le p q hgt.le]
    have hnot1 : ¬ q.succ < p.castSucc := by rw [Fin.lt_def] at hgt ⊢; simp; omega
    exact iff_of_false hnot1 (not_lt.mpr hgt.le)

private lemma succAbove_lt_succ_iff {k : ℕ} (p q : Fin k) (hq : q ≠ p) :
    p.castSucc.succAbove q < p.succ ↔ q < p := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · rw [Fin.succAbove_castSucc_of_lt p q hlt]
    have hlt1 : q.castSucc < p.succ := by rw [Fin.lt_def] at hlt ⊢; simp; omega
    exact iff_of_true hlt1 hlt
  · rw [Fin.succAbove_castSucc_of_le p q hgt.le]
    have hnot1 : ¬ q.succ < p.succ := by rw [Fin.lt_def] at hgt ⊢; simp; omega
    exact iff_of_false hnot1 (not_lt.mpr hgt.le)

private lemma castSucc_lt_succAbove_iff {k : ℕ} (p q : Fin k) (hq : q ≠ p) :
    p.castSucc < p.castSucc.succAbove q ↔ p < q := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · rw [Fin.succAbove_castSucc_of_lt p q hlt]
    have hnot1 : ¬ p.castSucc < q.castSucc := by rw [Fin.lt_def] at hlt ⊢; simp; omega
    exact iff_of_false hnot1 (not_lt.mpr hlt.le)
  · rw [Fin.succAbove_castSucc_of_le p q hgt.le]
    have hlt1 : p.castSucc < q.succ := by rw [Fin.lt_def] at hgt ⊢; simp; omega
    exact iff_of_true hlt1 hgt

private lemma succ_lt_succAbove_iff {k : ℕ} (p q : Fin k) (hq : q ≠ p) :
    p.succ < p.castSucc.succAbove q ↔ p < q := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · rw [Fin.succAbove_castSucc_of_lt p q hlt]
    have hnot1 : ¬ p.succ < q.castSucc := by rw [Fin.lt_def] at hlt ⊢; simp; omega
    exact iff_of_false hnot1 (not_lt.mpr hlt.le)
  · rw [Fin.succAbove_castSucc_of_le p q hgt.le]
    have hlt1 : p.succ < q.succ := by rw [Fin.lt_def] at hgt ⊢; simp; omega
    exact iff_of_true hlt1 hgt

private lemma liftPerm_inv_lt_iff {m : ℕ} {u v : Fin (m + 2)} (huv : u < v)
    (τ : Equiv.Perm (Fin (m + 1))) (σ : Equiv.Perm (Fin (m + 2)))
    (huv_mem : (σ⁻¹ u = (τ⁻¹ (contractMergedVertex u v huv)).castSucc ∧
        σ⁻¹ v = (τ⁻¹ (contractMergedVertex u v huv)).succ) ∨
      (σ⁻¹ u = (τ⁻¹ (contractMergedVertex u v huv)).succ ∧
        σ⁻¹ v = (τ⁻¹ (contractMergedVertex u v huv)).castSucc))
    (hother : ∀ a ≠ contractMergedVertex u v huv,
      σ⁻¹ (v.succAbove a) =
        (τ⁻¹ (contractMergedVertex u v huv)).castSucc.succAbove (τ⁻¹ a))
    {x y : Fin (m + 2)}
    (hπ : contractVertexMap u v huv x ≠ contractVertexMap u v huv y) :
    σ⁻¹ x < σ⁻¹ y ↔ τ⁻¹ (contractVertexMap u v huv x) < τ⁻¹ (contractVertexMap u v huv y) := by
  let m₀ := contractMergedVertex u v huv
  let p := τ⁻¹ m₀
  have splitZ : ∀ z : Fin (m + 2),
      (contractVertexMap u v huv z = m₀ ∧ (σ⁻¹ z = p.castSucc ∨ σ⁻¹ z = p.succ)) ∨
        (∃ a ≠ m₀, contractVertexMap u v huv z = a ∧
          σ⁻¹ z = p.castSucc.succAbove (τ⁻¹ a)) := by
    intro z
    by_cases hzm : contractVertexMap u v huv z = m₀
    · refine Or.inl ⟨hzm, ?_⟩
      rcases (contractVertexMap_eq_merged_iff' u v huv z).mp hzm with rfl | rfl <;>
        rcases huv_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr h1
      · exact Or.inr h2
      · exact Or.inl h2
    · obtain ⟨a, ha_eq⟩ : ∃ a ≠ m₀, z = v.succAbove a := by
        by_cases hzv : z = v
        · rw [hzv, contractVertexMap_v' u v huv] at hzm
          exact absurd rfl hzm
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hzv
          have ham : a ≠ m₀ := fun h ↦
            hzm (by subst h; exact contractVertexMap_succAbove' u v huv _)
          exact ⟨a, ham, rfl⟩
      refine Or.inr ⟨a, ha_eq.1, ?_, ?_⟩
      · rw [ha_eq.2, contractVertexMap_succAbove']
      · rw [ha_eq.2]; exact hother a ha_eq.1
  rcases splitZ x with ⟨hxπ, hxs⟩ | ⟨a, ha, hxπ, hxs⟩ <;>
    rcases splitZ y with ⟨hyπ, hys⟩ | ⟨b, hb, hyπ, hys⟩
  · exact absurd (hxπ.trans hyπ.symm) hπ
  · have hqp : τ⁻¹ b ≠ p := fun h ↦ hb (τ⁻¹.injective h)
    rw [hxπ, hyπ]
    change _ ↔ p < τ⁻¹ b
    rw [hys]
    rcases hxs with hx0 | hx0 <;> rw [hx0]
    · exact castSucc_lt_succAbove_iff p (τ⁻¹ b) hqp
    · exact succ_lt_succAbove_iff p (τ⁻¹ b) hqp
  · have hqp : τ⁻¹ a ≠ p := fun h ↦ ha (τ⁻¹.injective h)
    rw [hxπ, hyπ, hxs]
    change _ ↔ τ⁻¹ a < p
    rcases hys with hy0 | hy0 <;> rw [hy0]
    · exact succAbove_lt_castSucc_iff p (τ⁻¹ a) hqp
    · exact succAbove_lt_succ_iff p (τ⁻¹ a) hqp
  · rw [hxπ, hyπ, hxs, hys]
    exact (Fin.strictMono_succAbove _).lt_iff_lt

private lemma treeMurua_contraction_rule_aux {m : ℕ} {G : UndirectedMultigraph (m + 2)}
    (hTree : G.toSimpleGraph.IsTree) (hSimple : ∀ i j, G.mult i j ≤ 1)
    {g : OrientedMultigraph (m + 2)} (hg : g ∈ orientationsOf G)
    {u v : Fin (m + 2)} (huv : u < v) (hmult : G.mult u v = 1) (hdir : g.dirMult u v = 1) :
    treeMurua g + treeMurua (flipEdge g u v) = treeMurua (contractEdge g u v huv) := by
  have hg_under : g.underlying = G :=
    ((OrientedMultigraph.isOrientationOf_iff g G).mp ((mem_orientationsOf_iff).mp hg)).1
  have hpur : ∀ i j, g.dirMult i j = 0 ∨ g.dirMult j i = 0 :=
    ((OrientedMultigraph.isOrientationOf_iff g G).mp ((mem_orientationsOf_iff).mp hg)).2
  have hdir_vu : g.dirMult v u = 0 := by rcases hpur u v with h | h <;> omega
  let g' := flipEdge g u v
  have hg' : g' ∈ orientationsOf G := flipEdge_mem_orientationsOf hg u v
  have hdir' : g'.dirMult v u = 1 := by simp [g', huv.ne, hdir]
  have hdir'_uv : g'.dirMult u v = 0 := by simp [g', huv.ne, hdir_vu]
  have hperm_inv (τ : Equiv.Perm (Fin (m + 1))) (a : Fin (m + 1)) : τ (τ⁻¹ a) = a :=
    τ.apply_symm_apply a
  let gc := contractEdge g u v huv
  have hTree_c : gc.underlying.toSimpleGraph.IsTree :=
    isTree_contractEdge hg_under hTree huv (by omega)
  have hpur_c := contractEdge_isPureOrientation_and_simple hg hTree hSimple huv (by omega)
  have hg_c_mem : gc ∈ orientationsOf gc.underlying := by
    rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff]
    exact ⟨rfl, (OrientedMultigraph.isPureOrientation_iff gc).mp hpur_c.1⟩
  have hAcyc_c : gc.IsAcyclic :=
    OrientedMultigraph.IsOrientationOf.isAcyclic ((mem_orientationsOf_iff).mp hg_c_mem)
      hTree_c.isAcyclic
  obtain ⟨γc, hγc⟩ := linearExtensionFinset_nonempty hAcyc_c
  let m₀ : Fin (m + 1) := contractMergedVertex u v huv
  let π := contractVertexMap u v huv
  let f : Fin (m + 1) → FreeAlgebra ℝ (Fin (m + 2)) := fun a ↦
    if a = m₀ then ⁅FreeAlgebra.ι ℝ u, FreeAlgebra.ι ℝ v⁆ else FreeAlgebra.ι ℝ (v.succAbove a)
  have hf_prim : ∀ a : Fin (m + 1), IsPrimitive (f a) := fun a ↦ by
    dsimp only [f]
    split_ifs
    · refine isPrimitive_of_mem_lieSpan ((lieSpan ℝ (Fin (m + 2))).lie_mem ?_ ?_)
      · rw [lieSpan_def]; exact LieSubalgebra.subset_lieSpan (Set.mem_range_self u)
      · rw [lieSpan_def]; exact LieSubalgebra.subset_lieSpan (Set.mem_range_self v)
    · exact (isPrimitive_iff _).mpr (shuffleCoprod_ι ℝ (Fin (m + 2)) _)
  have hf_eps : ∀ a : Fin (m + 1), wordEpsilon ℝ (Fin (m + 2)) (f a) = 0 := fun a ↦ by
    dsimp only [f]
    split_ifs
    · have hlie : ⁅FreeAlgebra.ι ℝ u, FreeAlgebra.ι ℝ v⁆ =
          FreeAlgebra.ι ℝ u * FreeAlgebra.ι ℝ v - FreeAlgebra.ι ℝ v * FreeAlgebra.ι ℝ u := rfl
      rw [hlie, map_sub, map_mul, map_mul, wordEpsilon_ι, wordEpsilon_ι, mul_zero, sub_self]
    · exact wordEpsilon_ι ℝ (Fin (m + 2)) _
  have hhole_bij (k : ℕ) (x : Fin (k + 1)) :
      Function.Bijective (fun o : Option (Fin k) ↦ Option.elim o x x.succAbove) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h ↦ ?_, by simp⟩
    rcases a with _ | i <;> rcases b with _ | j
    · rfl
    · exact absurd h.symm (Fin.succAbove_ne x j)
    · exact absurd h (Fin.succAbove_ne x i)
    · exact congrArg some (Fin.succAbove_right_injective h)
  let holeEquiv (k : ℕ) (x : Fin (k + 1)) : Option (Fin k) ≃ Fin (k + 1) :=
    Equiv.ofBijective _ (hhole_bij k x)
  have hhole_none (k : ℕ) (x : Fin (k + 1)) : (holeEquiv k x).symm x = none :=
    (holeEquiv k x).symm_apply_eq.mpr rfl
  have hhole_some (k : ℕ) (x : Fin (k + 1)) (q : Fin k) :
      (holeEquiv k x).symm (x.succAbove q) = some q :=
    (holeEquiv k x).symm_apply_eq.mpr rfl
  let valEquiv : Option (Fin (m + 1)) ≃ Fin (m + 2) :=
    (Equiv.swap none (some m₀)).trans (holeEquiv (m + 1) v)
  have hval_none : valEquiv none = u := by
    change holeEquiv (m + 1) v (Equiv.swap none (some m₀) none) = u
    rw [Equiv.swap_apply_left]
    exact succAbove_contractMergedVertex' u v huv
  have hval_m₀ : valEquiv (some m₀) = v := by
    change holeEquiv (m + 1) v (Equiv.swap none (some m₀) (some m₀)) = v
    rw [Equiv.swap_apply_right]
    rfl
  have hval_other (a : Fin (m + 1)) (ha : a ≠ m₀) : valEquiv (some a) = v.succAbove a := by
    change holeEquiv (m + 1) v (Equiv.swap none (some m₀) (some a)) = v.succAbove a
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using ha)]
    rfl
  let liftPermUv (τ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) :=
    let p := τ⁻¹ m₀
    (holeEquiv (m + 1) p.castSucc).symm.trans ((Equiv.optionCongr τ).trans valEquiv)
  let liftPermVu (τ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) :=
    liftPermUv τ * Equiv.swap (τ⁻¹ m₀).castSucc (τ⁻¹ m₀).succ
  have huv_0 (τ : Equiv.Perm (Fin (m + 1))) : liftPermUv τ (τ⁻¹ m₀).castSucc = u := by
    simp only [liftPermUv, Equiv.trans_apply, hhole_none, Equiv.optionCongr_apply, Option.map_none]
    exact hval_none
  have huv_1 (τ : Equiv.Perm (Fin (m + 1))) : liftPermUv τ (τ⁻¹ m₀).succ = v := by
    have hp : (τ⁻¹ m₀).succ = (τ⁻¹ m₀).castSucc.succAbove (τ⁻¹ m₀) :=
      (Fin.succAbove_castSucc_self (τ⁻¹ m₀)).symm
    simp only [liftPermUv, Equiv.trans_apply]
    rw [hp, hhole_some, Equiv.optionCongr_apply, Option.map_some, hperm_inv]
    exact hval_m₀
  have huv_sa (τ : Equiv.Perm (Fin (m + 1))) (q : Fin (m + 1)) (hq : q ≠ τ⁻¹ m₀) :
      liftPermUv τ ((τ⁻¹ m₀).castSucc.succAbove q) = v.succAbove (τ q) := by
    have hne : τ q ≠ m₀ := fun h ↦
      hq (τ.injective (h.trans (hperm_inv τ m₀).symm))
    simp only [liftPermUv, Equiv.trans_apply]
    rw [hhole_some, Equiv.optionCongr_apply, Option.map_some]
    exact hval_other (τ q) hne
  have hlift (τ : Equiv.Perm (Fin (m + 1))) :
      FreeAlgebra.lift ℝ f (wordOfPerm ℝ τ) =
        wordOfPerm ℝ (liftPermUv τ) - wordOfPerm ℝ (liftPermVu τ) := by
    let p : Fin (m + 1) := τ⁻¹ m₀
    let σ : Equiv.Perm (Fin (m + 2)) := liftPermUv τ
    let σ' : Equiv.Perm (Fin (m + 2)) := liftPermVu τ
    have hp0 : σ p.castSucc = u := huv_0 τ
    have hp1 : σ p.succ = v := huv_1 τ
    have hL : FreeAlgebra.lift ℝ f (wordOfPerm ℝ τ) =
        (List.ofFn fun i : Fin p.1 ↦ f (τ ⟨i.1, by omega⟩)).prod *
          (FreeAlgebra.ι ℝ u * FreeAlgebra.ι ℝ v - FreeAlgebra.ι ℝ v * FreeAlgebra.ι ℝ u) *
          (List.ofFn fun i : Fin (m + 1 - 1 - p.1) ↦ f (τ ⟨p.1 + 1 + i.1, by omega⟩)).prod := by
      rw [wordOfPerm_def, wordOfTuple_def, lift_wordBasis_ofList', List.map_ofFn,
        list_ofFn_split' (f ∘ τ) p, List.prod_append, List.prod_cons, Function.comp_apply,
        show τ p = m₀ from hperm_inv τ m₀]
      have hfm : f m₀ = FreeAlgebra.ι ℝ u * FreeAlgebra.ι ℝ v -
          FreeAlgebra.ι ℝ v * FreeAlgebra.ι ℝ u := by simp [f]; rfl
      rw [hfm, ← mul_assoc]
      dsimp only [Function.comp_apply]
    have hpref : (List.ofFn fun i : Fin p.1 ↦ f (τ ⟨i.1, by omega⟩)) =
        List.ofFn fun i : Fin p.1 ↦ FreeAlgebra.ι ℝ (σ ⟨i.1, by omega⟩) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hip : i < p.1 := by simpa using hi
      have hne_p : (⟨i, by omega⟩ : Fin (m + 1)) ≠ p := by
        intro h1; have hval := congr_arg Fin.val h1; dsimp only at hval; omega
      have hne : τ ⟨i, by omega⟩ ≠ m₀ := fun hτ ↦
        hne_p (τ.injective (hτ.trans (hperm_inv τ m₀).symm))
      simp only [List.getElem_ofFn, f, hne, ↓reduceIte]
      have hlt : (⟨i, by omega⟩ : Fin (m + 1)) < p := hip
      have hsa : p.castSucc.succAbove ⟨i, by omega⟩ = ⟨i, by omega⟩ :=
        Fin.succAbove_castSucc_of_lt p _ hlt
      rw [← huv_sa τ ⟨i, by omega⟩ hne_p, hsa]
    have hsuff : (List.ofFn fun i : Fin (m + 1 - 1 - p.1) ↦
          f (τ ⟨p.1 + 1 + i.1, by omega⟩)) =
        List.ofFn fun i : Fin (m + 1 - 1 - p.1) ↦
          FreeAlgebra.ι ℝ (σ ⟨p.1 + 2 + i.1, by omega⟩) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hi' : i < m + 1 - 1 - p.1 := by simpa using hi
      have hne_p : (⟨p.1 + 1 + i, by omega⟩ : Fin (m + 1)) ≠ p := by
        intro h1; have hval := congr_arg Fin.val h1; dsimp only at hval; omega
      have hne : τ ⟨p.1 + 1 + i, by omega⟩ ≠ m₀ := fun hτ ↦
        hne_p (τ.injective (hτ.trans (hperm_inv τ m₀).symm))
      simp only [List.getElem_ofFn, f, hne, ↓reduceIte]
      have hle : p ≤ ⟨p.1 + 1 + i, by omega⟩ := by simp [Fin.le_def]; omega
      have hsa : p.castSucc.succAbove ⟨p.1 + 1 + i, by omega⟩ = ⟨p.1 + 2 + i, by omega⟩ := by
        rw [Fin.succAbove_castSucc_of_le p _ hle]; ext; simp; omega
      rw [← huv_sa τ ⟨p.1 + 1 + i, by omega⟩ hne_p, hsa]
    have hσ_eq : wordOfPerm ℝ σ =
        (List.ofFn fun i : Fin p.1 ↦ FreeAlgebra.ι ℝ (σ ⟨i.1, by omega⟩)).prod *
          (FreeAlgebra.ι ℝ u * FreeAlgebra.ι ℝ v) *
          (List.ofFn fun i : Fin (m + 1 - 1 - p.1) ↦
            FreeAlgebra.ι ℝ (σ ⟨p.1 + 2 + i.1, by omega⟩)).prod := by
      rw [wordOfPerm_def, wordOfTuple_def, wordBasis_ofList_eq_prod', List.map_ofFn,
        list_ofFn_split2' (FreeAlgebra.ι ℝ ∘ σ) (p := p), List.prod_append, List.prod_cons,
        List.prod_cons, Function.comp_apply, Function.comp_apply, hp0, hp1]
      simp only [mul_assoc, Function.comp_apply]
    have hσ'_eq : wordOfPerm ℝ σ' =
        (List.ofFn fun i : Fin p.1 ↦ FreeAlgebra.ι ℝ (σ ⟨i.1, by omega⟩)).prod *
          (FreeAlgebra.ι ℝ v * FreeAlgebra.ι ℝ u) *
          (List.ofFn fun i : Fin (m + 1 - 1 - p.1) ↦
            FreeAlgebra.ι ℝ (σ ⟨p.1 + 2 + i.1, by omega⟩)).prod := by
      rw [wordOfPerm_def, wordOfTuple_def, wordBasis_ofList_eq_prod', List.map_ofFn,
        list_ofFn_split2' (FreeAlgebra.ι ℝ ∘ σ') (p := p), List.prod_append, List.prod_cons,
        List.prod_cons, Function.comp_apply, Function.comp_apply]
      have hp' : (List.ofFn fun i : Fin p.1 ↦ (FreeAlgebra.ι ℝ ∘ σ') ⟨i.1, by omega⟩) =
          List.ofFn fun i : Fin p.1 ↦ FreeAlgebra.ι ℝ (σ ⟨i.1, by omega⟩) := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        have hip : i < p.1 := by simpa using hi
        have hne0 : (⟨i, by omega⟩ : Fin (m + 2)) ≠ p.castSucc := by simp [Fin.ext_iff]; omega
        have hne1 : (⟨i, by omega⟩ : Fin (m + 2)) ≠ p.succ := by simp [Fin.ext_iff]; omega
        simp only [List.getElem_ofFn, Function.comp_apply, σ', liftPermVu, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      have hs' : (List.ofFn fun i : Fin (m + 1 - 1 - p.1) ↦
            (FreeAlgebra.ι ℝ ∘ σ') ⟨p.1 + 2 + i.1, by omega⟩) =
          List.ofFn fun i : Fin (m + 1 - 1 - p.1) ↦
            FreeAlgebra.ι ℝ (σ ⟨p.1 + 2 + i.1, by omega⟩) := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        have hi' : i < m + 1 - 1 - p.1 := by simpa using hi
        have hne0 : (⟨p.1 + 2 + i, by omega⟩ : Fin (m + 2)) ≠ p.castSucc := by
          simp [Fin.ext_iff]; omega
        have hne1 : (⟨p.1 + 2 + i, by omega⟩ : Fin (m + 2)) ≠ p.succ := by
          simp [Fin.ext_iff]; omega
        simp only [List.getElem_ofFn, Function.comp_apply, σ', liftPermVu, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      have hv0 : σ' p.castSucc = v := by
        change σ (Equiv.swap p.castSucc p.succ p.castSucc) = v
        rw [Equiv.swap_apply_left]; exact hp1
      have hv1 : σ' p.succ = u := by
        change σ (Equiv.swap p.castSucc p.succ p.succ) = u
        rw [Equiv.swap_apply_right]; exact hp0
      rw [hp', hs', hv0, hv1]; simp only [mul_assoc]
    rw [hL, hpref, hsuff, hσ_eq, hσ'_eq, mul_sub, sub_mul]
  have huv_inv_0 (τ : Equiv.Perm (Fin (m + 1))) : (liftPermUv τ)⁻¹ u = (τ⁻¹ m₀).castSucc :=
    (liftPermUv τ).symm_apply_eq.mpr (huv_0 τ).symm
  have huv_inv_1 (τ : Equiv.Perm (Fin (m + 1))) : (liftPermUv τ)⁻¹ v = (τ⁻¹ m₀).succ :=
    (liftPermUv τ).symm_apply_eq.mpr (huv_1 τ).symm
  have huv_inv_other (τ : Equiv.Perm (Fin (m + 1))) (a : Fin (m + 1)) (ha : a ≠ m₀) :
      (liftPermUv τ)⁻¹ (v.succAbove a) = (τ⁻¹ m₀).castSucc.succAbove (τ⁻¹ a) := by
    have hne : τ⁻¹ a ≠ τ⁻¹ m₀ := τ⁻¹.injective.ne ha
    refine (liftPermUv τ).symm_apply_eq.mpr ?_
    rw [huv_sa τ (τ⁻¹ a) hne, hperm_inv]
  have hvu_inv_0 (τ : Equiv.Perm (Fin (m + 1))) : (liftPermVu τ)⁻¹ u = (τ⁻¹ m₀).succ := by
    change (Equiv.swap (τ⁻¹ m₀).castSucc (τ⁻¹ m₀).succ * (liftPermUv τ)⁻¹) u = _
    rw [Equiv.Perm.mul_apply, huv_inv_0 τ, Equiv.swap_apply_left]
  have hvu_inv_1 (τ : Equiv.Perm (Fin (m + 1))) : (liftPermVu τ)⁻¹ v = (τ⁻¹ m₀).castSucc := by
    change (Equiv.swap (τ⁻¹ m₀).castSucc (τ⁻¹ m₀).succ * (liftPermUv τ)⁻¹) v = _
    rw [Equiv.Perm.mul_apply, huv_inv_1 τ, Equiv.swap_apply_right]
  have hvu_inv_other (τ : Equiv.Perm (Fin (m + 1))) (a : Fin (m + 1)) (ha : a ≠ m₀) :
      (liftPermVu τ)⁻¹ (v.succAbove a) = (τ⁻¹ m₀).castSucc.succAbove (τ⁻¹ a) := by
    have hne : τ⁻¹ a ≠ τ⁻¹ m₀ := τ⁻¹.injective.ne ha
    have hne0 : (τ⁻¹ m₀).castSucc.succAbove (τ⁻¹ a) ≠ (τ⁻¹ m₀).castSucc :=
      Fin.succAbove_ne _ _
    have hne1 : (τ⁻¹ m₀).castSucc.succAbove (τ⁻¹ a) ≠ (τ⁻¹ m₀).succ := fun h ↦ by
      rw [← Fin.succAbove_castSucc_self (τ⁻¹ m₀)] at h
      exact hne (Fin.succAbove_right_injective h)
    change (Equiv.swap (τ⁻¹ m₀).castSucc (τ⁻¹ m₀).succ * (liftPermUv τ)⁻¹) (v.succAbove a) = _
    rw [Equiv.Perm.mul_apply, huv_inv_other τ a ha, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  have hmem_uv (τ : Equiv.Perm (Fin (m + 1))) :
      liftPermUv τ ∈ linearExtensionFinset g ↔ τ ∈ linearExtensionFinset gc := by
    rw [mem_linearExtensionFinset, isGraphLinearExtension_iff,
      mem_linearExtensionFinset, isGraphLinearExtension_iff]
    constructor
    · intro h a b hab
      rw [OrientedMultigraph.hasArc_iff, contractEdge_dirMult] at hab
      by_cases hab_eq : a = b
      · simp [hab_eq] at hab
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hab_eq] at hab
        obtain ⟨x, hx, hxpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab.ne'
        obtain ⟨y, hy, hypos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hlt := h x y ((OrientedMultigraph.hasArc_iff g x y).mpr (Nat.pos_of_ne_zero hypos))
        have hπ : π x ≠ π y := fun hxy_eq ↦ hab_eq (hx.symm.trans (hxy_eq.trans hy))
        rw [← hx, ← hy]
        exact (liftPerm_inv_lt_iff huv τ (liftPermUv τ)
          (Or.inl ⟨huv_inv_0 τ, huv_inv_1 τ⟩) (huv_inv_other τ) hπ).mp hlt
    · intro h x y hxy
      rw [OrientedMultigraph.hasArc_iff] at hxy
      by_cases hpair : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [huv_inv_0 τ, huv_inv_1 τ]; exact Fin.castSucc_lt_succ
        · omega
      · have hπ : π x ≠ π y := by
          intro heq
          by_cases hxm : π x = m₀
          · rcases (contractVertexMap_eq_merged_iff' u v huv x).mp hxm with hxu | hxv <;>
              rcases (contractVertexMap_eq_merged_iff' u v huv y).mp (heq.symm.trans hxm) with
                hyu | hyv
            · rw [hxu, hyu, g.loopless u] at hxy; exact (Nat.lt_irrefl 0 hxy).elim
            · exact hpair (Or.inl ⟨hxu, hyv⟩)
            · exact hpair (Or.inr ⟨hxv, hyu⟩)
            · rw [hxv, hyv, g.loopless v] at hxy; exact (Nat.lt_irrefl 0 hxy).elim
          · have hx_eq := (contractVertexMap_eq_of_ne' u v huv x hxm).mp rfl
            have hy_eq := (contractVertexMap_eq_of_ne' u v huv y hxm).mp heq.symm
            rw [hx_eq, hy_eq, g.loopless _] at hxy
            exact (Nat.lt_irrefl 0 hxy).elim
        have harc : gc.hasArc (π x) (π y) := by
          rw [OrientedMultigraph.hasArc_iff, contractEdge_dirMult,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hπ]
          refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨x, by simp [π], ?_⟩
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨y, by simp [π], hxy⟩
        exact (liftPerm_inv_lt_iff huv τ (liftPermUv τ)
          (Or.inl ⟨huv_inv_0 τ, huv_inv_1 τ⟩) (huv_inv_other τ) hπ).mpr (h _ _ harc)
  have hnot_vu (τ : Equiv.Perm (Fin (m + 1))) : liftPermVu τ ∉ linearExtensionFinset g := by
    intro hmem
    have hlt := (isGraphLinearExtension_iff g _).mp ((mem_linearExtensionFinset g _).mp hmem) u v
      ((OrientedMultigraph.hasArc_iff g u v).mpr (by omega))
    rw [hvu_inv_0 τ, hvu_inv_1 τ] at hlt
    exact lt_asymm Fin.castSucc_lt_succ hlt
  have hmem_vu (τ : Equiv.Perm (Fin (m + 1))) :
      liftPermVu τ ∈ linearExtensionFinset g' ↔ τ ∈ linearExtensionFinset gc := by
    rw [mem_linearExtensionFinset, isGraphLinearExtension_iff,
      mem_linearExtensionFinset, isGraphLinearExtension_iff]
    constructor
    · intro h a b hab
      rw [OrientedMultigraph.hasArc_iff, contractEdge_dirMult] at hab
      by_cases hab_eq : a = b
      · simp [hab_eq] at hab
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hab_eq] at hab
        obtain ⟨x, hx, hxpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab.ne'
        obtain ⟨y, hy, hypos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hnot_pair : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
          rintro (⟨hxu, hyv⟩ | ⟨hxv, hyu⟩)
          · have hx0 : π x = m₀ := hxu ▸ contractVertexMap_u' u v huv
            have hy0 : π y = m₀ := hyv ▸ contractVertexMap_v' u v huv
            exact hab_eq (hx.symm.trans (hx0.trans (hy0.symm.trans hy)))
          · have hx0 : π x = m₀ := hxv ▸ contractVertexMap_v' u v huv
            have hy0 : π y = m₀ := hyu ▸ contractVertexMap_u' u v huv
            exact hab_eq (hx.symm.trans (hx0.trans (hy0.symm.trans hy)))
        have hpos' : 0 < g'.dirMult x y := by
          simpa [g', flipEdge_dirMult, hnot_pair] using Nat.pos_of_ne_zero hypos
        have hlt := h x y ((OrientedMultigraph.hasArc_iff g' x y).mpr hpos')
        have hπ : π x ≠ π y := fun hxy_eq ↦ hab_eq (hx.symm.trans (hxy_eq.trans hy))
        rw [← hx, ← hy]
        exact (liftPerm_inv_lt_iff huv τ (liftPermVu τ)
          (Or.inr ⟨hvu_inv_0 τ, hvu_inv_1 τ⟩) (hvu_inv_other τ) hπ).mp hlt
    · intro h x y hxy
      rw [OrientedMultigraph.hasArc_iff] at hxy
      by_cases hpair : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · omega
        · rw [hvu_inv_1 τ, hvu_inv_0 τ]; exact Fin.castSucc_lt_succ
      · have hxy_g : 0 < g.dirMult x y := by simpa [g', flipEdge_dirMult, hpair] using hxy
        have hπ : π x ≠ π y := by
          intro heq
          by_cases hxm : π x = m₀
          · rcases (contractVertexMap_eq_merged_iff' u v huv x).mp hxm with hxu | hxv <;>
              rcases (contractVertexMap_eq_merged_iff' u v huv y).mp (heq.symm.trans hxm) with
                hyu | hyv
            · rw [hxu, hyu, g.loopless u] at hxy_g; exact (Nat.lt_irrefl 0 hxy_g).elim
            · exact hpair (Or.inl ⟨hxu, hyv⟩)
            · exact hpair (Or.inr ⟨hxv, hyu⟩)
            · rw [hxv, hyv, g.loopless v] at hxy_g; exact (Nat.lt_irrefl 0 hxy_g).elim
          · have hx_eq := (contractVertexMap_eq_of_ne' u v huv x hxm).mp rfl
            have hy_eq := (contractVertexMap_eq_of_ne' u v huv y hxm).mp heq.symm
            rw [hx_eq, hy_eq, g.loopless _] at hxy_g
            exact (Nat.lt_irrefl 0 hxy_g).elim
        have harc : gc.hasArc (π x) (π y) := by
          rw [OrientedMultigraph.hasArc_iff, contractEdge_dirMult,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hπ]
          refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨x, by simp [π], ?_⟩
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨y, by simp [π], hxy_g⟩
        exact (liftPerm_inv_lt_iff huv τ (liftPermVu τ)
          (Or.inr ⟨hvu_inv_0 τ, hvu_inv_1 τ⟩) (hvu_inv_other τ) hπ).mpr (h _ _ harc)
  have heul_lift :
      FreeAlgebra.lift ℝ f (eulerianProj (wordOfPerm ℝ γc)) =
        eulerianProj (wordOfPerm ℝ (liftPermUv γc)) -
          eulerianProj (wordOfPerm ℝ (liftPermVu γc)) := by
    rw [eulerianProj_eq_convLogId, convLogId_lift_of_isPrimitive hf_prim hf_eps, hlift γc,
      map_sub, ← eulerianProj_eq_convLogId, ← eulerianProj_eq_convLogId]
  have hLHS :
      wordPairing (FreeAlgebra.lift ℝ f (eulerianProj (wordOfPerm ℝ γc)))
          (linearExtWordPoly ℝ g) =
        treeMurua gc := by
    rw [eulerianProj_wordOfPerm (Nat.succ_pos m), map_sum, map_sum, LinearMap.sum_apply]
    have hterm :
        (∑ ρ : Equiv.Perm (Fin (m + 1)),
            wordPairing (FreeAlgebra.lift ℝ f
                (eulerianWeight ℝ (m + 1) ρ.descentCount • wordOfPerm ℝ (γc * ρ)))
              (linearExtWordPoly ℝ g)) =
          ∑ ρ : Equiv.Perm (Fin (m + 1)),
            eulerianWeight ℝ (m + 1) ρ.descentCount *
              wordPairing (wordOfPerm ℝ (γc * ρ)) (linearExtWordPoly ℝ gc) := by
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, hlift (γc * ρ),
        map_sub, LinearMap.sub_apply, wordPairing_wordOfPerm_linearExtWordPoly,
        wordPairing_wordOfPerm_linearExtWordPoly, wordPairing_wordOfPerm_linearExtWordPoly]
      simp only [hmem_uv (γc * ρ), hnot_vu (γc * ρ), ↓reduceIte, sub_zero]
    rw [hterm]
    have hpair_gc :
        (∑ ρ : Equiv.Perm (Fin (m + 1)),
            eulerianWeight ℝ (m + 1) ρ.descentCount *
              wordPairing (wordOfPerm ℝ (γc * ρ)) (linearExtWordPoly ℝ gc)) =
          wordPairing (eulerianProj (wordOfPerm ℝ γc)) (linearExtWordPoly ℝ gc) := by
      rw [eulerianProj_wordOfPerm (Nat.succ_pos m), map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hpair_gc, ← wordPairing_adjointEulerianProj, ← treeMurua_eq_wordPairing hγc]
  have hRHS :
      wordPairing
          (eulerianProj (wordOfPerm ℝ (liftPermUv γc)) -
            eulerianProj (wordOfPerm ℝ (liftPermVu γc)))
          (linearExtWordPoly ℝ g) =
        treeMurua g + treeMurua g' := by
    rw [map_sub, LinearMap.sub_apply, ← wordPairing_adjointEulerianProj,
      ← wordPairing_adjointEulerianProj]
    have h1 : liftPermUv γc ∈ linearExtensionFinset g := (hmem_uv γc).mpr hγc
    have h2 : liftPermVu γc ∈ linearExtensionFinset g' := (hmem_vu γc).mpr hγc
    have hflip : (-1 : ℝ) ^ OrientedMultigraph.flipCount g g' = -1 := by
      rw [neg_one_pow_flipCount_flipEdge hg hg hmult,
        OrientedMultigraph.flipCount_self ((OrientedMultigraph.isPureOrientation_iff g).mpr hpur),
        pow_zero]
    rw [← treeMurua_eq_wordPairing h1,
      wordPairing_wordOfPerm_adjointEulerianProj_linearExtWordPoly (by omega : 1 ≤ m + 2)
        hTree hSimple hg hg' h2,
      hflip]
    ring
  have hcomb := congr_arg (fun P ↦ wordPairing P (linearExtWordPoly ℝ g)) heul_lift
  rw [hLHS, hRHS] at hcomb
  exact hcomb.symm

/-- **Edge-contraction rule for spanning-tree Murua coefficients** (`Sec 5.6`,
`eq:edgecontraction`): for any pure orientation `g` of a simple tree `G` and any edge `u < v` with
`G.mult u v = 1`,
`treeMurua g + treeMurua (flipEdge g u v) = treeMurua (contractEdge g u v huv)`. -/
theorem treeMurua_contraction_rule {n : ℕ} {G : UndirectedMultigraph (n + 1)}
    (hTree : G.toSimpleGraph.IsTree) (hSimple : ∀ i j, G.mult i j ≤ 1)
    {g : OrientedMultigraph (n + 1)} (hg : g ∈ orientationsOf G)
    {u v : Fin (n + 1)} (huv : u < v) (hmult : G.mult u v = 1) :
    treeMurua g + treeMurua (flipEdge g u v) = treeMurua (contractEdge g u v huv) := by
  cases n with
  | zero =>
    have huv' : u.1 < v.1 := huv
    omega
  | succ m =>
    have hg' := (OrientedMultigraph.isOrientationOf_iff g G).mp ((mem_orientationsOf_iff).mp hg)
    have hsum : g.dirMult u v + g.dirMult v u = 1 := by
      rw [← OrientedMultigraph.underlying_mult, hg'.1, hmult]
    rcases hg'.2 u v with h0 | h0
    · have hvu1 : g.dirMult v u = 1 := by omega
      let g1 := flipEdge g u v
      have hg1 : g1 ∈ orientationsOf G := flipEdge_mem_orientationsOf hg u v
      have hdir1 : g1.dirMult u v = 1 := by simp [g1, huv.ne, hvu1]
      have haux := treeMurua_contraction_rule_aux hTree hSimple hg1 huv hmult hdir1
      rw [show flipEdge g1 u v = g from flipEdge_involutive g u v,
        contractEdge_flipEdge g u v huv, add_comm] at haux
      exact haux
    · have huv1 : g.dirMult u v = 1 := by omega
      exact treeMurua_contraction_rule_aux hTree hSimple hg huv hmult huv1

/-- `treeMurua` satisfies the three axioms of `IsTreeMuruaSystem` (`App G`): single-vertex
normalization `1`, the edge-contraction rule, and the linear-extension magic identity. -/
theorem isTreeMuruaSystem_treeMurua :
    IsTreeMuruaSystem (fun g ↦ treeMurua g) := by
  rw [isTreeMuruaSystem_iff]
  refine ⟨treeMurua_one, ?_, ?_⟩
  · intro n G hTree hSimple g hg u v huv hmult
    exact treeMurua_contraction_rule hTree hSimple hg huv hmult
  · intro n hn G hTree hSimple g₀ hg₀
    exact sum_orientationsOf_treeMurua_eq_zero hn hTree hSimple hg₀

/-- Global arrow-reversal invariance of `treeMurua` (`Sec 5.6`, `App G`):
`treeMurua (reverseOrientation g) = treeMurua g`. -/
theorem treeMurua_reverseOrientation_treeMurua {n : ℕ} {G : UndirectedMultigraph n}
    (hTree : G.toSimpleGraph.IsTree) (hSimple : ∀ i j, G.mult i j ≤ 1)
    {g : OrientedMultigraph n} (hg : g ∈ orientationsOf G) :
    treeMurua (reverseOrientation g) = treeMurua g :=
  treeMurua_reverseOrientation isTreeMuruaSystem_treeMurua hTree hSimple hg

/-! ### Wilson-line web poset functional bridge (`Sec 5.7`, `eq:murua-web-comparison`) -/

/-- Under any linear-extension labelling `γ ∈ linearExtensionFinset g`, the Wilson-web poset
functional `posetEulerianFunctional ℝ` on `GraphPoset g hg` equals `treeMurua g`
(`eq:murua-web-comparison`). -/
theorem posetEulerianFunctional_graphPoset_eq_treeMurua {n : ℕ} (hn : 1 ≤ n)
    {g : OrientedMultigraph n} (hg : g.IsAcyclic) {γ : Equiv.Perm (Fin n)}
    (hγ : γ ∈ linearExtensionFinset g) :
    posetEulerianFunctional ℝ (graphPosetLabelling g hg γ) = treeMurua g := by
  rw [posetEulerianFunctional_graphPoset ℝ hg γ, treeMurua_eq_sum_eulerianWeight hn hγ]

/-- Spanning-tree form of `eq:murua-web-comparison`: for any orientation `g ∈ orientationsOf G` of a
simple tree `G` (`1 ≤ n`), `ω(g) = ℰ(P_g)` using a canonical natural labelling. -/
theorem posetEulerianFunctional_tree_eq_treeMurua {n : ℕ} (hn : 1 ≤ n)
    {G : UndirectedMultigraph n} (hTree : G.toSimpleGraph.IsTree) {g : OrientedMultigraph n}
    (hg : g ∈ orientationsOf G) :
    have hgAcyc : g.IsAcyclic :=
      OrientedMultigraph.IsOrientationOf.isAcyclic ((mem_orientationsOf_iff).mp hg)
        hTree.isAcyclic
    posetEulerianFunctional ℝ
        (graphPosetLabelling g hgAcyc (linearExtensionFinset_nonempty hgAcyc).choose) =
      treeMurua g := by
  intro hgAcyc
  exact posetEulerianFunctional_graphPoset_eq_treeMurua hn hgAcyc
    (linearExtensionFinset_nonempty hgAcyc).choose_spec

end Papers.arxiv_2609_40291
