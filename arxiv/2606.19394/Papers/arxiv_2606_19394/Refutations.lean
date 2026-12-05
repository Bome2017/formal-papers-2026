module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, "On Epimorphisms of
   Hypergraphic Automata and Input Symbol Semigroups", arXiv:2606.19394,
   https://arxiv.org/abs/2606.19394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2606_19394.AffinePlane
public import Papers.arxiv_2606_19394.ProjectivePlane

import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples, Disproofs of Refuted Key Claims, and Joint Non-Vacuity Witnesses

This module proves unconditional disproof theorems (under standard Lean axioms) for every literal
claim in `arXiv:2606.19394` that fails under all standing and local hypotheses, together with
explicit non-degenerate joint non-vacuity witnesses for the sound and repaired theorems in
`MainResults.lean`, `ProjectivePlane.lean`, and `AffinePlane.lean`.

## Main constructions

- `edgeDisjointUnion H`, `edgeDisjointProj H`: disjoint union of the edges of a hypergraph `H`
  with its canonical strong epimorphism onto `H`. When `H` is a `2`-hypergraph (such as `PG(2, K)`
  or `AG(2, K)` with `2 < ENat.card K`), `HypergraphHom.id H` has no lift along `edgeDisjointProj`.
- `homProductHypergraph H_X H_Y₁`, `homProdEval H_X H_Y₁`: disjoint union of copies of `H_X`
  indexed by `Hom(H_X, H_Y₁)` with evaluation weak epimorphism `g (ψ, x) = ψ x`. The induced map
  `inducedHom (refl H_X) g` is surjective, yet every edge of `homProductHypergraph` has the same
  size as an edge of `H_X`, blocking strong epimorphism and quotient isomorphism whenever `H_Y₁`
  has a strictly larger edge.
- `singleEdgeHypergraph n`, `fiberHypergraph n`: single-edge and disjoint-fiber hypergraphs on
  `Fin n` and `Fin n × Fin n`.

## Main disproof theorems

- `refute_lem01sufficient`, `refute_lem01sufficient_all_p`: disproves Lemma 3.1
  (`\label{lem01sufficient}`, `main.tex:442-451`), both parts 1 and 2, even for strong `g`.
- `refute_lem02weakimpliesstrong`: disproves Lemma 3.2 (`\label{lem02weakimpliesstrong}`,
  `main.tex:618-624`) on classical projective planes `PG(2, 2)` and `PG(2, 3)`.
- `refute_thm_main_general`: disproves `(2) → (1)` and `(2) → (3)` in Theorem 3.3
  (`\label{thm:main-general}`, `main.tex:739-755`) under all hypotheses including `V`.
- `refute_cor01planes_converse`, `refute_cor01planes_forward_pg2`,
  `refute_cor01planes_forward_ag2`: disproves both directions of Corollary 3.4
  (`\label{cor01planes}`, `main.tex:855-868`) for projective and affine planes.
- `refute_prop0state0rigid_part1`, `refute_prop0state0rigid_quotient`: disproves Proposition 4.1
  (`\label{prop0state0rigid}`, `main.tex:895-910`) Parts 1–2 (for all `p ≥ 1`, since the `V`
  hypothesis is omitted) and Part 3 (quotient determination `H_Y₁ ≃ H_Y / g`, even with `f = id`).
- `refute_prop1proj1planes_converse`, `refute_prop1proj1planes_forward`: disproves both directions
  of Proposition 4.2's iff characterization (`\label{prop1proj1planes}`, `main.tex:949-958`) for
  every finite field `K`.
- `refute_cor2affine_converse`, `refute_cor2affine_forward`: disproves both directions of
  Corollary 4.3 (`\label{cor2affine}`, `main.tex:978-985`) for every finite field `K` of order > 2.
- `refute_prop0epi1mono_non_surj_state`, `refute_prop0epi1mono_constant_output`,
  `refute_imageHypergraph_pDefinable`: disproves Proposition 4.4 (`\label{prop0epi1mono}`,
  `main.tex:1013-1031`), even when `f = id`.

## Non-vacuity witnesses

- `nonvacuity_main_general_repaired`: exhibits a non-identity collineation `f` of `PG(2, K)` and a
  non-injective `2`-to-`1` strong output epimorphism `g : Bool × PG(2, K) → PG(2, K)` satisfying
  all hypotheses of the sound and repaired theorems simultaneously.
-/

public section

namespace Papers.arxiv_2606_19394

open Set
open scoped LinearAlgebra.Projectivization

universe u v w

section ProjectiveLineCardinality

variable (K : Type u) [Field K]

omit [Field K] in
private theorem vec3_0' (x y z : K) : (![x, y, z] : Fin 3 → K) 0 = x := rfl

omit [Field K] in
private theorem vec3_1' (x y z : K) : (![x, y, z] : Fin 3 → K) 1 = y := rfl

omit [Field K] in
private theorem vec3_2' (x y z : K) : (![x, y, z] : Fin 3 → K) 2 = z := rfl

/-- Exact cardinality of every projective line in `PG(2, K)`: every line defined by a nonzero
covector `a : Fin 3 → K` has `ENat.card K + 1` points (`q + 1` for `K = GF(q)`). -/
theorem pg2Line_encard {a : Fin 3 → K} (ha : a ≠ 0) :
    (pg2Line K a).encard = ENat.card K + 1 := by
  have hfrom : ∀ (φ : Option K → ℙ K (Fin 3 → K)),
      Function.Injective φ → Set.range φ = pg2Line K a →
      (pg2Line K a).encard = ENat.card K + 1 := by
    intro φ hinj hrange
    have huniv : (Set.univ : Set (Option K)) = insert none (some '' Set.univ) := by
      ext x; cases x <;> simp
    rw [← hrange, ← Set.image_univ, hinj.injOn.encard_image, huniv,
      Set.encard_insert_of_notMem (by simp), (Option.some_injective K).injOn.encard_image,
      Set.encard_univ]
  have hmem_dot : ∀ {p : ℙ K (Fin 3 → K)}, p ∈ pg2Line K a →
      a 0 * p.rep 0 + a 1 * p.rep 1 + a 2 * p.rep 2 = 0 := by
    intro p hp
    rw [← dot3_eq]
    have hp' : Projectivization.mk K p.rep p.rep_ne_zero ∈ pg2Line K a := by
      rwa [Projectivization.mk_rep]
    exact (mk_mem_pg2Line_iff K p.rep_ne_zero).mp hp'
  by_cases ha2 : a 2 ≠ 0
  · let φ : Option K → ℙ K (Fin 3 → K)
      | none => Projectivization.mk K ![1, 0, -(a 0 / a 2)] (fun h ↦ one_ne_zero (congrFun h 0))
      | some t => Projectivization.mk K ![t, 1, -((a 0 * t + a 1) / a 2)]
          (fun h ↦ one_ne_zero (congrFun h 1))
    apply hfrom φ
    · rintro (rfl | t₁) (rfl | t₂) h
      · rfl
      · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
        have h1 := congrFun hc 1; simp [Units.smul_def] at h1
      · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
        have h1 := congrFun hc 1; simp at h1
      · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
        have h1 : (c : K) * 1 = 1 := congrFun hc 1
        have hc1 : (c : K) = 1 := by simpa using h1
        have h0 : (c : K) * t₂ = t₁ := congrFun hc 0
        rw [hc1, one_mul] at h0
        exact congrArg some h0.symm
    · ext p
      simp only [Set.mem_range]
      constructor
      · rintro ⟨none | t, rfl⟩
        · exact (mk_mem_pg2Line_iff K _).mpr
            (by simp only [dot3_eq, vec3_0', vec3_1', vec3_2']; field_simp [ha2]; ring)
        · exact (mk_mem_pg2Line_iff K _).mpr
            (by simp only [dot3_eq, vec3_0', vec3_1', vec3_2']; field_simp [ha2]; ring)
      · intro hp
        have hdot : a 0 * p.rep 0 + a 1 * p.rep 1 + a 2 * p.rep 2 = 0 := hmem_dot hp
        by_cases hv1 : p.rep 1 = 0
        · have hv0 : p.rep 0 ≠ 0 := by
            intro hv0
            have hv2 : p.rep 2 = 0 := by
              rw [hv0, hv1, mul_zero, mul_zero, zero_add, zero_add] at hdot
              exact (mul_eq_zero.mp hdot).resolve_left ha2
            exact p.rep_ne_zero (funext fun i ↦ by
              match i with | 0 => exact hv0 | 1 => exact hv1 | 2 => exact hv2)
          refine ⟨none, ?_⟩
          conv_rhs => rw [← Projectivization.mk_rep p]
          refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
            ⟨Units.mk0 (p.rep 0)⁻¹ (inv_ne_zero hv0), funext fun i ↦ ?_⟩
          match i with
          | 0 => simp [Pi.smul_apply, Units.smul_def, inv_mul_cancel₀ hv0]
          | 1 => simp [Pi.smul_apply, hv1]
          | 2 =>
            simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, vec3_2']
            rw [hv1, mul_zero, add_zero] at hdot
            have h2' : a 2 * p.rep 2 = -(a 0 * p.rep 0) := eq_neg_of_add_eq_zero_right hdot
            apply mul_left_cancel₀ ha2
            apply mul_left_cancel₀ hv0
            field_simp [ha2, hv0]
            linear_combination h2'
        · refine ⟨some (p.rep 0 / p.rep 1), ?_⟩
          conv_rhs => rw [← Projectivization.mk_rep p]
          refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
            ⟨Units.mk0 (p.rep 1)⁻¹ (inv_ne_zero hv1), funext fun i ↦ ?_⟩
          match i with
          | 0 => simp [Pi.smul_apply, Units.smul_def, div_eq_inv_mul]
          | 1 => simp [Pi.smul_apply, Units.smul_def, inv_mul_cancel₀ hv1]
          | 2 =>
            simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, vec3_2']
            apply mul_left_cancel₀ ha2
            apply mul_left_cancel₀ hv1
            field_simp [ha2, hv1]
            linear_combination hdot
  · push Not at ha2
    by_cases ha1 : a 1 ≠ 0
    · let φ : Option K → ℙ K (Fin 3 → K)
        | none => Projectivization.mk K ![0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 2))
        | some t => Projectivization.mk K ![1, -(a 0 / a 1), t] (fun h ↦ one_ne_zero (congrFun h 0))
      apply hfrom φ
      · rintro (rfl | t₁) (rfl | t₂) h
        · rfl
        · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
          have h0 := congrFun hc 0; simp [Units.smul_def] at h0
        · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
          have h0 := congrFun hc 0; simp at h0
        · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
          have h0 : (c : K) * 1 = 1 := congrFun hc 0
          have hc1 : (c : K) = 1 := by simpa using h0
          have h2 : (c : K) * t₂ = t₁ := congrFun hc 2
          rw [hc1, one_mul] at h2
          exact congrArg some h2.symm
      · ext p
        simp only [Set.mem_range]
        constructor
        · rintro ⟨none | t, rfl⟩
          · exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3_eq, ha2])
          · exact (mk_mem_pg2Line_iff K _).mpr
              (by simp only [dot3_eq, ha2, vec3_0', vec3_1', vec3_2']; field_simp [ha1]; ring)
        · intro hp
          have hdot : a 0 * p.rep 0 + a 1 * p.rep 1 = 0 := by
            have := hmem_dot hp
            rwa [ha2, zero_mul, add_zero] at this
          by_cases hv0 : p.rep 0 = 0
          · have hv1 : p.rep 1 = 0 := by
              rw [hv0, mul_zero, zero_add] at hdot
              exact (mul_eq_zero.mp hdot).resolve_left ha1
            have hv2 : p.rep 2 ≠ 0 := by
              intro hv2
              exact p.rep_ne_zero (funext fun i ↦ by
                match i with | 0 => exact hv0 | 1 => exact hv1 | 2 => exact hv2)
            refine ⟨none, ?_⟩
            conv_rhs => rw [← Projectivization.mk_rep p]
            refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
              ⟨Units.mk0 (p.rep 2)⁻¹ (inv_ne_zero hv2), funext fun i ↦ ?_⟩
            match i with
            | 0 => simp [Pi.smul_apply, hv0]
            | 1 => simp [Pi.smul_apply, hv1]
            | 2 => simp [Pi.smul_apply, Units.smul_def, inv_mul_cancel₀ hv2]
          · refine ⟨some (p.rep 2 / p.rep 0), ?_⟩
            conv_rhs => rw [← Projectivization.mk_rep p]
            refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
              ⟨Units.mk0 (p.rep 0)⁻¹ (inv_ne_zero hv0), funext fun i ↦ ?_⟩
            match i with
            | 0 => simp [Pi.smul_apply, Units.smul_def, inv_mul_cancel₀ hv0]
            | 1 =>
              simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, vec3_1']
              apply mul_left_cancel₀ ha1
              apply mul_left_cancel₀ hv0
              field_simp [ha1, hv0]
              linear_combination hdot
            | 2 => simp [Pi.smul_apply, Units.smul_def, div_eq_inv_mul]
    · push Not at ha1
      have ha0 : a 0 ≠ 0 := by
        intro ha0; apply ha; funext i
        match i with | 0 => exact ha0 | 1 => exact ha1 | 2 => exact ha2
      let φ : Option K → ℙ K (Fin 3 → K)
        | none => Projectivization.mk K ![0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 2))
        | some t => Projectivization.mk K ![0, 1, t] (fun h ↦ one_ne_zero (congrFun h 1))
      apply hfrom φ
      · rintro (rfl | t₁) (rfl | t₂) h
        · rfl
        · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
          have h1 := congrFun hc 1; simp [Units.smul_def] at h1
        · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
          have h1 := congrFun hc 1; simp at h1
        · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
          have h1 : (c : K) * 1 = 1 := congrFun hc 1
          have hc1 : (c : K) = 1 := by simpa using h1
          have h2 : (c : K) * t₂ = t₁ := congrFun hc 2
          rw [hc1, one_mul] at h2
          exact congrArg some h2.symm
      · ext p
        simp only [Set.mem_range]
        constructor
        · rintro ⟨none | t, rfl⟩
          · exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3_eq, ha1, ha2])
          · exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3_eq, ha1, ha2])
        · intro hp
          have hv0 : p.rep 0 = 0 := by
            have : a 0 * p.rep 0 = 0 := by
              have h' := hmem_dot hp
              simpa [ha1, ha2] using h'
            exact (mul_eq_zero.mp this).resolve_left ha0
          by_cases hv1 : p.rep 1 = 0
          · have hv2 : p.rep 2 ≠ 0 := by
              intro hv2
              exact p.rep_ne_zero (funext fun i ↦ by
                match i with | 0 => exact hv0 | 1 => exact hv1 | 2 => exact hv2)
            refine ⟨none, ?_⟩
            conv_rhs => rw [← Projectivization.mk_rep p]
            refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
              ⟨Units.mk0 (p.rep 2)⁻¹ (inv_ne_zero hv2), funext fun i ↦ ?_⟩
            match i with
            | 0 => simp [Pi.smul_apply, hv0]
            | 1 => simp [Pi.smul_apply, hv1]
            | 2 => simp [Pi.smul_apply, Units.smul_def, inv_mul_cancel₀ hv2]
          · refine ⟨some (p.rep 2 / p.rep 1), ?_⟩
            conv_rhs => rw [← Projectivization.mk_rep p]
            refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
              ⟨Units.mk0 (p.rep 1)⁻¹ (inv_ne_zero hv1), funext fun i ↦ ?_⟩
            match i with
            | 0 => simp [Pi.smul_apply, hv0]
            | 1 => simp [Pi.smul_apply, Units.smul_def, inv_mul_cancel₀ hv1]
            | 2 => simp [Pi.smul_apply, Units.smul_def, div_eq_inv_mul]

end ProjectiveLineCardinality

section DisjointEdgeUnion

variable {X : Type u}

/-- Vertex type of the disjoint union of edges of a hypergraph `H`. -/
abbrev EdgeDisjointVert (H : Hypergraph X) :=
  Σ e : H.edgeSet, e.1

/-- The disjoint union of edges of `H`: each edge `e ∈ H.edgeSet` becomes an isolated component
`{v | v.1 = e}` disjoint from all other edges. -/
def edgeDisjointUnion (H : Hypergraph X) : Hypergraph (EdgeDisjointVert H) :=
  ofEdges {s : Set (EdgeDisjointVert H) | ∃ e : H.edgeSet, s = {v | v.1 = e}}

theorem mem_edgeDisjointUnion_edgeSet_iff (H : Hypergraph X) (s : Set (EdgeDisjointVert H)) :
    s ∈ (edgeDisjointUnion H).edgeSet ↔ ∃ e : H.edgeSet, s = {v | v.1 = e} := by
  simp only [edgeDisjointUnion, ofEdges_edgeSet, Set.mem_ofPred_eq]

theorem isEffective_edgeDisjointUnion (H : Hypergraph X) :
    IsEffective (edgeDisjointUnion H) := by
  refine isEffective_iff.mpr fun v ↦ ?_
  exact ⟨{w | w.1 = v.1}, (mem_edgeDisjointUnion_edgeSet_iff H _).mpr ⟨v.1, rfl⟩, rfl⟩

theorem hasPDefinableEdges_edgeDisjointUnion {H : Hypergraph X} {p : ℕ} (hp : 1 ≤ p)
    (hcard : ∀ e ∈ H.edgeSet, (p : ℕ∞) + 1 ≤ e.encard) :
    HasPDefinableEdges (edgeDisjointUnion H) p where
  edge_card_ge s hs := by
    obtain ⟨e, rfl⟩ := (mem_edgeDisjointUnion_edgeSet_iff H s).mp hs
    have hinj : Function.Injective (fun x : e.1 ↦ (⟨e, x⟩ : EdgeDisjointVert H)) := by
      intro x y h
      exact eq_of_heq (Sigma.mk.inj h).2
    have himg : {v : EdgeDisjointVert H | v.1 = e} =
        (fun x : e.1 ↦ (⟨e, x⟩ : EdgeDisjointVert H)) '' Set.univ := by
      ext ⟨e', x⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro rfl; exact ⟨x, rfl⟩
      · rintro ⟨y, hy⟩; exact (Sigma.mk.inj hy).1.symm
    rw [himg, hinj.injOn.encard_image, Set.encard_univ, ENat.card_coe_set_eq]
    exact hcard e.1 e.2
  unique_of_subset s hs s₁ hs₁ s₂ hs₂ hsub₁ hsub₂ := by
    obtain ⟨e₁, rfl⟩ := (mem_edgeDisjointUnion_edgeSet_iff H s₁).mp hs₁
    obtain ⟨e₂, rfl⟩ := (mem_edgeDisjointUnion_edgeSet_iff H s₂).mp hs₂
    have hne : s.Nonempty := by
      rw [← Set.encard_pos, hs]
      exact_mod_cast (by omega : 0 < p)
    obtain ⟨v, hv⟩ := hne
    have h1 : v.1 = e₁ := hsub₁ hv
    have h2 : v.1 = e₂ := hsub₂ hv
    rw [← h1, h2]

/-- Canonical projection `⟨e, x⟩ ↦ x.1` from `edgeDisjointUnion H` onto `H`. -/
def edgeDisjointProj (H : Hypergraph X) : HypergraphHom (edgeDisjointUnion H) H where
  toFun v := v.2.1
  map_edge' s hs := by
    obtain ⟨e, rfl⟩ := (mem_edgeDisjointUnion_edgeSet_iff H s).mp hs
    refine isBounded_iff.mpr ⟨e.1, e.2, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hv ▸ v.2.2

theorem edgeDisjointProj_isStrongEpi {H : Hypergraph X} (hH : IsEffective H) :
    (edgeDisjointProj H).IsStrongEpi := by
  refine HypergraphHom.isStrongEpi_iff.mpr ⟨?_, ?_⟩
  · intro x
    obtain ⟨e, he, hxe⟩ := isEffective_iff.mp hH x
    exact ⟨⟨⟨e, he⟩, ⟨x, hxe⟩⟩, rfl⟩
  · intro e he
    refine ⟨{v | v.1 = ⟨e, he⟩},
      (mem_edgeDisjointUnion_edgeSet_iff H _).mpr ⟨⟨e, he⟩, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨e', y⟩, rfl, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨⟨e, he⟩, ⟨x, hx⟩⟩, rfl, rfl⟩

/-- When `H` is a `2`-hypergraph, `HypergraphHom.id H` has no lift along `edgeDisjointProj H`,
so `inducedHom (HypergraphIso.refl H) (edgeDisjointProj H)` is not surjective. -/
theorem not_surjective_inducedHom_edgeDisjointProj {H : Hypergraph X} (hH : IsPHypergraph H 2) :
    ¬Function.Surjective (inducedHom (HypergraphIso.refl H) (edgeDisjointProj H)) := by
  intro hsurj
  obtain ⟨ψ, hψ⟩ := hsurj (HypergraphHom.id H)
  obtain ⟨V₀, hV₀_card, hV₀_unb⟩ := hH.exists_unbounded
  have hV₀_ne : V₀.Nonempty := by
    rw [← Set.encard_pos, hV₀_card]; norm_num
  obtain ⟨x₀, -⟩ := hV₀_ne
  let e₀ : H.edgeSet := (ψ x₀).1
  have hall : ∀ x : X, (ψ x).1 = e₀ := by
    intro x
    have hbdd : IsBounded H {x₀, x} :=
      hH.isBounded_of_encard_le (by
        calc ({x₀, x} : Set X).encard ≤ ({x₀} : Set X).encard + ({x} : Set X).encard :=
              Set.encard_union_le {x₀} {x}
          _ = 2 := by simp only [Set.encard_singleton]; norm_num)
    obtain ⟨s, hs, hsub⟩ := isBounded_iff.mp (ψ.map_isBounded hbdd)
    obtain ⟨e, rfl⟩ := (mem_edgeDisjointUnion_edgeSet_iff H s).mp hs
    have h0 : (ψ x₀).1 = e := hsub (Set.mem_image_of_mem ψ (Set.mem_insert _ _))
    have hx : (ψ x).1 = e := hsub (Set.mem_image_of_mem ψ (Set.mem_insert_of_mem _ rfl))
    exact hx.trans h0.symm
  apply hV₀_unb
  refine isBounded_iff.mpr ⟨e₀.1, e₀.2, fun x _ ↦ ?_⟩
  have hgx : edgeDisjointProj H (ψ x) = x := by
    have hrefl : (HypergraphIso.refl H).symm x = x := by
      simpa only [HypergraphIso.refl_apply] using (HypergraphIso.refl H).apply_symm_apply x
    have h := congrFun (congrArg DFunLike.coe hψ) x
    simpa only [inducedHom_apply, HypergraphHom.id_apply, hrefl] using h
  rw [← hgx]
  exact congrArg Subtype.val (hall x) ▸ (ψ x).2.2

end DisjointEdgeUnion

section HomProductHypergraph

variable {X : Type u} {Y₁ : Type v}

/-- Disjoint union of copies of `H_X` indexed by `Hom(H_X, H_Y₁)`. -/
def homProductHypergraph (H_X : Hypergraph X) (H_Y₁ : Hypergraph Y₁) :
    Hypergraph (HypergraphHom H_X H_Y₁ × X) :=
  ofEdges {s | ∃ (ψ : HypergraphHom H_X H_Y₁) (e : Set X),
    e ∈ H_X.edgeSet ∧ s = (fun x ↦ (ψ, x)) '' e}

theorem mem_homProductHypergraph_edgeSet_iff (H_X : Hypergraph X) (H_Y₁ : Hypergraph Y₁)
    (s : Set (HypergraphHom H_X H_Y₁ × X)) :
    s ∈ (homProductHypergraph H_X H_Y₁).edgeSet ↔
      ∃ (ψ : HypergraphHom H_X H_Y₁) (e : Set X),
        e ∈ H_X.edgeSet ∧ s = (fun x ↦ (ψ, x)) '' e := by
  simp only [homProductHypergraph, ofEdges_edgeSet, Set.mem_ofPred_eq]

theorem isEffective_homProductHypergraph {H_X : Hypergraph X} {H_Y₁ : Hypergraph Y₁}
    (hX : IsEffective H_X) :
    IsEffective (homProductHypergraph H_X H_Y₁) := by
  refine isEffective_iff.mpr fun ⟨ψ, x⟩ ↦ ?_
  obtain ⟨e, he, hxe⟩ := isEffective_iff.mp hX x
  exact ⟨(fun x ↦ (ψ, x)) '' e,
    (mem_homProductHypergraph_edgeSet_iff H_X H_Y₁ _).mpr ⟨ψ, e, he, rfl⟩,
    Set.mem_image_of_mem _ hxe⟩

theorem hasPDefinableEdges_homProductHypergraph {H_X : Hypergraph X} {H_Y₁ : Hypergraph Y₁}
    {p : ℕ} (hp : 1 ≤ p) (hX : HasPDefinableEdges H_X p) :
    HasPDefinableEdges (homProductHypergraph H_X H_Y₁) p where
  edge_card_ge s hs := by
    obtain ⟨ψ, e, he, rfl⟩ := (mem_homProductHypergraph_edgeSet_iff H_X H_Y₁ s).mp hs
    have hinj : Function.Injective (fun x : X ↦ (ψ, x)) := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [hinj.injOn.encard_image]
    exact hX.edge_card_ge e he
  unique_of_subset s hs s₁ hs₁ s₂ hs₂ hsub₁ hsub₂ := by
    obtain ⟨ψ₁, e₁, he₁, rfl⟩ := (mem_homProductHypergraph_edgeSet_iff H_X H_Y₁ s₁).mp hs₁
    obtain ⟨ψ₂, e₂, he₂, rfl⟩ := (mem_homProductHypergraph_edgeSet_iff H_X H_Y₁ s₂).mp hs₂
    have hne : s.Nonempty := by
      rw [← Set.encard_pos, hs]
      exact_mod_cast (by omega : 0 < p)
    obtain ⟨⟨ψ₀, x₀⟩, hmem⟩ := hne
    obtain ⟨_, -, h1⟩ := hsub₁ hmem
    obtain ⟨_, -, h2⟩ := hsub₂ hmem
    have hψ : ψ₁ = ψ₂ := (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
    subst hψ
    have hinjOn : Set.InjOn Prod.snd s := by
      rintro ⟨a₁, b₁⟩ ha₁ ⟨a₂, b₂⟩ ha₂ hb
      obtain ⟨_, -, h1'⟩ := hsub₁ ha₁
      obtain ⟨_, -, h2'⟩ := hsub₁ ha₂
      exact Prod.ext ((Prod.mk.inj h1').1.symm.trans (Prod.mk.inj h2').1) hb
    have hcard : (Prod.snd '' s).encard = p := by rw [hinjOn.encard_image, hs]
    have hsub1' : Prod.snd '' s ⊆ e₁ := by
      rintro x ⟨z, hz, rfl⟩
      obtain ⟨x', hx', rfl⟩ := hsub₁ hz
      exact hx'
    have hsub2' : Prod.snd '' s ⊆ e₂ := by
      rintro x ⟨z, hz, rfl⟩
      obtain ⟨x', hx', rfl⟩ := hsub₂ hz
      exact hx'
    have heq : e₁ = e₂ := hX.unique_of_subset (Prod.snd '' s) hcard e₁ he₁ e₂ he₂ hsub1' hsub2'
    rw [heq]

/-- Evaluation homomorphism `g (ψ, x) = ψ x` from `homProductHypergraph H_X H_Y₁` to `H_Y₁`. -/
def homProdEval (H_X : Hypergraph X) (H_Y₁ : Hypergraph Y₁) :
    HypergraphHom (homProductHypergraph H_X H_Y₁) H_Y₁ where
  toFun p := p.1 p.2
  map_edge' s hs := by
    obtain ⟨ψ, e, he, rfl⟩ := (mem_homProductHypergraph_edgeSet_iff H_X H_Y₁ s).mp hs
    have himg : (fun p : HypergraphHom H_X H_Y₁ × X ↦ p.1 p.2) '' ((fun x ↦ (ψ, x)) '' e) =
        ψ '' e := by
      ext y; simp [Set.mem_image]
    rw [himg]
    exact ψ.map_edge he

theorem homProdEval_isWeakEpi [Nonempty X] {H_X : Hypergraph X} {H_Y₁ : Hypergraph Y₁}
    (hY₁ : IsEffective H_Y₁) :
    (homProdEval H_X H_Y₁).IsWeakEpi := by
  refine HypergraphHom.isWeakEpi_iff.mpr fun y₁ ↦ ?_
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨(HypergraphHom.const H_X hY₁ y₁, x₀), HypergraphHom.const_apply H_X hY₁ y₁ x₀⟩

theorem surjective_inducedHom_homProdEval (H_X : Hypergraph X) (H_Y₁ : Hypergraph Y₁) :
    Function.Surjective (inducedHom (HypergraphIso.refl H_X) (homProdEval H_X H_Y₁)) := by
  intro ψ₁
  let lift : HypergraphHom H_X (homProductHypergraph H_X H_Y₁) :=
    { toFun := fun x ↦ (ψ₁, x)
      map_edge' := fun e he ↦ isBounded_iff.mpr ⟨(fun x ↦ (ψ₁, x)) '' e,
        (mem_homProductHypergraph_edgeSet_iff H_X H_Y₁ _).mpr ⟨ψ₁, e, he, rfl⟩, Subset.rfl⟩ }
  refine ⟨lift, ?_⟩
  ext x
  have hrefl : (HypergraphIso.refl H_X).symm x = x := by
    simpa only [HypergraphIso.refl_apply] using (HypergraphIso.refl H_X).apply_symm_apply x
  simp only [inducedHom_apply, hrefl]
  rfl

theorem homProductHypergraph_edge_encard_le {H_X : Hypergraph X} {H_Y₁ : Hypergraph Y₁}
    {M : ℕ∞} (hM : ∀ e ∈ H_X.edgeSet, e.encard ≤ M) :
    ∀ s ∈ (homProductHypergraph H_X H_Y₁).edgeSet, s.encard ≤ M := by
  intro s hs
  obtain ⟨ψ, e, he, rfl⟩ := (mem_homProductHypergraph_edgeSet_iff H_X H_Y₁ s).mp hs
  exact le_trans (Set.encard_image_le _ _) (hM e he)

theorem not_isStrongEpi_homProdEval {H_X : Hypergraph X} {H_Y₁ : Hypergraph Y₁}
    {M : ℕ∞} (hM : ∀ e ∈ H_X.edgeSet, e.encard ≤ M)
    (hbig : ∃ l₁ ∈ H_Y₁.edgeSet, M < l₁.encard) :
    ¬(homProdEval H_X H_Y₁).IsStrongEpi := by
  intro hstr
  obtain ⟨l₁, hl₁, hlt⟩ := hbig
  obtain ⟨s, hs, hgs⟩ := (HypergraphHom.isStrongEpi_iff.mp hstr).2 l₁ hl₁
  have hle : l₁.encard ≤ M := by
    rw [← hgs]
    exact le_trans (Set.encard_image_le _ _) (homProductHypergraph_edge_encard_le hM s hs)
  exact not_le_of_gt hlt hle

theorem isEmpty_iso_quotient_homProdEval {H_X : Hypergraph X} {H_Y₁ : Hypergraph Y₁}
    {M : ℕ∞} (hM : ∀ e ∈ H_X.edgeSet, e.encard ≤ M)
    (hbig : ∃ l₁ ∈ H_Y₁.edgeSet, M < l₁.encard) :
    IsEmpty (HypergraphIso
      (quotientHypergraph (homProductHypergraph H_X H_Y₁) (homProdEval H_X H_Y₁)) H_Y₁) := by
  refine ⟨fun e_iso ↦ ?_⟩
  obtain ⟨l₁, hl₁, hlt⟩ := hbig
  let q_edge := e_iso.symm '' l₁
  have hq_edge : q_edge ∈
      (quotientHypergraph (homProductHypergraph H_X H_Y₁) (homProdEval H_X H_Y₁)).edgeSet := by
    exact (e_iso.symm.map_edge_iff l₁).mp hl₁
  rw [quotientHypergraph_edgeSet] at hq_edge
  obtain ⟨s, hs, hqs⟩ := hq_edge
  have hcard_eq : q_edge.encard = l₁.encard := e_iso.symm.toEquiv.injective.injOn.encard_image
  have hle : q_edge.encard ≤ M := by
    rw [← hqs]
    exact le_trans (Set.encard_image_le _ _) (homProductHypergraph_edge_encard_le hM s hs)
  exact not_le_of_gt hlt (hcard_eq ▸ hle)

end HomProductHypergraph

section SingleEdgeAndFiber

/-- Single-edge hypergraph `(Fin n, {Set.univ})`. -/
def singleEdgeHypergraph (n : ℕ) : Hypergraph (Fin n) :=
  ofEdges {Set.univ}

theorem mem_singleEdgeHypergraph_edgeSet_iff (n : ℕ) (s : Set (Fin n)) :
    s ∈ (singleEdgeHypergraph n).edgeSet ↔ s = Set.univ := by
  simp only [singleEdgeHypergraph, ofEdges_edgeSet, Set.mem_singleton_iff]

theorem isEffective_singleEdgeHypergraph (n : ℕ) :
    IsEffective (singleEdgeHypergraph n) :=
  isEffective_iff.mpr fun _ ↦
    ⟨Set.univ, (mem_singleEdgeHypergraph_edgeSet_iff n _).mpr rfl, trivial⟩

theorem hasPDefinableEdges_singleEdgeHypergraph {n p : ℕ} (hnp : p + 1 ≤ n) :
    HasPDefinableEdges (singleEdgeHypergraph n) p where
  edge_card_ge s hs := by
    rw [(mem_singleEdgeHypergraph_edgeSet_iff n s).mp hs, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast hnp
  unique_of_subset _ _ s₁ hs₁ s₂ hs₂ _ _ :=
    ((mem_singleEdgeHypergraph_edgeSet_iff n s₁).mp hs₁).trans
      ((mem_singleEdgeHypergraph_edgeSet_iff n s₂).mp hs₂).symm

/-- Disjoint-fiber hypergraph on `Fin n × Fin n` with edges `{z | z.1 = i}` (`i : Fin n`). -/
def fiberHypergraph (n : ℕ) : Hypergraph (Fin n × Fin n) :=
  ofEdges {s | ∃ i : Fin n, s = {z | z.1 = i}}

theorem mem_fiberHypergraph_edgeSet_iff (n : ℕ) (s : Set (Fin n × Fin n)) :
    s ∈ (fiberHypergraph n).edgeSet ↔ ∃ i : Fin n, s = {z | z.1 = i} := by
  simp only [fiberHypergraph, ofEdges_edgeSet, Set.mem_ofPred_eq]

theorem isEffective_fiberHypergraph (n : ℕ) :
    IsEffective (fiberHypergraph n) :=
  isEffective_iff.mpr fun z ↦ ⟨{w | w.1 = z.1},
    (mem_fiberHypergraph_edgeSet_iff n _).mpr ⟨z.1, rfl⟩, rfl⟩

theorem hasPDefinableEdges_fiberHypergraph {n p : ℕ} (hp : 1 ≤ p) (hnp : p + 1 ≤ n) :
    HasPDefinableEdges (fiberHypergraph n) p where
  edge_card_ge s hs := by
    obtain ⟨i, rfl⟩ := (mem_fiberHypergraph_edgeSet_iff n s).mp hs
    have hinj : Function.Injective (fun j : Fin n ↦ (i, j)) := fun _ _ h ↦ (Prod.mk.inj h).2
    have himg : {z : Fin n × Fin n | z.1 = i} = (fun j : Fin n ↦ (i, j)) '' Set.univ := by
      ext ⟨a, b⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro rfl; exact ⟨b, rfl⟩
      · rintro ⟨_, h⟩; exact (Prod.mk.inj h).1.symm
    rw [himg, hinj.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    exact_mod_cast hnp
  unique_of_subset s hs s₁ hs₁ s₂ hs₂ hsub₁ hsub₂ := by
    obtain ⟨i₁, rfl⟩ := (mem_fiberHypergraph_edgeSet_iff n s₁).mp hs₁
    obtain ⟨i₂, rfl⟩ := (mem_fiberHypergraph_edgeSet_iff n s₂).mp hs₂
    have hne : s.Nonempty := by
      rw [← Set.encard_pos, hs]; exact_mod_cast (by omega : 0 < p)
    obtain ⟨z, hz⟩ := hne
    have h1 : z.1 = i₁ := hsub₁ hz
    have h2 : z.1 = i₂ := hsub₂ hz
    rw [← h1, h2]

end SingleEdgeAndFiber

section Refutations

/-- **Refutation of Lemma 3.1 (`\label{lem01sufficient}`, `main.tex:442-451`)**: for any field `K`,
taking `H_X = H_X₁ = H_Y₁ = PG(2, K)`, `H_Y = edgeDisjointUnion PG(2, K)`, `f = refl`, and
`g = edgeDisjointProj`, all four hypergraphs are effective with `2`-definable edges, `f` is an
isomorphism, and `g` is even a **strong** (hence weak) epimorphism, yet both Part 1 (`P_s`
surjective) and Part 2 (`γ` an automaton epimorphism) fail. -/
theorem refute_lem01sufficient (K : Type u) [Field K] :
    let H := pg2Hypergraph K
    let H_Y := edgeDisjointUnion H
    let f := HypergraphIso.refl H
    let g := edgeDisjointProj H
    IsEffective H ∧ HasPDefinableEdges H 2 ∧
    IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
    g.IsStrongEpi ∧ g.IsWeakEpi ∧
    ¬Function.Surjective (inducedSemigroupMap f g) ∧
    ¬(inducedAutomatonHom f g).IsEpi := by
  intro H H_Y f g
  have hH_p2 := isPHypergraph_pg2Hypergraph K
  have hH_eff := isEffective_pg2Hypergraph K
  have hH_2def := hasPDefinableEdges_pg2Hypergraph K
  have hHY_eff := isEffective_edgeDisjointUnion H
  have hHY_2def : HasPDefinableEdges H_Y 2 :=
    hasPDefinableEdges_edgeDisjointUnion (by omega) hH_2def.edge_card_ge
  have hg_str := edgeDisjointProj_isStrongEpi hH_eff
  have hns : ¬Function.Surjective (inducedHom f g) :=
    not_surjective_inducedHom_edgeDisjointProj hH_p2
  have hns_semi : ¬Function.Surjective (inducedSemigroupMap f g) := fun h ↦
    hns ((surjective_inducedSemigroupMap_iff f g).mp h)
  have hnepi : ¬(inducedAutomatonHom f g).IsEpi := fun h ↦ by
    have hs := (AutomatonHom.isEpi_iff.mp h).2.1
    rw [inducedAutomatonHom_semigroupMap] at hs
    exact hns_semi hs
  exact ⟨hH_eff, hH_2def, hHY_eff, hHY_2def, hg_str, hg_str.isWeakEpi, hns_semi, hnepi⟩

/-- **Refutation of Lemma 3.1 for every `p ≥ 1`**: taking `H_X = H_X₁ = H_Y₁ = singleEdge (p+1)`,
`H_Y = fiberHypergraph (p+1)`, `f = refl`, and `g = Prod.fst`, all four hypergraphs are effective
with `p`-definable edges, `f` is an isomorphism, and `g` is a weak epimorphism, yet both
`inducedSemigroupMap f g` and `inducedAutomatonHom f g` fail to be surjective/epimorphic. -/
theorem refute_lem01sufficient_all_p {p : ℕ} (hp : 1 ≤ p) :
    ∃ (H_X : Hypergraph (Fin (p + 1))) (H_Y : Hypergraph (Fin (p + 1) × Fin (p + 1)))
      (f : HypergraphIso H_X H_X) (g : HypergraphHom H_Y H_X),
      IsEffective H_X ∧ HasPDefinableEdges H_X p ∧
      IsEffective H_Y ∧ HasPDefinableEdges H_Y p ∧
      g.IsWeakEpi ∧
      ¬Function.Surjective (inducedSemigroupMap f g) ∧
      ¬(inducedAutomatonHom f g).IsEpi := by
  let H_X := singleEdgeHypergraph (p + 1)
  let H_Y := fiberHypergraph (p + 1)
  let f := HypergraphIso.refl H_X
  let g : HypergraphHom H_Y H_X :=
    { toFun := Prod.fst
      map_edge' := fun _ _ ↦ isBounded_iff.mpr ⟨Set.univ,
        (mem_singleEdgeHypergraph_edgeSet_iff (p + 1) _).mpr rfl, Set.subset_univ _⟩ }
  have hg_wepi : g.IsWeakEpi :=
    HypergraphHom.isWeakEpi_iff.mpr fun i ↦ ⟨(i, ⟨0, Nat.succ_pos p⟩), rfl⟩
  have hns_hom : ¬Function.Surjective (inducedHom f g) := by
    intro hsurj
    obtain ⟨ψ, hψ⟩ := hsurj (HypergraphHom.id H_X)
    obtain ⟨s, hs, hsub⟩ := isBounded_iff.mp
      (ψ.map_edge ((mem_singleEdgeHypergraph_edgeSet_iff (p + 1) Set.univ).mpr rfl))
    obtain ⟨i₀, rfl⟩ := (mem_fiberHypergraph_edgeSet_iff (p + 1) s).mp hs
    have h0 : (ψ ⟨0, Nat.succ_pos p⟩).1 = i₀ := hsub (Set.mem_image_of_mem ψ trivial)
    have h1 : (ψ ⟨1, by omega⟩).1 = i₀ := hsub (Set.mem_image_of_mem ψ trivial)
    have hrefl : ∀ x, (HypergraphIso.refl H_X).symm x = x := fun x ↦ by
      simpa only [HypergraphIso.refl_apply] using (HypergraphIso.refl H_X).apply_symm_apply x
    have hg0 : (ψ ⟨0, Nat.succ_pos p⟩).1 = ⟨0, Nat.succ_pos p⟩ := by
      have := congrFun (congrArg DFunLike.coe hψ) ⟨0, Nat.succ_pos p⟩
      simp only [inducedHom_apply, f, hrefl, HypergraphHom.id_apply] at this
      exact this
    have hg1 : (ψ ⟨1, by omega⟩).1 = ⟨1, by omega⟩ := by
      have := congrFun (congrArg DFunLike.coe hψ) ⟨1, by omega⟩
      simp only [inducedHom_apply, f, hrefl, HypergraphHom.id_apply] at this
      exact this
    have heq : (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) = ⟨1, by omega⟩ :=
      hg0.symm.trans (h0.trans (h1.symm.trans hg1))
    exact Nat.zero_ne_one (congrArg Fin.val heq)
  have hns_semi : ¬Function.Surjective (inducedSemigroupMap f g) := fun h ↦
    hns_hom ((surjective_inducedSemigroupMap_iff f g).mp h)
  have hnepi : ¬(inducedAutomatonHom f g).IsEpi := fun h ↦ by
    have hs := (AutomatonHom.isEpi_iff.mp h).2.1
    rw [inducedAutomatonHom_semigroupMap] at hs
    exact hns_semi hs
  exact ⟨H_X, H_Y, f, g, isEffective_singleEdgeHypergraph (p + 1),
    hasPDefinableEdges_singleEdgeHypergraph (le_refl _), isEffective_fiberHypergraph (p + 1),
    hasPDefinableEdges_fiberHypergraph hp (le_refl _), hg_wepi, hns_semi, hnepi⟩

/-- **Refutation of Lemma 3.2 (`\label{lem02weakimpliesstrong}`, `main.tex:618-624`)** for any two
fields `K, L` with `ENat.card K < ENat.card L`: taking `H_X = H_X₁ = PG(2, K)`,
`H_Y₁ = PG(2, L)` (a `2`-hypergraph), `H_Y = homProductHypergraph H_X H_Y₁`, `f = refl`, and
`g = homProdEval`, all hypotheses hold (including surjectivity of `f × g` and `H_X, H_X₁, H_Y₁`
all being projective planes), yet `g` is NOT a strong epimorphism. -/
theorem refute_lem02weakimpliesstrong_fields (K : Type u) [Field K] (L : Type v) [Field L]
    (hKL : ENat.card K < ENat.card L) :
    let H_X := pg2Hypergraph K
    let H_Y₁ := pg2Hypergraph L
    let H_Y := homProductHypergraph H_X H_Y₁
    let f := HypergraphIso.refl H_X
    let g := homProdEval H_X H_Y₁
    IsPHypergraph H_X 2 ∧ IsPHypergraph H_Y₁ 2 ∧
    IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
    g.IsWeakEpi ∧ Function.Surjective (inducedHom f g) ∧
    ¬g.IsStrongEpi := by
  intro H_X H_Y₁ H_Y f g
  have hX := isPHypergraph_pg2Hypergraph K
  have hY₁ := isPHypergraph_pg2Hypergraph L
  have hne_X : Nonempty (ℙ K (Fin 3 → K)) := ⟨pg2E0 K⟩
  have hM : ∀ e ∈ H_X.edgeSet, e.encard ≤ ENat.card K + 1 := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := (mem_pg2Hypergraph_edgeSet_iff K).mp he
    exact le_of_eq (pg2Line_encard K ha)
  have hbig : ∃ l₁ ∈ H_Y₁.edgeSet, ENat.card K + 1 < l₁.encard := by
    have ha : (![0, 0, 1] : Fin 3 → L) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
    refine ⟨pg2Line L ![0, 0, 1], pg2Line_mem_edgeSet L ha, ?_⟩
    rw [pg2Line_encard L ha]
    have hfin : ENat.card K ≠ ⊤ := ne_top_of_lt hKL
    exact (ENat.add_lt_add_iff_right (by norm_num : (1 : ℕ∞) ≠ ⊤)).mpr hKL
  exact ⟨hX, hY₁, isEffective_homProductHypergraph (isEffective_pg2Hypergraph K),
    hasPDefinableEdges_homProductHypergraph (by omega) (hasPDefinableEdges_pg2Hypergraph K),
    homProdEval_isWeakEpi (isEffective_pg2Hypergraph L),
    surjective_inducedHom_homProdEval H_X H_Y₁,
    not_isStrongEpi_homProdEval hM hbig⟩

/-- **Concrete finite-plane refutation of Lemma 3.2**:
instantiating `K = ZMod 2` (`PG(2, 2)`, lines of size 3) and `L = ZMod 3` (`PG(2, 3)`, lines of
size 4), all hypotheses of Lemma 3.2 hold on finite projective planes, yet `g` is not strong. -/
theorem refute_lem02weakimpliesstrong :
    ∃ (X Y Y₁ : Type) (H_X : Hypergraph X) (H_Y : Hypergraph Y) (H_Y₁ : Hypergraph Y₁)
      (f : HypergraphIso H_X H_X) (g : HypergraphHom H_Y H_Y₁),
      IsPHypergraph H_X 2 ∧ IsPHypergraph H_Y₁ 2 ∧
      IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
      g.IsWeakEpi ∧ Function.Surjective (inducedHom f g) ∧
      ¬g.IsStrongEpi := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h23 : ENat.card (ZMod 2) < ENat.card (ZMod 3) := by
    rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, ZMod.card, ZMod.card]
    norm_num
  exact ⟨_, _, _, pg2Hypergraph (ZMod 2),
    homProductHypergraph (pg2Hypergraph (ZMod 2)) (pg2Hypergraph (ZMod 3)),
    pg2Hypergraph (ZMod 3), HypergraphIso.refl _, homProdEval _ _,
    refute_lem02weakimpliesstrong_fields (ZMod 2) (ZMod 3) h23⟩

/-- **Refutation of Theorem 3.3 (`\label{thm:main-general}`, `main.tex:739-755`)**: under ALL
standing and local hypotheses of Theorem 3.3 — including effectiveness, `2`-definable edges,
surjectivity of `f`, and `HasUnboundedImageSet` (`V`) — Condition (2) (`f` an isomorphism and `g`
even a strong/weak epimorphism) does NOT imply Condition (1) (`P_s` surjective) or Condition (3)
(`γ` an automaton epimorphism). -/
theorem refute_thm_main_general (K : Type u) [Field K] :
    let H := pg2Hypergraph K
    let H_Y := edgeDisjointUnion H
    let f := HypergraphIso.refl H
    let g := edgeDisjointProj H
    IsEffective H ∧ HasPDefinableEdges H 2 ∧
    IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
    Function.Surjective f ∧ HasUnboundedImageSet H H 2 f ∧
    g.IsStrongEpi ∧ g.IsWeakEpi ∧
    ¬Function.Surjective (inducedSemigroupMap f g) ∧
    ¬(inducedAutomatonHom f g).IsEpi := by
  intro H H_Y f g
  obtain ⟨h1, h2, h3, h4, hstr, hw, hns, hnepi⟩ := refute_lem01sufficient K
  have hf_surj : Function.Surjective f := f.toEquiv.surjective
  have hV : HasUnboundedImageSet H H 2 f :=
    hasUnboundedImageSet_of_isPHypergraph (isPHypergraph_pg2Hypergraph K)
      (isPHypergraph_pg2Hypergraph K) hf_surj
  exact ⟨h1, h2, h3, h4, hf_surj, hV, hstr, hw, hns, hnepi⟩

/-- **Refutation of Corollary 3.4 (`\label{cor01planes}`, `main.tex:855-868`), converse direction
`(2) ↛ (1)` and `(2) ↛ (3)`**: fails for BOTH projective planes `PG(2, K)` (every field `K`) and
affine planes `AG(2, K)` (every field `K` with `2 < ENat.card K`). -/
theorem refute_cor01planes_converse_pg2 (K : Type u) [Field K] :
    let H := pg2Hypergraph K
    let H_Y := edgeDisjointUnion H
    let f := HypergraphIso.refl H
    let g := edgeDisjointProj H
    IsPHypergraph H 2 ∧ IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
    g.IsStrongEpi ∧
    ¬Function.Surjective (inducedSemigroupMap f g) ∧
    ¬(inducedAutomatonHom f g).IsEpi := by
  intro H H_Y f g
  obtain ⟨-, -, h3, h4, hstr, -, hns, hnepi⟩ := refute_lem01sufficient K
  exact ⟨isPHypergraph_pg2Hypergraph K, h3, h4, hstr, hns, hnepi⟩

/-- **Refutation of Corollary 3.4 and Corollary 4.3,
converse direction on affine planes `AG(2, K)`** for every field `K` with `2 < ENat.card K`. -/
theorem refute_cor2affine_converse (K : Type u) [Field K] (hK : (2 : ℕ∞) < ENat.card K) :
    let H := ag2Hypergraph K
    let H_Y := edgeDisjointUnion H
    let f := HypergraphIso.refl H
    let g := edgeDisjointProj H
    IsPHypergraph H 2 ∧ IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
    g.IsStrongEpi ∧
    ¬Function.Surjective (inducedSemigroupMap f g) ∧
    ¬(inducedAutomatonHom f g).IsEpi := by
  intro H H_Y f g
  have hH_p2 := isPHypergraph_ag2Hypergraph K hK
  have hH_eff := isEffective_ag2Hypergraph K hK
  have hH_2def := hasPDefinableEdges_ag2Hypergraph K hK
  have hHY_eff := isEffective_edgeDisjointUnion H
  have hHY_2def : HasPDefinableEdges H_Y 2 :=
    hasPDefinableEdges_edgeDisjointUnion (by omega) hH_2def.edge_card_ge
  have hg_str := edgeDisjointProj_isStrongEpi hH_eff
  have hns : ¬Function.Surjective (inducedHom f g) :=
    not_surjective_inducedHom_edgeDisjointProj hH_p2
  have hns_semi : ¬Function.Surjective (inducedSemigroupMap f g) := fun h ↦
    hns ((surjective_inducedSemigroupMap_iff f g).mp h)
  have hnepi : ¬(inducedAutomatonHom f g).IsEpi := fun h ↦ by
    have hs := (AutomatonHom.isEpi_iff.mp h).2.1
    rw [inducedAutomatonHom_semigroupMap] at hs
    exact hns_semi hs
  exact ⟨hH_p2, hHY_eff, hHY_2def, hg_str, hns_semi, hnepi⟩

/-- **Refutation of Corollary 3.4, forward direction `(1) ↛ (2)` and
`(1) ↛ (3)` on projective planes**: `P_s` is a surjective semigroup homomorphism and `γ` is an
automaton epimorphism, yet `g` is NOT a strong epimorphism (so `γ` is not a strong automaton
epimorphism). -/
theorem refute_cor01planes_forward_pg2 :
    ∃ (X Y Y₁ : Type) (H_X : Hypergraph X) (H_Y : Hypergraph Y) (H_Y₁ : Hypergraph Y₁)
      (f : HypergraphIso H_X H_X) (g : HypergraphHom H_Y H_Y₁),
      IsPHypergraph H_X 2 ∧ IsPHypergraph H_Y₁ 2 ∧
      IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
      Function.Surjective (inducedSemigroupMap f g) ∧
      (inducedAutomatonHom f g).IsEpi ∧
      ¬g.IsStrongEpi ∧ ¬(inducedAutomatonHom f g).IsStrongEpi := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h23 : ENat.card (ZMod 2) < ENat.card (ZMod 3) := by
    rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, ZMod.card, ZMod.card]
    norm_num
  let H_X := pg2Hypergraph (ZMod 2)
  let H_Y₁ := pg2Hypergraph (ZMod 3)
  let H_Y := homProductHypergraph H_X H_Y₁
  let f := HypergraphIso.refl H_X
  let g := homProdEval H_X H_Y₁
  obtain ⟨hX, hY₁, hYe, hYp, hgw, hsurj_hom, hnstr⟩ :=
    refute_lem02weakimpliesstrong_fields (ZMod 2) (ZMod 3) h23
  have hpair := inducedAutomatonHom_isEpi_of_surjective_inducedHom f g hgw hsurj_hom
  have hnstr_atm : ¬(inducedAutomatonHom f g).IsStrongEpi := fun h ↦ by
    have hs := (AutomatonHom.isStrongEpi_iff.mp h).2.2
    rw [inducedAutomatonHom_outputMap] at hs
    exact hnstr hs
  exact ⟨_, _, _, H_X, H_Y, H_Y₁, f, g, hX, hY₁, hYe, hYp, hpair.1, hpair.2, hnstr, hnstr_atm⟩

/-- **Refutation of Corollary 3.4, forward direction on affine planes**:
taking `H_X = H_X₁ = AG(2, 3)` (lines of size 3) and `H_Y₁ = PG(2, 3)` (lines of size 4), `γ` is
an automaton epimorphism and `P_s` is surjective, yet `g` is NOT a strong epimorphism. -/
theorem refute_cor01planes_forward_ag2 :
    ∃ (X Y Y₁ : Type) (H_X : Hypergraph X) (H_Y : Hypergraph Y) (H_Y₁ : Hypergraph Y₁)
      (f : HypergraphIso H_X H_X) (g : HypergraphHom H_Y H_Y₁),
      IsPHypergraph H_X 2 ∧ IsPHypergraph H_Y₁ 2 ∧
      IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
      Function.Surjective (inducedSemigroupMap f g) ∧
      (inducedAutomatonHom f g).IsEpi ∧
      ¬g.IsStrongEpi ∧ ¬(inducedAutomatonHom f g).IsStrongEpi := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : ENat.card (ZMod 3) = 3 := by
    rw [ENat.card_eq_coe_fintype_card, ZMod.card]; rfl
  have h2lt : (2 : ℕ∞) < ENat.card (ZMod 3) := by rw [h3]; norm_num
  let H_X := ag2Hypergraph (ZMod 3)
  let H_Y₁ := pg2Hypergraph (ZMod 3)
  let H_Y := homProductHypergraph H_X H_Y₁
  let f := HypergraphIso.refl H_X
  let g := homProdEval H_X H_Y₁
  have hX := isPHypergraph_ag2Hypergraph (ZMod 3) h2lt
  have hY₁ := isPHypergraph_pg2Hypergraph (ZMod 3)
  have hgw := homProdEval_isWeakEpi (H_X := H_X) (isEffective_pg2Hypergraph (ZMod 3))
  have hsurj_hom := surjective_inducedHom_homProdEval H_X H_Y₁
  have hpair := inducedAutomatonHom_isEpi_of_surjective_inducedHom f g hgw hsurj_hom
  have hM : ∀ e ∈ H_X.edgeSet, e.encard ≤ 3 := by
    intro e he
    obtain ⟨p₀, v, hv, rfl⟩ := (mem_ag2Hypergraph_edgeSet_iff (ZMod 3)).mp he
    rw [ag2Line_encard hv, h3]
  have hbig : ∃ l₁ ∈ H_Y₁.edgeSet, (3 : ℕ∞) < l₁.encard := by
    have ha : (![0, 0, 1] : Fin 3 → ZMod 3) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
    refine ⟨pg2Line (ZMod 3) ![0, 0, 1], pg2Line_mem_edgeSet (ZMod 3) ha, ?_⟩
    rw [pg2Line_encard (ZMod 3) ha, h3]; norm_num
  have hnstr := not_isStrongEpi_homProdEval hM hbig
  have hnstr_atm : ¬(inducedAutomatonHom f g).IsStrongEpi := fun h ↦ by
    have hs := (AutomatonHom.isStrongEpi_iff.mp h).2.2
    rw [inducedAutomatonHom_outputMap] at hs
    exact hnstr hs
  exact ⟨_, _, _, H_X, H_Y, H_Y₁, f, g, hX, hY₁,
    isEffective_homProductHypergraph (isEffective_ag2Hypergraph (ZMod 3) h2lt),
    hasPDefinableEdges_homProductHypergraph (by omega) (hasPDefinableEdges_ag2Hypergraph _ h2lt),
    hpair.1, hpair.2, hnstr, hnstr_atm⟩

/-- **Refutation of Proposition 4.1 (`\label{prop0state0rigid}`, `main.tex:895-905`), Parts 1–2**:
without Theorem 3.3's unbounded-image hypothesis `V`, for every `p ≥ 1` there exists an automaton
epimorphism `γ : Atm(H_X, H_Y) → Atm(H_X₁, H_Y₁)` between effective hypergraphs with `p`-definable
edges whose state map `f` is NOT injective, with `|X| ≠ |X₁|` and `|E(H_X)| ≠ |E(H_X₁)|`. -/
theorem refute_prop0state0rigid_part1 {p : ℕ} (hp : 1 ≤ p) :
    ∃ (H_X : Hypergraph (Fin (p + 1) × Fin (p + 1))) (H_X₁ : Hypergraph (Fin (p + 1)))
      (γ : AutomatonHom H_X H_X H_X₁ H_X₁),
      IsEffective H_X ∧ HasPDefinableEdges H_X p ∧
      IsEffective H_X₁ ∧ HasPDefinableEdges H_X₁ p ∧
      γ.IsEpi ∧ ¬Function.Injective γ.stateMap ∧
      Cardinal.mk (Fin (p + 1) × Fin (p + 1)) ≠ Cardinal.mk (Fin (p + 1)) ∧
      Cardinal.mk H_X.edgeSet ≠ Cardinal.mk H_X₁.edgeSet := by
  let n := p + 1
  let H_X := fiberHypergraph n
  let H_X₁ := singleEdgeHypergraph n
  let z0 : Fin n := ⟨0, Nat.succ_pos p⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hfiber_const :
      ∀ (φ : HypergraphHom H_X H_X) (i j : Fin n), (φ (i, j)).1 = (φ (i, z0)).1 := by
    intro φ i j
    obtain ⟨s, hs, hsub⟩ := isBounded_iff.mp
      (φ.map_edge ((mem_fiberHypergraph_edgeSet_iff n {z : Fin n × Fin n | z.1 = i}).mpr ⟨i, rfl⟩))
    obtain ⟨k, rfl⟩ := (mem_fiberHypergraph_edgeSet_iff n s).mp hs
    have h1 : (φ (i, j)).1 = k := hsub (Set.mem_image_of_mem φ rfl)
    have h2 : (φ (i, z0)).1 = k := hsub (Set.mem_image_of_mem φ rfl)
    exact h1.trans h2.symm
  let projHom : HypergraphHom H_X H_X₁ :=
    { toFun := Prod.fst
      map_edge' := fun _ _ ↦ isBounded_iff.mpr ⟨Set.univ,
        (mem_singleEdgeHypergraph_edgeSet_iff n _).mpr rfl, Set.subset_univ _⟩ }
  let mkSingle : (Fin n → Fin n) → HypergraphHom H_X₁ H_X₁ := fun h ↦
    { toFun := h
      map_edge' := fun _ _ ↦ isBounded_iff.mpr ⟨Set.univ,
        (mem_singleEdgeHypergraph_edgeSet_iff n _).mpr rfl, Set.subset_univ _⟩ }
  let mkSingleEnd : (Fin n → Fin n) → HypergraphEnd H_X₁ := fun h ↦ ⟨mkSingle h⟩
  let P_s : InputSemigroup H_X H_X →ₙ* InputSemigroup H_X₁ H_X₁ :=
    { toFun := fun s ↦ ⟨mkSingleEnd (fun i ↦ (s.endo (i, z0)).1),
        mkSingle (fun i ↦ (s.hom (i, z0)).1)⟩
      map_mul' := fun s t ↦ by
        apply InputSemigroup.ext
        · apply HypergraphEnd.ext; intro i
          simp only [InputSemigroup.mul_endo, HypergraphEnd.mul_apply, mkSingleEnd]
          exact hfiber_const t.endo.toHom (s.endo (i, z0)).1 (s.endo (i, z0)).2
        · apply HypergraphHom.ext; intro i
          simp only [InputSemigroup.mul_hom, HypergraphHom.comp_apply, HypergraphEnd.coe_toHom,
            mkSingleEnd]
          exact hfiber_const t.hom (s.endo (i, z0)).1 (s.endo (i, z0)).2 }
  let γ : AutomatonHom H_X H_X H_X₁ H_X₁ :=
    { stateMap := projHom
      semigroupMap := P_s
      outputMap := projHom
      comm_delta := fun ⟨i, j⟩ s ↦ hfiber_const s.endo.toHom i j
      comm_lambda := fun ⟨i, j⟩ s ↦ hfiber_const s.hom i j }
  have hγ_epi : γ.IsEpi := by
    refine AutomatonHom.isEpi_iff.mpr ⟨fun i ↦ ⟨(i, z0), rfl⟩, ?_, fun i ↦ ⟨(i, z0), rfl⟩⟩
    rintro ⟨φ₁, ψ₁⟩
    let φ : HypergraphEnd H_X :=
      ⟨{ toFun := fun z ↦ (φ₁ z.1, z0)
         map_edge' := fun s hs ↦ by
           obtain ⟨i, rfl⟩ := (mem_fiberHypergraph_edgeSet_iff n s).mp hs
           refine isBounded_iff.mpr ⟨{w | w.1 = φ₁ i},
             (mem_fiberHypergraph_edgeSet_iff n _).mpr ⟨φ₁ i, rfl⟩, ?_⟩
           rintro _ ⟨⟨a, b⟩, rfl, rfl⟩; rfl }⟩
    let ψ : HypergraphHom H_X H_X :=
      { toFun := fun z ↦ (ψ₁ z.1, z0)
        map_edge' := fun s hs ↦ by
          obtain ⟨i, rfl⟩ := (mem_fiberHypergraph_edgeSet_iff n s).mp hs
          refine isBounded_iff.mpr ⟨{w | w.1 = ψ₁ i},
            (mem_fiberHypergraph_edgeSet_iff n _).mpr ⟨ψ₁ i, rfl⟩, ?_⟩
          rintro _ ⟨⟨a, b⟩, rfl, rfl⟩; rfl }
    refine ⟨⟨φ, ψ⟩, ?_⟩
    ext i
    · rfl
    · rfl
  have hninj : ¬Function.Injective γ.stateMap := by
    intro hinj
    have h := hinj (a₁ := (z0, z0)) (a₂ := (z0, z1)) rfl
    have := congrArg (fun z : Fin n × Fin n ↦ z.2.val) h
    exact Nat.zero_ne_one this
  have hcard_v : Cardinal.mk (Fin n × Fin n) ≠ Cardinal.mk (Fin n) := by
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_fin]
    intro h
    have hnat : n * n = n := Nat.cast_injective h
    have hlt : n < n * n := by
      calc n = n * 1 := (Nat.mul_one n).symm
        _ < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hcard_e : Cardinal.mk H_X.edgeSet ≠ Cardinal.mk H_X₁.edgeSet := by
    have hHX_e : H_X.edgeSet = (fun i : Fin n ↦ ({z : Fin n × Fin n | z.1 = i} : Set _)) ''
        Set.univ := by
      ext s
      simp only [H_X, mem_fiberHypergraph_edgeSet_iff, Set.mem_image, Set.mem_univ, true_and,
        eq_comm]
    have hinj_e : Function.Injective (fun i : Fin n ↦ ({z : Fin n × Fin n | z.1 = i} : Set _)) := by
      intro i j hij
      change ({z : Fin n × Fin n | z.1 = i} : Set _) = {z | z.1 = j} at hij
      have hmem : (i, z0) ∈ ({z : Fin n × Fin n | z.1 = i} : Set _) := rfl
      rw [hij] at hmem
      exact hmem
    have hcard_HX : Cardinal.mk H_X.edgeSet = n := by
      rw [hHX_e, Cardinal.mk_image_eq hinj_e, Cardinal.mk_univ, Cardinal.mk_fintype,
        Fintype.card_fin]
    have hcard_HX₁ : Cardinal.mk H_X₁.edgeSet = 1 := by
      have : H_X₁.edgeSet = {Set.univ} := by
        ext s; exact mem_singleEdgeHypergraph_edgeSet_iff n s
      rw [this, Cardinal.mk_singleton]
    rw [hcard_HX, hcard_HX₁]
    intro h
    have hnat : n = 1 := by exact_mod_cast h
    omega
  exact ⟨H_X, H_X₁, γ, isEffective_fiberHypergraph n,
    hasPDefinableEdges_fiberHypergraph hp (le_refl _), isEffective_singleEdgeHypergraph n,
    hasPDefinableEdges_singleEdgeHypergraph (le_refl _), hγ_epi, hninj, hcard_v, hcard_e⟩

/-- **Refutation of Proposition 4.1 (`\label{prop0state0rigid}`, `main.tex:906-909, 926`), Part 3
(quotient determination `H_Y₁ ≃ H_Y / g`)**: even when `H_X = H_X₁ = PG(2, 2)` and
`H_Y₁ = PG(2, 3)` are classical projective planes, `f = id`, and `γ` is an automaton epimorphism
satisfying `HasUnboundedImageSet`, `H_Y / g` is NOT isomorphic to `H_Y₁`. -/
theorem refute_prop0state0rigid_quotient :
    ∃ (X Y Y₁ : Type) (H_X : Hypergraph X) (H_Y : Hypergraph Y) (H_Y₁ : Hypergraph Y₁)
      (γ : AutomatonHom H_X H_Y H_X H_Y₁),
      IsPHypergraph H_X 2 ∧ IsPHypergraph H_Y₁ 2 ∧
      IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
      γ.IsEpi ∧
      IsEmpty (HypergraphIso (quotientHypergraph H_Y γ.outputMap) H_Y₁) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : ENat.card (ZMod 2) = 2 := by rw [ENat.card_eq_coe_fintype_card, ZMod.card]; rfl
  have h3 : ENat.card (ZMod 3) = 3 := by rw [ENat.card_eq_coe_fintype_card, ZMod.card]; rfl
  let H_X := pg2Hypergraph (ZMod 2)
  let H_Y₁ := pg2Hypergraph (ZMod 3)
  let H_Y := homProductHypergraph H_X H_Y₁
  let f := HypergraphIso.refl H_X
  let g := homProdEval H_X H_Y₁
  have hne_X : Nonempty (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := ⟨pg2E0 (ZMod 2)⟩
  have hpair := inducedAutomatonHom_isEpi_of_surjective_inducedHom f g
    (homProdEval_isWeakEpi (isEffective_pg2Hypergraph (ZMod 3)))
    (surjective_inducedHom_homProdEval H_X H_Y₁)
  have hM : ∀ e ∈ H_X.edgeSet, e.encard ≤ 3 := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := (mem_pg2Hypergraph_edgeSet_iff (ZMod 2)).mp he
    rw [pg2Line_encard (ZMod 2) ha, h2]; norm_num
  have hbig : ∃ l₁ ∈ H_Y₁.edgeSet, (3 : ℕ∞) < l₁.encard := by
    have ha : (![0, 0, 1] : Fin 3 → ZMod 3) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
    refine ⟨pg2Line (ZMod 3) ![0, 0, 1], pg2Line_mem_edgeSet (ZMod 3) ha, ?_⟩
    rw [pg2Line_encard (ZMod 3) ha, h3]; norm_num
  have hemp : IsEmpty (HypergraphIso (quotientHypergraph H_Y (inducedAutomatonHom f g).outputMap)
      H_Y₁) := by
    rw [inducedAutomatonHom_outputMap]
    exact isEmpty_iso_quotient_homProdEval hM hbig
  exact ⟨_, _, _, H_X, H_Y, H_Y₁, inducedAutomatonHom f g,
    isPHypergraph_pg2Hypergraph (ZMod 2), isPHypergraph_pg2Hypergraph (ZMod 3),
    isEffective_homProductHypergraph (isEffective_pg2Hypergraph (ZMod 2)),
    hasPDefinableEdges_homProductHypergraph (by omega) (hasPDefinableEdges_pg2Hypergraph (ZMod 2)),
    hpair.2, hemp⟩

/-- **Refutation of Proposition 4.2 (`\label{prop1proj1planes}`, `main.tex:949-958`), converse
direction** for EVERY field `K`: `f ∈ Aut(PG(2, K)) ≃* PΓL(3, K)` and `g` strong epimorphism do
NOT imply that `inducedAutomatonHom f g` is an automaton epimorphism. -/
theorem refute_prop1proj1planes_converse (K : Type u) [Field K] :
    let H := pg2Hypergraph K
    let H_Y := edgeDisjointUnion H
    let f := HypergraphIso.refl H
    let g := edgeDisjointProj H
    IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
    g.IsStrongEpi ∧
    ¬(inducedAutomatonHom f g).IsEpi := by
  intro H H_Y f g
  obtain ⟨-, h3, h4, hstr, -, hnepi⟩ := refute_cor01planes_converse_pg2 K
  exact ⟨h3, h4, hstr, hnepi⟩

/-- **Refutation of Proposition 4.2 (`\label{prop1proj1planes}`, `main.tex:949-958`), forward
direction** for EVERY finite field `K` (every prime power `q = Fintype.card K`): taking
`H_Y₁ = singleEdgeHypergraph (q + 2)` (effective with `2`-definable edges) and
`H_Y = homProductHypergraph (pg2Hypergraph K) H_Y₁`, `γ` IS an automaton epimorphism, yet `g` is
NOT a strong epimorphism. -/
theorem refute_prop1proj1planes_forward (K : Type u) [Field K] [Fintype K] :
    let H_X := pg2Hypergraph K
    let H_Y₁ := singleEdgeHypergraph (Fintype.card K + 2)
    let H_Y := homProductHypergraph H_X H_Y₁
    let f := HypergraphIso.refl H_X
    let g := homProdEval H_X H_Y₁
    IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
    IsEffective H_Y₁ ∧ HasPDefinableEdges H_Y₁ 2 ∧
    (inducedAutomatonHom f g).IsEpi ∧
    ¬g.IsStrongEpi := by
  intro H_X H_Y₁ H_Y f g
  have h2q : 2 ≤ Fintype.card K := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hne_X : Nonempty (ℙ K (Fin 3 → K)) := ⟨pg2E0 K⟩
  have hgw := homProdEval_isWeakEpi (H_X := H_X)
    (isEffective_singleEdgeHypergraph (Fintype.card K + 2))
  have hpair := inducedAutomatonHom_isEpi_of_surjective_inducedHom f g hgw
    (surjective_inducedHom_homProdEval H_X H_Y₁)
  have hM : ∀ e ∈ H_X.edgeSet, e.encard ≤ (Fintype.card K : ℕ∞) + 1 := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := (mem_pg2Hypergraph_edgeSet_iff K).mp he
    rw [pg2Line_encard K ha, ENat.card_eq_coe_fintype_card]
  have hbig : ∃ l₁ ∈ H_Y₁.edgeSet, (Fintype.card K : ℕ∞) + 1 < l₁.encard := by
    refine ⟨Set.univ, (mem_singleEdgeHypergraph_edgeSet_iff _ _).mpr rfl, ?_⟩
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by omega : Fintype.card K + 1 < Fintype.card K + 2)
  exact ⟨isEffective_homProductHypergraph (isEffective_pg2Hypergraph K),
    hasPDefinableEdges_homProductHypergraph (by omega) (hasPDefinableEdges_pg2Hypergraph K),
    isEffective_singleEdgeHypergraph _,
    hasPDefinableEdges_singleEdgeHypergraph (by omega),
    hpair.2, not_isStrongEpi_homProdEval hM hbig⟩

/-- **Refutation of Corollary 4.3 (`\label{cor2affine}`, `main.tex:978-985`), forward direction**
for EVERY finite field `K` with `2 < Fintype.card K`: taking `H_Y₁ = singleEdgeHypergraph (q + 1)`
and `H_Y = homProductHypergraph (ag2Hypergraph K) H_Y₁`, `γ` IS an automaton epimorphism, yet `g`
is NOT a strong epimorphism. -/
theorem refute_cor2affine_forward (K : Type u) [Field K] [Fintype K] (hK : 2 < Fintype.card K) :
    let H_X := ag2Hypergraph K
    let H_Y₁ := singleEdgeHypergraph (Fintype.card K + 1)
    let H_Y := homProductHypergraph H_X H_Y₁
    let f := HypergraphIso.refl H_X
    let g := homProdEval H_X H_Y₁
    IsPHypergraph H_X 2 ∧
    IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
    IsEffective H_Y₁ ∧ HasPDefinableEdges H_Y₁ 2 ∧
    (inducedAutomatonHom f g).IsEpi ∧
    ¬g.IsStrongEpi := by
  intro H_X H_Y₁ H_Y f g
  have hK' : (2 : ℕ∞) < ENat.card K := by
    rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hK
  have hgw := homProdEval_isWeakEpi (H_X := H_X)
    (isEffective_singleEdgeHypergraph (Fintype.card K + 1))
  have hpair := inducedAutomatonHom_isEpi_of_surjective_inducedHom f g hgw
    (surjective_inducedHom_homProdEval H_X H_Y₁)
  have hM : ∀ e ∈ H_X.edgeSet, e.encard ≤ (Fintype.card K : ℕ∞) := by
    intro e he
    obtain ⟨p₀, v, hv, rfl⟩ := (mem_ag2Hypergraph_edgeSet_iff K).mp he
    rw [ag2Line_encard hv, ENat.card_eq_coe_fintype_card]
  have hbig : ∃ l₁ ∈ H_Y₁.edgeSet, (Fintype.card K : ℕ∞) < l₁.encard := by
    refine ⟨Set.univ, (mem_singleEdgeHypergraph_edgeSet_iff _ _).mpr rfl, ?_⟩
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by omega : Fintype.card K < Fintype.card K + 1)
  exact ⟨isPHypergraph_ag2Hypergraph K hK',
    isEffective_homProductHypergraph (isEffective_ag2Hypergraph K hK'),
    hasPDefinableEdges_homProductHypergraph (by omega) (hasPDefinableEdges_ag2Hypergraph K hK'),
    isEffective_singleEdgeHypergraph _,
    hasPDefinableEdges_singleEdgeHypergraph (by omega),
    hpair.2, not_isStrongEpi_homProdEval hM hbig⟩

/-- **Refutation of Proposition 4.4 (`\label{prop0epi1mono}`, `main.tex:1013-1026`), Reason A
(non-surjective state map)**: there exists a valid morphism `γ = (f, P_s, g)` in `HAtm` (with
effective `2`-definable hypergraphs) whose state map `f` is not surjective, so no morphism
`ε = (f, P_s', g')` with the same state component `f` can be an epimorphism. -/
theorem refute_prop0epi1mono_non_surj_state :
    let H₃ := singleEdgeHypergraph 3
    let H₄ := singleEdgeHypergraph 4
    ∃ γ : AutomatonHom H₃ H₃ H₄ H₄,
      IsEffective H₃ ∧ HasPDefinableEdges H₃ 2 ∧
      IsEffective H₄ ∧ HasPDefinableEdges H₄ 2 ∧
      ∀ (Y' : Type u) (H_Y' : Hypergraph Y') (ε : AutomatonHom H₃ H₃ H₄ H_Y'),
        ε.stateMap = γ.stateMap → ¬ε.IsEpi := by
  intro H₃ H₄
  let f : HypergraphHom H₃ H₄ :=
    { toFun := Fin.castSucc
      map_edge' := fun _ _ ↦ isBounded_iff.mpr ⟨Set.univ,
        (mem_singleEdgeHypergraph_edgeSet_iff 4 _).mpr rfl, Set.subset_univ _⟩ }
  let ext4 : (Fin 3 → Fin 3) → (Fin 4 → Fin 4) := fun h j ↦
    if hj : j.val < 3 then (h ⟨j.val, hj⟩).castSucc else Fin.last 3
  have hext4_cast : ∀ (h : Fin 3 → Fin 3) (i : Fin 3), ext4 h i.castSucc = (h i).castSucc := by
    intro h i
    simp only [ext4, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
  have hext4_last : ∀ (h : Fin 3 → Fin 3), ext4 h (Fin.last 3) = Fin.last 3 := by
    intro h; simp [ext4]
  let mkHom4 : (Fin 4 → Fin 4) → HypergraphHom H₄ H₄ := fun h ↦
    { toFun := h
      map_edge' := fun _ _ ↦ isBounded_iff.mpr ⟨Set.univ,
        (mem_singleEdgeHypergraph_edgeSet_iff 4 _).mpr rfl, Set.subset_univ _⟩ }
  let mkEnd4 : (Fin 4 → Fin 4) → HypergraphEnd H₄ := fun h ↦ ⟨mkHom4 h⟩
  let P_s : InputSemigroup H₃ H₃ →ₙ* InputSemigroup H₄ H₄ :=
    { toFun := fun s ↦ ⟨mkEnd4 (ext4 s.endo), mkHom4 (ext4 s.hom)⟩
      map_mul' := fun s t ↦ by
        apply InputSemigroup.ext
        · apply HypergraphEnd.ext; intro j
          simp only [InputSemigroup.mul_endo, HypergraphEnd.mul_apply, mkEnd4]
          change ext4 (fun x ↦ (s.endo * t.endo) x) j = ext4 t.endo (ext4 s.endo j)
          by_cases hj : j.val < 3
          · have hjeq : j = (⟨j.val, hj⟩ : Fin 3).castSucc := Fin.ext rfl
            rw [hjeq, hext4_cast, hext4_cast, hext4_cast, HypergraphEnd.mul_apply]
          · have hjeq : j = Fin.last 3 := Fin.ext (by simp [Fin.last]; omega)
            rw [hjeq, hext4_last, hext4_last, hext4_last]
        · apply HypergraphHom.ext; intro j
          simp only [InputSemigroup.mul_hom, HypergraphHom.comp_apply, mkEnd4]
          change ext4 (fun x ↦ (t.hom.comp s.endo.toHom) x) j = ext4 t.hom (ext4 s.endo j)
          by_cases hj : j.val < 3
          · have hjeq : j = (⟨j.val, hj⟩ : Fin 3).castSucc := Fin.ext rfl
            rw [hjeq, hext4_cast, hext4_cast, hext4_cast, HypergraphHom.comp_apply,
              HypergraphEnd.coe_toHom]
          · have hjeq : j = Fin.last 3 := Fin.ext (by simp [Fin.last]; omega)
            rw [hjeq, hext4_last, hext4_last, hext4_last] }
  let γ : AutomatonHom H₃ H₃ H₄ H₄ :=
    { stateMap := f
      semigroupMap := P_s
      outputMap := f
      comm_delta := fun x s ↦ (hext4_cast s.endo x).symm
      comm_lambda := fun x s ↦ (hext4_cast s.hom x).symm }
  refine ⟨γ, isEffective_singleEdgeHypergraph 3,
    hasPDefinableEdges_singleEdgeHypergraph (by omega), isEffective_singleEdgeHypergraph 4,
    hasPDefinableEdges_singleEdgeHypergraph (by omega), fun Y' H_Y' ε hst hε ↦ ?_⟩
  have hsurj : Function.Surjective f := by
    change ε.stateMap = f at hst
    rw [← hst]
    exact (AutomatonHom.isEpi_iff.mp hε).1
  obtain ⟨i, hi⟩ := hsurj (Fin.last 3)
  have hval : i.val = 3 := congrArg Fin.val hi
  omega

/-- **Refutation of Proposition 4.4 (`\label{prop0epi1mono}`, `main.tex:1013-1026`), Reason B
(constant output map, even when `f = id` is an isomorphism)**: there exists a valid morphism
`γ = (id, P_s, const 0)` in `HAtm` between effective `2`-definable hypergraphs that admits NO
epi-mono factorisation through ANY effective `2`-definable hypergraph `H_Y'` in any universe `u`. -/
theorem refute_prop0epi1mono_constant_output :
    let H₃ := singleEdgeHypergraph 3
    ∃ γ : AutomatonHom H₃ H₃ H₃ H₃,
      IsEffective H₃ ∧ HasPDefinableEdges H₃ 2 ∧
      γ.stateMap = HypergraphHom.id H₃ ∧
      ∀ (Y' : Type u) (H_Y' : Hypergraph Y')
        (ε : AutomatonHom H₃ H₃ H₃ H_Y') (μ : AutomatonHom H₃ H_Y' H₃ H₃),
        IsEffective H_Y' → HasPDefinableEdges H_Y' 2 →
        ε.IsEpi → μ.IsMono →
        (∀ y, μ.outputMap (ε.outputMap y) = γ.outputMap y) → False := by
  intro H₃
  have h3_eff := isEffective_singleEdgeHypergraph 3
  have h3_2def : HasPDefinableEdges H₃ 2 := hasPDefinableEdges_singleEdgeHypergraph (by omega)
  let c0 : HypergraphHom H₃ H₃ := HypergraphHom.const H₃ h3_eff (0 : Fin 3)
  let P_s : InputSemigroup H₃ H₃ →ₙ* InputSemigroup H₃ H₃ :=
    { toFun := fun s ↦ ⟨s.endo, c0⟩
      map_mul' := fun s t ↦ by
        ext x
        · simp only [InputSemigroup.mul_endo]
        · simp only [InputSemigroup.mul_hom, HypergraphHom.comp_apply, c0,
            HypergraphHom.const_apply] }
  let γ : AutomatonHom H₃ H₃ H₃ H₃ :=
    { stateMap := HypergraphHom.id H₃
      semigroupMap := P_s
      outputMap := c0
      comm_delta := fun _ _ ↦ by simp only [HypergraphHom.id_apply]; rfl
      comm_lambda := fun _ _ ↦ by simp only [HypergraphHom.id_apply, P_s, MulHom.coe_mk, c0,
        HypergraphHom.const_apply] }
  refine ⟨γ, h3_eff, h3_2def, rfl, fun Y' H_Y' ε μ hY'_eff hY'_2def hε hμ hfac ↦ ?_⟩
  have hsurj : Function.Surjective ε.outputMap := (AutomatonHom.isEpi_iff.mp hε).2.2
  have hinj : Function.Injective μ.outputMap := (AutomatonHom.isMono_iff.mp hμ).2.2
  let y₀' : Y' := ε.outputMap 0
  have hsub : ∀ y' : Y', y' = y₀' := by
    intro y'
    obtain ⟨y, rfl⟩ := hsurj y'
    apply hinj
    rw [hfac y, hfac 0]
    simp only [γ, c0, HypergraphHom.const_apply]
  obtain ⟨e', he', -⟩ := isEffective_iff.mp hY'_eff y₀'
  have hge3 : (3 : ℕ∞) ≤ e'.encard := hY'_2def.edge_card_ge e' he'
  have hle1 : e'.encard ≤ 1 := by
    calc e'.encard ≤ ({y₀'} : Set Y').encard := Set.encard_le_encard (fun y _ ↦ hsub y)
      _ = 1 := Set.encard_singleton y₀'
  exact absurd (le_trans hge3 hle1) (by decide)

/-- **Refutation of the intermediate claim `main.tex:1030`** in the proof of Proposition 4.4: the
image hypergraph `g(H_Y)` of a hypergraph homomorphism `g : H_Y → H_Y₁` between effective
`2`-definable hypergraphs need NOT have `2`-definable edges. -/
theorem refute_imageHypergraph_pDefinable :
    let H₃ := singleEdgeHypergraph 3
    let g : HypergraphHom H₃ H₃ :=
      HypergraphHom.const H₃ (isEffective_singleEdgeHypergraph 3) (0 : Fin 3)
    IsEffective H₃ ∧ HasPDefinableEdges H₃ 2 ∧
    ¬HasPDefinableEdges (imageHypergraph H₃ g) 2 := by
  intro H₃ g
  refine ⟨isEffective_singleEdgeHypergraph 3, hasPDefinableEdges_singleEdgeHypergraph (by omega),
    fun hp ↦ ?_⟩
  have hedge : Set.rangeFactorization g '' (Set.univ : Set (Fin 3)) ∈
      (imageHypergraph H₃ g).edgeSet := by
    rw [imageHypergraph_edgeSet]
    exact Set.mem_image_of_mem _ ((mem_singleEdgeHypergraph_edgeSet_iff 3 _).mpr rfl)
  have hge3 := hp.edge_card_ge _ hedge
  let y0 : Set.range g := ⟨0, 0, HypergraphHom.const_apply H₃ _ 0 0⟩
  have himg : Set.rangeFactorization g '' (Set.univ : Set (Fin 3)) = {y0} := by
    ext ⟨y, hy⟩
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff, y0]
    constructor
    · rintro ⟨x, hx⟩
      apply Subtype.ext
      have hx' : g x = y := congrArg Subtype.val hx
      exact hx'.symm.trans (HypergraphHom.const_apply H₃ _ 0 x)
    · intro h
      refine ⟨0, Subtype.ext ?_⟩
      exact (HypergraphHom.const_apply H₃ _ 0 0).trans (congrArg Subtype.val h).symm
  rw [himg, Set.encard_singleton] at hge3
  exact absurd hge3 (by decide)

end Refutations

section NonVacuityWitnesses

/-- Disjoint union of two copies of a hypergraph `H` (`Bool × X` with edges `{b} × e`), used as a
non-degenerate `2`-to-`1` output compression witness. -/
def twoCopyHypergraph {X : Type u} (H : Hypergraph X) : Hypergraph (Bool × X) :=
  ofEdges {s | ∃ (b : Bool) (e : Set X), e ∈ H.edgeSet ∧ s = (fun x ↦ (b, x)) '' e}

theorem mem_twoCopyHypergraph_edgeSet_iff {X : Type u} (H : Hypergraph X) (s : Set (Bool × X)) :
    s ∈ (twoCopyHypergraph H).edgeSet ↔
      ∃ (b : Bool) (e : Set X), e ∈ H.edgeSet ∧ s = (fun x ↦ (b, x)) '' e := by
  simp only [twoCopyHypergraph, ofEdges_edgeSet, Set.mem_ofPred_eq]

/-- **Joint non-vacuity witness on intended-domain objects**: for every field `K` (e.g. `ZMod 2`,
`ZMod 3`, `ℚ`), there exist a non-identity collineation `f ∈ Aut(PG(2, K))` (swapping homogeneous
coordinates `0` and `1`) and a non-injective `2`-to-`1` strong epimorphism
`g : twoCopyHypergraph (PG(2, K)) → PG(2, K)` with a section `s`, simultaneously satisfying ALL
standing and local hypotheses of `main_general_corrected_tfae`,
`inducedAutomatonHom_isEpi_of_section`, `isStrongEpi_of_surjective_inducedHom_of_card_eq_succ`
(when `ENat.card K = 2`), and `state_rigidity_and_edge_card_le`. -/
theorem nonvacuity_main_general_repaired (K : Type u) [Field K] :
    let H := pg2Hypergraph K
    let H_Y := twoCopyHypergraph H
    ∃ (f : HypergraphAut H) (g : HypergraphHom H_Y H) (s : HypergraphHom H H_Y),
      IsPHypergraph H 2 ∧
      IsEffective H_Y ∧ HasPDefinableEdges H_Y 2 ∧
      f ≠ 1 ∧ ¬Function.Injective g ∧
      g.comp s = HypergraphHom.id H ∧
      g.IsStrongEpi ∧
      Function.Surjective (inducedSemigroupMap f g) ∧
      (inducedAutomatonHom f g).IsStrongEpi := by
  intro H H_Y
  let swapLin : (Fin 3 → K) ≃ (Fin 3 → K) :=
    { toFun := fun v ↦ ![v 1, v 0, v 2]
      invFun := fun v ↦ ![v 1, v 0, v 2]
      left_inv := fun v ↦ funext fun i ↦ by match i with | 0 => rfl | 1 => rfl | 2 => rfl
      right_inv := fun v ↦ funext fun i ↦ by match i with | 0 => rfl | 1 => rfl | 2 => rfl }
  let swapG : GammaL3 K :=
    { ringEquiv := RingEquiv.refl K
      linearEquiv := swapLin
      map_add' := fun u v ↦ funext fun i ↦ by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
      map_smul' := fun r v ↦ funext fun i ↦ by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl }
  let f : HypergraphAut H := GammaL3.toAutHom K swapG
  have hf_ne_one : f ≠ 1 := by
    intro h1
    let e0 : ℙ K (Fin 3 → K) :=
      Projectivization.mk K ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))
    have hpt := congrFun (congrArg DFunLike.coe h1) e0
    rw [HypergraphAut.one_apply, GammaL3.toAutHom_apply, GammaL3.toProjMap_mk] at hpt
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hpt
    have h0 := congrFun hc 0
    simp [swapG, swapLin, Units.smul_def] at h0
  let g : HypergraphHom H_Y H :=
    { toFun := Prod.snd
      map_edge' := fun t ht ↦ by
        obtain ⟨b, e, he, rfl⟩ := (mem_twoCopyHypergraph_edgeSet_iff H t).mp ht
        refine isBounded_iff.mpr ⟨e, he, ?_⟩
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hx }
  let s : HypergraphHom H H_Y :=
    { toFun := fun x ↦ (false, x)
      map_edge' := fun e he ↦ isBounded_iff.mpr ⟨(fun x ↦ (false, x)) '' e,
        (mem_twoCopyHypergraph_edgeSet_iff H _).mpr ⟨false, e, he, rfl⟩, Subset.rfl⟩ }
  have hgs : g.comp s = HypergraphHom.id H := by
    ext x; simp only [HypergraphHom.comp_apply, HypergraphHom.id_apply]; rfl
  have hHY_eff : IsEffective H_Y := by
    refine isEffective_iff.mpr fun ⟨b, x⟩ ↦ ?_
    obtain ⟨e, he, hxe⟩ := isEffective_iff.mp (isEffective_pg2Hypergraph K) x
    exact ⟨(fun x ↦ (b, x)) '' e,
      (mem_twoCopyHypergraph_edgeSet_iff H _).mpr ⟨b, e, he, rfl⟩,
      Set.mem_image_of_mem _ hxe⟩
  have hHY_2def : HasPDefinableEdges H_Y 2 :=
    { edge_card_ge := fun t ht ↦ by
        obtain ⟨b, e, he, rfl⟩ := (mem_twoCopyHypergraph_edgeSet_iff H t).mp ht
        have hinj : Function.Injective (fun x : ℙ K (Fin 3 → K) ↦ (b, x)) :=
          fun _ _ h ↦ (Prod.mk.inj h).2
        rw [hinj.injOn.encard_image]
        exact (hasPDefinableEdges_pg2Hypergraph K).edge_card_ge e he
      unique_of_subset := fun t ht t₁ ht₁ t₂ ht₂ hsub₁ hsub₂ ↦ by
        obtain ⟨b₁, e₁, he₁, rfl⟩ := (mem_twoCopyHypergraph_edgeSet_iff H t₁).mp ht₁
        obtain ⟨b₂, e₂, he₂, rfl⟩ := (mem_twoCopyHypergraph_edgeSet_iff H t₂).mp ht₂
        have hne : t.Nonempty := by rw [← Set.encard_pos, ht]; norm_num
        obtain ⟨⟨b₀, x₀⟩, hmem⟩ := hne
        obtain ⟨_, -, h1⟩ := hsub₁ hmem
        obtain ⟨_, -, h2⟩ := hsub₂ hmem
        have hb : b₁ = b₂ := (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
        subst hb
        have hinjOn : Set.InjOn Prod.snd t := by
          rintro ⟨a₁, x₁⟩ ha₁ ⟨a₂, x₂⟩ ha₂ hx
          obtain ⟨_, -, h1'⟩ := hsub₁ ha₁
          obtain ⟨_, -, h2'⟩ := hsub₁ ha₂
          exact Prod.ext ((Prod.mk.inj h1').1.symm.trans (Prod.mk.inj h2').1) hx
        have hcard : (Prod.snd '' t).encard = (2 : ℕ) := by rw [hinjOn.encard_image, ht]
        have h1' : Prod.snd '' t ⊆ e₁ := by
          rintro x ⟨z, hz, rfl⟩; obtain ⟨x', hx', rfl⟩ := hsub₁ hz; exact hx'
        have h2' : Prod.snd '' t ⊆ e₂ := by
          rintro x ⟨z, hz, rfl⟩; obtain ⟨x', hx', rfl⟩ := hsub₂ hz; exact hx'
        rw [(hasPDefinableEdges_pg2Hypergraph K).unique_of_subset _ hcard e₁ he₁ e₂ he₂ h1' h2'] }
  have hg_ninj : ¬Function.Injective g := by
    intro hinj
    have h := hinj (a₁ := (false, pg2E0 K)) (a₂ := (true, pg2E0 K)) rfl
    exact Bool.false_ne_true (congrArg Prod.fst h)
  have hg_str : g.IsStrongEpi := by
    refine HypergraphHom.isStrongEpi_iff.mpr ⟨fun x ↦ ⟨(false, x), rfl⟩, fun e he ↦ ?_⟩
    refine ⟨(fun x ↦ (false, x)) '' e,
      (mem_twoCopyHypergraph_edgeSet_iff H _).mpr ⟨false, e, he, rfl⟩, ?_⟩
    ext x; simp [g, Set.mem_image]
  have hpair := inducedAutomatonHom_isEpi_of_section f g s hgs
  have hstr_atm : (inducedAutomatonHom f g).IsStrongEpi := by
    refine AutomatonHom.isStrongEpi_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [inducedAutomatonHom_stateMap]
      intro y
      obtain ⟨x, hx⟩ := f.toEquiv.surjective y
      exact ⟨x, (HypergraphIso.toHom_apply f x).trans hx⟩
    · rw [inducedAutomatonHom_semigroupMap]; exact hpair.1
    · rw [inducedAutomatonHom_outputMap]; exact hg_str
  exact ⟨f, g, s, isPHypergraph_pg2Hypergraph K, hHY_eff, hHY_2def, hf_ne_one, hg_ninj,
    hgs, hg_str, hpair.1, hstr_atm⟩

end NonVacuityWitnesses

end Papers.arxiv_2606_19394
