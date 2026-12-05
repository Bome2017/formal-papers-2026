module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koichi Inoue, "An alternative construction
   of the $G_2(2)$-graph", arXiv:2601.12235, https://arxiv.org/abs/2601.12235. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_12235/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Papers.arxiv_2601_12235.OctonionAutomorphisms
public import Papers.arxiv_2601_12235.OctonionIdempotents
public import Papers.arxiv_2601_12235.Preliminaries

import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Rank-3 action, `srg(36, 14, 4, 6)` parameters, and `|G₂(2)| ≥ 12096`

This module proves that `RingAut (TauCeti.Octonion (ZMod 2))` acts with rank `3` on
`g2TwoGraph`, deduces `g2TwoGraph.IsSRGWith 36 14 4 6` (and `IsProperSRGWith g2TwoGraph 36 14 4 6`),
and proves the stabilizer lower bound `12096 ≤ Nat.card (RingAut (TauCeti.Octonion (ZMod 2)))`.
-/

public section

namespace Papers.arxiv_2601_12235

open Matrix

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private theorem zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private theorem vec3_dotProduct (u v : Fin 3 → ZMod 2) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private theorem cross_zero (v : Fin 3 → ZMod 2) : v ⨯₃ 0 = 0 :=
  map_zero (crossProduct v)

private theorem zero_cross (v : Fin 3 → ZMod 2) : (0 : Fin 3 → ZMod 2) ⨯₃ v = 0 :=
  LinearMap.map_zero₂ crossProduct v

private theorem baseIdempPair_eq_mkPair10 :
    baseIdempPair = mkPair10 0 0 (by simp) := by
  rw [baseIdempPair_def, mkPair10_def]
  exact ((mkPair_eq_iff _ _).mpr (Or.inl baseIdemp_def)).symm

private theorem mkPair10_eq_of_eq {v₁ w₁ v₂ w₂ : Fin 3 → ZMod 2}
    {h₁ : v₁ ⬝ᵥ w₁ = 0} {h₂ : v₂ ⬝ᵥ w₂ = 0} (hv : v₁ = v₂) (hw : w₁ = w₂) :
    mkPair10 v₁ w₁ h₁ = mkPair10 v₂ w₂ h₂ := by
  subst hv hw
  rfl

private theorem mem_mkPair10_left {v w : Fin 3 → ZMod 2} (hvw : v ⬝ᵥ w = 0) :
    (⟨1, 0, v, w⟩ : TauCeti.Octonion (ZMod 2)) ∈ mkPair10 v w hvw := by
  rw [mkPair10_def, mem_mkPair_iff]
  exact Or.inl rfl

private theorem mem_mkPair10_right {v w : Fin 3 → ZMod 2} (hvw : v ⬝ᵥ w = 0) :
    1 + (⟨1, 0, v, w⟩ : TauCeti.Octonion (ZMod 2)) ∈ mkPair10 v w hvw := by
  rw [mkPair10_def, mem_mkPair_iff]
  exact Or.inr rfl

/-- Adjacency to `baseIdempPair` characterizes pairs with `(v ≠ 0 ∧ w = 0)` or
`(v = 0 ∧ w ≠ 0)`. -/
theorem adj_baseIdempPair_mkPair_iff {v w : Fin 3 → ZMod 2} (hvw : v ⬝ᵥ w = 0) :
    g2TwoGraph.Adj baseIdempPair (mkPair10 v w hvw) ↔ (v ≠ 0 ∧ w = 0) ∨ (v = 0 ∧ w ≠ 0) := by
  let f : TauCeti.Octonion (ZMod 2) := ⟨1, 0, v, w⟩
  have hf : IsNontrivialIdempotent f := by
    simpa [f, zmod2_add_self] using mk_isNontrivialIdempotent 1 hvw
  have hne : baseIdempPair ≠ mkPair10 v w hvw ↔ ¬(v = 0 ∧ w = 0) := by
    constructor
    · rintro h ⟨rfl, rfl⟩
      exact h baseIdempPair_eq_mkPair10
    · intro h heq
      have hvw0 := congrArg (fun r ↦ (equivOrthogonalVecPairs r).1) heq
      rw [baseIdempPair_def] at hvw0
      have h0 : (equivOrthogonalVecPairs (mkPair baseIdemp isNontrivialIdempotent_baseIdemp)).1 =
          (0, 0) := by
        simpa [baseIdemp_def, zmod2_add_self] using
          equivOrthogonalVecPairs_mkPair 1 (v := 0) (w := 0) (by simp)
      have hf0 : (equivOrthogonalVecPairs (mkPair10 v w hvw)).1 = (v, w) :=
        equivOrthogonalVecPairs_mkPair10 hvw
      rw [h0, hf0] at hvw0
      exact h ⟨(Prod.ext_iff.mp hvw0).1.symm, (Prod.ext_iff.mp hvw0).2.symm⟩
  have heq_prod :
      (∃ e ∈ baseIdempPair, ∃ x ∈ mkPair10 v w hvw, e * x = 0) ↔ v = 0 ∨ w = 0 := by
    have hp1 : baseIdemp * f ≠ 0 := by
      intro h0
      have ha := congrArg TauCeti.Octonion.a h0
      simp [baseIdemp_def, f] at ha
    have hp2 : (1 + baseIdemp) * (1 + f) ≠ 0 := by
      intro h0
      have hb := congrArg TauCeti.Octonion.b h0
      simp [baseIdemp_def, f] at hb
    have hp3 : baseIdemp * (1 + f) = 0 ↔ v = 0 := by
      constructor
      · intro h0
        have hv := congrArg TauCeti.Octonion.v h0
        simpa [baseIdemp_def, f] using hv
      · intro hv
        refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, f, hv, zmod2_add_self]
    have hp4 : (1 + baseIdemp) * f = 0 ↔ w = 0 := by
      constructor
      · intro h0
        have hw := congrArg TauCeti.Octonion.w h0
        simpa [baseIdemp_def, f] using hw
      · intro hw
        refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, f, hw, zmod2_add_self]
    simp only [baseIdempPair_def, mkPair10_def, mem_mkPair_iff]
    change (∃ e, (e = baseIdemp ∨ e = 1 + baseIdemp) ∧
      ∃ x, (x = f ∨ x = 1 + f) ∧ e * x = 0) ↔ v = 0 ∨ w = 0
    simp only [or_and_right, exists_or, exists_eq_left, eq_false hp1, eq_false hp2, hp3, hp4,
      false_or, or_false]
  rw [g2TwoGraph_adj, hne, heq_prod]
  tauto

private theorem exists_orthogonal_nonzero (v : Fin 3 → ZMod 2) :
    ∃ w : Fin 3 → ZMod 2, w ≠ 0 ∧ v ⬝ᵥ w = 0 := by
  by_cases h0 : v 0 = 0
  · refine ⟨Pi.single (0 : Fin 3) (1 : ZMod 2), ?_, ?_⟩
    · intro h
      have h0' := congrFun h 0
      simp at h0'
    · simp [h0]
  · by_cases h1 : v 1 = 0
    · refine ⟨Pi.single (1 : Fin 3) (1 : ZMod 2), ?_, ?_⟩
      · intro h
        have h1' := congrFun h 1
        simp at h1'
      · simp [h1]
    · have hv0 : v 0 = 1 := (zmod2_eq_zero_or_one (v 0)).resolve_left h0
      have hv1 : v 1 = 1 := (zmod2_eq_zero_or_one (v 1)).resolve_left h1
      refine ⟨Pi.single (0 : Fin 3) (1 : ZMod 2) + Pi.single (1 : Fin 3) (1 : ZMod 2), ?_, ?_⟩
      · intro h
        have h0' := congrFun h 0
        simp at h0'
      · simp [dotProduct_add, hv0, hv1, zmod2_add_self]

private noncomputable def baseNeighbor : IdempotentPair :=
  mkPair10 ![1, 0, 0] 0 (by simp)

private noncomputable def baseNonNeighbor : IdempotentPair :=
  mkPair10 ![0, 0, 1] ![0, 1, 0] (by simp)

private theorem exists_stab_smul_baseNeighbor {p : IdempotentPair}
    (hp : g2TwoGraph.Adj baseIdempPair p) :
    ∃ g : RingAut (TauCeti.Octonion (ZMod 2)),
      g • baseIdempPair = baseIdempPair ∧ g • baseNeighbor = p := by
  have h1 : ∀ v : Fin 3 → ZMod 2, v ≠ 0 →
      ∃ g : RingAut (TauCeti.Octonion (ZMod 2)),
        g • baseIdempPair = baseIdempPair ∧
        g • mkPair10 ![0, 0, 1] 0 (by simp) = mkPair10 v 0 (by simp) := by
    intro v hv
    obtain ⟨w₀, hw₀, hvw₀⟩ := exists_orthogonal_nonzero v
    obtain ⟨A, hAv, _⟩ := exists_gl3_map_e2_e1 hv hw₀ hvw₀
    refine ⟨gl3ToOctAut A, gl3ToOctAut_smul_baseIdempPair A, ?_⟩
    rw [mkPair10_def, smul_mkPair, mkPair10_def]
    refine ((mkPair_eq_iff _ _).mpr (Or.inl ?_)).symm
    refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
    · simp [gl3ToOctAut_apply]
    · simp [gl3ToOctAut_apply]
    · simpa [gl3ToOctAut_apply] using hAv
    · simp [gl3ToOctAut_apply]
  have hbase : ∃ g₀ : RingAut (TauCeti.Octonion (ZMod 2)),
      g₀ • baseIdempPair = baseIdempPair ∧
      g₀ • mkPair10 ![0, 0, 1] 0 (by simp) = baseNeighbor :=
    h1 ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))
  obtain ⟨g₀, hg₀s, hg₀m⟩ := hbase
  rw [eq_mkPair_equiv p, adj_baseIdempPair_mkPair_iff (equivOrthogonalVecPairs p).2] at hp
  set v := (equivOrthogonalVecPairs p).1.1
  set w := (equivOrthogonalVecPairs p).1.2
  rcases hp with ⟨hv, hw0⟩ | ⟨hv0, hw⟩
  · obtain ⟨g, hgs, hgm⟩ := h1 v hv
    refine ⟨g * g₀⁻¹, ?_, ?_⟩
    · rw [mul_smul]; nth_rw 1 [← hg₀s]; rw [inv_smul_smul, hgs]
    · rw [mul_smul, ← hg₀m, inv_smul_smul, hgm, eq_mkPair_equiv p]
      exact mkPair10_eq_of_eq rfl hw0.symm
  · obtain ⟨g, hgs, hgm⟩ := h1 w hw
    refine ⟨swapVW * g * g₀⁻¹, ?_, ?_⟩
    · rw [mul_smul, mul_smul]; nth_rw 1 [← hg₀s]; rw [inv_smul_smul, hgs,
        swapVW_smul_baseIdempPair]
    · rw [mul_smul, mul_smul, ← hg₀m, inv_smul_smul, hgm, mkPair10_def, smul_mkPair,
        eq_mkPair_equiv p, mkPair10_def]
      dsimp [v] at hv0
      have hswap :
          (⟨1, 0, (equivOrthogonalVecPairs p).1.1, (equivOrthogonalVecPairs p).1.2⟩ :
            TauCeti.Octonion (ZMod 2)) = 1 + swapVW ⟨1, 0, w, 0⟩ := by
        refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [hv0, zmod2_add_self]
        rfl
      exact (mkPair_eq_iff _ _).mpr (Or.inr hswap)

private theorem exists_stab_smul_baseNonNeighbor {p : IdempotentPair}
    (hne : p ≠ baseIdempPair) (hnadj : ¬g2TwoGraph.Adj baseIdempPair p) :
    ∃ g : RingAut (TauCeti.Octonion (ZMod 2)),
      g • baseIdempPair = baseIdempPair ∧ g • baseNonNeighbor = p := by
  rw [eq_mkPair_equiv p] at hne hnadj ⊢
  set v := (equivOrthogonalVecPairs p).1.1
  set w := (equivOrthogonalVecPairs p).1.2
  have hvw := (equivOrthogonalVecPairs p).2
  have hnot0 : ¬(v = 0 ∧ w = 0) := by
    rintro ⟨hv0, hw0⟩
    apply hne
    rw [baseIdempPair_eq_mkPair10]
    exact mkPair10_eq_of_eq hv0 hw0
  rw [adj_baseIdempPair_mkPair_iff hvw] at hnadj
  have hv : v ≠ 0 := fun hv0 ↦ hnadj (Or.inr ⟨hv0, fun hw0 ↦ hnot0 ⟨hv0, hw0⟩⟩)
  have hw : w ≠ 0 := fun hw0 ↦ hnadj (Or.inl ⟨hv, hw0⟩)
  obtain ⟨A, hAv, hAw⟩ := exists_gl3_map_e2_e1 hv hw hvw
  refine ⟨gl3ToOctAut A, gl3ToOctAut_smul_baseIdempPair A, ?_⟩
  rw [baseNonNeighbor, mkPair10_def, mkPair10_def, smul_mkPair]
  refine ((mkPair_eq_iff _ _).mpr (Or.inl ?_)).symm
  refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
  · simp [gl3ToOctAut_apply]
  · simp [gl3ToOctAut_apply]
  · simpa [gl3ToOctAut_apply] using hAv
  · simpa [gl3ToOctAut_apply] using hAw

/-- `RingAut (TauCeti.Octonion (ZMod 2))` acts with rank `3` on `g2TwoGraph`: the stabilizer of
`baseIdempPair` is transitive on both neighbors and non-neighbors of `baseIdempPair`. -/
theorem ringAut_rank_three :
    (∀ p q : IdempotentPair, g2TwoGraph.Adj baseIdempPair p →
      g2TwoGraph.Adj baseIdempPair q →
      ∃ g : RingAut (TauCeti.Octonion (ZMod 2)),
        g • baseIdempPair = baseIdempPair ∧ g • p = q) ∧
    (∀ p q : IdempotentPair, p ≠ baseIdempPair → ¬g2TwoGraph.Adj baseIdempPair p →
      q ≠ baseIdempPair → ¬g2TwoGraph.Adj baseIdempPair q →
      ∃ g : RingAut (TauCeti.Octonion (ZMod 2)),
        g • baseIdempPair = baseIdempPair ∧ g • p = q) := by
  constructor
  · intro p q hp hq
    obtain ⟨gp, hgp1, hgp2⟩ := exists_stab_smul_baseNeighbor hp
    obtain ⟨gq, hgq1, hgq2⟩ := exists_stab_smul_baseNeighbor hq
    refine ⟨gq * gp⁻¹, ?_, ?_⟩
    · rw [mul_smul]; nth_rw 1 [← hgp1]; rw [inv_smul_smul, hgq1]
    · rw [mul_smul, ← hgp2, inv_smul_smul, hgq2]
  · intro p q hpn hp qn hq
    obtain ⟨gp, hgp1, hgp2⟩ := exists_stab_smul_baseNonNeighbor hpn hp
    obtain ⟨gq, hgq1, hgq2⟩ := exists_stab_smul_baseNonNeighbor qn hq
    refine ⟨gq * gp⁻¹, ?_, ?_⟩
    · rw [mul_smul]; nth_rw 1 [← hgp1]; rw [inv_smul_smul, hgq1]
    · rw [mul_smul, ← hgp2, inv_smul_smul, hgq2]

/-! ### Strong regularity (`srg(36, 14, 4, 6)`) and group cardinality -/

private theorem one_add_oct10 (v w : Fin 3 → ZMod 2) :
    (1 + (⟨1, 0, v, w⟩ : TauCeti.Octonion (ZMod 2))) = ⟨0, 1, v, w⟩ := by
  refine TauCeti.Octonion.ext ?_ ?_ (by simp) (by simp) <;> simp [zmod2_add_self]

private theorem card_nonzero_vec3 : Fintype.card {v : Fin 3 → ZMod 2 // v ≠ 0} = 7 := by
  classical
  have heq : {v : Fin 3 → ZMod 2 // v ≠ 0} ≃ (Finset.univ.erase (0 : Fin 3 → ZMod 2)) :=
    ⟨fun v ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩,
     fun v ↦ ⟨v.1, (Finset.mem_erase.mp v.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]
  have h8 : Fintype.card (Fin 3 → ZMod 2) = 8 := by simp [ZMod.card]
  omega

private theorem card_neighborSet_baseIdempPair :
    Fintype.card (g2TwoGraph.neighborSet baseIdempPair) = 14 := by
  classical
  let e : g2TwoGraph.neighborSet baseIdempPair ≃
      {v : Fin 3 → ZMod 2 // v ≠ 0} ⊕ {w : Fin 3 → ZMod 2 // w ≠ 0} :=
    { toFun := fun p ↦
        let v := (equivOrthogonalVecPairs p.1).1.1
        let w := (equivOrthogonalVecPairs p.1).1.2
        have hp : (v ≠ 0 ∧ w = 0) ∨ (v = 0 ∧ w ≠ 0) := by
          have hadj := p.2
          rw [SimpleGraph.mem_neighborSet, eq_mkPair_equiv p.1,
            adj_baseIdempPair_mkPair_iff] at hadj
          exact hadj
        if hv : v ≠ 0 then Sum.inl ⟨v, hv⟩
        else Sum.inr ⟨w, (hp.resolve_left (fun h ↦ hv h.1)).2⟩
      invFun := Sum.elim
        (fun v ↦ ⟨mkPair10 v.1 0 (by simp), by
          rw [SimpleGraph.mem_neighborSet, adj_baseIdempPair_mkPair_iff]; exact Or.inl ⟨v.2, rfl⟩⟩)
        (fun w ↦ ⟨mkPair10 0 w.1 (by simp), by
          rw [SimpleGraph.mem_neighborSet, adj_baseIdempPair_mkPair_iff]; exact Or.inr ⟨rfl, w.2⟩⟩)
      left_inv := fun p ↦ by
        ext1
        have hp := p.2
        rw [SimpleGraph.mem_neighborSet, eq_mkPair_equiv p.1,
          adj_baseIdempPair_mkPair_iff] at hp
        dsimp only
        split_ifs with hv
        · simp only [Sum.elim_inl]
          have hw : (equivOrthogonalVecPairs p.1).1.2 = 0 :=
            (hp.resolve_right (fun h ↦ hv h.1)).2
          conv_rhs => rw [eq_mkPair_equiv p.1]
          exact mkPair10_eq_of_eq rfl hw.symm
        · simp only [Sum.elim_inr]
          have hv0 : (equivOrthogonalVecPairs p.1).1.1 = 0 :=
            (hp.resolve_left (fun h ↦ hv h.1)).1
          conv_rhs => rw [eq_mkPair_equiv p.1]
          exact mkPair10_eq_of_eq hv0.symm rfl
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨w, hw⟩) <;> dsimp only
        · simp only [Sum.elim_inl, equivOrthogonalVecPairs_mkPair10]
          exact dite_eq_left hv
        · simp only [Sum.elim_inr, equivOrthogonalVecPairs_mkPair10]
          exact dite_eq_right (not_not.mpr rfl) }
  rw [Fintype.card_congr e, Fintype.card_sum, card_nonzero_vec3]

private theorem adj_v0_baseNeighbor_false {v : Fin 3 → ZMod 2} (hv : v ≠ 0) :
    ¬g2TwoGraph.Adj (mkPair10 v 0 (by simp)) baseNeighbor := by
  intro hadj
  rw [g2TwoGraph_adj] at hadj
  rcases hadj with ⟨hne, e, hep, x, hxn, hex⟩
  rw [mkPair10_def, mem_mkPair_iff] at hep
  rw [baseNeighbor, mkPair10_def, mem_mkPair_iff] at hxn
  rcases hep with rfl | rfl <;> rcases hxn with rfl | rfl <;> try simp only [one_add_oct10] at hex
  · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrArg TauCeti.Octonion.a hex)
  · have hv0 := congrArg TauCeti.Octonion.v hex
    simp only [TauCeti.Octonion.mul_v, one_smul, cross_zero, sub_zero,
      TauCeti.Octonion.zero_v] at hv0
    have hv_eq : v = ![1, 0, 0] := funext fun i ↦ by
      have h' := eq_neg_of_add_eq_zero_right (congrFun hv0 i)
      rwa [zmod2_neg_eq] at h'
    exact hne (by rw [baseNeighbor]; exact mkPair10_eq_of_eq hv_eq rfl)
  · have hw := congrArg TauCeti.Octonion.w hex
    simp only [TauCeti.Octonion.mul_w, smul_zero, zero_add, TauCeti.Octonion.zero_w] at hw
    have hsim : ∀ i, (v ⨯₃ ![1, 0, 0]) i = 0 := fun i ↦ congrFun hw i
    have hw1 : v 2 = 0 := by
      simpa [cross_apply, Matrix.vecHead, Matrix.vecTail, zmod2_neg_eq] using hsim 1
    have hw2 : v 1 = 0 := by
      simpa [cross_apply, Matrix.vecHead, Matrix.vecTail, zmod2_neg_eq] using hsim 2
    have hv0 : v 0 = 1 := (zmod2_eq_zero_or_one (v 0)).resolve_left fun h ↦
      hv (funext fun i ↦ by fin_cases i <;> assumption)
    have hv_eq : v = ![1, 0, 0] := funext fun i ↦ by fin_cases i <;> simp [hv0, hw1, hw2]
    exact hne (by rw [baseNeighbor]; exact mkPair10_eq_of_eq hv_eq rfl)
  · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrArg TauCeti.Octonion.b hex)

private theorem dotProduct_e0 (w : Fin 3 → ZMod 2) : w ⬝ᵥ ![1, 0, 0] = w 0 := by
  simp [dotProduct, Fin.sum_univ_three]

private theorem adj_0w_baseNeighbor_iff {w : Fin 3 → ZMod 2} (hw : w ≠ 0) :
    g2TwoGraph.Adj (mkPair10 0 w (by simp)) baseNeighbor ↔ w 0 = 1 := by
  constructor
  · intro hadj
    rw [g2TwoGraph_adj] at hadj
    rcases hadj with ⟨_, e, hep, x, hxn, hex⟩
    rw [mkPair10_def, mem_mkPair_iff] at hep
    rw [baseNeighbor, mkPair10_def, mem_mkPair_iff] at hxn
    rcases hep with rfl | rfl <;> rcases hxn with rfl | rfl <;> try simp only [one_add_oct10] at hex
    · exact absurd (by simpa using congrArg TauCeti.Octonion.a hex)
        (one_ne_zero : (1 : ZMod 2) ≠ 0)
    · exact absurd (by simpa using congrFun (congrArg TauCeti.Octonion.v hex) 0)
        (one_ne_zero : (1 : ZMod 2) ≠ 0)
    · exact absurd (by simpa using congrArg TauCeti.Octonion.w hex) hw
    · have hb := congrArg TauCeti.Octonion.b hex
      simp only [TauCeti.Octonion.mul_b, mul_one, dotProduct_e0, TauCeti.Octonion.zero_b] at hb
      calc w 0 = 1 + (1 + w 0) := by rw [← add_assoc, zmod2_add_self, zero_add]
        _ = 1 := by rw [hb, add_zero]
  · intro hw0
    rw [g2TwoGraph_adj]
    refine ⟨fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by
        rw [baseNeighbor] at h
        simpa using congrFun (mkPair10_inj h).1 (0 : Fin 3)),
      1 + ⟨1, 0, 0, w⟩, mem_mkPair10_right _,
      1 + ⟨1, 0, ![1, 0, 0], 0⟩, mem_mkPair10_right _, ?_⟩
    rw [one_add_oct10, one_add_oct10]
    refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
    · simp
    · simp [dotProduct, Fin.sum_univ_three, hw0, zmod2_add_self]
    · simp [cross_zero]
    · simp

private theorem card_commonNeighbors_base_neighbor :
    Fintype.card (g2TwoGraph.commonNeighbors baseIdempPair baseNeighbor) = 4 := by
  classical
  let e : g2TwoGraph.commonNeighbors baseIdempPair baseNeighbor ≃ ZMod 2 × ZMod 2 :=
    { toFun := fun q ↦ ((equivOrthogonalVecPairs q.1).1.2 1, (equivOrthogonalVecPairs q.1).1.2 2)
      invFun := fun xy ↦ ⟨mkPair10 0 ![1, xy.1, xy.2] (by simp), by
        have hwne : (![1, xy.1, xy.2] : Fin 3 → ZMod 2) ≠ 0 :=
          fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0)
        rw [SimpleGraph.mem_commonNeighbors, adj_baseIdempPair_mkPair_iff, g2TwoGraph.adj_comm,
          adj_0w_baseNeighbor_iff hwne]
        exact ⟨Or.inr ⟨rfl, hwne⟩, rfl⟩⟩
      left_inv := fun q ↦ by
        ext1
        have hq := q.2
        rw [SimpleGraph.mem_commonNeighbors, eq_mkPair_equiv q.1,
          adj_baseIdempPair_mkPair_iff] at hq
        rcases hq.1 with ⟨hv, hw⟩ | ⟨hv, hw⟩
        · have hne : mkPair10 (equivOrthogonalVecPairs q.1).1.1
              (equivOrthogonalVecPairs q.1).1.2 (equivOrthogonalVecPairs q.1).2 =
              mkPair10 (equivOrthogonalVecPairs q.1).1.1 0 (by simp) :=
            mkPair10_eq_of_eq rfl hw
          exact absurd (hne ▸ hq.2.symm) (adj_v0_baseNeighbor_false hv)
        · have hadj : g2TwoGraph.Adj (mkPair10 0 (equivOrthogonalVecPairs q.1).1.2 (by simp))
              baseNeighbor := by
            have heq := mkPair10_eq_of_eq (h₁ := (equivOrthogonalVecPairs q.1).2)
              (h₂ := (by simp : (0 : Fin 3 → ZMod 2) ⬝ᵥ _ = 0)) hv rfl
            exact heq ▸ hq.2.symm
          rw [adj_0w_baseNeighbor_iff hw] at hadj
          conv_rhs => rw [eq_mkPair_equiv q.1]
          exact mkPair10_eq_of_eq hv.symm (funext fun i ↦ by fin_cases i <;> simp [hadj])
      right_inv := fun _ ↦ by simp [equivOrthogonalVecPairs_mkPair10] }
  rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]

private theorem adj_v0_baseNonNeighbor_iff {v : Fin 3 → ZMod 2} :
    g2TwoGraph.Adj (mkPair10 v 0 (by simp)) baseNonNeighbor ↔
      v = ![0, 0, 1] ∨ v = ![1, 0, 0] ∨ v = ![1, 0, 1] := by
  have hne : mkPair10 v 0 (by simp) ≠ baseNonNeighbor := fun h ↦ by
    rw [baseNonNeighbor] at h
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun (mkPair10_inj h).2 (1 : Fin 3))
  constructor
  · intro hadj
    rw [g2TwoGraph_adj] at hadj
    rcases hadj with ⟨_, e, hep, x, hxn, hex⟩
    rw [mkPair10_def, mem_mkPair_iff] at hep
    rw [baseNonNeighbor, mkPair10_def, mem_mkPair_iff] at hxn
    rcases hep with rfl | rfl <;> rcases hxn with rfl | rfl <;> try simp only [one_add_oct10] at hex
    · exact absurd (by simpa using congrFun (congrArg TauCeti.Octonion.v hex) 2)
        (one_ne_zero : (1 : ZMod 2) ≠ 0)
    · have hv' := congrArg TauCeti.Octonion.v hex
      simp only [TauCeti.Octonion.mul_v, one_smul, zero_cross, sub_zero,
        TauCeti.Octonion.zero_v] at hv'
      exact Or.inl (funext fun i ↦ by
        have h' := eq_neg_of_add_eq_zero_right (congrFun hv' i)
        rwa [zmod2_neg_eq] at h')
    · have hw' := congrArg TauCeti.Octonion.w hex
      simp only [TauCeti.Octonion.mul_w, smul_zero, zero_add, TauCeti.Octonion.zero_w] at hw'
      have hw0 : v 1 = 0 := by
        simpa [cross_apply, Matrix.vecHead, Matrix.vecTail] using congrFun hw' 0
      have hw1 : 1 + v 0 = 0 := by
        simpa [cross_apply, Matrix.vecHead, Matrix.vecTail, zmod2_neg_eq] using congrFun hw' 1
      have hv0 : v 0 = 1 := by
        calc v 0 = 1 + (1 + v 0) := by rw [← add_assoc, zmod2_add_self, zero_add]
          _ = 1 := by rw [hw1, add_zero]
      rcases zmod2_eq_zero_or_one (v 2) with hv2 | hv2
      · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [hv0, hw0, hv2]))
      · exact Or.inr (Or.inr (funext fun i ↦ by fin_cases i <;> simp [hv0, hw0, hv2]))
    · exact absurd (by simpa using congrArg TauCeti.Octonion.b hex)
        (one_ne_zero : (1 : ZMod 2) ≠ 0)
  · rw [g2TwoGraph_adj]
    rintro (rfl | rfl | rfl)
    · refine ⟨hne, ⟨1, 0, ![0, 0, 1], 0⟩, mem_mkPair10_left _,
        1 + ⟨1, 0, ![0, 0, 1], ![0, 1, 0]⟩, mem_mkPair10_right _, ?_⟩
      rw [one_add_oct10]
      refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
      · simp [dotProduct, Fin.sum_univ_three]
      · simp
      · simp [zmod2_add_self]
      · simp [cross_self]
    · refine ⟨hne, 1 + ⟨1, 0, ![1, 0, 0], 0⟩, mem_mkPair10_right _,
        ⟨1, 0, ![0, 0, 1], ![0, 1, 0]⟩, mem_mkPair10_left _, ?_⟩
      rw [one_add_oct10]
      refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
      · simp [dotProduct, Fin.sum_univ_three]
      · simp
      · simp
      · ext i; fin_cases i <;> simp [cross_apply, zmod2_add_self]
    · refine ⟨hne, 1 + ⟨1, 0, ![1, 0, 1], 0⟩, mem_mkPair10_right _,
        ⟨1, 0, ![0, 0, 1], ![0, 1, 0]⟩, mem_mkPair10_left _, ?_⟩
      rw [one_add_oct10]
      refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
      · simp [dotProduct, Fin.sum_univ_three]
      · simp
      · simp
      · ext i; fin_cases i <;> simp [cross_apply, zmod2_add_self]

private theorem adj_0w_baseNonNeighbor_iff {w : Fin 3 → ZMod 2} :
    g2TwoGraph.Adj (mkPair10 0 w (by simp)) baseNonNeighbor ↔
      w = ![0, 1, 0] ∨ w = ![1, 0, 0] ∨ w = ![1, 1, 0] := by
  have hne : mkPair10 0 w (by simp) ≠ baseNonNeighbor := fun h ↦ by
    rw [baseNonNeighbor] at h
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun (mkPair10_inj h).1 (2 : Fin 3))
  constructor
  · intro hadj
    rw [g2TwoGraph_adj] at hadj
    rcases hadj with ⟨_, e, hep, x, hxn, hex⟩
    rw [mkPair10_def, mem_mkPair_iff] at hep
    rw [baseNonNeighbor, mkPair10_def, mem_mkPair_iff] at hxn
    rcases hep with rfl | rfl <;> rcases hxn with rfl | rfl <;> try simp only [one_add_oct10] at hex
    · exact absurd (by simpa using congrArg TauCeti.Octonion.a hex)
        (one_ne_zero : (1 : ZMod 2) ≠ 0)
    · have hv' := congrArg TauCeti.Octonion.v hex
      simp only [TauCeti.Octonion.mul_v, one_smul, smul_zero, add_zero,
        TauCeti.Octonion.zero_v] at hv'
      have hv0 : w 2 = 0 := by
        simpa [cross_apply, Matrix.vecHead, Matrix.vecTail, sub_eq_add_neg, zmod2_neg_eq] using
          congrFun hv' 0
      have hv2 : 1 + w 0 = 0 := by
        simpa [cross_apply, Matrix.vecHead, Matrix.vecTail, sub_eq_add_neg, zmod2_neg_eq] using
          congrFun hv' 2
      have hw0 : w 0 = 1 := by
        calc w 0 = 1 + (1 + w 0) := by rw [← add_assoc, zmod2_add_self, zero_add]
          _ = 1 := by rw [hv2, add_zero]
      rcases zmod2_eq_zero_or_one (w 1) with hw1 | hw1
      · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [hw0, hw1, hv0]))
      · exact Or.inr (Or.inr (funext fun i ↦ by fin_cases i <;> simp [hw0, hw1, hv0]))
    · have hw' := congrArg TauCeti.Octonion.w hex
      simp only [TauCeti.Octonion.mul_w, one_smul, zero_cross, add_zero,
        TauCeti.Octonion.zero_w] at hw'
      exact Or.inl (funext fun i ↦ by
        have h' := eq_neg_of_add_eq_zero_left (congrFun hw' i)
        rwa [zmod2_neg_eq] at h')
    · exact absurd (by simpa using congrFun (congrArg TauCeti.Octonion.w hex) 1)
        (one_ne_zero : (1 : ZMod 2) ≠ 0)
  · rw [g2TwoGraph_adj]
    rintro (rfl | rfl | rfl)
    · refine ⟨hne, 1 + ⟨1, 0, 0, ![0, 1, 0]⟩, mem_mkPair10_right _,
        ⟨1, 0, ![0, 0, 1], ![0, 1, 0]⟩, mem_mkPair10_left _, ?_⟩
      rw [one_add_oct10]
      refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
      · simp
      · simp [dotProduct, Fin.sum_univ_three]
      · simp [cross_self]
      · simp [zmod2_add_self]
    · refine ⟨hne, ⟨1, 0, 0, ![1, 0, 0]⟩, mem_mkPair10_left _,
        1 + ⟨1, 0, ![0, 0, 1], ![0, 1, 0]⟩, mem_mkPair10_right _, ?_⟩
      rw [one_add_oct10]
      refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
      · simp
      · simp [dotProduct, Fin.sum_univ_three]
      · ext i; fin_cases i <;> simp [cross_apply, sub_eq_add_neg]
      · simp
    · refine ⟨hne, ⟨1, 0, 0, ![1, 1, 0]⟩, mem_mkPair10_left _,
        1 + ⟨1, 0, ![0, 0, 1], ![0, 1, 0]⟩, mem_mkPair10_right _, ?_⟩
      rw [one_add_oct10]
      refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
      · simp
      · simp [dotProduct, Fin.sum_univ_three]
      · ext i; fin_cases i <;> simp [cross_apply, sub_eq_add_neg]
      · simp

private noncomputable def nonNeighWitness : Fin 3 ⊕ Fin 3 → IdempotentPair
  | Sum.inl 0 => mkPair10 ![0, 0, 1] 0 (by simp)
  | Sum.inl 1 => mkPair10 ![1, 0, 0] 0 (by simp)
  | Sum.inl 2 => mkPair10 ![1, 0, 1] 0 (by simp)
  | Sum.inr 0 => mkPair10 0 ![0, 1, 0] (by simp)
  | Sum.inr 1 => mkPair10 0 ![1, 0, 0] (by simp)
  | Sum.inr 2 => mkPair10 0 ![1, 1, 0] (by simp)

private theorem nonNeighWitness_mem (s : Fin 3 ⊕ Fin 3) :
    nonNeighWitness s ∈ g2TwoGraph.commonNeighbors baseIdempPair baseNonNeighbor := by
  rcases s with i | i <;> fin_cases i <;> dsimp only [nonNeighWitness]
  · rw [SimpleGraph.mem_commonNeighbors, g2TwoGraph.adj_comm (u := baseNonNeighbor),
      adj_baseIdempPair_mkPair_iff, adj_v0_baseNonNeighbor_iff]
    exact ⟨Or.inl ⟨fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 2), rfl⟩,
      Or.inl rfl⟩
  · rw [SimpleGraph.mem_commonNeighbors, g2TwoGraph.adj_comm (u := baseNonNeighbor),
      adj_baseIdempPair_mkPair_iff, adj_v0_baseNonNeighbor_iff]
    exact ⟨Or.inl ⟨fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0), rfl⟩,
      Or.inr (Or.inl rfl)⟩
  · rw [SimpleGraph.mem_commonNeighbors, g2TwoGraph.adj_comm (u := baseNonNeighbor),
      adj_baseIdempPair_mkPair_iff, adj_v0_baseNonNeighbor_iff]
    exact ⟨Or.inl ⟨fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0), rfl⟩,
      Or.inr (Or.inr rfl)⟩
  · rw [SimpleGraph.mem_commonNeighbors, g2TwoGraph.adj_comm (u := baseNonNeighbor),
      adj_baseIdempPair_mkPair_iff, adj_0w_baseNonNeighbor_iff]
    exact ⟨Or.inr ⟨rfl, fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 1)⟩,
      Or.inl rfl⟩
  · rw [SimpleGraph.mem_commonNeighbors, g2TwoGraph.adj_comm (u := baseNonNeighbor),
      adj_baseIdempPair_mkPair_iff, adj_0w_baseNonNeighbor_iff]
    exact ⟨Or.inr ⟨rfl, fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0)⟩,
      Or.inr (Or.inl rfl)⟩
  · rw [SimpleGraph.mem_commonNeighbors, g2TwoGraph.adj_comm (u := baseNonNeighbor),
      adj_baseIdempPair_mkPair_iff, adj_0w_baseNonNeighbor_iff]
    exact ⟨Or.inr ⟨rfl, fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0)⟩,
      Or.inr (Or.inr rfl)⟩

private theorem card_commonNeighbors_base_nonNeighbor :
    Fintype.card (g2TwoGraph.commonNeighbors baseIdempPair baseNonNeighbor) = 6 := by
  classical
  let toF : g2TwoGraph.commonNeighbors baseIdempPair baseNonNeighbor → Fin 3 ⊕ Fin 3 := fun q ↦
    let v := (equivOrthogonalVecPairs q.1).1.1
    let w := (equivOrthogonalVecPairs q.1).1.2
    if v ≠ 0 then
      if v 0 = 0 then Sum.inl 0 else if v 2 = 0 then Sum.inl 1 else Sum.inl 2
    else
      if w 0 = 0 then Sum.inr 0 else if w 1 = 0 then Sum.inr 1 else Sum.inr 2
  let e : g2TwoGraph.commonNeighbors baseIdempPair baseNonNeighbor ≃ Fin 3 ⊕ Fin 3 :=
    { toFun := toF
      invFun := fun s ↦ ⟨nonNeighWitness s, nonNeighWitness_mem s⟩
      left_inv := fun q ↦ by
        ext1
        have hq := q.2
        rw [SimpleGraph.mem_commonNeighbors, eq_mkPair_equiv q.1,
          adj_baseIdempPair_mkPair_iff] at hq
        rcases hq.1 with ⟨hv, hw⟩ | ⟨hv0, _⟩
        · have hadj : g2TwoGraph.Adj
              (mkPair10 (equivOrthogonalVecPairs q.1).1.1 0 (by simp)) baseNonNeighbor := by
            have heq := mkPair10_eq_of_eq (h₁ := (equivOrthogonalVecPairs q.1).2)
              (h₂ := (by simp : _ ⬝ᵥ (0 : Fin 3 → ZMod 2) = 0)) rfl hw
            exact heq ▸ hq.2.symm
          rw [adj_v0_baseNonNeighbor_iff] at hadj
          rcases hadj with h | h | h
          · have htoF : toF q = Sum.inl 0 := by
              dsimp only [toF]; rw [ite_eq_left hv, h]; decide
            rw [htoF]; dsimp only [nonNeighWitness]
            conv_rhs => rw [eq_mkPair_equiv q.1]
            exact mkPair10_eq_of_eq h.symm hw.symm
          · have htoF : toF q = Sum.inl 1 := by
              dsimp only [toF]; rw [ite_eq_left hv, h]; decide
            rw [htoF]; dsimp only [nonNeighWitness]
            conv_rhs => rw [eq_mkPair_equiv q.1]
            exact mkPair10_eq_of_eq h.symm hw.symm
          · have htoF : toF q = Sum.inl 2 := by
              dsimp only [toF]; rw [ite_eq_left hv, h]; decide
            rw [htoF]; dsimp only [nonNeighWitness]
            conv_rhs => rw [eq_mkPair_equiv q.1]
            exact mkPair10_eq_of_eq h.symm hw.symm
        · have hadj : g2TwoGraph.Adj
              (mkPair10 0 (equivOrthogonalVecPairs q.1).1.2 (by simp)) baseNonNeighbor := by
            have heq := mkPair10_eq_of_eq (h₁ := (equivOrthogonalVecPairs q.1).2)
              (h₂ := (by simp : (0 : Fin 3 → ZMod 2) ⬝ᵥ _ = 0)) hv0 rfl
            exact heq ▸ hq.2.symm
          rw [adj_0w_baseNonNeighbor_iff] at hadj
          rcases hadj with h | h | h
          · have htoF : toF q = Sum.inr 0 := by
              dsimp only [toF]; rw [ite_eq_right (not_not.mpr hv0), h]; decide
            rw [htoF]; dsimp only [nonNeighWitness]
            conv_rhs => rw [eq_mkPair_equiv q.1]
            exact mkPair10_eq_of_eq hv0.symm h.symm
          · have htoF : toF q = Sum.inr 1 := by
              dsimp only [toF]; rw [ite_eq_right (not_not.mpr hv0), h]; decide
            rw [htoF]; dsimp only [nonNeighWitness]
            conv_rhs => rw [eq_mkPair_equiv q.1]
            exact mkPair10_eq_of_eq hv0.symm h.symm
          · have htoF : toF q = Sum.inr 2 := by
              dsimp only [toF]; rw [ite_eq_right (not_not.mpr hv0), h]; decide
            rw [htoF]; dsimp only [nonNeighWitness]
            conv_rhs => rw [eq_mkPair_equiv q.1]
            exact mkPair10_eq_of_eq hv0.symm h.symm
      right_inv := by
        rintro (i | i) <;> fin_cases i <;>
          simp [toF, nonNeighWitness, equivOrthogonalVecPairs_mkPair10,
            (one_ne_zero : (1 : ZMod 2) ≠ 0)] }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]

private theorem card_neighborSet_graphAut (φ : SimpleGraph.Aut g2TwoGraph) (p : IdempotentPair) :
    Fintype.card (g2TwoGraph.neighborSet (φ p)) = Fintype.card (g2TwoGraph.neighborSet p) :=
  Fintype.card_congr
    { toFun := fun q ↦ ⟨φ.symm q.1, by
        have hq := q.2
        rw [SimpleGraph.mem_neighborSet] at hq ⊢
        simpa using (φ.symm.map_rel_iff).mpr hq⟩
      invFun := fun q ↦ ⟨φ q.1, by
        have hq := q.2
        rw [SimpleGraph.mem_neighborSet] at hq ⊢
        exact (φ.map_rel_iff).mpr hq⟩
      left_inv := fun q ↦ Subtype.ext (φ.apply_symm_apply _)
      right_inv := fun q ↦ Subtype.ext (φ.symm_apply_apply _) }

private theorem card_commonNeighbors_graphAut (φ : SimpleGraph.Aut g2TwoGraph)
    (p q : IdempotentPair) :
    Fintype.card (g2TwoGraph.commonNeighbors (φ p) (φ q)) =
      Fintype.card (g2TwoGraph.commonNeighbors p q) :=
  Fintype.card_congr
    { toFun := fun r ↦ ⟨φ.symm r.1, by
        have hr := r.2
        rw [SimpleGraph.mem_commonNeighbors] at hr ⊢
        exact ⟨by simpa using (φ.symm.map_rel_iff).mpr hr.1,
          by simpa using (φ.symm.map_rel_iff).mpr hr.2⟩⟩
      invFun := fun r ↦ ⟨φ r.1, by
        have hr := r.2
        rw [SimpleGraph.mem_commonNeighbors] at hr ⊢
        exact ⟨(φ.map_rel_iff).mpr hr.1, (φ.map_rel_iff).mpr hr.2⟩⟩
      left_inv := fun r ↦ Subtype.ext (φ.apply_symm_apply _)
      right_inv := fun r ↦ Subtype.ext (φ.symm_apply_apply _) }

/-- `g2TwoGraph` is a strongly regular graph with parameters `srg(36, 14, 4, 6)`. -/
theorem isSRGWith_g2TwoGraph : g2TwoGraph.IsSRGWith 36 14 4 6 where
  card := card_idempotentPair
  regular p := by
    obtain ⟨g, hg⟩ := ringAut_transitive_idempotentPair baseIdempPair p
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← hg,
      ← ringAutToGraphAut_apply g baseIdempPair, card_neighborSet_graphAut,
      card_neighborSet_baseIdempPair]
  of_adj p q hpq := by
    obtain ⟨g₁, hg₁⟩ := ringAut_transitive_idempotentPair p baseIdempPair
    have hadj₁ : g2TwoGraph.Adj baseIdempPair (g₁ • q) := by
      rw [← hg₁, ← ringAutToGraphAut_apply g₁ p, ← ringAutToGraphAut_apply g₁ q]
      exact (ringAutToGraphAut g₁).map_rel_iff.mpr hpq
    obtain ⟨g₂, hg₂s, hg₂m⟩ := exists_stab_smul_baseNeighbor hadj₁
    let g := g₂⁻¹ * g₁
    have hgp : g • p = baseIdempPair := by
      rw [mul_smul, hg₁]; exact (inv_smul_eq_iff).mpr hg₂s.symm
    have hgq : g • q = baseNeighbor := by
      rw [mul_smul]; exact (inv_smul_eq_iff).mpr hg₂m.symm
    rw [← card_commonNeighbors_graphAut (ringAutToGraphAut g) p q,
      ringAutToGraphAut_apply, ringAutToGraphAut_apply, hgp, hgq,
      card_commonNeighbors_base_neighbor]
  of_not_adj p q hpq hnadj := by
    obtain ⟨g₁, hg₁⟩ := ringAut_transitive_idempotentPair p baseIdempPair
    have hne₁ : g₁ • q ≠ baseIdempPair := fun h ↦ hpq (by
      rw [← inv_smul_smul g₁ q, h, ← hg₁, inv_smul_smul])
    have hnadj₁ : ¬g2TwoGraph.Adj baseIdempPair (g₁ • q) := fun h ↦ hnadj (by
      rw [← hg₁, ← ringAutToGraphAut_apply g₁ p, ← ringAutToGraphAut_apply g₁ q] at h
      exact (ringAutToGraphAut g₁).map_rel_iff.mp h)
    obtain ⟨g₂, hg₂s, hg₂m⟩ := exists_stab_smul_baseNonNeighbor hne₁ hnadj₁
    let g := g₂⁻¹ * g₁
    have hgp : g • p = baseIdempPair := by
      rw [mul_smul, hg₁]; exact (inv_smul_eq_iff).mpr hg₂s.symm
    have hgq : g • q = baseNonNeighbor := by
      rw [mul_smul]; exact (inv_smul_eq_iff).mpr hg₂m.symm
    rw [← card_commonNeighbors_graphAut (ringAutToGraphAut g) p q,
      ringAutToGraphAut_apply, ringAutToGraphAut_apply, hgp, hgq,
      card_commonNeighbors_base_nonNeighbor]

/-- `g2TwoGraph` is not complete. -/
theorem g2TwoGraph_ne_top : g2TwoGraph ≠ ⊤ := by
  intro h
  have hadj : g2TwoGraph.Adj baseIdempPair baseNonNeighbor := by
    rw [h, SimpleGraph.top_adj]
    intro heq
    rw [baseIdempPair_eq_mkPair10, baseNonNeighbor] at heq
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0)
      (by simpa using (congrFun (mkPair10_inj heq).1 (2 : Fin 3)).symm)
  rw [baseNonNeighbor, adj_baseIdempPair_mkPair_iff] at hadj
  rcases hadj with ⟨_, h0⟩ | ⟨h0, _⟩
  · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h0 1)
  · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h0 2)

/-- `g2TwoGraph` is not empty. -/
theorem g2TwoGraph_ne_bot : g2TwoGraph ≠ ⊥ := by
  intro h
  have hadj : g2TwoGraph.Adj baseIdempPair baseNeighbor := by
    rw [baseNeighbor, adj_baseIdempPair_mkPair_iff]
    exact Or.inl ⟨fun h0 ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h0 0), rfl⟩
  rw [h] at hadj
  exact hadj

/-- `g2TwoGraph` is a proper strongly regular graph with parameters `(36, 14, 4, 6)`. -/
theorem isProperSRGWith_g2TwoGraph : IsProperSRGWith g2TwoGraph 36 14 4 6 :=
  isProperSRGWith_iff.mpr ⟨isSRGWith_g2TwoGraph, g2TwoGraph_ne_top, g2TwoGraph_ne_bot⟩

/-- `|GL(3, 2)| = 168`. -/
theorem card_gl3_zmod2 : Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Matrix.card_GL_field (𝔽 := ZMod 2) 3, ZMod.card, Fin.prod_univ_three]
  norm_num

/-- `RingAut (TauCeti.Octonion (ZMod 2))` is finite. -/
theorem finite_ringAut_octonion :
    Finite (RingAut (TauCeti.Octonion (ZMod 2))) :=
  Finite.of_injective
    (fun g : RingAut (TauCeti.Octonion (ZMod 2)) ↦
      (ringAutToGraphAut g : IdempotentPair → IdempotentPair))
    fun _ _ hgh ↦ ringAutToGraphAut_injective (RelIso.ext fun p ↦ congrFun hgh p)

/-- Lower bound `|G₂(2)| ≥ 12096` from the transitive action on `36` pairs and the stabilizer
`GL(3, 2) ⋊ C₂` of order `336`. -/
theorem le_natCard_ringAut :
    12096 ≤ Nat.card (RingAut (TauCeti.Octonion (ZMod 2))) := by
  classical
  have : Finite (RingAut (TauCeti.Octonion (ZMod 2))) := finite_ringAut_octonion
  let G := RingAut (TauCeti.Octonion (ZMod 2))
  have horb : MulAction.orbit G baseIdempPair = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun p ↦ by
      obtain ⟨g, hg⟩ := ringAut_transitive_idempotentPair baseIdempPair p
      exact ⟨g, hg⟩
  have hcard : 36 * Nat.card (MulAction.stabilizer G baseIdempPair) =
      Nat.card (RingAut (TauCeti.Octonion (ZMod 2))) := by
    have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (G := G) baseIdempPair)
    rw [Nat.card_prod, horb, Nat.card_coe_set_eq, Set.ncard_univ,
      Nat.card_eq_fintype_card, card_idempotentPair] at h
    exact h
  let inj : Bool × GL (Fin 3) (ZMod 2) → MulAction.stabilizer G baseIdempPair := fun x ↦
    if x.1 then ⟨swapVW * gl3ToOctAut x.2, by
      change (swapVW * gl3ToOctAut x.2) • baseIdempPair = baseIdempPair
      rw [mul_smul, gl3ToOctAut_smul_baseIdempPair, swapVW_smul_baseIdempPair]⟩
    else ⟨gl3ToOctAut x.2, gl3ToOctAut_smul_baseIdempPair x.2⟩
  have hinj : Function.Injective inj := by
    rintro (⟨b₁, A₁⟩ ⟨b₂, A₂⟩) h
    rcases b₁ with _ | _ <;> rcases b₂ with _ | _
    · have h1 : gl3ToOctAut A₁ = gl3ToOctAut A₂ := by simpa [inj] using congrArg Subtype.val h
      exact congrArg (false, ·) (gl3ToOctAut_injective h1)
    · exfalso
      have h1 := congrArg (fun x : MulAction.stabilizer G baseIdempPair ↦ (x.1 baseIdemp).a) h
      change ((gl3ToOctAut A₁) baseIdemp).a = ((swapVW * gl3ToOctAut A₂) baseIdemp).a at h1
      simp only [RingAut.mul_apply, gl3ToOctAut_apply, swapVW_apply, baseIdemp_a, baseIdemp_b]
        at h1
      exact (one_ne_zero : (1 : ZMod 2) ≠ 0) h1
    · exfalso
      have h1 := congrArg (fun x : MulAction.stabilizer G baseIdempPair ↦ (x.1 baseIdemp).a) h
      change ((swapVW * gl3ToOctAut A₁) baseIdemp).a = ((gl3ToOctAut A₂) baseIdemp).a at h1
      simp only [RingAut.mul_apply, gl3ToOctAut_apply, swapVW_apply, baseIdemp_a, baseIdemp_b]
        at h1
      exact (one_ne_zero : (1 : ZMod 2) ≠ 0) h1.symm
    · have h1 : swapVW * gl3ToOctAut A₁ = swapVW * gl3ToOctAut A₂ := by
        simpa [inj] using congrArg Subtype.val h
      exact congrArg (true, ·) (gl3ToOctAut_injective (mul_left_cancel h1))
  have hstab : 336 ≤ Nat.card (MulAction.stabilizer G baseIdempPair) := by
    let _ : Fintype (Bool × GL (Fin 3) (ZMod 2)) := Fintype.ofFinite _
    let _ : Fintype (MulAction.stabilizer G baseIdempPair) := Fintype.ofFinite _
    have hle := Fintype.card_le_of_injective inj hinj
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool, card_gl3_zmod2] at hle
    exact hle
  rw [← hcard]
  exact Nat.le_trans (by decide : 12096 ≤ 36 * 336) (Nat.mul_le_mul_left 36 hstab)

end Papers.arxiv_2601_12235
