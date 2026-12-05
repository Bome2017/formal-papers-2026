module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koichi Inoue, "An alternative construction
   of the $G_2(2)$-graph", arXiv:2601.12235, https://arxiv.org/abs/2601.12235. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_12235/README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.SpectralGraph.SeidelSwitching
public import Papers.arxiv_2601_12235.HyperovalPartition
public import Papers.arxiv_2601_12235.Preliminaries
public import Papers.arxiv_2601_12235.SwitchedGraph
public import Papers.arxiv_2601_12235.UnitarySpace
public import Papers.arxiv_2601_12235.UnitarySymplecticGraph

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FinCases

/-!
# Regularity, Strong Regularity, and Complement of the Switched Graph

Formalizes Lemma 4.2, Lemma 4.3, and Theorem 4.5 of `arXiv:2601.12235`
(`G2_2_graph_Construction.tex`, L139–197) under standard Lean axioms:
`isRegularOfDegree_switchedGraph` (`9 + 12 = 21` decomposition + L144 erratum),
`isProperSRGWith_switchedGraph` (`srg(36, 21, 12, 12)` via Seidel matrices over `ℤ` + Eq. (5)/(6)
errata), and `switchedGraph_compl_thm45` (`srg(36, 14, 4, 6)` with three-type edge description).
-/

public section

namespace Papers.arxiv_2601_12235

open SimpleGraph
open scoped LinearAlgebra.Projectivization Matrix

/-- Classical decidability of adjacency in `stdSwitchedGraph`. -/
noncomputable instance instDecidableRelStdSwitchedGraphAdj : DecidableRel stdSwitchedGraph.Adj :=
  Classical.decRel _

/-! ### Section 1: Explicit 9 + 12 neighbor decompositions and Lemma 4.2 -/

private lemma hω_mul_ω1 : ωF4 * (ωF4 + 1) = 1 := by
  calc ωF4 * (ωF4 + 1) = ωF4 ^ 2 + ωF4 := by ring
    _ = 1 := by rw [ωF4_sq, add_comm ωF4 1, add_assoc, add_self_F4, add_zero]

private lemma hω1_sq : (ωF4 + 1) * (ωF4 + 1) = ωF4 := by
  calc (ωF4 + 1) * (ωF4 + 1) = ωF4 ^ 2 + (2 : F4) * ωF4 + 1 := by ring
    _ = ωF4 := by rw [ωF4_sq, two_eq_zero_F4, zero_mul, add_zero, add_assoc, add_self_F4, add_zero]

private lemma hw_w1 : ωF4 + (ωF4 + 1) = 1 := by rw [← add_assoc, add_self_F4, zero_add]
private lemma hw1_w : (ωF4 + 1) + ωF4 = 1 := by rw [add_comm (ωF4 + 1) ωF4, hw_w1]
private lemma hw1_1 : (ωF4 + 1) + 1 = ωF4 := by rw [add_assoc, add_self_F4, add_zero]
private lemma h1_w1 : (1 : F4) + (ωF4 + 1) = ωF4 := by rw [add_comm (1 : F4) (ωF4 + 1), hw1_1]
private lemma hw_1_w : ωF4 + (1 + ωF4) = 1 := by rw [add_comm 1 ωF4, hw_w1]

private lemma not_zero_one_iff_omega {a : F4} : ¬ (a = 0 ∨ a = 1) ↔ a = ωF4 ∨ a = ωF4 + 1 := by
  obtain ⟨_, h0w, h0w1, h1w, h1w1, _⟩ := F4_four_distinct
  rcases mem_F4_cases a with rfl | rfl | rfl | rfl <;>
    simp [h0w, h0w1, h1w, h1w1, h0w.symm, h1w.symm, h0w1.symm, h1w1.symm]

private lemma sigma_zero_one_iff {a : F4} : (σF4 a = 0 ∨ σF4 a = 1) ↔ (a = 0 ∨ a = 1) := by
  rw [map_eq_zero]; exact or_congr_right
    ⟨fun h ↦ σF4.injective (h.trans (map_one σF4).symm), fun h ↦ by rw [h, map_one]⟩

private lemma mem_partWtilde_iff_not_partW {V : Type*} [AddCommGroup V] [Module F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} {H₀ H₁ : Set (ℙ F4 V)}
    (hp : IsNonIsoHyperovalPartition h H₀ H₁) (x : UnitaryVertex h) :
    x ∈ partWtilde h H₁ ↔ x ∉ partW h H₀ :=
  ⟨fun hWt hW ↦ Set.disjoint_left.mp hp.partW_disjoint_partWtilde hW hWt, fun hnW ↦
    (show x ∈ partW h H₀ ∪ partWtilde h H₁ by
      rw [hp.partW_union_partWtilde_eq_univ]; trivial).resolve_left hnW⟩

private lemma partWtilde_stdH₁_eq :
    partWtilde stdHermForm stdH₁ = partWtilde stdHermForm
      (stdT (Units.mk0 ωF4 ωF4_ne_zero) ∪
        stdT (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)) := by
  let Φ := switchedGraphIsoStd isSymm_stdHermForm nondegenerate_stdHermForm (by simp)
    isNonIsoHyperovalPartition_std
  ext y; obtain ⟨x, rfl⟩ := Φ.surjective y
  rw [switchedGraphIsoStd_mem_partWtilde,
    mem_partWtilde_iff_not_partW isNonIsoHyperovalPartition_std,
    ← switchedGraphIsoStd_mem_partW, ← mem_partWtilde_iff_not_partW isNonIsoHyperovalPartition_std]

private noncomputable def e₁Std : UnitaryVertex stdHermForm :=
  ⟨![1, 0, 0], by rw [stdHermForm_fin3]; simp⟩

private noncomputable def e₃Std : UnitaryVertex stdHermForm :=
  ⟨![1, 1, ωF4], by rw [stdHermForm_diag]; simp [pow_three_eq_one_F4 ωF4_ne_zero, add_self_F4]⟩

private lemma e₁Std_mem_partW : e₁Std ∈ partW stdHermForm (stdT₀ ∪ stdT 1) := by
  rw [mem_stdPartW_iff]; simp [e₁Std]

private lemma e₃Std_mem_partWtilde : e₃Std ∈ partWtilde stdHermForm stdH₁ := by
  rw [partWtilde_stdH₁_eq, mem_partWtilde_iff_not_partW isNonIsoHyperovalPartition_std,
    mem_stdPartW_iff]
  obtain ⟨_, h0w, _, h1w, _, _⟩ := F4_four_distinct; simp [e₃Std, h0w.symm, h1w.symm]

private lemma ncard_e₁Std_partW :
    ({x : UnitaryVertex stdHermForm | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧
      x ≠ e₁Std ∧ (stdHermForm x.val e₁Std.val = 0 ∨ stdHermForm x.val e₁Std.val = 1)}).ncard =
      9 := by
  let f : Fin 3 × F4ˣ → UnitaryVertex stdHermForm := fun
    | (0, c) => ⟨![0, c.1, 0], by rw [stdHermForm_diag]; simp [pow_three_eq_one_F4 c.ne_zero]⟩
    | (1, c) => ⟨![0, 0, c.1], by rw [stdHermForm_diag]; simp [pow_three_eq_one_F4 c.ne_zero]⟩
    | (2, c) => ⟨![1, c.1, (c⁻¹ : F4ˣ).1], by
        rw [stdHermForm_diag]; simp [pow_three_eq_one_F4 c.ne_zero, add_self_F4]⟩
  have hfinj : Function.Injective f := by
    rintro ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ h; have hv := congrArg UnitaryVertex.val h
    fin_cases j₁ <;> fin_cases j₂ <;> simp only [f] at hv
    all_goals first
      | exact congrArg (_, ·) (Units.ext (congrFun hv 1))
      | exact congrArg (_, ·) (Units.ext (congrFun hv 2))
      | exact (c₁.ne_zero (congrFun hv 1)).elim | exact (c₂.ne_zero (congrFun hv 1).symm).elim
      | exact ((zero_ne_one : (0 : F4) ≠ 1) (congrFun hv 0)).elim
      | exact ((one_ne_zero : (1 : F4) ≠ 0) (congrFun hv 0)).elim
  have he1 : ∀ x : Fin 3 → F4, stdHermForm x e₁Std.val = σF4 (x 0) := fun x ↦ by
    rw [stdHermForm_apply, Fin.sum_univ_three]; simp [e₁Std]
  have hset : {x : UnitaryVertex stdHermForm | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧
      x ≠ e₁Std ∧ (stdHermForm x.val e₁Std.val = 0 ∨ stdHermForm x.val e₁Std.val = 1)} =
      Set.range f := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨hxW, hxne, hxh⟩; rw [he1, sigma_zero_one_iff] at hxh
      rcases (stdHermForm_self_eq_one_iff x.val).mp x.norm_eq_one with ⟨i, c, hi⟩ | hall
      · fin_cases i
        · exact absurd (UnitaryVertex.ext (by
            have hc : (c : F4) = 1 := by
              simpa [hi] using hxh.resolve_left (by simp [hi, c.ne_zero])
            ext k; fin_cases k <;> simp [hi, hc, e₁Std])) hxne
        · exact ⟨(0, c), UnitaryVertex.ext (by ext k; fin_cases k <;> simp [f, hi])⟩
        · exact ⟨(1, c), UnitaryVertex.ext (by ext k; fin_cases k <;> simp [f, hi])⟩
      · have hx0 : x.val 0 = 1 := hxh.resolve_left (hall 0)
        have hp : x.val 1 * x.val 2 = 1 := by
          have := ((mem_stdPartW_iff x).mp hxW).resolve_left
            fun h0 ↦ mul_ne_zero (mul_ne_zero (hall 0) (hall 1)) (hall 2) h0
          rwa [hx0, one_mul] at this
        exact ⟨(2, Units.mk0 (x.val 1) (hall 1)), UnitaryVertex.ext (by
          ext k; fin_cases k <;> simp [f, hx0, eq_inv_of_mul_eq_one_right hp])⟩
    · rintro ⟨⟨j, c⟩, rfl⟩
      refine ⟨(mem_stdPartW_iff _).mpr (by fin_cases j <;> simp [f]), fun h ↦ ?_, ?_⟩
      · have hv := congrArg UnitaryVertex.val h
        fin_cases j <;> simp [f, e₁Std, funext_iff, Fin.forall_fin_succ, c.ne_zero] at hv
      · rw [he1, sigma_zero_one_iff]; fin_cases j <;> simp [f]
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hfinj, Set.ncard_univ,
    Nat.card_prod, Nat.card_fin, natCard_F4_units]

private noncomputable def e₃Vec : Fin 6 → Fin 3 → F4
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, ωF4]
  | 3 => ![ωF4, ωF4, ωF4] | 4 => ![1, ωF4, ωF4 + 1] | 5 => ![ωF4, 1, ωF4 + 1]

private lemma F4_e₃_solve {u v : F4} (hnorm : u ^ 3 + v ^ 3 + (ωF4 * (1 + u + v)) ^ 3 = 1)
    (hprod : u * v * (ωF4 * (1 + u + v)) = 0 ∨ u * v * (ωF4 * (1 + u + v)) = 1) :
    ∃ k : Fin 6, ![u, v, ωF4 * (1 + u + v)] = e₃Vec k := by
  have h1w : (ωF4 + 1) * ωF4 = 1 := mul_comm ωF4 _ ▸ hω_mul_ω1
  have hww : ωF4 * ωF4 = ωF4 + 1 := by rw [← sq, ωF4_sq]
  have hw3 : ωF4 ^ 3 = 1 := pow_three_eq_one_F4 ωF4_ne_zero
  have hw13 : (ωF4 + 1) ^ 3 = 1 := pow_three_eq_one_F4 F4_four_distinct.2.2.1.symm
  have h1wadd : (1 : F4) + ωF4 = ωF4 + 1 := add_comm 1 ωF4
  obtain ⟨h01, h0w, h0w1, h1w_, h1w1, _⟩ := F4_four_distinct
  rcases mem_F4_cases u with rfl | rfl | rfl | rfl <;>
    rcases mem_F4_cases v with rfl | rfl | rfl | rfl <;>
    simp only [add_zero, zero_add, one_mul, mul_one, zero_mul, mul_zero,
      zero_pow (by decide : 3 ≠ 0), one_pow, hw3, hw13, add_self_F4, hw_w1, hw1_w, hw1_1,
      h1_w1, h1wadd, hω_mul_ω1, h1w, hww, hω1_sq] at hnorm hprod ⊢
  all_goals first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
    | exact (h01 hnorm).elim | exact (hprod.elim h0w.symm h1w_.symm).elim
    | exact (hprod.elim h0w1.symm h1w1.symm).elim

private lemma ncard_e₃Std_partW_nonAdj :
    ({x : UnitaryVertex stdHermForm | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧
      (stdHermForm x.val e₃Std.val = 0 ∨ stdHermForm x.val e₃Std.val = 1)}).ncard = 6 := by
  have h1w : (ωF4 + 1) * ωF4 = 1 := mul_comm ωF4 _ ▸ hω_mul_ω1
  have hww : ωF4 * ωF4 = ωF4 + 1 := by rw [← sq, ωF4_sq]
  let w₃ : Fin 6 → UnitaryVertex stdHermForm := fun k ↦ ⟨e₃Vec k, by
    fin_cases k <;> rw [stdHermForm_diag] <;> simp [e₃Vec, pow_three_eq_one_F4 ωF4_ne_zero,
      pow_three_eq_one_F4 F4_four_distinct.2.2.1.symm, add_self_F4]⟩
  have hinj : Function.Injective w₃ := by
    intro a b hab; have hv := congrArg UnitaryVertex.val hab
    obtain ⟨h01, h0w, _, h1w_, _, _⟩ := F4_four_distinct
    fin_cases a <;> fin_cases b <;>
      simp [w₃, e₃Vec, funext_iff, Fin.forall_fin_succ, h01, h01.symm, h0w, h0w.symm,
        h1w_, h1w_.symm] at hv ⊢
  have he3_left : ∀ x : Fin 3 → F4,
      stdHermForm e₃Std.val x = x 0 + x 1 + (ωF4 + 1) * x 2 := fun x ↦ by
    rw [stdHermForm_apply, Fin.sum_univ_three]; simp [e₃Std, σF4_ωF4, add_assoc]
  have hset : {x : UnitaryVertex stdHermForm | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧
      (stdHermForm x.val e₃Std.val = 0 ∨ stdHermForm x.val e₃Std.val = 1)} = Set.range w₃ := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨hxW, hxh⟩
      have hne0 := isNonIsoHyperovalPartition_std.h_ne_zero_across isSymm_stdHermForm
        (by simp) hxW (partWtilde_stdH₁_eq ▸ e₃Std_mem_partWtilde)
      have he3 : x.val 0 + x.val 1 + (ωF4 + 1) * x.val 2 = 1 := by
        rw [← he3_left, ← isSymm_stdHermForm.eq, hxh.resolve_left hne0, map_one]
      have hx2 : x.val 2 = ωF4 * (1 + x.val 0 + x.val 1) := by
        linear_combination ωF4 * he3 - x.val 2 * hω_mul_ω1 -
          (ωF4 * (x.val 0 + x.val 1)) * two_eq_zero_F4
      have hnorm := x.norm_eq_one; rw [stdHermForm_diag, hx2] at hnorm
      have hprod := (mem_stdPartW_iff x).mp hxW; rw [hx2] at hprod
      obtain ⟨k, hk⟩ := F4_e₃_solve hnorm hprod
      exact ⟨k, UnitaryVertex.ext (by ext i; fin_cases i <;> simp [w₃, ← hk, hx2])⟩
    · rintro ⟨k, rfl⟩
      have hsym : ∀ y : UnitaryVertex stdHermForm, stdHermForm e₃Std.val y.val = 1 →
          stdHermForm y.val e₃Std.val = 0 ∨ stdHermForm y.val e₃Std.val = 1 := fun y hy ↦
        Or.inr (by rw [← isSymm_stdHermForm.eq, hy, map_one])
      refine ⟨(mem_stdPartW_iff _).mpr ?_, hsym _ ?_⟩
      · fin_cases k <;> simp [w₃, e₃Vec, hww, h1w, hω_mul_ω1]
      · rw [he3_left]; fin_cases k <;> simp [w₃, e₃Vec, h1w, add_self_F4, hω1_sq, add_assoc, hw_1_w]
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]

private lemma ncard_part_balance {V : Type*} [AddCommGroup V] [Module F4 V] [FiniteDimensional F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) (hnd : h.Nondegenerate)
    (hdim : Module.finrank F4 V = 3) {A B : Set (UnitaryVertex h)} (hdisj : Disjoint A B)
    (huniv : A ∪ B = Set.univ) (hB : B.ncard = 18) {u : UnitaryVertex h} (hu : u ∈ A) :
    ({x | x ∈ A ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)}).ncard +
      ({x | x ∈ B ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)}).ncard = 15 ∧
    ({x | x ∈ B ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)}).ncard +
      ({x | x ∈ B ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)}).ncard = 18 := by
  have hadj : ∀ x, x ∈ (unitarySymplecticGraph h).neighborSet u ↔
      x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1) := fun x ↦ by
    rw [mem_neighborSet, adj_comm, unitarySymplecticGraph_adj, altForm_eq_zero_iff hh]
  have hu1 : {x | x ∈ A ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)} ∪
      {x | x ∈ B ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)} =
      (unitarySymplecticGraph h).neighborSet u := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, hadj]
    exact ⟨fun hx ↦ hx.elim And.right fun hb ↦
        ⟨fun e ↦ Set.disjoint_left.mp hdisj (e ▸ hu) hb.1, hb.2⟩,
      fun ⟨hn, h0⟩ ↦ (show x ∈ A ∪ B by rw [huniv]; trivial).elim
        (fun ha ↦ Or.inl ⟨ha, hn, h0⟩) (fun hb ↦ Or.inr ⟨hb, h0⟩)⟩
  have hu2 : {x | x ∈ B ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)} ∪
      {x | x ∈ B ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)} = B := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ hx.elim And.left And.left, fun hxB ↦ (em (h x.val u.val = 0 ∨
      h x.val u.val = 1)).elim (fun h0 ↦ Or.inl ⟨hxB, h0⟩)
      (fun h0 ↦ Or.inr ⟨hxB, not_zero_one_iff_omega.mp h0⟩)⟩
  have h15 : ((unitarySymplecticGraph h).neighborSet u).ncard = 15 := by
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact (isProperSRGWith_unitarySymplecticGraph hh hnd hdim).isSRGWith.regular u
  refine ⟨?_, ?_⟩
  · rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun _ a b ↦
      Set.disjoint_left.mp hdisj (Set.mem_ofPred_eq.mp a).1 (Set.mem_ofPred_eq.mp b).1)
      (Set.toFinite _) (Set.toFinite _), hu1, h15]
  · rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun _ a b ↦
      not_zero_one_iff_omega.mpr (Set.mem_ofPred_eq.mp b).2 (Set.mem_ofPred_eq.mp a).2)
      (Set.toFinite _) (Set.toFinite _), hu2, hB]

private lemma ncard_e₃Std_partWtilde :
    ({x : UnitaryVertex stdHermForm | x ∈ partWtilde stdHermForm stdH₁ ∧
      x ≠ e₃Std ∧ (stdHermForm x.val e₃Std.val = 0 ∨ stdHermForm x.val e₃Std.val = 1)}).ncard =
      9 := by
  have hb := (ncard_part_balance isSymm_stdHermForm nondegenerate_stdHermForm (by simp)
    isNonIsoHyperovalPartition_std.partW_disjoint_partWtilde.symm
    ((Set.union_comm _ _).trans isNonIsoHyperovalPartition_std.partW_union_partWtilde_eq_univ)
    (isNonIsoHyperovalPartition_std.ncard_partW isSymm_stdHermForm)
    (partWtilde_stdH₁_eq ▸ e₃Std_mem_partWtilde)).1
  rw [← partWtilde_stdH₁_eq, ncard_e₃Std_partW_nonAdj] at hb; omega

private lemma ncard_neighborSet_inter_of_iso {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂) {u : V} {v : W} (huv : φ u = v)
    (A₁ : Set V) (A₂ : Set W) (hA : ∀ x, x ∈ A₁ ↔ φ x ∈ A₂) :
    (G₁.neighborSet u ∩ A₁).ncard = (G₂.neighborSet v ∩ A₂).ncard := by
  have himg : φ '' (G₁.neighborSet u ∩ A₁) = G₂.neighborSet v ∩ A₂ := by
    ext y; simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet]
    exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hxy⟩ ↦ hxy ▸ ⟨huv ▸ φ.map_adj_iff.mpr hx1, (hA x).mp hx2⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨φ.symm y, ⟨φ.map_adj_iff.mp (by simpa [huv] using hy1),
        (hA _).mpr (by simpa using hy2)⟩, φ.apply_symm_apply y⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

private lemma inter_left_of_union_disjoint {α : Type*} {A B S T N : Set α}
    (hdisj : Disjoint A B) (hN : N = S ∪ T) (hS : S ⊆ A) (hT : T ⊆ B) : N ∩ A = S := by
  rw [hN]; ext x
  exact ⟨fun ⟨hx, hxA⟩ ↦ hx.elim id fun hxT ↦ (Set.disjoint_left.mp hdisj hxA (hT hxT)).elim,
    fun hxS ↦ ⟨Or.inl hxS, hS hxS⟩⟩

private lemma neighborSet_switchedGraph_mem_partW_eq {V : Type*} [AddCommGroup V] [Module F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) {H₀ H₁ : Set (ℙ F4 V)}
    (hp : IsNonIsoHyperovalPartition h H₀ H₁) {u : UnitaryVertex h} (hu : u ∈ partW h H₀) :
    (switchedGraph h H₀).neighborSet u =
      {x | x ∈ partW h H₀ ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)} ∪
      {x | x ∈ partWtilde h H₁ ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)} := by
  have huWt := (mem_partWtilde_iff_not_partW hp u).not.mpr (not_not.mpr hu)
  ext x; simp only [mem_neighborSet, Set.mem_union, Set.mem_ofPred_eq]
  rw [adj_comm, switchedGraph_adj_iff hh hp x u]
  by_cases hxW : x ∈ partW h H₀
  · have := (mem_partWtilde_iff_not_partW hp x).not.mpr (not_not.mpr hxW); tauto
  · have := (mem_partWtilde_iff_not_partW hp x).mpr hxW; have : x ≠ u := fun e ↦ hxW (e ▸ hu); tauto

private lemma neighborSet_switchedGraph_mem_partWtilde_eq {V : Type*} [AddCommGroup V] [Module F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) {H₀ H₁ : Set (ℙ F4 V)}
    (hp : IsNonIsoHyperovalPartition h H₀ H₁) {u : UnitaryVertex h} (hu : u ∈ partWtilde h H₁) :
    (switchedGraph h H₀).neighborSet u =
      {x | x ∈ partWtilde h H₁ ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)} ∪
      {x | x ∈ partW h H₀ ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)} := by
  have huW := (mem_partWtilde_iff_not_partW hp u).mp hu
  ext x; simp only [mem_neighborSet, Set.mem_union, Set.mem_ofPred_eq]
  rw [adj_comm, switchedGraph_adj_iff hh hp x u]
  by_cases hxWt : x ∈ partWtilde h H₁
  · have := (mem_partWtilde_iff_not_partW hp x).mp hxWt; tauto
  · have := not_not.mp ((mem_partWtilde_iff_not_partW hp x).not.mp hxWt)
    have : x ≠ u := fun e ↦ hxWt (e ▸ hu); tauto

private lemma exists_iso_std {V : Type*} [AddCommGroup V] [Module F4 V] [FiniteDimensional F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm) (hnd : h.Nondegenerate)
    (hdim : Module.finrank F4 V = 3) {H₀ H₁ : Set (ℙ F4 V)}
    (hp : IsNonIsoHyperovalPartition h H₀ H₁) (u : UnitaryVertex h) :
    ∃ χ : switchedGraph h H₀ ≃g stdSwitchedGraph,
      (∀ x, x ∈ partW h H₀ ↔ χ x ∈ partW stdHermForm (stdT₀ ∪ stdT 1)) ∧
      (χ u = u₁Std ∨ χ u = u₃Std) := by
  let Φ := switchedGraphIsoStd hh hnd hdim hp
  let stdIso : switchedGraph stdHermForm (stdT₀ ∪ stdT 1) ≃g stdSwitchedGraph :=
    ⟨Equiv.refl _, by rw [stdSwitchedGraph_def]; exact fun {_ _} ↦ Iff.rfl⟩
  obtain ⟨ψ, hψW, hψu⟩ := exists_stdSwitchedAut_to_u₁_or_u₃ (Φ u)
  refine ⟨Φ.trans (stdIso.trans ψ), fun x ↦ ?_, hψu⟩
  change x ∈ partW h H₀ ↔ ψ (Φ x) ∈ partW stdHermForm (stdT₀ ∪ stdT 1)
  rw [hψW, switchedGraphIsoStd_mem_partW]

private lemma switchedGraph_decomp_common {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3) {H₀ : Set (ℙ F4 V)}
    {A B : Set (UnitaryVertex h)} (hdisj : Disjoint A B) (huniv : A ∪ B = Set.univ)
    (hB : B.ncard = 18) {u : UnitaryVertex h} (hu : u ∈ A)
    (heq : (switchedGraph h H₀).neighborSet u =
      {x | x ∈ A ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)} ∪
      {x | x ∈ B ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)})
    {Astd : Set (UnitaryVertex stdHermForm)} {e w : UnitaryVertex stdHermForm}
    (χ : switchedGraph h H₀ ≃g stdSwitchedGraph) (hχu : χ u = w) (hχA : ∀ x, x ∈ A ↔ χ x ∈ Astd)
    (χe : switchedGraph stdHermForm (stdT₀ ∪ stdT 1) ≃g stdSwitchedGraph) (hχeu : χe e = w)
    (hχeA : ∀ x, x ∈ Astd ↔ χe x ∈ Astd)
    (he9 : ((switchedGraph stdHermForm (stdT₀ ∪ stdT 1)).neighborSet e ∩ Astd).ncard = 9) :
    (switchedGraph h H₀).neighborSet u =
      {x | x ∈ A ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)} ∪
      {x | x ∈ B ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)} ∧
    Disjoint {x | x ∈ A ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)}
      {x | x ∈ B ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)} ∧
    ({x | x ∈ A ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)}).ncard = 9 ∧
    ({x | x ∈ B ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)}).ncard = 12 := by
  have hloc := inter_left_of_union_disjoint hdisj heq (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)
  have hc9 : ({x | x ∈ A ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)}).ncard = 9 := by
    rw [← hloc, ncard_neighborSet_inter_of_iso χ hχu _ _ hχA,
      ← ncard_neighborSet_inter_of_iso χe hχeu _ _ hχeA, he9]
  have hbal := ncard_part_balance hh hnd hdim hdisj huniv hB hu
  exact ⟨heq, Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hdisj h1.1 h2.1, hc9,
    by omega⟩

private lemma partW_iso_eq_u₁Std {V' : Type*} [AddCommGroup V'] [Module F4 V']
    {h' : V' →ₛₗ[σF4] V' →ₗ[F4] F4} {H₀' : Set (ℙ F4 V')} {v : UnitaryVertex h'}
    (hv : v ∈ partW h' H₀') {ψ : switchedGraph h' H₀' ≃g stdSwitchedGraph}
    (hψ : ∀ x, x ∈ partW h' H₀' ↔ ψ x ∈ partW stdHermForm (stdT₀ ∪ stdT 1))
    (hψv : ψ v = u₁Std ∨ ψ v = u₃Std) : ψ v = u₁Std :=
  hψv.resolve_right fun h3 ↦ Set.disjoint_left.mp
    isNonIsoHyperovalPartition_std.partW_disjoint_partWtilde ((hψ _).mp hv)
    (h3 ▸ partWtilde_stdH₁_eq ▸ u₃Std_mem_partWtilde)

private lemma partWtilde_iso_eq_u₃Std {V' : Type*} [AddCommGroup V'] [Module F4 V']
    {h' : V' →ₛₗ[σF4] V' →ₗ[F4] F4} {H₀' H₁' : Set (ℙ F4 V')}
    (hp' : IsNonIsoHyperovalPartition h' H₀' H₁') {v : UnitaryVertex h'}
    (hv : v ∈ partWtilde h' H₁') {ψ : switchedGraph h' H₀' ≃g stdSwitchedGraph}
    (hψ : ∀ x, x ∈ partW h' H₀' ↔ ψ x ∈ partW stdHermForm (stdT₀ ∪ stdT 1))
    (hψv : ψ v = u₁Std ∨ ψ v = u₃Std) :
    (∀ x, x ∈ partWtilde h' H₁' ↔ ψ x ∈ partWtilde stdHermForm stdH₁) ∧ ψ v = u₃Std := by
  refine ⟨fun x ↦ ?_, hψv.resolve_left fun h1 ↦
    (hψ v).not.mp ((mem_partWtilde_iff_not_partW hp' v).mp hv) (h1 ▸ u₁Std_mem_partW)⟩
  rw [mem_partWtilde_iff_not_partW hp', partWtilde_stdH₁_eq,
    mem_partWtilde_iff_not_partW isNonIsoHyperovalPartition_std, hψ]

/-- Neighbor decomposition for `u ∈ partW h H₀` in `switchedGraph h H₀`: `9` neighbors in `partW`
and `12` neighbors in `partWtilde`. -/
theorem switchedGraph_neighborSet_partW_decomp {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁)
    {u : UnitaryVertex h} (hu : u ∈ partW h H₀) :
    (switchedGraph h H₀).neighborSet u =
      {x | x ∈ partW h H₀ ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)} ∪
      {x | x ∈ partWtilde h H₁ ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)} ∧
    Disjoint
      {x | x ∈ partW h H₀ ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)}
      {x | x ∈ partWtilde h H₁ ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)} ∧
    ({x | x ∈ partW h H₀ ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)}).ncard = 9 ∧
    ({x | x ∈ partWtilde h H₁ ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)}).ncard = 12 := by
  obtain ⟨χ, hχW, hχu⟩ := exists_iso_std hh hnd hdim hp u
  obtain ⟨χe, hχeW, hχeu⟩ := exists_iso_std isSymm_stdHermForm nondegenerate_stdHermForm
    (by simp) isNonIsoHyperovalPartition_std e₁Std
  have he1 : ((switchedGraph stdHermForm (stdT₀ ∪ stdT 1)).neighborSet e₁Std ∩
      partW stdHermForm (stdT₀ ∪ stdT 1)).ncard = 9 := by
    rw [inter_left_of_union_disjoint isNonIsoHyperovalPartition_std.partW_disjoint_partWtilde
      (neighborSet_switchedGraph_mem_partW_eq isSymm_stdHermForm isNonIsoHyperovalPartition_std
        e₁Std_mem_partW) (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1), ncard_e₁Std_partW]
  exact switchedGraph_decomp_common hh hnd hdim hp.partW_disjoint_partWtilde
    hp.partW_union_partWtilde_eq_univ (hp.ncard_partWtilde hh) hu
    (neighborSet_switchedGraph_mem_partW_eq hh hp hu) χ (partW_iso_eq_u₁Std hu hχW hχu) hχW χe
    (partW_iso_eq_u₁Std e₁Std_mem_partW hχeW hχeu) hχeW he1

/-- Neighbor decomposition for `u ∈ partWtilde h H₁` in `switchedGraph h H₀`: `9` neighbors in
`partWtilde` and `12` neighbors in `partW`. -/
theorem switchedGraph_neighborSet_partWtilde_decomp {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁)
    {u : UnitaryVertex h} (hu : u ∈ partWtilde h H₁) :
    (switchedGraph h H₀).neighborSet u =
      {x | x ∈ partWtilde h H₁ ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)} ∪
      {x | x ∈ partW h H₀ ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)} ∧
    Disjoint
      {x | x ∈ partWtilde h H₁ ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)}
      {x | x ∈ partW h H₀ ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)} ∧
    ({x | x ∈ partWtilde h H₁ ∧ x ≠ u ∧ (h x.val u.val = 0 ∨ h x.val u.val = 1)}).ncard = 9 ∧
    ({x | x ∈ partW h H₀ ∧ (h x.val u.val = ωF4 ∨ h x.val u.val = ωF4 + 1)}).ncard = 12 := by
  obtain ⟨χ, hχW, hχu⟩ := exists_iso_std hh hnd hdim hp u
  obtain ⟨χe, hχeW, hχeu⟩ := exists_iso_std isSymm_stdHermForm nondegenerate_stdHermForm
    (by simp) isNonIsoHyperovalPartition_std e₃Std
  obtain ⟨hχWt, hχu3⟩ := partWtilde_iso_eq_u₃Std hp hu hχW hχu
  obtain ⟨hχeWt, hχeu3⟩ := partWtilde_iso_eq_u₃Std isNonIsoHyperovalPartition_std
    (partWtilde_stdH₁_eq ▸ e₃Std_mem_partWtilde) hχeW hχeu
  have hχWt' : ∀ x, x ∈ partWtilde h H₁ ↔
      χ x ∈ partWtilde stdHermForm (stdT (Units.mk0 ωF4 ωF4_ne_zero) ∪
        stdT (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)) :=
    fun x ↦ by rw [← partWtilde_stdH₁_eq]; exact hχWt x
  have hχeWt' : ∀ x, x ∈ partWtilde stdHermForm (stdT (Units.mk0 ωF4 ωF4_ne_zero) ∪
        stdT (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)) ↔
      χe x ∈ partWtilde stdHermForm (stdT (Units.mk0 ωF4 ωF4_ne_zero) ∪
        stdT (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)) :=
    fun x ↦ (hχeWt x).trans (by rw [partWtilde_stdH₁_eq])
  have he3 : ((switchedGraph stdHermForm (stdT₀ ∪ stdT 1)).neighborSet e₃Std ∩
      partWtilde stdHermForm (stdT (Units.mk0 ωF4 ωF4_ne_zero) ∪
        stdT (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm))).ncard = 9 := by
    rw [inter_left_of_union_disjoint isNonIsoHyperovalPartition_std.partW_disjoint_partWtilde.symm
      (neighborSet_switchedGraph_mem_partWtilde_eq isSymm_stdHermForm isNonIsoHyperovalPartition_std
        (partWtilde_stdH₁_eq ▸ e₃Std_mem_partWtilde)) (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1),
      ← partWtilde_stdH₁_eq, ncard_e₃Std_partWtilde]
  exact switchedGraph_decomp_common hh hnd hdim hp.partW_disjoint_partWtilde.symm
    ((Set.union_comm _ _).trans hp.partW_union_partWtilde_eq_univ) (hp.ncard_partW hh) hu
    (neighborSet_switchedGraph_mem_partWtilde_eq hh hp hu) χ hχu3 hχWt' χe hχeu3 hχeWt' he3

/-- On `stdSwitchedGraph`, `u₁Std ∈ W` has `9` neighbors in `partW` and `12` in `partWtilde`. -/
theorem stdSwitchedGraph_neighborFinset_u₁Std_decomp :
    (stdSwitchedGraph.neighborSet u₁Std =
      {x | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧ x ≠ u₁Std ∧
        (stdHermForm x.val u₁Std.val = 0 ∨ stdHermForm x.val u₁Std.val = 1)} ∪
      {x | x ∈ partWtilde stdHermForm stdH₁ ∧
        (stdHermForm x.val u₁Std.val = ωF4 ∨ stdHermForm x.val u₁Std.val = ωF4 + 1)}) ∧
    ({x : UnitaryVertex stdHermForm | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧ x ≠ u₁Std ∧
        (stdHermForm x.val u₁Std.val = 0 ∨ stdHermForm x.val u₁Std.val = 1)}).ncard = 9 ∧
    ({x : UnitaryVertex stdHermForm | x ∈ partWtilde stdHermForm stdH₁ ∧
        (stdHermForm x.val u₁Std.val = ωF4 ∨ stdHermForm x.val u₁Std.val = ωF4 + 1)}).ncard = 12 ∧
    (stdSwitchedGraph.neighborFinset u₁Std).card = 21 := by
  obtain ⟨heq, hdisj, hc1, hc2⟩ := switchedGraph_neighborSet_partW_decomp
    isSymm_stdHermForm nondegenerate_stdHermForm (by simp) isNonIsoHyperovalPartition_std
    u₁Std_mem_partW
  rw [← partWtilde_stdH₁_eq] at heq hdisj hc2
  have heq' : stdSwitchedGraph.neighborSet u₁Std =
      (switchedGraph stdHermForm (stdT₀ ∪ stdT 1)).neighborSet u₁Std := by
    ext x; simp [mem_neighborSet, stdSwitchedGraph_def]
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  exact ⟨heq'.trans heq, hc1, hc2, by rw [heq', heq, Set.ncard_union_eq hdisj (Set.toFinite _)
    (Set.toFinite _), hc1, hc2]⟩

/-- On `stdSwitchedGraph`, `u₃Std ∈ W̃` has `9` neighbors in `partWtilde` and `12` in `partW`. -/
theorem stdSwitchedGraph_neighborFinset_u₃Std_decomp :
    (stdSwitchedGraph.neighborSet u₃Std =
      {x | x ∈ partWtilde stdHermForm stdH₁ ∧ x ≠ u₃Std ∧
        (stdHermForm x.val u₃Std.val = 0 ∨ stdHermForm x.val u₃Std.val = 1)} ∪
      {x | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧
        (stdHermForm x.val u₃Std.val = ωF4 ∨ stdHermForm x.val u₃Std.val = ωF4 + 1)}) ∧
    ({x : UnitaryVertex stdHermForm | x ∈ partWtilde stdHermForm stdH₁ ∧ x ≠ u₃Std ∧
        (stdHermForm x.val u₃Std.val = 0 ∨ stdHermForm x.val u₃Std.val = 1)}).ncard = 9 ∧
    ({x : UnitaryVertex stdHermForm | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧
        (stdHermForm x.val u₃Std.val = ωF4 ∨ stdHermForm x.val u₃Std.val = ωF4 + 1)}).ncard = 12 ∧
    (stdSwitchedGraph.neighborFinset u₃Std).card = 21 := by
  obtain ⟨heq, hdisj, hc1, hc2⟩ := switchedGraph_neighborSet_partWtilde_decomp
    isSymm_stdHermForm nondegenerate_stdHermForm (by simp) isNonIsoHyperovalPartition_std
    (partWtilde_stdH₁_eq ▸ u₃Std_mem_partWtilde)
  rw [← partWtilde_stdH₁_eq] at heq hdisj hc1
  have heq' : stdSwitchedGraph.neighborSet u₃Std =
      (switchedGraph stdHermForm (stdT₀ ∪ stdT 1)).neighborSet u₃Std := by
    ext x; simp [mem_neighborSet, stdSwitchedGraph_def]
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  exact ⟨heq'.trans heq, hc1, hc2, by rw [heq', heq, Set.ncard_union_eq hdisj (Set.toFinite _)
    (Set.toFinite _), hc1, hc2]⟩

/-- The switched graph `switchedGraph h H₀` is `21`-regular. -/
theorem isRegularOfDegree_switchedGraph {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    (switchedGraph h H₀).IsRegularOfDegree 21 := by
  intro u; rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset]
  rcases (by rw [hp.partW_union_partWtilde_eq_univ]; trivial :
      u ∈ partW h H₀ ∪ partWtilde h H₁) with hu | hu
  · obtain ⟨heq, hd, c1, c2⟩ := switchedGraph_neighborSet_partW_decomp hh hnd hdim hp hu
    rw [heq, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), c1, c2]
  · obtain ⟨heq, hd, c1, c2⟩ := switchedGraph_neighborSet_partWtilde_decomp hh hnd hdim hp hu
    rw [heq, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), c1, c2]

/-- Counterexample showing that omitting `x ≠ u₁Std` in the `partW` neighbor set includes
`u₁Std` itself, giving cardinality `10 ≠ 9`. -/
theorem erratum_lem42_omit_ne_counterexample :
    ({x : UnitaryVertex stdHermForm | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧
        (stdHermForm x.val u₁Std.val = 0 ∨ stdHermForm x.val u₁Std.val = 1)}).ncard = 10 ∧
    ({x : UnitaryVertex stdHermForm | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧
        (stdHermForm x.val u₁Std.val = 0 ∨ stdHermForm x.val u₁Std.val = 1)}).ncard ≠ 9 := by
  let S₀ : Set (UnitaryVertex stdHermForm) := {x | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧
    x ≠ u₁Std ∧ (stdHermForm x.val u₁Std.val = 0 ∨ stdHermForm x.val u₁Std.val = 1)}
  have hS₁ : {x : UnitaryVertex stdHermForm | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧
      (stdHermForm x.val u₁Std.val = 0 ∨ stdHermForm x.val u₁Std.val = 1)} = insert u₁Std S₀ := by
    ext x; simp only [S₀, Set.mem_insert_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxW, hxh⟩ ↦ (em (x = u₁Std)).elim Or.inl fun h ↦ Or.inr ⟨hxW, h, hxh⟩,
      fun h ↦ h.elim (fun e ↦ e.symm ▸ ⟨u₁Std_mem_partW, Or.inr u₁Std.norm_eq_one⟩)
        fun ⟨hxW, _, hxh⟩ ↦ ⟨hxW, hxh⟩⟩
  have hcard : ({x : UnitaryVertex stdHermForm | x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∧
      (stdHermForm x.val u₁Std.val = 0 ∨ stdHermForm x.val u₁Std.val = 1)}).ncard = 10 := by
    rw [hS₁, Set.ncard_insert_of_notMem (fun h ↦ (Set.mem_ofPred_eq.mp h).2.1 rfl)
        (Set.toFinite S₀), show S₀.ncard = 9 from stdSwitchedGraph_neighborFinset_u₁Std_decomp.2.1]
  exact ⟨hcard, by omega⟩

/-! ### Section 2: Seidel matrix proof and Lemma 4.3 (`srg(36, 21, 12, 12)`) -/

/-- Seidel matrix quadratic identity for `unitarySymplecticGraph h`: `S ^ 2 = 35 • 1 - 2 • S`. -/
theorem unitarySymplecticGraph_seidelMatrix_sq {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3) :
    (unitarySymplecticGraph h).seidelMatrix ℤ ^ 2 =
      (35 : ℤ) • 1 - (2 : ℤ) • (unitarySymplecticGraph h).seidelMatrix ℤ := by
  let G := unitarySymplecticGraph h
  let S := G.seidelMatrix ℤ; let J := AssociationScheme.allOnes (UnitaryVertex h) ℤ
  have hsrg := isProperSRGWith_unitarySymplecticGraph hh hnd hdim
  have hA2 : G.adjMatrix ℤ ^ 2 = (9 : ℤ) • 1 + (6 : ℤ) • J := by
    have hsq := hsrg.adjMatrix_sq_eq ℤ; ext u v; have huv := congrFun (congrFun hsq u) v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at huv ⊢
    linear_combination huv
  have hJJ : J * J = (36 : ℤ) • J := by
    simpa [card_unitaryVertex hh hnd hdim] using allOnes_mul_allOnes (V := UnitaryVertex h) ℤ
  have hSJ : S * J = (5 : ℤ) • J := by
    simpa [show ((36 : ℤ) - 1 - 2 * 15) = 5 by norm_num] using hsrg.seidelMatrix_mul_allOnes ℤ
  have hJS : J * S = (5 : ℤ) • J := by
    simpa [show ((36 : ℤ) - 1 - 2 * 15) = 5 by norm_num] using hsrg.allOnes_mul_seidelMatrix ℤ
  have hsq := congrArg (· ^ 2) (two_smul_adjMatrix_eq G ℤ)
  rw [sq, smul_mul_assoc, mul_smul_comm, ← sq, smul_smul, hA2, sq,
    show (J - 1 - S) * (J - 1 - S) = J * J - J - J * S - (J - 1 - S) - (S * J - S - S * S) by
      simp only [mul_sub, sub_mul, mul_one, one_mul]; abel, hJJ, hSJ, hJS] at hsq
  ext u v; rw [sq]; have huv := congrFun (congrFun hsq u) v; dsimp only [S, J] at huv ⊢
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at huv ⊢
  linear_combination -huv

/-- Seidel matrix quadratic identity for `switchedGraph h H₀`: `S' ^ 2 = 35 • 1 - 2 • S'`. -/
theorem switchedGraph_seidelMatrix_sq {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3) (H₀ : Set (ℙ F4 V)) :
    (switchedGraph h H₀).seidelMatrix ℤ ^ 2 =
      (35 : ℤ) • 1 - (2 : ℤ) • (switchedGraph h H₀).seidelMatrix ℤ := by
  classical
  let G := unitarySymplecticGraph h; let D := switchingDiag (partW h H₀) ℤ
  let S := G.seidelMatrix ℤ
  have hS' : (switchedGraph h H₀).seidelMatrix ℤ = D * S * D :=
    (show (switchedGraph h H₀).seidelMatrix ℤ = (G.seidelSwitch (partW h H₀)).seidelMatrix ℤ by
      ext u v; simp [seidelMatrix_apply, switchedGraph_def, G]).trans
      (seidelMatrix_seidelSwitch_paper G (partW h H₀) ℤ)
  have hDD : D * D = 1 := switchingDiag_mul_self (partW h H₀) ℤ
  calc (switchedGraph h H₀).seidelMatrix ℤ ^ 2 = D * (S * (D * D) * S) * D := by
        simp only [hS', sq, Matrix.mul_assoc]
    _ = D * ((35 : ℤ) • 1 - (2 : ℤ) • S) * D := by
        rw [hDD, mul_one, ← sq, unitarySymplecticGraph_seidelMatrix_sq hh hnd hdim]
    _ = (35 : ℤ) • 1 - (2 : ℤ) • (switchedGraph h H₀).seidelMatrix ℤ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hDD, hS']

private lemma unitaryVertex_nonempty {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3) : Nonempty (UnitaryVertex h) :=
  Fintype.card_pos_iff.mp (by rw [card_unitaryVertex hh hnd hdim]; decide)

/-- `switchedGraph h H₀` is not the complete graph on `UnitaryVertex h`. -/
theorem switchedGraph_ne_top {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    switchedGraph h H₀ ≠ ⊤ := by
  intro htop; obtain ⟨u⟩ := unitaryVertex_nonempty hh hnd hdim
  have hdeg := isRegularOfDegree_switchedGraph hh hnd hdim hp u
  have hnbr : (switchedGraph h H₀).neighborFinset u = Finset.univ.erase u := by
    ext v; simp [htop, ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
    card_unitaryVertex hh hnd hdim] at hdeg; omega

/-- `switchedGraph h H₀` is not the empty graph on `UnitaryVertex h`. -/
theorem switchedGraph_ne_bot {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    switchedGraph h H₀ ≠ ⊥ := by
  intro hbot; obtain ⟨u⟩ := unitaryVertex_nonempty hh hnd hdim
  have hdeg := isRegularOfDegree_switchedGraph hh hnd hdim hp u
  have hnbr : (switchedGraph h H₀).neighborFinset u = ∅ := by ext v; simp [hbot]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_empty] at hdeg; omega

/-- The switched graph `switchedGraph h H₀` is a proper `srg(36, 21, 12, 12)`. -/
theorem isProperSRGWith_switchedGraph {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    IsProperSRGWith (switchedGraph h H₀) 36 21 12 12 := by
  let G' := switchedGraph h H₀
  let A' := G'.adjMatrix ℤ; let J := AssociationScheme.allOnes (UnitaryVertex h) ℤ
  have hreg := isRegularOfDegree_switchedGraph hh hnd hdim hp
  have hA'J : A' * J = (21 : ℤ) • J := by simpa using IsRegularOfDegree.adjMatrix_mul_allOnes ℤ hreg
  have hJA' : J * A' = (21 : ℤ) • J := by simpa using IsRegularOfDegree.allOnes_mul_adjMatrix ℤ hreg
  have hJJ : J * J = (36 : ℤ) • J := by
    simpa [card_unitaryVertex hh hnd hdim] using allOnes_mul_allOnes (V := UnitaryVertex h) ℤ
  have hsq := congrArg (· ^ 2) (seidelMatrix_def G' ℤ)
  rw [switchedGraph_seidelMatrix_sq hh hnd hdim H₀, seidelMatrix_def G' ℤ, sq,
    show (J - 1 - (2 : ℤ) • A') * (J - 1 - (2 : ℤ) • A') =
      J * J - J - (2 : ℤ) • (J * A') - (J - 1 - (2 : ℤ) • A') -
        ((2 : ℤ) • (A' * J) - (2 : ℤ) • A' - (4 : ℤ) • (A' * A')) by
      simp only [mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul]; norm_num; abel, hJJ, hJA', hA'J, ← sq] at hsq
  have hA'sq : A' ^ 2 = (21 : ℤ) • 1 + (12 : ℤ) • A' + (12 : ℤ) • (J - 1 - A') := by
    ext u v; have huv := congrFun (congrFun hsq u) v; dsimp only [A', J] at huv ⊢
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at huv ⊢
    linarith
  exact isProperSRGWith_of_adjMatrix_eq (switchedGraph_ne_top hh hnd hdim hp)
    (switchedGraph_ne_bot hh hnd hdim hp) (card_unitaryVertex hh hnd hdim) hA'sq ⟨hA'J, hJA'⟩

/-- Counterexample showing `S ^ 2 = 35 • 1 - 2 • S ≠ 35 • 1 + 2 • S` for the Seidel matrix `S`
of `unitarySymplecticGraph stdHermForm`. -/
theorem erratum_eq5_seidel_sq_counterexample :
    (unitarySymplecticGraph stdHermForm).seidelMatrix ℤ ^ 2 ≠
      (35 : ℤ) • 1 + (2 : ℤ) • (unitarySymplecticGraph stdHermForm).seidelMatrix ℤ := by
  intro heq
  have hsq := unitarySymplecticGraph_seidelMatrix_sq isSymm_stdHermForm nondegenerate_stdHermForm
    (by simp)
  let e₂Std : UnitaryVertex stdHermForm := ⟨![0, 1, 0],
    (stdHermForm_self_eq_one_iff _).mpr (Or.inl ⟨1, 1, by ext k; fin_cases k <;> simp⟩)⟩
  have hne : e₁Std ≠ e₂Std := fun h ↦ (one_ne_zero : (1 : F4) ≠ 0)
    (by simpa [e₁Std, e₂Std] using congrFun (congrArg UnitaryVertex.val h) 0)
  have hadj : (unitarySymplecticGraph stdHermForm).Adj e₁Std e₂Std :=
    (unitarySymplecticGraph_adj stdHermForm e₁Std e₂Std).mpr ⟨hne,
      (altForm_eq_zero_iff isSymm_stdHermForm _ _).mpr
        (Or.inl (by dsimp only [e₁Std, e₂Std]; rw [stdHermForm_fin3]; simp))⟩
  have hS : (unitarySymplecticGraph stdHermForm).seidelMatrix ℤ e₁Std e₂Std = -1 := by
    rw [seidelMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hadj hn)]
  have hdiff := congrFun (congrFun (hsq.symm.trans heq) e₁Std) e₂Std
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_ne hne, hS] at hdiff; omega

/-- Classical `DecidablePred` instance for membership in `partW h H₀`. -/
noncomputable instance instDecidablePredMemPartW {V : Type*} [AddCommGroup V] [Module F4 V]
    (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₀ : Set (ℙ F4 V)) :
    DecidablePred (· ∈ partW h H₀) :=
  Classical.decPred _

/-- Counterexample showing `S' ^ 2 = D * S ^ 2 * D ≠ D * S * D` for `stdSwitchedGraph`. -/
theorem erratum_eq6_seidelSwitch_sq_counterexample
    [DecidablePred (· ∈ partW stdHermForm (stdT₀ ∪ stdT 1))] :
    stdSwitchedGraph.seidelMatrix ℤ ^ 2 ≠
      switchingDiag (partW stdHermForm (stdT₀ ∪ stdT 1)) ℤ *
        (unitarySymplecticGraph stdHermForm).seidelMatrix ℤ *
        switchingDiag (partW stdHermForm (stdT₀ ∪ stdT 1)) ℤ := by
  intro heq
  have hseid : stdSwitchedGraph.seidelMatrix ℤ =
      (switchedGraph stdHermForm (stdT₀ ∪ stdT 1)).seidelMatrix ℤ := by
    ext u v; simp [seidelMatrix_apply, stdSwitchedGraph_def]
  have hconj : switchingDiag (partW stdHermForm (stdT₀ ∪ stdT 1)) ℤ *
      (unitarySymplecticGraph stdHermForm).seidelMatrix ℤ *
      switchingDiag (partW stdHermForm (stdT₀ ∪ stdT 1)) ℤ = stdSwitchedGraph.seidelMatrix ℤ := by
    rw [hseid, show (switchedGraph stdHermForm (stdT₀ ∪ stdT 1)).seidelMatrix ℤ =
        ((unitarySymplecticGraph stdHermForm).seidelSwitch
          (partW stdHermForm (stdT₀ ∪ stdT 1))).seidelMatrix ℤ by
      ext u v; simp [seidelMatrix_apply, switchedGraph_def]]
    exact (seidelMatrix_seidelSwitch_paper _ _ ℤ).symm
  have hsq := switchedGraph_seidelMatrix_sq isSymm_stdHermForm nondegenerate_stdHermForm (by simp)
    (stdT₀ ∪ stdT 1)
  have heval := congrFun (congrFun ((hseid ▸ hsq).symm.trans (heq.trans hconj)) u₁Std) u₁Std
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    seidelMatrix_apply_self, smul_eq_mul] at heval; omega

/-! ### Section 3: Complementary graph `srg(36, 14, 4, 6)` -/

/-- `(switchedGraph h H₀)ᶜ` is a proper `srg(36, 14, 4, 6)`. -/
theorem isProperSRGWith_switchedGraph_compl {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    IsProperSRGWith (switchedGraph h H₀)ᶜ 36 14 4 6 :=
  (isProperSRGWith_switchedGraph hh hnd hdim hp).compl

/-- `(switchedGraph h H₀)ᶜ` is a proper `srg(36, 14, 4, 6)` with the three-type edge
characterization. -/
theorem switchedGraph_compl_thm45 {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    IsProperSRGWith (switchedGraph h H₀)ᶜ 36 14 4 6 ∧
      ∀ u v : UnitaryVertex h, (switchedGraph h H₀)ᶜ.Adj u v ↔ u ≠ v ∧
        ((u ∈ partW h H₀ ∧ v ∈ partW h H₀ ∧ (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1)) ∨
         (u ∈ partWtilde h H₁ ∧ v ∈ partWtilde h H₁ ∧
           (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1)) ∨
         (((u ∈ partW h H₀ ∧ v ∈ partWtilde h H₁) ∨
             (u ∈ partWtilde h H₁ ∧ v ∈ partW h H₀)) ∧ h u.val v.val = 1)) :=
  ⟨isProperSRGWith_switchedGraph_compl hh hnd hdim hp, switchedGraph_compl_adj_iff hh hdim hp⟩

end Papers.arxiv_2601_12235
