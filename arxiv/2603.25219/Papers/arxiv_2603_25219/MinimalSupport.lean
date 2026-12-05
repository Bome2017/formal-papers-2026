module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.ReducedDensity

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Minimal Supports of Graph-State Stabilizer Groups

This module proves that every vertex of any graph `G` belongs to a minimal support `M ⊆ V` of
`(graphStabilizerCode G).stabilizer` via an off-diagonal symmetric-matrix exchange theorem over
`ZMod 2`, classifies the structure of minimal supports (`|S_G(M)| = 2` or `|S_G(M)| = 4` with
`|M|` even), and characterizes size-2 minimal supports with `|S_G(M)| = 4` as isolated `K₂`
connected components of `G`:

* `exists_minimalSupport_mem`: every vertex belongs to a minimal support of `S_G`.
* `minimalSupport_structure`: injectivity of `P ↦ (P.xVec v, P.zVec v)` and cardinality `2` or `4`.
* `isolatedK2_iff_minSupp_card2_4`: characterization of isolated `K₂` components.
-/

public section

noncomputable section

open Finset Submodule
open InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2603_25219

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

section MinimalSupport

variable {V : Type*} [Fintype V] [DecidableEq V]

private def adjZ2 (G : SimpleGraph V) (u v : V) : ZMod 2 :=
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  if G.Adj u v then 1 else 0

omit [Fintype V] [DecidableEq V] in
private lemma adjZ2_symm (G : SimpleGraph V) (u v : V) : adjZ2 G u v = adjZ2 G v u := by
  classical
  simp [adjZ2, G.adj_comm]

private lemma graphStab_mem_iff_zVec_eq (G : SimpleGraph V) (x : V → ZMod 2) :
    ∃! P : PauliOp V, P ∈ (graphStabilizerCode G).stabilizer ∧ P.xVec = x ∧
      P.zVec = fun v ↦ ∑ w : V, adjZ2 G v w * x w := by
  classical
  have hv_mem : (fun q ↦ (x q, ∑ w : V, adjZ2 G q w * x w)) ∈
      (graphStabilizerCode G).symplecticSubspace := by
    have hlin : (fun q ↦ (x q, ∑ w : V, adjZ2 G q w * x w)) =
        ∑ w : V, x w • (graphStabilizerGen G w).symplecticVec := by
      ext q
      · simp only [Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, Prod.smul_fst, smul_eq_mul,
          PauliOp.symplecticVec_apply, graphStabilizerGen_xVec]
        rw [Finset.sum_eq_single q]
        · simp
        · intro w _ hw; simp [Pi.single_eq_of_ne (Ne.symm hw)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, Prod.smul_snd, smul_eq_mul,
          PauliOp.symplecticVec_apply, graphStabilizerGen_zVec]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [adjZ2, G.adj_comm q w]
        by_cases h : G.Adj w q <;> simp [h]
    rw [hlin]
    refine Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ ?_
    refine StabilizerCode.mem_symplecticSubspace_iff.mpr ⟨graphStabilizerGen G w, ?_, rfl⟩
    rw [graphStabilizerCode_stabilizer_eq]
    exact Subgroup.subset_closure ⟨w, rfl⟩
  obtain ⟨P, hP, hPeq⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp hv_mem
  have hPx : P.xVec = x := funext fun q ↦ by
    simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hPeq q)
  have hPz : P.zVec = fun v ↦ ∑ w : V, adjZ2 G v w * x w := funext fun q ↦ by
    simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (congrFun hPeq q)
  refine ⟨P, ⟨hP, hPx, hPz⟩, fun Q ⟨hQ, hQx, hQz⟩ ↦ ?_⟩
  exact graphStab_symplectic_injective G hQ hP (hQx.trans hPx.symm) (hQz.trans hPz.symm)

private lemma graphStab_zVec_eq (G : SimpleGraph V) {P : PauliOp V}
    (hP : P ∈ (graphStabilizerCode G).stabilizer) :
    P.zVec = fun v ↦ ∑ w : V, adjZ2 G v w * P.xVec w := by
  classical
  rw [graphStabilizerCode_stabilizer_eq] at hP
  refine Subgroup.closure_induction
    (p := fun Q _ ↦ Q.zVec = fun v ↦ ∑ w : V, adjZ2 G v w * Q.xVec w) ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨u, rfl⟩
    ext v
    simp only [graphStabilizerGen_xVec, graphStabilizerGen_zVec]
    rw [Finset.sum_eq_single u]
    · simp [adjZ2, G.adj_comm v u]
    · intro w _ hw; simp [Pi.single_eq_of_ne hw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · ext v; simp
  · intro Q₁ Q₂ _ _ h₁ h₂
    ext v
    have hz := congrArg Prod.snd (congrFun (PauliOp.symplecticVec_mul Q₁ Q₂) v)
    simp only [PauliOp.symplecticVec_apply, Pi.add_apply, Prod.snd_add] at hz
    rw [hz, congrFun h₁ v, congrFun h₂ v, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hxw := congrArg Prod.fst (congrFun (PauliOp.symplecticVec_mul Q₁ Q₂) w)
    simp only [PauliOp.symplecticVec_apply, Pi.add_apply, Prod.fst_add] at hxw
    rw [hxw, mul_add]
  · intro Q _ hQ
    ext v
    have hz := congrArg Prod.snd (congrFun (PauliOp.symplecticVec_inv Q) v)
    simp only [PauliOp.symplecticVec_apply] at hz
    rw [hz, congrFun hQ v]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hxw := congrArg Prod.fst (congrFun (PauliOp.symplecticVec_inv Q) w)
    simp only [PauliOp.symplecticVec_apply] at hxw
    rw [hxw]

private lemma localStab_card_eq_one_iff_biadj_inj (G : SimpleGraph V) (M : Finset V) :
    (localStabFinset G M).card = 1 ↔
      Function.Injective (fun x : M → ZMod 2 ↦ fun w : (Mᶜ : Finset V) ↦
        ∑ u : M, adjZ2 G w.1 u.1 * x u) := by
  have h1_mem : (1 : PauliOp V) ∈ localStabFinset G M :=
    (mem_localStabFinset_iff G M 1).mpr
      ⟨(graphStabilizerCode G).stabilizer.one_mem, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  constructor
  · intro hcard x₁ x₂ heq
    have hlin : ∀ w : (Mᶜ : Finset V), ∑ u : M, adjZ2 G w.1 u.1 * (x₁ u + x₂ u) = 0 := fun w ↦ by
      have hw := congrFun heq w
      dsimp only at hw
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hw, zmod2_add_self]
    let x : V → ZMod 2 := fun v ↦ if hv : v ∈ M then x₁ ⟨v, hv⟩ + x₂ ⟨v, hv⟩ else 0
    obtain ⟨P, ⟨hP, hPx, hPz⟩, _⟩ := graphStab_mem_iff_zVec_eq G x
    have hP_loc : P ∈ localStabFinset G M := by
      rw [mem_localStabFinset_iff]
      refine ⟨hP, fun v hv ↦ ⟨by simp [hPx, x, hv], ?_⟩⟩
      rw [hPz]; dsimp only
      have hsum : ∑ w : V, adjZ2 G v w * x w =
          ∑ u : M, adjZ2 G v u.1 * (x₁ u + x₂ u) := by
        rw [← Finset.sum_subset (Finset.subset_univ M) (fun w _ hw ↦ by simp [x, hw]),
          ← Finset.sum_coe_sort M]
        refine Finset.sum_congr rfl fun u _ ↦ by simp [x, u.2]
      rw [hsum]; exact hlin ⟨v, Finset.mem_compl.mpr hv⟩
    have hP1 : P = 1 := by
      have hsub : ({1, P} : Finset (PauliOp V)) ⊆ localStabFinset G M := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      by_contra hne
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hne), hcard] at hle; omega
    ext ⟨u, hu⟩
    have hxu := congrFun hPx u
    rw [hP1] at hxu
    have hx0 : x₁ ⟨u, hu⟩ + x₂ ⟨u, hu⟩ = 0 := by simpa [x, hu] using hxu.symm
    have := congrArg (· + x₂ ⟨u, hu⟩) hx0
    simpa [add_assoc, zmod2_add_self] using this
  · intro hinj
    rw [Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext P; simp only [Finset.mem_singleton]
    constructor
    · intro hP
      rw [mem_localStabFinset_iff] at hP
      have hPz := graphStab_zVec_eq G hP.1
      let xM : M → ZMod 2 := fun u ↦ P.xVec u.1
      have hmap0 : (fun w : (Mᶜ : Finset V) ↦ ∑ u : M, adjZ2 G w.1 u.1 * xM u) =
          (fun w : (Mᶜ : Finset V) ↦ ∑ u : M, adjZ2 G w.1 u.1 * (0 : M → ZMod 2) u) := by
        ext ⟨w, hw⟩
        have hw' : w ∉ M := Finset.mem_compl.mp hw
        have hz0 : P.zVec w = 0 := (hP.2 w hw').2
        rw [hPz] at hz0; dsimp only at hz0
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        rw [← hz0, ← Finset.sum_subset (Finset.subset_univ M)
          (fun u _ hu ↦ by rw [(hP.2 u hu).1, mul_zero]), ← Finset.sum_coe_sort M]
      have hxM0 : xM = 0 := hinj hmap0
      have hPx0 : P.xVec = 0 := funext fun v ↦ by
        by_cases hv : v ∈ M
        · exact congrFun hxM0 ⟨v, hv⟩
        · exact (hP.2 v hv).1
      have hPz0 : P.zVec = 0 := by ext v; rw [hPz]; simp [hPx0]
      exact graphStab_symplectic_injective G hP.1 (graphStabilizerCode G).stabilizer.one_mem
        hPx0 hPz0
    · rintro rfl; exact h1_mem

omit [Fintype V] in
/-- **Symmetric matrix off-diagonal exchange over `ZMod 2`**: if `R, C` are disjoint of equal size
with bijective adjacency block `A_{R, C}`, then for any `v ∈ C` there exists `w ∈ R` such that
`A_{(R \ {w}) ∪ {v}, (C \ {v}) ∪ {w}}` is bijective. -/
private lemma symm_adjZ2_exchange (G : SimpleGraph V) (R C : Finset V)
    (hdisj : Disjoint R C) (hcard : R.card = C.card) {v : V} (hv : v ∈ C)
    (hbij : Function.Bijective (fun x : C → ZMod 2 ↦ fun r : R ↦ ∑ u : C, adjZ2 G r.1 u.1 * x u)) :
    ∃ w ∈ R, Function.Bijective
      (fun x : ((C.erase v) ∪ {w} : Finset V) → ZMod 2 ↦
        fun r : ((R.erase w) ∪ {v} : Finset V) ↦
          ∑ u : ((C.erase v) ∪ {w} : Finset V), adjZ2 G r.1 u.1 * x u) := by
  let B : Finset V := C.erase v
  let Rv : Finset V := insert v R
  have hv_notR : v ∉ R := Finset.disjoint_right.mp hdisj hv
  let M_lin : (C → ZMod 2) ≃ₗ[ZMod 2] (R → ZMod 2) :=
    LinearEquiv.ofBijective
      { toFun := fun x r ↦ ∑ u : C, adjZ2 G r.1 u.1 * x u
        map_add' := fun x y ↦ funext fun r ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a x ↦ funext fun r ↦ by
          simp [smul_eq_mul, Finset.mul_sum, mul_left_comm] } hbij
  let MT_lin : (R → ZMod 2) →ₗ[ZMod 2] (C → ZMod 2) :=
    { toFun := fun y u ↦ ∑ r : R, adjZ2 G r.1 u.1 * y r
      map_add' := fun y₁ y₂ ↦ funext fun u ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a y ↦ funext fun u ↦ by
        simp [smul_eq_mul, Finset.mul_sum, mul_left_comm] }
  have hMT_inj : Function.Injective MT_lin := by
    intro y₁ y₂ heq
    have hdiff : ∀ u : C, ∑ r : R, adjZ2 G r.1 u.1 * (y₁ r + y₂ r) = 0 := fun u ↦ by
      have hu := congrFun heq u
      simp only [MT_lin, LinearMap.coe_mk, AddHom.coe_mk] at hu
      simp_rw [mul_add, Finset.sum_add_distrib]; rw [hu, zmod2_add_self]
    ext r
    have hdot : ∀ x : C → ZMod 2, ∑ q : R, (y₁ q + y₂ q) * M_lin x q = 0 := fun x ↦ by
      have hM_apply : ∀ q : R, M_lin x q = ∑ u : C, adjZ2 G q.1 u.1 * x u := fun _ ↦ rfl
      simp_rw [hM_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have h1 : (∑ q : R, (y₁ q + y₂ q) * (adjZ2 G q.1 u.1 * x u)) =
          x u * ∑ q : R, adjZ2 G q.1 u.1 * (y₁ q + y₂ q) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
      rw [h1, hdiff u, mul_zero]
    have h0 := hdot (M_lin.symm (Pi.single r 1))
    rw [M_lin.apply_symm_apply, Finset.sum_eq_single r] at h0
    · simp only [Pi.single_eq_same, mul_one] at h0
      have := congrArg (· + y₂ r) h0
      simpa [add_assoc, zmod2_add_self] using this
    · intro q _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hMT_bij : Function.Bijective MT_lin :=
    (Fintype.bijective_iff_injective_and_card MT_lin).mpr
      ⟨hMT_inj, by simp [Fintype.card_pi, hcard]⟩
  obtain ⟨cR, hcR⟩ := hMT_bij.2 (Pi.single (⟨v, hv⟩ : C) 1)
  let c : Rv → ZMod 2 := fun r ↦ if hr : r.1 ∈ R then cR ⟨r.1, hr⟩ else 0
  let L_RvB : (Rv → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2) :=
    { toFun := fun y b ↦ ∑ r : Rv, adjZ2 G r.1 b.1 * y r
      map_add' := fun y₁ y₂ ↦ funext fun b ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a y ↦ funext fun b ↦ by
        simp [smul_eq_mul, Finset.mul_sum, mul_left_comm] }
  let K := LinearMap.ker L_RvB
  have hc_mem_K : c ∈ K := by
    rw [LinearMap.mem_ker]; ext ⟨b, hb⟩
    have hbC : b ∈ C := Finset.mem_of_mem_erase hb
    have hbv : b ≠ v := Finset.ne_of_mem_erase hb
    have hsum : ∑ r : Rv, adjZ2 G r.1 b * c r = ∑ r : R, adjZ2 G r.1 b * cR r := by
      have hsub : R ⊆ Rv := Finset.subset_insert v R
      calc ∑ r : Rv, adjZ2 G r.1 b * c r
          = ∑ r ∈ Rv, adjZ2 G r b * (if hr : r ∈ R then cR ⟨r, hr⟩ else 0) :=
            Finset.sum_coe_sort Rv (fun r ↦ adjZ2 G r b * (if hr : r ∈ R then cR ⟨r, hr⟩ else 0))
        _ = ∑ r ∈ R, adjZ2 G r b * (if hr : r ∈ R then cR ⟨r, hr⟩ else 0) :=
            (Finset.sum_subset hsub fun r _ hr ↦ by simp [hr]).symm
        _ = ∑ r : R, adjZ2 G r.1 b * cR r := by
            rw [← Finset.sum_coe_sort R]
            refine Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
    change ∑ r : Rv, adjZ2 G r.1 b * c r = 0
    rw [hsum]
    have hcb := congrFun hcR ⟨b, hbC⟩
    have hne : (⟨b, hbC⟩ : C) ≠ ⟨v, hv⟩ := fun h ↦ hbv (congrArg Subtype.val h)
    simpa [MT_lin, Pi.single_eq_of_ne hne] using hcb
  have hAc_v : ∑ r : Rv, adjZ2 G r.1 v * c r = 1 := by
    have hsub : R ⊆ Rv := Finset.subset_insert v R
    have hsum : ∑ r : Rv, adjZ2 G r.1 v * c r = ∑ r : R, adjZ2 G r.1 v * cR r := by
      calc ∑ r : Rv, adjZ2 G r.1 v * c r
          = ∑ r ∈ Rv, adjZ2 G r v * (if hr : r ∈ R then cR ⟨r, hr⟩ else 0) :=
            Finset.sum_coe_sort Rv (fun r ↦ adjZ2 G r v * (if hr : r ∈ R then cR ⟨r, hr⟩ else 0))
        _ = ∑ r ∈ R, adjZ2 G r v * (if hr : r ∈ R then cR ⟨r, hr⟩ else 0) :=
            (Finset.sum_subset hsub fun r _ hr ↦ by simp [hr]).symm
        _ = ∑ r : R, adjZ2 G r.1 v * cR r := by
            rw [← Finset.sum_coe_sort R]
            refine Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
    rw [hsum]
    simpa [MT_lin] using congrFun hcR ⟨v, hv⟩
  have hK_dim : Module.finrank (ZMod 2) K = 2 := by
    have hsurj : Function.Surjective L_RvB := by
      intro z
      let zC : C → ZMod 2 := fun u ↦
        if hu : u.1 = v then 0 else z ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩
      obtain ⟨yR, hyR⟩ := hMT_bij.2 zC
      refine ⟨fun r ↦ if hr : r.1 ∈ R then yR ⟨r.1, hr⟩ else 0, ?_⟩
      ext ⟨b, hb⟩
      have hbC : b ∈ C := Finset.mem_of_mem_erase hb
      have hbv : b ≠ v := Finset.ne_of_mem_erase hb
      change ∑ r : Rv, adjZ2 G r.1 b * (if hr : r.1 ∈ R then yR ⟨r.1, hr⟩ else 0) = z ⟨b, hb⟩
      have hsum : ∑ r : Rv, adjZ2 G r.1 b * (if hr : r.1 ∈ R then yR ⟨r.1, hr⟩ else 0) =
          ∑ r : R, adjZ2 G r.1 b * yR r := by
        calc _ = ∑ r ∈ Rv, adjZ2 G r b * (if hr : r ∈ R then yR ⟨r, hr⟩ else 0) :=
              Finset.sum_coe_sort Rv _
          _ = ∑ r ∈ R, adjZ2 G r b * (if hr : r ∈ R then yR ⟨r, hr⟩ else 0) :=
              (Finset.sum_subset (Finset.subset_insert v R) fun r _ hr ↦ by simp [hr]).symm
          _ = _ := by
              rw [← Finset.sum_coe_sort R]
              refine Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
      rw [hsum]
      simpa [MT_lin, zC, hbv] using congrFun hyR ⟨b, hbC⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker L_RvB
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at hrn
    change B.card + Module.finrank (ZMod 2) K = Rv.card at hrn
    have hRv : Rv.card = R.card + 1 := Finset.card_insert_of_notMem hv_notR
    have hB : B.card + 1 = C.card := Finset.card_erase_add_one hv
    omega
  have hK0_eq : ∀ y ∈ K, y ⟨v, Finset.mem_insert_self v R⟩ = 0 → y = 0 ∨ y = c := by
    intro y hy hyv0
    let yR : R → ZMod 2 := fun r ↦ y ⟨r.1, Finset.mem_insert_of_mem r.2⟩
    have hyR_B : ∀ b : B, MT_lin yR ⟨b.1, Finset.mem_of_mem_erase b.2⟩ = 0 := by
      intro ⟨b, hb⟩
      have h0 := congrFun (LinearMap.mem_ker.mp hy) ⟨b, hb⟩
      change ∑ r : Rv, adjZ2 G r.1 b * y r = 0 at h0
      have hsum : ∑ r : Rv, adjZ2 G r.1 b * y r = ∑ r : R, adjZ2 G r.1 b * yR r := by
        have h1 : ∑ r : Rv, adjZ2 G r.1 b * y r =
            adjZ2 G v b * y ⟨v, Finset.mem_insert_self v R⟩ +
              ∑ r : R, adjZ2 G r.1 b * yR r := by
          have := Finset.sum_insert (f := fun r ↦
            if hr : r ∈ Rv then adjZ2 G r b * y ⟨r, hr⟩ else 0) hv_notR
          calc ∑ r : Rv, adjZ2 G r.1 b * y r
              = ∑ r ∈ Rv, (if hr : r ∈ Rv then adjZ2 G r b * y ⟨r, hr⟩ else 0) := by
                rw [← Finset.sum_coe_sort Rv]; refine Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
            _ = _ := by
                rw [this, dite_eq_left (Finset.mem_insert_self v R), ← Finset.sum_coe_sort R]
                congr 1; refine Finset.sum_congr rfl fun r _ ↦ by
                  rw [dite_eq_left (Finset.mem_insert_of_mem r.2)]
        rw [h1, hyv0, mul_zero, zero_add]
      simpa [MT_lin] using hsum.symm.trans h0
    rcases zmod2_cases (MT_lin yR ⟨v, hv⟩) with h0 | h1
    · left
      have hMT0 : MT_lin yR = 0 := by
        ext ⟨u, hu⟩
        by_cases huv : u = v
        · subst huv; exact h0
        · exact hyR_B ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩⟩
      have hyR0 : yR = 0 := hMT_inj (hMT0.trans (map_zero MT_lin).symm)
      ext ⟨r, hr⟩
      rcases Finset.mem_insert.mp hr with rfl | hrR
      · exact hyv0
      · exact congrFun hyR0 ⟨r, hrR⟩
    · right
      have hMT1 : MT_lin yR = Pi.single (⟨v, hv⟩ : C) 1 := by
        ext ⟨u, hu⟩
        by_cases huv : u = v
        · subst huv; simp [h1]
        · have hne : (⟨u, hu⟩ : C) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
          simp [Pi.single_eq_of_ne hne, hyR_B ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩⟩]
      have hyRc : yR = cR := hMT_inj (hMT1.trans hcR.symm)
      ext ⟨r, hr⟩
      rcases Finset.mem_insert.mp hr with rfl | hrR
      · simp [c, hv_notR, hyv0]
      · simp [c, hrR, ← hyRc, yR]
  have hex_d : ∃ d ∈ K, d ⟨v, Finset.mem_insert_self v R⟩ = 1 := by
    by_contra hall; push Not at hall
    have hK_le : ∀ y : K, y.1 ∈ ({0, c} : Finset (Rv → ZMod 2)) := fun y ↦ by
      have hyv0 : y.1 ⟨v, Finset.mem_insert_self v R⟩ = 0 := by
        rcases zmod2_cases (y.1 ⟨v, Finset.mem_insert_self v R⟩) with h | h
        · exact h
        · exact False.elim (hall y.1 y.2 h)
      rcases hK0_eq y.1 y.2 hyv0 with h | h <;> simp [h]
    let : Fintype K := Fintype.ofFinite K
    have hcard_le : Fintype.card K ≤ 2 := by
      have hinj : Function.Injective
          (fun y : K ↦ (⟨y.1, hK_le y⟩ : ↥({0, c} : Finset (Rv → ZMod 2)))) :=
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      calc Fintype.card K ≤ Fintype.card ({0, c} : Finset (Rv → ZMod 2)) :=
            Fintype.card_le_of_injective _ hinj
        _ = ({0, c} : Finset (Rv → ZMod 2)).card := Fintype.card_coe _
        _ ≤ 2 := Finset.card_le_two
    let bK := Module.finBasisOfFinrankEq (ZMod 2) K hK_dim
    have hcard4 : Fintype.card K = 4 := by
      rw [Fintype.card_congr bK.equivFun.toEquiv]; simp [Fintype.card_pi, ZMod.card]
    omega
  obtain ⟨d, hd_mem_K, hdv⟩ := hex_d
  have hK_eq_cd : ∀ y ∈ K, ∃ α β : ZMod 2, y = α • c + β • d := by
    intro y hy
    let β := y ⟨v, Finset.mem_insert_self v R⟩
    have hmem : y + β • d ∈ K := K.add_mem hy (K.smul_mem β hd_mem_K)
    have hv0 : (y + β • d) ⟨v, Finset.mem_insert_self v R⟩ = 0 := by
      simp [β, hdv, zmod2_add_self]
    rcases hK0_eq _ hmem hv0 with h0 | hc_eq
    · refine ⟨0, β, ?_⟩
      ext r; have := congrArg (· + (β • d) r) (congrFun h0 r)
      simpa [add_assoc, zmod2_add_self] using this
    · refine ⟨1, β, ?_⟩
      ext r; have := congrArg (· + (β • d) r) (congrFun hc_eq r)
      simpa [add_assoc, zmod2_add_self] using this
  let Ac : Rv → ZMod 2 := fun r ↦ ∑ q : Rv, adjZ2 G r.1 q.1 * c q
  let Ad : Rv → ZMod 2 := fun r ↦ ∑ q : Rv, adjZ2 G r.1 q.1 * d q
  have hsum_one :
      ∑ w : R, (c ⟨w.1, Finset.mem_insert_of_mem w.2⟩ *
          (Ad ⟨w.1, Finset.mem_insert_of_mem w.2⟩ +
            d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ * Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩) +
        (1 + c ⟨w.1, Finset.mem_insert_of_mem w.2⟩) *
          d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ * Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩) = 1 := by
    have hsimp : ∀ w : R,
        c ⟨w.1, Finset.mem_insert_of_mem w.2⟩ *
            (Ad ⟨w.1, Finset.mem_insert_of_mem w.2⟩ +
              d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ * Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩) +
          (1 + c ⟨w.1, Finset.mem_insert_of_mem w.2⟩) *
            d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ * Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩ =
        c ⟨w.1, Finset.mem_insert_of_mem w.2⟩ * Ad ⟨w.1, Finset.mem_insert_of_mem w.2⟩ +
          d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ * Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩ := by
      intro w
      generalize c ⟨w.1, Finset.mem_insert_of_mem w.2⟩ = cw
      generalize d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ = dw
      generalize Ad ⟨w.1, Finset.mem_insert_of_mem w.2⟩ = adw
      generalize Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩ = acw
      revert cw dw adw acw; decide
    simp_rw [hsimp, Finset.sum_add_distrib]
    have hcAd : ∑ w : R, c ⟨w.1, Finset.mem_insert_of_mem w.2⟩ *
        Ad ⟨w.1, Finset.mem_insert_of_mem w.2⟩ = ∑ r : Rv, c r * Ad r := by
      have hcv0 : c ⟨v, Finset.mem_insert_self v R⟩ = 0 := by simp [c, hv_notR]
      calc ∑ w : R, c ⟨w.1, Finset.mem_insert_of_mem w.2⟩ * Ad ⟨w.1, Finset.mem_insert_of_mem w.2⟩
          = ∑ r ∈ R, (if hr : r ∈ Rv then c ⟨r, hr⟩ * Ad ⟨r, hr⟩ else 0) := by
            rw [← Finset.sum_coe_sort R]
            refine Finset.sum_congr rfl fun r _ ↦ by simp [Rv, r.2]
        _ = ∑ r ∈ Rv, (if hr : r ∈ Rv then c ⟨r, hr⟩ * Ad ⟨r, hr⟩ else 0) := by
            rw [Finset.sum_insert hv_notR, dite_eq_left (Finset.mem_insert_self v R), hcv0,
              zero_mul, zero_add]
        _ = ∑ r : Rv, c r * Ad r := by
            rw [← Finset.sum_coe_sort Rv]; refine Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
    have hdAc : ∑ w : R, d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ *
        Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩ =
        (∑ r : Rv, d r * Ac r) + 1 := by
      have hAcv_eq : Ac ⟨v, Finset.mem_insert_self v R⟩ = 1 := by
        simp only [Ac]; rw [← hAc_v]
        refine Finset.sum_congr rfl fun q _ ↦ by rw [adjZ2_symm]
      have hsplit : ∑ r : Rv, d r * Ac r =
          d ⟨v, Finset.mem_insert_self v R⟩ * Ac ⟨v, Finset.mem_insert_self v R⟩ +
            ∑ w : R, d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ *
              Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩ := by
        calc ∑ r : Rv, d r * Ac r
            = ∑ r ∈ Rv, (if hr : r ∈ Rv then d ⟨r, hr⟩ * Ac ⟨r, hr⟩ else 0) := by
              rw [← Finset.sum_coe_sort Rv]; refine Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
          _ = _ := by
              rw [Finset.sum_insert hv_notR, dite_eq_left (Finset.mem_insert_self v R),
                ← Finset.sum_coe_sort R]
              congr 1; refine Finset.sum_congr rfl fun w _ ↦
                dite_eq_left (Finset.mem_insert_of_mem w.2)
      rw [hsplit, hdv, hAcv_eq, mul_one]
      generalize ∑ w : R, d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ *
        Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩ = s
      revert s; decide
    have hsymm : ∑ r : Rv, c r * Ad r = ∑ r : Rv, d r * Ac r := by
      simp only [Ad, Ac, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by
        rw [adjZ2_symm G q.1 r.1]; ring
    rw [hcAd, hdAc, hsymm, ← add_assoc, zmod2_add_self, zero_add]
  have hex_w : ∃ w : R,
      c ⟨w.1, Finset.mem_insert_of_mem w.2⟩ *
          (Ad ⟨w.1, Finset.mem_insert_of_mem w.2⟩ +
            d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ * Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩) +
        (1 + c ⟨w.1, Finset.mem_insert_of_mem w.2⟩) *
          d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ * Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩ = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∀ w : R,
        c ⟨w.1, Finset.mem_insert_of_mem w.2⟩ *
            (Ad ⟨w.1, Finset.mem_insert_of_mem w.2⟩ +
              d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ * Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩) +
          (1 + c ⟨w.1, Finset.mem_insert_of_mem w.2⟩) *
            d ⟨w.1, Finset.mem_insert_of_mem w.2⟩ * Ac ⟨w.1, Finset.mem_insert_of_mem w.2⟩ = 0 :=
      fun w ↦ by
        rcases zmod2_cases _ with h | h
        · exact h
        · exact False.elim (hall w h)
    rw [Finset.sum_eq_zero (fun w _ ↦ h0 w)] at hsum_one
    exact zmod2_zero_ne_one hsum_one
  obtain ⟨⟨w, hwR⟩, hw_eq⟩ := hex_w
  refine ⟨w, hwR, ?_⟩
  let R' : Finset V := (R.erase w) ∪ {v}
  let C' : Finset V := (C.erase v) ∪ {w}
  have hw_notC : w ∉ C := Finset.disjoint_left.mp hdisj hwR
  have hcard_eq : R'.card = C'.card := by
    have h1 : R'.card = R.card := by
      have hv_not : v ∉ R.erase w := fun h ↦ hv_notR (Finset.mem_of_mem_erase h)
      change ((R.erase w) ∪ {v}).card = R.card
      rw [Finset.union_singleton, Finset.card_insert_of_notMem hv_not,
        Finset.card_erase_add_one hwR]
    have h2 : C'.card = C.card := by
      have hw_not : w ∉ C.erase v := fun h ↦ hw_notC (Finset.mem_of_mem_erase h)
      change ((C.erase v) ∪ {w}).card = C.card
      rw [Finset.union_singleton, Finset.card_insert_of_notMem hw_not, Finset.card_erase_add_one hv]
    rw [h1, h2, hcard]
  let N_lin : (C' → ZMod 2) →ₗ[ZMod 2] (R' → ZMod 2) :=
    { toFun := fun x r ↦ ∑ u : C', adjZ2 G r.1 u.1 * x u
      map_add' := fun x₁ x₂ ↦ funext fun r ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ funext fun r ↦ by
        simp [smul_eq_mul, Finset.mul_sum, mul_left_comm] }
  let NT_lin : (R' → ZMod 2) →ₗ[ZMod 2] (C' → ZMod 2) :=
    { toFun := fun y u ↦ ∑ r : R', adjZ2 G r.1 u.1 * y r
      map_add' := fun y₁ y₂ ↦ funext fun u ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a y ↦ funext fun u ↦ by
        simp [smul_eq_mul, Finset.mul_sum, mul_left_comm] }
  have hNT_inj : Function.Injective NT_lin := by
    intro y₁ y₂ heq
    let y : Rv → ZMod 2 := fun r ↦
      if hr : r.1 ∈ R' then y₁ ⟨r.1, hr⟩ + y₂ ⟨r.1, hr⟩ else 0
    have hy_R'sub : R' ⊆ Rv := by
      intro x hx
      simp only [R', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hx
      rcases hx with ⟨_, hxR⟩ | hxv
      · exact Finset.mem_insert_of_mem hxR
      · exact hxv ▸ Finset.mem_insert_self v R
    have hw_notR' : w ∉ R' := by
      intro h; simp only [R', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at h
      rcases h with ⟨hne, _⟩ | hwv
      · exact hne rfl
      · exact hv_notR (hwv ▸ hwR)
    have hy_w0 : y ⟨w, Finset.mem_insert_of_mem hwR⟩ = 0 := by simp [y, hw_notR']
    have hy_sum : ∀ u : V, ∑ r : Rv, adjZ2 G r.1 u * y r =
        ∑ r : R', adjZ2 G r.1 u * (y₁ r + y₂ r) := fun u ↦ by
      calc ∑ r : Rv, adjZ2 G r.1 u * y r
          = ∑ r ∈ Rv, adjZ2 G r u * (if hr : r ∈ R' then y₁ ⟨r, hr⟩ + y₂ ⟨r, hr⟩ else 0) :=
            Finset.sum_coe_sort Rv (fun r ↦
              adjZ2 G r u * (if hr : r ∈ R' then y₁ ⟨r, hr⟩ + y₂ ⟨r, hr⟩ else 0))
        _ = ∑ r ∈ R', adjZ2 G r u * (if hr : r ∈ R' then y₁ ⟨r, hr⟩ + y₂ ⟨r, hr⟩ else 0) :=
            (Finset.sum_subset hy_R'sub fun r _ hr ↦ by simp [hr]).symm
        _ = ∑ r : R', adjZ2 G r.1 u * (y₁ r + y₂ r) := by
            rw [← Finset.sum_coe_sort R']
            refine Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
    have hy_C'0 : ∀ u : C', ∑ r : Rv, adjZ2 G r.1 u.1 * y r = 0 := fun u ↦ by
      rw [hy_sum]
      have hu := congrFun heq u
      simp only [NT_lin, LinearMap.coe_mk, AddHom.coe_mk] at hu
      simp_rw [mul_add, Finset.sum_add_distrib]; rw [hu, zmod2_add_self]
    have hy_K : y ∈ K := by
      rw [LinearMap.mem_ker]; ext ⟨b, hb⟩
      exact hy_C'0 ⟨b, Finset.mem_union_left _ hb⟩
    have hy_Aw : ∑ r : Rv, adjZ2 G r.1 w * y r = 0 :=
      hy_C'0 ⟨w, Finset.mem_union_right _ (Finset.mem_singleton_self w)⟩
    obtain ⟨α, β, hy_eq⟩ := hK_eq_cd y hy_K
    have hy_w_eq : α * c ⟨w, Finset.mem_insert_of_mem hwR⟩ +
        β * d ⟨w, Finset.mem_insert_of_mem hwR⟩ = 0 := by
      have h := congrFun hy_eq ⟨w, Finset.mem_insert_of_mem hwR⟩
      simpa [hy_w0] using h.symm
    have hy_Aw_eq : α * Ac ⟨w, Finset.mem_insert_of_mem hwR⟩ +
        β * Ad ⟨w, Finset.mem_insert_of_mem hwR⟩ = 0 := by
      rw [hy_eq] at hy_Aw
      have hlin : ∑ r : Rv, adjZ2 G r.1 w * (α • c + β • d) r =
          α * Ac ⟨w, Finset.mem_insert_of_mem hwR⟩ + β * Ad ⟨w, Finset.mem_insert_of_mem hwR⟩ := by
        simp only [Ac, Ad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by rw [adjZ2_symm G r.1 w]; ring
      rwa [hlin] at hy_Aw
    have hαβ0 : α = 0 ∧ β = 0 := by
      have hdec : ∀ a b cw dw acw adw : ZMod 2,
          cw * (adw + dw * acw) + (1 + cw) * dw * acw = 1 →
          a * cw + b * dw = 0 → a * acw + b * adw = 0 → a = 0 ∧ b = 0 := by decide
      exact hdec α β _ _ _ _ hw_eq hy_w_eq hy_Aw_eq
    have hy0 : y = 0 := by rw [hy_eq, hαβ0.1, hαβ0.2]; simp
    ext r
    have h0 := congrFun hy0 ⟨r.1, hy_R'sub r.2⟩
    have hsum0 : y₁ r + y₂ r = 0 := by simpa [y, r.2] using h0
    have := congrArg (· + y₂ r) hsum0
    simpa [add_assoc, zmod2_add_self] using this
  have hNT_bij : Function.Bijective NT_lin :=
    (Fintype.bijective_iff_injective_and_card NT_lin).mpr
      ⟨hNT_inj, by simp [Fintype.card_pi, hcard_eq]⟩
  have hN_inj : Function.Injective N_lin := by
    intro x₁ x₂ heq
    have hdiff : ∀ r : R', ∑ u : C', adjZ2 G r.1 u.1 * (x₁ u + x₂ u) = 0 := fun r ↦ by
      have hr := congrFun heq r
      simp only [N_lin, LinearMap.coe_mk, AddHom.coe_mk] at hr
      simp_rw [mul_add, Finset.sum_add_distrib]; rw [hr, zmod2_add_self]
    ext u
    obtain ⟨y, hy⟩ := hNT_bij.2 (Pi.single u 1)
    have hdot : ∑ r : R', y r * (∑ q : C', adjZ2 G r.1 q.1 * (x₁ q + x₂ q)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hdiff r, mul_zero]
    have hswap : ∑ r : R', y r * (∑ q : C', adjZ2 G r.1 q.1 * (x₁ q + x₂ q)) =
        ∑ q : C', (NT_lin y q) * (x₁ q + x₂ q) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [NT_lin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hswap, hy, Finset.sum_eq_single u] at hdot
    · simp only [Pi.single_eq_same, one_mul] at hdot
      have := congrArg (· + x₂ u) hdot
      simpa [add_assoc, zmod2_add_self] using this
    · intro q _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact (Fintype.bijective_iff_injective_and_card N_lin).mpr
    ⟨hN_inj, by simp [Fintype.card_pi, hcard_eq]⟩

/-- **Minimal support covering theorem**: every vertex `v ∈ V` of any graph `G` belongs to a
minimal support `M ⊆ V` of `(graphStabilizerCode G).stabilizer`. -/
theorem exists_minimalSupport_mem (G : SimpleGraph V) (v : V) :
    ∃ M : Finset V, v ∈ M ∧ 1 < (localStabFinset G M).card ∧
      ∀ M' ⊂ M, (localStabFinset G M').card = 1 := by
  classical
  let S_indep : Finset (Finset V) :=
    Finset.univ.filter fun B : Finset V ↦ v ∉ B ∧ (localStabFinset G B).card = 1
  have hS_ne : S_indep.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_empty v, ?_⟩⟩
    rw [localStab_card_eq_one_iff_biadj_inj]
    intro x₁ x₂ _; ext ⟨u, hu⟩; exact False.elim (Finset.notMem_empty u hu)
  obtain ⟨B, hB_mem, hB_max⟩ := Finset.exists_max_image S_indep Finset.card hS_ne
  simp only [S_indep, Finset.mem_filter, Finset.mem_univ, true_and] at hB_mem
  have hBv_gt1 : 1 < (localStabFinset G (insert v B)).card := by
    have hge1 : 1 ≤ (localStabFinset G (insert v B)).card :=
      Finset.one_le_card.mpr ⟨1, (mem_localStabFinset_iff G _ 1).mpr
        ⟨(graphStabilizerCode G).stabilizer.one_mem, fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩
    by_contra hle1
    have heq1 : (localStabFinset G (insert v B)).card = 1 := by omega
    let C := insert v B
    have hinj := (localStab_card_eq_one_iff_biadj_inj G C).mp heq1
    let rowVec : (Cᶜ : Finset V) → (C → ZMod 2) := fun r u ↦ adjZ2 G r.1 u.1
    have hspan_top : Submodule.span (ZMod 2) (Set.range rowVec) = ⊤ := by
      by_contra hne_top
      have hdual_ne : Submodule.euclideanDual (Submodule.span (ZMod 2) (Set.range rowVec)) ≠ ⊥ := by
        intro hbot
        have hsum := Submodule.finrank_add_finrank_euclideanDual
          (Submodule.span (ZMod 2) (Set.range rowVec))
        rw [hbot, finrank_bot, add_zero] at hsum
        exact hne_top (Submodule.eq_top_of_finrank_eq
          (by rw [hsum, Module.finrank_fintype_fun_eq_card]))
      obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual_ne
      have hzero : (fun w : (Cᶜ : Finset V) ↦ ∑ u : C, adjZ2 G w.1 u.1 * x u) =
          (fun w : (Cᶜ : Finset V) ↦ ∑ u : C, adjZ2 G w.1 u.1 * (0 : C → ZMod 2) u) := by
        ext w
        have hdot : x ⬝ᵥ rowVec w = 0 :=
          Submodule.mem_euclideanDual'.mp hx_mem _ (Submodule.subset_span ⟨w, rfl⟩)
        rw [dotProduct_comm] at hdot
        simpa [dotProduct, rowVec] using hdot
      exact hx0 (hinj hzero)
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent (ZMod 2) (Set.range rowVec)
    have hs_top : Submodule.span (ZMod 2) s = ⊤ := hs_span.trans hspan_top
    let : Fintype s := Fintype.ofFinite s
    have hcard_s : s.ncard = C.card := by
      let b : Module.Basis s (ZMod 2) (C → ZMod 2) :=
        Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype]; exact le_of_eq hs_top.symm)
      have hfin := Module.finrank_eq_card_basis b
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfin
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← hfin]
    have hchoose : ∀ x ∈ s, ∃ r : (Cᶜ : Finset V), rowVec r = x := fun x hx ↦ hs_sub hx
    choose fR hfR using hchoose
    let R : Finset V := s.toFinset.attach.image fun x ↦ (fR x.1 (Set.mem_toFinset.mp x.2)).1
    have hR_sub_compl : R ⊆ Cᶜ := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
      exact (fR x.1 (Set.mem_toFinset.mp x.2)).2
    have hR_disj : Disjoint R C := Finset.disjoint_left.mpr fun r hr ↦
      Finset.mem_compl.mp (hR_sub_compl hr)
    have hfR_inj :
        Function.Injective (fun x : s.toFinset ↦ (fR x.1 (Set.mem_toFinset.mp x.2)).1) := by
      intro x₁ x₂ h
      have hsub : fR x₁.1 (Set.mem_toFinset.mp x₁.2) = fR x₂.1 (Set.mem_toFinset.mp x₂.2) :=
        Subtype.ext h
      have h1 := hfR x₁.1 (Set.mem_toFinset.mp x₁.2)
      have h2 := hfR x₂.1 (Set.mem_toFinset.mp x₂.2)
      rw [hsub] at h1
      exact Subtype.ext (h1.symm.trans h2)
    have hR_card : R.card = C.card := by
      rw [Finset.card_image_of_injective _ hfR_inj, Finset.card_attach,
        ← Set.ncard_eq_toFinset_card', hcard_s]
    have hM_inj : Function.Injective (fun x : C → ZMod 2 ↦
        fun r : R ↦ ∑ u : C, adjZ2 G r.1 u.1 * x u) := by
      intro x₁ x₂ heq
      have hdiff : ∀ r : R, ∑ u : C, adjZ2 G r.1 u.1 * (x₁ u + x₂ u) = 0 := fun r ↦ by
        have hr := congrFun heq r
        dsimp only at hr
        simp_rw [mul_add, Finset.sum_add_distrib]; rw [hr, zmod2_add_self]
      have horth : (x₁ + x₂) ∈ Submodule.euclideanDual (Submodule.span (ZMod 2) s) := by
        rw [Submodule.mem_euclideanDual_span]
        intro vec hvec
        let x' : s.toFinset := ⟨vec, Set.mem_toFinset.mpr hvec⟩
        let r : R := ⟨(fR vec hvec).1, Finset.mem_image.mpr ⟨x', Finset.mem_attach _ _, rfl⟩⟩
        have hrow_eq : vec = fun u : C ↦ adjZ2 G r.1 u.1 := (hfR vec hvec).symm
        rw [hrow_eq]; exact hdiff r
      rw [hs_top] at horth
      have h0 : x₁ + x₂ = 0 := by
        ext u
        have hu := Submodule.mem_euclideanDual'.mp horth (Pi.single u 1) Submodule.mem_top
        simpa [dotProduct, Pi.single_apply] using hu
      ext u
      have := congrArg (· + x₂ u) (congrFun h0 u)
      simpa [add_assoc, zmod2_add_self] using this
    have hM_bij : Function.Bijective (fun x : C → ZMod 2 ↦
        fun r : R ↦ ∑ u : C, adjZ2 G r.1 u.1 * x u) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hM_inj, by simp [Fintype.card_pi, hR_card]⟩
    obtain ⟨w, hwR, hwbij⟩ := symm_adjZ2_exchange G R C hR_disj hR_card
      (Finset.mem_insert_self v B) hM_bij
    have hBw_eq : (C.erase v) ∪ {w} = insert w B := by
      ext u
      by_cases huw : u = w <;> by_cases huv : u = v <;> simp [C, huw, huv, hB_mem.1]
    have hw_not_v : w ≠ v := fun h ↦
      Finset.disjoint_left.mp hR_disj hwR (h ▸ Finset.mem_insert_self v B)
    have hw_not_B : w ∉ B := fun h ↦
      Finset.disjoint_left.mp hR_disj hwR (Finset.mem_insert_of_mem h)
    have hBw_card1 : (localStabFinset G (insert w B)).card = 1 := by
      rw [localStab_card_eq_one_iff_biadj_inj]
      intro x₁ x₂ heq
      have hR'_sub : (R.erase w) ∪ {v} ⊆ (insert w B)ᶜ := by
        intro r hr
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hr
        rw [Finset.mem_compl]
        rcases hr with ⟨hrw, hrR⟩ | rfl
        · intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hrB
          · exact hrw rfl
          · exact Finset.disjoint_left.mp hR_disj hrR (Finset.mem_insert_of_mem hrB)
        · intro hmem
          rcases Finset.mem_insert.mp hmem with hvw | hvB
          · exact hw_not_v hvw.symm
          · exact hB_mem.1 hvB
      let x₁' : ((C.erase v) ∪ {w} : Finset V) → ZMod 2 := fun u ↦ x₁ ⟨u.1, hBw_eq ▸ u.2⟩
      let x₂' : ((C.erase v) ∪ {w} : Finset V) → ZMod 2 := fun u ↦ x₂ ⟨u.1, hBw_eq ▸ u.2⟩
      have heq' : (fun r : ((R.erase w) ∪ {v} : Finset V) ↦
          ∑ u : ((C.erase v) ∪ {w} : Finset V), adjZ2 G r.1 u.1 * x₁' u) =
          (fun r : ((R.erase w) ∪ {v} : Finset V) ↦
            ∑ u : ((C.erase v) ∪ {w} : Finset V), adjZ2 G r.1 u.1 * x₂' u) := by
        ext ⟨r, hr⟩
        have hr' := congrFun heq ⟨r, hR'_sub hr⟩
        have hsum_cast : ∀ (f : ↥(insert w B) → ZMod 2),
            ∑ u : ↥((C.erase v) ∪ {w}),
                adjZ2 G r u.1 * f (⟨u.1, hBw_eq ▸ u.2⟩ : ↥(insert w B)) =
              ∑ u : ↥(insert w B), adjZ2 G r u.1 * f u := fun f ↦ by
          refine Finset.sum_nbij (fun u ↦ (⟨u.1, hBw_eq ▸ u.2⟩ : ↥(insert w B)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun u _ ↦ ⟨⟨u.1, hBw_eq.symm ▸ u.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            (fun _ _ ↦ rfl)
        change ∑ u : ↥((C.erase v) ∪ {w}),
            adjZ2 G r u.1 * x₁ (⟨u.1, hBw_eq ▸ u.2⟩ : ↥(insert w B)) =
          ∑ u : ↥((C.erase v) ∪ {w}),
            adjZ2 G r u.1 * x₂ (⟨u.1, hBw_eq ▸ u.2⟩ : ↥(insert w B))
        rw [hsum_cast x₁, hsum_cast x₂]
        exact hr'
      have hx' := hwbij.1 heq'
      ext ⟨u, hu⟩
      exact congrFun hx' ⟨u, hBw_eq.symm ▸ hu⟩
    have hBw_in : insert w B ∈ S_indep := by
      simp only [S_indep, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ?_, hBw_card1⟩
      rcases Finset.mem_insert.mp h with hvw | hvB
      · exact hw_not_v hvw.symm
      · exact hB_mem.1 hvB
    have hle_max := hB_max (insert w B) hBw_in
    rw [Finset.card_insert_of_notMem hw_not_B] at hle_max
    omega
  let F : Finset (Finset V) :=
    (insert v B).powerset.filter fun M ↦ 1 < (localStabFinset G M).card
  have hF_ne : F.Nonempty :=
    ⟨insert v B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hBv_gt1⟩⟩
  obtain ⟨M, hM_mem, hM_min⟩ := Finset.exists_min_image F Finset.card hF_ne
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hM_mem
  have hv_in_M : v ∈ M := by
    by_contra hvM
    have hM_sub_B : M ⊆ B := fun u hu ↦ by
      rcases Finset.mem_insert.mp (hM_mem.1 hu) with rfl | huB
      · exact False.elim (hvM hu)
      · exact huB
    have hsub : localStabFinset G M ⊆ localStabFinset G B := by
      intro P hP
      rw [mem_localStabFinset_iff] at hP ⊢
      exact ⟨hP.1, fun u hu ↦ hP.2 u (fun huM ↦ hu (hM_sub_B huM))⟩
    have hle := Finset.card_le_card hsub
    omega
  refine ⟨M, hv_in_M, hM_mem.2, fun M' hM' ↦ ?_⟩
  have hge1 : 1 ≤ (localStabFinset G M').card :=
    Finset.one_le_card.mpr ⟨1, (mem_localStabFinset_iff G M' 1).mpr
      ⟨(graphStabilizerCode G).stabilizer.one_mem, fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩
  by_contra hne1
  have hgt1 : 1 < (localStabFinset G M').card := by omega
  have hM'_in : M' ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hM'.le.trans hM_mem.1), hgt1⟩
  have hle_card := hM_min M' hM'_in
  have hlt_card := Finset.card_lt_card hM'
  omega

/-- Structure of a minimal support `M` of `(graphStabilizerCode G).stabilizer`:
for every `v ∈ M` the map `P ↦ (P.xVec v, P.zVec v)` is injective on `localStabFinset G M`, and
either `|S_G(M)| = 2` or `|S_G(M)| = 4` with `M.card` even. -/
theorem minimalSupport_structure (G : SimpleGraph V) (M : Finset V)
    (hgt1 : 1 < (localStabFinset G M).card)
    (hmin : ∀ M' ⊂ M, (localStabFinset G M').card = 1) :
    (∀ v ∈ M, Function.Injective fun P : localStabFinset G M ↦ (P.1.xVec v, P.1.zVec v)) ∧
    ((localStabFinset G M).card = 2 ∨ ((localStabFinset G M).card = 4 ∧ Even M.card)) := by
  have hinj : ∀ v ∈ M,
      Function.Injective fun P : localStabFinset G M ↦ (P.1.xVec v, P.1.zVec v) := by
    intro v hv P Q heq
    have hP := (mem_localStabFinset_iff G M P.1).mp P.2
    have hQ := (mem_localStabFinset_iff G M Q.1).mp Q.2
    have hPQ_mem : P.1 * Q.1 ∈ (graphStabilizerCode G).stabilizer :=
      (graphStabilizerCode G).stabilizer.mul_mem hP.1 hQ.1
    have hPQ_supp : ∀ u ∉ M.erase v, (P.1 * Q.1).xVec u = 0 ∧ (P.1 * Q.1).zVec u = 0 := by
      intro u hu
      have hx := congrArg Prod.fst (congrFun (PauliOp.symplecticVec_mul P.1 Q.1) u)
      have hz := congrArg Prod.snd (congrFun (PauliOp.symplecticVec_mul P.1 Q.1) u)
      simp only [PauliOp.symplecticVec_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add] at hx hz
      by_cases huv : u = v
      · subst huv
        have hx' : P.1.xVec u = Q.1.xVec u := congrArg Prod.fst heq
        have hz' : P.1.zVec u = Q.1.zVec u := congrArg Prod.snd heq
        rw [hx, hz, hx', hz', zmod2_add_self, zmod2_add_self]; exact ⟨rfl, rfl⟩
      · have huM : u ∉ M := fun h ↦ hu (Finset.mem_erase.mpr ⟨huv, h⟩)
        rw [hx, hz, (hP.2 u huM).1, (hQ.2 u huM).1, (hP.2 u huM).2, (hQ.2 u huM).2]
        exact ⟨rfl, rfl⟩
    have hPQ_in : P.1 * Q.1 ∈ localStabFinset G (M.erase v) :=
      (mem_localStabFinset_iff G _ _).mpr ⟨hPQ_mem, hPQ_supp⟩
    have h1_in : (1 : PauliOp V) ∈ localStabFinset G (M.erase v) :=
      (mem_localStabFinset_iff G _ 1).mpr
        ⟨(graphStabilizerCode G).stabilizer.one_mem, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    have hcard1 := hmin (M.erase v) (Finset.erase_ssubset hv)
    have hPQ1 : P.1 * Q.1 = 1 := by
      by_contra hne
      have hle := Finset.card_le_card (s := ({1, P.1 * Q.1} : Finset (PauliOp V)))
        (t := localStabFinset G (M.erase v)) (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
      rw [Finset.card_pair (Ne.symm hne), hcard1] at hle; omega
    have hQ2 : Q.1 * Q.1 = 1 := graphStab_sq_eq_one G hQ.1
    apply Subtype.ext
    calc P.1 = P.1 * (Q.1 * Q.1) := by rw [hQ2, mul_one]
      _ = (P.1 * Q.1) * Q.1 := (mul_assoc _ _ _).symm
      _ = Q.1 := by rw [hPQ1, one_mul]
  have hM_ne : M.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    have h1 : (localStabFinset G ∅).card = 1 := by
      rw [localStab_card_eq_one_iff_biadj_inj]
      intro x₁ x₂ _; ext ⟨u, hu⟩; exact False.elim (Finset.notMem_empty u hu)
    omega
  obtain ⟨v₀, hv₀⟩ := hM_ne
  have hle4 : (localStabFinset G M).card ≤ 4 := by
    have h := Fintype.card_le_of_injective _ (hinj v₀ hv₀)
    simpa [Fintype.card_coe, ZMod.card] using h
  have h1_mem : (1 : PauliOp V) ∈ localStabFinset G M :=
    (mem_localStabFinset_iff G M 1).mpr
      ⟨(graphStabilizerCode G).stabilizer.one_mem, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have hne3 : (localStabFinset G M).card ≠ 3 := by
    intro h3
    have h2 : ((localStabFinset G M).erase 1).card = 2 := by
      rw [Finset.card_erase_of_mem h1_mem, h3]
    obtain ⟨P, Q, hPQ, herase⟩ := Finset.card_eq_two.mp h2
    have hP_in : P ∈ localStabFinset G M :=
      Finset.mem_of_mem_erase (herase ▸ Finset.mem_insert_self P {Q})
    have hQ_in : Q ∈ localStabFinset G M :=
      Finset.mem_of_mem_erase (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Q))
    have hP1 : P ≠ 1 := Finset.ne_of_mem_erase (herase ▸ Finset.mem_insert_self P {Q})
    have hQ1 : Q ≠ 1 := Finset.ne_of_mem_erase
      (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Q))
    have hP_f := (mem_localStabFinset_iff G M P).mp hP_in
    have hQ_f := (mem_localStabFinset_iff G M Q).mp hQ_in
    have hmul_in : P * Q ∈ localStabFinset G M := by
      rw [mem_localStabFinset_iff]
      refine ⟨(graphStabilizerCode G).stabilizer.mul_mem hP_f.1 hQ_f.1, fun u hu ↦ ?_⟩
      have hx := congrArg Prod.fst (congrFun (PauliOp.symplecticVec_mul P Q) u)
      have hz := congrArg Prod.snd (congrFun (PauliOp.symplecticVec_mul P Q) u)
      simp only [PauliOp.symplecticVec_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add] at hx hz
      rw [hx, hz, (hP_f.2 u hu).1, (hQ_f.2 u hu).1, (hP_f.2 u hu).2, (hQ_f.2 u hu).2]
      exact ⟨rfl, rfl⟩
    have hPQ_ne1 : P * Q ≠ 1 := by
      intro h
      have hQ2 : Q * Q = 1 := graphStab_sq_eq_one G hQ_f.1
      exact hPQ (by calc P = P * (Q * Q) := by rw [hQ2, mul_one]
        _ = (P * Q) * Q := (mul_assoc _ _ _).symm
        _ = Q := by rw [h, one_mul])
    have hmul_erase : P * Q ∈ (localStabFinset G M).erase 1 :=
      Finset.mem_erase.mpr ⟨hPQ_ne1, hmul_in⟩
    rw [herase, Finset.mem_insert, Finset.mem_singleton] at hmul_erase
    rcases hmul_erase with hEqP | hEqQ
    · exact hQ1 (mul_left_cancel (by simpa using hEqP : P * Q = P * 1))
    · exact hP1 (mul_right_cancel (by simpa using hEqQ : P * Q = 1 * Q))
  refine ⟨hinj, ?_⟩
  by_cases h2 : (localStabFinset G M).card = 2
  · exact Or.inl h2
  · have h4 : (localStabFinset G M).card = 4 := by omega
    refine Or.inr ⟨h4, ?_⟩
    have h3 : ((localStabFinset G M).erase 1).card = 3 := by
      rw [Finset.card_erase_of_mem h1_mem, h4]
    obtain ⟨P, Q, R, hPQ, _, _, herase⟩ := Finset.card_eq_three.mp h3
    have hP_er : P ∈ (localStabFinset G M).erase 1 := by rw [herase]; simp
    have hQ_er : Q ∈ (localStabFinset G M).erase 1 := by rw [herase]; simp
    have hP_in : P ∈ localStabFinset G M := Finset.mem_of_mem_erase hP_er
    have hQ_in : Q ∈ localStabFinset G M := Finset.mem_of_mem_erase hQ_er
    have hP1 : P ≠ 1 := Finset.ne_of_mem_erase hP_er
    have hQ1 : Q ≠ 1 := Finset.ne_of_mem_erase hQ_er
    have hP_f := (mem_localStabFinset_iff G M P).mp hP_in
    have hQ_f := (mem_localStabFinset_iff G M Q).mp hQ_in
    have hcomm : ∑ u : V, (P.xVec u * Q.zVec u + P.zVec u * Q.xVec u) = 0 := by
      have hsymp := (PauliOp.commute_iff_symplecticInner_eq_zero P Q).mp
        ((graphStabilizerCode G).comm_stabilizer hP_f.1 hQ_f.1)
      simpa [PauliOp.symplecticInner_def, PauliOp.symplecticVec_apply] using hsymp
    have hsum_M : ∑ u ∈ M, (P.xVec u * Q.zVec u + P.zVec u * Q.xVec u) = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ M) (fun u _ hu ↦ by
        rw [(hP_f.2 u hu).1, (hP_f.2 u hu).2]; ring)]
      exact hcomm
    have hterm1 : ∀ u ∈ M, P.xVec u * Q.zVec u + P.zVec u * Q.xVec u = 1 := fun u hu ↦ by
      have hneP : (P.xVec u, P.zVec u) ≠ (0, 0) := fun h ↦
        hP1 (congrArg Subtype.val (hinj u hu (a₁ := ⟨P, hP_in⟩) (a₂ := ⟨1, h1_mem⟩) h))
      have hneQ : (Q.xVec u, Q.zVec u) ≠ (0, 0) := fun h ↦
        hQ1 (congrArg Subtype.val (hinj u hu (a₁ := ⟨Q, hQ_in⟩) (a₂ := ⟨1, h1_mem⟩) h))
      have hnePQ : (P.xVec u, P.zVec u) ≠ (Q.xVec u, Q.zVec u) := fun h ↦
        hPQ (congrArg Subtype.val (hinj u hu (a₁ := ⟨P, hP_in⟩) (a₂ := ⟨Q, hQ_in⟩) h))
      generalize P.xVec u = a, P.zVec u = b, Q.xVec u = c, Q.zVec u = d at hneP hneQ hnePQ ⊢
      revert a b c d hneP hneQ hnePQ; decide
    rw [Finset.sum_congr rfl hterm1, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_M
    exact (ZMod.natCast_eq_zero_iff_even (n := M.card)).mp hsum_M

/-- A pair `{v, w}` is a minimal support of cardinality 4 in `S_G` if and only if `{v, w}` is an
isolated `K₂` connected component of `G`. -/
theorem isolatedK2_iff_minSupp_card2_4 (G : SimpleGraph V) {v w : V} (hvw : v ≠ w) :
    ((localStabFinset G {v, w}).card = 4 ∧
      (localStabFinset G {v}).card = 1 ∧ (localStabFinset G {w}).card = 1) ↔
      (G.Adj v w ∧ (∀ u, G.Adj v u → u = w) ∧ (∀ u, G.Adj w u → u = v)) := by
  classical
  constructor
  · rintro ⟨h4, hv1, hw1⟩
    have hsub_all : ∀ x : V → ZMod 2, (∀ u ∉ ({v, w} : Finset V), x u = 0) →
        ∀ u ∉ ({v, w} : Finset V), ∑ q : V, adjZ2 G u q * x q = 0 := by
      have hcard_x : (Finset.univ.filter fun x : V → ZMod 2 ↦
          ∀ u ∉ ({v, w} : Finset V), x u = 0).card = 4 := by
        let e : (({v, w} : Finset V) → ZMod 2) ≃
            {x : V → ZMod 2 // ∀ u ∉ ({v, w} : Finset V), x u = 0} :=
          { toFun := fun f ↦ ⟨fun u ↦ if hu : u ∈ ({v, w} : Finset V) then f ⟨u, hu⟩ else 0,
              fun u hu ↦ by simp [hu]⟩
            invFun := fun x u ↦ x.1 u.1
            left_inv := fun f ↦ funext fun u ↦ by simp [u.2]
            right_inv := fun x ↦ Subtype.ext (funext fun u ↦ by
              by_cases hu : u ∈ ({v, w} : Finset V)
              · simp [hu]
              · simp [hu, x.2 u hu]) }
        have h1 : Fintype.card {x : V → ZMod 2 // ∀ u ∉ ({v, w} : Finset V), x u = 0} =
            Fintype.card (({v, w} : Finset V) → ZMod 2) := Fintype.card_congr e.symm
        have h2 : Fintype.card (({v, w} : Finset V) → ZMod 2) = 4 := by
          rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.card_pair hvw, ZMod.card]; norm_num
        rw [h2] at h1
        simpa [Fintype.card_subtype] using h1
      have hsub : (localStabFinset G {v, w}).image PauliOp.xVec ⊆
          Finset.univ.filter fun x : V → ZMod 2 ↦ ∀ u ∉ ({v, w} : Finset V), x u = 0 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨P, hP, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu ↦
          ((mem_localStabFinset_iff G _ P).mp hP |>.2 u hu).1⟩
      have hinj_x : Set.InjOn PauliOp.xVec (localStabFinset G {v, w} : Set (PauliOp V)) := by
        intro P hP Q hQ hx
        have hPf := (mem_localStabFinset_iff G _ P).mp hP
        have hQf := (mem_localStabFinset_iff G _ Q).mp hQ
        have hz : P.zVec = Q.zVec := by
          rw [graphStab_zVec_eq G hPf.1, graphStab_zVec_eq G hQf.1, hx]
        exact graphStab_symplectic_injective G hPf.1 hQf.1 hx hz
      have himg_eq : (localStabFinset G {v, w}).image PauliOp.xVec =
          Finset.univ.filter fun x : V → ZMod 2 ↦ ∀ u ∉ ({v, w} : Finset V), x u = 0 :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injOn hinj_x, h4, hcard_x])
      intro x hx u hu
      have hx_in : x ∈ (localStabFinset G {v, w}).image PauliOp.xVec := by
        rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      rcases Finset.mem_image.mp hx_in with ⟨P, hP, rfl⟩
      have hPf := (mem_localStabFinset_iff G _ P).mp hP
      have hz0 := (hPf.2 u hu).2
      rwa [graphStab_zVec_eq G hPf.1] at hz0
    have hNv : ∀ u, G.Adj v u → u = w := by
      intro u huv
      by_contra huw
      have hu_not : u ∉ ({v, w} : Finset V) := by simp [(G.ne_of_adj huv).symm, huw]
      have h0 := hsub_all (Pi.single v 1)
        (fun q hq ↦ by simp [show q ≠ v from fun h ↦ hq (by simp [h])]) u hu_not
      rw [Finset.sum_eq_single v] at h0
      · simp only [Pi.single_eq_same, mul_one, adjZ2, G.adj_comm u v, huv, ↓reduceIte] at h0
        exact zmod2_zero_ne_one h0.symm
      · intro q _ hqv; simp [Pi.single_eq_of_ne hqv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hNw : ∀ u, G.Adj w u → u = v := by
      intro u huw
      by_contra huv
      have hu_not : u ∉ ({v, w} : Finset V) := by simp [huv, (G.ne_of_adj huw).symm]
      have h0 := hsub_all (Pi.single w 1)
        (fun q hq ↦ by simp [show q ≠ w from fun h ↦ hq (by simp [h])]) u hu_not
      rw [Finset.sum_eq_single w] at h0
      · simp only [Pi.single_eq_same, mul_one, adjZ2, G.adj_comm u w, huw, ↓reduceIte] at h0
        exact zmod2_zero_ne_one h0.symm
      · intro q _ hqw; simp [Pi.single_eq_of_ne hqw]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hadj : G.Adj v w := by
      by_contra hnot
      have hinj := (localStab_card_eq_one_iff_biadj_inj G {v}).mp hv1
      have h0 : (fun u : (({v} : Finset V)ᶜ : Finset V) ↦
          ∑ q : ({v} : Finset V), adjZ2 G u.1 q.1 * (fun _ ↦ (1 : ZMod 2)) q) =
          (fun u : (({v} : Finset V)ᶜ : Finset V) ↦
            ∑ q : ({v} : Finset V), adjZ2 G u.1 q.1 * (0 : ({v} : Finset V) → ZMod 2) q) := by
        ext ⟨u, hu⟩
        have hnot_adj : ¬ G.Adj u v := fun h ↦ hnot (hNv u h.symm ▸ h.symm)
        rw [Finset.sum_eq_single ⟨v, Finset.mem_singleton_self v⟩,
          Finset.sum_eq_single ⟨v, Finset.mem_singleton_self v⟩]
        · simp [adjZ2, hnot_adj]
        · intro q _ hq; exact (hq (Subtype.ext (Finset.mem_singleton.mp q.2))).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro q _ hq; exact (hq (Subtype.ext (Finset.mem_singleton.mp q.2))).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h10 := congrFun (hinj h0) ⟨v, Finset.mem_singleton_self v⟩
      exact zmod2_zero_ne_one h10.symm
    exact ⟨hadj, hNv, hNw⟩
  · rintro ⟨hadj, hNv, hNw⟩
    refine ⟨?_, ?_, ?_⟩
    · have himg : ∀ x : ({v, w} : Finset V) → ZMod 2,
          ∃ P ∈ localStabFinset G {v, w},
            P.xVec = fun u ↦ if hu : u ∈ ({v, w} : Finset V) then x ⟨u, hu⟩ else 0 := by
        intro x
        let xV : V → ZMod 2 := fun u ↦ if hu : u ∈ ({v, w} : Finset V) then x ⟨u, hu⟩ else 0
        obtain ⟨P, ⟨hP, hPx, hPz⟩, _⟩ := graphStab_mem_iff_zVec_eq G xV
        refine ⟨P, (mem_localStabFinset_iff G _ P).mpr ⟨hP, fun u hu ↦ ?_⟩, hPx⟩
        refine ⟨by rw [hPx]; exact dite_eq_right hu, ?_⟩
        rw [hPz]; dsimp only
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases hq : q ∈ ({v, w} : Finset V)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with hqv | hqw
          · subst hqv
            have hnot : ¬ G.Adj u q := fun h ↦ hu (by simp [hNv u h.symm])
            rw [show adjZ2 G u q = 0 by simp [adjZ2, hnot], zero_mul]
          · subst hqw
            have hnot : ¬ G.Adj u q := fun h ↦ hu (by simp [hNw u h.symm])
            rw [show adjZ2 G u q = 0 by simp [adjZ2, hnot], zero_mul]
        · rw [show xV q = 0 from dite_eq_right hq, mul_zero]
      choose fP hfP_mem hfP_x using himg
      have hfP_inj : Function.Injective fP := by
        intro x₁ x₂ h
        have hx := congrArg PauliOp.xVec h
        rw [hfP_x x₁, hfP_x x₂] at hx
        ext ⟨u, hu⟩; simpa [hu] using congrFun hx u
      have hcard_fn : Fintype.card (({v, w} : Finset V) → ZMod 2) = 4 := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          Finset.card_pair hvw, ZMod.card]; norm_num
      have hge4 : 4 ≤ (localStabFinset G {v, w}).card := by
        have h := Fintype.card_le_of_injective
          (fun x ↦ (⟨fP x, hfP_mem x⟩ : localStabFinset G {v, w}))
          (fun x₁ x₂ h ↦ hfP_inj (congrArg Subtype.val h))
        rw [hcard_fn, Fintype.card_coe] at h; exact h
      have hle4 : (localStabFinset G {v, w}).card ≤ 4 := by
        have hinj : Function.Injective (fun P : localStabFinset G {v, w} ↦
            (fun u : ({v, w} : Finset V) ↦ P.1.xVec u.1)) := by
          intro P Q h
          have hPf := (mem_localStabFinset_iff G _ P.1).mp P.2
          have hQf := (mem_localStabFinset_iff G _ Q.1).mp Q.2
          have hx : P.1.xVec = Q.1.xVec := funext fun u ↦ by
            by_cases hu : u ∈ ({v, w} : Finset V)
            · exact congrFun h ⟨u, hu⟩
            · rw [(hPf.2 u hu).1, (hQf.2 u hu).1]
          have hz : P.1.zVec = Q.1.zVec := by
            rw [graphStab_zVec_eq G hPf.1, graphStab_zVec_eq G hQf.1, hx]
          exact Subtype.ext (graphStab_symplectic_injective G hPf.1 hQf.1 hx hz)
        have h := Fintype.card_le_of_injective _ hinj
        rw [hcard_fn, Fintype.card_coe] at h; exact h
      omega
    · rw [localStab_card_eq_one_iff_biadj_inj]
      intro x₁ x₂ heq
      have hw := congrFun heq ⟨w, Finset.mem_compl.mpr (by simp [hvw.symm])⟩
      dsimp only at hw
      rw [Finset.sum_eq_single ⟨v, Finset.mem_singleton_self v⟩,
        Finset.sum_eq_single ⟨v, Finset.mem_singleton_self v⟩] at hw
      · ext ⟨u, hu⟩
        have huv : u = v := Finset.mem_singleton.mp hu; subst huv
        simpa [adjZ2, hadj.symm] using hw
      · intro q _ hq; exact (hq (Subtype.ext (Finset.mem_singleton.mp q.2))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro q _ hq; exact (hq (Subtype.ext (Finset.mem_singleton.mp q.2))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [localStab_card_eq_one_iff_biadj_inj]
      intro x₁ x₂ heq
      have hv := congrFun heq ⟨v, Finset.mem_compl.mpr (by simp [hvw])⟩
      dsimp only at hv
      rw [Finset.sum_eq_single ⟨w, Finset.mem_singleton_self w⟩,
        Finset.sum_eq_single ⟨w, Finset.mem_singleton_self w⟩] at hv
      · ext ⟨u, hu⟩
        have huw : u = w := Finset.mem_singleton.mp hu; subst huw
        simpa [adjZ2, hadj] using hv
      · intro q _ hq; exact (hq (Subtype.ext (Finset.mem_singleton.mp q.2))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro q _ hq; exact (hq (Subtype.ext (Finset.mem_singleton.mp q.2))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim

end MinimalSupport

end Papers.arxiv_2603_25219

end
