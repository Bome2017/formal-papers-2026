module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. O. Ivanov, A. A. Tuzhilin, "Minimal Fillings of Finite Metric Spaces and Convex Polyhedra",
arXiv:2607.27211, https://arxiv.org/abs/2607.27211. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2607_27211.ConvexHullTheorem

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Equality and Attainment for Minimal Parametric Generalized Fillings via Multi-Tours

This module proves the full equality and maximum attainment of Eremin's duality theorem in
Section 3 of A. O. Ivanov and A. A. Tuzhilin,
*Minimal Fillings of Finite Metric Spaces and Convex Polyhedra* (`arXiv:2607.27211`):

$$w_{\mathrm{par,gen}}(M, G, \iota) = \max_{\pi} |\pi|_M,$$

where the maximum is taken over all multi-tours `\pi` of a binary tree `(G, \iota)` connecting a
finite metric space `M`.

## Proof architecture

1. **Extreme-point LP maximizer**: Using compactness (`isCompact_treeCutPolytope`) and the
   Krein–Milman theorem on exposed faces (`Mathlib.Analysis.Convex.KreinMilman`), the continuous
   linear dual objective `dualFillingObjective M` attains its maximum on `treeCutPolytope hG` at
   an extreme point `v ∈ (treeCutPolytope hG).extremePoints ℝ`.
2. **Rationality of extreme points**: By `mem_extremePoints_isPrimalFeasible_iff` and
   `cutMatrix_rank_eq`, `v` is supported on a nonsingular `(2n - 3) × (2n - 3)` `{0, 1}` submatrix
   `A_sub` of `cutMatrix hG`. By Cramer's rule (`Matrix.adjugate_mul`), scaling `v` by
   `D = |det(A_sub)| > 0` yields a nonnegative integer vector `m : E(K_M) → ℕ`.
3. **Closed Eulerian trail construction**: Doubling `m` gives an even-multiplicity multigraph
   `w = 2 m` on `M` in which every vertex has degree `2 D` and every proper 2-cut `(S, Sᶜ)` is
   crossed by at least `2 D > 0` edges (since `v ∈ treeCutPolytope hG ⊆ allTwoCutsPolytope M`).
   Greedy closed-trail extraction and cyclic splicing yield a closed Eulerian trail
   `π : MultiCyclicOrder M D` with `multiCyclicOrderVec π = 2 m = (2 D) • v`, which is a
   multi-tour of `(G, ι)` with semiperimeter `|π|_M = dualFillingObjective M v`.

## Main declarations

- `minimalParametricGeneralizedFillingWeight_eq_max_semiperimeter`
- `minimalParametricGeneralizedFillingWeight_eq_sSup_semiperimeter`
-/

@[expose] public section

open scoped Matrix
open Convex LinearProgramming Matrix SimpleGraph

namespace Papers.arxiv_2607_27211

section ExtremePointMaximizer

/-- Continuous linear functional realizing `dualFillingObjective M` on `ℝ^{E(K_M)}`. -/
private noncomputable def dualFillingLinear (M : Type*) [Fintype M] [PseudoMetricSpace M] :
    StrongDual ℝ ((⊤ : SimpleGraph M).edgeSet → ℝ) :=
  let _ := Classical.decEq M
  { toFun := dualFillingObjective M
    map_add' := fun x y ↦ by
      simp only [dualFillingObjective_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c x ↦ by
      simp only [dualFillingObjective_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ by ring
    cont := by
      have h : dualFillingObjective M =
          fun x : (⊤ : SimpleGraph M).edgeSet → ℝ ↦
            let _ := Classical.decEq M
            ∑ f : (⊤ : SimpleGraph M).edgeSet, edgeDist f * x f :=
        funext fun x ↦ dualFillingObjective_def M x
      rw [h]
      fun_prop }

/-- `dualFillingObjective M` attains its maximum on `treeCutPolytope hG` at an extreme point. -/
private lemma exists_extremePoint_maximizer_treeCutPolytope
    {M V : Type*} [Fintype M] [Fintype V] [PseudoMetricSpace M]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) :
    ∃ v ∈ (treeCutPolytope hG).extremePoints ℝ,
      dualFillingObjective M v = minimalParametricGeneralizedFillingWeight M G ι := by
  let l := dualFillingLinear M
  let K := treeCutPolytope hG
  have hKc : IsCompact K := isCompact_treeCutPolytope hG
  have hKne : K.Nonempty := exists_mem_treeCutPolytope hG
  obtain ⟨z, hzK, hzMax⟩ := hKc.exists_isMaxOn hKne l.continuous.continuousOn
  let B := l.toExposed K
  have hBexp : IsExposed ℝ K B := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨v, hvB⟩ := (hBexp.isCompact hKc).extremePoints_nonempty ⟨z, hzK, hzMax⟩
  have hv_ext : v ∈ K.extremePoints ℝ := hBexp.isExtreme.extremePoints_subset_extremePoints hvB
  have hv_max : ∀ y ∈ K, dualFillingObjective M y ≤ dualFillingObjective M v := hvB.1.2
  refine ⟨v, hv_ext, ?_⟩
  rw [minimalParametricGeneralizedFillingWeight_eq_sSup_treeCutPolytope hG]
  refine le_antisymm ?_ ?_
  · have hbdd : BddAbove (dualFillingObjective M '' K) := ⟨dualFillingObjective M v, by
      rintro _ ⟨y, hyK, rfl⟩
      exact hv_max y hyK⟩
    exact le_csSup hbdd ⟨v, hvB.1.1, rfl⟩
  · exact csSup_le (hKne.image _) (by rintro _ ⟨y, hyK, rfl⟩; exact hv_max y hyK)

end ExtremePointMaximizer

section ExtremePointRationality

/-- Every extreme point `v` of `treeCutPolytope hG` becomes a nonnegative integer vector after
scaling by some positive natural number `D > 0`. -/
private lemma exists_nat_scale_of_mem_extremePoints_treeCutPolytope
    {M V : Type*} [Fintype M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι)
    {v : (⊤ : SimpleGraph M).edgeSet → ℝ} (hv : v ∈ (treeCutPolytope hG).extremePoints ℝ) :
    ∃ (D : ℕ) (m : (⊤ : SimpleGraph M).edgeSet → ℕ),
      0 < D ∧ ∀ f, (D : ℝ) * v f = (m f : ℝ) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨hv0, s, hscard, hlin, hsum, hzero⟩ :=
    (mem_extremePoints_isPrimalFeasible_iff (1 : G.edgeSet → ℝ) (cutMatrix_rank_eq hG) v).mp hv
  let e_idx : G.edgeSet ≃ s := Fintype.equivOfCardEq (by simp [hscard])
  let A_int : Matrix G.edgeSet G.edgeSet ℤ :=
    Matrix.of fun e₁ e₂ ↦ if (hG.edgeCut e₁).CrossesEdge (e_idx e₂).1 then 1 else 0
  let A_real : Matrix G.edgeSet G.edgeSet ℝ := (Int.castRingHom ℝ).mapMatrix A_int
  have hA_entry : ∀ e₁ e₂ : G.edgeSet, A_real e₁ e₂ = cutMatrix hG e₁ (e_idx e₂).1 := by
    intro e₁ e₂
    simp only [A_real, A_int, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      cutMatrix_apply, eq_intCast]
    split_ifs <;> simp
  have hA_col : ∀ e₂ : G.edgeSet, A_real.col e₂ = (cutMatrix hG).col (e_idx e₂).1 := fun e₂ ↦
    funext fun e₁ ↦ hA_entry e₁ e₂
  let w_sub : G.edgeSet → ℝ := fun e ↦ v (e_idx e).1
  have hAw : A_real *ᵥ w_sub = 1 := by
    ext e₁
    simp only [Matrix.mulVec, dotProduct, hA_entry, w_sub, Pi.one_apply]
    rw [Equiv.sum_comp e_idx (fun j : s ↦ cutMatrix hG e₁ j.1 * v j.1),
      Finset.sum_coe_sort s (fun c ↦ cutMatrix hG e₁ c * v c)]
    have h1 := congrFun hsum e₁
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.one_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  have hcol_li : LinearIndependent ℝ (fun e₂ : G.edgeSet ↦ A_real.col e₂) := by
    have hcomp := hlin.comp e_idx e_idx.injective
    convert hcomp using 1
    ext e₂ e₁
    exact hA_entry e₁ e₂
  have hdet_ne : A_real.det ≠ 0 := by
    have : Nonempty G.edgeSet :=
      Fintype.card_pos_iff.mp (by have := hG.one_le_card_edgeSet; omega)
    let b := basisOfLinearIndependentOfCardEqFinrank hcol_li (Module.finrank_pi ℝ).symm
    have hunit : IsUnit ((Pi.basisFun ℝ G.edgeSet).det b) :=
      (Pi.basisFun ℝ G.edgeSet).isUnit_det b
    have hb_coe : (⇑b : G.edgeSet → G.edgeSet → ℝ) = fun e₂ ↦ A_real.col e₂ :=
      coe_basisOfLinearIndependentOfCardEqFinrank hcol_li (Module.finrank_pi ℝ).symm
    rw [hb_coe, Pi.basisFun_det_apply] at hunit
    have hof : Matrix.of (fun e₂ ↦ A_real.col e₂) = A_realᵀ := rfl
    rw [hof, Matrix.det_transpose] at hunit
    exact hunit.ne_zero
  have hcramer : A_real.det • w_sub = A_real.adjugate *ᵥ 1 := by
    calc
      A_real.det • w_sub = (A_real.det • (1 : Matrix G.edgeSet G.edgeSet ℝ)) *ᵥ w_sub := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (A_real.adjugate * A_real) *ᵥ w_sub := by rw [Matrix.adjugate_mul]
      _ = A_real.adjugate *ᵥ (A_real *ᵥ w_sub) := by rw [Matrix.mulVec_mulVec]
      _ = A_real.adjugate *ᵥ 1 := by rw [hAw]
  have hdet_cast : A_real.det = ((A_int.det : ℤ) : ℝ) :=
    ((Int.castRingHom ℝ).map_det A_int).symm
  have hadj_cast : A_real.adjugate = (Int.castRingHom ℝ).mapMatrix A_int.adjugate :=
    ((Int.castRingHom ℝ).map_adjugate A_int).symm
  have hint_eq : ∀ e : G.edgeSet,
      ((A_int.det : ℤ) : ℝ) * w_sub e = (((A_int.adjugate *ᵥ 1) e : ℤ) : ℝ) := by
    intro e
    have h := congrFun hcramer e
    simp only [Pi.smul_apply, smul_eq_mul, hdet_cast, hadj_cast, Matrix.mulVec, dotProduct,
      RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Pi.one_apply, mul_one] at h
    simpa [Matrix.mulVec, dotProduct] using h
  have hdet_int_ne : A_int.det ≠ 0 := by
    intro h0
    apply hdet_ne
    rw [hdet_cast, h0, Int.cast_zero]
  let D : ℕ := A_int.det.natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr hdet_int_ne
  let z_vec : G.edgeSet → ℤ :=
    if 0 ≤ A_int.det then A_int.adjugate *ᵥ 1 else -(A_int.adjugate *ᵥ 1)
  have hz_eq : ∀ e : G.edgeSet, (D : ℝ) * w_sub e = (z_vec e : ℝ) := by
    intro e
    dsimp only [D, z_vec]
    split_ifs with hsign
    · have hnat : (A_int.det.natAbs : ℤ) = A_int.det := Int.natAbs_of_nonneg hsign
      have hreal : (A_int.det.natAbs : ℝ) = ((A_int.det : ℤ) : ℝ) := by
        simpa using congrArg (Int.cast : ℤ → ℝ) hnat
      rw [hreal]
      exact hint_eq e
    · have hlt : A_int.det < 0 := not_le.mp hsign
      have hnat : (A_int.det.natAbs : ℤ) = -A_int.det := Int.ofNat_natAbs_of_nonpos hlt.le
      have hreal : (A_int.det.natAbs : ℝ) = -((A_int.det : ℤ) : ℝ) := by
        simpa using congrArg (Int.cast : ℤ → ℝ) hnat
      rw [hreal]
      have hneg :
          (((-(A_int.adjugate *ᵥ 1)) e : ℤ) : ℝ) = -(((A_int.adjugate *ᵥ 1) e : ℤ) : ℝ) := by
        simp
      rw [hneg]
      linarith [hint_eq e]
  have hz_nonneg : ∀ e : G.edgeSet, 0 ≤ z_vec e := by
    intro e
    have hprod : (0 : ℝ) ≤ (z_vec e : ℝ) := by
      rw [← hz_eq e]
      exact mul_nonneg (Nat.cast_nonneg D) (hv0 _)
    exact Int.cast_nonneg_iff.mp hprod
  let m : (⊤ : SimpleGraph M).edgeSet → ℕ :=
    fun f ↦ if hf : f ∈ s then (z_vec (e_idx.symm ⟨f, hf⟩)).toNat else 0
  refine ⟨D, m, hD_pos, fun f ↦ ?_⟩
  dsimp only [m]
  by_cases hf : f ∈ s
  · rw [dite_eq_left hf]
    have htoNat :
        ((z_vec (e_idx.symm ⟨f, hf⟩)).toNat : ℝ) = (z_vec (e_idx.symm ⟨f, hf⟩) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hz_nonneg _)
    rw [htoNat, ← hz_eq _]
    dsimp only [w_sub]
    rw [e_idx.apply_symm_apply]
  · rw [dite_eq_right hf, hzero f hf, mul_zero, Nat.cast_zero]

end ExtremePointRationality

section EulerianTrails

/-- Next index modulo `n` on `Fin n` (`0 < n`). -/
private def nextIdx {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

/-- Previous index modulo `n` on `Fin n` (`0 < n`). -/
private def prevIdx {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩

private lemma nextIdx_prevIdx {n : ℕ} (hn : 0 < n) (i : Fin n) :
    nextIdx hn (prevIdx hn i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hi := i.2
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : i.1 + n - 1 + 1 = i.1 + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma prevIdx_nextIdx {n : ℕ} (hn : 0 < n) (i : Fin n) :
    prevIdx hn (nextIdx hn i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hi := i.2
  have h1 : (i.1 + 1) % n + n - 1 = (i.1 + 1) % n + (n - 1) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : i.1 + 1 + (n - 1) = i.1 + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Cyclic successor bijection `Fin n ≃ Fin n` (`0 < n`). -/
private def nextEquiv {n : ℕ} (hn : 0 < n) : Fin n ≃ Fin n where
  toFun := nextIdx hn
  invFun := prevIdx hn
  left_inv := prevIdx_nextIdx hn
  right_inv := nextIdx_prevIdx hn

/-- A non-empty closed cyclic walk in `K_M` (consecutive cyclic vertices are distinct). -/
private structure ClosedTrail (M : Type*) where
  len : ℕ
  hlen : 0 < len
  seq : Fin len → M
  step_ne : ∀ i : Fin len, seq i ≠ seq (nextIdx hlen i)

/-- Multiplicity with which a closed trail `T` traverses an edge `f ∈ E(K_M)`. -/
private def ClosedTrail.edgeCount {M : Type*} (T : ClosedTrail M) [DecidableEq M]
    (f : (⊤ : SimpleGraph M).edgeSet) : ℕ :=
  (Finset.univ.filter fun i : Fin T.len ↦ s(T.seq i, T.seq (nextIdx T.hlen i)) = f.1).card

/-- The total edge count of a closed trail equals its length. -/
private lemma ClosedTrail.sum_edgeCount {M : Type*} [Fintype M] [DecidableEq M]
    (T : ClosedTrail M) :
    (∑ f : (⊤ : SimpleGraph M).edgeSet, T.edgeCount f) = T.len := by
  let edgeOf : Fin T.len → (⊤ : SimpleGraph M).edgeSet :=
    fun i ↦ ⟨s(T.seq i, T.seq (nextIdx T.hlen i)), by simp [T.step_ne i]⟩
  have hcard : (Finset.univ : Finset (Fin T.len)).card =
      ∑ f ∈ (Finset.univ : Finset (⊤ : SimpleGraph M).edgeSet),
        (Finset.univ.filter fun i : Fin T.len ↦ edgeOf i = f).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ ↦ Finset.mem_univ (edgeOf i))
  rw [Finset.card_fin] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun f _ ↦ congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  simp [edgeOf, Subtype.ext_iff]

/-- Every vertex has even degree in `T.edgeCount`. -/
private lemma ClosedTrail.vertexDeg_eq_two_mul {M : Type*} [Fintype M] [DecidableEq M]
    (T : ClosedTrail M) (u : M) :
    (∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then T.edgeCount f else 0) =
      2 * (Finset.univ.filter fun i : Fin T.len ↦ T.seq i = u).card := by
  have hswap :
      (∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then T.edgeCount f else 0) =
      ∑ i : Fin T.len, if u ∈ s(T.seq i, T.seq (nextIdx T.hlen i)) then 1 else 0 := by
    simp only [ClosedTrail.edgeCount, Finset.card_filter]
    have hite : ∀ f : (⊤ : SimpleGraph M).edgeSet,
        (if u ∈ f.1 then
          ∑ i : Fin T.len, if s(T.seq i, T.seq (nextIdx T.hlen i)) = f.1 then 1 else 0
         else 0) =
        ∑ i : Fin T.len,
          if u ∈ f.1 then
            (if s(T.seq i, T.seq (nextIdx T.hlen i)) = f.1 then 1 else 0) else 0 :=
      fun f ↦ by split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let f₀ : (⊤ : SimpleGraph M).edgeSet :=
      ⟨s(T.seq i, T.seq (nextIdx T.hlen i)), by simp [T.step_ne i]⟩
    rw [← Finset.sum_subset (Finset.subset_univ ({f₀} : Finset _))]
    · simp [f₀]
    · intro f _ hnot
      have hne : s(T.seq i, T.seq (nextIdx T.hlen i)) ≠ f.1 := fun h ↦
        hnot (Finset.mem_singleton.mpr (Subtype.ext h.symm))
      simp [hne]
  rw [hswap]
  have hsplit : ∀ i : Fin T.len,
      (if u ∈ s(T.seq i, T.seq (nextIdx T.hlen i)) then (1 : ℕ) else 0) =
        (if T.seq i = u then 1 else 0) + (if T.seq (nextIdx T.hlen i) = u then 1 else 0) := by
    intro i
    have hne := T.step_ne i
    simp only [Sym2.mem_iff]
    by_cases h1 : T.seq i = u
    · subst h1
      simp [hne.symm]
    · by_cases h2 : T.seq (nextIdx T.hlen i) = u
      · subst h2
        simp [h1]
      · simp [Ne.symm h1, Ne.symm h2, h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.card_filter]
  have hshift :
      (∑ i : Fin T.len, if T.seq (nextIdx T.hlen i) = u then 1 else 0) =
      ∑ i : Fin T.len, if T.seq i = u then 1 else 0 :=
    Equiv.sum_comp (nextEquiv T.hlen) (fun i : Fin T.len ↦ if T.seq i = u then 1 else 0)
  omega

/-- Splice two closed trails `T₁` and `T₂` sharing a vertex `T₁.seq i₁ = T₂.seq i₂`. -/
private def ClosedTrail.splice {M : Type*} (T₁ T₂ : ClosedTrail M)
    (i₁ : Fin T₁.len) (i₂ : Fin T₂.len) (h_eq : T₁.seq i₁ = T₂.seq i₂) : ClosedTrail M where
  len := T₁.len + T₂.len
  hlen := Nat.add_pos_left T₁.hlen _
  seq k :=
    if hk : k.1 < T₁.len then
      T₁.seq ⟨(i₁.1 + k.1) % T₁.len, Nat.mod_lt _ T₁.hlen⟩
    else
      T₂.seq ⟨(i₂.1 + (k.1 - T₁.len)) % T₂.len, Nat.mod_lt _ T₂.hlen⟩
  step_ne k := by
    have hlen1 := T₁.hlen
    have hlen2 := T₂.hlen
    have htot : 0 < T₁.len + T₂.len := Nat.add_pos_left hlen1 _
    by_cases hk : k.1 < T₁.len
    · rw [dite_eq_left hk]
      by_cases hk1 : k.1 + 1 < T₁.len
      · have hmod : (nextIdx htot k).1 < T₁.len := by
          simp only [nextIdx]
          rw [Nat.mod_eq_of_lt (by omega)]
          exact hk1
        rw [dite_eq_left hmod]
        have hstep := T₁.step_ne ⟨(i₁.1 + k.1) % T₁.len, Nat.mod_lt _ hlen1⟩
        convert hstep using 2
        ext
        simp only [nextIdx]
        have hkmod : (k.1 + 1) % (T₁.len + T₂.len) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hkmod, Nat.mod_add_mod, Nat.add_assoc]
      · have hkeq : k.1 + 1 = T₁.len := by omega
        have hmod : ¬(nextIdx htot k).1 < T₁.len := by
          simp only [nextIdx]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [dite_eq_right hmod]
        have hidx2 : (⟨(i₂.1 + ((nextIdx htot k).1 - T₁.len)) % T₂.len,
            Nat.mod_lt _ hlen2⟩ : Fin T₂.len) = i₂ := by
          ext
          simp only [nextIdx]
          have hkmod : (k.1 + 1) % (T₁.len + T₂.len) = T₁.len := by
            rw [hkeq, Nat.mod_eq_of_lt (by omega)]
          rw [hkmod, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt i₂.2]
        rw [hidx2, ← h_eq]
        have hstep := T₁.step_ne ⟨(i₁.1 + k.1) % T₁.len, Nat.mod_lt _ hlen1⟩
        convert hstep using 2
        ext
        simp only [nextIdx]
        rw [Nat.mod_add_mod]
        have hsum : i₁.1 + k.1 + 1 = i₁.1 + T₁.len := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i₁.2]
    · rw [dite_eq_right hk]
      by_cases hk2 : k.1 + 1 < T₁.len + T₂.len
      · have hmod : ¬(nextIdx htot k).1 < T₁.len := by
          simp only [nextIdx]
          rw [Nat.mod_eq_of_lt hk2]
          omega
        rw [dite_eq_right hmod]
        have hstep := T₂.step_ne ⟨(i₂.1 + (k.1 - T₁.len)) % T₂.len, Nat.mod_lt _ hlen2⟩
        convert hstep using 2
        ext
        simp only [nextIdx]
        have hkmod : (k.1 + 1) % (T₁.len + T₂.len) = k.1 + 1 := Nat.mod_eq_of_lt hk2
        rw [hkmod, Nat.mod_add_mod]
        congr 1
        omega
      · have hkeq : k.1 + 1 = T₁.len + T₂.len := by have := k.2; omega
        have hmod : (nextIdx htot k).1 < T₁.len := by
          simp only [nextIdx, hkeq, Nat.mod_self]
          exact hlen1
        rw [dite_eq_left hmod]
        have hidx1 : (⟨(i₁.1 + (nextIdx htot k).1) % T₁.len,
            Nat.mod_lt _ hlen1⟩ : Fin T₁.len) = i₁ := by
          ext
          simp only [nextIdx, hkeq, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt i₁.2]
        rw [hidx1, h_eq]
        have hstep := T₂.step_ne ⟨(i₂.1 + (k.1 - T₁.len)) % T₂.len, Nat.mod_lt _ hlen2⟩
        convert hstep using 2
        ext
        simp only [nextIdx]
        rw [Nat.mod_add_mod]
        have hsum : i₂.1 + (k.1 - T₁.len) + 1 = i₂.1 + T₂.len := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i₂.2]

private lemma shift_mod_cancel {n : ℕ} (hn : 0 < n) (i a : ℕ) (ha : a < n) :
    ((i + a) % n + n - i % n) % n = a := by
  have hmod : i % n < n := Nat.mod_lt i hn
  have hsub : (i + a) % n + n - i % n = (i + a) % n + (n - i % n) := by omega
  rw [hsub, Nat.mod_add_mod]
  have h2 : i + a + (n - i % n) = (a + n) + n * (i / n) := by
    have := Nat.div_add_mod i n; omega
  rw [h2, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma mod_shift_cancel {n : ℕ} (hn : 0 < n) (i a : ℕ) (ha : a < n) :
    (i + (a + n - i % n) % n) % n = a := by
  have hmod : i % n < n := Nat.mod_lt i hn
  have hsub : a + n - i % n = a + (n - i % n) := by omega
  rw [hsub, Nat.add_mod_mod]
  have h2 : i + (a + (n - i % n)) = (a + n) + n * (i / n) := by
    have := Nat.div_add_mod i n; omega
  rw [h2, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- Splicing adds edge multiplicities entrywise. -/
private lemma ClosedTrail.edgeCount_splice {M : Type*} [DecidableEq M]
    (T₁ T₂ : ClosedTrail M) (i₁ : Fin T₁.len) (i₂ : Fin T₂.len)
    (h_eq : T₁.seq i₁ = T₂.seq i₂) (f : (⊤ : SimpleGraph M).edgeSet) :
    (T₁.splice T₂ i₁ i₂ h_eq).edgeCount f = T₁.edgeCount f + T₂.edgeCount f := by
  let T := T₁.splice T₂ i₁ i₂ h_eq
  have hlen1 := T₁.hlen
  have hlen2 := T₂.hlen
  have htot : 0 < T₁.len + T₂.len := Nat.add_pos_left hlen1 _
  let φ : Fin T₁.len ⊕ Fin T₂.len ≃ Fin (T₁.len + T₂.len) := finSumFinEquiv
  rw [ClosedTrail.edgeCount, ClosedTrail.edgeCount, ClosedTrail.edgeCount,
    Finset.card_filter, Finset.card_filter, Finset.card_filter]
  change (∑ i : Fin (T₁.len + T₂.len),
      if s(T.seq i, T.seq (nextIdx htot i)) = f.1 then 1 else 0) =
    (∑ i : Fin T₁.len, if s(T₁.seq i, T₁.seq (nextIdx hlen1 i)) = f.1 then 1 else 0) +
      ∑ i : Fin T₂.len, if s(T₂.seq i, T₂.seq (nextIdx hlen2 i)) = f.1 then 1 else 0
  rw [← Equiv.sum_comp φ, Fintype.sum_sum_type]
  congr 1
  · let ψ₁ : Fin T₁.len ≃ Fin T₁.len :=
      ⟨fun a ↦ ⟨(i₁.1 + a.1) % T₁.len, Nat.mod_lt _ hlen1⟩,
       fun a ↦ ⟨(a.1 + T₁.len - i₁.1 % T₁.len) % T₁.len, Nat.mod_lt _ hlen1⟩,
       fun a ↦ by ext; exact shift_mod_cancel hlen1 i₁.1 a.1 a.2,
       fun a ↦ by ext; exact mod_shift_cancel hlen1 i₁.1 a.1 a.2⟩
    conv_rhs => rw [← Equiv.sum_comp ψ₁]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hlt : (φ (.inl a)).1 < T₁.len := a.2
    have hseq1 : T.seq (φ (.inl a)) = T₁.seq (ψ₁ a) := by
      dsimp only [T, ClosedTrail.splice]
      rw [dite_eq_left hlt]
      congr 1
    have hseq2 : T.seq (nextIdx htot (φ (.inl a))) = T₁.seq (nextIdx hlen1 (ψ₁ a)) := by
      by_cases ha1 : a.1 + 1 < T₁.len
      · have hmod1 : (a.1 + 1) % (T₁.len + T₂.len) = a.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hlt' : (nextIdx htot (φ (.inl a))).1 < T₁.len := by
          simp only [nextIdx, φ, finSumFinEquiv_apply_left, Fin.val_castAdd, hmod1]
          exact ha1
        dsimp only [T, ClosedTrail.splice]
        rw [dite_eq_left hlt']
        congr 1; ext
        simp only [nextIdx, ψ₁, φ, Equiv.coe_fn_mk, finSumFinEquiv_apply_left, Fin.val_castAdd,
          hmod1]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      · have haeq : a.1 + 1 = T₁.len := by have := a.2; omega
        have hmod1 : (a.1 + 1) % (T₁.len + T₂.len) = T₁.len := by
          rw [haeq]; exact Nat.mod_eq_of_lt (by omega)
        have hlt' : ¬(nextIdx htot (φ (.inl a))).1 < T₁.len := by
          simp only [nextIdx, φ, finSumFinEquiv_apply_left, Fin.val_castAdd, hmod1]
          omega
        dsimp only [T, ClosedTrail.splice]
        rw [dite_eq_right hlt']
        have hi2 : (⟨(i₂.1 + ((nextIdx htot (φ (.inl a))).1 - T₁.len)) % T₂.len,
            Nat.mod_lt _ hlen2⟩ : Fin T₂.len) = i₂ := by
          ext
          simp only [nextIdx, φ, finSumFinEquiv_apply_left, Fin.val_castAdd, hmod1,
            Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt i₂.2]
        rw [hi2, ← h_eq]
        congr 1; ext
        simp only [nextIdx, ψ₁, Equiv.coe_fn_mk]
        rw [Nat.mod_add_mod]
        have hsum : i₁.1 + a.1 + 1 = i₁.1 + T₁.len := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i₁.2]
    have hp : (T.seq (φ (.inl a)), T.seq (nextIdx htot (φ (.inl a)))) =
        (T₁.seq (ψ₁ a), T₁.seq (nextIdx hlen1 (ψ₁ a))) := Prod.ext hseq1 hseq2
    exact congrArg (fun p : M × M ↦ if s(p.1, p.2) = f.1 then 1 else 0) hp
  · let ψ₂ : Fin T₂.len ≃ Fin T₂.len :=
      ⟨fun b ↦ ⟨(i₂.1 + b.1) % T₂.len, Nat.mod_lt _ hlen2⟩,
       fun b ↦ ⟨(b.1 + T₂.len - i₂.1 % T₂.len) % T₂.len, Nat.mod_lt _ hlen2⟩,
       fun b ↦ by ext; exact shift_mod_cancel hlen2 i₂.1 b.1 b.2,
       fun b ↦ by ext; exact mod_shift_cancel hlen2 i₂.1 b.1 b.2⟩
    conv_rhs => rw [← Equiv.sum_comp ψ₂]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hnlt : ¬(φ (.inr b)).1 < T₁.len := by
      simp only [φ, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
    have hseq1 : T.seq (φ (.inr b)) = T₂.seq (ψ₂ b) := by
      dsimp only [T, ClosedTrail.splice]
      rw [dite_eq_right hnlt]
      congr 1; ext
      simp only [ψ₂, φ, Equiv.coe_fn_mk, finSumFinEquiv_apply_right, Fin.val_natAdd,
        Nat.add_sub_cancel_left]
    have hseq2 : T.seq (nextIdx htot (φ (.inr b))) = T₂.seq (nextIdx hlen2 (ψ₂ b)) := by
      by_cases hb1 : b.1 + 1 < T₂.len
      · have hmod1 : (T₁.len + b.1 + 1) % (T₁.len + T₂.len) = T₁.len + b.1 + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hnlt' : ¬(nextIdx htot (φ (.inr b))).1 < T₁.len := by
          simp only [nextIdx, φ, finSumFinEquiv_apply_right, Fin.val_natAdd, hmod1]
          omega
        dsimp only [T, ClosedTrail.splice]
        rw [dite_eq_right hnlt']
        congr 1; ext
        simp only [nextIdx, ψ₂, φ, Equiv.coe_fn_mk, finSumFinEquiv_apply_right, Fin.val_natAdd,
          hmod1]
        rw [Nat.mod_add_mod]
        congr 1; omega
      · have hbeq : b.1 + 1 = T₂.len := by have := b.2; omega
        have hmod1 : (T₁.len + b.1 + 1) % (T₁.len + T₂.len) = 0 := by
          have hsum : T₁.len + b.1 + 1 = T₁.len + T₂.len := by omega
          rw [hsum, Nat.mod_self]
        have hlt' : (nextIdx htot (φ (.inr b))).1 < T₁.len := by
          simp only [nextIdx, φ, finSumFinEquiv_apply_right, Fin.val_natAdd, hmod1]
          exact hlen1
        dsimp only [T, ClosedTrail.splice]
        rw [dite_eq_left hlt']
        have hi1 : (⟨(i₁.1 + (nextIdx htot (φ (.inr b))).1) % T₁.len,
            Nat.mod_lt _ hlen1⟩ : Fin T₁.len) = i₁ := by
          ext
          simp only [nextIdx, φ, finSumFinEquiv_apply_right, Fin.val_natAdd, hmod1,
            Nat.add_zero, Nat.mod_eq_of_lt i₁.2]
        rw [hi1, h_eq]
        congr 1; ext
        simp only [nextIdx, ψ₂, Equiv.coe_fn_mk]
        rw [Nat.mod_add_mod]
        have hsum : i₂.1 + b.1 + 1 = i₂.1 + T₂.len := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i₂.2]
    have hp : (T.seq (φ (.inr b)), T.seq (nextIdx htot (φ (.inr b)))) =
        (T₂.seq (ψ₂ b), T₂.seq (nextIdx hlen2 (ψ₂ b))) := Prod.ext hseq1 hseq2
    exact congrArg (fun p : M × M ↦ if s(p.1, p.2) = f.1 then 1 else 0) hp

/-- Edge count of a non-empty open walk `acc ++ [cur]` in `K_M`. -/
private def openWalkEdgeCount {M : Type*} [DecidableEq M] (L : List M)
    (f : (⊤ : SimpleGraph M).edgeSet) : ℕ :=
  match L with
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    (if s(a, b) = f.1 then 1 else 0) + openWalkEdgeCount (b :: rest) f

private lemma openWalkEdgeCount_append_singleton {M : Type*} [DecidableEq M]
    (L : List M) (x y : M) (f : (⊤ : SimpleGraph M).edgeSet) :
    openWalkEdgeCount (L ++ [x, y]) f =
      openWalkEdgeCount (L ++ [x]) f + (if s(x, y) = f.1 then 1 else 0) := by
  induction L with
  | nil => simp [openWalkEdgeCount]
  | cons a tl ih =>
    cases tl with
    | nil => simp [openWalkEdgeCount]
    | cons b tl' =>
      simp only [List.cons_append, openWalkEdgeCount] at ih ⊢
      rw [ih]
      omega

/-- Convert a closed list `acc` (`acc ≠ []`, `acc[0] = v₀`, last element distinct from `v₀`) into
a `ClosedTrail M` whose `edgeCount` equals `openWalkEdgeCount (acc ++ [v₀])`. -/
private def closedTrailOfList {M : Type*} (v₀ : M) (acc : List M)
    (hne : acc ≠ []) (hhead : acc[0]'(List.length_pos_of_ne_nil hne) = v₀)
    (hstep : ∀ i : ℕ, (hi : i + 1 < (acc ++ [v₀]).length) →
      (acc ++ [v₀])[i] ≠ (acc ++ [v₀])[i + 1]) :
    ClosedTrail M where
  len := acc.length
  hlen := List.length_pos_of_ne_nil hne
  seq i := acc[i.1]
  step_ne i := by
    have hlen := List.length_pos_of_ne_nil hne
    by_cases hi1 : i.1 + 1 < acc.length
    · have hmod : (nextIdx hlen i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi1
      simp only [hmod]
      have h1 := hstep i.1 (by simp)
      have hl : (acc ++ [v₀])[i.1]'(by simp) = acc[i.1] :=
        List.getElem_append_left i.2
      have hr : (acc ++ [v₀])[i.1 + 1]'(by simp) = acc[i.1 + 1] :=
        List.getElem_append_left hi1
      rw [← hl, ← hr]
      exact h1
    · have hieq : i.1 + 1 = acc.length := by have := i.2; omega
      have hmod : (nextIdx hlen i).1 = 0 := by simp [nextIdx, hieq]
      simp only [hmod]
      have h1 := hstep i.1 (by simp)
      have hl : (acc ++ [v₀])[i.1]'(by simp) = acc[i.1] :=
        List.getElem_append_left i.2
      have hr : (acc ++ [v₀])[i.1 + 1]'(by simp) = acc[0] := by
        have hidx : i.1 + 1 - acc.length = 0 := by omega
        rw [List.getElem_append_right (by omega)]
        simp [hidx, hhead]
      rw [← hl, ← hr]
      exact h1

private lemma edgeCount_closedTrailOfList {M : Type*} [DecidableEq M] (v₀ : M) (acc : List M)
    (hne : acc ≠ []) (hhead : acc[0]'(List.length_pos_of_ne_nil hne) = v₀)
    (hstep : ∀ i : ℕ, (hi : i + 1 < (acc ++ [v₀]).length) →
      (acc ++ [v₀])[i] ≠ (acc ++ [v₀])[i + 1])
    (f : (⊤ : SimpleGraph M).edgeSet) :
    (closedTrailOfList v₀ acc hne hhead hstep).edgeCount f =
      openWalkEdgeCount (acc ++ [v₀]) f := by
  have haux : ∀ (L : List M) (hL : L ≠ []),
      (∑ i : Fin L.length,
        if s(L[i.1], (L ++ [v₀])[i.1 + 1]'(by simp)) = f.1 then 1 else 0) =
      openWalkEdgeCount (L ++ [v₀]) f := by
    intro L
    induction L with
    | nil => intro hL; exact False.elim (hL rfl)
    | cons a tl ih =>
      intro _
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      cases tl with
      | nil =>
        simp [openWalkEdgeCount]
      | cons b tl' =>
        have htl_ne : b :: tl' ≠ [] := List.cons_ne_nil _ _
        simp only [List.cons_append, List.getElem_cons_succ, openWalkEdgeCount]
        congr 1
        exact ih htl_ne
  rw [ClosedTrail.edgeCount, Finset.card_filter]
  change (∑ i : Fin acc.length,
      if s(acc[i.1], acc[(nextIdx (List.length_pos_of_ne_nil hne) i).1]) = f.1 then 1 else 0) =
    openWalkEdgeCount (acc ++ [v₀]) f
  rw [← haux acc hne]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlen := List.length_pos_of_ne_nil hne
  by_cases hi1 : i.1 + 1 < acc.length
  · have hmod : (nextIdx hlen i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi1
    simp only [hmod, List.getElem_append_left hi1]
  · have hieq : i.1 + 1 = acc.length := by have := i.2; omega
    have hmod : (nextIdx hlen i).1 = 0 := by simp [nextIdx, hieq]
    have hr : (acc ++ [v₀])[i.1 + 1]'(by simp) = acc[0] := by
      rw [List.getElem_append_right (by omega)]
      simp [hieq, hhead]
    simp only [hmod, hr]

/-- Greedy closed-trail extraction: in any multigraph `w'` with even vertex degrees and a positive
edge `f₀` (`f₀.1 = s(v₀, v₁)`), there exists a closed trail `T` starting at `v₀` with
`T.edgeCount f ≤ w' f` for all `f`. -/
private lemma exists_closedTrail_of_even_deg {M : Type*} [Fintype M] [DecidableEq M]
    (w' : (⊤ : SimpleGraph M).edgeSet → ℕ)
    (hw'_even : ∀ u : M, Even (∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then w' f else 0))
    {f₀ : (⊤ : SimpleGraph M).edgeSet} (hf₀ : 0 < w' f₀) {v₀ v₁ : M}
    (hf₀_eq : f₀.1 = s(v₀, v₁)) :
    ∃ T : ClosedTrail M, T.seq ⟨0, T.hlen⟩ = v₀ ∧ ∀ f, T.edgeCount f ≤ w' f := by
  have hv01 : v₀ ≠ v₁ := by
    have hadj := f₀.2
    rw [hf₀_eq] at hadj
    exact hadj
  have hwalk : ∀ (fuel : ℕ) (cur : M) (rem : (⊤ : SimpleGraph M).edgeSet → ℕ) (acc : List M),
      (hne : acc ≠ []) →
      acc[0]'(List.length_pos_of_ne_nil hne) = v₀ →
      (∀ i : ℕ, (hi : i + 1 < (acc ++ [cur]).length) →
        (acc ++ [cur])[i] ≠ (acc ++ [cur])[i + 1]) →
      (∀ f, rem f + openWalkEdgeCount (acc ++ [cur]) f = w' f) →
      (∑ f : (⊤ : SimpleGraph M).edgeSet, rem f) ≤ fuel →
      (cur ≠ v₀ →
        Odd (∑ f : (⊤ : SimpleGraph M).edgeSet, if cur ∈ f.1 then rem f else 0) ∧
        ∀ x : M, x ≠ v₀ → x ≠ cur →
          Even (∑ f : (⊤ : SimpleGraph M).edgeSet, if x ∈ f.1 then rem f else 0)) →
      ∃ T : ClosedTrail M, T.seq ⟨0, T.hlen⟩ = v₀ ∧ ∀ f, T.edgeCount f ≤ w' f := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur rem acc hne hhead hstep hbal hsum hpar
      by_cases hcur : cur = v₀
      · subst cur
        refine ⟨closedTrailOfList v₀ acc hne hhead hstep, ?_, fun f ↦ ?_⟩
        · simp [closedTrailOfList, hhead]
        · rw [edgeCount_closedTrailOfList]
          have := hbal f; omega
      · obtain ⟨hodd, _⟩ := hpar hcur
        have hpos_sum : 0 < ∑ f : (⊤ : SimpleGraph M).edgeSet, if cur ∈ f.1 then rem f else 0 :=
          Nat.pos_of_ne_zero (Odd.pos hodd).ne'
        have hle_sum : (∑ f : (⊤ : SimpleGraph M).edgeSet, if cur ∈ f.1 then rem f else 0) ≤
            ∑ f : (⊤ : SimpleGraph M).edgeSet, rem f :=
          Finset.sum_le_sum fun f _ ↦ by split_ifs <;> omega
        omega
    | succ fuel' ih =>
      intro cur rem acc hne hhead hstep hbal hsum hpar
      by_cases hcur : cur = v₀
      · subst cur
        refine ⟨closedTrailOfList v₀ acc hne hhead hstep, ?_, fun f ↦ ?_⟩
        · simp [closedTrailOfList, hhead]
        · rw [edgeCount_closedTrailOfList]
          have := hbal f; omega
      · obtain ⟨hodd, heven_other⟩ := hpar hcur
        have hne0 : (∑ f : (⊤ : SimpleGraph M).edgeSet, if cur ∈ f.1 then rem f else 0) ≠ 0 :=
          (Odd.pos hodd).ne'
        obtain ⟨f, _, hf_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
        have hcur_mem : cur ∈ f.1 := by
          by_contra hnot
          simp [hnot] at hf_term
        have hf_pos : 0 < rem f := by
          simp only [hcur_mem, ↓reduceIte] at hf_term
          exact Nat.pos_of_ne_zero hf_term
        obtain ⟨nxt, hnxt_ne, hf_eq⟩ : ∃ nxt : M, cur ≠ nxt ∧ f.1 = s(cur, nxt) := by
          rcases f with ⟨e, he⟩
          induction e using Sym2.inductionOn with | _ a b =>
            simp only [Sym2.mem_iff] at hcur_mem
            rcases hcur_mem with rfl | rfl
            · exact ⟨b, he, rfl⟩
            · exact ⟨a, Ne.symm he, Sym2.eq_swap⟩
        let rem' : (⊤ : SimpleGraph M).edgeSet → ℕ := Function.update rem f (rem f - 1)
        let acc' : List M := acc ++ [cur]
        have hne' : acc' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hhead' : acc'[0]'(List.length_pos_of_ne_nil hne') = v₀ := by
          dsimp only [acc']
          rw [List.getElem_append_left (List.length_pos_of_ne_nil hne)]
          exact hhead
        have hstep' : ∀ i : ℕ, (hi : i + 1 < (acc' ++ [nxt]).length) →
            (acc' ++ [nxt])[i] ≠ (acc' ++ [nxt])[i + 1] := by
          intro i hi
          have hi' : i + 1 < acc.length + 2 := by simpa [acc'] using hi
          by_cases hi_old : i + 1 < acc.length + 1
          · have h1 := hstep i (by simp; omega)
            have hl : (acc' ++ [nxt])[i]'(by omega) = (acc ++ [cur])[i]'(by simp; omega) := by
              simp only [acc', List.append_assoc]
              rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            by_cases hia : i + 1 < acc.length
            · have hr : (acc' ++ [nxt])[i + 1]'hi = (acc ++ [cur])[i + 1]'(by simp; omega) := by
                simp only [acc', List.append_assoc]
                rw [List.getElem_append_left hia, List.getElem_append_left hia]
              rw [hl, hr]
              exact h1
            · have hieq : i + 1 = acc.length := by omega
              have hr_lhs : (acc' ++ [nxt])[i + 1]'hi = cur := by
                simp only [acc', List.append_assoc]
                rw [List.getElem_append_right (by omega)]
                simp [hieq]
              have hr_rhs : (acc ++ [cur])[i + 1]'(by simp; omega) = cur := by
                rw [List.getElem_append_right (by omega)]
                simp [hieq]
              simp only [hl, hr_lhs, hr_rhs] at h1 ⊢
              exact h1
          · have hieq : i = acc.length := by omega
            have hl : (acc' ++ [nxt])[i]'(by omega) = cur := by
              simp only [acc', List.append_assoc, hieq]
              rw [List.getElem_append_right (by omega)]
              simp
            have hr : (acc' ++ [nxt])[i + 1]'hi = nxt := by
              simp only [acc', List.append_assoc, hieq]
              rw [List.getElem_append_right (by omega)]
              simp
            rw [hl, hr]
            exact hnxt_ne
        have hbal' : ∀ g, rem' g + openWalkEdgeCount (acc' ++ [nxt]) g = w' g := by
          intro g
          have hrew : acc' ++ [nxt] = acc ++ [cur, nxt] := by simp [acc', List.append_assoc]
          rw [hrew, openWalkEdgeCount_append_singleton, ← hf_eq]
          dsimp only [rem']
          by_cases hgf : g = f
          · subst hgf
            rw [Function.update_self]
            simp only [↓reduceIte]
            have := hbal g; omega
          · rw [Function.update_of_ne hgf,
              ite_eq_right (fun h ↦ False.elim (hgf (Subtype.ext h.symm)))]
            simp only [add_zero]
            exact hbal g
        have hsum' : (∑ g : (⊤ : SimpleGraph M).edgeSet, rem' g) ≤ fuel' := by
          have hsplit_sum : (∑ g : (⊤ : SimpleGraph M).edgeSet, rem g) =
              (∑ g : (⊤ : SimpleGraph M).edgeSet, rem' g) + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ f)]
            have herase : (∑ g ∈ Finset.univ.erase f, rem g) =
                ∑ g ∈ Finset.univ.erase f, rem' g :=
              Finset.sum_congr rfl fun g hg ↦
                (Function.update_of_ne (Finset.ne_of_mem_erase hg) _ _).symm
            rw [herase]
            dsimp only [rem']
            rw [Function.update_self]
            omega
          omega
        have hdeg_rel : ∀ x : M,
            (∑ g : (⊤ : SimpleGraph M).edgeSet, if x ∈ g.1 then rem g else 0) =
            (∑ g : (⊤ : SimpleGraph M).edgeSet, if x ∈ g.1 then rem' g else 0) +
              if x = cur ∨ x = nxt then 1 else 0 := by
          intro x
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ f)]
          have herase : (∑ g ∈ Finset.univ.erase f, if x ∈ g.1 then rem g else 0) =
              ∑ g ∈ Finset.univ.erase f, if x ∈ g.1 then rem' g else 0 :=
            Finset.sum_congr rfl fun g hg ↦ by
              dsimp only [rem']
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hg)]
          rw [herase]
          dsimp only [rem']
          simp only [Function.update_self, hf_eq, Sym2.mem_iff]
          by_cases hx : x = cur ∨ x = nxt
          · simp only [hx, ↓reduceIte]; omega
          · simp only [hx, ↓reduceIte, add_zero]
        refine ih nxt rem' acc' hne' hhead' hstep' hbal' hsum' fun hnxt_v0 ↦ ?_
        refine ⟨?_, fun x hxv0 hxnxt ↦ ?_⟩
        · have hd := hdeg_rel nxt
          simp only [or_true, ↓reduceIte] at hd
          have hev := heven_other nxt hnxt_v0 hnxt_ne.symm
          rw [hd] at hev
          obtain ⟨k, hk⟩ := hev
          exact ⟨k - 1, by omega⟩
        · have hd := hdeg_rel x
          by_cases hxcur : x = cur
          · subst hxcur
            simp only [true_or, ↓reduceIte] at hd
            rw [hd] at hodd
            obtain ⟨k, hk⟩ := hodd
            exact ⟨k, by omega⟩
          · have hnot_mem : ¬(x = cur ∨ x = nxt) := not_or.mpr ⟨hxcur, hxnxt⟩
            simp only [hnot_mem, ↓reduceIte, add_zero] at hd
            rw [← hd]
            exact heven_other x hxv0 hxcur
  let rem₀ : (⊤ : SimpleGraph M).edgeSet → ℕ := Function.update w' f₀ (w' f₀ - 1)
  have hbal₀ : ∀ g, rem₀ g + openWalkEdgeCount [v₀, v₁] g = w' g := by
    intro g
    simp only [openWalkEdgeCount, ← hf₀_eq]
    dsimp only [rem₀]
    by_cases hgf : g = f₀
    · subst hgf
      rw [Function.update_self]
      simp only [↓reduceIte]; omega
    · rw [Function.update_of_ne hgf, ite_eq_right (fun h ↦ False.elim (hgf (Subtype.ext h.symm)))]
      simp only [add_zero]
  have hdeg_rel₀ : ∀ x : M,
      (∑ g : (⊤ : SimpleGraph M).edgeSet, if x ∈ g.1 then w' g else 0) =
      (∑ g : (⊤ : SimpleGraph M).edgeSet, if x ∈ g.1 then rem₀ g else 0) +
        if x = v₀ ∨ x = v₁ then 1 else 0 := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ f₀)]
    have herase : (∑ g ∈ Finset.univ.erase f₀, if x ∈ g.1 then w' g else 0) =
        ∑ g ∈ Finset.univ.erase f₀, if x ∈ g.1 then rem₀ g else 0 :=
      Finset.sum_congr rfl fun g hg ↦ by
        dsimp only [rem₀]
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hg)]
    rw [herase]
    dsimp only [rem₀]
    simp only [Function.update_self, hf₀_eq, Sym2.mem_iff]
    by_cases hx : x = v₀ ∨ x = v₁
    · simp only [hx, ↓reduceIte]; omega
    · simp only [hx, ↓reduceIte, add_zero]
  refine hwalk (∑ g, rem₀ g) v₁ rem₀ [v₀] (List.cons_ne_nil _ _) rfl
    (fun i hi ↦ by
      simp only [List.singleton_append, List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using hv01)
    hbal₀ (le_refl _) fun _ ↦ ?_
  refine ⟨?_, fun x hxv0 hxv1 ↦ ?_⟩
  · have hd := hdeg_rel₀ v₁
    simp only [or_true, ↓reduceIte] at hd
    have hev := hw'_even v₁
    rw [hd] at hev
    obtain ⟨k, hk⟩ := hev
    exact ⟨k - 1, by omega⟩
  · have hd := hdeg_rel₀ x
    have hnot : ¬(x = v₀ ∨ x = v₁) := not_or.mpr ⟨hxv0, hxv1⟩
    simp only [hnot, ↓reduceIte, add_zero] at hd
    rw [← hd]
    exact hw'_even x

/-- Every connected even-degree multigraph `w : E(K_M) → ℕ` (with `2 ≤ |M|` and `0 < ∑ f, w f`)
admits an Eulerian closed trail `T` with `T.edgeCount f = w f` for every `f`. -/
private lemma exists_eulerian_closedTrail {M : Type*} [Fintype M] [DecidableEq M]
    (w : (⊤ : SimpleGraph M).edgeSet → ℕ)
    (hw_even : ∀ u : M, Even (∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then w f else 0))
    (hw_cut : ∀ (S : Finset M) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty),
      let _ := Classical.decPred (TwoCut.mk' S hS hSc).CrossesEdge
      0 < ∑ f : (⊤ : SimpleGraph M).edgeSet,
        if (TwoCut.mk' S hS hSc).CrossesEdge f then w f else 0)
    (hw_pos : ∃ f₀, 0 < w f₀) :
    ∃ T : ClosedTrail M, ∀ f, T.edgeCount f = w f := by
  have h_ind : ∀ (rem : ℕ) (T : ClosedTrail M),
      (∀ f, T.edgeCount f ≤ w f) →
      (∑ f : (⊤ : SimpleGraph M).edgeSet, (w f - T.edgeCount f)) = rem →
      ∃ T_full : ClosedTrail M, ∀ f, T_full.edgeCount f = w f := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro T hT_le hrem
      by_cases hrem0 : rem = 0
      · subst hrem0
        refine ⟨T, fun f ↦ ?_⟩
        have h0 : w f - T.edgeCount f = 0 :=
          Finset.sum_eq_zero_iff.mp hrem f (Finset.mem_univ f)
        have := hT_le f
        omega
      · let w' : (⊤ : SimpleGraph M).edgeSet → ℕ := fun f ↦ w f - T.edgeCount f
        have hw'_even : ∀ u : M,
            Even (∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then w' f else 0) := by
          intro u
          have hsum_eq :
              (∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then w f else 0) =
              (∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then w' f else 0) +
                (∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then T.edgeCount f else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            by_cases hu : u ∈ f.1
            · simp only [hu, ↓reduceIte]; dsimp only [w']; have := hT_le f; omega
            · simp only [hu, ↓reduceIte, add_zero]
          obtain ⟨k₁, hk₁⟩ := hw_even u
          rw [T.vertexDeg_eq_two_mul u] at hsum_eq
          exact ⟨k₁ - (Finset.univ.filter fun i : Fin T.len ↦ T.seq i = u).card, by omega⟩
        let S : Finset M := Finset.univ.image T.seq
        have hS : S.Nonempty := ⟨T.seq ⟨0, T.hlen⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        obtain ⟨v₀, hv₀S, f₀, hf₀_pos, v₁, hf₀_eq⟩ :
            ∃ v₀ ∈ S, ∃ f₀ : (⊤ : SimpleGraph M).edgeSet, 0 < w' f₀ ∧ ∃ v₁ : M,
              f₀.1 = s(v₀, v₁) := by
          by_cases hSc : Sᶜ.Nonempty
          · have hcut_pos := hw_cut S hS hSc
            obtain ⟨f₀, _, hf₀_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcut_pos.ne'
            have hcross : (TwoCut.mk' S hS hSc).CrossesEdge f₀ := by
              by_contra hnot; simp [hnot] at hf₀_term
            have hw_f0 : 0 < w f₀ := by
              simp only [hcross, ↓reduceIte] at hf₀_term; exact Nat.pos_of_ne_zero hf₀_term
            have hT_f0 : T.edgeCount f₀ = 0 := by
              rw [ClosedTrail.edgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _ heq
              have hcross_i : (TwoCut.mk' S hS hSc).Crosses (T.seq i)
                  (T.seq (nextIdx T.hlen i)) := by
                have hc := hcross
                rw [TwoCut.crossesEdge_def, ← heq, Sym2.lift_mk] at hc
                exact hc
              rw [TwoCut.crosses_mk'] at hcross_i
              have hm1 : T.seq i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
              have hm2 : T.seq (nextIdx T.hlen i) ∈ S :=
                Finset.mem_image_of_mem _ (Finset.mem_univ _)
              exact (hcross_i.mp hm1) hm2
            rcases f₀ with ⟨e, he⟩
            induction e using Sym2.inductionOn with | _ a b =>
              have hcross_ab : a ∈ S ↔ b ∉ S := by
                simpa [TwoCut.crossesEdge_mk, TwoCut.crosses_mk'] using hcross
              by_cases ha : a ∈ S
              · exact ⟨a, ha, ⟨s(a, b), he⟩, by dsimp only [w']; omega, b, rfl⟩
              · have hb : b ∈ S := by tauto
                exact ⟨b, hb, ⟨s(a, b), he⟩, by dsimp only [w']; omega, a, Sym2.eq_swap⟩
          · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hSc
            obtain ⟨f₀, _, hf₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hrem.symm ▸ hrem0)
            rcases f₀ with ⟨e, he⟩
            induction e using Sym2.inductionOn with | _ a b =>
              exact ⟨a, hSc ▸ Finset.mem_univ a, ⟨s(a, b), he⟩,
                Nat.pos_of_ne_zero hf₀_pos, b, rfl⟩
        obtain ⟨i₁, _, hi₁_eq⟩ := Finset.mem_image.mp hv₀S
        obtain ⟨T₂, hT₂_head, hT₂_le⟩ := exists_closedTrail_of_even_deg w' hw'_even hf₀_pos hf₀_eq
        let T' := T.splice T₂ i₁ ⟨0, T₂.hlen⟩ (hi₁_eq.trans hT₂_head.symm)
        have hT'_le : ∀ f, T'.edgeCount f ≤ w f := by
          intro f
          rw [ClosedTrail.edgeCount_splice]
          have h2 := hT₂_le f
          change T₂.edgeCount f ≤ w f - T.edgeCount f at h2
          have := hT_le f; omega
        have hrem' : (∑ f : (⊤ : SimpleGraph M).edgeSet, (w f - T'.edgeCount f)) =
            rem - T₂.len := by
          have hsub : rem = (∑ f : (⊤ : SimpleGraph M).edgeSet, (w f - T'.edgeCount f)) +
              (∑ f : (⊤ : SimpleGraph M).edgeSet, T₂.edgeCount f) := by
            rw [← hrem, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [ClosedTrail.edgeCount_splice]
            have h2 := hT₂_le f
            change T₂.edgeCount f ≤ w f - T.edgeCount f at h2
            have := hT_le f; omega
          rw [T₂.sum_edgeCount] at hsub
          omega
        have hlt_rem : rem - T₂.len < rem := by have := T₂.hlen; omega
        exact ih (rem - T₂.len) hlt_rem T' hT'_le hrem'
  obtain ⟨f₀, hf₀⟩ := hw_pos
  rcases f₀ with ⟨e₀, he₀⟩
  induction e₀ using Sym2.inductionOn with | _ a₀ b₀ =>
    obtain ⟨T₀, _, hT₀_le⟩ :=
      exists_closedTrail_of_even_deg w hw_even hf₀ (f₀ := ⟨s(a₀, b₀), he₀⟩) rfl
    exact h_ind (∑ f, (w f - T₀.edgeCount f)) T₀ hT₀_le rfl

end EulerianTrails

section MainEreminTheorem

/-- **Eremin's duality theorem (`\label{ass:Eremin}`, attainment).** For any binary tree `(G, ι)`
connecting a finite pseudometric space `M`, there exists a multi-tour `π` of `(G, ι)` whose
semiperimeter `|π|_M` equals `minimalParametricGeneralizedFillingWeight M G ι`. -/
theorem minimalParametricGeneralizedFillingWeight_eq_max_semiperimeter
    {M V : Type*} [Fintype M] [Fintype V] [PseudoMetricSpace M]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) :
    ∃ (k : ℕ) (_ : NeZero (Fintype.card M * k)) (π : MultiCyclicOrder M k),
      IsMultiTour hG π ∧
        semiperimeter π = minimalParametricGeneralizedFillingWeight M G ι := by
  classical
  obtain ⟨v, hv_ext, hv_opt⟩ := exists_extremePoint_maximizer_treeCutPolytope hG
  obtain ⟨D, m, hD_pos, hm_scale⟩ := exists_nat_scale_of_mem_extremePoints_treeCutPolytope hG hv_ext
  have hcardM : 2 ≤ Fintype.card M := hG.two_le_card
  have hND_pos : 0 < Fintype.card M * D := Nat.mul_pos (by omega) hD_pos
  have : NeZero (Fintype.card M * D) := ⟨hND_pos.ne'⟩
  have hND_ge2 : 2 ≤ Fintype.card M * D := by nlinarith
  obtain ⟨hvAx, _⟩ := (mem_treeCutPolytope_iff hG).mp hv_ext.1
  have hv_leaf : ∀ u : M,
      (∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then v f else 0) = 1 := by
    intro u
    obtain ⟨e, he_mem, _⟩ := hG.existsUnique_mem_edge u
    have hrow := congrFun hvAx e
    simp only [Matrix.mulVec, dotProduct, cutMatrix_apply, Pi.one_apply] at hrow
    rw [← hrow]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hiff : (hG.edgeCut e).CrossesEdge f ↔ u ∈ f.1 := by
      rcases f with ⟨f, hf⟩
      induction f using Sym2.inductionOn with | _ a b =>
        simp only [TwoCut.crossesEdge_mk, Sym2.mem_iff]
        rw [hG.crosses_edgeCut_of_mem_edge he_mem]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, Ne.symm hf⟩
          · exact Or.inr ⟨rfl, hf⟩
    simp only [hiff]
    split_ifs <;> ring
  let w : (⊤ : SimpleGraph M).edgeSet → ℕ := fun f ↦ 2 * m f
  have hw_deg : ∀ u : M,
      (∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then w f else 0) = 2 * D := by
    intro u
    have hreal : ((∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then w f else 0 : ℕ) : ℝ) =
        ((2 * D : ℕ) : ℝ) := by
      push_cast
      have hsum : (∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then (w f : ℝ) else 0) =
          (2 * (D : ℝ)) * ∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then v f else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hu : u ∈ f.1
        · simp only [hu, ↓reduceIte]; dsimp only [w]; push_cast; linarith [hm_scale f]
        · simp only [hu, ↓reduceIte, mul_zero]
      rw [hsum, hv_leaf u, mul_one]
    exact Nat.cast_injective hreal
  have hw_cut : ∀ (S : Finset M) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty),
      let _ := Classical.decPred (TwoCut.mk' S hS hSc).CrossesEdge
      0 < ∑ f : (⊤ : SimpleGraph M).edgeSet,
        if (TwoCut.mk' S hS hSc).CrossesEdge f then w f else 0 := by
    intro S hS hSc
    have hv_T := treeCutPolytope_subset_allTwoCutsPolytope hG hv_ext.1
    obtain ⟨hvB, _⟩ := (mem_allTwoCutsPolytope_iff M).mp hv_T
    have hq := hvB (TwoCut.mk' S hS hSc)
    simp only [Matrix.mulVec, dotProduct, allTwoCutsMatrix_apply] at hq
    have hq' : 1 ≤ ∑ f : (⊤ : SimpleGraph M).edgeSet,
        if (TwoCut.mk' S hS hSc).CrossesEdge f then v f else 0 := by
      refine le_trans hq (le_of_eq ?_)
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs <;> ring
    have hsum_pos : (0 : ℝ) < ∑ f : (⊤ : SimpleGraph M).edgeSet,
        if (TwoCut.mk' S hS hSc).CrossesEdge f then (w f : ℝ) else 0 := by
      have hscale : (∑ f : (⊤ : SimpleGraph M).edgeSet,
          if (TwoCut.mk' S hS hSc).CrossesEdge f then (w f : ℝ) else 0) =
          (2 * (D : ℝ)) * ∑ f : (⊤ : SimpleGraph M).edgeSet,
            if (TwoCut.mk' S hS hSc).CrossesEdge f then v f else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hc : (TwoCut.mk' S hS hSc).CrossesEdge f
        · simp only [hc, ↓reduceIte]; dsimp only [w]; push_cast; linarith [hm_scale f]
        · simp only [hc, ↓reduceIte, mul_zero]
      rw [hscale]
      have hD_real : (0 : ℝ) < 2 * (D : ℝ) := by positivity
      nlinarith
    have hcast_pos : (0 : ℝ) <
        ((∑ f : (⊤ : SimpleGraph M).edgeSet,
          if (TwoCut.mk' S hS hSc).CrossesEdge f then w f else 0 : ℕ) : ℝ) := by
      push_cast; exact hsum_pos
    exact Nat.cast_pos.mp hcast_pos
  have hw_pos : ∃ f₀, 0 < w f₀ := by
    obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card M)
    have hd := hw_deg u₀
    have hne0 : (∑ f : (⊤ : SimpleGraph M).edgeSet, if u₀ ∈ f.1 then w f else 0) ≠ 0 := by
      rw [hd]; omega
    obtain ⟨f₀, _, hf₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    by_cases hu : u₀ ∈ f₀.1
    · simp only [hu, ↓reduceIte] at hf₀
      exact ⟨f₀, Nat.pos_of_ne_zero hf₀⟩
    · simp [hu] at hf₀
  obtain ⟨T, hT_count⟩ := exists_eulerian_closedTrail w
    (fun u ↦ ⟨D, by rw [hw_deg u]; ring⟩) hw_cut hw_pos
  have hT_len : T.len = Fintype.card M * D := by
    have h2 : 2 * T.len = 2 * (Fintype.card M * D) := by
      have hsum_u :
          (∑ u : M, ∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then T.edgeCount f else 0) =
          Fintype.card M * (2 * D) := by
        simp_rw [hT_count, hw_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hsum_f :
          (∑ u : M, ∑ f : (⊤ : SimpleGraph M).edgeSet, if u ∈ f.1 then T.edgeCount f else 0) =
          2 * T.len := by
        rw [Finset.sum_comm, ← T.sum_edgeCount, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hcard2 : (Finset.univ.filter fun u : M ↦ u ∈ f.1).card = 2 := by
          rcases f with ⟨e, he⟩
          induction e using Sym2.inductionOn with | _ a b =>
            have hset : (Finset.univ.filter fun u : M ↦ u ∈ s(a, b)) = {a, b} := by
              ext u; simp [Sym2.mem_iff]
            rw [hset, Finset.card_pair he]
        rw [← Finset.sum_filter, Finset.sum_const, hcard2, smul_eq_mul, mul_comm]
      have h_eq : Fintype.card M * (2 * D) = 2 * T.len := hsum_u.symm.trans hsum_f
      have h_eq' : 2 * (Fintype.card M * D) = 2 * T.len := by
        calc
          2 * (Fintype.card M * D) = Fintype.card M * (2 * D) := by ring
          _ = 2 * T.len := h_eq
      omega
    omega
  let π_fn : ZMod (Fintype.card M * D) → M :=
    fun j ↦ T.seq ⟨j.val, by rw [hT_len]; exact j.val_lt⟩
  have h_succ_val : ∀ j : ZMod (Fintype.card M * D),
      (j + 1).val = (j.val + 1) % (Fintype.card M * D) := by
    intro j
    have h1 : ((1 : ZMod (Fintype.card M * D))).val = 1 := by
      have hc : (1 : ZMod (Fintype.card M * D)) = ((1 : ℕ) : ZMod (Fintype.card M * D)) :=
        Nat.cast_one.symm
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hND_ge2]
    rw [ZMod.val_add, h1]
  have hπ_step : ∀ j : ZMod (Fintype.card M * D), π_fn j ≠ π_fn (j + 1) := by
    intro j
    dsimp only [π_fn]
    have hstep := T.step_ne ⟨j.val, by rw [hT_len]; exact j.val_lt⟩
    convert hstep using 2
    ext
    simp only [nextIdx, h_succ_val, hT_len]
  let e_fin : ZMod (Fintype.card M * D) ≃ Fin T.len :=
    { toFun := fun j ↦ ⟨j.val, by rw [hT_len]; exact j.val_lt⟩
      invFun := fun i ↦ ((i.1 : ℕ) : ZMod (Fintype.card M * D))
      left_inv := fun j ↦ by simp only [ZMod.natCast_zmod_val]
      right_inv := fun i ↦ by
        ext
        have hi : i.1 < Fintype.card M * D := hT_len ▸ i.2
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hi] }
  have hπ_fiber : ∀ u : M,
      {j : ZMod (Fintype.card M * D) | π_fn j = u}.ncard = D := by
    intro u
    have hset : {j : ZMod (Fintype.card M * D) | π_fn j = u} =
        ↑(Finset.univ.filter fun j : ZMod (Fintype.card M * D) ↦ π_fn j = u) := by
      ext j; simp
    rw [hset, Set.ncard_coe_finset]
    have h2 : 2 * (Finset.univ.filter fun j : ZMod (Fintype.card M * D) ↦ π_fn j = u).card =
        2 * D := by
      rw [← hw_deg u]
      simp_rw [← hT_count]
      rw [T.vertexDeg_eq_two_mul u]
      congr 1
      refine Finset.card_bij (fun j _ ↦ e_fin j) (fun j hj ↦ ?_)
        (fun j₁ _ j₂ _ h ↦ e_fin.injective h) (fun i hi ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨e_fin.symm i, ?_, e_fin.apply_symm_apply i⟩
        change T.seq (e_fin (e_fin.symm i)) = u
        rw [e_fin.apply_symm_apply]
        exact hi
    omega
  let π : MultiCyclicOrder M D := ⟨π_fn, hπ_step, hπ_fiber⟩
  have hπ_vec : ∀ f : (⊤ : SimpleGraph M).edgeSet,
      multiCyclicOrderVec π f = (2 * (D : ℝ)) * v f := by
    intro f
    rw [multiCyclicOrderVec_def]
    have hcard_eq :
        {j : ZMod (Fintype.card M * D) | s(π j, π (j + 1)) = f.1}.ncard = T.edgeCount f := by
      have hset : {j : ZMod (Fintype.card M * D) | s(π j, π (j + 1)) = f.1} =
          ↑(Finset.univ.filter fun j : ZMod (Fintype.card M * D) ↦ s(π j, π (j + 1)) = f.1) := by
        ext j; simp
      rw [hset, Set.ncard_coe_finset, ClosedTrail.edgeCount]
      refine Finset.card_bij (fun j _ ↦ e_fin j) (fun j hj ↦ ?_)
        (fun j₁ _ j₂ _ h ↦ e_fin.injective h) (fun i hi ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hsucc : e_fin (j + 1) = nextIdx T.hlen (e_fin j) := by
          ext; simp [e_fin, nextIdx, h_succ_val, hT_len]
        rw [← hsucc]
        exact hj
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨e_fin.symm i, ?_, e_fin.apply_symm_apply i⟩
        have hsucc : e_fin (e_fin.symm i + 1) = nextIdx T.hlen i := by
          ext
          have h1 : (e_fin (e_fin.symm i)).1 = i.1 :=
            congrArg Fin.val (e_fin.apply_symm_apply i)
          simp only [e_fin, Equiv.coe_fn_mk, nextIdx, h_succ_val, hT_len] at h1 ⊢
          rw [h1]
        have h0 : π (e_fin.symm i) = T.seq i := congrArg T.seq (e_fin.apply_symm_apply i)
        have h2 : π (e_fin.symm i + 1) = T.seq (nextIdx T.hlen i) := congrArg T.seq hsucc
        rw [h0, h2]
        exact hi
    rw [hcard_eq, hT_count f]
    dsimp only [w]
    push_cast
    linarith [hm_scale f]
  have hπ_tour : IsMultiTour hG π := by
    rw [isMultiTour_iff]
    intro e
    have hvec_eq : multiCyclicOrderVec π = (2 * (D : ℝ)) • v :=
      funext fun f ↦ hπ_vec f
    have hmul : cutMatrix hG *ᵥ multiCyclicOrderVec π = (2 * (D : ℝ)) • 1 := by
      rw [hvec_eq, Matrix.mulVec_smul, hvAx]
    have he := congrFun hmul e
    simp only [Matrix.mulVec, dotProduct, cutMatrix_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one] at he
    have hsum_eq :
        (∑ f : (⊤ : SimpleGraph M).edgeSet,
          (if (hG.edgeCut e).CrossesEdge f then (1 : ℝ) else 0) * multiCyclicOrderVec π f) =
        (({j : ZMod (Fintype.card M * D) |
          (hG.edgeCut e).Crosses (π j) (π (j + 1))}.ncard : ℕ) : ℝ) := by
      have h1 :
          (∑ f : (⊤ : SimpleGraph M).edgeSet,
            (if (hG.edgeCut e).CrossesEdge f then (1 : ℝ) else 0) * multiCyclicOrderVec π f) =
          ∑ f : (⊤ : SimpleGraph M).edgeSet,
            if (hG.edgeCut e).CrossesEdge f then multiCyclicOrderVec π f else 0 := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        split_ifs <;> ring
      rw [h1, sum_crossing_multiCyclicOrderVec π (hG.edgeCut e)]
    have hnat : {j : ZMod (Fintype.card M * D) |
        (hG.edgeCut e).Crosses (π j) (π (j + 1))}.ncard = 2 * D := by
      apply Nat.cast_injective (R := ℝ)
      push_cast
      linarith
    exact hnat
  refine ⟨D, inferInstance, π, hπ_tour, ?_⟩
  rw [← hv_opt, ← dualFillingObjective_half_inv_smul_multiCyclicOrderVec π]
  congr 1
  ext f
  simp only [Pi.smul_apply, smul_eq_mul, hπ_vec f]
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  field_simp

/-- **Eremin's duality theorem (`\label{ass:Eremin}`, supremum form).** For any binary tree `(G, ι)`
connecting a finite pseudometric space `M`, `minimalParametricGeneralizedFillingWeight M G ι`
equals the supremum of semiperimeters `|π|_M` over all multi-tours `π` of `(G, ι)`. -/
theorem minimalParametricGeneralizedFillingWeight_eq_sSup_semiperimeter
    {M V : Type*} [Fintype M] [Fintype V] [PseudoMetricSpace M]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) :
    minimalParametricGeneralizedFillingWeight M G ι =
      sSup {r : ℝ | ∃ (k : ℕ) (_ : NeZero (Fintype.card M * k))
        (π : MultiCyclicOrder M k), IsMultiTour hG π ∧ semiperimeter π = r} := by
  let S : Set ℝ := {r : ℝ | ∃ (k : ℕ) (_ : NeZero (Fintype.card M * k))
    (π : MultiCyclicOrder M k), IsMultiTour hG π ∧ semiperimeter π = r}
  obtain ⟨k₀, hk₀, π₀, hπ₀, heq₀⟩ :=
    minimalParametricGeneralizedFillingWeight_eq_max_semiperimeter hG
  refine le_antisymm ?_ ?_
  · have hbdd : BddAbove S := ⟨minimalParametricGeneralizedFillingWeight M G ι, by
      rintro _ ⟨k, hk, π, hπ, rfl⟩
      exact semiperimeter_le_minimalParametricGeneralizedFillingWeight hG hπ⟩
    exact le_csSup hbdd ⟨k₀, hk₀, π₀, hπ₀, heq₀⟩
  · refine csSup_le ⟨semiperimeter π₀, k₀, hk₀, π₀, hπ₀, rfl⟩ ?_
    rintro _ ⟨k, hk, π, hπ, rfl⟩
    exact semiperimeter_le_minimalParametricGeneralizedFillingWeight hG hπ

end MainEreminTheorem

end Papers.arxiv_2607_27211
