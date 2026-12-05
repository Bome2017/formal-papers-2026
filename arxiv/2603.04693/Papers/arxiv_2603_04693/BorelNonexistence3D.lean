module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.BorelVms3D

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Polish

/-!
# Nonexistence of Borel Nondegenerate Minimal Regulated Partitions in Dimension 3

This module formalizes the Section 8.2 Baire-category / Cohen-forcing contradiction proving
Theorem `\label{thm:hrp}` in dimension $3$ on the Bernoulli free part $F(2^{\mathbb{Z}^3})$:
there is no Borel nondegenerate minimal regulated partition of $F(2^{\mathbb{Z}^3})$, building on
the discrete virtual maximal surface dictionary in `Papers.arxiv_2603_04693.BorelVms3D`.

## Main declarations

- `Papers.arxiv_2603_04693.no_borel_nondegenerate_minimal_regulated_dim3`:
  main nonexistence theorem in dimension $3$ (`\label{thm:hrp}`, Section 8.2).

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 8.2 (lines 1980–2198): upward chain of discrete virtual maximal surfaces via
    `\label{lem:maxsurface1}`, amalgamation of $p$ with the 3D roll-down partial tiling
    $\mathcal{T}_3$ of copies of $p_0$, and Cases 1–2 deriving the contradiction on
    $F(2^{\mathbb{Z}^3})$.

## Formalization Notes

None (see `Papers/arxiv_2603_04693/BorelBoundaries.lean` for the smooth discrete-action
counterexample to the universal Polish-space formulation of `\label{thm:hrp}`).
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Filter Set TopologicalSpace
open Combinatorics.Grid (GenIntRect stdBasisVec)
open scoped Topology

local notation "FreeSpace " n:max => Descriptive.addFreePart Bool (Fin n → ℤ)

private lemma real_le_of_int {a b : ℤ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Int.cast_le.mpr h
private lemma real_lt_of_int {a b : ℤ} (h : a < b) : (a : ℝ) < (b : ℝ) := Int.cast_lt.mpr h
private lemma int_le_of_real {a b : ℤ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b := Int.cast_le.mp h
private lemma int_lt_of_real {a b : ℤ} (h : (a : ℝ) < (b : ℝ)) : a < b := Int.cast_lt.mp h

private lemma isOpen_boxIoo {n : ℕ} (B : Box (Fin n)) : IsOpen (Box.Ioo B) := by
  rw [← interior_boxIcc B]; exact isOpen_interior

/-! ### 1. Deterministic Upward Chain of Discrete Virtual Maximal Surfaces -/

section UpwardChain

private def NoBoundaryRay3 (Q : Set (GenIntRect 3)) : Prop :=
  ∀ (a w : Fin 3 → ℤ), w ≠ 0 → ∀ u ∈ stdGen 3, ∃ k : ℕ,
    a + (k : ℤ) • w ∉ intPartBoundaryDir u Q

private lemma signedBasis3_ne_zero (i : Fin 2) (b : Bool) : signedBasis3 i b ≠ 0 := by
  rw [signedBasis3_def]
  cases b
  · exact neg_ne_zero.mpr (Combinatorics.Grid.stdBasisVec_ne_zero i.castSucc)
  · exact Combinatorics.Grid.stdBasisVec_ne_zero i.castSucc

private lemma exists_maxTop_of_isIntVms3 {Q : Set (GenIntRect 3)} (hnr : NoBoundaryRay3 Q)
    {d₁ d₂ : ℤ} {S : GenIntRect 2} (hvm : IsIntVms3 Q d₁ d₂ S) :
    ∃ d₂' : ℤ, d₂ ≤ d₂' ∧ IsMaxTopIntVms3 Q d₁ d₂' S := by
  classical
  have hd₁₂ : d₁ < d₂ := (isIntVms3_def _ _ _ _ ▸ hvm).1
  obtain ⟨k, hk⟩ := hnr ![S.upper 0, S.lower 1, d₂ + 1] (stdBasisVec 3 2)
    (Combinatorics.Grid.stdBasisVec_ne_zero 2) (stdBasisVec 3 0) (stdBasisVec_mem_stdGen 0)
  have hex : ∃ m : ℕ, ¬ IsIntVms3 Q d₁ (d₂ + (m : ℤ)) S := by
    refine ⟨k + 1, fun h ↦ hk ?_⟩
    have hvec : ![S.upper 0, S.lower 1, d₂ + 1] + (k : ℤ) • stdBasisVec 3 2 =
        ![S.upper 0, S.lower 1, d₂ + 1 + (k : ℤ)] := by
      ext j; fin_cases j <;> simp [Combinatorics.Grid.stdBasisVec_apply, add_assoc]
    rw [hvec]
    exact (((isIntVms3_def _ _ _ _ ▸ h).2 (d₂ + 1 + (k : ℤ)) (by linarith)
      (by push_cast; omega)).1 (S.lower 1) le_rfl (S.le 1)).2
  have hm_pos : 0 < Nat.find hex := by
    by_contra h0; push Not at h0
    have hspec := Nat.find_spec hex
    rw [Nat.eq_zero_of_le_zero h0] at hspec; exact hspec (by simpa using hvm)
  refine ⟨d₂ + ((Nat.find hex - 1 : ℕ) : ℤ), by omega, isMaxTopIntVms3_def _ _ _ _ ▸ ⟨?_, ?_⟩⟩
  · exact not_not.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))
  · rw [show d₂ + ((Nat.find hex - 1 : ℕ) : ℤ) + 1 = d₂ + (Nat.find hex : ℤ) by omega]
    exact Nat.find_spec hex

private lemma exists_horizontal_trap_bound {Q : Set (GenIntRect 3)} (hnr : NoBoundaryRay3 Q)
    (S : GenIntRect 2) (d : ℤ) :
    ∃ M : ℤ, 0 < M ∧ (∀ i : Fin 2, -M < S.lower i ∧ S.upper i < M) ∧
      ∀ p ∈ S.toFinset, ∀ (i : Fin 2) (b : Bool), ∃ k : ℕ,
        (if b then p i + (k : ℤ) < M else -M < p i - (k : ℤ)) ∧
        ![p 0, p 1, d] + (k : ℤ) • signedBasis3 i b ∉
          intPartBoundaryDir (stdBasisVec 3 2) Q := by
  classical
  have hdir : ∀ (p : Fin 2 → ℤ) (i : Fin 2) (b : Bool), ∃ k : ℕ,
      ![p 0, p 1, d] + (k : ℤ) • signedBasis3 i b ∉ intPartBoundaryDir (stdBasisVec 3 2) Q :=
    fun p i b ↦ hnr ![p 0, p 1, d] (signedBasis3 i b) (signedBasis3_ne_zero i b)
      (stdBasisVec 3 2) (stdBasisVec_mem_stdGen 2)
  choose kdir hkdir using hdir
  let B_S : ℕ := max (S.lower 0).natAbs (max (S.upper 0).natAbs
    (max (S.lower 1).natAbs (S.upper 1).natAbs))
  let B_k : ℕ := S.toFinset.sup fun p ↦ Finset.univ.sup fun i : Fin 2 ↦
    max ((p i).natAbs + kdir p i false) ((p i).natAbs + kdir p i true)
  let M : ℤ := (max B_S B_k : ℤ) + 2
  refine ⟨M, by dsimp [M]; omega, fun i ↦ by fin_cases i <;> dsimp [M, B_S] <;> omega,
    fun p hp i b ↦ ⟨kdir p i b, ?_, hkdir p i b⟩⟩
  have h1 : max ((p i).natAbs + kdir p i false) ((p i).natAbs + kdir p i true) ≤ B_k :=
    (Finset.le_sup (f := fun i : Fin 2 ↦
      max ((p i).natAbs + kdir p i false) ((p i).natAbs + kdir p i true))
      (Finset.mem_univ i)).trans (Finset.le_sup (f := fun p ↦ Finset.univ.sup fun i : Fin 2 ↦
        max ((p i).natAbs + kdir p i false) ((p i).natAbs + kdir p i true)) hp)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp [M] <;> omega

private lemma trapped_maximalSurface3_strict_bounds {Q : Set (GenIntRect 3)}
    (hQ : IsIntRectPartition Q) {M d : ℤ} {R_Z : GenIntRect 3}
    (hR : ∀ i : Fin 2, R_Z.lower i.castSucc = -M ∧ R_Z.upper i.castSucc = M)
    (hdlo : R_Z.lower 2 ≤ d) (hdhi : d < R_Z.upper 2)
    {P_R : Finset (Box (Fin 3))}
    (hset : (P_R : Set (Box (Fin 3))) = restrictSet (inducedRealPartition Q) (intRectCube R_Z))
    (hpart : IsLocallyRegulatedPartition (intRectCube R_Z) P_R)
    {T : GenIntRect 2}
    (hM : IsMaximalSurface3 (intRectCube R_Z) P_R ((d : ℝ) + 1 / 2) (Box.Icc (intRectCube T)))
    {p : Fin 2 → ℤ} (hpT : p ∈ T.toSet)
    (htrap : ∀ (i : Fin 2) (b : Bool), ∃ k : ℕ,
      (if b then p i + (k : ℤ) < M else -M < p i - (k : ℤ)) ∧
      ![p 0, p 1, d] + (k : ℤ) • signedBasis3 i b ∉
        intPartBoundaryDir (stdBasisVec 3 2) Q) :
    ∀ i : Fin 2, R_Z.lower i.castSucc < T.lower i ∧ T.upper i < R_Z.upper i.castSucc := by
  have hTb := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr (isMaximalSurface3_subset_face2 hpart hM))
  have hTle : ∀ i : Fin 2, R_Z.lower i.castSucc ≤ T.lower i ∧ T.upper i ≤ R_Z.upper i.castSucc :=
    fun i ↦ by
      have h1 := hTb.1 i; have h2 := hTb.2 i
      rw [box_face2_lower, intRectCube_lower, intRectCube_lower] at h1
      rw [box_face2_upper, intRectCube_upper, intRectCube_upper] at h2
      exact ⟨int_le_of_real (by linarith), int_le_of_real (by linarith)⟩
  intro i
  have hRi := hR i; have hpi := hpT i
  have hside : ∀ (b : Bool),
      (if b then T.upper i = R_Z.upper i.castSucc else R_Z.lower i.castSucc = T.lower i) → False :=
    by
      intro b hEq
      obtain ⟨k, hkM, hnot⟩ := htrap i b
      let q : Fin 2 → ℤ := fun c ↦ if c = i then p i + (if b then (k : ℤ) else -(k : ℤ)) else p c
      have hqT : q ∈ T.toSet := fun c ↦ by
        by_cases hci : c = i
        · subst hci
          cases b <;> simp only [q, ↓reduceIte, Bool.false_eq_true] at hkM hEq ⊢ <;> omega
        · simp only [q, hci, ↓reduceIte]; exact hpT c
      have hvec : ![p 0, p 1, d] + (k : ℤ) • signedBasis3 i b = ![q 0, q 1, d] := by
        ext c; fin_cases i <;> cases b <;> fin_cases c <;>
          simp [signedBasis3_def, q, Combinatorics.Grid.stdBasisVec_apply]
      rw [hvec] at hnot
      have hq' : ![q 0, q 1] ∈ T.toSet := fun c ↦ by fin_cases c <;> exact hqT _
      exact hnot (maximalSurface3_mem_boundary_z hQ hset hpart hdlo hdhi hM hq').1
  exact ⟨lt_of_le_of_ne (hTle i).1 (hside false), lt_of_le_of_ne (hTle i).2 (hside true)⟩

private lemma int_mem_inter_of_boxIoo_inter {T S : GenIntRect 2}
    (h : (Box.Ioo (intRectCube T) ∩ Box.Ioo (intRectCube S)).Nonempty) :
    (T.toSet ∩ S.toSet).Nonempty := by
  rcases h with ⟨y, hyT, hyS⟩
  have hcoord : ∀ i : Fin 2, ∃ k : ℤ,
      T.lower i ≤ k ∧ k ≤ T.upper i ∧ S.lower i ≤ k ∧ k ≤ S.upper i := fun i ↦ by
    have hT := mem_boxIoo_iff.mp hyT i; have hS := mem_boxIoo_iff.mp hyS i
    simp only [intRectCube_lower, intRectCube_upper] at hT hS
    exact exists_int_mem_Icc_of_real_mem ⟨hT.1.le, hT.2.le⟩ hS (T.le i)
  choose q hq using hcoord
  exact ⟨q, fun i ↦ ⟨(hq i).1, (hq i).2.1⟩, fun i ↦ ⟨(hq i).2.2.1, (hq i).2.2.2⟩⟩

private lemma exists_initial_maxTop_isIntVms3 {Q : Set (GenIntRect 3)}
    (hminQ : IsMinimalRegulatedInt Q) (hnr : NoBoundaryRay3 Q) :
    ∃ (d₁ d₂ : ℤ) (S : GenIntRect 2), IsMaxTopIntVms3 Q d₁ d₂ S := by
  have hQ := isIntRectPartition_of_min hminQ
  obtain ⟨A₀, hA₀Q, _⟩ := (isIntRectPartition_def Q ▸ hQ).1 0
  let d₀ : ℤ := A₀.upper 2
  let S₀ : GenIntRect 2 := ⟨fun i ↦ A₀.lower i.castSucc, fun i ↦ A₀.upper i.castSucc,
    fun i ↦ A₀.le i.castSucc⟩
  obtain ⟨M, hMpos, hMS₀, htrap⟩ := exists_horizontal_trap_bound hnr S₀ d₀
  let R_Z : GenIntRect 3 := ⟨![-M, -M, A₀.lower 2], ![M, M, d₀ + 1], fun i ↦ by
    fin_cases i
    · dsimp; omega
    · dsimp; omega
    · exact (A₀.le 2).trans (by dsimp [d₀]; omega)⟩
  obtain ⟨P_R, hset, hminR⟩ := exists_restrict_minimal hminQ R_Z
  have hpart := (isMinimalLocallyRegulated_def _ _ ▸ hminR).1
  have hA₀sub : Box.Icc (intRectCube A₀) ⊆ Box.Icc (intRectCube R_Z) :=
    Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr ⟨fun i ↦ by
      rw [intRectCube_lower, intRectCube_lower]
      have : R_Z.lower i ≤ A₀.lower i := by
        fin_cases i
        · exact (hMS₀ 0).1.le
        · exact (hMS₀ 1).1.le
        · exact le_rfl
      linarith [real_le_of_int this], fun i ↦ by
      rw [intRectCube_upper, intRectCube_upper]
      have : A₀.upper i ≤ R_Z.upper i := by
        fin_cases i
        · exact (hMS₀ 0).2.le
        · exact (hMS₀ 1).2.le
        · simp [R_Z, d₀]
      linarith [real_le_of_int this]⟩)
  have hA₀mem : intRectCube A₀ ∈ P_R := by
    have : intRectCube A₀ ∈ (P_R : Set (Box (Fin 3))) :=
      hset.symm ▸ mem_restrictSet_iff.mpr ⟨intRectCube A₀,
        inducedRealPartition_def Q ▸ ⟨A₀, hA₀Q, rfl⟩, (Set.inter_eq_left.mpr hA₀sub).symm⟩
    exact this
  have hloR2 : (intRectCube R_Z).lower 2 < (d₀ : ℝ) + 1 / 2 := by
    rw [intRectCube_lower]; simp only [R_Z, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linarith [real_le_of_int (A₀.le 2)]
  have hlev : IsLevel3 (intRectCube R_Z) P_R ((d₀ : ℝ) + 1 / 2) := by
    rw [isLevel3_def]
    refine ⟨hloR2, ?_, intRectCube A₀, hA₀mem, by simp [intRectCube_upper, d₀]⟩
    rw [intRectCube_upper]; simp only [R_Z, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    push_cast; linarith
  let p₀ : Fin 2 → ℤ := fun i ↦ A₀.lower i.castSucc
  have hp₀S₀ : p₀ ∈ S₀.toFinset := GenIntRect.mem_toFinset.mpr fun i ↦ ⟨le_rfl, A₀.le i.castSucc⟩
  let y₀ : Fin 2 → ℝ := fun i ↦ (p₀ i : ℝ)
  have hy₀B : y₀ ∈ Box.Ioo ((intRectCube A₀).face 2) := mem_boxIoo_iff.mpr fun i ↦ by
    rw [box_face2_lower, box_face2_upper, intRectCube_lower, intRectCube_upper]
    constructor <;> linarith [real_le_of_int (A₀.le i.castSucc)]
  have hy₀int : y₀ ∈ interior (levelUnion3 P_R ((d₀ : ℝ) + 1 / 2)) :=
    interior_maximal (fun z hz ↦ by
      rw [levelUnion3_def]
      exact Set.mem_biUnion (mem_levelBelow3_iff.mpr ⟨hA₀mem, by simp [intRectCube_upper, d₀]⟩)
        (Box.Ioo_subset_Icc _ hz)) (isOpen_boxIoo _) hy₀B
  let C := closure (connectedComponentIn (interior (levelUnion3 P_R ((d₀ : ℝ) + 1 / 2))) y₀)
  have hCM : IsMaximalSurface3 (intRectCube R_Z) P_R ((d₀ : ℝ) + 1 / 2) C :=
    (isMaximalSurface3_iff_connectedComponent _ _ _ C).mpr ⟨hlev, y₀, hy₀int, rfl⟩
  obtain ⟨N, hNC⟩ := isBox_of_isMaximalSurface3 hminR hCM
  rw [hNC] at hCM
  obtain ⟨S, rfl⟩ := maximalSurface3_eq_intRectCube hset hCM
  have hp₀S : p₀ ∈ S.toSet :=
    mem_toSet_of_mem_boxIcc_intRectCube (hNC ▸ subset_closure (mem_connectedComponentIn hy₀int))
  have hSstrict := trapped_maximalSurface3_strict_bounds hQ (M := M) (R_Z := R_Z)
    (fun i ↦ by fin_cases i <;> simp [R_Z]) (A₀.le 2) (by simp [R_Z, d₀]) hset hpart hCM hp₀S
    (htrap p₀ hp₀S₀)
  obtain ⟨_, d₂r, _, hd₁rlt, hd₂rgt, hd₂rle, hvmr⟩ :=
    exists_isVirtualMaximalSurface3_of_isMaximalSurface3 hminR hCM
  have hvmr' : IsVirtualMaximalSurface3 (intRectCube R_Z) P_R ((d₀ : ℝ) + 1 / 2) d₂r
      (intRectCube S) := by
    obtain ⟨_, _, _, hsub, hwall⟩ := isVirtualMaximalSurface3_def _ _ _ _ _ ▸ hvmr
    rw [isVirtualMaximalSurface3_def]
    exact ⟨hloR2.le, hd₂rgt, hd₂rle, hsub,
      fun y hy z hz ↦ hwall y hy z ⟨hd₁rlt.le.trans hz.1, hz.2⟩⟩
  have hvmd : IsIntVms3 Q d₀ (d₀ + 1) S := isIntVms3_of_isVirtualMaximalSurface3 hQ hset hpart
    hvmr' (by omega) (by push_cast; linarith) (by simp [R_Z, d₀]; have := A₀.le 2; omega)
    (by simp [R_Z, d₀]) hSstrict
  obtain ⟨d₂, _, hmax⟩ := exists_maxTop_of_isIntVms3 hnr hvmd
  exact ⟨d₀, d₂, S, hmax⟩

private lemma exists_next_maxTop_isIntVms3 {Q : Set (GenIntRect 3)}
    (hminQ : IsMinimalRegulatedInt Q) (hnr : NoBoundaryRay3 Q)
    {d₁ d₂ : ℤ} {S₁ : GenIntRect 2} (hmax : IsMaxTopIntVms3 Q d₁ d₂ S₁) :
    ∃ (d₃ : ℤ) (S₂ : GenIntRect 2),
      d₂ < d₃ ∧ IsMaxTopIntVms3 Q d₂ d₃ S₂ ∧ S₁.toSet ⊂ S₂.toSet ∧
      ∀ u v : ℤ, ![u, v] ∈ S₂.toSet \ S₁.toSet →
        ∃ T : GenIntRect 2, ![u, v] ∈ T.toSet ∧ (T.toSet ∩ S₁.toSet).Nonempty ∧
          ∀ a b : ℤ, ![a, b] ∈ T.toSet →
            ![a, b, d₂ + 1] ∈ intPartBoundaryDir (-stdBasisVec 3 2) Q := by
  have hQ := isIntRectPartition_of_min hminQ
  have hmax' := isMaxTopIntVms3_def _ _ _ _ ▸ hmax
  have hd₁₂ : d₁ < d₂ := (isIntVms3_def _ _ _ _ ▸ hmax'.1).1
  obtain ⟨M, hMpos, hMS₁, htrap⟩ := exists_horizontal_trap_bound hnr S₁ d₂
  let R_Z : GenIntRect 3 := ⟨![-M, -M, d₁ + 1], ![M, M, d₂ + 1], fun i ↦ by
    fin_cases i
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega⟩
  obtain ⟨P_R, hset, hminR⟩ := exists_restrict_minimal hminQ R_Z
  have hpart := (isMinimalLocallyRegulated_def _ _ ▸ hminR).1
  have hS₁strict : ∀ i : Fin 2, R_Z.lower i.castSucc < S₁.lower i ∧
      S₁.upper i < R_Z.upper i.castSucc := fun i ↦ by fin_cases i <;> simp [R_Z, hMS₁]
  have hvm₁ : IsVirtualMaximalSurface3 (intRectCube R_Z) P_R ((d₁ : ℝ) + 1 / 2) ((d₂ : ℝ) + 1 / 2)
      (intRectCube S₁) :=
    isVirtualMaximalSurface3_of_isIntVms3 hQ hset hpart hmax'.1 (by simp [R_Z]) (by simp [R_Z])
      (fun i ↦ ⟨(hS₁strict i).1.le, (hS₁strict i).2.le⟩)
  have hmax₁ : ∀ d' > (d₂ : ℝ) + 1 / 2,
      ¬ IsVirtualMaximalSurface3 (intRectCube R_Z) P_R ((d₁ : ℝ) + 1 / 2) d' (intRectCube S₁) :=
    fun d' hd' hvm' ↦ hmax'.2 (isIntVms3_of_isVirtualMaximalSurface3 hQ hset hpart hvm'
      (by linarith) (by push_cast; linarith) (by simp [R_Z]) (by simp [R_Z]) hS₁strict)
  obtain ⟨d₃r, M₂, hd₃rgt, _, hvm₂, hss, hcov, hcont⟩ :=
    exists_next_virtualMaximalSurface3 hminR
      (by rw [intRectCube_lower]; simp only [R_Z, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; push_cast; linarith)
      (by linarith [real_lt_of_int hd₁₂])
      (by rw [intRectCube_upper]; simp only [R_Z, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; push_cast; linarith)
      hvm₁ hmax₁
  have hN_trap : ∀ N : Box (Fin 2),
      IsMaximalSurface3 (intRectCube R_Z) P_R ((d₂ : ℝ) + 1 / 2) (Box.Icc N) →
      (Box.Ioo N ∩ Box.Ioo (intRectCube S₁)).Nonempty →
      ∃ T : GenIntRect 2, N = intRectCube T ∧
        (∀ i : Fin 2, R_Z.lower i.castSucc < T.lower i ∧ T.upper i < R_Z.upper i.castSucc) := by
    intro N hN hmeet
    obtain ⟨T, rfl⟩ := maximalSurface3_eq_intRectCube hset hN
    obtain ⟨p, hpT, hpS₁⟩ := int_mem_inter_of_boxIoo_inter hmeet
    exact ⟨T, rfl, trapped_maximalSurface3_strict_bounds hQ (M := M) (R_Z := R_Z)
      (fun i ↦ by fin_cases i <;> simp [R_Z]) (by simp [R_Z]; linarith) (by simp [R_Z])
      hset hpart hN hpT (htrap p (GenIntRect.mem_toFinset.mpr hpS₁))⟩
  have hM₂side : ∀ (i : Fin 2) (b : Bool), ∃ k : ℤ,
      (if b then M₂.upper i = (k : ℝ) + 1 / 2 ∧ k < R_Z.upper i.castSucc
       else M₂.lower i = (k : ℝ) - 1 / 2 ∧ R_Z.lower i.castSucc < k) := by
    intro i b
    have hle := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hss.1)
    let a : Fin 2 → ℝ := fun c ↦
      if c = i then (if b then M₂.upper i else M₂.lower i) else (M₂.lower c + M₂.upper c) / 2
    have haM₂ : a ∈ Box.Icc M₂ := mem_boxIcc_iff.mpr fun c ↦ by
      by_cases hci : c = i
      · subst hci; cases b <;> simp [a, (M₂.lower_lt_upper c).le]
      · simp only [a, hci, ↓reduceIte]; have := M₂.lower_lt_upper c; constructor <;> linarith
    cases b
    · rcases eq_or_lt_of_le (hle.1 i) with hEq | hlt
      · exact ⟨S₁.lower i, by rw [hEq, intRectCube_lower], (hS₁strict i).1⟩
      · have haNot : a ∉ Box.Icc (intRectCube S₁) := fun h ↦ by
          have := (mem_boxIcc_iff.mp h i).1
          simp only [a, Bool.false_eq_true, ↓reduceIte] at this; linarith
        obtain ⟨N, hN, haN, hmeet⟩ := hcov a ⟨haM₂, haNot⟩
        obtain ⟨T, rfl, hTstr⟩ := hN_trap N hN hmeet
        have h1 := (Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr (hcont _ hN hmeet))).1 i
        have h2 := (mem_boxIcc_iff.mp haN i).1
        simp only [a, Bool.false_eq_true, ↓reduceIte] at h2
        exact ⟨T.lower i, by rw [le_antisymm h1 h2, intRectCube_lower], (hTstr i).1⟩
    · rcases eq_or_lt_of_le (hle.2 i) with hEq | hlt
      · exact ⟨S₁.upper i, by rw [← hEq, intRectCube_upper], (hS₁strict i).2⟩
      · have haNot : a ∉ Box.Icc (intRectCube S₁) := fun h ↦ by
          have := (mem_boxIcc_iff.mp h i).2; simp only [a, ↓reduceIte] at this; linarith
        obtain ⟨N, hN, haN, hmeet⟩ := hcov a ⟨haM₂, haNot⟩
        obtain ⟨T, rfl, hTstr⟩ := hN_trap N hN hmeet
        have h1 := (Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr (hcont _ hN hmeet))).2 i
        have h2 := (mem_boxIcc_iff.mp haN i).2; simp only [a, ↓reduceIte] at h2
        exact ⟨T.upper i, by rw [le_antisymm h2 h1, intRectCube_upper], (hTstr i).2⟩
  choose lo₂ hlo₂ using fun i ↦ hM₂side i false
  choose up₂ hup₂ using fun i ↦ hM₂side i true
  have hle₂ : ∀ i : Fin 2, lo₂ i ≤ up₂ i := fun i ↦ by
    have hlt := M₂.lower_lt_upper i; rw [(hlo₂ i).1, (hup₂ i).1] at hlt
    have : lo₂ i < up₂ i + 1 := int_lt_of_real (by push_cast; linarith)
    omega
  let S₂ : GenIntRect 2 := ⟨lo₂, up₂, hle₂⟩
  have hM₂eq : M₂ = intRectCube S₂ :=
    box_eq_of_bounds (fun i ↦ by rw [(hlo₂ i).1, intRectCube_lower])
      (fun i ↦ by rw [(hup₂ i).1, intRectCube_upper])
  subst hM₂eq
  have hS₁₂ : S₁.toSet ⊂ S₂.toSet := by
    have hsub : S₁.toSet ⊆ S₂.toSet := fun p hp ↦
      mem_toSet_of_mem_boxIcc_intRectCube (hss.1 (Box.Ioo_subset_Icc _
        (mem_boxIoo_intRectCube_of_mem_toSet hp)))
    refine ⟨hsub, fun hrev ↦ hss.2 (Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr ⟨fun i ↦ ?_,
      fun i ↦ ?_⟩))⟩
    · rw [intRectCube_lower, intRectCube_lower]
      linarith [real_le_of_int ((hrev fun k ↦ ⟨le_rfl, S₂.le k⟩) i).1]
    · rw [intRectCube_upper, intRectCube_upper]
      linarith [real_le_of_int ((hrev fun k ↦ ⟨S₂.le k, le_rfl⟩) i).2]
  have hvmd : IsIntVms3 Q d₂ (d₂ + 1) S₂ :=
    isIntVms3_of_isVirtualMaximalSurface3 hQ hset hpart hvm₂ (by omega)
      (by push_cast; linarith) (by simp [R_Z]; linarith) (by simp [R_Z])
      (fun i ↦ ⟨(hlo₂ i).2, (hup₂ i).2⟩)
  obtain ⟨d₃, _, hmax₃⟩ := exists_maxTop_of_isIntVms3 hnr hvmd
  refine ⟨d₃, S₂, by omega, hmax₃, hS₁₂, fun u v huv ↦ ?_⟩
  let a : Fin 2 → ℝ := fun i ↦ ((![u, v] : Fin 2 → ℤ) i : ℝ)
  have haS₂ : a ∈ Box.Icc (intRectCube S₂) :=
    Box.Ioo_subset_Icc _ (mem_boxIoo_intRectCube_of_mem_toSet huv.1)
  have haNotS₁ : a ∉ Box.Icc (intRectCube S₁) := fun h ↦
    huv.2 (mem_toSet_of_mem_boxIcc_intRectCube h)
  obtain ⟨N, hN, haN, hmeet⟩ := hcov a ⟨haS₂, haNotS₁⟩
  obtain ⟨T, rfl, _⟩ := hN_trap N hN hmeet
  exact ⟨T, mem_toSet_of_mem_boxIcc_intRectCube haN, int_mem_inter_of_boxIoo_inter hmeet,
    fun a' b' hab' ↦ (maximalSurface3_mem_boundary_z hQ hset hpart
      (by simp [R_Z]; linarith) (by simp [R_Z]) hN hab').2⟩

private structure VmsChain3 (Q : Set (GenIntRect 3)) where
  dLo : ℕ → ℤ
  dHi : ℕ → ℤ
  rect : ℕ → GenIntRect 2
  isMax : ∀ n, IsMaxTopIntVms3 Q (dLo n) (dHi n) (rect n)
  dLo_succ : ∀ n, dLo (n + 1) = dHi n
  dHi_lt : ∀ n, dHi n < dHi (n + 1)
  strict_sub : ∀ n, (rect n).toSet ⊂ (rect (n + 1)).toSet
  cover : ∀ n u v, ![u, v] ∈ (rect (n + 1)).toSet \ (rect n).toSet →
    ∃ T : GenIntRect 2, ![u, v] ∈ T.toSet ∧ (T.toSet ∩ (rect n).toSet).Nonempty ∧
      ∀ a b : ℤ, ![a, b] ∈ T.toSet → ![a, b, dHi n + 1] ∈ intPartBoundaryDir (-stdBasisVec 3 2) Q

private lemma exists_vmsChain3 {Q : Set (GenIntRect 3)} (hminQ : IsMinimalRegulatedInt Q)
    (hnr : NoBoundaryRay3 Q) {d₁ d₂ : ℤ} {S₀ : GenIntRect 2}
    (hmax₀ : IsMaxTopIntVms3 Q d₁ d₂ S₀) :
    ∃ ch : VmsChain3 Q, ch.dLo 0 = d₁ ∧ ch.dHi 0 = d₂ ∧ ch.rect 0 = S₀ := by
  classical
  let Step := { τ : ℤ × ℤ × GenIntRect 2 // IsMaxTopIntVms3 Q τ.1 τ.2.1 τ.2.2 }
  let nextStep : Step → Step := fun s ↦
    let h := exists_next_maxTop_isIntVms3 hminQ hnr s.2
    ⟨(s.1.2.1, h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.2.1⟩
  let seq : ℕ → Step := Nat.rec ⟨(d₁, d₂, S₀), hmax₀⟩ fun _ s ↦ nextStep s
  refine ⟨⟨fun n ↦ (seq n).1.1, fun n ↦ (seq n).1.2.1, fun n ↦ (seq n).1.2.2,
    fun n ↦ (seq n).2, fun _ ↦ rfl, fun n ↦ ?_, fun n ↦ ?_, fun n u v huv ↦ ?_⟩, rfl, rfl, rfl⟩
  · exact (exists_next_maxTop_isIntVms3 hminQ hnr (seq n).2).choose_spec.choose_spec.1
  · exact (exists_next_maxTop_isIntVms3 hminQ hnr (seq n).2).choose_spec.choose_spec.2.2.1
  · exact (exists_next_maxTop_isIntVms3 hminQ hnr (seq n).2).choose_spec.choose_spec.2.2.2 u v huv

private lemma vmsChain3_dHi_add_le {Q : Set (GenIntRect 3)} (ch : VmsChain3 Q) (n k : ℕ) :
    ch.dHi n + (k : ℤ) ≤ ch.dHi (n + k) := by
  induction k with
  | zero => simp
  | succ k ih => have := ch.dHi_lt (n + k); rw [← Nat.add_assoc]; omega

private lemma vmsChain3_dHi_mono {Q : Set (GenIntRect 3)} (ch : VmsChain3 Q) {m n : ℕ}
    (hmn : m ≤ n) : ch.dHi m ≤ ch.dHi n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have := vmsChain3_dHi_add_le ch m k; omega

private lemma vmsChain3_rect_mono {Q : Set (GenIntRect 3)} (ch : VmsChain3 Q) {m n : ℕ}
    (hmn : m ≤ n) : (ch.rect m).toSet ⊆ (ch.rect n).toSet := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih => rw [← Nat.add_assoc]; exact ih.trans (ch.strict_sub (m + k)).1

private lemma vmsChain3_bounds_mono {Q : Set (GenIntRect 3)} (ch : VmsChain3 Q) {m n : ℕ}
    (hmn : m ≤ n) (i : Fin 2) :
    (ch.rect n).lower i ≤ (ch.rect m).lower i ∧ (ch.rect m).upper i ≤ (ch.rect n).upper i := by
  have hsub := vmsChain3_rect_mono ch hmn
  exact ⟨(hsub (fun k ↦ ⟨le_rfl, (ch.rect m).le k⟩) i).1,
    (hsub (fun k ↦ ⟨(ch.rect m).le k, le_rfl⟩) i).2⟩

private lemma exists_large_maxTop_isIntVms3 {Q : Set (GenIntRect 3)}
    (hminQ : IsMinimalRegulatedInt Q) (hnr : NoBoundaryRay3 Q) (D : ℤ) :
    ∃ (d₁ d₂ : ℤ) (S : GenIntRect 2), IsMaxTopIntVms3 Q d₁ d₂ S ∧
      D ≤ S.upper 0 - S.lower 0 ∧ D ≤ S.upper 1 - S.lower 1 := by
  classical
  obtain ⟨d₁₀, d₂₀, S₀, hmax₀⟩ := exists_initial_maxTop_isIntVms3 hminQ hnr
  obtain ⟨ch, _, _, _⟩ := exists_vmsChain3 hminQ hnr hmax₀
  have hunb : ∀ i : Fin 2, ∀ B : ℤ, ∃ n : ℕ, B ≤ (ch.rect n).upper i := by
    intro i B
    by_contra hnot; push Not at hnot
    have hbdd : ∃ N : ℕ, ∀ n ≥ N, (ch.rect n).upper i = (ch.rect N).upper i := by
      have hex : ∃ k : ℕ, ∀ n : ℕ, (ch.rect n).upper i ≤ (ch.rect 0).upper i + (k : ℤ) :=
        ⟨(B - (ch.rect 0).upper i).toNat, fun n ↦ by have := hnot n; omega⟩
      have hk₀ := Nat.find_spec hex
      have hhit : ∃ N : ℕ, (ch.rect N).upper i = (ch.rect 0).upper i + (Nat.find hex : ℤ) := by
        by_cases hk0 : Nat.find hex = 0
        · exact ⟨0, by simp [hk0]⟩
        · have hmin := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)
          push Not at hmin; obtain ⟨N, hN⟩ := hmin
          exact ⟨N, by have := hk₀ N; omega⟩
      obtain ⟨N, hN⟩ := hhit
      exact ⟨N, fun n hn ↦ le_antisymm ((hk₀ n).trans hN.symm.le)
        (hN ▸ (vmsChain3_bounds_mono ch hn i).2)⟩
    obtain ⟨N, hN⟩ := hbdd
    have hfind_z : ∀ z : ℤ, ch.dHi N < z → ∃ n ≥ N, ch.dLo (n + 1) < z ∧ z ≤ ch.dHi (n + 1) := by
      intro z hz
      have hex : ∃ m : ℕ, z ≤ ch.dHi (N + m) :=
        ⟨(z - ch.dHi N).toNat, by have := vmsChain3_dHi_add_le ch N (z - ch.dHi N).toNat; omega⟩
      have hm_pos : 0 < Nat.find hex := by
        by_contra h0; push Not at h0
        have hspec := Nat.find_spec hex
        rw [Nat.eq_zero_of_le_zero h0, add_zero] at hspec; omega
      refine ⟨N + (Nat.find hex - 1), by omega, ?_, ?_⟩
      · rw [ch.dLo_succ]
        have hlt := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos); push Not at hlt; exact hlt
      · rw [show N + (Nat.find hex - 1) + 1 = N + Nat.find hex by omega]; exact Nat.find_spec hex
    let p_side : Fin 2 → ℤ := fun c ↦ if c = i then (ch.rect N).upper i else (ch.rect N).lower c
    obtain ⟨k, hk⟩ := hnr ![p_side 0, p_side 1, ch.dHi N + 1] (stdBasisVec 3 2)
      (Combinatorics.Grid.stdBasisVec_ne_zero 2) (stdBasisVec 3 i.castSucc)
      (stdBasisVec_mem_stdGen i.castSucc)
    obtain ⟨n, hn, hz1, hz2⟩ := hfind_z (ch.dHi N + 1 + (k : ℤ)) (by omega)
    have hvec : ![p_side 0, p_side 1, ch.dHi N + 1] + (k : ℤ) • stdBasisVec 3 2 =
        ![p_side 0, p_side 1, ch.dHi N + 1 + (k : ℤ)] := by
      ext c; fin_cases c <;> simp [Combinatorics.Grid.stdBasisVec_apply, add_assoc]
    rw [hvec] at hk
    have hp_in : p_side ∈ (ch.rect (n + 1)).toSet := fun c ↦ by
      have hb := vmsChain3_bounds_mono ch (show N ≤ n + 1 by omega) c
      by_cases hci : c = i
      · subst hci; simp only [p_side, ↓reduceIte]; exact ⟨hb.1.trans ((ch.rect N).le c), hb.2⟩
      · simp only [p_side, hci, ↓reduceIte]; exact ⟨hb.1, ((ch.rect N).le c).trans hb.2⟩
    have hside : p_side i = (ch.rect (n + 1)).upper i := by
      simp only [p_side, ↓reduceIte]; exact (hN (n + 1) (by omega)).symm
    have hmem := isIntVms3_mem_side (isMaxTopIntVms3_def _ _ _ _ ▸ ch.isMax (n + 1)).1
      hz1 hz2 i true hp_in hside
    rw [signedBasis3_def] at hmem
    exact hk hmem
  obtain ⟨n₀, hn₀⟩ := hunb 0 ((ch.rect 0).lower 0 + D)
  obtain ⟨n₁, hn₁⟩ := hunb 1 ((ch.rect 0).lower 1 + D)
  have hlo0 := (vmsChain3_bounds_mono ch (Nat.zero_le (max n₀ n₁)) 0).1
  have hlo1 := (vmsChain3_bounds_mono ch (Nat.zero_le (max n₀ n₁)) 1).1
  have hhi0 := hn₀.trans (vmsChain3_bounds_mono ch (le_max_left n₀ n₁) 0).2
  have hhi1 := hn₁.trans (vmsChain3_bounds_mono ch (le_max_right n₀ n₁) 1).2
  exact ⟨ch.dLo (max n₀ n₁), ch.dHi (max n₀ n₁), ch.rect (max n₀ n₁), ch.isMax (max n₀ n₁),
    by omega, by omega⟩

end UpwardChain

/-! ### 2. Main Nonexistence Theorem in Dimension 3 (Section 8.2) -/

section NonexistenceDim3

private lemma filledStar_contradicts_segment {Q : Set (GenIntRect 3)} (hQ : IsIntRectPartition Q)
    {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hstar : ∀ c ∈ faceCenters3D s m,
      ∀ u ∈ stdGen 3, ∀ v ∈ stdGen 3, v ≠ u → v ≠ -u →
      ∀ w ∈ stdGen 3, w ≠ u → w ≠ -u → w ≠ v → w ≠ -v →
        ∃ a : ℤ, -(s : ℤ) ≤ a ∧ a ≤ (s : ℤ) ∧
          c + a • w ∈ intPartBoundaryDirDiff u v Q)
    (i_face : Fin 3) (b_sign : Bool) (i_par i_orth : Fin 3)
    (hpar : i_par ≠ i_face) (horth : i_orth ≠ i_face) (hpar_orth : i_orth ≠ i_par)
    {z₀ a b : ℤ}
    (hz₀ : z₀ ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m))
    (ha : a ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m))
    (hb : b ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m))
    (hlen : tileD s ≤ b - a)
    {u v : Fin 3 → ℤ} (hu : u ∈ stdGen 3) (hv : v ∈ stdGen 3)
    (hvu : v ≠ u) (hvnu : v ≠ -u)
    (hwu : stdBasisVec 3 i_par ≠ u) (hwnu : stdBasisVec 3 i_par ≠ -u)
    (hwv : stdBasisVec 3 i_par ≠ v) (hwnv : stdBasisVec 3 i_par ≠ -v)
    (hseg : ∀ p : Fin 3 → ℤ,
      p i_face = (if b_sign then tiledHalfLen s m else -tiledHalfLen s m) →
      p i_orth = z₀ → a ≤ p i_par → p i_par ≤ b → p ∈ intPartBoundaryDir v Q) : False := by
  obtain ⟨c, hc, hc_face, hc_orth, hc_lo, hc_hi⟩ := exists_faceCenter3D_on_segment hs hm
    i_face b_sign i_par i_orth hpar horth hpar_orth hz₀ ha hb hlen
  obtain ⟨α, hαlo, hαhi, hdiff⟩ := hstar c hc u hu v hv hvu hvnu (stdBasisVec 3 i_par)
    (stdBasisVec_mem_stdGen i_par) hwu hwnu hwv hwnv
  have hp_bd : c + α • stdBasisVec 3 i_par ∈ intPartBoundaryDir v Q := by
    refine hseg _ ?_ ?_ ?_ ?_
    · simp [Combinatorics.Grid.stdBasisVec_apply, hpar.symm, hc_face]
    · simp [Combinatorics.Grid.stdBasisVec_apply, hpar_orth, hc_orth]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Combinatorics.Grid.stdBasisVec_self,
        mul_one]; omega
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Combinatorics.Grid.stdBasisVec_self,
        mul_one]; omega
  rcases mem_intPartBoundaryDirDiff_iff.mp hdiff with ⟨A, hAQ, h1, _, h2⟩
  exact Set.disjoint_left.mp (intPartBoundaryDir_disjoint_intPartInteriorDir hQ v) hp_bd
    (mem_intPartInteriorDir_iff.mpr ⟨A, hAQ, h1, h2⟩)

private lemma stdGen_ne_pm_of_coord_ne {i j : Fin 3} (hij : i ≠ j) :
    stdBasisVec 3 i ≠ stdBasisVec 3 j ∧ stdBasisVec 3 i ≠ -stdBasisVec 3 j ∧
    -stdBasisVec 3 i ≠ stdBasisVec 3 j ∧ -stdBasisVec 3 i ≠ -stdBasisVec 3 j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have hi := congr_fun h i; simp [Combinatorics.Grid.stdBasisVec_apply, hij] at hi

private lemma case2_vertical_exit {Q : Set (GenIntRect 3)} (hQ : IsIntRectPartition Q)
    {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hstar : ∀ c ∈ faceCenters3D s m,
      ∀ u ∈ stdGen 3, ∀ v ∈ stdGen 3, v ≠ u → v ≠ -u →
      ∀ w ∈ stdGen 3, w ≠ u → w ≠ -u → w ≠ v → w ≠ -v →
        ∃ a : ℤ, -(s : ℤ) ≤ a ∧ a ≤ (s : ℤ) ∧
          c + a • w ∈ intPartBoundaryDirDiff u v Q)
    (ch : VmsChain3 Q) (k : ℕ)
    (hk_in : ∀ i : Fin 2, -tiledHalfLen s m ≤ (ch.rect k).lower i ∧
      (ch.rect k).upper i ≤ tiledHalfLen s m)
    (hz_in : ch.dHi k + 1 ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m))
    (hk_len : ∀ i : Fin 2, tileD s ≤ (ch.rect k).upper i - (ch.rect k).lower i)
    (i_face : Fin 2) (b_sign : Bool)
    (hexit : if b_sign then tiledHalfLen s m < (ch.rect (k + 1)).upper i_face
      else (ch.rect (k + 1)).lower i_face < -tiledHalfLen s m) : False := by
  let i_par : Fin 2 := if i_face = 0 then 1 else 0
  have hne_fp : i_par.castSucc ≠ i_face.castSucc := by fin_cases i_face <;> decide
  have hne_f2 : (2 : Fin 3) ≠ i_face.castSucc := by fin_cases i_face <;> decide
  have hne_p2 : (2 : Fin 3) ≠ i_par.castSucc := by fin_cases i_face <;> decide
  have hf2 := stdGen_ne_pm_of_coord_ne hne_f2.symm
  have hpf := stdGen_ne_pm_of_coord_ne hne_fp
  have hp2 := stdGen_ne_pm_of_coord_ne hne_p2.symm
  have ⟨hml, hmu⟩ := vmsChain3_bounds_mono ch (Nat.le_add_right k 1) i_face
  have hmono_p := vmsChain3_bounds_mono ch (Nat.le_add_right k 1) i_par
  have ⟨hkl, hku⟩ := hk_in i_face; have hkin_p := hk_in i_par
  refine filledStar_contradicts_segment hQ hs hm hstar i_face.castSucc b_sign i_par.castSucc 2
    hne_fp hne_f2 hne_p2 hz_in
    ⟨hkin_p.1, ((ch.rect k).le i_par).trans hkin_p.2⟩
    ⟨hkin_p.1.trans ((ch.rect k).le i_par), hkin_p.2⟩ (hk_len i_par)
    (stdBasisVec_mem_stdGen i_face.castSucc) (neg_stdBasisVec_mem_stdGen 2)
    hf2.2.1.symm hf2.2.2.2.symm hpf.1 hpf.2.1 hp2.2.1 (by rw [neg_neg]; exact hp2.1)
    fun p hp_f hp_2 hlo hhi ↦ ?_
  let q_out : Fin 2 → ℤ := fun c ↦
    if c = i_face then (if b_sign then tiledHalfLen s m + 1 else -tiledHalfLen s m - 1)
    else p c.castSucc
  have hq_mem : ![q_out 0, q_out 1] ∈ (ch.rect (k + 1)).toSet \ (ch.rect k).toSet := by
    refine ⟨fun c ↦ ?_, fun hmem ↦ ?_⟩
    · have hEq : (![q_out 0, q_out 1] : Fin 2 → ℤ) c = q_out c := by fin_cases c <;> rfl
      rw [hEq]
      by_cases hcf : c = i_face
      · subst hcf; cases b_sign <;> simp only [q_out, ↓reduceIte, Bool.false_eq_true] at hexit ⊢
        · exact ⟨by omega, by have := (ch.rect k).le c; omega⟩
        · exact ⟨by have := (ch.rect k).le c; omega, by omega⟩
      · have hcp : c = i_par := by fin_cases i_face <;> fin_cases c <;> simp_all [i_par]
        subst hcp; simp only [q_out, hcf, ↓reduceIte]
        exact ⟨hmono_p.1.trans hlo, hhi.trans hmono_p.2⟩
    · have hf := hmem i_face
      have hEq : (![q_out 0, q_out 1] : Fin 2 → ℤ) i_face = q_out i_face := by
        fin_cases i_face <;> rfl
      rw [hEq] at hf; cases b_sign <;> simp only [q_out, ↓reduceIte, Bool.false_eq_true] at hf <;>
        omega
  obtain ⟨T, hTq, ⟨w, hwT, hwk⟩, hTbd⟩ := ch.cover k (q_out 0) (q_out 1) hq_mem
  let q_face : Fin 2 → ℤ := fun c ↦
    if c = i_face then (if b_sign then tiledHalfLen s m else -tiledHalfLen s m) else p c.castSucc
  have hqfT : ![q_face 0, q_face 1] ∈ T.toSet := fun c ↦ by
    have hEq : (![q_face 0, q_face 1] : Fin 2 → ℤ) c = q_face c := by fin_cases c <;> rfl
    have hEq' : (![q_out 0, q_out 1] : Fin 2 → ℤ) c = q_out c := by fin_cases c <;> rfl
    have hTc := hTq c; rw [hEq'] at hTc; rw [hEq]
    by_cases hcf : c = i_face
    · subst hcf; have hw1 := hwT c; have hw2 := hwk c
      cases b_sign <;> simp only [q_face, q_out, ↓reduceIte, Bool.false_eq_true] at hTc ⊢ <;> omega
    · simpa [q_face, q_out, hcf] using hTc
  have hpeq : p = ![q_face 0, q_face 1, ch.dHi k + 1] := by
    ext j
    fin_cases i_face <;> cases b_sign <;> fin_cases j <;> simp [q_face, hp_2] <;>
      simpa using hp_f
  rw [hpeq]
  exact hTbd (q_face 0) (q_face 1) hqfT

/-- Section 8.2 / Theorem `\label{thm:hrp}` in dimension $3$: the Bernoulli free part
$F(2^{\mathbb{Z}^3})$ admits no Borel nondegenerate minimal regulated partition. -/
theorem no_borel_nondegenerate_minimal_regulated_dim3 :
    ¬ ∃ P : Set (Set (FreeSpace 3)),
      IsBorelRegulatedPartition 3 P ∧
      IsNondegenerateActionPartition 3 P ∧
      IsMinimalActionPartition 3 P := by
  classical
  rintro ⟨P, hP, hnd, hmin⟩
  have hact : IsActionRegulatedPartition 3 P := (isBorelRegulatedPartition_def 3 P ▸ hP).1
  obtain ⟨s, p₀, hs1, hp₀dom, hp₀forces⟩ := exists_cond_filledStar_dim3 hP hnd
  let Idx := { τ : ℤ × ℤ × GenIntRect 2 //
    tileD s ≤ τ.2.2.upper 0 - τ.2.2.lower 0 ∧ tileD s ≤ τ.2.2.upper 1 - τ.2.2.lower 1 }
  have : Countable (GenIntRect 2) := countable_genIntRect 2
  have : Countable Idx := Subtype.countable
  let A_vms : Idx → Set (FreeSpace 3) := fun τ ↦
    {x : FreeSpace 3 | IsMaxTopIntVms3 (orbitIntPartition 3 x P) τ.1.1 τ.1.2.1 τ.1.2.2}
  have hBaire : ∀ τ : Idx, BaireMeasurableSet (A_vms τ) := fun τ ↦
    (measurableSet_isMaxTopIntVms3 hP τ.1.1 τ.1.2.1 τ.1.2.2).baireMeasurableSet
  have hNoRay_res := mem_residual_no_boundary_ray_all hP hnd
  have hmin_orb : ∀ x : FreeSpace 3, IsMinimalRegulatedInt (orbitIntPartition 3 x P) := fun x ↦ by
    rw [isMinimalRegulatedInt_def]
    exact (isGammaRegulatedAction_def 3 4 P ▸ (isMinimalActionPartition_def 3 P ▸ hmin)).2 x
  have hcov : (⋃ τ : Idx, A_vms τ) ∈ residual (FreeSpace 3) :=
    Filter.mem_of_superset hNoRay_res fun x hx ↦ by
      obtain ⟨d₁, d₂, S, hmax, hlen0, hlen1⟩ :=
        exists_large_maxTop_isIntVms3 (hmin_orb x) hx (tileD s)
      exact Set.mem_iUnion.mpr ⟨⟨(d₁, d₂, S), hlen0, hlen1⟩, hmax⟩
  obtain ⟨⟨⟨d₁, d₂, S₀⟩, hS₀len0, hS₀len1⟩, p₁, _, hp₁forces⟩ :=
    exists_forces_of_exists_mem_residual hBaire hcov CohenCond.empty
  let p₂ : CohenCond 3 := p₁.translate ![0, 0, -d₂]
  have hp₂forces : Forces p₂ {x : FreeSpace 3 |
      IsMaxTopIntVms3 (orbitIntPartition 3 x P) (d₁ - d₂) 0 S₀} :=
    (hp₁forces.translate ![0, 0, -d₂]).mono_set fun x hx ↦
      (isMaxTopIntVms3_freeShift_z_iff hact x d₁ d₂ S₀).mp hx
  let D_nat : ℕ := (tileD s).toNat
  have hD_pos_Z : 0 < tileD s := by rw [tileD_def]; have := tileM_pos s; linarith
  have hD_cast : (D_nat : ℤ) = tileD s := Int.toNat_of_nonneg hD_pos_Z.le
  have hD_pos : 0 < D_nat := by omega
  let B_S₀ : ℕ := max (S₀.lower 0).natAbs (max (S₀.upper 0).natAbs
    (max (S₀.lower 1).natAbs (S₀.upper 1).natAbs))
  obtain ⟨t, hBt, ht_pos, ⟨r, htr⟩, p, hpp₂, hpdom⟩ :=
    p₂.exists_cube_extension_ge_and_dvd B_S₀ hD_pos
  have hr_pos : 1 ≤ r := by
    by_contra h0; push Not at h0
    rw [Nat.eq_zero_of_le_zero (by omega : r ≤ 0), mul_zero] at htr; omega
  let m : ℕ := 8 * r
  have hm1 : 1 ≤ m := by omega
  have hL_eq : tiledHalfLen s m = 2 * (t : ℤ) := by
    rw [tiledHalfLen_def, htr]
    have hm' : (m : ℤ) = 8 * (r : ℤ) := by simp [m]
    have ht' : ((D_nat * r : ℕ) : ℤ) = tileD s * (r : ℤ) := by rw [Nat.cast_mul, hD_cast]
    rw [hm', ht', tileD_def]; ring
  have ht_gap : (t : ℤ) + 2 * (s : ℤ) < (m : ℤ) * tileM s := by
    rw [← tiledHalfLen_def, hL_eq]
    have hM := two_mul_tileStep_lt_tileM hs1; rw [tileStep_def] at hM
    have ht_ge : tileD s ≤ (t : ℤ) := by
      rw [htr, Nat.cast_mul, hD_cast]; nlinarith [Int.ofNat_le.mpr hr_pos]
    rw [tileD_def] at ht_ge; linarith
  have hpair : (faceCenters3D s m : Set (Fin 3 → ℤ)).Pairwise fun c₁ c₂ ↦
      Disjoint (p₀.translate c₁).dom (p₀.translate c₂).dom := fun c₁ hc₁ c₂ hc₂ hne ↦ by
    dsimp only
    rw [CohenCond.translate_dom_eq_ofLInfBall hp₀dom c₁,
      CohenCond.translate_dom_eq_ofLInfBall hp₀dom c₂]
    exact disjoint_ofLInfBall_faceCenters3D hs1 hm1 hc₁ hc₂ hne
  let pFaces : CohenCond 3 := CohenCond.biUnion (faceCenters3D s m) (fun c ↦ p₀.translate c) hpair
  have hdisj : Disjoint p.dom pFaces.dom := by
    rw [hpdom, CohenCond.biUnion_dom, Finset.disjoint_biUnion_right]
    intro c hc; rw [CohenCond.translate_dom_eq_ofLInfBall hp₀dom c]
    exact disjoint_center_ball_faceCenters3D ht_gap hc
  let q : CohenCond 3 := p.union pFaces hdisj
  have hq_vms : Forces q {x : FreeSpace 3 |
      IsMaxTopIntVms3 (orbitIntPartition 3 x P) (d₁ - d₂) 0 S₀} :=
    hp₂forces.mono_cond ((CohenCond.extends_left p pFaces hdisj).trans hpp₂)
  have hq_faces : Forces q (⋂ c ∈ faceCenters3D s m,
      Descriptive.freeShift c ⁻¹' {x : FreeSpace 3 |
        ∀ u ∈ stdGen 3, ∀ v ∈ stdGen 3, v ≠ u → v ≠ -u →
        ∀ w ∈ stdGen 3, w ≠ u → w ≠ -u → w ≠ v → w ≠ -v →
          ∃ a : ℤ, -(s : ℤ) ≤ a ∧ a ≤ (s : ℤ) ∧ (a • w) +ᵥ x ∈ partBoundaryDirDiff u v P}) := by
    rw [forces_finset_biInter]
    exact fun c hc ↦ (hp₀forces.translate c).mono_cond
      ((CohenCond.extends_right p pFaces hdisj).trans (CohenCond.extends_biUnion hpair hc))
  obtain ⟨x, ⟨_, hx_vms, hx_faces⟩, hx_nr⟩ :=
    exists_mem_of_forces_and_mem_residual (hq_vms.inter hq_faces) hNoRay_res
  let Q := orbitIntPartition 3 x P
  have hminQ : IsMinimalRegulatedInt Q := hmin_orb x
  have hQ : IsIntRectPartition Q := isIntRectPartition_of_min hminQ
  have hstar : ∀ c ∈ faceCenters3D s m,
      ∀ u ∈ stdGen 3, ∀ v ∈ stdGen 3, v ≠ u → v ≠ -u →
      ∀ w ∈ stdGen 3, w ≠ u → w ≠ -u → w ≠ v → w ≠ -v →
        ∃ a : ℤ, -(s : ℤ) ≤ a ∧ a ≤ (s : ℤ) ∧
          c + a • w ∈ intPartBoundaryDirDiff u v Q := by
    intro c hc u hu v hv hvu hvnu w hw hwu hwnu hwv hwnv
    obtain ⟨a, halo, hahi, ha⟩ :=
      Set.mem_iInter₂.mp hx_faces c hc u hu v hv hvu hvnu w hw hwu hwnu hwv hwnv
    refine ⟨a, halo, hahi, ?_⟩
    rw [mem_intPartBoundaryDirDiff_orbitIntPartition_iff (isFreeAddAction_addFreePart 3) hact x]
    rw [← Descriptive.vadd_addFreePart_eq_freeShift, ← add_vadd, add_comm] at ha
    exact ha
  obtain ⟨ch, _, hdHi0, hrect0⟩ := exists_vmsChain3 hminQ hx_nr hx_vms
  have hL_pos : 0 < tiledHalfLen s m := by rw [hL_eq]; omega
  have hL_ex : ∃ n : ℕ, tiledHalfLen s m ≤ ch.dHi n :=
    ⟨(tiledHalfLen s m).toNat, by
      have h1 := vmsChain3_dHi_add_le ch 0 (tiledHalfLen s m).toNat
      have h2 : ((tiledHalfLen s m).toNat : ℤ) = tiledHalfLen s m := Int.toNat_of_nonneg hL_pos.le
      rw [hdHi0, zero_add, zero_add, h2] at h1; exact h1⟩
  have hK1_pos : 0 < Nat.find hL_ex :=
    Nat.pos_of_ne_zero fun h0 ↦ by have hspec := Nat.find_spec hL_ex; rw [h0, hdHi0] at hspec; omega
  let K := Nat.find hL_ex - 1
  have hK1_eq : K + 1 = Nat.find hL_ex := Nat.sub_add_cancel hK1_pos
  have hdHiK_lt : ch.dHi K < tiledHalfLen s m := by
    have := Nat.find_min hL_ex (show K < Nat.find hL_ex by omega); push Not at this; exact this
  have hdHiK1_ge : tiledHalfLen s m ≤ ch.dHi (K + 1) := by rw [hK1_eq]; exact Nat.find_spec hL_ex
  have hS₀_in_L : ∀ i : Fin 2,
      -tiledHalfLen s m ≤ (ch.rect 0).lower i ∧ (ch.rect 0).upper i ≤ tiledHalfLen s m := by
    intro i; rw [hrect0, hL_eq]
    have hlo0 : (S₀.lower 0).natAbs ≤ t := (le_max_left _ _).trans hBt
    have hup0 : (S₀.upper 0).natAbs ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans hBt
    have hlo1 : (S₀.lower 1).natAbs ≤ t :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hBt
    have hup1 : (S₀.upper 1).natAbs ≤ t :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hBt
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one] <;> omega
  by_cases hcase1 : ∀ i : Fin 2,
      -tiledHalfLen s m ≤ (ch.rect (K + 1)).lower i ∧ (ch.rect (K + 1)).upper i ≤ tiledHalfLen s m
  · -- Case 1: `ch.rect (K + 1) ⊆ [-L, L]^2` hits the top face `z = L`
    have hS0 := hcase1 0; have hS1 := hcase1 1
    have hS_len1 : tileD s ≤ (ch.rect (K + 1)).upper 1 - (ch.rect (K + 1)).lower 1 := by
      have hlo := (vmsChain3_bounds_mono ch (Nat.zero_le (K + 1)) 1).1
      have hhi := (vmsChain3_bounds_mono ch (Nat.zero_le (K + 1)) 1).2
      rw [hrect0] at hlo hhi; dsimp only at hS₀len1; omega
    have hne20 := stdGen_ne_pm_of_coord_ne (show (2 : Fin 3) ≠ 0 by decide)
    have hne12 := stdGen_ne_pm_of_coord_ne (show (1 : Fin 3) ≠ 2 by decide)
    have hne10 := stdGen_ne_pm_of_coord_ne (show (1 : Fin 3) ≠ 0 by decide)
    exact filledStar_contradicts_segment hQ hs1 hm1 hstar 2 true 1 0
      (by decide) (by decide) (by decide)
      ⟨((ch.rect (K + 1)).le 0).trans' hS0.1, hS0.2⟩
      ⟨hS1.1, ((ch.rect (K + 1)).le 1).trans hS1.2⟩
      ⟨hS1.1.trans ((ch.rect (K + 1)).le 1), hS1.2⟩ hS_len1
      (stdBasisVec_mem_stdGen 2) (stdBasisVec_mem_stdGen 0)
      hne20.1.symm (fun h ↦ hne20.2.1 (by rw [h, neg_neg]))
      hne12.1 hne12.2.1 hne10.1 hne10.2.1
      fun p hp2 hp0 hlo hhi ↦ by
        simp only [↓reduceIte] at hp2
        have hpeq : p = ![(ch.rect (K + 1)).upper 0, p 1, tiledHalfLen s m] := by
          ext j; fin_cases j <;> simp [hp0, hp2]
        rw [hpeq]
        exact (((isIntVms3_def _ _ _ _ ▸ (isMaxTopIntVms3_def _ _ _ _ ▸ ch.isMax (K + 1)).1).2
          (tiledHalfLen s m) (by rw [ch.dLo_succ]; exact hdHiK_lt) hdHiK1_ge).1
          (p 1) hlo hhi).2
  · -- Case 2: some first step `k + 1 ≤ K + 1` exits `[-L, L]^2` across a vertical face
    have hexit : ∃ n : ℕ, ¬ (∀ i : Fin 2,
        -tiledHalfLen s m ≤ (ch.rect n).lower i ∧ (ch.rect n).upper i ≤ tiledHalfLen s m) :=
      ⟨K + 1, hcase1⟩
    have hj_pos : 0 < Nat.find hexit := Nat.pos_of_ne_zero fun h0 ↦ by
      have hspec := Nat.find_spec hexit; rw [h0] at hspec; exact hspec hS₀_in_L
    have hj_le : Nat.find hexit ≤ K + 1 := Nat.find_min' hexit hcase1
    let k := Nat.find hexit - 1
    have hj_eq : k + 1 = Nat.find hexit := Nat.sub_add_cancel hj_pos
    have hk_in : ∀ i : Fin 2,
        -tiledHalfLen s m ≤ (ch.rect k).lower i ∧ (ch.rect k).upper i ≤ tiledHalfLen s m :=
      not_not.mp (Nat.find_min hexit (show k < Nat.find hexit by omega))
    have hk1_out : ¬ (∀ i : Fin 2, -tiledHalfLen s m ≤ (ch.rect (k + 1)).lower i ∧
        (ch.rect (k + 1)).upper i ≤ tiledHalfLen s m) := by rw [hj_eq]; exact Nat.find_spec hexit
    have hz_in : ch.dHi k + 1 ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m) := by
      have h0le : 0 ≤ ch.dHi k := hdHi0 ▸ vmsChain3_dHi_mono ch (Nat.zero_le k)
      have hleK : ch.dHi k ≤ ch.dHi K := vmsChain3_dHi_mono ch (by omega)
      exact ⟨by omega, by omega⟩
    have hk_len : ∀ i : Fin 2, tileD s ≤ (ch.rect k).upper i - (ch.rect k).lower i := fun i ↦ by
      have hlo := (vmsChain3_bounds_mono ch (Nat.zero_le k) i).1
      have hhi := (vmsChain3_bounds_mono ch (Nat.zero_le k) i).2
      rw [hrect0] at hlo hhi; dsimp only at hS₀len0 hS₀len1
      fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one] at hlo hhi ⊢ <;> omega
    push Not at hk1_out
    obtain ⟨i_face, hi_out⟩ := hk1_out
    by_cases hlo : -tiledHalfLen s m ≤ (ch.rect (k + 1)).lower i_face
    · exact case2_vertical_exit hQ hs1 hm1 hstar ch k hk_in hz_in hk_len i_face true (hi_out hlo)
    · exact case2_vertical_exit hQ hs1 hm1 hstar ch k hk_in hz_in hk_len i_face false
        (lt_of_not_ge hlo)

end NonexistenceDim3

end Papers.arxiv_2603_04693
