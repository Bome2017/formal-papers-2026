module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Arrepol, Mauricio Soto-Gomez,
   Christopher Thraves Caro, "Robinson spaces and their representation in low-dimensional metric
   spaces", arXiv:2602.21023 (v1), https://arxiv.org/abs/2602.21023. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_21023/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2602_21023.StrongFourPoint

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spine-and-Leg Feasibility, Matrix Formulation, and Kernel Characterization

This module formalizes Section 7 of `arXiv:2602.21023v1`:
the spine-and-leg linear feasibility system `CenterFeasible` (`\mathcal{C}_S`), its
scaling-and-shift invariance, its equivalence with caterpillar valid drawings for finite strict
Robinson spaces, the matrix formulation `centerConstraintMatrix` (`A_S`), the block partition into
consecutive constraints `consecutiveConstraintMatrix` (`B_S`) and non-consecutive constraints
`nonConsecutiveConstraintMatrix` (`N_S`), the explicit kernel matrix `kernelConstraintMatrix`
(`Y_S`), Gordan's theorem of the alternative (`Theorem 11`, `gordan_alternative`), and the kernel
feasibility characterization (`Lemma 12`, `admitsCaterpillarValidDrawing_iff_not_kernelLPFeasible`).

## Main declarations

- **Spine-and-leg feasibility**: `RobinsonSpace.CenterFeasible`,
  `RobinsonSpace.centerFeasible_def`, `RobinsonSpace.centerFeasible_iff`,
  `RobinsonSpace.admitsCaterpillarValidDrawing_iff_centerFeasible`,
  `RobinsonSpace.admitsRealTreeValidDrawing_iff_centerFeasible`.
- **Gordan's theorem of the alternative (`Theorem 11`)**: `RobinsonSpace.gordan_alternative`.
- **Matrix formulation and kernel characterization (`Lemma 12`)**: `RobinsonSpace.VarIdx`,
  `RobinsonSpace.OffDiagPair`, `RobinsonSpace.NonConsecPair`,
  `RobinsonSpace.centerConstraintMatrix`, `RobinsonSpace.consecutiveConstraintMatrix`,
  `RobinsonSpace.nonConsecutiveConstraintMatrix`, `RobinsonSpace.kernelConstraintMatrix`,
  `RobinsonSpace.kernelConstraintMatrix_apply_lt`, `RobinsonSpace.kernelConstraintMatrix_apply_gt`,
  `RobinsonSpace.KernelLPFeasible`, `RobinsonSpace.kernelLPFeasible_def`,
  `RobinsonSpace.kernelLPFeasible_iff`,
  `RobinsonSpace.admitsCaterpillarValidDrawing_iff_not_kernelLPFeasible`.

## Source correspondence

- `sn-article.tex` (`arXiv:2602.21023v1`), Section 7: `\label{eq:centipede_conditions}`,
  `Theorem 11`, and `Lemma 12`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_21023

namespace RobinsonSpace

open scoped Matrix

/-! ### 1. Spine-and-Leg Linear Feasibility System -/

section CenterFeasibility

/-- A dissimilarity `ρ` on `Fin n` satisfies `CenterFeasible ρ` if there exist spine coordinates
`h : Fin n → ℝ` and leg coordinates `l : Fin n → ℝ` with `h 0 = l 0 = 0` (when `0 < n`) such that
`0 < h i + h j - 2 * h (leftCenter ρ i j) - l i + l j` and
`0 < -h i - h j + 2 * h (rightCenter ρ j i) + l i - l j` for all `i < j`. -/
def CenterFeasible {n : ℕ} (ρ : Fin n → Fin n → ℝ) : Prop :=
  ∃ h l : Fin n → ℝ,
    (∀ hn : 0 < n, h ⟨0, hn⟩ = 0) ∧
    (∀ hn : 0 < n, l ⟨0, hn⟩ = 0) ∧
    ∀ ⦃i j : Fin n⦄, i < j →
      0 < h i + h j - 2 * h (leftCenter ρ i j) - l i + l j ∧
      0 < -h i - h j + 2 * h (rightCenter ρ j i) + l i - l j

/-- Definitional unfolding of `CenterFeasible`. -/
theorem centerFeasible_def {n : ℕ} (ρ : Fin n → Fin n → ℝ) :
    CenterFeasible ρ =
      (∃ h l : Fin n → ℝ,
        (∀ hn : 0 < n, h ⟨0, hn⟩ = 0) ∧
        (∀ hn : 0 < n, l ⟨0, hn⟩ = 0) ∧
        ∀ ⦃i j : Fin n⦄, i < j →
          0 < h i + h j - 2 * h (leftCenter ρ i j) - l i + l j ∧
          0 < -h i - h j + 2 * h (rightCenter ρ j i) + l i - l j) :=
  rfl

@[simp, grind =]
theorem centerFeasible_iff {n : ℕ} (ρ : Fin n → Fin n → ℝ) :
    CenterFeasible ρ ↔
      ∃ h l : Fin n → ℝ,
        (∀ hn : 0 < n, h ⟨0, hn⟩ = 0) ∧
        (∀ hn : 0 < n, l ⟨0, hn⟩ = 0) ∧
        ∀ ⦃i j : Fin n⦄, i < j →
          0 < h i + h j - 2 * h (leftCenter ρ i j) - l i + l j ∧
          0 < -h i - h j + 2 * h (rightCenter ρ j i) + l i - l j :=
  Iff.rfl

private lemma centerSystem_shift_pos {n : ℕ} {ρ : Fin n → Fin n → ℝ} (hρ : IsDissimilarity ρ)
    {h l : Fin n → ℝ}
    (hh0 : ∀ hn : 0 < n, h ⟨0, hn⟩ = 0) (hl0 : ∀ hn : 0 < n, l ⟨0, hn⟩ = 0)
    (hsys : ∀ ⦃i j : Fin n⦄, i < j →
      0 < h i + h j - 2 * h (leftCenter ρ i j) - l i + l j ∧
      0 < -h i - h j + 2 * h (rightCenter ρ j i) + l i - l j)
    {β : ℝ} (hβ : 0 < β) :
    let h' : Fin n → ℝ := fun k ↦ if k.val = 0 then 0 else h k + β
    let l' : Fin n → ℝ := fun k ↦ if k.val = 0 then 0 else l k + β
    ∀ ⦃i j : Fin n⦄, i < j →
      0 < h' i + h' j - 2 * h' (leftCenter ρ i j) - l' i + l' j ∧
      0 < -h' i - h' j + 2 * h' (rightCenter ρ j i) + l' i - l' j := by
  intro h' l' i j hij
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hh_eq : ∀ k : Fin n, h' k = h k + (if k.val = 0 then 0 else β) := fun k ↦ by
    dsimp only [h']
    split_ifs with hk
    · have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
      rw [hk0, hh0 hn, add_zero]
    · rfl
  have hl_eq : ∀ k : Fin n, l' k = l k + (if k.val = 0 then 0 else β) := fun k ↦ by
    dsimp only [l']
    split_ifs with hk
    · have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
      rw [hk0, hl0 hn, add_zero]
    · rfl
  have h1 := (hsys hij).1
  have h2 := (hsys hij).2
  set cL := leftCenter ρ i j
  set cR := rightCenter ρ j i
  have hj0 : j.val ≠ 0 := by have := Fin.lt_def.mp hij; omega
  have hcR0 : cR.val ≠ 0 := by
    have hicR : i.val < cR.val := Fin.lt_def.mp (lt_rightCenter hρ hij)
    omega
  rw [hh_eq i, hh_eq j, hh_eq cL, hh_eq cR, hl_eq i, hl_eq j]
  simp only [hj0, hcR0, ↓reduceIte]
  by_cases hi0 : i.val = 0
  · rcases eq_or_ne cL.val 0 with h0 | hne0
    · simp only [hi0, h0, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp only [hi0, hne0, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
  · have hcL0 : cL.val ≠ 0 := by
      have := Fin.le_def.mp (le_leftCenter ρ i j)
      omega
    simp only [hi0, hcL0, ↓reduceIte]
    exact ⟨by linarith, by linarith⟩

private def varCast {n : ℕ} (q : Fin (n - 1)) : Fin n := ⟨q.val, by omega⟩

/-- Shift index `q : Fin (n - 1)` to `q + 1 : Fin n`. -/
def varSucc {n : ℕ} (q : Fin (n - 1)) : Fin n := ⟨q.val + 1, by omega⟩

private lemma varCast_lt_varSucc {n : ℕ} (q : Fin (n - 1)) : varCast q < varSucc q :=
  Fin.lt_def.mpr (Nat.lt_succ_self _)

private lemma leftCenter_succ {n : ℕ} {ρ : Fin n → Fin n → ℝ} (hρ : IsDissimilarity ρ)
    (q : Fin (n - 1)) :
    leftCenter ρ (varCast q) (varSucc q) = varCast q := by
  classical
  refine le_antisymm ?_ (le_leftCenter ρ (varCast q) (varSucc q))
  have hle : (leftCenter ρ (varCast q) (varSucc q)).val ≤ q.val + 1 :=
    Fin.le_def.mp (leftCenter_le ρ (varCast_lt_varSucc q).le)
  have hne : leftCenter ρ (varCast q) (varSucc q) ≠ varSucc q := by
    intro heq
    have hmem : leftCenter ρ (varCast q) (varSucc q) ∈
        insert (varCast q)
          ((Finset.Icc (varCast q) (varSucc q)).filter
            fun j ↦ ρ (varCast q) j < ρ j (varSucc q)) := by
      rw [leftCenter_def]
      exact Finset.max'_mem _ _
    rw [heq] at hmem
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hmem
    rcases hmem with h1 | ⟨_, h2⟩
    · exact (varCast_lt_varSucc q).ne' h1
    · rw [hρ.self (varSucc q)] at h2
      exact (hρ.nonneg _ _).not_gt h2
  have hne' : (leftCenter ρ (varCast q) (varSucc q)).val ≠ q.val + 1 :=
    fun h ↦ hne (Fin.ext h)
  have hlt_q : (leftCenter ρ (varCast q) (varSucc q)).val ≤ q.val := by omega
  exact Fin.le_def.mpr hlt_q

private lemma rightCenter_succ {n : ℕ} {ρ : Fin n → Fin n → ℝ} (hρ : IsDissimilarity ρ)
    (q : Fin (n - 1)) :
    rightCenter ρ (varSucc q) (varCast q) = varSucc q := by
  classical
  refine le_antisymm (rightCenter_le ρ (varSucc q) (varCast q)) ?_
  have hge : q.val ≤ (rightCenter ρ (varSucc q) (varCast q)).val :=
    Fin.le_def.mp (le_rightCenter ρ (varCast_lt_varSucc q).le)
  have hne : rightCenter ρ (varSucc q) (varCast q) ≠ varCast q := by
    intro heq
    have hmem : rightCenter ρ (varSucc q) (varCast q) ∈
        insert (varSucc q)
          ((Finset.Icc (varCast q) (varSucc q)).filter
            fun j ↦ ρ j (varSucc q) < ρ (varCast q) j) := by
      rw [rightCenter_def]
      exact Finset.min'_mem _ _
    rw [heq] at hmem
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hmem
    rcases hmem with h1 | ⟨_, h2⟩
    · exact (varCast_lt_varSucc q).ne h1
    · rw [hρ.self (varCast q)] at h2
      exact (hρ.nonneg _ _).not_gt h2
  have hne' : (rightCenter ρ (varSucc q) (varCast q)).val ≠ q.val :=
    fun h ↦ hne (Fin.ext h)
  have hge_q : q.val + 1 ≤ (rightCenter ρ (varSucc q) (varCast q)).val := by omega
  exact Fin.le_def.mpr hge_q

/-- Any solution to the spine-and-leg feasibility system `CenterFeasible` for a strict Robinson
space yields a valid drawing in a weighted caterpillar. -/
theorem CenterFeasible.admitsCaterpillarValidDrawing {n : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    (hCF : CenterFeasible ρ) : AdmitsCaterpillarValidDrawing ρ := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨Fin 1, inferInstance, SimpleGraph.pathGraph 1,
      SimpleGraph.isCaterpillar_pathGraph Nat.one_ne_zero,
      fun _ _ ↦ 1, SimpleGraph.isPosEdgeWeight_const _ zero_lt_one,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨h, l, hh0, hl0, hsys⟩ := (centerFeasible_iff ρ).mp hCF
    let B : Finset ℝ := Finset.univ.image (fun k : Fin n ↦ |l k|)
    have hB_ne : B.Nonempty := ⟨|l ⟨0, hn_pos⟩|, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let β : ℝ := B.max' hB_ne + 1
    have hβ_pos : 0 < β := by
      have h0 : 0 ≤ B.max' hB_ne :=
        le_trans (abs_nonneg (l ⟨0, hn_pos⟩))
          (Finset.le_max' B _ (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hn_pos⟩ : Fin n))))
      linarith
    let h' : Fin n → ℝ := fun k ↦ if k.val = 0 then 0 else h k + β
    let l' : Fin n → ℝ := fun k ↦ if k.val = 0 then 0 else l k + β
    have hsys' := centerSystem_shift_pos hS.1 hh0 hl0 hsys hβ_pos
    have hl'_nonneg : ∀ k : Fin n, 0 ≤ l' k := fun k ↦ by
      dsimp only [l']
      split_ifs
      · exact le_rfl
      · have hle : |l k| ≤ B.max' hB_ne :=
          Finset.le_max' B _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have habs := neg_abs_le (l k)
        dsimp only [β]
        linarith
    have hl'_pos_of_ne : ∀ {k : Fin n}, k.val ≠ 0 → 0 < l' k := fun {k} hk ↦ by
      dsimp only [l']
      simp only [hk, ↓reduceIte]
      have hle : |l k| ≤ B.max' hB_ne :=
          Finset.le_max' B _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have habs := neg_abs_le (l k)
      dsimp only [β]
      linarith
    have hh'_step : ∀ q : Fin (n - 1), h' (varCast q) < h' (varSucc q) := by
      intro q
      have h1 := (hsys' (varCast_lt_varSucc q)).1
      have h2 := (hsys' (varCast_lt_varSucc q)).2
      rw [leftCenter_succ hS.1] at h1
      rw [rightCenter_succ hS.1] at h2
      linarith
    have hh'_strictMono : StrictMono h' := by
      have hdiff : ∀ d k : ℕ, (hk : k + d + 1 < n) →
          h' ⟨k, by omega⟩ < h' ⟨k + d + 1, hk⟩ := by
        intro d
        induction d with
        | zero =>
          intro k hk
          exact hh'_step ⟨k, by omega⟩
        | succ d ih =>
          intro k hk
          exact (ih k (by omega)).trans (hh'_step ⟨k + d + 1, by omega⟩)
      intro i j hij
      have hij' : i.val < j.val := Fin.lt_def.mp hij
      have hlt := hdiff (j.val - i.val - 1) i.val (by omega)
      have hi_eq : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
      have hj_eq : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp; omega)
      rwa [hi_eq, hj_eq] at hlt
    have hpos : ∀ ⦃i j : Fin n⦄, i < j → 0 < h' j - h' i + l' i + l' j := fun i j hij ↦ by
      have hlt := hh'_strictMono hij
      have hi := hl'_nonneg i
      have hj := hl'_nonneg j
      linarith
    obtain ⟨r, hr, p, w, hw, f, _, hf_dist⟩ :=
      exists_weightedCaterpillar_of_spine_leg_params h' l' hl'_nonneg hh'_strictMono.monotone hpos
    refine AdmitsCaterpillarValidDrawing.of_validDrawing (I := f)
      (SimpleGraph.isCaterpillar_caterpillarGraph p hr) hw ⟨?_, ?_⟩
    · intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso
        have hd := hf_dist hlt
        rw [hij, dist_self] at hd
        linarith [hpos hlt]
      · rfl
      · exfalso
        have hd := hf_dist hgt
        rw [hij, dist_self] at hd
        linarith [hpos hgt]
    · intro a b c hρ_lt
      have hρ := hS.isDissimilarity
      have hbc : b ≠ c := fun h ↦ by subst h; exact lt_irrefl _ hρ_lt
      have hac : a ≠ c := by
        intro h
        subst h
        rw [hρ.self] at hρ_lt
        exact (hρ.nonneg a b).not_gt hρ_lt
      rcases lt_trichotomy a b with hab_lt | rfl | hba_lt <;>
        rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
      · -- a < b and a < c
        have hbc_lt : b < c := by
          rcases lt_trichotomy b c with h | rfl | hcb
          · exact h
          · exact absurd rfl hbc
          · exfalso
            have hle := hR.mono_right hρ hac_lt.le hcb.le
            exact hρ_lt.not_ge hle
        rw [hf_dist hab_lt, hf_dist hac_lt]
        have hbc1 := (hsys' hbc_lt).1
        have hbl : h' b ≤ h' (leftCenter ρ b c) := hh'_strictMono.monotone (le_leftCenter ρ b c)
        linarith
      · exact absurd rfl hac
      · -- c < a < b
        have hcb_lt : c < b := hca_lt.trans hab_lt
        have hr_le : rightCenter ρ b c ≤ a :=
          (rightCenter_le_iff hρ hR hcb_lt hca_lt.le hab_lt.le).mpr (by
            rw [hρ.symm c a]; exact hρ_lt)
        have h2 := (hsys' hcb_lt).2
        have hhr : h' (rightCenter ρ b c) ≤ h' a := hh'_strictMono.monotone hr_le
        rw [dist_comm (f a) (f c), hf_dist hab_lt, hf_dist hca_lt]
        linarith
      · -- a = b and a < c
        rw [dist_self, hf_dist hac_lt]
        exact hpos hac_lt
      · exact absurd rfl hac
      · -- a = b and c < a
        rw [dist_self, dist_comm, hf_dist hca_lt]
        exact hpos hca_lt
      · -- b < a < c
        have hbc_lt : b < c := hba_lt.trans hac_lt
        have hl_le : a ≤ leftCenter ρ b c :=
          (le_leftCenter_iff hρ hR hbc_lt hba_lt.le hac_lt.le).mpr (by
            rw [hρ.symm b a]; exact hρ_lt)
        have h1 := (hsys' hbc_lt).1
        have hhl : h' a ≤ h' (leftCenter ρ b c) := hh'_strictMono.monotone hl_le
        rw [dist_comm (f a) (f b), hf_dist hba_lt, hf_dist hac_lt]
        linarith
      · exact absurd rfl hac
      · -- b < a and c < a
        have hcb_lt : c < b := by
          rcases lt_trichotomy c b with h | rfl | hbc'
          · exact h
          · exact absurd rfl hbc
          · exfalso
            have hle := hR.mono_left hρ hbc'.le hca_lt.le
            rw [hρ.symm b a, hρ.symm c a] at hle
            exact hρ_lt.not_ge hle
        rw [dist_comm (f a) (f b), dist_comm (f a) (f c), hf_dist hba_lt, hf_dist hca_lt]
        have hcb2 := (hsys' hcb_lt).2
        have hbr : h' (rightCenter ρ b c) ≤ h' b := hh'_strictMono.monotone (rightCenter_le ρ b c)
        linarith

/-- Equivalence between caterpillar valid drawings and spine-and-leg feasibility `CenterFeasible`
for finite strict Robinson spaces. -/
theorem admitsCaterpillarValidDrawing_iff_centerFeasible {n : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·)) :
    AdmitsCaterpillarValidDrawing ρ ↔ CenterFeasible ρ := by
  constructor
  · intro hCat
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, 0, fun h ↦ absurd h (Nat.lt_irrefl 0), fun h ↦ absurd h (Nat.lt_irrefl 0),
        fun i ↦ i.elim0⟩
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      obtain ⟨h, l, hh0, hl0, hln, hl_nonneg, hh_mono, hpos_ne, hpos_lt, hvalid⟩ :=
        exists_spine_leg_validDrawing_of_admitsRealTreeValidDrawing hn1 hS hR
          hCat.admitsRealTreeValidDrawing
      let d : Fin n → Fin n → ℝ := fun i j ↦
        if i = j then 0 else if i < j then h j - h i + l i + l j else h i - h j + l j + l i
      have hd_of_lt : ∀ {a b : Fin n}, a < b → d a b = h b - h a + l a + l b := fun {a b} hab ↦ by
        dsimp only [d]
        simp only [hab.ne, ↓reduceIte, hab]
      have hd_symm : ∀ a b : Fin n, d a b = d b a := fun a b ↦ by
        rcases lt_trichotomy a b with hab | rfl | hba
        · rw [hd_of_lt hab]
          dsimp only [d]
          simp only [hab.ne', ↓reduceIte, hab.not_gt]
        · rfl
        · rw [hd_of_lt hba]
          dsimp only [d]
          simp only [hba.ne', ↓reduceIte, hba.not_gt]
      have hρ := hS.isDissimilarity
      refine ⟨h, l, fun _ ↦ hh0, fun _ ↦ hl0, fun i j hij ↦ ⟨?_, ?_⟩⟩
      · set cL := leftCenter ρ i j
        have hicL : i ≤ cL := le_leftCenter ρ i j
        rcases eq_or_lt_of_le hicL with hic_eq | hic_lt
        · rw [← hic_eq]
          by_cases hi0 : i.val = 0
          · have hi_zero : i = ⟨0, hn1⟩ := Fin.ext hi0
            have hli : l i = 0 := hi_zero ▸ hl0
            have hdij : 0 < d i j := hpos_lt hij
            rw [hd_of_lt hij] at hdij
            linarith
          · have h0i : (⟨0, hn1⟩ : Fin n) < i := Fin.lt_def.mpr (Nat.pos_of_ne_zero hi0)
            have hρ_lt : ρ ⟨0, hn1⟩ i < ρ ⟨0, hn1⟩ j := by
              refine lt_of_le_of_ne (hR.mono_right hρ h0i.le hij.le) ?_
              intro heq
              have hsym : s((⟨0, hn1⟩ : Fin n), i) ≠ s(⟨0, hn1⟩, j) := fun hs ↦ by
                rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hij.ne h2
                · exact h0i.ne' h2
              exact hS.ne_of_sym2_ne (Or.inl h0i.ne) hsym heq
            have hd_lt := hvalid ⟨0, hn1⟩ i j hρ_lt
            change d ⟨0, hn1⟩ i < d ⟨0, hn1⟩ j at hd_lt
            rw [hd_of_lt h0i, hd_of_lt (h0i.trans hij)] at hd_lt
            linarith
        · have hcLj : cL < j :=
            lt_of_lt_of_le (leftCenter_lt_rightCenter hρ hR hij) (rightCenter_le ρ j i)
          have hρ_lt : ρ cL i < ρ cL j := by
            rw [hρ.symm cL i]
            exact (le_leftCenter_iff hρ hR hij (le_leftCenter ρ i j)
              (leftCenter_le ρ hij.le)).mp le_rfl
          have hd_lt := hvalid cL i j hρ_lt
          change d cL i < d cL j at hd_lt
          rw [hd_symm cL i, hd_of_lt hic_lt, hd_of_lt hcLj] at hd_lt
          linarith
      · set cR := rightCenter ρ j i
        have hcRj : cR ≤ j := rightCenter_le ρ j i
        rcases eq_or_lt_of_le hcRj with hcj_eq | hcj_lt
        · rw [hcj_eq]
          by_cases hjn : j.val = n - 1
          · have hj_last : j = ⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩ := Fin.ext hjn
            have hlj : l j = 0 := hj_last ▸ hln
            have hdij : 0 < d i j := hpos_lt hij
            rw [hd_of_lt hij] at hdij
            linarith
          · have hjn_lt : j < ⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩ := by
              have hj_lt := j.isLt
              exact Fin.lt_def.mpr (by dsimp; omega)
            have hρ_lt : ρ j ⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩ <
                ρ i ⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩ := by
              refine lt_of_le_of_ne (hR.mono_left hρ hij.le hjn_lt.le) ?_
              intro heq
              have hsym : s(j, (⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩ : Fin n)) ≠
                  s(i, ⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩) := fun hs ↦ by
                rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hij.ne' h1
                · exact hjn_lt.ne h1
              exact hS.ne_of_sym2_ne (Or.inl hjn_lt.ne) hsym heq
            have hd_lt := hvalid ⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩ j i (by
              rw [hρ.symm _ j, hρ.symm _ i]; exact hρ_lt)
            change d ⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩ j <
              d ⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩ i at hd_lt
            rw [hd_symm _ j, hd_symm _ i, hd_of_lt hjn_lt, hd_of_lt (hij.trans hjn_lt)] at hd_lt
            linarith
        · have hicR : i < cR :=
            lt_of_le_of_lt (le_leftCenter ρ i j) (leftCenter_lt_rightCenter hρ hR hij)
          have hρ_lt : ρ cR j < ρ cR i := by
            rw [hρ.symm cR i]
            exact (rightCenter_le_iff hρ hR hij (le_rightCenter ρ hij.le)
              (rightCenter_le ρ j i)).mp le_rfl
          have hd_lt := hvalid cR j i hρ_lt
          change d cR j < d cR i at hd_lt
          rw [hd_symm cR i, hd_of_lt hicR, hd_of_lt hcj_lt] at hd_lt
          linarith
  · exact CenterFeasible.admitsCaterpillarValidDrawing hS hR

/-- Equivalence between real-tree valid drawings and `CenterFeasible` for finite strict Robinson
spaces. -/
theorem admitsRealTreeValidDrawing_iff_centerFeasible {n : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·)) :
    AdmitsRealTreeValidDrawing ρ ↔ CenterFeasible ρ :=
  (admitsCaterpillarValidDrawing_iff_admitsRealTreeValidDrawing ⟨hS, ⟨_, hR⟩⟩).symm.trans
    (admitsCaterpillarValidDrawing_iff_centerFeasible hS hR)

end CenterFeasibility

/-! ### 2. Gordan's Theorem of the Alternative -/

section Gordan

/-- **Gordan's Theorem of the Alternative**: for any real matrix `A : Matrix m n ℝ` on finite index
types, either there exists `x : n → ℝ` with `(A *ᵥ x) i > 0` for all `i`, or there exists a
nonzero nonnegative vector `y : m → ℝ` (`y ≥ 0`, `y ≠ 0`) in the left kernel `Aᵀ *ᵥ y = 0`. -/
theorem gordan_alternative {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (∃ x : n → ℝ, ∀ i : m, 0 < (A *ᵥ x) i) ↔
      ¬ ∃ y : m → ℝ, (∀ i : m, 0 ≤ y i) ∧ y ≠ 0 ∧ Aᵀ *ᵥ y = 0 := by
  classical
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy_nonneg, hy_ne, hy_ker⟩
    have hdot : dotProduct y (A *ᵥ x) = 0 := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := congrFun hy_ker j
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply] at hj
      calc
        ∑ i : m, y i * (A i j * x j) = (∑ i : m, A i j * y i) * x j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 * x j := by rw [hj]
        _ = 0 := zero_mul _
    have hsum : ∑ i : m, y i * (A *ᵥ x) i = 0 := hdot
    have hterm_zero : ∀ i ∈ (Finset.univ : Finset m), y i * (A *ᵥ x) i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hy_nonneg i) (hx i).le).mp hsum
    apply hy_ne
    ext i
    rcases mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i)) with hy0 | hAx0
    · exact hy0
    · exact absurd hAx0 (hx i).ne'
  · intro hno
    let Δ : Set (m → ℝ) := {y : m → ℝ | (∀ i : m, 0 ≤ y i) ∧ ∑ i : m, y i = 1}
    have hΔ_conv : Convex ℝ Δ := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hy₁.1 i)) (mul_nonneg hb (hy₂.1 i)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hy₁.2, hy₂.2, mul_one]
      exact hab
    have hΔ_closed : IsClosed Δ := by
      have h1 : IsClosed {y : m → ℝ | ∀ i : m, 0 ≤ y i} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)
      have hsum_cont : Continuous (fun y : m → ℝ ↦ ∑ i : m, y i) := by
        have hfn : (fun y : m → ℝ ↦ ∑ i : m, y i) = ∑ i : m, fun y : m → ℝ ↦ y i := by
          ext y
          simp
        rw [hfn]
        exact Finset.sum_induction (fun i : m ↦ fun y : m → ℝ ↦ y i)
          (fun g : (m → ℝ) → ℝ ↦ Continuous g)
          (fun _ _ hf hg ↦ hf.add hg) continuous_const (fun i _ ↦ continuous_apply i)
      have h2 : IsClosed {y : m → ℝ | ∑ i : m, y i = 1} :=
        isClosed_eq hsum_cont continuous_const
      exact h1.inter h2
    have hΔ_bdd : Bornology.IsBounded Δ := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1, fun y hy ↦ ?_⟩
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_of_nonneg (hy.1 i)]
      calc
        y i ≤ ∑ j : m, y j :=
          Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)
        _ = 1 := hy.2
    have hΔ_comp : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
    let L : (m → ℝ) →ₗ[ℝ] (n → ℝ) := Matrix.mulVecLin Aᵀ
    let K : Set (n → ℝ) := L '' Δ
    have hK_conv : Convex ℝ K := hΔ_conv.linear_image L
    have hK_comp : IsCompact K := hΔ_comp.image L.continuous_of_finiteDimensional
    have hK_closed : IsClosed K := hK_comp.isClosed
    have h0_notMem : (0 : n → ℝ) ∉ K := by
      rintro ⟨y, hyΔ, hy0⟩
      apply hno
      refine ⟨y, hyΔ.1, ?_, hy0⟩
      intro hzero
      have hsum := hyΔ.2
      simp [hzero] at hsum
    obtain ⟨f, u, hfu0, hfuK⟩ :=
      geometric_hahn_banach_point_closed hK_conv hK_closed h0_notMem
    rw [map_zero] at hfu0
    refine ⟨fun j ↦ f (Pi.single j 1), fun i ↦ ?_⟩
    have hi_mem : Pi.single i (1 : ℝ) ∈ Δ := by
      refine ⟨fun k ↦ ?_, by simp⟩
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
    have hfi : u < f (L (Pi.single i 1)) := hfuK _ ⟨Pi.single i 1, hi_mem, rfl⟩
    have hLi : L (Pi.single i 1) = ∑ j : n, A i j • Pi.single j (1 : ℝ) := by
      ext j
      simp [L, Pi.single_apply]
    rw [hLi, map_sum] at hfi
    have hval : (∑ j : n, f (A i j • Pi.single j (1 : ℝ))) =
        (A *ᵥ fun j ↦ f (Pi.single j 1)) i := by
      simp [Matrix.mulVec, dotProduct, map_smul, smul_eq_mul]
    linarith

end Gordan

/-! ### 3. Matrix Formulation and Kernel Characterization (`(LP-S)`) -/

section KernelCharacterization

/-- Variable index type `Fin (n - 1) ⊕ Fin (n - 1)` for the `2(n - 1)` reduced spine and leg
variables (`h₁, …, h_{n-1}` on `.inl` and `l₁, …, l_{n-1}` on `.inr`). -/
abbrev VarIdx (n : ℕ) : Type := Fin (n - 1) ⊕ Fin (n - 1)

/-- Ordered off-diagonal pairs `(i, j)` in `Fin n` (`i ≠ j`), indexing the `n(n - 1)` rows of the
constraint matrix `A_S`. -/
abbrev OffDiagPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- Ordered non-consecutive pairs `(i, j)` in `Fin n` (`|i - j| > 1`), indexing the
`(n - 1)(n - 2)` rows of `N_S` and columns of `Y_S`. -/
abbrev NonConsecPair (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1.val + 1 < p.2.val ∨ p.2.val + 1 < p.1.val}

/-- Recover the spine coordinate `h_k` (`h_0 = 0`) from a reduced variable vector
`x : VarIdx n → ℝ`. -/
def spineCoordOfVar {n : ℕ} (x : VarIdx n → ℝ) (k : Fin n) : ℝ :=
  if hk : k.val = 0 then 0 else x (.inl ⟨k.val - 1, by omega⟩)

/-- Recover the leg length `l_k` (`l_0 = 0`) from a reduced variable vector `x : VarIdx n → ℝ`. -/
def legCoordOfVar {n : ℕ} (x : VarIdx n → ℝ) (k : Fin n) : ℝ :=
  if hk : k.val = 0 then 0 else x (.inr ⟨k.val - 1, by omega⟩)

@[simp]
lemma spineCoordOfVar_zero {n : ℕ} (hn : 0 < n) (x : VarIdx n → ℝ) :
    spineCoordOfVar x ⟨0, hn⟩ = 0 := by
  simp [spineCoordOfVar]

@[simp]
lemma legCoordOfVar_zero {n : ℕ} (hn : 0 < n) (x : VarIdx n → ℝ) :
    legCoordOfVar x ⟨0, hn⟩ = 0 := by
  simp [legCoordOfVar]

@[simp]
lemma spineCoordOfVar_succ {n : ℕ} (x : VarIdx n → ℝ) (q : Fin (n - 1)) :
    spineCoordOfVar x (varSucc q) = x (.inl q) := by
  simp [spineCoordOfVar, varSucc]

@[simp]
lemma legCoordOfVar_succ {n : ℕ} (x : VarIdx n → ℝ) (q : Fin (n - 1)) :
    legCoordOfVar x (varSucc q) = x (.inr q) := by
  simp [legCoordOfVar, varSucc]

/-- Linear constraint functional associated with an ordered off-diagonal pair `(i, j)`:
`h_i + h_j - 2 h_{L(i, j)} - l_i + l_j` when `i < j`, and
`-h_j - h_i + 2 h_{R(i, j)} + l_j - l_i` when `j < i`. -/
noncomputable def pairConstraintEval {n : ℕ} (ρ : Fin n → Fin n → ℝ) (i j : Fin n)
    (x : VarIdx n → ℝ) : ℝ :=
  if i < j then
    spineCoordOfVar x i + spineCoordOfVar x j - 2 * spineCoordOfVar x (leftCenter ρ i j) -
      legCoordOfVar x i + legCoordOfVar x j
  else
    -spineCoordOfVar x j - spineCoordOfVar x i + 2 * spineCoordOfVar x (rightCenter ρ i j) +
      legCoordOfVar x j - legCoordOfVar x i

/-- Constraint matrix `A_S : Matrix (OffDiagPair n) (VarIdx n) ℝ` encoding the linear system
`A_S x > 0` for `CenterFeasible ρ`. -/
noncomputable def centerConstraintMatrix {n : ℕ} (ρ : Fin n → Fin n → ℝ) :
    Matrix (OffDiagPair n) (VarIdx n) ℝ :=
  fun p c ↦ pairConstraintEval ρ p.1.1 p.1.2 (Pi.single c 1)

/-- Consecutive-pair block `B_S : Matrix (VarIdx n) (VarIdx n) ℝ`, whose `.inl q` row corresponds to
`(q, q + 1)` and `.inr q` row corresponds to `(q + 1, q)`. -/
def consecutiveConstraintMatrix (n : ℕ) : Matrix (VarIdx n) (VarIdx n) ℝ :=
  fun row col ↦ match row, col with
    | .inl q, .inl r => (if r = q then 1 else 0) - (if r.val + 1 = q.val then 1 else 0)
    | .inl q, .inr r => (if r = q then 1 else 0) - (if r.val + 1 = q.val then 1 else 0)
    | .inr q, .inl r => (if r = q then 1 else 0) - (if r.val + 1 = q.val then 1 else 0)
    | .inr q, .inr r => -((if r = q then 1 else 0) - (if r.val + 1 = q.val then 1 else 0))

/-- Non-consecutive constraint block `N_S : Matrix (NonConsecPair n) (VarIdx n) ℝ`. -/
noncomputable def nonConsecutiveConstraintMatrix {n : ℕ} (ρ : Fin n → Fin n → ℝ) :
    Matrix (NonConsecPair n) (VarIdx n) ℝ :=
  fun p c ↦ pairConstraintEval ρ p.1.1 p.1.2 (Pi.single c 1)

/-- Explicit kernel matrix `Y_S = -(B_Sᵀ)⁻¹ N_Sᵀ : Matrix (VarIdx n) (NonConsecPair n) ℝ`. -/
noncomputable def kernelConstraintMatrix {n : ℕ} (ρ : Fin n → Fin n → ℝ) :
    Matrix (VarIdx n) (NonConsecPair n) ℝ :=
  fun row col ↦
    if col.1.1 < col.1.2 then
      let c := leftCenter ρ col.1.1 col.1.2
      match row with
      | .inl q => if c.val ≤ q.val ∧ q.val < col.1.2.val then -1 else 0
      | .inr q => if col.1.1.val ≤ q.val ∧ q.val < c.val then 1 else 0
    else
      let r := rightCenter ρ col.1.1 col.1.2
      match row with
      | .inl q => if r.val ≤ q.val ∧ q.val < col.1.1.val then 1 else 0
      | .inr q => if col.1.2.val ≤ q.val ∧ q.val < r.val then -1 else 0

/-- Column entry of `kernelConstraintMatrix ρ` for `i < j`. -/
theorem kernelConstraintMatrix_apply_lt {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) (hij : col.1.1 < col.1.2) (q : Fin (n - 1)) :
    kernelConstraintMatrix ρ (.inl q) col =
      (if (leftCenter ρ col.1.1 col.1.2).val ≤ q.val ∧ q.val < col.1.2.val then -1 else 0) ∧
    kernelConstraintMatrix ρ (.inr q) col =
      (if col.1.1.val ≤ q.val ∧ q.val < (leftCenter ρ col.1.1 col.1.2).val then 1 else 0) := by
  simp [kernelConstraintMatrix, hij]

/-- Column entry of `kernelConstraintMatrix ρ` for `j < i`. -/
theorem kernelConstraintMatrix_apply_gt {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) (hji : col.1.2 < col.1.1) (q : Fin (n - 1)) :
    kernelConstraintMatrix ρ (.inl q) col =
      (if (rightCenter ρ col.1.1 col.1.2).val ≤ q.val ∧ q.val < col.1.1.val then 1 else 0) ∧
    kernelConstraintMatrix ρ (.inr q) col =
      (if col.1.2.val ≤ q.val ∧ q.val < (rightCenter ρ col.1.1 col.1.2).val then -1 else 0) := by
  simp [kernelConstraintMatrix, hji.not_gt]

private lemma consecutive_row_inl {n : ℕ} (q : Fin (n - 1)) (x : VarIdx n → ℝ) :
    (consecutiveConstraintMatrix n *ᵥ x) (.inl q) =
      (spineCoordOfVar x (varSucc q) - spineCoordOfVar x (varCast q)) +
        (legCoordOfVar x (varSucc q) - legCoordOfVar x (varCast q)) := by
  simp only [Matrix.mulVec, dotProduct, consecutiveConstraintMatrix, Fintype.sum_sum_type,
    sub_mul, Finset.sum_sub_distrib]
  have hs1 : (∑ r : Fin (n - 1), (if r = q then (1 : ℝ) else 0) * x (.inl r)) = x (.inl q) := by
    simp
  have hl1 : (∑ r : Fin (n - 1), (if r = q then (1 : ℝ) else 0) * x (.inr r)) = x (.inr q) := by
    simp
  have hs2 : (∑ r : Fin (n - 1), (if r.val + 1 = q.val then (1 : ℝ) else 0) * x (.inl r)) =
      spineCoordOfVar x (varCast q) := by
    by_cases hq : q.val = 0
    · have hnone : ∀ r : Fin (n - 1), r.val + 1 ≠ q.val := fun r ↦ by omega
      simp [spineCoordOfVar, varCast, hq]
    · let r₀ : Fin (n - 1) := ⟨q.val - 1, by omega⟩
      have huniq : ∀ r : Fin (n - 1), (r.val + 1 = q.val) ↔ r = r₀ := fun r ↦ by
        simp only [Fin.ext_iff, r₀]; omega
      simp only [huniq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [spineCoordOfVar, varCast, hq, r₀]
  have hl2 : (∑ r : Fin (n - 1), (if r.val + 1 = q.val then (1 : ℝ) else 0) * x (.inr r)) =
      legCoordOfVar x (varCast q) := by
    by_cases hq : q.val = 0
    · simp [legCoordOfVar, varCast, hq]
    · let r₀ : Fin (n - 1) := ⟨q.val - 1, by omega⟩
      have huniq : ∀ r : Fin (n - 1), (r.val + 1 = q.val) ↔ r = r₀ := fun r ↦ by
        simp only [Fin.ext_iff, r₀]; omega
      simp only [huniq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [legCoordOfVar, varCast, hq, r₀]
  rw [hs1, hl1, hs2, hl2, spineCoordOfVar_succ, legCoordOfVar_succ]

private lemma consecutive_row_inr {n : ℕ} (q : Fin (n - 1)) (x : VarIdx n → ℝ) :
    (consecutiveConstraintMatrix n *ᵥ x) (.inr q) =
      (spineCoordOfVar x (varSucc q) - spineCoordOfVar x (varCast q)) -
        (legCoordOfVar x (varSucc q) - legCoordOfVar x (varCast q)) := by
  simp only [Matrix.mulVec, dotProduct, consecutiveConstraintMatrix, Fintype.sum_sum_type,
    neg_sub, sub_mul, Finset.sum_sub_distrib]
  have hs1 : (∑ r : Fin (n - 1), (if r = q then (1 : ℝ) else 0) * x (.inl r)) = x (.inl q) := by
    simp
  have hl1 : (∑ r : Fin (n - 1), (if r = q then (1 : ℝ) else 0) * x (.inr r)) = x (.inr q) := by
    simp
  have hs2 : (∑ r : Fin (n - 1), (if r.val + 1 = q.val then (1 : ℝ) else 0) * x (.inl r)) =
      spineCoordOfVar x (varCast q) := by
    by_cases hq : q.val = 0
    · simp [spineCoordOfVar, varCast, hq]
    · let r₀ : Fin (n - 1) := ⟨q.val - 1, by omega⟩
      have huniq : ∀ r : Fin (n - 1), (r.val + 1 = q.val) ↔ r = r₀ := fun r ↦ by
        simp only [Fin.ext_iff, r₀]; omega
      simp only [huniq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [spineCoordOfVar, varCast, hq, r₀]
  have hl2 : (∑ r : Fin (n - 1), (if r.val + 1 = q.val then (1 : ℝ) else 0) * x (.inr r)) =
      legCoordOfVar x (varCast q) := by
    by_cases hq : q.val = 0
    · simp [legCoordOfVar, varCast, hq]
    · let r₀ : Fin (n - 1) := ⟨q.val - 1, by omega⟩
      have huniq : ∀ r : Fin (n - 1), (r.val + 1 = q.val) ↔ r = r₀ := fun r ↦ by
        simp only [Fin.ext_iff, r₀]; omega
      simp only [huniq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [legCoordOfVar, varCast, hq, r₀]
  rw [hs1, hl1, hs2, hl2, spineCoordOfVar_succ, legCoordOfVar_succ]
  ring

private lemma telescoping_interval_sum {n : ℕ} (f : Fin n → ℝ) {a b : Fin n} (hab : a ≤ b) :
    (∑ q : Fin (n - 1),
      if a.val ≤ q.val ∧ q.val < b.val then f (varSucc q) - f (varCast q) else 0) =
      f b - f a := by
  induction hb : b.val generalizing b with
  | zero =>
    have ha : a = b := Fin.ext (by have := Fin.le_def.mp hab; omega)
    subst ha
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [sub_self]
      exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    · let b' : Fin n := ⟨k, by omega⟩
      have hab' : a ≤ b' := Fin.le_def.mpr (by have := Fin.lt_def.mp hlt; dsimp [b']; omega)
      let q₀ : Fin (n - 1) := ⟨k, by omega⟩
      have hsplit : ∀ q : Fin (n - 1),
          (if a.val ≤ q.val ∧ q.val < k + 1 then f (varSucc q) - f (varCast q) else 0) =
          (if a.val ≤ q.val ∧ q.val < b'.val then f (varSucc q) - f (varCast q) else 0) +
          (if q = q₀ then f b - f b' else 0) := by
        intro q
        by_cases hq : q.val = k
        · have hq_eq : q = q₀ := Fin.ext hq
          have ha_le : a.val ≤ k := Fin.le_def.mp hab'
          have hq_succ : varSucc q = b := Fin.ext (by simp [varSucc, hq, hb])
          have hq_cast : varCast q = b' := Fin.ext (by simp [varCast, hq, b'])
          have hcond1 : a.val ≤ q.val ∧ q.val < k + 1 := by omega
          have hcond2 : ¬ (a.val ≤ q.val ∧ q.val < b'.val) := by dsimp [b']; omega
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond1)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond2 h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hq_eq)), hq_succ, hq_cast, zero_add]
        · have hq_ne : q ≠ q₀ := fun h ↦ hq (congrArg Fin.val h)
          have hiff : (a.val ≤ q.val ∧ q.val < k + 1) ↔ (a.val ≤ q.val ∧ q.val < b'.val) := by
            dsimp [b']; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hq_ne h)), add_zero]
          exact if_congr hiff rfl rfl
      rw [Finset.sum_congr rfl fun q _ ↦ hsplit q]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ q₀ (fun _ ↦ f b - f b'),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ _))), ih hab' rfl]
      ring

private lemma sum_ite_one_mul {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) :
    (∑ q : α, (if P q then (1 : ℝ) else 0) * f q) = ∑ q : α, if P q then f q else 0 :=
  Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring

private lemma sum_ite_neg_mul {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) :
    (∑ q : α, (if P q then (-1 : ℝ) else 0) * f q) = -(∑ q : α, if P q then f q else 0) := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring

private lemma sum_ite_add {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f g : α → ℝ) :
    (∑ q : α, if P q then f q + g q else 0) =
      (∑ q : α, if P q then f q else 0) + (∑ q : α, if P q then g q else 0) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring

private lemma sum_ite_sub {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f g : α → ℝ) :
    (∑ q : α, if P q then f q - g q else 0) =
      (∑ q : α, if P q then f q else 0) - (∑ q : α, if P q then g q else 0) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring

private lemma pairConstraintEval_eq_kernel_dot {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) (x : VarIdx n → ℝ) :
    pairConstraintEval ρ col.1.1 col.1.2 x =
      -(dotProduct (fun r ↦ kernelConstraintMatrix ρ r col)
        (consecutiveConstraintMatrix n *ᵥ x)) := by
  simp only [dotProduct, Fintype.sum_sum_type]
  by_cases hij : col.1.1 < col.1.2
  · simp only [pairConstraintEval, hij, ↓reduceIte, kernelConstraintMatrix]
    set c := leftCenter ρ col.1.1 col.1.2
    have hic : col.1.1 ≤ c := le_leftCenter ρ col.1.1 col.1.2
    have hcj : c ≤ col.1.2 := leftCenter_le ρ hij.le
    have h1 : (∑ q : Fin (n - 1),
        (if c.val ≤ q.val ∧ q.val < col.1.2.val then (-1 : ℝ) else 0) *
          (consecutiveConstraintMatrix n *ᵥ x) (.inl q)) =
        -((spineCoordOfVar x col.1.2 - spineCoordOfVar x c) +
          (legCoordOfVar x col.1.2 - legCoordOfVar x c)) := by
      simp_rw [consecutive_row_inl]
      rw [sum_ite_neg_mul, sum_ite_add, telescoping_interval_sum (spineCoordOfVar x) hcj,
        telescoping_interval_sum (legCoordOfVar x) hcj]
    have h2 : (∑ q : Fin (n - 1),
        (if col.1.1.val ≤ q.val ∧ q.val < c.val then (1 : ℝ) else 0) *
          (consecutiveConstraintMatrix n *ᵥ x) (.inr q)) =
        (spineCoordOfVar x c - spineCoordOfVar x col.1.1) -
          (legCoordOfVar x c - legCoordOfVar x col.1.1) := by
      simp_rw [consecutive_row_inr]
      rw [sum_ite_one_mul, sum_ite_sub, telescoping_interval_sum (spineCoordOfVar x) hic,
        telescoping_interval_sum (legCoordOfVar x) hic]
    rw [h1, h2]
    ring
  · have hji : col.1.2 < col.1.1 := by
      have := col.2
      exact Fin.lt_def.mpr (by omega)
    simp only [pairConstraintEval, hij, ↓reduceIte, kernelConstraintMatrix]
    set r := rightCenter ρ col.1.1 col.1.2
    have hjr : col.1.2 ≤ r := le_rightCenter ρ hji.le
    have hri : r ≤ col.1.1 := rightCenter_le ρ col.1.1 col.1.2
    have h1 : (∑ q : Fin (n - 1),
        (if r.val ≤ q.val ∧ q.val < col.1.1.val then (1 : ℝ) else 0) *
          (consecutiveConstraintMatrix n *ᵥ x) (.inl q)) =
        (spineCoordOfVar x col.1.1 - spineCoordOfVar x r) +
          (legCoordOfVar x col.1.1 - legCoordOfVar x r) := by
      simp_rw [consecutive_row_inl]
      rw [sum_ite_one_mul, sum_ite_add, telescoping_interval_sum (spineCoordOfVar x) hri,
        telescoping_interval_sum (legCoordOfVar x) hri]
    have h2 : (∑ q : Fin (n - 1),
        (if col.1.2.val ≤ q.val ∧ q.val < r.val then (-1 : ℝ) else 0) *
          (consecutiveConstraintMatrix n *ᵥ x) (.inr q)) =
        -((spineCoordOfVar x r - spineCoordOfVar x col.1.2) -
          (legCoordOfVar x r - legCoordOfVar x col.1.2)) := by
      simp_rw [consecutive_row_inr]
      rw [sum_ite_neg_mul, sum_ite_sub, telescoping_interval_sum (spineCoordOfVar x) hjr,
        telescoping_interval_sum (legCoordOfVar x) hjr]
    rw [h1, h2]
    ring

private lemma consecutive_transpose_mul_kernel {n : ℕ} (ρ : Fin n → Fin n → ℝ) :
    (consecutiveConstraintMatrix n)ᵀ * kernelConstraintMatrix ρ =
      -(nonConsecutiveConstraintMatrix ρ)ᵀ := by
  ext c col
  have h1 := pairConstraintEval_eq_kernel_dot ρ col (Pi.single c 1)
  have h2 : ((consecutiveConstraintMatrix n)ᵀ * kernelConstraintMatrix ρ) c col =
      dotProduct (fun r ↦ kernelConstraintMatrix ρ r col)
        (consecutiveConstraintMatrix n *ᵥ Pi.single c 1) := by
    rw [Matrix.mul_apply, Matrix.mulVec_single, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [mul_comm]
  have h3 : (-(nonConsecutiveConstraintMatrix ρ)ᵀ) c col =
      -(pairConstraintEval ρ col.1.1 col.1.2 (Pi.single c 1)) := rfl
  rw [h2, h3, h1, neg_neg]

private lemma consecutive_transpose_injective {n : ℕ} {yB : VarIdx n → ℝ}
    (hy : (consecutiveConstraintMatrix n)ᵀ *ᵥ yB = 0) : yB = 0 := by
  have hy_inl : ∀ q : Fin (n - 1), yB (.inl q) + yB (.inr q) =
      if hq : q.val + 1 < n - 1 then
        yB (.inl ⟨q.val + 1, hq⟩) + yB (.inr ⟨q.val + 1, hq⟩)
      else 0 := by
    intro q
    have hrow := congrFun hy (.inl q)
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, consecutiveConstraintMatrix,
      Fintype.sum_sum_type, Pi.zero_apply] at hrow
    simp only [sub_mul, Finset.sum_sub_distrib] at hrow
    have ha : (∑ x : Fin (n - 1), (if q = x then (1 : ℝ) else 0) * yB (.inl x)) = yB (.inl q) := by
      simp
    have hb : (∑ x : Fin (n - 1), (if q = x then (1 : ℝ) else 0) * yB (.inr x)) = yB (.inr q) := by
      simp
    rw [ha, hb] at hrow
    by_cases hq : q.val + 1 < n - 1
    · let q' : Fin (n - 1) := ⟨q.val + 1, hq⟩
      have huniq : ∀ x : Fin (n - 1), (q.val + 1 = x.val) ↔ x = q' := fun x ↦ by
        simp only [Fin.ext_iff, q']; omega
      simp only [huniq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hq, ↓reduceDIte] at hrow ⊢
      linarith
    · have hnone : ∀ x : Fin (n - 1), q.val + 1 ≠ x.val := fun x ↦ by omega
      simp only [hnone, ↓reduceIte, zero_mul, Finset.sum_const_zero, sub_zero, hq,
        ↓reduceDIte] at hrow ⊢
      linarith
  have hy_inr : ∀ q : Fin (n - 1), yB (.inl q) - yB (.inr q) =
      if hq : q.val + 1 < n - 1 then
        yB (.inl ⟨q.val + 1, hq⟩) - yB (.inr ⟨q.val + 1, hq⟩)
      else 0 := by
    intro q
    have hrow := congrFun hy (.inr q)
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, consecutiveConstraintMatrix,
      Fintype.sum_sum_type, Pi.zero_apply] at hrow
    simp only [sub_mul, neg_sub, Finset.sum_sub_distrib] at hrow
    have ha : (∑ x : Fin (n - 1), (if q = x then (1 : ℝ) else 0) * yB (.inl x)) = yB (.inl q) := by
      simp
    have hb : (∑ x : Fin (n - 1), (if q = x then (1 : ℝ) else 0) * yB (.inr x)) = yB (.inr q) := by
      simp
    rw [ha, hb] at hrow
    by_cases hq : q.val + 1 < n - 1
    · let q' : Fin (n - 1) := ⟨q.val + 1, hq⟩
      have huniq : ∀ x : Fin (n - 1), (q.val + 1 = x.val) ↔ x = q' := fun x ↦ by
        simp only [Fin.ext_iff, q']; omega
      simp only [huniq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hq, ↓reduceDIte] at hrow ⊢
      linarith
    · have hnone : ∀ x : Fin (n - 1), q.val + 1 ≠ x.val := fun x ↦ by omega
      simp only [hnone, ↓reduceIte, zero_mul, Finset.sum_const_zero, sub_zero, hq,
        ↓reduceDIte] at hrow ⊢
      linarith
  have hback : ∀ d : ℕ, ∀ q : Fin (n - 1), q.val + d = n - 1 →
      yB (.inl q) = 0 ∧ yB (.inr q) = 0 := by
    intro d
    induction d with
    | zero =>
      intro q hq
      omega
    | succ d ih =>
      intro q hq
      by_cases hnext : q.val + 1 < n - 1
      · obtain ⟨h1, h2⟩ := ih ⟨q.val + 1, hnext⟩ (by dsimp; omega)
        have ha := hy_inl q
        have hb := hy_inr q
        simp only [hnext, ↓reduceDIte, h1, h2, add_zero, sub_zero] at ha hb
        exact ⟨by linarith, by linarith⟩
      · have ha := hy_inl q
        have hb := hy_inr q
        simp only [hnext, ↓reduceDIte] at ha hb
        exact ⟨by linarith, by linarith⟩
  ext (q | q)
  · exact (hback ((n - 1) - q.val) q (by omega)).1
  · exact (hback ((n - 1) - q.val) q (by omega)).2

/-- Feasibility predicate for the reduced kernel system `(LP-S)`: there exists a nonzero
nonnegative vector `y_N : NonConsecPair n → ℝ` such that `Y_S *ᵥ y_N ≥ 0`. -/
def KernelLPFeasible {n : ℕ} (ρ : Fin n → Fin n → ℝ) : Prop :=
  ∃ yN : NonConsecPair n → ℝ,
    (∀ col : NonConsecPair n, 0 ≤ yN col) ∧
    yN ≠ 0 ∧
    ∀ row : VarIdx n, 0 ≤ (kernelConstraintMatrix ρ *ᵥ yN) row

/-- Definitional unfolding of `KernelLPFeasible`. -/
theorem kernelLPFeasible_def {n : ℕ} (ρ : Fin n → Fin n → ℝ) :
    KernelLPFeasible ρ =
      (∃ yN : NonConsecPair n → ℝ,
        (∀ col : NonConsecPair n, 0 ≤ yN col) ∧
        yN ≠ 0 ∧
        ∀ row : VarIdx n, 0 ≤ (kernelConstraintMatrix ρ *ᵥ yN) row) :=
  rfl

@[simp, grind =]
theorem kernelLPFeasible_iff {n : ℕ} (ρ : Fin n → Fin n → ℝ) :
    KernelLPFeasible ρ ↔
      ∃ yN : NonConsecPair n → ℝ,
        (∀ col : NonConsecPair n, 0 ≤ yN col) ∧
        yN ≠ 0 ∧
        ∀ row : VarIdx n, 0 ≤ (kernelConstraintMatrix ρ *ᵥ yN) row :=
  Iff.rfl

private lemma spineCoordOfVar_sum_single {n : ℕ} (x : VarIdx n → ℝ) (k : Fin n) :
    spineCoordOfVar x k =
      ∑ c : VarIdx n, x c * spineCoordOfVar (Pi.single c 1) k := by
  simp only [spineCoordOfVar, Fintype.sum_sum_type]
  by_cases hk : k.val = 0
  · simp [hk]
  · simp [hk, Pi.single_apply]

private lemma legCoordOfVar_sum_single {n : ℕ} (x : VarIdx n → ℝ) (k : Fin n) :
    legCoordOfVar x k =
      ∑ c : VarIdx n, x c * legCoordOfVar (Pi.single c 1) k := by
  simp only [legCoordOfVar, Fintype.sum_sum_type]
  by_cases hk : k.val = 0
  · simp [hk]
  · simp [hk, Pi.single_apply]

private lemma centerConstraintMatrix_mulVec {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (x : VarIdx n → ℝ) (p : OffDiagPair n) :
    (centerConstraintMatrix ρ *ᵥ x) p = pairConstraintEval ρ p.1.1 p.1.2 x := by
  simp only [Matrix.mulVec, dotProduct, centerConstraintMatrix, pairConstraintEval]
  by_cases hij : p.1.1 < p.1.2
  · simp only [hij, ↓reduceIte]
    rw [spineCoordOfVar_sum_single x p.1.1, spineCoordOfVar_sum_single x p.1.2,
      spineCoordOfVar_sum_single x (leftCenter ρ p.1.1 p.1.2),
      legCoordOfVar_sum_single x p.1.1, legCoordOfVar_sum_single x p.1.2]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  · simp only [hij, ↓reduceIte]
    rw [spineCoordOfVar_sum_single x p.1.2, spineCoordOfVar_sum_single x p.1.1,
      spineCoordOfVar_sum_single x (rightCenter ρ p.1.1 p.1.2),
      legCoordOfVar_sum_single x p.1.2, legCoordOfVar_sum_single x p.1.1]
    simp only [Finset.mul_sum]
    have h_eq : ∀ c : VarIdx n,
        (-spineCoordOfVar (Pi.single c 1) p.1.2 - spineCoordOfVar (Pi.single c 1) p.1.1 +
            2 * spineCoordOfVar (Pi.single c 1) (rightCenter ρ p.1.1 p.1.2) +
          legCoordOfVar (Pi.single c 1) p.1.2 - legCoordOfVar (Pi.single c 1) p.1.1) * x c =
        -(x c * spineCoordOfVar (Pi.single c 1) p.1.2) -
          x c * spineCoordOfVar (Pi.single c 1) p.1.1 +
          2 * (x c * spineCoordOfVar (Pi.single c 1) (rightCenter ρ p.1.1 p.1.2)) +
          x c * legCoordOfVar (Pi.single c 1) p.1.2 -
          x c * legCoordOfVar (Pi.single c 1) p.1.1 := fun c ↦ by ring
    rw [Finset.sum_congr rfl fun c _ ↦ h_eq c, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

private lemma centerFeasible_iff_matrix_pos {n : ℕ} (ρ : Fin n → Fin n → ℝ) :
    CenterFeasible ρ ↔
      ∃ x : VarIdx n → ℝ, ∀ p : OffDiagPair n, 0 < (centerConstraintMatrix ρ *ᵥ x) p := by
  constructor
  · rintro ⟨h, l, hh0, hl0, hsys⟩
    refine ⟨fun | .inl q => h (varSucc q) | .inr q => l (varSucc q), fun p ↦ ?_⟩
    rw [centerConstraintMatrix_mulVec]
    have hsc : spineCoordOfVar (fun | .inl q => h (varSucc q) | .inr q => l (varSucc q)) = h := by
      ext k
      by_cases hk : k.val = 0
      · have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
        have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
        rw [hk0, spineCoordOfVar_zero, hh0 hn]
      · have hk_eq : k = varSucc ⟨k.val - 1, by omega⟩ := Fin.ext (by simp [varSucc]; omega)
        rw [hk_eq, spineCoordOfVar_succ]
    have hlc : legCoordOfVar (fun | .inl q => h (varSucc q) | .inr q => l (varSucc q)) = l := by
      ext k
      by_cases hk : k.val = 0
      · have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
        have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
        rw [hk0, legCoordOfVar_zero, hl0 hn]
      · have hk_eq : k = varSucc ⟨k.val - 1, by omega⟩ := Fin.ext (by simp [varSucc]; omega)
        rw [hk_eq, legCoordOfVar_succ]
    simp only [pairConstraintEval, hsc, hlc]
    by_cases hij : p.1.1 < p.1.2
    · simp only [hij, ↓reduceIte]
      exact (hsys hij).1
    · have hji : p.1.2 < p.1.1 := lt_of_le_of_ne (le_of_not_gt hij) p.2.symm
      simp only [hij, ↓reduceIte]
      exact (hsys hji).2
  · rintro ⟨x, hx⟩
    refine ⟨spineCoordOfVar x, legCoordOfVar x, fun hn ↦ spineCoordOfVar_zero hn x,
      fun hn ↦ legCoordOfVar_zero hn x, fun i j hij ↦ ⟨?_, ?_⟩⟩
    · have h1 := hx ⟨(i, j), hij.ne⟩
      rw [centerConstraintMatrix_mulVec] at h1
      simpa [pairConstraintEval, hij] using h1
    · have h2 := hx ⟨(j, i), hij.ne'⟩
      rw [centerConstraintMatrix_mulVec] at h2
      simpa [pairConstraintEval, hij.not_gt] using h2

private def consecToOffDiag {n : ℕ} : VarIdx n → OffDiagPair n
  | .inl q => ⟨(varCast q, varSucc q), (varCast_lt_varSucc q).ne⟩
  | .inr q => ⟨(varSucc q, varCast q), (varCast_lt_varSucc q).ne'⟩

private def nonConsecToOffDiag {n : ℕ} (p : NonConsecPair n) : OffDiagPair n :=
  ⟨p.1, fun h ↦ by have := p.2; omega⟩

private lemma consecToOffDiag_injective {n : ℕ} : Function.Injective (@consecToOffDiag n) := by
  intro a b hab
  rcases a with q | q <;> rcases b with r | r <;>
    simp only [consecToOffDiag, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, varCast,
      varSucc] at hab
  · exact congrArg Sum.inl (Fin.ext hab.1)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext hab.2)

private lemma nonConsecToOffDiag_injective {n : ℕ} :
    Function.Injective (@nonConsecToOffDiag n) := fun _ _ h ↦
  Subtype.ext (congrArg (fun x : OffDiagPair n ↦ x.1) h)

private lemma offDiag_partition {n : ℕ} (p : OffDiagPair n) :
    (∃ r : VarIdx n, consecToOffDiag r = p) ∨
      (∃ col : NonConsecPair n, nonConsecToOffDiag col = p) := by
  have hne : p.1.1.val ≠ p.1.2.val := fun h ↦ p.2 (Fin.ext h)
  by_cases h1 : p.1.1.val + 1 = p.1.2.val
  · left
    refine ⟨.inl ⟨p.1.1.val, by omega⟩, Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext h1))⟩
  · by_cases h2 : p.1.2.val + 1 = p.1.1.val
    · left
      refine ⟨.inr ⟨p.1.2.val, by omega⟩, Subtype.ext (Prod.ext (Fin.ext h2) (Fin.ext rfl))⟩
    · right
      refine ⟨⟨p.1, by omega⟩, Subtype.ext rfl⟩

private lemma offDiag_disjoint {n : ℕ} (r : VarIdx n) (col : NonConsecPair n) :
    consecToOffDiag r ≠ nonConsecToOffDiag col := by
  intro h
  have hv := congrArg (fun x : OffDiagPair n ↦ x.1) h
  have hcol : col.1.1.val + 1 < col.1.2.val ∨ col.1.2.val + 1 < col.1.1.val := col.2
  rcases r with q | q
  · have h1 : q.val = col.1.1.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) hv
    have h2 : q.val + 1 = col.1.2.val := congrArg (fun p : Fin n × Fin n ↦ p.2.val) hv
    omega
  · have h1 : q.val + 1 = col.1.1.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) hv
    have h2 : q.val = col.1.2.val := congrArg (fun p : Fin n × Fin n ↦ p.2.val) hv
    omega

private lemma center_row_consecToOffDiag {n : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hρ : IsDissimilarity ρ) (r : VarIdx n) :
    centerConstraintMatrix ρ (consecToOffDiag r) = consecutiveConstraintMatrix n r := by
  ext c
  have h1 : centerConstraintMatrix ρ (consecToOffDiag r) c =
      (centerConstraintMatrix ρ *ᵥ Pi.single c 1) (consecToOffDiag r) := by
    rw [Matrix.mulVec_single]
    simp
  have h2 : consecutiveConstraintMatrix n r c =
      (consecutiveConstraintMatrix n *ᵥ Pi.single c 1) r := by
    rw [Matrix.mulVec_single]
    simp
  rw [h1, h2, centerConstraintMatrix_mulVec]
  rcases r with q | q
  · rw [consecutive_row_inl]
    have hlt := varCast_lt_varSucc q
    have hlc : leftCenter ρ (varCast q) (varSucc q) = varCast q := leftCenter_succ hρ q
    simp [consecToOffDiag, pairConstraintEval, hlt, hlc]
    ring
  · rw [consecutive_row_inr]
    have hlt := varCast_lt_varSucc q
    have hrc : rightCenter ρ (varSucc q) (varCast q) = varSucc q := rightCenter_succ hρ q
    simp [consecToOffDiag, pairConstraintEval, hlt.not_gt, hrc]
    ring

private lemma center_row_nonConsecToOffDiag {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) :
    centerConstraintMatrix ρ (nonConsecToOffDiag col) = nonConsecutiveConstraintMatrix ρ col :=
  rfl

/-- **Kernel Characterization of Caterpillar Valid Drawings (`(LP-S)`)**: a finite
strict Robinson space `(Fin n, ρ, <)` admits a valid drawing in a caterpillar if and only if the
kernel feasibility system `Y_S y_N ≥ 0, y_N ≥ 0, y_N ≠ 0` (`KernelLPFeasible ρ`) is infeasible. -/
theorem admitsCaterpillarValidDrawing_iff_not_kernelLPFeasible {n : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·)) :
    AdmitsCaterpillarValidDrawing ρ ↔ ¬ KernelLPFeasible ρ := by
  rw [admitsCaterpillarValidDrawing_iff_centerFeasible hS hR, centerFeasible_iff_matrix_pos,
    gordan_alternative]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨y, hy_nonneg, hy_ne, hy_ker⟩
    let yB : VarIdx n → ℝ := fun r ↦ y (consecToOffDiag r)
    let yN : NonConsecPair n → ℝ := fun col ↦ y (nonConsecToOffDiag col)
    have hker_split : (consecutiveConstraintMatrix n)ᵀ *ᵥ yB +
        (nonConsecutiveConstraintMatrix ρ)ᵀ *ᵥ yN = 0 := by
      ext c
      have hc := congrFun hy_ker c
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.add_apply,
        Pi.zero_apply] at hc ⊢
      have hpart : ∀ p : OffDiagPair n, y p * centerConstraintMatrix ρ p c =
          (∑ r : VarIdx n, if consecToOffDiag r = p then
            yB r * consecutiveConstraintMatrix n r c else 0) +
          (∑ col : NonConsecPair n, if nonConsecToOffDiag col = p then
            yN col * nonConsecutiveConstraintMatrix ρ col c else 0) := by
        intro p
        rcases offDiag_partition p with ⟨r₀, hr₀⟩ | ⟨col₀, hcol₀⟩
        · have hdisj : ∀ col : NonConsecPair n, nonConsecToOffDiag col ≠ p :=
            fun col h ↦ offDiag_disjoint r₀ col (hr₀.trans h.symm)
          have huniq : ∀ r : VarIdx n, consecToOffDiag r = p ↔ r = r₀ :=
            fun r ↦ ⟨fun h ↦ consecToOffDiag_injective (h.trans hr₀.symm), fun h ↦ h ▸ hr₀⟩
          simp only [hdisj, ↓reduceIte, Finset.sum_const_zero, add_zero, huniq,
            Finset.sum_ite_eq', Finset.mem_univ]
          subst hr₀
          simp [yB, center_row_consecToOffDiag hS.1]
        · have hdisj : ∀ r : VarIdx n, consecToOffDiag r ≠ p :=
            fun r h ↦ offDiag_disjoint r col₀ (h.trans hcol₀.symm)
          have huniq : ∀ col : NonConsecPair n, nonConsecToOffDiag col = p ↔ col = col₀ :=
            fun col ↦ ⟨fun h ↦ nonConsecToOffDiag_injective (h.trans hcol₀.symm),
              fun h ↦ h ▸ hcol₀⟩
          simp only [hdisj, ↓reduceIte, Finset.sum_const_zero, zero_add, huniq,
            Finset.sum_ite_eq', Finset.mem_univ]
          subst hcol₀
          simp [yN, center_row_nonConsecToOffDiag]
      have h1 : ∀ r : VarIdx n, (∑ p : OffDiagPair n,
          if consecToOffDiag r = p then
            yB r * consecutiveConstraintMatrix n r c else 0) =
          yB r * consecutiveConstraintMatrix n r c := fun r ↦ by simp
      have h2 : ∀ col : NonConsecPair n, (∑ p : OffDiagPair n,
          if nonConsecToOffDiag col = p then
            yN col * nonConsecutiveConstraintMatrix ρ col c else 0) =
          yN col * nonConsecutiveConstraintMatrix ρ col c := fun col ↦ by simp
      have hc' : (∑ r : VarIdx n, yB r * consecutiveConstraintMatrix n r c) +
          (∑ col : NonConsecPair n, yN col * nonConsecutiveConstraintMatrix ρ col c) = 0 := by
        rw [Finset.sum_congr rfl fun r _ ↦ (h1 r).symm,
          Finset.sum_congr rfl fun col _ ↦ (h2 col).symm]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        conv_lhs =>
          arg 2
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        rw [← Finset.sum_add_distrib]
        refine (Finset.sum_congr rfl fun p _ ↦ (hpart p).symm).trans ?_
        simpa [mul_comm] using hc
      simpa [mul_comm] using hc'
    have hyB_eq : yB = kernelConstraintMatrix ρ *ᵥ yN := by
      refine sub_eq_zero.mp (consecutive_transpose_injective ?_)
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, consecutive_transpose_mul_kernel,
        Matrix.neg_mulVec, sub_neg_eq_add]
      exact hker_split
    refine ⟨yN, fun col ↦ hy_nonneg _, ?_, fun r ↦ ?_⟩
    · intro hyN0
      have hyB0 : yB = 0 := by rw [hyB_eq, hyN0, Matrix.mulVec_zero]
      apply hy_ne
      ext p
      rcases offDiag_partition p with ⟨r, rfl⟩ | ⟨col, rfl⟩
      · exact congrFun hyB0 r
      · exact congrFun hyN0 col
    · rw [← hyB_eq]
      exact hy_nonneg _
  · rintro ⟨yN, hyN_nonneg, hyN_ne, hyN_pos⟩
    let y : OffDiagPair n → ℝ := fun p ↦
      (∑ r : VarIdx n, if consecToOffDiag r = p then (kernelConstraintMatrix ρ *ᵥ yN) r else 0) +
      (∑ col : NonConsecPair n, if nonConsecToOffDiag col = p then yN col else 0)
    have hy_consec :
        ∀ r : VarIdx n, y (consecToOffDiag r) = (kernelConstraintMatrix ρ *ᵥ yN) r := by
      intro r
      have hdisj : ∀ col : NonConsecPair n, nonConsecToOffDiag col ≠ consecToOffDiag r :=
        fun col h ↦ offDiag_disjoint r col h.symm
      have huniq : ∀ r' : VarIdx n, consecToOffDiag r' = consecToOffDiag r ↔ r' = r :=
        fun r' ↦ ⟨fun h ↦ consecToOffDiag_injective h, fun h ↦ h ▸ rfl⟩
      simp only [y, hdisj, ↓reduceIte, Finset.sum_const_zero, add_zero, huniq,
        Finset.sum_ite_eq', Finset.mem_univ]
    have hy_nonConsec : ∀ col : NonConsecPair n, y (nonConsecToOffDiag col) = yN col := by
      intro col
      have hdisj : ∀ r : VarIdx n, consecToOffDiag r ≠ nonConsecToOffDiag col :=
        fun r h ↦ offDiag_disjoint r col h
      have huniq : ∀ col' : NonConsecPair n,
          nonConsecToOffDiag col' = nonConsecToOffDiag col ↔ col' = col :=
        fun col' ↦ ⟨fun h ↦ nonConsecToOffDiag_injective h, fun h ↦ h ▸ rfl⟩
      simp only [y, hdisj, ↓reduceIte, Finset.sum_const_zero, zero_add, huniq,
        Finset.sum_ite_eq', Finset.mem_univ]
    refine ⟨y, fun p ↦ ?_, ?_, ?_⟩
    · rcases offDiag_partition p with ⟨r, rfl⟩ | ⟨col, rfl⟩
      · rw [hy_consec]; exact hyN_pos r
      · rw [hy_nonConsec]; exact hyN_nonneg col
    · intro hy0
      apply hyN_ne
      ext col
      rw [← hy_nonConsec col, hy0]
      rfl
    · ext c
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply]
      have hpart : ∀ p : OffDiagPair n, y p * centerConstraintMatrix ρ p c =
          (∑ r : VarIdx n, if consecToOffDiag r = p then
            (kernelConstraintMatrix ρ *ᵥ yN) r * consecutiveConstraintMatrix n r c else 0) +
          (∑ col : NonConsecPair n, if nonConsecToOffDiag col = p then
            yN col * nonConsecutiveConstraintMatrix ρ col c else 0) := by
        intro p
        rcases offDiag_partition p with ⟨r₀, rfl⟩ | ⟨col₀, rfl⟩
        · have hdisj : ∀ col : NonConsecPair n, nonConsecToOffDiag col ≠ consecToOffDiag r₀ :=
            fun col h ↦ offDiag_disjoint r₀ col h.symm
          have huniq : ∀ r : VarIdx n, consecToOffDiag r = consecToOffDiag r₀ ↔ r = r₀ :=
            fun r ↦ ⟨fun h ↦ consecToOffDiag_injective h, fun h ↦ h ▸ rfl⟩
          simp only [hy_consec, hdisj, ↓reduceIte, Finset.sum_const_zero, add_zero, huniq,
            Finset.sum_ite_eq', Finset.mem_univ, center_row_consecToOffDiag hS.1]
        · have hdisj : ∀ r : VarIdx n, consecToOffDiag r ≠ nonConsecToOffDiag col₀ :=
            fun r h ↦ offDiag_disjoint r col₀ h
          have huniq : ∀ col : NonConsecPair n,
              nonConsecToOffDiag col = nonConsecToOffDiag col₀ ↔ col = col₀ :=
            fun col ↦ ⟨fun h ↦ nonConsecToOffDiag_injective h, fun h ↦ h ▸ rfl⟩
          simp only [hy_nonConsec, hdisj, ↓reduceIte, Finset.sum_const_zero, zero_add, huniq,
            Finset.sum_ite_eq', Finset.mem_univ, center_row_nonConsecToOffDiag]
      have h1 : ∀ r : VarIdx n, (∑ p : OffDiagPair n,
          if consecToOffDiag r = p then
            (kernelConstraintMatrix ρ *ᵥ yN) r * consecutiveConstraintMatrix n r c else 0) =
          (kernelConstraintMatrix ρ *ᵥ yN) r * consecutiveConstraintMatrix n r c := fun r ↦ by simp
      have h2 : ∀ col : NonConsecPair n, (∑ p : OffDiagPair n,
          if nonConsecToOffDiag col = p then
            yN col * nonConsecutiveConstraintMatrix ρ col c else 0) =
          yN col * nonConsecutiveConstraintMatrix ρ col c := fun col ↦ by simp
      have hsum_eq : ∑ p : OffDiagPair n, centerConstraintMatrix ρ p c * y p =
          ((consecutiveConstraintMatrix n)ᵀ *ᵥ (kernelConstraintMatrix ρ *ᵥ yN)) c +
          ((nonConsecutiveConstraintMatrix ρ)ᵀ *ᵥ yN) c := by
        calc
          ∑ p : OffDiagPair n, centerConstraintMatrix ρ p c * y p
              = ∑ p : OffDiagPair n, y p * centerConstraintMatrix ρ p c :=
                Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
          _ = ∑ p : OffDiagPair n,
                ((∑ r : VarIdx n, if consecToOffDiag r = p then
                  (kernelConstraintMatrix ρ *ᵥ yN) r * consecutiveConstraintMatrix n r c else 0) +
                (∑ col : NonConsecPair n, if nonConsecToOffDiag col = p then
                  yN col * nonConsecutiveConstraintMatrix ρ col c else 0)) :=
                Finset.sum_congr rfl fun p _ ↦ hpart p
          _ = (∑ r : VarIdx n, ∑ p : OffDiagPair n,
                if consecToOffDiag r = p then
                  (kernelConstraintMatrix ρ *ᵥ yN) r * consecutiveConstraintMatrix n r c else 0) +
              (∑ col : NonConsecPair n, ∑ p : OffDiagPair n,
                if nonConsecToOffDiag col = p then
                  yN col * nonConsecutiveConstraintMatrix ρ col c else 0) := by
                rw [Finset.sum_add_distrib]
                congr 1 <;> exact Finset.sum_comm
          _ = ((consecutiveConstraintMatrix n)ᵀ *ᵥ (kernelConstraintMatrix ρ *ᵥ yN)) c +
              ((nonConsecutiveConstraintMatrix ρ)ᵀ *ᵥ yN) c := by
                rw [Finset.sum_congr rfl fun r _ ↦ h1 r, Finset.sum_congr rfl fun col _ ↦ h2 col]
                simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hsum_eq, Matrix.mulVec_mulVec, consecutive_transpose_mul_kernel, Matrix.neg_mulVec,
        Pi.neg_apply, neg_add_cancel]

end KernelCharacterization

end RobinsonSpace

end Papers.arxiv_2602_21023
