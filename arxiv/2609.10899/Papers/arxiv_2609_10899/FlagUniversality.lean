module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Quantitative universality for
   products of i.i.d. random matrices", arXiv:2609.10899, https://arxiv.org/abs/2609.10899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10899.SingleMatrixEstimate

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Quantitative Universality for Telescoping Matrix Tuples and Partial-Product Flags

This module formalizes Section 2.3 of `arXiv:2609.10899`,
establishing total variation universality for telescoping matrix tuples
`(M_1 G_1, G_1⁻¹ M_2 G_2, ..., G_{k-1}⁻¹ M_k G_k)` and joint partial-product statistics
`(f(M_1), f(M_1 M_2), ..., f(M_1 ⋯ M_k))` under right-`SL_N`-invariance.

## Main declarations

* `Papers.arxiv_2609_10899.telescopingTuplePMF_tvDist_le`,
  `Papers.arxiv_2609_10899.telescopingTuplePMF_tvDist_lt`: inductive total variation bound
  `d_TV(telescopingTuplePMF k N H ξ, uniformMatrixTuplePMF R k N) ≤ k * B` (and `< k * B` for
  `0 < k`) over any finite ring `R` and subgroup `H ≤ GL_N(R)`.
* `Papers.arxiv_2609_10899.slTelescopingTuplePMF`,
  `Papers.arxiv_2609_10899.slTelescopingTuplePMF_eq_telescopingTuplePMF`,
  `Papers.arxiv_2609_10899.telescopingTuplePMF_zmod_tvDist_lt`,
  `slTelescopingTuplePMF_zmod_tvDist_lt`: Theorem 2 bounding the total variation distance
  between the `SL_N`
  telescoping `k`-tuple and `k` independent uniform matrices over `ZMod (p ^ a)`.
* `partialProd_rightSLInvariant_tvDist_lt`: Corollary giving joint universality of
  `(f(M_1), f(M_1 M_2), ..., f(M_1 ⋯ M_k))` for any right-`SL_N(ZMod (p ^ a))`-invariant
  statistic `f`.
* `Papers.arxiv_2609_10899.joint_colSpan_cokernel_det_partialProd_tvDist_lt`,
  `Papers.arxiv_2609_10899.cokernel_partialProd_seq_tvDist_lt`,
  `Papers.arxiv_2609_10899.det_partialProd_seq_tvDist_lt`,
  `Papers.arxiv_2609_10899.colSpan_partialProd_seq_tvDist_lt`: Remark 2.3.1 joint and marginal
  universality for sequences of column spans, cokernels, and determinants.
* `Papers.arxiv_2609_10899.flagQuotientTransition`,
  `Papers.arxiv_2609_10899.cokernel_tower_congr_of_colSpanFlag_eq`,
  `Papers.arxiv_2609_10899.colSpanFlag_partialProd_tvDist_lt`: Remark 2.3.2 quantitative
  universality for nested submodule flags and their canonical surjective cokernel quotient towers.
* `Papers.arxiv_2609_10899.cokernel_seq_tvDist_exp_decay_of_singleEst`,
  `Papers.arxiv_2609_10899.cokernel_seq_tvDist_exp_decay_of_lvov`,
  `Papers.arxiv_2609_10899.expGrowingLength`,
  `Papers.arxiv_2609_10899.exists_expGrowing_cokernel_seq_universality`: Remark 2.3.3
  exponential decay of cokernel-sequence total variation distance when `k(N)` grows
  exponentially as `O(‖ξ mod p‖_2^{-N/2})`.

## Source correspondence

* Section 1.2 (`RandomMatrixProducts-FinalDraft.tex`, lines 104–118) and Section 2.3
  (`\label{sec: secondmainargument}`, lines 433–576):
  * `\label{prop: secondmainargument}`: `telescopingTuplePMF_tvDist_le`,
    `telescopingTuplePMF_zmod_tvDist_lt`, `slTelescopingTuplePMF_zmod_tvDist_lt`.
  * `\label{cor: Nested Corollary}`: `partialProd_rightSLInvariant_tvDist_lt`.
  * Remark 2.3.1 (lines 541–546): `joint_colSpan_cokernel_det_partialProd_tvDist_lt`,
    `cokernel_partialProd_seq_tvDist_lt`, `det_partialProd_seq_tvDist_lt`,
    `colSpan_partialProd_seq_tvDist_lt`.
  * Remark 2.3.2 (lines 548–554, 104–118): `flagQuotientTransition`,
    `cokernel_tower_congr_of_colSpanFlag_eq`, `colSpanFlag_partialProd_tvDist_lt`.
  * Remark 2.3.3 (lines 556–576): `cokernel_seq_tvDist_exp_decay_of_singleEst`,
    `cokernel_seq_tvDist_exp_decay_of_lvov`, `expGrowingLength`,
    `exists_expGrowing_cokernel_seq_universality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_10899

open scoped BigOperators ENNReal MatrixGroups
open ProbabilityTheory

section ProductPMFSplitting

/-- Any two `PMF`s on a `Unique` type are equal. -/
theorem pmf_eq_of_unique {α : Type*} [Unique α] (μ ν : PMF α) : μ = ν := by
  ext x
  rw [Unique.eq_default x]
  have h1 := μ.tsum_coe
  have h2 := ν.tsum_coe
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h1 h2
  rw [← Unique.eq_default default] at h1 h2
  exact h1.trans h2.symm

/-- Splitting `prodPMF P` on `Fin (k + 1)` into `prodPMF (fun i : Fin k => P i.castSucc)` and
`P (Fin.last k)` combined via `Fin.snoc`. -/
theorem prodPMF_fin_succ {α : Type*} [Fintype α] {k : ℕ} (P : Fin (k + 1) → PMF α) :
    prodPMF P =
      (prodPMF fun i : Fin k => P i.castSucc).bind fun xs =>
        (P (Fin.last k)).map fun x => Fin.snoc xs x := by
  classical
  ext ys
  rw [prodPMF_apply, Fin.prod_univ_castSucc, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ xs : Fin k → α,
      (prodPMF fun i : Fin k => P i.castSucc) xs *
          ((P (Fin.last k)).map fun x => Fin.snoc xs x) ys =
        if xs = Fin.init ys then
          (∏ i : Fin k, P i.castSucc (ys i.castSucc)) * P (Fin.last k) (ys (Fin.last k))
        else 0 := by
    intro xs
    rw [prodPMF_apply, PMF.map_apply, tsum_fintype]
    by_cases hxs : xs = Fin.init ys
    · subst hxs
      simp only [↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single (ys (Fin.last k))
        (fun x _ hx => by
          have hne : ys ≠ Fin.snoc (Fin.init ys) x := fun heq =>
            hx (by simpa using (congrFun heq (Fin.last k)).symm)
          simp [hne])
        (fun h => False.elim (h (Finset.mem_univ _)))]
      simp [Fin.snoc_init_self]
    · simp only [hxs, ↓reduceIte, mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : ys ≠ Fin.snoc xs x := fun heq => hxs (by
        ext i; simpa [Fin.init] using (congrFun heq i.castSucc).symm)
      simp [hne]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (Fin.init ys) (fun _ _ hxs => by simp [hxs])
    (fun h => False.elim (h (Finset.mem_univ _)))]
  simp

/-- Splitting a constant-marginal `prodPMF` on `Fin (k + 1)` via `Fin.snoc`. -/
theorem prodPMF_const_fin_succ {α : Type*} [Fintype α] (k : ℕ) (Q : PMF α) :
    (prodPMF fun _ : Fin (k + 1) => Q) =
      (prodPMF fun _ : Fin k => Q).bind fun xs => Q.map fun x => Fin.snoc xs x :=
  prodPMF_fin_succ (fun _ : Fin (k + 1) => Q)

/-- Pushing `prodPMF P` forward coordinatewise along `(fun xs i => f i (xs i))` yields
`prodPMF (fun i => (P i).map (f i))`. -/
theorem prodPMF_map_pi {I : Type*} [Fintype I] {α β : I → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (P : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    (prodPMF P).map (fun xs i => f i (xs i)) = prodPMF (fun i => (P i).map (f i)) := by
  classical
  ext ys
  rw [PMF.map_apply, tsum_fintype, prodPMF_apply]
  simp_rw [PMF.map_apply, tsum_fintype, prodPMF_apply]
  symm
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun xs _ => ?_
  by_cases hy : ys = fun i => f i (xs i)
  · subst hy; simp
  · simp only [hy, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ : ∃ i : I, ys i ≠ f i (xs i) := by
      by_contra! hall; exact hy (funext hall)
    have hzero : (if ys i₀ = f i₀ (xs i₀) then P i₀ (xs i₀) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h => False.elim (hi₀ h)
    exact Finset.prod_eq_zero (f := fun i => if ys i = f i (xs i) then P i (xs i) else 0)
      (Finset.mem_univ i₀) hzero

/-- Recursive `Fin.snoc` decomposition of `uniformMatrixTuplePMF R (k + 1) N`. -/
theorem uniformMatrixTuplePMF_succ (R : Type*) [Fintype R] [Nonempty R] (k N : ℕ) :
    uniformMatrixTuplePMF R (k + 1) N =
      (uniformMatrixTuplePMF R k N).bind fun Us =>
        (uniformMatrixPMF N N R).map fun U => Fin.snoc Us U := by
  rw [uniformMatrixTuplePMF_def, uniformMatrixTuplePMF_def]
  exact prodPMF_const_fin_succ k (uniformMatrixPMF N N R)

end ProductPMFSplitting

section TelescopingInduction

/-- Boundary invertible element `g_{k-1}` (or `1` when `k = 0`) of a `k`-tuple `Gs`. -/
private def tupleLastGL {R : Type*} [Ring R] {N : ℕ} (k : ℕ) (Gs : Fin k → GL (Fin N) R) :
    GL (Fin N) R :=
  if hk : 0 < k then Gs ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ else 1

/-- Inductive `Fin.snoc` decomposition of `telescopingTuplePMF (k + 1) N H ξ`. -/
private lemma telescopingTuplePMF_succ
    {R : Type*} [Ring R] [Fintype R]
    (k N : ℕ) (H : Subgroup (GL (Fin N) R)) (ξ : PMF R) :
    let _ : Fintype (GL (Fin N) R) := Fintype.ofFinite _
    telescopingTuplePMF (k + 1) N H ξ =
      ((iidMatrixTuplePMF k N ξ).bind fun Ms =>
        (prodPMF fun _ : Fin k => haarSubgroupPMF H).map fun Gs =>
          (telescopingTuple Ms Gs, tupleLastGL k Gs)).bind fun p =>
        ((iidMatrixPMF N N ξ).bind fun M_last =>
          (haarSubgroupPMF H).map fun G_last => M_last * G_last.val).map fun Y =>
          Fin.snoc (α := fun _ => Matrix (Fin N) (Fin N) R) p.1 ((p.2)⁻¹.val * Y) := by
  intro _
  classical
  have hhaar :=
    @prodPMF_const_fin_succ (GL (Fin N) R) (Fintype.ofFinite _) k (haarSubgroupPMF H)
  rw [telescopingTuplePMF_def, iidMatrixTuplePMF_def,
    prodPMF_const_fin_succ k (iidMatrixPMF N N ξ), PMF.bind_bind,
    iidMatrixTuplePMF_def, PMF.bind_bind]
  refine congrArg (PMF.bind (prodPMF fun _ : Fin k => iidMatrixPMF N N ξ)) (funext fun Ms => ?_)
  rw [hhaar]
  simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg (PMF.bind (iidMatrixPMF N N ξ)) (funext fun M_last => ?_)
  refine congrArg (PMF.bind (prodPMF fun _ : Fin k => haarSubgroupPMF H)) (funext fun Gs => ?_)
  refine congrArg (PMF.bind (haarSubgroupPMF H)) (funext fun G_last => ?_)
  congr 1
  ext G_last
  rw [telescopingTuple_snoc]
  simp [tupleLastGL, Matrix.mul_assoc]

/-- One-step inductive inequality for `telescopingTuplePMF` in total variation distance. -/
theorem telescopingTuplePMF_step_tvDist_le
    {R : Type*} [Ring R] [Fintype R] [Nontrivial R]
    (k N : ℕ) (H : Subgroup (GL (Fin N) R)) (ξ : PMF R) :
    pmfTvDist (telescopingTuplePMF (k + 1) N H ξ) (uniformMatrixTuplePMF R (k + 1) N) ≤
      pmfTvDist
        ((iidMatrixPMF N N ξ).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val)
        (uniformMatrixPMF N N R) +
      pmfTvDist (telescopingTuplePMF k N H ξ) (uniformMatrixTuplePMF R k N) := by
  classical
  let ρ : PMF ((Fin k → Matrix (Fin N) (Fin N) R) × GL (Fin N) R) :=
    (iidMatrixTuplePMF k N ξ).bind fun Ms =>
      (prodPMF fun _ : Fin k => haarSubgroupPMF H).map fun Gs =>
        (telescopingTuple Ms Gs, tupleLastGL k Gs)
  let μ : PMF (Matrix (Fin N) (Fin N) R) :=
    (iidMatrixPMF N N ξ).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val
  let ν : PMF (Matrix (Fin N) (Fin N) R) := uniformMatrixPMF N N R
  let snocMat (Xs : Fin k → Matrix (Fin N) (Fin N) R) (Z : Matrix (Fin N) (Fin N) R) :
      Fin (k + 1) → Matrix (Fin N) (Fin N) R :=
    Fin.snoc (α := fun _ => Matrix (Fin N) (Fin N) R) Xs Z
  let f : ((Fin k → Matrix (Fin N) (Fin N) R) × GL (Fin N) R) →
      Matrix (Fin N) (Fin N) R → (Fin (k + 1) → Matrix (Fin N) (Fin N) R) :=
    fun p Y => snocMat p.1 ((p.2)⁻¹.val * Y)
  have hmid :
      (ρ.bind fun p => ν.map (f p)) =
        ν.bind fun Z => (telescopingTuplePMF k N H ξ).map fun Xs => snocMat Xs Z := by
    have hinner : ∀ p : (Fin k → Matrix (Fin N) (Fin N) R) × GL (Fin N) R,
        ν.map (f p) = ν.map fun Z => snocMat p.1 Z := by
      intro p
      have hcomp : f p = (fun Z => snocMat p.1 Z) ∘ (fun Y => (p.2)⁻¹.val * Y) := rfl
      rw [hcomp, ← PMF.map_comp, uniformMatrixPMF_map_mul_gl_left N N (p.2)⁻¹]
    simp_rw [hinner]
    have hfst : ρ.map Prod.fst = telescopingTuplePMF k N H ξ := by
      rw [telescopingTuplePMF_def]
      dsimp [ρ]
      rw [PMF.map_bind]
      refine congrArg (PMF.bind (iidMatrixTuplePMF k N ξ)) (funext fun Ms => ?_)
      rw [PMF.map_comp]
      rfl
    rw [← hfst]
    simp only [PMF.map_comp, Function.comp_def]
    change (ρ.bind fun p => ν.bind fun Z => PMF.pure (snocMat p.1 Z)) =
      ν.bind fun Z => ρ.bind fun p => PMF.pure (snocMat p.1 Z)
    rw [PMF.bind_comm]
  have hunif :
      uniformMatrixTuplePMF R (k + 1) N =
        ν.bind fun Z => (uniformMatrixTuplePMF R k N).map fun Us => snocMat Us Z := by
    rw [uniformMatrixTuplePMF_succ]
    change ((uniformMatrixTuplePMF R k N).bind fun Us =>
        ν.bind fun Z => PMF.pure (snocMat Us Z)) =
      ν.bind fun Z => (uniformMatrixTuplePMF R k N).bind fun Us => PMF.pure (snocMat Us Z)
    rw [PMF.bind_comm]
  have hstep1 : pmfTvDist (telescopingTuplePMF (k + 1) N H ξ) (ρ.bind fun p => ν.map (f p)) ≤
      pmfTvDist μ ν := by
    rw [telescopingTuplePMF_succ k N H ξ]
    exact pmfTvDist_bind_map_le ρ μ ν f
  have hstep2 :
      pmfTvDist (ρ.bind fun p => ν.map (f p)) (uniformMatrixTuplePMF R (k + 1) N) ≤
        pmfTvDist (telescopingTuplePMF k N H ξ) (uniformMatrixTuplePMF R k N) := by
    rw [hmid, hunif]
    exact pmfTvDist_bind_map_le ν
      (telescopingTuplePMF k N H ξ) (uniformMatrixTuplePMF R k N) (fun Z Xs => snocMat Xs Z)
  exact (pmfTvDist_triangle _ _ _).trans (add_le_add hstep1 hstep2)

/-- Inductive total variation bound for `telescopingTuplePMF` over any finite ring `R` and
subgroup `H ≤ GL_N(R)`: if a single randomized matrix `M * g` has TV distance `≤ B` from uniform,
then the `k`-tuple has TV distance `≤ k * B`. -/
theorem telescopingTuplePMF_tvDist_le
    {R : Type*} [Ring R] [Fintype R] [Nontrivial R]
    (k N : ℕ) (H : Subgroup (GL (Fin N) R)) (ξ : PMF R) {B : ℝ}
    (hB : pmfTvDist
      ((iidMatrixPMF N N ξ).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val)
      (uniformMatrixPMF N N R) ≤ B) :
    pmfTvDist (telescopingTuplePMF k N H ξ) (uniformMatrixTuplePMF R k N) ≤ (k : ℝ) * B := by
  induction k with
  | zero =>
      rw [pmf_eq_of_unique (telescopingTuplePMF 0 N H ξ) (uniformMatrixTuplePMF R 0 N),
        pmfTvDist_self]
      simp
  | succ m ih =>
      have hstep := telescopingTuplePMF_step_tvDist_le m N H ξ
      push_cast
      linarith

/-- Strict inductive total variation bound for `telescopingTuplePMF` when `0 < k` and the
single-matrix TV distance is strictly less than `B`. -/
theorem telescopingTuplePMF_tvDist_lt
    {R : Type*} [Ring R] [Fintype R] [Nontrivial R]
    {k N : ℕ} (hk : 0 < k) (H : Subgroup (GL (Fin N) R)) (ξ : PMF R) {B : ℝ}
    (hB : pmfTvDist
      ((iidMatrixPMF N N ξ).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val)
      (uniformMatrixPMF N N R) < B) :
    pmfTvDist (telescopingTuplePMF k N H ξ) (uniformMatrixTuplePMF R k N) < (k : ℝ) * B := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ m =>
      have hstep := telescopingTuplePMF_step_tvDist_le m N H ξ
      have ihm := telescopingTuplePMF_tvDist_le m N H ξ hB.le
      push_cast
      linarith

end TelescopingInduction

section SLAndZModMainTheorem

/-- Distribution of the special-linear telescoping `k`-tuple
`(M_0 g_0, g_0⁻¹ M_1 g_1, ..., g_{k-2}⁻¹ M_{k-1} g_{k-1})` where `(M_i)` are i.i.d. with entry
law `ξ` and `(g_i)` are independent Haar-distributed in `SL_N(R)`. -/
noncomputable def slTelescopingTuplePMF {R : Type*} [CommRing R] [Finite R]
    (k N : ℕ) (ξ : PMF R) :
    PMF (Fin k → Matrix (Fin N) (Fin N) R) :=
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype (Matrix.SpecialLinearGroup (Fin N) R) := Fintype.ofFinite _
  (iidMatrixTuplePMF k N ξ).bind fun Ms =>
    (prodPMF fun _ : Fin k => haarSLPMF N R).map fun gs =>
      telescopingTuple Ms (fun i => (gs i).toGL)

/-- Definitional unfolding of `slTelescopingTuplePMF`. -/
lemma slTelescopingTuplePMF_def {R : Type*} [CommRing R] [Finite R]
    (k N : ℕ) (ξ : PMF R) :
    slTelescopingTuplePMF k N ξ =
      let _ : Fintype R := Fintype.ofFinite R
      let _ : Fintype (Matrix.SpecialLinearGroup (Fin N) R) := Fintype.ofFinite _
      (iidMatrixTuplePMF k N ξ).bind fun Ms =>
        (prodPMF fun _ : Fin k => haarSLPMF N R).map fun gs =>
          telescopingTuple Ms (fun i => (gs i).toGL) := by
  unfold slTelescopingTuplePMF
  rfl

/-- Over a finite commutative ring `R`, `slTelescopingTuplePMF k N ξ` equals
`telescopingTuplePMF k N (Matrix.specialLinearSubgroup N R) ξ`. -/
theorem slTelescopingTuplePMF_eq_telescopingTuplePMF
    {R : Type*} [CommRing R] [Finite R] (k N : ℕ) (ξ : PMF R) :
    slTelescopingTuplePMF k N ξ =
      telescopingTuplePMF k N (Matrix.specialLinearSubgroup N R) ξ := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype (GL (Fin N) R) := Fintype.ofFinite (GL (Fin N) R)
  let _ : Fintype (Matrix.SpecialLinearGroup (Fin N) R) :=
    Fintype.ofFinite (Matrix.SpecialLinearGroup (Fin N) R)
  rw [slTelescopingTuplePMF_def, telescopingTuplePMF_def]
  refine congrArg (PMF.bind (iidMatrixTuplePMF k N ξ)) (funext fun Ms => ?_)
  have hpush :
      ((prodPMF fun _ : Fin k => haarSLPMF N R).map fun gs i => (gs i).toGL) =
        prodPMF fun _ : Fin k => haarSubgroupPMF (Matrix.specialLinearSubgroup N R) := by
    rw [prodPMF_map_pi]
    exact congrArg prodPMF (funext fun _ => haarSLPMF_map_toGL N R)
  have hcomp : (fun gs : Fin k → Matrix.SpecialLinearGroup (Fin N) R =>
      telescopingTuple Ms (fun i => (gs i).toGL)) =
    (fun Gs => telescopingTuple Ms Gs) ∘ (fun gs i => (gs i).toGL) := rfl
  rw [hcomp, ← PMF.map_comp]
  exact congrArg (PMF.map (fun Gs => telescopingTuple Ms Gs)) hpush

/-- Single-matrix square bound over `ZMod (p ^ a)` restated in terms of
`haarSubgroupPMF (Matrix.specialLinearSubgroup N (ZMod (p ^ a)))`. -/
private lemma singleMatrixZModSquareEst_subgroup
    {p a N : ℕ} [Fact p.Prime] [NeZero a] [NeZero p] [NeZero (p ^ a)]
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ}
    (hest : SingleMatrixZModSquareEst p a ξ ε C) (hN : 0 < N) :
    pmfTvDist
        ((iidMatrixPMF N N ξ).bind fun M =>
          (haarSubgroupPMF (Matrix.specialLinearSubgroup N (ZMod (p ^ a)))).map fun g =>
            M * g.val)
        (uniformMatrixPMF N N (ZMod (p ^ a))) <
      C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N := by
  have h1 := (singleMatrixZModSquareEst_iff.mp hest) N hN
  have hpush :
      ((iidMatrixPMF N N ξ).bind fun M =>
        (haarSLPMF N (ZMod (p ^ a))).map fun g =>
          M * (g : Matrix (Fin N) (Fin N) (ZMod (p ^ a)))) =
      (iidMatrixPMF N N ξ).bind fun M =>
        (haarSubgroupPMF (Matrix.specialLinearSubgroup N (ZMod (p ^ a)))).map fun g =>
          M * g.val := by
    refine congrArg (PMF.bind (iidMatrixPMF N N ξ)) (funext fun M => ?_)
    rw [← haarSLPMF_map_toGL, PMF.map_comp]
    change ((haarSLPMF N (ZMod (p ^ a))).bind fun a_1 =>
        PMF.pure (a_1 : Matrix (Fin N) (Fin N) (ZMod (p ^ a)))).bind
        (fun g => PMF.pure (M * g)) =
      (haarSLPMF N (ZMod (p ^ a))).bind fun a_1 =>
        PMF.pure (((fun g => M * g.val) ∘ Matrix.SpecialLinearGroup.toGL) a_1)
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind (haarSLPMF N (ZMod (p ^ a)))) (funext fun a_1 => ?_)
    simp [PMF.pure_bind]
  rwa [hpush] at h1

/-- Quantitative total variation bound for the telescoping `k`-tuple over `ZMod (p ^ a)` and
`SL_N(ZMod (p ^ a))` (expressed via `telescopingTuplePMF`). -/
theorem telescopingTuplePMF_zmod_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a] (hk : 0 < k) (hN : 0 < N)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModSquareEst p a ξ ε C) :
    pmfTvDist
        (telescopingTuplePMF k N (Matrix.specialLinearSubgroup N (ZMod (p ^ a))) ξ)
        (uniformMatrixTuplePMF (ZMod (p ^ a)) k N) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ a) := NeZero.pow
  have hsingle := singleMatrixZModSquareEst_subgroup hest hN
  have hmain := telescopingTuplePMF_tvDist_lt hk
    (Matrix.specialLinearSubgroup N (ZMod (p ^ a))) ξ hsingle
  simpa only [mul_assoc] using hmain

/-- Quantitative total variation bound for the `SL_N(ZMod (p ^ a))` telescoping `k`-tuple
`(M_1 g_1, g_1⁻¹ M_2 g_2, ..., g_{k-1}⁻¹ M_k g_k)` against `k` independent uniform matrices. -/
theorem slTelescopingTuplePMF_zmod_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a] (hk : 0 < k) (hN : 0 < N)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModSquareEst p a ξ ε C) :
    pmfTvDist (slTelescopingTuplePMF k N ξ) (uniformMatrixTuplePMF (ZMod (p ^ a)) k N) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ a) := NeZero.pow
  rw [slTelescopingTuplePMF_eq_telescopingTuplePMF]
  exact telescopingTuplePMF_zmod_tvDist_lt hk hN hest

end SLAndZModMainTheorem

section NestedRightInvariantCorollaries

/-- Quantitative universality for the joint sequence `(f(M_1), f(M_1 M_2), ..., f(M_1 ⋯ M_k))`
of any right-`SL_N(ZMod (p ^ a))`-invariant function `f`. -/
theorem partialProd_rightSLInvariant_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a] (hk : 0 < k) (hN : 0 < N)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModSquareEst p a ξ ε C)
    {α : Type*} (f : Matrix (Fin N) (Fin N) (ZMod (p ^ a)) → α)
    (hf : IsRightSLInvariant f) :
    pmfTvDist
        ((iidMatrixTuplePMF k N ξ).map fun Ms j => f (partialProd Ms j))
        ((uniformMatrixTuplePMF (ZMod (p ^ a)) k N).map fun Us j => f (partialProd Us j)) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ a) := NeZero.pow
  rw [← telescopingTuplePMF_map_partialProd_eq k N
    (Matrix.specialLinearSubgroup N (ZMod (p ^ a))) le_rfl ξ f hf]
  exact (pmfTvDist_map_le (fun Xs j => f (partialProd Xs j)) _ _).trans_lt
    (telescopingTuplePMF_zmod_tvDist_lt hk hN hest)

/-- The triple `(colSpan M, cokernelIsoClass M, Matrix.det M)` is right-`SL_N(R)`-invariant. -/
theorem colSpan_cokernel_det_isRightSLInvariant (R : Type*) [CommRing R] (N : ℕ) :
    IsRightSLInvariant (fun M : Matrix (Fin N) (Fin N) R =>
      (colSpan M, cokernelIsoClass M, Matrix.det M)) := by
  rw [isRightSLInvariant_iff]
  intro M g
  have h1 := (isRightSLInvariant_iff _).mp (colSpan_isRightGLInvariant N N).isRightSLInvariant M g
  have h2 := (isRightSLInvariant_iff _).mp
    (cokernelIsoClass_isRightGLInvariant N N).isRightSLInvariant M g
  have h3 := (isRightSLInvariant_iff _).mp (det_isRightSLInvariant N) M g
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Quantitative universality for the joint distribution of the column spans, cokernel isomorphism
classes, and determinants across all partial products `M_1 ⋯ M_j` (`1 ≤ j ≤ k`). -/
theorem joint_colSpan_cokernel_det_partialProd_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a] (hk : 0 < k) (hN : 0 < N)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModSquareEst p a ξ ε C) :
    pmfTvDist
        ((iidMatrixTuplePMF k N ξ).map fun Ms j =>
          (colSpan (partialProd Ms j), cokernelIsoClass (partialProd Ms j),
            Matrix.det (partialProd Ms j)))
        ((uniformMatrixTuplePMF (ZMod (p ^ a)) k N).map fun Us j =>
          (colSpan (partialProd Us j), cokernelIsoClass (partialProd Us j),
            Matrix.det (partialProd Us j))) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N :=
  partialProd_rightSLInvariant_tvDist_lt hk hN hest _
    (colSpan_cokernel_det_isRightSLInvariant (ZMod (p ^ a)) N)

/-- Quantitative universality for the sequence of cokernels
`(coker(M_1), coker(M_1 M_2), ..., coker(M_1 ⋯ M_k))`. -/
theorem cokernel_partialProd_seq_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a] (hk : 0 < k) (hN : 0 < N)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModSquareEst p a ξ ε C) :
    pmfTvDist
        ((iidMatrixTuplePMF k N ξ).map fun Ms j => cokernelIsoClass (partialProd Ms j))
        ((uniformMatrixTuplePMF (ZMod (p ^ a)) k N).map fun Us j =>
          cokernelIsoClass (partialProd Us j)) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N :=
  partialProd_rightSLInvariant_tvDist_lt hk hN hest cokernelIsoClass
    (cokernelIsoClass_isRightGLInvariant N N).isRightSLInvariant

/-- Quantitative universality for the sequence of determinants
`(det(M_1), det(M_1 M_2), ..., det(M_1 ⋯ M_k))`. -/
theorem det_partialProd_seq_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a] (hk : 0 < k) (hN : 0 < N)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModSquareEst p a ξ ε C) :
    pmfTvDist
        ((iidMatrixTuplePMF k N ξ).map fun Ms j => Matrix.det (partialProd Ms j))
        ((uniformMatrixTuplePMF (ZMod (p ^ a)) k N).map fun Us j =>
          Matrix.det (partialProd Us j)) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N :=
  partialProd_rightSLInvariant_tvDist_lt hk hN hest Matrix.det (det_isRightSLInvariant N)

/-- Quantitative universality for the sequence of column spans
`(im(M_1), im(M_1 M_2), ..., im(M_1 ⋯ M_k))`. -/
theorem colSpan_partialProd_seq_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a] (hk : 0 < k) (hN : 0 < N)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModSquareEst p a ξ ε C) :
    pmfTvDist
        ((iidMatrixTuplePMF k N ξ).map fun Ms j => colSpan (partialProd Ms j))
        ((uniformMatrixTuplePMF (ZMod (p ^ a)) k N).map fun Us j =>
          colSpan (partialProd Us j)) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N :=
  partialProd_rightSLInvariant_tvDist_lt hk hN hest colSpan
    (colSpan_isRightGLInvariant N N).isRightSLInvariant

end NestedRightInvariantCorollaries

section SubmoduleAndQuotientFlags

/-- The `j`-th quotient module `R^N ⧸ S_j` determined by an antitone submodule flag `S`. -/
abbrev flagQuotientModule {R : Type*} [CommRing R] {k N : ℕ}
    (S : { S : Fin k → Submodule R (Fin N → R) // Antitone S }) (j : Fin k) : Type _ :=
  (Fin N → R) ⧸ S.1 j

/-- Canonical quotient epimorphism `(R^N ⧸ S_j) →ₗ[R] (R^N ⧸ S_i)` for `i ≤ j` induced by an
antitone submodule flag `S` (`S_j ≤ S_i`). -/
noncomputable def flagQuotientTransition {R : Type*} [CommRing R] {k N : ℕ}
    (S : { S : Fin k → Submodule R (Fin N → R) // Antitone S }) {i j : Fin k} (hij : i ≤ j) :
    flagQuotientModule S j →ₗ[R] flagQuotientModule S i :=
  Submodule.factor (S.2 hij)

/-- Definitional unfolding of `flagQuotientTransition`. -/
lemma flagQuotientTransition_def {R : Type*} [CommRing R] {k N : ℕ}
    (S : { S : Fin k → Submodule R (Fin N → R) // Antitone S }) {i j : Fin k} (hij : i ≤ j) :
    flagQuotientTransition S hij = Submodule.factor (S.2 hij) := by
  unfold flagQuotientTransition
  rfl

/-- Every transition map in the quotient flag induced by an antitone submodule flag is
surjective. -/
theorem flagQuotientTransition_surjective {R : Type*} [CommRing R] {k N : ℕ}
    (S : { S : Fin k → Submodule R (Fin N → R) // Antitone S }) {i j : Fin k} (hij : i ≤ j) :
    Function.Surjective (flagQuotientTransition S hij) := by
  rw [flagQuotientTransition_def]
  exact Submodule.factor_surjective _

/-- Coherent projective-system composition law for `flagQuotientTransition`. -/
theorem flagQuotientTransition_comp {R : Type*} [CommRing R] {k N : ℕ}
    (S : { S : Fin k → Submodule R (Fin N → R) // Antitone S })
    {i j l : Fin k} (hij : i ≤ j) (hjl : j ≤ l) :
    (flagQuotientTransition S hij).comp (flagQuotientTransition S hjl) =
      flagQuotientTransition S (hij.trans hjl) := by
  rw [flagQuotientTransition_def, flagQuotientTransition_def, flagQuotientTransition_def]
  exact Submodule.factor_comp _ _

/-- Two matrix tuples with the same nested column-span flag `colSpanFlag` determine identical
cokernel modules, cokernel isomorphism classes, and induced quotient-flag transition maps at every
step. -/
theorem cokernel_tower_congr_of_colSpanFlag_eq {R : Type*} [CommRing R] {k N : ℕ}
    {Ms₁ Ms₂ : Fin k → Matrix (Fin N) (Fin N) R}
    (hflag : colSpanFlag Ms₁ = colSpanFlag Ms₂) :
    (∀ j : Fin k, CokernelMod (partialProd Ms₁ j) = CokernelMod (partialProd Ms₂ j)) ∧
      (∀ j : Fin k, cokernelIsoClass (partialProd Ms₁ j) = cokernelIsoClass (partialProd Ms₂ j)) ∧
      (∀ {i j : Fin k} (hij : i ≤ j),
        HEq (flagQuotientTransition (colSpanFlag Ms₁) hij)
          (flagQuotientTransition (colSpanFlag Ms₂) hij)) := by
  have hspan : ∀ j : Fin k, colSpan (partialProd Ms₁ j) = colSpan (partialProd Ms₂ j) :=
    (colSpanFlag_eq_iff Ms₁ Ms₂).mp hflag
  refine ⟨fun j => ?_, fun j => ?_, fun {i j} hij => ?_⟩
  · have hq : ((Fin N → R) ⧸ colSpan (partialProd Ms₁ j)) =
        ((Fin N → R) ⧸ colSpan (partialProd Ms₂ j)) := by rw [hspan j]
    exact hq
  · rw [cokernelIsoClass_def, cokernelIsoClass_def, hspan j]
  · rw [hflag]

/-- Quantitative universality for the nested submodule flag
`colSpanFlag Ms : { S : Fin k → Submodule (ZMod (p ^ a)) (Fin N → ZMod (p ^ a)) // Antitone S }`.
-/
theorem colSpanFlag_partialProd_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a] (hk : 0 < k) (hN : 0 < N)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModSquareEst p a ξ ε C) :
    pmfTvDist
        ((iidMatrixTuplePMF k N ξ).map colSpanFlag)
        ((uniformMatrixTuplePMF (ZMod (p ^ a)) k N).map colSpanFlag) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ a) := NeZero.pow
  let liftFlag : (Fin k → Submodule (ZMod (p ^ a)) (Fin N → ZMod (p ^ a))) →
      { S : Fin k → Submodule (ZMod (p ^ a)) (Fin N → ZMod (p ^ a)) // Antitone S } :=
    fun S => if h : ∃ Ms : Fin k → Matrix (Fin N) (Fin N) (ZMod (p ^ a)),
        (fun j => colSpan (partialProd Ms j)) = S then
      colSpanFlag (Classical.choose h)
    else
      ⟨fun _ => ⊥, antitone_const⟩
  have hcomp : colSpanFlag = liftFlag ∘ fun Ms : Fin k → Matrix (Fin N) (Fin N) (ZMod (p ^ a)) =>
      fun j => colSpan (partialProd Ms j) := by
    ext Ms : 1
    dsimp [Function.comp_def, liftFlag]
    have hex : ∃ Ms' : Fin k → Matrix (Fin N) (Fin N) (ZMod (p ^ a)),
        (fun j => colSpan (partialProd Ms' j)) = (fun j => colSpan (partialProd Ms j)) :=
      ⟨Ms, rfl⟩
    rw [dite_eq_left hex]
    exact ((colSpanFlag_eq_iff (Classical.choose hex) Ms).mpr
      (fun j => congrFun (Classical.choose_spec hex) j)).symm
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp]
  exact (pmfTvDist_map_le liftFlag _ _).trans_lt
    (colSpan_partialProd_seq_tvDist_lt hk hN hest)

end SubmoduleAndQuotientFlags

section ExponentiallyGrowingSequence

/-- When `NotConcentratedModMaximalIdeal (ZMod (p ^ a)) ξ` holds, the residue `ℓ^2` norm
`l2 = pmfL2Norm (ξ.map (ZMod.castHom ... (ZMod p)))` satisfies `0 < l2` and `l2 < 1`, so
`Real.log l2 < 0`. -/
theorem residue_pmfL2Norm_pos_and_lt_one
    {p a : ℕ} [Fact p.Prime] [NeZero a]
    {ξ : PMF (ZMod (p ^ a))} (hnc : NotConcentratedModMaximalIdeal (ZMod (p ^ a)) ξ) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    let l2 := pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)))
    0 < l2 ∧ l2 < 1 ∧ Real.log l2 < 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ a) := NeZero.pow
  set l2 := pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)))
  have hp_pos : (0 : ℝ) < (Fintype.card (ZMod p) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hl2_pos : 0 < l2 :=
    lt_of_lt_of_le (one_div_pos.mpr hp_pos) (one_div_card_le_pmfL2Norm _)
  have hl2_lt1 : l2 < 1 := by
    rw [pmfL2Norm_lt_one_iff]
    exact (notConcentratedModMaximalIdeal_zmod_iff p a ξ).mp hnc
  exact ⟨hl2_pos, hl2_lt1, Real.log_neg hl2_pos hl2_lt1⟩

/-- Exponential decay of cokernel-sequence total variation distance for any sequence `k : ℕ → ℕ`
growing at most as `O(‖ξ mod p‖_2^{-N/2})`, given a single-matrix square estimate with exponent
`0 < ε < -Real.log l2 / 2`. -/
theorem cokernel_seq_tvDist_exp_decay_of_singleEst
    {p a : ℕ} [Fact p.Prime] [NeZero a]
    {ξ : PMF (ZMod (p ^ a))} (hnc : NotConcentratedModMaximalIdeal (ZMod (p ^ a)) ξ)
    {ε C A : ℝ} (hA : 0 < A)
    (hε_lt :
      let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      let _ : NeZero (p ^ a) := NeZero.pow
      ε < -Real.log
        (pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)))) / 2)
    (hest : SingleMatrixZModSquareEst p a ξ ε C)
    (k : ℕ → ℕ)
    (hk :
      let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      let _ : NeZero (p ^ a) := NeZero.pow
      ∀ N : ℕ, 0 < N →
        0 < k N ∧
          (k N : ℝ) ≤ A *
            (pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)))) ^
              (-(N : ℝ) / 2)) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ N : ℕ, 0 < N →
        pmfTvDist
            ((iidMatrixTuplePMF (k N) N ξ).map fun Ms j => cokernelIsoClass (partialProd Ms j))
            ((uniformMatrixTuplePMF (ZMod (p ^ a)) (k N) N).map fun Us j =>
              cokernelIsoClass (partialProd Us j)) <
          B * Real.exp (-c * (N : ℝ)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ a) := NeZero.pow
  set l2 := pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)))
  obtain ⟨hl2_pos, _, _⟩ := residue_pmfL2Norm_pos_and_lt_one hnc
  have hC_pos : 0 < C := by
    have h1 := singleMatrixZModSquareEst_subgroup hest Nat.one_pos
    have hnonneg : 0 ≤ pmfTvDist
        ((iidMatrixPMF 1 1 ξ).bind fun M =>
          (haarSubgroupPMF (Matrix.specialLinearSubgroup 1 (ZMod (p ^ a)))).map fun g =>
            M * g.val)
        (uniformMatrixPMF 1 1 (ZMod (p ^ a))) := pmfTvDist_nonneg _ _
    have hpos2 : 0 < Real.exp (ε * (1 : ℕ)) * l2 ^ 1 :=
      mul_pos (Real.exp_pos _) (pow_pos hl2_pos 1)
    by_contra! hCle
    have hle0 : C * Real.exp (ε * (1 : ℕ)) * l2 ^ 1 ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg hCle hpos2.le
    linarith
  refine ⟨A * C, -Real.log l2 / 2 - ε, mul_pos hA hC_pos, by linarith, fun N hN => ?_⟩
  obtain ⟨hk_pos, hk_le⟩ := hk N hN
  have hbase := cokernel_partialProd_seq_tvDist_lt hk_pos hN hest
  have hexp_comb :
      l2 ^ (-(N : ℝ) / 2) * Real.exp (ε * (N : ℝ)) * l2 ^ N =
        Real.exp (-(-Real.log l2 / 2 - ε) * (N : ℝ)) := by
    rw [Real.rpow_def_of_pos hl2_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos hl2_pos,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hfactor_pos : 0 < C * Real.exp (ε * (N : ℝ)) * l2 ^ N :=
    mul_pos (mul_pos hC_pos (Real.exp_pos _)) (pow_pos hl2_pos N)
  refine hbase.trans_le ?_
  calc
    (k N : ℝ) * C * Real.exp (ε * (N : ℝ)) * l2 ^ N
      = (k N : ℝ) * (C * Real.exp (ε * (N : ℝ)) * l2 ^ N) := by ring
    _ ≤ (A * l2 ^ (-(N : ℝ) / 2)) * (C * Real.exp (ε * (N : ℝ)) * l2 ^ N) :=
        mul_le_mul_of_nonneg_right hk_le hfactor_pos.le
    _ = (A * C) * (l2 ^ (-(N : ℝ) / 2) * Real.exp (ε * (N : ℝ)) * l2 ^ N) := by ring
    _ = (A * C) * Real.exp (-(-Real.log l2 / 2 - ε) * (N : ℝ)) := by rw [hexp_comb]

/-- End-to-end exponential decay of cokernel-sequence total variation distance under
`LvovLocalRingUniversalityHypothesis` and `NotConcentratedModMaximalIdeal (ZMod (p ^ a)) ξ` for
any sequence `k(N) = O(‖ξ mod p‖_2^{-N/2})`. -/
theorem cokernel_seq_tvDist_exp_decay_of_lvov
    (hlvov : LvovLocalRingUniversalityHypothesis)
    {p a : ℕ} [Fact p.Prime] [NeZero a]
    {ξ : PMF (ZMod (p ^ a))} (hnc : NotConcentratedModMaximalIdeal (ZMod (p ^ a)) ξ)
    {A : ℝ} (hA : 0 < A) (k : ℕ → ℕ)
    (hk :
      let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      let _ : NeZero (p ^ a) := NeZero.pow
      ∀ N : ℕ, 0 < N →
        0 < k N ∧
          (k N : ℝ) ≤ A *
            (pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)))) ^
              (-(N : ℝ) / 2)) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ N : ℕ, 0 < N →
        pmfTvDist
            ((iidMatrixTuplePMF (k N) N ξ).map fun Ms j => cokernelIsoClass (partialProd Ms j))
            ((uniformMatrixTuplePMF (ZMod (p ^ a)) (k N) N).map fun Us j =>
              cokernelIsoClass (partialProd Us j)) <
          B * Real.exp (-c * (N : ℝ)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ a) := NeZero.pow
  set l2 := pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)))
  obtain ⟨_, _, hlog_neg⟩ := residue_pmfL2Norm_pos_and_lt_one hnc
  let ε : ℝ := -Real.log l2 / 4
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt : ε < -Real.log l2 / 2 := by dsimp [ε]; linarith
  obtain ⟨T, _, hdec, _⟩ := exists_hasZModFourierDecay hnc hε_pos
  obtain ⟨C, _, hest, _⟩ := exists_cConstant_bound_of_lvov hlvov hε_pos hdec
  exact cokernel_seq_tvDist_exp_decay_of_singleEst hnc hA hε_lt hest k hk

/-- Concrete sequence length `k(N) = max 1 ⌊l2^{-N/2}⌋₊` growing exponentially with `N` whenever
`0 < l2 < 1`. -/
noncomputable def expGrowingLength (l2 : ℝ) (N : ℕ) : ℕ :=
  max 1 ⌊l2 ^ (-(N : ℝ) / 2)⌋₊

/-- Definitional unfolding of `expGrowingLength`. -/
lemma expGrowingLength_def (l2 : ℝ) (N : ℕ) :
    expGrowingLength l2 N = max 1 ⌊l2 ^ (-(N : ℝ) / 2)⌋₊ := by
  unfold expGrowingLength
  rfl

/-- `expGrowingLength l2 N` is always strictly positive. -/
theorem expGrowingLength_pos (l2 : ℝ) (N : ℕ) : 0 < expGrowingLength l2 N := by
  rw [expGrowingLength_def]
  exact Nat.one_pos.trans_le (le_max_left 1 _)

/-- Upper bound `(expGrowingLength l2 N : ℝ) ≤ 1 * l2 ^ (-(N : ℝ) / 2)` for `0 < l2 ≤ 1`. -/
theorem expGrowingLength_le_rpow {l2 : ℝ} (hl2_pos : 0 < l2) (hl2_le : l2 ≤ 1) (N : ℕ) :
    (expGrowingLength l2 N : ℝ) ≤ 1 * l2 ^ (-(N : ℝ) / 2) := by
  rw [expGrowingLength_def, one_mul]
  have hge1 : (1 : ℝ) ≤ l2 ^ (-(N : ℝ) / 2) := by
    have h0 : l2 ^ (0 : ℝ) ≤ l2 ^ (-(N : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hl2_pos hl2_le
        (by linarith [Nat.cast_nonneg (α := ℝ) N])
    simpa using h0
  have hfloor : (⌊l2 ^ (-(N : ℝ) / 2)⌋₊ : ℝ) ≤ l2 ^ (-(N : ℝ) / 2) :=
    Nat.floor_le (Real.rpow_nonneg hl2_pos.le _)
  push_cast
  exact max_le hge1 hfloor

/-- Exponential lower bound on `expGrowingLength l2 N` for `0 < l2`. -/
theorem expGrowingLength_exp_lower_bound {l2 : ℝ} (hl2_pos : 0 < l2) (N : ℕ) :
    Real.exp ((-Real.log l2 / 2) * (N : ℝ)) - 1 ≤ (expGrowingLength l2 N : ℝ) := by
  rw [expGrowingLength_def]
  have hrpow : l2 ^ (-(N : ℝ) / 2) = Real.exp ((-Real.log l2 / 2) * (N : ℝ)) := by
    rw [Real.rpow_def_of_pos hl2_pos]; congr 1; ring
  have hlt : l2 ^ (-(N : ℝ) / 2) < (⌊l2 ^ (-(N : ℝ) / 2)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle_max : (⌊l2 ^ (-(N : ℝ) / 2)⌋₊ : ℝ) ≤ (max 1 ⌊l2 ^ (-(N : ℝ) / 2)⌋₊ : ℕ) := by
    exact_mod_cast le_max_right 1 ⌊l2 ^ (-(N : ℝ) / 2)⌋₊
  linarith

/-- `expGrowingLength l2 N` diverges to `+∞` as `N → ∞` when `0 < l2 < 1`. -/
theorem tendsto_expGrowingLength_atTop {l2 : ℝ} (hl2_pos : 0 < l2) (hl2_lt : l2 < 1) :
    Filter.Tendsto (fun N : ℕ => (expGrowingLength l2 N : ℝ)) Filter.atTop Filter.atTop := by
  have hlog : 0 < -Real.log l2 / 2 := by have := Real.log_neg hl2_pos hl2_lt; linarith
  exact Filter.tendsto_atTop_mono (expGrowingLength_exp_lower_bound hl2_pos)
    (Filter.Tendsto.atTop_add
      (Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop hlog tendsto_natCast_atTop_atTop))
      tendsto_const_nhds)

/-- Concrete witness of exponential sequence length growth paired with exponential total variation
decay for the sequence of cokernels `(coker(M_1), ..., coker(M_1 ⋯ M_{k(N)}))`. -/
theorem exists_expGrowing_cokernel_seq_universality
    (hlvov : LvovLocalRingUniversalityHypothesis)
    {p a : ℕ} [Fact p.Prime] [NeZero a]
    {ξ : PMF (ZMod (p ^ a))} (hnc : NotConcentratedModMaximalIdeal (ZMod (p ^ a)) ξ) :
    ∃ (k : ℕ → ℕ) (B c d : ℝ),
      0 < B ∧ 0 < c ∧ 0 < d ∧
      (∀ N : ℕ, 0 < N → 0 < k N) ∧
      Filter.Tendsto (fun N : ℕ => (k N : ℝ)) Filter.atTop Filter.atTop ∧
      (∀ᶠ N : ℕ in Filter.atTop, Real.exp (d * (N : ℝ)) ≤ (k N : ℝ)) ∧
      (∀ N : ℕ, 0 < N →
        pmfTvDist
            ((iidMatrixTuplePMF (k N) N ξ).map fun Ms j => cokernelIsoClass (partialProd Ms j))
            ((uniformMatrixTuplePMF (ZMod (p ^ a)) (k N) N).map fun Us j =>
              cokernelIsoClass (partialProd Us j)) <
          B * Real.exp (-c * (N : ℝ))) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ a) := NeZero.pow
  set l2 := pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)))
  obtain ⟨hl2_pos, hl2_lt, hlog_neg⟩ := residue_pmfL2Norm_pos_and_lt_one hnc
  let k : ℕ → ℕ := expGrowingLength l2
  obtain ⟨B, c, hB, hc, hdecay⟩ :=
    cokernel_seq_tvDist_exp_decay_of_lvov hlvov hnc zero_lt_one k
      (fun N _ => ⟨expGrowingLength_pos l2 N, expGrowingLength_le_rpow hl2_pos hl2_lt.le N⟩)
  let r : ℝ := -Real.log l2 / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  let d : ℝ := r / 2
  have hd_pos : 0 < d := half_pos hr_pos
  have hev_r : ∀ᶠ N : ℕ in Filter.atTop, Real.exp (d * (N : ℝ)) + 1 ≤ Real.exp (r * (N : ℝ)) := by
    have hsub_tend : Filter.Tendsto (fun N : ℕ => r * (N : ℝ) - d * (N : ℝ))
        Filter.atTop Filter.atTop := by
      have : (fun N : ℕ => r * (N : ℝ) - d * (N : ℝ)) = fun N : ℕ => d * (N : ℝ) := by
        ext N; dsimp [d]; ring
      rw [this]
      exact Filter.Tendsto.const_mul_atTop hd_pos tendsto_natCast_atTop_atTop
    have hev_ge2 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ≤ Real.exp (r * (N : ℝ) - d * (N : ℝ)) :=
      (Real.tendsto_exp_atTop.comp hsub_tend).eventually (Filter.eventually_ge_atTop 2)
    have hev_d1 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.exp (d * (N : ℝ)) := by
      rw [Filter.eventually_atTop]
      refine ⟨0, fun N _ => Real.one_le_exp (mul_nonneg hd_pos.le (Nat.cast_nonneg N))⟩
    filter_upwards [hev_ge2, hev_d1] with N h2 h1
    have hsplit : Real.exp (r * (N : ℝ)) =
        Real.exp (d * (N : ℝ)) * Real.exp (r * (N : ℝ) - d * (N : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  refine ⟨k, B, c, d, hB, hc, hd_pos, fun N _ => expGrowingLength_pos l2 N,
    tendsto_expGrowingLength_atTop hl2_pos hl2_lt, ?_, hdecay⟩
  filter_upwards [hev_r] with N hN_exp
  have hlow := expGrowingLength_exp_lower_bound hl2_pos N
  change Real.exp (r * (N : ℝ)) - 1 ≤ (k N : ℝ) at hlow
  linarith

end ExponentiallyGrowingSequence

end Papers.arxiv_2609_10899
