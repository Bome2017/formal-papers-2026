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

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Quantitative Universality for Products and Flags of Rectangular Random Matrices

This module formalizes Subsection 2.4 of `arXiv:2609.10899` (`RandomMatrixProducts-FinalDraft.tex`)
together with the general inductive rectangular telescoping-tuple total variation engine.

## Main declarations

* `Papers.arxiv_2609_10899.rectTelescopingTuplePMF_map_partialProd_eq`,
  `Papers.arxiv_2609_10899.rectTelescopingTuplePMF_map_finalProd_eq`,
  `Papers.arxiv_2609_10899.pmfTvDist_rectTelescopingTuplePMF_le`,
  `Papers.arxiv_2609_10899.pmfTvDist_rectTelescopingTuplePMF_lt`: inductive total variation
  bound and right-`SL`-invariant pushforward identities for rectangular telescoping tuples.
* `Papers.arxiv_2609_10899.rectZModErrorBound`,
  `Papers.arxiv_2609_10899.rectZModErrorBound_tall_eq`,
  `Papers.arxiv_2609_10899.rect_zmod_telescoping_tvDist_lt`,
  `Papers.arxiv_2609_10899.rect_zmod_prod_tvDist_lt`,
  `Papers.arxiv_2609_10899.rect_zmod_partialProd_invariant_tvDist_lt`,
  `Papers.arxiv_2609_10899.rect_zmod_prod_invariant_tvDist_lt`,
  `Papers.arxiv_2609_10899.rect_zmod_cokernel_flag_tvDist_lt`,
  `Papers.arxiv_2609_10899.rect_zmod_colSpan_flag_tvDist_lt`,
  `Papers.arxiv_2609_10899.rect_zmod_colSpanFlag_tvDist_lt`,
  `Papers.arxiv_2609_10899.rect_zmod_prod_cokernel_tvDist_lt`,
  `Papers.arxiv_2609_10899.rect_zmod_prod_colSpan_tvDist_lt`: Subsection 2.4 quantitative
  universality over `ZMod (p ^ a)` with clamped exponent `max (a * (m_i - n_i)) 0`.
* `Papers.arxiv_2609_10899.rect_zmod_tall_tvDist_lt`,
  `Papers.arxiv_2609_10899.rect_zmod_unclamped_exponent_counterexample`: specialization to
  `n_i ≤ m_i` where `max (a * (m_i - n_i)) 0 = a * (m_i - n_i)` holds verbatim, and an
  unconditional counterexample refuting the unclamped exponent `p^{a(m_i - n_i)}` when
  `m_i < n_i`.

## Source correspondence

* Subsection 2.4 (`RandomMatrixProducts-FinalDraft.tex`, lines 592–612): extension of the product,
  telescoping, and partial-product flag universality results to composable `k`-tuples of
  rectangular matrices over `ZMod (p ^ a)`.

## Formalization Notes

* Subsection 2.4 (`RandomMatrixProducts-FinalDraft.tex`, line 605) writes the unclamped exponent
  `p^{a(m_i - n_i)}` instead of `p^{\max(a(m_i - n_i), 0)}` from equation
  (\ref{eqn: Main Theorem Part 2}). Both agree whenever `m_i ≥ n_i` (`rect_zmod_tall_tvDist_lt`),
  whereas for `m_i < n_i` the unclamped bound fails unconditionally
  (`rect_zmod_unclamped_exponent_counterexample`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_10899

open scoped BigOperators ENNReal MatrixGroups
open ProbabilityTheory

section RectangularTelescoping

/-- Pushforward of any dependent tuple statistic `j ↦ f j (rectPartialProd Xs j)` along
`rectTelescopingTuplePMF` agrees with pushing forward `rectIIDMatrixTuplePMF` whenever each `f j`
is right-`SL`-invariant and `H i ≤ SL(dims (i + 1), R)`. -/
theorem rectTelescopingTuplePMF_map_partialProd_eq
    {R : Type*} [CommRing R] [Finite R] {k : ℕ} (dims : Fin (k + 1) → ℕ)
    (H : ∀ i : Fin k, Subgroup (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R))
    (hH : ∀ i : Fin k,
      H i ≤ Matrix.specialLinearSubgroup (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) R)
    (ξ : Fin k → PMF R) {α : Fin k → Type*}
    (f : ∀ j : Fin k,
      Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
        (Fin (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) R → α j)
    (hf : ∀ j : Fin k, IsRightSLInvariant (f j)) :
    (rectTelescopingTuplePMF dims H ξ).map (fun Xs j => f j (rectPartialProd Xs j)) =
      (rectIIDMatrixTuplePMF dims ξ).map (fun Ms j => f j (rectPartialProd Ms j)) := by
  classical
  let _ : ∀ i : Fin k, Fintype (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R) :=
    fun _ => Fintype.ofFinite _
  rw [rectTelescopingTuplePMF_def, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (rectIIDMatrixTuplePMF dims ξ), PMF.map_bind]
  refine congrArg (PMF.bind (rectIIDMatrixTuplePMF dims ξ)) (funext fun Ms => ?_)
  rw [PMF.map_comp, PMF.pure_map]
  have hconst : ∀ Gs ∈ (prodPMF fun i : Fin k => haarSubgroupPMF (H i)).support,
      (fun j => f j (rectPartialProd (rectTelescopingTuple Ms Gs) j)) =
        fun j => f j (rectPartialProd Ms j) := by
    intro Gs hGs
    ext j
    rw [rectPartialProd_telescopingTuple]
    have hj_supp : Gs j ∈ (haarSubgroupPMF (H j)).support := by
      rw [← map_eval_prodPMF (fun i : Fin k => haarSubgroupPMF (H i)) j, PMF.support_map]
      exact ⟨Gs, hGs, rfl⟩
    have hj_mem :
        Gs j ∈ Matrix.specialLinearSubgroup (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) R :=
      hH j (by simpa [support_haarSubgroupPMF] using hj_supp)
    obtain ⟨s, hs⟩ :=
      (Matrix.specialLinearSubgroup_def (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) R ▸ hj_mem)
    have hmat :
        (Gs j : Matrix (Fin (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))
          (Fin (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) R) =
        (s : Matrix (Fin (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))
          (Fin (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) R) := by
      rw [← hs]
      rfl
    rw [hmat]
    exact (isRightSLInvariant_iff (f j)).mp (hf j) (rectPartialProd Ms j) s
  ext y
  rw [PMF.map_apply]
  trans (∑' Gs : RectGroupTuple R dims,
      if y = fun j => f j (rectPartialProd Ms j)
      then (prodPMF fun i : Fin k => haarSubgroupPMF (H i)) Gs else 0)
  · refine tsum_congr fun Gs => ?_
    dsimp only [Function.comp_def]
    by_cases hmem : Gs ∈ (prodPMF fun i : Fin k => haarSubgroupPMF (H i)).support
    · simp only [hconst Gs hmem]
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]
  · by_cases hy : y = fun j => f j (rectPartialProd Ms j)
    · simp only [hy, ↓reduceIte, PMF.pure_apply_self]
      exact PMF.tsum_coe _
    · simp [hy]

/-- Pushing `rectTelescopingTuplePMF` forward to the final product `Xs ↦ rectPartialProd Xs (k-1)`
yields the distribution of `(M_0 ⋯ M_{k-1}) * G_{k-1}` where `G_{k-1} ~ haarSubgroupPMF (H (k-1))`.
-/
theorem rectTelescopingTuplePMF_map_finalProd_eq
    {R : Type*} [Ring R] [Finite R] {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ)
    (H : ∀ i : Fin k, Subgroup (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R))
    (ξ : Fin k → PMF R) :
    (rectTelescopingTuplePMF dims H ξ).map
        (fun Xs => rectPartialProd Xs ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) =
      (rectIIDMatrixProdPMF hk dims ξ).bind fun M =>
        (haarSubgroupPMF (H ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)).map fun g => M * g.val := by
  classical
  let jLast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  let _ : Fintype R := Fintype.ofFinite R
  let _ : ∀ i : Fin k, Fintype (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R) :=
    fun _ => Fintype.ofFinite _
  rw [rectTelescopingTuplePMF_def, rectIIDMatrixProdPMF_def, PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind (rectIIDMatrixTuplePMF dims ξ)) (funext fun Ms => ?_)
  rw [PMF.map_comp]
  have hprod : ∀ Gs : RectGroupTuple R dims,
      rectPartialProd (rectTelescopingTuple Ms Gs) jLast =
        rectPartialProd Ms jLast *
          (Gs jLast : Matrix (Fin (dims ⟨jLast.1 + 1, Nat.succ_lt_succ jLast.2⟩))
            (Fin (dims ⟨jLast.1 + 1, Nat.succ_lt_succ jLast.2⟩)) R) :=
    fun Gs => rectPartialProd_telescopingTuple Ms Gs jLast
  change (prodPMF fun i : Fin k => haarSubgroupPMF (H i)).map
      (fun Gs => rectPartialProd (rectTelescopingTuple Ms Gs) jLast) =
    (haarSubgroupPMF (H jLast)).map fun g => rectPartialProd Ms jLast * g.val
  simp_rw [hprod]
  have hcomp := PMF.map_comp (p := prodPMF fun i : Fin k => haarSubgroupPMF (H i))
    (f := fun Gs : RectGroupTuple R dims => Gs jLast)
    (fun g : GL (Fin (dims ⟨jLast.1 + 1, Nat.succ_lt_succ jLast.2⟩)) R =>
      rectPartialProd Ms jLast * g.val)
  rw [map_eval_prodPMF (fun i : Fin k => haarSubgroupPMF (H i)) jLast] at hcomp
  exact hcomp.symm

/-- Dependent product `PMF` over `Fin (k + 1)` splits via `Fin.snoc` into the initial `Fin k`
product and the independent final marginal `P (Fin.last k)`. -/
private theorem prodPMF_snoc {k : ℕ} {Θ : Fin (k + 1) → Type*}
    [∀ i, Fintype (Θ i)] (P : ∀ i, PMF (Θ i)) :
    prodPMF P =
      (prodPMF fun i : Fin k => P ⟨i.1, Nat.lt_succ_of_lt i.2⟩).bind fun xs =>
        (P (Fin.last k)).map fun x => Fin.snoc (α := Θ) xs x := by
  classical
  ext ys
  rw [prodPMF_apply, Fin.prod_univ_castSucc, PMF.bind_apply, tsum_fintype]
  let xs0 : ∀ i : Fin k, Θ ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := fun i => ys i.castSucc
  have hsnoc_self : Fin.snoc (α := Θ) xs0 (ys (Fin.last k)) = ys := by
    ext ⟨iv, hi⟩
    by_cases hlt : iv < k
    · exact @Fin.snoc_castSucc k Θ (ys (Fin.last k)) xs0 ⟨iv, hlt⟩
    · rw [show (⟨iv, hi⟩ : Fin (k + 1)) = Fin.last k from
        Fin.ext (by simp only [Fin.val_last]; omega), Fin.snoc_last]
  have hiff : ∀ xs : ∀ i : Fin k, Θ ⟨i.1, Nat.lt_succ_of_lt i.2⟩,
      Fin.snoc (α := Θ) xs (ys (Fin.last k)) = ys ↔ xs = xs0 := fun xs =>
    Iff.intro (fun h => funext fun i => by simpa [xs0] using congrFun h i.castSucc)
      (fun h => h ▸ hsnoc_self)
  rw [Finset.sum_eq_single xs0]
  · rw [prodPMF_apply, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (ys (Fin.last k))]
    · simp only [hsnoc_self, ↓reduceIte]
      rfl
    · intro x _ hne
      simp [show ys ≠ Fin.snoc (α := Θ) xs0 x from fun h =>
        hne (by simpa using (congrFun h (Fin.last k)).symm)]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · intro xs _ hne
    have hzero : ((P (Fin.last k)).map fun x => Fin.snoc (α := Θ) xs x) ys = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne' : ys ≠ Fin.snoc (α := Θ) xs x := by
        intro h
        have hl : x = ys (Fin.last k) := by simpa using (congrFun h (Fin.last k)).symm
        subst hl
        exact hne ((hiff xs).mp h.symm)
      simp [hne']
    rw [hzero, mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Boundary invertible element multiplying `M_last` on the left in the final coordinate of a
`Fin.snoc`-extended rectangular telescoping tuple. -/
private def prevLastGL {R : Type*} [Ring R] {k : ℕ} {dims : Fin (k + 2) → ℕ} :
    RectGroupTuple R (fun i : Fin (k + 1) => dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩) →
      GL (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)) R :=
  match k with
  | 0 => fun _ => 1
  | m + 1 => fun Gs => Gs ⟨m, Nat.lt_succ_self m⟩

/-- Extending `Ms` and `Gs` by `Fin.snoc` extends `rectTelescopingTuple` by appending
`(prevLastGL Gs)⁻¹ * M_last * G_last`. -/
private theorem rectTelescopingTuple_snoc {R : Type*} [Ring R] {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (Ms : RectTuple R (fun i : Fin (k + 1) => dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
    (M_last : Matrix (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩))
      (Fin (dims ⟨(Fin.last k).1 + 1, Nat.succ_lt_succ (Fin.last k).2⟩)) R)
    (Gs : RectGroupTuple R (fun i : Fin (k + 1) => dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
    (G_last : GL (Fin (dims ⟨(Fin.last k).1 + 1, Nat.succ_lt_succ (Fin.last k).2⟩)) R) :
    rectTelescopingTuple
        (Fin.snoc (α := fun i : Fin (k + 1) =>
            Matrix (Fin (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
              (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R) Ms M_last)
        (Fin.snoc (α := fun i : Fin (k + 1) =>
            GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R) Gs G_last) =
      Fin.snoc (α := fun i : Fin (k + 1) =>
          Matrix (Fin (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
            (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R)
        (rectTelescopingTuple Ms Gs)
        (((prevLastGL Gs)⁻¹ :
            GL (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)) R).val *
          M_last *
          (G_last : Matrix (Fin (dims ⟨(Fin.last k).1 + 1, Nat.succ_lt_succ (Fin.last k).2⟩))
            (Fin (dims ⟨(Fin.last k).1 + 1, Nat.succ_lt_succ (Fin.last k).2⟩)) R)) := by
  let Θ : Fin (k + 1) → Type _ := fun i =>
    Matrix (Fin (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R
  let Γ : Fin (k + 1) → Type _ := fun i => GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R
  funext ⟨iv, hi⟩
  by_cases hilast : iv < k
  · rw [show (⟨iv, hi⟩ : Fin (k + 1)) = (⟨iv, hilast⟩ : Fin k).castSucc from rfl,
      @Fin.snoc_castSucc k Θ _ (rectTelescopingTuple Ms Gs) ⟨iv, hilast⟩]
    cases iv with
    | zero =>
        have hM := @Fin.snoc_castSucc k Θ M_last Ms ⟨0, hilast⟩
        have hG := @Fin.snoc_castSucc k Γ G_last Gs ⟨0, hilast⟩
        exact (rectTelescopingTuple_zero (Fin.snoc (α := Θ) Ms M_last)
          (Fin.snoc (α := Γ) Gs G_last) (Nat.zero_lt_succ k)).trans
          ((congrArg₂ (· * ·) hM (congrArg Units.val hG)).trans
            (rectTelescopingTuple_zero Ms Gs hilast).symm)
    | succ t =>
        have ht : t < k := Nat.lt_of_succ_lt hilast
        have hGt : Fin.snoc (α := Γ) Gs G_last ⟨t, Nat.lt_succ_of_lt ht⟩ = Gs ⟨t, ht⟩ :=
          @Fin.snoc_castSucc k Γ G_last Gs ⟨t, ht⟩
        have hM : Fin.snoc (α := Θ) Ms M_last ⟨t + 1, Nat.lt_succ_of_lt hilast⟩ =
            Ms ⟨t + 1, hilast⟩ := @Fin.snoc_castSucc k Θ M_last Ms ⟨t + 1, hilast⟩
        have hG : Fin.snoc (α := Γ) Gs G_last ⟨t + 1, Nat.lt_succ_of_lt hilast⟩ =
            Gs ⟨t + 1, hilast⟩ := @Fin.snoc_castSucc k Γ G_last Gs ⟨t + 1, hilast⟩
        refine (rectTelescopingTuple_succ (Fin.snoc (α := Θ) Ms M_last)
          (Fin.snoc (α := Γ) Gs G_last) t (Nat.succ_lt_succ ht)).trans ?_
        rw [hGt, hM, hG, rectTelescopingTuple_succ Ms Gs t hilast]
  · rw [show (⟨iv, hi⟩ : Fin (k + 1)) = Fin.last k from
      Fin.ext (by simp only [Fin.val_last]; omega), Fin.snoc_last]
    cases k with
    | zero =>
        have hM : Fin.snoc (α := Θ) Ms M_last ⟨0, Nat.zero_lt_one⟩ = M_last :=
          @Fin.snoc_last 0 Θ M_last Ms
        have hG : Fin.snoc (α := Γ) Gs G_last ⟨0, Nat.zero_lt_one⟩ = G_last :=
          @Fin.snoc_last 0 Γ G_last Gs
        refine (rectTelescopingTuple_zero (Fin.snoc (α := Θ) Ms M_last)
          (Fin.snoc (α := Γ) Gs G_last) Nat.zero_lt_one).trans ?_
        dsimp only [prevLastGL]
        rw [hM, hG]
        simp [Matrix.one_mul]
    | succ m =>
        have hGt : Fin.snoc (α := Γ) Gs G_last ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ =
            Gs ⟨m, Nat.lt_succ_self m⟩ :=
          @Fin.snoc_castSucc (m + 1) Γ G_last Gs ⟨m, Nat.lt_succ_self m⟩
        have hM : Fin.snoc (α := Θ) Ms M_last ⟨m + 1, Nat.succ_lt_succ (Nat.lt_succ_self m)⟩ =
            M_last := @Fin.snoc_last (m + 1) Θ M_last Ms
        have hG : Fin.snoc (α := Γ) Gs G_last ⟨m + 1, Nat.succ_lt_succ (Nat.lt_succ_self m)⟩ =
            G_last := @Fin.snoc_last (m + 1) Γ G_last Gs
        refine (rectTelescopingTuple_succ (Fin.snoc (α := Θ) Ms M_last)
          (Fin.snoc (α := Γ) Gs G_last) m (Nat.succ_lt_succ (Nat.lt_succ_self m))).trans ?_
        dsimp only [prevLastGL]
        rw [hGt, hM, hG]

/-- Inductive decomposition of `rectTelescopingTuplePMF` for `k + 1` matrices. -/
private theorem rectTelescopingTuplePMF_snoc
    {R : Type*} [Ring R] [Fintype R] {k : ℕ} (dims : Fin (k + 2) → ℕ)
    (H : ∀ i : Fin (k + 1), Subgroup (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R))
    (ξ : Fin (k + 1) → PMF R) :
    let _ : ∀ i : Fin k, Fintype (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ
      (Nat.lt_succ_of_lt i.2)⟩)) R) := fun _ => Fintype.ofFinite _
    let _ : Fintype (GL (Fin (dims ⟨(Fin.last k).1 + 1,
      Nat.succ_lt_succ (Fin.last k).2⟩)) R) := Fintype.ofFinite _
    rectTelescopingTuplePMF dims H ξ =
      ((rectIIDMatrixTuplePMF (fun i : Fin (k + 1) => dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (fun i : Fin k => ξ ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).bind fun Ms =>
        (prodPMF fun i : Fin k =>
            haarSubgroupPMF (H ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).map fun Gs =>
          (rectTelescopingTuple Ms Gs, prevLastGL Gs)).bind fun p =>
        ((iidMatrixPMF
            (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)
            (dims ⟨(Fin.last k).1 + 1, Nat.succ_lt_succ (Fin.last k).2⟩) (ξ (Fin.last k))).bind
          fun M_last => (haarSubgroupPMF (H (Fin.last k))).map fun G_last =>
            M_last * G_last.val).map fun Y_last =>
          Fin.snoc (α := fun i : Fin (k + 1) =>
              Matrix (Fin (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R)
            p.1
            ((((p.2⁻¹ :
                GL (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)) R)).val :
              Matrix (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩))
                (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)) R) *
              Y_last) := by
  intro _ _
  classical
  let _ : ∀ i : Fin (k + 1), Fintype (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R) :=
    fun _ => Fintype.ofFinite _
  have hprodM := prodPMF_snoc (fun i : Fin (k + 1) =>
    iidMatrixPMF (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (ξ i))
  have hprodH := prodPMF_snoc (fun i : Fin (k + 1) => haarSubgroupPMF (H i))
  rw [rectTelescopingTuplePMF_def, rectIIDMatrixTuplePMF_def, rectIIDMatrixTuplePMF_def,
    hprodM, PMF.bind_bind, PMF.bind_bind]
  dsimp only
  refine congrArg
    (PMF.bind (prodPMF fun i : Fin k =>
      iidMatrixPMF (dims ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.2)⟩)
        (dims ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.2)⟩)
        (ξ ⟨i.1, Nat.lt_succ_of_lt i.2⟩))) (funext fun Ms => ?_)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hprodH]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun M_last => congrArg (PMF.bind _) (funext fun Gs => ?_))
  refine congrArg (fun f => (haarSubgroupPMF (H (Fin.last k))).map f) (funext fun G_last => ?_)
  rw [rectTelescopingTuple_snoc Ms M_last Gs G_last, Matrix.mul_assoc]

/-- One inductive step for `pmfTvDist` of `rectTelescopingTuplePMF`. -/
private theorem pmfTvDist_rectTelescopingTuplePMF_succ_step
    {R : Type*} [Ring R] [Fintype R] [Nontrivial R] {k : ℕ} (dims : Fin (k + 2) → ℕ)
    (H : ∀ i : Fin (k + 1), Subgroup (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R))
    (ξ : Fin (k + 1) → PMF R) :
    pmfTvDist (rectTelescopingTuplePMF dims H ξ) (rectUniformMatrixTuplePMF R dims) ≤
      pmfTvDist
        (rectTelescopingTuplePMF (fun i : Fin (k + 1) => dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (fun i => H ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (fun i => ξ ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
        (rectUniformMatrixTuplePMF R (fun i : Fin (k + 1) => dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) +
      pmfTvDist
        ((iidMatrixPMF
            (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)
            (dims ⟨(Fin.last k).1 + 1, Nat.succ_lt_succ (Fin.last k).2⟩) (ξ (Fin.last k))).bind
          fun M_last => (haarSubgroupPMF (H (Fin.last k))).map fun G_last =>
            M_last * G_last.val)
        (uniformMatrixPMF
          (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)
          (dims ⟨(Fin.last k).1 + 1, Nat.succ_lt_succ (Fin.last k).2⟩) R) := by
  classical
  let dimsInit : Fin (k + 1) → ℕ := fun i => dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let HInit : ∀ i : Fin k, Subgroup (GL (Fin (dimsInit ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R) :=
    fun i => H ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let ξInit : Fin k → PMF R := fun i => ξ ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let _ : ∀ i : Fin k, Fintype (GL (Fin (dimsInit ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R) :=
    fun _ => Fintype.ofFinite _
  let _ : Fintype (GL (Fin (dims ⟨(Fin.last k).1 + 1, Nat.succ_lt_succ (Fin.last k).2⟩)) R) :=
    Fintype.ofFinite _
  let Θ : Fin (k + 1) → Type _ := fun i =>
    Matrix (Fin (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R
  let ρ : PMF (RectTuple R dimsInit ×
      GL (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)) R) :=
    (rectIIDMatrixTuplePMF dimsInit ξInit).bind fun Ms =>
      (prodPMF fun i : Fin k => haarSubgroupPMF (HInit i)).map fun Gs =>
        (rectTelescopingTuple Ms Gs, prevLastGL Gs)
  let μLast : PMF (Θ (Fin.last k)) := (iidMatrixPMF
      (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)
      (dims ⟨(Fin.last k).1 + 1, Nat.succ_lt_succ (Fin.last k).2⟩) (ξ (Fin.last k))).bind
    fun M_last => (haarSubgroupPMF (H (Fin.last k))).map fun G_last => M_last * G_last.val
  let νLast : PMF (Θ (Fin.last k)) := uniformMatrixPMF
    (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)
    (dims ⟨(Fin.last k).1 + 1, Nat.succ_lt_succ (Fin.last k).2⟩) R
  let f : (RectTuple R dimsInit ×
      GL (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)) R) →
      Θ (Fin.last k) → RectTuple R dims :=
    fun p Y => Fin.snoc (α := Θ) p.1 ((((p.2⁻¹ :
      GL (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)) R)).val :
        Matrix (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩))
          (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)) R) * Y)
  have hmid :
      (ρ.bind fun p => νLast.map (f p)) =
        νLast.bind fun U_last => (rectTelescopingTuplePMF dimsInit HInit ξInit).map fun Xs =>
          Fin.snoc (α := Θ) Xs U_last := by
    have hinner : ∀ p, νLast.map (f p) = νLast.map fun U_last => Fin.snoc (α := Θ) p.1 U_last :=
      fun p => by
        have hcomp : f p = (fun U_last => Fin.snoc (α := Θ) p.1 U_last) ∘
            (fun Y : Θ (Fin.last k) =>
              (((p.2⁻¹ : GL (Fin (dims ⟨(Fin.last k).1,
                Nat.lt_succ_of_lt (Fin.last k).2⟩)) R)).val :
                Matrix (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩))
                  (Fin (dims ⟨(Fin.last k).1, Nat.lt_succ_of_lt (Fin.last k).2⟩)) R) * Y) := rfl
        rw [hcomp, ← PMF.map_comp, uniformMatrixPMF_map_mul_gl_left]
    simp_rw [hinner]
    have hfst : ρ.map Prod.fst = rectTelescopingTuplePMF dimsInit HInit ξInit := by
      rw [rectTelescopingTuplePMF_def]
      dsimp only [ρ]
      rw [PMF.map_bind]
      refine congrArg (PMF.bind (rectIIDMatrixTuplePMF dimsInit ξInit)) (funext fun Ms => ?_)
      rw [PMF.map_comp]
      rfl
    rw [← hfst]
    simp only [PMF.map_comp, Function.comp_def]
    change (ρ.bind fun p => νLast.bind fun U_last => PMF.pure (Fin.snoc (α := Θ) p.1 U_last)) =
      νLast.bind fun U_last => ρ.bind fun p => PMF.pure (Fin.snoc (α := Θ) p.1 U_last)
    exact PMF.bind_comm _ _ _
  have hunif :
      rectUniformMatrixTuplePMF R dims =
        νLast.bind fun U_last => (rectUniformMatrixTuplePMF R dimsInit).map fun Xs =>
          Fin.snoc (α := Θ) Xs U_last := by
    have hunif_init :
        (prodPMF fun i : Fin k =>
          uniformMatrixPMF (dims ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.2)⟩)
            (dims ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.2)⟩) R) =
        rectUniformMatrixTuplePMF R dimsInit :=
      (rectUniformMatrixTuplePMF_def R dimsInit).symm
    rw [rectUniformMatrixTuplePMF_def, prodPMF_snoc]
    dsimp only
    rw [hunif_init]
    change ((rectUniformMatrixTuplePMF R dimsInit).bind fun Xs =>
        νLast.bind fun U_last => PMF.pure (Fin.snoc (α := Θ) Xs U_last)) =
      νLast.bind fun U_last => (rectUniformMatrixTuplePMF R dimsInit).bind fun Xs =>
        PMF.pure (Fin.snoc (α := Θ) Xs U_last)
    exact PMF.bind_comm _ _ _
  have hstep1 : pmfTvDist (rectTelescopingTuplePMF dims H ξ) (ρ.bind fun p => νLast.map (f p)) ≤
      pmfTvDist μLast νLast := by
    rw [rectTelescopingTuplePMF_snoc dims H ξ]
    exact pmfTvDist_bind_map_le ρ μLast νLast f
  have hstep2 :
      pmfTvDist (ρ.bind fun p => νLast.map (f p)) (rectUniformMatrixTuplePMF R dims) ≤
        pmfTvDist (rectTelescopingTuplePMF dimsInit HInit ξInit)
          (rectUniformMatrixTuplePMF R dimsInit) := by
    rw [hmid, hunif]
    exact pmfTvDist_bind_map_le νLast (rectTelescopingTuplePMF dimsInit HInit ξInit)
      (rectUniformMatrixTuplePMF R dimsInit) (fun U_last Xs => Fin.snoc (α := Θ) Xs U_last)
  exact (pmfTvDist_triangle _ _ _).trans ((add_comm _ _).trans_le (add_le_add hstep2 hstep1))

/-- Inductive total variation bound for `rectTelescopingTuplePMF` against
`rectUniformMatrixTuplePMF` over any finite nontrivial ring `R`. -/
theorem pmfTvDist_rectTelescopingTuplePMF_le
    {R : Type*} [Ring R] [Fintype R] [Nontrivial R] {k : ℕ} (dims : Fin (k + 1) → ℕ)
    (H : ∀ i : Fin k, Subgroup (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R))
    (ξ : Fin k → PMF R) (B : Fin k → ℝ)
    (hB : ∀ i : Fin k,
      pmfTvDist
          ((iidMatrixPMF (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
              (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (ξ i)).bind fun M =>
            (haarSubgroupPMF (H i)).map fun g => M * g.val)
          (uniformMatrixPMF (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) R) ≤ B i) :
    pmfTvDist (rectTelescopingTuplePMF dims H ξ) (rectUniformMatrixTuplePMF R dims) ≤
      ∑ i : Fin k, B i := by
  induction k with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hsub : Subsingleton (RectTuple R dims) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
      have heq_one : ∀ P : PMF (RectTuple R dims), P default = 1 := fun P => by
        have hts := P.tsum_coe
        rw [tsum_fintype, Finset.sum_eq_single default
          (fun y _ hy => False.elim (hy (Subsingleton.elim y default)))
          (fun h => False.elim (h (Finset.mem_univ _)))] at hts
        exact hts
      rw [show rectTelescopingTuplePMF dims H ξ = rectUniformMatrixTuplePMF R dims from
        PMF.ext fun Xs => by rw [Subsingleton.elim Xs default, heq_one, heq_one], pmfTvDist_self]
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      exact (pmfTvDist_rectTelescopingTuplePMF_succ_step dims H ξ).trans
        (add_le_add (ih _ _ _ _ fun i => hB ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (hB (Fin.last k)))

/-- Strict inductive total variation bound for `rectTelescopingTuplePMF` against
`rectUniformMatrixTuplePMF` when `0 < k` and every single-matrix inequality is strict. -/
theorem pmfTvDist_rectTelescopingTuplePMF_lt
    {R : Type*} [Ring R] [Fintype R] [Nontrivial R] {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ)
    (H : ∀ i : Fin k, Subgroup (GL (Fin (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) R))
    (ξ : Fin k → PMF R) (B : Fin k → ℝ)
    (hB : ∀ i : Fin k,
      pmfTvDist
          ((iidMatrixPMF (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
              (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (ξ i)).bind fun M =>
            (haarSubgroupPMF (H i)).map fun g => M * g.val)
          (uniformMatrixPMF (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) R) < B i) :
    pmfTvDist (rectTelescopingTuplePMF dims H ξ) (rectUniformMatrixTuplePMF R dims) <
      ∑ i : Fin k, B i := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ k =>
      rw [Fin.sum_univ_castSucc]
      exact (pmfTvDist_rectTelescopingTuplePMF_succ_step dims H ξ).trans_lt
        (add_lt_add_of_le_of_lt
          (pmfTvDist_rectTelescopingTuplePMF_le _ _ _ _ fun i =>
            (hB ⟨i.1, Nat.lt_succ_of_lt i.2⟩).le)
          (hB (Fin.last k)))

end RectangularTelescoping

section RectangularZMod

/-- Helper rewriting the `haarSubgroupPMF (Matrix.specialLinearSubgroup n R)` right-multiplication
kernel as the `haarSLPMF n R` right-multiplication kernel. -/
private theorem bind_haarSpecialLinearSubgroup_eq_haarSLPMF
    {R : Type*} [CommRing R] [Fintype R] (m n : ℕ) (ξ : PMF R) :
    ((iidMatrixPMF m n ξ).bind fun M =>
      (haarSubgroupPMF (Matrix.specialLinearSubgroup n R)).map fun g => M * g.val) =
    (iidMatrixPMF m n ξ).bind fun M =>
      (haarSLPMF n R).map fun g => M * (g : Matrix (Fin n) (Fin n) R) := by
  refine congrArg (PMF.bind (iidMatrixPMF m n ξ)) (funext fun M => ?_)
  rw [← haarSLPMF_map_toGL, PMF.map_comp]
  symm
  change ((haarSLPMF n R).bind fun a => PMF.pure (a : Matrix (Fin n) (Fin n) R)).bind
      (fun g => PMF.pure (M * g)) =
    (haarSLPMF n R).bind fun a =>
      PMF.pure (((fun g => M * g.val) ∘ Matrix.SpecialLinearGroup.toGL) a)
  rw [PMF.bind_bind]
  exact congrArg (PMF.bind (haarSLPMF n R)) (funext fun a => by simp [PMF.pure_bind])

/-- Uniform distribution on two distinct elements `a ≠ b` of a finite type `α`. -/
private noncomputable def twoPointUniformPMF {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) : PMF α :=
  PMF.ofFintype (fun x => if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0) (by
    have hsum : ∑ x : α, (if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0) =
        ∑ x ∈ ({a, b} : Finset α), (1 / 2 : ℝ≥0∞) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset α))]
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp [hx]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hx.1, hx.2]
    rw [hsum, Finset.sum_pair hab]
    exact ENNReal.add_halves 1)

@[simp]
private lemma twoPointUniformPMF_apply {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (x : α) :
    twoPointUniformPMF a b hab x = if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0 := by
  unfold twoPointUniformPMF
  exact PMF.ofFintype_apply _ x

/-- Clamped rectangular total variation error bound over `ZMod (p ^ a)`:
`C * ∑ i, exp(ε (m_i + n_i)) * p^{max(a(m_i - n_i), 0)} * (‖ξ mod p‖_2^{m_i} + ‖ξ mod p‖_∞^{n_i})`.
-/
noncomputable def rectZModErrorBound
    (p a : ℕ) [Fact p.Prime] [NeZero a] {k : ℕ} (dims : Fin (k + 1) → ℕ)
    (ξ : PMF (ZMod (p ^ a))) (ε C : ℝ) : ℝ :=
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  C * ∑ i : Fin k,
    Real.exp (ε * ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℝ) +
      dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) *
    (p : ℝ) ^ max ((a : ℤ) * ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℤ) -
      dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) 0 *
    (pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^
        dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ +
      pmfLInfNorm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^
        dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

/-- Definitional unfolding of `rectZModErrorBound` when `[NeZero p]` is in scope. -/
lemma rectZModErrorBound_def
    (p a : ℕ) [Fact p.Prime] [NeZero a] [NeZero p]
    {k : ℕ} (dims : Fin (k + 1) → ℕ) (ξ : PMF (ZMod (p ^ a))) (ε C : ℝ) :
    rectZModErrorBound p a dims ξ ε C =
      C * ∑ i : Fin k,
        Real.exp (ε * ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℝ) +
          dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) *
        (p : ℝ) ^ max ((a : ℤ) * ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℤ) -
          dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) 0 *
        (pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^
            dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ +
          pmfLInfNorm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^
            dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
  unfold rectZModErrorBound
  convert rfl

/-- When `n_i ≤ m_i` for every step `i`, `rectZModErrorBound` simplifies to the unclamped sum with
`p^{a(m_i - n_i)}`. -/
theorem rectZModErrorBound_tall_eq
    (p a : ℕ) [Fact p.Prime] [NeZero a] [NeZero p]
    {k : ℕ} (dims : Fin (k + 1) → ℕ)
    (htall : ∀ i : Fin k,
      dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ≤ dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    (ξ : PMF (ZMod (p ^ a))) (ε C : ℝ) :
    rectZModErrorBound p a dims ξ ε C =
      C * ∑ i : Fin k,
        Real.exp (ε * ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℝ) +
          dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) *
        (p : ℝ) ^ ((a : ℤ) * ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℤ) -
          dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) *
        (pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^
            dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ +
          pmfLInfNorm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^
            dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
  rw [rectZModErrorBound_def]
  have hmax : ∀ i : Fin k,
      max ((a : ℤ) * ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℤ) -
        dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) 0 =
      (a : ℤ) * ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℤ) -
        dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := fun i =>
    max_eq_left (mul_nonneg (Int.natCast_nonneg a) (sub_nonneg.mpr (by exact_mod_cast htall i)))
  simp_rw [hmax]

/-- Quantitative total variation estimate for rectangular telescoping tuples over `ZMod (p ^ a)`
under `SingleMatrixZModRectEst` with clamped exponent `max (a * (m_i - n_i)) 0`. -/
theorem rect_zmod_telescoping_tvDist_lt
    {p a : ℕ} [Fact p.Prime] [NeZero a] {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ)
    (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModRectEst p a ξ ε C) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist
        (rectTelescopingTuplePMF dims
          (fun i => Matrix.specialLinearSubgroup
            (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (ZMod (p ^ a))) (fun _ => ξ))
        (rectUniformMatrixTuplePMF (ZMod (p ^ a)) dims) <
      rectZModErrorBound p a dims ξ ε C := by
  dsimp only
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  rw [rectZModErrorBound_def, Finset.mul_sum]
  refine pmfTvDist_rectTelescopingTuplePMF_lt hk dims _ (fun _ => ξ) _ fun i => ?_
  rw [bind_haarSpecialLinearSubgroup_eq_haarSLPMF]
  simpa only [mul_assoc] using (singleMatrixZModRectEst_iff.mp hest)
    (dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (hdims i)

/-- Quantitative universality for the final product `(M_1 ⋯ M_k) * G_k` of composable rectangular
i.i.d. random matrices over `ZMod (p ^ a)` with `G_k` Haar-distributed on `SL_{dims k}`. -/
theorem rect_zmod_prod_tvDist_lt
    {p a : ℕ} [Fact p.Prime] [NeZero a] {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ)
    (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModRectEst p a ξ ε C) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist
        ((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).bind fun M =>
          (haarSubgroupPMF (Matrix.specialLinearSubgroup
            (dims ⟨(k - 1) + 1, Nat.succ_lt_succ (Nat.sub_lt hk zero_lt_one)⟩)
            (ZMod (p ^ a)))).map fun g => M * g.val)
        (rectUniformMatrixProdPMF (ZMod (p ^ a)) hk dims) <
      rectZModErrorBound p a dims ξ ε C := by
  dsimp only
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  have hfinal := rectTelescopingTuplePMF_map_finalProd_eq hk dims
    (fun i => Matrix.specialLinearSubgroup
      (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (ZMod (p ^ a)))
    (fun _ => ξ)
  dsimp only at hfinal
  rw [← hfinal, rectUniformMatrixProdPMF_def]
  exact (pmfTvDist_map_le _ _ _).trans_lt (rect_zmod_telescoping_tvDist_lt hk dims hdims hest)

/-- Quantitative universality for any family of right-`SL`-invariant statistics of partial
products of rectangular i.i.d. random matrices over `ZMod (p ^ a)`. -/
theorem rect_zmod_partialProd_invariant_tvDist_lt
    {p a : ℕ} [Fact p.Prime] [NeZero a] {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ)
    (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModRectEst p a ξ ε C)
    {α : Fin k → Type*}
    (f : ∀ j : Fin k,
      Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
        (Fin (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) (ZMod (p ^ a)) → α j)
    (hf : ∀ j : Fin k, IsRightSLInvariant (f j)) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist
        ((rectIIDMatrixTuplePMF dims (fun _ => ξ)).map (fun Ms j => f j (rectPartialProd Ms j)))
        ((rectUniformMatrixTuplePMF (ZMod (p ^ a)) dims).map
          (fun Us j => f j (rectPartialProd Us j))) <
      rectZModErrorBound p a dims ξ ε C := by
  dsimp only
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  rw [← rectTelescopingTuplePMF_map_partialProd_eq dims
    (fun i => Matrix.specialLinearSubgroup
      (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (ZMod (p ^ a))) (fun _ => le_rfl) (fun _ => ξ) f hf]
  exact (pmfTvDist_map_le _ _ _).trans_lt (rect_zmod_telescoping_tvDist_lt hk dims hdims hest)

/-- Quantitative universality for any right-`SL_{dims k}`-invariant statistic `f (M_1 ⋯ M_k)` of a
product of composable rectangular i.i.d. matrices over `ZMod (p ^ a)`. -/
theorem rect_zmod_prod_invariant_tvDist_lt
    {p a : ℕ} [Fact p.Prime] [NeZero a] {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ)
    (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModRectEst p a ξ ε C)
    {α : Type*}
    (f : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
      (Fin (dims ⟨(k - 1) + 1, Nat.succ_lt_succ (Nat.sub_lt hk zero_lt_one)⟩))
      (ZMod (p ^ a)) → α)
    (hf : IsRightSLInvariant f) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist
        ((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).map f)
        ((rectUniformMatrixProdPMF (ZMod (p ^ a)) hk dims).map f) <
      rectZModErrorBound p a dims ξ ε C := by
  dsimp only
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  let jLast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  let f_j : ∀ j : Fin k,
      Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
        (Fin (dims ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) (ZMod (p ^ a)) →
      Option α := fun j M =>
    if h : j = jLast then
      some (f (cast (congrArg (fun idx : Fin k =>
        Matrix (Fin (dims ⟨0, Nat.zero_lt_succ k⟩))
          (Fin (dims ⟨idx.1 + 1, Nat.succ_lt_succ idx.2⟩)) (ZMod (p ^ a))) h) M))
    else none
  have hinv_j : ∀ j : Fin k, IsRightSLInvariant (f_j j) := by
    intro j
    rw [isRightSLInvariant_iff]
    intro M g
    dsimp only [f_j]
    split_ifs with h
    · subst h
      congr 1
      exact (isRightSLInvariant_iff f).mp hf M g
    · rfl
  let unwrap : (∀ j : Fin k, Option α) → Option α := fun v => v jLast
  have hwrap : ∀ P : PMF (RectTuple (ZMod (p ^ a)) dims),
      ((P.map fun Ms => rectPartialProd Ms jLast).map f).map some =
        (P.map fun Ms j => f_j j (rectPartialProd Ms j)).map unwrap := by
    intro P
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1
    funext Ms
    dsimp [Function.comp_def, unwrap, f_j]
    rw [dite_eq_left rfl]
    rfl
  have htv_some :
      pmfTvDist ((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).map f)
          ((rectUniformMatrixProdPMF (ZMod (p ^ a)) hk dims).map f) =
        pmfTvDist
          (((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).map f).map some)
          (((rectUniformMatrixProdPMF (ZMod (p ^ a)) hk dims).map f).map some) := by
    classical
    obtain ⟨a₀, _⟩ := ((rectUniformMatrixProdPMF (ZMod (p ^ a)) hk dims).map f).support_nonempty
    refine le_antisymm ?_ (pmfTvDist_map_le some _ _)
    have hinv_map : ∀ μ : PMF α,
        (μ.map some).map (fun o => o.elim a₀ id) = μ := by
      intro μ
      rw [PMF.map_comp]
      ext x
      have hcomp : (fun o : Option α => o.elim a₀ id) ∘ some = id := rfl
      rw [hcomp]
      simp
    have hle := pmfTvDist_map_le (fun o : Option α => o.elim a₀ id)
      (((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).map f).map some)
      (((rectUniformMatrixProdPMF (ZMod (p ^ a)) hk dims).map f).map some)
    rwa [hinv_map, hinv_map] at hle
  rw [htv_some, rectIIDMatrixProdPMF_def, rectUniformMatrixProdPMF_def, hwrap, hwrap]
  exact (pmfTvDist_map_le unwrap _ _).trans_lt
    (rect_zmod_partialProd_invariant_tvDist_lt hk dims hdims hest f_j hinv_j)

/-- Joint quantitative universality for the flag of cokernel isomorphism classes
`j ↦ cokernelIsoClass (M_1 ⋯ M_j)` of composable rectangular matrices over `ZMod (p ^ a)`. -/
theorem rect_zmod_cokernel_flag_tvDist_lt
    {p a : ℕ} [Fact p.Prime] [NeZero a] {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ)
    (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModRectEst p a ξ ε C) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist
        ((rectIIDMatrixTuplePMF dims (fun _ => ξ)).map
          (fun Ms j => cokernelIsoClass (rectPartialProd Ms j)))
        ((rectUniformMatrixTuplePMF (ZMod (p ^ a)) dims).map
          (fun Us j => cokernelIsoClass (rectPartialProd Us j))) <
      rectZModErrorBound p a dims ξ ε C :=
  rect_zmod_partialProd_invariant_tvDist_lt hk dims hdims hest (fun _ M => cokernelIsoClass M)
    (fun _ => (cokernelIsoClass_isRightGLInvariant _ _).isRightSLInvariant)

/-- Joint quantitative universality for the decreasing sequence of column spans
`j ↦ colSpan (M_1 ⋯ M_j)` of composable rectangular matrices over `ZMod (p ^ a)`. -/
theorem rect_zmod_colSpan_flag_tvDist_lt
    {p a : ℕ} [Fact p.Prime] [NeZero a] {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ)
    (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModRectEst p a ξ ε C) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist
        ((rectIIDMatrixTuplePMF dims (fun _ => ξ)).map
          (fun Ms j => colSpan (rectPartialProd Ms j)))
        ((rectUniformMatrixTuplePMF (ZMod (p ^ a)) dims).map
          (fun Us j => colSpan (rectPartialProd Us j))) <
      rectZModErrorBound p a dims ξ ε C :=
  rect_zmod_partialProd_invariant_tvDist_lt hk dims hdims hest (fun _ M => colSpan M)
    (fun _ => (colSpan_isRightGLInvariant _ _).isRightSLInvariant)

/-- Quantitative universality for the antitone nested flag `rectColSpanFlag` of composable
rectangular matrices over `ZMod (p ^ a)`. -/
theorem rect_zmod_colSpanFlag_tvDist_lt
    {p a : ℕ} [Fact p.Prime] [NeZero a] {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ)
    (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModRectEst p a ξ ε C) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist
        ((rectIIDMatrixTuplePMF dims (fun _ => ξ)).map rectColSpanFlag)
        ((rectUniformMatrixTuplePMF (ZMod (p ^ a)) dims).map rectColSpanFlag) <
      rectZModErrorBound p a dims ξ ε C := by
  classical
  dsimp only
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  let liftFlag :
      (Fin k → Submodule (ZMod (p ^ a)) (Fin (dims ⟨0, Nat.zero_lt_succ k⟩) → ZMod (p ^ a))) →
      { S : Fin k →
          Submodule (ZMod (p ^ a)) (Fin (dims ⟨0, Nat.zero_lt_succ k⟩) → ZMod (p ^ a)) //
        Antitone S } :=
    fun S => if h : ∃ Ms : RectTuple (ZMod (p ^ a)) dims,
        (fun j => colSpan (rectPartialProd Ms j)) = S then
      rectColSpanFlag (Classical.choose h)
    else
      ⟨fun _ => ⊥, antitone_const⟩
  have hcomp : rectColSpanFlag = liftFlag ∘ fun Ms : RectTuple (ZMod (p ^ a)) dims =>
      fun j => colSpan (rectPartialProd Ms j) := by
    ext Ms : 1
    dsimp [Function.comp_def, liftFlag]
    have hex : ∃ Ms' : RectTuple (ZMod (p ^ a)) dims,
        (fun j => colSpan (rectPartialProd Ms' j)) =
          (fun j => colSpan (rectPartialProd Ms j)) := ⟨Ms, rfl⟩
    refine Eq.trans ?_ (dite_eq_left
      (c := ∃ Ms' : RectTuple (ZMod (p ^ a)) dims,
        (fun j => colSpan (rectPartialProd Ms' j)) =
          (fun j => colSpan (rectPartialProd Ms j)))
      (t := fun h => rectColSpanFlag (Classical.choose h))
      (e := fun _ => ⟨fun _ => ⊥, antitone_const⟩) hex).symm
    exact ((rectColSpanFlag_eq_iff (Classical.choose hex) Ms).mpr
      (fun j => congrFun (Classical.choose_spec hex) j)).symm
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp]
  exact (pmfTvDist_map_le liftFlag _ _).trans_lt
    (rect_zmod_colSpan_flag_tvDist_lt hk dims hdims hest)

/-- Quantitative universality for the cokernel isomorphism class of the final rectangular product
`M_1 ⋯ M_k` over `ZMod (p ^ a)`. -/
theorem rect_zmod_prod_cokernel_tvDist_lt
    {p a : ℕ} [Fact p.Prime] [NeZero a] {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ)
    (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModRectEst p a ξ ε C) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist
        ((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).map cokernelIsoClass)
        ((rectUniformMatrixProdPMF (ZMod (p ^ a)) hk dims).map cokernelIsoClass) <
      rectZModErrorBound p a dims ξ ε C :=
  rect_zmod_prod_invariant_tvDist_lt hk dims hdims hest cokernelIsoClass
    (cokernelIsoClass_isRightGLInvariant _ _).isRightSLInvariant

/-- Quantitative universality for the column span of the final rectangular product
`M_1 ⋯ M_k` over `ZMod (p ^ a)`. -/
theorem rect_zmod_prod_colSpan_tvDist_lt
    {p a : ℕ} [Fact p.Prime] [NeZero a] {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ)
    (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModRectEst p a ξ ε C) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist
        ((rectIIDMatrixProdPMF hk dims (fun _ => ξ)).map colSpan)
        ((rectUniformMatrixProdPMF (ZMod (p ^ a)) hk dims).map colSpan) <
      rectZModErrorBound p a dims ξ ε C :=
  rect_zmod_prod_invariant_tvDist_lt hk dims hdims hest colSpan
    (colSpan_isRightGLInvariant _ _).isRightSLInvariant

/-- Specialization to tall or square steps (`n_i ≤ m_i` for every `i`): in this regime
`max (a * (m_i - n_i)) 0 = a * (m_i - n_i)`, so the unclamped exponent `p^{a(m_i - n_i)}` holds
verbatim. -/
theorem rect_zmod_tall_tvDist_lt
    {p a : ℕ} [Fact p.Prime] [NeZero a] {k : ℕ} (hk : 0 < k) (dims : Fin (k + 1) → ℕ)
    (hdims : ∀ i : Fin k, 0 < dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    (htall : ∀ i : Fin k,
      dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ≤ dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} (hest : SingleMatrixZModRectEst p a ξ ε C) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist
        (rectTelescopingTuplePMF dims
          (fun i => Matrix.specialLinearSubgroup
            (dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (ZMod (p ^ a))) (fun _ => ξ))
        (rectUniformMatrixTuplePMF (ZMod (p ^ a)) dims) <
      C * ∑ i : Fin k,
        Real.exp (ε * ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℝ) +
          dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) *
        (p : ℝ) ^ ((a : ℤ) * ((dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℤ) -
          dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) *
        (pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^
            dims ⟨i.1, Nat.lt_succ_of_lt i.2⟩ +
          pmfLInfNorm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^
            dims ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
  dsimp only
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  rw [← rectZModErrorBound_tall_eq p a dims htall ξ ε C]
  exact rect_zmod_telescoping_tvDist_lt hk dims hdims hest

/-- Unconditional counterexample refuting the unclamped exponent `p^{a(m_i - n_i)}` when
`m_i < n_i`: over `ZMod (5 ^ 1)` with uniform `{0, 1}` entries `ξ` (which satisfies both
`NotConcentratedModMaximalIdeal` and `NotAffineProperSubring`), at `ε = 1 / 2`, `k = 1`, and
`dims = ![1, n]`, no constant `C : ℝ` makes the unclamped bound hold for all `n ≥ 1`. -/
theorem rect_zmod_unclamped_exponent_counterexample :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : NeZero (5 ^ 1) := NeZero.pow
    ∃ ξ : PMF (ZMod (5 ^ 1)),
      NotConcentratedModMaximalIdeal (ZMod (5 ^ 1)) ξ ∧
      NotAffineProperSubring (ZMod (5 ^ 1)) ξ ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
        pmfTvDist
            ((rectIIDMatrixTuplePMF (![1, n] : Fin 2 → ℕ) (fun _ => ξ)).map
              (fun Ms j => cokernelIsoClass (rectPartialProd Ms j)))
            ((rectUniformMatrixTuplePMF (ZMod (5 ^ 1)) (![1, n] : Fin 2 → ℕ)).map
              (fun Us j => cokernelIsoClass (rectPartialProd Us j))) <
          C * Real.exp ((1 / 2 : ℝ) * ((1 : ℝ) + n)) *
            (5 : ℝ) ^ ((1 : ℤ) * ((1 : ℤ) - n)) *
            (pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self 5 (NeZero.ne 1)) (ZMod 5))) ^ (1 : ℕ) +
              pmfLInfNorm
                (ξ.map (ZMod.castHom (dvd_pow_self 5 (NeZero.ne 1)) (ZMod 5))) ^ n) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime (5 ^ 1)) := ⟨by decide⟩
  let _ : NeZero (5 ^ 1) := NeZero.pow
  let ξ : PMF (ZMod (5 ^ 1)) := twoPointUniformPMF (0 : ZMod (5 ^ 1)) 1 zero_ne_one
  have hξ0 : ξ 0 = (1 / 2 : ℝ≥0∞) := by simp [ξ]
  have hξ1 : ξ 1 = (1 / 2 : ℝ≥0∞) := by simp [ξ]
  have h0_supp : (0 : ZMod (5 ^ 1)) ∈ ξ.support := by rw [PMF.mem_support_iff, hξ0]; norm_num
  have h1_supp : (1 : ZMod (5 ^ 1)) ∈ ξ.support := by rw [PMF.mem_support_iff, hξ1]; norm_num
  have hnc : NotConcentratedModMaximalIdeal (ZMod (5 ^ 1)) ξ :=
    (notConcentratedModMaximalIdeal_iff_exists_unit_diff _ _).mpr ⟨1, h1_supp, 0, h0_supp, by simp⟩
  refine ⟨ξ, hnc, notAffineProperSubring_zmod (5 ^ 1) ξ, ?_⟩
  rintro ⟨C, hC⟩
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
      linarith [Real.exp_one_lt_three]
    nlinarith [Real.exp_nonneg (1 / 2 : ℝ)]
  have hratio_lt : Real.exp (1 / 2 : ℝ) / 5 < 1 / 2 := by linarith
  have hratio_pos : 0 < (Real.exp (1 / 2 : ℝ) / 5) / (1 / 2 : ℝ) := by positivity
  have hratio_lt1 : (Real.exp (1 / 2 : ℝ) / 5) / (1 / 2 : ℝ) < 1 := by
    rw [div_lt_one (by norm_num)]
    exact hratio_lt
  let K0 : ℝ := max C 0 * Real.exp (1 / 2 : ℝ) * 5 * 2
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((Real.exp (1 / 2 : ℝ) / 5) / (1 / 2 : ℝ)) ^ n * K0 < 1 / 2 := by
    have hmul := (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_pos.le hratio_lt1).mul_const K0
    rw [zero_mul] at hmul
    exact hmul.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  let n := max N0 1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_right N0 1)
  let d1 : Fin 2 → ℕ := ![1, n]
  let μ_n := (rectIIDMatrixTuplePMF d1 (fun _ => ξ)).map
    (fun Ms j => cokernelIsoClass (rectPartialProd Ms j))
  let ν_n := (rectUniformMatrixTuplePMF (ZMod (5 ^ 1)) d1).map
    (fun Us j => cokernelIsoClass (rectPartialProd Us j))
  let y₀ : Fin 1 → CokernelIsoClass (ZMod (5 ^ 1)) (d1 ⟨0, Nat.zero_lt_succ 1⟩) :=
    fun j => cokernelIsoClass
      (0 : Matrix (Fin (d1 ⟨0, Nat.zero_lt_succ 1⟩))
        (Fin (d1 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) (ZMod (5 ^ 1)))
  have hiid_ge : ((1 / 2 : ℝ) ^ n) ≤ (μ_n y₀).toReal := by
    let Ms0 : RectTuple (ZMod (5 ^ 1)) d1 := fun _ => 0
    have heq0 : y₀ = fun j => cokernelIsoClass (rectPartialProd Ms0 j) := by
      ext j
      rw [show j = ⟨0, Nat.zero_lt_one⟩ from Subsingleton.elim j _, rectPartialProd_zero]
    have hmap_ge : rectIIDMatrixTuplePMF d1 (fun _ => ξ) Ms0 ≤ μ_n y₀ := by
      dsimp only [μ_n]
      rw [PMF.map_apply, tsum_fintype]
      have hsingle := Finset.single_le_sum
        (f := fun Ms : RectTuple (ZMod (5 ^ 1)) d1 =>
          if y₀ = (fun j => cokernelIsoClass (rectPartialProd Ms j))
          then rectIIDMatrixTuplePMF d1 (fun _ => ξ) Ms else 0)
        (fun _ _ => by positivity) (Finset.mem_univ Ms0)
      simp only [heq0, ↓reduceIte] at hsingle
      convert hsingle
    have hMs0_val : rectIIDMatrixTuplePMF d1 (fun _ => ξ) Ms0 = ((1 / 2 : ℝ≥0∞)) ^ n := by
      rw [rectIIDMatrixTuplePMF_def, prodPMF_apply]
      simp [Ms0, hξ0, d1]
    have htoReal := ENNReal.toReal_mono (PMF.apply_ne_top μ_n y₀) hmap_ge
    rw [hMs0_val, ENNReal.toReal_pow] at htoReal
    simpa [one_div] using htoReal
  have hunif_eq : (ν_n y₀).toReal = (1 / 5 : ℝ) ^ n := by
    let Us0 : RectTuple (ZMod (5 ^ 1)) d1 := fun _ => 0
    have hiff : ∀ Us : RectTuple (ZMod (5 ^ 1)) d1,
        (y₀ = fun j => cokernelIsoClass (rectPartialProd Us j)) ↔ Us = Us0 := by
      intro Us
      constructor
      · intro h
        have h0 := congrFun h ⟨0, Nat.zero_lt_one⟩
        dsimp only [y₀] at h0
        rw [rectPartialProd_zero, cokernelIsoClass_eq_iff] at h0
        obtain ⟨e⟩ := h0
        ext i r c
        have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim i _
        subst hi0
        have hsub1 : Subsingleton (Fin (d1 ⟨(0 : Fin 1).1, Nat.lt_succ_of_lt (0 : Fin 1).2⟩)) := by
          change Subsingleton (Fin 1)
          infer_instance
        let r0 : Fin (d1 ⟨(0 : Fin 1).1, Nat.lt_succ_of_lt (0 : Fin 1).2⟩) := ⟨0, Nat.zero_lt_one⟩
        have hr0 : r = r0 := @Subsingleton.elim _ hsub1 r r0
        subst hr0
        by_contra hne
        have hne_val : Us ⟨0, Nat.zero_lt_one⟩ r0 c ≠ 0 := by simpa [Us0] using hne
        have htop : colSpan (Us ⟨0, Nat.zero_lt_one⟩) = ⊤ := by
          rw [eq_top_iff]
          intro v _
          rw [colSpan_def, LinearMap.mem_range]
          refine ⟨Pi.single c ((Us ⟨0, Nat.zero_lt_one⟩ r0 c)⁻¹ * v r0), ?_⟩
          ext r'
          rw [@Subsingleton.elim _ hsub1 r' r0]
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single c]
          · simp only [Pi.single_eq_same]
            rw [← mul_assoc, mul_inv_cancel₀ hne_val, one_mul]
          · intro c' _ hc'
            simp [Pi.single_eq_of_ne hc']
          · intro h
            exact False.elim (h (Finset.mem_univ _))
        have hsub : Subsingleton (CokernelMod (Us ⟨0, Nat.zero_lt_one⟩)) :=
          cokernelMod_subsingleton_of_colSpan_eq_top htop
        have hcard1 : Fintype.card (CokernelMod (Us ⟨0, Nat.zero_lt_one⟩)) = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨0, fun x => Subsingleton.elim x 0⟩
        have hcard5 : Fintype.card
            (CokernelMod (0 : Matrix (Fin 1) (Fin n) (ZMod (5 ^ 1)))) = 5 := by
          have hcard := cokernelMod_zero_card (ZMod (5 ^ 1)) 1 n
          rw [ZMod.card] at hcard
          norm_num at hcard
          convert hcard
        change CokernelMod (0 : Matrix (Fin 1) (Fin n) (ZMod (5 ^ 1))) ≃ₗ[ZMod (5 ^ 1)]
          CokernelMod (Us ⟨0, Nat.zero_lt_one⟩) at e
        have hcards := Fintype.card_congr e.toEquiv
        omega
      · rintro rfl
        ext j
        rw [show j = ⟨0, Nat.zero_lt_one⟩ from Subsingleton.elim j _, rectPartialProd_zero]
    have hmap_val : ν_n y₀ = rectUniformMatrixTuplePMF (ZMod (5 ^ 1)) d1 Us0 := by
      dsimp only [ν_n]
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single Us0]
      · simp [(hiff Us0).mpr rfl]
      · intro Us _ hne
        have hnot : ¬ (y₀ = fun j => cokernelIsoClass (rectPartialProd Us j)) :=
          fun h => hne ((hiff Us).mp h)
        simp only [hnot, ↓reduceIte]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    have hcard_mat :
        Fintype.card (Matrix (Fin (d1 ⟨(0 : Fin 1).1, Nat.lt_succ_of_lt (0 : Fin 1).2⟩))
          (Fin (d1 ⟨(0 : Fin 1).1 + 1, Nat.succ_lt_succ (0 : Fin 1).2⟩))
          (ZMod (5 ^ 1))) = 5 ^ n := by
      rw [Fintype.card_congr (Matrix.of
          (m := Fin (d1 ⟨(0 : Fin 1).1, Nat.lt_succ_of_lt (0 : Fin 1).2⟩))
          (n := Fin (d1 ⟨(0 : Fin 1).1 + 1, Nat.succ_lt_succ (0 : Fin 1).2⟩))
          (α := ZMod (5 ^ 1))).symm,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card]
      simp [d1]
    rw [hmap_val, rectUniformMatrixTuplePMF_def, prodPMF_apply, Fin.prod_univ_one]
    dsimp only [Us0]
    rw [uniformMatrixPMF_apply, hcard_mat]
    simp [one_div, inv_pow]
  have htv_ge : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n ≤ pmfTvDist μ_n ν_n := by
    have h1 := pmfTvDist_ge_abs_sub μ_n ν_n y₀
    rw [hunif_eq] at h1
    have h5le : (1 / 5 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      have hpow : (2 : ℝ) ^ (n + 1) ≤ (5 : ℝ) ^ n := by
        have hstep : ∀ m : ℕ, 1 ≤ m → 2 ^ (m + 1) ≤ 5 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ d _ ih =>
              calc
                2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
                _ ≤ 5 * 5 ^ d := Nat.mul_le_mul (by norm_num) ih
                _ = 5 ^ (d + 1) := by ring
        exact_mod_cast hstep n hn_pos
      calc (1 / 5 : ℝ) ^ n = ((5 : ℝ) ^ n)⁻¹ := by simp [one_div]
        _ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := inv_anti₀ (by positivity) hpow
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [pow_succ', mul_inv, ← inv_pow, one_div]
    exact (by linarith : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n ≤ (μ_n y₀).toReal - (1 / 5 : ℝ) ^ n).trans
      ((le_abs_self _).trans h1)
  let xiMod := ξ.map (ZMod.castHom (dvd_pow_self 5 (NeZero.ne 1)) (ZMod 5))
  let E_n : ℝ := Real.exp ((1 / 2 : ℝ) * ((1 : ℝ) + n)) * (5 : ℝ) ^ ((1 : ℤ) * ((1 : ℤ) - n))
  have hsum2 : pmfL2Norm xiMod ^ (1 : ℕ) + pmfLInfNorm xiMod ^ n ≤ 2 := by
    have hl2 : pmfL2Norm xiMod ^ (1 : ℕ) ≤ 1 := by rw [pow_one]; exact pmfL2Norm_le_one _
    have hlinf : pmfLInfNorm xiMod ^ n ≤ 1 :=
      pow_le_one₀ (pmfLInfNorm_nonneg _) (pmfLInfNorm_le_one _)
    linarith
  have hzpow : E_n = Real.exp (1 / 2 : ℝ) * 5 * (Real.exp (1 / 2 : ℝ) / 5) ^ n := by
    dsimp only [E_n]
    have hexp : Real.exp ((1 / 2 : ℝ) * ((1 : ℝ) + n)) =
        Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ)) ^ n := by
      rw [mul_add, mul_one, Real.exp_add, ← Real.rpow_natCast, Real.exp_mul, Real.rpow_natCast]
    have h5 : (5 : ℝ) ^ ((1 : ℤ) * ((1 : ℤ) - n)) = 5 * (5 : ℝ)⁻¹ ^ n := by
      rw [one_mul, zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
    rw [hexp, h5, div_pow, inv_pow, div_eq_mul_inv]
    ring
  have hexp_nn : 0 ≤ E_n := by dsimp only [E_n]; positivity
  have hsum_nn : 0 ≤ pmfL2Norm xiMod ^ (1 : ℕ) + pmfLInfNorm xiMod ^ n := by
    have := pmfL2Norm_nonneg xiMod
    have := pmfLInfNorm_nonneg xiMod
    positivity
  have hrhs_le : C * E_n * (pmfL2Norm xiMod ^ (1 : ℕ) + pmfLInfNorm xiMod ^ n) ≤
      K0 * (Real.exp (1 / 2 : ℝ) / 5) ^ n := by
    calc C * E_n * (pmfL2Norm xiMod ^ (1 : ℕ) + pmfLInfNorm xiMod ^ n)
        ≤ (max C 0 * E_n) * (pmfL2Norm xiMod ^ (1 : ℕ) + pmfLInfNorm xiMod ^ n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C 0) hexp_nn) hsum_nn
      _ ≤ (max C 0 * E_n) * 2 := mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = K0 * (Real.exp (1 / 2 : ℝ) / 5) ^ n := by rw [hzpow]; dsimp only [K0]; ring
  have hlt : pmfTvDist μ_n ν_n <
      C * E_n * (pmfL2Norm xiMod ^ (1 : ℕ) + pmfLInfNorm xiMod ^ n) := by
    dsimp only [μ_n, ν_n, E_n, xiMod, d1]
    simpa only [mul_assoc] using hC n hn_pos
  have hcompare : K0 * (Real.exp (1 / 2 : ℝ) / 5) ^ n < (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    have hrew : ((Real.exp (1 / 2 : ℝ) / 5) / (1 / 2 : ℝ)) ^ n * K0 * (1 / 2 : ℝ) ^ n =
        K0 * (Real.exp (1 / 2 : ℝ) / 5) ^ n := by
      rw [mul_comm (((Real.exp (1 / 2 : ℝ) / 5) / (1 / 2 : ℝ)) ^ n) K0, mul_assoc, ← mul_pow,
        div_mul_cancel₀ _ (by norm_num)]
    rw [← hrew]
    exact mul_lt_mul_of_pos_right (hN0 n (le_max_left N0 1)) (by positivity)
  linarith

end RectangularZMod

end Papers.arxiv_2609_10899
