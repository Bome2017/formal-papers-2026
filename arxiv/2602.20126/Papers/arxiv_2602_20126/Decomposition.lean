module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunxiao Zhao, Changxiao Cai, "Adaptation to
   Intrinsic Dependence in Diffusion Language Models", arXiv:2602.20126 (v1),
   https://arxiv.org/abs/2602.20126v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20126.Process

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Idealized Sub-Batch Law and Recursive KL Decomposition

This module formalizes the idealized sub-batch sampler $\overline{Y}$ and the exact one-step
recursive KL divergence decomposition from Zhao and Cai (*Adaptation to Intrinsic Dependence in
Diffusion Language Models*, `arXiv:2602.20126v1`):

- **Idealized sub-batch law and recursive KL decomposition** (`Section 4` / `Section 5`): the
  idealized sampler $\overline{Y}$ built recursively from $p^\star$, its equivalence with the
  reverse chain under $p^\star$, and the exact one-step recursive KL divergence decomposition into
  single-batch multi-information plus remaining conditional KL divergence.

## Main declarations

- `idealSubBatchLaw`, `idealSubBatchLaw_nil`, `idealSubBatchLaw_cons_of_subset`,
  `idealSubBatchLaw_cons_klDiv`, `klDiv_idealSubBatchLaw_ne_top`,
  `toReal_idealSubBatchLaw_cons_klDiv`, `combineAssign`, `fiberCond_restrict_sdiff_eq`,
  `idealSubBatchLaw_fiberCond_apply`, `idealSubBatchLaw_univ_eq_condSampleDist`,
  `idealSubBatchLaw_fiberCond_eq`, `recursive_klDiv_decomposition`,
  `recursive_klDiv_decomposition_real`.

## Source correspondence

In `arXiv:2602.20126`:
- `analysis.tex`, `proof-TC.tex`,
  and `proof-aux.tex`: `idealSubBatchLaw`, `idealSubBatchLaw_fiberCond_eq`,
  `recursive_klDiv_decomposition`, and `recursive_klDiv_decomposition_real`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2602_20126

/-! ### 5. Idealized Sub-Batch Law and Recursive KL Decomposition -/

section IdealSubBatchAndRecursion

variable {L : ℕ} {X : Type*}

/-- Idealized sub-batch sampling law
$p_{\overline{Y}_I^S \mid \overline{Y}_{I^c}}(\cdot \mid x_{I^c})$ constructed recursively along
schedule $S$ using exact conditional marginals. -/
noncomputable def idealSubBatchLaw [DecidableEq X] [Fintype X] [Nonempty X] :
    ∀ {I : Finset (Fin L)}, PMF (↥I → X) → List (Finset (Fin L)) → PMF (↥I → X)
  | _, pCond, [] => pCond
  | I, pCond, S₁ :: rest =>
    if hS₁ : S₁ ⊆ I then
      (ProbabilityTheory.prodPMF (fun i : ↥S₁ ↦ pCond.map (fun z ↦ z ⟨i.1, hS₁ i.2⟩))).bind fun b ↦
        (if hb : pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b ≠ 0 then
          idealSubBatchLaw
            ((pCond.fiberCond _ b hb).map
              (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩))
            rest
        else
          PMF.uniformFintype (↥(I \ S₁) → X)).map
            (fun c (i : ↥I) ↦
              if hi : i.1 ∈ S₁ then b ⟨i.1, hi⟩ else c ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩)
    else
      pCond

/-- Unfolding of `idealSubBatchLaw` on the empty schedule. -/
@[simp, grind =]
lemma idealSubBatchLaw_nil [DecidableEq X] [Fintype X] [Nonempty X]
    {I : Finset (Fin L)} (pCond : PMF (↥I → X)) : idealSubBatchLaw pCond [] = pCond := rfl

/-- Unfolding of `idealSubBatchLaw` on a cons schedule when $S_1 \subseteq I$. -/
lemma idealSubBatchLaw_cons_of_subset [DecidableEq X] [Fintype X] [Nonempty X]
    {I S₁ : Finset (Fin L)} (hS₁ : S₁ ⊆ I) (pCond : PMF (↥I → X))
    (rest : List (Finset (Fin L))) :
    idealSubBatchLaw pCond (S₁ :: rest) =
      (ProbabilityTheory.prodPMF (fun i : ↥S₁ ↦ pCond.map (fun z ↦ z ⟨i.1, hS₁ i.2⟩))).bind fun b ↦
        (if hb : pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b ≠ 0 then
          idealSubBatchLaw
            ((pCond.fiberCond _ b hb).map
              (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩))
            rest
        else
          PMF.uniformFintype (↥(I \ S₁) → X)).map
            (fun c (i : ↥I) ↦
              if hi : i.1 ∈ S₁ then b ⟨i.1, hi⟩ else c ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩) :=
  dite_eq_left hS₁

private abbrev subRestrict {I J : Finset (Fin L)} (hJI : J ⊆ I) (z : ↥I → X) : ↥J → X :=
  fun j ↦ z ⟨j.1, hJI j.2⟩

private def splitAssignEquiv {I S₁ : Finset (Fin L)} (hS₁ : S₁ ⊆ I) :
    (↥I → X) ≃ (↥S₁ → X) × (↥(I \ S₁) → X) where
  toFun z := (subRestrict hS₁ z, subRestrict Finset.sdiff_subset z)
  invFun p i := if hi : i.1 ∈ S₁ then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
  left_inv z := by funext i; by_cases hi : i.1 ∈ S₁ <;> simp [hi]
  right_inv p := by
    ext i
    · simp [subRestrict, i.2]
    · simp [subRestrict, (Finset.mem_sdiff.mp i.2).2]

private lemma pmf_map_apply_of_equiv {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    (p.map e) b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha; exact ite_eq_right fun h ↦ ha (e.injective ((e.apply_symm_apply b).trans h)).symm

private lemma map_splitAssignEquiv_idealSubBatchLaw [DecidableEq X] [Fintype X] [Nonempty X]
    {I S₁ : Finset (Fin L)} (hS₁ : S₁ ⊆ I) (pCond : PMF (↥I → X))
    (rest : List (Finset (Fin L))) (b : ↥S₁ → X) (c : ↥(I \ S₁) → X) :
    ((idealSubBatchLaw pCond (S₁ :: rest)).map (splitAssignEquiv hS₁)) (b, c) =
      ProbabilityTheory.prodPMF (fun i : ↥S₁ ↦ pCond.map (fun z ↦ z ⟨i.1, hS₁ i.2⟩)) b *
        (if hb : pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b ≠ 0 then
          idealSubBatchLaw
            ((pCond.fiberCond _ b hb).map
              (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩))
            rest c
        else PMF.uniformFintype (↥(I \ S₁) → X) c) := by
  classical
  rw [pmf_map_apply_of_equiv, idealSubBatchLaw_cons_of_subset hS₁, PMF.bind_apply,
    tsum_eq_single b]
  · rw [PMF.map_apply, tsum_eq_single c]
    · have heq : (splitAssignEquiv hS₁).symm (b, c) = fun (i : ↥I) ↦
          if hi : i.1 ∈ S₁ then b ⟨i.1, hi⟩ else c ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩ := rfl
      rw [ite_eq_left heq, apply_dite (fun q : PMF (↥(I \ S₁) → X) ↦ q c)]
    · intro c' hc'
      refine ite_eq_right fun h ↦ hc' ?_
      have h2 := (splitAssignEquiv hS₁).right_inv (b, c')
      exact (Prod.mk.inj (((splitAssignEquiv hS₁).apply_symm_apply (b, c)).symm.trans
        ((congrArg (splitAssignEquiv hS₁) h).trans h2))).2.symm
  · intro b' hb'
    suffices h0 : ((if hb : pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b' ≠ 0 then
        idealSubBatchLaw ((pCond.fiberCond _ b' hb).map
          (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)) rest
      else PMF.uniformFintype (↥(I \ S₁) → X)).map
        (fun c' (i : ↥I) ↦ if hi : i.1 ∈ S₁ then b' ⟨i.1, hi⟩
          else c' ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩))
        ((splitAssignEquiv hS₁).symm (b, c)) = 0 by
      rw [h0, mul_zero]
    rw [PMF.map_apply, tsum_eq_zero_iff]; intro c'
    refine ite_eq_right fun h ↦ hb' ?_
    have h2 := (splitAssignEquiv hS₁).right_inv (b', c')
    exact (Prod.mk.inj (((splitAssignEquiv hS₁).apply_symm_apply (b, c)).symm.trans
      ((congrArg (splitAssignEquiv hS₁) h).trans h2))).1.symm

private lemma fiberCond_map_equiv {α β γ δ : Type*} (p : PMF α) (e : α ≃ β)
    (f : β → γ) (g : β → δ) (c : γ) (hc : (p.map e).map f c ≠ 0) (hc' : p.map (f ∘ e) c ≠ 0) :
    ((p.map e).fiberCond f c hc).map g = (p.fiberCond (f ∘ e) c hc').map (g ∘ e) := by
  classical
  ext d; rw [PMF.map_apply, PMF.map_apply, ← e.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  by_cases hd : d = g (e a)
  · have hmap : (p.map e) (e a) = p a := by rw [pmf_map_apply_of_equiv, e.symm_apply_apply]
    have hcomp : (p.map e).map f c = p.map (f ∘ e) c := by rw [PMF.map_comp]
    simp only [hd, ↓reduceIte, pmf_fiberCond_apply_eq, Function.comp_apply, hmap, hcomp]
  · simp [hd]

private lemma fiberCond_map_general {α β γ δ : Type*} (p : PMF α) (r : α → β)
    (f : β → γ) (g : β → δ) (c : γ) (hc : (p.map r).map f c ≠ 0) (hc' : p.map (f ∘ r) c ≠ 0) :
    ((p.map r).fiberCond f c hc).map g = (p.fiberCond (f ∘ r) c hc').map (g ∘ r) := by
  classical
  ext d; rw [PMF.map_apply, PMF.map_apply]
  have h1 : ∀ y : β, (if d = g y then (p.map r).fiberCond f c hc y else 0) =
      ∑' a : α, if y = r a then (if d = g y then
        (if f y = c then p a * (p.map (f ∘ r) c)⁻¹ else 0) else 0) else 0 := by
    intro y; rw [pmf_fiberCond_apply_eq, PMF.map_apply, PMF.map_comp]
    by_cases hd : d = g y
    · by_cases hf : f y = c
      · rw [ite_eq_left hd, ite_eq_left hf, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun a ↦ ?_
        by_cases hy : y = r a
        · subst hy; simp [hd, hf]
        · simp [hy]
      · simp [hd, hf]
    · simp [hd]
  simp_rw [h1]; rw [tsum_comm]; refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single (r a)]
  · by_cases hd : d = g (r a) <;> by_cases hf : f (r a) = c <;> simp [hd, hf]
  · intro y hy; exact ite_eq_right fun h ↦ hy h

/-- One-step KL divergence decomposition of `idealSubBatchLaw` on a cons schedule `S₁ :: rest`
into the multi-information of the first batch $S_1$ plus the expected conditional KL divergence on
$I \setminus S_1$. -/
theorem idealSubBatchLaw_cons_klDiv [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {I S₁ : Finset (Fin L)} {rest : List (Finset (Fin L))}
    (pCond : PMF (↥I → X)) (hS₁ : S₁ ⊆ I) :
    klDiv pCond.toMeasure (idealSubBatchLaw pCond (S₁ :: rest)).toMeasure =
      multiInfo (pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩)).toMeasure +
        ∑ b : ↥S₁ → X, pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b *
          (if hb : pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b ≠ 0 then
            klDiv ((pCond.fiberCond _ b hb).map
                (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)).toMeasure
              (idealSubBatchLaw ((pCond.fiberCond _ b hb).map
                (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)) rest).toMeasure
          else 0) := by
  classical
  let e := splitAssignEquiv (X := X) hS₁
  let P := pCond.map e
  let Q := (idealSubBatchLaw pCond (S₁ :: rest)).map e
  let q₁ := ProbabilityTheory.prodPMF (fun i : ↥S₁ ↦ pCond.map (fun z ↦ z ⟨i.1, hS₁ i.2⟩))
  let R : (↥S₁ → X) → PMF (↥(I \ S₁) → X) := fun b ↦
    if hb : pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b ≠ 0 then
      idealSubBatchLaw ((pCond.fiberCond _ b hb).map
        (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)) rest
    else PMF.uniformFintype (↥(I \ S₁) → X)
  have hQ_apply : ∀ b c, Q (b, c) = q₁ b * R b c := by
    intro b c; dsimp only [Q, q₁, R]
    rw [map_splitAssignEquiv_idealSubBatchLaw hS₁ pCond rest b c,
      apply_dite (fun q : PMF (↥(I \ S₁) → X) ↦ q c)]
  have hP_fst : P.map Prod.fst = pCond.map (subRestrict hS₁) := PMF.map_comp _ _ _
  have hQ_fst : Q.map Prod.fst = q₁ := by
    ext b; rw [PMF.map_fst_apply]; simp_rw [hQ_apply b]
    rw [ENNReal.tsum_mul_left, (R b).tsum_coe, mul_one]
  have hkl_fst : klDiv (P.map Prod.fst).toMeasure (Q.map Prod.fst).toMeasure =
      multiInfo (pCond.map (subRestrict hS₁)).toMeasure := by
    rw [hP_fst, hQ_fst]
    have hq₁_eq : q₁ = ProbabilityTheory.prodPMF
        (fun i : ↥S₁ ↦ (pCond.map (subRestrict hS₁)).map (fun b ↦ b i)) := by
      dsimp only [q₁]; congr 1; funext i; rw [PMF.map_comp]; rfl
    rw [hq₁_eq]; exact klDiv_prodPMF_eq_multiInfo _
  rw [← klDiv_pmf_map_equiv pCond (idealSubBatchLaw pCond (S₁ :: rest)) e,
    klDiv_pmf_prod_eq_add P Q, hkl_fst]
  congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hfst_b : P.map Prod.fst b = pCond.map (subRestrict hS₁) b := by rw [hP_fst]
  by_cases hb : pCond.map (subRestrict hS₁) b = 0
  · rw [dite_eq_right (not_not.mpr (hfst_b.trans hb)), dite_eq_right (not_not.mpr hb),
      hfst_b, hb, zero_mul]
  · have hbP : P.map Prod.fst b ≠ 0 := by rwa [hfst_b]
    have hqb : Q.map Prod.fst b ≠ 0 := by
      rw [hQ_fst, ProbabilityTheory.prodPMF_apply, Finset.prod_ne_zero_iff]
      intro i _; rw [PMF.map_apply] at hb
      have hex : ∃ z, pCond z ≠ 0 ∧ b = subRestrict hS₁ z := by
        by_contra! hall; refine hb (tsum_eq_zero_iff.mpr fun z ↦ ?_)
        by_cases hz : pCond z = 0
        · simp [hz]
        · exact ite_eq_right (hall z hz)
      obtain ⟨z, hz, rfl⟩ := hex; intro h0
      have hle := pmf_le_map pCond (fun w ↦ w ⟨i.1, hS₁ i.2⟩) z
      rw [h0, nonpos_iff_eq_zero] at hle; exact hz hle
    rw [dite_eq_left hbP, dite_eq_left hqb, dite_eq_left hb, hfst_b]
    congr 2
    · exact congrArg PMF.toMeasure (fiberCond_map_equiv pCond e Prod.fst Prod.snd b hbP hb)
    · refine congrArg PMF.toMeasure (PMF.ext fun c ↦ ?_)
      rw [PMF.map_apply, tsum_eq_single (b, c)]
      · simp only [↓reduceIte, pmf_fiberCond_apply_eq]
        rw [hQ_apply b c, hQ_fst, mul_comm (q₁ b), mul_assoc,
          ENNReal.mul_inv_cancel (hQ_fst ▸ hqb) (PMF.apply_ne_top _ b), mul_one]
        dsimp only [R]; rw [dite_eq_left hb]
      · intro w hw; by_cases hwc : c = w.2
        · rw [pmf_fiberCond_apply_eq]; simp [show w.1 ≠ b from fun h ↦ hw (Prod.ext h hwc.symm)]
        · simp [hwc]

/-- Finiteness of `klDiv pCond.toMeasure (idealSubBatchLaw pCond S).toMeasure` along any
partition $S$ of $I$. -/
theorem klDiv_idealSubBatchLaw_ne_top [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    ∀ {I : Finset (Fin L)} {S : List (Finset (Fin L))} (pCond : PMF (↥I → X)),
      IsPartitionOf I S → klDiv pCond.toMeasure (idealSubBatchLaw pCond S).toMeasure ≠ ⊤
  | I, [], pCond, _ => by rw [idealSubBatchLaw_nil, klDiv_self]; exact ENNReal.zero_ne_top
  | I, S₁ :: rest, pCond, hpart => by
    obtain ⟨_, hS₁, hrest⟩ := isPartitionOf_cons_iff.mp hpart
    rw [idealSubBatchLaw_cons_klDiv pCond hS₁, ENNReal.add_ne_top]
    refine ⟨multiInfo_pmf_ne_top _, ENNReal.sum_ne_top.mpr fun b _ ↦ ?_⟩
    split_ifs with hb
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ b) (klDiv_idealSubBatchLaw_ne_top _ hrest)
    · simp

/-- Real-valued one-step KL divergence decomposition of `idealSubBatchLaw` on `S₁ :: rest`. -/
theorem toReal_idealSubBatchLaw_cons_klDiv [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {I S₁ : Finset (Fin L)} {rest : List (Finset (Fin L))}
    (pCond : PMF (↥I → X)) (hS₁ : S₁ ⊆ I) (hrest : IsPartitionOf (I \ S₁) rest) :
    (klDiv pCond.toMeasure (idealSubBatchLaw pCond (S₁ :: rest)).toMeasure).toReal =
      (multiInfo (pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩)).toMeasure).toReal +
        ∑ b : ↥S₁ → X, (pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b).toReal *
          (if hb : pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b ≠ 0 then
            (klDiv ((pCond.fiberCond _ b hb).map
                (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)).toMeasure
              (idealSubBatchLaw ((pCond.fiberCond _ b hb).map
                (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩))
                rest).toMeasure).toReal
          else 0) := by
  have hsum_top : (∑ b : ↥S₁ → X, pCond.map (subRestrict hS₁) b *
      if hb : pCond.map (subRestrict hS₁) b ≠ 0 then
        klDiv ((pCond.fiberCond _ b hb).map
            (subRestrict (Finset.sdiff_subset (s := I) (t := S₁)))).toMeasure
          (idealSubBatchLaw ((pCond.fiberCond _ b hb).map
            (subRestrict (Finset.sdiff_subset (s := I) (t := S₁)))) rest).toMeasure
      else 0) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.mpr fun b _ ↦ ?_
    split_ifs with hb
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ b) (klDiv_idealSubBatchLaw_ne_top _ hrest)
    · simp
  rw [idealSubBatchLaw_cons_klDiv pCond hS₁,
    ENNReal.toReal_add (multiInfo_pmf_ne_top _) hsum_top, ENNReal.toReal_sum fun b _ ↦ ?_]
  · congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hb
    · rw [ENNReal.toReal_mul]
    · simp
  · split_ifs with hb
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ b) (klDiv_idealSubBatchLaw_ne_top _ hrest)
    · simp

/-- Combine a sub-assignment `z : ↥I → X` on $I$ and `x_Ic : ↥(Finset.univ \ I) → X` on $I^c$ into
a full sequence on `Fin L`. -/
def combineAssign (I : Finset (Fin L)) (z : ↥I → X) (x_Ic : ↥(Finset.univ \ I) → X) :
    Fin L → X :=
  fun i ↦ if hi : i ∈ I then z ⟨i, hi⟩ else x_Ic ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩

@[simp, grind =]
lemma restrict_combineAssign_left (I : Finset (Fin L)) (z : ↥I → X)
    (x_Ic : ↥(Finset.univ \ I) → X) : I.restrict (combineAssign I z x_Ic) = z := by
  funext ⟨i, hi⟩; simp [combineAssign, hi]

@[simp, grind =]
lemma restrict_combineAssign_right (I : Finset (Fin L)) (z : ↥I → X)
    (x_Ic : ↥(Finset.univ \ I) → X) :
    (Finset.univ \ I).restrict (combineAssign I z x_Ic) = x_Ic := by
  funext ⟨i, hi⟩; simp [combineAssign, (Finset.mem_sdiff.mp hi).2]

private lemma fiberCond_tower {Ω A B : Type*} (p : PMF Ω) (f : Ω → A) (g : Ω → B)
    (a : A) (b : B) (ha : p.map f a ≠ 0) (hb : (p.fiberCond f a ha).map g b ≠ 0) :
    ∃ hab : p.map (fun ω ↦ (f ω, g ω)) (a, b) ≠ 0,
      (p.fiberCond f a ha).fiberCond g b hb = p.fiberCond (fun ω ↦ (f ω, g ω)) (a, b) hab := by
  classical
  have hmap_eq : (p.fiberCond f a ha).map g b =
      p.map (fun ω ↦ (f ω, g ω)) (a, b) * (p.map f a)⁻¹ := by
    rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω ↦ ?_
    by_cases hfa : f ω = a
    · by_cases hgb : g ω = b
      · rw [pmf_fiberCond_apply_eq, ite_eq_left hfa, ite_eq_left hgb.symm,
          ite_eq_left (Prod.ext hfa.symm hgb.symm)]
      · simp [Ne.symm hgb, show (a, b) ≠ (f ω, g ω) from fun h ↦ hgb (Prod.mk.inj h).2.symm]
    · rw [pmf_fiberCond_apply_eq, ite_eq_right hfa,
        ite_eq_right (show (a, b) ≠ (f ω, g ω) from fun h ↦ hfa (Prod.mk.inj h).1.symm)]
      simp
  have hab : p.map (fun ω ↦ (f ω, g ω)) (a, b) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmap_eq; exact hb hmap_eq
  refine ⟨hab, ?_⟩; ext ω
  rw [pmf_fiberCond_apply_eq, pmf_fiberCond_apply_eq, pmf_fiberCond_apply_eq, hmap_eq]
  by_cases hfa : f ω = a
  · by_cases hgb : g ω = b
    · rw [ite_eq_left hgb, ite_eq_left hfa, ite_eq_left (Prod.ext hfa hgb),
        ENNReal.mul_inv (Or.inl hab) (Or.inr (ENNReal.inv_ne_zero.mpr (PMF.apply_ne_top _ a))),
        inv_inv, mul_assoc, mul_left_comm ((p.map f a)⁻¹),
        ENNReal.inv_mul_cancel ha (PMF.apply_ne_top _ a), mul_one]
    · simp [hgb, show (f ω, g ω) ≠ (a, b) from fun h ↦ hgb (Prod.mk.inj h).2]
  · simp [hfa, show (f ω, g ω) ≠ (a, b) from fun h ↦ hfa (Prod.mk.inj h).1]

private lemma fiberCond_congr_fun {Ω A B : Type*} (p : PMF Ω) (f : Ω → A) (g : Ω → B)
    (a : A) (b : B) (hiff : ∀ ω, f ω = a ↔ g ω = b)
    (ha : p.map f a ≠ 0) (hb : p.map g b ≠ 0) :
    p.fiberCond f a ha = p.fiberCond g b hb := by
  classical
  have hmap : p.map f a = p.map g b := by
    rw [PMF.map_apply, PMF.map_apply]; refine tsum_congr fun ω ↦ ?_
    by_cases h : f ω = a
    · simp [h.symm, (hiff ω).mp h]
    · simp [Ne.symm h, Ne.symm fun hg ↦ h ((hiff ω).mpr hg)]
  ext ω; rw [pmf_fiberCond_apply_eq, pmf_fiberCond_apply_eq, hmap]
  by_cases h : f ω = a
  · simp [h, (hiff ω).mp h]
  · simp [h, mt (hiff ω).mpr h]

/-- Tower property for `PMF.fiberCond` along coordinate restrictions `(Finset.univ \ I)` and
`S₁`. -/
theorem fiberCond_restrict_sdiff_eq (pData : PMF (Fin L → X))
    {I S₁ : Finset (Fin L)} (hS₁ : S₁ ⊆ I) (x_Ic : ↥(Finset.univ \ I) → X)
    (hx : pData.map (Finset.univ \ I).restrict x_Ic ≠ 0) (b : ↥S₁ → X)
    (hb : ((pData.fiberCond (Finset.univ \ I).restrict x_Ic hx).map
      (fun x (i : ↥S₁) ↦ x i.1)) b ≠ 0) :
    let x_Ic' : ↥(Finset.univ \ (I \ S₁)) → X := fun j ↦
      if hj : j.1 ∈ S₁ then b ⟨j.1, hj⟩
      else x_Ic ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j.1, fun hI ↦
        (Finset.mem_sdiff.mp j.2).2 (Finset.mem_sdiff.mpr ⟨hI, hj⟩)⟩⟩
    ∃ hx' : pData.map (Finset.univ \ (I \ S₁)).restrict x_Ic' ≠ 0,
      ((pData.fiberCond (Finset.univ \ I).restrict x_Ic hx).fiberCond
        (fun x (i : ↥S₁) ↦ x i.1) b hb).map (I \ S₁).restrict =
      (pData.fiberCond (Finset.univ \ (I \ S₁)).restrict x_Ic' hx').map (I \ S₁).restrict := by
  classical
  intro x_Ic'
  obtain ⟨hab, htow⟩ := fiberCond_tower pData (Finset.univ \ I).restrict
    (fun x (i : ↥S₁) ↦ x i.1) x_Ic b hx hb
  have hiff : ∀ x : Fin L → X,
      ((Finset.univ \ I).restrict x, fun i : ↥S₁ ↦ x i.1) = (x_Ic, b) ↔
        (Finset.univ \ (I \ S₁)).restrict x = x_Ic' := by
    intro x; refine ⟨fun h ↦ funext fun ⟨j, hj⟩ ↦ ?_, fun h ↦ Prod.ext ?_ ?_⟩
    · dsimp only [Finset.restrict, x_Ic']
      by_cases hjS : j ∈ S₁
      · rw [dite_eq_left hjS]; exact congr_fun (Prod.mk.inj h).2 ⟨j, hjS⟩
      · rw [dite_eq_right hjS]
        exact congr_fun (Prod.mk.inj h).1 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjI ↦
          (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mpr ⟨hjI, hjS⟩)⟩⟩
    · funext ⟨j, hj⟩
      have hj' : j ∈ Finset.univ \ (I \ S₁) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
        fun h ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp h).1⟩
      simpa [x_Ic', dite_eq_right (fun hjS ↦ (Finset.mem_sdiff.mp hj).2 (hS₁ hjS))] using
        congr_fun h ⟨j, hj'⟩
    · funext ⟨j, hj⟩
      have hj' : j ∈ Finset.univ \ (I \ S₁) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
        fun h ↦ (Finset.mem_sdiff.mp h).2 hj⟩
      simpa [x_Ic', dite_eq_left hj] using congr_fun h ⟨j, hj'⟩
  have hx' : pData.map (Finset.univ \ (I \ S₁)).restrict x_Ic' ≠ 0 := by
    intro h0; apply hab; rw [PMF.map_apply, tsum_eq_zero_iff]; intro x
    by_cases heq : (x_Ic, b) = ((Finset.univ \ I).restrict x, fun i : ↥S₁ ↦ x i.1)
    · have hle : pData x ≤ pData.map (Finset.univ \ (I \ S₁)).restrict x_Ic' := by
        simpa [(hiff x).mp heq.symm] using pmf_le_map pData (Finset.univ \ (I \ S₁)).restrict x
      rw [h0, nonpos_iff_eq_zero] at hle; simp [hle]
    · exact ite_eq_right heq
  exact ⟨hx', by rw [htow, fiberCond_congr_fun pData _ _ (x_Ic, b) x_Ic' hiff hab hx']⟩

private lemma prod_const_partition (c : ℝ≥0∞) :
    ∀ L' : List (Finset (Fin L)), L'.Pairwise Disjoint →
      (∏ k ∈ Finset.range L'.length, ∏ _i ∈ L'.getD k ∅, c) = ∏ _i ∈ L'.foldr (· ∪ ·) ∅, c
  | [], _ => by simp
  | A :: as, hpw => by
    rw [List.pairwise_cons] at hpw
    rw [List.length_cons, Finset.prod_range_succ', List.foldr_cons,
      Finset.prod_union (disjoint_foldr_union_iff.mpr hpw.1)]
    have h0 : (A :: as).getD 0 ∅ = A := rfl
    have hsucc : ∀ k, (A :: as).getD (k + 1) ∅ = as.getD k ∅ := fun _ ↦ rfl
    simp_rw [h0, hsucc]; rw [prod_const_partition c as hpw.2, mul_comm]

/-- Closed-form product evaluation of `idealSubBatchLaw` on the conditional distribution
$(p_{\mathrm{data}}(\cdot \mid x_{I^c}))_I$. -/
theorem idealSubBatchLaw_fiberCond_apply [Fintype X] [DecidableEq X] [Nonempty X] :
    ∀ {I : Finset (Fin L)} {S : List (Finset (Fin L))}
      (pData : PMF (Fin L → X)) (x_Ic : ↥(Finset.univ \ I) → X)
      (hx : pData.map (Finset.univ \ I).restrict x_Ic ≠ 0)
      (_hpart : IsPartitionOf I S) (z : ↥I → X),
      idealSubBatchLaw ((pData.fiberCond (Finset.univ \ I).restrict x_Ic hx).map I.restrict) S z =
        ∏ k ∈ Finset.range S.length, ∏ i ∈ S.getD k ∅,
          trueMaskPredictor pData i
            (maskProj ((Finset.univ \ I) ∪ cumulUnmasked S k) (combineAssign I z x_Ic))
            (combineAssign I z x_Ic i)
  | I, [], pData, x_Ic, hx, hpart, z => by
    have hI : I = ∅ := (isPartitionOf_nil_iff I).mp hpart; subst hI
    rw [idealSubBatchLaw_nil]
    have hts := ((pData.fiberCond (Finset.univ \ ∅).restrict x_Ic hx).map
      (∅ : Finset (Fin L)).restrict).tsum_coe
    rw [tsum_fintype, @Finset.univ_unique (↥(∅ : Finset (Fin L)) → X) _, Finset.sum_singleton]
      at hts
    rw [Unique.eq_default z]; simp [hts]
  | I, S₁ :: rest, pData, x_Ic, hx, hpart, z => by
    classical
    obtain ⟨_, hS₁, hrest⟩ := isPartitionOf_cons_iff.mp hpart
    let pCond := (pData.fiberCond (Finset.univ \ I).restrict x_Ic hx).map I.restrict
    let x' := combineAssign I z x_Ic
    let b₀ : ↥S₁ → X := subRestrict hS₁ z
    let c₀ : ↥(I \ S₁) → X := subRestrict Finset.sdiff_subset z
    let e := splitAssignEquiv (X := X) hS₁
    have hmap_val : (idealSubBatchLaw pCond (S₁ :: rest)).map e (b₀, c₀) =
        idealSubBatchLaw pCond (S₁ :: rest) z := by
      have he : e z = (b₀, c₀) := rfl
      rw [pmf_map_apply_of_equiv, ← he, e.symm_apply_apply]
    rw [← hmap_val, map_splitAssignEquiv_idealSubBatchLaw hS₁ pCond rest b₀ c₀]
    have hq₁ : ProbabilityTheory.prodPMF
        (fun i : ↥S₁ ↦ pCond.map (fun w ↦ w ⟨i.1, hS₁ i.2⟩)) b₀ =
        ∏ i ∈ S₁, trueMaskPredictor pData i (maskProj (Finset.univ \ I) x') (x' i) := by
      rw [ProbabilityTheory.prodPMF_apply]
      refine Finset.prod_bij (fun (i : ↥S₁) _ ↦ i.1) (fun i _ ↦ i.2)
        (fun a _ b _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
        fun i _ ↦ ?_
      have hxIc : (Finset.univ \ I).restrict x' = x_Ic := restrict_combineAssign_right I z x_Ic
      have hz' : pData.map (Finset.univ \ I).restrict ((Finset.univ \ I).restrict x') ≠ 0 := by
        rwa [hxIc]
      have hmarg : pCond.map (fun w ↦ w ⟨i.1, hS₁ i.2⟩) =
          condMarginalPMF pData (Finset.univ \ I) ((Finset.univ \ I).restrict x') hz' i.1 := by
        rw [condMarginalPMF_def, PMF.map_comp]
        exact congrArg (PMF.map _) (fiberCond_congr_fun pData _ _ x_Ic
          ((Finset.univ \ I).restrict x') (fun _ ↦ by rw [hxIc]) hx hz')
      have hhy : pData.map (maskProj (Finset.univ \ I)) (maskProj (Finset.univ \ I) x') ≠ 0 := by
        rwa [map_maskProj_eq_map_restrict]
      rw [hmarg, ← (trueMaskPredictor_maskProj pData (Finset.univ \ I) x' i.1).1 hhy hz']
      simp [b₀, x', combineAssign, hS₁ i.2]
    have hR : (if hb : pCond.map (subRestrict hS₁) b₀ ≠ 0 then
          idealSubBatchLaw ((pCond.fiberCond _ b₀ hb).map (subRestrict Finset.sdiff_subset)) rest c₀
        else PMF.uniformFintype (↥(I \ S₁) → X) c₀) =
        ∏ k ∈ Finset.range rest.length, ∏ i ∈ rest.getD k ∅,
          trueMaskPredictor pData i
            (maskProj ((Finset.univ \ I) ∪ (S₁ ∪ cumulUnmasked rest k)) x') (x' i) := by
      by_cases hb : pCond.map (subRestrict hS₁) b₀ ≠ 0
      · rw [dite_eq_left hb]
        have hb' : ((pData.fiberCond (Finset.univ \ I).restrict x_Ic hx).map
            (fun x (i : ↥S₁) ↦ x i.1)) b₀ ≠ 0 := by rwa [PMF.map_comp] at hb
        obtain ⟨hx', htow⟩ := fiberCond_restrict_sdiff_eq pData hS₁ x_Ic hx b₀ hb'
        have hfib_eq : (pCond.fiberCond _ b₀ hb).map (subRestrict Finset.sdiff_subset) =
            (pData.fiberCond (Finset.univ \ (I \ S₁)).restrict _ hx').map (I \ S₁).restrict := by
          rw [← htow]
          exact fiberCond_map_general (pData.fiberCond (Finset.univ \ I).restrict x_Ic hx)
            I.restrict (subRestrict hS₁) (subRestrict Finset.sdiff_subset) b₀ hb hb'
        rw [hfib_eq, idealSubBatchLaw_fiberCond_apply pData _ hx' hrest c₀]
        have hcomb : combineAssign (I \ S₁) c₀ (fun j : ↥(Finset.univ \ (I \ S₁)) ↦
            if hj : j.1 ∈ S₁ then b₀ ⟨j.1, hj⟩
            else x_Ic ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j.1, fun hI ↦
              (Finset.mem_sdiff.mp j.2).2 (Finset.mem_sdiff.mpr ⟨hI, hj⟩)⟩⟩) = x' := by
          funext i
          by_cases hi : i ∈ I \ S₁
          · simp [combineAssign, hi, (Finset.mem_sdiff.mp hi).1, c₀, x']
          · by_cases hiS : i ∈ S₁
            · simp [combineAssign, hi, hiS, hS₁ hiS, b₀, x']
            · simp [combineAssign, hi, hiS,
                show i ∉ I from fun h ↦ hi (Finset.mem_sdiff.mpr ⟨h, hiS⟩), x']
        have hunion_eq : ∀ k, (Finset.univ \ (I \ S₁)) ∪ cumulUnmasked rest k =
            (Finset.univ \ I) ∪ (S₁ ∪ cumulUnmasked rest k) := by
          intro k; ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
            true_and, not_and, not_not]; by_cases hiS : i ∈ S₁ <;> simp [hiS]
        simp_rw [hcomb, hunion_eq]
      · rw [dite_eq_right hb]; push Not at hb
        have hzero_sdiff : ∀ k : ℕ,
            pData.map (maskProj ((Finset.univ \ I) ∪ (S₁ ∪ cumulUnmasked rest k)))
              (maskProj ((Finset.univ \ I) ∪ (S₁ ∪ cumulUnmasked rest k)) x') = 0 := by
          intro k; rw [map_maskProj_eq_map_restrict, PMF.map_apply, tsum_eq_zero_iff]
          intro x''; split_ifs with heq
          · have hx''_Ic : (Finset.univ \ I).restrict x'' = x_Ic := by
              funext ⟨j, hj⟩
              simpa [x', combineAssign, (Finset.mem_sdiff.mp hj).2] using
                (congr_fun heq ⟨j, Finset.mem_union_left _ hj⟩).symm
            have hx''_b₀ : subRestrict hS₁ (I.restrict x'') = b₀ := by
              funext ⟨j, hj⟩
              simpa [x', combineAssign, hS₁ hj, b₀] using
                (congr_fun heq ⟨j, Finset.mem_union_right _ (Finset.mem_union_left _ hj)⟩).symm
            have hle : pData.fiberCond (Finset.univ \ I).restrict x_Ic hx x'' ≤
                pCond.map (subRestrict hS₁) b₀ := by
              rw [PMF.map_comp]; simpa [hx''_b₀] using
                pmf_le_map (pData.fiberCond (Finset.univ \ I).restrict x_Ic hx)
                  (subRestrict hS₁ ∘ I.restrict) x''
            rw [hb, nonpos_iff_eq_zero, pmf_fiberCond_apply_eq, ite_eq_left hx''_Ic, mul_eq_zero]
              at hle
            exact hle.resolve_right (ENNReal.inv_ne_zero.mpr (PMF.apply_ne_top _ x_Ic))
          · rfl
        have hprod_unif : ∀ k ∈ Finset.range rest.length, ∏ i ∈ rest.getD k ∅,
            trueMaskPredictor pData i
              (maskProj ((Finset.univ \ I) ∪ (S₁ ∪ cumulUnmasked rest k)) x') (x' i) =
            ∏ _i ∈ rest.getD k ∅, (Fintype.card X : ℝ≥0∞)⁻¹ := fun k _ ↦
          Finset.prod_congr rfl fun i _ ↦ by
            rw [trueMaskPredictor_apply_of_zero pData i (unmaskedSet_maskProj _ _) (hzero_sdiff k),
              PMF.uniformFintype_apply]
        rw [Finset.prod_congr rfl hprod_unif, prod_const_partition _ rest hrest.2.1, hrest.2.2,
          PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow,
          ENNReal.inv_pow, Finset.prod_const]
    rw [hq₁, hR, List.length_cons, Finset.prod_range_succ']
    simp only [cumulUnmasked_zero, Finset.union_empty, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, cumulUnmasked_cons_succ, List.getElem?_cons_succ]
    ring

/-- The idealized sub-batch law on the full index set `Finset.univ` pushed forward to `Fin L → X`
coincides with `condSampleDist (trueMaskPredictor pData) S`. -/
theorem idealSubBatchLaw_univ_eq_condSampleDist [Fintype X] [DecidableEq X] [Nonempty X]
    (pData : PMF (Fin L → X)) {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf Finset.univ S) :
    (idealSubBatchLaw (pData.map Finset.univ.restrict) S).map
        (fun z (i : Fin L) ↦ z ⟨i, Finset.mem_univ i⟩) =
      condSampleDist (trueMaskPredictor pData) S := by
  classical
  let x_Ic : ↥(Finset.univ \ (Finset.univ : Finset (Fin L))) → X :=
    fun j ↦ False.elim ((Finset.mem_sdiff.mp j.2).2 (Finset.mem_univ j.1))
  have huniq : Unique (↥(Finset.univ \ (Finset.univ : Finset (Fin L))) → X) :=
    ⟨⟨x_Ic⟩, fun y ↦ funext fun j ↦
      False.elim ((Finset.mem_sdiff.mp j.2).2 (Finset.mem_univ j.1))⟩
  have h1 : pData.map (Finset.univ \ Finset.univ).restrict x_Ic = 1 := by
    have hts := (pData.map (Finset.univ \ Finset.univ).restrict).tsum_coe
    rw [tsum_fintype, @Finset.univ_unique (↥(Finset.univ \ (Finset.univ : Finset (Fin L))) → X) _,
      Finset.sum_singleton] at hts
    rw [Unique.eq_default x_Ic]; exact hts
  have hx : pData.map (Finset.univ \ Finset.univ).restrict x_Ic ≠ 0 := by simp [h1]
  have hfib_univ : pData.fiberCond (Finset.univ \ Finset.univ).restrict x_Ic hx = pData := by
    ext x; rw [pmf_fiberCond_apply_eq, h1, inv_one, mul_one]
    exact ite_eq_left (funext fun j ↦
      False.elim ((Finset.mem_sdiff.mp j.2).2 (Finset.mem_univ j.1)))
  ext x; rw [PMF.map_apply, tsum_eq_single (Finset.univ.restrict x),
    condSampleDist_apply (trueMaskPredictor pData) hpart x]
  · have hself : x = fun i : Fin L ↦ Finset.univ.restrict x ⟨i, Finset.mem_univ i⟩ := rfl
    rw [ite_eq_left hself]
    have h0 := idealSubBatchLaw_fiberCond_apply pData x_Ic hx hpart (Finset.univ.restrict x)
    rw [hfib_univ] at h0
    have hcomb : combineAssign Finset.univ (Finset.univ.restrict x) x_Ic = x := by
      funext i; simp [combineAssign]
    simpa [hcomb] using h0
  · intro z hz; exact ite_eq_right fun h ↦ hz (funext fun ⟨i, _⟩ ↦ congr_fun h.symm i)

/-- **Characterization of the conditional idealized sub-batch law**
(`idealSubBatchLaw_fiberCond_eq`): conditioned on $X_{I^c} = x_{I^c}$, the idealized sub-batch law
on $I$ equals the restricted reverse unmasking chain starting from $\mathcal{P}_{I^c}(x)$. -/
theorem idealSubBatchLaw_fiberCond_eq [Fintype X] [DecidableEq X] [Nonempty X]
    (pData : PMF (Fin L → X)) (I : Finset (Fin L))
    (x_Ic : ↥(Finset.univ \ I) → X) (hx : pData.map (Finset.univ \ I).restrict x_Ic ≠ 0)
    {S : List (Finset (Fin L))} (hpart : IsPartitionOf I S) (x₀ : Fin L → X)
    (hx₀ : (Finset.univ \ I).restrict x₀ = x_Ic) :
    idealSubBatchLaw ((pData.fiberCond (Finset.univ \ I).restrict x_Ic hx).map I.restrict) S =
      (reverseChain (trueMaskPredictor pData) (maskProj (Finset.univ \ I) x₀) S).map
        (I.restrict ∘ extractTokens (Classical.arbitrary X)) := by
  classical
  ext z; rw [idealSubBatchLaw_fiberCond_apply pData x_Ic hx hpart z, PMF.map_apply]
  let x' := combineAssign I z x_Ic
  have hproj_eq : maskProj (Finset.univ \ I) x₀ = maskProj (Finset.univ \ I) x' := by
    rw [maskProj_eq_maskProj_iff, hx₀, restrict_combineAssign_right]
  rw [tsum_eq_single (maskProj Finset.univ x')]
  · have hrest_eq : z = (I.restrict ∘ extractTokens (Classical.arbitrary X))
        (maskProj Finset.univ x') := by
      simp only [Function.comp_apply, extractTokens_maskProj_univ]
      exact (restrict_combineAssign_left I z x_Ic).symm
    rw [ite_eq_left hrest_eq, hproj_eq]
    have hdisj : Disjoint (Finset.univ \ I) (S.foldr (· ∪ ·) ∅) := by
      rw [hpart.2.2]; exact Finset.sdiff_disjoint
    have hunion : (Finset.univ \ I) ∪ S.foldr (· ∪ ·) ∅ = Finset.univ := by
      rw [hpart.2.2, Finset.sdiff_union_of_subset (Finset.subset_univ I)]
    simpa [hunion] using (reverseChain_maskProj (trueMaskPredictor pData)
      (Finset.univ \ I) S hpart.2.1 hdisj x').symm
  · intro y hy; by_cases heq : z = I.restrict (extractTokens (Classical.arbitrary X) y)
    · by_cases hrev0 : reverseChain (trueMaskPredictor pData)
          (maskProj (Finset.univ \ I) x₀) S y = 0
      · simp [heq, hrev0]
      · exfalso
        have hunm := unmaskedSet_eq_of_reverseChain_ne_zero hrev0
        rw [unmaskedSet_maskProj, hpart.2.2, Finset.sdiff_union_of_subset (Finset.subset_univ I)]
          at hunm
        have hy_eq : maskProj Finset.univ (extractTokens (Classical.arbitrary X) y) = y := by
          conv_rhs => rw [← maskProj_unmaskedSet_extractTokens (Classical.arbitrary X) y, hunm]
        have hx_eq : extractTokens (Classical.arbitrary X) y = x' := by
          funext i; by_cases hi : i ∈ I
          · simp [x', combineAssign, hi, congr_fun heq ⟨i, hi⟩]
          · have hiIc : i ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
            have hyi := reverseChain_apply_eq_of_notMem (by rwa [hpart.2.2]) hrev0
            rw [hproj_eq] at hyi; simp only [maskProj_apply, hiIc, ↓reduceIte] at hyi
            simp [x', combineAssign, hi, extractTokens_apply, hyi]
        exact absurd (hy_eq.symm.trans (congrArg (maskProj Finset.univ) hx_eq)) hy
    · exact ite_eq_right heq

private lemma tsum_pmf_bind_ennreal {α β : Type*} (p : PMF α) (q : α → PMF β) (g : β → ℝ≥0∞) :
    (∑' b, (p.bind q) b * g b) = ∑' a, p a * ∑' b, q a b * g b := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_; rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun b ↦ mul_assoc _ _ _

private lemma tsum_pmf_map_ennreal {α β : Type*} (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    (∑' b, (p.map f) b * g b) = ∑' a, p a * g (f a) := by
  classical
  change (∑' b, (p.bind (PMF.pure ∘ f)) b * g b) = _
  rw [tsum_pmf_bind_ennreal]; refine tsum_congr fun a ↦ ?_; rw [tsum_eq_single (f a)]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

private lemma tsum_finset_sum_ennreal {α β : Type*} (s : Finset β) (f : α → β → ℝ≥0∞) :
    (∑' a, ∑ b ∈ s, f a b) = ∑ b ∈ s, ∑' a, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => simp [Finset.sum_insert hb, tsum_add, ih]

private lemma tsum_pmf_eq_sum {α : Type*} (p : PMF α) {s : Finset α}
    (hs : p.support ⊆ s) (f : α → ℝ≥0∞) : (∑' a, p a * f a) = ∑ a ∈ s, p a * f a :=
  tsum_eq_sum fun a ha ↦ by simp [(p.apply_eq_zero_iff a).mpr fun hm ↦ ha (hs hm)]

private lemma toReal_tsum_pmf_eq_sum {α : Type*} (p : PMF α) {s : Finset α}
    (hs : p.support ⊆ s) (f : α → ℝ≥0∞) (hf : ∀ a ∈ s, f a ≠ ⊤) :
    (∑' a, p a * f a).toReal = ∑ a ∈ s, (p a).toReal * (f a).toReal := by
  rw [tsum_pmf_eq_sum p hs f, ENNReal.toReal_sum fun a ha ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top p a) (hf a ha)]
  exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

private lemma tsum_pmf_real_eq_sum {α : Type*} (p : PMF α) {s : Finset α}
    (hs : p.support ⊆ s) (f : α → ℝ) : (∑' a, (p a).toReal * f a) = ∑ a ∈ s, (p a).toReal * f a :=
  tsum_eq_sum fun a ha ↦ by simp [(p.apply_eq_zero_iff a).mpr fun hm ↦ ha (hs hm)]

/-- **Recursive KL decomposition** (`ℝ≥0∞` form): for any first-batch
distribution `π₁` supported on subsets $S_1 \subseteq I$ and any continuation schedule
`π_rest S₁ : PMF (List (Finset (Fin L)))`, the expected KL divergence of the idealized sampler
decomposes into the expected single-batch multi-information plus the expected remaining KL error. -/
theorem recursive_klDiv_decomposition [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (I : Finset (Fin L))
    (x_Ic : ↥(Finset.univ \ I) → X) (hx : pData.map (Finset.univ \ I).restrict x_Ic ≠ 0)
    (π₁ : PMF (Finset (Fin L))) (π_rest : Finset (Fin L) → PMF (List (Finset (Fin L))))
    (hπ₁ : ∀ S₁ ∈ π₁.support, S₁ ⊆ I) :
    let π := π₁.bind fun S₁ ↦ (π_rest S₁).map (S₁ :: ·)
    let pCond := (pData.fiberCond (Finset.univ \ I).restrict x_Ic hx).map I.restrict
    ∑' S, π S * klDiv pCond.toMeasure (idealSubBatchLaw pCond S).toMeasure =
      ∑ S₁ : Finset (Fin L), π₁ S₁ *
        (if hS₁ : S₁ ⊆ I then
          multiInfo (pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩)).toMeasure +
            ∑ b : ↥S₁ → X, pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b *
              (if hb : pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b ≠ 0 then
                ∑' rest, π_rest S₁ rest *
                  klDiv ((pCond.fiberCond _ b hb).map
                      (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)).toMeasure
                    (idealSubBatchLaw ((pCond.fiberCond _ b hb).map
                      (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩))
                      rest).toMeasure
              else 0)
        else 0) := by
  intro π pCond
  rw [tsum_pmf_bind_ennreal, tsum_fintype]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  by_cases hS₁_supp : S₁ ∈ π₁.support
  · have hS₁ : S₁ ⊆ I := hπ₁ S₁ hS₁_supp
    rw [dite_eq_left hS₁, tsum_pmf_map_ennreal]; congr 1
    have hstep : ∀ rest, π_rest S₁ rest *
        klDiv pCond.toMeasure (idealSubBatchLaw pCond (S₁ :: rest)).toMeasure =
        π_rest S₁ rest * multiInfo (pCond.map (subRestrict hS₁)).toMeasure +
          ∑ b : ↥S₁ → X, pCond.map (subRestrict hS₁) b *
            (if hb : pCond.map (subRestrict hS₁) b ≠ 0 then
              π_rest S₁ rest * klDiv ((pCond.fiberCond _ b hb).map
                  (subRestrict (Finset.sdiff_subset (s := I) (t := S₁)))).toMeasure
                (idealSubBatchLaw ((pCond.fiberCond _ b hb).map
                  (subRestrict (Finset.sdiff_subset (s := I) (t := S₁)))) rest).toMeasure
            else 0) := by
      intro rest
      rw [idealSubBatchLaw_cons_klDiv pCond hS₁, mul_add, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs with hb
      · ring
      · simp
    simp_rw [hstep, tsum_add, ENNReal.tsum_mul_right, (π_rest S₁).tsum_coe, one_mul]
    congr 1; rw [tsum_finset_sum_ennreal]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hb
    · rw [← ENNReal.tsum_mul_left]
    · simp
  · simp [(π₁.apply_eq_zero_iff S₁).mpr hS₁_supp]

/-- Real-valued version of `recursive_klDiv_decomposition`. -/
theorem recursive_klDiv_decomposition_real [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (I : Finset (Fin L))
    (x_Ic : ↥(Finset.univ \ I) → X) (hx : pData.map (Finset.univ \ I).restrict x_Ic ≠ 0)
    (π₁ : PMF (Finset (Fin L))) (π_rest : Finset (Fin L) → PMF (List (Finset (Fin L))))
    (hπ₁ : ∀ S₁ ∈ π₁.support, S₁ ⊆ I)
    (hπ_rest : ∀ S₁ ∈ π₁.support, ∀ rest ∈ (π_rest S₁).support, IsPartitionOf (I \ S₁) rest) :
    let π := π₁.bind fun S₁ ↦ (π_rest S₁).map (S₁ :: ·)
    let pCond := (pData.fiberCond (Finset.univ \ I).restrict x_Ic hx).map I.restrict
    ∑' S, (π S).toReal * (klDiv pCond.toMeasure (idealSubBatchLaw pCond S).toMeasure).toReal =
      ∑ S₁ : Finset (Fin L), (π₁ S₁).toReal *
        (if hS₁ : S₁ ⊆ I then
          (multiInfo (pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩)).toMeasure).toReal +
            ∑ b : ↥S₁ → X, (pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b).toReal *
              (if hb : pCond.map (fun z (i : ↥S₁) ↦ z ⟨i.1, hS₁ i.2⟩) b ≠ 0 then
                ∑' rest, (π_rest S₁ rest).toReal *
                  (klDiv ((pCond.fiberCond _ b hb).map
                      (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)).toMeasure
                    (idealSubBatchLaw ((pCond.fiberCond _ b hb).map
                      (fun z (j : ↥(I \ S₁)) ↦ z ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩))
                      rest).toMeasure).toReal
              else 0)
        else 0) := by
  classical
  intro π pCond
  have hrest_fin : ∀ S₁ ∈ π₁.support, (π_rest S₁).support.Finite :=
    fun S₁ hS₁ ↦ finite_support_of_isPartitionOf (hπ_rest S₁ hS₁)
  have hπ_decomp : ∀ S ∈ π.support, ∃ S₁ ∈ π₁.support, ∃ rest ∈ (π_rest S₁).support,
      S = S₁ :: rest := by
    intro S hS; rw [PMF.mem_support_iff, PMF.bind_apply] at hS
    obtain ⟨S₁, h1⟩ : ∃ S₁, π₁ S₁ * ((π_rest S₁).map (S₁ :: ·)) S ≠ 0 := by
      by_contra! hall; exact hS (tsum_eq_zero_iff.mpr hall)
    have hmap_ne := right_ne_zero_of_mul h1; rw [PMF.map_apply] at hmap_ne
    obtain ⟨rest, heq, hrest_ne⟩ : ∃ rest, S = S₁ :: rest ∧ π_rest S₁ rest ≠ 0 := by
      by_contra! hall; refine hmap_ne (tsum_eq_zero_iff.mpr fun rest ↦ ?_)
      by_cases heq : S = S₁ :: rest
      · simp [heq, hall rest heq]
      · exact ite_eq_right heq
    exact ⟨S₁, (π₁.mem_support_iff S₁).mpr (left_ne_zero_of_mul h1),
      rest, (π_rest S₁).mem_support_iff rest |>.mpr hrest_ne, heq⟩
  have hπ_fin : π.support.Finite := by
    refine (finite_list_length_le L (L + 1)).subset fun S hS ↦ ?_
    obtain ⟨S₁, hS₁_supp, rest, hrest_supp, rfl⟩ := hπ_decomp S hS
    have hlen := isPartitionOf_length_le (hπ_rest S₁ hS₁_supp rest hrest_supp)
    have hcard : (I \ S₁).card ≤ L := (Finset.card_le_univ _).trans_eq (Fintype.card_fin L)
    simp only [Set.mem_ofPred_eq, List.length_cons]; omega
  have hπ_ne_top : ∀ S ∈ hπ_fin.toFinset,
      klDiv pCond.toMeasure (idealSubBatchLaw pCond S).toMeasure ≠ ⊤ := by
    intro S hS
    obtain ⟨S₁, hS₁_supp, rest, hrest_supp, rfl⟩ := hπ_decomp S (hπ_fin.mem_toFinset.mp hS)
    rw [idealSubBatchLaw_cons_klDiv pCond (hπ₁ S₁ hS₁_supp), ENNReal.add_ne_top]
    refine ⟨multiInfo_pmf_ne_top _, ENNReal.sum_ne_top.mpr fun b _ ↦ ?_⟩
    split_ifs with hb
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ b)
        (klDiv_idealSubBatchLaw_ne_top _ (hπ_rest S₁ hS₁_supp rest hrest_supp))
    · simp
  have hinner_ne_top : ∀ (S₁ : Finset (Fin L)) (hS₁_supp : S₁ ∈ π₁.support) (hS₁ : S₁ ⊆ I)
      (b : ↥S₁ → X) (hb : pCond.map (subRestrict hS₁) b ≠ 0),
      (∑' rest, π_rest S₁ rest * klDiv ((pCond.fiberCond _ b hb).map
          (subRestrict (Finset.sdiff_subset (s := I) (t := S₁)))).toMeasure
        (idealSubBatchLaw ((pCond.fiberCond _ b hb).map
          (subRestrict (Finset.sdiff_subset (s := I) (t := S₁)))) rest).toMeasure) ≠ ⊤ := by
    intro S₁ hS₁_supp _ b hb
    rw [tsum_pmf_eq_sum (π_rest S₁) (fun _ h ↦ (hrest_fin S₁ hS₁_supp).mem_toFinset.mpr h)]
    exact ENNReal.sum_ne_top.mpr fun rest hrest ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ rest)
      (klDiv_idealSubBatchLaw_ne_top _ (hπ_rest S₁ hS₁_supp rest
        ((hrest_fin S₁ hS₁_supp).mem_toFinset.mp hrest)))
  have hsum_b_ne_top : ∀ (S₁ : Finset (Fin L)) (_ : S₁ ∈ π₁.support) (hS₁ : S₁ ⊆ I),
      (∑ b : ↥S₁ → X, pCond.map (subRestrict hS₁) b *
        if hb : pCond.map (subRestrict hS₁) b ≠ 0 then
          ∑' rest, π_rest S₁ rest * klDiv ((pCond.fiberCond _ b hb).map
              (subRestrict (Finset.sdiff_subset (s := I) (t := S₁)))).toMeasure
            (idealSubBatchLaw ((pCond.fiberCond _ b hb).map
              (subRestrict (Finset.sdiff_subset (s := I) (t := S₁)))) rest).toMeasure
        else 0) ≠ ⊤ := by
    intro S₁ hS₁_supp hS₁
    refine ENNReal.sum_ne_top.mpr fun b _ ↦ ?_
    split_ifs with hb
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ b) (hinner_ne_top S₁ hS₁_supp hS₁ b hb)
    · simp
  rw [tsum_pmf_real_eq_sum π (fun _ h ↦ hπ_fin.mem_toFinset.mpr h),
    ← toReal_tsum_pmf_eq_sum π (fun _ h ↦ hπ_fin.mem_toFinset.mpr h) _ hπ_ne_top,
    recursive_klDiv_decomposition pData I x_Ic hx π₁ π_rest hπ₁, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    by_cases hS₁_supp : S₁ ∈ π₁.support
    · have hS₁ : S₁ ⊆ I := hπ₁ S₁ hS₁_supp
      rw [dite_eq_left hS₁, dite_eq_left hS₁, ENNReal.toReal_mul,
        ENNReal.toReal_add (multiInfo_pmf_ne_top _) (hsum_b_ne_top S₁ hS₁_supp hS₁),
        ENNReal.toReal_sum]
      · congr 2; refine Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs with hb
        · rw [ENNReal.toReal_mul, toReal_tsum_pmf_eq_sum (π_rest S₁)
              (fun _ h ↦ (hrest_fin S₁ hS₁_supp).mem_toFinset.mpr h) _
              (fun rest hrest ↦ klDiv_idealSubBatchLaw_ne_top _
                (hπ_rest S₁ hS₁_supp rest ((hrest_fin S₁ hS₁_supp).mem_toFinset.mp hrest))),
            tsum_pmf_real_eq_sum (π_rest S₁)
              (fun _ h ↦ (hrest_fin S₁ hS₁_supp).mem_toFinset.mpr h)]
        · simp
      · intro b _; split_ifs with hb
        · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ b) (hinner_ne_top S₁ hS₁_supp hS₁ b hb)
        · simp
    · simp [(π₁.apply_eq_zero_iff S₁).mpr hS₁_supp]
  · intro S₁ _; by_cases hS₁_supp : S₁ ∈ π₁.support
    · have hS₁ : S₁ ⊆ I := hπ₁ S₁ hS₁_supp
      rw [dite_eq_left hS₁]
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ S₁)
        (ENNReal.add_ne_top.mpr ⟨multiInfo_pmf_ne_top _, hsum_b_ne_top S₁ hS₁_supp hS₁⟩)
    · simp [(π₁.apply_eq_zero_iff S₁).mpr hS₁_supp]

end IdealSubBatchAndRecursion

end Papers.arxiv_2602_20126
