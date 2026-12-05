module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser,
   "Stochastic Sandpiles with Uniform Toppling Rule on the Line", arXiv:2603.16304,
   https://arxiv.org/abs/2603.16304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2603_16304.Abelian

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic Stabilization, Uniform Vertex Selection, and Almost-Sure Termination

Constructs the product probability space carrying the i.i.d. uniform toppling instructions `L_v^i`
and independent uniform unstable-vertex selections, formalizes the paper's stabilization dynamics
`(η_n, u_n)`, proves pathwise Abelian coupling with deterministic stack stabilization, proves
Lemma 2.1 (`lemma:stabilization-well-defined`), and defines the stabilized configuration `η^∘`.

## Main declarations

* `stackMeasure`, `uniformPermPMF`, `uniformPermMeasure`, `choiceMeasure`, `stabMeasure`:
  product probability measures on instruction stacks `(IntervalSite a b × ℕ) → TopplingDir` and
  uniform permutation choices `ℕ → Equiv.Perm (IntervalSite a b)`.
* `topplingInstr`, `hasLaw_topplingInstr`, `identDistrib_topplingInstr`, `iIndepFun_topplingInstr`:
  the i.i.d. random toppling instructions `L_v^i` with law `uniformTopplingLaw a b v`.
* `identDistrib_topple_comm`: one-step Abelian commutation in distribution.
* `chooseUnstable`, `uniformPermMeasure_real_chooseUnstable`: uniform selection of an unstable
  vertex with exact probability `1 / U.card`.
* `stabStep`, `stabSeq`, `stabSeq_eq_detRun_of_isStable`: the stochastic sandpile stabilization
  process and its pathwise coupling with deterministic stack stabilization.
* `shiftStack`, `indepFun_domRestrict_shiftStack`, `map_shiftStack`: stack shifting and disjoint-
  block independence.
* `ae_stabilizes_stepper`, `ae_stabilizes_detRun`, `lemma_stabilization_well_defined`: almost-sure
  termination of legal deterministic schedules and of the stochastic stabilization process.
* `stabilizeState`, `stabilizeConfig`, `stabilizeOdom`: stabilized final state `η^∘` and odometer
  and their pathwise invariance under arbitrary stabilizing words.

## Source correspondence

* `paper.tex`:
  * Section 2 (`\label{sec:prelim}`, "Stochastic Sandpiles"): `topplingInstr`, `stabSeq`, and
    Lemma 2.1 (`\label{lemma:stabilization-well-defined}`, `lemma_stabilization_well-defined`).
  * Section 2 ("Abelian Property of Topplings"): `identDistrib_topple_comm`,
    `stabSeq_eq_detRun_of_isStable`, and `stabilizeConfig_eq_of_isStabilizingFrom`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2603_16304

/-! ### 1. Product Probability Space and I.I.D. Toppling Instructions -/

section ProbabilitySpace

/-- Product probability measure on instruction stacks `(IntervalSite a b × ℕ) → TopplingDir`. -/
noncomputable def stackMeasure (a b : ℤ) : Measure (StackSpace a b) :=
  Measure.infinitePi (fun _ : IntervalSite a b × ℕ ↦ topplingDirMeasure)

instance instIsProbabilityMeasureStackMeasure (a b : ℤ) :
    IsProbabilityMeasure (stackMeasure a b) := by
  dsimp [stackMeasure]; infer_instance

/-- Discrete measurable space on permutations `Equiv.Perm (IntervalSite a b)`. -/
scoped instance instMeasurableSpacePerm (a b : ℤ) :
    MeasurableSpace (Equiv.Perm (IntervalSite a b)) := ⊤

scoped instance instDiscreteMeasurableSpacePerm (a b : ℤ) :
    DiscreteMeasurableSpace (Equiv.Perm (IntervalSite a b)) := ⟨fun _ ↦ trivial⟩

/-- Uniform PMF on permutations `Equiv.Perm (IntervalSite a b)`. -/
noncomputable def uniformPermPMF (a b : ℤ) : PMF (Equiv.Perm (IntervalSite a b)) :=
  PMF.ofFintype
    (fun _ ↦ ((Fintype.card (Equiv.Perm (IntervalSite a b)) : ℝ≥0∞))⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])

/-- Uniform probability measure on `Equiv.Perm (IntervalSite a b)`. -/
noncomputable def uniformPermMeasure (a b : ℤ) : Measure (Equiv.Perm (IntervalSite a b)) :=
  (uniformPermPMF a b).toMeasure

instance instIsProbabilityMeasureUniformPermMeasure (a b : ℤ) :
    IsProbabilityMeasure (uniformPermMeasure a b) :=
  PMF.toMeasure.isProbabilityMeasure (uniformPermPMF a b)

/-- Sequence space of random vertex-selection permutations. -/
abbrev ChoiceSpace (a b : ℤ) : Type := ℕ → Equiv.Perm (IntervalSite a b)

/-- Product probability measure on `ChoiceSpace a b`. -/
noncomputable def choiceMeasure (a b : ℤ) : Measure (ChoiceSpace a b) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformPermMeasure a b)

instance instIsProbabilityMeasureChoiceMeasure (a b : ℤ) :
    IsProbabilityMeasure (choiceMeasure a b) := by
  dsimp [choiceMeasure]; infer_instance

/-- Joint sample space `StackSpace a b × ChoiceSpace a b` for stochastic sandpile stabilization. -/
abbrev StabOmega (a b : ℤ) : Type := StackSpace a b × ChoiceSpace a b

/-- Joint product probability measure on `StabOmega a b`. -/
noncomputable def stabMeasure (a b : ℤ) : Measure (StabOmega a b) :=
  (stackMeasure a b).prod (choiceMeasure a b)

instance instIsProbabilityMeasureStabMeasure (a b : ℤ) :
    IsProbabilityMeasure (stabMeasure a b) :=
  Measure.prod.instIsProbabilityMeasure _ _

/-- The `i`-th random toppling instruction `L_v^{i+1}` at vertex `v` on `StabOmega a b`. -/
def topplingInstr (a b : ℤ) (v : IntervalSite a b) (i : ℕ) (ω : StabOmega a b) : Config a b :=
  (ω.1 (v, i)).vec a b v

theorem measurable_topplingInstr (a b : ℤ) (v : IntervalSite a b) (i : ℕ) :
    Measurable (topplingInstr a b v i) :=
  (measurable_of_countable _).comp ((measurable_pi_apply (v, i)).comp measurable_fst)

/-- Each `topplingInstr a b v i` has distribution `uniformTopplingLaw a b v`. -/
theorem hasLaw_topplingInstr (a b : ℤ) (v : IntervalSite a b) (i : ℕ) :
    HasLaw (topplingInstr a b v i) (uniformTopplingLaw a b v) (stabMeasure a b) where
  aemeasurable := (measurable_topplingInstr a b v i).aemeasurable
  map_eq := by
    have hfst : (stabMeasure a b).map Prod.fst = stackMeasure a b := by
      dsimp [stabMeasure]
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have heval : (stackMeasure a b).map (fun s : StackSpace a b ↦ s (v, i)) =
        topplingDirMeasure :=
      Measure.infinitePi_map_eval _ (v, i)
    have hcomp1 : (stabMeasure a b).map (topplingInstr a b v i) =
        ((stabMeasure a b).map Prod.fst).map ((fun d : TopplingDir ↦ d.vec a b v) ∘
          (fun s : StackSpace a b ↦ s (v, i))) := by
      change (stabMeasure a b).map (((fun d : TopplingDir ↦ d.vec a b v) ∘
        (fun s : StackSpace a b ↦ s (v, i))) ∘ Prod.fst) = _
      exact (Measure.map_map ((measurable_of_countable _).comp (measurable_pi_apply (v, i)))
        measurable_fst).symm
    have hcomp2 : (stackMeasure a b).map ((fun d : TopplingDir ↦ d.vec a b v) ∘
          (fun s : StackSpace a b ↦ s (v, i))) =
        ((stackMeasure a b).map (fun s : StackSpace a b ↦ s (v, i))).map
          (fun d : TopplingDir ↦ d.vec a b v) :=
      (Measure.map_map (measurable_of_countable _) (measurable_pi_apply (v, i))).symm
    rw [hcomp1, hfst, hcomp2, heval, uniformTopplingLaw_def]

/-- For a fixed site `v`, the instructions `(L_v^i)_{i ∈ ℕ}` are identically distributed. -/
theorem identDistrib_topplingInstr (a b : ℤ) (v : IntervalSite a b) (i j : ℕ) :
    IdentDistrib (topplingInstr a b v i) (topplingInstr a b v j)
      (stabMeasure a b) (stabMeasure a b) :=
  (hasLaw_topplingInstr a b v i).identDistrib (hasLaw_topplingInstr a b v j)

/-- The family `(topplingInstr a b p.1 p.2)` is jointly independent across all sites and steps. -/
theorem iIndepFun_topplingInstr (a b : ℤ) :
    iIndepFun (fun p : IntervalSite a b × ℕ ↦ topplingInstr a b p.1 p.2) (stabMeasure a b) := by
  have hbase : iIndepFun (fun p : IntervalSite a b × ℕ ↦ fun s : StackSpace a b ↦ s p)
      (stackMeasure a b) :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hcomp : iIndepFun (fun p : IntervalSite a b × ℕ ↦
      fun ω : StabOmega a b ↦ ω.1 p) (stabMeasure a b) := by
    rw [iIndepFun_iff] at hbase ⊢
    intro t f hf
    choose s hs hsf using fun p (hp : p ∈ t) ↦ hf p hp
    classical
    let s' : (IntervalSite a b × ℕ) → Set TopplingDir :=
      fun p ↦ if hp : p ∈ t then s p hp else Set.univ
    have hs'_meas : ∀ p ∈ t, MeasurableSet[MeasurableSpace.comap (fun st : StackSpace a b ↦ st p)
        inferInstance] ((fun st : StackSpace a b ↦ st p) ⁻¹' s' p) := by
      intro p hp
      refine ⟨s' p, ?_, rfl⟩
      simp only [s', hp, ↓reduceDIte]
      exact hs p hp
    have hmap : (stabMeasure a b).map Prod.fst = stackMeasure a b := by
      dsimp [stabMeasure]
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hpre (p : IntervalSite a b × ℕ) (hp : p ∈ t) :
        f p = Prod.fst ⁻¹' ((fun st : StackSpace a b ↦ st p) ⁻¹' s' p) := by
      ext ω
      simp only [s', hp, ↓reduceDIte, ← hsf p hp, Set.mem_preimage]
    have hinter : (⋂ p ∈ t, f p) =
        Prod.fst ⁻¹' (⋂ p ∈ t, (fun st : StackSpace a b ↦ st p) ⁻¹' s' p) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
      · have h1 := h p hp; rwa [hpre p hp] at h1
      · have h1 := h p hp; rwa [hpre p hp]
    have hm_set (p : IntervalSite a b × ℕ) (hp : p ∈ t) :
        MeasurableSet ((fun st : StackSpace a b ↦ st p) ⁻¹' s' p) :=
      (measurable_pi_apply p) (by simp only [s', hp, ↓reduceDIte]; exact hs p hp)
    have hbi_meas : MeasurableSet (⋂ p ∈ t, (fun st : StackSpace a b ↦ st p) ⁻¹' s' p) :=
      MeasurableSet.biInter t.countable_toSet hm_set
    rw [hinter, ← Measure.map_apply (μ := stabMeasure a b) measurable_fst hbi_meas,
      hmap, hbase t (f' := fun p ↦ (fun st : StackSpace a b ↦ st p) ⁻¹' s' p) hs'_meas]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [hpre p hp, ← Measure.map_apply (μ := stabMeasure a b) measurable_fst (hm_set p hp), hmap]
  exact hcomp.comp (fun p d ↦ d.vec a b p.1) (fun _ ↦ measurable_of_countable _)

/-- **Abelian Property of Topplings (in distribution)**: for any configuration `η`, sites `v, w`,
and stack indices `i, j`, `(η + L_v^i) + L_w^j` and `(η + L_w^j) + L_v^i` are identically
distributed. -/
theorem identDistrib_topple_comm (a b : ℤ) (η : Config a b) (v w : IntervalSite a b) (i j : ℕ) :
    IdentDistrib
      (fun ω ↦ (η + topplingInstr a b v i ω) + topplingInstr a b w j ω)
      (fun ω ↦ (η + topplingInstr a b w j ω) + topplingInstr a b v i ω)
      (stabMeasure a b) (stabMeasure a b) := by
  have heq : (fun ω ↦ (η + topplingInstr a b v i ω) + topplingInstr a b w j ω) =
      (fun ω ↦ (η + topplingInstr a b w j ω) + topplingInstr a b v i ω) := by
    funext ω; abel
  rw [heq]
  have hmeas : Measurable
      (fun ω : StabOmega a b ↦ (η + topplingInstr a b w j ω) + topplingInstr a b v i ω) := by
    change Measurable ((fun p : Config a b × Config a b ↦ (η + p.1) + p.2) ∘
      fun ω ↦ (topplingInstr a b w j ω, topplingInstr a b v i ω))
    exact (measurable_of_countable _).comp
      ((measurable_topplingInstr a b w j).prodMk (measurable_topplingInstr a b v i))
  exact IdentDistrib.refl hmeas.aemeasurable

end ProbabilitySpace

/-! ### 2. Uniform Unstable-Vertex Selection and Stochastic Stabilization -/

section UniformChoiceAndProcess

/-- Choose an element of a nonempty finset `U ⊆ IntervalSite a b` using a permutation `σ` by
minimizing `Fintype.equivFin (IntervalSite a b) (σ v)`. -/
noncomputable def chooseUnstable (a b : ℤ) (σ : Equiv.Perm (IntervalSite a b))
    (U : Finset (IntervalSite a b)) (hU : U.Nonempty) : IntervalSite a b :=
  σ.symm ((Fintype.equivFin (IntervalSite a b)).symm
    ((U.image (fun v ↦ Fintype.equivFin (IntervalSite a b) (σ v))).min'
      (hU.image _)))

/-- `chooseUnstable` always lands inside `U`. -/
theorem chooseUnstable_mem (a b : ℤ) (σ : Equiv.Perm (IntervalSite a b))
    (U : Finset (IntervalSite a b)) (hU : U.Nonempty) :
    chooseUnstable a b σ U hU ∈ U := by
  have hmin := Finset.min'_mem
    (U.image (fun v ↦ Fintype.equivFin (IntervalSite a b) (σ v))) (hU.image _)
  rcases Finset.mem_image.mp hmin with ⟨v, hvU, hveq⟩
  dsimp [chooseUnstable]
  rw [← hveq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hvU

private theorem chooseUnstable_mul_swap (a b : ℤ) (σ : Equiv.Perm (IntervalSite a b))
    (U : Finset (IntervalSite a b)) (hU : U.Nonempty) {v w : IntervalSite a b}
    (hv : v ∈ U) (hw : w ∈ U) :
    chooseUnstable a b (σ * Equiv.swap v w) U hU =
      (Equiv.swap v w) (chooseUnstable a b σ U hU) := by
  have himg : U.image (fun x ↦ Fintype.equivFin (IntervalSite a b) ((σ * Equiv.swap v w) x)) =
      U.image (fun x ↦ Fintype.equivFin (IntervalSite a b) (σ x)) := by
    ext k
    simp only [Finset.mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Equiv.swap v w x, ?_, rfl⟩
      by_cases hxv : x = v
      · subst hxv; simpa using hw
      · by_cases hxw : x = w
        · subst hxw; simpa using hv
        · rw [Equiv.swap_apply_of_ne_of_ne hxv hxw]; exact hx
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Equiv.swap v w x, ?_, by simp⟩
      by_cases hxv : x = v
      · subst hxv; simpa using hw
      · by_cases hxw : x = w
        · subst hxw; simpa using hv
        · rw [Equiv.swap_apply_of_ne_of_ne hxv hxw]; exact hx
  have h1 : (σ * Equiv.swap v w).symm = Equiv.swap v w * σ.symm :=
    Equiv.ext fun x ↦ (Equiv.symm_apply_eq (σ * Equiv.swap v w)).mpr
      (by simp [Equiv.Perm.mul_apply])
  have hmem1 : (U.image (fun x ↦ Fintype.equivFin (IntervalSite a b) (σ x))).min' (hU.image _) ∈
      U.image (fun x ↦ Fintype.equivFin (IntervalSite a b) ((σ * Equiv.swap v w) x)) := by
    rw [himg]; exact Finset.min'_mem _ _
  have hmem2 :
      (U.image (fun x ↦ Fintype.equivFin (IntervalSite a b) ((σ * Equiv.swap v w) x))).min'
        (hU.image _) ∈
        U.image (fun x ↦ Fintype.equivFin (IntervalSite a b) (σ x)) := by
    rw [← himg]; exact Finset.min'_mem _ _
  have hmin : (U.image (fun x ↦ Fintype.equivFin (IntervalSite a b) ((σ * Equiv.swap v w) x))).min'
      (hU.image _) =
      (U.image (fun x ↦ Fintype.equivFin (IntervalSite a b) (σ x))).min' (hU.image _) :=
    le_antisymm (Finset.min'_le _ _ hmem1) (Finset.min'_le _ _ hmem2)
  calc
    chooseUnstable a b (σ * Equiv.swap v w) U hU
        = (σ * Equiv.swap v w).symm ((Fintype.equivFin (IntervalSite a b)).symm
            ((U.image (fun x ↦ Fintype.equivFin (IntervalSite a b) ((σ * Equiv.swap v w) x))).min'
              (hU.image _))) := rfl
    _ = (Equiv.swap v w * σ.symm) ((Fintype.equivFin (IntervalSite a b)).symm
            ((U.image (fun x ↦ Fintype.equivFin (IntervalSite a b) (σ x))).min' (hU.image _))) := by
          rw [h1, hmin]
    _ = (Equiv.swap v w) (chooseUnstable a b σ U hU) := rfl

/-- Under `uniformPermMeasure a b`, `chooseUnstable` is uniformly distributed on `U`. -/
theorem uniformPermMeasure_real_chooseUnstable (a b : ℤ) (U : Finset (IntervalSite a b))
    (hU : U.Nonempty) {v : IntervalSite a b} (hv : v ∈ U) :
    (uniformPermMeasure a b).real {σ | chooseUnstable a b σ U hU = v} = 1 / (U.card : ℝ) := by
  classical
  have hcard_eq (w : IntervalSite a b) (hw : w ∈ U) :
      (Finset.univ.filter (fun σ ↦ chooseUnstable a b σ U hU = w)).card =
        (Finset.univ.filter (fun σ ↦ chooseUnstable a b σ U hU = v)).card := by
    refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap v w) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [chooseUnstable_mul_swap a b σ U hU hv hw, hσ, Equiv.swap_apply_right]
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨σ * Equiv.swap v w, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [chooseUnstable_mul_swap a b σ U hU hv hw, hσ, Equiv.swap_apply_left]
  have hpart : ∑ w ∈ U, (Finset.univ.filter (fun σ ↦ chooseUnstable a b σ U hU = w)).card =
      Fintype.card (Equiv.Perm (IntervalSite a b)) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨chooseUnstable a b σ U hU, chooseUnstable_mem a b σ U hU, rfl⟩
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have hsum : ∑ w ∈ U, (Finset.univ.filter (fun σ ↦ chooseUnstable a b σ U hU = w)).card =
      U.card * (Finset.univ.filter (fun σ ↦ chooseUnstable a b σ U hU = v)).card := by
    rw [Finset.sum_congr rfl fun w hw ↦ hcard_eq w hw, Finset.sum_const, smul_eq_mul]
  have hmeas_val : uniformPermMeasure a b {σ | chooseUnstable a b σ U hU = v} =
      ((Finset.univ.filter (fun σ ↦ chooseUnstable a b σ U hU = v)).card : ℝ≥0∞) *
        ((Fintype.card (Equiv.Perm (IntervalSite a b)) : ℝ≥0∞))⁻¹ := by
    dsimp [uniformPermMeasure]
    rw [PMF.toMeasure_apply (uniformPermPMF a b) _]
    · have htsum : ∑' σ : Equiv.Perm (IntervalSite a b),
          {σ | chooseUnstable a b σ U hU = v}.indicator (uniformPermPMF a b) σ =
          ∑ σ ∈ Finset.univ.filter (fun σ ↦ chooseUnstable a b σ U hU = v),
            ((Fintype.card (Equiv.Perm (IntervalSite a b)) : ℝ≥0∞))⁻¹ := by
        rw [tsum_fintype]
        simp only [Set.indicator, Set.mem_ofPred_eq, uniformPermPMF, PMF.ofFintype_apply]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> rfl
      rw [htsum, Finset.sum_const, nsmul_eq_mul]
    · exact MeasurableSet.of_discrete
  dsimp [Measure.real]
  rw [hmeas_val, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hU_ne : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU.card_pos.ne'
  have hP_ne : (Fintype.card (Equiv.Perm (IntervalSite a b)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_real : (U.card : ℝ) *
      ((Finset.univ.filter (fun σ ↦ chooseUnstable a b σ U hU = v)).card : ℝ) =
      (Fintype.card (Equiv.Perm (IntervalSite a b)) : ℝ) := by
    exact_mod_cast hsum.symm.trans hpart
  field_simp [hU_ne, hP_ne]
  linarith

/-- One step of the paper's stochastic stabilization process: if `st.1` is unstable, choose an
unstable vertex `v` uniformly at random via `ω.2 n` and topple `v` using `L_v^{u(v)+1}`. -/
noncomputable def stabStep (a b : ℤ) (ω : StabOmega a b) (n : ℕ) (st : Config a b × Odom a b) :
    Config a b × Odom a b :=
  if hU : (unstableSites st.1).Nonempty then
    toppleOne a b ω.1 st (chooseUnstable a b (ω.2 n) (unstableSites st.1) hU)
  else
    st

/-- The stochastic stabilization sequence `(η_n, u_n)_{n ∈ ℕ}` starting from `(η₀, 0)`. -/
noncomputable def stabSeq (a b : ℤ) (η₀ : Config a b) : ℕ → StabOmega a b → Config a b × Odom a b
  | 0, _ => (η₀, 0)
  | n + 1, ω => stabStep a b ω n (stabSeq a b η₀ n ω)

@[simp] theorem stabSeq_zero (a b : ℤ) (η₀ : Config a b) (ω : StabOmega a b) :
    stabSeq a b η₀ 0 ω = (η₀, 0) := rfl

theorem stabSeq_succ (a b : ℤ) (η₀ : Config a b) (n : ℕ) (ω : StabOmega a b) :
    stabSeq a b η₀ (n + 1) ω = stabStep a b ω n (stabSeq a b η₀ n ω) := rfl

/-- Every state of `stabSeq` is reached by a legal word of length at most `n` on `ω.1`. -/
theorem exists_isLegalFrom_stabSeq (a b : ℤ) (η₀ : Config a b) (n : ℕ) (ω : StabOmega a b) :
    ∃ α : List (IntervalSite a b),
      α.length ≤ n ∧ IsLegalFrom a b ω.1 (η₀, 0) α ∧
        stabSeq a b η₀ n ω = runFrom a b ω.1 (η₀, 0) α := by
  induction n with
  | zero => exact ⟨[], le_rfl, trivial, rfl⟩
  | succ n ih =>
    obtain ⟨α, hlen, hα, heq⟩ := ih
    rw [stabSeq_succ, heq, stabStep]
    split_ifs with hU
    · set v := chooseUnstable a b (ω.2 n) (unstableSites (runFrom a b ω.1 (η₀, 0) α).1) hU
      have hv : IsUnstableAt (runFrom a b ω.1 (η₀, 0) α).1 v :=
        mem_unstableSites_iff.mp (chooseUnstable_mem a b (ω.2 n) _ hU)
      refine ⟨α ++ [v], by simp; omega,
        (isLegalFrom_append a b ω.1 (η₀, 0) α [v]).mpr ⟨hα, ⟨hv, trivial⟩⟩, ?_⟩
      rw [runFrom_append]; rfl
    · exact ⟨α, by omega, hα, rfl⟩

/-- Once `stabSeq` reaches a stable state, it remains constant thereafter. -/
theorem stabSeq_eq_of_isStable_of_le (a b : ℤ) (η₀ : Config a b) (ω : StabOmega a b)
    {m n : ℕ} (hm : IsStable (stabSeq a b η₀ m ω).1) (hmn : m ≤ n) :
    stabSeq a b η₀ n ω = stabSeq a b η₀ m ω := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [stabSeq_succ, ih, stabStep]
    have hnot : ¬ (unstableSites (stabSeq a b η₀ m ω).1).Nonempty := by
      rw [← not_isStable_iff_unstableSites_nonempty, not_not]; exact hm
    simp [hnot]

private theorem exists_isLegalFrom_stabSeq_length_eq (a b : ℤ) (η₀ : Config a b) (n : ℕ)
    (ω : StabOmega a b) (hunst : ¬ IsStable (stabSeq a b η₀ n ω).1) :
    ∃ α : List (IntervalSite a b),
      α.length = n ∧ IsLegalFrom a b ω.1 (η₀, 0) α ∧
        stabSeq a b η₀ n ω = runFrom a b ω.1 (η₀, 0) α := by
  induction n with
  | zero =>
    obtain ⟨α, hlen, hα, heq⟩ := exists_isLegalFrom_stabSeq a b η₀ 0 ω
    exact ⟨α, Nat.le_zero.mp hlen, hα, heq⟩
  | succ n ih =>
    have hunst_n : ¬ IsStable (stabSeq a b η₀ n ω).1 := fun hst ↦
      hunst (stabSeq_eq_of_isStable_of_le a b η₀ ω hst (Nat.le_succ n) ▸ hst)
    obtain ⟨α, hlen, hα, heq⟩ := ih hunst_n
    rw [stabSeq_succ, heq, stabStep]
    have hU : (unstableSites (runFrom a b ω.1 (η₀, 0) α).1).Nonempty := by
      rw [← not_isStable_iff_unstableSites_nonempty, ← heq]; exact hunst_n
    simp only [hU, ↓reduceDIte]
    set v := chooseUnstable a b (ω.2 n) (unstableSites (runFrom a b ω.1 (η₀, 0) α).1) hU
    have hv : IsUnstableAt (runFrom a b ω.1 (η₀, 0) α).1 v :=
      mem_unstableSites_iff.mp (chooseUnstable_mem a b (ω.2 n) _ hU)
    refine ⟨α ++ [v], by simp [hlen],
      (isLegalFrom_append a b ω.1 (η₀, 0) α [v]).mpr ⟨hα, ⟨hv, trivial⟩⟩, ?_⟩
    rw [runFrom_append]; rfl

private theorem exists_isLegalFrom_detRun_length_le (a b : ℤ) (ω : StackSpace a b) (η₀ : Config a b)
    (n : ℕ) :
    ∃ α : List (IntervalSite a b),
      α.length ≤ n ∧ IsLegalFrom a b ω (η₀, 0) α ∧
        detRun a b ω η₀ n = runFrom a b ω (η₀, 0) α := by
  induction n with
  | zero => exact ⟨[], le_rfl, trivial, rfl⟩
  | succ n ih =>
    obtain ⟨α, hlen, hα, heq⟩ := ih
    rw [detRun_succ, heq, detStep_def]
    split_ifs with hU
    · set v := (unstableSites (runFrom a b ω (η₀, 0) α).1).min' hU
      have hv : IsUnstableAt (runFrom a b ω (η₀, 0) α).1 v :=
        mem_unstableSites_iff.mp (Finset.min'_mem _ hU)
      refine ⟨α ++ [v], by simp; omega,
        (isLegalFrom_append a b ω (η₀, 0) α [v]).mpr ⟨hα, ⟨hv, trivial⟩⟩, ?_⟩
      rw [runFrom_append]; rfl
    · exact ⟨α, by omega, hα, rfl⟩

private theorem sum_count_eq_length {a b : ℤ} (l : List (IntervalSite a b)) :
    ∑ x : IntervalSite a b, l.count x = l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, List.length_cons, ih]

/-- Pathwise Abelian coupling between `stabSeq` and `detRun`: whenever `detRun` is stable at step
`n` on stack `ω.1`, `stabSeq` is already stable at step `n` and agrees identically with `detRun`. -/
theorem stabSeq_eq_detRun_of_isStable (a b : ℤ) (η₀ : Config a b) (ω : StabOmega a b) (n : ℕ)
    (hdet : IsStable (detRun a b ω.1 η₀ n).1) :
    stabSeq a b η₀ n ω = detRun a b ω.1 η₀ n := by
  obtain ⟨α, hlenα, hlegα, heqα⟩ := exists_isLegalFrom_detRun_length_le a b ω.1 η₀ n
  have hstabα : IsStabilizingFrom a b ω.1 (η₀, 0) α := ⟨hlegα, heqα ▸ hdet⟩
  have hst : IsStable (stabSeq a b η₀ n ω).1 := by
    by_contra hunst
    obtain ⟨β, hlenβ, hlegβ, heqβ⟩ := exists_isLegalFrom_stabSeq_length_eq a b η₀ n ω hunst
    have hle : ∀ x : IntervalSite a b, β.count x ≤ α.count x :=
      wordOdom_le_of_isLegalFrom_of_isStabilizingFrom ω.1 (η₀, 0) hlegβ hstabα
    have hsumβ := sum_count_eq_length β
    have hsumα := sum_count_eq_length α
    have hsum_le : ∑ x : IntervalSite a b, β.count x ≤ ∑ x : IntervalSite a b, α.count x :=
      Finset.sum_le_sum fun x _ ↦ hle x
    have hsum_eq : ∑ x : IntervalSite a b, β.count x = ∑ x : IntervalSite a b, α.count x := by
      omega
    have hcount_eq : ∀ x : IntervalSite a b, β.count x = α.count x := fun x ↦
      (Finset.sum_eq_sum_iff_of_le (fun y _ ↦ hle y)).mp hsum_eq x (Finset.mem_univ x)
    exact hunst (heqβ ▸ runFrom_eq_of_count_eq ω.1 (η₀, 0) hcount_eq ▸ heqα ▸ hdet)
  obtain ⟨β, _, hlegβ, heqβ⟩ := exists_isLegalFrom_stabSeq a b η₀ n ω
  have hstabβ : IsStabilizingFrom a b ω.1 (η₀, 0) β := ⟨hlegβ, heqβ ▸ hst⟩
  rw [heqβ, heqα]
  exact runFrom_eq_of_isStabilizingFrom ω.1 (η₀, 0) hstabβ hstabα

end UniformChoiceAndProcess

/-! ### 3. Shift-Stack Independence and Lemma 2.1 (Almost-Sure Stabilization) -/

section AlmostSureStabilization

/-- Shift the stack `ω` forward at each site `v` by `u v` instructions. -/
def shiftStack {a b : ℤ} (u : Odom a b) (ω : StackSpace a b) : StackSpace a b :=
  fun p ↦ ω (p.1, u p.1 + p.2)

@[simp] theorem shiftStack_apply {a b : ℤ} (u : Odom a b) (ω : StackSpace a b)
    (p : IntervalSite a b × ℕ) :
    shiftStack u ω p = ω (p.1, u p.1 + p.2) := rfl

theorem measurable_shiftStack {a b : ℤ} (u : Odom a b) :
    Measurable (shiftStack (a := a) (b := b) u) :=
  Measurable.of_eval fun p ↦ measurable_pi_apply (p.1, u p.1 + p.2)

theorem shiftStack_injective_index {a b : ℤ} (u : Odom a b) :
    Function.Injective (fun p : IntervalSite a b × ℕ ↦ (p.1, u p.1 + p.2)) := by
  rintro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, hi⟩
  exact Prod.ext rfl (add_left_cancel hi)

/-- `shiftStack u` is independent of coordinates `{p | p.2 < u p.1}` under `stackMeasure a b`. -/
theorem indepFun_domRestrict_shiftStack (a b : ℤ) (u : Odom a b) :
    IndepFun
      (fun ω : StackSpace a b ↦
        ({p : IntervalSite a b × ℕ | p.2 < u p.1} : Set _).domRestrict ω)
      (shiftStack u)
      (stackMeasure a b) := by
  have hST : Disjoint {p : IntervalSite a b × ℕ | p.2 < u p.1}
      {p : IntervalSite a b × ℕ | u p.1 ≤ p.2} := by
    rw [Set.disjoint_left]
    intro p (h1 : p.2 < u p.1) (h2 : u p.1 ≤ p.2)
    exact not_lt.mpr h2 h1
  have hbase := TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : IntervalSite a b × ℕ ↦ topplingDirMeasure) hST
  have hφ : Measurable (fun y : {p : IntervalSite a b × ℕ | u p.1 ≤ p.2} → TopplingDir ↦
      fun p : IntervalSite a b × ℕ ↦ y ⟨(p.1, u p.1 + p.2), Nat.le_add_right _ _⟩) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply _
  exact hbase.comp measurable_id hφ

/-- `shiftStack u` preserves `stackMeasure a b`. -/
theorem map_shiftStack (a b : ℤ) (u : Odom a b) :
    (stackMeasure a b).map (shiftStack u) = stackMeasure a b := by
  dsimp [stackMeasure, shiftStack]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : IntervalSite a b × ℕ ↦ topplingDirMeasure)
    (shiftStack_injective_index u)

/-- Universal upper bound on `lyapunovPot a b η₀` along any legal run from `(η₀, 0)`. -/
def maxLyapunovPot (a b : ℤ) (η₀ : Config a b) : ℕ :=
  (2 * (b - a) + 1).toNat * ∑ w : IntervalSite a b, (η₀ w - min (η₀ w) 0).toNat

/-- Along any legal word from `(η₀, 0)`, `lyapunovPot a b η₀` is bounded by `maxLyapunovPot`. -/
theorem lyapunovPot_le_max {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (η₀ : Config a b)
    {α : List (IntervalSite a b)} (hα : IsLegalFrom a b ω (η₀, 0) α) :
    lyapunovPot a b η₀ (runFrom a b ω (η₀, 0) α).1 ≤ maxLyapunovPot a b η₀ := by
  set η := (runFrom a b ω (η₀, 0) α).1
  have hlow (w : IntervalSite a b) : min (η₀ w) 0 ≤ η w := min_zero_le_runFrom ω η₀ hα w
  have hwt_le (w : IntervalSite a b) :
      (b - a + 1 + (b - w.1)).toNat ≤ (2 * (b - a) + 1).toNat := by
    have hw := Finset.mem_Icc.mp w.2
    exact Int.toNat_le_toNat (by omega)
  have h1 : lyapunovPot a b η₀ η ≤
      (2 * (b - a) + 1).toNat * ∑ w : IntervalSite a b, (η w - min (η₀ w) 0).toNat := by
    rw [lyapunovPot_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ ↦ Nat.mul_le_mul_right _ (hwt_le w)
  have hsum_cast : (∑ w : IntervalSite a b, (η w - min (η₀ w) 0).toNat : ℕ) ≤
      ∑ w : IntervalSite a b, (η₀ w - min (η₀ w) 0).toNat := by
    suffices h : ((∑ w : IntervalSite a b, (η w - min (η₀ w) 0).toNat : ℕ) : ℤ) ≤
        ((∑ w : IntervalSite a b, (η₀ w - min (η₀ w) 0).toNat : ℕ) : ℤ) from
      Nat.cast_le.mp h
    simp only [Nat.cast_sum]
    have hl (w : IntervalSite a b) : ((η w - min (η₀ w) 0).toNat : ℤ) = η w - min (η₀ w) 0 :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hlow w))
    have hr (w : IntervalSite a b) : ((η₀ w - min (η₀ w) 0).toNat : ℤ) = η₀ w - min (η₀ w) 0 :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_left _ _))
    simp_rw [hl, hr, Finset.sum_sub_distrib]
    have hmass := sum_runFrom_add_exits hab ω η₀ α
    have hex1 : (0 : ℤ) ≤ leftExits hab ω (runFrom a b ω (η₀, 0) α).2 := Nat.cast_nonneg _
    have hex2 : (0 : ℤ) ≤ rightExits hab ω (runFrom a b ω (η₀, 0) α).2 := Nat.cast_nonneg _
    linarith
  exact h1.trans (Nat.mul_le_mul_left _ hsum_cast)

/-- Execute one step of a deterministic legal selector
`choose : Config a b → Option (IntervalSite a b)`. -/
def stepperStep (a b : ℤ) (choose : Config a b → Option (IntervalSite a b)) (ω : StackSpace a b)
    (st : Config a b × Odom a b) : Config a b × Odom a b :=
  match choose st.1 with
  | some v => toppleOne a b ω st v
  | none => st

/-- Iterate `stepperStep` `n` times from `(η₀, 0)`. -/
def stepperRun (a b : ℤ) (choose : Config a b → Option (IntervalSite a b)) (ω : StackSpace a b)
    (η₀ : Config a b) (n : ℕ) : Config a b × Odom a b :=
  (stepperStep a b choose ω)^[n] (η₀, 0)

private theorem stepperRun_eq_of_none {a b : ℤ} {choose : Config a b → Option (IntervalSite a b)}
    (ω : StackSpace a b) (η₀ : Config a b) {m n : ℕ}
    (hm : choose (stepperRun a b choose ω η₀ m).1 = none) (hmn : m ≤ n) :
    stepperRun a b choose ω η₀ n = stepperRun a b choose ω η₀ m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [stepperRun, Function.iterate_succ_apply', ← stepperRun, ih, stepperStep, hm]

private theorem exists_isLegalFrom_stepperRun {a b : ℤ}
    {choose : Config a b → Option (IntervalSite a b)}
    (hchoose : ∀ η v, choose η = some v → IsUnstableAt η v)
    (ω : StackSpace a b) (η₀ : Config a b) (n : ℕ) :
    ∃ α : List (IntervalSite a b),
      α.length ≤ n ∧ IsLegalFrom a b ω (η₀, 0) α ∧
        stepperRun a b choose ω η₀ n = runFrom a b ω (η₀, 0) α := by
  induction n with
  | zero => exact ⟨[], le_rfl, trivial, rfl⟩
  | succ n ih =>
    obtain ⟨α, hlen, hα, heq⟩ := ih
    rw [stepperRun, Function.iterate_succ_apply', ← stepperRun, heq, stepperStep]
    cases hc : choose (runFrom a b ω (η₀, 0) α).1 with
    | none => exact ⟨α, by omega, hα, rfl⟩
    | some v =>
      have hv := hchoose _ _ hc
      refine ⟨α ++ [v], by simp; omega,
        (isLegalFrom_append a b ω (η₀, 0) α [v]).mpr ⟨hα, ⟨hv, trivial⟩⟩, ?_⟩
      rw [runFrom_append]; rfl

private theorem iterate_stepperStep_eq_shiftStack (a b : ℤ)
    (choose : Config a b → Option (IntervalSite a b)) (ω : StackSpace a b)
    (η' : Config a b) (u' : Odom a b) (r : ℕ) :
    (stepperStep a b choose ω)^[r] (η', u') =
      ((stepperRun a b choose (shiftStack u' ω) η' r).1,
        u' + (stepperRun a b choose (shiftStack u' ω) η' r).2) := by
  induction r with
  | zero => simp [stepperRun]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    have hsucc : stepperRun a b choose (shiftStack u' ω) η' (r + 1) =
        stepperStep a b choose (shiftStack u' ω) (stepperRun a b choose (shiftStack u' ω) η' r) :=
      Function.iterate_succ_apply' _ _ _
    rw [hsucc, stepperStep, stepperStep]
    cases choose (stepperRun a b choose (shiftStack u' ω) η' r).1 with
    | none => rfl
    | some v =>
      ext x
      · simp [toppleOne_fst, shiftStack, Pi.add_apply]
      · simp [toppleOne_snd, Pi.add_apply]; abel

private theorem stepperRun_eq_of_domRestrict_eq (a b : ℤ)
    (choose : Config a b → Option (IntervalSite a b)) (η₀ : Config a b) (k : ℕ)
    {ω₁ ω₂ : StackSpace a b} {η' : Config a b} {u' : Odom a b}
    (h1 : stepperRun a b choose ω₁ η₀ k = (η', u'))
    (hdom : ({p : IntervalSite a b × ℕ | p.2 < u' p.1} : Set _).domRestrict ω₁ =
      ({p : IntervalSite a b × ℕ | p.2 < u' p.1} : Set _).domRestrict ω₂) :
    stepperRun a b choose ω₂ η₀ k = (η', u') := by
  have hmono : ∀ r ≤ k, ∀ v, (stepperRun a b choose ω₁ η₀ r).2 v ≤ u' v := by
    intro r hrk v
    have hle : ∀ m n, m ≤ n →
        (stepperRun a b choose ω₁ η₀ m).2 v ≤ (stepperRun a b choose ω₁ η₀ n).2 v := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact le_rfl
      | succ n _ ih =>
        have hsucc : stepperRun a b choose ω₁ η₀ (n + 1) =
            stepperStep a b choose ω₁ (stepperRun a b choose ω₁ η₀ n) :=
          Function.iterate_succ_apply' _ _ _
        rw [hsucc, stepperStep]
        cases choose (stepperRun a b choose ω₁ η₀ n).1 with
        | none => exact ih
        | some w =>
          simp only [toppleOne_snd, Pi.add_apply]
          exact ih.trans (Nat.le_add_right _ _)
    have := hle r k hrk
    rwa [h1] at this
  have hstep : ∀ r ≤ k, stepperRun a b choose ω₂ η₀ r = stepperRun a b choose ω₁ η₀ r := by
    intro r hrk
    induction r with
    | zero => rfl
    | succ r ih =>
      have heq_r := ih (Nat.le_of_succ_le hrk)
      have hs2 : stepperRun a b choose ω₂ η₀ (r + 1) =
          stepperStep a b choose ω₂ (stepperRun a b choose ω₂ η₀ r) :=
        Function.iterate_succ_apply' _ _ _
      have hs1 : stepperRun a b choose ω₁ η₀ (r + 1) =
          stepperStep a b choose ω₁ (stepperRun a b choose ω₁ η₀ r) :=
        Function.iterate_succ_apply' _ _ _
      rw [hs2, hs1, heq_r, stepperStep, stepperStep]
      cases hc : choose (stepperRun a b choose ω₁ η₀ r).1 with
      | none => rfl
      | some v =>
        have hlt : (stepperRun a b choose ω₁ η₀ r).2 v < u' v := by
          have hsucc := hmono (r + 1) hrk v
          rw [hs1, stepperStep, hc] at hsucc
          simp only [toppleOne_snd, Pi.add_apply, Pi.single_eq_same] at hsucc
          exact Nat.lt_of_succ_le hsucc
        have hω : ω₂ (v, (stepperRun a b choose ω₁ η₀ r).2 v) =
            ω₁ (v, (stepperRun a b choose ω₁ η₀ r).2 v) :=
          (congrFun hdom ⟨(v, (stepperRun a b choose ω₁ η₀ r).2 v), hlt⟩).symm
        simp [toppleOne_def, hω]
  rw [hstep k le_rfl, h1]

/-- Any deterministic legal selector `choose` terminates almost surely under `stackMeasure a b`. -/
theorem ae_stabilizes_stepper (a b : ℤ) (hab : a ≤ b)
    (choose : Config a b → Option (IntervalSite a b))
    (hchoose : ∀ η v, choose η = some v → IsUnstableAt η v)
    (η₀ : Config a b) :
    ∀ᵐ ω ∂(stackMeasure a b), ∃ N : ℕ, choose (stepperRun a b choose ω η₀ N).1 = none := by
  classical
  let L : ℕ := maxLyapunovPot a b η₀ + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  let GoodBox : Set (StackSpace a b) :=
    {ω | ∀ (v : IntervalSite a b) (r : ℕ), r < L → ω (v, r) = .right}
  let idx : Finset (IntervalSite a b × ℕ) := Finset.univ ×ˢ Finset.range L
  have hGood_eq : GoodBox = idx.restrict ⁻¹' (Set.univ.pi (fun _ : idx ↦ {.right})) := by
    ext ω; simp [GoodBox, idx, Finset.restrict]
  have hGood_meas : MeasurableSet GoodBox := by
    rw [hGood_eq]
    exact (Measurable.of_eval fun p ↦ measurable_pi_apply p.1)
      (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)
  let K : ℕ := Fintype.card (IntervalSite a b)
  have hGood_prob : stackMeasure a b GoodBox = (1 / 3 : ℝ≥0∞) ^ (K * L) := by
    have hcard : idx.card = K * L := by
      rw [Finset.card_product, Finset.card_univ, Finset.card_range]
    have hmap : (stackMeasure a b).map idx.restrict =
        Measure.pi (fun _ : idx ↦ topplingDirMeasure) := by
      dsimp [stackMeasure]
      exact Measure.infinitePi_map_restrict (fun _ : IntervalSite a b × ℕ ↦ topplingDirMeasure)
    rw [hGood_eq, ← Measure.map_apply (Measurable.of_eval fun p ↦ measurable_pi_apply p.1)
      (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete), hmap, Measure.pi_pi]
    simp [hcard]
  have hGood_stab : ∀ (ω' : StackSpace a b) (η' : Config a b),
      ω' ∈ GoodBox → (∀ w, min (η₀ w) 0 ≤ η' w) → lyapunovPot a b η₀ η' < L →
        choose (stepperRun a b choose ω' η' L).1 = none := by
    intro ω' η' hω' hlow' hpot'
    by_contra hne
    have hdec : ∀ r ≤ L, lyapunovPot a b η₀ (stepperRun a b choose ω' η' r).1 + r ≤
        lyapunovPot a b η₀ η' := by
      intro r hr
      induction r with
      | zero => simp [stepperRun]
      | succ r ih =>
        have hr_le : r ≤ L := Nat.le_of_succ_le hr
        have hne_r : choose (stepperRun a b choose ω' η' r).1 ≠ none := fun hnone ↦
          hne (stepperRun_eq_of_none ω' η' hnone hr_le ▸ hnone)
        obtain ⟨v, hv_eq⟩ := Option.ne_none_iff_exists'.mp hne_r
        obtain ⟨α, hlenα, hlegα, heqα⟩ := exists_isLegalFrom_stepperRun hchoose ω' η' r
        have hlow_r : ∀ w, min (η₀ w) 0 ≤ (stepperRun a b choose ω' η' r).1 w := by
          intro w
          rw [heqα]
          exact (le_min (hlow' w) (min_le_right _ _)).trans (min_zero_le_runFrom ω' η' hlegα w)
        have hodom_r : (stepperRun a b choose ω' η' r).2 v < L := by
          have h1 : (stepperRun a b choose ω' η' r).2 v = α.count v := by
            rw [heqα, runFrom_snd]; simp
          have h2 : α.count v ≤ α.length := List.count_le_length
          omega
        have hdir : ω' (v, (stepperRun a b choose ω' η' r).2 v) = .right := hω' v _ hodom_r
        have hlt := lyapunovPot_lt_of_right hab η₀ (stepperRun a b choose ω' η' r).1
          hlow_r (hchoose _ _ hv_eq)
        rw [stepperRun, Function.iterate_succ_apply', ← stepperRun, stepperStep, hv_eq,
          toppleOne_fst, hdir]
        have := ih hr_le
        omega
    have := hdec L le_rfl
    omega
  have hmeas_run : ∀ k (t : Set (Config a b × Odom a b)),
      MeasurableSet ((fun ω : StackSpace a b ↦ stepperRun a b choose ω η₀ k) ⁻¹' t) := by
    intro k
    induction k with
    | zero =>
      intro t
      by_cases h0 : (η₀, 0) ∈ t
      · have : (fun ω : StackSpace a b ↦ stepperRun a b choose ω η₀ 0) ⁻¹' t = Set.univ := by
          ext ω; simp [stepperRun, h0]
        rw [this]; exact MeasurableSet.univ
      · have : (fun ω : StackSpace a b ↦ stepperRun a b choose ω η₀ 0) ⁻¹' t = ∅ := by
          ext ω; simp [stepperRun, h0]
        rw [this]; exact MeasurableSet.empty
    | succ k ih =>
      intro t
      have heq : (fun ω : StackSpace a b ↦ stepperRun a b choose ω η₀ (k + 1)) ⁻¹' t =
          ⋃ (st : Config a b × Odom a b),
            ((fun ω : StackSpace a b ↦ stepperRun a b choose ω η₀ k) ⁻¹' ({st} : Set _)) ∩
              {ω : StackSpace a b | stepperStep a b choose ω st ∈ t} := by
        ext ω; simp [stepperRun, Function.iterate_succ_apply']
      rw [heq]
      refine MeasurableSet.iUnion fun st ↦ (ih ({st} : Set _)).inter ?_
      dsimp [stepperStep]
      cases choose st.1 with
      | none =>
        by_cases hst : st ∈ t <;> simp [hst]
      | some v =>
        have hpre_v : {ω : StackSpace a b | toppleOne a b ω st v ∈ t} =
            (fun ω : StackSpace a b ↦ ω (v, st.2 v)) ⁻¹'
              {d : TopplingDir | (st.1 + d.vec a b v, st.2 + Pi.single v 1) ∈ t} := rfl
        dsimp only [stepperStep]
        rw [hpre_v]
        exact (measurable_pi_apply (v, st.2 v)) MeasurableSet.of_discrete
  let E : ℕ → Set (StackSpace a b) :=
    fun m ↦ {ω | choose (stepperRun a b choose ω η₀ (m * L)).1 ≠ none}
  have hE_meas : ∀ m, MeasurableSet (E m) := fun m ↦
    hmeas_run (m * L) {st | choose st.1 ≠ none}
  let Active : Set (Config a b × Odom a b) :=
    {st | choose st.1 ≠ none ∧ (∀ w, min (η₀ w) 0 ≤ st.1 w) ∧ lyapunovPot a b η₀ st.1 < L}
  have hEm_eq : ∀ m, E m = ⋃ st ∈ Active,
      (fun ω : StackSpace a b ↦ stepperRun a b choose ω η₀ (m * L)) ⁻¹' ({st} : Set _) := by
    intro m
    ext ω
    simp only [E, Active, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro hne
      obtain ⟨α, _, hlegα, heqα⟩ := exists_isLegalFrom_stepperRun hchoose ω η₀ (m * L)
      refine ⟨stepperRun a b choose ω η₀ (m * L), ⟨hne, ?_, ?_⟩, rfl⟩
      · intro w; rw [heqα]; exact min_zero_le_runFrom ω η₀ hlegα w
      · rw [heqα]
        exact (lyapunovPot_le_max hab ω η₀ hlegα).trans_lt (Nat.lt_succ_self _)
    · rintro ⟨st, ⟨hne, _, _⟩, rfl⟩
      exact hne
  have hstep_decay : ∀ m, stackMeasure a b (E (m + 1)) ≤
      (1 - (1 / 3 : ℝ≥0∞) ^ (K * L)) * stackMeasure a b (E m) := by
    intro m
    let F : Config a b × Odom a b → Set (StackSpace a b) :=
      fun st ↦ (fun ω : StackSpace a b ↦ stepperRun a b choose ω η₀ (m * L)) ⁻¹' ({st} : Set _)
    have hE1_sub : E (m + 1) ⊆ ⋃ st ∈ Active, F st ∩ (shiftStack st.2) ⁻¹' GoodBoxᶜ := by
      intro ω hω
      have hne_succ : choose (stepperRun a b choose ω η₀ ((m + 1) * L)).1 ≠ none := hω
      have hne_m : choose (stepperRun a b choose ω η₀ (m * L)).1 ≠ none := fun hnone ↦
        hne_succ (stepperRun_eq_of_none ω η₀ hnone (Nat.mul_le_mul_right L (Nat.le_succ m)) ▸ hnone)
      have hmem_m : ω ∈ E m := hne_m
      rw [hEm_eq m] at hmem_m
      rcases Set.mem_iUnion₂.mp hmem_m with ⟨st, hst_act, hωF⟩
      refine Set.mem_iUnion₂.mpr ⟨st, hst_act, hωF, ?_⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff]
      intro hgood
      have hst_eq : stepperRun a b choose ω η₀ (m * L) = st := hωF
      have hiter : stepperRun a b choose ω η₀ ((m + 1) * L) =
          (stepperStep a b choose ω)^[L] st := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, stepperRun, Function.iterate_add_apply,
          ← stepperRun, hst_eq]
      rw [hiter, iterate_stepperStep_eq_shiftStack] at hne_succ
      exact hne_succ (hGood_stab (shiftStack st.2 ω) st.1 hgood hst_act.2.1 hst_act.2.2)
    have hterm_meas : ∀ st : Config a b × Odom a b,
        stackMeasure a b (F st ∩ (shiftStack st.2) ⁻¹' GoodBoxᶜ) =
          (1 - (1 / 3 : ℝ≥0∞) ^ (K * L)) * stackMeasure a b (F st) := by
      intro st
      let I := {p : IntervalSite a b × ℕ | p.2 < st.2 p.1}
      let proj : StackSpace a b → (I → TopplingDir) := (I : Set _).domRestrict
      let S_img : Set (I → TopplingDir) := {y | ∃ ω, proj ω = y ∧ ω ∈ F st}
      have hF_pre : F st = proj ⁻¹' S_img := by
        ext ω
        simp only [F, S_img, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ⟨ω, rfl, h⟩, ?_⟩
        rintro ⟨ω₀, hproj, hω₀⟩
        exact stepperRun_eq_of_domRestrict_eq a b choose η₀ (m * L) hω₀ hproj
      have hS_meas : MeasurableSet S_img := by
        have hfin : Finite I := by
          let M : ℕ := Finset.univ.sup st.2 + 1
          have hsub : (I : Set (IntervalSite a b × ℕ)) ⊆
              ((Finset.univ ×ˢ Finset.range M : Finset (IntervalSite a b × ℕ)) : Set _) := by
            rintro ⟨v, i⟩ hi
            simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod,
              Set.mem_univ, Set.mem_Iio, true_and]
            have hle : st.2 v ≤ Finset.univ.sup st.2 := Finset.le_sup (Finset.mem_univ v)
            have hilt : i < st.2 v := hi
            omega
          exact Finite.Set.subset _ hsub
        exact MeasurableSet.of_discrete
      have hindep : IndepFun proj (shiftStack st.2) (stackMeasure a b) :=
        indepFun_domRestrict_shiftStack a b st.2
      rw [hF_pre, hindep.measure_inter_preimage_eq_mul S_img GoodBoxᶜ hS_meas hGood_meas.compl,
        ← Measure.map_apply (measurable_shiftStack st.2) hGood_meas.compl, map_shiftStack,
        prob_compl_eq_one_sub hGood_meas, hGood_prob, mul_comm]
    have hdisj : (Active : Set _).PairwiseDisjoint F := by
      intro st₁ _ st₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.symm.trans h2)
    have hdisj' : (Active : Set _).PairwiseDisjoint
        (fun st ↦ F st ∩ (shiftStack st.2) ⁻¹' GoodBoxᶜ) :=
      hdisj.mono fun _ ↦ Set.inter_subset_left
    have hF_meas : ∀ st, MeasurableSet (F st) := fun st ↦ hmeas_run (m * L) ({st} : Set _)
    have hF'_meas : ∀ st, MeasurableSet (F st ∩ (shiftStack st.2) ⁻¹' GoodBoxᶜ) := fun st ↦
      (hF_meas st).inter ((measurable_shiftStack st.2) hGood_meas.compl)
    calc
      stackMeasure a b (E (m + 1))
          ≤ stackMeasure a b (⋃ st ∈ Active, F st ∩ (shiftStack st.2) ⁻¹' GoodBoxᶜ) :=
            measure_mono hE1_sub
      _ = ∑' st : Active, stackMeasure a b (F st.1 ∩ (shiftStack st.1.2) ⁻¹' GoodBoxᶜ) :=
            measure_biUnion (Set.to_countable Active) hdisj' (fun st _ ↦ hF'_meas st)
      _ = ∑' st : Active, (1 - (1 / 3 : ℝ≥0∞) ^ (K * L)) * stackMeasure a b (F st.1) := by
            refine tsum_congr fun st ↦ hterm_meas st.1
      _ = (1 - (1 / 3 : ℝ≥0∞) ^ (K * L)) * ∑' st : Active, stackMeasure a b (F st.1) :=
            ENNReal.tsum_mul_left
      _ = (1 - (1 / 3 : ℝ≥0∞) ^ (K * L)) * stackMeasure a b (E m) := by
            rw [← measure_biUnion (Set.to_countable Active) hdisj
              (fun st _ ↦ hF_meas st), ← hEm_eq m]
  let q : ℝ≥0∞ := 1 - (1 / 3 : ℝ≥0∞) ^ (K * L)
  have hq_lt : q < 1 := by
    have hpos : (0 : ℝ≥0∞) < (1 / 3 : ℝ≥0∞) ^ (K * L) :=
      ENNReal.pow_pos (by norm_num) _
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have hE_bound : ∀ m, stackMeasure a b (E m) ≤ q ^ m := by
    intro m
    induction m with
    | zero =>
      calc
        stackMeasure a b (E 0) ≤ stackMeasure a b Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ = q ^ 0 := (pow_zero q).symm
    | succ m ih =>
      calc
        stackMeasure a b (E (m + 1)) ≤ q * stackMeasure a b (E m) := hstep_decay m
        _ ≤ q * q ^ m := mul_le_mul_right ih q
        _ = q ^ (m + 1) := (pow_succ' q m).symm
  have hE_anti : Antitone E := by
    intro m n hmn ω hω
    exact fun hnone ↦ hω (stepperRun_eq_of_none ω η₀ hnone (Nat.mul_le_mul_right L hmn) ▸ hnone)
  have hInter_zero : stackMeasure a b (⋂ m, E m) = 0 := by
    have htend1 :
        Tendsto (fun m ↦ stackMeasure a b (E m)) atTop (𝓝 (stackMeasure a b (⋂ m, E m))) :=
      tendsto_measure_iInter_atTop (fun m ↦ (hE_meas m).nullMeasurableSet) hE_anti
        ⟨0, measure_ne_top _ _⟩
    have htend2 : Tendsto (fun m ↦ q ^ m) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt
    exact le_antisymm (le_of_tendsto_of_tendsto' htend1 htend2 hE_bound) bot_le
  rw [ae_iff]
  have hcompl_eq :
      {ω : StackSpace a b | ¬ ∃ N : ℕ, choose (stepperRun a b choose ω η₀ N).1 = none} =
        ⋂ m, E m := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_exists, Set.mem_iInter, E, ne_eq]
    exact ⟨fun h m ↦ h (m * L), fun h N hnone ↦
      h N (stepperRun_eq_of_none ω η₀ hnone (Nat.le_mul_of_pos_right N hL_pos) ▸ hnone)⟩
  rw [hcompl_eq, hInter_zero]

/-- Deterministic smallest-unstable-vertex stabilization terminates almost surely under
`stackMeasure a b`. -/
theorem ae_stabilizes_detRun (a b : ℤ) (hab : a ≤ b) (η₀ : Config a b) :
    ∀ᵐ ω ∂(stackMeasure a b), ∃ N : ℕ, IsStable (detRun a b ω η₀ N).1 := by
  classical
  let detChoose : Config a b → Option (IntervalSite a b) :=
    fun η ↦ if hU : (unstableSites η).Nonempty then some ((unstableSites η).min' hU) else none
  have hchoose : ∀ η v, detChoose η = some v → IsUnstableAt η v := by
    intro η v hv
    dsimp [detChoose] at hv
    split_ifs at hv with hU
    injection hv with hv'
    subst hv'
    exact mem_unstableSites_iff.mp (Finset.min'_mem _ hU)
  have hrun : ∀ ω n, stepperRun a b detChoose ω η₀ n = detRun a b ω η₀ n := by
    intro ω n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [stepperRun, Function.iterate_succ_apply', ← stepperRun, ih, detRun_succ,
        stepperStep, detStep_def]
      dsimp [detChoose]
      split_ifs <;> rfl
  filter_upwards [ae_stabilizes_stepper a b hab detChoose hchoose η₀] with ω ⟨N, hN⟩
  refine ⟨N, ?_⟩
  rw [← hrun ω N]
  dsimp [detChoose] at hN
  split_ifs at hN with hU
  rw [isStable_iff_unstableSites_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  exact hU

/-- **Lemma 2.1 (`lemma:stabilization-well-defined`)**: For every initial sandpile configuration
`η₀ : [[a, b]] → ℤ`, the stochastic stabilization process terminates at a stable configuration
in finitely many steps almost surely. -/
theorem lemma_stabilization_well_defined (a b : ℤ) (hab : a ≤ b) (η₀ : Config a b) :
    ∀ᵐ ω ∂(stabMeasure a b), ∃ N : ℕ, IsStable (stabSeq a b η₀ N ω).1 := by
  have hfst : QuasiMeasurePreserving (Prod.fst : StabOmega a b → StackSpace a b)
      (stabMeasure a b) (stackMeasure a b) :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [hfst.ae (ae_stabilizes_detRun a b hab η₀)] with ω ⟨N, hN⟩
  refine ⟨N, ?_⟩
  rw [stabSeq_eq_detRun_of_isStable a b η₀ ω N hN]
  exact hN

end AlmostSureStabilization

/-! ### 4. Stabilized Configuration `η^∘` and Odometer -/

section StabilizedOutcome

/-- The stabilized `(configuration, odometer)` pair `(η^∘, u^∘)` on instruction stack `ω`
(defined via the minimal stabilizing step of `detRun`, defaulting to `(η₀, 0)` on the null set
where stabilization does not terminate). -/
noncomputable def stabilizeState (a b : ℤ) (η₀ : Config a b) (ω : StackSpace a b) :
    Config a b × Odom a b := by
  classical
  exact if h : ∃ N : ℕ, IsStable (detRun a b ω η₀ N).1 then
    detRun a b ω η₀ (Nat.find h)
  else
    (η₀, 0)

/-- The stabilized sandpile configuration `η^∘` on instruction stack `ω`. -/
noncomputable def stabilizeConfig (a b : ℤ) (η₀ : Config a b) (ω : StackSpace a b) : Config a b :=
  (stabilizeState a b η₀ ω).1

theorem stabilizeConfig_def (a b : ℤ) (η₀ : Config a b) (ω : StackSpace a b) :
    stabilizeConfig a b η₀ ω = (stabilizeState a b η₀ ω).1 := rfl

/-- The final odometer `u^∘` upon stabilization on instruction stack `ω`. -/
noncomputable def stabilizeOdom (a b : ℤ) (η₀ : Config a b) (ω : StackSpace a b) : Odom a b :=
  (stabilizeState a b η₀ ω).2

theorem stabilizeOdom_def (a b : ℤ) (η₀ : Config a b) (ω : StackSpace a b) :
    stabilizeOdom a b η₀ ω = (stabilizeState a b η₀ ω).2 := rfl

/-- Whenever `detRun` is stable at some step `N`, `stabilizeState` equals `detRun a b ω η₀ N`. -/
theorem stabilizeState_eq_detRun_of_isStable {a b : ℤ} {η₀ : Config a b} {ω : StackSpace a b}
    {N : ℕ} (hN : IsStable (detRun a b ω η₀ N).1) :
    stabilizeState a b η₀ ω = detRun a b ω η₀ N := by
  classical
  have hex : ∃ n : ℕ, IsStable (detRun a b ω η₀ n).1 := ⟨N, hN⟩
  simp only [stabilizeState, hex, ↓reduceDIte]
  exact (detRun_eq_of_isStable_of_le a b ω η₀ (Nat.find_spec hex) (Nat.find_min' hex hN)).symm

/-- If `(stabilizeState a b η₀ ω).1` is stable, then `detRun` reaches a stable state at some step
`N` equal to `stabilizeState a b η₀ ω`. -/
theorem exists_detRun_eq_stabilizeState_of_isStable {a b : ℤ} {η₀ : Config a b}
    {ω : StackSpace a b} (hstab : IsStable (stabilizeState a b η₀ ω).1) :
    ∃ N : ℕ, IsStable (detRun a b ω η₀ N).1 ∧ detRun a b ω η₀ N = stabilizeState a b η₀ ω := by
  classical
  have hex : ∃ N : ℕ, IsStable (detRun a b ω η₀ N).1 := by
    by_contra h0
    have hEq : stabilizeState a b η₀ ω = (η₀, 0) := by
      simp only [stabilizeState, h0, ↓reduceDIte]
    rw [hEq] at hstab
    exact h0 ⟨0, hstab⟩
  exact ⟨Nat.find hex, Nat.find_spec hex,
    (stabilizeState_eq_detRun_of_isStable (Nat.find_spec hex)).symm⟩

/-- Whenever `detRun` is stable at some step `N`, `stabilizeConfig` is stable. -/
theorem isStable_stabilizeConfig_of_isStable {a b : ℤ} {η₀ : Config a b} {ω : StackSpace a b}
    {N : ℕ} (hN : IsStable (detRun a b ω η₀ N).1) :
    IsStable (stabilizeConfig a b η₀ ω) := by
  rw [stabilizeConfig, stabilizeState_eq_detRun_of_isStable hN]
  exact hN

/-- Almost surely under `stackMeasure a b`, `stabilizeConfig a b η₀ ω` is stable. -/
theorem ae_isStable_stabilizeConfig (a b : ℤ) (hab : a ≤ b) (η₀ : Config a b) :
    ∀ᵐ ω ∂(stackMeasure a b), IsStable (stabilizeConfig a b η₀ ω) := by
  filter_upwards [ae_stabilizes_detRun a b hab η₀] with ω ⟨_, hN⟩
  exact isStable_stabilizeConfig_of_isStable hN

/-- If `η₀` is already stable, `stabilizeState` immediately returns `(η₀, 0)`. -/
theorem stabilizeState_of_isStable {a b : ℤ} {η₀ : Config a b} (hη₀ : IsStable η₀)
    (ω : StackSpace a b) :
    stabilizeState a b η₀ ω = (η₀, 0) :=
  stabilizeState_eq_detRun_of_isStable (N := 0) hη₀

/-- Any legal stabilizing word `α` from `(η₀, 0)` on `ω` yields `stabilizeState a b η₀ ω`. -/
theorem stabilizeState_eq_runFrom_of_isStabilizingFrom {a b : ℤ} {η₀ : Config a b}
    {ω : StackSpace a b} {α : List (IntervalSite a b)}
    (hα : IsStabilizingFrom a b ω (η₀, 0) α) :
    stabilizeState a b η₀ ω = runFrom a b ω (η₀, 0) α := by
  have hN : IsStable (detRun a b ω η₀ α.length).1 := by
    obtain ⟨β, hlenβ, hlegβ, heqβ⟩ := exists_isLegalFrom_detRun_length_le a b ω η₀ α.length
    by_contra hunst
    have hcount_le : ∀ x, β.count x ≤ α.count x :=
      wordOdom_le_of_isLegalFrom_of_isStabilizingFrom ω (η₀, 0) hlegβ hα
    have hsumβ := sum_count_eq_length β
    have hsumα := sum_count_eq_length α
    have hlt_len : β.length < α.length := by
      by_contra hge
      have hlen_eq : β.length = α.length := le_antisymm hlenβ (not_lt.mp hge)
      have hsum_eq : ∑ x : IntervalSite a b, β.count x = ∑ x : IntervalSite a b, α.count x := by
        omega
      have hcount_eq : ∀ x, β.count x = α.count x := fun x ↦
        (Finset.sum_eq_sum_iff_of_le (fun y _ ↦ hcount_le y)).mp hsum_eq x (Finset.mem_univ x)
      exact hunst (heqβ ▸ runFrom_eq_of_count_eq ω (η₀, 0) hcount_eq ▸ hα.2)
    have hstable_before : IsStable (detRun a b ω η₀ β.length).1 := by
      by_contra hunstβ
      have hlen_exact : ∀ k ≤ α.length, ¬ IsStable (detRun a b ω η₀ k).1 →
          ∃ γ : List (IntervalSite a b),
            γ.length = k ∧ IsLegalFrom a b ω (η₀, 0) γ ∧
              detRun a b ω η₀ k = runFrom a b ω (η₀, 0) γ := by
        intro k hk_le hk
        induction k with
        | zero => exact ⟨[], rfl, trivial, rfl⟩
        | succ k ih =>
          have hk' : ¬ IsStable (detRun a b ω η₀ k).1 := fun hst ↦
            hk (detRun_eq_of_isStable_of_le a b ω η₀ hst (Nat.le_succ k) ▸ hst)
          obtain ⟨γ, hlenγ, hlegγ, heqγ⟩ := ih (Nat.le_of_succ_le hk_le) hk'
          rw [detRun_succ, heqγ, detStep_def]
          have hU : (unstableSites (runFrom a b ω (η₀, 0) γ).1).Nonempty := by
            rw [← not_isStable_iff_unstableSites_nonempty, ← heqγ]; exact hk'
          simp only [hU, ↓reduceDIte]
          set v := (unstableSites (runFrom a b ω (η₀, 0) γ).1).min' hU
          have hv : IsUnstableAt (runFrom a b ω (η₀, 0) γ).1 v :=
            mem_unstableSites_iff.mp (Finset.min'_mem _ hU)
          refine ⟨γ ++ [v], by simp [hlenγ],
            (isLegalFrom_append a b ω (η₀, 0) γ [v]).mpr ⟨hlegγ, ⟨hv, trivial⟩⟩, ?_⟩
          rw [runFrom_append]; rfl
      obtain ⟨γ, hlenγ, hlegγ, heqγ⟩ := hlen_exact α.length le_rfl hunst
      have hcount_le' : ∀ x, γ.count x ≤ α.count x :=
        wordOdom_le_of_isLegalFrom_of_isStabilizingFrom ω (η₀, 0) hlegγ hα
      have hsumγ := sum_count_eq_length γ
      have hsum_eq' : ∑ x : IntervalSite a b, γ.count x = ∑ x : IntervalSite a b, α.count x := by
        omega
      have hcount_eq' : ∀ x, γ.count x = α.count x := fun x ↦
        (Finset.sum_eq_sum_iff_of_le (fun y _ ↦ hcount_le' y)).mp hsum_eq' x (Finset.mem_univ x)
      exact hunst (heqγ ▸ runFrom_eq_of_count_eq ω (η₀, 0) hcount_eq' ▸ hα.2)
    have hstab_at_len := detRun_eq_of_isStable_of_le a b ω η₀ hstable_before hlenβ
    have hstab_alpha : IsStable (detRun a b ω η₀ α.length).1 := by
      rwa [hstab_at_len]
    exact hunst hstab_alpha
  have h1 := stabilizeState_eq_detRun_of_isStable hN
  obtain ⟨β, hlegβ, heqβ⟩ := exists_isLegalFrom_detRun a b ω η₀ α.length
  have hstabβ : IsStabilizingFrom a b ω (η₀, 0) β := ⟨hlegβ, heqβ ▸ hN⟩
  exact h1.trans (heqβ.trans (runFrom_eq_of_isStabilizingFrom ω (η₀, 0) hstabβ hα))

/-- Any legal stabilizing word `α` from `(η₀, 0)` yields `stabilizeConfig a b η₀ ω`. -/
theorem stabilizeConfig_eq_of_isStabilizingFrom {a b : ℤ} {η₀ : Config a b}
    {ω : StackSpace a b} {α : List (IntervalSite a b)}
    (hα : IsStabilizingFrom a b ω (η₀, 0) α) :
    stabilizeConfig a b η₀ ω = (runFrom a b ω (η₀, 0) α).1 :=
  congrArg Prod.fst (stabilizeState_eq_runFrom_of_isStabilizingFrom hα)

/-- Any legal stabilizing word `α` from `(η₀, 0)` yields `stabilizeOdom a b η₀ ω`. -/
theorem stabilizeOdom_eq_of_isStabilizingFrom {a b : ℤ} {η₀ : Config a b}
    {ω : StackSpace a b} {α : List (IntervalSite a b)}
    (hα : IsStabilizingFrom a b ω (η₀, 0) α) :
    stabilizeOdom a b η₀ ω = (runFrom a b ω (η₀, 0) α).2 :=
  congrArg Prod.snd (stabilizeState_eq_runFrom_of_isStabilizingFrom hα)

/-- Almost surely under `stabMeasure a b`, the stochastic stabilization process `stabSeq`
converges in finitely many steps to `(stabilizeConfig a b η₀ ω.1, stabilizeOdom a b η₀ ω.1)`. -/
theorem ae_eventually_stabSeq_eq_stabilizeState (a b : ℤ) (hab : a ≤ b) (η₀ : Config a b) :
    ∀ᵐ ω ∂(stabMeasure a b), ∃ N : ℕ, ∀ n ≥ N,
      stabSeq a b η₀ n ω = stabilizeState a b η₀ ω.1 := by
  have hfst : QuasiMeasurePreserving (Prod.fst : StabOmega a b → StackSpace a b)
      (stabMeasure a b) (stackMeasure a b) :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [hfst.ae (ae_stabilizes_detRun a b hab η₀)] with ω ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNn : IsStable (detRun a b ω.1 η₀ n).1 :=
    detRun_eq_of_isStable_of_le a b ω.1 η₀ hN hn ▸ hN
  rw [stabSeq_eq_detRun_of_isStable a b η₀ ω n hNn, stabilizeState_eq_detRun_of_isStable hNn]

/-- `stabilizeState` is measurable on `StackSpace a b`. -/
theorem measurable_stabilizeState (a b : ℤ) (η₀ : Config a b) :
    Measurable (stabilizeState a b η₀) := by
  classical
  have hmeas_det : ∀ n (t : Set (Config a b × Odom a b)),
      MeasurableSet ((fun ω : StackSpace a b ↦ detRun a b ω η₀ n) ⁻¹' t) := by
    intro n
    induction n with
    | zero =>
      intro t
      by_cases h0 : (η₀, 0) ∈ t
      · have : (fun ω : StackSpace a b ↦ detRun a b ω η₀ 0) ⁻¹' t = Set.univ := by
          ext ω; simp [detRun_zero, h0]
        rw [this]; exact MeasurableSet.univ
      · have : (fun ω : StackSpace a b ↦ detRun a b ω η₀ 0) ⁻¹' t = ∅ := by
          ext ω; simp [detRun_zero, h0]
        rw [this]; exact MeasurableSet.empty
    | succ n ih =>
      intro t
      have heq : (fun ω : StackSpace a b ↦ detRun a b ω η₀ (n + 1)) ⁻¹' t =
          ⋃ (st : Config a b × Odom a b),
            ((fun ω : StackSpace a b ↦ detRun a b ω η₀ n) ⁻¹' ({st} : Set _)) ∩
              {ω : StackSpace a b | detStep a b ω st ∈ t} := by
        ext ω; simp [detRun_succ]
      rw [heq]
      refine MeasurableSet.iUnion fun st ↦ (ih ({st} : Set _)).inter ?_
      simp_rw [detStep_def]
      split_ifs with hU
      · set v := (unstableSites st.1).min' hU
        have hpre_v : {ω : StackSpace a b | toppleOne a b ω st v ∈ t} =
            (fun ω : StackSpace a b ↦ ω (v, st.2 v)) ⁻¹'
              {d : TopplingDir | (st.1 + d.vec a b v, st.2 + Pi.single v 1) ∈ t} := rfl
        rw [hpre_v]
        exact (measurable_pi_apply (v, st.2 v)) MeasurableSet.of_discrete
      · by_cases hst : st ∈ t <;> simp [hst]
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun st _ ↦ ?_
  have hpre : (stabilizeState a b η₀) ⁻¹' ({st} : Set (Config a b × Odom a b)) =
      (⋃ N : ℕ, (fun ω : StackSpace a b ↦ detRun a b ω η₀ N) ⁻¹'
        ({p | IsStable p.1} ∩ ({st} : Set (Config a b × Odom a b)))) ∪
      ((⋂ N : ℕ, (fun ω : StackSpace a b ↦ detRun a b ω η₀ N) ⁻¹'
        {p | ¬ IsStable p.1}) ∩ {ω : StackSpace a b | (η₀, 0) = st}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hst
      by_cases hex : ∃ N : ℕ, IsStable (detRun a b ω η₀ N).1
      · left
        rcases hex with ⟨N, hN⟩
        exact ⟨N, ⟨hN, (stabilizeState_eq_detRun_of_isStable hN).symm.trans hst⟩⟩
      · right
        push Not at hex
        refine ⟨hex, ?_⟩
        simp only [stabilizeState, not_exists.mpr hex, ↓reduceDIte] at hst
        exact hst
    · rintro (⟨N, hN, hEq⟩ | ⟨hnot, hEq⟩)
      · rw [stabilizeState_eq_detRun_of_isStable hN, hEq]
      · simp only [stabilizeState, not_exists.mpr hnot, ↓reduceDIte]
        exact hEq
  rw [hpre]
  refine (MeasurableSet.iUnion fun N ↦ hmeas_det N _).union
    ((MeasurableSet.iInter fun N ↦ hmeas_det N _).inter ?_)
  by_cases hst0 : (η₀, 0) = st <;> simp [hst0]

/-- `stabilizeConfig` is measurable on `StackSpace a b`. -/
theorem measurable_stabilizeConfig (a b : ℤ) (η₀ : Config a b) :
    Measurable (stabilizeConfig a b η₀) :=
  measurable_fst.comp (measurable_stabilizeState a b η₀)

/-- `stabilizeOdom` is measurable on `StackSpace a b`. -/
theorem measurable_stabilizeOdom (a b : ℤ) (η₀ : Config a b) :
    Measurable (stabilizeOdom a b η₀) :=
  measurable_snd.comp (measurable_stabilizeState a b η₀)

end StabilizedOutcome

end Papers.arxiv_2603_16304
