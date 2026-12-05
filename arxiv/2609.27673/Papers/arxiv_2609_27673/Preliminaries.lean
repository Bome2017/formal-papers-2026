module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang, Lilu Zhao, "A converse to
   the Erdős-Fuchs theorem", arXiv:2609.27673v1, https://arxiv.org/abs/2609.27673v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Additive Representation Functions, Bounded Differences, and Paired Uniform Variables

This module formalizes the definitions of Section 1 and the preliminary results of Section 2 of
Quan-Hui Yang and Lilu Zhao, *A converse to the Erdős-Fuchs theorem* (`arXiv:2609.27673`):

1. **Additive representation functions**: `repCount` ($r_A(n)$) bridged to `Set.sumRepCount`, and
   `sumRepCountUpTo` ($R_A(N)$) with its pair-counting identity.
2. **Bounded differences inequality (`bounded_differences_inequality`)**: McDiarmid's tail bound for
   independent random variables, deduced from the heterogeneous bounded-differences inequality
   `HasBoundedDifferences.measureReal_abs_sub_integral_ge_le`.
3. **Paired uniform random variables (`pairedSeq`, `pairedVar`)**: construction of the canonical
   independent uniform `(0, 1)` sequence (`canonicalProbMeasure`, `canonicalU`) via
   `Measure.infinitePi`, and distribution of the paired variables `x_{2k} = 2k + U_k`,
   `x_{2k+1} = 2k + 2 - U_k`.
4. **Quarter-disk area and expectation (`pairSquareCount`, `quarterDisk`,
   `expectation_pairSquareCount_sub_le`)**: exact calculation `area(D_N) = π N / 4` and the
   expectation estimate `|𝔼 S(N) - π N / 4| ≤ 4` for all `N ≥ 0`.

## Main declarations

- `Papers.«arxiv-2609.27673».repCount`,
  `Papers.«arxiv-2609.27673».sumRepCountUpTo`,
  `Papers.«arxiv-2609.27673».sumRepCountUpTo_eq_ncard`,
  `Papers.«arxiv-2609.27673».sumRepCountUpTo_range_eq_ncard`
- `Papers.«arxiv-2609.27673».bounded_differences_inequality`
- `Papers.«arxiv-2609.27673».pairedSeq`, `Papers.«arxiv-2609.27673».pairedVar`,
  `Papers.«arxiv-2609.27673».clampUnitOpen`,
  `Papers.«arxiv-2609.27673».canonicalProbMeasure`, `Papers.«arxiv-2609.27673».canonicalU`
- `Papers.«arxiv-2609.27673».pairSquareCount`, `Papers.«arxiv-2609.27673».quarterDisk`,
  `Papers.«arxiv-2609.27673».quarterDisk_volume_real`,
  `Papers.«arxiv-2609.27673».expectation_pairSquareCount_sub_le`

## Source correspondence

- `\label{eq:RN}`: `sumRepCountUpTo`, `sumRepCountUpTo_eq_ncard`
- `\label{lem:BD}`: `bounded_differences_inequality`
- `\label{eq:SN}`: `pairSquareCount`
- `\label{lem:mean}`: `expectation_pairSquareCount_sub_le`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_27673

/-! ### 1. Additive Representation Functions -/

section RepFunctions

/-- Number of ordered pairs `(a, b) ∈ A × A` satisfying `a + b = n`. -/
noncomputable def repCount (A : Set ℕ) (n : ℕ) : ℕ :=
  Set.sumRepCount A A n

/-- Definitional unfolding of `repCount`. -/
theorem repCount_def (A : Set ℕ) (n : ℕ) :
    repCount A n = Set.sumRepCount A A n := rfl

/-- Cardinality presentation `repCount A n = #{(a, b) ∈ A × A | a + b = n}`. -/
theorem repCount_eq_ncard (A : Set ℕ) (n : ℕ) :
    repCount A n = {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}.ncard :=
  Set.sumRepCount_def A A n

/-- Cumulative representation function `R_A(N) = ∑_{n=0}^N r_A(n)`. -/
noncomputable def sumRepCountUpTo (A : Set ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), repCount A n

/-- Definitional unfolding of `sumRepCountUpTo`. -/
theorem sumRepCountUpTo_def (A : Set ℕ) (N : ℕ) :
    sumRepCountUpTo A N = ∑ n ∈ Finset.range (N + 1), repCount A n := rfl

/-- Equivalence between the cumulative sum `sumRepCountUpTo A N` and the pair count
`#{(a, b) ∈ A × A | a + b ≤ N}`. -/
theorem sumRepCountUpTo_eq_ncard (A : Set ℕ) (N : ℕ) :
    sumRepCountUpTo A N = {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 ≤ N}.ncard := by
  classical
  let FA : Finset ℕ := (Finset.Iic N).filter (· ∈ A)
  have hset : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 ≤ N} =
      (((FA ×ˢ FA).filter fun p ↦ p.1 + p.2 ≤ N) : Finset (ℕ × ℕ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      FA, Finset.mem_Iic]
    exact ⟨fun ⟨ha, hb, hab⟩ ↦ ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, hab⟩,
      fun ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab⟩ ↦ ⟨ha, hb, hab⟩⟩
  rw [hset, Set.ncard_coe_finset, sumRepCountUpTo_def]
  have hbij : ((FA ×ˢ FA).filter fun p ↦ p.1 + p.2 ≤ N).card =
      ∑ n ∈ Finset.range (N + 1), ((FA ×ˢ FA).filter fun p ↦ p.1 + p.2 = n).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun ⟨hab, hle⟩ ↦ ⟨a + b, Nat.lt_succ_of_le hle, hab, rfl⟩,
        fun ⟨n, hn, hab, heq⟩ ↦ ⟨hab, heq ▸ Nat.lt_succ_iff.mp hn⟩⟩
    · intro m _ n _ hmn
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hmn (hp1.2.symm.trans hp2.2)
  rw [hbij]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  rw [repCount_def, Set.sumRepCount_eq_card_filter]
  refine Finset.card_bij (fun a _ ↦ (a, n - a)) ?_ ?_ ?_
  · intro a ha
    simp only [FA, Finset.mem_filter, Finset.mem_range, Finset.mem_product,
      Finset.mem_Iic] at ha ⊢
    exact ⟨⟨⟨by omega, ha.2.1⟩, ⟨by omega, ha.2.2⟩⟩, by omega⟩
  · intro a₁ _ a₂ _ heq
    exact congrArg Prod.fst heq
  · rintro ⟨a, b⟩ hp
    simp only [FA, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
      Finset.mem_range] at hp ⊢
    exact ⟨a, ⟨by omega, hp.1.1.2, by rw [show n - a = b by omega]; exact hp.1.2.2⟩,
      Prod.ext rfl (by omega)⟩

/-- When `a : ℕ → ℕ` is strictly monotone, `R_{range a}(N)` equals the number of index pairs
`(i, j)` with `a i + a j ≤ N`. -/
theorem sumRepCountUpTo_range_eq_ncard {a : ℕ → ℕ} (ha : StrictMono a) (N : ℕ) :
    sumRepCountUpTo (Set.range a) N = {p : ℕ × ℕ | a p.1 + a p.2 ≤ N}.ncard := by
  rw [sumRepCountUpTo_eq_ncard]
  refine (Set.ncard_congr (fun p _ ↦ (a p.1, a p.2)) ?_ ?_ ?_).symm
  · rintro ⟨i, j⟩ hij
    exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hij⟩
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ _ _ heq
    exact Prod.ext (ha.injective (congrArg Prod.fst heq)) (ha.injective (congrArg Prod.snd heq))
  · rintro ⟨x, y⟩ ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hij⟩
    exact ⟨(i, j), hij, rfl⟩

end RepFunctions

/-! ### 2. Bounded Differences Inequality (McDiarmid) -/

section BoundedDifferences

/-- **Bounded differences inequality** (McDiarmid's concentration inequality) for an independent
family of random variables `V` on a probability space `(Ω, P)`. -/
theorem bounded_differences_inequality {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ι → Type*} [∀ j, MeasurableSpace (α j)]
    {V : (j : ι) → Ω → α j} (hVm : ∀ j, AEMeasurable (V j) P) (hVi : iIndepFun V P)
    {F : (∀ j, α j) → ℝ} (hFm : Measurable F) {c : ι → ℝ}
    (hbd : HasBoundedDifferences F c) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |F (fun j ↦ V j ω) - ∫ ω', F (fun j ↦ V j ω') ∂P|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ j, c j ^ 2) := by
  let μ : ∀ j, Measure (α j) := fun j ↦ P.map (V j)
  have hV_joint : AEMeasurable (fun ω j ↦ V j ω) P := aemeasurable_pi_iff.2 hVm
  have hmap : P.map (fun ω j ↦ V j ω) = Measure.pi μ :=
    hVi.map_fun_eq_pi_map hVm
  have hInt : ∫ ω', F (fun j ↦ V j ω') ∂P = ∫ y, F y ∂Measure.pi μ := by
    rw [← hmap]
    exact (integral_map hV_joint hFm.aestronglyMeasurable).symm
  have hsub : {ω | t < |F (fun j ↦ V j ω) - ∫ ω', F (fun j ↦ V j ω') ∂P|} ⊆
      {ω | t ≤ |F (fun j ↦ V j ω) - ∫ y, F y ∂Measure.pi μ|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [← hInt]
    exact hω.le
  have hmset : MeasurableSet {x : ∀ j, α j | t ≤ |F x - ∫ y, F y ∂Measure.pi μ|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hFm.sub measurable_const))
  calc
    P.real {ω | t < |F (fun j ↦ V j ω) - ∫ ω', F (fun j ↦ V j ω') ∂P|}
      ≤ P.real {ω | t ≤ |F (fun j ↦ V j ω) - ∫ y, F y ∂Measure.pi μ|} :=
        measureReal_mono hsub
    _ = (P.map (fun ω j ↦ V j ω)).real {x | t ≤ |F x - ∫ y, F y ∂Measure.pi μ|} := by
        rw [map_measureReal_apply_of_aemeasurable hV_joint hmset]
        rfl
    _ = (Measure.pi μ).real {x | t ≤ |F x - ∫ y, F y ∂Measure.pi μ|} := by rw [hmap]
    _ ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ j, c j ^ 2) :=
        hbd.measureReal_abs_sub_integral_ge_le μ hFm ht

end BoundedDifferences

/-! ### 3. Paired Variables and Canonical Independent Uniform Space -/

section PairedVariables

/-- Deterministic pairing map sending a sequence `u : ℕ → ℝ` to `x_{2k} = 2k + u_k` and
`x_{2k+1} = 2k + 2 - u_k`. -/
noncomputable def pairedSeq (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then (j : ℝ) + u (j / 2) else (j : ℝ) + 1 - u (j / 2)

/-- Definitional unfolding of `pairedSeq`. -/
theorem pairedSeq_def (u : ℕ → ℝ) (j : ℕ) :
    pairedSeq u j =
      if j % 2 = 0 then (j : ℝ) + u (j / 2) else (j : ℝ) + 1 - u (j / 2) := rfl

@[simp, grind =]
theorem pairedSeq_two_mul (u : ℕ → ℝ) (k : ℕ) :
    pairedSeq u (2 * k) = 2 * (k : ℝ) + u k := by
  simp [pairedSeq_def]

@[simp, grind =]
theorem pairedSeq_two_mul_add_one (u : ℕ → ℝ) (k : ℕ) :
    pairedSeq u (2 * k + 1) = 2 * (k : ℝ) + 2 - u k := by
  rw [pairedSeq_def]
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [hmod, ↓reduceIte, hdiv]
  push_cast
  ring

/-- Pair-sum identity `x_{2k} + x_{2k+1} = 4k + 2`. -/
theorem pairedSeq_pair_sum (u : ℕ → ℝ) (k : ℕ) :
    pairedSeq u (2 * k) + pairedSeq u (2 * k + 1) = 4 * (k : ℝ) + 2 := by
  rw [pairedSeq_two_mul, pairedSeq_two_mul_add_one]
  ring

/-- If `u (j / 2) ∈ (0, 1)`, then `pairedSeq u j ∈ (j, j + 1)`. -/
theorem pairedSeq_mem_Ioo {u : ℕ → ℝ} {j : ℕ} (hu : u (j / 2) ∈ Set.Ioo (0 : ℝ) 1) :
    pairedSeq u j ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1) := by
  rw [pairedSeq_def]
  split_ifs with h
  · exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Lower bound `j < pairedSeq u j` whenever `u (j / 2) ∈ (0, 1)`. -/
theorem lt_pairedSeq {u : ℕ → ℝ} {j : ℕ} (hu : u (j / 2) ∈ Set.Ioo (0 : ℝ) 1) :
    (j : ℝ) < pairedSeq u j :=
  (pairedSeq_mem_Ioo hu).1

/-- Random paired sequence `x_j(ω) = pairedSeq (fun k ↦ U k ω) j`. -/
noncomputable def pairedVar {Ω : Type*} (U : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  pairedSeq (fun k ↦ U k ω) j

/-- Definitional unfolding of `pairedVar`. -/
theorem pairedVar_def {Ω : Type*} (U : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :
    pairedVar U j ω = pairedSeq (fun k ↦ U k ω) j := rfl

@[simp, grind =]
theorem pairedVar_two_mul {Ω : Type*} (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    pairedVar U (2 * k) ω = 2 * (k : ℝ) + U k ω :=
  pairedSeq_two_mul _ k

@[simp, grind =]
theorem pairedVar_two_mul_add_one {Ω : Type*} (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    pairedVar U (2 * k + 1) ω = 2 * (k : ℝ) + 2 - U k ω :=
  pairedSeq_two_mul_add_one _ k

/-- Measurability of `pairedVar U j` when `U (j / 2)` is measurable. -/
theorem aemeasurable_pairedVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hU : ∀ k, AEMeasurable (U k) P) (j : ℕ) :
    AEMeasurable (pairedVar U j) P := by
  have heq : pairedVar U j =
      if j % 2 = 0 then fun ω ↦ (j : ℝ) + U (j / 2) ω
      else fun ω ↦ (j : ℝ) + 1 - U (j / 2) ω := by
    ext ω
    rw [pairedVar_def, pairedSeq_def]
    split_ifs <;> rfl
  rw [heq]
  split_ifs
  · exact aemeasurable_const.add (hU (j / 2))
  · exact (aemeasurable_const.add aemeasurable_const).sub (hU (j / 2))

/-- Clamping map from `ℝ` to `Set.Ioo (0 : ℝ) 1`, agreeing with the identity on `(0, 1)`. -/
noncomputable def clampUnitOpen (x : ℝ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨if x ∈ Set.Ioo (0 : ℝ) 1 then x else 1 / 2, by
    split_ifs with h
    · exact h
    · norm_num⟩

/-- Measurability of `clampUnitOpen`. -/
theorem measurable_clampUnitOpen : Measurable clampUnitOpen := by
  unfold clampUnitOpen
  exact (measurable_id.ite measurableSet_Ioo measurable_const).subtype_mk

/-- Evaluation of `(clampUnitOpen x : ℝ)` for `x ∈ (0, 1)`. -/
@[simp, grind =]
theorem coe_clampUnitOpen_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (clampUnitOpen x : ℝ) = x := by
  simp [clampUnitOpen, hx]

/-- Canonical uniform probability measure on the open unit interval subtype `Set.Ioo (0 : ℝ) 1`. -/
noncomputable def canonicalUnitOpenMeasure : Measure (Set.Ioo (0 : ℝ) 1) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).comap Subtype.val

/-- Definitional unfolding of `canonicalUnitOpenMeasure`. -/
theorem canonicalUnitOpenMeasure_def :
    canonicalUnitOpenMeasure = (volume.restrict (Set.Ioo (0 : ℝ) 1)).comap Subtype.val := rfl

private theorem measurableEmbedding_unitOpen :
    MeasurableEmbedding (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioo

/-- `canonicalUnitOpenMeasure` is a probability measure. -/
instance isProbabilityMeasure_canonicalUnitOpenMeasure :
    IsProbabilityMeasure canonicalUnitOpenMeasure := by
  constructor
  rw [canonicalUnitOpenMeasure_def, measurableEmbedding_unitOpen.comap_apply,
    Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo]
  norm_num

/-- Pushing `canonicalUnitOpenMeasure` to `ℝ` yields `uniformMeasure 0 1`. -/
theorem map_coe_canonicalUnitOpenMeasure :
    canonicalUnitOpenMeasure.map Subtype.val = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [canonicalUnitOpenMeasure_def, measurableEmbedding_unitOpen.map_comap,
    Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_self,
    TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one,
    inv_one, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

/-- Canonical product probability measure on `ℕ → Set.Ioo (0 : ℝ) 1`. -/
noncomputable def canonicalProbMeasure : Measure (ℕ → Set.Ioo (0 : ℝ) 1) :=
  Measure.infinitePi (fun _ : ℕ ↦ canonicalUnitOpenMeasure)

/-- Definitional unfolding of `canonicalProbMeasure`. -/
theorem canonicalProbMeasure_def :
    canonicalProbMeasure = Measure.infinitePi (fun _ : ℕ ↦ canonicalUnitOpenMeasure) := rfl

/-- `canonicalProbMeasure` is a probability measure. -/
instance isProbabilityMeasure_canonicalProbMeasure :
    IsProbabilityMeasure canonicalProbMeasure := by
  rw [canonicalProbMeasure_def]
  infer_instance

/-- Canonical coordinate random variable `U_k(ω) = (ω k : ℝ)` on `ℕ → Set.Ioo (0 : ℝ) 1`. -/
noncomputable def canonicalU (k : ℕ) (ω : ℕ → Set.Ioo (0 : ℝ) 1) : ℝ :=
  (ω k : ℝ)

/-- Definitional unfolding of `canonicalU`. -/
theorem canonicalU_def (k : ℕ) (ω : ℕ → Set.Ioo (0 : ℝ) 1) :
    canonicalU k ω = (ω k : ℝ) := rfl

/-- Every coordinate `canonicalU k ω` lies in `(0, 1)`. -/
theorem canonicalU_mem_Ioo (k : ℕ) (ω : ℕ → Set.Ioo (0 : ℝ) 1) :
    canonicalU k ω ∈ Set.Ioo (0 : ℝ) 1 :=
  (ω k).2

/-- The canonical coordinate variables `canonicalU` are mutually independent under
`canonicalProbMeasure`. -/
theorem iIndepFun_canonicalU : iIndepFun canonicalU canonicalProbMeasure := by
  rw [canonicalProbMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ canonicalUnitOpenMeasure)
    (X := fun _ u ↦ (u : ℝ)) (fun _ ↦ measurable_subtype_coe)

/-- Each canonical coordinate `canonicalU k` is uniformly distributed on `(0, 1)`. -/
theorem isUniform_canonicalU (k : ℕ) :
    pdf.IsUniform (canonicalU k) (Set.Ioo (0 : ℝ) 1) canonicalProbMeasure volume := by
  refine ⟨(measurable_subtype_coe.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
  have hcomp : canonicalU k = Subtype.val ∘ (fun ω : ℕ → Set.Ioo (0 : ℝ) 1 ↦ ω k) := rfl
  rw [hcomp, ← Measure.map_map measurable_subtype_coe (measurable_pi_apply k),
    canonicalProbMeasure_def, Measure.infinitePi_map_eval, map_coe_canonicalUnitOpenMeasure,
    TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond, Real.volume_Ioo]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm

end PairedVariables

/-! ### 4. Pair Square Count, Quarter Disk Area, and Expectation Estimate -/

section MeanEstimate

/-- Counting function `S(N) = #{(i, j) ∈ ℕ² : x_i² + x_j² ≤ N}`. -/
noncomputable def pairSquareCount (x : ℕ → ℝ) (N : ℝ) : ℕ :=
  {p : ℕ × ℕ | x p.1 ^ 2 + x p.2 ^ 2 ≤ N}.ncard

/-- Definitional unfolding of `pairSquareCount`. -/
theorem pairSquareCount_def (x : ℕ → ℝ) (N : ℝ) :
    pairSquareCount x N = {p : ℕ × ℕ | x p.1 ^ 2 + x p.2 ^ 2 ≤ N}.ncard := rfl

/-- Monotonicity of `pairSquareCount` in `N` when all coordinates exceed their indices. -/
theorem pairSquareCount_mono {x : ℕ → ℝ} (hx : ∀ j : ℕ, (j : ℝ) < x j) {M N : ℝ}
    (hMN : M ≤ N) :
    pairSquareCount x M ≤ pairSquareCount x N := by
  rw [pairSquareCount_def, pairSquareCount_def]
  have hfin : {p : ℕ × ℕ | x p.1 ^ 2 + x p.2 ^ 2 ≤ N}.Finite := by
    let B := Nat.floor (Real.sqrt (max N 0)) + 1
    refine ((Set.finite_Iio B).prod (Set.finite_Iio B)).subset ?_
    rintro ⟨i, j⟩ hij
    rw [Set.mem_ofPred_eq] at hij
    have hxi : (i : ℝ) < Real.sqrt (max N 0) := by
      have hsq : x i ^ 2 ≤ max N 0 := le_trans (by linarith [sq_nonneg (x j)]) (le_max_left N 0)
      exact lt_of_lt_of_le (hx i) (Real.le_sqrt_of_sq_le hsq)
    have hxj : (j : ℝ) < Real.sqrt (max N 0) := by
      have hsq : x j ^ 2 ≤ max N 0 := le_trans (by linarith [sq_nonneg (x i)]) (le_max_left N 0)
      exact lt_of_lt_of_le (hx j) (Real.le_sqrt_of_sq_le hsq)
    simp only [Set.mem_prod, Set.mem_Iio, B]
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_floor hxi.le) (Nat.lt_succ_self _),
      Nat.lt_of_le_of_lt (Nat.le_floor hxj.le) (Nat.lt_succ_self _)⟩
  exact Set.ncard_le_ncard (fun _ h ↦ le_trans h hMN) hfin

private lemma sum_range_two_mul (K : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * K), f i =
      ∑ k ∈ Finset.range K, ∑ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ), f i := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_pair (by omega)]
    ring

/-- Finite-grid formula for `pairSquareCount`: whenever `∀ j, j < x j` and `2 * K > √(max N 0)`,
the set `{(i, j) | x_i² + x_j² ≤ N}` is contained in `[0, 2K) × [0, 2K)`. -/
theorem pairSquareCount_eq_sum_pairs {x : ℕ → ℝ} (hx : ∀ j : ℕ, (j : ℝ) < x j) {N : ℝ}
    {K : ℕ} (hK : Real.sqrt (max N 0) < 2 * (K : ℝ)) :
    (pairSquareCount x N : ℝ) =
      ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        ∑ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∑ j ∈ ({2 * l, 2 * l + 1} : Finset ℕ),
          if x i ^ 2 + x j ^ 2 ≤ N then (1 : ℝ) else 0 := by
  classical
  have hbound : ∀ {i j : ℕ}, x i ^ 2 + x j ^ 2 ≤ N → i < 2 * K ∧ j < 2 * K := by
    intro i j hij
    have hi_le : (i : ℝ) < Real.sqrt (max N 0) := by
      have hsq : x i ^ 2 ≤ max N 0 := le_trans (by linarith [sq_nonneg (x j)]) (le_max_left N 0)
      exact lt_of_lt_of_le (hx i) (Real.le_sqrt_of_sq_le hsq)
    have hj_le : (j : ℝ) < Real.sqrt (max N 0) := by
      have hsq : x j ^ 2 ≤ max N 0 := le_trans (by linarith [sq_nonneg (x i)]) (le_max_left N 0)
      exact lt_of_lt_of_le (hx j) (Real.le_sqrt_of_sq_le hsq)
    have hi2K : (i : ℝ) < (2 * K : ℕ) := by push_cast; linarith
    have hj2K : (j : ℝ) < (2 * K : ℕ) := by push_cast; linarith
    exact ⟨by exact_mod_cast hi2K, by exact_mod_cast hj2K⟩
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (2 * K) ×ˢ Finset.range (2 * K)).filter fun p ↦ x p.1 ^ 2 + x p.2 ^ 2 ≤ N
  have hS : {p : ℕ × ℕ | x p.1 ^ 2 + x p.2 ^ 2 ≤ N} = (S : Set (ℕ × ℕ)) := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    exact ⟨fun h ↦ ⟨hbound h, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [pairSquareCount_def, hS, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum,
    Finset.sum_product, sum_range_two_mul K]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [sum_range_two_mul K]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Quarter disk `D_N = {(x, y) ∈ [0, ∞)² : x² + y² ≤ N}`. -/
def quarterDisk (N : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ N}

/-- Definitional unfolding of `quarterDisk`. -/
theorem quarterDisk_def (N : ℝ) :
    quarterDisk N = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ N} := rfl

/-- Measurability of `quarterDisk N`. -/
theorem measurableSet_quarterDisk (N : ℝ) : MeasurableSet (quarterDisk N) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} := measurableSet_le measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ N} :=
    measurableSet_le (by fun_prop) measurable_const
  simpa only [quarterDisk_def, Set.ofPred_and] using h1.inter (h2.inter h3)

private lemma intervalIntegral_sqrt_one_sub_sq_zero_one :
    ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) = Real.pi / 4 := by
  have heven : ∫ t in (-1 : ℝ)..0, Real.sqrt (1 - t ^ 2) =
      ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (a := (-1 : ℝ)) (b := 0)
    simpa [neg_zero, neg_neg, neg_sq] using h
  have hsum : (∫ t in (-1 : ℝ)..0, Real.sqrt (1 - t ^ 2)) +
      (∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2)) =
      ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [heven, integral_sqrt_one_sub_sq] at hsum
  linarith

/-- Exact Lebesgue area of the quarter disk: `area(D_N) = π N / 4` for `N ≥ 0`. -/
theorem quarterDisk_volume_real {N : ℝ} (hN : 0 ≤ N) :
    (volume (quarterDisk N)).toReal = Real.pi / 4 * N := by
  rcases eq_or_lt_of_le hN with rfl | hNpos
  · have hzero : quarterDisk 0 = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) := by
      ext ⟨x, y⟩
      simp only [quarterDisk_def, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
      refine ⟨fun ⟨hx, hy, hxy⟩ ↦ ?_, ?_⟩
      · have hx0 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        have hy0 : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        exact ⟨sq_eq_zero_iff.mp hx0, sq_eq_zero_iff.mp hy0⟩
      · rintro ⟨rfl, rfl⟩
        norm_num
    rw [hzero]
    change ((volume.prod volume) (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))).toReal = Real.pi / 4 * 0
    rw [Measure.prod_prod, Real.volume_singleton, zero_mul, ENNReal.toReal_zero, mul_zero]
  · have hrpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hprod : (volume (quarterDisk N)) =
        ∫⁻ x : ℝ, volume {y : ℝ | (x, y) ∈ quarterDisk N} := by
      change (volume.prod volume) (quarterDisk N) = _
      exact Measure.prod_apply (measurableSet_quarterDisk N)
    have hslice : ∀ x : ℝ, volume {y : ℝ | (x, y) ∈ quarterDisk N} =
        if x ∈ Set.Icc 0 (Real.sqrt N) then ENNReal.ofReal (Real.sqrt (N - x ^ 2)) else 0 := by
      intro x
      split_ifs with hx
      · have hx2 : x ^ 2 ≤ N := by
          have := mul_self_le_mul_self hx.1 hx.2
          rwa [← sq, Real.mul_self_sqrt hN] at this
        have hset : {y : ℝ | (x, y) ∈ quarterDisk N} = Set.Icc 0 (Real.sqrt (N - x ^ 2)) := by
          ext y
          simp only [quarterDisk_def, Set.mem_ofPred_eq, Set.mem_Icc]
          refine ⟨fun ⟨_, hy0, hxy⟩ ↦ ⟨hy0, Real.le_sqrt_of_sq_le (by linarith)⟩,
            fun ⟨hy0, hy⟩ ↦ ⟨hx.1, hy0, ?_⟩⟩
          have hsq_le : y ^ 2 ≤ N - x ^ 2 := by
            have := mul_self_le_mul_self hy0 hy
            rwa [← sq, Real.mul_self_sqrt (by linarith)] at this
          linarith
        rw [hset, Real.volume_Icc, sub_zero]
      · by_cases hx0 : 0 ≤ x
        · have hgt : N < x ^ 2 := by
            have hxlt : Real.sqrt N < x := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
              exact hx.resolve_left (not_lt.mpr hx0)
            calc N = Real.sqrt N ^ 2 := (Real.sq_sqrt hN).symm
              _ < x ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg N]) hxlt
          have hempty : {y : ℝ | (x, y) ∈ quarterDisk N} = ∅ := by
            ext y
            simp only [quarterDisk_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_and, not_le]
            intro _ _
            linarith [sq_nonneg y]
          rw [hempty, measure_empty]
        · have hempty : {y : ℝ | (x, y) ∈ quarterDisk N} = ∅ := by
            ext y
            simp only [quarterDisk_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_and]
            intro hx' _ _
            exact hx0 hx'
          rw [hempty, measure_empty]
    have hint_eq : ∫⁻ x : ℝ, volume {y : ℝ | (x, y) ∈ quarterDisk N} =
        ∫⁻ x in Set.Icc 0 (Real.sqrt N), ENNReal.ofReal (Real.sqrt (N - x ^ 2)) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun x ↦ ?_
      rw [hslice x, Set.indicator_apply]
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.sqrt (N - x ^ 2)) (Set.Icc 0 (Real.sqrt N)) :=
      (by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (N - x ^ 2)).continuousOn
    have hintegrable : IntegrableOn (fun x : ℝ ↦ Real.sqrt (N - x ^ 2))
        (Set.Icc 0 (Real.sqrt N)) volume :=
      hcont.integrableOn_Icc
    have hofReal : ∫⁻ x in Set.Icc 0 (Real.sqrt N), ENNReal.ofReal (Real.sqrt (N - x ^ 2)) =
        ENNReal.ofReal (∫ x in (0 : ℝ)..Real.sqrt N, Real.sqrt (N - x ^ 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hintegrable
        (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _),
        integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (Real.sqrt_nonneg N)]
    have hsubst : ∫ x in (0 : ℝ)..Real.sqrt N, Real.sqrt (N - x ^ 2) = Real.pi / 4 * N := by
      have hmul := intervalIntegral.integral_comp_mul_left
        (fun x : ℝ ↦ Real.sqrt (N - x ^ 2)) hrpos.ne' (a := 0) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hmul
      have hmul' := congrArg (Real.sqrt N * ·) hmul
      rw [← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul] at hmul'
      have hpull : (fun t : ℝ ↦ Real.sqrt (N - (Real.sqrt N * t) ^ 2)) =
          fun t : ℝ ↦ Real.sqrt N * Real.sqrt (1 - t ^ 2) := by
        ext t
        have hfact : N - (Real.sqrt N * t) ^ 2 = Real.sqrt N ^ 2 * (1 - t ^ 2) := by
          calc N - (Real.sqrt N * t) ^ 2
              = Real.sqrt N ^ 2 - (Real.sqrt N * t) ^ 2 := by rw [Real.sq_sqrt hN]
            _ = Real.sqrt N ^ 2 * (1 - t ^ 2) := by ring
        rw [hfact, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
      rw [hpull, intervalIntegral.integral_const_mul,
        intervalIntegral_sqrt_one_sub_sq_zero_one] at hmul'
      calc ∫ x in (0 : ℝ)..Real.sqrt N, Real.sqrt (N - x ^ 2)
          = Real.sqrt N * (Real.sqrt N * (Real.pi / 4)) := hmul'.symm
        _ = Real.pi / 4 * (Real.sqrt N * Real.sqrt N) := by ring
        _ = Real.pi / 4 * N := by rw [Real.mul_self_sqrt hN]
    rw [hprod, hint_eq, hofReal, hsubst, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hN)]

private lemma hasLaw_uniformMeasure_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Ioo (0 : ℝ) 1) P volume) :
    HasLaw (fun ω ↦ 1 - U ω) (TauCeti.Probability.uniformMeasure 0 1) P := by
  have hlaw01 : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P := by
    refine ⟨hU.aemeasurable, ?_⟩
    rw [hU.map_eq, TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond,
      Real.volume_Ioo]
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hmap : (TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ 1 - u) =
      TauCeti.Probability.uniformMeasure 0 1 := by
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Iic t = Set.Ici (1 - t) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      constructor <;> intro h <;> linarith
    rw [hpre]
    have h1 : (TauCeti.Probability.uniformMeasure 0 1) (Set.Ici (1 - t)) =
        ENNReal.ofReal (max 0 (min t 1)) := by
      rcases le_or_gt (1 - t) 0 with hlt | hge
      · have hle : 1 ≤ t := by linarith
        have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ici (1 - t) := fun u hu ↦ hlt.trans hu.1.le
        rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_eq_self_of_subset_right hsub,
          Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
          min_eq_right hle, max_eq_right zero_le_one, ENNReal.ofReal_one]
      · rcases le_or_gt (1 - t) 1 with hle1 | hgt1
        · rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by linarith : 0 ≤ 1 - t)]
          have ht0 : 0 ≤ t := by linarith
          have ht1 : t ≤ 1 := by linarith
          rw [min_eq_left ht1, max_eq_right ht0]
          congr 1; ring
        · have ht0 : t < 0 := by linarith
          have hinter : Set.Ici (1 - t) ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
            ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro h1 _ h2; linarith
          rw [TauCeti.Probability.uniformMeasure_apply, hinter, measure_empty, mul_zero,
            min_eq_left (ht0.le.trans zero_le_one), max_eq_left ht0.le, ENNReal.ofReal_zero]
    have h2 : (TauCeti.Probability.uniformMeasure 0 1) (Set.Iic t) =
        ENNReal.ofReal (max 0 (min t 1)) := by
      have hfin : (TauCeti.Probability.uniformMeasure 0 1) (Set.Iic t) ≠ ⊤ :=
        measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hfin, ← Measure.real_def,
        ← cdf_eq_real (TauCeti.Probability.uniformMeasure 0 1) t,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one t]
      congr 1
      rcases le_or_gt t 0 with ht0 | ht0
      · simp [ht0, min_eq_left (ht0.trans zero_le_one)]
      · rcases le_or_gt 1 t with ht1 | ht1
        · simp [not_le.mpr ht0, ht1]
        · simp [not_le.mpr ht0, not_le.mpr ht1, min_eq_left ht1.le, max_eq_right ht0.le]
    exact h1.trans h2.symm
  exact ⟨(measurable_const.sub measurable_id).comp_aemeasurable hlaw01.aemeasurable, by
    rw [← Function.comp_def,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hlaw01.aemeasurable,
      hlaw01.map_eq, hmap]⟩

private lemma hasLaw_pairedVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hU : ∀ k, pdf.IsUniform (U k) (Set.Ioo (0 : ℝ) 1) P volume) (j : ℕ) :
    HasLaw (pairedVar U j) (TauCeti.Probability.uniformMeasure (j : ℝ) ((j : ℝ) + 1)) P := by
  have hlaw01 : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P := fun k ↦ by
    refine ⟨(hU k).aemeasurable, ?_⟩
    rw [(hU k).map_eq, TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond,
      Real.volume_Ioo]
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have heq : pairedVar U (2 * k) = fun ω ↦ (2 * k : ℝ) + (2 * k + 1 - 2 * k) * U k ω := by
      ext ω; rw [pairedVar_two_mul]; ring
    rw [heq]
    have hmp : MeasurePreserving (fun x : ℝ ↦ (2 * k : ℝ) + ((2 * k : ℝ) + 1 - 2 * k) * x)
        (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure (2 * k : ℝ) ((2 * k : ℝ) + 1)) :=
      ⟨by fun_prop, TauCeti.Probability.map_uniformMeasure_affine (by linarith)⟩
    have hres := hmp.fun_comp_hasLaw (hlaw01 k)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hres
  · have h1u := hasLaw_uniformMeasure_one_sub (hU k)
    have heq : pairedVar U (2 * k + 1) =
        fun ω ↦ (2 * k + 1 : ℝ) +
          (((2 * k + 1 : ℝ) + 1) - (2 * k + 1 : ℝ)) * (1 - U k ω) := by
      ext ω; rw [pairedVar_two_mul_add_one]; ring
    rw [heq]
    have hmp : MeasurePreserving
        (fun x : ℝ ↦ (2 * (k : ℝ) + 1) + (((2 * (k : ℝ) + 1) + 1) - (2 * (k : ℝ) + 1)) * x)
        (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure (2 * (k : ℝ) + 1) ((2 * (k : ℝ) + 1) + 1)) :=
      ⟨by fun_prop, TauCeti.Probability.map_uniformMeasure_affine (by linarith)⟩
    have hres := hmp.fun_comp_hasLaw h1u
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hres

private lemma uniformMeasure_unit_eq_restrict (a : ℝ) :
    TauCeti.Probability.uniformMeasure a (a + 1) = volume.restrict (Set.Ioc a (a + 1)) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, add_sub_cancel_left, ENNReal.ofReal_one, inv_one,
    one_smul]

private lemma ae_mem_Ioo_pairedVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hU : ∀ k, pdf.IsUniform (U k) (Set.Ioo (0 : ℝ) 1) P volume) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, pairedVar U j ω ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1) := by
  have hmem : ∀ k, ∀ᵐ ω ∂P, U k ω ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
    ((hU k).ae_iff measurableSet_Ioo.mem).mpr (ae_cond_mem measurableSet_Ioo)
  rw [← ae_all_iff] at hmem
  filter_upwards [hmem] with ω hω j
  exact pairedSeq_mem_Ioo (hω (j / 2))

private lemma indepFun_pairedVar_of_div_two_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hUi : iIndepFun U P) {i j : ℕ} (hij : i / 2 ≠ j / 2) :
    IndepFun (pairedVar U i) (pairedVar U j) P := by
  have hind : IndepFun (U (i / 2)) (U (j / 2)) P := hUi.indepFun hij
  have hi : pairedVar U i =
      (fun u : ℝ ↦ if i % 2 = 0 then (i : ℝ) + u else (i : ℝ) + 1 - u) ∘ U (i / 2) := by
    ext ω; rw [Function.comp_apply, pairedVar_def, pairedSeq_def]
  have hj : pairedVar U j =
      (fun u : ℝ ↦ if j % 2 = 0 then (j : ℝ) + u else (j : ℝ) + 1 - u) ∘ U (j / 2) := by
    ext ω; rw [Function.comp_apply, pairedVar_def, pairedSeq_def]
  rw [hi, hj]
  refine hind.comp ?_ ?_
  · split_ifs <;> fun_prop
  · split_ifs <;> fun_prop

private lemma volume_quarterDisk_inter_Ioc_prod {N : ℝ} {K : ℕ}
    (hK : Real.sqrt N < 2 * (K : ℝ)) :
    (volume (quarterDisk N)).toReal =
      ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        ∑ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∑ j ∈ ({2 * l, 2 * l + 1} : Finset ℕ),
          (volume : Measure (ℝ × ℝ)).real
            (quarterDisk N ∩ (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1))) := by
  have hdisj : ∀ n : ℕ,
      Set.Ioc (0 : ℝ) (n : ℝ) = ⋃ i ∈ Finset.range n, Set.Ioc (i : ℝ) ((i : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      ext x
      simp only [Nat.cast_succ, Set.mem_Ioc, Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨hx0, hxm⟩
        rcases le_or_gt x (m : ℝ) with hle | hgt
        · have hxmem : x ∈ ⋃ i ∈ Finset.range m, Set.Ioc (i : ℝ) ((i : ℝ) + 1) := by
            rw [← ih]; exact ⟨hx0, hle⟩
          simp only [Set.mem_iUnion, Finset.mem_range] at hxmem
          obtain ⟨i, hi, hix⟩ := hxmem
          exact ⟨i, Nat.lt_succ_of_lt hi, hix⟩
        · exact ⟨m, Nat.lt_succ_self m, hgt, hxm⟩
      · rintro ⟨i, hi, hix0, hix1⟩
        have him : i < m ∨ i = m := Nat.lt_succ_iff_lt_or_eq.mp hi
        rcases him with hlt | rfl
        · have hxmem : x ∈ ⋃ i ∈ Finset.range m, Set.Ioc (i : ℝ) ((i : ℝ) + 1) := by
            simp only [Set.mem_iUnion, Finset.mem_range]
            exact ⟨i, hlt, hix0, hix1⟩
          rw [← ih] at hxmem
          exact ⟨hxmem.1, hxmem.2.trans (by linarith)⟩
        · exact ⟨(Nat.cast_nonneg i).trans_lt hix0, hix1⟩
  have hbox_eq : Set.Ioc (0 : ℝ) (2 * (K : ℝ)) ×ˢ Set.Ioc (0 : ℝ) (2 * (K : ℝ)) =
      ⋃ i ∈ Finset.range (2 * K), ⋃ j ∈ Finset.range (2 * K),
        (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1)) := by
    have hcast : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_iUnion, Finset.mem_range]
    rw [← hcast, hdisj (2 * K)]
    simp only [Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨i, hi, hix⟩, ⟨j, hj, hjy⟩⟩
      exact ⟨i, hi, j, hj, hix, hjy⟩
    · rintro ⟨i, hi, j, hj, hix, hjy⟩
      exact ⟨⟨i, hi, hix⟩, ⟨j, hj, hjy⟩⟩
  have hqd_sub :
      quarterDisk N ⊆ Set.Icc (0 : ℝ) (2 * (K : ℝ)) ×ˢ Set.Icc (0 : ℝ) (2 * (K : ℝ)) := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    have hx_le : x ≤ 2 * (K : ℝ) :=
      le_trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg y])) hK.le
    have hy_le : y ≤ 2 * (K : ℝ) :=
      le_trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])) hK.le
    exact ⟨⟨hx, hx_le⟩, ⟨hy, hy_le⟩⟩
  have hae_box : quarterDisk N =ᵐ[volume]
      (quarterDisk N ∩ (Set.Ioc (0 : ℝ) (2 * (K : ℝ)) ×ˢ Set.Ioc (0 : ℝ) (2 * (K : ℝ)))) := by
    have hdiff_null : volume (quarterDisk N \
        (quarterDisk N ∩
          (Set.Ioc (0 : ℝ) (2 * (K : ℝ)) ×ˢ Set.Ioc (0 : ℝ) (2 * (K : ℝ))))) = 0 := by
      have hsub_null : quarterDisk N \
          (quarterDisk N ∩ (Set.Ioc (0 : ℝ) (2 * (K : ℝ)) ×ˢ Set.Ioc (0 : ℝ) (2 * (K : ℝ)))) ⊆
          ({(0 : ℝ)} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(0 : ℝ)}) := by
        rintro ⟨x, y⟩ ⟨hmem, hnot⟩
        have hbox := hqd_sub hmem
        simp only [Set.mem_inter_iff, hmem, true_and, Set.mem_prod, Set.mem_Ioc,
          not_and_or, not_lt, not_le] at hnot
        rcases hnot with (hx0 | hxK) | (hy0 | hyK)
        · exact Or.inl ⟨le_antisymm hx0 hbox.1.1, Set.mem_univ _⟩
        · exfalso; exact absurd hbox.1.2 (not_le.mpr hxK)
        · exact Or.inr ⟨Set.mem_univ _, le_antisymm hy0 hbox.2.1⟩
        · exfalso; exact absurd hbox.2.2 (not_le.mpr hyK)
      refine measure_mono_null hsub_null (measure_union_null ?_ ?_)
      · change (volume.prod volume) ({(0 : ℝ)} ×ˢ Set.univ) = 0
        rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
      · change (volume.prod volume) (Set.univ ×ˢ {(0 : ℝ)}) = 0
        rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hinter_null : volume ((quarterDisk N ∩
        (Set.Ioc (0 : ℝ) (2 * (K : ℝ)) ×ˢ Set.Ioc (0 : ℝ) (2 * (K : ℝ)))) \ quarterDisk N) = 0 := by
      rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]
    exact ae_eq_set.mpr ⟨hdiff_null, hinter_null⟩
  rw [measure_congr hae_box, hbox_eq]
  have hpairs_disj : Pairwise (fun p q : ℕ × ℕ ↦
      Disjoint (quarterDisk N ∩ (Set.Ioc (p.1 : ℝ) (p.1 + 1) ×ˢ Set.Ioc (p.2 : ℝ) (p.2 + 1)))
        (quarterDisk N ∩ (Set.Ioc (q.1 : ℝ) (q.1 + 1) ×ˢ Set.Ioc (q.2 : ℝ) (q.2 + 1)))) := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨_, ⟨hi₁, hj₁⟩⟩ ⟨_, ⟨hi₂, hj₂⟩⟩
    apply hne
    have hIoc_disj : ∀ a b : ℕ,
        (x ∈ Set.Ioc (a : ℝ) (a + 1) → x ∈ Set.Ioc (b : ℝ) (b + 1) → a = b) := by
      intro a b ha hb
      by_contra hab
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        linarith [ha.2, hb.1]
      · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        linarith [hb.2, ha.1]
    have hJoc_disj : ∀ a b : ℕ,
        (y ∈ Set.Ioc (a : ℝ) (a + 1) → y ∈ Set.Ioc (b : ℝ) (b + 1) → a = b) := by
      intro a b ha hb
      by_contra hab
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        linarith [ha.2, hb.1]
      · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        linarith [hb.2, ha.1]
    exact Prod.ext (hIoc_disj i₁ i₂ hi₁ hi₂) (hJoc_disj j₁ j₂ hj₁ hj₂)
  have hset_eq : (quarterDisk N ∩ ⋃ i ∈ Finset.range (2 * K), ⋃ j ∈ Finset.range (2 * K),
        (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1))) =
      ⋃ p ∈ (Finset.range (2 * K) ×ˢ Finset.range (2 * K)),
        quarterDisk N ∩ (Set.Ioc (p.1 : ℝ) (p.1 + 1) ×ˢ Set.Ioc (p.2 : ℝ) (p.2 + 1)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hqd, i, hi, j, hj, hxy⟩
      exact ⟨i, j, ⟨hi, hj⟩, hqd, hxy⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, hqd, hxy⟩
      exact ⟨hqd, i, hi, j, hj, hxy⟩
  rw [hset_eq, measure_biUnion_finset (fun p _ q _ hpq ↦ hpairs_disj hpq) (fun p _ ↦
      (measurableSet_quarterDisk N).inter (measurableSet_Ioc.prod measurableSet_Ioc)),
    ENNReal.toReal_sum (fun p _ ↦ ?_)]
  · simp_rw [← Measure.real_def, Finset.sum_product, sum_range_two_mul K]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
  · refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    change (volume.prod volume) (Set.Ioc (p.1 : ℝ) (p.1 + 1) ×ˢ Set.Ioc (p.2 : ℝ) (p.2 + 1)) ≠ ⊤
    rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    simp

/-- **Expectation estimate** (`\label{lem:mean}`): for every `N ≥ 0`,
`|𝔼 S(N) - (π / 4) N| ≤ 4`. -/
theorem expectation_pairSquareCount_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} (hUi : iIndepFun U P)
    (hU : ∀ k, pdf.IsUniform (U k) (Set.Ioo (0 : ℝ) 1) P volume) {N : ℝ} (hN : 0 ≤ N) :
    |(∫ ω, (pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) ∂P) - Real.pi / 4 * N| ≤ 4 := by
  let K : ℕ := Nat.floor (Real.sqrt N / 2) + 1
  have hK : Real.sqrt N < 2 * (K : ℝ) := by
    have hlt : Real.sqrt N / 2 < (K : ℝ) := by
      simpa [K] using Nat.lt_floor_add_one (Real.sqrt N / 2)
    linarith
  have hK0 : Real.sqrt (max N 0) < 2 * (K : ℝ) := by rwa [max_eq_left hN]
  have hae_mem : ∀ᵐ ω ∂P, ∀ j : ℕ, pairedVar U j ω ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1) :=
    ae_mem_Ioo_pairedVar hU
  let ind (i j : ℕ) (ω : Ω) : ℝ :=
    if pairedVar U i ω ^ 2 + pairedVar U j ω ^ 2 ≤ N then 1 else 0
  have hae_sum : (fun ω ↦ (pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ)) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        ∑ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∑ j ∈ ({2 * l, 2 * l + 1} : Finset ℕ),
          ind i j ω := by
    filter_upwards [hae_mem] with ω hω
    exact pairSquareCount_eq_sum_pairs (fun j ↦ (hω j).1) hK0
  have hind_int : ∀ i j, Integrable (ind i j) P := fun i j ↦ by
    have hφ : Measurable (fun r : ℝ ↦ if r ≤ N then (1 : ℝ) else 0) :=
      measurable_const.ite measurableSet_Iic measurable_const
    have hsq : AEMeasurable (fun ω ↦ pairedVar U i ω ^ 2 + pairedVar U j ω ^ 2) P :=
      ((aemeasurable_pairedVar (fun k ↦ (hU k).aemeasurable) i).pow_const 2).add
        ((aemeasurable_pairedVar (fun k ↦ (hU k).aemeasurable) j).pow_const 2)
    have haemeas : AEMeasurable (ind i j) P := hφ.comp_aemeasurable hsq
    exact Integrable.of_bound haemeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      simp only [ind, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hE_eq : ∫ ω, (pairSquareCount (fun j ↦ pairedVar U j ω) N : ℝ) ∂P =
      ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        ∑ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∑ j ∈ ({2 * l, 2 * l + 1} : Finset ℕ),
          ∫ ω, ind i j ω ∂P := by
    rw [integral_congr_ae hae_sum,
      integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
        integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hind_int i j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hind_int i j]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hind_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_finsetSum _ fun j _ ↦ hind_int i j
  have h_offdiag : ∀ k l, k ≠ l → ∀ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ),
      ∀ j ∈ ({2 * l, 2 * l + 1} : Finset ℕ),
        ∫ ω, ind i j ω ∂P = (volume : Measure (ℝ × ℝ)).real
          (quarterDisk N ∩ (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1))) := by
    intro k l hkl i hi j hj
    have hdiv : i / 2 ≠ j / 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> omega
    have hindep := indepFun_pairedVar_of_div_two_ne hUi hdiv
    have hlaw_prod : HasLaw (fun ω ↦ (pairedVar U i ω, pairedVar U j ω))
        ((volume.restrict (Set.Ioc (i : ℝ) ((i : ℝ) + 1))).prod
          (volume.restrict (Set.Ioc (j : ℝ) ((j : ℝ) + 1)))) P := by
      have h := hindep.hasLaw_prod (hasLaw_pairedVar hU i) (hasLaw_pairedVar hU j)
      rwa [uniformMeasure_unit_eq_restrict, uniformMeasure_unit_eq_restrict] at h
    rw [Measure.prod_restrict] at hlaw_prod
    have hlaw_eq : (volume.prod volume).restrict
        (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1)) =
        (volume : Measure (ℝ × ℝ)).restrict
          (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1)) := rfl
    rw [hlaw_eq] at hlaw_prod
    have hind_ae : ind i j =ᵐ[P] (quarterDisk N).indicator (fun _ ↦ (1 : ℝ)) ∘
        (fun ω ↦ (pairedVar U i ω, pairedVar U j ω)) := by
      filter_upwards [hae_mem] with ω hω
      have hi0 : 0 ≤ pairedVar U i ω := (Nat.cast_nonneg i).trans (hω i).1.le
      have hj0 : 0 ≤ pairedVar U j ω := (Nat.cast_nonneg j).trans (hω j).1.le
      simp only [ind, Function.comp_apply, Set.indicator_apply, quarterDisk_def, Set.mem_ofPred_eq]
      by_cases hle : pairedVar U i ω ^ 2 + pairedVar U j ω ^ 2 ≤ N
      · simp [hle, hi0, hj0]
      · simp [hle]
    rw [integral_congr_ae hind_ae, hlaw_prod.integral_comp
      (stronglyMeasurable_const.indicator (measurableSet_quarterDisk N)).aestronglyMeasurable,
      integral_indicator (measurableSet_quarterDisk N), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Measure.restrict_apply (measurableSet_quarterDisk N)]
    rfl
  let T (k : ℕ) : ℝ :=
    ∑ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∑ j ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∫ ω, ind i j ω ∂P
  let V (k : ℕ) : ℝ :=
    ∑ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∑ j ∈ ({2 * k, 2 * k + 1} : Finset ℕ),
      (volume : Measure (ℝ × ℝ)).real
        (quarterDisk N ∩ (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1)))
  rw [← quarterDisk_volume_real hN, volume_quarterDisk_inter_Ioc_prod hK, hE_eq]
  have hdiff_eq : (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        ∑ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∑ j ∈ ({2 * l, 2 * l + 1} : Finset ℕ),
          ∫ ω, ind i j ω ∂P) -
      (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        ∑ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∑ j ∈ ({2 * l, 2 * l + 1} : Finset ℕ),
          (volume : Measure (ℝ × ℝ)).real
            (quarterDisk N ∩ (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1)))) =
      ∑ k ∈ Finset.range K, (T k - V k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_) (fun hnk ↦ absurd hk hnk)
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    exact h_offdiag k l hlk.symm i hi j hj
  rw [hdiff_eq]
  have hTV_bounds : ∀ k : ℕ, 0 ≤ T k ∧ T k ≤ 4 ∧ 0 ≤ V k ∧ V k ≤ 4 := by
    intro k
    have hT0 : ∀ i j, 0 ≤ ∫ ω, ind i j ω ∂P := fun i j ↦
      integral_nonneg fun ω ↦ by simp only [ind]; split_ifs <;> norm_num
    have hT1 : ∀ i j, ∫ ω, ind i j ω ∂P ≤ 1 := fun i j ↦ by
      calc ∫ ω, ind i j ω ∂P ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
            integral_mono (hind_int i j) (integrable_const 1) fun ω ↦ by
              simp only [ind]; split_ifs <;> norm_num
        _ = 1 := by simp
    have hV0 : ∀ i j : ℕ, 0 ≤ (volume : Measure (ℝ × ℝ)).real
        (quarterDisk N ∩ (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1))) :=
      fun _ _ ↦ measureReal_nonneg
    have hV1 : ∀ i j : ℕ, (volume : Measure (ℝ × ℝ)).real
        (quarterDisk N ∩ (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1))) ≤ 1 := by
      intro i j
      have hfin : (volume : Measure (ℝ × ℝ))
          (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1)) ≠ ⊤ := by
        change (volume.prod volume)
          (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1)) ≠ ⊤
        rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
        simp
      have hsub := measureReal_mono (μ := (volume : Measure (ℝ × ℝ)))
        (Set.inter_subset_right : quarterDisk N ∩
          (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1)) ⊆ _) hfin
      have hbox_vol : (volume : Measure (ℝ × ℝ)).real
          (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1)) = 1 := by
        rw [Measure.real_def]
        change ((volume.prod volume)
          (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1))).toReal = 1
        rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
        simp
      exact hsub.trans_eq hbox_vol
    have hne : 2 * k ≠ 2 * k + 1 := by omega
    refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hT0 i j, ?_,
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hV0 i j, ?_⟩
    · calc T k ≤ ∑ _ ∈ ({2 * k, 2 * k + 1} : Finset ℕ),
              ∑ _ ∈ ({2 * k, 2 * k + 1} : Finset ℕ), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hT1 i j
        _ = 4 := by simp [Finset.sum_pair hne]; norm_num
    · calc V k ≤ ∑ _ ∈ ({2 * k, 2 * k + 1} : Finset ℕ),
              ∑ _ ∈ ({2 * k, 2 * k + 1} : Finset ℕ), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hV1 i j
        _ = 4 := by simp [Finset.sum_pair hne]; norm_num
  have hzero_outside : ∀ k : ℕ, N ≤ 8 * (k : ℝ) ^ 2 → T k = 0 ∧ V k = 0 := by
    intro k hk
    have hT0 : T k = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have h0 : ind i j =ᵐ[P] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae_mem] with ω hω
        have hi2 : 2 * (k : ℝ) < pairedVar U i ω := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact lt_of_eq_of_lt (by push_cast; ring) (hω (2 * k)).1
          · exact lt_of_le_of_lt (by push_cast; linarith) (hω (2 * k + 1)).1
        have hj2 : 2 * (k : ℝ) < pairedVar U j ω := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact lt_of_eq_of_lt (by push_cast; ring) (hω (2 * k)).1
          · exact lt_of_le_of_lt (by push_cast; linarith) (hω (2 * k + 1)).1
        have hgt : N < pairedVar U i ω ^ 2 + pairedVar U j ω ^ 2 := by
          have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
          have h1 : (2 * (k : ℝ)) ^ 2 < pairedVar U i ω ^ 2 := sq_lt_sq' (by linarith) hi2
          have h2 : (2 * (k : ℝ)) ^ 2 < pairedVar U j ω ^ 2 := sq_lt_sq' (by linarith) hj2
          nlinarith
        simp [ind, not_le.mpr hgt]
      rw [integral_congr_ae h0, integral_zero]
    have hV0 : V k = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hempty : quarterDisk N ∩
          (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1)) = ∅ := by
        ext ⟨x, y⟩
        simp only [Set.mem_inter_iff, quarterDisk_def, Set.mem_ofPred_eq, Set.mem_prod,
          Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, _, hxy⟩, ⟨hx, _⟩, ⟨hy, _⟩⟩
        have hi2 : 2 * (k : ℝ) ≤ (i : ℝ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> push_cast <;> linarith
        have hj2 : 2 * (k : ℝ) ≤ (j : ℝ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> push_cast <;> linarith
        have hx2 : 2 * (k : ℝ) < x := lt_of_le_of_lt hi2 hx
        have hy2 : 2 * (k : ℝ) < y := lt_of_le_of_lt hj2 hy
        have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
        have h1 : (2 * (k : ℝ)) ^ 2 < x ^ 2 := sq_lt_sq' (by linarith) hx2
        have h2 : (2 * (k : ℝ)) ^ 2 < y ^ 2 := sq_lt_sq' (by linarith) hy2
        nlinarith
      rw [hempty, measureReal_empty]
    exact ⟨hT0, hV0⟩
  have hfour_inside : ∀ k : ℕ, 8 * ((k : ℝ) + 1) ^ 2 ≤ N → T k = 4 ∧ V k = 4 := by
    intro k hk
    have hne : 2 * k ≠ 2 * k + 1 := by omega
    have hT4 : T k = 4 := by
      have hterm : ∀ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ),
          ∀ j ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∫ ω, ind i j ω ∂P = 1 := by
        intro i hi j hj
        have h1 : ind i j =ᵐ[P] 1 := by
          filter_upwards [hae_mem] with ω hω
          have hi2 : pairedVar U i ω < 2 * (k : ℝ) + 2 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl
            · exact lt_of_lt_of_le (hω (2 * k)).2 (by push_cast; linarith)
            · exact lt_of_lt_of_eq (hω (2 * k + 1)).2 (by push_cast; ring)
          have hj2 : pairedVar U j ω < 2 * (k : ℝ) + 2 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact lt_of_lt_of_le (hω (2 * k)).2 (by push_cast; linarith)
            · exact lt_of_lt_of_eq (hω (2 * k + 1)).2 (by push_cast; ring)
          have hi0 : 0 ≤ pairedVar U i ω := (Nat.cast_nonneg i).trans (hω i).1.le
          have hj0 : 0 ≤ pairedVar U j ω := (Nat.cast_nonneg j).trans (hω j).1.le
          have hle : pairedVar U i ω ^ 2 + pairedVar U j ω ^ 2 ≤ N := by
            have h1 : pairedVar U i ω ^ 2 ≤ (2 * (k : ℝ) + 2) ^ 2 :=
              sq_le_sq' (by linarith) hi2.le
            have h2 : pairedVar U j ω ^ 2 ≤ (2 * (k : ℝ) + 2) ^ 2 :=
              sq_le_sq' (by linarith) hj2.le
            nlinarith
          simp [ind, hle]
        rw [integral_congr_ae h1, Pi.one_def, integral_const, probReal_univ, smul_eq_mul, mul_one]
      calc T k = ∑ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ),
              ∑ j ∈ ({2 * k, 2 * k + 1} : Finset ℕ), (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj
        _ = 4 := by simp [Finset.sum_pair hne]; norm_num
    have hV4 : V k = 4 := by
      have hterm : ∀ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ),
          ∀ j ∈ ({2 * k, 2 * k + 1} : Finset ℕ), (volume : Measure (ℝ × ℝ)).real
            (quarterDisk N ∩ (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1))) =
            1 := by
        intro i hi j hj
        have hsub : Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1) ⊆
            quarterDisk N := by
          rintro ⟨x, y⟩ ⟨⟨hxi0, hxi1⟩, ⟨hyj0, hyj1⟩⟩
          have hx0 : 0 ≤ x := (Nat.cast_nonneg i).trans hxi0.le
          have hy0 : 0 ≤ y := (Nat.cast_nonneg j).trans hyj0.le
          have hi2 : (i : ℝ) + 1 ≤ 2 * (k : ℝ) + 2 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> push_cast <;> linarith
          have hj2 : (j : ℝ) + 1 ≤ 2 * (k : ℝ) + 2 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> push_cast <;> linarith
          have hx2 : x ^ 2 ≤ (2 * (k : ℝ) + 2) ^ 2 :=
            sq_le_sq' (by linarith) (hxi1.trans hi2)
          have hy2 : y ^ 2 ≤ (2 * (k : ℝ) + 2) ^ 2 :=
            sq_le_sq' (by linarith) (hyj1.trans hj2)
          exact ⟨hx0, hy0, by nlinarith⟩
        rw [Set.inter_eq_self_of_subset_right hsub, Measure.real_def]
        change ((volume.prod volume)
          (Set.Ioc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ioc (j : ℝ) ((j : ℝ) + 1))).toReal = 1
        rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
        simp
      calc V k = ∑ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ),
              ∑ j ∈ ({2 * k, 2 * k + 1} : Finset ℕ), (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj
        _ = 4 := by simp [Finset.sum_pair hne]; norm_num
    exact ⟨hT4, hV4⟩
  have hpart : ∀ k : ℕ, 8 * (k : ℝ) ^ 2 < N ∧ N < 8 * ((k : ℝ) + 1) ^ 2 →
      |T k - V k| ≤ 4 := by
    intro k _
    obtain ⟨hT0, hT4, hV0, hV4⟩ := hTV_bounds k
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have huniq : ∀ k₁ k₂ : ℕ,
      (8 * (k₁ : ℝ) ^ 2 < N ∧ N < 8 * ((k₁ : ℝ) + 1) ^ 2) →
      (8 * (k₂ : ℝ) ^ 2 < N ∧ N < 8 * ((k₂ : ℝ) + 1) ^ 2) → k₁ = k₂ := by
    intro k₁ k₂ h1 h2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hsq : 8 * ((k₁ : ℝ) + 1) ^ 2 ≤ 8 * (k₂ : ℝ) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ k₁ + 1 by positivity]
      linarith [h1.2, h2.1]
    · have hle : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hsq : 8 * ((k₂ : ℝ) + 1) ^ 2 ≤ 8 * (k₁ : ℝ) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ k₂ + 1 by positivity]
      linarith [h2.2, h1.1]
  calc |∑ k ∈ Finset.range K, (T k - V k)|
      ≤ ∑ k ∈ Finset.range K, |T k - V k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ 4 := by
        by_cases hex : ∃ k ∈ Finset.range K, 8 * (k : ℝ) ^ 2 < N ∧ N < 8 * ((k : ℝ) + 1) ^ 2
        · obtain ⟨k₀, hk₀_mem, hk₀⟩ := hex
          have hsingle : ∑ k ∈ Finset.range K, |T k - V k| = |T k₀ - V k₀| := by
            refine Finset.sum_eq_single k₀ (fun k _ hkk₀ ↦ ?_) (fun h ↦ absurd hk₀_mem h)
            rcases le_or_gt N (8 * (k : ℝ) ^ 2) with hle | hgt
            · obtain ⟨hT, hV⟩ := hzero_outside k hle
              simp [hT, hV]
            · rcases le_or_gt (8 * ((k : ℝ) + 1) ^ 2) N with hge | hlt
              · obtain ⟨hT, hV⟩ := hfour_inside k hge
                simp [hT, hV]
              · exact absurd (huniq k k₀ ⟨hgt, hlt⟩ hk₀) hkk₀
          rw [hsingle]
          exact hpart k₀ hk₀
        · push Not at hex
          have h0 : ∑ k ∈ Finset.range K, |T k - V k| = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rcases le_or_gt N (8 * (k : ℝ) ^ 2) with hle | hgt
            · obtain ⟨hT, hV⟩ := hzero_outside k hle
              simp [hT, hV]
            · have hge := hex k hk hgt
              obtain ⟨hT, hV⟩ := hfour_inside k hge
              simp [hT, hV]
          rw [h0]
          norm_num

end MeanEstimate

end Papers.arxiv_2609_27673
