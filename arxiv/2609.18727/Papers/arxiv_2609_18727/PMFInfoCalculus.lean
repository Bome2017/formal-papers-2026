module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Chun Hei Michael Shiu,
"Counterexample to a Proposed Capacity Characterization of the Relay Channel",
arXiv:2609.18727 (v1), https://arxiv.org/abs/2609.18727v1.
Original paper copyright (c) 2026 Chun Hei Michael Shiu, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2609_18727/README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Base-2 Random-Variable Information Calculus on `PMF`

Formalization of the base-$2$ information-theoretic calculus used throughout Chun Hei Michael Shiu,
*"Counterexample to a Proposed Capacity Characterization of the Relay Channel"*
(`arXiv:2609.18727v1`, Section 1 `Notation`).

We develop base-$2$ random-variable Shannon entropy `pmfRVEntropy`, conditional entropy
`pmfCondEntropy`, mutual information `pmfMutualInfo`, and conditional mutual information
`pmfCondMutualInfo` on an ambient probability mass function `p : PMF Ω`, together with
fiber-conditioning decompositions, subadditivity, chain rules, bridge to `channelMutualInfo`,
and conditional independence vanishing criteria under standard Lean axioms.

## Main declarations

- `pmfRVEntropy`, `pmfRVEntropy_prod_eq_add_sum_fiberCond`, `pmfRVEntropy_prod_le_add`.
- `pmfCondEntropy`, `pmfCondEntropy_eq_sum_fiberCond`, `pmfCondEntropy_of_determined`,
  `pmfCondEntropy_prod_le_add`, `pmfCondEntropy_prod_left`.
- `pmfMutualInfo`, `pmfMutualInfo_channelJointPMF`, `pmfMutualInfo_eq_zero_of_indep`,
  `pmfMutualInfo_prod_right`, `pmfMutualInfo_prod_left`.
- `pmfCondMutualInfo`, `pmfCondMutualInfo_eq_sum_fiberCond`, `pmfCondMutualInfo_prod_right`,
  `pmfCondMutualInfo_eq_zero_of_fiber_indep`.

## Source correspondence

In `main.tex`:
- Section 1 (`Notation`, lines 72–75): `pmfRVEntropy`, `pmfCondEntropy`, `pmfMutualInfo`,
  `pmfCondMutualInfo` (all entropic quantities to base $2$).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_18727

/-! ### Base-$2$ random-variable entropy, conditional entropy, and mutual information on `PMF` -/

section PMFInformationCalculus

variable {Ω α β γ δ α' β' γ' : Type*}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [Fintype α'] [Fintype β'] [Fintype γ']

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Base-$2$ Shannon entropy (in bits) $H(X) = H_{\mathbb{R}}(X_\# p) / \log 2$ of a finite-valued
random variable `X : Ω → α` under `p : PMF Ω`. -/
def pmfRVEntropy (p : PMF Ω) (X : Ω → α) : ℝ :=
  pmfShannonEntropyReal (p.map X) / Real.log 2

/-- Definitional unfolding of `pmfRVEntropy`. -/
lemma pmfRVEntropy_def (p : PMF Ω) (X : Ω → α) :
    pmfRVEntropy p X = pmfShannonEntropyReal (p.map X) / Real.log 2 := by rfl

/-- Base-$2$ random-variable Shannon entropy is nonnegative. -/
theorem pmfRVEntropy_nonneg (p : PMF Ω) (X : Ω → α) : 0 ≤ pmfRVEntropy p X :=
  div_nonneg (pmfShannonEntropyReal_nonneg (p.map X)) log_two_pos.le

/-- Alphabet cardinality upper bound: $H(X) \le \log_2 |\alpha|$. -/
theorem pmfRVEntropy_le_logb_card (p : PMF Ω) (X : Ω → α) :
    pmfRVEntropy p X ≤ Real.logb 2 (Fintype.card α) := by
  rw [pmfRVEntropy_def, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card (p.map X)) log_two_pos.le

/-- Binary random-variable entropy bound: for `X : Ω → Bool`, $H(X) \le 1$. -/
theorem pmfRVEntropy_bool_le_one (p : PMF Ω) (X : Ω → Bool) :
    pmfRVEntropy p X ≤ 1 := by
  refine (pmfRVEntropy_le_logb_card p X).trans_eq ?_
  rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb, div_self log_two_pos.ne']

/-- Base-$2$ Shannon entropy of a constant random variable vanishes. -/
@[simp]
theorem pmfRVEntropy_const (p : PMF Ω) (a : α) :
    pmfRVEntropy p (fun _ : Ω ↦ a) = 0 := by
  rw [pmfRVEntropy_def, show (fun _ : Ω ↦ a) = Function.const Ω a from rfl, PMF.map_const,
    pmfShannonEntropyReal_pure, zero_div]

/-- Post-composition with an arbitrary function does not increase `pmfRVEntropy`:
$H(f(X)) \le H(X)$. -/
theorem pmfRVEntropy_comp_le (p : PMF Ω) (X : Ω → α) (f : α → α') :
    pmfRVEntropy p (f ∘ X) ≤ pmfRVEntropy p X := by
  rw [pmfRVEntropy_def, pmfRVEntropy_def, ← PMF.map_comp]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le (p.map X) f) log_two_pos.le

/-- Post-composition with an injective function preserves `pmfRVEntropy`. -/
theorem pmfRVEntropy_comp_injective (p : PMF Ω) (X : Ω → α) {f : α → α'}
    (hf : Function.Injective f) :
    pmfRVEntropy p (f ∘ X) = pmfRVEntropy p X := by
  rw [pmfRVEntropy_def, pmfRVEntropy_def, ← PMF.map_comp,
    pmfShannonEntropyReal_map_of_injective (p.map X) hf]

/-- Post-composition with an equivalence preserves `pmfRVEntropy`. -/
theorem pmfRVEntropy_comp_equiv (p : PMF Ω) (X : Ω → α) (e : α ≃ α') :
    pmfRVEntropy p (e ∘ X) = pmfRVEntropy p X :=
  pmfRVEntropy_comp_injective p X e.injective

/-- Symmetry of joint base-$2$ random-variable entropy: $H(X, Y) = H(Y, X)$. -/
theorem pmfRVEntropy_prod_comm (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfRVEntropy p (fun ω ↦ (X ω, Y ω)) = pmfRVEntropy p (fun ω ↦ (Y ω, X ω)) :=
  (pmfRVEntropy_comp_equiv p (fun ω ↦ (X ω, Y ω)) (Equiv.prodComm α β)).symm

omit [Fintype α] [Fintype β] in
private lemma map_prod_snd_eq (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    (p.map fun ω ↦ (X ω, Y ω)).map Prod.snd = p.map Y := by
  rw [PMF.map_comp]; rfl

omit [Fintype α] [Fintype β] in
private lemma map_prod_fst_eq (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    (p.map fun ω ↦ (X ω, Y ω)).map Prod.fst = p.map X := by
  rw [PMF.map_comp]; rfl

omit [Fintype α] [Fintype β] in
private lemma fiberCond_map_prod_snd (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (y : β)
    (hy : p.map Y y ≠ 0) :
    (p.map fun ω ↦ (X ω, Y ω)).fiberCond Prod.snd y
        (by rwa [map_prod_snd_eq]) =
      ((p.fiberCond Y y hy).map X).map (fun x ↦ (x, y)) := by
  classical
  ext ⟨x, y'⟩
  rw [PMF.fiberCond_apply, map_prod_snd_eq]
  by_cases hyy : y' = y
  · subst hyy
    have hmem : (x, y') ∈ Prod.snd ⁻¹' ({y'} : Set β) := rfl
    rw [Set.indicator_of_mem hmem]
    symm
    rw [PMF.map_apply, tsum_eq_single x (fun x' hx' ↦ by simp [hx'.symm])]
    simp only [↓reduceIte]
    rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω ↦ ?_
    rw [PMF.fiberCond_apply]
    by_cases hY : Y ω = y'
    · have hmemY : ω ∈ Y ⁻¹' ({y'} : Set β) := hY
      rw [Set.indicator_of_mem hmemY]
      by_cases hX : X ω = x <;> simp [hX, hY]
    · have hnotY : ω ∉ Y ⁻¹' ({y'} : Set β) := hY
      rw [Set.indicator_of_notMem hnotY]
      simp [Ne.symm hY]
  · have hnot : (x, y') ∉ Prod.snd ⁻¹' ({y} : Set β) := hyy
    rw [Set.indicator_of_notMem hnot, zero_mul, PMF.map_apply]
    symm
    refine tsum_eq_zero_iff.mpr fun x' ↦ ?_
    have hne : (x, y') ≠ (x', y) := fun h ↦ hyy (Prod.mk.inj h).2
    simp [hne]

/-- **Fiber decomposition of joint random-variable entropy**:
$H(X, Y) = H(Y) + \sum_{y : \Pr(Y = y) \ne 0} \Pr(Y = y)\, H(X \mid Y = y)$. -/
theorem pmfRVEntropy_prod_eq_add_sum_fiberCond (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfRVEntropy p (fun ω ↦ (X ω, Y ω)) =
      pmfRVEntropy p Y +
        ∑ y : β, if hy : p.map Y y ≠ 0 then
          (p.map Y y).toReal * pmfRVEntropy (p.fiberCond Y y hy) X
        else 0 := by
  let q := p.map fun ω ↦ (X ω, Y ω)
  have hgroup := pmfShannonEntropyReal_grouping q Prod.snd
  have hsnd : q.map Prod.snd = p.map Y := map_prod_snd_eq p X Y
  rw [pmfRVEntropy_def, pmfRVEntropy_def, show p.map (fun ω ↦ (X ω, Y ω)) = q from rfl, hgroup,
    add_div, Finset.sum_div]
  congr 1
  · rw [hsnd]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : p.map Y y ≠ 0
    · have hy' : q.map Prod.snd y ≠ 0 := by rwa [hsnd]
      rw [dite_eq_left hy', dite_eq_left hy, fiberCond_map_prod_snd p X Y y hy, hsnd,
        pmfShannonEntropyReal_map_of_injective _ (fun x₁ x₂ h ↦ (Prod.mk.inj h).1),
        pmfRVEntropy_def, mul_div_assoc]
    · have hy' : ¬ q.map Prod.snd y ≠ 0 := by rwa [hsnd]
      rw [dite_eq_right hy', dite_eq_right hy, zero_div]

/-- Subadditivity of joint random-variable entropy: $H(X, Y) \le H(X) + H(Y)$. -/
theorem pmfRVEntropy_prod_le_add (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfRVEntropy p (fun ω ↦ (X ω, Y ω)) ≤ pmfRVEntropy p X + pmfRVEntropy p Y := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  let q := p.map fun ω ↦ (X ω, Y ω)
  have hfst : q.toMeasure.map Prod.fst = (p.map X).toMeasure := by
    rw [PMF.toMeasure_map Prod.fst q Measurable.of_discrete, map_prod_fst_eq]
  have hsnd : q.toMeasure.map Prod.snd = (p.map Y).toMeasure := by
    rw [PMF.toMeasure_map Prod.snd q Measurable.of_discrete, map_prod_snd_eq]
  have hid : q.toMeasure.map (fun z : α × β ↦ (z.1, z.2)) = q.toMeasure := Measure.map_id
  have hle := shannonEntropyRVReal_prod_le_add (P := q.toMeasure)
    (U := Prod.fst) (V := Prod.snd)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    hfst, hsnd, hid, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure] at hle
  rw [pmfRVEntropy_def, pmfRVEntropy_def, pmfRVEntropy_def, ← add_div]
  exact div_le_div_of_nonneg_right hle log_two_pos.le

/-- Base-$2$ conditional Shannon entropy $H(X \mid Y) = H(X, Y) - H(Y)$ of `X : Ω → α` given
`Y : Ω → β` under `p : PMF Ω`. -/
def pmfCondEntropy (p : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  pmfRVEntropy p (fun ω ↦ (X ω, Y ω)) - pmfRVEntropy p Y

/-- Definitional unfolding of `pmfCondEntropy`. -/
lemma pmfCondEntropy_def (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfCondEntropy p X Y = pmfRVEntropy p (fun ω ↦ (X ω, Y ω)) - pmfRVEntropy p Y := by rfl

/-- Fiber decomposition of base-$2$ conditional entropy:
$H(X \mid Y) = \sum_{y : \Pr(Y = y) \ne 0} \Pr(Y = y)\, H(X \mid Y = y)$. -/
theorem pmfCondEntropy_eq_sum_fiberCond (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfCondEntropy p X Y =
      ∑ y : β, if hy : p.map Y y ≠ 0 then
        (p.map Y y).toReal * pmfRVEntropy (p.fiberCond Y y hy) X
      else 0 := by
  rw [pmfCondEntropy_def, pmfRVEntropy_prod_eq_add_sum_fiberCond, add_sub_cancel_left]

/-- Base-$2$ conditional entropy is nonnegative: $0 \le H(X \mid Y)$. -/
theorem pmfCondEntropy_nonneg (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ pmfCondEntropy p X Y := by
  rw [pmfCondEntropy_eq_sum_fiberCond]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs with hy
  · exact mul_nonneg ENNReal.toReal_nonneg (pmfRVEntropy_nonneg _ _)
  · exact le_rfl

/-- Conditioning does not increase entropy: $H(X \mid Y) \le H(X)$. -/
theorem pmfCondEntropy_le_pmfRVEntropy (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfCondEntropy p X Y ≤ pmfRVEntropy p X := by
  rw [pmfCondEntropy_def]
  linarith [pmfRVEntropy_prod_le_add p X Y]

/-- If `X` is a deterministic function `f ∘ Y` on `p.support`, then $H(X \mid Y) = 0$. -/
theorem pmfCondEntropy_of_determined (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (f : β → α)
    (h : ∀ ω ∈ p.support, X ω = f (Y ω)) :
    pmfCondEntropy p X Y = 0 := by
  rw [pmfCondEntropy_eq_sum_fiberCond]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  split_ifs with hy
  · have hmap : (p.fiberCond Y y hy).map X = PMF.pure (f y) := by
      have hsupp : ((p.fiberCond Y y hy).map X).support ⊆ {f y} := by
        rintro a ha
        rw [PMF.mem_support_map_iff] at ha
        rcases ha with ⟨ω, hω, rfl⟩
        rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff] at hω
        rw [Set.mem_singleton_iff, h ω hω.2, hω.1]
      obtain ⟨a, ha⟩ := ((p.fiberCond Y y hy).map X).support_nonempty
      have haf : a = f y := Set.mem_singleton_iff.mp (hsupp ha)
      have h1 : (p.fiberCond Y y hy).map X (f y) = 1 :=
        (((p.fiberCond Y y hy).map X).apply_eq_one_iff (f y)).mpr
          (Set.Subset.antisymm hsupp (Set.singleton_subset_iff.mpr (haf ▸ ha)))
      ext x
      by_cases hx : x = f y
      · subst hx; simp [h1]
      · have hnot : x ∉ ((p.fiberCond Y y hy).map X).support := fun hx' ↦
          hx (Set.mem_singleton_iff.mp (hsupp hx'))
        simp [(((p.fiberCond Y y hy).map X).apply_eq_zero_iff x).mpr hnot, PMF.pure_apply, hx]
    rw [pmfRVEntropy_def, hmap, pmfShannonEntropyReal_pure, zero_div, mul_zero]
  · rfl

/-- Conditioning a random variable on itself gives zero conditional entropy: $H(X \mid X) = 0$. -/
@[simp, grind =]
theorem pmfCondEntropy_self (p : PMF Ω) (X : Ω → α) :
    pmfCondEntropy p X X = 0 :=
  pmfCondEntropy_of_determined p X X id fun _ _ ↦ rfl

/-- Conditional subadditivity: $H(X, Y \mid Z) \le H(X \mid Z) + H(Y \mid Z)$. -/
theorem pmfCondEntropy_prod_le_add (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    pmfCondEntropy p (fun ω ↦ (X ω, Y ω)) Z ≤
      pmfCondEntropy p X Z + pmfCondEntropy p Y Z := by
  rw [pmfCondEntropy_eq_sum_fiberCond, pmfCondEntropy_eq_sum_fiberCond,
    pmfCondEntropy_eq_sum_fiberCond, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  split_ifs with hz
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (pmfRVEntropy_prod_le_add (p.fiberCond Z z hz) X Y) ENNReal.toReal_nonneg
  · simp

/-- Invariance of `pmfCondEntropy` under post-composition of the target variable with an
equivalence. -/
theorem pmfCondEntropy_comp_equiv_left (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (e : α ≃ α') :
    pmfCondEntropy p (e ∘ X) Y = pmfCondEntropy p X Y := by
  rw [pmfCondEntropy_def, pmfCondEntropy_def]
  have heq : (fun ω ↦ ((e ∘ X) ω, Y ω)) = (e.prodCongr (Equiv.refl β)) ∘ (fun ω ↦ (X ω, Y ω)) :=
    rfl
  rw [heq, pmfRVEntropy_comp_equiv]

/-- Invariance of `pmfCondEntropy` under post-composition of the conditioning variable with an
equivalence. -/
theorem pmfCondEntropy_comp_equiv_right (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (e : β ≃ β') :
    pmfCondEntropy p X (e ∘ Y) = pmfCondEntropy p X Y := by
  rw [pmfCondEntropy_def, pmfCondEntropy_def, pmfRVEntropy_comp_equiv p Y e]
  have heq : (fun ω ↦ (X ω, (e ∘ Y) ω)) = ((Equiv.refl α).prodCongr e) ∘ (fun ω ↦ (X ω, Y ω)) :=
    rfl
  rw [heq, pmfRVEntropy_comp_equiv]

/-- Symmetry of the conditioning pair in `pmfCondEntropy`: $H(X \mid Y, Z) = H(X \mid Z, Y)$. -/
theorem pmfCondEntropy_prod_comm_right (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    pmfCondEntropy p X (fun ω ↦ (Y ω, Z ω)) = pmfCondEntropy p X (fun ω ↦ (Z ω, Y ω)) :=
  (pmfCondEntropy_comp_equiv_right p X (fun ω ↦ (Y ω, Z ω)) (Equiv.prodComm β γ)).symm

/-- Conditional chain rule: $H(X, Y \mid Z) = H(Y \mid Z) + H(X \mid Y, Z)$. -/
theorem pmfCondEntropy_prod_left (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    pmfCondEntropy p (fun ω ↦ (X ω, Y ω)) Z =
      pmfCondEntropy p Y Z + pmfCondEntropy p X (fun ω ↦ (Y ω, Z ω)) := by
  rw [pmfCondEntropy_def, pmfCondEntropy_def, pmfCondEntropy_def]
  have hassoc : pmfRVEntropy p (fun ω ↦ ((X ω, Y ω), Z ω)) =
      pmfRVEntropy p (fun ω ↦ (X ω, Y ω, Z ω)) :=
    (pmfRVEntropy_comp_equiv p (fun ω ↦ ((X ω, Y ω), Z ω)) (Equiv.prodAssoc α β γ)).symm
  linarith

/-- Base-$2$ mutual information $I(X; Y) = H(X) + H(Y) - H(X, Y)$ of `X : Ω → α` and `Y : Ω → β`
under `p : PMF Ω`. -/
def pmfMutualInfo (p : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  pmfRVEntropy p X + pmfRVEntropy p Y - pmfRVEntropy p (fun ω ↦ (X ω, Y ω))

/-- Definitional unfolding of `pmfMutualInfo`. -/
lemma pmfMutualInfo_def (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfMutualInfo p X Y =
      pmfRVEntropy p X + pmfRVEntropy p Y - pmfRVEntropy p (fun ω ↦ (X ω, Y ω)) := by rfl

/-- Symmetry of mutual information: $I(X; Y) = I(Y; X)$. -/
theorem pmfMutualInfo_comm (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfMutualInfo p X Y = pmfMutualInfo p Y X := by
  rw [pmfMutualInfo_def, pmfMutualInfo_def, pmfRVEntropy_prod_comm]; ring

/-- First conditional-entropy representation: $I(X; Y) = H(X) - H(X \mid Y)$. -/
theorem pmfMutualInfo_eq_sub_pmfCondEntropy (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfMutualInfo p X Y = pmfRVEntropy p X - pmfCondEntropy p X Y := by
  rw [pmfMutualInfo_def, pmfCondEntropy_def]; ring

/-- Second conditional-entropy representation: $I(X; Y) = H(Y) - H(Y \mid X)$. -/
theorem pmfMutualInfo_eq_sub_pmfCondEntropy_right (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfMutualInfo p X Y = pmfRVEntropy p Y - pmfCondEntropy p Y X := by
  rw [pmfMutualInfo_comm, pmfMutualInfo_eq_sub_pmfCondEntropy]

/-- Base-$2$ mutual information is nonnegative: $0 \le I(X; Y)$. -/
theorem pmfMutualInfo_nonneg (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ pmfMutualInfo p X Y := by
  rw [pmfMutualInfo_def]
  linarith [pmfRVEntropy_prod_le_add p X Y]

/-- Mutual information is bounded above by the first marginal entropy: $I(X; Y) \le H(X)$. -/
theorem pmfMutualInfo_le_left (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfMutualInfo p X Y ≤ pmfRVEntropy p X := by
  rw [pmfMutualInfo_eq_sub_pmfCondEntropy]
  linarith [pmfCondEntropy_nonneg p X Y]

/-- Mutual information is bounded above by the second marginal entropy: $I(X; Y) \le H(Y)$. -/
theorem pmfMutualInfo_le_right (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfMutualInfo p X Y ≤ pmfRVEntropy p Y := by
  rw [pmfMutualInfo_comm]
  exact pmfMutualInfo_le_left p Y X

/-- Bridge from `pmfMutualInfo` on `channelJointPMF q W` to `channelMutualInfo q W`. -/
theorem pmfMutualInfo_channelJointPMF (q : PMF α) (W : DiscreteChannel α β) :
    pmfMutualInfo (channelJointPMF q W) Prod.fst Prod.snd = channelMutualInfo q W := by
  rw [pmfMutualInfo_def, pmfRVEntropy_def, pmfRVEntropy_def, pmfRVEntropy_def,
    map_fst_channelJointPMF, map_snd_channelJointPMF,
    show (channelJointPMF q W).map (fun ω ↦ (ω.1, ω.2)) = channelJointPMF q W from
      PMF.map_id (channelJointPMF q W),
    pmfShannonEntropyReal_channelJointPMF, channelMutualInfo_def]
  ring

/-- If $(X, Y)$ has product distribution $(X_\# p) \otimes (Y_\# p)$, then $I(X; Y) = 0$. -/
theorem pmfMutualInfo_eq_zero_of_indep (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (hind : p.map (fun ω ↦ (X ω, Y ω)) =
      (p.map X).bind (fun x ↦ (p.map Y).map (Prod.mk x))) :
    pmfMutualInfo p X Y = 0 := by
  have hjoint : p.map (fun ω ↦ (X ω, Y ω)) =
      channelJointPMF (p.map X) (fun _ : α ↦ p.map Y) := hind
  have hent := pmfShannonEntropyReal_channelJointPMF (p.map X) (fun _ : α ↦ p.map Y)
  rw [← Finset.sum_mul, (p.map X).sum_toReal_eq_one, one_mul] at hent
  rw [pmfMutualInfo_def, pmfRVEntropy_def, pmfRVEntropy_def, pmfRVEntropy_def, hjoint, hent]
  ring

/-- Base-$2$ conditional mutual information $I(X; Y \mid Z) = H(X \mid Z) - H(X \mid Y, Z)$
of `X : Ω → α` and `Y : Ω → β` given `Z : Ω → γ` under `p : PMF Ω`. -/
def pmfCondMutualInfo (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  pmfCondEntropy p X Z - pmfCondEntropy p X (fun ω ↦ (Y ω, Z ω))

/-- Definitional unfolding of `pmfCondMutualInfo`. -/
lemma pmfCondMutualInfo_def (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    pmfCondMutualInfo p X Y Z =
      pmfCondEntropy p X Z - pmfCondEntropy p X (fun ω ↦ (Y ω, Z ω)) := by rfl

/-- Four-entropy expansion of conditional mutual information:
$I(X; Y \mid Z) = H(X, Z) + H(Y, Z) - H(X, Y, Z) - H(Z)$. -/
theorem pmfCondMutualInfo_eq_entropies (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    pmfCondMutualInfo p X Y Z =
      pmfRVEntropy p (fun ω ↦ (X ω, Z ω)) + pmfRVEntropy p (fun ω ↦ (Y ω, Z ω)) -
        pmfRVEntropy p (fun ω ↦ (X ω, Y ω, Z ω)) - pmfRVEntropy p Z := by
  rw [pmfCondMutualInfo_def, pmfCondEntropy_def, pmfCondEntropy_def]; ring

/-- Conditional-entropy sum-difference identity:
$I(X; Y \mid Z) = H(X \mid Z) + H(Y \mid Z) - H(X, Y \mid Z)$. -/
theorem pmfCondMutualInfo_eq_add_sub_pmfCondEntropy (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) :
    pmfCondMutualInfo p X Y Z =
      pmfCondEntropy p X Z + pmfCondEntropy p Y Z -
        pmfCondEntropy p (fun ω ↦ (X ω, Y ω)) Z := by
  rw [pmfCondMutualInfo_def, pmfCondEntropy_prod_left]; ring

/-- Symmetry of conditional mutual information in its first two arguments:
$I(X; Y \mid Z) = I(Y; X \mid Z)$. -/
theorem pmfCondMutualInfo_comm (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    pmfCondMutualInfo p X Y Z = pmfCondMutualInfo p Y X Z := by
  rw [pmfCondMutualInfo_eq_add_sub_pmfCondEntropy, pmfCondMutualInfo_eq_add_sub_pmfCondEntropy]
  have hswap : pmfCondEntropy p (fun ω ↦ (X ω, Y ω)) Z =
      pmfCondEntropy p (fun ω ↦ (Y ω, X ω)) Z :=
    (pmfCondEntropy_comp_equiv_left p (fun ω ↦ (X ω, Y ω)) Z (Equiv.prodComm α β)).symm
  rw [hswap]; ring

/-- Fiber decomposition of conditional mutual information:
$I(X; Y \mid Z) = \sum_{z : \Pr(Z = z) \ne 0} \Pr(Z = z)\, I(X; Y \mid Z = z)$. -/
theorem pmfCondMutualInfo_eq_sum_fiberCond (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    pmfCondMutualInfo p X Y Z =
      ∑ z : γ, if hz : p.map Z z ≠ 0 then
        (p.map Z z).toReal * pmfMutualInfo (p.fiberCond Z z hz) X Y
      else 0 := by
  rw [pmfCondMutualInfo_eq_add_sub_pmfCondEntropy,
    pmfCondEntropy_eq_sum_fiberCond p X Z,
    pmfCondEntropy_eq_sum_fiberCond p Y Z,
    pmfCondEntropy_eq_sum_fiberCond p (fun ω ↦ (X ω, Y ω)) Z,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hz
  · rw [pmfMutualInfo_def]; ring
  · ring

/-- Base-$2$ conditional mutual information is nonnegative: $0 \le I(X; Y \mid Z)$. -/
theorem pmfCondMutualInfo_nonneg (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ pmfCondMutualInfo p X Y Z := by
  rw [pmfCondMutualInfo_eq_sum_fiberCond]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  split_ifs with hz
  · exact mul_nonneg ENNReal.toReal_nonneg (pmfMutualInfo_nonneg _ _ _)
  · exact le_rfl

/-- Conditioning on an additional variable does not increase conditional entropy:
$H(X \mid Y, Z) \le H(X \mid Z)$. -/
theorem pmfCondEntropy_prod_right_le (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    pmfCondEntropy p X (fun ω ↦ (Y ω, Z ω)) ≤ pmfCondEntropy p X Z := by
  have h := pmfCondMutualInfo_nonneg p X Y Z
  rw [pmfCondMutualInfo_def] at h
  linarith

/-- Right chain rule for mutual information:
$I(X; Y, Z) = I(X; Y) + I(X; Z \mid Y)$. -/
theorem pmfMutualInfo_prod_right (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    pmfMutualInfo p X (fun ω ↦ (Y ω, Z ω)) =
      pmfMutualInfo p X Y + pmfCondMutualInfo p X Z Y := by
  rw [pmfMutualInfo_eq_sub_pmfCondEntropy, pmfMutualInfo_eq_sub_pmfCondEntropy,
    pmfCondMutualInfo_def, pmfCondEntropy_prod_comm_right p X Z Y]
  ring

/-- Left chain rule for mutual information:
$I(X, Y; Z) = I(Y; Z) + I(X; Z \mid Y)$. -/
theorem pmfMutualInfo_prod_left (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    pmfMutualInfo p (fun ω ↦ (X ω, Y ω)) Z =
      pmfMutualInfo p Y Z + pmfCondMutualInfo p X Z Y := by
  rw [pmfMutualInfo_eq_sub_pmfCondEntropy_right, pmfMutualInfo_eq_sub_pmfCondEntropy_right,
    pmfCondMutualInfo_comm, pmfCondMutualInfo_def]
  ring

/-- Monotonicity of mutual information in a pair on the left: $I(Y; Z) \le I(X, Y; Z)$. -/
theorem pmfMutualInfo_le_prod_left (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    pmfMutualInfo p Y Z ≤ pmfMutualInfo p (fun ω ↦ (X ω, Y ω)) Z := by
  rw [pmfMutualInfo_prod_left]
  linarith [pmfCondMutualInfo_nonneg p X Z Y]

/-- Right chain rule for conditional mutual information:
$I(X; Y, Z \mid W) = I(X; Y \mid W) + I(X; Z \mid Y, W)$. -/
theorem pmfCondMutualInfo_prod_right (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (W : Ω → δ) :
    pmfCondMutualInfo p X (fun ω ↦ (Y ω, Z ω)) W =
      pmfCondMutualInfo p X Y W + pmfCondMutualInfo p X Z (fun ω ↦ (Y ω, W ω)) := by
  rw [pmfCondMutualInfo_def, pmfCondMutualInfo_def, pmfCondMutualInfo_def]
  let e : (β × γ) × δ ≃ γ × (β × δ) :=
    (Equiv.prodAssoc β γ δ).trans
      ((Equiv.prodComm β (γ × δ)).trans
        ((Equiv.prodAssoc γ δ β).trans
          ((Equiv.refl γ).prodCongr (Equiv.prodComm δ β))))
  have heq : pmfCondEntropy p X (fun ω ↦ ((Y ω, Z ω), W ω)) =
      pmfCondEntropy p X (fun ω ↦ (Z ω, Y ω, W ω)) :=
    (pmfCondEntropy_comp_equiv_right p X (fun ω ↦ ((Y ω, Z ω), W ω)) e).symm
  rw [heq]; ring

/-- Symmetry of the conditioning pair in `pmfCondMutualInfo`:
$I(X; Y \mid Z, W) = I(X; Y \mid W, Z)$. -/
theorem pmfCondMutualInfo_prod_comm_cond (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (W : Ω → δ) :
    pmfCondMutualInfo p X Y (fun ω ↦ (Z ω, W ω)) =
      pmfCondMutualInfo p X Y (fun ω ↦ (W ω, Z ω)) := by
  rw [pmfCondMutualInfo_def, pmfCondMutualInfo_def, pmfCondEntropy_prod_comm_right p X Z W]
  let e : β × (γ × δ) ≃ β × (δ × γ) := (Equiv.refl β).prodCongr (Equiv.prodComm γ δ)
  have heq : pmfCondEntropy p X (fun ω ↦ (Y ω, Z ω, W ω)) =
      pmfCondEntropy p X (fun ω ↦ (Y ω, W ω, Z ω)) :=
    (pmfCondEntropy_comp_equiv_right p X (fun ω ↦ (Y ω, Z ω, W ω)) e).symm
  rw [heq]

/-- If `X` and `Y` are independent under every fiber law `p.fiberCond Z z hz`, then
$I(X; Y \mid Z) = 0$. -/
theorem pmfCondMutualInfo_eq_zero_of_fiber_indep (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hind : ∀ (z : γ) (hz : p.map Z z ≠ 0),
      (p.fiberCond Z z hz).map (fun ω ↦ (X ω, Y ω)) =
        ((p.fiberCond Z z hz).map X).bind
          (fun x ↦ ((p.fiberCond Z z hz).map Y).map (Prod.mk x))) :
    pmfCondMutualInfo p X Y Z = 0 := by
  rw [pmfCondMutualInfo_eq_sum_fiberCond]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  split_ifs with hz
  · rw [pmfMutualInfo_eq_zero_of_indep (p.fiberCond Z z hz) X Y (hind z hz), mul_zero]
  · rfl

/-- When $I(X; Y \mid Z) = 0$, conditioning on $(Y, Z)$ equals conditioning on $Z$ alone:
$H(X \mid Y, Z) = H(X \mid Z)$. -/
theorem pmfCondEntropy_prod_eq_of_condMutualInfo_eq_zero (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h : pmfCondMutualInfo p X Y Z = 0) :
    pmfCondEntropy p X (fun ω ↦ (Y ω, Z ω)) = pmfCondEntropy p X Z := by
  rw [pmfCondMutualInfo_def] at h; linarith

end PMFInformationCalculus

end Papers.arxiv_2609_18727

end
