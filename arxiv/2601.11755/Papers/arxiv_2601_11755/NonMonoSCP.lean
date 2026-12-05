module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Yixin Chen, Victoria G.
   Crawford, "Bicriteria Algorithms for Submodular Cover with Partition and Fairness
   Constraints", arXiv:2601.11755, https://arxiv.org/abs/2601.11755. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Event
public import Papers.arxiv_2601_11755.KnapsackSCP
public import Papers.arxiv_2601_11755.RandBlockGreedy
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Monotone Submodular Cover Conversion (`alg:conver` and `thm:convert`)

This module formalizes Section 3.1 and Appendix B (`main.tex:375-426, 561-662`) of
*Bicriteria Algorithms for Submodular Cover with Partition and Fairness Constraints*:
converting a randomized bicriteria approximation algorithm for non-monotone SMP into a
high-probability bicriteria approximation algorithm for non-monotone SCP via independent
repetitions (`Cslib.Probability.PMF.iid`) and Markov's inequality on `β f(OPT_g) - f(S)`.

It also formalizes the counterexample
(`convert_rand_counterexample_fractional_cap`) showing that the `β`-extension condition
`IsSMPExtFeasible P p g β S` (`|S ∩ U_j| ≤ β ⌊p_j g⌋`, matching `main.tex:641`) is strictly
necessary: under literal fractional relaxed capacities `|S ∩ U_j| ≤ β p_j g`, both the
decomposition bound `f(A) ≤ β f(OPT_g)` (`main.tex:641-646`) and the high-probability bicriteria
guarantee of `convertRand` (`main.tex:381-384`) fail.

## Main definitions

* `Papers.arxiv_2601_11755.convertRandTrials`: trial count
  `r = max 1 ⌈ln(1/δ) / ln((β - γ + ε) / (β - γ))⌉`.
* `Papers.arxiv_2601_11755.convertRand`: Algorithm `alg:conver` (`convert-rand`) using
  `Cslib.Probability.PMF.iid`.

## Main results

* `Papers.arxiv_2601_11755.submodular_le_mul_opt_of_ext`: `f(S) ≤ β * f(OPT_g)` for any `S` in
  the `β`-extension `IsSMPExtFeasible P p g β`.
* `Papers.arxiv_2601_11755.convert_rand_guarantee`: **Theorem `thm:convert`** (`main.tex:381-384,
  578-662`), sharp repair under `IsSMPExtFeasible`.
* `Papers.arxiv_2601_11755.nonmono_scp_combined_guarantee`: combined SCP corollary
  (`main.tex:425`) composing `convertRand` with `nonmonoBi`.
* `Papers.arxiv_2601_11755.convert_rand_counterexample_fractional_cap`: refutation of the literal
  fractional-capacity version of `main.tex:381-384, 641-646` on a 4-partition modular instance.
-/

public section

namespace Papers.arxiv_2601_11755

open Cslib.Algorithms.Lean.Submodular
open Cslib.Probability.PMF
open scoped ENNReal

/-! ## Extension subadditivity and SMP optimal existence -/

section ExtSubadditivity

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Existence of a maximizer `OPT_g` of `f` over `IsSMPFeasible P p g` when `∀ j, 0 ≤ p j * g`. -/
theorem exists_smp_opt {P : DisjointPartition α ι} (f : Finset α → ℝ)
    {p : ι → ℝ} {g : ℝ} (hpg : ∀ j, 0 ≤ p j * g) :
    ∃ OPT_g : Finset α, IsSMPFeasible P p g OPT_g ∧
      ∀ A : Finset α, IsSMPFeasible P p g A → f A ≤ f OPT_g := by
  classical
  let feas : Finset (Finset α) := P.ground.powerset.filter fun A => IsSMPFeasible P p g A
  have hemp : ∅ ∈ feas := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset _, Finset.empty_subset _, fun j => ?_⟩
    simpa using hpg j
  obtain ⟨OPT_g, hOPT_mem, hOPT_max⟩ := Finset.exists_max_image feas f ⟨∅, hemp⟩
  refine ⟨OPT_g, (Finset.mem_filter.mp hOPT_mem).2, fun A hA => ?_⟩
  exact hOPT_max A (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA.subset, hA⟩)

/-- **Extension decomposition bound (`main.tex:641-646`)**:
Any `S` in the `β`-extension `IsSMPExtFeasible P p g β` (`1 ≤ β`) can be partitioned into `β`
disjoint sets feasible for `IsSMPFeasible P p g`, hence `f S ≤ β * f OPT_g` for any SMP maximizer
`OPT_g` when `f` is submodular with `0 ≤ f ∅`. -/
theorem submodular_le_mul_opt_of_ext {P : DisjointPartition α ι} {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hf0 : 0 ≤ f ∅) {p : ι → ℝ} {g : ℝ}
    (hpg : ∀ j, 0 ≤ p j * g) {β : ℕ} (hβ : 1 ≤ β)
    {OPT_g : Finset α} (hOPT_max : ∀ A : Finset α, IsSMPFeasible P p g A → f A ≤ f OPT_g)
    {S : Finset α} (hS : IsSMPExtFeasible P p g β S) :
    f S ≤ (β : ℝ) * f OPT_g := by
  classical
  have hβpos : 0 < β := by omega
  let A : Fin β → Finset α := fun k =>
    Finset.univ.biUnion fun j : ι =>
      (S ∩ P.part j).filter fun x => ((S ∩ P.part j).toList.idxOf x) % β = k.val
  have hS_eq : S = Finset.univ.biUnion A := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A, Finset.mem_filter,
      Finset.mem_inter]
    constructor
    · intro hxS
      obtain ⟨j, hxj⟩ := P.mem_ground_iff.mp (hS.subset hxS)
      exact ⟨⟨((S ∩ P.part j).toList.idxOf x) % β, Nat.mod_lt _ hβpos⟩, j, ⟨hxS, hxj⟩, rfl⟩
    · rintro ⟨_, _, ⟨hxS, _⟩, _⟩
      exact hxS
  have hA_disj : ∀ k₁ ∈ (Finset.univ : Finset (Fin β)), ∀ k₂ ∈ (Finset.univ : Finset (Fin β)),
      k₁ ≠ k₂ → Disjoint (A k₁) (A k₂) := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => hne ?_
    simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_inter] at hx1 hx2
    obtain ⟨j₁, ⟨_, hxj₁⟩, hmod₁⟩ := hx1
    obtain ⟨j₂, ⟨_, hxj₂⟩, hmod₂⟩ := hx2
    have hj_eq : j₁ = j₂ := by
      by_contra hjne
      exact Finset.disjoint_left.mp (P.pairwise_disjoint hjne) hxj₁ hxj₂
    subst hj_eq
    exact Fin.ext (hmod₁.symm.trans hmod₂)
  have hA_feas : ∀ k : Fin β, IsSMPFeasible P p g (A k) := by
    intro k
    refine ⟨?_, fun j => ?_⟩
    · intro x hx
      rw [hS_eq] at hS
      exact hS.subset (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hx⟩)
    · have hinter : A k ∩ P.part j =
          (S ∩ P.part j).filter fun x => ((S ∩ P.part j).toList.idxOf x) % β = k.val := by
        ext x
        simp only [A, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter]
        constructor
        · rintro ⟨⟨j', ⟨hxS, hxj'⟩, hmod⟩, hxj⟩
          have hj_eq : j' = j := by
            by_contra hjne
            exact Finset.disjoint_left.mp (P.pairwise_disjoint hjne) hxj' hxj
          subst hj_eq
          exact ⟨⟨hxS, hxj⟩, hmod⟩
        · rintro ⟨⟨hxS, hxj⟩, hmod⟩
          exact ⟨⟨j, ⟨hxS, hxj⟩, hmod⟩, hxj⟩
      rw [hinter]
      set L := (S ∩ P.part j).toList
      have hcard_le :
          ((S ∩ P.part j).filter fun x => (L.idxOf x) % β = k.val).card ≤
            Nat.floor (p j * g) := by
        have hmaps : Set.MapsTo (fun x => L.idxOf x / β)
            (((S ∩ P.part j).filter fun x => (L.idxOf x) % β = k.val) : Set α)
            ((Finset.range (Nat.floor (p j * g))) : Set ℕ) := by
          intro x hx
          have hxSj : x ∈ S ∩ P.part j := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
          have hlt_len : L.idxOf x < L.length :=
            List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hxSj)
          have hlen_eq : L.length = (S ∩ P.part j).card := Finset.length_toList _
          have hlt_mul : L.idxOf x < β * Nat.floor (p j * g) := by
            have := hS.cap j
            omega
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt_mul))
        have hinj : Set.InjOn (fun x => L.idxOf x / β)
            (((S ∩ P.part j).filter fun x => (L.idxOf x) % β = k.val) : Set α) := by
          intro x hx y hy hdiv
          have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
          have hidx_eq : L.idxOf x = L.idxOf y := by
            have hq : L.idxOf x / β = L.idxOf y / β := hdiv
            have hr : L.idxOf x % β = L.idxOf y % β := hx'.2.trans hy'.2.symm
            have h1 := Nat.div_add_mod (L.idxOf x) β
            have h2 := Nat.div_add_mod (L.idxOf y) β
            rw [hq, hr] at h1
            omega
          have hxL : L.idxOf x < L.length :=
            List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hx'.1)
          have hyL : L.idxOf y < L.length :=
            List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hy'.1)
          calc x = L[L.idxOf x] := (List.getElem_idxOf hxL).symm
            _ = L[L.idxOf y] := by simp [hidx_eq]
            _ = y := List.getElem_idxOf hyL
        have hle := Finset.card_le_card_of_injOn (fun x => L.idxOf x / β) hmaps hinj
        simpa using hle
      exact (Nat.cast_le.mpr hcard_le).trans (Nat.floor_le (hpg j))
  have huniv_ne : (Finset.univ : Finset (Fin β)).Nonempty :=
    ⟨⟨0, hβpos⟩, Finset.mem_univ _⟩
  calc f S
      = f (Finset.univ.biUnion A) := by rw [← hS_eq]
    _ ≤ ∑ k : Fin β, f (A k) := submodular_subadditive_biUnion hf hf0 huniv_ne A hA_disj
    _ ≤ ∑ _k : Fin β, f OPT_g := Finset.sum_le_sum fun k _ => hOPT_max (A k) (hA_feas k)
    _ = (β : ℝ) * f OPT_g := by simp

/-- Automatic lower bound `1 ≤ v_OPT` for SCP when `∑ j, p j ≤ 1`, `0 ≤ v_OPT`, and `f ∅ < τ`. -/
theorem one_le_vopt_of_scp {P : DisjointPartition α ι} {f : Finset α → ℝ}
    {p : ι → ℝ} {τ v_OPT : ℝ} {OPT : Finset α}
    (hsum_p : ∑ j : ι, p j ≤ 1) (hv_nn : 0 ≤ v_OPT)
    (hOPT : IsSCPFeasible P f p τ v_OPT OPT) (hτ : f ∅ < τ) :
    1 ≤ v_OPT := by
  have hne : OPT.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hOPT
    linarith [hOPT.cover]
  have hcard1 : (1 : ℝ) ≤ (OPT.card : ℝ) := by exact_mod_cast hne.card_pos
  have hcard_le : (OPT.card : ℝ) ≤ v_OPT := by
    have heq : (OPT.card : ℝ) = ∑ j : ι, ((OPT ∩ P.part j).card : ℝ) := by
      exact_mod_cast P.card_eq_sum_inter_part hOPT.smp.subset
    rw [heq]
    calc ∑ j : ι, ((OPT ∩ P.part j).card : ℝ)
        ≤ ∑ j : ι, p j * v_OPT := Finset.sum_le_sum fun j _ => hOPT.smp.cap j
      _ = (∑ j : ι, p j) * v_OPT := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * v_OPT := mul_le_mul_of_nonneg_right hsum_p hv_nn
      _ = v_OPT := one_mul v_OPT
  exact hcard1.trans hcard_le

end ExtSubadditivity

/-! ## Discrete `PMF` outer-measure bridges and `iid` failure product -/

section OuterMeasureHelpers

/-- Bridge between `PMF.toOuterMeasure` and `pmfProb` for distributions supported in `P.ground`. -/
theorem toOuterMeasure_toReal_eq_pmfProb {α ι : Type*} [DecidableEq α] [Fintype ι]
    {P : DisjointPartition α ι} {μ : PMF (Finset α)} (hμ : SupportedInGround P μ)
    (E : Finset α → Prop) [DecidablePred E] :
    (μ.toOuterMeasure {S | E S}).toReal = pmfProb P μ E := by
  rw [PMF.toOuterMeasure_apply, pmfProb_eq, pmfExpect_eq]
  have htsum : (∑' S : Finset α, Set.indicator {S | E S} (fun S => μ S) S) =
      ∑ S ∈ P.ground.powerset, Set.indicator {S | E S} (fun S => μ S) S := by
    refine tsum_eq_sum fun S hS => ?_
    have h0 : μ S = 0 := pmf_apply_eq_zero_of_not_mem_powerset hμ hS
    by_cases hE : E S
    · simp [Set.indicator_of_mem, hE, h0]
    · simp [Set.indicator_of_notMem, hE]
  rw [htsum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hE : E S
    · simp [Set.indicator_of_mem, hE]
    · simp [Set.indicator_of_notMem, hE]
  · intro S _
    by_cases hE : E S
    · simp [Set.indicator_of_mem, hE, μ.apply_ne_top S]
    · simp [Set.indicator_of_notMem, hE]

/-- For `r` independent samples from `μ`, the probability that all `r` samples satisfy `E` equals
`(μ.toOuterMeasure {x | E x}) ^ r`. -/
theorem toOuterMeasure_iid_forall {α : Type*} (μ : PMF α) (E : α → Prop) :
    ∀ r : ℕ,
      (Cslib.Probability.PMF.iid μ r).toOuterMeasure {v : Fin r → α | ∀ i, E (v i)} =
        (μ.toOuterMeasure {x | E x}) ^ r := by
  intro r
  induction r with
  | zero =>
    rw [pow_zero]
    simp only [Cslib.Probability.PMF.iid, PMF.toOuterMeasure_pure_apply]
    have hmem : (Fin.elim0 : Fin 0 → α) ∈ {v : Fin 0 → α | ∀ i, E (v i)} := fun i => Fin.elim0 i
    simp only [hmem, ↓reduceIte]
  | succ r ih =>
    change (μ.bind fun a => (Cslib.Probability.PMF.iid μ r).map (Fin.cons a)).toOuterMeasure
      {v : Fin (r + 1) → α | ∀ i, E (v i)} = (μ.toOuterMeasure {x | E x}) ^ (r + 1)
    rw [PMF.toOuterMeasure_bind_apply, pow_succ']
    conv_rhs => arg 1; rw [PMF.toOuterMeasure_apply]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [PMF.toOuterMeasure_map_apply]
    by_cases ha : E a
    · have hpre : (Fin.cons a) ⁻¹' {v : Fin (r + 1) → α | ∀ i, E (v i)} =
          {w : Fin r → α | ∀ i, E (w i)} := by
        ext w
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · intro h i
          simpa using h i.succ
        · intro h i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using ha
          · simpa using h j
      rw [hpre, ih, Set.indicator_of_mem (show a ∈ {x | E x} from ha)]
    · have hpre : (Fin.cons a) ⁻¹' {v : Fin (r + 1) → α | ∀ i, E (v i)} = ∅ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact ha (by simpa using h 0)
      rw [hpre, Set.indicator_of_notMem (show a ∉ {x | E x} from ha)]
      simp

end OuterMeasureHelpers

/-! ## Algorithm `alg:conver` (`convert-rand`) and Theorem `thm:convert` -/

section ConvertRand

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Single-trial Markov failure probability bound (`main.tex:628-651`):
if `μ` is supported in the `β`-extension `IsSMPExtFeasible P p g β` and achieves expected value
`≥ γ f(O)` against every `O` in `IsSMPFeasible P p g`, then for any `OPT ∈ IsSMPFeasible P p g`
with `τ ≤ f OPT`,
`P(f(S) < (γ - ε) τ) ≤ (β - γ) / (β - γ + ε)`. -/
theorem single_trial_fail_prob_le {P : DisjointPartition α ι} {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hf_nonneg : ∀ S ⊆ P.ground, 0 ≤ f S)
    {p : ι → ℝ} {g τ γ ε : ℝ} {β : ℕ}
    (hpg : ∀ j, 0 ≤ p j * g) (hβ : 1 ≤ β)
    (hγε : ε ≤ γ) (hγβ : γ < (β : ℝ)) (hε0 : 0 < ε)
    {OPT : Finset α} (hOPT : IsSMPFeasible P p g OPT) (hτ : τ ≤ f OPT)
    {μ : PMF (Finset α)}
    (hsupp_ext : ∀ S ∈ μ.support, IsSMPExtFeasible P p g β S)
    (hmean : ∀ O : Finset α, IsSMPFeasible P p g O → γ * f O ≤ pmfExpect P μ f) :
    (μ.toOuterMeasure {S | f S < (γ - ε) * τ}).toReal ≤
      ((β : ℝ) - γ) / ((β : ℝ) - γ + ε) := by
  classical
  have hsupp : SupportedInGround P μ := ⟨fun S hS => (hsupp_ext S hS).subset⟩
  rw [toOuterMeasure_toReal_eq_pmfProb hsupp]
  obtain ⟨OPT_g, hOPT_g_feas, hOPT_g_max⟩ := exists_smp_opt f hpg
  have hf0 : 0 ≤ f ∅ := hf_nonneg ∅ (Finset.empty_subset _)
  have hfOPT_g_nn : 0 ≤ f OPT_g := hf_nonneg OPT_g hOPT_g_feas.subset
  have hτ_le_optg : τ ≤ f OPT_g := hτ.trans (hOPT_g_max OPT hOPT)
  by_cases hopt0 : f OPT_g = 0
  · -- When `f OPT_g = 0`, `(γ - ε) * τ ≤ 0 ≤ f S` on support, so failure probability is `0`.
    have hprob0 : pmfProb P μ (fun S => f S < (γ - ε) * τ) = 0 := by
      have hle0 : pmfProb P μ (fun S => f S < (γ - ε) * τ) ≤ 0 := by
        rw [pmfProb_eq]
        calc pmfExpect P μ (fun S => if f S < (γ - ε) * τ then (1 : ℝ) else 0)
            ≤ pmfExpect P μ (fun _ => 0) := by
              refine pmfExpect_mono_on_support fun S hS => ?_
              have hSnn : 0 ≤ f S := hf_nonneg S (hsupp.subset S hS)
              have hthr : (γ - ε) * τ ≤ 0 := by nlinarith
              have hnot : ¬ f S < (γ - ε) * τ := by linarith
              simp [hnot]
          _ = 0 := pmfExpect_const hsupp 0
      exact le_antisymm hle0 (pmfProb_nonneg P μ _)
    rw [hprob0]
    exact div_nonneg (by linarith) (by linarith)
  · have hopt_pos : 0 < f OPT_g := lt_of_le_of_ne hfOPT_g_nn (Ne.symm hopt0)
    let Z : Finset α → ℝ := fun S => (β : ℝ) * f OPT_g - f S
    have hZ_nn : ∀ S ∈ μ.support, 0 ≤ Z S := fun S hS => by
      have hle := submodular_le_mul_opt_of_ext hf hf0 hpg hβ hOPT_g_max (hsupp_ext S hS)
      dsimp only [Z]
      linarith
    have hZ_mean : pmfExpect P μ Z ≤ ((β : ℝ) - γ) * f OPT_g := by
      have heq : pmfExpect P μ Z = (β : ℝ) * f OPT_g - pmfExpect P μ f := by
        dsimp only [Z]
        rw [pmfExpect_sub, pmfExpect_const hsupp]
      have hγ_opt : γ * f OPT_g ≤ pmfExpect P μ f := hmean OPT_g hOPT_g_feas
      linarith
    let c : ℝ := ((β : ℝ) - γ + ε) * f OPT_g
    have hc_pos : 0 < c := mul_pos (by linarith) hopt_pos
    have hmono : pmfProb P μ (fun S => f S < (γ - ε) * τ) ≤
        pmfProb P μ (fun S => c ≤ Z S) := by
      refine pmfProb_mono fun S _ hlt => ?_
      have hthr : (γ - ε) * τ ≤ (γ - ε) * f OPT_g :=
        mul_le_mul_of_nonneg_left hτ_le_optg (by linarith)
      dsimp only [c, Z]
      linarith
    have hmarkov := pmfProb_markov (P := P) hZ_nn c
    have hmul_le : c * pmfProb P μ (fun S => f S < (γ - ε) * τ) ≤ ((β : ℝ) - γ) * f OPT_g :=
      (mul_le_mul_of_nonneg_left hmono hc_pos.le).trans (hmarkov.trans hZ_mean)
    rw [le_div_iff₀ (by linarith : 0 < (β : ℝ) - γ + ε)]
    have hmul_le' : pmfProb P μ (fun S => f S < (γ - ε) * τ) * c ≤ ((β : ℝ) - γ) * f OPT_g := by
      linarith
    have hdiv := (le_div_iff₀ hc_pos).mpr hmul_le'
    have hratio : ((β : ℝ) - γ) * f OPT_g / c = ((β : ℝ) - γ) / ((β : ℝ) - γ + ε) := by
      dsimp only [c]
      have hne1 : f OPT_g ≠ 0 := hopt_pos.ne'
      have hne2 : (β : ℝ) - γ + ε ≠ 0 := by linarith
      field_simp
    rw [hratio] at hdiv
    exact (le_div_iff₀ (by linarith : 0 < (β : ℝ) - γ + ε)).mp hdiv

/-- Number of independent SMP repetitions per budget guess in `alg:conver` (`main.tex:566`):
`r = max 1 ⌈ln(1/δ) / ln((β - γ + ε) / (β - γ))⌉`. -/
noncomputable def convertRandTrials (γ : ℝ) (β : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.log (1 / δ) / Real.log (((β : ℝ) - γ + ε) / ((β : ℝ) - γ))))

/-- The trial count `convertRandTrials γ β ε δ` satisfies `((β - γ)/(β - γ + ε))^r ≤ δ`. -/
theorem convertRandTrials_pow_le {γ ε δ : ℝ} {β : ℕ}
    (hγβ : γ < (β : ℝ)) (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    (((β : ℝ) - γ) / ((β : ℝ) - γ + ε)) ^ (convertRandTrials γ β ε δ) ≤ δ := by
  set r := convertRandTrials γ β ε δ
  have hnum_pos : 0 < (β : ℝ) - γ := by linarith
  have hden_pos : 0 < (β : ℝ) - γ + ε := by linarith
  have hratio_gt1 : 1 < ((β : ℝ) - γ + ε) / ((β : ℝ) - γ) := by
    rw [one_lt_div hnum_pos]
    linarith
  have hlog_pos : 0 < Real.log (((β : ℝ) - γ + ε) / ((β : ℝ) - γ)) :=
    Real.log_pos hratio_gt1
  have hr_ge : Real.log (1 / δ) / Real.log (((β : ℝ) - γ + ε) / ((β : ℝ) - γ)) ≤ (r : ℝ) := by
    dsimp only [r, convertRandTrials]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hlog_le : Real.log (1 / δ) ≤
      (r : ℝ) * Real.log (((β : ℝ) - γ + ε) / ((β : ℝ) - γ)) := by
    have := (div_le_iff₀ hlog_pos).mp hr_ge
    linarith
  have hlog_pow : Real.log (1 / δ) ≤ Real.log ((((β : ℝ) - γ + ε) / ((β : ℝ) - γ)) ^ r) := by
    rw [Real.log_pow]
    exact hlog_le
  have hexp_le : 1 / δ ≤ (((β : ℝ) - γ + ε) / ((β : ℝ) - γ)) ^ r := by
    have h1 : Real.exp (Real.log (1 / δ)) ≤
        Real.exp (Real.log ((((β : ℝ) - γ + ε) / ((β : ℝ) - γ)) ^ r)) :=
      Real.exp_le_exp.mpr hlog_pow
    rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h1
    exact h1
  have hinv : (((β : ℝ) - γ) / ((β : ℝ) - γ + ε)) ^ r =
      ((((β : ℝ) - γ + ε) / ((β : ℝ) - γ)) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv]
  have h1 : ((((β : ℝ) - γ + ε) / ((β : ℝ) - γ)) ^ r)⁻¹ ≤ (1 / δ)⁻¹ :=
    inv_anti₀ (by positivity) hexp_le
  simpa using h1

/-- Deterministic selector returning the first trial in `v : Fin r → Finset α` attaining
`thresh ≤ f (v i)` (if any). -/
noncomputable def pickFirstGood {r : ℕ} (f : Finset α → ℝ) (thresh : ℝ)
    (v : Fin r → Finset α) : Option (Finset α) :=
  @dite _ (∃ i : Fin r, thresh ≤ f (v i)) (Classical.propDecidable _)
    (fun h => some (v (Classical.choose h))) (fun _ => none)

/-- Recursive geometric-guess loop for Algorithm `alg:conver` (`main.tex:561-575`).
Runs `r` independent trials (`Cslib.Probability.PMF.iid`) at guesses `g = (1 + α)^k` for
`k = start, start + 1, ..., start + fuel`, stopping at the first guess where some trial attains
`thresh ≤ f S`, and returning `(S, β * g, k)`. -/
noncomputable def convertRandAux (alg : ℝ → PMF (Finset α)) (f : Finset α → ℝ)
    (α_g thresh : ℝ) (β r : ℕ) : ℕ → ℕ → PMF (Finset α × ℝ × ℕ)
  | 0, k =>
    (Cslib.Probability.PMF.iid (alg ((1 + α_g) ^ k)) r).map fun v =>
      match pickFirstGood f thresh v with
      | some S => (S, (β : ℝ) * (1 + α_g) ^ k, k)
      | none => (∅, (β : ℝ) * (1 + α_g) ^ k, k)
  | fuel + 1, k =>
    (Cslib.Probability.PMF.iid (alg ((1 + α_g) ^ k)) r).bind fun v =>
      match pickFirstGood f thresh v with
      | some S => PMF.pure (S, (β : ℝ) * (1 + α_g) ^ k, k)
      | none => convertRandAux alg f α_g thresh β r fuel (k + 1)

/-- **Algorithm `alg:conver` (`convert-rand`, `main.tex:561-575`)**:
starts at `g = (1 + α)^1`, runs `r = convertRandTrials γ β ε δ` independent SMP trials per
geometric guess up to `maxSteps + 1` guesses, and returns `(S, v_S, k)` where `v_S = β (1 + α)^k`
and `k` is the guess index at termination. -/
noncomputable def convertRand (alg : ℝ → PMF (Finset α)) (f : Finset α → ℝ)
    (α_g γ ε δ τ : ℝ) (β maxSteps : ℕ) : PMF (Finset α × ℝ × ℕ) :=
  convertRandAux alg f α_g ((γ - ε) * τ) β (convertRandTrials γ β ε δ) maxSteps 1

omit [DecidableEq α] in
private theorem convertRandAux_succ (alg : ℝ → PMF (Finset α)) (f : Finset α → ℝ)
    (α_g thresh : ℝ) (β r fuel k : ℕ) :
    convertRandAux alg f α_g thresh β r (fuel + 1) k =
      (Cslib.Probability.PMF.iid (alg ((1 + α_g) ^ k)) r).bind fun v =>
        match pickFirstGood f thresh v with
        | some S => PMF.pure (S, (β : ℝ) * (1 + α_g) ^ k, k)
        | none => convertRandAux alg f α_g thresh β r fuel (k + 1) := rfl

omit [DecidableEq α] in
private theorem pickFirstGood_eq_some {r : ℕ} {f : Finset α → ℝ} {thresh : ℝ}
    {v : Fin r → Finset α} {S : Finset α} (h : pickFirstGood f thresh v = some S) :
    ∃ i : Fin r, v i = S ∧ thresh ≤ f S := by
  classical
  dsimp only [pickFirstGood] at h
  split_ifs at h with hex
  injection h with hS
  exact ⟨Classical.choose hex, hS, hS ▸ Classical.choose_spec hex⟩

omit [DecidableEq α] in
private theorem pickFirstGood_eq_none_iff {r : ℕ} {f : Finset α → ℝ} {thresh : ℝ}
    {v : Fin r → Finset α} :
    pickFirstGood f thresh v = none ↔ ∀ i : Fin r, f (v i) < thresh := by
  classical
  dsimp only [pickFirstGood]
  split_ifs with hex
  · constructor
    · intro h; cases h
    · intro hall
      obtain ⟨i, hi⟩ := hex
      exact absurd hi (not_le.mpr (hall i))
  · constructor
    · intro _ i
      exact lt_of_not_ge fun hge => hex ⟨i, hge⟩
    · intro _; rfl

omit [DecidableEq α] in
private theorem convertRandAux_fail_le {alg : ℝ → PMF (Finset α)} {f : Finset α → ℝ}
    {α_g thresh : ℝ} {β r : ℕ} :
    ∀ (fuel start k_star : ℕ),
      start ≤ k_star → k_star ≤ start + fuel →
      let Good : Set (Finset α × ℝ × ℕ) := {res |
        start ≤ res.2.2 ∧ res.2.2 ≤ k_star ∧
        res.1 ∈ (alg ((1 + α_g) ^ res.2.2)).support ∧
        res.2.1 = (β : ℝ) * (1 + α_g) ^ res.2.2 ∧
        thresh ≤ f res.1}
      (convertRandAux alg f α_g thresh β r fuel start).toOuterMeasure Goodᶜ ≤
        ((alg ((1 + α_g) ^ k_star)).toOuterMeasure {S | f S < thresh}) ^ r := by
  intro fuel
  induction fuel with
  | zero =>
    intro start k_star h1 h2
    have heq : k_star = start := by omega
    subst k_star
    dsimp only [convertRandAux]
    set μ := Cslib.Probability.PMF.iid (alg ((1 + α_g) ^ start)) r
    set Good : Set (Finset α × ℝ × ℕ) := {res |
      start ≤ res.2.2 ∧ res.2.2 ≤ start ∧
      res.1 ∈ (alg ((1 + α_g) ^ res.2.2)).support ∧
      res.2.1 = (β : ℝ) * (1 + α_g) ^ res.2.2 ∧
      thresh ≤ f res.1}
    rw [PMF.toOuterMeasure_map_apply, ← toOuterMeasure_iid_forall]
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun v => ?_
    by_cases hv : v ∈ μ.support
    · by_cases hnone : pickFirstGood f thresh v = none
      · have hall : ∀ i : Fin r, f (v i) < thresh := pickFirstGood_eq_none_iff.mp hnone
        rw [Set.indicator_of_mem
          (show v ∈ {w : Fin r → Finset α | ∀ i, f (w i) < thresh} from hall)]
        exact Set.indicator_apply_le (fun _ => le_rfl)
      · obtain ⟨S, hsome⟩ := Option.ne_none_iff_exists'.mp hnone
        obtain ⟨i, rfl, hge⟩ := pickFirstGood_eq_some hsome
        have hvi_supp : v i ∈ (alg ((1 + α_g) ^ start)).support :=
          (mem_support_iid_iff _ _).mp hv i
        have hgood : (v i, (β : ℝ) * (1 + α_g) ^ start, start) ∈ Good :=
          ⟨le_rfl, le_rfl, hvi_supp, rfl, hge⟩
        have hnot_pre : v ∉ (fun w : Fin r → Finset α =>
            match pickFirstGood f thresh w with
            | some S => (S, (β : ℝ) * (1 + α_g) ^ start, start)
            | none => (∅, (β : ℝ) * (1 + α_g) ^ start, start)) ⁻¹' Goodᶜ := by
          simp [hsome, hgood]
        rw [Set.indicator_of_notMem hnot_pre]
        exact zero_le
    · classical
      have hz : Cslib.Probability.PMF.iid (alg ((1 + α_g) ^ start)) r v = 0 := by
        simpa [μ, PMF.mem_support_iff] using hv
      rw [Set.indicator_apply, Set.indicator_apply]
      dsimp only [μ]
      rw [hz]
      simp
  | succ fuel ih =>
    intro start k_star h1 h2
    dsimp only [convertRandAux]
    set μ := Cslib.Probability.PMF.iid (alg ((1 + α_g) ^ start)) r
    set Good : Set (Finset α × ℝ × ℕ) := {res |
      start ≤ res.2.2 ∧ res.2.2 ≤ k_star ∧
      res.1 ∈ (alg ((1 + α_g) ^ res.2.2)).support ∧
      res.2.1 = (β : ℝ) * (1 + α_g) ^ res.2.2 ∧
      thresh ≤ f res.1}
    by_cases hhit : start = k_star
    · subst hhit
      rw [← toOuterMeasure_iid_forall]
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun v => ?_
      by_cases hv : v ∈ μ.support
      · by_cases hnone : pickFirstGood f thresh v = none
        · have hall : ∀ i : Fin r, f (v i) < thresh := pickFirstGood_eq_none_iff.mp hnone
          rw [Set.indicator_of_mem (show v ∈ {w | ∀ i, f (w i) < thresh} from hall)]
          exact mul_le_of_le_one_right zero_le (toOuterMeasure_le_one _ _)
        · obtain ⟨S, hsome⟩ := Option.ne_none_iff_exists'.mp hnone
          obtain ⟨i, rfl, hge⟩ := pickFirstGood_eq_some hsome
          have hvi_supp : v i ∈ (alg ((1 + α_g) ^ start)).support :=
            (mem_support_iid_iff _ _).mp hv i
          have hgood : (v i, (β : ℝ) * (1 + α_g) ^ start, start) ∈ Good :=
            ⟨le_rfl, le_rfl, hvi_supp, rfl, hge⟩
          simp [hsome, PMF.toOuterMeasure_pure_apply, hgood]
      · have hz : μ v = 0 := by simpa [PMF.mem_support_iff] using hv
        simp [hz]
    · have hlt : start + 1 ≤ k_star := by omega
      have hle : k_star ≤ (start + 1) + fuel := by omega
      have hih := ih (start + 1) k_star hlt hle
      set Good' : Set (Finset α × ℝ × ℕ) := {res |
        start + 1 ≤ res.2.2 ∧ res.2.2 ≤ k_star ∧
        res.1 ∈ (alg ((1 + α_g) ^ res.2.2)).support ∧
        res.2.1 = (β : ℝ) * (1 + α_g) ^ res.2.2 ∧
        thresh ≤ f res.1}
      have hsub_compl : Goodᶜ ⊆ Good'ᶜ := by
        intro res hnot h'
        exact hnot ⟨Nat.le_of_succ_le h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩
      have hstep : ∀ v ∈ μ.support,
          (match pickFirstGood f thresh v with
            | some S => PMF.pure (S, (β : ℝ) * (1 + α_g) ^ start, start)
            | none => convertRandAux alg f α_g thresh β r fuel (start + 1)).toOuterMeasure Goodᶜ ≤
            ((alg ((1 + α_g) ^ k_star)).toOuterMeasure {S | f S < thresh}) ^ r := by
        intro v hv
        by_cases hnone : pickFirstGood f thresh v = none
        · rw [hnone]
          exact (MeasureTheory.measure_mono hsub_compl).trans hih
        · obtain ⟨S, hsome⟩ := Option.ne_none_iff_exists'.mp hnone
          obtain ⟨i, rfl, hge⟩ := pickFirstGood_eq_some hsome
          have hvi_supp : v i ∈ (alg ((1 + α_g) ^ start)).support :=
            (mem_support_iid_iff _ _).mp hv i
          have hgood : (v i, (β : ℝ) * (1 + α_g) ^ start, start) ∈ Good :=
            ⟨le_rfl, h1, hvi_supp, rfl, hge⟩
          simp [hsome, PMF.toOuterMeasure_pure_apply, hgood]
      rw [PMF.toOuterMeasure_bind_apply]
      calc ∑' v, μ v * (match pickFirstGood f thresh v with
              | some S => PMF.pure (S, (β : ℝ) * (1 + α_g) ^ start, start)
              | none => convertRandAux alg f α_g thresh β r fuel (start + 1)).toOuterMeasure Goodᶜ
          ≤ ∑' v, μ v * ((alg ((1 + α_g) ^ k_star)).toOuterMeasure {S | f S < thresh}) ^ r := by
            refine tsum_le_tsum fun v => ?_
            by_cases hv : v ∈ μ.support
            · exact mul_le_mul_of_nonneg_left (hstep v hv) zero_le
            · have hz : μ v = 0 := by simpa [PMF.mem_support_iff] using hv
              simp [hz]
        _ = ((alg ((1 + α_g) ^ k_star)).toOuterMeasure {S | f S < thresh}) ^ r := by
            rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

/-- **Theorem `thm:convert`** (`main.tex:381-384, 578-662`, sharp repair under `β`-extension):
Given any randomized SMP algorithm `alg` whose output on budget `g ≥ 0` lies in the `β`-extension
`IsSMPExtFeasible P p g β` (`β ≥ 1`) and achieves expected value at least `γ f(O)` against every
`O` in `IsSMPFeasible P p g`, Algorithm `alg:conver` (`convertRand`) outputs `(S, v_S, k)` such
that with probability at least `1 - δ`:
1. `IsSCPBicriteriaApprox P f p τ v_OPT ((1 + α) * β) (γ - ε) S v_S`;
2. `1 ≤ k` and `(1 + α)^(k - 1) ≤ v_OPT` (at most `⌊log_{1+α}(v_OPT)⌋ + 1` budget guesses, each
   running `convertRandTrials γ β ε δ` trials). -/
theorem convert_rand_guarantee {P : DisjointPartition α ι}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hf_nonneg : ∀ S ⊆ P.ground, 0 ≤ f S)
    {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    {τ v_OPT α_g γ ε δ : ℝ} {β : ℕ}
    (hα : 0 < α_g) (hβ : 1 ≤ β) (hγε : ε ≤ γ) (hγβ : γ < (β : ℝ))
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hv_lo : 1 ≤ v_OPT)
    {OPT : Finset α} (hOPT : IsSCPFeasible P f p τ v_OPT OPT)
    {alg : ℝ → PMF (Finset α)}
    (halg_ext : ∀ g : ℝ, 0 ≤ g → ∀ S ∈ (alg g).support, IsSMPExtFeasible P p g β S)
    (halg_mean : ∀ g : ℝ, 0 ≤ g → ∀ O : Finset α, IsSMPFeasible P p g O →
      γ * f O ≤ pmfExpect P (alg g) f)
    {maxSteps : ℕ} (hmaxSteps : v_OPT ≤ (1 + α_g) ^ maxSteps) :
    let μ := convertRand alg f α_g γ ε δ τ β maxSteps
    1 - δ ≤ (μ.toOuterMeasure {res |
      IsSCPBicriteriaApprox P f p τ v_OPT ((1 + α_g) * (β : ℝ)) (γ - ε) res.1 res.2.1 ∧
      1 ≤ res.2.2 ∧ (1 + α_g) ^ (res.2.2 - 1) ≤ v_OPT}).toReal := by
  obtain ⟨k_star, hk1, hk_lo, hk_hi, hk_upper⟩ :=
    exists_geom_bracket (c_min := 1) zero_lt_one hα hv_lo
  simp only [mul_one] at hk_lo hk_hi hk_upper
  have hk_le_max : k_star ≤ 1 + maxSteps := by
    by_contra hgt
    push Not at hgt
    have hpow : (1 + α_g) ^ maxSteps < (1 + α_g) ^ (k_star - 1) :=
      pow_lt_pow_right₀ (by linarith) (by omega)
    linarith
  set r := convertRandTrials γ β ε δ
  set g_star : ℝ := (1 + α_g) ^ k_star
  have hg_star_nn : 0 ≤ g_star := by positivity
  have hpg_star : ∀ j : ι, 0 ≤ p j * g_star := fun j => mul_nonneg (hp j) hg_star_nn
  have hOPT_smp : IsSMPFeasible P p g_star OPT :=
    ⟨hOPT.smp.subset, fun j => (hOPT.smp.cap j).trans (mul_le_mul_of_nonneg_left hk_hi (hp j))⟩
  -- Single-trial failure bound at `g_star`
  have h1fail_real :
      ((alg g_star).toOuterMeasure {S | f S < (γ - ε) * τ}).toReal ≤
        ((β : ℝ) - γ) / ((β : ℝ) - γ + ε) :=
    single_trial_fail_prob_le hf hf_nonneg hpg_star hβ hγε hγβ hε0 hOPT_smp hOPT.cover
      (halg_ext g_star hg_star_nn) (halg_mean g_star hg_star_nn)
  set q : ℝ := ((β : ℝ) - γ) / ((β : ℝ) - γ + ε)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have h1fail_enn :
      (alg g_star).toOuterMeasure {S | f S < (γ - ε) * τ} ≤ ENNReal.ofReal q :=
    (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) hq_nn).mpr h1fail_real
  -- `r`-trial failure bound via `convertRandAux_fail_le`
  set Good : Set (Finset α × ℝ × ℕ) := {res |
    1 ≤ res.2.2 ∧ res.2.2 ≤ k_star ∧
    res.1 ∈ (alg ((1 + α_g) ^ res.2.2)).support ∧
    res.2.1 = (β : ℝ) * (1 + α_g) ^ res.2.2 ∧
    (γ - ε) * τ ≤ f res.1}
  set Target : Set (Finset α × ℝ × ℕ) := {res |
    IsSCPBicriteriaApprox P f p τ v_OPT ((1 + α_g) * (β : ℝ)) (γ - ε) res.1 res.2.1 ∧
    1 ≤ res.2.2 ∧ (1 + α_g) ^ (res.2.2 - 1) ≤ v_OPT}
  have hGood_sub : Good ⊆ Target := by
    rintro ⟨S, v_S, k⟩ ⟨hk_ge1, hk_le, hS_supp, hvS_eq, hf_ge⟩
    dsimp only at hk_ge1 hk_le hS_supp hvS_eq hf_ge
    have hgk_nn : 0 ≤ (1 + α_g) ^ k := by positivity
    have hgk_le : (1 + α_g) ^ k ≤ g_star := pow_le_pow_right₀ (by linarith) hk_le
    have hvS_le : v_S ≤ (1 + α_g) * (β : ℝ) * v_OPT := by
      rw [hvS_eq]
      calc (β : ℝ) * (1 + α_g) ^ k
          ≤ (β : ℝ) * g_star := mul_le_mul_of_nonneg_left hgk_le (Nat.cast_nonneg β)
        _ ≤ (β : ℝ) * ((1 + α_g) * v_OPT) :=
            mul_le_mul_of_nonneg_left hk_upper (Nat.cast_nonneg β)
        _ = (1 + α_g) * (β : ℝ) * v_OPT := by ring
    have hS_smp : IsSMPFeasible P p v_S S := by
      rw [hvS_eq]
      exact (halg_ext ((1 + α_g) ^ k) hgk_nn S hS_supp).to_relaxed
        (fun j => mul_nonneg (hp j) hgk_nn)
    have hstep_le : (1 + α_g) ^ (k - 1) ≤ v_OPT :=
      (pow_le_pow_right₀ (by linarith) (Nat.sub_le_sub_right hk_le 1)).trans hk_lo
    exact ⟨⟨hvS_le, hS_smp, hf_ge⟩, hk_ge1, hstep_le⟩
  set μ := convertRand alg f α_g γ ε δ τ β maxSteps
  have hfail_enn : μ.toOuterMeasure Targetᶜ ≤ ENNReal.ofReal δ := by
    have hcompl_sub : Targetᶜ ⊆ Goodᶜ := Set.compl_subset_compl.mpr hGood_sub
    have hpow_le : q ^ r ≤ δ := convertRandTrials_pow_le hγβ hε0 hδ0
    calc μ.toOuterMeasure Targetᶜ
        ≤ μ.toOuterMeasure Goodᶜ := MeasureTheory.measure_mono hcompl_sub
      _ ≤ ((alg g_star).toOuterMeasure {S | f S < (γ - ε) * τ}) ^ r :=
          convertRandAux_fail_le maxSteps 1 k_star hk1 hk_le_max
      _ ≤ (ENNReal.ofReal q) ^ r := pow_le_pow_left' h1fail_enn r
      _ = ENNReal.ofReal (q ^ r) := (ENNReal.ofReal_pow hq_nn r).symm
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hpow_le
  have hfail_real : (μ.toOuterMeasure Targetᶜ).toReal ≤ δ :=
    (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) hδ0.le).mp hfail_enn
  have hsum := toOuterMeasure_toReal_add_compl μ Target
  linarith

/-- **Combined Non-Monotone SCP Corollary** (`main.tex:425`):
Composing `convertRand` (`alg:conver`) with `nonmonoBi` (`alg:nonmono_sc`) yields a randomized
algorithm that, with probability at least `1 - δ`, produces a
`((1 + α) * φ, 1 / e - 2 ε)`-bicriteria approximation for non-monotone SCP (where
`φ = max 2 ⌈2 / ε⌉`) in at most `⌊log_{1+α}(v_OPT)⌋ + 1` budget guesses. -/
theorem nonmono_scp_combined_guarantee {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hf_nonneg : ∀ S ⊆ P.ground, 0 ≤ f S)
    {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin N, p j = 1)
    {τ v_OPT α_g ε δ : ℝ}
    (hα : 0 < α_g) (hε0 : 0 < ε) (h2ε : 2 * ε ≤ 1 / Real.exp 1)
    (hδ0 : 0 < δ) (hv_lo : 1 ≤ v_OPT)
    {OPT : Finset α} (hOPT : IsSCPFeasible P f p τ v_OPT OPT)
    {maxSteps : ℕ} (hmaxSteps : v_OPT ≤ (1 + α_g) ^ maxSteps) :
    let φ := nonmonoBiRounds ε
    let μ := convertRand (fun v => nonmonoBi P f p v ε) f α_g
      (1 / Real.exp 1 - ε) ε δ τ φ maxSteps
    1 - δ ≤ (μ.toOuterMeasure {res |
      IsSCPBicriteriaApprox P f p τ v_OPT ((1 + α_g) * (φ : ℝ))
        (1 / Real.exp 1 - 2 * ε) res.1 res.2.1 ∧
      1 ≤ res.2.2 ∧ (1 + α_g) ^ (res.2.2 - 1) ≤ v_OPT}).toReal := by
  set φ := nonmonoBiRounds ε
  have hφ2 : 2 ≤ φ := two_le_nonmonoBiRounds ε
  have hφ1 : 1 ≤ φ := by omega
  have hexp_le : 1 / Real.exp 1 ≤ 1 := by
    rw [div_le_one (Real.exp_pos 1)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hγβ : 1 / Real.exp 1 - ε < (φ : ℝ) := by
    have hφ2r : (2 : ℝ) ≤ φ := by exact_mod_cast hφ2
    linarith
  have h := convert_rand_guarantee hf hf_nonneg hp hα hφ1 (by linarith) hγβ hε0 hδ0 hv_lo hOPT
    (alg := fun v => nonmonoBi P f p v ε)
    (fun g hg S hS => (nonmono_bi_guarantee hf hf_nonneg hp hsum hg hε0
      ⟨Finset.empty_subset _, fun j => by simp [mul_nonneg (hp j) hg]⟩).2.2.1 S hS)
    (fun g hg O hO => (nonmono_bi_guarantee hf hf_nonneg hp hsum hg hε0 hO).2.1)
    hmaxSteps
  have hsub_eq : (1 / Real.exp 1 - ε) - ε = 1 / Real.exp 1 - 2 * ε := by ring
  simpa only [hsub_eq] using h

end ConvertRand

/-! ## Counterexample for Literal Fractional Capacities (`main.tex:381-384, 641-646`) -/

section FractionalCapacityCounterexample

/-- Four-partition singleton ground set `U = {0, 1, 2, 3}` with `U_j = {j}`. -/
private def cePart : DisjointPartition (Fin 4) (Fin 4) where
  ground := Finset.univ
  part j := {j}
  biUnion_part := by ext x; simp
  pairwise_disjoint := fun i j hij => Finset.disjoint_singleton.mpr hij

private noncomputable def ceProp : Fin 4 → ℝ
  | 0 => 1 / 2
  | 1 => 3 / 10
  | 2 => 1 / 6
  | 3 => 1 / 30

private def ceWeight : Fin 4 → ℝ
  | 0 => 1
  | 1 => 10000
  | 2 => 100000000
  | 3 => 0

private def ceObj (S : Finset (Fin 4)) : ℝ :=
  modularSum ceWeight S

/-- Randomized SMP subroutine on `cePart` that satisfies literal relaxed capacities
`|S ∩ U_j| ≤ 2 * p_j * g` (WITHOUT `β`-extension `2 * ⌊p_j * g⌋`) and expected value
`E[f(S)] ≥ (1/2) f(O)` for every `g ≥ 0` and `O ∈ IsSMPFeasible cePart ceProp g`. -/
private noncomputable def ceAlg (g : ℝ) : PMF (Finset (Fin 4)) :=
  if g < 5 / 3 then PMF.pure ∅
  else if g < 3 then
    (Cslib.Probability.PMF.uniformOfFintype (Fin 10000)).map fun i =>
      if i.val = 0 then ({1} : Finset (Fin 4)) else ∅
  else PMF.pure {2}

private theorem cePart_ground : cePart.ground = Finset.univ := rfl

private theorem ceAlg_mid_support_mem {g : ℝ} (hlo : ¬ g < 5 / 3) (hhi : g < 3)
    {S : Finset (Fin 4)} (hS : S ∈ (ceAlg g).support) :
    S = {1} ∨ S = ∅ := by
  simp only [ceAlg, hlo, hhi, ↓reduceIte, PMF.mem_support_map_iff] at hS
  obtain ⟨i, _, rfl⟩ := hS
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem ceAlg_mid_expect {g : ℝ} (hlo : ¬ g < 5 / 3) (hhi : g < 3) :
    pmfExpect cePart (ceAlg g) ceObj = 1 := by
  simp only [ceAlg, hlo, hhi, ↓reduceIte]
  rw [pmfExpect_map_fin _ (fun i => by rw [cePart_ground]; exact Finset.subset_univ _)]
  have hsum : (∑ i : Fin 10000, ceObj (if i.val = 0 then ({1} : Finset (Fin 4)) else ∅)) =
      10000 := by
    rw [Finset.sum_eq_single (0 : Fin 10000)]
    · simp [ceObj, modularSum, ceWeight]
    · intro i _ hi0
      have hval : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      simp [hval, ceObj, modularSum]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  norm_num

private theorem ceAlg_mid_fail_prob {g : ℝ} (hlo : ¬ g < 5 / 3) (hhi : g < 3) :
    (ceAlg g).toOuterMeasure {S | ceObj S < 1 / 4} = (9999 : ℝ≥0∞) / 10000 := by
  simp only [ceAlg, hlo, hhi, ↓reduceIte]
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype]
  have hterm : ∀ i : Fin 10000,
      Set.indicator ((fun j : Fin 10000 =>
        if j.val = 0 then ({1} : Finset (Fin 4)) else ∅) ⁻¹' {S | ceObj S < 1 / 4})
        (fun j => Cslib.Probability.PMF.uniformOfFintype (Fin 10000) j) i =
      if i = 0 then 0 else (10000 : ℝ≥0∞)⁻¹ := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have hnot : (0 : Fin 10000) ∉ (fun j : Fin 10000 =>
          if j.val = 0 then ({1} : Finset (Fin 4)) else ∅) ⁻¹' {S | ceObj S < 1 / 4} := by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_zero, ↓reduceIte, ceObj,
          modularSum, Finset.sum_singleton, ceWeight]
        norm_num
      rw [Set.indicator_of_notMem hnot]
      simp
    · have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have hmem : i ∈ (fun j : Fin 10000 =>
          if j.val = 0 then ({1} : Finset (Fin 4)) else ∅) ⁻¹' {S | ceObj S < 1 / 4} := by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hval, ↓reduceIte, ceObj, modularSum,
          Finset.sum_empty]
        norm_num
      rw [Set.indicator_of_mem hmem]
      simp [hi, Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  have hcard : (Finset.univ.filter fun i : Fin 10000 => i ≠ 0).card = 9999 := by
    have h1 : (Finset.univ.filter fun i : Fin 10000 => i ≠ 0) = Finset.univ.erase 0 := by
      ext i; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ i : Fin 10000, if i = 0 then (0 : ℝ≥0∞) else (10000 : ℝ≥0∞)⁻¹) =
      9999 * (10000 : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_filter_ne_zero]
    have hfilt : (Finset.univ.filter fun i : Fin 10000 =>
        (if i = 0 then (0 : ℝ≥0∞) else (10000 : ℝ≥0∞)⁻¹) ≠ 0) =
        Finset.univ.filter fun i : Fin 10000 => i ≠ 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi]
    rw [hfilt]
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin 10000 => i ≠ 0),
          (if i = 0 then (0 : ℝ≥0∞) else (10000 : ℝ≥0∞)⁻¹)
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin 10000 => i ≠ 0), (10000 : ℝ≥0∞)⁻¹ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [(Finset.mem_filter.mp hi).2]
      _ = 9999 * (10000 : ℝ≥0∞)⁻¹ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  rw [hsum, div_eq_mul_inv]

/-- **Counterexample (`main.tex:381-384, 641-646`)**:
On the 4-partition nonnegative monotone modular (hence submodular) instance `(cePart, ceObj,
ceProp)` with `∑ j, ceProp j = 1`, `ceObj ∅ = 0`, threshold `τ = 1`, optimal SCP budget
`v_OPT = 2` (unique optimal solution `OPT = {0}`), and parameters `α = 1/5`, `β = 2`, `γ = 1/2`,
`ε = 1/4`, `δ = 1/4`:
1. The proof's decomposition inequality `f(S) ≤ β f(OPT_g)` (`main.tex:641-646`) FAILS at the
   bracketed guess `g = (6/5)^4 = 2.0736 ∈ [v_OPT, (1 + α) v_OPT]` under literal fractional relaxed
   capacities `|S ∩ U_j| ≤ β p_j g`: `S = {1}` is feasible for budget `2 g` with `f({1}) = 10000 >
   2 = 2 f(OPT_g)`.
2. The randomized subroutine `ceAlg` is a valid `(1/2, 2)`-bicriteria SMP algorithm under literal
   relaxed capacities (`IsSMPRandBicriteriaApprox cePart ceObj ceProp g (1/2) 2 O (ceAlg g)` for
   all `g ≥ 0` and `O ∈ IsSMPFeasible cePart ceProp g`).
3. Yet running `convertRand` (`alg:conver`) with `ceAlg` yields a set `S` admitting ANY valid
   `((1 + α) * β, γ - ε)`-bicriteria SCP budget `v_S` with probability STRICTLY LESS than `1 - δ`
   (in fact `< 1/2 < 3/4 = 1 - δ`). -/
theorem convert_rand_counterexample_fractional_cap :
    ∃ (P : DisjointPartition (Fin 4) (Fin 4)) (f : Finset (Fin 4) → ℝ)
      (p : Fin 4 → ℝ) (alg : ℝ → PMF (Finset (Fin 4))),
      IsSubmodular f ∧
      Monotone f ∧
      (∀ S ⊆ P.ground, 0 ≤ f S) ∧
      (∀ j : Fin 4, 0 < p j) ∧
      (∑ j : Fin 4, p j = 1) ∧
      IsSCPFeasible P f p 1 2 {0} ∧
      (∀ S v, IsSCPFeasible P f p 1 v S → 2 ≤ v) ∧
      -- (1) Refutation of `main.tex:641-646`: `f({1}) > 2 * f(O)` for all `O ∈ M(g_4)`
      (IsSMPFeasible P p (2 * (1 + 1 / 5 : ℝ) ^ 4) {1} ∧
        ∀ O : Finset (Fin 4), IsSMPFeasible P p ((1 + 1 / 5 : ℝ) ^ 4) O →
          2 * f O < f {1}) ∧
      -- (2) `alg` is a valid `(1/2, 2)`-bicriteria SMP algorithm under literal relaxed capacities
      (∀ g : ℝ, 0 ≤ g → ∀ O : Finset (Fin 4), IsSMPFeasible P p g O →
        IsSMPRandBicriteriaApprox P f p g (1 / 2) 2 O (alg g)) ∧
      -- (3) `convertRand` fails to produce ANY `((1+1/5)*2, 1/2-1/4)`-bicriteria set w.p. ≥ 3/4
      ((convertRand alg f (1 / 5) (1 / 2) (1 / 4) (1 / 4) 1 2 10).toOuterMeasure
        {res | ∃ v_any : ℝ,
          IsSCPBicriteriaApprox P f p 1 2 ((1 + 1 / 5) * 2) (1 / 2 - 1 / 4)
            res.1 v_any}).toReal < 1 - 1 / 4 := by
  refine ⟨cePart, ceObj, ceProp, ceAlg, ?_⟩
  have hsub : IsSubmodular ceObj := isSubmodular_modularSum ceWeight
  have hmono : Monotone ceObj := monotone_modularSum fun x => by
    fin_cases x <;> norm_num [ceWeight]
  have hnn : ∀ S ⊆ cePart.ground, 0 ≤ ceObj S := fun S _ =>
    Finset.sum_nonneg fun x _ => by fin_cases x <;> norm_num [ceWeight]
  have hp_pos : ∀ j : Fin 4, 0 < ceProp j := fun j => by
    fin_cases j <;> norm_num [ceProp]
  have hp_sum : ∑ j : Fin 4, ceProp j = 1 := by
    simp [Fin.sum_univ_four, ceProp]; norm_num
  have hOPT_feas : IsSCPFeasible cePart ceObj ceProp 1 2 {0} := by
    refine ⟨⟨by rw [cePart_ground]; exact Finset.subset_univ _, fun j => ?_⟩, ?_⟩
    · fin_cases j <;> simp [cePart, ceProp]
    · simp [ceObj, modularSum, ceWeight]
  have hvopt_min : ∀ S v, IsSCPFeasible cePart ceObj ceProp 1 v S → 2 ≤ v := by
    intro S v hSv
    have hcard_pos : (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S := by
      by_contra hnone
      push Not at hnone
      have hSsub : S ⊆ {3} := by
        intro x hx
        fin_cases x
        · exact absurd hx hnone.1
        · exact absurd hx hnone.2.1
        · exact absurd hx hnone.2.2
        · simp
      have hle : ceObj S ≤ ceObj {3} := hmono hSsub
      have h3 : ceObj {3} = 0 := by simp [ceObj, modularSum, ceWeight]
      linarith [hSv.cover]
    rcases hcard_pos with h0 | h1 | h2
    · have hcap := hSv.smp.cap 0
      have hmem : (0 : Fin 4) ∈ S ∩ cePart.part 0 := Finset.mem_inter.mpr ⟨h0, by simp [cePart]⟩
      have h1le : (1 : ℝ) ≤ ((S ∩ cePart.part 0).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨0, hmem⟩
      simp only [ceProp] at hcap
      linarith
    · have hcap := hSv.smp.cap 1
      have hmem : (1 : Fin 4) ∈ S ∩ cePart.part 1 := Finset.mem_inter.mpr ⟨h1, by simp [cePart]⟩
      have h1le : (1 : ℝ) ≤ ((S ∩ cePart.part 1).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, hmem⟩
      simp only [ceProp] at hcap
      linarith
    · have hcap := hSv.smp.cap 2
      have hmem : (2 : Fin 4) ∈ S ∩ cePart.part 2 := Finset.mem_inter.mpr ⟨h2, by simp [cePart]⟩
      have h1le : (1 : ℝ) ≤ ((S ∩ cePart.part 2).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨2, hmem⟩
      simp only [ceProp] at hcap
      linarith
  -- Helper: if `g < 10/3`, any `O ∈ IsSMPFeasible cePart ceProp g` has `ceObj O ≤ 1`
  have hO_le_one : ∀ g < (10 / 3 : ℝ), ∀ O : Finset (Fin 4),
      IsSMPFeasible cePart ceProp g O → ceObj O ≤ 1 := by
    intro g hg O hO
    have h1not : (1 : Fin 4) ∉ O := by
      intro h1
      have hcap := hO.cap 1
      have h1le : (1 : ℝ) ≤ ((O ∩ cePart.part 1).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Finset.mem_inter.mpr ⟨h1, by simp [cePart]⟩⟩
      simp only [ceProp] at hcap
      linarith
    have h2not : (2 : Fin 4) ∉ O := by
      intro h2
      have hcap := hO.cap 2
      have h1le : (1 : ℝ) ≤ ((O ∩ cePart.part 2).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨2, Finset.mem_inter.mpr ⟨h2, by simp [cePart]⟩⟩
      simp only [ceProp] at hcap
      linarith
    have hsubO : O ⊆ {0, 3} := by
      intro x hx
      fin_cases x
      · simp
      · exact absurd hx h1not
      · exact absurd hx h2not
      · simp
    calc ceObj O ≤ ceObj {0, 3} := hmono hsubO
      _ = 1 := by simp [ceObj, modularSum, ceWeight]
  -- (1) Refutation of `main.tex:641-646` at `g_4 = (6/5)^4`
  have hpart1 : IsSMPFeasible cePart ceProp (2 * (1 + 1 / 5 : ℝ) ^ 4) {1} ∧
      ∀ O : Finset (Fin 4), IsSMPFeasible cePart ceProp ((1 + 1 / 5 : ℝ) ^ 4) O →
        2 * ceObj O < ceObj {1} := by
    refine ⟨⟨by rw [cePart_ground]; exact Finset.subset_univ _, fun j => ?_⟩, fun O hO => ?_⟩
    · fin_cases j <;> simp [cePart, ceProp] <;> norm_num
    · have hle := hO_le_one ((1 + 1 / 5 : ℝ) ^ 4) (by norm_num) O hO
      have hval1 : ceObj {1} = 10000 := by simp [ceObj, modularSum, ceWeight]
      linarith
  -- (2) `ceAlg` is a valid `(1/2, 2)`-bicriteria SMP algorithm under literal relaxed capacities
  have hpart2 : ∀ g : ℝ, 0 ≤ g → ∀ O : Finset (Fin 4), IsSMPFeasible cePart ceProp g O →
      IsSMPRandBicriteriaApprox cePart ceObj ceProp g (1 / 2) 2 O (ceAlg g) := by
    intro g hg O hO
    by_cases h1 : g < 5 / 3
    · have hOemp : O = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hcap := hO.cap x
        have h1le : (1 : ℝ) ≤ ((O ∩ cePart.part x).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, by simp [cePart]⟩⟩
        fin_cases x <;> simp only [ceProp] at hcap <;> linarith
      subst hOemp
      refine ⟨?_, fun S hS => ?_⟩
      · simp only [ceAlg, h1, ↓reduceIte,
          pmfExpect_pure cePart (Finset.empty_subset _) ceObj, ceObj, modularSum, Finset.sum_empty]
        norm_num
      · simp only [ceAlg, h1, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hS
        subst hS
        refine ⟨Finset.empty_subset _, fun j => ?_⟩
        simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (hp_pos j).le) hg
    · by_cases h2 : g < 3
      · refine ⟨?_, fun S hS => ?_⟩
        · rw [ceAlg_mid_expect h1 h2]
          have hle := hO_le_one g (by linarith) O hO
          linarith
        · rcases ceAlg_mid_support_mem h1 h2 hS with rfl | rfl
          · refine ⟨by rw [cePart_ground]; exact Finset.subset_univ _, fun j => ?_⟩
            fin_cases j <;> simp [cePart, ceProp] <;> linarith
          · refine ⟨Finset.empty_subset _, fun j => ?_⟩
            simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
            exact mul_nonneg (mul_nonneg (by norm_num) (hp_pos j).le) hg
      · refine ⟨?_, fun S hS => ?_⟩
        · simp only [ceAlg, h1, h2, ↓reduceIte]
          rw [pmfExpect_pure cePart (by rw [cePart_ground]; exact Finset.subset_univ _) ceObj]
          have hO_le_all : ceObj O ≤ ceObj Finset.univ := hmono (Finset.subset_univ O)
          have h2val : ceObj {2} = 100000000 := by simp [ceObj, modularSum, ceWeight]
          have hall : ceObj Finset.univ = 100010001 := by
            simp [ceObj, modularSum, Fin.sum_univ_four, ceWeight]; norm_num
          linarith
        · simp only [ceAlg, h1, h2, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hS
          subst hS
          refine ⟨by rw [cePart_ground]; exact Finset.subset_univ _, fun j => ?_⟩
          fin_cases j <;> simp [cePart, ceProp] <;> linarith
  -- (3) Failure of `convertRand` on `ceAlg`
  have hpart3 :
      ((convertRand ceAlg ceObj (1 / 5) (1 / 2) (1 / 4) (1 / 4) 1 2 10).toOuterMeasure
        {res | ∃ v_any : ℝ,
          IsSCPBicriteriaApprox cePart ceObj ceProp 1 2 ((1 + 1 / 5) * 2) (1 / 2 - 1 / 4)
            res.1 v_any}).toReal < 1 - 1 / 4 := by
    set r := convertRandTrials (1 / 2) 2 (1 / 4) (1 / 4)
    have hr_le10 : r ≤ 10 := by
      dsimp only [r, convertRandTrials]
      refine max_le (by norm_num) (Nat.ceil_le.mpr ?_)
      have hlog_pos : 0 < Real.log (7 / 6 : ℝ) := Real.log_pos (by norm_num)
      have hsimp1 : (((2 : ℕ) : ℝ) - 1 / 2 + 1 / 4) / (((2 : ℕ) : ℝ) - 1 / 2) = 7 / 6 := by
        norm_num
      have hsimp2 : (1 : ℝ) / (1 / 4) = 4 := by norm_num
      rw [hsimp1, hsimp2, div_le_iff₀ hlog_pos]
      have hpow : (4 : ℝ) ≤ (7 / 6 : ℝ) ^ (10 : ℕ) := by norm_num
      have hlog := Real.log_le_log (by norm_num) hpow
      rw [Real.log_pow] at hlog
      linarith
    set Bad : Set (Finset (Fin 4) × ℝ × ℕ) := {res | res.1 = {2}}
    set Succ : Set (Finset (Fin 4) × ℝ × ℕ) := {res | ∃ v_any : ℝ,
      IsSCPBicriteriaApprox cePart ceObj ceProp 1 2 ((1 + 1 / 5) * 2) (1 / 2 - 1 / 4)
        res.1 v_any}
    have hBad_disj : Bad ⊆ Succᶜ := by
      rintro ⟨S, v_S, k⟩ rfl ⟨v_any, hbi⟩
      have hcap2 := hbi.smp.cap 2
      have hcard2 : (({2} : Finset (Fin 4)) ∩ cePart.part 2).card = 1 := by simp [cePart]
      rw [hcard2] at hcap2
      simp only [Nat.cast_one, ceProp] at hcap2
      have hbud := hbi.budget
      linarith
    -- Lower bound the probability of reaching `k = 7` (`ceAlg` deterministically returns `{2}`)
    have hstep7 : (convertRandAux ceAlg ceObj (1 / 5) (1 / 4) 2 r 4 7).toOuterMeasure Bad = 1 := by
      rw [convertRandAux_succ]
      have hg7_1 : ¬ ((1 + 1 / 5 : ℝ) ^ 7 < 5 / 3) := by norm_num
      have hg7_2 : ¬ ((1 + 1 / 5 : ℝ) ^ 7 < 3) := by norm_num
      have halg7 : ceAlg ((1 + 1 / 5 : ℝ) ^ 7) = PMF.pure {2} := by
        simp only [ceAlg, hg7_1, hg7_2, ↓reduceIte]
      rw [halg7, PMF.toOuterMeasure_bind_apply]
      calc _
          = ∑' v, (Cslib.Probability.PMF.iid (PMF.pure ({2} : Finset (Fin 4))) r) v * 1 := by
            refine tsum_congr fun v => ?_
            by_cases hv :
                v ∈ (Cslib.Probability.PMF.iid (PMF.pure ({2} : Finset (Fin 4))) r).support
            · congr 1
              have hv_eq : ∀ i : Fin r, v i = {2} := fun i => by
                have := (mem_support_iid_iff _ _).mp hv i
                simpa using this
              have hr_pos : 0 < r := by dsimp only [r, convertRandTrials]; omega
              have hex : ∃ i : Fin r, (1 / 4 : ℝ) ≤ ceObj (v i) := by
                refine ⟨⟨0, hr_pos⟩, ?_⟩
                rw [hv_eq ⟨0, hr_pos⟩]
                simp [ceObj, modularSum, ceWeight]
                norm_num
              have hne : pickFirstGood ceObj (1 / 4) v ≠ none := by
                rw [ne_eq, pickFirstGood_eq_none_iff]
                push Not
                exact hex
              obtain ⟨S, hsome⟩ := Option.ne_none_iff_exists'.mp hne
              obtain ⟨i, rfl, _⟩ := pickFirstGood_eq_some hsome
              rw [hsome, hv_eq i, PMF.toOuterMeasure_pure_apply]
              simp [Bad]
            · have hz : Cslib.Probability.PMF.iid (PMF.pure ({2} : Finset (Fin 4))) r v = 0 := by
                simpa [PMF.mem_support_iff] using hv
              simp [hz]
        _ = 1 := by simp only [mul_one, PMF.tsum_coe]
    -- Helper: passing through a round `k` multiplies the lower bound on `Bad` by `P(all r fail)`
    have hpass : ∀ (fuel k : ℕ) (p_next : ℝ≥0∞),
        p_next ≤ (convertRandAux ceAlg ceObj (1 / 5) (1 / 4) 2 r fuel (k + 1)).toOuterMeasure Bad →
        ((ceAlg ((1 + 1 / 5 : ℝ) ^ k)).toOuterMeasure {S | ceObj S < 1 / 4}) ^ r * p_next ≤
          (convertRandAux ceAlg ceObj (1 / 5) (1 / 4) 2 r (fuel + 1) k).toOuterMeasure Bad := by
      intro fuel k p_next hp_next
      rw [convertRandAux_succ, ← toOuterMeasure_iid_forall]
      refine toOuterMeasure_bind_ge_mul_ennreal _ _
        {v : Fin r → Finset (Fin 4) | ∀ i, ceObj (v i) < 1 / 4} Bad le_rfl fun v _ hv => ?_
      have hnone : pickFirstGood ceObj (1 / 4) v = none := pickFirstGood_eq_none_iff.mpr hv
      rw [hnone]
      exact hp_next
    have hfail_empty : ∀ k : ℕ, (1 + 1 / 5 : ℝ) ^ k < 5 / 3 →
        (ceAlg ((1 + 1 / 5 : ℝ) ^ k)).toOuterMeasure {S | ceObj S < 1 / 4} = 1 := by
      intro k hk
      simp only [ceAlg, hk, ↓reduceIte, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq,
        ceObj, modularSum, Finset.sum_empty]
      norm_num
    set qm : ℝ≥0∞ := (9999 : ℝ≥0∞) / 10000
    have h6 : qm ^ r * 1 ≤
        (convertRandAux ceAlg ceObj (1 / 5) (1 / 4) 2 r 5 6).toOuterMeasure Bad := by
      have := hpass 4 6 1 hstep7.ge
      rwa [ceAlg_mid_fail_prob (by norm_num) (by norm_num)] at this
    have h5 : qm ^ r * (qm ^ r * 1) ≤
        (convertRandAux ceAlg ceObj (1 / 5) (1 / 4) 2 r 6 5).toOuterMeasure Bad := by
      have := hpass 5 5 (qm ^ r * 1) h6
      rwa [ceAlg_mid_fail_prob (by norm_num) (by norm_num)] at this
    have h4 : qm ^ r * (qm ^ r * (qm ^ r * 1)) ≤
        (convertRandAux ceAlg ceObj (1 / 5) (1 / 4) 2 r 7 4).toOuterMeasure Bad := by
      have := hpass 6 4 _ h5
      rwa [ceAlg_mid_fail_prob (by norm_num) (by norm_num)] at this
    have h3 : qm ^ r * (qm ^ r * (qm ^ r * (qm ^ r * 1))) ≤
        (convertRandAux ceAlg ceObj (1 / 5) (1 / 4) 2 r 8 3).toOuterMeasure Bad := by
      have := hpass 7 3 _ h4
      rwa [ceAlg_mid_fail_prob (by norm_num) (by norm_num)] at this
    have h2 : qm ^ r * (qm ^ r * (qm ^ r * (qm ^ r * 1))) ≤
        (convertRandAux ceAlg ceObj (1 / 5) (1 / 4) 2 r 9 2).toOuterMeasure Bad := by
      have := hpass 8 2 _ h3
      rw [hfail_empty 2 (by norm_num), one_pow, one_mul] at this
      exact this
    have h1 : qm ^ r * (qm ^ r * (qm ^ r * (qm ^ r * 1))) ≤
        (convertRandAux ceAlg ceObj (1 / 5) (1 / 4) 2 r 10 1).toOuterMeasure Bad := by
      have := hpass 9 1 _ h2
      rw [hfail_empty 1 (by norm_num), one_pow, one_mul] at this
      exact this
    have hconv_eq : convertRand ceAlg ceObj (1 / 5) (1 / 2) (1 / 4) (1 / 4) 1 2 10 =
        convertRandAux ceAlg ceObj (1 / 5) (1 / 4) 2 r 10 1 := by
      dsimp only [convertRand]
      have hthr : (1 / 2 - 1 / 4 : ℝ) * 1 = 1 / 4 := by norm_num
      rw [hthr]
    have hpow4r : qm ^ (4 * r) ≤
        (convertRand ceAlg ceObj (1 / 5) (1 / 2) (1 / 4) (1 / 4) 1 2 10).toOuterMeasure Bad := by
      rw [hconv_eq]
      have heq : qm ^ (4 * r) = qm ^ r * (qm ^ r * (qm ^ r * (qm ^ r * 1))) := by ring
      rw [heq]
      exact h1
    have hqm_eq : qm = ENNReal.ofReal (9999 / 10000 : ℝ) := by
      dsimp only [qm]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have hbad_real : (9999 / 10000 : ℝ) ^ (4 * r) ≤
        ((convertRand ceAlg ceObj (1 / 5) (1 / 2) (1 / 4) (1 / 4) 1 2 10).toOuterMeasure
          Bad).toReal := by
      have hle := hpow4r
      rw [hqm_eq, ← ENNReal.ofReal_pow (by norm_num)] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal (toOuterMeasure_ne_top _ _)).mp hle
    have hbern : (1 / 2 : ℝ) < (9999 / 10000 : ℝ) ^ (4 * r) := by
      have hmono_pow : (9999 / 10000 : ℝ) ^ (40 : ℕ) ≤ (9999 / 10000 : ℝ) ^ (4 * r) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -1 / 10000 by norm_num) 40
      have hsub_eq : (1 : ℝ) + -1 / 10000 = 9999 / 10000 := by norm_num
      rw [hsub_eq] at hb
      linarith
    have hcompl_le :
        ((convertRand ceAlg ceObj (1 / 5) (1 / 2) (1 / 4) (1 / 4) 1 2 10).toOuterMeasure
          Bad).toReal ≤
        ((convertRand ceAlg ceObj (1 / 5) (1 / 2) (1 / 4) (1 / 4) 1 2 10).toOuterMeasure
          Succᶜ).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hBad_disj)
    have hadd := toOuterMeasure_toReal_add_compl
      (convertRand ceAlg ceObj (1 / 5) (1 / 2) (1 / 4) (1 / 4) 1 2 10) Succ
    linarith
  exact ⟨hsub, hmono, hnn, hp_pos, hp_sum, hOPT_feas, hvopt_min, hpart1, hpart2, hpart3⟩

end FractionalCapacityCounterexample

end Papers.arxiv_2601_11755
