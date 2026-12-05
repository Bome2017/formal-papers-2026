module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikumar Radhakrishnan, Chaitanya Reddy, and
   Rakesh Venkat, "Optimal Two－Round Communication Lower Bound for Graph Connectivity via Pointer
   Chasing", lipics-itcs-2026-110, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.110. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Shearer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_110.InfoTheory
import Papers.lipics_itcs_2026_110.InjConcentration

/-!
# Shared Round-1 and Two-Step Spreading Infrastructure (`kB ≥ 2`)

This module factors out the common Round-1 entropy conditioning (`Claim 10`) and Claim-11
probability-spreading machinery (`Definition 21`, `Claim 22`, `Claim 23`, `Claim 24`, `Claim 11`)
for pointer chasing instances with `kB ≥ 2` Bob permutation layers, shared by both `PC(n, 5)`
(`kB = 2`) and `bPC(n, 7)` (`kB = 3`).
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section EntHelpers

/-- Upper bound `Real.logb 2 (Real.exp 1) ≤ 2` from `exp 1 < 4`. -/
lemma logb_two_exp_one_le_two : Real.logb 2 (Real.exp 1) ≤ 2 := by
  have hlt : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Real.exp_pos 1) hlt.le
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  norm_num at hle
  exact hle

/-- Entropy of any distribution on `Fin k → Equiv.Perm (Fin n)` is at most `k * n * log₂ n`. -/
lemma entropy_permVec_le {k n : ℕ} (_hn : 1 ≤ n)
    (q : PMF (Fin k → Equiv.Perm (Fin n))) :
    entropy q ≤ (k : ℝ) * (n : ℝ) * Real.logb 2 n := by
  have hcard : (Fintype.card (Fin k → Equiv.Perm (Fin n)) : ℝ) ≤ ((n : ℝ) ^ n) ^ k := by
    rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    push_cast
    gcongr
    exact_mod_cast Nat.factorial_le_pow n
  have hpos_card : (0 : ℝ) < Fintype.card (Fin k → Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ => 1⟩
  calc entropy q
      ≤ Real.logb 2 (Fintype.card (Fin k → Equiv.Perm (Fin n))) := entropy_le_log_card q
    _ ≤ Real.logb 2 (((n : ℝ) ^ n) ^ k) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_card hcard
    _ = (k : ℝ) * ((n : ℝ) * Real.logb 2 n) := by
        rw [Real.logb_pow, Real.logb_pow]
    _ = (k : ℝ) * (n : ℝ) * Real.logb 2 n := by ring

/-- Entropy of any distribution on `Equiv.Perm (Fin n)` is at most `n * log₂ n`. -/
lemma entropy_perm_le {n : ℕ} (_hn : 1 ≤ n) (q : PMF (Equiv.Perm (Fin n))) :
    entropy q ≤ (n : ℝ) * Real.logb 2 n := by
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ (n : ℝ) ^ n := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast Nat.factorial_le_pow n
  have hpos_card : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
  calc entropy q
      ≤ Real.logb 2 (Fintype.card (Equiv.Perm (Fin n))) := entropy_le_log_card q
    _ ≤ Real.logb 2 ((n : ℝ) ^ n) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_card hcard
    _ = (n : ℝ) * Real.logb 2 n := by rw [Real.logb_pow]

/-- Entropy of the uniform distribution on `Fin k → Equiv.Perm (Fin n)` is at least
`k * (n * log₂ n - 2 * n)`. -/
lemma entropy_uniform_permVec_ge (k n : ℕ) (hn : 1 ≤ n) :
    (k : ℝ) * ((n : ℝ) * Real.logb 2 n - 2 * (n : ℝ)) ≤
      entropy (PMF.uniformOfFintype (Fin k → Equiv.Perm (Fin n))) := by
  rw [entropy_uniform, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [Real.logb_pow]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
  have hfac := logb_factorial_ge n hn
  have hexp : (n : ℝ) * Real.logb 2 (Real.exp 1) ≤ 2 * (n : ℝ) := by
    calc (n : ℝ) * Real.logb 2 (Real.exp 1)
        ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_left logb_two_exp_one_le_two (Nat.cast_nonneg n)
      _ = 2 * (n : ℝ) := mul_comm _ _
  linarith

/-- Entropy of the uniform distribution on `Equiv.Perm (Fin n)` is at least
`n * log₂ n - 2 * n`. -/
lemma entropy_uniform_perm_ge_sub (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.logb 2 n - 2 * (n : ℝ) ≤
      entropy (PMF.uniformOfFintype (Equiv.Perm (Fin n))) := by
  have h1 := entropy_uniform_perm_ge n hn
  have hexp : (n : ℝ) * Real.logb 2 (Real.exp 1) ≤ 2 * (n : ℝ) := by
    calc (n : ℝ) * Real.logb 2 (Real.exp 1)
        ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_left logb_two_exp_one_le_two (Nat.cast_nonneg n)
      _ = 2 * (n : ℝ) := mul_comm _ _
  linarith

/-- Conditional entropy with a unit observation equals unconditional entropy. -/
lemma conditionalEntropy_unit_obs {Ω Tgt : Type*} [Finite Ω] [Finite Tgt]
    (p : PMF Ω) (tgt : Ω → Tgt) :
    conditionalEntropy (p.map fun ω => ((), tgt ω)) = entropy (p.map tgt) := by
  classical
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite Tgt
  rw [conditionalEntropy_eq_sum]
  simp only [Fintype.sum_unique]
  have hmap_fst : (p.map fun ω => ((), tgt ω)).map Prod.fst = PMF.pure () := by
    ext u; cases u
    rw [PMF.pure_apply, ite_eq_left rfl, PMF.map_comp, Function.comp_def, PMF.map_apply,
      tsum_fintype]
    simp only [ite_true]
    exact (tsum_fintype (p : Ω → ℝ≥0∞)).symm.trans p.tsum_coe
  have h1 : (((p.map fun ω => ((), tgt ω)).map Prod.fst) ()).toReal = 1 := by simp [hmap_fst]
  have hcond : conditionalSnd (p.map fun ω => ((), tgt ω)) () = p.map tgt := by
    ext z
    rw [conditionalSnd_apply _ () (by rw [hmap_fst, PMF.mem_support_iff]; simp),
      hmap_fst, PMF.pure_apply, ite_eq_left rfl, div_one, PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω => ?_
    simp [Prod.mk.injEq]
  rw [h1, one_mul, hcond]

/-- Dropping a leading dummy `()` coordinate from `conditionalEntropy` preserves its value. -/
lemma conditionalEntropy_unit_pair_obs {Ω Obs Tgt : Type*} [Finite Ω] [Finite Obs] [Finite Tgt]
    (p : PMF Ω) (obs : Ω → Obs) (tgt : Ω → Tgt) :
    conditionalEntropy (p.map fun ω => (((), obs ω), tgt ω)) =
      conditionalEntropy (p.map fun ω => (obs ω, tgt ω)) := by
  classical
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite Obs
  let := Fintype.ofFinite Tgt
  set joint := p.map fun ω => (obs ω, tgt ω)
  have h1 : (p.map fun ω => (((), obs ω), tgt ω)) =
      joint.map (fun q => (((), q.1), q.2)) := by
    simp [joint, PMF.map_comp, Function.comp_def]
  rw [h1, conditionalEntropy_eq_sum, conditionalEntropy_eq_sum]
  have hfst_eq : (joint.map (fun q => (((), q.1), q.2))).map Prod.fst =
      (joint.map Prod.fst).map (fun x => ((), x)) := by
    simp [PMF.map_comp, Function.comp_def]
  rw [hfst_eq, sum_map_mul]
  refine Finset.sum_congr rfl fun val _ => ?_
  by_cases hval : val ∈ (joint.map Prod.fst).support
  · have heqv : conditionalSnd (joint.map fun q => (((), q.1), q.2)) ((), val) =
        conditionalSnd joint val := by
      refine conditionalSnd_eq_of_scaled_slices _ joint ((), val) val 1 1 ?_ one_ne_zero
        ENNReal.one_ne_top fun z => ?_
      · rw [hfst_eq, PMF.mem_support_map_iff]; exact ⟨val, hval, rfl⟩
      · simp only [one_mul, PMF.map_apply]
        rw [tsum_eq_single (val, z)]
        · simp
        · intro ⟨a, b⟩ hab
          by_cases he : (((), val), z) = (((), a), b)
          · cases he; exact absurd rfl hab
          · simp [he]
    rw [heqv]
  · have hz : ((joint.map Prod.fst) val).toReal = 0 := by
      rw [(PMF.apply_eq_zero_iff _ _).mpr hval, ENNReal.toReal_zero]
    rw [hz, zero_mul, zero_mul]

/-- Filtering `p` on `f ω = y` and mapping by `g` agrees with `conditionalSnd` of `(f, g)`. -/
lemma map_filter_eq_conditionalSnd {Ω Obs Tgt : Type*}
    (p : PMF Ω) (f : Ω → Obs) (g : Ω → Tgt) (y : Obs)
    (hy : ∃ ω ∈ {ω | f ω = y}, ω ∈ p.support) :
    ((p.filter {ω | f ω = y} hy).map g) =
      conditionalSnd (p.map fun ω => (f ω, g ω)) y := by
  classical
  have hy' : y ∈ ((p.map fun ω => (f ω, g ω)).map Prod.fst).support := by
    rw [PMF.map_comp]
    change y ∈ (p.map f).support
    rcases hy with ⟨ω, hω, hsup⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨ω, hsup, hω⟩
  ext z
  rw [conditionalSnd_apply _ y hy', PMF.map_apply]
  have hfst : ((p.map fun ω => (f ω, g ω)).map Prod.fst) y = p.toOuterMeasure {ω | f ω = y} := by
    rw [PMF.map_comp]
    change (p.map f) y = _
    rw [PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun ω => ?_
    by_cases h : f ω = y
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hfst, PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω => ?_
  by_cases h1 : z = g ω <;> by_cases h2 : y = f ω
  · simp only [h1, h2, ite_true, PMF.filter_apply, ← PMF.toOuterMeasure_apply]
    rw [Set.indicator_of_mem (show ω ∈ {ω_1 | f ω_1 = f ω} from rfl)]
  · have hnmem : ω ∉ {ω | f ω = y} := fun h => h2 h.symm
    simp [h1, h2, PMF.filter_apply, Set.indicator_of_notMem hnmem]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Subadditivity of coordinate entropies: if `H(q) ≥ k * M - Δ` on `Fin k → α` and every
coordinate satisfies `H(q.map (· i)) ≤ M`, then every coordinate satisfies
`H(q.map (· i)) ≥ M - Δ`. -/
lemma coord_entropy_ge_of_sum_le {k : ℕ} {α : Type*} [Finite α]
    (q : PMF (Fin k → α)) {M Δ : ℝ} (hM : ∀ i : Fin k, entropy (q.map (· i)) ≤ M)
    (hH : (k : ℝ) * M - Δ ≤ entropy q) (r : Fin k) :
    M - Δ ≤ entropy (q.map (· r)) := by
  let := Fintype.ofFinite α
  have hsub := entropy_le_sum_entropy_map_eval q
  have hsplit : ∑ i : Fin k, entropy (q.map (· i)) =
      entropy (q.map (· r)) + ∑ i ∈ Finset.univ.erase r, entropy (q.map (· i)) := by
    rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ r)]
  have hrest : ∑ i ∈ Finset.univ.erase r, entropy (q.map (· i)) ≤ ((k : ℝ) - 1) * M := by
    calc ∑ i ∈ Finset.univ.erase r, entropy (q.map (· i))
        ≤ ∑ _i ∈ Finset.univ.erase r, M := Finset.sum_le_sum fun i _ => hM i
      _ = ((Finset.univ.erase r).card : ℝ) * M := by simp
      _ = ((k : ℝ) - 1) * M := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
          have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun h0 => by
            subst h0; exact r.elim0))
          rw [Nat.cast_sub hk1, Nat.cast_one]
  linarith

/-- Intersecting a measurable set with `p.support` preserves its `p.toOuterMeasure`. -/
lemma toOuterMeasure_inter_support {α : Type*} [Finite α] (p : PMF α) (S : Set α) :
    (p.toOuterMeasure (S ∩ p.support)).toReal = (p.toOuterMeasure S).toReal := by
  classical
  let := Fintype.ofFinite α
  rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ p.support
  · by_cases haS : a ∈ S <;> simp [ha, haS]
  · have hz : (p a).toReal = 0 := by
      rw [(p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero]
    simp [hz]

/-- Evaluating a uniformly random permutation at a fixed vertex yields the uniform distribution
on `Fin n`. -/
lemma uniform_perm_eval_eq_uniform {n : ℕ} (hn : 0 < n) (v₀ : Fin n) :
    have : Nonempty (Fin n) := ⟨v₀⟩
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π => π v₀) =
      PMF.uniformOfFintype (Fin n) := by
  have : Nonempty (Fin n) := ⟨v₀⟩
  let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  have hconst : ∀ y : Fin n, (U.map fun π => π v₀) y = (U.map fun π => π v₀) ⟨0, hn⟩ := by
    intro y
    let sw := Equiv.swap y ⟨0, hn⟩
    have hU_mul : U.map (fun x => sw * x) = U := by
      ext π
      rw [PMF.map_apply, tsum_eq_single (sw⁻¹ * π)]
      · simp [U, PMF.uniformOfFintype_apply]
      · intro π' hπ'
        refine ite_eq_right fun hEq => absurd ?_ hπ'
        rw [hEq, ← mul_assoc, inv_mul_cancel, one_mul]
    calc (U.map fun π => π v₀) y
        = ∑' π, if y = π v₀ then U π else 0 := by
          rw [PMF.map_apply]
          refine tsum_congr fun π => by by_cases h : y = π v₀ <;> simp [h]
      _ = ∑' π, if (⟨0, hn⟩ : Fin n) = (sw * π) v₀ then U π else 0 := by
          refine tsum_congr fun π => ?_
          have hiff : y = π v₀ ↔ (⟨0, hn⟩ : Fin n) = sw (π v₀) := by
            constructor
            · intro h; rw [← h]; simp [sw]
            · intro h
              have h1 := congrArg sw h
              simpa [sw] using h1
          by_cases h : y = π v₀
          · simp [Equiv.Perm.mul_apply, h, hiff.mp h]
          · simp [Equiv.Perm.mul_apply, h, mt hiff.mpr h]
      _ = ((U.map (fun x => sw * x)).map fun π => π v₀) ⟨0, hn⟩ := by
          rw [PMF.map_comp, PMF.map_apply]
          refine tsum_congr fun π => ?_
          simp only [Function.comp_def, Equiv.Perm.mul_apply]
          by_cases h : (⟨0, hn⟩ : Fin n) = sw (π v₀) <;> simp [h]
      _ = (U.map fun π => π v₀) ⟨0, hn⟩ := by rw [hU_mul]
  ext y
  rw [PMF.uniformOfFintype_apply]
  have hsum : ∑ y' : Fin n, (U.map fun π => π v₀) y' = 1 :=
    (tsum_fintype _).symm.trans (U.map fun π => π v₀).tsum_coe
  have hsum2 : (Fintype.card (Fin n) : ℝ≥0∞) * (U.map fun π => π v₀) y = 1 := by
    calc (Fintype.card (Fin n) : ℝ≥0∞) * (U.map fun π => π v₀) y
        = ∑ _y' : Fin n, (U.map fun π => π v₀) y := by simp
      _ = ∑ y' : Fin n, (U.map fun π => π v₀) y' :=
          Finset.sum_congr rfl fun y' _ => by rw [hconst y', hconst y]
      _ = 1 := hsum
  have hn0 : (Fintype.card (Fin n) : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_fin, hn.ne']
  have hntop : (Fintype.card (Fin n) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (U.map fun π => π v₀) y
      = ((Fintype.card (Fin n) : ℝ≥0∞) * (U.map fun π => π v₀) y) *
          (Fintype.card (Fin n) : ℝ≥0∞)⁻¹ := by
        rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hn0 hntop, one_mul]
    _ = (Fintype.card (Fin n) : ℝ≥0∞)⁻¹ := by rw [hsum2, one_mul]

/-- Decompose an expectation over `PMF.uniformOfFintype (Fin (k + 1) → α)` into head and tail. -/
lemma sum_uniform_finSucc_eq {α : Type*} [Fintype α] [Nonempty α] {k : ℕ}
    (F : (Fin (k + 1) → α) → ℝ) :
    ∑ x : (Fin (k + 1) → α), ((PMF.uniformOfFintype (Fin (k + 1) → α)) x).toReal * F x =
      ∑ a : α, ((PMF.uniformOfFintype α) a).toReal *
        ∑ tail : (Fin k → α), ((PMF.uniformOfFintype (Fin k → α)) tail).toReal *
          F (Fin.cons a tail) := by
  let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, fun j => x j.succ)
      left_inv := fun ⟨a, tail⟩ => by ext <;> simp
      right_inv := fun x => by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i }
  have hcard : (Fintype.card (Fin (k + 1) → α) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card (Fin k → α) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [pow_succ']
  calc ∑ x : (Fin (k + 1) → α), ((PMF.uniformOfFintype (Fin (k + 1) → α)) x).toReal * F x
      = ∑ p : α × (Fin k → α),
          ((PMF.uniformOfFintype (Fin (k + 1) → α)) (e p)).toReal * F (e p) :=
        (Equiv.sum_comp e _).symm
    _ = ∑ a : α, ∑ tail : (Fin k → α),
          ((PMF.uniformOfFintype (Fin (k + 1) → α)) (Fin.cons a tail)).toReal *
            F (Fin.cons a tail) := Fintype.sum_prod_type _
    _ = ∑ a : α, ((PMF.uniformOfFintype α) a).toReal *
          ∑ tail : (Fin k → α), ((PMF.uniformOfFintype (Fin k → α)) tail).toReal *
            F (Fin.cons a tail) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tail _ => ?_
        rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
          ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv]
        simp only [ENNReal.toReal_natCast, hcard, mul_inv]
        ring

/-- Law of total expectation along a finite observation `obs : Ω → Obs`. -/
lemma sum_eq_sum_filter {Ω Obs : Type*} [Fintype Ω] [Fintype Obs]
    (p : PMF Ω) (obs : Ω → Obs) (score : Ω → ℝ) :
    ∑ ω : Ω, (p ω).toReal * score ω =
      ∑ val : Obs, ((p.map obs) val).toReal *
        @dite ℝ (val ∈ (p.map obs).support) (Classical.propDecidable _)
          (fun hval => ∑ ω : Ω, ((p.filter {ω' | obs ω' = val} (by
            rw [PMF.mem_support_map_iff] at hval
            rcases hval with ⟨ω₀, hω₀, rfl⟩
            exact ⟨ω₀, rfl, hω₀⟩)) ω).toReal * score ω)
          (fun _ => 0) := by
  classical
  have hsplit : ∀ ω : Ω, (p ω).toReal * score ω =
      ∑ val : Obs, if obs ω = val then (p ω).toReal * score ω else 0 := by
    intro ω; simp
  calc ∑ ω : Ω, (p ω).toReal * score ω
      = ∑ ω : Ω, ∑ val : Obs, if obs ω = val then (p ω).toReal * score ω else 0 :=
        Finset.sum_congr rfl fun ω _ => hsplit ω
    _ = ∑ val : Obs, ∑ ω : Ω, if obs ω = val then (p ω).toReal * score ω else 0 :=
        Finset.sum_comm
    _ = ∑ val : Obs, ((p.map obs) val).toReal *
          if hval : val ∈ (p.map obs).support then
            ∑ ω : Ω, ((p.filter {ω' | obs ω' = val} (by
              rw [PMF.mem_support_map_iff] at hval
              rcases hval with ⟨ω₀, hω₀, rfl⟩
              exact ⟨ω₀, rfl, hω₀⟩)) ω).toReal * score ω
          else 0 := by
        refine Finset.sum_congr rfl fun val _ => ?_
        by_cases hval : val ∈ (p.map obs).support
        · rw [dite_eq_left hval, Finset.mul_sum]
          have hmeas : ((p.map obs) val).toReal =
              (p.toOuterMeasure {ω' | obs ω' = val}).toReal := by
            rw [PMF.map_apply, tsum_fintype, toOuterMeasure_toReal_eq_sum_ite,
              ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases h : obs ω = val
            · simp [h]
            · simp [h, Ne.symm h]
          have hpos : 0 < (p.toOuterMeasure {ω' | obs ω' = val}).toReal := by
            rw [← hmeas]
            refine lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ?_)
            intro hz
            rw [ENNReal.toReal_eq_zero_iff] at hz
            rcases hz with hz | htop
            · exact hval hz
            · exact PMF.apply_ne_top _ _ htop
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : obs ω = val
          · rw [ite_eq_left h, filter_apply_toReal,
              ite_eq_left (show ω ∈ {ω' | obs ω' = val} from h), hmeas]
            field_simp [hpos.ne']
          · rw [ite_eq_right h, filter_apply_toReal,
              ite_eq_right (show ω ∉ {ω' | obs ω' = val} from h), zero_mul, mul_zero]
        · rw [dite_eq_right hval, mul_zero]
          refine Finset.sum_eq_zero fun ω _ => ?_
          by_cases h : obs ω = val
          · have h0 : p ω = 0 := by
              by_contra hne
              exact hval ((PMF.mem_support_map_iff obs p val).mpr
                ⟨ω, (PMF.mem_support_iff p ω).mpr hne, h⟩)
            simp [h, h0]
          · simp [h]

/-- Elementary polynomial-vs-exponential bound: for any `C > 0` and `δ > 0`, eventually
`n * exp (-n^(1/2) / C) ≤ δ`. -/
lemma exists_nat_mul_exp_neg_sqrt_le {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ) / C) ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (24 * C ^ 4 / δ)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  let x : ℝ := (n : ℝ) ^ (1 / 2 : ℝ) / C
  have hx_nonneg : 0 ≤ x := by positivity
  have hpow4 : x ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_nonneg 4
  have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  have hx4 : x ^ 4 = (n : ℝ) ^ 2 / C ^ 4 := by
    dsimp only [x]
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul hn_pos.le]
    norm_num
  rw [hfac4, hx4] at hpow4
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hrecip : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hx_eq : -(n : ℝ) ^ (1 / 2 : ℝ) / C = -x := by ring
  rw [hx_eq, hrecip, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  have hn_gt : 24 * C ^ 4 / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
  have hstep : (n : ℝ) ≤ δ * ((n : ℝ) ^ 2 / (24 * C ^ 4)) := by
    have hmul : 24 * C ^ 4 ≤ (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn_gt |>.le
    calc (n : ℝ) = (n : ℝ) * ((24 * C ^ 4) / (24 * C ^ 4)) := by
          have : (24 : ℝ) * C ^ 4 ≠ 0 := by positivity
          field_simp [this]
      _ ≤ (n : ℝ) * (((n : ℝ) * δ) / (24 * C ^ 4)) := by gcongr
      _ = δ * ((n : ℝ) ^ 2 / (24 * C ^ 4)) := by ring
  calc (n : ℝ) ≤ δ * ((n : ℝ) ^ 2 / (24 * C ^ 4)) := hstep
    _ = δ * (((n : ℝ) ^ 2 / C ^ 4) / 24) := by ring
    _ ≤ δ * Real.exp x := mul_le_mul_of_nonneg_left hpow4 hδ.le

end EntHelpers

/-! ### Reusable Round-1 (`Claim 10`) and Claim-11 Infrastructure (`kB ≥ 2`) -/

section StageOne

/-- Bob's conditional distribution on `Fin kB → Perm (Fin n)` after sending message `m₁`. -/
@[expose] noncomputable def condBobAfterM1 {kB n M₁ : ℕ} (_hn : 0 < n) (_hkB : 2 ≤ kB)
    (m₁ : (Fin kB → Equiv.Perm (Fin n)) → Fin M₁) (val : Fin M₁)
    (hval : val ∈ ((PMF.uniformOfFintype (Fin kB → Equiv.Perm (Fin n))).map m₁).support) :
    PMF (Fin kB → Equiv.Perm (Fin n)) :=
  (PMF.uniformOfFintype (Fin kB → Equiv.Perm (Fin n))).filter {fB | m₁ fB = val} (by
    rw [PMF.mem_support_map_iff] at hval
    rcases hval with ⟨fB, hfB, rfl⟩
    exact ⟨fB, rfl, hfB⟩)

/-- Condition that message `val : Fin M₁` is good for Round 1 (`Claim 10`). -/
@[expose] def isGoodM1 {kB n M₁ : ℕ} (hn : 0 < n) (hkB : 2 ≤ kB)
    (m₁ : (Fin kB → Equiv.Perm (Fin n)) → Fin M₁) (εB : ℝ) (val : Fin M₁) : Prop :=
  ∃ hval : val ∈ ((PMF.uniformOfFintype (Fin kB → Equiv.Perm (Fin n))).map m₁).support,
    (∀ r : Fin kB,
      (1 - 8 * εB) * (n : ℝ) * Real.logb 2 n ≤
        entropy ((condBobAfterM1 hn hkB m₁ val hval).map (· r))) ∧
    (have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩;
      (2 / 3 : ℝ) ≤ ((PMF.uniformOfFintype (Fin n)).toOuterMeasure
        {v₁ | (1 - 24 * εB) * Real.logb 2 n ≤
          entropy ((condBobAfterM1 hn hkB m₁ val hval).map (fun fB => fB ⟨0,
            by omega⟩ v₁))}).toReal)

lemma condBobAfterM1_eq {kB n M₁ : ℕ} (hn : 0 < n) (hkB : 2 ≤ kB)
    (m₁ : (Fin kB → Equiv.Perm (Fin n)) → Fin M₁) (val : Fin M₁)
    (hval : val ∈ ((PMF.uniformOfFintype (Fin kB → Equiv.Perm (Fin n))).map m₁).support) :
    condBobAfterM1 hn hkB m₁ val hval =
      (PMF.uniformOfFintype (Fin kB → Equiv.Perm (Fin n))).filter {fB | m₁ fB = val} (by
        rw [PMF.mem_support_map_iff] at hval
        rcases hval with ⟨fB, hfB, rfl⟩
        exact ⟨fB, rfl, hfB⟩) := rfl

lemma isGoodM1_iff {kB n M₁ : ℕ} (hn : 0 < n) (hkB : 2 ≤ kB)
    (m₁ : (Fin kB → Equiv.Perm (Fin n)) → Fin M₁) (εB : ℝ) (val : Fin M₁) :
    isGoodM1 hn hkB m₁ εB val ↔
      ∃ hval : val ∈ ((PMF.uniformOfFintype (Fin kB → Equiv.Perm (Fin n))).map m₁).support,
        (∀ r : Fin kB,
          (1 - 8 * εB) * (n : ℝ) * Real.logb 2 n ≤
            entropy ((condBobAfterM1 hn hkB m₁ val hval).map (· r))) ∧
        (have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩;
          (2 / 3 : ℝ) ≤ ((PMF.uniformOfFintype (Fin n)).toOuterMeasure
            {v₁ | (1 - 24 * εB) * Real.logb 2 n ≤
              entropy ((condBobAfterM1 hn hkB m₁ val hval).map (fun fB => fB ⟨0,
                by omega⟩ v₁))}).toReal) := Iff.rfl

/-- **Claim 10** (Round 1, generic for `kB ≥ 2`): if Bob's message `m₁` uses at most `εB n log₂ n`
bits (`2 * kB ≤ εB log₂ n`), then with probability at least `3 / 4` over `m₁`, every Bob layer
`fB r` retains entropy `≥ (1 - 8 εB) n log₂ n` and at least a `2 / 3` fraction of `v₁ ∈ Fin n` have
`H[fB₀(v₁) | m₁] ≥ (1 - 24 εB) log₂ n`. -/
theorem claim10_round1 {kB n M₁ : ℕ} (hn : 0 < n) (hkB : 2 ≤ kB) (hM₁ : 0 < M₁)
    (m₁ : (Fin kB → Equiv.Perm (Fin n)) → Fin M₁) {εB : ℝ} (hεB : 0 < εB)
    (hbits : Real.logb 2 M₁ ≤ εB * (n : ℝ) * Real.logb 2 n)
    (hn_log : 2 * (kB : ℝ) ≤ εB * Real.logb 2 n) :
    let U := PMF.uniformOfFintype (Fin kB → Equiv.Perm (Fin n))
    (3 / 4 : ℝ) ≤ ((U.map m₁).toOuterMeasure {val | isGoodM1 hn hkB m₁ εB val}).toReal := by
  classical
  dsimp only
  have : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let U := PMF.uniformOfFintype (Fin kB → Equiv.Perm (Fin n))
  let joint := U.map fun fB => (m₁ fB, fB)
  have hlogn_pos : 0 < Real.logb 2 n := by
    have hkB_ge : (2 : ℝ) * 2 ≤ εB * Real.logb 2 n := by
      have : (2 : ℝ) ≤ kB := by exact_mod_cast hkB
      linarith
    have : 0 < εB * Real.logb 2 n := by linarith
    exact (mul_pos_iff_of_pos_left hεB).mp this
  have hcond_ge : ((kB : ℝ) - 2 * εB) * (n : ℝ) * Real.logb 2 n ≤ conditionalEntropy joint := by
    have hobs := conditionalEntropy_add_obs_ge U (fun _ => ()) m₁ id
    rw [conditionalEntropy_unit_obs, conditionalEntropy_unit_pair_obs] at hobs
    have hU_ent := entropy_uniform_permVec_ge kB n hn
    have hmap_id : U.map id = U := PMF.map_id U
    have hlogM : Real.logb 2 (Fintype.card (Fin M₁)) ≤ εB * (n : ℝ) * Real.logb 2 n := by
      rwa [Fintype.card_fin]
    have h2k : (kB : ℝ) * (2 * (n : ℝ)) ≤ εB * (n : ℝ) * Real.logb 2 n := by nlinarith
    rw [hmap_id] at hobs
    have hobs' : entropy U - Real.logb 2 (Fintype.card (Fin M₁)) ≤ conditionalEntropy joint :=
      hobs
    have hU_ge : (kB : ℝ) * (n : ℝ) * Real.logb 2 n - εB * (n : ℝ) * Real.logb 2 n ≤ entropy U :=
      by linarith
    have hle1 : (kB : ℝ) * (n : ℝ) * Real.logb 2 n - 2 * εB * (n : ℝ) * Real.logb 2 n ≤
        conditionalEntropy joint := by linarith
    exact hle1.trans_eq' (by ring)
  have hmean_val : conditionalEntropy joint =
      ∑ val : Fin M₁, ((U.map m₁) val).toReal * entropy (conditionalSnd joint val) := by
    rw [conditionalEntropy_eq_sum]
    have hfst : joint.map Prod.fst = U.map m₁ := by simp [joint, PMF.map_comp, Function.comp_def]
    rw [hfst]
  have hM_bound : ∀ val ∈ (U.map m₁).support,
      entropy (conditionalSnd joint val) ≤ (kB : ℝ) * (n : ℝ) * Real.logb 2 n :=
    fun val _ => entropy_permVec_le hn _
  have hc_pos : 0 < 8 * εB * (n : ℝ) * Real.logb 2 n := by positivity
  have hcond_ge' : (kB : ℝ) * (n : ℝ) * Real.logb 2 n - 2 * εB * (n : ℝ) * Real.logb 2 n ≤
      conditionalEntropy joint := hcond_ge.trans_eq' (by ring)
  have hmarkov1 := pmf_markov_above_ge (U.map m₁) (fun val => entropy (conditionalSnd joint val))
    hM_bound hc_pos (by rw [← hmean_val]; exact hcond_ge')
  have hprob1 : (3 / 4 : ℝ) ≤ ((U.map m₁).toOuterMeasure
      ({val | (kB : ℝ) * (n : ℝ) * Real.logb 2 n - 8 * εB * (n : ℝ) * Real.logb 2 n ≤
        entropy (conditionalSnd joint val)} ∩ (U.map m₁).support)).toReal := by
    rw [toOuterMeasure_inter_support]
    refine le_trans ?_ hmarkov1
    have hdiv : (2 * εB * (n : ℝ) * Real.logb 2 n) / (8 * εB * (n : ℝ) * Real.logb 2 n) =
        (1 / 4 : ℝ) := by
      have hne : εB * (n : ℝ) * Real.logb 2 n ≠ 0 := by positivity
      field_simp [hne]
      norm_num
    linarith
  refine hprob1.trans (toOuterMeasure_toReal_mono (U.map m₁) fun val ⟨hval_ent, hval⟩ => ?_)
  simp only [Set.mem_ofPred_eq] at hval_ent ⊢
  have hcond_eq : condBobAfterM1 hn hkB m₁ val hval = conditionalSnd joint val := by
    have h1 := map_filter_eq_conditionalSnd U m₁ id val (by
      rw [PMF.mem_support_map_iff] at hval
      rcases hval with ⟨fB, hfB, rfl⟩
      exact ⟨fB, rfl, hfB⟩)
    rwa [PMF.map_id] at h1
  refine ⟨hval, ?_, ?_⟩
  · intro r
    have hcond_eq' : (kB : ℝ) * ((n : ℝ) * Real.logb 2 n) - 8 * εB * (n : ℝ) * Real.logb 2 n ≤
        entropy (condBobAfterM1 hn hkB m₁ val hval) := by
      rw [hcond_eq]; exact hval_ent.trans_eq' (by ring)
    have hr := coord_entropy_ge_of_sum_le (condBobAfterM1 hn hkB m₁ val hval)
      (fun i => entropy_perm_le hn _) hcond_eq' r
    linarith
  · have hr0 : (1 - 8 * εB) * (n : ℝ) * Real.logb 2 n ≤
        entropy ((condBobAfterM1 hn hkB m₁ val hval).map (· ⟨0, by omega⟩)) := by
      have hcond_eq' : (kB : ℝ) * ((n : ℝ) * Real.logb 2 n) - 8 * εB * (n : ℝ) * Real.logb 2 n ≤
          entropy (condBobAfterM1 hn hkB m₁ val hval) := by
        rw [hcond_eq]; exact hval_ent.trans_eq' (by ring)
      have hr := coord_entropy_ge_of_sum_le (condBobAfterM1 hn hkB m₁ val hval)
        (fun i => entropy_perm_le hn _) hcond_eq' ⟨0, by omega⟩
      linarith
    let P0 := (condBobAfterM1 hn hkB m₁ val hval).map (fun fB => fB ⟨0, by omega⟩)
    have hmap_eval : ∀ v₁ : Fin n,
        P0.map (fun τ : Equiv.Perm (Fin n) => τ v₁) =
          (condBobAfterM1 hn hkB m₁ val hval).map (fun fB => fB ⟨0, by omega⟩ v₁) := by
      intro v₁; simp [P0, PMF.map_comp, Function.comp_def]
    have hsub := entropy_le_sum_entropy_map_eval (P := P0.map (fun τ (v₁ : Fin n) => τ v₁))
    have hinj_coe : Function.Injective (fun (τ : Equiv.Perm (Fin n)) (v₁ : Fin n) => τ v₁) :=
      fun _ _ h => Equiv.ext (congrFun h)
    rw [entropy_map_of_injective _ hinj_coe] at hsub
    have hev_sum : (1 - 8 * εB) * Real.logb 2 n ≤
        ∑ v₁ : Fin n, ((PMF.uniformOfFintype (Fin n)) v₁).toReal *
          entropy ((condBobAfterM1 hn hkB m₁ val hval).map (fun fB => fB ⟨0, by omega⟩ v₁)) := by
      have hunif_val : ∀ v₁ : Fin n,
          ((PMF.uniformOfFintype (Fin n)) v₁).toReal = (n : ℝ)⁻¹ := by
        intro v₁
        simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fin]
      simp_rw [hunif_val, ← Finset.mul_sum]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← div_eq_inv_mul, le_div_iff₀ hn_pos]
      have hr0' : (1 - 8 * εB) * Real.logb 2 n * (n : ℝ) ≤ entropy P0 := hr0.trans_eq' (by ring)
      refine hr0'.trans (hsub.trans_eq ?_)
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [← hmap_eval v₁]
      simp [PMF.map_comp, Function.comp_def]
    let g₂ : Fin n → ℝ := fun v₁ =>
      entropy ((condBobAfterM1 hn hkB m₁ val hval).map (fun fB => fB ⟨0, by omega⟩ v₁))
    have hM2 : ∀ v₁ ∈ (PMF.uniformOfFintype (Fin n)).support, g₂ v₁ ≤ Real.logb 2 n :=
      fun v₁ _ => (entropy_le_log_card _).trans_eq (by rw [Fintype.card_fin])
    have hc2_pos : 0 < 24 * εB * Real.logb 2 n := by positivity
    have hev_sum' : Real.logb 2 n - 8 * εB * Real.logb 2 n ≤
        ∑ v₁ : Fin n, ((PMF.uniformOfFintype (Fin n)) v₁).toReal * g₂ v₁ :=
      hev_sum.trans_eq' (by ring)
    have hmarkov2 := pmf_markov_above_ge (PMF.uniformOfFintype (Fin n)) g₂
      (M := Real.logb 2 n) (δ := 8 * εB * Real.logb 2 n) (c := 24 * εB * Real.logb 2 n)
      hM2 hc2_pos hev_sum'
    have hdiv2 : (8 * εB * Real.logb 2 n) / (24 * εB * Real.logb 2 n) = (1 / 3 : ℝ) := by
      have hne : εB * Real.logb 2 n ≠ 0 := by positivity
      field_simp [hne]
      norm_num
    have heq_set : {v₁ : Fin n | (1 - 24 * εB) * Real.logb 2 n ≤
        entropy ((condBobAfterM1 hn hkB m₁ val hval).map (fun fB => fB ⟨0, by omega⟩ v₁))} =
        {v₁ : Fin n | Real.logb 2 n - 24 * εB * Real.logb 2 n ≤ g₂ v₁} := by
      ext v₁; simp only [Set.mem_ofPred_eq, g₂]; constructor <;> intro h <;> linarith
    rw [heq_set]
    refine le_trans ?_ hmarkov2
    linarith

/-- Conditional distribution of Bob's second layer `fB₁` given `V₂ = fB₀(v₁) = a` under `P`. -/
noncomputable def condBobF2AtV2 {kB n : ℕ} (hkB : 2 ≤ kB)
    (P : PMF (Fin kB → Equiv.Perm (Fin n))) (v₁ a : Fin n) : PMF (Equiv.Perm (Fin n)) :=
  conditionalSnd (P.map fun fB => (fB ⟨0, by omega⟩ v₁, fB ⟨1, hkB⟩)) a

/-- **Definition 21** (Locally good vertex `i ∈ V₄` with respect to `a ∈ V₂`). -/
def locallyGood {kB n : ℕ} (hkB : 2 ≤ kB) (P : PMF (Fin kB → Equiv.Perm (Fin n)))
    (v₁ : Fin n) (η₃ : ℝ) (a i : Fin n) : Prop :=
  a ∈ (P.map (fun fB => fB ⟨0, by omega⟩ v₁)).support ∧
  (1 - η₃) * Real.logb 2 n ≤ entropy ((condBobF2AtV2 hkB P v₁ a).map fun π => π⁻¹ i)

/-- **Definition 21** (Globally good vertex `i ∈ V₄`). -/
noncomputable def globallyGood {kB n : ℕ} (hkB : 2 ≤ kB)
    (P : PMF (Fin kB → Equiv.Perm (Fin n))) (v₁ : Fin n) (η₃ : ℝ) (i : Fin n) : Prop :=
  (1 / 4 : ℝ) ≤ ∑ a : Fin n,
    @ite ℝ (locallyGood hkB P v₁ η₃ a i) (Classical.propDecidable _)
      ((P.map (fun fB => fB ⟨0, by omega⟩ v₁)) a).toReal 0

/-- **Claim 22**: If `H[fB₁ | V₂ = a] ≥ (1 - η₂) n log₂ n`, then at least `3n / 4` vertices
`i ∈ Fin n` are locally good (`(1 - 4 η₂) log₂ n ≤ H[fB₁⁻¹(i) | V₂ = a]`). -/
theorem claim22_locallyGood_card {kB n : ℕ} (hn : 2 ≤ n) (hkB : 2 ≤ kB)
    (P : PMF (Fin kB → Equiv.Perm (Fin n))) (v₁ a : Fin n) {η₂ : ℝ} (hη₂ : 0 < η₂)
    (ha : a ∈ (P.map (fun fB => fB ⟨0, by omega⟩ v₁)).support)
    (hH : (1 - η₂) * (n : ℝ) * Real.logb 2 n ≤ entropy (condBobF2AtV2 hkB P v₁ a)) :
    have : Nonempty (Fin n) := ⟨v₁⟩
    let U := PMF.uniformOfFintype (Fin n)
    (3 / 4 : ℝ) ≤ (U.toOuterMeasure {i : Fin n | locallyGood hkB P v₁ (4 * η₂) a i}).toReal := by
  classical
  dsimp only
  have : Nonempty (Fin n) := ⟨v₁⟩
  let q := condBobF2AtV2 hkB P v₁ a
  let qinv := q.map (fun π : Equiv.Perm (Fin n) => π⁻¹)
  have hqinv_ent : entropy qinv = entropy q :=
    entropy_map_of_injective q inv_injective
  have hmap_eval : ∀ i : Fin n, qinv.map (fun π => π i) = q.map (fun π => π⁻¹ i) := by
    intro i; simp [qinv, PMF.map_comp, Function.comp_def]
  have hsub := entropy_le_sum_entropy_map_eval (P := qinv.map (fun π (i : Fin n) => π i))
  have hinj_coe : Function.Injective (fun (π : Equiv.Perm (Fin n)) (i : Fin n) => π i) :=
    fun _ _ h => Equiv.ext (congrFun h)
  rw [entropy_map_of_injective _ hinj_coe, hqinv_ent] at hsub
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hev_sum : (1 - η₂) * Real.logb 2 n ≤
      ∑ i : Fin n, ((PMF.uniformOfFintype (Fin n)) i).toReal *
        entropy (q.map (fun π => π⁻¹ i)) := by
    have hunif_val : ∀ i : Fin n, ((PMF.uniformOfFintype (Fin n)) i).toReal = (n : ℝ)⁻¹ := by
      intro i; simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fin]
    simp_rw [hunif_val, ← Finset.mul_sum]
    rw [← div_eq_inv_mul, le_div_iff₀ hn_pos]
    have hH' : (1 - η₂) * Real.logb 2 n * (n : ℝ) ≤ entropy q := hH.trans_eq' (by ring)
    refine hH'.trans (hsub.trans_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hmap_eval i]
    simp [PMF.map_comp, Function.comp_def]
  let g₂ : Fin n → ℝ := fun i => entropy (q.map (fun π => π⁻¹ i))
  have hM : ∀ i ∈ (PMF.uniformOfFintype (Fin n)).support, g₂ i ≤ Real.logb 2 n :=
    fun i _ => (entropy_le_log_card _).trans_eq (by rw [Fintype.card_fin])
  have hlog_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hc_pos : 0 < 4 * η₂ * Real.logb 2 n := by positivity
  have hev_sum' : Real.logb 2 n - η₂ * Real.logb 2 n ≤
      ∑ i : Fin n, ((PMF.uniformOfFintype (Fin n)) i).toReal * g₂ i :=
    hev_sum.trans_eq' (by ring)
  have hmarkov := pmf_markov_above_ge (PMF.uniformOfFintype (Fin n)) g₂
    (M := Real.logb 2 n) (δ := η₂ * Real.logb 2 n) (c := 4 * η₂ * Real.logb 2 n)
    hM hc_pos hev_sum'
  have heq_set : {i : Fin n | locallyGood hkB P v₁ (4 * η₂) a i} =
      {i : Fin n | Real.logb 2 n - 4 * η₂ * Real.logb 2 n ≤ g₂ i} := by
    ext i
    simp only [Set.mem_ofPred_eq, locallyGood, ha, true_and, g₂]
    constructor <;> intro h <;> linarith
  rw [heq_set]
  refine le_trans ?_ hmarkov
  have hdiv : (η₂ * Real.logb 2 n) / (4 * η₂ * Real.logb 2 n) = (1 / 4 : ℝ) := by
    have hne : η₂ * Real.logb 2 n ≠ 0 := by positivity
    field_simp [hne]
  linarith

/-- **Claim 23**: If `𝒜₂'` has `μ_B`-measure at least `1 / 2` and every `a ∈ 𝒜₂'` has at least
`(3 / 4) n` locally good vertices, then at least `n / 6` vertices `i ∈ Fin n` are globally good. -/
theorem claim23_globallyGood_card {kB n : ℕ} (hn : 2 ≤ n) (hkB : 2 ≤ kB)
    (P : PMF (Fin kB → Equiv.Perm (Fin n))) (v₁ : Fin n) {η₂ : ℝ} (hη₂ : 0 < η₂)
    (hA2 : let μB := P.map (fun fB => fB ⟨0, by omega⟩ v₁)
      (1 / 2 : ℝ) ≤ (μB.toOuterMeasure {a : Fin n |
        a ∈ μB.support ∧ (1 - η₂) * (n : ℝ) * Real.logb 2 n ≤
          entropy (condBobF2AtV2 hkB P v₁ a)}).toReal) :
    ((n : ℝ) / 6) ≤
      ((@Finset.filter (Fin n) (fun i : Fin n => globallyGood hkB P v₁ (4 * η₂) i)
        (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  have : Nonempty (Fin n) := ⟨v₁⟩
  let μB := P.map (fun fB => fB ⟨0, by omega⟩ v₁)
  let A2 : Finset (Fin n) := Finset.univ.filter fun a =>
    a ∈ μB.support ∧ (1 - η₂) * (n : ℝ) * Real.logb 2 n ≤ entropy (condBobF2AtV2 hkB P v₁ a)
  let G : Finset (Fin n) := Finset.univ.filter fun i => globallyGood hkB P v₁ (4 * η₂) i
  have hA2_mass : (1 / 2 : ℝ) ≤ ∑ a ∈ A2, (μB a).toReal := by
    dsimp only at hA2
    rw [toOuterMeasure_toReal_eq_sum_ite] at hA2
    refine hA2.trans_eq ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [μB]
  have hrow : ∀ a ∈ A2, (3 / 4 : ℝ) * (n : ℝ) ≤
      ((Finset.univ.filter fun i => locallyGood hkB P v₁ (4 * η₂) a i).card : ℝ) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have h22 := claim22_locallyGood_card hn hkB P v₁ a hη₂ ha.2.1 ha.2.2
    dsimp only at h22
    rw [toOuterMeasure_toReal_eq_sum_ite] at h22
    have hsum : (∑ i : Fin n, ((PMF.uniformOfFintype (Fin n)) i).toReal *
          if i ∈ {i | locallyGood hkB P v₁ (4 * η₂) a i} then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i => locallyGood hkB P v₁ (4 * η₂) a i).card : ℝ) / (n : ℝ) := by
      simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fin,
        ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero, Set.mem_ofPred_eq]
      rw [← Finset.sum_filter]
      simp [div_eq_mul_inv]
    rw [hsum] at h22
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rwa [le_div_iff₀ hn_pos] at h22
  have hdouble_lo : (3 / 8 : ℝ) * (n : ℝ) ≤
      ∑ i : Fin n, ∑ a : Fin n,
        if locallyGood hkB P v₁ (4 * η₂) a i then (μB a).toReal else 0 := by
    calc (3 / 8 : ℝ) * (n : ℝ)
        = (1 / 2 : ℝ) * ((3 / 4 : ℝ) * (n : ℝ)) := by ring
      _ ≤ (∑ a ∈ A2, (μB a).toReal) * ((3 / 4 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hA2_mass (by positivity)
      _ = ∑ a ∈ A2, (μB a).toReal * ((3 / 4 : ℝ) * (n : ℝ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ a ∈ A2, (μB a).toReal *
            ((Finset.univ.filter fun i => locallyGood hkB P v₁ (4 * η₂) a i).card : ℝ) := by
          refine Finset.sum_le_sum fun a ha =>
            mul_le_mul_of_nonneg_left (hrow a ha) ENNReal.toReal_nonneg
      _ = ∑ a ∈ A2, ∑ i : Fin n,
            if locallyGood hkB P v₁ (4 * η₂) a i then (μB a).toReal else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_filter]
          simp [mul_comm]
      _ ≤ ∑ a : Fin n, ∑ i : Fin n,
            if locallyGood hkB P v₁ (4 * η₂) a i then (μB a).toReal else 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A2) fun _ _ _ => ?_
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      _ = ∑ i : Fin n, ∑ a : Fin n,
            if locallyGood hkB P v₁ (4 * η₂) a i then (μB a).toReal else 0 := Finset.sum_comm
  have hdouble_hi : (∑ i : Fin n, ∑ a : Fin n,
        if locallyGood hkB P v₁ (4 * η₂) a i then (μB a).toReal else 0) ≤
      (G.card : ℝ) * 1 + ((n : ℝ) - (G.card : ℝ)) * (1 / 4 : ℝ) := by
    have hsplit : (∑ i : Fin n, ∑ a : Fin n,
          if locallyGood hkB P v₁ (4 * η₂) a i then (μB a).toReal else 0) =
        (∑ i ∈ G, ∑ a : Fin n,
          if locallyGood hkB P v₁ (4 * η₂) a i then (μB a).toReal else 0) +
        (∑ i ∈ Finset.univ \ G, ∑ a : Fin n,
          if locallyGood hkB P v₁ (4 * η₂) a i then (μB a).toReal else 0) :=
      (Finset.sum_sdiff (Finset.subset_univ G)).symm.trans (add_comm _ _)
    rw [hsplit]
    have hG_le : ∑ i ∈ G, ∑ a : Fin n,
          (if locallyGood hkB P v₁ (4 * η₂) a i then (μB a).toReal else 0) ≤
        (G.card : ℝ) * 1 := by
      calc ∑ i ∈ G, ∑ a : Fin n,
            (if locallyGood hkB P v₁ (4 * η₂) a i then (μB a).toReal else 0)
          ≤ ∑ _i ∈ G, ∑ a : Fin n, (μB a).toReal := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
            split_ifs
            · exact le_rfl
            · exact ENNReal.toReal_nonneg
        _ = (G.card : ℝ) * 1 := by simp [sum_toReal]
    have hGc_le : ∑ i ∈ Finset.univ \ G, ∑ a : Fin n,
          (if locallyGood hkB P v₁ (4 * η₂) a i then (μB a).toReal else 0) ≤
        ((n : ℝ) - (G.card : ℝ)) * (1 / 4 : ℝ) := by
      calc ∑ i ∈ Finset.univ \ G, ∑ a : Fin n,
            (if locallyGood hkB P v₁ (4 * η₂) a i then (μB a).toReal else 0)
          ≤ ∑ _i ∈ Finset.univ \ G, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_sdiff, Finset.mem_filter] at hi
            have hnot : ¬ globallyGood hkB P v₁ (4 * η₂) i := fun h => hi.2 ⟨Finset.mem_univ _, h⟩
            dsimp only [globallyGood] at hnot
            linarith
        _ = ((Finset.univ \ G).card : ℝ) * (1 / 4 : ℝ) := by simp
        _ = ((n : ℝ) - (G.card : ℝ)) * (1 / 4 : ℝ) := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ G), Finset.card_univ,
              Fintype.card_fin,
              Nat.cast_sub (Finset.card_le_univ G |> fun h => by simpa [Fintype.card_fin] using h)]
    linarith
  linarith

/-- Probability under `P` that the 2-step chase from `v₁` via Alice's permutation `σ` reaches
`i`. -/
@[expose] noncomputable def nextTwoProb {kB n : ℕ} (hkB : 2 ≤ kB)
    (P : PMF (Fin kB → Equiv.Perm (Fin n))) (v₁ : Fin n) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  (P.toOuterMeasure {fB | fB ⟨1, hkB⟩ (σ (fB ⟨0, by omega⟩ v₁)) = i}).toReal

theorem nextTwoProb_eq {kB n : ℕ} (hkB : 2 ≤ kB)
    (P : PMF (Fin kB → Equiv.Perm (Fin n))) (v₁ : Fin n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    nextTwoProb hkB P v₁ σ i =
      (P.toOuterMeasure {fB | fB ⟨1, hkB⟩ (σ (fB ⟨0, by omega⟩ v₁)) = i}).toReal := rfl

lemma nextTwoProb_eq_sum {kB n : ℕ} (hkB : 2 ≤ kB) (P : PMF (Fin kB → Equiv.Perm (Fin n)))
    (v₁ : Fin n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    nextTwoProb hkB P v₁ σ i =
      ∑ a : Fin n, ((P.map (fun fB => fB ⟨0, by omega⟩ v₁)) a).toReal *
        (((condBobF2AtV2 hkB P v₁ a).map (fun τ => τ⁻¹ i)) (σ a)).toReal := by
  classical
  let μB := P.map (fun fB => fB ⟨0, by omega⟩ v₁)
  rw [nextTwoProb, toOuterMeasure_toReal_eq_sum_ite]
  have hsum := sum_eq_sum_filter P (fun fB => fB ⟨0, by omega⟩ v₁)
    (fun fB => if fB ⟨1, hkB⟩ (σ (fB ⟨0, by omega⟩ v₁)) = i then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero, Set.mem_ofPred_eq] at hsum ⊢
  rw [hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ μB.support
  · rw [dite_eq_left ha]
    congr 1
    let Pf := P.filter {fB | fB ⟨0, by omega⟩ v₁ = a} (by
      rw [PMF.mem_support_map_iff] at ha
      rcases ha with ⟨fB, hfB, rfl⟩
      exact ⟨fB, rfl, hfB⟩)
    have hPf_map : Pf.map (fun fB => fB ⟨1, hkB⟩) = condBobF2AtV2 hkB P v₁ a :=
      map_filter_eq_conditionalSnd P (fun fB => fB ⟨0, by omega⟩ v₁) (fun fB => fB ⟨1, hkB⟩) a _
    have hinv_prob : (((condBobF2AtV2 hkB P v₁ a).map (fun τ => τ⁻¹ i)) (σ a)).toReal =
        (Pf.toOuterMeasure {fB | fB ⟨1, hkB⟩ (σ a) = i}).toReal := by
      rw [← hPf_map, PMF.map_comp, Function.comp_def, PMF.map_apply, tsum_fintype,
        toOuterMeasure_toReal_eq_sum_ite,
        ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
      refine Finset.sum_congr rfl fun fB _ => ?_
      have heqv : σ a = (fB ⟨1, hkB⟩).symm i ↔ fB ⟨1, hkB⟩ (σ a) = i :=
        Equiv.eq_symm_apply (fB ⟨1, hkB⟩)
      by_cases h : fB ⟨1, hkB⟩ (σ a) = i
      · have h1 : σ a = (fB ⟨1, hkB⟩)⁻¹ i := heqv.mpr h
        rw [ite_eq_left h1, ite_eq_left (show fB ∈ {fB | fB ⟨1, hkB⟩ (σ a) = i} from h), mul_one]
      · have h1 : σ a ≠ (fB ⟨1, hkB⟩)⁻¹ i := fun h' => h (heqv.mp h')
        rw [ite_eq_right h1, ENNReal.toReal_zero,
          ite_eq_right (show fB ∉ {fB | fB ⟨1, hkB⟩ (σ a) = i} from h), mul_zero]
    rw [hinv_prob, toOuterMeasure_toReal_eq_sum_ite]
    refine Finset.sum_congr rfl fun fB _ => ?_
    by_cases hPf : fB ∈ Pf.support
    · have hfa : fB ⟨0, by omega⟩ v₁ = a := by
        rw [PMF.mem_support_iff] at hPf
        by_contra hne
        apply hPf
        rw [PMF.filter_apply]
        have hnm : fB ∉ {fB' | fB' ⟨0, by omega⟩ v₁ = a} := hne
        rw [Set.indicator_of_notMem hnm, zero_mul]
      rw [hfa]
      by_cases hi : fB ⟨1, hkB⟩ (σ a) = i <;> simp [Pf, hi]
    · have hz : (Pf fB).toReal = 0 := by
        rw [(Pf.apply_eq_zero_iff fB).mpr hPf, ENNReal.toReal_zero]
      dsimp only [Pf] at hz
      rw [hz]
      simp
  · rw [dite_eq_right ha]
    have hz : (μB a).toReal = 0 := by
      rw [(μB.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero]
    rw [hz, zero_mul, zero_mul]

/-- **Claim 24**: For any globally good `i ∈ Fin n` (with `η₁ = 24 εB`, `η₃ = 72 εB`,
`672 * εB ≤ 1 / 2`), the probability over uniform `σ : Perm (Fin n)` that `nextTwoProb < 1/(20n)`
is at most `exp (-n^(1/2) / 13421772800)`. -/
theorem claim24_prob_le {kB n : ℕ} (hn : 2 ≤ n) (hkB : 2 ≤ kB)
    (P : PMF (Fin kB → Equiv.Perm (Fin n))) (v₁ i : Fin n) {εB : ℝ} (hεB : 0 < εB)
    (hεB_small : 672 * εB ≤ 1 / 2)
    (hV2 : (1 - 24 * εB) * Real.logb 2 n ≤ entropy (P.map (fun fB => fB ⟨0, by omega⟩ v₁)))
    (hi : globallyGood hkB P v₁ (72 * εB) i) :
    let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
    (U.toOuterMeasure
      {σ : Equiv.Perm (Fin n) | nextTwoProb hkB P v₁ σ i < 1 / (20 * (n : ℝ))}).toReal ≤
      Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ) / 13421772800) := by
  classical
  dsimp only
  have : Nonempty (Fin n) := ⟨v₁⟩
  let μB := P.map (fun fB => fB ⟨0, by omega⟩ v₁)
  let η₁ := 24 * εB
  let η₃ := 72 * εB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  let θμ := (2 : ℝ) ^ ((η₁ * Real.logb 2 n + 1) / (1 / 8 : ℝ)) / (n : ℝ)
  have hheavy_μ : (μB.toOuterMeasure {a : Fin n | θμ < (μB a).toReal}).toReal ≤ (1 / 8 : ℝ) := by
    have hV2' : Real.logb 2 (Fintype.card (Fin n)) - η₁ * Real.logb 2 n ≤ entropy μB := by
      rw [Fintype.card_fin]; dsimp only [η₁]; linarith
    have hh := heavy_mass_le_of_entropy_ge μB (δ := 1 / 8) (by positivity) (by norm_num)
      (by norm_num) hV2'
    simpa only [Fintype.card_fin] using hh
  let Gi := Finset.univ.filter fun a : Fin n =>
    locallyGood hkB P v₁ η₃ a i ∧ (μB a).toReal ≤ θμ
  have hGi_mass : (1 / 8 : ℝ) ≤ ∑ a ∈ Gi, (μB a).toReal := by
    have hloc_sum : (1 / 4 : ℝ) ≤ ∑ a : Fin n,
        if locallyGood hkB P v₁ η₃ a i then (μB a).toReal else 0 := hi
    have hheavy_sum : ∑ a : Fin n,
        (if θμ < (μB a).toReal then (μB a).toReal else 0) ≤ (1 / 8 : ℝ) := by
      calc ∑ a : Fin n, (if θμ < (μB a).toReal then (μB a).toReal else 0)
          = (μB.toOuterMeasure {a : Fin n | θμ < (μB a).toReal}).toReal := by
            rw [toOuterMeasure_toReal_eq_sum_ite]
            refine Finset.sum_congr rfl fun a _ => by simp
        _ ≤ 1 / 8 := hheavy_μ
    have hsplit : ∑ a : Fin n, (if locallyGood hkB P v₁ η₃ a i then (μB a).toReal else 0) ≤
        (∑ a ∈ Gi, (μB a).toReal) +
          ∑ a : Fin n, (if θμ < (μB a).toReal then (μB a).toReal else 0) := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hl : locallyGood hkB P v₁ η₃ a i <;> by_cases hθ : θμ < (μB a).toReal
      · simp [hl, hθ, not_le.mpr hθ]
      · simp [hl, hθ, not_lt.mp hθ]
      · simp [hl, hθ, ENNReal.toReal_nonneg]
      · simp [hl, hθ]
    linarith
  have hdec : ∀ a : Fin n, ∃ ν : PMF (Fin n),
      a ∈ Gi →
        (∀ r : Fin n, (1 / 2 : ℝ) * (ν r).toReal ≤
          (((condBobF2AtV2 hkB P v₁ a).map fun τ => τ⁻¹ i) r).toReal) ∧
        (∀ r : Fin n, (ν r).toReal ≤ 8 * (n : ℝ) ^ (2 * η₃ - 1)) := by
    intro a
    by_cases ha : a ∈ Gi
    · have ha' := (Finset.mem_filter.mp ha).2.1
      have hH_loc : Real.logb 2 (Fintype.card (Fin n)) - η₃ * Real.logb 2 n ≤
          entropy ((condBobF2AtV2 hkB P v₁ a).map fun τ => τ⁻¹ i) := by
        rw [Fintype.card_fin]; linarith [ha'.2]
      obtain ⟨ν₂, hpt, _, hmin⟩ := lemma17_pointwise_of_entropy_ge
        ((condBobF2AtV2 hkB P v₁ a).map fun τ => τ⁻¹ i)
        (A := η₃ * Real.logb 2 n) (δ := 1 / 2) (by positivity) (by norm_num) (by norm_num) hH_loc
      have hpt' : ∀ r : Fin n, (1 / 2 : ℝ) * (ν₂ r).toReal ≤
          (((condBobF2AtV2 hkB P v₁ a).map fun τ => τ⁻¹ i) r).toReal :=
        fun r => by linarith [hpt r]
      refine ⟨ν₂, fun _ => ⟨hpt', fun r => ?_⟩⟩
      have hmin_r := (le_minEntropy_iff ν₂).mp hmin r
      have hpow : (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card (Fin n)) -
          (η₃ * Real.logb 2 n + 1) / (1 / 2 : ℝ) + Real.logb 2 (1 - 1 / 2 : ℝ))) =
          8 * (n : ℝ) ^ (2 * η₃ - 1) := by
        have hcard : (Fintype.card (Fin n) : ℝ) = n := by exact_mod_cast Fintype.card_fin n
        have hlog_half : Real.logb 2 (1 - 1 / 2 : ℝ) = -1 := by
          rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
            Real.logb_rpow two_pos (by norm_num)]
        rw [hcard, hlog_half]
        have hexp_eq : -(Real.logb 2 n - (η₃ * Real.logb 2 n + 1) / (1 / 2 : ℝ) + (-1)) =
            3 + Real.logb 2 n * (2 * η₃ - 1) := by ring
        rw [hexp_eq, Real.rpow_add two_pos, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num,
          Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hn_pos]
      exact hmin_r.trans_eq hpow
    · exact ⟨PMF.pure a, fun h => absurd h ha⟩
  choose ν₂ hν₂ using hdec
  let g : Fin n → Fin n → ℝ := fun a r =>
    if a ∈ Gi then (1 / 2 : ℝ) * (μB a).toReal * (ν₂ a r).toReal else 0
  have hθμ_eq : θμ = 256 * (n : ℝ) ^ (8 * η₁ - 1) := by
    dsimp only [θμ]
    have h1 : (η₁ * Real.logb 2 n + 1) / (1 / 8 : ℝ) = 8 + Real.logb 2 n * (8 * η₁) := by ring
    rw [h1, Real.rpow_add two_pos, show (2 : ℝ) ^ (8 : ℝ) = 256 by norm_num,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hn_pos,
      mul_div_assoc, Real.rpow_sub hn_pos, Real.rpow_one]
  let B : ℝ := 1024 * (n : ℝ) ^ (8 * η₁ + 2 * η₃ - 2)
  have hB_nonneg : 0 ≤ B := by positivity
  have hg_bounds : ∀ a r, 0 ≤ g a r ∧ g a r ≤ B := by
    intro a r
    dsimp only [g]
    split_ifs with ha
    · refine ⟨by positivity, ?_⟩
      have hμ_le : (μB a).toReal ≤ 256 * (n : ℝ) ^ (8 * η₁ - 1) := by
        rw [← hθμ_eq]; exact (Finset.mem_filter.mp ha).2.2
      have hν_le := (hν₂ a ha).2 r
      calc (1 / 2 : ℝ) * (μB a).toReal * (ν₂ a r).toReal
          ≤ (1 / 2 : ℝ) * (256 * (n : ℝ) ^ (8 * η₁ - 1)) * (8 * (n : ℝ) ^ (2 * η₃ - 1)) := by
            gcongr
        _ = 1024 * ((n : ℝ) ^ (8 * η₁ - 1) * (n : ℝ) ^ (2 * η₃ - 1)) := by ring
        _ = 1024 * (n : ℝ) ^ (8 * η₁ + 2 * η₃ - 2) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
    · exact ⟨le_rfl, hB_nonneg⟩
  have hg_diff : ∀ a x x', |g a x - g a x'| ≤ B := by
    intro a x x'
    rw [abs_sub_le_iff]
    constructor <;> linarith [(hg_bounds a x).1, (hg_bounds a x).2,
      (hg_bounds a x').1, (hg_bounds a x').2]
  let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  let f : Equiv.Perm (Fin n) → ℝ := fun π => ∑ a : Fin n, g a (π (Fin.castLE (le_refl n) a))
  have hf_le : ∀ σ : Equiv.Perm (Fin n), f σ ≤ nextTwoProb hkB P v₁ σ i := by
    intro σ
    rw [nextTwoProb_eq_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    dsimp only [g, Fin.castLE_refl, id]
    split_ifs with ha
    · calc (1 / 2 : ℝ) * (μB a).toReal * (ν₂ a (σ a)).toReal
          = (μB a).toReal * ((1 / 2 : ℝ) * (ν₂ a (σ a)).toReal) := by ring
        _ ≤ (μB a).toReal *
              (((condBobF2AtV2 hkB P v₁ a).map fun τ => τ⁻¹ i) (σ a)).toReal :=
            mul_le_mul_of_nonneg_left ((hν₂ a ha).1 (σ a)) ENNReal.toReal_nonneg
    · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hmean_ge : 1 / (16 * (n : ℝ)) ≤ ∑ π', (U π').toReal * f π' := by
    calc ∑ π', (U π').toReal * f π'
        = ∑ a : Fin n, ∑ π', (U π').toReal * g a (π' a) := by
          dsimp only [f]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ a : Fin n, ∑ r : Fin n, ((PMF.uniformOfFintype (Fin n)) r).toReal * g a r := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← uniform_perm_eval_eq_uniform (by omega : 0 < n) a, sum_map_mul]
      _ = ∑ a : Fin n, (1 / (n : ℝ)) * ∑ r : Fin n, g a r := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fin,
            ENNReal.toReal_natCast, ← Finset.mul_sum, one_div]
      _ = (1 / (n : ℝ)) * ∑ a : Fin n, ∑ r : Fin n, g a r := by rw [← Finset.mul_sum]
      _ = (1 / (n : ℝ)) * ∑ a : Fin n,
            if a ∈ Gi then (1 / 2 : ℝ) * (μB a).toReal else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [g]
          split_ifs with ha
          · rw [← Finset.mul_sum, sum_toReal, mul_one]
          · simp
      _ = (1 / (n : ℝ)) * ∑ a ∈ Gi, (1 / 2 : ℝ) * (μB a).toReal := by
          congr 1
          rw [Finset.sum_ite_mem Finset.univ Gi (fun a => (1 / 2 : ℝ) * (μB a).toReal),
            Finset.univ_inter]
      _ ≥ (1 / (n : ℝ)) * ((1 / 2 : ℝ) * (1 / 8 : ℝ)) := by
          rw [← Finset.mul_sum]
          gcongr
      _ = 1 / (16 * (n : ℝ)) := by ring
  let t : ℝ := 1 / (80 * (n : ℝ))
  have ht : 0 ≤ t := by positivity
  have hconc := perm_sum_eval_le_mean_sub (by omega : 0 < n) (le_refl n) g hB_nonneg ht hg_diff
  have hsub_set : {σ : Equiv.Perm (Fin n) | nextTwoProb hkB P v₁ σ i < 1 / (20 * (n : ℝ))} ⊆
      {σ : Equiv.Perm (Fin n) | f σ ≤ (∑ π', (U π').toReal * f π') - t} := by
    intro σ hσ
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    have hfσ := hf_le σ
    have hcalc : (1 / (20 * (n : ℝ))) = 1 / (16 * (n : ℝ)) - t := by
      dsimp only [t]; ring
    linarith
  have hmono := toOuterMeasure_toReal_mono U hsub_set
  refine hmono.trans (hconc.trans (Real.exp_le_exp.mpr ?_))
  have hB_sq : 2 * (n : ℝ) * B ^ 2 =
      2097152 * (n : ℝ) ^ (16 * η₁ + 4 * η₃ - 3) := by
    dsimp only [B]
    have hpow2 : ((n : ℝ) ^ (8 * η₁ + 2 * η₃ - 2)) ^ 2 =
        (n : ℝ) ^ (16 * η₁ + 4 * η₃ - 4) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
      ring_nf
    calc 2 * (n : ℝ) * (1024 * (n : ℝ) ^ (8 * η₁ + 2 * η₃ - 2)) ^ 2
        = 2097152 * ((n : ℝ) ^ (16 * η₁ + 4 * η₃ - 4) * (n : ℝ) ^ (1 : ℝ)) := by
          rw [mul_pow, hpow2, Real.rpow_one]; ring
      _ = 2097152 * (n : ℝ) ^ (16 * η₁ + 4 * η₃ - 3) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
  have hexp_eq : -(t ^ 2) / (2 * (n : ℝ) * B ^ 2) =
      -((n : ℝ) ^ (1 - (16 * η₁ + 4 * η₃))) / 13421772800 := by
    rw [hB_sq]
    dsimp only [t]
    have ht2 : (1 / (80 * (n : ℝ))) ^ 2 = 1 / (6400 * (n : ℝ) ^ 2) := by ring
    rw [ht2]
    have hsub_rpow : (n : ℝ) ^ (1 - (16 * η₁ + 4 * η₃)) =
        ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (16 * η₁ + 4 * η₃ - 3))⁻¹ := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
      congr 1; ring
    have hrpow2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) := Real.rpow_natCast n 2
    rw [hsub_rpow, hrpow2]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hrpow_ne : (n : ℝ) ^ (16 * η₁ + 4 * η₃ - 3) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hn_ne, hrpow_ne]
    ring
  rw [hexp_eq]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hexp_ge : (1 / 2 : ℝ) ≤ 1 - (16 * η₁ + 4 * η₃) := by
    dsimp only [η₁, η₃]; linarith
  have hrpow_mono : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - (16 * η₁ + 4 * η₃)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hexp_ge
  linarith

/-- **Claim 11** (Main Claim, generic for `kB ≥ 2`): under good `(m₁, v₁)` with small `εB`
(`672 εB ≤ 1 / 2`, `1 ≤ εB * n`), there is a set `𝒜₄ ⊆ Fin n` of size `≥ n / 6` such that
with probability at least `1 - n * exp(-n^(1/2) / 13421772800)` over uniform `σ : Perm (Fin n)`,
every `b ∈ 𝒜₄` has `nextTwoProb hkB P v₁ σ b ≥ 1 / (20 n)`. -/
theorem claim11_main_claim {kB n : ℕ} (hn : 2 ≤ n) (hkB : 2 ≤ kB)
    (P : PMF (Fin kB → Equiv.Perm (Fin n))) (v₁ : Fin n) {εB : ℝ} (hεB : 0 < εB)
    (hεB_small : 672 * εB ≤ 1 / 2) (hn_eps : 1 ≤ εB * (n : ℝ))
    (hF2 : (1 - 8 * εB) * (n : ℝ) * Real.logb 2 n ≤ entropy (P.map (· ⟨1, hkB⟩)))
    (hV2 : (1 - 24 * εB) * Real.logb 2 n ≤ entropy (P.map (fun fB => fB ⟨0, by omega⟩ v₁))) :
    ∃ 𝒜₄ : Finset (Fin n), (n : ℝ) / 6 ≤ (𝒜₄.card : ℝ) ∧
      ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
        {σ | ∃ b ∈ 𝒜₄, nextTwoProb hkB P v₁ σ b < 1 / (20 * (n : ℝ))}).toReal ≤
          (n : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ) / 13421772800) := by
  classical
  let μB := P.map (fun fB => fB ⟨0, by omega⟩ v₁)
  let joint := P.map fun fB => (fB ⟨0, by omega⟩ v₁, fB ⟨1, hkB⟩)
  have hlog_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hcond_ge : (n : ℝ) * Real.logb 2 n - 9 * εB * (n : ℝ) * Real.logb 2 n ≤
      conditionalEntropy joint := by
    have hobs := conditionalEntropy_add_obs_ge P (fun _ => ())
      (fun fB => fB ⟨0, by omega⟩ v₁) (fun fB => fB ⟨1, hkB⟩)
    rw [conditionalEntropy_unit_obs, conditionalEntropy_unit_pair_obs] at hobs
    have hcard : Real.logb 2 (Fintype.card (Fin n)) ≤ εB * (n : ℝ) * Real.logb 2 n := by
      rw [Fintype.card_fin]
      calc Real.logb 2 n = 1 * Real.logb 2 n := (one_mul _).symm
        _ ≤ (εB * (n : ℝ)) * Real.logb 2 n := mul_le_mul_of_nonneg_right hn_eps hlog_pos.le
        _ = εB * (n : ℝ) * Real.logb 2 n := by ring
    have hF2' : (n : ℝ) * Real.logb 2 n - 8 * εB * (n : ℝ) * Real.logb 2 n ≤
        entropy (P.map (· ⟨1, hkB⟩)) := hF2.trans_eq' (by ring)
    linarith
  have hmean : conditionalEntropy joint =
      ∑ a : Fin n, (μB a).toReal * entropy (condBobF2AtV2 hkB P v₁ a) := by
    rw [conditionalEntropy_eq_sum]
    have hfst : joint.map Prod.fst = μB := by simp [joint, μB, PMF.map_comp, Function.comp_def]
    rw [hfst]
    rfl
  have hM : ∀ a ∈ μB.support, entropy (condBobF2AtV2 hkB P v₁ a) ≤ (n : ℝ) * Real.logb 2 n :=
    fun a _ => entropy_perm_le (by omega) _
  have hc_pos : 0 < 18 * εB * (n : ℝ) * Real.logb 2 n := by positivity
  have hmarkov := pmf_markov_above_ge μB (fun a => entropy (condBobF2AtV2 hkB P v₁ a))
    hM hc_pos (by rw [← hmean]; exact hcond_ge)
  have hA2 : (1 / 2 : ℝ) ≤ (μB.toOuterMeasure {a : Fin n |
      a ∈ μB.support ∧ (1 - 18 * εB) * (n : ℝ) * Real.logb 2 n ≤
        entropy (condBobF2AtV2 hkB P v₁ a)}).toReal := by
    have heq : {a : Fin n | a ∈ μB.support ∧ (1 - 18 * εB) * (n : ℝ) * Real.logb 2 n ≤
          entropy (condBobF2AtV2 hkB P v₁ a)} =
        {a : Fin n | (n : ℝ) * Real.logb 2 n - 18 * εB * (n : ℝ) * Real.logb 2 n ≤
          entropy (condBobF2AtV2 hkB P v₁ a)} ∩ μB.support := by
      ext a
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨by linarith, h1⟩
      · exact ⟨h2, by linarith⟩
    rw [heq, toOuterMeasure_inter_support]
    refine le_trans ?_ hmarkov
    have hdiv : (9 * εB * (n : ℝ) * Real.logb 2 n) / (18 * εB * (n : ℝ) * Real.logb 2 n) =
        (1 / 2 : ℝ) := by
      have hne : εB * (n : ℝ) * Real.logb 2 n ≠ 0 := by positivity
      field_simp [hne]
      norm_num
    linarith
  let 𝒜₄ := Finset.univ.filter fun i : Fin n => globallyGood hkB P v₁ (4 * (18 * εB)) i
  have hcard_ge := claim23_globallyGood_card hn hkB P v₁ (by positivity) hA2
  refine ⟨𝒜₄, hcard_ge, ?_⟩
  let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  have hunion : (U.toOuterMeasure {σ | ∃ b ∈ 𝒜₄,
    nextTwoProb hkB P v₁ σ b < 1 / (20 * (n : ℝ))}).toReal ≤
      ∑ b ∈ 𝒜₄, (U.toOuterMeasure {σ | nextTwoProb hkB P v₁ σ b < 1 / (20 * (n : ℝ))}).toReal := by
    simp_rw [toOuterMeasure_toReal_eq_sum_ite, Set.mem_ofPred_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases hex : ∃ b ∈ 𝒜₄, nextTwoProb hkB P v₁ σ b < 1 / (20 * (n : ℝ))
    · rw [ite_eq_left hex, mul_one]
      rcases hex with ⟨b₀, hb₀, hlt₀⟩
      have hf_nn : ∀ b ∈ 𝒜₄, 0 ≤ (U σ).toReal *
          if nextTwoProb hkB P v₁ σ b < 1 / (20 * (n : ℝ)) then (1 : ℝ) else 0 :=
        fun b _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      calc (U σ).toReal
          = (U σ).toReal *
              if nextTwoProb hkB P v₁ σ b₀ < 1 / (20 * (n : ℝ)) then (1 : ℝ) else 0 := by
            rw [ite_eq_left hlt₀, mul_one]
        _ ≤ ∑ b ∈ 𝒜₄, (U σ).toReal *
              if nextTwoProb hkB P v₁ σ b < 1 / (20 * (n : ℝ)) then (1 : ℝ) else 0 :=
            Finset.single_le_sum hf_nn hb₀
    · rw [ite_eq_right hex, mul_zero]
      exact Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (by
        split_ifs <;> positivity)
  have heach : ∀ b ∈ 𝒜₄,
      (U.toOuterMeasure {σ | nextTwoProb hkB P v₁ σ b < 1 / (20 * (n : ℝ))}).toReal ≤
        Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ) / 13421772800) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    have hb' : globallyGood hkB P v₁ (72 * εB) b := by
      simpa [show 4 * (18 * εB) = 72 * εB by ring] using hb.2
    exact claim24_prob_le hn hkB P v₁ b hεB hεB_small hV2 hb'
  have h𝒜₄_le : (𝒜₄.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ 𝒜₄).trans_eq (Fintype.card_fin n)
  calc (U.toOuterMeasure {σ | ∃ b ∈ 𝒜₄, nextTwoProb hkB P v₁ σ b < 1 / (20 * (n : ℝ))}).toReal
      ≤ ∑ b ∈ 𝒜₄, (U.toOuterMeasure {σ | nextTwoProb hkB P v₁ σ b < 1 / (20 * (n : ℝ))}).toReal :=
        hunion
    _ ≤ ∑ _b ∈ 𝒜₄, Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ) / 13421772800) :=
        Finset.sum_le_sum heach
    _ = (𝒜₄.card : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ) / 13421772800) := by simp
    _ ≤ (n : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ) / 13421772800) :=
        mul_le_mul_of_nonneg_right h𝒜₄_le (Real.exp_pos _).le

end StageOne

end Papers.lipics_itcs_2026_110
