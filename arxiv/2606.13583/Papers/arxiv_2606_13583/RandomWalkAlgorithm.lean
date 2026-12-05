module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Ronitt Rubinfeld, "Testing
   Bipartiteness in Logarithmic Rounds", arXiv:2606.13583, https://arxiv.org/abs/2606.13583.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Papers.arxiv_2606_13583.BasicLemmas
public import Papers.arxiv_2606_13583.Defs
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_13583.BirthdayParadox

/-!
# Random Walks, the Goldreich–Ron Tester (`BipTest`), and Birthday Clash Bounds

This module formalizes the random-walk model, Algorithm 1 (`alg:main`, `BipTest`), its one-sided
error guarantee, Proposition 2.4 (`prop:distribution_of_endpoint`), Lemma 3.2
(`lem:even_odd_clash`), and Corollary 3.3 (`cor:even_odd_clash`) from Fei and Rubinfeld,
*"Testing Bipartiteness in Logarithmic Rounds"* (`arXiv:2606.13583`).

## Main definitions

- `simpleWalkStep`, `simpleWalkDist`: the one-step and `r`-step simple random walk on a multigraph.
- `lazyWalkWithLength`: a length-`m` lazy random walk recording both its endpoint and its
  `Bin(m, 1/2)` number of non-lazy steps.
- `HasParityClash`: existence of two walks ending at the same vertex with different step-count
  parities.
- `bipTestIter`, `bipTestOneRound`, `bipTest`: Algorithm 1 (`BipTest(G, m, ε)`).

## Main results

- `prop_distribution_of_endpoint` (`prop:distribution_of_endpoint`): the endpoint distribution of
  an `r`-step simple random walk starting from a non-isolated vertex `v` is `(P^r δ_v) dμ`.
- `bipTest_accept_of_bipartite` (Section 2.2 Proposition): if `G` is bipartite, `BipTest(G, m, ε)`
  accepts with probability `1`.
- `lem_even_odd_clash` (`lem:even_odd_clash`): if `‖Q_m δ_v - R_m δ_v‖₁ ≤ 2 - ε`, then
  `k ≥ 1000 ε⁻¹ √n` lazy walks of length `m` from `v` produce an even/odd endpoint clash with
  probability at least `2 / 3`.
- `cor_even_odd_clash` (`cor:even_odd_clash`): if `BipTest(G, m, ε)` rejects with probability at
  most `2 / 3`, then `𝔼_{v ∼ μ}[2 - ‖Q_m δ_v - R_m δ_v‖₁] ≤ 2 ε`.
-/

public section

namespace Papers.arxiv_2606_13583

open Finset BigOperators
open Cslib.WeightedCut Cslib.Probability.PMF

section RandomWalks

variable {V : Type*} [Fintype V]

private theorem pmf_bool_add (p : PMF Bool) : (p true).toReal + (p false).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at h
  have h1 := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_add (PMF.apply_ne_top p true) (PMF.apply_ne_top p false),
    ENNReal.toReal_one] at h1

private theorem pmf_bind_apply_toReal {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β)
    (b : β) : (p.bind f b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
    (fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (f a) b))]
  exact sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

private theorem pmf_map_apply_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    (p.map f b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ by
    split_ifs
    · exact PMF.apply_ne_top p a
    · exact ENNReal.zero_ne_top)]
  refine sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

private theorem pmf_ofReal_eq {α : Type*} {p q : PMF α}
    (h : ∀ a, (p a).toReal = (q a).toReal) : p = q := by
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p a) (PMF.apply_ne_top q a)).mp (h a)

/-- One step of the simple random walk on a multigraph `A` from vertex `v`. If `v` is isolated
(`rowDeg A v = 0`), the walk stays at `v`. -/
noncomputable def simpleWalkStep (A : V → V → ℕ) (v : V) : PMF V :=
  if h : 0 < rowDeg A v then
    PMF.ofFintype (fun u ↦ ENNReal.ofReal ((A v u : ℝ) / (rowDeg A v : ℝ))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ by positivity)]
      have hd : (0 : ℝ) < (rowDeg A v : ℝ) := by exact_mod_cast h
      have hsum : ∑ u : V, (A v u : ℝ) / (rowDeg A v : ℝ) = 1 := by
        rw [← sum_div]
        have hnum : ∑ u : V, (A v u : ℝ) = (rowDeg A v : ℝ) := by
          simp [rowDeg]
        rw [hnum, div_self hd.ne']
      rw [hsum, ENNReal.ofReal_one])
  else
    PMF.pure v

theorem simpleWalkStep_toReal_of_pos {A : V → V → ℕ} {v : V} (hv : 0 < rowDeg A v) (u : V) :
    (simpleWalkStep A v u).toReal = (A v u : ℝ) / (rowDeg A v : ℝ) := by
  unfold simpleWalkStep
  rw [dite_eq_left hv]
  change (ENNReal.ofReal ((A v u : ℝ) / (rowDeg A v : ℝ))).toReal = _
  exact ENNReal.toReal_ofReal (by positivity)

theorem simpleWalkStep_of_eq_zero {A : V → V → ℕ} {v : V} (hv : rowDeg A v = 0) :
    simpleWalkStep A v = PMF.pure v := by
  unfold simpleWalkStep
  exact dite_eq_right (by omega)

theorem mem_support_simpleWalkStep_iff {A : V → V → ℕ} {v : V} (hv : 0 < rowDeg A v) (u : V) :
    u ∈ (simpleWalkStep A v).support ↔ 0 < A v u := by
  rw [PMF.mem_support_iff]
  have hne_iff : (simpleWalkStep A v u ≠ 0) ↔ (simpleWalkStep A v u).toReal ≠ 0 := by
    rw [ENNReal.toReal_ne_zero]
    exact ⟨fun h ↦ ⟨h, PMF.apply_ne_top _ _⟩, fun h ↦ h.1⟩
  rw [hne_iff, simpleWalkStep_toReal_of_pos hv]
  have hd : (0 : ℝ) < (rowDeg A v : ℝ) := by exact_mod_cast hv
  constructor
  · intro hne
    by_contra h0
    have hA0 : A v u = 0 := by omega
    simp [hA0] at hne
  · intro hpos
    have hApos : (0 : ℝ) < (A v u : ℝ) := by exact_mod_cast hpos
    exact (div_pos hApos hd).ne'

/-- Distribution of the endpoint of an `r`-step simple random walk starting from `v`. -/
noncomputable def simpleWalkDist (A : V → V → ℕ) (v : V) : ℕ → PMF V
  | 0 => PMF.pure v
  | r + 1 => (simpleWalkDist A v r).bind (simpleWalkStep A)

theorem simpleWalkDist_zero (A : V → V → ℕ) (v : V) :
    simpleWalkDist A v 0 = PMF.pure v := by
  rfl

theorem simpleWalkDist_succ (A : V → V → ℕ) (v : V) (r : ℕ) :
    simpleWalkDist A v (r + 1) = (simpleWalkDist A v r).bind (simpleWalkStep A) := by
  rfl

theorem simpleWalkDist_toReal_succ (A : V → V → ℕ) (v : V) (r : ℕ) (u : V) :
    (simpleWalkDist A v (r + 1) u).toReal =
      ∑ w : V, (simpleWalkDist A v r w).toReal * (simpleWalkStep A w u).toReal :=
  pmf_bind_apply_toReal (simpleWalkDist A v r) (simpleWalkStep A) u

/-- **Proposition 2.4** (`prop:distribution_of_endpoint`): for any non-isolated vertex `v` and
nonnegative integer `r`, the endpoint distribution of an `r`-step simple random walk starting from
`v` is `(P^r δ_v) dμ`. -/
theorem prop_distribution_of_endpoint [DecidableEq V] {A : V → V → ℕ} (hA : IsMultigraph A)
    (hE : 0 < totalDoubledWeight A) {v : V} (hv : 0 < rowDeg A v) (r : ℕ) :
    simpleWalkDist A v r =
      densityPMF A ((markovOp A ^ r) (pointMass A v))
        (isProbDensity_markovOp_pow hA (isProbDensity_pointMass hE hv) r) := by
  induction r with
  | zero =>
    rw [simpleWalkDist_zero]
    refine pmf_ofReal_eq fun u ↦ ?_
    rw [densityPMF_toReal, pow_zero, one_apply_eq_self, ← densityPMF_toReal A (pointMass A v)
      (isProbDensity_pointMass hE hv), densityPMF_pointMass hE hv]
  | succ r ih =>
    refine pmf_ofReal_eq fun u ↦ ?_
    rw [simpleWalkDist_toReal_succ, ih, densityPMF_toReal]
    have hEpos : (0 : ℝ) < (totalDoubledWeight A : ℝ) := by exact_mod_cast hE
    have hstep_lhs : ∀ w : V,
        (densityPMF A ((markovOp A ^ r) (pointMass A v))
          (isProbDensity_markovOp_pow hA (isProbDensity_pointMass hE hv) r) w).toReal *
          (simpleWalkStep A w u).toReal =
        (markovOp A ^ r) (pointMass A v) w * ((A u w : ℝ) / (totalDoubledWeight A : ℝ)) := by
      intro w
      rw [densityPMF_toReal]
      by_cases hw : 0 < rowDeg A w
      · rw [simpleWalkStep_toReal_of_pos hw, degWeight_eq, hA.1 w u]
        have hdw : (rowDeg A w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
        field_simp [hdw, hEpos.ne']
      · have hw0 : rowDeg A w = 0 := by omega
        have hAw : A u w = 0 := by
          rw [hA.1 u w]
          have hle : A w u ≤ rowDeg A w :=
            Finset.single_le_sum (f := fun j ↦ A w j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
          omega
        simp [degWeight_eq, hw0, hAw]
    simp_rw [hstep_lhs]
    rw [pow_succ', mul_apply_eq_comp]
    by_cases hu : 0 < rowDeg A u
    · rw [markovOp_apply, degWeight_eq]
      have hdu : (rowDeg A u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
      rw [div_mul_div_cancel₀ hdu, sum_div]
      refine sum_congr rfl fun w _ ↦ by ring
    · have hu0 : rowDeg A u = 0 := by omega
      have hAu : ∀ w : V, A u w = 0 := fun w ↦ by
        have hle : A u w ≤ rowDeg A u :=
          Finset.single_le_sum (f := fun j ↦ A u j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
        omega
      simp [degWeight_eq, hu0, hAu]

/-- A length-`m` lazy random walk from `v`, returning the endpoint `u` paired with its
`\mathrm{Bin}(m, 1/2)` number of non-lazy steps `ℓ`. -/
noncomputable def lazyWalkWithLength (A : V → V → ℕ) (v : V) (m : ℕ) : PMF (V × Fin (m + 1)) :=
  (binomPMF m).bind fun ℓ ↦ (simpleWalkDist A v ℓ.val).map fun u ↦ (u, ℓ)

theorem lazyWalkWithLength_eq_bind (A : V → V → ℕ) (v : V) (m : ℕ) :
    lazyWalkWithLength A v m =
      (binomPMF m).bind fun ℓ ↦ (simpleWalkDist A v ℓ.val).map fun u ↦ (u, ℓ) := by
  rfl

theorem lazyWalkWithLength_toReal (A : V → V → ℕ) (v : V) (m : ℕ) (u : V) (ℓ : Fin (m + 1)) :
    (lazyWalkWithLength A v m (u, ℓ)).toReal =
      binomProb m ℓ.val * (simpleWalkDist A v ℓ.val u).toReal := by
  classical
  unfold lazyWalkWithLength
  rw [pmf_bind_apply_toReal, sum_eq_single ℓ]
  · rw [binomPMF_toReal, pmf_map_apply_toReal, sum_eq_single u]
    · simp
    · intro w _ hwu; simp [hwu.symm]
    · intro h; exact absurd (Finset.mem_univ u) h
  · intro ℓ' _ hne
    rw [pmf_map_apply_toReal]
    have h0 : ∑ a : V, (if (u, ℓ) = (a, ℓ') then (simpleWalkDist A v ℓ'.val a).toReal else 0) =
        0 :=
      sum_eq_zero fun a _ ↦ by simp [hne.symm]
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

theorem lazyWalkWithLength_map_parity_toReal [DecidableEq V] {A : V → V → ℕ} (hA : IsMultigraph A)
    (hE : 0 < totalDoubledWeight A) {v : V} (hv : 0 < rowDeg A v) (m : ℕ) (u : V) (b : Bool) :
    ((lazyWalkWithLength A v m).map (fun p ↦ (p.1, decide (Odd p.2.val))) (u, b)).toReal =
      if b then (oddOp A m (pointMass A v) u * degWeight A u) / 2
      else (evenOp A m (pointMass A v) u * degWeight A u) / 2 := by
  rw [pmf_map_apply_toReal, Fintype.sum_prod_type]
  have houter : ∀ w : V,
      ∑ ℓ : Fin (m + 1),
        (if (u, b) = (w, decide (Odd ℓ.val)) then (lazyWalkWithLength A v m (w, ℓ)).toReal else 0) =
      if u = w then
        ∑ ℓ : Fin (m + 1),
          if b = decide (Odd ℓ.val) then
            binomProb m ℓ.val * ((markovOp A ^ ℓ.val) (pointMass A v) u * degWeight A u)
          else 0
      else 0 := by
    intro w
    by_cases hw : u = w
    · subst hw
      simp only [↓reduceIte]
      refine sum_congr rfl fun ℓ _ ↦ ?_
      simp only [Prod.mk.injEq, true_and]
      rw [lazyWalkWithLength_toReal, prop_distribution_of_endpoint hA hE hv ℓ.val,
        densityPMF_toReal]
    · simp only [hw, ↓reduceIte]
      exact sum_eq_zero fun ℓ _ ↦ by simp [hw]
  simp_rw [houter]
  rw [sum_eq_single u (fun w _ hwu ↦ by simp [hwu.symm]) (fun h ↦ absurd (Finset.mem_univ u) h)]
  simp only [↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    if b = decide (Odd j) then
      binomProb m j * ((markovOp A ^ j) (pointMass A v) u * degWeight A u)
    else 0)]
  cases b
  · have hf : ∀ j : ℕ, (false = decide (Odd j)) ↔ Even j := fun j ↦ by
      rw [eq_comm, decide_eq_false_iff_not, Nat.not_odd_iff_even]
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp_rw [hf]
    rw [← sum_filter, evenOp_eq_sum, LinearMap.sum_apply, Finset.sum_apply, sum_mul, sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, binomProb_eq]
    ring
  · have ht : ∀ j : ℕ, (true = decide (Odd j)) ↔ Odd j := fun j ↦ by
      rw [eq_comm, decide_eq_true_iff]
    simp only [↓reduceIte]
    simp_rw [ht]
    rw [← sum_filter, oddOp_eq_sum, LinearMap.sum_apply, Finset.sum_apply, sum_mul, sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, binomProb_eq]
    ring

/-! ### The Goldreich–Ron Algorithm `BipTest` (`alg:main`) -/

/-- Number of lazy random walks per sampled starting vertex in `alg:main`:
`k = ⌈10³ ε⁻¹ √n⌉`. -/
noncomputable def bipTestNumWalks (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈(1000 : ℝ) * ε⁻¹ * Real.sqrt n⌉₊

theorem bipTestNumWalks_eq (n : ℕ) (ε : ℝ) :
    bipTestNumWalks n ε = ⌈(1000 : ℝ) * ε⁻¹ * Real.sqrt n⌉₊ := by
  rfl

/-- Number of starting vertices sampled from `μ` in `alg:main`: `⌈4 / ε⌉`. -/
noncomputable def bipTestNumStarts (ε : ℝ) : ℕ :=
  ⌈(4 : ℝ) / ε⌉₊

theorem bipTestNumStarts_eq (ε : ℝ) : bipTestNumStarts ε = ⌈(4 : ℝ) / ε⌉₊ := by
  rfl

/-- Two walks in a collection have an even/odd endpoint clash (`line:odd_cycle` of `alg:main`). -/
def HasParityClash {m k : ℕ} (walks : Fin k → V × Fin (m + 1)) : Prop :=
  ∃ i j : Fin k, (walks i).2.val % 2 ≠ (walks j).2.val % 2 ∧ (walks i).1 = (walks j).1

omit [Fintype V] in
theorem hasParityClash_iff {m k : ℕ} (walks : Fin k → V × Fin (m + 1)) :
    HasParityClash walks ↔
      ∃ i j : Fin k, (walks i).2.val % 2 ≠ (walks j).2.val % 2 ∧ (walks i).1 = (walks j).1 := by
  rfl

/-- Boolean indicator for `¬HasParityClash`: returns `true` iff no parity clash occurs. -/
noncomputable def noParityClashBool {m k : ℕ} (walks : Fin k → V × Fin (m + 1)) : Bool :=
  @decide (¬HasParityClash walks) (Classical.propDecidable _)

omit [Fintype V] in
theorem noParityClashBool_eq_true_iff {m k : ℕ} (walks : Fin k → V × Fin (m + 1)) :
    noParityClashBool walks = true ↔ ¬HasParityClash walks :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

omit [Fintype V] in
theorem noParityClashBool_eq_false_iff {m k : ℕ} (walks : Fin k → V × Fin (m + 1)) :
    noParityClashBool walks = false ↔ HasParityClash walks := by
  rw [noParityClashBool, @decide_eq_false_iff_not _ (Classical.propDecidable _), not_not]

/-- One inner loop iteration of `BipTest` (`line:each_vertex_v`–`line:reject` of `alg:main`):
perform `k` independent length-`m` lazy walks from `v`, returning `false` (`reject`) iff a parity
clash occurs and `true` (`accept`) otherwise. -/
noncomputable def bipTestIter (A : V → V → ℕ) (m k : ℕ) (v : V) : PMF Bool :=
  (iid (lazyWalkWithLength A v m) k).map noParityClashBool

theorem bipTestIter_eq_map (A : V → V → ℕ) (m k : ℕ) (v : V) :
    bipTestIter A m k v = (iid (lazyWalkWithLength A v m) k).map noParityClashBool := by
  rfl

/-- One independent trial of `BipTest`: sample `v ~ μ` and run `bipTestIter A m k v`. -/
noncomputable def bipTestOneRound (A : V → V → ℕ) (hE : 0 < totalDoubledWeight A)
    (m k : ℕ) : PMF Bool :=
  (stationaryDist A hE).bind (bipTestIter A m k)

theorem bipTestOneRound_eq_bind (A : V → V → ℕ) (hE : 0 < totalDoubledWeight A) (m k : ℕ) :
    bipTestOneRound A hE m k = (stationaryDist A hE).bind (bipTestIter A m k) := by
  rfl

/-- **Algorithm 1** (`alg:main`, `\textsc{BipTest}(G, m, \varepsilon)`): sample `⌈4 / ε⌉`
vertices independently from `μ`, perform `k = ⌈10³ ε⁻¹ √n⌉` length-`m` lazy random walks from
each, and return `true` (`accept`) iff no sampled vertex produces a parity clash. -/
noncomputable def bipTest (A : V → V → ℕ) (hE : 0 < totalDoubledWeight A)
    (m : ℕ) (ε : ℝ) : PMF Bool :=
  (iid (bipTestOneRound A hE m (bipTestNumWalks (Fintype.card V) ε))
    (bipTestNumStarts ε)).map fun results ↦ decide (∀ a, results a = true)

theorem bipTest_eq_map (A : V → V → ℕ) (hE : 0 < totalDoubledWeight A) (m : ℕ) (ε : ℝ) :
    bipTest A hE m ε =
      (iid (bipTestOneRound A hE m (bipTestNumWalks (Fintype.card V) ε))
        (bipTestNumStarts ε)).map fun results ↦ decide (∀ a, results a = true) := by
  rfl

theorem bipTestIter_toReal_false (A : V → V → ℕ) (m k : ℕ) (v : V) :
    (bipTestIter A m k v false).toReal =
      ((iid (lazyWalkWithLength A v m) k).toOuterMeasure {w | HasParityClash w}).toReal := by
  classical
  unfold bipTestIter
  rw [pmf_map_apply_toReal, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  refine sum_congr rfl fun w _ ↦ ?_
  by_cases h : HasParityClash w
  · have hm : w ∈ {w | HasParityClash w} := h
    have hd : noParityClashBool w = false := (noParityClashBool_eq_false_iff w).mpr h
    rw [hd, ite_eq_left rfl, ite_eq_left hm, mul_one]
  · have hm : w ∉ {w | HasParityClash w} := h
    have hd : noParityClashBool w = true := (noParityClashBool_eq_true_iff w).mpr h
    rw [hd, ite_eq_right Bool.false_ne_true, ite_eq_right hm, mul_zero]

theorem bipTestOneRound_toReal_false (A : V → V → ℕ) (hE : 0 < totalDoubledWeight A)
    (m k : ℕ) :
    (bipTestOneRound A hE m k false).toReal =
      ∑ v : V, degWeight A v * (bipTestIter A m k v false).toReal := by
  unfold bipTestOneRound
  rw [pmf_bind_apply_toReal]
  refine sum_congr rfl fun v _ ↦ by rw [stationaryDist_toReal]

theorem bipTest_toReal_true (A : V → V → ℕ) (hE : 0 < totalDoubledWeight A)
    (m : ℕ) (ε : ℝ) :
    (bipTest A hE m ε true).toReal =
      ((bipTestOneRound A hE m (bipTestNumWalks (Fintype.card V) ε) true).toReal) ^
        (bipTestNumStarts ε) := by
  unfold bipTest
  set p := bipTestOneRound A hE m (bipTestNumWalks (Fintype.card V) ε)
  set L := bipTestNumStarts ε
  rw [pmf_map_apply_toReal]
  have hsingle : ∀ r : Fin L → Bool,
      (if true = decide (∀ a, r a = true) then (iid p L r).toReal else 0) =
      if r = fun _ ↦ true then (iid p L r).toReal else 0 := by
    intro r
    refine if_congr ?_ rfl rfl
    simp [funext_iff]
  simp_rw [hsingle]
  rw [sum_eq_single (fun _ : Fin L ↦ true)]
  · simp [iid_apply]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem bipTest_toReal_false_add_true (A : V → V → ℕ) (hE : 0 < totalDoubledWeight A)
    (m : ℕ) (ε : ℝ) :
    (bipTest A hE m ε false).toReal + (bipTest A hE m ε true).toReal = 1 := by
  linarith [pmf_bool_add (bipTest A hE m ε)]

/-! ### One-Sided Error on Bipartite Graphs (Section 2.2 Proposition) -/

private theorem simpleWalkDist_bipartite_parity {A : V → V → ℕ} (hA : IsMultigraph A)
    {c : V → Bool} (hc : ∀ u w, 0 < A u w → c u ≠ c w) {v : V} (hv : 0 < rowDeg A v)
    (r : ℕ) :
    ∀ u ∈ (simpleWalkDist A v r).support, 0 < rowDeg A u ∧ c u = xor (c v) (decide (Odd r)) := by
  induction r with
  | zero =>
    intro u hu
    rw [simpleWalkDist_zero, PMF.support_pure, Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨hv, by simp⟩
  | succ r ih =>
    intro u hu
    rw [simpleWalkDist_succ, PMF.mem_support_bind_iff] at hu
    obtain ⟨w, hw_supp, hu_step⟩ := hu
    obtain ⟨hw_deg, hw_col⟩ := ih w hw_supp
    have hAwu : 0 < A w u := (mem_support_simpleWalkStep_iff hw_deg u).mp hu_step
    have hu_deg : 0 < rowDeg A u := by
      have hAuw : 0 < A u w := by rwa [hA.1 u w]
      exact lt_of_lt_of_le hAuw
        (Finset.single_le_sum (f := fun j ↦ A u j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w))
    have hne : c w ≠ c u := hc w u hAwu
    refine ⟨hu_deg, ?_⟩
    have hodd : decide (Odd (r + 1)) = !decide (Odd r) := by
      by_cases hr : Odd r
      · have hnot : ¬Odd (r + 1) := by
          rcases hr with ⟨q, rfl⟩
          intro ⟨q', hq'⟩; omega
        simp [hr, hnot]
      · have hodd' : Odd (r + 1) := by
          obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp hr
          exact ⟨q, by omega⟩
        simp [hr, hodd']
    rw [hodd]
    cases hc_u : c u <;> cases hc_v : c v <;> cases hd : decide (Odd r) <;> simp_all

theorem bipTestIter_accept_of_bipartite {A : V → V → ℕ} (hA : IsMultigraph A)
    (hbip : IsBipartiteMultigraph A) {v : V} (hv : 0 < rowDeg A v) (m k : ℕ) :
    (bipTestIter A m k v true).toReal = 1 := by
  obtain ⟨c, hc⟩ := (isBipartiteMultigraph_iff A).mp hbip
  have hfalse : (bipTestIter A m k v false).toReal = 0 := by
    classical
    rw [bipTestIter_toReal_false, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    refine sum_eq_zero fun walks _ ↦ ?_
    by_cases hsupp : walks ∈ (iid (lazyWalkWithLength A v m) k).support
    · have hno : ¬HasParityClash walks := by
        rintro ⟨i, j, hmod, heq⟩
        have hmem_i : walks i ∈ (lazyWalkWithLength A v m).support := by
          rw [PMF.mem_support_iff] at hsupp ⊢
          intro h0
          apply hsupp
          rw [iid_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ i) h0
        have hmem_j : walks j ∈ (lazyWalkWithLength A v m).support := by
          rw [PMF.mem_support_iff] at hsupp ⊢
          intro h0
          apply hsupp
          rw [iid_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ j) h0
        have hwalk_supp : ∀ p ∈ (lazyWalkWithLength A v m).support,
            p.1 ∈ (simpleWalkDist A v p.2.val).support := by
          intro p hp
          rw [PMF.mem_support_iff] at hp ⊢
          have hp' : (lazyWalkWithLength A v m p).toReal ≠ 0 :=
            ENNReal.toReal_ne_zero.mpr ⟨hp, PMF.apply_ne_top _ _⟩
          rw [lazyWalkWithLength_toReal] at hp'
          intro h0
          exact hp' (by simp [h0])
        have hi_col := (simpleWalkDist_bipartite_parity hA hc hv (walks i).2.val
          (walks i).1 (hwalk_supp _ hmem_i)).2
        have hj_col := (simpleWalkDist_bipartite_parity hA hc hv (walks j).2.val
          (walks j).1 (hwalk_supp _ hmem_j)).2
        rw [heq] at hi_col
        have hxor : xor (c v) (decide (Odd (walks i).2.val)) =
            xor (c v) (decide (Odd (walks j).2.val)) := hi_col.symm.trans hj_col
        have hdec : decide (Odd (walks i).2.val) = decide (Odd (walks j).2.val) := by
          cases c v <;> simp_all
        have hiff : Odd (walks i).2.val ↔ Odd (walks j).2.val := by
          simpa using congrArg (· = true) hdec
        rw [Nat.odd_iff, Nat.odd_iff] at hiff
        omega
      have hnotmem : walks ∉ {w | HasParityClash w} := hno
      rw [ite_eq_right hnotmem, mul_zero]
    · rw [PMF.mem_support_iff, not_not] at hsupp
      simp [hsupp]
  linarith [pmf_bool_add (bipTestIter A m k v)]

/-- **Section 2.2 Proposition (One-sided error)**: if `G` is bipartite, then for any positive
integer `m` (in fact any `m : ℕ`) and parameter `ε ∈ (0, 1)` (in fact any `ε : ℝ`),
`BipTest(G, m, ε)` accepts with probability `1`. -/
theorem bipTest_accept_of_bipartite {A : V → V → ℕ} (hA : IsMultigraph A)
    (hE : 0 < totalDoubledWeight A) (hbip : IsBipartiteMultigraph A) (m : ℕ) (ε : ℝ) :
    (bipTest A hE m ε true).toReal = 1 := by
  rw [bipTest_toReal_true]
  have hone : (bipTestOneRound A hE m (bipTestNumWalks (Fintype.card V) ε) true).toReal = 1 := by
    have hfalse : (bipTestOneRound A hE m (bipTestNumWalks (Fintype.card V) ε) false).toReal =
        0 := by
      rw [bipTestOneRound_toReal_false]
      refine sum_eq_zero fun v _ ↦ ?_
      by_cases hv : 0 < rowDeg A v
      · have ht := bipTestIter_accept_of_bipartite hA hbip hv m
          (bipTestNumWalks (Fintype.card V) ε)
        have hf : (bipTestIter A m (bipTestNumWalks (Fintype.card V) ε) v false).toReal = 0 := by
          linarith [pmf_bool_add (bipTestIter A m (bipTestNumWalks (Fintype.card V) ε) v)]
        rw [hf, mul_zero]
      · have hv0 : rowDeg A v = 0 := by omega
        simp [degWeight_eq, hv0]
    linarith [pmf_bool_add (bipTestOneRound A hE m (bipTestNumWalks (Fintype.card V) ε))]
  rw [hone, one_pow]

/-! ### Birthday-Paradox Clash Bounds (`lem:even_odd_clash`, `cor:even_odd_clash`) -/

/-- **Lemma 3.2** (`lem:even_odd_clash`): for `ε ∈ (0, 1)`, a non-isolated vertex `v`, and `m ≥ 1`,
if `‖Q_m δ_v - R_m δ_v‖₁ ≤ 2 - ε` and `k ≥ 1000 ε⁻¹ √n`, then `k` independent length-`m` lazy
random walks from `v` produce an even/odd endpoint clash with probability at least `2 / 3`. -/
theorem lem_even_odd_clash [DecidableEq V] {A : V → V → ℕ} (hA : IsMultigraph A)
    (hE : 0 < totalDoubledWeight A) {v : V} (hv : 0 < rowDeg A v)
    {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hdiff : l1NormMu A (evenOp A m (pointMass A v) - oddOp A m (pointMass A v)) ≤ 2 - ε)
    {k : ℕ} (hk : (1000 : ℝ) * ε⁻¹ * Real.sqrt (Fintype.card V) ≤ (k : ℝ)) :
    (2 / 3 : ℝ) ≤ (bipTestIter A m k v false).toReal := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let n := Fintype.card V
  let p₀ : Fin n → ℝ := fun j ↦ evenOp A m (pointMass A v) (e.symm j) * degWeight A (e.symm j)
  let p₁ : Fin n → ℝ := fun j ↦ oddOp A m (pointMass A v) (e.symm j) * degWeight A (e.symm j)
  have hQ_dens : IsProbDensity A (evenOp A m (pointMass A v)) :=
    isProbDensity_evenOp hA hm (isProbDensity_pointMass hE hv)
  have hR_dens : IsProbDensity A (oddOp A m (pointMass A v)) :=
    isProbDensity_oddOp hA hm (isProbDensity_pointMass hE hv)
  have hp0 : ∀ j, 0 ≤ p₀ j := fun j ↦
    mul_nonneg (hQ_dens.nonneg _) (degWeight_nonneg A _)
  have hp1 : ∀ j, 0 ≤ p₁ j := fun j ↦
    mul_nonneg (hR_dens.nonneg _) (degWeight_nonneg A _)
  have hs0 : ∑ j : Fin n, p₀ j = 1 := by
    calc ∑ j : Fin n, p₀ j
        = ∑ u : V, evenOp A m (pointMass A v) u * degWeight A u :=
          Equiv.sum_comp e.symm (fun u ↦ evenOp A m (pointMass A v) u * degWeight A u)
      _ = ∑ u : V, degWeight A u * evenOp A m (pointMass A v) u :=
          sum_congr rfl fun u _ ↦ mul_comm _ _
      _ = l1NormMu A (evenOp A m (pointMass A v)) :=
          (l1NormMu_eq_sum_of_nonneg hQ_dens.nonneg).symm
      _ = 1 := hQ_dens.l1Norm_eq_one
  have hs1 : ∑ j : Fin n, p₁ j = 1 := by
    calc ∑ j : Fin n, p₁ j
        = ∑ u : V, oddOp A m (pointMass A v) u * degWeight A u :=
          Equiv.sum_comp e.symm (fun u ↦ oddOp A m (pointMass A v) u * degWeight A u)
      _ = ∑ u : V, degWeight A u * oddOp A m (pointMass A v) u :=
          sum_congr rfl fun u _ ↦ mul_comm _ _
      _ = l1NormMu A (oddOp A m (pointMass A v)) :=
          (l1NormMu_eq_sum_of_nonneg hR_dens.nonneg).symm
      _ = 1 := hR_dens.l1Norm_eq_one
  have hl1 : ∑ j : Fin n, |p₀ j - p₁ j| ≤ 2 - ε := by
    have heq : ∑ j : Fin n, |p₀ j - p₁ j| =
        l1NormMu A (evenOp A m (pointMass A v) - oddOp A m (pointMass A v)) := by
      calc ∑ j : Fin n, |p₀ j - p₁ j|
          = ∑ u : V, |evenOp A m (pointMass A v) u * degWeight A u -
              oddOp A m (pointMass A v) u * degWeight A u| :=
            Equiv.sum_comp e.symm (fun u ↦ |evenOp A m (pointMass A v) u * degWeight A u -
              oddOp A m (pointMass A v) u * degWeight A u|)
        _ = ∑ u : V, degWeight A u *
              |evenOp A m (pointMass A v) u - oddOp A m (pointMass A v) u| := by
            refine sum_congr rfl fun u _ ↦ ?_
            rw [← sub_mul, abs_mul, abs_of_nonneg (degWeight_nonneg A u), mul_comm]
        _ = l1NormMu A (evenOp A m (pointMass A v) - oddOp A m (pointMass A v)) := by
            rw [l1NormMu_eq_sum]; rfl
    rw [heq]; exact hdiff
  let φ : V × Fin (m + 1) → Fin n × Bool := fun p ↦ (e p.1, decide (Odd p.2.val))
  have hmap_law : (lazyWalkWithLength A v m).map φ = pairMixturePMF p₀ p₁ hp0 hp1 hs0 hs1 := by
    refine pmf_ofReal_eq fun q ↦ ?_
    rcases q with ⟨j, b⟩
    have hcomp : ((lazyWalkWithLength A v m).map φ (j, b)).toReal =
        ((lazyWalkWithLength A v m).map
          (fun p ↦ (p.1, decide (Odd p.2.val))) (e.symm j, b)).toReal := by
      rw [pmf_map_apply_toReal, pmf_map_apply_toReal]
      refine sum_congr rfl fun p _ ↦ ?_
      refine if_congr ?_ rfl rfl
      simp only [φ, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(e.eq_symm_apply.mpr h1.symm).symm, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(e.eq_symm_apply.mp h1.symm).symm, h2⟩⟩
    rw [hcomp, lazyWalkWithLength_map_parity_toReal hA hE hv m (e.symm j) b]
    cases b
    · rw [pairMixturePMF_toReal_false]; rfl
    · rw [pairMixturePMF_toReal_true]; rfl
  let N := 64 * ⌈(4 * ε)⁻¹ * Real.log (2 / (1 / 3 : ℝ)) * Real.sqrt n⌉₊
  have hbirth := birthday_cross_collision hε0 hε1 (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1) hp0 hp1 hs0 hs1 hl1
  have hN_le_k : N ≤ k := by
    have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨v⟩
    have hsqn : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn_pos)
    have hlog6 : Real.log (2 / (1 / 3 : ℝ)) < 2 := by
      rw [show (2 / (1 / 3 : ℝ)) = 6 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have harg_nn : 0 ≤ (4 * ε)⁻¹ * Real.log (2 / (1 / 3 : ℝ)) * Real.sqrt n := by
      have hlog_nn : 0 ≤ Real.log (2 / (1 / 3 : ℝ)) := Real.log_nonneg (by norm_num)
      positivity
    have hceil_lt : (⌈(4 * ε)⁻¹ * Real.log (2 / (1 / 3 : ℝ)) * Real.sqrt n⌉₊ : ℝ) <
        (4 * ε)⁻¹ * Real.log (2 / (1 / 3 : ℝ)) * Real.sqrt n + 1 := Nat.ceil_lt_add_one harg_nn
    have harg_le : (4 * ε)⁻¹ * Real.log (2 / (1 / 3 : ℝ)) * Real.sqrt n ≤
        (1 / 2 : ℝ) * ε⁻¹ * Real.sqrt n := by
      have h1 : (4 * ε)⁻¹ * Real.log (2 / (1 / 3 : ℝ)) * Real.sqrt n ≤
          (4 * ε)⁻¹ * 2 * Real.sqrt n := by gcongr
      calc (4 * ε)⁻¹ * Real.log (2 / (1 / 3 : ℝ)) * Real.sqrt n
          ≤ (4 * ε)⁻¹ * 2 * Real.sqrt n := h1
        _ = (1 / 2 : ℝ) * ε⁻¹ * Real.sqrt n := by rw [mul_inv]; ring
    have hone_le : (1 : ℝ) ≤ ε⁻¹ * Real.sqrt n := by
      have hinv : 1 ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr hε1.le
      nlinarith
    have hN_real : (N : ℝ) ≤ (k : ℝ) := by
      have hNcast : (N : ℝ) =
          64 * (⌈(4 * ε)⁻¹ * Real.log (2 / (1 / 3 : ℝ)) * Real.sqrt n⌉₊ : ℝ) := by
        simp [N]
      rw [hNcast]
      linarith
    exact_mod_cast hN_real
  have hmono : (2 / 3 : ℝ) ≤
      ((iid (pairMixturePMF p₀ p₁ hp0 hp1 hs0 hs1) k).toOuterMeasure
        {x | HasCrossCollision x}).toReal := by
    have h23 : (2 / 3 : ℝ) = 1 - 1 / 3 := by norm_num
    rw [h23]
    exact hbirth.trans (crossCollision_prob_mono hN_le_k _)
  rw [bipTestIter_toReal_false]
  refine hmono.trans_eq ?_
  rw [← hmap_law]
  have hiid_map : iid ((lazyWalkWithLength A v m).map φ) k =
      (iid (lazyWalkWithLength A v m) k).map (fun w a ↦ φ (w a)) := by
    refine pmf_ofReal_eq fun x ↦ ?_
    rw [iid_apply, ENNReal.toReal_prod, pmf_map_apply_toReal]
    have hpt : ∀ w : Fin k → V × Fin (m + 1),
        (if x = (fun a ↦ φ (w a)) then (iid (lazyWalkWithLength A v m) k w).toReal else 0) =
        ∏ a : Fin k, (if x a = φ (w a) then (lazyWalkWithLength A v m (w a)).toReal else 0) := by
      intro w
      by_cases hx : x = fun a ↦ φ (w a)
      · rw [ite_eq_left hx, iid_apply, ENNReal.toReal_prod]
        refine prod_congr rfl fun a _ ↦ ?_
        have hxa : x a = φ (w a) := congrFun hx a
        rw [ite_eq_left hxa]
      · rw [ite_eq_right hx]
        have hex : ∃ a : Fin k, x a ≠ φ (w a) := by
          by_contra hall
          push Not at hall
          exact hx (funext hall)
        obtain ⟨a, ha⟩ := hex
        exact (prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)).symm
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (a : Fin k) (p : V × Fin (m + 1)) ↦
      if x a = φ p then (lazyWalkWithLength A v m p).toReal else 0)]
    refine prod_congr rfl fun a _ ↦ ?_
    rw [pmf_map_apply_toReal]
  rw [hiid_map, PMF.toOuterMeasure_map_apply]
  congr 2
  ext w
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hasCrossCollision_iff, hasParityClash_iff]
  constructor
  · rintro ⟨a, b, i, ha, hb⟩
    refine ⟨a, b, ?_, ?_⟩
    · have ha2 : decide (Odd (w a).2.val) = false := (Prod.mk.inj ha).2
      have hb2 : decide (Odd (w b).2.val) = true := (Prod.mk.inj hb).2
      have hna : ¬Odd (w a).2.val := by simpa using ha2
      have hnb : Odd (w b).2.val := by simpa using hb2
      rw [Nat.odd_iff] at hna hnb
      omega
    · have ha1 : e (w a).1 = i := (Prod.mk.inj ha).1
      have hb1 : e (w b).1 = i := (Prod.mk.inj hb).1
      exact e.injective (ha1.trans hb1.symm)
  · rintro ⟨a, b, hmod, heq⟩
    have hcases : ((w a).2.val % 2 = 0 ∧ (w b).2.val % 2 = 1) ∨
        ((w a).2.val % 2 = 1 ∧ (w b).2.val % 2 = 0) := by omega
    rcases hcases with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · refine ⟨a, b, e (w a).1, ?_, ?_⟩
      · exact Prod.ext rfl (by simp [φ, Nat.odd_iff, ha0])
      · exact Prod.ext (congrArg e heq.symm) (by simp [φ, Nat.odd_iff, hb1])
    · refine ⟨b, a, e (w a).1, ?_, ?_⟩
      · exact Prod.ext (congrArg e heq.symm) (by simp [φ, Nat.odd_iff, hb0])
      · exact Prod.ext rfl (by simp [φ, Nat.odd_iff, ha1])

/-- **Corollary 3.3** (`cor:even_odd_clash`): if `BipTest(G, m, ε)` rejects with probability at
most `2 / 3`, then `𝔼_{v ∼ μ}[2 - ‖Q_m δ_v - R_m δ_v‖₁] ≤ 2 ε`. -/
theorem cor_even_odd_clash [DecidableEq V] {A : V → V → ℕ} (hA : IsMultigraph A)
    (hE : 0 < totalDoubledWeight A) {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hrej : (bipTest A hE m ε false).toReal ≤ 2 / 3) :
    ∑ v : V, degWeight A v *
      (2 - l1NormMu A (evenOp A m (pointMass A v) - oddOp A m (pointMass A v))) ≤ 2 * ε := by
  by_contra hgt
  push Not at hgt
  let g : V → ℝ := fun v ↦
    2 - l1NormMu A (evenOp A m (pointMass A v) - oddOp A m (pointMass A v))
  let B : Finset V := Finset.univ.filter fun v ↦ 0 < rowDeg A v ∧ ε ≤ g v
  have hg_le2 : ∀ v : V, g v ≤ 2 := fun v ↦ by
    have hnn : 0 ≤ l1NormMu A (evenOp A m (pointMass A v) - oddOp A m (pointMass A v)) :=
      l1NormMu_nonneg A _
    linarith
  have hsum_le : ∑ v : V, degWeight A v * g v ≤
      2 * (∑ v ∈ B, degWeight A v) + ε * (1 - ∑ v ∈ B, degWeight A v) := by
    have hpart := (sum_filter_add_sum_filter_not (Finset.univ : Finset V)
      (fun v ↦ 0 < rowDeg A v ∧ ε ≤ g v) (fun v ↦ degWeight A v * g v)).symm
    have h1 : ∑ v ∈ B, degWeight A v * g v ≤ 2 * ∑ v ∈ B, degWeight A v := by
      rw [mul_sum]
      refine sum_le_sum fun v _ ↦ ?_
      have := hg_le2 v
      nlinarith [degWeight_nonneg A v]
    have h2 : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬(0 < rowDeg A v ∧ ε ≤ g v)),
        degWeight A v * g v ≤
        ε * (1 - ∑ v ∈ B, degWeight A v) := by
      have hcomp_sum : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬(0 < rowDeg A v ∧ ε ≤ g v)),
          degWeight A v = 1 - ∑ v ∈ B, degWeight A v := by
        have htot := sum_filter_add_sum_filter_not (Finset.univ : Finset V)
          (fun v ↦ 0 < rowDeg A v ∧ ε ≤ g v) (fun v ↦ degWeight A v)
        rw [sum_degWeight hE] at htot
        linarith
      rw [← hcomp_sum, mul_sum]
      refine sum_le_sum fun v hv ↦ ?_
      simp only [mem_filter, Finset.mem_univ, true_and] at hv
      by_cases hdeg : 0 < rowDeg A v
      · have hlt : g v < ε := lt_of_not_ge fun hge ↦ hv ⟨hdeg, hge⟩
        nlinarith [degWeight_nonneg A v]
      · have hd0 : rowDeg A v = 0 := by omega
        simp [degWeight_eq, hd0]
    linarith
  have hmuB_ge : ε / 2 ≤ ∑ v ∈ B, degWeight A v := by
    have hmuB_nn : 0 ≤ ∑ v ∈ B, degWeight A v := sum_nonneg fun v _ ↦ degWeight_nonneg A v
    nlinarith
  set k := bipTestNumWalks (Fintype.card V) ε
  set L := bipTestNumStarts ε
  have hk_ge : (1000 : ℝ) * ε⁻¹ * Real.sqrt (Fintype.card V) ≤ (k : ℝ) := Nat.le_ceil _
  have hround_false : ε / 3 ≤ (bipTestOneRound A hE m k false).toReal := by
    rw [bipTestOneRound_toReal_false]
    have hsub : ∑ v ∈ B, degWeight A v * (bipTestIter A m k v false).toReal ≤
        ∑ v : V, degWeight A v * (bipTestIter A m k v false).toReal :=
      sum_le_univ_sum_of_nonneg fun v ↦
        mul_nonneg (degWeight_nonneg A v) ENNReal.toReal_nonneg
    have hB_lb : (2 / 3 : ℝ) * ∑ v ∈ B, degWeight A v ≤
        ∑ v ∈ B, degWeight A v * (bipTestIter A m k v false).toReal := by
      rw [mul_sum]
      refine sum_le_sum fun v hv ↦ ?_
      simp only [B, mem_filter, Finset.mem_univ, true_and] at hv
      have hdiff : l1NormMu A (evenOp A m (pointMass A v) - oddOp A m (pointMass A v)) ≤
          2 - ε := by linarith [hv.2]
      have hclash := lem_even_odd_clash hA hE hv.1 hm hε0 hε1 hdiff hk_ge
      nlinarith [degWeight_nonneg A v]
    linarith
  have hround_true : (bipTestOneRound A hE m k true).toReal ≤ 1 - ε / 3 := by
    linarith [pmf_bool_add (bipTestOneRound A hE m k)]
  have hL_ge : 4 / ε ≤ (L : ℝ) := Nat.le_ceil _
  have hacc_lt : (bipTest A hE m ε true).toReal < 1 / 3 := by
    rw [bipTest_toReal_true]
    have hpow : ((bipTestOneRound A hE m k true).toReal) ^ L ≤ (1 - ε / 3) ^ L :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hround_true L
    have hexp_step : 1 - ε / 3 ≤ Real.exp (-(ε / 3)) := by
      linarith [Real.add_one_le_exp (-(ε / 3))]
    have hexp_pow : (1 - ε / 3) ^ L ≤ Real.exp (-(ε / 3) * (L : ℝ)) := by
      have h1 : (1 - ε / 3) ^ L ≤ (Real.exp (-(ε / 3))) ^ L :=
        pow_le_pow_left₀ (by linarith) hexp_step L
      rwa [← Real.exp_nat_mul, mul_comm] at h1
    have hexp_le : Real.exp (-(ε / 3) * (L : ℝ)) ≤ Real.exp (-(4 / 3 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : (ε / 3) * (4 / ε) ≤ (ε / 3) * (L : ℝ) :=
        mul_le_mul_of_nonneg_left hL_ge (by positivity)
      have hcancel : (ε / 3) * (4 / ε) = 4 / 3 := by field_simp [hε0.ne']
      linarith
    have hexp_lt : Real.exp (-(4 / 3 : ℝ)) < 1 / 3 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have hpow3 : (3 : ℝ) ^ 3 < (Real.exp (4 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul, show (3 : ℕ) * (4 / 3 : ℝ) = 4 by norm_num]
        have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [he4]
        have h27 : (3 : ℝ) ^ 3 < (2.7 : ℝ) ^ 4 := by norm_num
        have hmono : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
          pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        linarith
      by_contra hle
      push Not at hle
      rw [show (1 / 3 : ℝ)⁻¹ = 3 by norm_num] at hle
      have : (Real.exp (4 / 3 : ℝ)) ^ 3 ≤ (3 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hle 3
      linarith
    linarith
  have hrej_gt : 2 / 3 < (bipTest A hE m ε false).toReal := by
    linarith [bipTest_toReal_false_add_true A hE m ε]
  linarith

end RandomWalks

end Papers.arxiv_2606_13583
