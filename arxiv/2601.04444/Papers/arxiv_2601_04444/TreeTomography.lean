module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Meghal Gupta, William He,
   Aniruddha Sen, Mihir Singhal, "Nearly Time-Optimal Pure State Tomography with Pauli
   Measurements", arXiv:2601.04444, https://arxiv.org/abs/2601.04444. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04444.Gluing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-Tree Pure State Tomography Core (Algorithms 1 & 2)

Formalizes Section 3.2 of `arXiv:2601.04444`:
- First-hit suffix-independence coupling for repeated computational-prefix Pauli basis measurements.
- Per-level dyadic accuracy grid `gridEps` (plus `paper_dyadic_grid_misses_root` documenting the
  missing sub-`ε` scales at low depth in literal Algorithm 1, L811).
- Algorithm 1 (`alg:build-measurement-set`): nonadaptive Pauli product basis multiset builder.
- Algorithm 2 (`alg:tomography-from-measurements`): bottom-up recursive binary-tree reconstruction
  with `Find-Coeffs` and finite net-code output representation `NodeCode`.
- Lemma `lem:enough-samples-per-node` (`enough_samples_per_node`).
- Lemma `lem:node-fidelity-invariant` (`node_fidelity_invariant` & `tomographyCore_correct`).

## Main definitions
- `firstHit`, `coupledPick`: first-hit suffix extraction and phantom-backup coupling.
- `gridSize`, `gridEps`: repaired per-level dyadic accuracy grid covering `[0.005 * 2^{-ℓ} ε, 1]`.
- `NodeCode`, `decodeNodeCode`: finite recursive net-code carrier for reconstructed pure states.
- `TreeTomographyConfig`, `buildMeasurementSet`, `tomographyFromMeasurements`: Algorithms 1 and 2.

## Main results
- `coupledPick_dist`: exact suffix-independence coupling identity.
- `paper_dyadic_grid_misses_root`: counterexample to the literal grid `{ε, 2ε, ..., 1}` at `ℓ = 0`.
- `enough_samples_per_node`: Lemma `lem:enough-samples-per-node`.
- `node_fidelity_invariant`: Lemma `lem:node-fidelity-invariant`.
- `tomographyCore_correct`: constant-failure-probability (`≤ 1/3`) pure-state tomography core.

## Implementation notes
Index arithmetic helpers `level_sub_add_one`, `level_inv_sub`, `height_level_lt`, `height_sub_eq`,
`height_len_eq`, and `height_succ_eq` keep dependent height/level casts public across the
factorization and induction modules (`TreeTomographyFactor`, `TreeTomographyProof`).
-/

public section

namespace Papers.arxiv_2601_04444

open Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators ENNReal Matrix.Norms.Frobenius

section FirstHitCoupling

/-- Extract the suffix `b : B` from the first trial `r ∈ Fin N` whose prefix equals `x : A`,
returning `none` if no trial matches `x`. -/
@[expose] def firstHit {A B : Type*} [DecidableEq A] (x : A) : ∀ {N : ℕ}, (Fin N → A × B) → Option B
  | 0, _ => none
  | _ + 1, s => if (s 0).1 = x then some (s 0).2 else firstHit x (fun i ↦ s i.succ)

/-- Coupled suffix readout: returns the first matching suffix when `firstHit x s = some y`, and an
independent backup draw `ybak : B` when `firstHit x s = none`. -/
@[expose] def coupledPick {A B : Type*} [DecidableEq A] {N : ℕ} (x : A)
    (s : Fin N → A × B) (ybak : B) : B :=
  (firstHit x s).getD ybak

theorem coupledPick_of_firstHit_some {A B : Type*} [DecidableEq A] {N : ℕ} {x : A}
    {s : Fin N → A × B} {ybak y : B} (hy : firstHit x s = some y) :
    coupledPick x s ybak = y := by
  unfold coupledPick
  rw [hy, Option.getD_some]

theorem firstHit_isSome_iff {A B : Type*} [DecidableEq A] {N : ℕ} (x : A)
    (s : Fin N → A × B) :
    (firstHit x s).isSome ↔ ∃ r : Fin N, (s r).1 = x := by
  induction N with
  | zero => simp [firstHit]
  | succ k ih =>
    unfold firstHit
    split_ifs with h0
    · simp only [Option.isSome_some, true_iff]
      exact ⟨0, h0⟩
    · rw [ih]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i.succ, hi⟩
      · rintro ⟨r, hr⟩
        refine Fin.cases ?_ ?_ r hr
        · intro h; exact False.elim (h0 h)
        · intro i hi; exact ⟨i, hi⟩

/-- Exact suffix-independence coupling identity:
if `joint : PMF (A × B)` satisfies `joint (x, y) = p_x * Q_x y` for all `y : B`, then for EVERY
`N : ℕ`, drawing `N` i.i.d. samples from `joint` and an independent backup `ybak ~ Q_x` yields
`coupledPick x s ybak ~ Q_x` identically. -/
theorem coupledPick_dist {A B : Type*} [Finite A] [DecidableEq A] [Finite B]
    (x : A) (joint : PMF (A × B)) (p_x : ℝ≥0∞) (Q_x : PMF B)
    (hfac : ∀ y : B, joint (x, y) = p_x * Q_x y) (N : ℕ) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ joint)).bind fun s ↦
      Q_x.map fun ybak ↦ coupledPick x s ybak) = Q_x := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  induction N with
  | zero =>
    have hconst : ∀ s : Fin 0 → A × B,
        Q_x.map (fun ybak ↦ coupledPick x s ybak) = Q_x := by
      intro s
      have hfn : (fun ybak ↦ coupledPick x s ybak) = id := by
        funext ybak; rfl
      rw [hfn, PMF.map_id]
    simp_rw [hconst]
    exact PMF.bind_const _ _
  | succ k ih =>
    rw [Cslib.Probability.PMF.pi_fin_succ k joint, PMF.bind_bind]
    have hstep : ∀ first : A × B,
        ((Cslib.Probability.PMF.pi (fun _ : Fin k ↦ joint)).map (Fin.cons first)).bind
          (fun s ↦ Q_x.map fun ybak ↦ coupledPick x s ybak) =
        if first.1 = x then PMF.pure first.2 else Q_x := by
      intro first
      rw [PMF.bind_map]
      by_cases h1 : first.1 = x
      · simp only [h1, ↓reduceIte]
        have h_eq :
            ((fun s : Fin (k + 1) → A × B ↦ Q_x.map fun ybak ↦ coupledPick x s ybak) ∘
              Fin.cons (n := k) (α := fun _ ↦ A × B) first) =
            fun _ : Fin k → A × B ↦ PMF.pure first.2 := by
          funext rest
          have hfn : (fun ybak ↦ coupledPick x (Fin.cons first rest) ybak) =
              fun _ ↦ first.2 := by
            funext ybak
            simp [coupledPick, firstHit, h1]
          change Q_x.map (fun ybak ↦ coupledPick x (Fin.cons first rest) ybak) = PMF.pure first.2
          rw [hfn]
          exact PMF.map_const Q_x first.2
        rw [h_eq]
        exact PMF.bind_const _ _
      · simp only [h1, ↓reduceIte]
        have h_eq :
            ((fun s : Fin (k + 1) → A × B ↦ Q_x.map fun ybak ↦ coupledPick x s ybak) ∘
              Fin.cons (n := k) (α := fun _ ↦ A × B) first) =
            fun rest : Fin k → A × B ↦ Q_x.map fun ybak ↦ coupledPick x rest ybak := by
          funext rest
          change Q_x.map (fun ybak ↦ coupledPick x (Fin.cons first rest) ybak) =
            Q_x.map (fun ybak ↦ coupledPick x rest ybak)
          congr 1
          funext ybak
          simp [coupledPick, firstHit, h1]
        rw [h_eq]
        exact ih
    simp_rw [hstep]
    ext y
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
    have hsum_px : ∑ b : B, joint (x, b) = p_x := by
      simp_rw [hfac, ← Finset.mul_sum]
      have hQ1 : ∑ b : B, Q_x b = 1 := by
        have h := Q_x.tsum_coe; rw [tsum_fintype] at h; exact h
      rw [hQ1, mul_one]
    have h_row : ∀ a : A,
        ∑ b : B, joint (a, b) * (if a = x then PMF.pure b else Q_x) y =
        (∑ b : B, joint (a, b)) * Q_x y := by
      intro a
      by_cases hax : a = x
      · subst hax
        simp only [↓reduceIte, PMF.pure_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ]
        rw [hfac y, hsum_px]
      · simp only [hax, ↓reduceIte, Finset.sum_mul]
    simp_rw [h_row]
    rw [← Finset.sum_mul, ← Fintype.sum_prod_type]
    have hj1 : ∑ ab : A × B, joint ab = 1 := by
      have h := joint.tsum_coe; rw [tsum_fintype] at h; exact h
    rw [hj1, one_mul]

/-- Exact no-hit probability: `Pr[firstHit x s = none] = (1 - p_x)^N`. -/
theorem firstHit_none_prob {A B : Type*} [Finite A] [DecidableEq A] [Fintype B]
    (x : A) (joint : PMF (A × B)) (p_x : ℝ)
    (hp_eq : p_x = ∑ y : B, (joint (x, y)).toReal) (N : ℕ) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ joint)).toOuterMeasure
      {s | firstHit x s = none}).toReal = (1 - p_x) ^ N := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have h1_sub : ∑ ab : A × B, (if ab.1 ≠ x then (joint ab).toReal else 0) = 1 - p_x := by
    have htot : ∑ ab : A × B, (joint ab).toReal = 1 := by
      have h1 := Cslib.Probability.PMF.toOuterMeasure_apply_toReal joint Set.univ
      have huniv : joint.toOuterMeasure Set.univ = 1 := by
        have h2 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal joint Set.univ
        simpa using h2
      rw [huniv, ENNReal.toReal_one] at h1
      simpa using h1.symm
    have hsplit : ∑ ab : A × B, (joint ab).toReal =
        (∑ ab : A × B, if ab.1 = x then (joint ab).toReal else 0) +
        (∑ ab : A × B, if ab.1 ≠ x then (joint ab).toReal else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ab _ ↦ by by_cases h : ab.1 = x <;> simp [h])
    have hx_sum : ∑ ab : A × B, (if ab.1 = x then (joint ab).toReal else 0) = p_x := by
      rw [Fintype.sum_prod_type, hp_eq]
      have h_a : ∀ a : A, (∑ b : B, if a = x then (joint (a, b)).toReal else 0) =
          if a = x then ∑ b : B, (joint (x, b)).toReal else 0 := by
        intro a; by_cases h : a = x <;> simp [h]
      simp_rw [h_a]
      simp
    linarith
  induction N with
  | zero =>
    have huniv : {s : Fin 0 → A × B | firstHit x s = none} = Set.univ := by
      ext s; simp [firstHit]
    rw [huniv, pow_zero]
    have h2 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
      (Cslib.Probability.PMF.pi (fun _ : Fin 0 ↦ joint)) Set.univ
    have h1 : (Cslib.Probability.PMF.pi (fun _ : Fin 0 ↦ joint)).toOuterMeasure Set.univ = 1 := by
      simp
    rw [h1, ENNReal.toReal_one]
  | succ k ih =>
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hset : ∀ s : Fin (k + 1) → A × B,
        (s ∈ {s | firstHit x s = none}) ↔
          ((s 0).1 ≠ x ∧ firstHit x (fun i : Fin k ↦ s i.succ) = none) := by
      intro s
      simp only [Set.mem_ofPred_eq, firstHit]
      by_cases h0 : (s 0).1 = x <;> simp [h0]
    let e : (Fin (k + 1) → A × B) ≃ (A × B) × (Fin k → A × B) :=
      { toFun := fun s ↦ (s 0, fun i ↦ s i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun s ↦ by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by rcases p with ⟨a, r⟩; ext <;> simp }
    refine (Fintype.sum_equiv e _
      (fun p : (A × B) × (Fin k → A × B) ↦
        (if p.1.1 ≠ x then (joint p.1).toReal else 0) *
        (if firstHit x p.2 = none then
          (Cslib.Probability.PMF.pi (fun _ : Fin k ↦ joint) p.2).toReal else 0))
      (fun s ↦ ?_)).trans ?_
    · rw [hset s]
      have hpi : (Cslib.Probability.PMF.pi (fun _ : Fin (k + 1) ↦ joint) s).toReal =
          (joint (s 0)).toReal *
            (Cslib.Probability.PMF.pi (fun _ : Fin k ↦ joint) (fun i ↦ s i.succ)).toReal := by
        rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply,
          Fin.prod_univ_succ, ENNReal.toReal_mul]
      simp only [e, Equiv.coe_fn_mk]
      by_cases h1 : (s 0).1 ≠ x <;> by_cases h2 : firstHit x (fun i ↦ s i.succ) = none
      · simp only [eq_true h1, eq_true h2, and_self, ↓reduceIte]
        exact hpi
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · rw [Fintype.sum_prod_type]
      have hfac_sum :
          (∑ x_1 : A × B, ∑ y : Fin k → A × B,
            (if x_1.1 ≠ x then (joint x_1).toReal else 0) *
            (if firstHit x y = none then
              (Cslib.Probability.PMF.pi (fun _ : Fin k ↦ joint) y).toReal else 0)) =
          (∑ x_1 : A × B, if x_1.1 ≠ x then (joint x_1).toReal else 0) *
          (∑ y : Fin k → A × B, if firstHit x y = none then
            (Cslib.Probability.PMF.pi (fun _ : Fin k ↦ joint) y).toReal else 0) :=
        (Finset.sum_mul_sum _ _ _ _).symm
      dsimp only
      rw [hfac_sum, h1_sub]
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at ih
      have hih : ∑ r : Fin k → A × B,
          (if firstHit x r = none then
            (Cslib.Probability.PMF.pi (fun _ : Fin k ↦ joint) r).toReal else 0) =
          (1 - p_x) ^ k := by
        simpa [Set.mem_ofPred_eq] using ih
      rw [hih, pow_succ']

/-- Exponential upper bound on no-hit probability: `(1 - p)^N ≤ exp(-p * N)` for `p ≤ 1`. -/
theorem one_sub_pow_le_exp {p : ℝ} (hp1 : p ≤ 1) (N : ℕ) :
    (1 - p) ^ N ≤ Real.exp (-(p * (N : ℝ))) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  calc (1 - p) ^ N ≤ (Real.exp (-p)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
    _ = Real.exp ((N : ℝ) * (-p)) := (Real.exp_nat_mul (-p) N).symm
    _ = Real.exp (-(p * (N : ℝ))) := by congr 1; ring

end FirstHitCoupling

section DyadicGrid

/-- Counterexample showing that the literal dyadic grid `ℰ = {ε, 2ε, ..., 1}` in Algorithm 1
(L811) fails the `ε' ≤ 0.01 * ε_x` requirement of Lemma `lem:enough-samples-per-node` (L912)
at the root `ℓ = 0`, where `p_∅ = 1` and `ε_∅ = ε`. -/
theorem paper_dyadic_grid_misses_root (n : ℕ) {ψ : QubitState n} (hψ : ‖ψ‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ k : ℕ, ¬ ((2 : ℝ) ^ k * ε ≤ (1 / 100 : ℝ) * nodeEps ε ψ (Nat.zero_le n) Fin.elim0) := by
  intro k hk
  rw [nodeEps_eq, pow_zero, prefixProb_zero_eq_one hψ, one_mul, div_one] at hk
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  nlinarith

/-- Number of scales `G(n, ε)` in the repaired per-level dyadic grid `ℰ_ℓ`. -/
noncomputable def gridSize (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (200 * (2 ^ n : ℝ) / ε) / Real.log 2) + 1

theorem gridSize_pos (n : ℕ) (ε : ℝ) : 1 ≤ gridSize n ε :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem gridSize_le (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (gridSize n ε : ℝ) ≤ 20 * ((n : ℝ) + Real.log (2 / ε)) := by
  unfold gridSize
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ε_ge : (1 / 2 : ℝ) ≤ Real.log (2 / ε) := by
    have h2 : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
    have h := Real.log_le_log (by norm_num) h2
    linarith [Real.log_two_gt_d9]
  have harg_gt : (1 : ℝ) ≤ 200 * (2 ^ n : ℝ) / ε := by
    have h2n : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
    rw [one_le_div hε0]
    linarith
  have hdiv_nn : 0 ≤ Real.log (200 * (2 ^ n : ℝ) / ε) / Real.log 2 :=
    div_nonneg (Real.log_nonneg harg_gt) hlog2_pos.le
  have hceil : (Nat.ceil (Real.log (200 * (2 ^ n : ℝ) / ε) / Real.log 2) : ℝ) <
      Real.log (200 * (2 ^ n : ℝ) / ε) / Real.log 2 + 1 := Nat.ceil_lt_add_one hdiv_nn
  have hlog_split : Real.log (200 * (2 ^ n : ℝ) / ε) ≤
      8 * Real.log (2 / ε) + (n : ℝ) * Real.log 2 := by
    have hrew : 200 * (2 ^ n : ℝ) / ε = 100 * (2 / ε) * (2 ^ n : ℝ) := by
      field_simp [hε0.ne']; ring
    rw [hrew, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h100 : Real.log (100 : ℝ) ≤ 7 * Real.log (2 / ε) := by
      have h27 : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
      have h := Real.log_le_log (by norm_num) h27
      rw [Real.log_pow] at h
      push_cast at h
      have hlog2_le : Real.log 2 ≤ Real.log (2 / ε) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
      linarith
    linarith
  have hdiv_le : Real.log (200 * (2 ^ n : ℝ) / ε) / Real.log 2 ≤
      16 * Real.log (2 / ε) + (n : ℝ) := by
    rw [div_le_iff₀ hlog2_pos]
    have h1 : 8 * Real.log (2 / ε) ≤ 16 * Real.log (2 / ε) * Real.log 2 := by nlinarith
    linarith
  push_cast
  linarith

/-- Scale value `ε'_{ℓ,g} = min(1, 0.005 * 2^{-ℓ} * ε * 2^g)` in the repaired per-level dyadic
grid `ℰ_ℓ`. -/
@[expose] noncomputable def gridEps (n ℓ : ℕ) (ε : ℝ) (g : Fin (gridSize n ε)) : ℝ :=
  min 1 ((1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ * ε * (2 : ℝ) ^ (g : ℕ))

theorem gridEps_mono (n ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) {g₁ g₂ : Fin (gridSize n ε)}
    (hle : g₁ ≤ g₂) : gridEps n ℓ ε g₁ ≤ gridEps n ℓ ε g₂ := by
  unfold gridEps
  apply min_le_min le_rfl
  gcongr
  · norm_num
  · exact hle

theorem gridEps_pos (n ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) (g : Fin (gridSize n ε)) :
    0 < gridEps n ℓ ε g := by
  unfold gridEps
  exact lt_min zero_lt_one (by positivity)

theorem gridEps_le_one (n ℓ : ℕ) (ε : ℝ) (g : Fin (gridSize n ε)) :
    gridEps n ℓ ε g ≤ 1 :=
  min_le_left _ _

theorem gridEps_ge_base (n ℓ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (g : Fin (gridSize n ε)) :
    (1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ * ε ≤ gridEps n ℓ ε g := by
  unfold gridEps
  refine le_min ?_ ?_
  · have hinv : (2 : ℝ)⁻¹ ^ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  · have h2g : (1 : ℝ) ≤ (2 : ℝ) ^ (g : ℕ) := one_le_pow₀ (by norm_num)
    have hbase : 0 ≤ (1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ * ε := by positivity
    nlinarith

/-- Covering lemma for the repaired per-level dyadic grid `ℰ_ℓ`:
for every level `ℓ < n` and node `x : Fin ℓ → Bool` with `0 < p_x` and `nodeEps ε ψ hℓ x < 2`,
there exists `g : Fin (gridSize n ε)` with `0.005 * nodeEps ≤ gridEps n ℓ ε g ≤ 0.01 * nodeEps`. -/
theorem exists_gridEps_in_window {n ℓ : ℕ} (hℓ : ℓ ≤ n) {ψ : QubitState n} (hψ : ‖ψ‖ = 1)
    {ε : ℝ} (hε0 : 0 < ε) {x : Fin ℓ → Bool}
    (hpx : 0 < prefixProb ψ hℓ x) (heps_lt : nodeEps ε ψ hℓ x < 2) :
    ∃ g : Fin (gridSize n ε),
      (1 / 200 : ℝ) * nodeEps ε ψ hℓ x ≤ gridEps n ℓ ε g ∧
      gridEps n ℓ ε g ≤ (1 / 100 : ℝ) * nodeEps ε ψ hℓ x := by
  set px := prefixProb ψ hℓ x
  set ex := nodeEps ε ψ hℓ x
  have hpx_le1 : px ≤ 1 := prefixProb_le_one hψ hℓ x
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR_ge2 : (2 : ℝ) ≤ 2 / px := by rw [le_div_iff₀ hpx]; linarith
  have hR_pos : (0 : ℝ) < 2 / px := by positivity
  set gNat : ℕ := Nat.floor (Real.log (2 / px) / Real.log 2)
  have hR_lt : 2 / px < 200 * (2 ^ n : ℝ) / ε := by
    have h1 : ε < 2 * ((2 ^ ℓ : ℝ) * px) := by
      dsimp only [ex] at heps_lt
      rw [nodeEps_eq] at heps_lt
      exact (div_lt_iff₀ (by positivity)).mp heps_lt
    have h2l_le : (2 ^ ℓ : ℝ) ≤ (2 ^ n : ℝ) := pow_le_pow_right₀ (by norm_num) hℓ
    rw [div_lt_div_iff₀ hpx hε0]
    nlinarith
  have hg_lt : gNat < gridSize n ε := by
    unfold gridSize
    have hlog_lt : Real.log (2 / px) / Real.log 2 <
        Real.log (200 * (2 ^ n : ℝ) / ε) / Real.log 2 :=
      div_lt_div_of_pos_right (Real.log_lt_log hR_pos hR_lt) hlog2_pos
    have hle_ceil : Real.log (200 * (2 ^ n : ℝ) / ε) / Real.log 2 ≤
        (Nat.ceil (Real.log (200 * (2 ^ n : ℝ) / ε) / Real.log 2) : ℝ) := Nat.le_ceil _
    have hfl : (gNat : ℝ) ≤ Real.log (2 / px) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
    have hlt_real : (gNat : ℝ) < (Nat.ceil (Real.log (200 * (2 ^ n : ℝ) / ε) / Real.log 2) : ℝ) +
      1 := by
      linarith
    exact_mod_cast hlt_real
  refine ⟨⟨gNat, hg_lt⟩, ?_, ?_⟩
  · have h2g_gt : 2 / px < (2 : ℝ) ^ (gNat + 1) := by
      have hfl := Nat.lt_floor_add_one (Real.log (2 / px) / Real.log 2)
      rw [← Real.exp_log hR_pos, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (gNat + 1))]
      apply Real.exp_lt_exp.mpr
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      exact (div_lt_iff₀ hlog2_pos).mp hfl
    have h2g_ge : 1 / px ≤ (2 : ℝ) ^ gNat := by
      have hpow : (2 : ℝ) ^ (gNat + 1) = 2 * (2 : ℝ) ^ gNat := by rw [pow_succ]; ring
      have h2px : 2 / px = 2 * (1 / px) := by ring
      linarith
    have hval_ge : (1 / 200 : ℝ) * ex ≤ (1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ * ε * (2 : ℝ) ^ gNat := by
      have hmul := mul_le_mul_of_nonneg_left h2g_ge
        (by positivity : 0 ≤ (1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ * ε)
      have heq : (1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ * ε * (1 / px) = (1 / 200 : ℝ) * ex := by
        dsimp only [ex]
        rw [nodeEps_eq]
        dsimp only [px]
        rw [inv_pow]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
        field_simp [h2pos.ne', hpx.ne']
      linarith
    unfold gridEps
    exact le_min (by linarith) hval_ge
  · have h2g_le : (2 : ℝ) ^ gNat ≤ 2 / px := by
      have hfl : (gNat : ℝ) ≤ Real.log (2 / px) / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ gNat), ← Real.exp_log hR_pos]
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow]
      exact (le_div_iff₀ hlog2_pos).mp hfl
    have hval_le : (1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ * ε * (2 : ℝ) ^ gNat ≤ (1 / 100 : ℝ) * ex := by
      have hmul := mul_le_mul_of_nonneg_left h2g_le
        (by positivity : 0 ≤ (1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ * ε)
      have heq : (1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ * ε * (2 / px) = (1 / 100 : ℝ) * ex := by
        dsimp only [ex]
        rw [nodeEps_eq]
        dsimp only [px]
        rw [inv_pow]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
        field_simp [h2pos.ne', hpx.ne']
        ring
      linarith
    unfold gridEps
    exact (min_le_right _ _).trans hval_le

end DyadicGrid

section AlgorithmsAndCoreAnalysis

/-- Finite recursive code for a reconstructed `k`-qubit state in Algorithm 2 (`NodeCode n ε k`),
recording either a fallback `|0...0⟩` or a Bloch-sphere net point gluing two child codes. -/
inductive NodeCode (n : ℕ) (ε : ℝ) : ℕ → Type
  | leaf : NodeCode n ε 0
  | fallback {k : ℕ} : NodeCode n ε (k + 1)
  | glue {k : ℕ} (g : Fin (gridSize n ε))
      (u : CoeffNetType (Real.sqrt (gridEps n (n - (k + 1)) ε g) / 3))
      (c₀ c₁ : NodeCode n ε k) : NodeCode n ε (k + 1)

/-- Finiteness of `NodeCode n ε k` for every `k : ℕ`. -/
noncomputable instance instFintypeNodeCode (n : ℕ) (ε : ℝ) : ∀ k : ℕ, Fintype (NodeCode n ε k)
  | 0 =>
    Fintype.ofEquiv Unit
      { toFun := fun _ ↦ .leaf
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun c ↦ by cases c; rfl }
  | k + 1 =>
    let _ := instFintypeNodeCode n ε k
    Fintype.ofEquiv
      (Option (Σ g : Fin (gridSize n ε),
        CoeffNetType (Real.sqrt (gridEps n (n - (k + 1)) ε g) / 3) ×
          NodeCode n ε k × NodeCode n ε k))
      { toFun := fun o ↦ match o with
          | none => .fallback
          | some ⟨g, (u, c₀, c₁)⟩ => .glue g u c₀ c₁
        invFun := fun c ↦ match c with
          | .fallback => none
          | .glue g u c₀ c₁ => some ⟨g, (u, c₀, c₁)⟩
        left_inv := fun o ↦ by
          cases o with
          | none => rfl
          | some s => rcases s with ⟨g, u, c₀, c₁⟩; rfl
        right_inv := fun c ↦ by cases c <;> rfl }

/-- Decode a finite `NodeCode n ε k` into a normalized `k`-qubit pure state. -/
@[expose] noncomputable def decodeNodeCode {n : ℕ} {ε : ℝ} : ∀ {k : ℕ}, NodeCode n ε k →
    QubitState k
  | 0, .leaf => defaultKet 0
  | k + 1, .fallback => defaultKet (k + 1)
  | k + 1, .glue g u c₀ c₁ =>
      let ab := netCoeff (Real.sqrt (gridEps n (n - (k + 1)) ε g) / 3) u
      glueState ab.1 ab.2 (decodeNodeCode c₀) (decodeNodeCode c₁)

theorem decodeNodeCode_glue {n k : ℕ} {ε : ℝ} (g : Fin (gridSize n ε))
    (u : CoeffNetType (Real.sqrt (gridEps n (n - (k + 1)) ε g) / 3))
    (c₀ c₁ : NodeCode n ε k) :
    decodeNodeCode (NodeCode.glue g u c₀ c₁) =
      glueState (netCoeff (Real.sqrt (gridEps n (n - (k + 1)) ε g) / 3) u).1
        (netCoeff (Real.sqrt (gridEps n (n - (k + 1)) ε g) / 3) u).2
        (decodeNodeCode c₀) (decodeNodeCode c₁) := by
  rfl

theorem norm_decodeNodeCode {n : ℕ} {ε : ℝ} :
    ∀ {k : ℕ} (c : NodeCode n ε k), ‖decodeNodeCode c‖ = 1
  | 0, .leaf => norm_defaultKet 0
  | k + 1, .fallback => norm_defaultKet (k + 1)
  | _ + 1, .glue _ u c₀ c₁ =>
      norm_glueState (netCoeff_norm_sq _ u) (norm_decodeNodeCode c₀) (norm_decodeNodeCode c₁)

/-- Configuration bundle for Algorithms 1 & 2 (`alg:build-measurement-set` and
`alg:tomography-from-measurements`) for `n` qubits and internal accuracy `ε ∈ (0, 1]`. -/
structure TreeTomographyConfig (n : ℕ) (ε : ℝ) where
  /-- Number of Pauli observable queries `|𝒫_{ℓ,g}|` used by `Find-Coeffs` at `(ℓ, g)`. -/
  fcQueries : Fin n → Fin (gridSize n ε) → ℕ
  /-- Nonadaptive `Find-Coeffs` Pauli observable scheme at level `ℓ`, scale `g`. -/
  fcScheme : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
    TwoStateNonadaptivePauliScheme (n - (ℓ + 1) + 1) (fcQueries ℓ g)
  /-- Repetition count `N_{ℓ,g}` per Pauli slot at level `ℓ`, scale `g`. -/
  reps : Fin n → Fin (gridSize n ε) → ℕ

/-- Flat slot index of the measurement multiset `ℳ` built by Algorithm 1
(`alg:build-measurement-set`): level `ℓ < n`, scale `g < G`, query slot `q < M_{ℓ,g}`, copy
`r < N_{ℓ,g}`. -/
abbrev MeasurementSlot {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε) :=
  Σ (ℓ : Fin n) (g : Fin (gridSize n ε)), Fin (cfg.fcQueries ℓ g) × Fin (cfg.reps ℓ g)

/-- Total number of Pauli product basis measurements in `ℳ` (`alg:build-measurement-set`). -/
@[expose] noncomputable def TreeTomographyConfig.totalMeasurements {n : ℕ} {ε : ℝ}
    (cfg : TreeTomographyConfig n ε) : ℕ :=
  Fintype.card (MeasurementSlot cfg)

theorem TreeTomographyConfig.totalMeasurements_eq_sum {n : ℕ} {ε : ℝ}
    (cfg : TreeTomographyConfig n ε) :
    cfg.totalMeasurements =
      ∑ ℓ : Fin n, ∑ g : Fin (gridSize n ε), cfg.fcQueries ℓ g * cfg.reps ℓ g := by
  unfold TreeTomographyConfig.totalMeasurements MeasurementSlot
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]

/-- Flattening bijection between `MeasurementSlot cfg` and `Fin cfg.totalMeasurements`. -/
@[expose] noncomputable def TreeTomographyConfig.slotEquiv {n : ℕ} {ε : ℝ}
    (cfg : TreeTomographyConfig n ε) :
    Fin cfg.totalMeasurements ≃ MeasurementSlot cfg :=
  (Fintype.equivFin (MeasurementSlot cfg)).symm

/-- Seed type of Algorithm 1: independent `Find-Coeffs` seeds and Pauli observable queries for
every `(ℓ, g)`. -/
abbrev TreeSeed {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε) :=
  ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
    (cfg.fcScheme ℓ g).Seed × (Fin (cfg.fcQueries ℓ g) → PauliObs (n - (ℓ + 1) + 1))

theorem level_sub_add_one {n : ℕ} (ℓ : Fin n) : n - (ℓ + 1) + 1 = n - ℓ := by omega

theorem level_inv_sub {n : ℕ} (ℓ : Fin n) : n - (n - (ℓ + 1) + 1) = (ℓ : ℕ) := by omega

theorem height_level_lt {n k : ℕ} (hk : k + 1 ≤ n) : n - (k + 1) < n := by omega

theorem height_sub_eq {n k : ℕ} (hk : k + 1 ≤ n) : n - (n - (k + 1) + 1) = k := by omega

theorem height_len_eq {n k : ℕ} (hk : k + 1 ≤ n) : n - k = n - (k + 1) + 1 := by omega

theorem height_succ_eq {n k : ℕ} (hk : k + 1 ≤ n) : n - (n - (k + 1) + 1) + 1 = k + 1 := by omega

/-- Convert a Pauli observable on `n - (ℓ + 1) + 1` qubits into a Pauli product basis on `n`
qubits measuring the first `ℓ` qubits in `Z` and the last `n - ℓ` qubits in `P.toPauliAxis`. -/
@[expose] def levelQueryBasis {n : ℕ} (ℓ : Fin n) (P : PauliObs (n - (ℓ + 1) + 1)) : PauliBasis n :=
  prefixZBasis (Nat.le_of_lt ℓ.2)
    (fun j : Fin (n - ℓ) ↦ (P (finCongr (level_sub_add_one ℓ).symm j)).toPauliAxis)

/-- Algorithm 1 (`alg:build-measurement-set` in Section 3.2 of `arXiv:2601.04444`):
samples independent `Find-Coeffs` Pauli query lists `𝒫_{ℓ,g}` for every level `ℓ < n` and scale
`g ∈ ℰ_ℓ`, and emits `N_{ℓ,g}` copies of `levelQueryBasis ℓ P` for each `P ∈ 𝒫_{ℓ,g}`. -/
@[expose] noncomputable def buildMeasurementSet {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε) :
    PMF (TreeSeed cfg × (Fin cfg.totalMeasurements → PauliBasis n)) :=
  (Cslib.Probability.PMF.pi (fun ℓ : Fin n ↦
    Cslib.Probability.PMF.pi (fun g : Fin (gridSize n ε) ↦
      (cfg.fcScheme ℓ g).queryDist))).map fun seed ↦
    (seed, fun idx ↦
      let s := cfg.slotEquiv idx
      levelQueryBasis s.1 ((seed s.1 s.2.1).2 s.2.2.1))

theorem buildMeasurementSet_eq_map {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε) :
    buildMeasurementSet cfg =
      (Cslib.Probability.PMF.pi (fun ℓ : Fin n ↦
        Cslib.Probability.PMF.pi (fun g : Fin (gridSize n ε) ↦
          (cfg.fcScheme ℓ g).queryDist))).map fun seed ↦
        (seed, fun idx ↦
          let s := cfg.slotEquiv idx
          levelQueryBasis s.1 ((seed s.1 s.2.1).2 s.2.2.1)) := by
  rfl

/-- Slice of raw `n`-bit outcomes belonging to level `ℓ`, scale `g`, query slot `q`, reshaped into
`(prefix, suffix)` pairs for `N_{ℓ,g}` independent trials. -/
@[expose] noncomputable def sliceSlotOutcomes {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (raw : Fin cfg.totalMeasurements → (Fin n → Bool))
    (ℓ : Fin n) (g : Fin (gridSize n ε)) (q : Fin (cfg.fcQueries ℓ g)) :
    Fin (cfg.reps ℓ g) → (Fin ℓ → Bool) × (Fin (n - ℓ) → Bool) :=
  fun r ↦ prefixSplitEquiv (Nat.le_of_lt ℓ.2) (raw (cfg.slotEquiv.symm ⟨ℓ, g, (q, r)⟩))

theorem sliceSlotOutcomes_apply {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (raw : Fin cfg.totalMeasurements → (Fin n → Bool))
    (ℓ : Fin n) (g : Fin (gridSize n ε)) (q : Fin (cfg.fcQueries ℓ g))
    (r : Fin (cfg.reps ℓ g)) :
    sliceSlotOutcomes cfg raw ℓ g q r =
      prefixSplitEquiv (Nat.le_of_lt ℓ.2) (raw (cfg.slotEquiv.symm ⟨ℓ, g, (q, r)⟩)) := by
  rfl

/-- Predicate that every Pauli slot `q ∈ 𝒫_{ℓ,g}` has at least one outcome with prefix `x`
(the `if` condition in Algorithm 2, L875). -/
@[expose] noncomputable def slotBlockHasAllHits {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (raw : Fin cfg.totalMeasurements → (Fin n → Bool))
    (ℓ : Fin n) (g : Fin (gridSize n ε)) (x : Fin ℓ → Bool) : Bool :=
  decide (∀ q : Fin (cfg.fcQueries ℓ g), (firstHit x (sliceSlotOutcomes cfg raw ℓ g q)).isSome)

theorem slotBlockHasAllHits_eq_decide {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (raw : Fin cfg.totalMeasurements → (Fin n → Bool))
    (ℓ : Fin n) (g : Fin (gridSize n ε)) (x : Fin ℓ → Bool) :
    slotBlockHasAllHits cfg raw ℓ g x =
      decide (∀ q : Fin (cfg.fcQueries ℓ g),
        (firstHit x (sliceSlotOutcomes cfg raw ℓ g q)).isSome) := by
  rfl

/-- First grid index `g ∈ Fin (gridSize n ε)` (in increasing order) where `slotBlockHasAllHits`
holds for `(ℓ, x)`, or `none` if no scale succeeds. -/
@[expose] noncomputable def firstValidGrid {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (raw : Fin cfg.totalMeasurements → (Fin n → Bool))
    (ℓ : Fin n) (x : Fin ℓ → Bool) : Option (Fin (gridSize n ε)) :=
  if h : ∃ g : Fin (gridSize n ε), slotBlockHasAllHits cfg raw ℓ g x = true then
    some (Fin.find (fun g ↦ slotBlockHasAllHits cfg raw ℓ g x = true) h)
  else none

theorem firstValidGrid_eq_dite {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (raw : Fin cfg.totalMeasurements → (Fin n → Bool))
    (ℓ : Fin n) (x : Fin ℓ → Bool) :
    firstValidGrid cfg raw ℓ x =
      if h : ∃ g : Fin (gridSize n ε), slotBlockHasAllHits cfg raw ℓ g x = true then
        some (Fin.find (fun g ↦ slotBlockHasAllHits cfg raw ℓ g x = true) h)
      else none := by
  rfl

theorem firstValidGrid_spec {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (raw : Fin cfg.totalMeasurements → (Fin n → Bool))
    (ℓ : Fin n) (x : Fin ℓ → Bool) {g₀ : Fin (gridSize n ε)}
    (hg₀ : slotBlockHasAllHits cfg raw ℓ g₀ x = true) :
    ∃ g : Fin (gridSize n ε), firstValidGrid cfg raw ℓ x = some g ∧
      slotBlockHasAllHits cfg raw ℓ g x = true ∧ g ≤ g₀ := by
  have hex : ∃ g, slotBlockHasAllHits cfg raw ℓ g x = true := ⟨g₀, hg₀⟩
  let g := Fin.find (fun g ↦ slotBlockHasAllHits cfg raw ℓ g x = true) hex
  have hfg : firstValidGrid cfg raw ℓ x = some g := by
    unfold firstValidGrid
    simp only [hex, ↓reduceDIte]
    rfl
  refine ⟨g, hfg, Fin.find_spec hex, ?_⟩
  by_contra hlt
  push Not at hlt
  exact Fin.find_min hex hlt hg₀

/-- Parity readout extracted from the first-hit suffix in each slot `q ∈ 𝒫_{ℓ,g}` for node `x`. -/
@[expose] noncomputable def extractParityHits {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (seed : TreeSeed cfg) (raw : Fin cfg.totalMeasurements → (Fin n → Bool))
    (ℓ : Fin n) (g : Fin (gridSize n ε)) (x : Fin ℓ → Bool) :
    Fin (cfg.fcQueries ℓ g) → Bool :=
  fun q ↦
    match firstHit x (sliceSlotOutcomes cfg raw ℓ g q) with
    | some y =>
        pauliParity ((seed ℓ g).2 q)
          (fun i : Fin (n - (ℓ + 1) + 1) ↦ y (finCongr (level_sub_add_one ℓ) i))
    | none => false

theorem extractParityHits_apply {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (seed : TreeSeed cfg) (raw : Fin cfg.totalMeasurements → (Fin n → Bool))
    (ℓ : Fin n) (g : Fin (gridSize n ε)) (x : Fin ℓ → Bool) (q : Fin (cfg.fcQueries ℓ g)) :
    extractParityHits cfg seed raw ℓ g x q =
      match firstHit x (sliceSlotOutcomes cfg raw ℓ g q) with
      | some y =>
          pauliParity ((seed ℓ g).2 q)
            (fun i : Fin (n - (ℓ + 1) + 1) ↦ y (finCongr (level_sub_add_one ℓ) i))
      | none => false := by
  rfl

/-- Single-node classical `Find-Coeffs` reconstruction step at level `ℓ < n` (`k = n - (ℓ + 1)`):
given child codes `c₀, c₁ : NodeCode n ε k` and recorded outcomes at level `ℓ`, selects the first
valid scale `g` (if any), simulates classical `σ`-outcomes on the Bloch-sphere net for
`(decodeNodeCode c₀, decodeNodeCode c₁)`, and returns the glued `NodeCode n ε (k + 1)` (falling
back to `NodeCode.fallback` if no scale succeeds). -/
@[expose] noncomputable def reconstructNodePMF {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (seed : TreeSeed cfg) (raw : Fin cfg.totalMeasurements → (Fin n → Bool))
    (ℓ : Fin n) (x : Fin ℓ → Bool)
    (c₀ c₁ : NodeCode n ε (n - (ℓ + 1))) : PMF (NodeCode n ε (n - (ℓ + 1) + 1)) :=
  match firstValidGrid cfg raw ℓ x with
  | none => PMF.pure .fallback
  | some g =>
      let φ₀ := decodeNodeCode c₀
      let φ₁ := decodeNodeCode c₁
      let eps' := gridEps n ℓ ε g
      let cand := gluingCandidates eps' φ₀ φ₁
      let hcand := gluingCandidates_isDensityMatrix eps'
        (norm_decodeNodeCode c₀) (norm_decodeNodeCode c₁)
      let xs := extractParityHits cfg seed raw ℓ g x
      (Cslib.Probability.PMF.pi (fun u : CoeffNetType (Real.sqrt eps' / 3) ↦
        Cslib.Probability.PMF.pi (fun q : Fin (cfg.fcQueries ℓ g) ↦
          (pauliObsPOVM ((seed ℓ g).2 q)).measureDensity (cand u) (hcand u)))).map fun ys ↦
        let _ : Nonempty (CoeffNetType (Real.sqrt eps' / 3)) :=
          ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)⟩
        let uHat := argminFin (fun u ↦
          (cfg.fcScheme ℓ g).estimate (seed ℓ g).1 (seed ℓ g).2 xs (ys u))
        .glue g ((level_inv_sub ℓ).symm ▸ uHat) c₀ c₁

theorem reconstructNodePMF_eq_match {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (seed : TreeSeed cfg) (raw : Fin cfg.totalMeasurements → (Fin n → Bool))
    (ℓ : Fin n) (x : Fin ℓ → Bool)
    (c₀ c₁ : NodeCode n ε (n - (ℓ + 1))) :
    reconstructNodePMF cfg seed raw ℓ x c₀ c₁ =
      match firstValidGrid cfg raw ℓ x with
      | none => PMF.pure .fallback
      | some g =>
          let φ₀ := decodeNodeCode c₀
          let φ₁ := decodeNodeCode c₁
          let eps' := gridEps n ℓ ε g
          let cand := gluingCandidates eps' φ₀ φ₁
          let hcand := gluingCandidates_isDensityMatrix eps'
            (norm_decodeNodeCode c₀) (norm_decodeNodeCode c₁)
          let xs := extractParityHits cfg seed raw ℓ g x
          (Cslib.Probability.PMF.pi (fun u : CoeffNetType (Real.sqrt eps' / 3) ↦
            Cslib.Probability.PMF.pi (fun q : Fin (cfg.fcQueries ℓ g) ↦
              (pauliObsPOVM ((seed ℓ g).2 q)).measureDensity (cand u) (hcand u)))).map fun ys ↦
            let _ : Nonempty (CoeffNetType (Real.sqrt eps' / 3)) :=
              ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)⟩
            let uHat := argminFin (fun u ↦
              (cfg.fcScheme ℓ g).estimate (seed ℓ g).1 (seed ℓ g).2 xs (ys u))
            .glue g ((level_inv_sub ℓ).symm ▸ uHat) c₀ c₁ := by
  rfl

/-- Bottom-up recursive state reconstruction (`alg:tomography-from-measurements`, Section 3.2 of
`arXiv:2601.04444`): computes a distribution over node codes for all prefixes at height `k ≤ n`
(corresponding to level `ℓ = n - k`), starting from `k = 0` (`ℓ = n`, trivial 0-qubit leaf) up
to `k = n` (`ℓ = 0`, root estimate `|ψ̂_∅⟩`). -/
noncomputable def reconstructHeightPMF {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (seed : TreeSeed cfg) (raw : Fin cfg.totalMeasurements → (Fin n → Bool)) :
    ∀ (k : ℕ), k ≤ n → PMF ((Fin (n - k) → Bool) → NodeCode n ε k)
  | 0, _ => PMF.pure (fun _ ↦ .leaf)
  | k + 1, hk =>
      (reconstructHeightPMF cfg seed raw k (Nat.le_of_succ_le hk)).bind fun childCodes ↦
        let ℓ : Fin n := ⟨n - (k + 1), height_level_lt hk⟩
        Cslib.Probability.PMF.pi (fun x : Fin (n - (k + 1)) → Bool ↦
          let x' : Fin ℓ → Bool := fun i ↦ x i
          let c₀ : NodeCode n ε (n - (ℓ + 1)) :=
            (height_sub_eq hk).symm ▸ childCodes (fun i : Fin (n - k) ↦
              Fin.snoc (α := fun _ ↦ Bool) x' false (finCongr (height_len_eq hk) i))
          let c₁ : NodeCode n ε (n - (ℓ + 1)) :=
            (height_sub_eq hk).symm ▸ childCodes (fun i : Fin (n - k) ↦
              Fin.snoc (α := fun _ ↦ Bool) x' true (finCongr (height_len_eq hk) i))
          (reconstructNodePMF cfg seed raw ℓ x' c₀ c₁).map (fun c ↦
            height_succ_eq hk ▸ c))

theorem reconstructHeightPMF_zero {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (seed : TreeSeed cfg) (raw : Fin cfg.totalMeasurements → (Fin n → Bool)) (hk : 0 ≤ n) :
    reconstructHeightPMF cfg seed raw 0 hk = PMF.pure (fun _ ↦ .leaf) := by
  rfl

theorem reconstructHeightPMF_succ {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (seed : TreeSeed cfg) (raw : Fin cfg.totalMeasurements → (Fin n → Bool))
    (k : ℕ) (hk : k + 1 ≤ n) :
    reconstructHeightPMF cfg seed raw (k + 1) hk =
      (reconstructHeightPMF cfg seed raw k (Nat.le_of_succ_le hk)).bind fun childCodes ↦
        let ℓ : Fin n := ⟨n - (k + 1), height_level_lt hk⟩
        Cslib.Probability.PMF.pi (fun x : Fin (n - (k + 1)) → Bool ↦
          let x' : Fin ℓ → Bool := fun i ↦ x i
          let c₀ : NodeCode n ε (n - (ℓ + 1)) :=
            (height_sub_eq hk).symm ▸ childCodes (fun i : Fin (n - k) ↦
              Fin.snoc (α := fun _ ↦ Bool) x' false (finCongr (height_len_eq hk) i))
          let c₁ : NodeCode n ε (n - (ℓ + 1)) :=
            (height_sub_eq hk).symm ▸ childCodes (fun i : Fin (n - k) ↦
              Fin.snoc (α := fun _ ↦ Bool) x' true (finCongr (height_len_eq hk) i))
          (reconstructNodePMF cfg seed raw ℓ x' c₀ c₁).map (fun c ↦
            height_succ_eq hk ▸ c)) := by
  rfl

/-- Algorithm 2 (`alg:tomography-from-measurements`): classical randomized post-processing returning
the root `NodeCode n ε n` from the measurement outcomes of Algorithm 1. -/
@[expose] noncomputable def tomographyFromMeasurements {n : ℕ} {ε : ℝ}
    (cfg : TreeTomographyConfig n ε) (seed : TreeSeed cfg)
    (raw : Fin cfg.totalMeasurements → (Fin n → Bool)) : PMF (NodeCode n ε n) :=
  (reconstructHeightPMF cfg seed raw n le_rfl).map
    (fun f ↦ f (fun i ↦ Fin.elim0 (finCongr (Nat.sub_self n) i)))

theorem tomographyFromMeasurements_eq_map {n : ℕ} {ε : ℝ}
    (cfg : TreeTomographyConfig n ε) (seed : TreeSeed cfg)
    (raw : Fin cfg.totalMeasurements → (Fin n → Bool)) :
    tomographyFromMeasurements cfg seed raw =
      (reconstructHeightPMF cfg seed raw n le_rfl).map
        (fun f ↦ f (fun i ↦ Fin.elim0 (finCongr (Nat.sub_self n) i))) := by
  rfl

/-- Full outcome distribution of running Algorithm 1 (`buildMeasurementSet`) on independent copies
of `|ψ⟩` followed by Algorithm 2 (`tomographyFromMeasurements`). -/
@[expose] noncomputable def tomographyCoreDist {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (ψ : QubitState n) (hψ : ‖ψ‖ = 1) : PMF (NodeCode n ε n) :=
  (buildMeasurementSet cfg).bind fun sb ↦
    (Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
      (pauliBasisPOVM (sb.2 idx)).measureDensity (pureState ψ)
        (isDensityMatrix_pureState hψ))).bind fun raw ↦
      tomographyFromMeasurements cfg sb.1 raw

theorem tomographyCoreDist_eq_bind {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (ψ : QubitState n) (hψ : ‖ψ‖ = 1) :
    tomographyCoreDist cfg ψ hψ =
      (buildMeasurementSet cfg).bind fun sb ↦
        (Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
          (pauliBasisPOVM (sb.2 idx)).measureDensity (pureState ψ)
            (isDensityMatrix_pureState hψ))).bind fun raw ↦
          tomographyFromMeasurements cfg sb.1 raw := by
  rfl

/-- Exact single-slot distribution for level `ℓ`, scale `g`, query `q` on `|ψ⟩`:
each trial yields `(x, y)` with probability `p_x * (pauliBasisPOVM B').densityProb |ψ_x⟩ y`. -/
theorem levelQueryBasis_measure_split {n : ℕ} (ℓ : Fin n) (P : PauliObs (n - (ℓ + 1) + 1))
    {ψ : QubitState n} (hψ : ‖ψ‖ = 1) (x : Fin ℓ → Bool) (y : Fin (n - ℓ) → Bool) :
    let B' : PauliBasis (n - ℓ) :=
      fun j ↦ (P (finCongr (by omega : n - ℓ = n - (ℓ + 1) + 1) j)).toPauliAxis
    (((pauliBasisPOVM (levelQueryBasis ℓ P)).measureDensity (pureState ψ)
        (isDensityMatrix_pureState hψ)).map (prefixSplitEquiv (Nat.le_of_lt ℓ.2))) (x, y) =
      ENNReal.ofReal (prefixProb ψ (Nat.le_of_lt ℓ.2) x) *
        (pauliBasisPOVM B').measureDensity
          (pureState (condPureState ψ (Nat.le_of_lt ℓ.2) x))
          (isDensityMatrix_pureState (norm_condPureState ψ (Nat.le_of_lt ℓ.2) x)) y := by
  intro B'
  rw [PMF.map_apply, tsum_fintype]
  have huniq : ∀ s : Fin n → Bool,
      ((x, y) = prefixSplitEquiv (Nat.le_of_lt ℓ.2) s) ↔
        s = prefixConcat (Nat.le_of_lt ℓ.2) x y :=
    fun s ↦ prefixSplitEquiv_eq_iff_prefixConcat (Nat.le_of_lt ℓ.2) x y s
  simp_rw [huniq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    POVM.measureDensity_apply]
  unfold levelQueryBasis
  rw [pauliBasisPOVM_prefixZ_densityProb (Nat.le_of_lt ℓ.2) B' ψ x y,
    ENNReal.ofReal_mul (prefixProb_nonneg ψ (Nat.le_of_lt ℓ.2) x)]

/-- Explicit configuration instantiating `TreeTomographyConfig n ε` from `exists_findCoeffsScheme`
with per-node-scale failure budget `δ_fc = 1 / (12 * 2^n * gridSize n ε)` and slot repetition
count `N_{ℓ,g} = max 1 ⌈200 * (gridEps / ε) * 2^ℓ * log (12 * 2^n * max 1 M_{ℓ,g})⌉`. -/
theorem exists_tomographyCoreConfig :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ cfg : TreeTomographyConfig n ε,
          (cfg.totalMeasurements : ℝ) ≤
            C * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (2 / ε)) ^ 12 / ε ∧
          (∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
            (cfg.fcScheme ℓ g).EstimatesFrobenius
              (Real.sqrt (gridEps n ℓ ε g) / 3)
              ((1 / (12 * (2 ^ n : ℝ) * (gridSize n ε : ℝ))) /
                (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε g) / 3)) : ℝ))) ∧
          (∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
            200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
              Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) ≤
              (cfg.reps ℓ g : ℝ)) := by
  rcases exists_findCoeffsScheme with ⟨C_fc, hC_fc, hFC⟩
  -- Build the concrete `TreeTomographyConfig` via classical choice over `(ℓ, g)`.
  refine ⟨(2 * 10 ^ 16 : ℝ) * (C_fc + 1) ^ 2, by positivity, fun n hn ε hε0 hε1 ↦ ?_⟩
  set G := gridSize n ε
  have hG1 : 1 ≤ G := gridSize_pos n ε
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  have h2n_ge2 : (2 : ℝ) ≤ (2 ^ n : ℝ) := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  set δ_fc : ℝ := 1 / (12 * (2 ^ n : ℝ) * (G : ℝ))
  have hδ0 : 0 < δ_fc := by positivity
  have hδ1 : δ_fc ≤ 1 := by
    dsimp only [δ_fc]
    rw [div_le_one (by positivity)]
    nlinarith [show (1 : ℝ) ≤ (G : ℝ) by exact_mod_cast hG1]
  have h_each_spec : ∀ (ℓ : Fin n) (g : Fin G),
      ∃ (M : ℕ) (S : TwoStateNonadaptivePauliScheme (n - (ℓ + 1) + 1) M),
        (M : ℝ) ≤ C_fc * (2 ^ (n - (ℓ + 1) + 1) : ℝ) *
          (Real.log (2 + 12 * (2 ^ (n - (ℓ + 1) + 1) : ℝ) / gridEps n ℓ ε g)) ^ 8 *
          Real.log (2 / δ_fc) / gridEps n ℓ ε g ∧
        S.EstimatesFrobenius (Real.sqrt (gridEps n ℓ ε g) / 3)
          (δ_fc / (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε g) / 3)) : ℝ)) := by
    intro ℓ g
    exact hFC (n - (ℓ + 1)) (gridEps n ℓ ε g) δ_fc
      (gridEps_pos n ℓ hε0 g) (gridEps_le_one n ℓ ε g) hδ0 hδ1
  let Mfn : Fin n → Fin G → ℕ := fun ℓ g ↦ Classical.choose (h_each_spec ℓ g)
  let Sfn : ∀ (ℓ : Fin n) (g : Fin G), TwoStateNonadaptivePauliScheme (n - (ℓ + 1) + 1) (Mfn ℓ g) :=
    fun ℓ g ↦ Classical.choose (Classical.choose_spec (h_each_spec ℓ g))
  have hSspec : ∀ (ℓ : Fin n) (g : Fin G),
      (Mfn ℓ g : ℝ) ≤ C_fc * (2 ^ (n - (ℓ + 1) + 1) : ℝ) *
        (Real.log (2 + 12 * (2 ^ (n - (ℓ + 1) + 1) : ℝ) / gridEps n ℓ ε g)) ^ 8 *
        Real.log (2 / δ_fc) / gridEps n ℓ ε g ∧
      (Sfn ℓ g).EstimatesFrobenius (Real.sqrt (gridEps n ℓ ε g) / 3)
        (δ_fc / (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε g) / 3)) : ℝ)) :=
    fun ℓ g ↦ Classical.choose_spec (Classical.choose_spec (h_each_spec ℓ g))
  let Nfn : Fin n → Fin G → ℕ := fun ℓ g ↦
    max 1 (Nat.ceil (200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
      Real.log (12 * (2 ^ n : ℝ) * ((max 1 (Mfn ℓ g) : ℕ) : ℝ))))
  let cfg : TreeTomographyConfig n ε :=
    { fcQueries := Mfn, fcScheme := Sfn, reps := Nfn }
  refine ⟨cfg, ?_, fun ℓ g ↦ (hSspec ℓ g).2, fun ℓ g ↦ ?_⟩
  · -- Bound `cfg.totalMeasurements` by `C * 2^n * (n + log (2 / ε))^12 / ε`.
    set B : ℝ := (n : ℝ) + Real.log (2 / ε)
    have hlog_ε_ge : (1 / 2 : ℝ) ≤ Real.log (2 / ε) := by
      have h2 : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
      linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
    have hB_ge : (3 / 2 : ℝ) ≤ B := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [B]; linarith
    have hB_pos : 0 < B := by linarith
    have hG_le : (G : ℝ) ≤ 20 * B := gridSize_le n hε0 hε1
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog_δ : Real.log (2 / δ_fc) ≤ 25 * B := by
      have hrew : 2 / δ_fc = 24 * (2 ^ n : ℝ) * (G : ℝ) := by
        dsimp only [δ_fc]; field_simp [h2n_pos.ne', hG_pos.ne']; ring
      rw [hrew, Real.log_mul (by positivity) hG_pos.ne',
        Real.log_mul (by norm_num) h2n_pos.ne', Real.log_pow]
      have hlog24 : Real.log (24 : ℝ) ≤ 5 := by
        have h : (24 : ℝ) ≤ Real.exp 5 := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have he5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
          rw [he5]
          calc (24 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
            _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
        calc Real.log (24 : ℝ) ≤ Real.log (Real.exp 5) := Real.log_le_log (by norm_num) h
          _ = 5 := Real.log_exp 5
      have hlogG : Real.log (G : ℝ) ≤ 20 * B := by
        have h1 := Real.log_le_sub_one_of_pos hG_pos
        linarith
      nlinarith
    have h_card_eq : (cfg.totalMeasurements : ℝ) =
        ∑ ℓ : Fin n, ∑ g : Fin G, (Mfn ℓ g : ℝ) * (Nfn ℓ g : ℝ) := by
      unfold TreeTomographyConfig.totalMeasurements
      simp only [MeasurementSlot, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
        Nat.cast_sum, Nat.cast_mul, cfg]
      rfl
    rw [h_card_eq]
    have h_each_prod : ∀ (ℓ : Fin n) (g : Fin G),
        (Mfn ℓ g : ℝ) * (Nfn ℓ g : ℝ) ≤
          (10 ^ 15 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε := by
      intro ℓ g
      set eps' := gridEps n ℓ ε g
      have heps'_pos : 0 < eps' := gridEps_pos n ℓ hε0 g
      have heps'_ge : (1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ (ℓ : ℕ) * ε ≤ eps' :=
        gridEps_ge_base n ℓ hε0 hε1 g
      have h2_split : (2 ^ (n - (ℓ + 1) + 1) : ℝ) * (2 ^ (ℓ : ℕ) : ℝ) = (2 ^ n : ℝ) := by
        rw [← pow_add]
        congr 1; omega
      have h2l_pos : (0 : ℝ) < (2 ^ (ℓ : ℕ) : ℝ) := by positivity
      have h2nl_div_le : (2 ^ (n - (ℓ + 1) + 1) : ℝ) / eps' ≤ 200 * (2 ^ n : ℝ) / ε := by
        have h1 : (2 ^ (n - (ℓ + 1) + 1) : ℝ) / eps' ≤
            (2 ^ (n - (ℓ + 1) + 1) : ℝ) / ((1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ (ℓ : ℕ) * ε) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) heps'_ge
        have h2 : (2 ^ (n - (ℓ + 1) + 1) : ℝ) / ((1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ (ℓ : ℕ) * ε) =
            200 * (2 ^ n : ℝ) / ε := by
          rw [inv_pow, ← h2_split]
          field_simp [h2l_pos.ne', hε0.ne']
        linarith
      have hlog_arg : Real.log (2 + 12 * (2 ^ (n - (ℓ + 1) + 1) : ℝ) / eps') ≤ 15 * B := by
        have hle : 2 + 12 * (2 ^ (n - (ℓ + 1) + 1) : ℝ) / eps' ≤ 2500 * (2 ^ n : ℝ) / ε := by
          have h1 : 12 * (2 ^ (n - (ℓ + 1) + 1) : ℝ) / eps' =
              12 * ((2 ^ (n - (ℓ + 1) + 1) : ℝ) / eps') := by ring
          have h2 : (2 : ℝ) ≤ 100 * (2 ^ n : ℝ) / ε := by
            rw [le_div_iff₀ hε0]; nlinarith [h2n_ge2, hε1]
          have h2500 : 100 * (2 ^ n : ℝ) / ε + 12 * (200 * (2 ^ n : ℝ) / ε) =
              2500 * (2 ^ n : ℝ) / ε := by ring
          linarith only [h1, h2, h2nl_div_le, h2500]
        have h1 : Real.log (2 + 12 * (2 ^ (n - (ℓ + 1) + 1) : ℝ) / eps') ≤
            Real.log (2500 * (2 ^ n : ℝ) / ε) :=
          Real.log_le_log (by positivity) hle
        have hrew : 2500 * (2 ^ n : ℝ) / ε = 1250 * (2 / ε) * (2 ^ n : ℝ) := by
          field_simp [hε0.ne']; ring
        rw [hrew, Real.log_mul (by positivity) h2n_pos.ne',
          Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        have h1250 : Real.log (1250 : ℝ) ≤ 11 := by
          have h : (1250 : ℝ) ≤ Real.exp 11 := by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have he11 : Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
            rw [he11]
            calc (1250 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by norm_num
              _ ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) he1 11
          calc Real.log (1250 : ℝ) ≤ Real.log (Real.exp 11) := Real.log_le_log (by norm_num) h
            _ = 11 := Real.log_exp 11
        nlinarith
      have hlog_arg_nn : 0 ≤ Real.log (2 + 12 * (2 ^ (n - (ℓ + 1) + 1) : ℝ) / eps') :=
        Real.log_nonneg (by
          linarith [show (0 : ℝ) < 12 * (2 ^ (n - (ℓ + 1) + 1) : ℝ) / eps' by positivity])
      have hM_le1 : (Mfn ℓ g : ℝ) ≤
          C_fc * (2 ^ (n - (ℓ + 1) + 1) : ℝ) * (15 * B) ^ 8 * (25 * B) / eps' := by
        refine (hSspec ℓ g).1.trans ?_
        have hlogδ_nn : 0 ≤ Real.log (2 / δ_fc) :=
          Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
        gcongr
      have hM_le_2n : (Mfn ℓ g : ℝ) ≤ 200 * C_fc * 15 ^ 8 * 25 * (2 ^ n : ℝ) * B ^ 9 / ε := by
        have hrew : C_fc * (2 ^ (n - (ℓ + 1) + 1) : ℝ) * (15 * B) ^ 8 * (25 * B) / eps' =
            C_fc * 15 ^ 8 * 25 * B ^ 9 * ((2 ^ (n - (ℓ + 1) + 1) : ℝ) / eps') := by ring
        rw [hrew] at hM_le1
        have hmul := mul_le_mul_of_nonneg_left h2nl_div_le
          (by positivity : 0 ≤ C_fc * 15 ^ 8 * 25 * B ^ 9)
        have hrew2 : C_fc * 15 ^ 8 * 25 * B ^ 9 * (200 * (2 ^ n : ℝ) / ε) =
            200 * C_fc * 15 ^ 8 * 25 * (2 ^ n : ℝ) * B ^ 9 / ε := by ring
        linarith only [hM_le1, hmul, hrew2]
      -- Bound `log (12 * 2^n * max 1 Mfn)` by `50 * (C_fc + 1) * B`:
      have hlog_M : Real.log (12 * (2 ^ n : ℝ) * ((max 1 (Mfn ℓ g) : ℕ) : ℝ)) ≤
          50 * (C_fc + 1) * B := by
        have hmax_pos : (0 : ℝ) < ((max 1 (Mfn ℓ g) : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((max 1 (Mfn ℓ g) : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 (Mfn ℓ g)
          linarith only [this]
        have hmax_le : ((max 1 (Mfn ℓ g) : ℕ) : ℝ) ≤
            200 * (C_fc + 1) * 15 ^ 8 * 25 * (2 ^ n : ℝ) * B ^ 9 / ε := by
          have h1 : (1 : ℝ) ≤ 200 * (C_fc + 1) * 15 ^ 8 * 25 * (2 ^ n : ℝ) * B ^ 9 / ε := by
            rw [le_div_iff₀ hε0]
            have hB9 : (1 : ℝ) ≤ B ^ 9 := one_le_pow₀ (by linarith only [hB_ge])
            have hprod1 : (1 : ℝ) ≤ (C_fc + 1) * (2 ^ n : ℝ) * B ^ 9 := by
              have hC1 : (1 : ℝ) ≤ C_fc + 1 := by linarith only [hC_fc]
              have h2n1 : (1 : ℝ) ≤ (2 ^ n : ℝ) := by linarith only [h2n_ge2]
              calc (1 : ℝ) = 1 * 1 * 1 := by ring
                _ ≤ (C_fc + 1) * (2 ^ n : ℝ) * B ^ 9 := by gcongr
            nlinarith only [hε1, hprod1]
          have h2 : (Mfn ℓ g : ℝ) ≤
              200 * (C_fc + 1) * 15 ^ 8 * 25 * (2 ^ n : ℝ) * B ^ 9 / ε := by
            refine hM_le_2n.trans ?_
            gcongr; linarith only [hC_fc]
          simp only [Nat.cast_max, Nat.cast_one]
          exact max_le h1 h2
        have hprod_le : 12 * (2 ^ n : ℝ) * ((max 1 (Mfn ℓ g) : ℕ) : ℝ) ≤
            (12 * 200 * 15 ^ 8 * 25) * (C_fc + 1) * (2 ^ n : ℝ) ^ 2 * B ^ 9 * (2 / ε) := by
          have h1 := mul_le_mul_of_nonneg_left hmax_le (by positivity : 0 ≤ 12 * (2 ^ n : ℝ))
          have h2 : 12 * (2 ^ n : ℝ) * (200 * (C_fc + 1) * 15 ^ 8 * 25 * (2 ^ n : ℝ) * B ^ 9 / ε) ≤
              (12 * 200 * 15 ^ 8 * 25) * (C_fc + 1) * (2 ^ n : ℝ) ^ 2 * B ^ 9 * (2 / ε) := by
            have heq : 12 * (2 ^ n : ℝ) * (200 * (C_fc +
              1) * 15 ^ 8 * 25 * (2 ^ n : ℝ) * B ^ 9 / ε) =
                (12 * 200 * 15 ^ 8 * 25) * (C_fc + 1) * (2 ^ n : ℝ) ^ 2 * B ^ 9 * (1 / ε) := by ring
            rw [heq]
            have h12 : (1 / ε) ≤ (2 / ε) := by gcongr; norm_num
            gcongr
          exact h1.trans h2
        refine (Real.log_le_log (by positivity) hprod_le).trans ?_
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]
        have hlogC : Real.log (C_fc + 1) ≤ C_fc + 1 := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < C_fc + 1); linarith only [this]
        have hlogB : Real.log B ≤ B := by
          have := Real.log_le_sub_one_of_pos hB_pos; linarith only [this]
        have hlog_const : Real.log ((12 * 200 * 15 ^ 8 * 25 : ℝ)) ≤ 54 := by
          have h : (12 * 200 * 15 ^ 8 * 25 : ℝ) ≤ Real.exp 54 := by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have he54 : Real.exp 54 = Real.exp 1 ^ 54 := by rw [← Real.exp_nat_mul]; norm_num
            rw [he54]
            calc (12 * 200 * 15 ^ 8 * 25 : ℝ) ≤ (2 : ℝ) ^ (54 : ℕ) := by norm_num
              _ ≤ Real.exp 1 ^ 54 := pow_le_pow_left₀ (by norm_num) he1 54
          calc Real.log ((12 * 200 * 15 ^ 8 * 25 : ℝ)) ≤ Real.log (Real.exp 54) :=
                Real.log_le_log (by norm_num) h
            _ = 54 := Real.log_exp 54
        push_cast
        have h1 : (54 : ℝ) ≤ 36 * ((C_fc + 1) * B) := by nlinarith only [hC_fc, hB_ge]
        have h2 : C_fc + 1 ≤ (C_fc + 1) * B := by nlinarith only [hC_fc, hB_ge]
        have h3 : 2 * ((n : ℝ) * Real.log 2) + 9 * B + Real.log (2 / ε) ≤
            11 * ((C_fc + 1) * B) := by
          have hnlog : (n : ℝ) * Real.log 2 ≤ (n : ℝ) := by
            nlinarith only [hlog2_le1, (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
          have hBdef : (n : ℝ) + Real.log (2 / ε) = B := rfl
          nlinarith only [hnlog, hBdef, hlog_ε_ge, hC_fc, hB_ge,
            (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
        have h4 : 50 * (C_fc + 1) * B = 50 * ((C_fc + 1) * B) := by ring
        have hCB_nn : 0 ≤ (C_fc + 1) * B := by positivity
        calc Real.log (12 * 200 * 15 ^ 8 * 25) + Real.log (C_fc + 1) +
              2 * ((n : ℝ) * Real.log 2) + 9 * Real.log B + Real.log (2 / ε)
            ≤ 54 + (C_fc + 1) + 2 * ((n : ℝ) * Real.log 2) + 9 * B + Real.log (2 / ε) := by
              gcongr
          _ ≤ 50 * (C_fc + 1) * B := by
              linarith only [h1, h2, h3, h4, hCB_nn]
      -- Bound `Nfn ℓ g`:
      have hN_le : (Nfn ℓ g : ℝ) ≤
          10000 * (C_fc + 1) * (eps' / ε) * (2 ^ (ℓ : ℕ) : ℝ) * B + 1 := by
        dsimp only [Nfn]
        set arg : ℝ := 200 * (eps' / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
          Real.log (12 * (2 ^ n : ℝ) * ((max 1 (Mfn ℓ g) : ℕ) : ℝ))
        have harg_nn : 0 ≤ arg := by
          have h12 : (1 : ℝ) ≤ 12 * (2 ^ n : ℝ) * ((max 1 (Mfn ℓ g) : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ ((max 1 (Mfn ℓ g) : ℕ) : ℝ) := by
              exact_mod_cast le_max_left 1 (Mfn ℓ g)
            nlinarith
          have hlog_nn : 0 ≤ Real.log (12 * (2 ^ n : ℝ) * ((max 1 (Mfn ℓ g) : ℕ) : ℝ)) :=
            Real.log_nonneg h12
          dsimp only [arg]; positivity
        have hceil : (Nat.ceil arg : ℝ) ≤ arg + 1 := (Nat.ceil_lt_add_one harg_nn).le
        have harg_ub : arg ≤ 10000 * (C_fc + 1) * (eps' / ε) * (2 ^ (ℓ : ℕ) : ℝ) * B := by
          dsimp only [arg]
          have hmul := mul_le_mul_of_nonneg_left hlog_M
            (by positivity : 0 ≤ 200 * (eps' / ε) * (2 ^ (ℓ : ℕ) : ℝ))
          have hrew : 200 * (eps' / ε) * (2 ^ (ℓ : ℕ) : ℝ) * (50 * (C_fc + 1) * B) =
              10000 * (C_fc + 1) * (eps' / ε) * (2 ^ (ℓ : ℕ) : ℝ) * B := by ring
          linarith only [hmul, hrew]
        have h1 : (1 : ℝ) ≤ 10000 * (C_fc + 1) * (eps' / ε) * (2 ^ (ℓ : ℕ) : ℝ) * B + 1 := by
          have : 0 ≤ 10000 * (C_fc + 1) * (eps' / ε) * (2 ^ (ℓ : ℕ) : ℝ) * B := by positivity
          linarith only [this]
        simp only [Nat.cast_max, Nat.cast_one]
        exact max_le h1 (hceil.trans (by linarith only [harg_ub]))
      -- Multiply `Mfn * Nfn`!
      have hmul_prod : (Mfn ℓ g : ℝ) * (Nfn ℓ g : ℝ) ≤
          (Mfn ℓ g : ℝ) * (10000 * (C_fc + 1) * (eps' / ε) * (2 ^ (ℓ : ℕ) : ℝ) * B) +
          (Mfn ℓ g : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hN_le (Nat.cast_nonneg (Mfn ℓ g))
        linarith only [h]
      have hterm1 :
          (Mfn ℓ g : ℝ) * (10000 * (C_fc + 1) * (eps' / ε) * (2 ^ (ℓ : ℕ) : ℝ) * B) ≤
            (C_fc * 15 ^ 8 * 25 * 10000) * (C_fc + 1) * (2 ^ n : ℝ) * B ^ 10 / ε := by
        have h := mul_le_mul_of_nonneg_right hM_le1
          (by positivity : 0 ≤ 10000 * (C_fc + 1) * (eps' / ε) * (2 ^ (ℓ : ℕ) : ℝ) * B)
        have hsimp :
            (C_fc * (2 ^ (n - (ℓ + 1) + 1) : ℝ) * (15 * B) ^ 8 * (25 * B) / eps') *
              (10000 * (C_fc + 1) * (eps' / ε) * (2 ^ (ℓ : ℕ) : ℝ) * B) =
            (C_fc * 15 ^ 8 * 25 * 10000) * (C_fc + 1) * (2 ^ n : ℝ) * B ^ 10 / ε := by
          rw [← h2_split]
          field_simp [heps'_pos.ne', hε0.ne']
        linarith only [h, hsimp]
      have hB1 : B ^ 9 ≤ B ^ 10 := by
        have h1 : B ^ 9 * 1 ≤ B ^ 9 * B :=
          mul_le_mul_of_nonneg_left (by linarith only [hB_ge]) (by positivity)
        have hpow : B ^ 9 * B = B ^ 10 := by ring
        linarith only [h1, hpow]
      have hterm2 :
          (Mfn ℓ g : ℝ) ≤ (200 * C_fc * 15 ^ 8 * 25) * (2 ^ n : ℝ) * B ^ 10 / ε := by
        refine hM_le_2n.trans ?_
        gcongr
      have hC_sq : C_fc * (C_fc + 1) ≤ (C_fc + 1) ^ 2 := by nlinarith only [hC_fc]
      have hC_sq2 : C_fc ≤ (C_fc + 1) ^ 2 := by nlinarith only [hC_fc]
      have hnum :
          (15 ^ 8 * 25 * 10000 : ℝ) + (200 * 15 ^ 8 * 25 : ℝ) ≤ (10 ^ 15 : ℝ) := by norm_num
      have hcomb1 :
          (C_fc * 15 ^ 8 * 25 * 10000) * (C_fc + 1) * (2 ^ n : ℝ) * B ^ 10 / ε ≤
            (15 ^ 8 * 25 * 10000 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε := by
        have h1 : (C_fc * 15 ^ 8 * 25 * 10000) * (C_fc + 1) ≤
            (15 ^ 8 * 25 * 10000 : ℝ) * (C_fc + 1) ^ 2 := by nlinarith only [hC_sq]
        gcongr
      have hcomb2 :
          (200 * C_fc * 15 ^ 8 * 25) * (2 ^ n : ℝ) * B ^ 10 / ε ≤
            (200 * 15 ^ 8 * 25 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε := by
        have h1 : 200 * C_fc * 15 ^ 8 * 25 ≤ (200 * 15 ^ 8 * 25 : ℝ) * (C_fc + 1) ^ 2 := by
          nlinarith only [hC_sq2]
        gcongr
      have hsum_comb :
          (15 ^ 8 * 25 * 10000 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε +
            (200 * 15 ^ 8 * 25 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε ≤
          (10 ^ 15 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε := by
        have hfac :
            (15 ^ 8 * 25 * 10000 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε +
              (200 * 15 ^ 8 * 25 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε =
            ((15 ^ 8 * 25 * 10000 : ℝ) + (200 * 15 ^ 8 * 25 : ℝ)) *
              ((C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε) := by ring
        rw [hfac]
        have hrhs : (10 ^ 15 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε =
            (10 ^ 15 : ℝ) * ((C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε) := by ring
        rw [hrhs]
        exact mul_le_mul_of_nonneg_right hnum (by positivity)
      linarith only [hmul_prod, hterm1, hterm2, hcomb1, hcomb2, hsum_comb]
    have hn_le_B : (n : ℝ) ≤ B := by dsimp only [B]; linarith
    calc ∑ ℓ : Fin n, ∑ g : Fin G, (Mfn ℓ g : ℝ) * (Nfn ℓ g : ℝ)
        ≤ ∑ _ℓ : Fin n, ∑ _g : Fin G,
            ((10 ^ 15 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε) :=
          Finset.sum_le_sum (fun ℓ _ ↦ Finset.sum_le_sum (fun g _ ↦ h_each_prod ℓ g))
      _ = (n : ℝ) * (G : ℝ) *
            ((10 ^ 15 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε) := by
          simp [mul_assoc]
      _ ≤ B * (20 * B) *
            ((10 ^ 15 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 10 / ε) := by
          gcongr
      _ = (2 * 10 ^ 16 : ℝ) * (C_fc + 1) ^ 2 * (2 ^ n : ℝ) * B ^ 12 / ε := by ring
  · -- Prove `reps` lower bound directly from `Nat.le_ceil` + `le_max_right`.
    dsimp only [cfg, Nfn]
    have h1 : 200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
        Real.log (12 * (2 ^ n : ℝ) * ((max 1 (Mfn ℓ g) : ℕ) : ℝ)) ≤
        (Nat.ceil (200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
          Real.log (12 * (2 ^ n : ℝ) * ((max 1 (Mfn ℓ g) : ℕ) : ℝ))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
          Real.log (12 * (2 ^ n : ℝ) * ((max 1 (Mfn ℓ g) : ℕ) : ℝ))) : ℝ) ≤
        ((max 1 (Nat.ceil (200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
          Real.log (12 * (2 ^ n : ℝ) * ((max 1 (Mfn ℓ g) : ℕ) : ℝ)))) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 1 _
    exact h1.trans h2

end AlgorithmsAndCoreAnalysis

end Papers.arxiv_2601_04444
