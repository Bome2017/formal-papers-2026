module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11212.ExteriorOrderBound
public import Papers.arxiv_2604_11212.TwoLetterAutomaton
public import PaperLib.Computability.Automata.DeterministicMortality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Letter Quadratic Lower Bound and Figure `figureSharp2` (`n = 17`)

This module formalizes the reduced stochastic linear representation, sofic/Markov realization,
quadratic Markov-order lower bound (`soficMeasures.tex:926-983`), and the `17`-state worked example
(`figureSharp2`, `soficMeasures.tex:986-1017`) of Marie-Pierre Béal, Vincent Jugé, Eugene Gilburg,
Jean Mairesse, and Dominique Perrin, *Sofic measures* (`arXiv:2604.11212` v2), under standard Lean
axioms only (building on `Papers.arxiv_2604_11212.TwoLetterAutomaton`, which is re-exported):

* **Stochastic linear representation (`soficMeasures.tex:977-982`)**: `sharpTwoLetterKappa`,
  `sharpTwoLetterTrans`, `sharpTwoLetterSumMat`, `sharpTwoLetterInit`, `sharpTwoLetterRep`,
  `sharpTwoLetterRep_isStochasticPresentation`, and `sharpTwoLetterRep_isReduced`.
* **Sofic and Markov realization (`soficMeasures.tex:977-982`)**:
  `sharpTwoLetterRep_exists_sofic_markov` (giving `IsSoficMeasure Y μ`,
  `IsSoficMeasureUnrestricted ⊤ μ_top`, `IsKStepMarkovMeasure Y μ ℓ` for all `ℓ ≥ n.choose 2`
  including `ℓ = n.choose 2`, and the quadratic lower bound for every `ℓ ≥ 1` with
  `IsKStepMarkovMeasureUnrestricted Y μ ℓ`).
* **Figure `figureSharp2` (`n = 17`, `soficMeasures.tex:986-1017`)**: `example_figureSharp2_n17`
  (`IsKStepMarkovMeasure Y μ 36` and `¬ IsKStepMarkovMeasureUnrestricted Y μ 35`).
-/

public section

namespace Papers.arxiv_2604_11212

open MeasureTheory SymbolicDynamics.FullShift

/-! ### 1. Associated Reduced Stochastic Representation and Sofic/Markov Measures -/

noncomputable section LinearRepRealization

/-- Splitting factor `κ_i ∈ {1/2, 1}` making `φ(a) + φ(b)` row-stochastic. -/
@[expose] noncomputable def sharpTwoLetterKappa (n : ℕ) (i : Fin n) : ℝ :=
  if (twoLetterStep n false i).isSome ∧ (twoLetterStep n true i).isSome then 1 / 2 else 1

/-- Transition matrix `φ(c)` sending `e_i` to `κ_i e_{c(i)}` when defined. -/
@[expose] noncomputable def sharpTwoLetterTrans (n : ℕ) (c : Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if twoLetterStep n c i = some j then sharpTwoLetterKappa n i else 0

/-- Total transition matrix `M = φ(a) + φ(b)`. -/
@[expose] noncomputable def sharpTwoLetterSumMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ c : Bool, sharpTwoLetterTrans n c

private lemma sharpTwoLetterKappa_nonneg (n : ℕ) (i : Fin n) : 0 ≤ sharpTwoLetterKappa n i := by
  dsimp [sharpTwoLetterKappa]; split_ifs <;> norm_num

private lemma sharpTwoLetterKappa_pos (n : ℕ) (i : Fin n) : 0 < sharpTwoLetterKappa n i := by
  dsimp [sharpTwoLetterKappa]; split_ifs <;> norm_num

theorem sharpTwoLetterSumMat_isStochastic {n : ℕ} (hn : 2 ≤ n) :
    ProbabilityTheory.IsStochasticMatrix (sharpTwoLetterSumMat n) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [sharpTwoLetterSumMat]; rw [Matrix.sum_apply]
    refine Finset.sum_nonneg fun c _ ↦ ?_
    dsimp [sharpTwoLetterTrans]; split_ifs <;> [exact sharpTwoLetterKappa_nonneg n i; exact le_rfl]
  · dsimp only [sharpTwoLetterSumMat]
    simp only [Fintype.sum_bool, Matrix.add_apply, sharpTwoLetterTrans, Matrix.of_apply,
      Finset.sum_add_distrib]
    have hsum_c : ∀ c : Bool, (∑ j : Fin n,
        if twoLetterStep n c i = some j then sharpTwoLetterKappa n i else 0) =
        if (twoLetterStep n c i).isSome then sharpTwoLetterKappa n i else 0 := fun c ↦ by
      cases h : twoLetterStep n c i with
      | none => simp
      | some j₀ =>
        simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum_c false, hsum_c true]
    have hdisj := twoLetterStep_exists_isSome hn i
    dsimp only [sharpTwoLetterKappa]
    rcases Bool.eq_false_or_eq_true (twoLetterStep n false i).isSome with hf | hf <;>
      rcases Bool.eq_false_or_eq_true (twoLetterStep n true i).isSome with ht | ht <;>
      simp_all; norm_num

private lemma exists_sharpTwoLetterStationary {n : ℕ} (hn : 2 ≤ n) :
    ∃ lam : Fin n → ℝ,
      ProbabilityTheory.IsProbDist lam ∧
      ProbabilityTheory.IsStationaryMeasure (sharpTwoLetterSumMat n) lam := by
  let M := sharpTwoLetterSumMat n; have hM := sharpTwoLetterSumMat_isStochastic hn
  let v₀ : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
  have hv₀ : ProbabilityTheory.IsProbDist v₀ := by
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [v₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp
  let vec : ℕ → (Fin n → ℝ) := fun t ↦ Matrix.vecMul v₀ (M ^ t)
  have hvec_prob : ∀ t : ℕ, ProbabilityTheory.IsProbDist (vec t) := fun t ↦ by
    induction t with
    | zero => simpa [vec] using hv₀
    | succ t ih =>
      rw [show vec (t + 1) = Matrix.vecMul (vec t) M from by
        simp only [vec, pow_succ, ← Matrix.vecMul_vecMul]]
      refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [Matrix.vecMul, dotProduct]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ih.1 i) (hM.1 i j)
      · simp only [Matrix.vecMul, dotProduct]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.mul_sum, hM.2 i, mul_one]]
        exact ih.2
  let stepLin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v ↦ Matrix.vecMul v M
      map_add' := fun u v ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum] }
  obtain ⟨lam, phi, _, hbound, hfix, htend⟩ :=
    exists_cesaro_fixedPoint stepLin vec 1 zero_le_one
      (fun t i ↦ ⟨(hvec_prob t).1 i, by
        have hle := Finset.single_le_sum (fun j _ ↦ (hvec_prob t).1 j) (Finset.mem_univ i)
        linarith [(hvec_prob t).2]⟩)
      (fun t ↦ by simp [stepLin, vec, pow_succ, ← Matrix.vecMul_vecMul])
  refine ⟨lam, ⟨fun i ↦ (hbound i).1, ?_⟩, hfix⟩
  have htend_s : Filter.Tendsto (fun r : ℕ ↦ ∑ i : Fin n,
      ((1 / ((phi r : ℝ) + 1)) • ∑ t ∈ Finset.range (phi r + 1), vec t) i)
      Filter.atTop (nhds (∑ i : Fin n, lam i)) :=
    ((continuous_sum_fin _ _ fun i _ ↦ continuous_apply i).tendsto lam).comp htend
  have hconst : (fun r : ℕ ↦ ∑ i : Fin n,
      ((1 / ((phi r : ℝ) + 1)) • ∑ t ∈ Finset.range (phi r + 1), vec t) i) = fun _ ↦ 1 := by
    ext r; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun t _ ↦ (hvec_prob t).2]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [hconst] at htend_s; exact tendsto_nhds_unique htend_s tendsto_const_nhds

/-- Stationary distribution `λ` for `M = φ(a) + φ(b)` obtained via Cesàro averaging. -/
noncomputable def sharpTwoLetterInit (n : ℕ) : Fin n → ℝ :=
  if hn : 2 ≤ n then Classical.choose (exists_sharpTwoLetterStationary hn) else 0

theorem sharpTwoLetterInit_isProbDist {n : ℕ} (hn : 2 ≤ n) :
    ProbabilityTheory.IsProbDist (sharpTwoLetterInit n) := by
  simpa [sharpTwoLetterInit,
    hn] using (Classical.choose_spec (exists_sharpTwoLetterStationary hn)).1

theorem sharpTwoLetterInit_stationary {n : ℕ} (hn : 2 ≤ n) :
    ProbabilityTheory.IsStationaryMeasure (sharpTwoLetterSumMat n) (sharpTwoLetterInit n) := by
  simpa [sharpTwoLetterInit,
    hn] using (Classical.choose_spec (exists_sharpTwoLetterStationary hn)).2

theorem sharpTwoLetterInit_pos {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    0 < sharpTwoLetterInit n i := by
  have hprob := sharpTwoLetterInit_isProbDist hn
  have hstat := sharpTwoLetterInit_stationary hn
  have hM := sharpTwoLetterSumMat_isStochastic hn
  have hstep_pos : ∀ (u v : Fin n), 0 < sharpTwoLetterSumMat n u v →
      0 < sharpTwoLetterInit n u → 0 < sharpTwoLetterInit n v := fun u v hMuv hu ↦ by
    have hv_eq : sharpTwoLetterInit n v =
        ∑ r : Fin n, sharpTwoLetterInit n r * sharpTwoLetterSumMat n r v := (congrFun hstat v).symm
    have hle : sharpTwoLetterInit n u * sharpTwoLetterSumMat n u v ≤ sharpTwoLetterInit n v := by
      rw [hv_eq]
      exact Finset.single_le_sum (fun r _ ↦ mul_nonneg (hprob.1 r) (hM.1 r v)) (Finset.mem_univ u)
    exact lt_of_lt_of_le (mul_pos hu hMuv) hle
  have hsucc_pos : ∀ (r : ℕ) (hr : r + 1 < n),
      0 < sharpTwoLetterInit n ⟨r, by omega⟩ → 0 < sharpTwoLetterInit n ⟨r + 1, hr⟩ :=
    fun r hr hpos ↦ by
      have hs := twoLetterStep_false_apply ⟨r, by omega⟩ hr
      have hpos_e : 0 < sharpTwoLetterTrans n false ⟨r, by omega⟩ ⟨r + 1, hr⟩ := by
        simp [sharpTwoLetterTrans, Matrix.of_apply, hs, sharpTwoLetterKappa_pos]
      refine hstep_pos ⟨r, by omega⟩ ⟨r + 1, hr⟩ (lt_of_lt_of_le hpos_e ?_) hpos
      rw [sharpTwoLetterSumMat, Matrix.sum_apply]
      refine Finset.single_le_sum (f := fun c ↦ sharpTwoLetterTrans n c ⟨r, by omega⟩ ⟨r + 1, hr⟩)
        (fun c _ ↦ ?_) (Finset.mem_univ false)
      dsimp [sharpTwoLetterTrans]
      split_ifs <;> [exact sharpTwoLetterKappa_nonneg n _; exact le_rfl]
  have hlast_zero : 0 < sharpTwoLetterInit n ⟨n - 1, by omega⟩ →
      0 < sharpTwoLetterInit n ⟨0, by omega⟩ := fun hpos ↦ by
    have hpos_e : 0 < sharpTwoLetterTrans n true ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
      simp [sharpTwoLetterTrans, Matrix.of_apply, twoLetterStep_true_last hn,
        sharpTwoLetterKappa_pos]
    refine hstep_pos ⟨n - 1, by omega⟩ ⟨0, by omega⟩ (lt_of_lt_of_le hpos_e ?_) hpos
    rw [sharpTwoLetterSumMat, Matrix.sum_apply]
    refine Finset.single_le_sum
      (f := fun c ↦ sharpTwoLetterTrans n c ⟨n - 1, by omega⟩ ⟨0, by omega⟩)
      (fun c _ ↦ ?_) (Finset.mem_univ true)
    dsimp [sharpTwoLetterTrans]; split_ifs <;> [exact sharpTwoLetterKappa_nonneg n _; exact le_rfl]
  have hreach_ge : ∀ (a : ℕ) (ha : a < n), 0 < sharpTwoLetterInit n ⟨a, ha⟩ →
      ∀ (b : ℕ) (hb : b < n), a ≤ b → 0 < sharpTwoLetterInit n ⟨b, hb⟩ := by
    intro a ha hpa b hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => simpa using hpa
    | succ d ih => exact hsucc_pos (a + d) hb (ih (by omega))
  obtain ⟨i₀, hi₀⟩ := hprob.exists_pos
  have hlast := hreach_ge i₀.1 i₀.2 (by simpa using hi₀) (n - 1) (by omega) (by omega)
  exact hreach_ge 0 (by omega) (hlast_zero hlast) i.1 i.2 (Nat.zero_le _)

/-- Associated `n`-dimensional linear representation `(λ, φ, 1)` of `twoLetterAut n`. -/
@[expose] noncomputable def sharpTwoLetterRep (n : ℕ) :
    TauCeti.LinearRepresentation Bool (Fin n) ℝ where
  init := sharpTwoLetterInit n
  transition := sharpTwoLetterTrans n
  final := fun _ ↦ 1

@[simp] theorem sharpTwoLetterRep_init (n : ℕ) :
    (sharpTwoLetterRep n).init = sharpTwoLetterInit n := rfl

@[simp] theorem sharpTwoLetterRep_transition (n : ℕ) (c : Bool) :
    (sharpTwoLetterRep n).transition c = sharpTwoLetterTrans n c := rfl

@[simp] theorem sharpTwoLetterRep_final (n : ℕ) : (sharpTwoLetterRep n).final = fun _ ↦ 1 := rfl

theorem sharpTwoLetterRep_isStochasticPresentation {n : ℕ} (hn : 2 ≤ n) :
    IsStochasticPresentation (sharpTwoLetterRep n) := by
  refine ⟨⟨(sharpTwoLetterInit_isProbDist hn).1, fun c i j ↦ ?_, fun _ ↦ zero_le_one⟩,
    sharpTwoLetterSumMat_isStochastic hn, sharpTwoLetterInit_isProbDist hn,
    fun _ ↦ rfl, sharpTwoLetterInit_stationary hn⟩
  dsimp [sharpTwoLetterRep, sharpTwoLetterTrans]
  split_ifs <;> [exact sharpTwoLetterKappa_nonneg n i; exact le_rfl]

private lemma sharpTwoLetterRep_evalVec_replicate_false {n : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    ∀ j : Fin n,
      (j.1 < s → (sharpTwoLetterRep n).evalVec (List.replicate s false) j = 0) ∧
      (s ≤ j.1 → 0 < (sharpTwoLetterRep n).evalVec (List.replicate s false) j) := by
  induction s with
  | zero =>
    intro j; rw [List.replicate_zero, TauCeti.LinearRepresentation.evalVec_nil]
    exact ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ sharpTwoLetterInit_pos hn j⟩
  | succ s ih =>
    intro j
    rw [List.replicate_succ', TauCeti.LinearRepresentation.evalVec_append_singleton,
      TauCeti.LinearRepresentation.stepVec_def]
    simp only [Matrix.vecMul, dotProduct, sharpTwoLetterRep_transition, sharpTwoLetterTrans,
      Matrix.of_apply]
    cases hj0 : j.1 with
    | zero =>
      refine ⟨fun _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_, fun h ↦ absurd h (by omega)⟩
      have hne : twoLetterStep n false i ≠ some j := by
        rw [ne_eq, twoLetterStep_false_eq_some_iff]; omega
      simp [hne]
    | succ r =>
      let i₀ : Fin n := ⟨r, by omega⟩
      have hsingle : (∑ i : Fin n, (sharpTwoLetterRep n).evalVec (List.replicate s false) i *
          (if twoLetterStep n false i = some j then sharpTwoLetterKappa n i else 0)) =
          (sharpTwoLetterRep n).evalVec (List.replicate s false) i₀ * sharpTwoLetterKappa n i₀ := by
        rw [Finset.sum_eq_single i₀]
        · have hstep : twoLetterStep n false i₀ = some j := by
            rw [twoLetterStep_false_eq_some_iff]; dsimp [i₀]; omega
          simp [hstep]
        · intro i _ hi
          have hne : twoLetterStep n false i ≠ some j := by
            rw [ne_eq, twoLetterStep_false_eq_some_iff]
            intro h; exact hi (Fin.ext (by dsimp [i₀]; omega))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsingle]
      exact ⟨fun hlt ↦ by rw [(ih i₀).1 (by dsimp [i₀]; omega), zero_mul],
        fun hle ↦ mul_pos ((ih i₀).2 (by dsimp [i₀]; omega)) (sharpTwoLetterKappa_pos n i₀)⟩

private lemma sharpTwoLetterRep_colVec_replicate_false {n : ℕ} (s : ℕ) :
    ∀ i : Fin n,
      (n - s ≤ i.1 → colVec (sharpTwoLetterRep n) (List.replicate s false) i = 0) ∧
      (i.1 < n - s → 0 < colVec (sharpTwoLetterRep n) (List.replicate s false) i) := by
  induction s with
  | zero =>
    intro i; rw [List.replicate_zero, colVec_nil]
    exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ by simp⟩
  | succ s ih =>
    intro i; rw [List.replicate_succ, colVec_cons]
    simp only [Matrix.mulVec, dotProduct, sharpTwoLetterRep_transition, sharpTwoLetterTrans,
      Matrix.of_apply]
    by_cases hi : i.1 + 1 < n
    · let j₀ : Fin n := ⟨i.1 + 1, hi⟩
      have hsingle : (∑ j : Fin n,
          (if twoLetterStep n false i = some j then sharpTwoLetterKappa n i else 0) *
          colVec (sharpTwoLetterRep n) (List.replicate s false) j) =
          sharpTwoLetterKappa n i *
            colVec (sharpTwoLetterRep n) (List.replicate s false) j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp [twoLetterStep_false_apply i hi, j₀]
        · intro j _ hj; simp [twoLetterStep_false_apply i hi, j₀, Ne.symm hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsingle]
      exact ⟨fun hle ↦ by rw [(ih j₀).1 (by dsimp [j₀]; omega), mul_zero],
        fun hlt ↦ mul_pos (sharpTwoLetterKappa_pos n i) ((ih j₀).2 (by dsimp [j₀]; omega))⟩
    · rw [Finset.sum_eq_zero fun j _ ↦ by simp [twoLetterStep_false_none i hi]]
      exact ⟨fun _ ↦ rfl, fun hlt ↦ absurd hlt (by omega)⟩

private lemma span_eq_top_of_tri {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (v : Fin n → (Fin n → ℝ)) (hv_mem : ∀ s, v s ∈ S) (upper : Bool)
    (hv_zero : ∀ s j : Fin n, (if upper then j.1 < s.1 else s.1 < j.1) → v s j = 0)
    (hv_pos : ∀ s : Fin n, 0 < v s s) : S = ⊤ := by
  have hsingle : ∀ k : ℕ, ∀ s : Fin n,
      (if upper then n - 1 - s.1 else s.1) ≤ k → Pi.single s (1 : ℝ) ∈ S := by
    intro k; induction k with
    | zero =>
      intro s hs
      have heq : v s = (v s s) • Pi.single s (1 : ℝ) := by
        ext j; by_cases hjs : j = s
        · subst hjs; simp
        · have hj : if upper then j.1 < s.1 else s.1 < j.1 := by
            have := Fin.val_ne_of_ne hjs; cases upper <;> simp at hs ⊢ <;> omega
          simp [hv_zero s j hj, hjs]
      have heq' : (v s s)⁻¹ • v s = Pi.single s (1 : ℝ) :=
        calc (v s s)⁻¹ • v s = (v s s)⁻¹ • ((v s s) • Pi.single s (1 : ℝ)) :=
              congrArg ((v s s)⁻¹ • ·) heq
          _ = Pi.single s (1 : ℝ) := by
              rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (hv_pos s)), one_smul]
      rw [← heq']; exact S.smul_mem _ (hv_mem s)
    | succ k ih =>
      intro s hs
      let cond := fun (x : Fin n) ↦ if upper then s.1 < x.1 else x.1 < s.1
      let rest : Fin n → ℝ := ∑ j : Fin n, if cond j then (v s j) • Pi.single j (1 : ℝ) else 0
      have hrest_mem : rest ∈ S := Submodule.sum_mem S fun j _ ↦ by
        split_ifs with hlt
        · exact S.smul_mem _ (ih j (by cases upper <;> simp_all [cond] <;> omega))
        · exact S.zero_mem
      have heq : v s - rest = (v s s) • Pi.single s (1 : ℝ) := by
        ext j; simp only [rest, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [show (∑ x : Fin n, (if cond x then v s x • Pi.single x (1 : ℝ) else 0) j) =
            if cond j then v s j else 0 by
          rw [Finset.sum_eq_single j]
          · split_ifs <;> simp
          · intro x _ hx; split_ifs <;> simp [Ne.symm hx]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem]
        by_cases hjs : j = s
        · subst hjs; cases upper <;> simp [cond]
        · have hj : cond j ↔ ¬ (if upper then j.1 < s.1 else s.1 < j.1) := by
            have := Fin.val_ne_of_ne hjs; cases upper <;> simp [cond] <;> omega
          by_cases hcj : cond j
          · simp [hcj, hjs]
          · simp [hcj, hv_zero s j (by by_contra hn0; exact hcj (hj.mpr hn0)), hjs]
      have heq' : (v s s)⁻¹ • (v s - rest) = Pi.single s (1 : ℝ) :=
        calc (v s s)⁻¹ • (v s - rest) = (v s s)⁻¹ • ((v s s) • Pi.single s (1 : ℝ)) :=
              congrArg ((v s s)⁻¹ • ·) heq
          _ = Pi.single s (1 : ℝ) := by
              rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (hv_pos s)), one_smul]
      rw [← heq']; exact S.smul_mem _ (S.sub_mem (hv_mem s) hrest_mem)
  rw [eq_top_iff]; intro x _
  rw [show x = ∑ s : Fin n, x s • Pi.single s (1 : ℝ) by ext j; simp [Pi.single_apply]]
  exact Submodule.sum_mem S fun s _ ↦ S.smul_mem _ (hsingle n s (by cases upper <;> simp ; omega))

/-- For `n ≥ 2`, `sharpTwoLetterRep n` is reduced (minimal of dimension `n`). -/
theorem sharpTwoLetterRep_isReduced {n : ℕ} (hn : 2 ≤ n) :
    IsReducedRep (sharpTwoLetterRep n) := by
  refine ⟨?_, ?_⟩
  · exact span_eq_top_of_tri _
      (fun s ↦ (sharpTwoLetterRep n).evalVec (List.replicate s.1 false))
      (fun s ↦ Submodule.subset_span ⟨List.replicate s.1 false, rfl⟩) true
      (fun s j hj ↦ (sharpTwoLetterRep_evalVec_replicate_false hn s.1 j).1 hj)
      (fun s ↦ (sharpTwoLetterRep_evalVec_replicate_false hn s.1 s).2 le_rfl)
  · exact span_eq_top_of_tri _
      (fun i ↦ colVec (sharpTwoLetterRep n) (List.replicate (n - 1 - i.1) false))
      (fun i ↦ Submodule.subset_span ⟨List.replicate (n - 1 - i.1) false, rfl⟩) false
      (fun i j hj ↦ (sharpTwoLetterRep_colVec_replicate_false (n - 1 - i.1) j).1
        (by have := i.isLt; simp only [Bool.false_eq_true, ↓reduceIte] at hj; omega))
      (fun i ↦ (sharpTwoLetterRep_colVec_replicate_false (n - 1 - i.1) i).2 (by omega))

private lemma matrixWord_sharpTwoLetterRep_eq_zero_of_ne {n : ℕ} (w : List Bool) (i j : Fin n)
    (hne : twoLetterExec n i w ≠ some j) : (sharpTwoLetterRep n).matrixWord w i j = 0 := by
  induction w generalizing i with
  | nil =>
    simp only [TauCeti.LinearRepresentation.matrixWord_nil, Matrix.one_apply]
    split_ifs with hij <;> [exact absurd (by simp [hij]) hne; rfl]
  | cons c w ih =>
    rw [TauCeti.LinearRepresentation.matrixWord_cons, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hstep : twoLetterStep n c i = some r
    · rw [ih r (by intro hr; apply hne; simp [hstep, hr]), mul_zero]
    · simp [sharpTwoLetterRep, sharpTwoLetterTrans, hstep]

private lemma matrixWord_sharpTwoLetterRep_pos_of_eq {n : ℕ} (w : List Bool) (i j : Fin n)
    (heq : twoLetterExec n i w = some j) : 0 < (sharpTwoLetterRep n).matrixWord w i j := by
  induction w generalizing i with
  | nil => simp only [twoLetterExec_nil, Option.some.injEq] at heq; subst heq; simp
  | cons c w ih =>
    simp only [twoLetterExec_cons] at heq
    cases hstep : twoLetterStep n c i with
    | none => simp [hstep] at heq
    | some r =>
      simp only [hstep, Option.bind_some] at heq
      rw [TauCeti.LinearRepresentation.matrixWord_cons, Matrix.mul_apply, Finset.sum_eq_single r]
      · exact mul_pos (by simp [sharpTwoLetterRep, sharpTwoLetterTrans, hstep,
          sharpTwoLetterKappa_pos]) (ih r heq)
      · intro s _ hs; simp [sharpTwoLetterRep, sharpTwoLetterTrans, hstep, Ne.symm hs]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem matrixWord_rank_le_one_iff_subsingleton {n : ℕ} (w : List Bool) :
    ((sharpTwoLetterRep n).matrixWord w).rank ≤ 1 ↔
      ((twoLetterAut n).evalFrom Set.univ w).Subsingleton := by
  constructor
  · intro hrk q₁ hq₁ q₂ hq₂
    rw [mem_evalFrom_univ_twoLetterAut_iff] at hq₁ hq₂
    rcases hq₁ with ⟨p₁, hp₁⟩; rcases hq₂ with ⟨p₂, hp₂⟩
    by_contra hne
    obtain ⟨c, l, hcl⟩ := (rank_le_one_iff_exists_outer ((sharpTwoLetterRep n).matrixWord w)).mp hrk
    have h11 : c p₁ * l q₁ > 0 := by
      simpa [hcl, Matrix.vecMulVec] using matrixWord_sharpTwoLetterRep_pos_of_eq w p₁ q₁ hp₁
    have h22 : c p₂ * l q₂ > 0 := by
      simpa [hcl, Matrix.vecMulVec] using matrixWord_sharpTwoLetterRep_pos_of_eq w p₂ q₂ hp₂
    have h12 : c p₁ * l q₂ = 0 := by
      have hne_exec : twoLetterExec n p₁ w ≠ some q₂ := by
        rw [hp₁]; exact fun h ↦ hne (Option.some.inj h)
      simpa [hcl, Matrix.vecMulVec] using
        matrixWord_sharpTwoLetterRep_eq_zero_of_ne w p₁ q₂ hne_exec
    rcases mul_eq_zero.mp h12 with hc1 | hl2 <;> simp_all
  · intro hsub
    by_cases hne : ∃ q₀ : Fin n, q₀ ∈ (twoLetterAut n).evalFrom Set.univ w
    · rcases hne with ⟨q₀, hq₀⟩
      have houter : (sharpTwoLetterRep n).matrixWord w =
          Matrix.vecMulVec (fun i ↦ (sharpTwoLetterRep n).matrixWord w i q₀)
            (fun j ↦ if j = q₀ then (1 : ℝ) else 0) := by
        ext i j; simp only [Matrix.vecMulVec_apply]
        by_cases hj : j = q₀
        · subst hj; simp
        · simp only [hj, ↓reduceIte, mul_zero]
          exact matrixWord_sharpTwoLetterRep_eq_zero_of_ne w i j fun hsome ↦
            hj (hsub (mem_evalFrom_univ_twoLetterAut_iff.mpr ⟨i, hsome⟩) hq₀)
      rw [houter]; exact Matrix.rank_vecMulVec_le _ _
    · have hzero : (sharpTwoLetterRep n).matrixWord w = 0 := by
        ext i j; exact matrixWord_sharpTwoLetterRep_eq_zero_of_ne w i j fun hsome ↦
          hne ⟨j, mem_evalFrom_univ_twoLetterAut_iff.mpr ⟨i, hsome⟩⟩
      rw [hzero]; simp

private abbrev SharpEdge (n : ℕ) : Type :=
  { e : Fin n × Bool // (twoLetterStep n e.2 e.1).isSome }

private noncomputable def sharpEdgeTarget {n : ℕ} (e : SharpEdge n) : Fin n :=
  Option.get (twoLetterStep n e.1.2 e.1.1) e.2

private lemma sharpEdgeTarget_eq_some {n : ℕ} (e : SharpEdge n) :
    twoLetterStep n e.1.2 e.1.1 = some (sharpEdgeTarget e) := (Option.some_get e.2).symm

private noncomputable def sharpEdgeVec (n : ℕ) (e : SharpEdge n) : ℝ :=
  sharpTwoLetterInit n e.1.1 * sharpTwoLetterKappa n e.1.1

private noncomputable def sharpEdgeMat (n : ℕ) : Matrix (SharpEdge n) (SharpEdge n) ℝ :=
  Matrix.of fun e₁ e₂ ↦
    if twoLetterStep n e₁.1.2 e₁.1.1 = some e₂.1.1 then sharpTwoLetterKappa n e₂.1.1 else 0

private lemma sum_sharpEdge_pred {n : ℕ} (P : Fin n → Bool → Prop) [∀ i b, Decidable (P i b)]
    (g : Fin n → ℝ) :
    (∑ e : SharpEdge n, if P e.1.1 e.1.2 then g e.1.1 else 0) =
      ∑ i : Fin n, ∑ b : Bool,
        if (twoLetterStep n b i).isSome ∧ P i b then g i else 0 := by
  let f : Fin n × Bool → ℝ :=
    fun p ↦ if (twoLetterStep n p.2 p.1).isSome ∧ P p.1 p.2 then g p.1 else 0
  have h1 : (∑ p : Fin n × Bool, f p) =
      ∑ e ∈ Finset.univ.map ⟨fun e : SharpEdge n ↦ e.1, Subtype.val_injective⟩, f e := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      not_exists] at hp
    by_cases hs : (twoLetterStep n p.2 p.1).isSome
    · exact (hp ⟨p, hs⟩ rfl).elim
    · simp [f, hs]
  rw [← Fintype.sum_prod_type']; change _ = ∑ p : Fin n × Bool, f p
  rw [h1, Finset.sum_map]
  exact Finset.sum_congr rfl fun e _ ↦ by simp [f, e.2]

private lemma sum_sharpEdge_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (f : Fin n → ℝ) :
    (∑ e : SharpEdge n, if e.1.1 = i then f i * sharpTwoLetterKappa n i else 0) = f i := by
  rw [show (∑ e : SharpEdge n, if e.1.1 = i then f i * sharpTwoLetterKappa n i else 0) =
      ∑ e : SharpEdge n, if e.1.1 = i then f e.1.1 * sharpTwoLetterKappa n e.1.1 else 0 from
    Finset.sum_congr rfl fun e _ ↦ by split_ifs with h <;> simp [h]]
  rw [sum_sharpEdge_pred (fun j _ ↦ j = i) (fun j ↦ f j * sharpTwoLetterKappa n j),
    Finset.sum_eq_single i]
  · simp only [and_true, Fintype.sum_bool]
    have hdisj := twoLetterStep_exists_isSome hn i
    dsimp only [sharpTwoLetterKappa]
    rcases Bool.eq_false_or_eq_true (twoLetterStep n false i).isSome with hf | hf <;>
      rcases Bool.eq_false_or_eq_true (twoLetterStep n true i).isSome with ht | ht <;>
      simp_all; ring
  · intro j _ hj; simp [hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sharpEdge_isMarkovPair {n : ℕ} (hn : 2 ≤ n) :
    IsMarkovPair (sharpEdgeVec n) (sharpEdgeMat n) := by
  let _ : DecidableEq (SharpEdge n) := inferInstance
  have hprob := sharpTwoLetterInit_isProbDist hn
  have hstat := sharpTwoLetterInit_stationary hn
  refine ⟨⟨⟨fun e ↦ mul_nonneg (hprob.1 _) (sharpTwoLetterKappa_nonneg n _), ?_⟩,
    ⟨fun e₁ e₂ ↦ ?_, fun e₁ ↦ ?_⟩, ?_⟩, ?_⟩
  · rw [show ∑ e : SharpEdge n, sharpEdgeVec n e =
        ∑ i : Fin n, ∑ e : SharpEdge n,
          if e.1.1 = i then sharpTwoLetterInit n i * sharpTwoLetterKappa n i else 0 by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_eq_single e.1.1]
      · simp [sharpEdgeVec]
      · intro i _ hi; simp [Ne.symm hi]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem]
    simp_rw [sum_sharpEdge_eq hn _ (sharpTwoLetterInit n)]; exact hprob.2
  · dsimp [sharpEdgeMat]; split_ifs <;> [exact sharpTwoLetterKappa_nonneg n _; exact le_rfl]
  · set tgt := sharpEdgeTarget e₁
    have htgt := sharpEdgeTarget_eq_some e₁
    rw [show (∑ e₂ : SharpEdge n, sharpEdgeMat n e₁ e₂) =
        ∑ e₂ : SharpEdge n,
          if e₂.1.1 = tgt then (1 : ℝ) * sharpTwoLetterKappa n tgt else 0 from
      Finset.sum_congr rfl fun e₂ _ ↦ by
        simp only [sharpEdgeMat, Matrix.of_apply, htgt, Option.some.injEq, one_mul, tgt]
        by_cases h : e₂.1.1 = sharpEdgeTarget e₁ <;> simp [h, eq_comm]]
    exact sum_sharpEdge_eq hn tgt (fun _ ↦ 1)
  · ext e₂
    simp only [Matrix.vecMul, dotProduct, sharpEdgeVec, sharpEdgeMat, Matrix.of_apply]
    rw [show (∑ e₁ : SharpEdge n, sharpTwoLetterInit n e₁.1.1 * sharpTwoLetterKappa n e₁.1.1 *
        (if twoLetterStep n e₁.1.2 e₁.1.1 = some e₂.1.1
         then sharpTwoLetterKappa n e₂.1.1 else 0)) =
        (∑ e₁ : SharpEdge n,
          if twoLetterStep n e₁.1.2 e₁.1.1 = some e₂.1.1
          then sharpTwoLetterInit n e₁.1.1 * sharpTwoLetterKappa n e₁.1.1 else 0) *
          sharpTwoLetterKappa n e₂.1.1 by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e₁ _ ↦ by split_ifs <;> ring]
    have hsum_trans : (∑ e₁ : SharpEdge n,
        if twoLetterStep n e₁.1.2 e₁.1.1 = some e₂.1.1
        then sharpTwoLetterInit n e₁.1.1 * sharpTwoLetterKappa n e₁.1.1 else 0) =
        ∑ i : Fin n, sharpTwoLetterInit n i * sharpTwoLetterSumMat n i e₂.1.1 := by
      rw [sum_sharpEdge_pred (fun i b ↦ twoLetterStep n b i = some e₂.1.1)
        (fun i ↦ sharpTwoLetterInit n i * sharpTwoLetterKappa n i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [sharpTwoLetterSumMat, Matrix.sum_apply, Fintype.sum_bool, sharpTwoLetterTrans,
        Matrix.of_apply, mul_add]
      congr 1
      · by_cases ht : twoLetterStep n true i = some e₂.1.1 <;> simp [ht]
      · by_cases hf : twoLetterStep n false i = some e₂.1.1 <;> simp [hf]
    rw [hsum_trans, ← congrFun hstat e₂.1.1]; rfl
  · refine ⟨fun e₁ e₂ ↦ by
        dsimp [sharpEdgeMat]; split_ifs <;> [exact sharpTwoLetterKappa_nonneg n _; exact le_rfl],
          ?_⟩
    let _ : Quiver (SharpEdge n) := Matrix.toQuiver (sharpEdgeMat n)
    have hedge : ∀ e₁ e₂ : SharpEdge n,
        sharpEdgeTarget e₁ = e₂.1.1 → Nonempty (e₁ ⟶ e₂) := fun e₁ e₂ h ↦
      ⟨PLift.up (by
        simp only [sharpEdgeMat, Matrix.of_apply, sharpEdgeTarget_eq_some, h, ↓reduceIte]
        exact sharpTwoLetterKappa_pos n _)⟩
    have walkFalse : ∀ (d a : ℕ) (ha : a + d < n) (e_s : SharpEdge n),
        (sharpEdgeTarget e_s).1 = a → ∀ (e_t : SharpEdge n), e_t.1.1.1 = a + d →
        ∃ p : Quiver.Path e_s e_t, 0 < p.length := fun d ↦ by
      induction d with
      | zero =>
        intro a ha e_s hs e_t ht
        obtain ⟨edge⟩ := hedge e_s e_t (Fin.ext (by omega))
        exact ⟨Quiver.Path.nil.cons edge, by simp⟩
      | succ d ih =>
        intro a ha e_s hs e_t ht
        let e_mid : SharpEdge n :=
          ⟨(⟨a, by omega⟩, false),
            twoLetterStep_false_isSome_of_lt ⟨a, by omega⟩ (by dsimp; omega)⟩
        obtain ⟨edge1⟩ := hedge e_s e_mid (Fin.ext (by simp [e_mid, hs]))
        have htgt_mid : (sharpEdgeTarget e_mid).1 = a + 1 := by
          have h := sharpEdgeTarget_eq_some e_mid
          dsimp only [e_mid] at h
          rw [twoLetterStep_false_apply ⟨a, by omega⟩ (by dsimp; omega), Option.some.injEq] at h
          exact congrArg Fin.val h.symm
        obtain ⟨p, hp⟩ := ih (a + 1) (by omega) e_mid htgt_mid e_t (by omega)
        exact ⟨Quiver.Path.comp (Quiver.Path.nil.cons edge1) p, by simp [hp]⟩
    intro e₁ e₂
    let j₁ := sharpEdgeTarget e₁
    by_cases hj : j₁.1 ≤ e₂.1.1.1
    · exact walkFalse (e₂.1.1.1 - j₁.1) j₁.1 (by omega) e₁ rfl e₂ (by omega)
    · let e_last : SharpEdge n :=
        ⟨(⟨n - 1, by omega⟩, true), by simp [twoLetterStep_true_last hn]⟩
      obtain ⟨p₁, hp₁⟩ :=
        walkFalse (n - 1 - j₁.1) j₁.1 (by omega) e₁ rfl e_last (by simp [e_last]; omega)
      have htgt_last : (sharpEdgeTarget e_last).1 = 0 := by
        have := sharpEdgeTarget_eq_some e_last
        simp [e_last, twoLetterStep_true_last hn] at this
        exact congrArg Fin.val this.symm
      obtain ⟨p₂, hp₂⟩ := walkFalse e₂.1.1.1 0 (by omega) e_last htgt_last e₂ (by omega)
      exact ⟨p₁.comp p₂, by simp [hp₁, hp₂]⟩

private lemma sharpEdge_eval_cons_eq {n : ℕ} (a : Bool) (w : List Bool) :
    ∀ v₀ : Fin n → ℝ,
      dotProduct (Matrix.vecMul v₀ ((sharpTwoLetterRep n).matrixWord (a :: w)))
          (sharpTwoLetterRep n).final =
        ∑ u : Fin (a :: w).length → SharpEdge n,
          if List.ofFn (fun i ↦ (u i).1.2) = a :: w
          then markovWordFun (fun e ↦ v₀ e.1.1 * sharpTwoLetterKappa n e.1.1)
            (sharpEdgeMat n) (List.ofFn u)
          else 0 := by
  induction w generalizing a with
  | nil =>
    intro v₀
    simp only [List.length_singleton, TauCeti.LinearRepresentation.matrixWord_singleton,
      sharpTwoLetterRep_final, dotProduct, Matrix.vecMul, mul_one, sharpTwoLetterRep_transition,
      sharpTwoLetterTrans, Matrix.of_apply]
    let g : SharpEdge n → (Fin 1 → SharpEdge n) := fun e _ ↦ e
    have hg : Function.Bijective g :=
      ⟨fun _ _ h ↦ congrFun h 0, fun u ↦ ⟨u 0, funext fun i ↦ by fin_cases i; rfl⟩⟩
    rw [← Fintype.sum_bijective g hg _ _ (fun _ ↦ rfl)]
    have hsplit : (∑ j : Fin n, ∑ i : Fin n,
        v₀ i * (if twoLetterStep n a i = some j then sharpTwoLetterKappa n i else 0)) =
        ∑ e : SharpEdge n, if e.1.2 = a then v₀ e.1.1 * sharpTwoLetterKappa n e.1.1 else 0 := by
      rw [sum_sharpEdge_pred (fun _ b ↦ b = a) (fun i ↦ v₀ i * sharpTwoLetterKappa n i),
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fintype.sum_bool]
      cases ha : twoLetterStep n a i with
      | none => cases a <;> simp [ha]
      | some j₀ =>
        rw [Finset.sum_eq_single j₀]
        · cases a <;> simp [ha]
        · intro j _ hj; simp [Ne.symm hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsplit]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hl : List.ofFn (g e) = [e] := List.ext_getElem (by simp) fun i _ _ ↦ by simp [g]
    have hm : List.ofFn (fun i : Fin 1 ↦ (g e i).1.2) = [e.1.2] := by
      simp [List.ofFn_succ, List.ofFn_zero, g]
    rw [hl, hm, markovWordFun_cons, markovTransitionProd_nil, mul_one]; simp [eq_comm]
  | cons b w ih =>
    intro v₀
    rw [show Matrix.vecMul v₀ ((sharpTwoLetterRep n).matrixWord (a :: b :: w)) =
        Matrix.vecMul (Matrix.vecMul v₀ (sharpTwoLetterTrans n a))
          ((sharpTwoLetterRep n).matrixWord (b :: w)) by
      rw [TauCeti.LinearRepresentation.matrixWord_cons, ← Matrix.vecMul_vecMul]; rfl,
      ih b (Matrix.vecMul v₀ (sharpTwoLetterTrans n a))]
    symm
    let F : (Fin ((b :: w).length + 1) → SharpEdge n) → ℝ := fun u ↦
      if List.ofFn (fun i ↦ (u i).1.2) = a :: b :: w
      then markovWordFun (fun e ↦ v₀ e.1.1 * sharpTwoLetterKappa n e.1.1)
        (sharpEdgeMat n) (List.ofFn u)
      else 0
    change (∑ u : Fin ((b :: w).length + 1) → SharpEdge n, F u) = _
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin ((b :: w).length + 1) ↦ SharpEdge n)
      (fun p ↦ F (Fin.cons p.1 p.2)) F (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    let tail : List (SharpEdge n) := List.ofFn (fun i : Fin w.length ↦ u i.succ)
    have hof_u : List.ofFn u = u 0 :: tail := List.ofFn_succ
    have hsplit_u : ∀ e₀ : SharpEdge n,
        markovWordFun (fun e ↦ v₀ e.1.1 * sharpTwoLetterKappa n e.1.1)
          (sharpEdgeMat n) (List.ofFn (Fin.cons e₀ u)) =
        (if twoLetterStep n e₀.1.2 e₀.1.1 = some (u 0).1.1
         then v₀ e₀.1.1 * sharpTwoLetterKappa n e₀.1.1 else 0) *
          (sharpTwoLetterKappa n (u 0).1.1 *
            markovTransitionProd (sharpEdgeMat n) (u 0) tail) := fun e₀ ↦ by
      rw [List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hof_u, markovWordFun_cons, markovTransitionProd_cons, sharpEdgeMat, Matrix.of_apply]
      split_ifs <;> ring
    by_cases hu : List.ofFn (fun i ↦ (u i).1.2) = b :: w
    · have hpull : (∑ e₀ : SharpEdge n, F (Fin.cons e₀ u)) =
          (∑ e₀ : SharpEdge n,
            if e₀.1.2 = a ∧ twoLetterStep n e₀.1.2 e₀.1.1 = some (u 0).1.1
            then v₀ e₀.1.1 * sharpTwoLetterKappa n e₀.1.1 else 0) *
            (sharpTwoLetterKappa n (u 0).1.1 *
              markovTransitionProd (sharpEdgeMat n) (u 0) tail) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
        dsimp only [F]; rw [List.ofFn_succ, hsplit_u e₀]
        simp only [Fin.cons_zero, Fin.cons_succ, List.cons.injEq, hu, and_true]
        by_cases ha : e₀.1.2 = a <;> simp [ha]
      have hvec : (∑ e₀ : SharpEdge n,
          if e₀.1.2 = a ∧ twoLetterStep n e₀.1.2 e₀.1.1 = some (u 0).1.1
          then v₀ e₀.1.1 * sharpTwoLetterKappa n e₀.1.1 else 0) =
          Matrix.vecMul v₀ (sharpTwoLetterTrans n a) (u 0).1.1 := by
        rw [sum_sharpEdge_pred (fun i c ↦ c = a ∧ twoLetterStep n c i = some (u 0).1.1)
          (fun i ↦ v₀ i * sharpTwoLetterKappa n i)]
        simp only [Matrix.vecMul, dotProduct, sharpTwoLetterTrans, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases a <;> simp <;> split_ifs <;> simp_all
      rw [hpull, hvec, ite_eq_left_iff.mpr fun h ↦ absurd hu h, hof_u, markovWordFun_cons]; ring
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero fun e₀ _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      rw [List.ofFn_succ] at h; exact absurd (List.cons.inj h).2 hu

private lemma sharpEdge_eval_eq {n : ℕ} (hn : 2 ≤ n) (w : List Bool) :
    (sharpTwoLetterRep n).eval w =
      ∑ u : Fin w.length → SharpEdge n,
        if List.ofFn (fun i ↦ (u i).1.2) = w
        then markovWordFun (sharpEdgeVec n) (sharpEdgeMat n) (List.ofFn u)
        else 0 := by
  cases w with
  | nil =>
    rw [TauCeti.LinearRepresentation.eval_nil]
    have : IsEmpty (Fin ([] : List Bool).length) := ⟨fun i ↦ Nat.not_lt_zero i.1 i.2⟩
    have : Unique (Fin ([] : List Bool).length → SharpEdge n) := Pi.uniqueOfIsEmpty _
    conv_rhs => rw [Fintype.sum_unique]
    simp only [sharpTwoLetterRep_init, sharpTwoLetterRep_final, dotProduct, mul_one,
      List.ofFn_zero, ↓reduceIte, markovWordFun_nil]
    exact (sharpTwoLetterInit_isProbDist hn).2
  | cons a w' =>
    rw [(sharpTwoLetterRep n).eval_eq_dotProduct_matrixWord]
    exact sharpEdge_eval_cons_eq a w' (sharpTwoLetterRep n).init

private lemma sharpTwoLetter_sofic_realization {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Y : Subshift Bool ℤ) (μ : Measure Y),
      IsSoficMeasure Y μ ∧
      (∀ w : List Bool, (sharpTwoLetterRep n).eval w = wordMeasure μ w) ∧
      (∀ w ∈ subshiftLang Y, 0 < wordMeasure μ w) ∧
      (∀ u₁ ∈ subshiftLang Y, ∀ u₂ ∈ subshiftLang Y,
        ∃ z : List Bool, u₁ ++ z ++ u₂ ∈ subshiftLang Y) := by
  have hp := sharpEdge_isMarkovPair hn
  let _ : Inhabited (SharpEdge n) :=
    ⟨⟨(⟨0, by omega⟩, false), twoLetterStep_false_isSome_of_lt ⟨0, by omega⟩ (by dsimp; omega)⟩⟩
  let X : Subshift (SharpEdge n) ℤ := markovSubshift (sharpEdgeMat n)
  obtain ⟨μX, hμX_inv, hμX_word⟩ := exists_markovMeasure hp.toIsMarkovPairUnrestricted X le_rfl
  have hμX_markov : IsOneStepMarkovMeasure X μX :=
    ⟨hμX_inv, sharpEdgeVec n, sharpEdgeMat n, hp, le_rfl, hμX_word⟩
  let lbl : SharpEdge n → Bool := fun e ↦ e.1.2
  let Φ : X → (ℤ → Bool) := fun x ↦ oneBlockCode lbl x.1
  have hΦ_cont : Continuous Φ :=
    (continuous_oneBlockCode_of_discrete lbl).comp continuous_subtype_val
  have hΦ_equiv : IsShiftEquivariant X Φ := fun k x ↦ oneBlockCode_shift lbl k x.1
  let Y : Subshift Bool ℤ := X.imageOfMorphism Φ hΦ_cont hΦ_equiv
  let ϕ : X → Y := Set.rangeFactorization Φ
  have hϕ_fac : X.IsFactorMap Y ϕ := X.isFactorMap_rangeFactorization Φ hΦ_cont hΦ_equiv
  obtain ⟨hpos, hirr⟩ := factor_of_markovSubshift_irreducible_fullSupport hp hμX_inv hμX_word lbl
  refine ⟨Y, μX.map ϕ,
    ⟨SharpEdge n, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, X, μX, ϕ, isOfFiniteType_markovSubshift (sharpEdgeMat n), hμX_markov,
      hϕ_fac, rfl⟩,
    fun w ↦ ?_, hpos, hirr⟩
  rw [sharpEdge_eval_eq hn w, wordMeasure_map_oneBlock hμX_inv lbl hϕ_fac.1.1 (fun _ _ ↦ rfl) w]
  exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> [exact (hμX_word (List.ofFn u)).symm; rfl]

/-- `sharpTwoLetterRep n` realizes an irreducible invariant sofic measure `μ` on a sofic subshift
`Y` (and `μ_top` on `⊤`) that is genuinely `ℓ`-step Markov (`IsKStepMarkovMeasure Y μ ℓ`) for all
`ℓ ≥ n.choose 2` (in particular at `ℓ = n.choose 2`), and any Markov order `ℓ ≥ 1` satisfies the
quadratic lower bound. -/
theorem sharpTwoLetterRep_exists_sofic_markov {n : ℕ} (hn : 3 ≤ n) :
    ∃ (Y : Subshift Bool ℤ) (μ : Measure Y) (μ_top : Measure (⊤ : Subshift Bool ℤ)),
      IsSoficMeasure Y μ ∧
      IsSoficMeasureUnrestricted (⊤ : Subshift Bool ℤ) μ_top ∧
      (∀ w : List Bool, (sharpTwoLetterRep n).eval w = wordMeasure μ w) ∧
      (∀ w : List Bool, (sharpTwoLetterRep n).eval w = wordMeasure μ_top w) ∧
      IsKStepMarkovMeasure Y μ (n.choose 2) ∧
      (∀ ℓ : ℕ, n.choose 2 ≤ ℓ → IsKStepMarkovMeasure Y μ ℓ) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → IsKStepMarkovMeasureUnrestricted Y μ ℓ →
        (n / 2 - 1) * (twoLetterMid n - 5) ≤ ℓ ∧
        ((n : ℝ) - 3) * ((n : ℝ) - 13) / 4 ≤ (ℓ : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨Y, μ, hμ_sofic, hμ_word, hμ_pos, hY_irr⟩ := sharpTwoLetter_sofic_realization hn2
  let μ_top : Measure (⊤ : Subshift Bool ℤ) := μ.map (Set.inclusion (le_top : Y ≤ ⊤))
  have hμ_top_inv : IsShiftInvariantMeasure ⊤ μ_top :=
    isShiftInvariantMeasure_map (isShiftInvariantMeasure_of_isSoficMorphismMeasure
      hμ_sofic.toUnrestricted.toMorphism) (continuous_inclusion le_top) fun _ ↦ rfl
  have hμ_top_word : ∀ w : List Bool, (sharpTwoLetterRep n).eval w = wordMeasure μ_top w :=
    fun w ↦ (hμ_word w).trans (wordMeasure_map_inclusion_top w).symm
  have hμ_top_sofic : IsSoficMeasureUnrestricted ⊤ μ_top :=
    theoremHP_converse_sofic Subshift.isSofic_top hμ_top_inv (sharpTwoLetterRep n)
      (sharpTwoLetterRep_isStochasticPresentation hn2).1 hμ_top_word
  have hred := sharpTwoLetterRep_isReduced hn2
  have hrank_long : ∀ w : List Bool, w.length = 8 * n * n + n + 1 →
      ((sharpTwoLetterRep n).matrixWord w).rank ≤ 1 := fun w hw ↦
    (matrixWord_rank_le_one_iff_subsingleton w).mpr (twoLetterAut_pair_no_long_path hn2 w hw.ge)
  have hrank_ge : ∀ w : List Bool, n.choose 2 ≤ w.length →
      ((sharpTwoLetterRep n).matrixWord w).rank ≤ 1 :=
    theoremNew2_rank (sharpTwoLetterRep n) ⟨8 * n * n + n + 1, hrank_long⟩
  have hmarkov_ge : ∀ ℓ : ℕ, n.choose 2 ≤ ℓ → IsKStepMarkovMeasure Y μ ℓ := fun ℓ hℓ ↦ by
    have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (Nat.choose_pos hn2) hℓ
    have hℓ_unres : IsKStepMarkovMeasureUnrestricted Y μ ℓ :=
      (theoremHolland hμ_sofic.toUnrestricted.toMorphism (by omega)
        (sharpTwoLetterRep n) hred hμ_word hℓ_pos).mpr fun w hw ↦ hrank_ge w (hw ▸ hℓ)
    exact isKStepMarkovMeasure_of_unrestricted_of_irreducible hℓ_unres hμ_pos hY_irr
  refine ⟨Y, μ, μ_top, hμ_sofic, hμ_top_sofic, hμ_word, hμ_top_word,
    hmarkov_ge (n.choose 2) le_rfl, hmarkov_ge, fun ℓ hℓ hm ↦ ?_⟩
  have hrank := (theoremHolland hμ_sofic.toUnrestricted.toMorphism (by omega)
    (sharpTwoLetterRep n) hred hμ_word hℓ).mp hm
  exact twoLetterAut_nonSync_bound hn ℓ fun w hw ↦
    (matrixWord_rank_le_one_iff_subsingleton w).mp (hrank w hw)

end LinearRepRealization

/-! ### 2. Worked Example `figureSharp2` (`n = 17`, `soficMeasures.tex:986-1017`) -/

section FigureSharp2

/-- **Figure `figureSharp2` (`n = 17`, `soficMeasures.tex:986-1017`)**: `sharpTwoLetterRep 17` is a
`17`-dimensional reduced stochastic representation realizing an irreducible invariant sofic measure
`μ` on a sofic subshift `Y` which is genuinely `36`-step Markov (`IsKStepMarkovMeasure Y μ 36`)
and is NOT `35`-step Markov (`¬ IsKStepMarkovMeasureUnrestricted Y μ 35`). -/
theorem example_figureSharp2_n17 :
    IsStochasticPresentation (sharpTwoLetterRep 17) ∧
    IsReducedRep (sharpTwoLetterRep 17) ∧
    ∃ (Y : Subshift Bool ℤ) (μ : Measure Y),
      IsSoficMeasure Y μ ∧
      (∀ w : List Bool, (sharpTwoLetterRep 17).eval w = wordMeasure μ w) ∧
      IsKStepMarkovMeasure Y μ 36 ∧
      ¬ IsKStepMarkovMeasureUnrestricted Y μ 35 := by
  have hst := sharpTwoLetterRep_isStochasticPresentation (n := 17) (by omega)
  have hred := sharpTwoLetterRep_isReduced (n := 17) (by omega)
  obtain ⟨Y, μ, hμ_sofic, hμ_word, hμ_pos, hY_irr⟩ :=
    sharpTwoLetter_sofic_realization (n := 17) (by omega)
  have h36_unres : IsKStepMarkovMeasureUnrestricted Y μ 36 :=
    (theoremHolland hμ_sofic.toUnrestricted.toMorphism (by omega)
      (sharpTwoLetterRep 17) hred hμ_word (by omega)).mpr fun w hw ↦
      (matrixWord_rank_le_one_iff_subsingleton w).mpr (twoLetterAut_17_sync_36 w hw.ge)
  have h36 : IsKStepMarkovMeasure Y μ 36 :=
    isKStepMarkovMeasure_of_unrestricted_of_irreducible h36_unres hμ_pos hY_irr
  have hnot35 : ¬ IsKStepMarkovMeasureUnrestricted Y μ 35 := by
    intro h35
    have hrank := (theoremHolland hμ_sofic.toUnrestricted.toMorphism (by omega)
      (sharpTwoLetterRep 17) hred hμ_word (by omega)).mp h35
    obtain ⟨hlen, hex0, hex14⟩ := twoLetter17NonSyncWord_witness
    have hsub := (matrixWord_rank_le_one_iff_subsingleton twoLetter17NonSyncWord).mp
      (hrank twoLetter17NonSyncWord hlen)
    have heq := congrArg Fin.val (hsub
      (mem_evalFrom_univ_twoLetterAut_iff.mpr ⟨⟨0, by omega⟩, hex0⟩)
      (mem_evalFrom_univ_twoLetterAut_iff.mpr ⟨⟨14, by omega⟩, hex14⟩))
    dsimp at heq; omega
  exact ⟨hst, hred, Y, μ, hμ_sofic, hμ_word, h36, hnot35⟩

end FigureSharp2

end Papers.arxiv_2604_11212
