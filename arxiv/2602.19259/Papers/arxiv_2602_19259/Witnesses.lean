module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Hashemian, "Quantum Sketches,
   Hashing, and Approximate Nearest Neighbors", arXiv:2602.19259,
   https://arxiv.org/abs/2602.19259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19259.Defs
public import Papers.arxiv_2602_19259.Nayak
public import Papers.arxiv_2602_19259.LowerBound
public import Papers.arxiv_2602_19259.Capacity
public import Papers.arxiv_2602_19259.CandidateSearch
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Non-Vacuity Witnesses

This module constructs concrete, non-degenerate witnesses inhabiting the joint hypotheses of
every main definition and theorem in `Papers.arxiv_2602_19259`:

* `Papers.arxiv_2602_19259.witness_wiesner_two_to_one_qrac`: the genuinely quantum
  `(2, 1, (2 + √2) / 4)`-QRAC encoding `n = 2` bits into `m = 1` qubit with worst-case decoding
  probability `(2 + √2) / 4 > 1 / 2`.
* `Papers.arxiv_2602_19259.witness_ann_sketch_hypotheses`: joint inhabitation of Lemma 1,
  Lemma 2, and Theorem 2 at `n = 2`, `m_code = 64`, `c = 1`, `p = 3 / 4`, `m = 2`.
* `Papers.arxiv_2602_19259.witness_vc_shattering_hypotheses`: joint inhabitation of
  Proposition 1 on a 2-point shattered query set in `HammingCube 2` with `r = 0`, `p = 3 / 4`,
  `m = 2`.
* `Papers.arxiv_2602_19259.witness_candidate_search_hypotheses`: joint inhabitation of
  Theorems 3 and 4 on `M = 16`, `t = 2`, `α = 1 / 2` using Grover's algorithm.
-/

public section

namespace Papers.arxiv_2602_19259

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.MachineLearning.PACLearning
open scoped ComplexOrder

private theorem povm_map_densityProb_w {A B ι : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] (M : POVM A ι) (f : A → B) (ρ : Matrix ι ι ℂ) (b : B) :
    (M.map f).densityProb ρ b = ∑ a with f a = b, M.densityProb ρ a := by
  simp only [POVM.densityProb, POVM.map_effect, Finset.sum_mul, trace_sum, Complex.re_sum]

private def basisDensity (m : ℕ) (x : QubitSpace m) :
    Matrix (QubitSpace m) (QubitSpace m) ℂ :=
  diagonal fun y ↦ if y = x then (1 : ℂ) else 0

private theorem isDensityMatrix_basisDensity (m : ℕ) (x : QubitSpace m) :
    IsDensityMatrix (basisDensity m x) := by
  refine ⟨?_, ?_⟩
  · rw [basisDensity, posSemidef_diagonal_iff]
    intro y
    split_ifs <;> simp
  · rw [basisDensity, Matrix.trace_diagonal, Finset.sum_ite_eq']
    simp

private theorem densityProb_basis_basisDensity (m : ℕ) (x y : QubitSpace m) :
    POVM.basis.densityProb (basisDensity m x) y = if y = x then 1 else 0 := by
  rw [POVM.densityProb_basis, basisDensity, Matrix.diagonal_apply_eq]
  split_ifs <;> simp

/-- **Non-vacuity witness for Theorem 1 (`thm:nayak`)**: the genuinely quantum `(2, 1, p)`-QRAC
(Wiesner / Ambainis–Nayak–Ta-Shma–Vazirani) encoding `n = 2` classical bits into `m = 1` qubit
with worst-case recovery probability `p = (2 + √2) / 4 > 1 / 2`. -/
theorem witness_wiesner_two_to_one_qrac :
    ∃ (p : ℝ), (1 / 2 : ℝ) < p ∧ Nonempty (QRAC 2 1 p) := by
  let c : ℝ := Real.cos (Real.pi / 8)
  let s : ℝ := Real.sin (Real.pi / 8)
  let p : ℝ := (2 + Real.sqrt 2) / 4
  have hp_gt : (1 / 2 : ℝ) < p := by
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    dsimp only [p]
    linarith
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.pi / 8)
  have htwo_cs : 2 * c * s = Real.sqrt 2 / 2 := by
    have h := Real.sin_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
    linarith
  have hcos_two : c ^ 2 - s ^ 2 = Real.sqrt 2 / 2 := by
    have h := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h
    linarith
  have hc_sq : c ^ 2 = p := by dsimp only [p]; linarith
  have hplus_sq : ((c + s) / Real.sqrt 2) ^ 2 = p := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    dsimp only [p]
    nlinarith
  let ketVec (a b : ℝ) : EuclideanSpace ℂ (QubitSpace 1) :=
    WithLp.toLp 2 fun q ↦ if q 0 = false then (a : ℂ) else (b : ℂ)
  have hnorm_ketVec (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : ‖ketVec a b‖ = 1 := by
    have hsq : ‖ketVec a b‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      let e : QubitSpace 1 ≃ Bool :=
        { toFun := fun q ↦ q 0
          invFun := fun b _ ↦ b
          left_inv := fun q ↦ funext fun i ↦ by fin_cases i; rfl
          right_inv := fun _ ↦ rfl }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_bool]
      simp [ketVec, e]
      linarith
    nlinarith [norm_nonneg (ketVec a b)]
  let psi (x : Fin 2 → Bool) : EuclideanSpace ℂ (QubitSpace 1) :=
    match x 0, x 1 with
    | false, false => ketVec c s
    | false, true => ketVec c (-s)
    | true, false => ketVec s c
    | true, true => ketVec (-s) c
  have hnorm_psi (x : Fin 2 → Bool) : ‖psi x‖ = 1 := by
    dsimp only [psi]
    cases x 0 <;> cases x 1 <;> apply hnorm_ketVec <;> nlinarith
  -- Measurement `M0` in computational basis `{|0⟩, |1⟩}`, `M1` in Hadamard basis `{|+⟩, |-⟩}`.
  let M0 : POVM Bool (QubitSpace 1) := POVM.basis.map (fun q : QubitSpace 1 ↦ q 0)
  let r2 : ℝ := (Real.sqrt 2)⁻¹
  let H : Matrix (QubitSpace 1) (QubitSpace 1) ℂ :=
    Matrix.of fun q₁ q₂ ↦
      if q₁ 0 = true ∧ q₂ 0 = true then ((-r2 : ℝ) : ℂ) else ((r2 : ℝ) : ℂ)
  have hH_unitary : H ∈ unitaryGroup (QubitSpace 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext q₁ q₂
    have hr2 : (r2 : ℂ) * (r2 : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul]
      have h : r2 * r2 = 2⁻¹ := by
        dsimp only [r2]
        rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
      rw [h]; norm_num
    let e : QubitSpace 1 ≃ Bool :=
      { toFun := fun q ↦ q 0
        invFun := fun b _ ↦ b
        left_inv := fun q ↦ funext fun i ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    have hq_eq : q₁ = q₂ ↔ q₁ 0 = q₂ 0 :=
      ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, hq_eq]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_bool]
    cases h1 : q₁ 0 <;> cases h2 : q₂ 0 <;>
      simp [H, e, h1, h2] <;> linear_combination (2 : ℂ) * hr2
  let M1 : POVM Bool (QubitSpace 1) := M0.comap H hH_unitary
  have hM0_prob (a b : ℝ) (bit : Bool) :
      M0.densityProb (pureState (ketVec a b)) bit = if bit = false then a ^ 2 else b ^ 2 := by
    rw [POVM.densityProb_pureState, show M0 = POVM.basis.map (fun q : QubitSpace 1 ↦ q 0) from rfl,
      ← POVM.densityProb_pureState, povm_map_densityProb_w]
    let q0 : QubitSpace 1 := fun _ ↦ bit
    rw [Finset.sum_eq_single q0]
    · rw [POVM.densityProb_pureState, POVM.prob_basis]
      simp only [ketVec, q0]
      cases bit <;> simp
    · intro q hq hne
      exfalso
      have hq' := (Finset.mem_filter.mp hq).2
      apply hne
      ext i
      fin_cases i
      exact hq'
    · intro h
      exfalso
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ q0, rfl⟩)
  have hH_vec (a b : ℝ) :
      WithLp.toLp 2 (H *ᵥ (ketVec a b).ofLp) =
        ketVec ((a + b) / Real.sqrt 2) ((a - b) / Real.sqrt 2) := by
    ext q
    let e : QubitSpace 1 ≃ Bool :=
      { toFun := fun q ↦ q 0
        invFun := fun b _ ↦ b
        left_inv := fun q ↦ funext fun i ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    simp only [Matrix.mulVec, dotProduct, ketVec]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_bool]
    cases hq : q 0 <;> simp [H, e, hq, r2, div_eq_mul_inv] <;> ring
  have hM1_prob (a b : ℝ) (bit : Bool) :
      M1.densityProb (pureState (ketVec a b)) bit =
        if bit = false then ((a + b) / Real.sqrt 2) ^ 2 else ((a - b) / Real.sqrt 2) ^ 2 := by
    rw [POVM.densityProb_pureState, show M1 = M0.comap H hH_unitary from rfl,
      POVM.prob_comap, hH_vec, ← POVM.densityProb_pureState, hM0_prob]
  refine ⟨p, hp_gt, ⟨{
    encode := fun x ↦ pureState (psi x)
    isDensityMatrix_encode := fun x ↦ isDensityMatrix_pureState (hnorm_psi x)
    decode := fun i ↦ if i = 0 then M0 else M1
    success_prob := fun x i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, ↓reduceIte, psi]
        cases x 0 <;> cases x 1 <;> simp [hM0_prob, hc_sq]
      · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, psi]
        cases x 0 <;> cases x 1 <;>
          simp only [hM1_prob, Bool.true_eq_false, ↓reduceIte]
        · exact hplus_sq.ge
        · rw [show (c - -s) / Real.sqrt 2 = (c + s) / Real.sqrt 2 by ring, hplus_sq]
        · rw [show (s + c) / Real.sqrt 2 = (c + s) / Real.sqrt 2 by ring, hplus_sq]
        · rw [show (-s - c) / Real.sqrt 2 = -((c + s) / Real.sqrt 2) by ring, neg_sq, hplus_sq]
  }⟩⟩

/-- **Non-vacuity witness for Lemma 1, Lemma 2, and Theorem 2 (`lem:code`, `lem:forcing`,
`thm:main`)**: concrete `n = 2`, `m_code = 64`, `c = 1`, `p = 3 / 4`, `m = 2` intended-domain
Hamming instance and point-outputting quantum sketch jointly inhabiting every hypothesis of
`exists_well_separated_code`, `forcing_lemma`, and `ann_quantum_sketch_lower_bound`. -/
theorem witness_ann_sketch_hypotheses :
    ∃ (C : Fin 2 → (Fin 64 → Bool))
      (S : QuantumSketch (Fin 2 → Bool) (HammingCube 65) 2),
      (64 * Real.logb 2 (2 : ℝ) ≤ (64 : ℝ)) ∧
      (∀ i j : Fin 2, i ≠ j → (64 : ℝ) / 4 ≤ (hammingDist (C i) (C j) : ℝ)) ∧
      ((1 : ℝ) + 1 ≤ (64 : ℝ) / 4) ∧
      (∀ (x : Fin 2 → Bool) (i : Fin 2),
        (3 / 4 : ℝ) ≤ S.annSuccessProb 1 (hardDataset C) x (hardQuery C i)) := by
  let C : Fin 2 → (Fin 64 → Bool) := fun i _ ↦ decide (i = 1)
  have hsep : ∀ i j : Fin 2, i ≠ j → (64 : ℝ) / 4 ≤ (hammingDist (C i) (C j) : ℝ) := by
    intro i j hij
    have hdist : hammingDist (C i) (C j) = 64 := by
      fin_cases i <;> fin_cases j <;> simp_all [C, hammingDist]
    rw [hdist]
    norm_num
  have hmc : (1 : ℝ) + 1 ≤ (64 : ℝ) / 4 := by norm_num
  have hlog : 64 * Real.logb 2 (2 : ℝ) ≤ (64 : ℝ) := by
    rw [Real.logb_self_eq_one one_lt_two]; norm_num
  let qToIdx (q : HammingCube 65) : Fin 2 :=
    if q = hardQuery C 1 then 1 else 0
  have hqToIdx (i : Fin 2) : qToIdx (hardQuery C i) = i := by
    fin_cases i
    · have hne : hardQuery C 0 ≠ hardQuery C 1 := by
        intro hEq
        have h := congrArg (fun w : HammingCube 65 ↦ Hamming.ofHamming w (0 : Fin 64).castSucc) hEq
        rw [hardQuery_castSucc, hardQuery_castSucc] at h
        simp [C] at h
      simp [qToIdx, hne]
    · simp [qToIdx]
  let S : QuantumSketch (Fin 2 → Bool) (HammingCube 65) 2 :=
    { encode := basisDensity 2
      isDensityMatrix_encode := isDensityMatrix_basisDensity 2
      decode := fun q ↦ POVM.basis.map (fun x : QubitSpace 2 ↦ hardPoint C x (qToIdx q)) }
  refine ⟨C, S, hlog, hsep, hmc, fun x i ↦ ?_⟩
  rw [S.annSuccessProb_eq_of_unique (forcing_lemma le_rfl C hsep hmc x i)]
  change (3 / 4 : ℝ) ≤
    (POVM.basis.map (fun y : QubitSpace 2 ↦ hardPoint C y (qToIdx (hardQuery C i)))).densityProb
      (basisDensity 2 x) (hardPoint C x i)
  rw [hqToIdx i, povm_map_densityProb_w]
  have hmem : x ∈ Finset.univ.filter fun y : QubitSpace 2 ↦ hardPoint C y i = hardPoint C x i := by
    simp
  have hle := Finset.single_le_sum
    (fun y _ ↦ POVM.basis.densityProb_nonneg (isDensityMatrix_basisDensity 2 x).posSemidef y) hmem
  simp only [densityProb_basis_basisDensity, ↓reduceIte] at hle ⊢
  linarith

/-- **Non-vacuity witness for Proposition 1 (`prop:vc`)**: concrete `t = 2` shattered query set
`W = {00, 11}` in `HammingCube 2` with `r = 0`, `p = 3 / 4`, and a `2`-qubit
`DecisionQuantumSketch` jointly inhabiting `vc_shattering_quantum_sketch_lower_bound` and
`vcDim_quantum_sketch_lower_bound`. -/
theorem witness_vc_shattering_hypotheses :
    ∃ (Pset : Set (Finset (HammingCube 2))) (W : Finset (HammingCube 2))
      (S : DecisionQuantumSketch Pset (HammingCube 2) 2),
      W.card = 2 ∧
      SetShatters (nearConceptClass 0 Pset) (W : Set (HammingCube 2)) ∧
      (2 : ℕ∞) ≤ evcDim (nearConceptClass 0 Pset) ∧
      (∀ (P : Pset) (q : HammingCube 2),
        (3 / 4 : ℝ) ≤ (S.decode q).densityProb (S.encode P) (nearIndicator 0 P.1 q)) := by
  let a : HammingCube 2 := Hamming.toHamming fun _ ↦ false
  let b : HammingCube 2 := Hamming.toHamming fun _ ↦ true
  have hab : a ≠ b := by
    intro h
    have h0 := congrArg (fun w : HammingCube 2 ↦ Hamming.ofHamming w 0) h
    simp [a, b] at h0
  let W : Finset (HammingCube 2) := {a, b}
  have hWcard : W.card = 2 := Finset.card_pair hab
  let Pset₀ : Set (Finset (HammingCube 2)) := {P : Finset (HammingCube 2) | P ⊆ W}
  have hshat₀ : SetShatters (nearConceptClass 0 Pset₀) (W : Set (HammingCube 2)) := by
    intro T hTW
    classical
    let P : Finset (HammingCube 2) := W.filter fun q ↦ q ∈ T
    refine ⟨nearIndicator 0 P, mem_nearConceptClass_iff.mpr ⟨P, Finset.filter_subset _ W, rfl⟩, ?_⟩
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      nearIndicator_eq_true_iff, Finset.mem_coe]
    constructor
    · rintro ⟨⟨p, hp, hdist⟩, _⟩
      have hpq : p = q := dist_eq_zero.mp (le_antisymm hdist dist_nonneg)
      subst hpq
      exact (Finset.mem_filter.mp hp).2
    · intro hqT
      have hqW : q ∈ W := Finset.mem_coe.mp (hTW hqT)
      exact ⟨⟨q, Finset.mem_filter.mpr ⟨hqW, hqT⟩, by simp⟩, hqW⟩
  have hvc₀ : (2 : ℕ∞) ≤ evcDim (nearConceptClass 0 Pset₀) := by
    have h := hshat₀.card_le_evcDim
    rwa [hWcard] at h
  let toBits₀ (P : Pset₀) : QubitSpace 2 :=
    fun i ↦ if i = 0 then nearIndicator 0 P.1 a else nearIndicator 0 P.1 b
  let S₀ : DecisionQuantumSketch Pset₀ (HammingCube 2) 2 :=
    { encode := fun P ↦ basisDensity 2 (toBits₀ P)
      isDensityMatrix_encode := fun P ↦ isDensityMatrix_basisDensity 2 (toBits₀ P)
      decode := fun q ↦
        if q = a then POVM.basis.map (fun bits : QubitSpace 2 ↦ bits 0)
        else if q = b then POVM.basis.map (fun bits : QubitSpace 2 ↦ bits 1)
        else POVM.const false }
  refine ⟨Pset₀, W, S₀, hWcard, hshat₀, hvc₀, fun P q ↦ ?_⟩
  by_cases hqa : q = a
  · subst hqa
    change (3 / 4 : ℝ) ≤ (if a = a then POVM.basis.map (fun bits : QubitSpace 2 ↦ bits 0)
      else if a = b then POVM.basis.map (fun bits : QubitSpace 2 ↦ bits 1)
      else POVM.const false).densityProb (basisDensity 2 (toBits₀ P)) (nearIndicator 0 P.1 a)
    simp only [↓reduceIte, povm_map_densityProb_w]
    have hmem : toBits₀ P ∈
        Finset.univ.filter fun bits : QubitSpace 2 ↦ bits 0 = nearIndicator 0 P.1 a := by
      simp [toBits₀]
    have hle := Finset.single_le_sum
      (fun bits _ ↦ POVM.basis.densityProb_nonneg
        (isDensityMatrix_basisDensity 2 (toBits₀ P)).posSemidef bits) hmem
    simp only [densityProb_basis_basisDensity, ↓reduceIte] at hle ⊢
    linarith
  · by_cases hqb : q = b
    · subst hqb
      change (3 / 4 : ℝ) ≤ (if b = a then POVM.basis.map (fun bits : QubitSpace 2 ↦ bits 0)
        else if b = b then POVM.basis.map (fun bits : QubitSpace 2 ↦ bits 1)
        else POVM.const false).densityProb (basisDensity 2 (toBits₀ P)) (nearIndicator 0 P.1 b)
      simp only [hab.symm, ↓reduceIte, povm_map_densityProb_w]
      have hmem : toBits₀ P ∈
          Finset.univ.filter fun bits : QubitSpace 2 ↦ bits 1 = nearIndicator 0 P.1 b := by
        simp [toBits₀]
      have hle := Finset.single_le_sum
        (fun bits _ ↦ POVM.basis.densityProb_nonneg
          (isDensityMatrix_basisDensity 2 (toBits₀ P)).posSemidef bits) hmem
      simp only [densityProb_basis_basisDensity, ↓reduceIte] at hle ⊢
      linarith
    · have hfalse : nearIndicator 0 P.1 q = false := by
        rw [nearIndicator_eq_false_iff]
        intro p hp
        have hpW : p ∈ W := P.2 hp
        have hpne : p ≠ q := by
          rcases Finset.mem_insert.mp hpW with rfl | hp'
          · exact fun h ↦ hqa h.symm
          · rw [Finset.mem_singleton.mp hp']
            exact fun h ↦ hqb h.symm
        exact dist_pos.mpr hpne
      change (3 / 4 : ℝ) ≤ (if q = a then POVM.basis.map (fun bits : QubitSpace 2 ↦ bits 0)
        else if q = b then POVM.basis.map (fun bits : QubitSpace 2 ↦ bits 1)
        else POVM.const false).densityProb (basisDensity 2 (toBits₀ P)) (nearIndicator 0 P.1 q)
      simp only [hqa, hqb, ↓reduceIte, hfalse]
      have htr : (POVM.const false : POVM Bool (QubitSpace 2)).densityProb
          (basisDensity 2 (toBits₀ P)) false = 1 := by
        simp [POVM.densityProb, POVM.const,
          (isDensityMatrix_basisDensity 2 (toBits₀ P)).trace_eq_one]
      linarith

/-- **Non-vacuity witness for Theorems 3 and 4 (`thm:grover`, `thm:bbbv`)**: at `M = 16`, `t = 2`,
`α = 1 / 2`, Grover's algorithm jointly inhabits every hypothesis of both the upper bound
`grover_candidate_search` and the lower bound `bbbv_candidate_search_sqrt_lower_bound`. -/
theorem witness_candidate_search_hypotheses :
    (1 ≤ 2 ∧ 2 ≤ 16 ∧ (0 : ℝ) < 1 / 2 ∧ 4 / (1 / 2 : ℝ) ≤ (16 : ℝ) / (2 : ℝ)) ∧
    ‖uniform 16‖ = 1 ∧
    (∀ x : Fin 16 → Bool, weight x = 2 →
      (1 / 2 : ℝ) ≤ ∑ j with x j = true,
        (regPOVM 16 Unit).prob (run (grover 16) (uniform 16) x (groverIterations 16 2)) j) ∧
    ((1 / 2 : ℝ) / (8 * Real.sqrt 2)) * Real.sqrt ((16 : ℝ) / (2 : ℝ)) ≤
      (groverIterations 16 2 : ℝ) ∧
    (groverIterations 16 2 : ℝ) ≤ (Real.pi / 4) * Real.sqrt ((16 : ℝ) / (2 : ℝ)) := by
  have hnorm : ‖uniform 16‖ = 1 := norm_uniform (by norm_num)
  have hgrover : ∀ x : Fin 16 → Bool, weight x = 2 →
      (1 / 2 : ℝ) ≤ ∑ j with x j = true,
        (regPOVM 16 Unit).prob (run (grover 16) (uniform 16) x (groverIterations 16 2)) j := by
    intro x hx
    simp_rw [regPOVM_prob]
    have h := (grover_candidate_search x (by omega)).1
    rwa [hx] at h
  have hlb := bbbv_candidate_search_sqrt_lower_bound (M := 16) (t := 2) (α := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (grover 16) hnorm (regPOVM 16 Unit) (groverIterations 16 2) hgrover
  have hub := (grover_candidate_search (blockOracle 16 2 ⟨0, by norm_num⟩)
    (by rw [weight_blockOracle]; norm_num)).2
  rw [weight_blockOracle] at hub
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, hnorm, hgrover, hlb, hub⟩

end Papers.arxiv_2602_19259
