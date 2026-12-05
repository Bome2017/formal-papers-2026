module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.YatesAndMixed

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Appendix B Closure Properties (`fact:res-submult-circuit`, `fact:submult-montone`)

This module formalizes Fact B.1 and Fact B.3 together with exact counterexamples showing
where conciseness and additive wire offsets are required.
-/

public section

namespace Papers.arxiv_2602_11975

open scoped BigOperators Topology
open Finset Filter

/-! ### Fact B.1 (`fact:res-submult-circuit`) and Fact B.3 (`fact:submult-montone`) -/

/-- If a tensor entry `T idx` is nonzero, every variable `⟨i, idx i⟩` appearing in the corresponding
set-multilinear monomial is essential in `T.toMvPolynomial`. -/
theorem isEssentialVar_of_tensor_ne_zero {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {T : Tensor F X}
    {idx : ∀ k, X k} (hidx : T idx ≠ 0) (i : ι) :
    IsEssentialVar T.toMvPolynomial ⟨i, idx i⟩ := by
  classical
  intro hEq
  have hcoeff := congrArg (fun p : MvPolynomial (Σ k, X k) F =>
    p.coeff (setMultilinearMonomial idx)) hEq
  rw [Tensor.coeff_toMvPolynomial] at hcoeff
  have hlhs :
      (MvPolynomial.aeval (fun y : Σ k, X k =>
        if y = ⟨i, idx i⟩ then (0 : MvPolynomial (Σ k, X k) F) else MvPolynomial.X y)
        T.toMvPolynomial).coeff (setMultilinearMonomial idx) = 0 := by
    simp only [Tensor.toMvPolynomial_eq_sum, map_sum, map_mul, map_prod, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
    have hcoeff_sum :
        (∑ u : (∀ k, X k), MvPolynomial.C (T u) *
          ∏ k : ι, if (⟨k, u k⟩ : Σ k, X k) = (⟨i, idx i⟩ : Σ k, X k) then
            (0 : MvPolynomial (Σ k, X k) F)
            else MvPolynomial.X ⟨k, u k⟩).coeff (setMultilinearMonomial idx) =
        ∑ u : (∀ k, X k), (MvPolynomial.C (T u) *
          ∏ k : ι, if (⟨k, u k⟩ : Σ k, X k) = (⟨i, idx i⟩ : Σ k, X k) then
            (0 : MvPolynomial (Σ k, X k) F)
            else MvPolynomial.X ⟨k, u k⟩).coeff (setMultilinearMonomial idx) :=
      map_sum (MvPolynomial.coeffAddMonoidHom (setMultilinearMonomial idx)) _ _
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hui : u i = idx i
    · have hzero :
          (∏ k : ι, if (⟨k, u k⟩ : Σ k, X k) = ⟨i, idx i⟩ then (0 : MvPolynomial (Σ k, X k) F)
            else MvPolynomial.X ⟨k, u k⟩) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hui])
      rw [hzero, mul_zero]
      rfl
    · have hprod :
          (∏ k : ι, if (⟨k, u k⟩ : Σ k, X k) = ⟨i, idx i⟩ then (0 : MvPolynomial (Σ k, X k) F)
            else MvPolynomial.X ⟨k, u k⟩) =
          ∏ k : ι, (MvPolynomial.X ⟨k, u k⟩ : MvPolynomial (Σ k, X k) F) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        have hne' : (⟨k, u k⟩ : Σ k, X k) ≠ ⟨i, idx i⟩ := by
          intro h
          have hk : k = i := congrArg Sigma.fst h
          subst hk
          exact hui (eq_of_heq (Sigma.mk.inj h).2)
        simp [hne']
      rw [hprod, prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      have hne_u : u ≠ idx := fun h => hui (by rw [h])
      have hne_m : setMultilinearMonomial u ≠ setMultilinearMonomial idx :=
        fun h => hne_u (setMultilinearMonomial_injective h)
      simp [hne_m]
  exact hidx (hcoeff.symm.trans hlhs)

/-- Counterexample to unguarded Fact B.1 (`fact:res-submult-circuit`) when `U` is not concise:
over `ℚ`, `U = x₀ y₀` and `V = (x₀ + x₁)(y₀ + y₁)` in `(ℚ^2)^{⊗ 2}` satisfy `V ≤ U`, yet
`C̃(U) ≤ 1 < 2 ≤ C̃(V)`. -/
theorem fact_res_submult_circuit_counterexample :
    ∃ (U V : UniformTensor ℚ 2 2), IsRestriction V U ∧ asympCircuit U < asympCircuit V := by
  let U : UniformTensor ℚ 2 2 := fun idx => if idx 0 = 0 ∧ idx 1 = 0 then 1 else 0
  let V : UniformTensor ℚ 2 2 := fun _ => 1
  refine ⟨U, V, ?_, ?_⟩
  · refine ⟨fun _ y _ => if y = 0 then 1 else 0, ?_⟩
    funext idx
    simp only [Tensor.restrict_apply, U, V]
    let z : Fin 2 → Fin 2 := fun _ => 0
    rw [Finset.sum_eq_single z]
    · simp [z]
    · intro u _ hne
      have hnot : ¬ (u 0 = 0 ∧ u 1 = 0) := by
        rintro ⟨h0, h1⟩
        apply hne
        funext i; fin_cases i <;> assumption
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ z) h
  · -- Upper bound: `C(U^{⊗ k}) ≤ 2` for all `k`, so `C̃(U) ≤ 1`.
    have hU_le : asympCircuit U ≤ 1 := by
      refine limsup_rpow_inv_le_of_linear_mul_pow (C := 0) (D := 2) (M := 1)
        (fun _ => Nat.cast_nonneg _) zero_le_one fun k hk => ?_
      rw [zero_mul, zero_add, one_pow, mul_one]
      let z0 : Fin k → Fin 2 := fun _ => 0
      let C : ArithCircuit ℚ (Σ _ : Fin 2, Fin k → Fin 2) :=
        { numGates := 3
          gates := fun g => match g with
            | ⟨0, _⟩ => .input ⟨0, z0⟩
            | ⟨1, _⟩ => .input ⟨1, z0⟩
            | ⟨2, _⟩ => .mul [(⟨0, Nat.zero_lt_two⟩, 1), (⟨1, Nat.one_lt_two⟩, 1)]
          output := ⟨2, by decide⟩ }
      have hCe : C.eval = (U.kronPow k).toMvPolynomial := by
        have h0 : C.evalGate ⟨0, by dsimp [C]; decide⟩ = MvPolynomial.X ⟨0, z0⟩ :=
          ArithCircuit.evalGate_input C _ rfl
        have h1 : C.evalGate ⟨1, by dsimp [C]; decide⟩ = MvPolynomial.X ⟨1, z0⟩ :=
          ArithCircuit.evalGate_input C _ rfl
        have h2 : C.eval = MvPolynomial.X ⟨0, z0⟩ * MvPolynomial.X ⟨1, z0⟩ := by
          change C.evalGate ⟨2, by dsimp [C]; decide⟩ = _
          rw [ArithCircuit.evalGate_mul C ⟨2, by dsimp [C]; decide⟩ rfl]
          simp only [List.map_cons, List.map_nil, map_one, one_mul, List.prod_cons, List.prod_nil,
            mul_one]
          exact congrArg₂ (· * ·) h0 h1
        rw [h2, Tensor.toMvPolynomial_eq_sum]
        let u0 : ∀ _ : Fin 2, Fin k → Fin 2 := fun _ => z0
        rw [Finset.sum_eq_single u0]
        · have hUk : (U.kronPow k) u0 = 1 := by simp [Tensor.kronPow_apply, U, u0, z0]
          rw [hUk, map_one, one_mul, Fin.prod_univ_two]
        · intro u _ hne
          have hUk : (U.kronPow k) u = 0 := by
            have hex : ∃ (i : Fin 2) (t : Fin k), u i t ≠ 0 := by
              by_contra hall; push Not at hall
              apply hne; funext i t; exact hall i t
            rcases hex with ⟨i, t, hit⟩
            refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
            have hnot : ¬ (u 0 t = 0 ∧ u 1 t = 0) := by
              fin_cases i
              · dsimp only at hit; exact fun h => hit h.1
              · dsimp only at hit; exact fun h => hit h.2
            simp [U, hnot]
          simp [hUk]
        · intro h; exact absurd (Finset.mem_univ u0) h
      have hCsz : C.size = 2 := by
        simp [ArithCircuit.size_eq_sum, C, Fin.sum_univ_three]
      have hcc : circuitComplexity (U.kronPow k) ≤ 2 :=
        (circuitComplexity_le_of_circuit C hCe).trans_eq hCsz
      exact_mod_cast hcc
    -- Lower bound: `2^k ≤ C(V^{⊗ k})` for all `k ≥ 1`, so `2 ≤ C̃(V)`.
    have hV_ge : (2 : ℝ) ≤ asympCircuit V := by
      refine Filter.le_limsup_of_le (isBoundedUnder_asympCircuit V) fun b hb => ?_
      rw [Filter.eventually_atTop] at hb
      rcases hb with ⟨K, hK⟩
      let k := max K 1
      have hk1 : 1 ≤ k := le_max_right K 1
      have hkK : K ≤ k := le_max_left K 1
      let S : Finset (Σ _ : Fin 2, Fin k → Fin 2) :=
        Finset.univ.image fun a : Fin k → Fin 2 => (⟨0, a⟩ : Σ _ : Fin 2, Fin k → Fin 2)
      have hScard : S.card = 2 ^ k := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2),
          Finset.card_univ]
        simp
      have hS2 : 2 ≤ S.card := by
        rw [hScard]
        exact (le_refl 2).trans (Nat.le_self_pow (by omega) 2)
      have hEss : ∀ v ∈ S, IsEssentialVar (V.kronPow k).toMvPolynomial v := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
        let u : ∀ _ : Fin 2, Fin k → Fin 2 := fun i => match i with | 0 => a | 1 => fun _ => 0
        have hnz : (V.kronPow k) u ≠ 0 := by simp [Tensor.kronPow_apply, V]
        exact isEssentialVar_of_tensor_ne_zero hnz (0 : Fin 2)
      have hcc : 2 ^ k ≤ circuitComplexity (V.kronPow k) := by
        rw [← hScard]
        exact card_le_polyCircuitComplexity_of_essential S hS2 hEss
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have h2le : (2 : ℝ) ≤ (circuitComplexity (V.kronPow k) : ℝ) ^ (k : ℝ)⁻¹ := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (k : ℝ)) ^ (k : ℝ)⁻¹ := by
              rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hkpos.ne', Real.rpow_one]
          _ = ((2 : ℝ) ^ k) ^ (k : ℝ)⁻¹ := by rw [Real.rpow_natCast]
          _ ≤ (circuitComplexity (V.kronPow k) : ℝ) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcc) (by positivity)
      exact h2le.trans (hK k hkK)
    linarith

/-- Sharp general form of Fact B.1 (`fact:res-submult-circuit`): if `V ≤ U`, then
`C̃(V) ≤ max (C̃(U)) (max_i max |X i| |Y i|)`. -/
theorem asympCircuit_le_of_isRestriction_max {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {V : Tensor F X} {U : Tensor F Y} (h : IsRestriction V U) :
    asympCircuit V ≤ max (asympCircuit U)
      ((Finset.univ.sup fun i : ι => max (Fintype.card (X i)) (Fintype.card (Y i)) : ℕ) : ℝ) := by
  classical
  rcases h with ⟨M, rfl⟩
  let m0 : ℕ := Finset.univ.sup fun i : ι => max (Fintype.card (X i)) (Fintype.card (Y i))
  let B : ℝ := max (asympCircuit U) (m0 : ℝ)
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) (le_max_right _ _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : asympCircuit U < B + ε := lt_of_le_of_lt (le_max_left _ _) (by linarith)
  have hev := Filter.eventually_lt_of_limsup_lt hlt (isBoundedUnder_asympCircuit U)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K, hK⟩
  let Xsum : ℕ := ∑ i : ι, Fintype.card (X i)
  let C_init : ℝ := (Finset.range (K + 1)).sup' ⟨0, by simp⟩
    (fun k => (circuitComplexity ((U.restrict M).kronPow k) : ℝ)) + 1
  let α : ℝ := min 1 ((B + ε) ^ K)
  have hBε_pos : 0 < B + ε := by linarith
  have hα_pos : 0 < α := lt_min zero_lt_one (pow_pos hBε_pos K)
  let D_init : ℝ := max (C_init / α) 1
  -- For all `k ≥ 1`, bound `C((U.restrict M)^{⊗ k})`.
  have hbound : ∀ k : ℕ, 1 ≤ k →
      (circuitComplexity ((U.restrict M).kronPow k) : ℝ) ≤
        ((Xsum : ℝ) * (k : ℝ) + D_init) * (B + ε) ^ k := by
    intro k hk
    by_cases hkK : K ≤ k
    · -- Compose an optimal circuit for `U^{⊗ k}` with the multi-mode Yates DAG for `M^{⊗ k}`.
      obtain ⟨C_U, hCU_eval, hCU_sz⟩ := exists_opt_arithCircuit (U.kronPow k).toMvPolynomial
      obtain ⟨D, out, hD_sz, hD_eval⟩ := exists_multi_mode_yates_dag M k
      let f : (Σ i, Fin k → Y i) → Fin D.numGates ⊕ (Σ i, Fin k → X i) :=
        fun v => Sum.inl (out v.1 v.2)
      let C_V := C_U.composeInputs D f
      have hCV_eval : C_V.eval = ((U.restrict M).kronPow k).toMvPolynomial := by
        rw [ArithCircuit.eval_composeInputs, hCU_eval]
        have hMpow : (U.restrict M).kronPow k =
            (U.kronPow k).restrict (fun i y x => ∏ t : Fin k, M i (y t) (x t)) := by
          funext idx
          simp only [Tensor.kronPow_apply, Tensor.restrict_apply]
          rw [Fintype.prod_sum]
          let eComm : (∀ i : ι, Fin k → Y i) ≃ (Fin k → ∀ i : ι, Y i) :=
            (Equiv.piComm fun (t : Fin k) (i : ι) => Y i).symm
          refine (Fintype.sum_equiv eComm _ _ fun g => ?_).symm
          rw [Finset.prod_mul_distrib, Finset.prod_comm]
          rfl
        rw [hMpow, toMvPolynomial_restrict]
        have hEqEval : ∀ P : MvPolynomial (Σ i, Fin k → Y i) F,
            MvPolynomial.eval₂ MvPolynomial.C
              (fun v => Sum.elim D.evalGate MvPolynomial.X (f v)) P =
            MvPolynomial.aeval (fun v : Σ i, Fin k → Y i =>
              ∑ x : Fin k → X v.1, MvPolynomial.C (∏ t : Fin k, M v.1 (v.2 t) (x t)) *
                MvPolynomial.X ⟨v.1, x⟩) P := by
          intro P
          induction P using MvPolynomial.induction_on with
          | C a => simp [MvPolynomial.algebraMap_eq]
          | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
          | mul_X p v hp =>
            simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.aeval_X]
            rw [hp]
            simp [f, hD_eval]
        exact hEqEval (U.kronPow k).toMvPolynomial
      have hCV_sz : circuitComplexity ((U.restrict M).kronPow k) ≤
          D.size + circuitComplexity (U.kronPow k) := by
        calc circuitComplexity ((U.restrict M).kronPow k)
            ≤ C_V.size := circuitComplexity_le_of_circuit C_V hCV_eval
          _ = D.size + C_U.size := ArithCircuit.size_composeInputs D C_U f
          _ = D.size + circuitComplexity (U.kronPow k) := by rw [hCU_sz]; rfl
      have hD_le : D.size ≤ Xsum * k * m0 ^ k := by
        calc D.size ≤ ∑ i : ι, k * Fintype.card (X i) *
              (max (Fintype.card (X i)) (Fintype.card (Y i))) ^ k := hD_sz
          _ ≤ ∑ i : ι, k * Fintype.card (X i) * m0 ^ k :=
              Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
                (Finset.le_sup (f := fun j => max (Fintype.card (X j)) (Fintype.card (Y j)))
                  (Finset.mem_univ i)) k)
          _ = Xsum * k * m0 ^ k := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hCU_real : (circuitComplexity (U.kronPow k) : ℝ) ≤ (B + ε) ^ k := by
        have hlt_k := hK k hkK
        have := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlt_k.le hkpos.le
        rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hkpos.ne', Real.rpow_one,
          Real.rpow_natCast] at this
        exact this
      have hm0_le : (m0 : ℝ) ^ k ≤ (B + ε) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_max_right _ _).trans (by linarith)) k
      have hreal : (circuitComplexity ((U.restrict M).kronPow k) : ℝ) ≤
          (Xsum : ℝ) * (k : ℝ) * (B + ε) ^ k + (B + ε) ^ k := by
        have h1 : (circuitComplexity ((U.restrict M).kronPow k) : ℝ) ≤
            (Xsum : ℝ) * (k : ℝ) * (m0 : ℝ) ^ k + (circuitComplexity (U.kronPow k) : ℝ) := by
          exact_mod_cast hCV_sz.trans (Nat.add_le_add_right hD_le _)
        exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hm0_le (by positivity)) hCU_real)
      have h1le : (1 : ℝ) ≤ D_init := le_max_right _ _
      calc (circuitComplexity ((U.restrict M).kronPow k) : ℝ)
          ≤ ((Xsum : ℝ) * (k : ℝ) + 1) * (B + ε) ^ k := by linarith
        _ ≤ ((Xsum : ℝ) * (k : ℝ) + D_init) * (B + ε) ^ k :=
            mul_le_mul_of_nonneg_right (add_le_add_right h1le _) (by positivity)
    · have hklt : k < K + 1 := by omega
      have hleC : (circuitComplexity ((U.restrict M).kronPow k) : ℝ) ≤ C_init := by
        have := Finset.le_sup' (fun j => (circuitComplexity ((U.restrict M).kronPow j) : ℝ))
          (Finset.mem_range.mpr hklt)
        linarith
      have hα_le : α ≤ (B + ε) ^ k := by
        by_cases h1 : 1 ≤ B + ε
        · exact (min_le_left _ _).trans (one_le_pow₀ h1)
        · push Not at h1
          exact (min_le_right _ _).trans
            (pow_le_pow_of_le_one hBε_pos.le h1.le (by omega : k ≤ K))
      have hCinit0 : 0 ≤ C_init := by
        have : (0 : ℝ) ≤ (circuitComplexity ((U.restrict M).kronPow 0) : ℝ) := Nat.cast_nonneg _
        have h0 := Finset.le_sup' (fun j => (circuitComplexity ((U.restrict M).kronPow j) : ℝ))
          (Finset.mem_range.mpr (Nat.zero_lt_succ K))
        linarith
      calc (circuitComplexity ((U.restrict M).kronPow k) : ℝ)
          ≤ C_init := hleC
        _ = (C_init / α) * α := (div_mul_cancel₀ C_init hα_pos.ne').symm
        _ ≤ D_init * (B + ε) ^ k := mul_le_mul (le_max_left _ _) hα_le hα_pos.le (by positivity)
        _ ≤ ((Xsum : ℝ) * (k : ℝ) + D_init) * (B + ε) ^ k :=
            mul_le_mul_of_nonneg_right
              (by linarith [show (0 : ℝ) ≤ (Xsum : ℝ) * (k : ℝ) by positivity]) (by positivity)
  exact limsup_rpow_inv_le_of_linear_mul_pow (fun _ => Nat.cast_nonneg _) hBε_pos.le hbound

/-- Fact B.1 (`fact:res-submult-circuit`) under conciseness of `U`: for `d ≥ 2`, concise
`U : Tensor F Y`, and `V : Tensor F X` with `|X i| ≤ |Y i|` and `V ≤ U`, we have
`C̃(V) ≤ C̃(U)`. -/
theorem fact_res_submult_circuit_of_isConcise {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (h2 : 2 ≤ Fintype.card ι) {V : Tensor F X} {U : Tensor F Y}
    (hU : U.IsConcise) (hdim : ∀ i, Fintype.card (X i) ≤ Fintype.card (Y i))
    (hres : IsRestriction V U) :
    asympCircuit V ≤ asympCircuit U := by
  have hmax := asympCircuit_le_of_isRestriction_max hres
  refine hmax.trans (max_le le_rfl ?_)
  have hsup : (Finset.univ.sup fun i : ι => max (Fintype.card (X i)) (Fintype.card (Y i))) ≤
      Finset.univ.sup fun i : ι => Fintype.card (Y i) :=
    Finset.sup_mono_fun fun i _ => max_le (hdim i) le_rfl
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i => Fintype.card (Y i))
    have hle :
        ((Finset.univ.sup fun i : ι => max (Fintype.card (X i)) (Fintype.card (Y i)) : ℕ) : ℝ)
        ≤ (Fintype.card (Y i₀) : ℝ) := by
      exact_mod_cast hsup.trans hi₀.le
    exact hle.trans (card_le_asympCircuit_of_isConcise h2 hU i₀)
  · have hemp : Finset.univ = (∅ : Finset ι) := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hemp, Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
    exact asympCircuit_nonneg U

/-! ### Fact B.3 (`fact:submult-montone`): padding a 1-dimensional mode -/

/-- Append a 1-dimensional mode (`none ↦ PUnit`) to a tensor `T : Tensor F X`. -/
@[expose] def Tensor.padMode {F : Type*} {ι : Type*} {X : ι → Type*} (T : Tensor F X) :
    Tensor F (Option.elim · PUnit X) :=
  fun idx => T (fun i => idx (some i))

instance {ι : Type*} {X : ι → Type*} [hX : ∀ i, Fintype (X i)] (o : Option ι) :
    Fintype (Option.elim o PUnit X) :=
  match o with
  | none => inferInstanceAs (Fintype PUnit)
  | some i => hX i

instance {ι : Type*} {X : ι → Type*} [hX : ∀ i, DecidableEq (X i)] (o : Option ι) :
    DecidableEq (Option.elim o PUnit X) :=
  match o with
  | none => inferInstanceAs (DecidableEq PUnit)
  | some i => hX i

theorem isProjection_self_padMode {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) :
    IsProjection T T.padMode := by
  let σ : SimpleSub F X (Option.elim · PUnit X) := fun v =>
    match v with
    | ⟨none, _⟩ => Sum.inl 1
    | ⟨some i, x⟩ => Sum.inr ⟨i, x⟩
  refine ⟨σ, ?_, ?_⟩
  · intro j y₁ y₂ i₁ x₁ i₂ x₂ h₁ h₂
    cases j with
    | none => simp [σ] at h₁
    | some k =>
      simp only [σ, Sum.inr.injEq] at h₁ h₂
      exact (Sigma.mk.inj h₁).1.symm.trans (Sigma.mk.inj h₂).1
  · simp only [applySimpleSub_eq_eval₂, Tensor.toMvPolynomial_eq_sum, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X]
    let e : (∀ o : Option ι, Option.elim o PUnit X) ≃ (∀ i : ι, X i) :=
      { toFun := fun u i => u (some i)
        invFun := fun v o => match o with | none => PUnit.unit | some i => v i
        left_inv := fun u => by funext o; cases o <;> rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv e _ _ fun u => ?_
    congr 1
    rw [Fintype.prod_option]
    simp [σ]
    rfl

/-- `C(T) ≤ C(padMode T)` by substituting the padded variable to `1`. -/
theorem circuitComplexity_le_padMode {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) :
    circuitComplexity T ≤ circuitComplexity T.padMode :=
  circuitComplexity_le_of_isProjection (isProjection_self_padMode T)

/-- `C(padMode T) ≤ C(T) + 2` by multiplying an optimal circuit for `T` by the padded variable. -/
theorem circuitComplexity_padMode_le {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) :
    circuitComplexity T.padMode ≤ circuitComplexity T + 2 := by
  obtain ⟨C, hCe, hCs⟩ := exists_opt_arithCircuit T.toMvPolynomial
  let D₁ : ArithDAG F (Σ o : Option ι, Option.elim o PUnit X) :=
    (ArithDAG.mk C.numGates C.gates).mapVars (fun v => ⟨some v.1, v.2⟩)
  let D₂ : ArithDAG F (Σ o : Option ι, Option.elim o PUnit X) :=
    ⟨1, fun _ => .input ⟨none, PUnit.unit⟩⟩
  let D := D₁.append D₂
  let base := D.toCircuit ⟨C.output.1, Nat.lt_add_right 1 C.output.2⟩
  let ws : List (Fin base.numGates × F) :=
    [(⟨C.output.1, Nat.lt_add_right 1 C.output.2⟩, 1),
     (⟨D₁.numGates + 0, Nat.add_lt_add_left Nat.zero_lt_one D₁.numGates⟩, 1)]
  let C' := base.appendGate (.mul ws)
  have hC'_eval : C'.eval = T.padMode.toMvPolynomial := by
    have hg : C'.gates C'.output = .mul ws := by
      change (if h : base.numGates < base.numGates then base.gates ⟨base.numGates, h⟩
        else (ArithGate.mul ws).cast rfl) = .mul ws
      rw [dite_eq_right_iff.mpr fun h => absurd h (Nat.lt_irrefl _)]
      rfl
    refine (ArithCircuit.evalGate_mul C' C'.output hg).trans ?_
    have hprod :
        (ws.map fun (p : Fin base.numGates × F) => MvPolynomial.C p.2 *
          C'.evalGate ⟨p.1.1, Nat.lt_trans p.1.2 C'.output.2⟩).prod =
        C'.evalGate ⟨C.output.1, Nat.lt_succ_of_lt (Nat.lt_add_right 1 C.output.2)⟩ *
        C'.evalGate ⟨D₁.numGates + 0,
          Nat.lt_succ_of_lt (Nat.add_lt_add_left Nat.zero_lt_one D₁.numGates)⟩ := by
      simp [ws]
    refine hprod.trans ?_
    have h1 := ArithCircuit.evalGate_appendGate_lt base (.mul ws)
      ⟨C.output.1, Nat.lt_add_right 1 C.output.2⟩
    have h2 := ArithCircuit.evalGate_appendGate_lt base (.mul ws)
      ⟨D₁.numGates + 0, Nat.add_lt_add_left Nat.zero_lt_one D₁.numGates⟩
    rw [h1, h2]
    have h1' : base.evalGate ⟨C.output.1, Nat.lt_add_right 1 C.output.2⟩ =
        D.evalGate ⟨C.output.1, Nat.lt_add_right 1 C.output.2⟩ := ArithDAG.toCircuit_evalGate D _ _
    have h2' : base.evalGate ⟨D₁.numGates + 0, Nat.add_lt_add_left Nat.zero_lt_one D₁.numGates⟩ =
        D.evalGate ⟨D₁.numGates + 0, Nat.add_lt_add_left Nat.zero_lt_one D₁.numGates⟩ :=
      ArithDAG.toCircuit_evalGate D _ _
    have h1'' : D.evalGate ⟨C.output.1, Nat.lt_add_right 1 C.output.2⟩ =
        D₁.evalGate ⟨C.output.1, C.output.2⟩ :=
      ArithDAG.evalGate_append_left D₁ D₂ ⟨C.output.1, C.output.2⟩
    have h2'' : D.evalGate ⟨D₁.numGates + 0, Nat.add_lt_add_left Nat.zero_lt_one D₁.numGates⟩ =
        D₂.evalGate ⟨0, Nat.zero_lt_one⟩ :=
      ArithDAG.evalGate_append_right D₁ D₂ ⟨0, Nat.zero_lt_one⟩
    have h1''' : D₁.evalGate ⟨C.output.1, C.output.2⟩ =
        MvPolynomial.rename
          (fun v : Σ i, X i => (⟨some v.1, v.2⟩ : Σ o : Option ι, Option.elim o PUnit X))
          ((ArithDAG.mk C.numGates C.gates).evalGate C.output) :=
      ArithDAG.evalGate_mapVars
        (fun v : Σ i, X i => (⟨some v.1, v.2⟩ : Σ o : Option ι, Option.elim o PUnit X))
        (ArithDAG.mk C.numGates C.gates) C.output
    rw [h1', h2', h1'', h2'', ArithDAG.evalGate_input D₂ ⟨0, Nat.zero_lt_one⟩ rfl, h1''']
    have hCeq : (ArithDAG.mk C.numGates C.gates).evalGate C.output = T.toMvPolynomial :=
      (ArithDAG.toCircuit_eval (ArithDAG.mk C.numGates C.gates) C.output).symm.trans hCe
    rw [hCeq, Tensor.toMvPolynomial_eq_sum, map_sum, Finset.sum_mul]
    let e : (∀ i : ι, X i) ≃ (∀ o : Option ι, Option.elim o PUnit X) :=
      { toFun := fun v o => match o with | none => PUnit.unit | some i => v i
        invFun := fun u i => u (some i)
        left_inv := fun _ => rfl
        right_inv := fun u => by funext o; cases o <;> rfl }
    rw [Tensor.toMvPolynomial_eq_sum]
    refine Fintype.sum_equiv e _ _ fun v => ?_
    rw [map_mul, MvPolynomial.rename_C, map_prod, Fintype.prod_option, mul_assoc]
    congr 1
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by rw [MvPolynomial.rename_X]; rfl
  have hC'_sz : C'.size = C.size + 2 := by
    rw [ArithCircuit.size_appendGate]
    have hbase : base.size = D.size := rfl
    rw [hbase, ArithDAG.size_append, ArithDAG.size_mapVars]
    simp [D₂, ws, ArithDAG.size_eq_sum, ArithCircuit.size_eq_sum]
  calc circuitComplexity T.padMode
      ≤ C'.size := circuitComplexity_le_of_circuit C' hC'_eval
    _ = C.size + 2 := hC'_sz
    _ = circuitComplexity T + 2 := by rw [hCs]; rfl

/-- Counterexample to the literal equality `C(S) = C(padMode S)` in the proof of Fact B.3
(`fact:submult-montone`): for `S = x₀ + x₁ ∈ (ℚ^2)^{⊗ 1}`, `C(S) = 2 < 3 ≤ C(padMode S)`. -/
theorem fact_submult_monotone_counterexample :
    ∃ S : UniformTensor ℚ 1 2, circuitComplexity S < circuitComplexity S.padMode := by
  let S : UniformTensor ℚ 1 2 := fun _ => 1
  refine ⟨S, ?_⟩
  have hle : circuitComplexity S ≤ 2 := by
    let C : ArithCircuit ℚ (Σ _ : Fin 1, Fin 2) :=
      { numGates := 3
        gates := fun g => match g with
          | ⟨0, _⟩ => .input ⟨0, 0⟩
          | ⟨1, _⟩ => .input ⟨0, 1⟩
          | ⟨2, _⟩ => .add [(⟨0, Nat.zero_lt_two⟩, 1), (⟨1, Nat.one_lt_two⟩, 1)]
        output := ⟨2, by decide⟩ }
    have hCe : C.eval = S.toMvPolynomial := by
      have h0 : C.evalGate ⟨0, by dsimp [C]; decide⟩ = MvPolynomial.X ⟨0, 0⟩ :=
        ArithCircuit.evalGate_input C _ rfl
      have h1 : C.evalGate ⟨1, by dsimp [C]; decide⟩ = MvPolynomial.X ⟨0, 1⟩ :=
        ArithCircuit.evalGate_input C _ rfl
      change C.evalGate ⟨2, by dsimp [C]; decide⟩ = _
      rw [ArithCircuit.evalGate_add C ⟨2, by dsimp [C]; decide⟩ rfl]
      simp only [List.map_cons, List.map_nil, map_one, one_mul, List.sum_cons, List.sum_nil,
        add_zero, Tensor.toMvPolynomial_eq_sum, S]
      have h01 : C.evalGate ⟨0, by dsimp [C]; decide⟩ + C.evalGate ⟨1, by dsimp [C]; decide⟩ =
          MvPolynomial.X (⟨0, 0⟩ : Σ _ : Fin 1, Fin 2) + MvPolynomial.X ⟨0, 1⟩ :=
        congrArg₂ (· + ·) h0 h1
      refine h01.trans ?_
      symm
      let e : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
      refine (Fintype.sum_equiv e _ (fun a : Fin 2 => MvPolynomial.X (⟨0, a⟩ : Σ _ : Fin 1, Fin 2))
        (fun u => by simp [e])).trans ?_
      exact Fin.sum_univ_two _
    have hCsz : C.size = 2 := by
      simp [ArithCircuit.size_eq_sum, C, Fin.sum_univ_three]
    exact (circuitComplexity_le_of_circuit C hCe).trans_eq hCsz
  have hge : 3 ≤ circuitComplexity S.padMode := by
    let v0 : Σ o : Option (Fin 1), Option.elim o PUnit (fun _ => Fin 2) := ⟨some 0, (0 : Fin 2)⟩
    let v1 : Σ o : Option (Fin 1), Option.elim o PUnit (fun _ => Fin 2) := ⟨some 0, (1 : Fin 2)⟩
    let v2 : Σ o : Option (Fin 1), Option.elim o PUnit (fun _ => Fin 2) := ⟨none, PUnit.unit⟩
    let V : Finset (Σ o : Option (Fin 1), Option.elim o PUnit (fun _ => Fin 2)) := {v0, v1, v2}
    have hVcard : V.card = 3 := by decide
    have hEss : ∀ v ∈ V, IsEssentialVar S.padMode.toMvPolynomial v := by
      intro v hv
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · let u : ∀ o : Option (Fin 1), Option.elim o PUnit (fun _ => Fin 2) :=
          fun o => match o with | none => PUnit.unit | some _ => (0 : Fin 2)
        exact isEssentialVar_of_tensor_ne_zero (T := S.padMode) (idx := u)
          (by simp [Tensor.padMode, S]) (some 0)
      · let u : ∀ o : Option (Fin 1), Option.elim o PUnit (fun _ => Fin 2) :=
          fun o => match o with | none => PUnit.unit | some _ => (1 : Fin 2)
        exact isEssentialVar_of_tensor_ne_zero (T := S.padMode) (idx := u)
          (by simp [Tensor.padMode, S]) (some 0)
      · let u : ∀ o : Option (Fin 1), Option.elim o PUnit (fun _ => Fin 2) :=
          fun o => match o with | none => PUnit.unit | some _ => (0 : Fin 2)
        exact isEssentialVar_of_tensor_ne_zero (T := S.padMode) (idx := u)
          (by simp [Tensor.padMode, S]) none
    rw [← hVcard]
    exact card_le_polyCircuitComplexity_of_essential V (by omega) hEss
  omega

/-- Repaired Fact B.3 (`fact:submult-montone`): padding a 1-dimensional mode preserves Kronecker
products (`padMode (S ⊗ T) ≅ padMode S ⊗ padMode T`), so any monotone submultiplicativity bound
`Φ` on `(d + 1)`-mode tensors implies `C(S ⊗ T) ≤ Φ (C(S) + 2) (C(T) + 2)` on `d`-mode tensors. -/
theorem fact_submult_monotone_step {F : Type*} [CommSemiring F] {ι : Type*}
    {X Y : ι → Type*} (S : Tensor F X) (T : Tensor F Y) :
    IsEquiv (S.kron T).padMode (S.padMode.kron T.padMode) := by
  refine ⟨Equiv.refl (Option ι), fun o => match o with
    | none => { toFun := fun _ => PUnit.unit, invFun := fun _ => (PUnit.unit, PUnit.unit),
                left_inv := fun ⟨⟨⟩, ⟨⟩⟩ => rfl, right_inv := fun ⟨⟩ => rfl }
    | some _ => Equiv.refl _, fun idx => ?_⟩
  rfl

theorem fact_submult_monotone {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {Φ : ℕ → ℕ → ℕ} (hΦ_mono : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → Φ a₁ b₁ ≤ Φ a₂ b₂)
    (S : Tensor F X) (T : Tensor F Y)
    (hsub : circuitComplexity (S.padMode.kron T.padMode) ≤
      Φ (circuitComplexity S.padMode) (circuitComplexity T.padMode)) :
    circuitComplexity (S.kron T) ≤ Φ (circuitComplexity S + 2) (circuitComplexity T + 2) := by
  calc circuitComplexity (S.kron T)
      ≤ circuitComplexity (S.kron T).padMode := circuitComplexity_le_padMode (S.kron T)
    _ = circuitComplexity (S.padMode.kron T.padMode) :=
        circuitComplexity_eq_of_isEquiv (fact_submult_monotone_step S T)
    _ ≤ Φ (circuitComplexity S.padMode) (circuitComplexity T.padMode) := hsub
    _ ≤ Φ (circuitComplexity S + 2) (circuitComplexity T + 2) :=
        hΦ_mono _ _ _ _ (circuitComplexity_padMode_le S) (circuitComplexity_padMode_le T)

end Papers.arxiv_2602_11975
