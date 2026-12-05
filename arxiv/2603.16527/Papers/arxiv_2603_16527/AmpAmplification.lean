module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Claudon, Alexis Lucas, Jean-Philip
   Piquemal, César Feniou, Julien Zylberman, "Logarithmic-depth quantum state preparation of
   polynomials", arXiv:2603.16527, https://arxiv.org/abs/2603.16527. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16527.LinearSPUE
import Papers.arxiv_2603_16527.MCX
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Amplitude Amplification, Position Block-Encoding, and Controlled GQET Primitives

This module formalizes Appendix B.4 (`main.tex` lines 940–965), Informal Theorem 1
(`the:informal_xketxbrax`, `main.tex` lines 135–141), and the log-depth controlled walk
primitives needed for Generalized Quantum Eigenvalue Transformation (GQET):

* `exists_circuitPsiExact`: single-step phased Brassard–Høyer–Mosca–Tapp amplitude amplification
  achieving any residual error `ε ∈ [0, 1 - p_n]` in `O(log n)` depth, `O(n)` size, and 4 ancillae.
* `cor_amp_psi`, `cor_amp_spue_aff`, `cor_amp_spue_linear`: Appendix B.4 corollaries.
* `thm_informal_position_be`: Informal Theorem 1 (exact block-encoding of `X_n = ∑ x |x⟩⟨x|`).
* `prop_doublyCtrlNegSelectOp`, `exists_ctrlReflectZero`: log-depth controlled selection and
  controlled reflection circuits for GQET.
-/

open Cslib.Quantum

namespace Papers.arxiv_2603_16527

public section

/-- Trigonometric identity `z + (z - 1)^2 p = z * (1 - 4 p sin^2(φ/2))` for `z = exp(i φ)`. -/
private theorem cexp_amp_factor (φ p : ℝ) :
    Complex.exp (Complex.I * φ) + (Complex.exp (Complex.I * φ) - 1) ^ 2 * (p : ℂ) =
      Complex.exp (Complex.I * φ) * ((1 - 4 * p * Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) := by
  have hz : Complex.exp (Complex.I * φ) * Complex.exp (-(Complex.I * φ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hcos : Complex.exp (Complex.I * φ) + Complex.exp (-(Complex.I * φ)) =
      ((2 * Real.cos φ : ℝ) : ℂ) := by
    rw [show -(Complex.I * φ) = -(φ : ℂ) * Complex.I by ring,
      show Complex.I * φ = (φ : ℂ) * Complex.I by ring,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    ring
  have hsin2 : 2 * Real.cos φ - 2 = -(4 * Real.sin (φ / 2) ^ 2) := by
    have h := Real.cos_two_mul' (φ / 2)
    have h2 : 2 * (φ / 2) = φ := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (φ / 2)
    linarith
  have hdiff : (Complex.exp (Complex.I * φ) - 1) ^ 2 =
      Complex.exp (Complex.I * φ) * (Complex.exp (Complex.I * φ) +
        Complex.exp (-(Complex.I * φ)) - 2) := by
    linear_combination -hz
  rw [hdiff, hcos]
  have hsin2' : (2 : ℂ) * (Real.cos φ : ℂ) - 2 = -(4 * (Real.sin (φ / 2) : ℂ) ^ 2) := by
    exact_mod_cast hsin2
  have h1 : ((2 * Real.cos φ : ℝ) : ℂ) = 2 * (Real.cos φ : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h2 : ((1 - 4 * p * Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) =
      1 - 4 * (p : ℂ) * (Real.sin (φ / 2) : ℂ) ^ 2 := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_pow]
  rw [h1, h2]
  linear_combination (p : ℂ) * Complex.exp (Complex.I * φ) * hsin2'

/-- **Exact single-step phased Brassard–Høyer–Mosca–Tapp amplitude amplification**:
For every `n ≥ 1` and every target residual error `ε ∈ [0, 1 - overlapProb n]`, there exists a
circuit `C : LayeredCircuit ((n + 1) + 4)` of logarithmic depth and linear size (using `Ψ_n` twice
and `Ψ_n†` once, plus one `0`-controlled multi-qubit phase gate and two single-qubit phase gates)
preparing `√(1 - ε) |β_n⟩|1⟩|0^4⟩ + √ε |γ_n⟩|0⟩|0^4⟩` exactly from `|0^{n+5}⟩`. -/
theorem exists_circuitPsiExact {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 - overlapProb n) :
    ∃ C : LayeredCircuit ((n + 1) + 4),
      C.depth ≤ 510 * Nat.clog 2 n + 36 * Nat.log 2 (n + 3) + 465 ∧
      C.size ≤ 361 * n + 411 ∧
      C.eval (zeroKet ((n + 1) + 4)) =
        withZeroAnc
          (((Real.sqrt (1 - ε) : ℝ) : ℂ) • withFlag (betaState n) true +
            ((Real.sqrt ε : ℝ) : ℂ) • withFlag (gammaState n) false) 4 := by
  set p := overlapProb n
  have hp_lo : (1 : ℝ) / 3 ≤ p := overlapProb_ge_one_third hn
  have hp_hi : p ≤ (2 : ℝ) / 3 := overlapProb_le_two_thirds hn
  have hp_pos : 0 < p := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  let r : ℝ := Real.sqrt (ε / (1 - p))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one h1mp_pos).mpr hε1
  let s : ℝ := Real.sqrt ((1 - r) / (4 * p))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one (by linarith)]
    linarith
  let φ : ℝ := 2 * Real.arcsin s
  have hsin_sq : Real.sin (φ / 2) ^ 2 = (1 - r) / (4 * p) := by
    have hhalf : φ / 2 = Real.arcsin s := by dsimp [φ]; ring
    rw [hhalf, Real.sin_arcsin (by linarith) hs1]
    exact Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have h1m4p : 1 - 4 * p * Real.sin (φ / 2) ^ 2 = r := by
    rw [hsin_sq]
    have h4p : (4 * p : ℝ) ≠ 0 := by linarith
    field_simp [h4p]; ring
  rcases cor_circuitPsi n hn with ⟨Ψ, hΨd, hΨs, hΨeval⟩
  rcases exists_mcPhaseLogDepth (n + 3) φ with ⟨S0, hS0d, hS0s, hS0eval⟩
  let eΨ : Fin (n + 3) ↪ Fin ((n + 1) + 4) := Fin.castLEEmb (by omega)
  let Ψe : LayeredCircuit ((n + 1) + 4) := Ψ.mapWires eΨ
  let Sfl : LayeredCircuit ((n + 1) + 4) :=
    LayeredCircuit.single (placedPhase φ ⟨n, by omega⟩) (by simp)
  let z : ℂ := Complex.exp (Complex.I * φ)
  let cG : ℂ := ((Real.sqrt p : ℝ) : ℂ) * (2 * z - 1 + (z - 1) ^ 2 * (p : ℂ))
  let cB : ℂ := ((Real.sqrt (1 - p) : ℝ) : ℂ) * (z + (z - 1) ^ 2 * (p : ℂ))
  let u1 : ℂ := if cG = 0 then 1 else star cG / (‖cG‖ : ℂ)
  let u0 : ℂ := if cB = 0 then 1 else star cB / (‖cB‖ : ℂ)
  have hu1_unit : u1 * star u1 = 1 := by
    dsimp only [u1]; split_ifs with h
    · simp
    · have hn0 : (‖cG‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      have hsc : star cG * cG = ((‖cG‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      field_simp [hn0]
      push_cast at hsc; rw [hsc]
  have hu0_unit : u0 * star u0 = 1 := by
    dsimp only [u0]; split_ifs with h
    · simp
    · have hn0 : (‖cB‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      have hsc : star cB * cB = ((‖cB‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      field_simp [hn0]
      push_cast at hsc; rw [hsc]
  let gFix : PlacedGate ((n + 1) + 4) :=
    PlacedGate.mk 1 (gateDiag (fun b => if b 0 then u1 else u0)
      (fun b => by
        cases b 0 <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact hu0_unit
        · exact hu1_unit)) (wire1 ⟨n, by omega⟩)
  let Pfix : LayeredCircuit ((n + 1) + 4) := LayeredCircuit.single gFix (by simp [gFix])
  let C : LayeredCircuit ((n + 1) + 4) :=
    ((((Ψe.append Sfl).append Ψe.adjoint).append S0).append Ψe).append Pfix
  let G' : Qubits ((n + 1) + 4) := withZeroAnc (withFlag (betaState n) true) 4
  let B' : Qubits ((n + 1) + 4) := withZeroAnc (withFlag (gammaState n) false) 4
  let ψ' : Qubits ((n + 1) + 4) :=
    ((Real.sqrt p : ℝ) : ℂ) • G' + ((Real.sqrt (1 - p) : ℝ) : ℂ) • B'
  have hnorm_G' : ‖G'‖ = 1 := by rw [norm_withZeroAnc, norm_withFlag, norm_betaState hn]
  have hnorm_B' : ‖B'‖ = 1 := by rw [norm_withZeroAnc, norm_withFlag, norm_gammaState hn]
  have horth_GB : inner ℂ G' B' = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    apply Finset.sum_eq_zero; intro y _
    simp only [G', B', Pi.star_apply, withZeroAnc_apply, withFlag_apply]
    by_cases hj : ∀ j : Fin 4, y ⟨n + 1 + j.val, by omega⟩ = false
    · rw [ite_eq_left hj, ite_eq_left hj]
      cases y (Fin.castLE (by omega) (Fin.last n)) <;> simp
    · rw [ite_eq_right hj]; simp
  have hΨe_zero : Ψe.eval (zeroKet ((n + 1) + 4)) = ψ' := by
    have h1 := mapWires_castAdd_stateProjIso (a := n + 3) (n := 2) Ψ (zeroKet (n + 3)) (zeroKet 2)
    have hcast_eq : (Fin.castAddEmb 2 : Fin (n + 3) ↪ Fin ((n + 3) + 2)) = eΨ := by
      ext i; rfl
    have hz : stateProjIso (zeroKet (n + 3)) (zeroKet 2) = zeroKet ((n + 1) + 4) := by
      rw [zeroKet_eq_ket, zeroKet_eq_ket, zeroKet_eq_ket, stateProjIso_ket]
      congr 1; ext q
      by_cases hq : q.val < n + 3
      · have : q = Fin.castAdd 2 ⟨q.val, hq⟩ := Fin.ext rfl; rw [this, Fin.append_left]
      · have : q = Fin.natAdd (n + 3) ⟨q.val - (n + 3), by omega⟩ := Fin.ext (by simp; omega)
        rw [this, Fin.append_right]
    rw [hcast_eq, hz, LayeredCircuit.toCLM_apply] at h1
    change Ψe.eval (zeroKet ((n + 1) + 4)) = ψ'
    rw [h1, zeroKet_eq_ket (n + 3), hΨeval, psiState_eq hn]
    ext y
    rw [stateProjIso_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul]
    simp only [G', B', withZeroAnc_apply, zeroKet_eq_ket, ket_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hiff : ((∀ j : Fin 2, y (Fin.castAdd 2 ⟨n + 1 + j.val, by omega⟩) = false) ∧
        (fun j : Fin 2 => y (Fin.natAdd (n + 3) j)) = fun _ => false) ↔
        ∀ j : Fin 4, y ⟨n + 1 + j.val, by omega⟩ = false := by
      constructor
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j.val < 2
        · simpa using h1 ⟨j.val, hj⟩
        · have := congrFun h2 ⟨j.val - 2, by omega⟩
          have heq : Fin.natAdd (n + 3) (⟨j.val - 2, by omega⟩ : Fin 2) =
              ⟨n + 1 + j.val, by omega⟩ := Fin.ext (by simp; omega)
          rwa [heq] at this
      · intro hall
        refine ⟨fun j => hall ⟨j.val, by omega⟩, funext fun j => ?_⟩
        have := hall ⟨2 + j.val, by omega⟩
        have heq : Fin.natAdd (n + 3) j = ⟨n + 1 + (2 + j.val), by omega⟩ :=
          Fin.ext (by simp; omega)
        rwa [heq]
    by_cases h4 : ∀ j : Fin 4, y ⟨n + 1 + j.val, by omega⟩ = false
    · rcases hiff.mpr h4 with ⟨h2a, h2b⟩
      rw [ite_eq_left h2a, ite_eq_left h2b, ite_eq_left h4, ite_eq_left h4, mul_one]
      rfl
    · rw [ite_eq_right h4, ite_eq_right h4, mul_zero, mul_zero, add_zero]
      by_cases h2a : ∀ j : Fin 2, y (Fin.castAdd 2 ⟨n + 1 + j.val, by omega⟩) = false
      · have h2b : (fun j : Fin 2 => y (Fin.natAdd (n + 3) j)) ≠ fun _ => false :=
          fun h2b => h4 (hiff.mp ⟨h2a, h2b⟩)
        rw [ite_eq_right h2b, mul_zero]
      · rw [ite_eq_right h2a, zero_mul]
  have hSfl_G' : Sfl.eval G' = z • G' := by
    rw [← sum_smul_ket G', map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, LayeredCircuit.eval_single, eval_placedPhase_ket, smul_smul, smul_smul]
    by_cases hs : s ⟨n, by omega⟩ = true
    · rw [ite_eq_left hs, mul_comm]
    · have hG0 : G'.ofLp s = 0 := by
        simp only [G', withZeroAnc_apply, withFlag_apply]
        by_cases hj : ∀ j : Fin 4, s ⟨n + 1 + j.val, by omega⟩ = false
        · rw [ite_eq_left hj]; exact ite_eq_right hs
        · rw [ite_eq_right hj]
      simp [hG0]
  have hSfl_B' : Sfl.eval B' = B' := by
    rw [← sum_smul_ket B', map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, LayeredCircuit.eval_single, eval_placedPhase_ket, smul_smul]
    by_cases hs : s ⟨n, by omega⟩ = false
    · rw [ite_eq_right (by simp [hs]), mul_one]
    · have hB0 : B'.ofLp s = 0 := by
        simp only [B', withZeroAnc_apply, withFlag_apply]
        by_cases hj : ∀ j : Fin 4, s ⟨n + 1 + j.val, by omega⟩ = false
        · rw [ite_eq_left hj]; exact ite_eq_right hs
        · rw [ite_eq_right hj]
      simp [hB0]
  have hS0_sub : ∀ w : Qubits ((n + 1) + 4),
      (∀ s, (s ⟨n + 3, by omega⟩ = true ∨ s ⟨n + 4, by omega⟩ = true) → w.ofLp s = 0) →
      S0.eval w = w + ((z - 1) * inner ℂ (zeroKet ((n + 1) + 4)) w) • zeroKet ((n + 1) + 4) := by
    intro w hw
    have hw0 : inner ℂ (zeroKet ((n + 1) + 4)) w = w.ofLp (fun _ => false) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Finset.sum_eq_single (fun _ => false)]
      · simp [zeroKet_eq_ket, ket_apply]
      · intro s _ hs; simp [zeroKet_eq_ket, ket_apply, hs]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hw0]
    conv_lhs => rw [← sum_smul_ket w, map_sum]
    conv_rhs => arg 1; rw [← sum_smul_ket w]
    ext y
    rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, Finset.sum_apply]
    have hterm : ∀ s : Fin ((n + 1) + 4) → Bool,
        (S0.eval (w.ofLp s • ket s)).ofLp y =
          (w.ofLp s • ket s).ofLp y +
            (if s = fun _ => false then
              (z - 1) * w.ofLp s * (zeroKet ((n + 1) + 4)).ofLp y
            else 0) := by
      intro s
      by_cases hanc : s ⟨n + 3, by omega⟩ = false ∧ s ⟨n + 4, by omega⟩ = false
      · rw [map_smul, hS0eval s hanc.1 hanc.2, smul_smul, PiLp.smul_apply, PiLp.smul_apply,
          smul_eq_mul, smul_eq_mul]
        have hall_iff : (∀ i : Fin (n + 3), s (Fin.castLE (by omega) i) = false) ↔
            s = fun _ => false := by
          constructor
          · intro h; ext q
            by_cases hq : q.val < n + 3
            · exact h ⟨q.val, hq⟩
            · have : q.val = n + 3 ∨ q.val = n + 4 := by omega
              rcases this with h3 | h4
              · have : q = ⟨n + 3, by omega⟩ := Fin.ext h3; rw [this]; exact hanc.1
              · have : q = ⟨n + 4, by omega⟩ := Fin.ext h4; rw [this]; exact hanc.2
          · intro h i; rw [h]
        by_cases hs0 : s = fun _ => false
        · rw [ite_eq_left (hall_iff.mpr hs0), ite_eq_left hs0, hs0, zeroKet_eq_ket]
          change (w.ofLp (fun _ => false) * z) * (ket (fun _ => false)).ofLp y =
            w.ofLp (fun _ => false) * (ket (fun _ => false)).ofLp y +
              (z - 1) * w.ofLp (fun _ => false) * (ket (fun _ => false)).ofLp y
          ring
        · rw [ite_eq_right (mt hall_iff.mp hs0), ite_eq_right hs0]; ring
      · have hs_bad : s ⟨n + 3, by omega⟩ = true ∨ s ⟨n + 4, by omega⟩ = true := by
          cases h3 : s ⟨n + 3, by omega⟩ <;> cases h4 : s ⟨n + 4, by omega⟩ <;> simp_all
        have hws0 : w.ofLp s = 0 := hw s hs_bad
        simp [hws0]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro s _ hs; simp [hs]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hΨe_adj_sub : ∀ w : Qubits ((n + 1) + 4),
      (∀ s, (s ⟨n + 3, by omega⟩ = true ∨ s ⟨n + 4, by omega⟩ = true) → w.ofLp s = 0) →
      ∀ s, (s ⟨n + 3, by omega⟩ = true ∨ s ⟨n + 4, by omega⟩ = true) →
        (Ψe.adjoint.eval w).ofLp s = 0 := by
    intro w hw s hs
    have hmat_adj : (Ψe.adjoint.eval w).ofLp s =
        ∑ x : Fin ((n + 1) + 4) → Bool,
          ((Ψe.adjoint.matrix : Matrix _ _ ℂ) s x) * w.ofLp x := by
      rw [← LayeredCircuit.toCLM_apply, LayeredCircuit.toCLM_eq_matrixToCLM, matrixToCLM_apply]
    rw [hmat_adj]
    apply Finset.sum_eq_zero; intro x _
    have hagree_ne : ∀ y : Fin ((n + 1) + 4) → Bool,
        (y ⟨n + 3, by omega⟩ = false ∧ y ⟨n + 4, by omega⟩ = false) →
        ¬AgreeOff eΨ y s := by
      intro y hy ha
      rcases hs with h3 | h4
      · have := ha ⟨n + 3, by omega⟩ (fun i hi => by
          have := congrArg Fin.val hi; simp [eΨ] at this; omega)
        rw [hy.1, h3] at this; cases this
      · have := ha ⟨n + 4, by omega⟩ (fun i hi => by
          have := congrArg Fin.val hi; simp [eΨ] at this; omega)
        rw [hy.2, h4] at this; cases this
    by_cases hx : x ⟨n + 3, by omega⟩ = true ∨ x ⟨n + 4, by omega⟩ = true
    · rw [hw x hx, mul_zero]
    · have hx0 : x ⟨n + 3, by omega⟩ = false ∧ x ⟨n + 4, by omega⟩ = false := by
        cases h3 : x ⟨n + 3, by omega⟩ <;> cases h4 : x ⟨n + 4, by omega⟩ <;> simp_all
      have hentry : (Ψe.adjoint.matrix : Matrix _ _ ℂ) s x = 0 := by
        have h1 : (Ψe.adjoint.matrix : Matrix _ _ ℂ) s x =
            star ((Ψe.matrix : Matrix _ _ ℂ) x s) := by
          rw [LayeredCircuit.matrix_adjoint]
          exact congrFun (congrFun (Matrix.star_eq_conjTranspose (Ψe.matrix : Matrix _ _ ℂ)) s) x
        rw [h1, LayeredCircuit.matrix_mapWires, ite_eq_right (hagree_ne x hx0), star_zero]
      rw [hentry, zero_mul]
  let Pre := (((Ψe.append Sfl).append Ψe.adjoint).append S0).append Ψe
  have hPre_eval : Pre.eval (zeroKet ((n + 1) + 4)) = cG • G' + cB • B' := by
    simp only [Pre, LayeredCircuit.eval_append, hΨe_zero]
    have hSfl_ψ' : Sfl.eval ψ' = (z * ((Real.sqrt p : ℝ) : ℂ)) • G' +
        ((Real.sqrt (1 - p) : ℝ) : ℂ) • B' := by
      simp only [ψ', map_add, map_smul, hSfl_G', hSfl_B', smul_smul]
      congr 1; rw [mul_comm]
    rw [hSfl_ψ']
    set w := (z * ((Real.sqrt p : ℝ) : ℂ)) • G' + ((Real.sqrt (1 - p) : ℝ) : ℂ) • B'
    have hw_sub : ∀ s, (s ⟨n + 3, by omega⟩ = true ∨ s ⟨n + 4, by omega⟩ = true) →
        w.ofLp s = 0 := by
      intro s hs
      have hnot4 : ¬∀ j : Fin 4, s ⟨n + 1 + j.val, by omega⟩ = false := by
        intro hall
        rcases hs with h3 | h4
        · have h2 := hall ⟨2, by omega⟩
          have heq : (⟨n + 1 + 2, by omega⟩ : Fin ((n + 1) + 4)) = ⟨n + 3, by omega⟩ := Fin.ext rfl
          rw [heq, h3] at h2; cases h2
        · have h2 := hall ⟨3, by omega⟩
          have heq : (⟨n + 1 + 3, by omega⟩ : Fin ((n + 1) + 4)) = ⟨n + 4, by omega⟩ := Fin.ext rfl
          rw [heq, h4] at h2; cases h2
      simp [w, G', B', withZeroAnc_apply, ite_eq_right hnot4]
    rw [hS0_sub (Ψe.adjoint.eval w) (hΨe_adj_sub w hw_sub), map_add, map_smul,
      LayeredCircuit.eval_eval_adjoint, hΨe_zero]
    have hinner_0 : inner ℂ (zeroKet ((n + 1) + 4)) (Ψe.adjoint.eval w) =
        inner ℂ ψ' w := by
      rw [← hΨe_zero, ← LayeredCircuit.toCLM_apply, ← LayeredCircuit.toCLM_apply,
        ← LayeredCircuit.toCLM_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hinner_val : inner ℂ ψ' w = 1 + (z - 1) * (p : ℂ) := by
      have horth_BG : inner ℂ B' G' = 0 := by rw [← inner_conj_symm, horth_GB, map_zero]
      have hGG : inner ℂ G' G' = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm_G']; simp
      have hBB : inner ℂ B' B' = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm_B']; simp
      simp only [ψ', w, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        horth_GB, horth_BG, hGG, hBB, mul_zero, add_zero, zero_add, mul_one,
        Complex.conj_ofReal]
      have hsq1 : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hp_pos)]
      have hsq2 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) =
          ((1 - p : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt h1mp_pos)]
      push_cast at hsq2
      linear_combination z * hsq1 + hsq2
    rw [hinner_0, hinner_val]
    simp only [w, ψ', smul_add, smul_smul, cG, cB]
    ext y
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hnorm_cB : ‖cB‖ = Real.sqrt ε := by
    have hcB_eq : cB = Complex.exp (Complex.I * φ) * (((Real.sqrt (1 - p) * r : ℝ)) : ℂ) := by
      simp only [cB, z, cexp_amp_factor, h1m4p]; push_cast; ring
    rw [hcB_eq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr0)]
    rw [← Real.sqrt_mul (le_of_lt h1mp_pos)]
    congr 1; field_simp [ne_of_gt h1mp_pos]
  have hnorm_sq_sum : ‖cG‖ ^ 2 + ‖cB‖ ^ 2 = 1 := by
    have hnorm1 : ‖cG • G' + cB • B'‖ = 1 := by
      rw [← hPre_eval, LinearIsometryEquiv.norm_map, norm_zeroKet]
    have h1 := norm_add_sq (𝕜 := ℂ) (cG • G') (cB • B')
    have hi : inner ℂ (cG • G') (cB • B') = 0 := by
      rw [inner_smul_left, inner_smul_right, horth_GB, mul_zero, mul_zero]
    rw [hi, RCLike.zero_re, mul_zero, add_zero, hnorm1] at h1
    have h2 : (1 : ℝ) ^ 2 = ‖cG • G'‖ ^ 2 + ‖cB • B'‖ ^ 2 := by simpa [sq] using h1
    rw [norm_smul, norm_smul, hnorm_G', hnorm_B', mul_one, mul_one] at h2
    linarith
  have hnorm_cG : ‖cG‖ = Real.sqrt (1 - ε) := by
    have hsq : ‖cG‖ ^ 2 = 1 - ε := by
      rw [hnorm_cB, Real.sq_sqrt hε0] at hnorm_sq_sum; linarith
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg cG)] at this
  have hu1_mul : u1 * cG = ((Real.sqrt (1 - ε) : ℝ) : ℂ) := by
    rw [← hnorm_cG]; dsimp only [u1]; split_ifs with h
    · simp [h]
    · have hn0 : (‖cG‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      have hsc : star cG * cG = ((‖cG‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp [hn0]; push_cast at hsc; rw [hsc]
  have hu0_mul : u0 * cB = ((Real.sqrt ε : ℝ) : ℂ) := by
    rw [← hnorm_cB]; dsimp only [u0]; split_ifs with h
    · simp [h]
    · have hn0 : (‖cB‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      have hsc : star cB * cB = ((‖cB‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp [hn0]; push_cast at hsc; rw [hsc]
  have hPfix_G' : Pfix.eval G' = u1 • G' := by
    rw [← sum_smul_ket G', map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, LayeredCircuit.eval_single, eval_placedDiag_ket]
    simp only [Function.comp_apply, wire1_apply, smul_smul]
    by_cases hs : s ⟨n, by omega⟩ = true
    · rw [ite_eq_left hs, mul_comm]
    · have hG0 : G'.ofLp s = 0 := by
        simp only [G', withZeroAnc_apply, withFlag_apply]
        by_cases hj : ∀ j : Fin 4, s ⟨n + 1 + j.val, by omega⟩ = false
        · rw [ite_eq_left hj]; exact ite_eq_right hs
        · rw [ite_eq_right hj]
      simp [hG0]
  have hPfix_B' : Pfix.eval B' = u0 • B' := by
    rw [← sum_smul_ket B', map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, LayeredCircuit.eval_single, eval_placedDiag_ket]
    simp only [Function.comp_apply, wire1_apply, smul_smul]
    by_cases hs : s ⟨n, by omega⟩ = false
    · rw [ite_eq_right (by simp [hs]), mul_comm]
    · have hB0 : B'.ofLp s = 0 := by
        simp only [B', withZeroAnc_apply, withFlag_apply]
        by_cases hj : ∀ j : Fin 4, s ⟨n + 1 + j.val, by omega⟩ = false
        · rw [ite_eq_left hj]; exact ite_eq_right hs
        · rw [ite_eq_right hj]
      simp [hB0]
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [C, Ψe, Sfl, Pfix, LayeredCircuit.depth_append, LayeredCircuit.depth_mapWires,
      LayeredCircuit.depth_single, LayeredCircuit.depth_adjoint]; omega
  · simp only [C, Ψe, Sfl, Pfix, LayeredCircuit.size_append, LayeredCircuit.size_mapWires,
      LayeredCircuit.size_single, LayeredCircuit.size_adjoint]; omega
  · rw [show C = Pre.append Pfix from rfl, LayeredCircuit.eval_append, hPre_eval,
      map_add, map_smul, map_smul, hPfix_G', hPfix_B', smul_smul, smul_smul,
      mul_comm cG u1, mul_comm cB u0, hu1_mul, hu0_mul]
    ext y
    simp only [G', B', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, withZeroAnc_apply]
    by_cases hj : ∀ j : Fin 4, y ⟨n + 1 + j.val, by omega⟩ = false
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]; ring

/-- For every `n ≥ 1`, `2^{-n} ≤ 1 - overlapProb n` (so `ε = 2^{-n}` lies in the exact
single-step amplitude amplification range, yielding an exact SPUE of `X_n = (1 - 2^{-n}) L_n`). -/
theorem two_pow_inv_le_one_sub_overlapProb {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ)⁻¹) ^ n ≤ 1 - overlapProb n := by
  by_cases hn1 : n = 1
  · subst hn1; rw [overlapProb_one]; norm_num
  · have hn2 : 2 ≤ n := by omega
    have hpow : ((2 : ℝ)⁻¹) ^ n ≤ ((2 : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hn2
    have hhi := overlapProb_le_two_thirds hn
    linarith

/-- **Corollary (Appendix B.4, `main.tex` lines 946–951)**:
For any `n ≥ 1` and `δ ∈ (0, 1)`, there exists a circuit `Ψ_n^δ` of logarithmic depth and linear
size (using 3 calls to `Ψ_n / Ψ_n†`, i.e., `O(1) ≤ O(log(1/δ))`) and `ε ∈ [0, δ]` (in fact `ε = 0`)
and a unit state `|γ⟩ ⊥ |β_n⟩` such that
`Ψ_n^δ |0⟩ = √(1 - ε) |β_n⟩|1⟩|0^4⟩ + √ε |γ⟩|0⟩|0^4⟩`. -/
theorem cor_amp_psi {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    ∃ C : LayeredCircuit ((n + 1) + 4),
      ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ δ ∧
      ∃ γ : Qubits n, ‖γ‖ = 1 ∧ inner ℂ (betaState n) γ = 0 ∧
      C.depth ≤ 510 * Nat.clog 2 n + 36 * Nat.log 2 (n + 3) + 465 ∧
      C.size ≤ 361 * n + 411 ∧
      C.eval (zeroKet ((n + 1) + 4)) =
        withZeroAnc
          (((Real.sqrt (1 - ε) : ℝ) : ℂ) • withFlag (betaState n) true +
            ((Real.sqrt ε : ℝ) : ℂ) • withFlag γ false) 4 := by
  have h1mp : 0 ≤ 1 - overlapProb n := by linarith [overlapProb_le_two_thirds hn]
  rcases exists_circuitPsiExact hn (le_refl 0) h1mp with ⟨C, hd, hs, heval⟩
  exact ⟨C, 0, le_refl 0, le_of_lt hδ0, gammaState n, norm_gammaState hn,
    inner_betaState_gammaState n, hd, hs, heval⟩

/-- **Corollary (Appendix B.4, `main.tex` lines 953–955)**:
For any `n ≥ 1` and `ε ∈ [0, 1 - p_n]`, `(Ψ_n^{ε†} S_n Ψ_n^ε, |0⟩)` is an isometric SPUE of
`1 - 2(1 - ε) L_n` in logarithmic depth and linear size. -/
theorem cor_amp_spue_aff {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 - overlapProb n) :
    ∃ U : LayeredCircuit ((2 * n + 5) + n),
      U.depth ≤ 1020 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 2 * Nat.clog 2 (n + 1) + 931 ∧
      U.size ≤ 725 * n + 822 ∧
      IsIsoSPUE U.toCLM (stateProjIso (zeroKet (2 * n + 5)))
        (1 - ((2 * (1 - ε) : ℝ) : ℂ) • matrixToCLM (linearOp n)) := by
  rcases exists_circuitPsiExact hn hε0 hε1 with ⟨Ψ, hΨd, hΨs, hΨeval⟩
  have hp0 : 0 ≤ 1 - ε := by linarith [overlapProb_nonneg n]
  have hp1 : 1 - ε ≤ 1 := by linarith
  have hΨeval' : Ψ.eval (zeroKet ((n + 1) + 4)) =
      withZeroAnc
        (((Real.sqrt (1 - ε) : ℝ) : ℂ) • withFlag (betaState n) true +
          ((Real.sqrt (1 - (1 - ε)) : ℝ) : ℂ) • withFlag (gammaState n) false) 4 := by
    rwa [show 1 - (1 - ε) = ε by ring]
  rcases exists_spue_aff_from_prep (k := 4) hn hp0 hp1 (norm_gammaState hn) Ψ hΨeval' with
    ⟨U, hUd, hUs, hSPUE⟩
  exact exists_spue_castAnc (by omega) ⟨U, by omega, by omega, hSPUE⟩

/-- **Corollary `cor:1mepsLn` (`main.tex` lines 957–962)**:
For any `n ≥ 1` and `ε ∈ [0, 1 - p_n]`, there exist log-depth, linear-size Hermitian unitary
circuits `U_ctrl` and `U_lin = (H ⊗ 1) U_ctrl (H ⊗ 1)` on `(1 + (2n + 5)) + n` qubits (`2n + 6`
ancillae) realizing isometric SPUEs of `(1 - ε) L_n` projected onto `|+⟩|0⟩` and `|0⟩`
respectively. -/
theorem cor_amp_spue_linear {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 - overlapProb n) :
    ∃ U_ctrl : LayeredCircuit ((1 + (2 * n + 5)) + n),
      let H0 :=
        LayeredCircuit.single (placed1 Gate.hadamard (0 : Fin ((1 + (2 * n + 5)) + n))) (by simp)
      let U_lin := (H0.append U_ctrl).append H0
      U_ctrl.depth ≤ 1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 934 ∧
      U_ctrl.size ≤ 725 * n + 823 ∧
      U_lin.depth ≤ 1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 936 ∧
      U_lin.size ≤ 725 * n + 825 ∧
      IsIsoSPUE U_ctrl.toCLM (stateProjIso (plusZeroState (2 * n + 5)))
        (((1 - ε : ℝ) : ℂ) • matrixToCLM (linearOp n)) ∧
      IsIsoSPUE U_lin.toCLM (stateProjIso (zeroKet (1 + (2 * n + 5))))
        (((1 - ε : ℝ) : ℂ) • matrixToCLM (linearOp n)) := by
  rcases exists_circuitPsiExact hn hε0 hε1 with ⟨Ψ, hΨd, hΨs, hΨeval⟩
  have hp0 : 0 ≤ 1 - ε := by linarith [overlapProb_nonneg n]
  have hp1 : 1 - ε ≤ 1 := by linarith
  have hΨeval' : Ψ.eval (zeroKet ((n + 1) + 4)) =
      withZeroAnc
        (((Real.sqrt (1 - ε) : ℝ) : ℂ) • withFlag (betaState n) true +
          ((Real.sqrt (1 - (1 - ε)) : ℝ) : ℂ) • withFlag (gammaState n) false) 4 := by
    rwa [show 1 - (1 - ε) = ε by ring]
  rcases exists_spue_linear_from_prep (k := 4) hn hp0 hp1 (norm_gammaState hn) Ψ hΨeval' with
    ⟨U_ctrl, hcd, hcs, hld, hls, hS1, hS2⟩
  exact exists_spue_linear_castAnc (a₂ := 2 * n + 5)
    (dc := 1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 934) (sc := 725 * n + 823)
    (dl := 1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 936) (sl := 725 * n + 825) (by omega)
    ⟨U_ctrl, by omega, by omega, by omega, by omega, hS1, hS2⟩

/-- **Theorem 1 (Informal, `main.tex` lines 135–141) — Exact block-encoding of `X_n = ∑ x |x⟩⟨x|`**:
For every `n ≥ 1`, taking `ε = 2^{-n} ≤ 1 - p_n` gives an exact Hermitian unitary block-encoding
`U` of `positionOp n = ∑_{x ∈ B_n} x |x⟩⟨x|` with normalization `1` (`O(log n)` depth, `O(n)`
size, `2n + 6` ancillae). (Equivalently, `thm_formal_linear_spue` directly block-encodes `X_n`
without amplitude amplification with normalization `(p_n (1 - 2^{-n}))^{-1} ∈ [3 / 2, 6]`.) -/
theorem thm_informal_position_be {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : LayeredCircuit ((2 * n + 6) + n),
      U.depth ≤ 1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 936 ∧
      U.size ≤ 725 * n + 825 ∧
      IsIsoSPUE U.toCLM (stateProjIso (zeroKet (2 * n + 6)))
        (matrixToCLM (positionOp n)) := by
  have hε0 : 0 ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
  have hε1 : ((2 : ℝ)⁻¹) ^ n ≤ 1 - overlapProb n := two_pow_inv_le_one_sub_overlapProb hn
  rcases cor_amp_spue_linear hn hε0 hε1 with ⟨U_ctrl, _, _, hld, hls, _, hS2⟩
  have hpos : 0 < 1 - ((2 : ℝ)⁻¹) ^ n := by
    have : ((2 : ℝ)⁻¹) ^ n ≤ 2⁻¹ := by
      calc ((2 : ℝ)⁻¹) ^ n ≤ ((2 : ℝ)⁻¹) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hn
        _ = 2⁻¹ := pow_one _
    linarith
  have hX : (((1 - ((2 : ℝ)⁻¹) ^ n : ℝ) : ℂ)) • matrixToCLM (linearOp n) =
      matrixToCLM (positionOp n) := by
    rw [← matrixToCLM_smul]
    congr 1; ext y x
    rw [Matrix.smul_apply, linearOp_apply, positionOp_apply, smul_eq_mul]
    by_cases h : y = x
    · rw [ite_eq_left h, ite_eq_left h, ← Complex.ofReal_mul]
      congr 1; rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hX] at hS2
  exact exists_spue_castAnc (by omega) ⟨_, hld, hls, hS2⟩

/-! ### Controlled Linear SPUE & Controlled Reflection for Log-Depth GQET -/

/-- Doubly-controlled negative selection `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ C_neg(S_n)` with outer GQSP
control wire `0` and temporary clean ancilla wire `1` (wires `2` = linear control `c0`,
`3..n+2` = ctrl reg, `n+3` = flag, `n+4..2n+3` = fanout ancillae, `2n+4..3n+3` = target),
in depth `≤ 2 * Nat.clog 2 n + 6` and size `= 3 * n + 3`. -/
theorem prop_doublyCtrlNegSelectOp {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : LayeredCircuit ((2 * n + 4) + n),
      C.depth ≤ 2 * Nat.clog 2 n + 6 ∧
      C.size = 3 * n + 3 ∧
      ∀ s : Fin ((2 * n + 4) + n) → Bool,
        s ⟨1, by omega⟩ = false →
        (∀ j : Fin n, s ⟨n + 4 + j.val, by omega⟩ = false) →
        C.eval (ket s) =
          (if s ⟨0, by omega⟩ && s ⟨2, by omega⟩ then
            -selectPhase n (fun q =>
              if h : q.val < n + 1 then s ⟨3 + q.val, by omega⟩
              else s ⟨2 * n + 4 + (q.val - (n + 1)), by omega⟩)
          else 1) • ket s := by
  let g : Fin ((2 * n + 4) + n) := ⟨0, by omega⟩
  let tmp : Fin ((2 * n + 4) + n) := ⟨1, by omega⟩
  let c0 : Fin ((2 * n + 4) + n) := ⟨2, by omega⟩
  let fl : Fin ((2 * n + 4) + n) := ⟨n + 3, by omega⟩
  let a0 : Fin ((2 * n + 4) + n) := ⟨n + 4, by omega⟩
  let tof1 : ClassicalCircuit ((2 * n + 4) + n) :=
    ClassicalCircuit.single (.toffoli g c0 tmp
      (fun h => by have := congrArg Fin.val h; simp [g, c0] at this)
      (fun h => by have := congrArg Fin.val h; simp [g, tmp] at this)
      (fun h => by have := congrArg Fin.val h; simp [c0, tmp] at this))
  let tof2 : ClassicalCircuit ((2 * n + 4) + n) :=
    ClassicalCircuit.single (.toffoli tmp fl a0
      (fun h => by have := congrArg Fin.val h; simp [tmp, fl] at this)
      (fun h => by have := congrArg Fin.val h; simp [tmp, a0] at this)
      (fun h => by have := congrArg Fin.val h; simp [fl, a0] at this))
  let restAncs : List (Fin ((2 * n + 4) + n)) :=
    (List.finRange (n - 1)).map fun j => ⟨n + 5 + j.val, by omega⟩
  have hrest_len : restAncs.length = n - 1 := by simp [restAncs]
  have hnd : (a0 :: restAncs).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hm; rcases List.mem_map.mp hm with ⟨j, _, hj⟩
      have := congrArg Fin.val hj; simp [a0] at this; omega
    · exact (List.nodup_finRange (n - 1)).map fun i j hij =>
        Fin.ext (by have := congrArg Fin.val hij; simp at this; omega)
  rcases exists_fanoutTree a0 restAncs hnd with ⟨F, hFd, hFs, _, _, hFrun⟩
  let Prep := (tof1.append tof2).append F
  let a : Fin n → Fin ((2 * n + 4) + n) := fun j => ⟨n + 4 + j.val, by omega⟩
  let c : Fin n → Fin ((2 * n + 4) + n) := fun j => ⟨3 + j.val, by omega⟩
  let t : Fin n → Fin ((2 * n + 4) + n) := fun j => ⟨2 * n + 4 + j.val, by omega⟩
  have hdisj : ∀ j : Fin n, a j ≠ c j ∧ a j ≠ t j ∧ c j ≠ t j := fun j =>
    ⟨fun h => by have := congrArg Fin.val h; simp [a, c] at this,
     fun h => by have := congrArg Fin.val h; simp [a, t] at this; omega,
     fun h => by have := congrArg Fin.val h; simp [c, t] at this⟩
  have hpair : ∀ i j : Fin n, i ≠ j →
      a i ≠ a j ∧ a i ≠ c j ∧ a i ≠ t j ∧
      c i ≠ a j ∧ c i ≠ c j ∧ c i ≠ t j ∧
      t i ≠ a j ∧ t i ≠ c j ∧ t i ≠ t j := fun i j hij => by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact fun h => by have := congrArg Fin.val h; simp [a, c, t] at this; omega
  let Lccz := LayeredCircuit.ofLayer (cczLayerAux n a c t hdisj hpair)
  let CZg := LayeredCircuit.single
    (placedCZ g c0 (fun h => by have := congrArg Fin.val h; simp [g, c0] at this)) (by simp)
  let C := ((Prep.toLayeredCircuit.append Lccz).append Prep.reverse.toLayeredCircuit).append CZg
  have hLccz_eval : ∀ x : Fin ((2 * n + 4) + n) → Bool,
      Lccz.eval (ket x) =
        (∏ i : Fin n, if x (a i) && x (c i) && x (t i) then (-1 : ℂ) else 1) • ket x :=
    fun x => eval_cczLayerAux_ket n a c t hdisj hpair x
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [C, Prep, tof1, tof2, Lccz, CZg, LayeredCircuit.depth_append,
      ClassicalCircuit.depth_toLayeredCircuit, ClassicalCircuit.depth_append,
      ClassicalCircuit.depth_single, LayeredCircuit.depth_ofLayer, LayeredCircuit.depth_single,
      ClassicalCircuit.depth_reverse]
    rw [hrest_len] at hFd
    have hcl : Nat.clog 2 (n - 1 + 1) = Nat.clog 2 n := by congr 1; omega
    rw [hcl] at hFd; omega
  · simp only [C, Prep, tof1, tof2, Lccz, CZg, LayeredCircuit.size_append,
      ClassicalCircuit.size_toLayeredCircuit, ClassicalCircuit.size_append,
      ClassicalCircuit.size_single, LayeredCircuit.size_ofLayer, LayeredCircuit.size_single,
      ClassicalCircuit.size_reverse, cczLayerAux_gates_length]
    rw [hrest_len] at hFs; omega
  · intro s htmp hanc
    have ha0 : s a0 = false := hanc ⟨0, hn⟩
    have ha0_not_rest : a0 ∉ restAncs := (List.nodup_cons.mp hnd).1
    have hrest_zero : ∀ q ∈ restAncs, s q = false := by
      intro q hq; rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
      convert hanc ⟨1 + j.val, by omega⟩ using 2
      apply Fin.ext; simp; omega
    have h1 : tof1.run s = Function.update s tmp (s g && s c0) := by
      simp only [tof1, ClassicalCircuit.run_single, ClassicalGate.step_toffoli]
      rw [show s tmp = false from htmp, Bool.false_xor]
    have h2 : (tof1.append tof2).run s =
        Function.update (Function.update s tmp (s g && s c0)) a0 ((s g && s c0) && s fl) := by
      simp only [ClassicalCircuit.run_append, h1, tof2, ClassicalCircuit.run_single,
        ClassicalGate.step_toffoli]
      rw [Function.update_self,
        Function.update_of_ne (fun h => by
          have hv : (n + 4 : ℕ) = 1 := congrArg Fin.val h; omega),
        Function.update_of_ne (fun h => by
          have hv : (n + 3 : ℕ) = 1 := congrArg Fin.val h; omega),
        ha0, Bool.false_xor]
    have hPrep_run : Prep.run s = fun q =>
        if ∃ j : Fin n, q = a j then (s g && s c0) && s fl
        else if q = tmp then s g && s c0
        else s q := by
      simp only [Prep, ClassicalCircuit.run_append, h2]
      rw [hFrun _ (fun q hq => by
        have hq_ne_a0 : q ≠ a0 := fun h => ha0_not_rest (by rwa [← h])
        have hq_ne_tmp : q ≠ tmp := fun h => by
          rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
          have := congrArg Fin.val h; dsimp only [tmp] at this; omega
        rw [Function.update_of_ne hq_ne_a0, Function.update_of_ne hq_ne_tmp]
        exact hrest_zero q hq)]
      rw [Function.update_self]
      ext q
      by_cases hqa0 : q = a0
      · subst hqa0
        have hex : ∃ j : Fin n, a0 = a j := ⟨⟨0, hn⟩, by simp [a0, a]⟩
        rw [ite_eq_right ha0_not_rest, Function.update_self, ite_eq_left hex]
      · by_cases hqrest : q ∈ restAncs
        · rcases List.mem_map.mp hqrest with ⟨j, _, rfl⟩
          have hex : ∃ i : Fin n, (⟨n + 5 + j.val, by omega⟩ : Fin ((2 * n + 4) + n)) = a i :=
            ⟨⟨1 + j.val, by omega⟩, Fin.ext (by simp [a]; omega)⟩
          rw [ite_eq_left hqrest, ite_eq_left hex]
        · have hnex : ¬∃ i : Fin n, q = a i := by
            rintro ⟨i, rfl⟩
            cases hi : i.val with
            | zero => apply hqa0; apply Fin.ext; simp [a, a0, hi]
            | succ m =>
              apply hqrest
              refine List.mem_map.mpr ⟨⟨m, by omega⟩, List.mem_finRange _, ?_⟩
              apply Fin.ext; simp [a, hi]; omega
          rw [ite_eq_right hqrest, Function.update_of_ne hqa0, ite_eq_right hnex]
          by_cases hqt : q = tmp
          · subst hqt; simp
          · simp [hqt]
    simp only [C, CZg, LayeredCircuit.eval_append, Prep.eval_toLayeredCircuit_ket]
    rw [hLccz_eval, map_smul, Prep.reverse.eval_toLayeredCircuit_ket, Prep.run_reverse_run,
      map_smul, LayeredCircuit.eval_single, eval_placedCZ_ket, smul_smul]
    congr 1
    rw [hPrep_run]
    have ha_ex : ∀ j : Fin n, ∃ i : Fin n, a j = a i := fun j => ⟨j, rfl⟩
    have hc_nex : ∀ j : Fin n, ¬∃ i : Fin n, c j = a i := by
      rintro j ⟨i, hi⟩; have := congrArg Fin.val hi; simp [c, a] at this; omega
    have ht_nex : ∀ j : Fin n, ¬∃ i : Fin n, t j = a i := by
      rintro j ⟨i, hi⟩; have := congrArg Fin.val hi; simp [t, a] at this; omega
    have hc_ntmp : ∀ j : Fin n, c j ≠ tmp :=
      fun j h => by have := congrArg Fin.val h; dsimp only [c, tmp] at this; omega
    have ht_ntmp : ∀ j : Fin n, t j ≠ tmp :=
      fun j h => by have := congrArg Fin.val h; simp [t, tmp] at this; omega
    cases hgc : s g && s c0
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, Bool.false_and]
      apply Finset.prod_eq_one; intro j _; simp [ha_ex j]
    · simp only [↓reduceIte, Bool.true_and]
      rw [selectPhase_apply]
      have hfl_eq : (if h : n < n + 1 then s ⟨3 + n, by omega⟩
          else s ⟨2 * n + 4 + (n - (n + 1)), by omega⟩) = s fl := by
        rw [dite_eq_left (by omega)]; congr 1; apply Fin.ext; simp [fl]; omega
      simp only [hfl_eq]
      cases hfl : s fl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : (∏ i : Fin n,
            if (if ∃ j, a i = a j then false else if a i = tmp then true else s (a i)) &&
              (if ∃ j, c i = a j then false else if c i = tmp then true else s (c i)) &&
              (if ∃ j, t i = a j then false else if t i = tmp then true else s (t i))
            then (-1 : ℂ) else 1) = 1 :=
          Finset.prod_eq_one fun i _ => by simp [ha_ex i]
        rw [h1]; ring
      · simp only [↓reduceIte, mul_neg, mul_one]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hj1 : j.val < n + 1 := by omega
        have hj2 : ¬(n + 1 + j.val ≤ n) := by omega
        simp [ha_ex j, hc_nex j, ht_nex j, hc_ntmp j, ht_ntmp j, hj1, hj2, c, t]

/-- Controlled reflection `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ (2 |0^m⟩⟨0^m| - I)` acting on `1 + (m + 2)` qubits
(wire `0` = control `g`, wires `1..m` = reflection register `u`, wires `m+1..m+2` = two clean
ancillae) in depth `≤ 36 * Nat.log 2 (m + 1) + 28` and size `≤ 28 * (m + 1) + 28`. -/
theorem exists_ctrlReflectZero (m : ℕ) :
    ∃ C : LayeredCircuit (1 + (m + 2)),
      C.depth ≤ 36 * Nat.log 2 (m + 1) + 28 ∧
      C.size ≤ 28 * (m + 1) + 28 ∧
      ∀ s : Fin (1 + (m + 2)) → Bool,
        s ⟨m + 1, by omega⟩ = false →
        s ⟨m + 2, by omega⟩ = false →
        C.eval (ket s) =
          (if s ⟨0, by omega⟩ then
            if ∀ i : Fin m, s ⟨1 + i.val, by omega⟩ = false then (1 : ℂ) else -1
          else 1) • ket s := by
  rcases exists_mcPhaseLogDepth (m + 1) Real.pi with ⟨P, hPd, hPs, hPeval⟩
  let eP : Fin ((m + 1) + 2) ↪ Fin (1 + (m + 2)) :=
    ⟨fun q => ⟨q.val, by omega⟩, fun x y h => Fin.ext (by
      have := congrArg Fin.val h; simpa using this)⟩
  let P' : LayeredCircuit (1 + (m + 2)) := P.mapWires eP
  let X0 : LayeredCircuit (1 + (m + 2)) := LayeredCircuit.single (placedX ⟨0, by omega⟩) (by simp)
  let Z0 : LayeredCircuit (1 + (m + 2)) := LayeredCircuit.single (placedZ ⟨0, by omega⟩) (by simp)
  let C := ((X0.append P').append X0).append Z0
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [C, X0, Z0, P', LayeredCircuit.depth_append, LayeredCircuit.depth_single,
      LayeredCircuit.depth_mapWires]; omega
  · simp only [C, X0, Z0, P', LayeredCircuit.size_append, LayeredCircuit.size_single,
      LayeredCircuit.size_mapWires]; omega
  · intro s ha1 ha2
    let s1 := Function.update s ⟨0, by omega⟩ (!s ⟨0, by omega⟩)
    have heP : ∀ q : Fin ((m + 1) + 2), eP q = ⟨q.val, by omega⟩ := fun _ => rfl
    have hP'_s1 : P'.eval (ket s1) =
        (if ∀ i : Fin (m + 1), s1 ⟨i.val, by omega⟩ = false then (-1 : ℂ) else 1) • ket s1 := by
      have ha1' : (s1 ∘ eP) ⟨m + 1, by omega⟩ = false := by
        dsimp only [Function.comp_apply, s1]; rw [heP]
        rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this)]
        exact ha1
      have ha2' : (s1 ∘ eP) ⟨m + 2, by omega⟩ = false := by
        dsimp only [Function.comp_apply, s1]; rw [heP]
        rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this)]
        exact ha2
      have hPe := hPeval (s1 ∘ eP) ha1' ha2'
      have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by
        rw [mul_comm]; exact Complex.exp_pi_mul_I
      rw [hexp] at hPe
      ext w
      rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, PiLp.smul_apply,
        smul_eq_mul, ket_apply]
      have hmat : ∀ z : Fin ((m + 1) + 2) → Bool,
          (P.matrix : Matrix _ _ ℂ) z (s1 ∘ eP) =
            if z = s1 ∘ eP then
              if ∀ i : Fin (m + 1), (s1 ∘ eP) (Fin.castLE (by omega) i) = false then
                (-1 : ℂ)
              else 1
            else 0 := by
        intro z
        have := congrArg (fun u : Qubits _ => u.ofLp z) hPe
        rw [LayeredCircuit.eval_ket_apply, PiLp.smul_apply, smul_eq_mul, ket_apply] at this
        simpa [mul_ite] using this
      have hagree : AgreeOff eP w s1 := fun q hq => (hq ⟨q.val, by omega⟩ (Fin.ext rfl)).elim
      rw [ite_eq_left hagree, hmat (w ∘ eP)]
      have hiff : w ∘ eP = s1 ∘ eP ↔ w = s1 := by
        constructor
        · intro h; ext q; exact congrFun h ⟨q.val, by omega⟩
        · intro h; rw [h]
      by_cases hw : w = s1
      · rw [ite_eq_left (hiff.mpr hw), ite_eq_left hw, mul_one]; rfl
      · rw [ite_eq_right (mt hiff.mp hw), ite_eq_right hw, mul_zero]
    simp only [C, LayeredCircuit.eval_append]
    have hX0_s : X0.eval (ket s) = ket s1 := by
      simp only [X0, LayeredCircuit.eval_single, eval_placedX_ket, s1]
    rw [hX0_s, hP'_s1, map_smul, map_smul]
    simp only [X0, Z0, LayeredCircuit.eval_single, eval_placedX_ket, eval_placedZ_ket]
    have hs1_inv : Function.update s1 ⟨0, by omega⟩ (!s1 ⟨0, by omega⟩) = s := by
      ext q; by_cases hq : q = ⟨0, by omega⟩
      · subst hq; simp [s1]
      · simp [s1]
    rw [hs1_inv, smul_smul]
    congr 1
    cases hs0 : s ⟨0, by omega⟩
    · have hnot : ¬∀ i : Fin (m + 1), s1 ⟨i.val, by omega⟩ = false := by
        intro hall
        have h0 := hall ⟨0, by omega⟩
        dsimp only [s1] at h0
        rw [Function.update_self, hs0] at h0
        cases h0
      simp [hnot]
    · have hiff : (∀ i : Fin (m + 1), s1 ⟨i.val, by omega⟩ = false) ↔
          ∀ i : Fin m, s ⟨1 + i.val, by omega⟩ = false := by
        constructor
        · intro h i
          have := h ⟨1 + i.val, by omega⟩
          simpa [s1, Function.update_of_ne (show (⟨1 + i.val, by omega⟩ : Fin (1 + (m + 2))) ≠
            ⟨0, by omega⟩ by simp [Fin.ext_iff])] using this
        · intro h i
          rcases Nat.eq_zero_or_pos i.val with hi | hi
          · have h0 : (⟨i.val, by omega⟩ : Fin (1 + (m + 2))) = ⟨0, by omega⟩ := Fin.ext hi
            rw [h0]; dsimp only [s1]; rw [Function.update_self, hs0]; rfl
          · have hk : (⟨i.val, by omega⟩ : Fin (1 + (m + 2))) = ⟨1 + (i.val - 1), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hk]
            simpa [s1, Function.update_of_ne
              (show (⟨1 + (i.val - 1), by omega⟩ : Fin (1 + (m + 2))) ≠ ⟨0, by omega⟩ by
                simp [Fin.ext_iff])] using h ⟨i.val - 1, by omega⟩
      by_cases hall : ∀ i : Fin m, s ⟨1 + i.val, by omega⟩ = false
      · simp [hiff.mpr hall, hall]
      · simp [mt hiff.mp hall, hall]

end

end Papers.arxiv_2603_16527
