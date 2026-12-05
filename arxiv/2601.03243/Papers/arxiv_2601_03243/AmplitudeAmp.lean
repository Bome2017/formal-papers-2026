module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2601_03243.Gadgets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Amplitude Amplification in Constant Depth

This module formalizes exact amplitude amplification (`thm_flag_grover`, `arXiv:2601.03243`,
Theorem `thm:flag_grover` and Appendix A) and the nekomata amplitude amplification lemma
(`nekomata_of_approx_nekomata`, proof of Corollaries `cor:exact_qac0` and `cor:exact_qtc0`).

## Main results

* `Papers.arxiv_2601_03243.thm_flag_grover`: exact amplitude amplification in depth $O(dk)$ and
  size $O(sk)$ over any inverse-closed gate set containing $\mathsf{QAC}$.
* `Papers.arxiv_2601_03243.nekomata_of_approx_nekomata`: exact $n$-qubit nekomata preparation
  from any constant-overlap approximate nekomata circuit.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset


/-- Inner-product helper for orthogonal tensor states `|ψ₀⟩|0⟩` and `|ψ₁⟩|1⟩`. -/
private theorem zero_coord_dagger_orthogonal {n : ℕ} (V : LayeredCircuit (n + 1))
    {ψ₀ ψ₁ : Qubits n} (h0 : ‖ψ₀‖ = 1) (h1 : ‖ψ₁‖ = 1) {θ : ℝ}
    (hV : V.run (zeroStr (n + 1)) =
      (Real.sin θ : ℂ) • tensorState ψ₀ (ket (zeroStr 1)) +
        (Real.cos θ : ℂ) • tensorState ψ₁ (ket (oneStr 1))) :
    (V.dagger.eval
      ((Real.cos θ : ℂ) • tensorState ψ₀ (ket (zeroStr 1)) -
        (Real.sin θ : ℂ) • tensorState ψ₁ (ket (oneStr 1)))).ofLp (zeroStr (n + 1)) = 0 := by
  let α₁ : Qubits (n + 1) :=
    (Real.sin θ : ℂ) • tensorState ψ₀ (ket (zeroStr 1)) +
      (Real.cos θ : ℂ) • tensorState ψ₁ (ket (oneStr 1))
  let β₁ : Qubits (n + 1) :=
    (Real.cos θ : ℂ) • tensorState ψ₀ (ket (zeroStr 1)) -
      (Real.sin θ : ℂ) • tensorState ψ₁ (ket (oneStr 1))
  have hinner_eq : inner ℂ (ket (zeroStr (n + 1))) (V.dagger.eval β₁) =
      (V.dagger.eval β₁).ofLp (zeroStr (n + 1)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single (zeroStr (n + 1))]
    · simp [ket_apply]
    · intro y _ hy; simp [ket_apply, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hinner_eq]
  have hiso : inner ℂ (ket (zeroStr (n + 1))) (V.dagger.eval β₁) =
      inner ℂ (V.eval (ket (zeroStr (n + 1)))) (V.eval (V.dagger.eval β₁)) :=
    (V.eval.inner_map_map _ _).symm
  rw [hiso, LayeredCircuit.eval_eval_dagger, ← LayeredCircuit.run_eq_eval_ket, hV]
  change inner ℂ α₁ β₁ = 0
  have horth :
      inner ℂ (tensorState ψ₀ (ket (zeroStr 1))) (tensorState ψ₁ (ket (oneStr 1))) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp only [tensorState_apply, ket_apply]
    by_cases hz : (splitBits z).2 = zeroStr 1
    · have hne : (splitBits z).2 ≠ oneStr 1 := by
        rw [hz]; intro h; have := congrFun h 0; simp at this
      simp [hne]
    · simp [hz]
  have horth' :
      inner ℂ (tensorState ψ₁ (ket (oneStr 1))) (tensorState ψ₀ (ket (zeroStr 1))) = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hn0 : inner ℂ (tensorState ψ₀ (ket (zeroStr 1))) (tensorState ψ₀ (ket (zeroStr 1))) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_tensorState, h0, norm_ket]; norm_num
  have hn1 : inner ℂ (tensorState ψ₁ (ket (oneStr 1))) (tensorState ψ₁ (ket (oneStr 1))) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_tensorState, h1, norm_ket]; norm_num
  simp only [α₁, β₁, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
    horth, horth', hn0, hn1, mul_zero, mul_one, zero_add, add_zero, Complex.conj_ofReal]
  ring

/-- **Exact Amplitude Amplification in Constant Depth** (`arXiv:2601.03243`, Theorem
`thm:flag_grover` and Appendix A): if a depth-`d`, gate-count-`g` circuit `V` over an
inverse-closed gate set `B ⊇ QACGateSet` satisfies
`V |0^n⟩|0⟩ = sin θ |ψ₀⟩|0⟩ + cos θ |ψ₁⟩|1⟩` with `θ = π / (4k + 2)` and normalized `ψ₀, ψ₁`,
then there exists a circuit `C` over `B` of depth at most `(2d + 6) k + d` and gate count at
most `(2g + 2n + 6) k + g` such that `C |0^n⟩|0⟩ = |ψ₀⟩|0⟩`. -/
theorem thm_flag_grover {B : Set (Σ k, Gate k)} (hB : QACGateSet ⊆ B)
    (hBinv : LayeredCircuit.GateSetInvClosed B)
    {n : ℕ} (V : LayeredCircuit (n + 1)) (hVB : V.IsOver B)
    {ψ₀ ψ₁ : Qubits n} (h0 : ‖ψ₀‖ = 1) (h1 : ‖ψ₁‖ = 1) (k : ℕ)
    (hV : V.run (zeroStr (n + 1)) =
      (Real.sin (Real.pi / (4 * k + 2)) : ℂ) • tensorState ψ₀ (ket (zeroStr 1)) +
        (Real.cos (Real.pi / (4 * k + 2)) : ℂ) • tensorState ψ₁ (ket (oneStr 1))) :
    ∃ C : LayeredCircuit (n + 1),
      C.IsOver B ∧
      C.depth ≤ (2 * V.depth + 6) * k + V.depth ∧
      C.gateCount ≤ (2 * V.gateCount + 2 * n + 6) * k + V.gateCount ∧
      C.run (zeroStr (n + 1)) = tensorState ψ₀ (ket (zeroStr 1)) := by
  let θ : ℝ := Real.pi / (4 * k + 2)
  let R1 : LayeredCircuit (n + 1) := LayeredCircuit.ofGate (placedZ (Fin.last n))
  let R2 : LayeredCircuit (n + 1) :=
    (V.dagger.comp (reflectZeroCircuit (n + 1))).comp V
  let G : LayeredCircuit (n + 1) := R1.comp R2
  let C : LayeredCircuit (n + 1) := V.comp (G.iterate k)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · exact LayeredCircuit.isOver_comp hVB (LayeredCircuit.isOver_iterate
      (LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_ofGate (hB (placedZ_mem_QACGateSet _)))
        (LayeredCircuit.isOver_comp
          (LayeredCircuit.isOver_comp (LayeredCircuit.isOver_dagger hBinv hVB)
            (reflectZeroCircuit_isOver hB (n + 1)))
          hVB)) k)
  · have hR2d : R2.depth ≤ 2 * V.depth + 5 := by
      simp only [R2, LayeredCircuit.depth_comp, LayeredCircuit.depth_dagger]
      linarith [reflectZeroCircuit_depth_le (n + 1)]
    have hGd : G.depth ≤ 2 * V.depth + 6 := by
      simp only [G, R1, LayeredCircuit.depth_comp, LayeredCircuit.depth_ofGate]
      omega
    simp only [C, LayeredCircuit.depth_comp, LayeredCircuit.depth_iterate]
    nlinarith
  · have hR2g : R2.gateCount ≤ 2 * V.gateCount + 2 * (n + 1) + 3 := by
      simp only [R2, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_dagger]
      linarith [reflectZeroCircuit_gateCount_le (n + 1)]
    have hGg : G.gateCount ≤ 2 * V.gateCount + 2 * n + 6 := by
      simp only [G, R1, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_ofGate]
      omega
    simp only [C, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_iterate]
    nlinarith
  · let v0 : Qubits (n + 1) := tensorState ψ₀ (ket (zeroStr 1))
    let v1 : Qubits (n + 1) := tensorState ψ₁ (ket (oneStr 1))
    let α (t : ℕ) : Qubits (n + 1) :=
      (Real.sin (t * θ) : ℂ) • v0 + (Real.cos (t * θ) : ℂ) • v1
    let β₁ : Qubits (n + 1) := (Real.cos θ : ℂ) • v0 - (Real.sin θ : ℂ) • v1
    have hR1_v0 : R1.eval v0 = v0 := by
      have hexp : v0 = ∑ z : Fin (n + 1) → Bool, v0.ofLp z • ket z := by
        ext y; simp [WithLp.ofLp_sum, ket_apply]
      conv_lhs => rw [hexp]
      rw [map_sum]
      conv_rhs => rw [hexp]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, show R1.eval (ket z) = (placedZ (Fin.last n)).eval (ket z) from
        LayeredCircuit.eval_ofGate _ _, placedZ_eval_ket]
      by_cases hz : z (Fin.last n) = true
      · have h0z : v0.ofLp z = 0 := by
          simp only [v0, tensorState_apply, ket_apply]
          have hne : (splitBits (n := n) (m := 1) z).2 ≠ zeroStr 1 := by
            intro h; have := congrFun h 0
            simp only [splitBits_snd, zeroStr_apply] at this
            rw [show Fin.natAdd n (0 : Fin 1) = Fin.last n from Fin.ext rfl] at this
            simp [hz] at this
          simp [hne]
        simp [h0z]
      · simp [hz]
    have hR1_v1 : R1.eval v1 = -v1 := by
      have hexp : v1 = ∑ z : Fin (n + 1) → Bool, v1.ofLp z • ket z := by
        ext y; simp [WithLp.ofLp_sum, ket_apply]
      conv_lhs => rw [hexp]
      rw [map_sum]
      conv_rhs => rw [hexp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, show R1.eval (ket z) = (placedZ (Fin.last n)).eval (ket z) from
        LayeredCircuit.eval_ofGate _ _, placedZ_eval_ket]
      by_cases hz : z (Fin.last n) = true
      · simp [hz]
      · have h0z : v1.ofLp z = 0 := by
          simp only [v1, tensorState_apply, ket_apply]
          have hne : (splitBits (n := n) (m := 1) z).2 ≠ oneStr 1 := by
            intro h; have := congrFun h 0
            simp only [splitBits_snd, oneStr_apply] at this
            rw [show Fin.natAdd n (0 : Fin 1) = Fin.last n from Fin.ext rfl] at this
            exact hz this
          simp [hne]
        simp [h0z]
    have hα1 : α 1 = V.run (zeroStr (n + 1)) := by
      simp [α, v0, v1, θ, hV]
    have hR2_α1 : R2.eval (α 1) = -α 1 := by
      rw [hα1, LayeredCircuit.run_eq_eval_ket]
      simp only [R2, LayeredCircuit.eval_comp, LayeredCircuit.eval_dagger_eval,
        reflectZeroCircuit_eval_ket (Nat.succ_pos n), ↓reduceIte, neg_smul, one_smul, map_neg]
    have hR2_β1 : R2.eval β₁ = β₁ := by
      have hzc := zero_coord_dagger_orthogonal V h0 h1 hV
      simp only [R2, LayeredCircuit.eval_comp]
      rw [reflectZeroCircuit_eval_of_zero (Nat.succ_pos n) _ hzc, LayeredCircuit.eval_eval_dagger]
    have hstep : ∀ t : ℕ, G.eval (α t) = α (t + 2) := by
      intro t
      have hdecomp : R1.eval (α t) =
          (-(Real.cos ((t + 1 : ℕ) * θ) : ℂ)) • α 1 +
            (Real.sin ((t + 1 : ℕ) * θ) : ℂ) • β₁ := by
        simp only [α, β₁, map_add, map_smul, hR1_v0, hR1_v1, smul_neg, Nat.cast_one, one_mul]
        have hc0 : (-(Real.cos ((t + 1 : ℕ) * θ) : ℂ)) * (Real.sin θ : ℂ) +
            (Real.sin ((t + 1 : ℕ) * θ) : ℂ) * (Real.cos θ : ℂ) = (Real.sin (t * θ) : ℂ) := by
          exact_mod_cast (by
            have h := Real.sin_sub ((t + 1 : ℕ) * θ) θ
            have harg : ((t + 1 : ℕ) : ℝ) * θ - θ = t * θ := by push_cast; ring
            rw [harg] at h; linarith)
        have hc1 : (-(Real.cos ((t + 1 : ℕ) * θ) : ℂ)) * (Real.cos θ : ℂ) -
            (Real.sin ((t + 1 : ℕ) * θ) : ℂ) * (Real.sin θ : ℂ) = -(Real.cos (t * θ) : ℂ) := by
          exact_mod_cast (by
            have h := Real.cos_sub ((t + 1 : ℕ) * θ) θ
            have harg : ((t + 1 : ℕ) : ℝ) * θ - θ = t * θ := by push_cast; ring
            rw [harg] at h; linarith)
        calc (Real.sin (t * θ) : ℂ) • v0 + -((Real.cos (t * θ) : ℂ) • v1)
            = (Real.sin (t * θ) : ℂ) • v0 + (-(Real.cos (t * θ) : ℂ)) • v1 := by module
          _ = (-(Real.cos ((t + 1 : ℕ) * θ) : ℂ) * (Real.sin θ : ℂ) +
                (Real.sin ((t + 1 : ℕ) * θ) : ℂ) * (Real.cos θ : ℂ)) • v0 +
              (-(Real.cos ((t + 1 : ℕ) * θ) : ℂ) * (Real.cos θ : ℂ) -
                (Real.sin ((t + 1 : ℕ) * θ) : ℂ) * (Real.sin θ : ℂ)) • v1 := by rw [hc0, hc1]
          _ = (-(Real.cos ((t + 1 : ℕ) * θ) : ℂ)) •
                ((Real.sin θ : ℂ) • v0 + (Real.cos θ : ℂ) • v1) +
              (Real.sin ((t + 1 : ℕ) * θ) : ℂ) •
                ((Real.cos θ : ℂ) • v0 - (Real.sin θ : ℂ) • v1) := by module
      simp only [G, LayeredCircuit.eval_comp, hdecomp, map_add, map_smul, hR2_α1, hR2_β1]
      have hc0 : (Real.cos ((t + 1 : ℕ) * θ) : ℂ) * (Real.sin θ : ℂ) +
          (Real.sin ((t + 1 : ℕ) * θ) : ℂ) * (Real.cos θ : ℂ) =
          (Real.sin ((t + 2 : ℕ) * θ) : ℂ) := by
        exact_mod_cast (by
          have h := Real.sin_add ((t + 1 : ℕ) * θ) θ
          have harg : ((t + 1 : ℕ) : ℝ) * θ + θ = ((t + 2 : ℕ) : ℝ) * θ := by push_cast; ring
          rw [harg] at h; linarith)
      have hc1 : (Real.cos ((t + 1 : ℕ) * θ) : ℂ) * (Real.cos θ : ℂ) -
          (Real.sin ((t + 1 : ℕ) * θ) : ℂ) * (Real.sin θ : ℂ) =
          (Real.cos ((t + 2 : ℕ) * θ) : ℂ) := by
        exact_mod_cast (by
          have h := Real.cos_add ((t + 1 : ℕ) * θ) θ
          have harg : ((t + 1 : ℕ) : ℝ) * θ + θ = ((t + 2 : ℕ) : ℝ) * θ := by push_cast; ring
          rw [harg] at h; linarith)
      calc (-(Real.cos ((t + 1 : ℕ) * θ) : ℂ)) • -α 1 +
            (Real.sin ((t + 1 : ℕ) * θ) : ℂ) • β₁
          = ((Real.cos ((t + 1 : ℕ) * θ) : ℂ) * (Real.sin θ : ℂ) +
              (Real.sin ((t + 1 : ℕ) * θ) : ℂ) * (Real.cos θ : ℂ)) • v0 +
            ((Real.cos ((t + 1 : ℕ) * θ) : ℂ) * (Real.cos θ : ℂ) -
              (Real.sin ((t + 1 : ℕ) * θ) : ℂ) * (Real.sin θ : ℂ)) • v1 := by
                simp only [α, β₁, Nat.cast_one, one_mul]; module
        _ = α (t + 2) := by rw [hc0, hc1]
    have hiter : ∀ j : ℕ, (G.eval)^[j] (α 1) = α (2 * j + 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih, hstep]
        congr 1
    rw [LayeredCircuit.run_eq_eval_ket]
    dsimp only [C]
    rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_iterate,
      ← LayeredCircuit.run_eq_eval_ket, ← hα1, hiter]
    have hang : ((2 * k + 1 : ℕ) : ℝ) * θ = Real.pi / 2 := by
      dsimp only [θ]
      have hne : (4 * (k : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hne]; push_cast; ring
    dsimp only [α]
    rw [hang, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp [v0]

/-- Reindexing an `((n + m + 2) + 1)`-qubit circuit preparing `ψ₀ ⊗ |0⟩` (where `ψ₀` is the
cast nekomata with ancilla states `φ₀', φ₁'`) yields an `(n + (m + 3))`-qubit nekomata. -/
private theorem isNekomata_of_flag_grover_cast {n m : ℕ}
    (CG : LayeredCircuit ((n + m + 2) + 1))
    (φ₀' φ₁' : Qubits (m + 2)) (hφ₀' : ‖φ₀'‖ = 1) (hφ₁' : ‖φ₁'‖ = 1)
    (hNeq : (n + m + 2) + 1 = n + (m + 3))
    (hCGrun : CG.run (zeroStr ((n + m + 2) + 1)) =
      tensorState
        (WithLp.toLp 2 fun z : Fin (n + m + 2) → Bool =>
          (((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (zeroStr n)) φ₀' +
           ((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (oneStr n)) φ₁').ofLp
            (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool) z))
        (ket (zeroStr 1))) :
    IsNekomata n (m + 3) ((CG.mapWires (finCongr hNeq).toEmbedding).run (zeroStr (n + (m +
      3)))) := by
  let eCast : Fin ((n + m + 2) + 1) ↪ Fin (n + (m + 3)) := (finCongr hNeq).toEmbedding
  let castN : (Fin (n + m + 2) → Bool) ≃ (Fin (n + (m + 2)) → Bool) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
  let φ₀'' : Qubits (m + 3) := tensorState (n := m + 2) (m := 1) φ₀' (ket (zeroStr 1))
  let φ₁'' : Qubits (m + 3) := tensorState (n := m + 2) (m := 1) φ₁' (ket (zeroStr 1))
  rw [isNekomata_iff]
  refine ⟨φ₀'', φ₁'', by rw [norm_tensorState, hφ₀', norm_ket, mul_one],
    by rw [norm_tensorState, hφ₁', norm_ket, mul_one], ?_⟩
  have hCrun : (CG.mapWires eCast).run (zeroStr (n + (m + 3))) =
      embedState eCast (zeroStr (n + (m + 3))) (CG.run (zeroStr ((n + m + 2) + 1))) := by
    have hk : ket (zeroStr (n + (m + 3))) =
        embedState eCast (zeroStr (n + (m + 3))) (ket (zeroStr ((n + m + 2) + 1))) := by
      rw [embedState_ket]; congr 1; funext j
      obtain ⟨i, rfl⟩ : ∃ i, eCast i = j :=
        ⟨(finCongr hNeq).symm j, by simp only [eCast, Equiv.coe_toEmbedding,
          Equiv.apply_symm_apply]⟩
      simp
    rw [LayeredCircuit.run_eq_eval_ket, hk, LayeredCircuit.eval_mapWires_embedState,
      LayeredCircuit.run_eq_eval_ket]
  rw [hCrun, hCGrun]
  ext z
  have hagree : AgreeOff eCast z (zeroStr (n + (m + 3))) := fun j hj => by
    exfalso
    exact hj ((finCongr hNeq).symm j)
      (by simp only [eCast, Equiv.coe_toEmbedding, Equiv.apply_symm_apply])
  rw [embedState_apply, ite_eq_left hagree]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    tensorState_apply, ket_apply, φ₀'', φ₁'']
  have h1 : (splitBits (n := n) (m := m + 2) (castN (splitBits (z ∘ eCast)).1)).1 =
      (splitBits (n := n) (m := m + 3) z).1 := funext fun i => by
    simp only [splitBits_fst, castN, eCast, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Function.comp_apply, Equiv.coe_toEmbedding]
    exact congrArg z (Fin.ext (by simp; rfl))
  have h2 : (splitBits (n := n) (m := m + 2) (castN (splitBits (z ∘ eCast)).1)).2 =
      (splitBits (n := m + 2) (m := 1) (splitBits (n := n) (m := m + 3) z).2).1 :=
        funext fun i => by
    simp only [splitBits_fst, splitBits_snd, castN, eCast, Equiv.arrowCongr_apply,
      Equiv.refl_apply, Function.comp_apply, Equiv.coe_toEmbedding]
    exact congrArg z (Fin.ext (by simp; rfl))
  have h3 : (splitBits (n := n + m + 2) (m := 1) (z ∘ eCast)).2 =
      (splitBits (n := m + 2) (m := 1) (splitBits (n := n) (m := m + 3) z).2).2 :=
        funext fun i => by
    fin_cases i
    simp only [splitBits_snd, eCast, Function.comp_apply, Equiv.coe_toEmbedding]
    exact congrArg z (Fin.ext (by simp; omega))
  dsimp only [castN] at h1 h2
  rw [h1, h2, h3]
  ring

/-! ### Exact Nekomata Amplification from Constant Overlap -/

/-- **Nekomata Amplitude Amplification** (`arXiv:2601.03243`, proof of Corollaries
`cor:exact_qac0` and `cor:exact_qtc0`): if a circuit `V` over an inverse-closed gate set
`B ⊇ QACGateSet` prepares an `n`-qubit state whose `|0^n⟩` and `|1^n⟩` branches have norms
`a, b ≥ sin (π / (4k + 2))`, then there is a circuit over `B` of depth `O(k · V.depth)` and
gate count `O(k · (V.gateCount + n))` that **exactly** prepares an `n`-qubit nekomata on
`n + (m + 3)` qubits. -/
theorem nekomata_of_approx_nekomata {B : Set (Σ k, Gate k)} (hB : QACGateSet ⊆ B)
    (hBinv : LayeredCircuit.GateSetInvClosed B)
    {n m : ℕ} (V : LayeredCircuit (n + m)) (hVB : V.IsOver B)
    {a b : ℝ} {φ₀ φ₁ : Qubits m} {ω : Qubits (n + m)}
    (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    (hω : ∀ z : Fin (n + m) → Bool,
      (splitBits z).1 = zeroStr n ∨ (splitBits z).1 = oneStr n → ω.ofLp z = 0)
    (hV : V.run (zeroStr (n + m)) =
      (a : ℂ) • tensorState (ket (zeroStr n)) φ₀ +
        (b : ℂ) • tensorState (ket (oneStr n)) φ₁ + ω)
    (k : ℕ) (ha : Real.sin (Real.pi / (4 * k + 2)) ≤ a)
    (hb : Real.sin (Real.pi / (4 * k + 2)) ≤ b) :
    ∃ C : LayeredCircuit (n + (m + 3)),
      C.IsOver B ∧
      C.depth ≤ (2 * (max V.depth 6 + 5) + 6) * k + (max V.depth 6 + 5) ∧
      C.gateCount ≤ (2 * (V.gateCount + 6 + (2 * (n + 2) + 5)) + 2 * (n + m + 2) + 6) * k +
        (V.gateCount + 6 + (2 * (n + 2) + 5)) ∧
      IsNekomata n (m + 3) (C.run (zeroStr (n + (m + 3)))) := by
  -- Handle `n = 0` directly via a single Hadamard gate on the first ancilla!
  by_cases hn0 : n = 0
  · subst hn0
    let CH : LayeredCircuit (0 + (m + 3)) := LayeredCircuit.ofGate (placedH ⟨0, by omega⟩)
    refine ⟨CH, LayeredCircuit.isOver_ofGate (hB (placedH_mem_QACGateSet _)),
      by rw [LayeredCircuit.depth_ofGate]; omega,
      by rw [LayeredCircuit.gateCount_ofGate]; omega, ?_⟩
    rw [isNekomata_iff]
    refine ⟨ket (zeroStr (m + 3)), ket (basisVec ⟨0, by omega⟩), norm_ket _, norm_ket _, ?_⟩
    rw [LayeredCircuit.run_eq_eval_ket]
    dsimp only [CH]
    rw [LayeredCircuit.eval_ofGate, placedH_eval_ket]
    ext z
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tensorState_apply, ket_apply, zeroStr_apply]
    have h0 : (splitBits (n := 0) (m := m + 3) z).1 = zeroStr 0 := funext fun i => Fin.elim0 i
    have h1 : (splitBits (n := 0) (m := m + 3) z).1 = oneStr 0 := funext fun i => Fin.elim0 i
    have h0_iff : (z = Function.update (zeroStr (0 + (m + 3))) ⟨0, by omega⟩ false) ↔
        (splitBits (n := 0) (m := m + 3) z).2 = zeroStr (m + 3) := by
      constructor
      · intro h; funext i; rw [h]; simp only [splitBits_snd, zeroStr_apply]
        by_cases hi : Fin.natAdd 0 i = ⟨0, by omega⟩
        · rw [hi, Function.update_self]
        · rw [Function.update_of_ne hi, zeroStr_apply]
      · intro h; funext i
        have hi_eq : i = Fin.natAdd 0 ⟨i.1, by omega⟩ := Fin.ext (by simp)
        have hzi : z i = false := by
          rw [hi_eq]; simpa only [splitBits_snd, zeroStr_apply] using congrFun h ⟨i.1, by omega⟩
        by_cases h0i : i = ⟨0, by omega⟩
        · rw [hzi, h0i, Function.update_self]
        · rw [hzi, Function.update_of_ne h0i, zeroStr_apply]
    have h1_iff : (z = Function.update (zeroStr (0 + (m + 3))) ⟨0, by omega⟩ true) ↔
        (splitBits (n := 0) (m := m + 3) z).2 = basisVec ⟨0, by omega⟩ := by
      constructor
      · intro h; funext i; rw [h]; simp only [splitBits_snd, basisVec_apply]
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          have hna : Fin.natAdd 0 i = ⟨0, by omega⟩ := Fin.ext (by simp [hi])
          rw [hna, Function.update_self, hi0]; simp
        · have hi0 : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
          have hna : Fin.natAdd 0 i ≠ ⟨0, by omega⟩ :=
            fun h => hi (by simpa using congrArg Fin.val h)
          rw [Function.update_of_ne hna, zeroStr_apply, decide_eq_false hi0]
      · intro h; funext i
        have hi_eq : i = Fin.natAdd 0 ⟨i.1, by omega⟩ := Fin.ext (by simp)
        have hzi := congrFun h ⟨i.1, by omega⟩
        simp only [splitBits_snd, ← hi_eq, basisVec_apply] at hzi
        by_cases h0i : i = ⟨0, by omega⟩
        · have hi0 : (⟨i.1, by omega⟩ : Fin (m + 3)) = ⟨0, by omega⟩ :=
            Fin.ext (by simpa using congrArg Fin.val h0i)
          rw [hzi, decide_eq_true hi0, h0i, Function.update_self]
        · have hne : (⟨i.1, by omega⟩ : Fin (m + 3)) ≠ ⟨0, by omega⟩ := fun he =>
            h0i (Fin.ext (by simpa using congrArg Fin.val he))
          rw [Function.update_of_ne h0i, zeroStr_apply, hzi, decide_eq_false hne]
    rw [if_congr h0_iff rfl rfl, if_congr h1_iff rfl rfl, h0]
    have h01 : zeroStr 0 = oneStr 0 := funext fun i => Fin.elim0 i
    rw [h01]
    simp only [↓reduceIte, one_mul, Bool.false_eq_true]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let θ : ℝ := Real.pi / (4 * k + 2)
  have hθ_pos : 0 < θ := by
    dsimp only [θ]; positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have ha_pos : 0 < a := lt_of_lt_of_le hsin_pos ha
  have hb_pos : 0 < b := lt_of_lt_of_le hsin_pos hb
  let p : ℝ := Real.sin θ / (Real.sqrt 2 * a)
  let q : ℝ := Real.sin θ / (Real.sqrt 2 * b)
  have hpq : p ^ 2 + q ^ 2 ≤ 1 := by
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : p ^ 2 ≤ 1 / 2 := by
      dsimp only [p]
      rw [div_pow, mul_pow, hs2, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : Real.sin θ ^ 2 ≤ a ^ 2 := by nlinarith
      linarith
    have h2 : q ^ 2 ≤ 1 / 2 := by
      dsimp only [q]
      rw [div_pow, mul_pow, hs2, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : Real.sin θ ^ 2 ≤ b ^ 2 := by nlinarith
      linarith
    linarith
  let N : ℕ := (n + m + 2) + 1
  have hNeq : N = n + (m + 3) := by omega
  let eV : Fin (n + m) ↪ Fin N :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eQ : Fin 2 ↪ Fin N :=
    ⟨fun i => ⟨n + m + i.1, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eF : Fin ((n + 2) + 1) ↪ Fin N :=
    ⟨fun i =>
      if h1 : i.1 < n then ⟨i.1, by omega⟩
      else if h2 : i.1 < n + 2 then ⟨n + m + (i.1 - n), by omega⟩
      else ⟨n + m + 2, by omega⟩,
     fun i j hij => by
      have hv := congrArg Fin.val hij
      dsimp only at hv
      by_cases hi1 : i.1 < n <;> by_cases hj1 : j.1 < n
      · simp only [hi1, hj1, ↓reduceDIte] at hv; exact Fin.ext hv
      · by_cases hj2 : j.1 < n + 2 <;> simp only [hi1, hj1, hj2, ↓reduceDIte] at hv <;>
          exact Fin.ext (by omega)
      · by_cases hi2 : i.1 < n + 2 <;> simp only [hi1, hi2, hj1, ↓reduceDIte] at hv <;>
          exact Fin.ext (by omega)
      · by_cases hi2 : i.1 < n + 2 <;> by_cases hj2 : j.1 < n + 2 <;>
          simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at hv <;>
          exact Fin.ext (by omega)⟩
  have hVQ_disj : ∀ (i : Fin (n + m)) (j : Fin 2), eV i ≠ eQ j := fun i j h => by
    have hv : (eV i : ℕ) = (eQ j : ℕ) := congrArg Fin.val h
    change i.1 = n + m + j.1 at hv; omega
  let CV : LayeredCircuit N := V.mapWires eV
  let CQ : LayeredCircuit N := (twoQubitPrepQ p q).mapWires eQ
  let Cpar : LayeredCircuit N :=
    CV.parTwo CQ (LayeredCircuit.disjoint_mapWires_of_disjoint hVQ_disj V (twoQubitPrepQ p q))
  let CF : LayeredCircuit N := (flagAllEqCircuit (n + 2)).mapWires eF
  let W : LayeredCircuit N := Cpar.comp CF
  have hWB : W.IsOver B :=
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_parTwo _ (LayeredCircuit.isOver_mapWires eV hVB)
        (LayeredCircuit.isOver_mapWires eQ (twoQubitPrepQ_isOver hB p q)))
      (LayeredCircuit.isOver_mapWires eF (flagAllEqCircuit_isOver hB (n + 2)))
  have hWd : W.depth ≤ max V.depth 6 + 5 := by
    simp only [W, Cpar, CV, CQ, CF, LayeredCircuit.depth_comp, LayeredCircuit.depth_parTwo,
      LayeredCircuit.depth_mapWires, twoQubitPrepQ_depth]
    linarith [flagAllEqCircuit_depth_le (n + 2)]
  have hWg : W.gateCount ≤ V.gateCount + 6 + (2 * (n + 2) + 5) := by
    simp only [W, Cpar, CV, CQ, CF, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_parTwo,
      LayeredCircuit.gateCount_mapWires, twoQubitPrepQ_gateCount]
    linarith [flagAllEqCircuit_gateCount_le (n + 2)]
  -- Define the exact `(n + m + 2)`-qubit target nekomata state `ψ₀` and orthogonal `ψ₁`.
  let φ₀' : Qubits (m + 2) := tensorState φ₀ (ket (zeroStr 2))
  let φ₁' : Qubits (m + 2) := tensorState φ₁ (ket (oneStr 2))
  have hφ₀' : ‖φ₀'‖ = 1 := by rw [norm_tensorState, hφ₀, norm_ket, mul_one]
  have hφ₁' : ‖φ₁'‖ = 1 := by rw [norm_tensorState, hφ₁, norm_ket, mul_one]
  let castN : (Fin (n + m + 2) → Bool) ≃ (Fin (n + (m + 2)) → Bool) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
  have hcastN_1 : ∀ (z : Fin (n + m + 2) → Bool) (i : Fin n),
      (splitBits (n := n) (m := m + 2) (castN z)).1 i = z ⟨i.1, by omega⟩ := fun z i => by
    simp only [splitBits_fst, castN, Equiv.arrowCongr_apply]; rfl
  have hcastN_21 : ∀ (z : Fin (n + m + 2) → Bool) (i : Fin m),
      (splitBits (n := m) (m := 2) (splitBits (n := n) (m := m + 2) (castN z)).2).1 i =
        z ⟨n + i.1, by omega⟩ := fun z i => by
    simp only [splitBits_fst, splitBits_snd, castN, Equiv.arrowCongr_apply]; rfl
  have hcastN_22_0 : ∀ (z : Fin (n + m + 2) → Bool),
      (splitBits (n := m) (m := 2) (splitBits (n := n) (m := m + 2) (castN z)).2).2 0 =
        z ⟨n + m, by omega⟩ := fun z => by
    simp only [splitBits_snd, castN, Equiv.arrowCongr_apply]; rfl
  have hcastN_22_1 : ∀ (z : Fin (n + m + 2) → Bool),
      (splitBits (n := m) (m := 2) (splitBits (n := n) (m := m + 2) (castN z)).2).2 1 =
        z ⟨n + m + 1, by omega⟩ := fun z => by
    simp only [splitBits_snd, castN, Equiv.arrowCongr_apply]; rfl
  let ψ₀ : Qubits (n + m + 2) :=
    WithLp.toLp 2 fun z =>
      (((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (zeroStr n)) φ₀' +
       ((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (oneStr n)) φ₁').ofLp (castN z)
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      let eqv := castN
      have hsum := Fintype.sum_equiv eqv
        (fun z => ‖ψ₀.ofLp z‖ ^ 2)
        (fun w => ‖(((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (zeroStr n)) φ₀' +
          ((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (oneStr n)) φ₁').ofLp w‖ ^ 2)
        (fun _ => rfl)
      rw [hsum]
      have hsplit_w : ∀ w : Fin (n + (m + 2)) → Bool,
          ‖(((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (zeroStr n)) φ₀' +
            ((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (oneStr n)) φ₁').ofLp w‖ ^ 2 =
          ‖(((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (zeroStr n)) φ₀').ofLp w‖ ^ 2 +
          ‖(((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (oneStr n)) φ₁').ofLp w‖ ^ 2 := by
        intro w
        have hdisj : ¬((splitBits (splitBits w).2).2 = zeroStr 2 ∧
            (splitBits (splitBits w).2).2 = oneStr 2) := by
          rintro ⟨h0, h1⟩; have := congrFun (h0.symm.trans h1) 0; simp at this
        simp only [WithLp.ofLp_add, Pi.add_apply]
        by_cases h0 : (splitBits (splitBits w).2).2 = zeroStr 2
        · have h1 : (splitBits (splitBits w).2).2 ≠ oneStr 2 := fun h => hdisj ⟨h0, h⟩
          have hz1 : (((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (oneStr n)) φ₁').ofLp w = 0 := by
            simp [tensorState_apply, φ₁', ket_apply, h1]
          rw [hz1, add_zero, norm_zero, zero_pow two_ne_zero, add_zero]
        · have hz0 : (((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (zeroStr n)) φ₀').ofLp w = 0 := by
            simp [tensorState_apply, φ₀', ket_apply, h0]
          rw [hz0, zero_add, norm_zero, zero_pow two_ne_zero, zero_add]
      simp_rw [hsplit_w]
      rw [Finset.sum_add_distrib, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
      have h0n : ‖tensorState (ket (zeroStr n)) φ₀'‖ = 1 := by
        rw [norm_tensorState, norm_ket, hφ₀', mul_one]
      have h1n : ‖tensorState (ket (oneStr n)) φ₁'‖ = 1 := by
        rw [norm_tensorState, norm_ket, hφ₁', mul_one]
      rw [norm_smul, norm_smul, h0n, h1n, mul_one]
      have hn : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = 1 / 2 := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    nlinarith [norm_nonneg ψ₀]
  have heV_apply : ∀ i : Fin (n + m), eV i = Fin.castAdd 1 ⟨i.1, by omega⟩ := fun _ => Fin.ext rfl
  have heQ_0 : eQ 0 = Fin.castAdd 1 ⟨n + m, by omega⟩ :=
    Fin.ext (by change n + m + 0 = n + m; omega)
  have heQ_1 : eQ 1 = Fin.castAdd 1 ⟨n + m + 1, by omega⟩ :=
    Fin.ext (by change n + m + 1 = n + m + 1; rfl)
  have hCpar_run : ∀ z : Fin N → Bool,
      (Cpar.run (zeroStr N)).ofLp z =
        if z (Fin.last (n + m + 2)) = false then
          (V.run (zeroStr (n + m))).ofLp (z ∘ eV) *
            ((twoQubitPrepQ p q).run (zeroStr 2)).ofLp (z ∘ eQ)
        else 0 := by
    intro z
    rw [LayeredCircuit.run_eq_eval_ket]
    dsimp only [Cpar]
    rw [LayeredCircuit.eval_parTwo]
    have h1 : CV.eval (ket (zeroStr N)) =
        embedState eV (zeroStr N) (V.run (zeroStr (n + m))) := by
      have hk : ket (zeroStr N) = embedState eV (zeroStr N) (ket (zeroStr (n + m))) := by
        rw [embedState_ket]; congr 1; funext j
        by_cases hj : ∃ i, eV i = j
        · obtain ⟨i, rfl⟩ := hj; simp
        · rw [glue_of_not eV _ _ (forall_not_of_not_exists hj)]
      dsimp only [CV]
      rw [hk, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.run_eq_eval_ket]
    rw [h1, embedState_eq_sum, map_sum]
    have hterm : ∀ u : Fin (n + m) → Bool,
        CQ.eval (ket (glue eV u (zeroStr N))) =
          embedState eQ (glue eV u (zeroStr N)) ((twoQubitPrepQ p q).run (zeroStr 2)) := by
      intro u
      have hk : ket (glue eV u (zeroStr N)) =
          embedState eQ (glue eV u (zeroStr N)) (ket (zeroStr 2)) := by
        rw [embedState_ket]; congr 1; funext j
        by_cases hj : ∃ i, eQ i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [glue_apply_emb, glue_of_not eV _ _ fun k => hVQ_disj k i]; simp
        · rw [glue_of_not eQ _ _ (forall_not_of_not_exists hj)]
      dsimp only [CQ]
      rw [hk, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.run_eq_eval_ket]
    simp_rw [map_smul, hterm]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (z ∘ eV)]
    · simp only [embedState_apply]
      have hiff : AgreeOff eQ z (glue eV (z ∘ eV) (zeroStr N)) ↔
          z (Fin.last (n + m + 2)) = false := by
        constructor
        · intro h
          have hnotQ : ∀ i : Fin 2, eQ i ≠ Fin.last (n + m + 2) := fun i hi => by
            have hv := congrArg Fin.val hi; change n + m + i.1 = n + m + 2 at hv; omega
          have hnotV : ∀ i : Fin (n + m), eV i ≠ Fin.last (n + m + 2) := fun i hi => by
            have hv := congrArg Fin.val hi; change i.1 = n + m + 2 at hv; omega
          have := h (Fin.last (n + m + 2)) hnotQ
          rwa [glue_of_not eV _ _ hnotV, zeroStr_apply] at this
        · intro hz j hjQ
          by_cases hjV : ∃ i : Fin (n + m), eV i = j
          · obtain ⟨i, rfl⟩ := hjV; simp
          · have hlast : j = Fin.last (n + m + 2) := by
              apply Fin.ext
              have hlt : j.1 < n + m + 3 := j.2
              have hgeV : n + m ≤ j.1 := by
                by_contra h; push Not at h; exact hjV ⟨⟨j.1, h⟩, Fin.ext rfl⟩
              have hne0 : j.1 ≠ n + m := fun h => hjQ 0 (Fin.ext (by change n + m + 0 = j.1; omega))
              have hne1 : j.1 ≠ n + m + 1 := fun h =>
                hjQ 1 (Fin.ext (by change n + m + 1 = j.1; omega))
              change j.1 = n + m + 2; omega
            subst hlast
            rw [glue_of_not eV _ _ (forall_not_of_not_exists hjV), zeroStr_apply]
            exact hz
      rw [if_congr hiff rfl rfl]
      split_ifs <;> simp
    · intro u _ hu
      simp only [embedState_apply]
      have hnot : ¬AgreeOff eQ z (glue eV u (zeroStr N)) := by
        intro h; apply hu; funext i
        have := h (eV i) fun j hj => hVQ_disj i j hj.symm
        simpa using this.symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Clean lookup lemmas for `eF`:
  have heF_lt : ∀ i : Fin n, eF ⟨i.1, by omega⟩ = Fin.castAdd 1 ⟨i.1, by omega⟩ := fun i => by
    apply Fin.ext
    change (if h1 : i.1 < n then (⟨i.1, _⟩ : Fin N) else _).1 = i.1
    simp [i.2]
  have heF_n : eF ⟨n, by omega⟩ = Fin.castAdd 1 ⟨n + m, by omega⟩ := by
    apply Fin.ext
    change (if h1 : n < n then (⟨n, _⟩ : Fin N)
      else if h2 : n < n + 2 then ⟨n + m + (n - n), _⟩ else _).1 = n + m
    have h2 : n < n + 2 := by omega
    simp [h2]
  have heF_n1 : eF ⟨n + 1, by omega⟩ = Fin.castAdd 1 ⟨n + m + 1, by omega⟩ := by
    apply Fin.ext
    change (if h1 : n + 1 < n then (⟨n + 1, _⟩ : Fin N)
      else if h2 : n + 1 < n + 2 then ⟨n + m + (n + 1 - n), _⟩ else _).1 = n + m + 1
    have h1 : ¬(n + 1 < n) := by omega
    have h2 : n + 1 < n + 2 := by omega
    simp [h1, h2]
  have heF_last : eF (Fin.last (n + 2)) = Fin.last (n + m + 2) := by
    apply Fin.ext
    change (if h1 : n + 2 < n then (⟨n + 2, _⟩ : Fin N)
      else if h2 : n + 2 < n + 2 then ⟨n + m + (n + 2 - n), _⟩ else ⟨n + m + 2, _⟩).1 = n + m + 2
    have h1 : ¬(n + 2 < n) := by omega
    simp [h1]
  -- Action of `CF` flips the flag qubit iff the `(n + 2)` checked bits are NOT all `0` or all `1`.
  let allEq (z : Fin (n + m + 2) → Bool) : Prop :=
    (∀ i : Fin n, z ⟨i.1, by omega⟩ = false) ∧
      z ⟨n + m, by omega⟩ = false ∧ z ⟨n + m + 1, by omega⟩ = false ∨
    (∀ i : Fin n, z ⟨i.1, by omega⟩ = true) ∧
      z ⟨n + m, by omega⟩ = true ∧ z ⟨n + m + 1, by omega⟩ = true
  have hCF_ket : ∀ (z : Fin (n + m + 2) → Bool),
      CF.eval (ket (joinBits z (fun _ : Fin 1 => false))) =
        ket (joinBits z (fun _ : Fin 1 => decide (¬allEq z))) := by
    intro z
    let z0 := joinBits z (fun _ : Fin 1 => false)
    let xF : Fin (n + 2) → Bool := fun i => z0 (eF i.castSucc)
    have hxF_lt : ∀ i : Fin n, xF ⟨i.1, by omega⟩ = z ⟨i.1, by omega⟩ := fun i => by
      have hcast : (⟨i.1, by omega⟩ : Fin (n + 2)).castSucc = ⟨i.1, by omega⟩ := Fin.ext rfl
      simp only [xF, z0, hcast, heF_lt i, joinBits_castAdd]
    have hxF_n : xF ⟨n, by omega⟩ = z ⟨n + m, by omega⟩ := by
      have hcast : (⟨n, by omega⟩ : Fin (n + 2)).castSucc = ⟨n, by omega⟩ := Fin.ext rfl
      simp only [xF, z0, hcast, heF_n, joinBits_castAdd]
    have hxF_n1 : xF ⟨n + 1, by omega⟩ = z ⟨n + m + 1, by omega⟩ := by
      have hcast : (⟨n + 1, by omega⟩ : Fin (n + 2)).castSucc = ⟨n + 1, by omega⟩ := Fin.ext rfl
      simp only [xF, z0, hcast, heF_n1, joinBits_castAdd]
    have hcomp : z0 ∘ eF = joinBits xF (fun _ : Fin 1 => false) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Function.comp_apply, heF_last,
          show Fin.last (n + m + 2) = Fin.natAdd (n + m + 2) 0 from Fin.ext rfl,
          show Fin.last (n + 2) = Fin.natAdd (n + 2) 0 from Fin.ext rfl]
        simp only [z0, joinBits_natAdd]
      · simp only [Function.comp_apply, xF,
          show j.castSucc = Fin.castAdd 1 j from rfl, joinBits_castAdd]
    have hket : ket z0 = embedState eF z0 (ket (joinBits xF (fun _ : Fin 1 => false))) := by
      rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl eF z0)]
    rw [show joinBits z (fun _ : Fin 1 => false) = z0 from rfl, hket]
    dsimp only [CF]
    rw [LayeredCircuit.eval_mapWires_embedState,
      flagAllEqCircuit_eval_ket (by omega : 1 ≤ n + 2), Bool.false_xor, embedState_ket]
    congr 1
    have hiff : (xF ≠ zeroStr (n + 2) ∧ xF ≠ oneStr (n + 2)) ↔ ¬allEq z := by
      have hz_iff : xF = zeroStr (n + 2) ↔
          (∀ i : Fin n, z ⟨i.1, by omega⟩ = false) ∧
            z ⟨n + m, by omega⟩ = false ∧ z ⟨n + m + 1, by omega⟩ = false := by
        constructor
        · intro h
          refine ⟨fun i => ?_, ?_, ?_⟩
          · rw [← hxF_lt i, h, zeroStr_apply]
          · rw [← hxF_n, h, zeroStr_apply]
          · rw [← hxF_n1, h, zeroStr_apply]
        · rintro ⟨h1, h2, h3⟩
          funext i
          rw [zeroStr_apply]
          by_cases hi1 : i.1 < n
          · have hi_eq : i = ⟨i.1, by omega⟩ := Fin.ext rfl
            rw [hi_eq, hxF_lt ⟨i.1, hi1⟩]; exact h1 ⟨i.1, hi1⟩
          · have hcases : i.1 = n ∨ i.1 = n + 1 := by omega
            rcases hcases with h' | h'
            · have hi_eq : i = ⟨n, by omega⟩ := Fin.ext h'
              rw [hi_eq, hxF_n]; exact h2
            · have hi_eq : i = ⟨n + 1, by omega⟩ := Fin.ext h'
              rw [hi_eq, hxF_n1]; exact h3
      have ho_iff : xF = oneStr (n + 2) ↔
          (∀ i : Fin n, z ⟨i.1, by omega⟩ = true) ∧
            z ⟨n + m, by omega⟩ = true ∧ z ⟨n + m + 1, by omega⟩ = true := by
        constructor
        · intro h
          refine ⟨fun i => ?_, ?_, ?_⟩
          · rw [← hxF_lt i, h, oneStr_apply]
          · rw [← hxF_n, h, oneStr_apply]
          · rw [← hxF_n1, h, oneStr_apply]
        · rintro ⟨h1, h2, h3⟩
          funext i
          rw [oneStr_apply]
          by_cases hi1 : i.1 < n
          · have hi_eq : i = ⟨i.1, by omega⟩ := Fin.ext rfl
            rw [hi_eq, hxF_lt ⟨i.1, hi1⟩]; exact h1 ⟨i.1, hi1⟩
          · have hcases : i.1 = n ∨ i.1 = n + 1 := by omega
            rcases hcases with h' | h'
            · have hi_eq : i = ⟨n, by omega⟩ := Fin.ext h'
              rw [hi_eq, hxF_n]; exact h2
            · have hi_eq : i = ⟨n + 1, by omega⟩ := Fin.ext h'
              rw [hi_eq, hxF_n1]; exact h3
      simp only [ne_eq, hz_iff, ho_iff, allEq, not_or]
    funext j
    by_cases hj : j = Fin.last (n + m + 2)
    · subst hj
      rw [← heF_last, glue_apply_emb, heF_last,
        show Fin.last (n + 2) = Fin.natAdd (n + 2) 0 from Fin.ext rfl, joinBits_natAdd,
        show Fin.last (n + m + 2) = Fin.natAdd (n + m + 2) 0 from Fin.ext rfl, joinBits_natAdd,
        decide_eq_decide.mpr hiff]
    · by_cases hmem : ∃ i : Fin (n + 2 + 1), eF i = j
      · obtain ⟨i, rfl⟩ := hmem
        have hne : i ≠ Fin.last (n + 2) := by
          intro h; subst h; exact hj heF_last
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hne
        rw [glue_apply_emb]
        simp only [show i'.castSucc = Fin.castAdd 1 i' from rfl, joinBits_castAdd, xF, z0]
        by_cases h1 : i'.1 < n
        · have hi'_eq : Fin.castAdd 1 i' = ⟨i'.1, by omega⟩ := Fin.ext rfl
          rw [hi'_eq, heF_lt ⟨i'.1, h1⟩, joinBits_castAdd, joinBits_castAdd]
        · have hcases : i'.1 = n ∨ i'.1 = n + 1 := by omega
          rcases hcases with h' | h'
          · have hi'_eq : Fin.castAdd 1 i' = ⟨n, by omega⟩ := Fin.ext h'
            rw [hi'_eq, heF_n, joinBits_castAdd, joinBits_castAdd]
          · have hi'_eq : Fin.castAdd 1 i' = ⟨n + 1, by omega⟩ := Fin.ext h'
            rw [hi'_eq, heF_n1, joinBits_castAdd, joinBits_castAdd]
      · rw [glue_of_not eF _ _ (forall_not_of_not_exists hmem)]
        have hlt : j.1 < n + m + 2 := by
          have := j.2; have hne : j.1 ≠ n + m + 2 := fun h => hj (Fin.ext h); omega
        have heq : j = Fin.castAdd 1 ⟨j.1, hlt⟩ := Fin.ext rfl
        rw [heq]; simp only [z0, joinBits_castAdd]
  let u1 : Qubits (n + m + 2) := WithLp.toLp 2 fun z =>
    (W.run (zeroStr N)).ofLp (joinBits z (fun _ : Fin 1 => true))
  have hW_split : W.run (zeroStr N) =
      (Real.sin θ : ℂ) • tensorState ψ₀ (ket (zeroStr 1)) +
        tensorState u1 (ket (oneStr 1)) := by
    have hCpar_sum : Cpar.run (zeroStr N) =
        ∑ z : Fin (n + m + 2) → Bool,
          (Cpar.run (zeroStr N)).ofLp (joinBits z (fun _ : Fin 1 => false)) •
            ket (joinBits z (fun _ : Fin 1 => false)) := by
      ext y
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ket_apply]
      by_cases hy : y (Fin.last (n + m + 2)) = false
      · have hyj : y = joinBits (splitBits y).1 (fun _ : Fin 1 => false) := by
          funext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · rw [hy, show Fin.last (n + m + 2) = Fin.natAdd (n + m + 2) 0 from rfl,
              joinBits_natAdd]
          · simp [show i.castSucc = Fin.castAdd 1 i from rfl]
        rw [Finset.sum_eq_single (splitBits y).1]
        · simp [← hyj]
        · intro z _ hz
          rw [ite_eq_right, mul_zero]
          intro heq
          apply hz; funext i
          have := congrFun (hyj.symm.trans heq) (Fin.castAdd 1 i)
          simp only [joinBits_castAdd] at this
          exact this.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 := hCpar_run y
        rw [ite_eq_right hy] at h0
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun z _ => ?_
        have hne : y ≠ joinBits z (fun _ : Fin 1 => false) := by
          intro h; apply hy; rw [h,
            show Fin.last (n + m + 2) = Fin.natAdd (n + m + 2) 0 from rfl, joinBits_natAdd]
        simp [hne]
    have hW_eval : W.run (zeroStr N) =
        ∑ z : Fin (n + m + 2) → Bool,
          (Cpar.run (zeroStr N)).ofLp (joinBits z (fun _ : Fin 1 => false)) •
            ket (joinBits z (fun _ : Fin 1 => decide (¬allEq z))) := by
      conv_lhs =>
        rw [LayeredCircuit.run_eq_eval_ket, show W = Cpar.comp CF from rfl,
          LayeredCircuit.eval_comp, ← LayeredCircuit.run_eq_eval_ket, hCpar_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, hCF_ket]
    ext y
    by_cases hy : y (Fin.last (n + m + 2)) = false
    · have hy0 : (splitBits (n := n + m + 2) (m := 1) y).2 = zeroStr 1 := by
        funext j; fin_cases j; simp only [splitBits_snd, zeroStr_apply]; exact hy
      have h01_one : zeroStr 1 ≠ oneStr 1 := fun h => by have := congrFun h 0; simp at this
      have h01_n : zeroStr n ≠ oneStr n := fun h => by
        have := congrFun h ⟨0, hn_pos⟩; simp at this
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        tensorState_apply, ket_apply, hy0, h01_one, ↓reduceIte, mul_one, mul_zero, add_zero]
      let z := (splitBits (n := n + m + 2) (m := 1) y).1
      have hyj : y = joinBits z (fun _ : Fin 1 => false) := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [hy, show Fin.last (n + m + 2) = Fin.natAdd (n + m + 2) 0 from rfl,
            joinBits_natAdd]
        · simp [z, show i.castSucc = Fin.castAdd 1 i from rfl]
      rw [hW_eval]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ket_apply]
      rw [Finset.sum_eq_single z]
      · by_cases hall : allEq z
        · have hdec : decide (¬allEq z) = false := by simp [hall]
          rw [hdec, ← hyj, ite_eq_left rfl, mul_one, hCpar_run]
          have hlastf : joinBits z (fun _ : Fin 1 => false) (Fin.last (n + m + 2)) = false := by
            rw [show Fin.last (n + m + 2) = Fin.natAdd (n + m + 2) 0 from rfl,
              joinBits_natAdd]
          conv_lhs => rw [hyj]
          rw [ite_eq_left hlastf, hV, twoQubitPrepQ_run_zero p q hpq]
          -- Evaluate both factors on the `0^{n+2}` or `1^{n+2}` branch!
          rcases hall with ⟨h0n, h0q0, h0q1⟩ | ⟨h1n, h1q0, h1q1⟩
          · have hsplitV1 : (splitBits (n := n) (m :=
            m) (joinBits z (fun _ : Fin 1 => false) ∘ eV)).1 =
                zeroStr n := by
              funext i
              simp only [splitBits_fst, Function.comp_apply, heV_apply, joinBits_castAdd,
                zeroStr_apply]
              exact h0n i
            have hQ00 : joinBits z (fun _ : Fin 1 => false) ∘ eQ = zeroStr 2 := by
              funext i; fin_cases i
              · simp only [Function.comp_apply, Fin.zero_eta, heQ_0, joinBits_castAdd,
                  zeroStr_apply]; exact h0q0
              · simp only [Function.comp_apply, Fin.mk_one, heQ_1, joinBits_castAdd,
                  zeroStr_apply]; exact h0q1
            have hQval : ((p : ℂ) • ket (fun _ : Fin 2 => false) +
                (q : ℂ) • ket (fun _ : Fin 2 => true) +
                (Real.sqrt (1 - p ^ 2 - q ^ 2) : ℂ) •
                  ket (fun i : Fin 2 => decide (i = 1))).ofLp
                (joinBits z (fun _ : Fin 1 => false) ∘ eQ) = (p : ℂ) := by
              rw [hQ00]
              simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, ket_apply]
              have hne0 : zeroStr 2 = (fun _ : Fin 2 => false) := funext fun i => zeroStr_apply 2 i
              have hne1 : (fun _ : Fin 2 => false) ≠ (fun _ : Fin 2 => true) := fun h => by
                have := congrFun h 0; simp at this
              have hne2 : (fun _ : Fin 2 => false) ≠ (fun i : Fin 2 => decide (i = 1)) :=
                fun h => by
                have := congrFun h 1; simp at this
              rw [hne0]
              simp [hne1, hne2]
            have hω0 := hω (joinBits z (fun _ : Fin 1 => false) ∘ eV) (Or.inl hsplitV1)
            have hVval : ((a : ℂ) • tensorState (ket (zeroStr n)) φ₀ +
                (b : ℂ) • tensorState (ket (oneStr n)) φ₁ + ω).ofLp
                (joinBits z (fun _ : Fin 1 => false) ∘ eV) =
                (a : ℂ) * φ₀.ofLp (splitBits (joinBits z (fun _ : Fin 1 => false) ∘ eV)).2 := by
              simp [tensorState_apply, ket_apply, hsplitV1, h01_n, hω0]
            rw [hVval, hQval]
            have hcast1 : (splitBits (n := n) (m := m + 2) (castN z)).1 = zeroStr n := by
              funext i; rw [hcastN_1, zeroStr_apply]; exact h0n i
            have hcast22 : (splitBits (n := m) (m := 2) (splitBits (castN z)).2).2 = zeroStr 2 := by
              funext i; fin_cases i
              · rw [Fin.zero_eta, hcastN_22_0, zeroStr_apply]; exact h0q0
              · rw [Fin.mk_one, hcastN_22_1, zeroStr_apply]; exact h0q1
            have hcast21 : (splitBits (n := m) (m := 2) (splitBits (castN z)).2).1 =
                (splitBits (joinBits z (fun _ : Fin 1 => false) ∘ eV)).2 := by
              funext i
              rw [hcastN_21]
              simp only [splitBits_snd, Function.comp_apply, heV_apply, joinBits_castAdd]
              rfl
            have hψ0_eq : ψ₀.ofLp z =
                ((Real.sqrt 2 : ℂ)⁻¹) *
                  φ₀.ofLp (splitBits (joinBits z (fun _ : Fin 1 => false) ∘ eV)).2 := by
              simp [ψ₀, tensorState_apply, ket_apply, hcast1, h01_n, φ₀', hcast22, hcast21]
            change _ = (Real.sin θ : ℂ) * ψ₀.ofLp z
            rw [hψ0_eq]
            have hap : (a : ℂ) * (p : ℂ) = (Real.sin θ : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) := by
              dsimp only [p]
              have hs2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
                exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
              have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
              push_cast
              field_simp [hs2ne, hane]
            calc (a : ℂ) * φ₀.ofLp (splitBits (joinBits z (fun _ : Fin 1 => false) ∘ eV)).2 *
                  (p : ℂ)
                = ((a : ℂ) * (p : ℂ)) *
                    φ₀.ofLp (splitBits (joinBits z (fun _ : Fin 1 => false) ∘ eV)).2 := by ring
              _ = _ := by rw [hap]; ring
          · have hsplitV1 : (splitBits (n := n) (m :=
            m) (joinBits z (fun _ : Fin 1 => false) ∘ eV)).1 =
                oneStr n := by
              funext i
              simp only [splitBits_fst, Function.comp_apply, heV_apply, joinBits_castAdd,
                oneStr_apply]
              exact h1n i
            have hQ11 : joinBits z (fun _ : Fin 1 => false) ∘ eQ = oneStr 2 := by
              funext i; fin_cases i
              · simp only [Function.comp_apply, Fin.zero_eta, heQ_0, joinBits_castAdd,
                  oneStr_apply]; exact h1q0
              · simp only [Function.comp_apply, Fin.mk_one, heQ_1, joinBits_castAdd,
                  oneStr_apply]; exact h1q1
            have hQval : ((p : ℂ) • ket (fun _ : Fin 2 => false) +
                (q : ℂ) • ket (fun _ : Fin 2 => true) +
                (Real.sqrt (1 - p ^ 2 - q ^ 2) : ℂ) •
                  ket (fun i : Fin 2 => decide (i = 1))).ofLp
                (joinBits z (fun _ : Fin 1 => false) ∘ eQ) = (q : ℂ) := by
              rw [hQ11]
              simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, ket_apply]
              have hne1 : oneStr 2 = (fun _ : Fin 2 => true) := funext fun i => oneStr_apply 2 i
              have hne0 : (fun _ : Fin 2 => true) ≠ (fun _ : Fin 2 => false) := fun h => by
                have := congrFun h 0; simp at this
              have hne2 : (fun _ : Fin 2 => true) ≠ (fun i : Fin 2 => decide (i = 1)) := fun h => by
                have := congrFun h 0; simp at this
              rw [hne1]
              simp [hne0, hne2]
            have hω0 := hω (joinBits z (fun _ : Fin 1 => false) ∘ eV) (Or.inr hsplitV1)
            have hVval : ((a : ℂ) • tensorState (ket (zeroStr n)) φ₀ +
                (b : ℂ) • tensorState (ket (oneStr n)) φ₁ + ω).ofLp
                (joinBits z (fun _ : Fin 1 => false) ∘ eV) =
                (b : ℂ) * φ₁.ofLp (splitBits (joinBits z (fun _ : Fin 1 => false) ∘ eV)).2 := by
              simp [tensorState_apply, ket_apply, hsplitV1, h01_n.symm, hω0]
            rw [hVval, hQval]
            have hcast1 : (splitBits (n := n) (m := m + 2) (castN z)).1 = oneStr n := by
              funext i; rw [hcastN_1, oneStr_apply]; exact h1n i
            have hcast22 : (splitBits (n := m) (m := 2) (splitBits (castN z)).2).2 = oneStr 2 := by
              funext i; fin_cases i
              · rw [Fin.zero_eta, hcastN_22_0, oneStr_apply]; exact h1q0
              · rw [Fin.mk_one, hcastN_22_1, oneStr_apply]; exact h1q1
            have hcast21 : (splitBits (n := m) (m := 2) (splitBits (castN z)).2).1 =
                (splitBits (joinBits z (fun _ : Fin 1 => false) ∘ eV)).2 := by
              funext i
              rw [hcastN_21]
              simp only [splitBits_snd, Function.comp_apply, heV_apply, joinBits_castAdd]
              rfl
            have hψ0_eq : ψ₀.ofLp z =
                ((Real.sqrt 2 : ℂ)⁻¹) *
                  φ₁.ofLp (splitBits (joinBits z (fun _ : Fin 1 => false) ∘ eV)).2 := by
              simp [ψ₀, tensorState_apply, ket_apply, hcast1, h01_n.symm, φ₁', hcast22, hcast21]
            change _ = (Real.sin θ : ℂ) * ψ₀.ofLp z
            rw [hψ0_eq]
            have hbq : (b : ℂ) * (q : ℂ) = (Real.sin θ : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) := by
              dsimp only [q]
              have hs2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
                exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
              have hbne : (b : ℂ) ≠ 0 := by exact_mod_cast hb_pos.ne'
              push_cast
              field_simp [hs2ne, hbne]
            calc (b : ℂ) * φ₁.ofLp (splitBits (joinBits z (fun _ : Fin 1 => false) ∘ eV)).2 *
                  (q : ℂ)
                = ((b : ℂ) * (q : ℂ)) *
                    φ₁.ofLp (splitBits (joinBits z (fun _ : Fin 1 => false) ∘ eV)).2 := by ring
              _ = _ := by rw [hbq]; ring
        · have hdec : decide (¬allEq z) = true := by simp [hall]
          have hne : y ≠ joinBits z (fun _ : Fin 1 => true) := by
            intro h; have := congrFun h (Fin.last (n + m + 2))
            rw [hy, show Fin.last (n + m + 2) = Fin.natAdd (n + m + 2) 0 from rfl,
              joinBits_natAdd] at this
            simp at this
          rw [hdec, ite_eq_right hne, mul_zero]
          symm
          have hψ0z : ψ₀.ofLp z = 0 := by
            simp only [ψ₀, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, tensorState_apply, ket_apply, φ₀', φ₁']
            have hnot0 : ¬((splitBits (n := n) (m := m + 2) (castN z)).1 = zeroStr n ∧
                (splitBits (n := m) (m := 2) (splitBits (castN z)).2).2 = zeroStr 2) := by
              rintro ⟨h1, h2⟩
              apply hall; left
              refine ⟨fun i => by rw [← hcastN_1 z i, h1, zeroStr_apply],
                by rw [← hcastN_22_0 z, h2, zeroStr_apply],
                by rw [← hcastN_22_1 z, h2, zeroStr_apply]⟩
            have hnot1 : ¬((splitBits (n := n) (m := m + 2) (castN z)).1 = oneStr n ∧
                (splitBits (n := m) (m := 2) (splitBits (castN z)).2).2 = oneStr 2) := by
              rintro ⟨h1, h2⟩
              apply hall; right
              refine ⟨fun i => by rw [← hcastN_1 z i, h1, oneStr_apply],
                by rw [← hcastN_22_0 z, h2, oneStr_apply],
                by rw [← hcastN_22_1 z, h2, oneStr_apply]⟩
            by_cases h1 : (splitBits (n := n) (m := m + 2) (castN z)).1 = zeroStr n <;>
              by_cases h2 : (splitBits (n := n) (m := m + 2) (castN z)).1 = oneStr n
            · have hq0 : (splitBits (n := m) (m := 2) (splitBits (castN z)).2).2 ≠ zeroStr 2 :=
                fun h => hnot0 ⟨h1, h⟩
              have hq1 : (splitBits (n := m) (m := 2) (splitBits (castN z)).2).2 ≠ oneStr 2 :=
                fun h => hnot1 ⟨h2, h⟩
              simp [hq0, hq1]
            · have hq0 : (splitBits (n := m) (m := 2) (splitBits (castN z)).2).2 ≠ zeroStr 2 :=
                fun h => hnot0 ⟨h1, h⟩
              simp [h2, hq0]
            · have hq1 : (splitBits (n := m) (m := 2) (splitBits (castN z)).2).2 ≠ oneStr 2 :=
                fun h => hnot1 ⟨h2, h⟩
              simp [h1, hq1]
            · simp [h1, h2]
          change (Real.sin θ : ℂ) * ψ₀.ofLp z = 0
          rw [hψ0z, mul_zero]
      · intro z' _ hz'
        have hne : y ≠ joinBits z' (fun _ : Fin 1 => decide (¬allEq z')) := by
          intro h; apply hz'; funext i
          have := congrFun (hyj.symm.trans h) (Fin.castAdd 1 i)
          simp only [joinBits_castAdd] at this
          exact this.symm
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hytrue : y (Fin.last (n + m + 2)) = true := by
        cases h : y (Fin.last (n + m + 2)) with
        | false => exact absurd h hy
        | true => rfl
      have hy1 : (splitBits (n := n + m + 2) (m := 1) y).2 = oneStr 1 := by
        funext j; fin_cases j; simp only [splitBits_snd, oneStr_apply]; exact hytrue
      have h10_one : oneStr 1 ≠ zeroStr 1 := fun h => by have := congrFun h 0; simp at this
      have hyj : y = joinBits (splitBits (n := n + m + 2) (m :=
        1) y).1 (fun _ : Fin 1 => true) := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [hytrue, show Fin.last (n + m + 2) = Fin.natAdd (n + m + 2) 0 from rfl,
            joinBits_natAdd]
        · simp [show i.castSucc = Fin.castAdd 1 i from rfl]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        tensorState_apply, ket_apply, hy1, h10_one, ↓reduceIte, mul_zero, zero_add, mul_one,
        u1, ← hyj]
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ_le⟩
  have hu1_norm : ‖u1‖ = Real.cos θ := by
    have h1 : ‖W.run (zeroStr N)‖ ^ 2 = 1 := by rw [LayeredCircuit.norm_run, one_pow]
    rw [hW_split, EuclideanSpace.norm_sq_eq] at h1
    have hsplit_z : ∀ z : Fin N → Bool,
        ‖((Real.sin θ : ℂ) • tensorState ψ₀ (ket (zeroStr 1)) +
          tensorState u1 (ket (oneStr 1))).ofLp z‖ ^ 2 =
        ‖((Real.sin θ : ℂ) • tensorState ψ₀ (ket (zeroStr 1))).ofLp z‖ ^ 2 +
        ‖(tensorState u1 (ket (oneStr 1))).ofLp z‖ ^ 2 := by
      intro z
      simp only [WithLp.ofLp_add, Pi.add_apply]
      by_cases h0 : (splitBits z).2 = zeroStr 1
      · have hne : (splitBits z).2 ≠ oneStr 1 := by
          rw [h0]; intro h; have := congrFun h 0; simp at this
        have hz1 : (tensorState u1 (ket (oneStr 1))).ofLp z = 0 := by
          simp [tensorState_apply, ket_apply, hne]
        rw [hz1, add_zero, norm_zero, zero_pow two_ne_zero, add_zero]
      · have hz0 : ((Real.sin θ : ℂ) • tensorState ψ₀ (ket (zeroStr 1))).ofLp z = 0 := by
          simp [tensorState_apply, ket_apply, h0]
        rw [hz0, zero_add, norm_zero, zero_pow two_ne_zero, zero_add]
    simp_rw [hsplit_z] at h1
    rw [Finset.sum_add_distrib, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
      norm_smul, norm_tensorState, norm_tensorState, hψ₀_norm, norm_ket, norm_ket, mul_one,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le] at h1
    have hsq : ‖u1‖ ^ 2 = Real.cos θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg u1, hcos_nonneg]
  let ψ₁ : Qubits (n + m + 2) :=
    if Real.cos θ = 0 then ket (zeroStr (n + m + 2)) else ((Real.cos θ : ℂ)⁻¹) • u1
  have hψ₁_norm : ‖ψ₁‖ = 1 := by
    dsimp only [ψ₁]
    by_cases h0 : Real.cos θ = 0
    · simp [h0, norm_ket]
    · simp only [h0, ↓reduceIte]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcos_nonneg, hu1_norm,
        inv_mul_cancel₀ h0]
  have hW_form : W.run (zeroStr N) =
      (Real.sin θ : ℂ) • tensorState ψ₀ (ket (zeroStr 1)) +
        (Real.cos θ : ℂ) • tensorState ψ₁ (ket (oneStr 1)) := by
    rw [hW_split]
    congr 1
    by_cases h0 : Real.cos θ = 0
    · have hu0 : u1 = 0 := norm_eq_zero.mp (hu1_norm.trans h0)
      ext z; simp [hu0, h0]
    · ext z
      simp only [tensorState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ψ₁, h0,
        ↓reduceIte]
      have hne : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast h0
      field_simp [hne]
  -- Apply `thm_flag_grover`!
  obtain ⟨CG, hCGB, hCGd, hCGg, hCGrun⟩ :=
    thm_flag_grover hB hBinv W hWB hψ₀_norm hψ₁_norm k hW_form
  -- Reindex `CG : LayeredCircuit ((n + m + 2) + 1)` to `LayeredCircuit (n + (m + 3))`.
  let eCast : Fin N ↪ Fin (n + (m + 3)) :=
    (finCongr hNeq).toEmbedding
  let C : LayeredCircuit (n + (m + 3)) := CG.mapWires eCast
  refine ⟨C, LayeredCircuit.isOver_mapWires eCast hCGB, ?_, ?_, ?_⟩
  · rw [LayeredCircuit.depth_mapWires]
    exact hCGd.trans (Nat.add_le_add (Nat.mul_le_mul_right k (by omega)) hWd)
  · rw [LayeredCircuit.gateCount_mapWires]
    exact hCGg.trans (Nat.add_le_add (Nat.mul_le_mul_right k (by omega)) hWg)
  · exact isNekomata_of_flag_grover_cast CG φ₀' φ₁' hφ₀' hφ₁' hNeq hCGrun

end Papers.arxiv_2601_03243
