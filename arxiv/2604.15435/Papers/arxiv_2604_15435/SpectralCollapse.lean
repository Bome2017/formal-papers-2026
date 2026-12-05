module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Burke, Ciaran McGoldrick, "Quantum
   Search without Global Diffusion", arXiv:2604.15435, https://arxiv.org/abs/2604.15435.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15435.BlockAlgebra
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Projection.Trace
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Data.Finsupp.Antitone

/-!
# Quantum Search without Global Diffusion — Spectral Collapse & Principal Angles

Inductive spectral collapse and principal-angle degeneracy of the recursive reflection operators
`W_k` and local diffusers `S_{ψ_k}` on the `2 ^ m`-dimensional invariant subspace
`invariantSubspace h` (`main.tex:79,94,187,189,211,215`).

## Main definitions

- `reducedEigenspaceW`, `reducedEigenspaceS`: `+1` eigenspaces on the reduced space
  `EuclideanSpace ℂ (Fin (k + 2) → Bool)`.
- `eigenspaceW`, `eigenspaceS`: `+1` eigenspaces of `W_{k+1}` and `S_{ψ_{k+1}}` restricted to
  `invariantSubspace h`.

## Main results

- `reduced_cosineOp_sq`: exact scalar cosine-squared identity
  `((W_k S_k + S_k W_k) / 2)² = cos²(2 γ_k) • 1` for all `m = k + 1 ≥ 1`.
- `reduced_projGram_quadratic`: Hermitian projection collapse
  `(P_S P_W P_S)² - P_S P_W P_S = -(sin(2 γ) / 2)² • P_S` (`main.tex:187,215`).
- `finrank_reducedEigenspaceS`, `finrank_reducedEigenspaceW`: exact `2 ^ (m - 1)` eigenspace
  dimensions (`main.tex:187`).
- `reduced_principalAngles_collapse`, `principalAngles_collapse`: complete collapse of
  `Submodule.principalAngles` (`TauCeti`) between `eigenspaceW h ts` and `eigenspaceS h` to
  just two distinct angles `π / 2 - γ` and `γ`, each with multiplicity `2 ^ (m - 2)`
  (`main.tex:79,94,187,211`).
-/

public section

namespace Papers.arxiv_2604_15435

open scoped ComplexOrder InnerProductSpace

/-! ### Core inductive spectral collapse theorem -/

section CoreCollapse

/-- Outermost-register (`r = k + 1`) specialization of `reducedRecursiveReflection_blockLast`. -/
public theorem reducedRecursiveReflection_last_blockLast {k : ℕ} (θ : Fin (k + 2) → ℝ)
    (ts : Fin (k + 2) → ℕ) :
    let θ' := θ ∘ Fin.castSucc
    let ts' := ts ∘ Fin.castSucc
    let Wk := (reducedRecursiveReflection θ' ts' k (Nat.lt_succ_self k)).toLinearMap
    let Sk := (reducedLocalDiffuser θ' (Fin.last k)).toLinearMap
    let tk := ts (Fin.castSucc (Fin.last k))
    (reducedRecursiveReflection θ ts (k + 1) (Nat.lt_succ_self (k + 1))).toLinearMap =
      blockLastOp ((Wk * Sk) ^ tk * Sk * (Sk * Wk) ^ tk) Sk := by
  have hb := reducedRecursiveReflection_blockLast θ ts (k + 1) le_rfl
  simp only [lt_self_iff_false, ↓reduceDIte] at hb
  have hlast : (⟨k, Nat.lt_of_succ_le (le_refl (k + 1))⟩ : Fin (k + 1)) = Fin.last k :=
    Fin.ext rfl
  simpa only [hlast] using hb

/-- **Core Inductive Spectral Collapse Theorem** (`main.tex:79,94,187,189,215`):
For any `m = k + 1 ≥ 1` registers, local angles `θ i ∈ (0, π / 4)`, and intermediate iteration
counts `ts`, the symmetrized cosine operator `C_k = (W_k S_k + S_k W_k) / 2` on the
`2 ^ (k + 1)`-dimensional reduced Hilbert space satisfies the exact scalar equation
`C_k² = cos²(2 γ_k) • 1`. -/
public theorem reduced_cosineOp_sq :
    ∀ (k : ℕ) (θ : Fin (k + 1) → ℝ), (∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) →
      ∀ (ts : Fin (k + 1) → ℕ),
      let W := (reducedRecursiveReflection θ ts k (Nat.lt_succ_self k)).toLinearMap
      let S := (reducedLocalDiffuser θ (Fin.last k)).toLinearMap
      let C := ((1 / 2 : ℂ)) • (W * S + S * W)
      C * C = ((Real.cos (2 * recursiveAngle θ ts k (Nat.lt_succ_self k)) ^ 2 : ℂ)) •
        (1 : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) := by
  intro k
  induction k with
  | zero =>
      intro θ _ ts
      dsimp only
      let α := θ 0
      have hC_eq : ((1 / 2 : ℂ)) •
          ((reducedRecursiveReflection θ ts 0 (Nat.lt_succ_self 0)).toLinearMap *
            (reducedLocalDiffuser θ (Fin.last 0)).toLinearMap +
          (reducedLocalDiffuser θ (Fin.last 0)).toLinearMap *
            (reducedRecursiveReflection θ ts 0 (Nat.lt_succ_self 0)).toLinearMap) =
          (Real.cos (2 * α) : ℂ) • (1 : Module.End ℂ (EuclideanSpace ℂ (Fin 1 → Bool))) := by
        refine LinearMap.ext fun v ↦ ?_
        have hW : ∀ w : EuclideanSpace ℂ (Fin 1 → Bool),
            (reducedOracle 1 w).ofLp (fun _ ↦ true) = -w.ofLp (fun _ ↦ true) ∧
            (reducedOracle 1 w).ofLp (fun _ ↦ false) = w.ofLp (fun _ ↦ false) := by
          intro w
          have h1 : reducedOracle 1 (Cslib.Quantum.ket (fun _ : Fin 1 ↦ true)) =
              -Cslib.Quantum.ket (fun _ : Fin 1 ↦ true) := by
            rw [reducedOracle_ket]; simp
          have hne : (fun _ : Fin 1 ↦ true) ≠ fun _ ↦ false := fun h ↦ by
            have := congrFun h 0; cases this
          have h0 : reducedOracle 1 (Cslib.Quantum.ket (fun _ : Fin 1 ↦ false)) =
              Cslib.Quantum.ket (fun _ : Fin 1 ↦ false) := by
            rw [reducedOracle_ket]; simp [hne.symm]
          have hw : w = w.ofLp (fun _ ↦ true) • Cslib.Quantum.ket (fun _ : Fin 1 ↦ true) +
              w.ofLp (fun _ ↦ false) • Cslib.Quantum.ket (fun _ : Fin 1 ↦ false) := by
            ext b
            have hb : b = (fun _ ↦ true) ∨ b = (fun _ ↦ false) := by
              cases h0b : b 0
              · right; funext i; fin_cases i; exact h0b
              · left; funext i; fin_cases i; exact h0b
            rcases hb with rfl | rfl <;> simp [Cslib.Quantum.ket_apply, hne, hne.symm]
          have hOw : reducedOracle 1 w =
              -w.ofLp (fun _ ↦ true) • Cslib.Quantum.ket (fun _ : Fin 1 ↦ true) +
              w.ofLp (fun _ ↦ false) • Cslib.Quantum.ket (fun _ : Fin 1 ↦ false) := by
            conv_lhs => rw [hw]
            rw [map_add, map_smul, map_smul, h1, h0, smul_neg, neg_smul]
          rw [hOw]
          constructor
          · simp [Cslib.Quantum.ket_apply, hne]
          · simp [Cslib.Quantum.ket_apply, hne.symm]
        have hS : ∀ w : EuclideanSpace ℂ (Fin 1 → Bool),
            (reducedLocalDiffuser θ 0 w).ofLp (fun _ ↦ true) =
              -(Real.cos (2 * α) : ℂ) * w.ofLp (fun _ ↦ true) +
                (Real.sin (2 * α) : ℂ) * w.ofLp (fun _ ↦ false) ∧
            (reducedLocalDiffuser θ 0 w).ofLp (fun _ ↦ false) =
              (Real.sin (2 * α) : ℂ) * w.ofLp (fun _ ↦ true) +
                (Real.cos (2 * α) : ℂ) * w.ofLp (fun _ ↦ false) := by
          intro w
          have hupd : ∀ (c : Fin 1 → Bool) (d : Bool), Function.update c 0 d = fun _ ↦ d := by
            intro c d; funext i; fin_cases i; simp
          constructor
          · rw [reducedLocalDiffuser_apply_ofLp, (reflection_qubitState_apply α _).1]
            simp only [registerSlice_apply, hupd]
          · rw [reducedLocalDiffuser_apply_ofLp, (reflection_qubitState_apply α _).2]
            simp only [registerSlice_apply, hupd]
        ext b
        have hb : b = (fun _ ↦ true) ∨ b = (fun _ ↦ false) := by
          cases h0b : b 0
          · right; funext i; fin_cases i; exact h0b
          · left; funext i; fin_cases i; exact h0b
        rcases hb with rfl | rfl
        · simp only [LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
            one_apply_eq_self, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
            reducedRecursiveReflection_zero, Fin.last_zero, LinearEquiv.coe_coe,
            LinearIsometryEquiv.coe_toLinearEquiv]
          rw [(hW _).1, (hS _).1, (hS _).1, (hW _).1, (hW _).2]
          ring
        · simp only [LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
            one_apply_eq_self, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
            reducedRecursiveReflection_zero, Fin.last_zero, LinearEquiv.coe_coe,
            LinearIsometryEquiv.coe_toLinearEquiv]
          rw [(hW _).2, (hS _).2, (hS _).2, (hW _).1, (hW _).2]
          ring
      rw [hC_eq, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, ← sq, recursiveAngle_zero]
      rfl
  | succ k ih =>
      intro θ hθ ts
      dsimp only
      let θ' := θ ∘ Fin.castSucc
      let ts' := ts ∘ Fin.castSucc
      have hθ' : ∀ i : Fin (k + 1), θ' i ∈ Set.Ioo 0 (Real.pi / 4) := fun i ↦ hθ i.castSucc
      have ihk := ih θ' hθ' ts'
      let Wk := (reducedRecursiveReflection θ' ts' k (Nat.lt_succ_self k)).toLinearMap
      let Sk := (reducedLocalDiffuser θ' (Fin.last k)).toLinearMap
      let tk := ts (Fin.castSucc (Fin.last k))
      let A := (Wk * Sk) ^ tk * Sk * (Sk * Wk) ^ tk
      let B := Sk
      let PA := ((1 / 2 : ℂ)) • (1 + A)
      let PB := ((1 / 2 : ℂ)) • (1 + B)
      have hWk_sq : Wk * Wk = 1 := by
        refine LinearMap.ext fun v ↦ ?_
        have hsym := reducedRecursiveReflection_symm θ' ts' k (Nat.lt_succ_self k)
        simpa [Wk, hsym] using
          (reducedRecursiveReflection θ' ts' k (Nat.lt_succ_self k)).symm_apply_apply v
      have hSk_sq : Sk * Sk = 1 := by
        refine LinearMap.ext fun v ↦ ?_
        have hsym := reducedLocalDiffuser_symm θ' (Fin.last k)
        simpa [Sk, hsym] using
          (reducedLocalDiffuser θ' (Fin.last k)).symm_apply_apply v
      have hA_sq : A * A = 1 := by
        have hWS_SW : (Wk * Sk) * (Sk * Wk) = 1 := by
          calc Wk * Sk * (Sk * Wk) = Wk * (Sk * Sk) * Wk := by simp only [mul_assoc]
            _ = Wk * Wk := by rw [hSk_sq, mul_one]
            _ = 1 := hWk_sq
        have hSW_WS : (Sk * Wk) * (Wk * Sk) = 1 := by
          calc Sk * Wk * (Wk * Sk) = Sk * (Wk * Wk) * Sk := by simp only [mul_assoc]
            _ = Sk * Sk := by rw [hWk_sq, mul_one]
            _ = 1 := hSk_sq
        have hpow_inv : (Sk * Wk) ^ tk * (Wk * Sk) ^ tk = 1 := by
          induction tk with
          | zero => simp
          | succ n ihn =>
              calc (Sk * Wk) ^ (n + 1) * (Wk * Sk) ^ (n + 1)
                  = (Sk * Wk) ^ n * ((Sk * Wk) * (Wk * Sk)) * (Wk * Sk) ^ n := by
                    rw [pow_succ, pow_succ']; simp only [mul_assoc]
                _ = (Sk * Wk) ^ n * (Wk * Sk) ^ n := by rw [hSW_WS, mul_one]
                _ = 1 := ihn
        have hpow_inv' : (Wk * Sk) ^ tk * (Sk * Wk) ^ tk = 1 := by
          induction tk with
          | zero => simp
          | succ n ihn =>
              calc (Wk * Sk) ^ (n + 1) * (Sk * Wk) ^ (n + 1)
                  = (Wk * Sk) ^ n * ((Wk * Sk) * (Sk * Wk)) * (Sk * Wk) ^ n := by
                    rw [pow_succ, pow_succ']; simp only [mul_assoc]
                _ = (Wk * Sk) ^ n * (Sk * Wk) ^ n := by rw [hWS_SW, mul_one]
                _ = 1 := ihn
        dsimp only [A]
        calc (Wk * Sk) ^ tk * Sk * (Sk * Wk) ^ tk * ((Wk * Sk) ^ tk * Sk * (Sk * Wk) ^ tk)
            = (Wk * Sk) ^ tk * Sk * ((Sk * Wk) ^ tk * (Wk * Sk) ^ tk) * Sk * (Sk * Wk) ^ tk := by
              simp only [mul_assoc]
          _ = (Wk * Sk) ^ tk * (Sk * Sk) * (Sk * Wk) ^ tk := by
              rw [hpow_inv, mul_one]; simp only [mul_assoc]
          _ = (Wk * Sk) ^ tk * (Sk * Wk) ^ tk := by rw [hSk_sq, mul_one]
          _ = 1 := hpow_inv'
      have hPA_idemp : PA * PA = PA := half_one_add_involution_idemp hA_sq
      have hPB_idemp : PB * PB = PB := half_one_add_involution_idemp hSk_sq
      have hAB_sum : A * B + B * A =
          ((2 * Real.cos (4 * (tk : ℝ) * recursiveAngle θ' ts' k (Nat.lt_succ_self k)) : ℂ)) •
            (1 : Module.End ℂ _) := by
        have hconj := involution_conj_mul (W := Wk) hSk_sq tk
        rw [hconj.1, hconj.2]
        have hUV : (Wk * Sk) * (Sk * Wk) = 1 := by
          calc Wk * Sk * (Sk * Wk) = Wk * (Sk * Sk) * Wk := by simp only [mul_assoc]
            _ = Wk * Wk := by rw [hSk_sq, mul_one]
            _ = 1 := hWk_sq
        have hVU : (Sk * Wk) * (Wk * Sk) = 1 := by
          calc Sk * Wk * (Wk * Sk) = Sk * (Wk * Wk) * Sk := by simp only [mul_assoc]
            _ = Sk * Sk := by rw [hWk_sq, mul_one]
            _ = 1 := hSk_sq
        exact chebyshev_even_pow hUV hVU ihk tk
      have hdiff_sq : (PA - PB) * (PA - PB) =
          ((Real.sin (2 * (tk : ℝ) * recursiveAngle θ' ts' k (Nat.lt_succ_self k)) ^ 2 : ℂ)) •
            (1 : Module.End ℂ _) := by
        rw [reflection_diff_sq hA_sq hSk_sq]
        have hsub : (2 : ℂ) • (1 : Module.End ℂ _) - A * B - B * A =
            (2 : ℂ) • (1 : Module.End ℂ _) - (A * B + B * A) := by abel
        rw [hsub, hAB_sum, ← sub_smul, smul_smul]
        congr 1
        have hr : (1 / 4 : ℝ) * (2 - 2 * Real.cos (4 * (tk : ℝ) *
            recursiveAngle θ' ts' k (Nat.lt_succ_self k))) =
            Real.sin (2 * (tk : ℝ) * recursiveAngle θ' ts' k (Nat.lt_succ_self k)) ^ 2 := by
          have h := Real.cos_two_mul' (2 * (tk : ℝ) * recursiveAngle θ' ts' k (Nat.lt_succ_self k))
          have h4 : 2 * (2 * (tk : ℝ) * recursiveAngle θ' ts' k (Nat.lt_succ_self k)) =
              4 * (tk : ℝ) * recursiveAngle θ' ts' k (Nat.lt_succ_self k) := by ring
          rw [h4] at h
          have hsc := Real.sin_sq_add_cos_sq
            (2 * (tk : ℝ) * recursiveAngle θ' ts' k (Nat.lt_succ_self k))
          linarith
        have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hr
        simpa using hc
      let W := (reducedRecursiveReflection θ ts (k + 1) (Nat.lt_succ_self (k + 1))).toLinearMap
      let S := (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap
      let PW := ((1 / 2 : ℂ)) • (1 + W)
      let PS := ((1 / 2 : ℂ)) • (1 + S)
      let PSPerp := ((1 / 2 : ℂ)) • (1 - S)
      have hW_block : W = blockLastOp A B :=
        reducedRecursiveReflection_last_blockLast θ ts
      have hPW_block : PW = blockLastOp PA PB := by
        dsimp only [PW, PA, PB]
        rw [hW_block, ← blockLastOp_one, blockLastOp_add, blockLastOp_smul]
      have hS_sq : S * S = 1 := by
        refine LinearMap.ext fun v ↦ ?_
        have hsym := reducedLocalDiffuser_symm θ (Fin.last (k + 1))
        simpa [S, hsym] using
          (reducedLocalDiffuser θ (Fin.last (k + 1))).symm_apply_apply v
      have hPS_idemp : PS * PS = PS := half_one_add_involution_idemp hS_sq
      have hPSPerp_idemp : PSPerp * PSPerp = PSPerp := half_one_sub_involution_idemp hS_sq
      have hPS_add : PS + PSPerp = 1 := by
        dsimp only [PS, PSPerp]
        rw [← smul_add]
        have h2 : (1 + S) + (1 - S) = (2 : ℂ) • (1 : Module.End ℂ _) := by rw [two_smul]; abel
        rw [h2, smul_smul]
        norm_num
      have hPS_comm_diag : ∀ X : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)),
          blockLastOp X X * PS = PS * blockLastOp X X ∧
          blockLastOp X X * PSPerp = PSPerp * blockLastOp X X := by
        intro X
        have hc := blockLastOp_diag_comm_lastDiffuser θ X
        constructor <;> dsimp only [PS, PSPerp, S] <;>
          simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, mul_one,
            one_mul, hc]
      let α := θ (Fin.last (k + 1))
      let s : ℂ := (Real.sin α : ℂ)
      let c : ℂ := (Real.cos α : ℂ)
      let K1 := (s ^ 2) • PA + (c ^ 2) • PB
      let K2 := (c ^ 2) • PA + (s ^ 2) • PB
      let γnext := recursiveAngle θ ts (k + 1) (Nat.lt_succ_self (k + 1))
      have hsin2_next : Real.sin (2 * γnext) ^ 2 =
          Real.sin (2 * (tk : ℝ) * recursiveAngle θ' ts' k (Nat.lt_succ_self k)) ^ 2 *
            Real.sin (2 * α) ^ 2 := by
        have hrec := (recursiveAngle_bounds hθ ts k (Nat.lt_succ_of_lt (Nat.lt_succ_self k))).2
          (Nat.lt_succ_self (k + 1))
        have hcast := recursiveAngle_castSucc θ ts k (Nat.lt_succ_self k)
        dsimp only [γnext, α, tk]
        rw [hrec, mul_pow, sq_abs, ← hcast]
        rfl
      have hK_common : (1 : ℂ) + (4 * (-(s * c) ^ 2 *
          (Real.sin (2 * (tk : ℝ) * recursiveAngle θ' ts' k (Nat.lt_succ_self k)) ^ 2 : ℂ))) =
          (Real.cos (2 * γnext) ^ 2 : ℂ) := by
        have hsin2a : (Real.sin (2 * α) : ℂ) = 2 * s * c := by
          dsimp only [s, c]; exact_mod_cast Real.sin_two_mul α
        have hsc_next : (Real.sin (2 * γnext) : ℂ) ^ 2 + (Real.cos (2 * γnext) : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.sin_sq_add_cos_sq (2 * γnext)
        have hsn : (Real.sin (2 * γnext) : ℂ) ^ 2 =
            (Real.sin (2 * (tk : ℝ) * recursiveAngle θ' ts' k (Nat.lt_succ_self k)) : ℂ) ^ 2 *
              (Real.sin (2 * α) : ℂ) ^ 2 := by exact_mod_cast hsin2_next
        rw [hsin2a] at hsn
        linear_combination -hsc_next + hsn
      have hK1_sq : ((2 : ℂ) • K1 - 1) * ((2 : ℂ) • K1 - 1) =
          ((Real.cos (2 * γnext) ^ 2 : ℂ)) • (1 : Module.End ℂ _) := by
        have hq := projection_mix_sq_sub hPA_idemp hPB_idemp α
        have h1 : ((2 : ℂ) • K1 - 1) * ((2 : ℂ) • K1 - 1) = 1 + (4 : ℂ) • (K1 * K1 - K1) := by
          simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
            smul_smul]
          have h22 : (2 : ℂ) * 2 = 4 := by norm_num
          have h4' : (4 : ℂ) • K1 = (2 : ℂ) • K1 + (2 : ℂ) • K1 := by rw [← add_smul]; norm_num
          rw [h22, h4']
          abel
        calc ((2 : ℂ) • K1 - 1) * ((2 : ℂ) • K1 - 1)
            = (1 : ℂ) • (1 : Module.End ℂ _) + (4 : ℂ) • (K1 * K1 - K1) := by rw [h1, one_smul]
          _ = ((1 : ℂ) + 4 * -(s * c) ^ 2 *
                (Real.sin (2 * (tk : ℝ) * recursiveAngle θ' ts' k (Nat.lt_succ_self k)) ^ 2 : ℂ)) •
                (1 : Module.End ℂ _) := by
              rw [hq, hdiff_sq, smul_smul, smul_smul, ← add_smul]
          _ = ((Real.cos (2 * γnext) ^ 2 : ℂ)) • (1 : Module.End ℂ _) := by
              congr 1; simpa [mul_assoc] using hK_common
      have hK2_sq : ((2 : ℂ) • K2 - 1) * ((2 : ℂ) • K2 - 1) =
          ((Real.cos (2 * γnext) ^ 2 : ℂ)) • (1 : Module.End ℂ _) := by
        have hq := projection_mix_sq_sub hPB_idemp hPA_idemp α
        have hK2_eq : K2 = (s ^ 2) • PB + (c ^ 2) • PA := by dsimp only [K2]; abel
        have hdiff_symm : (PB - PA) * (PB - PA) = (PA - PB) * (PA - PB) := by
          have : PB - PA = -(PA - PB) := by abel
          rw [this, neg_mul_neg]
        have h1 : ((2 : ℂ) • K2 - 1) * ((2 : ℂ) • K2 - 1) = 1 + (4 : ℂ) • (K2 * K2 - K2) := by
          simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
            smul_smul]
          have h22 : (2 : ℂ) * 2 = 4 := by norm_num
          have h4' : (4 : ℂ) • K2 = (2 : ℂ) • K2 + (2 : ℂ) • K2 := by rw [← add_smul]; norm_num
          rw [h22, h4']
          abel
        calc ((2 : ℂ) • K2 - 1) * ((2 : ℂ) • K2 - 1)
            = (1 : ℂ) • (1 : Module.End ℂ _) + (4 : ℂ) • (K2 * K2 - K2) := by rw [h1, one_smul]
          _ = ((1 : ℂ) + 4 * -(s * c) ^ 2 *
                (Real.sin (2 * (tk : ℝ) * recursiveAngle θ' ts' k (Nat.lt_succ_self k)) ^ 2 : ℂ)) •
                (1 : Module.End ℂ _) := by
              rw [hK2_eq, hq, hdiff_symm, hdiff_sq, smul_smul, smul_smul, ← add_smul]
          _ = ((Real.cos (2 * γnext) ^ 2 : ℂ)) • (1 : Module.End ℂ _) := by
              congr 1; simpa [mul_assoc] using hK_common
      let C := ((1 / 2 : ℂ)) • (W * S + S * W)
      have hC_PS : C * PS = blockLastOp ((2 : ℂ) • K1 - 1) ((2 : ℂ) • K1 - 1) * PS := by
        have hW_eq : W = (2 : ℂ) • PW - 1 := by
          dsimp only [PW]; rw [smul_smul]; norm_num
        have hS_PS : S * PS = PS := by
          dsimp only [PS]; rw [mul_smul_comm, mul_add, mul_one, hS_sq, add_comm S 1]
        have h1 : C * PS = PS * W * PS := by
          dsimp only [C]
          rw [smul_mul_assoc, add_mul, mul_assoc, mul_assoc, hS_PS]
          have h2 : W * PS + S * (W * PS) = (2 : ℂ) • (PS * W * PS) := by
            dsimp only [PS]
            rw [smul_mul_assoc, smul_mul_assoc, smul_smul]
            norm_num
            simp only [add_mul, one_mul, mul_assoc]
          rw [h2, smul_smul]; norm_num
        rw [h1, hW_eq, mul_sub, sub_mul, mul_one, mul_smul_comm (2 : ℂ) PS PW,
          smul_mul_assoc (2 : ℂ) (PS * PW) PS, hPS_idemp, hPW_block, projS_blockLastOp_projS]
        have hrhs : blockLastOp ((2 : ℂ) • K1 - 1) ((2 : ℂ) • K1 - 1) * PS =
            (2 : ℂ) • (blockLastOp K1 K1 * PS) - PS := by
          rw [← blockLastOp_sub, blockLastOp_one, sub_mul, one_mul, ← blockLastOp_smul,
            smul_mul_assoc]
        rw [hrhs]
      have hC_PSPerp :
          C * PSPerp = -blockLastOp ((2 : ℂ) • K2 - 1) ((2 : ℂ) • K2 - 1) * PSPerp := by
        have hW_eq : W = (2 : ℂ) • PW - 1 := by
          dsimp only [PW]; rw [smul_smul]; norm_num
        have hS_P : S * PSPerp = -PSPerp := by
          dsimp only [PSPerp]; rw [mul_smul_comm, mul_sub, mul_one, hS_sq, ← smul_neg]
          congr 1; abel
        have h1 : C * PSPerp = -(PSPerp * W * PSPerp) := by
          dsimp only [C]
          rw [smul_mul_assoc, add_mul, mul_assoc, mul_assoc, hS_P, mul_neg]
          have h2 : -(W * PSPerp) + S * (W * PSPerp) = -((2 : ℂ) • (PSPerp * W * PSPerp)) := by
            dsimp only [PSPerp]
            rw [smul_mul_assoc, smul_mul_assoc, smul_smul]
            norm_num
            simp only [sub_mul, one_mul, mul_assoc, smul_sub]
            abel
          rw [h2, smul_neg, smul_smul]; norm_num
        rw [h1, hW_eq, mul_sub, sub_mul, mul_one, mul_smul_comm (2 : ℂ) PSPerp PW,
          smul_mul_assoc (2 : ℂ) (PSPerp * PW) PSPerp, hPSPerp_idemp, hPW_block,
          projSPerp_blockLastOp_projSPerp]
        have hrhs : -blockLastOp ((2 : ℂ) • K2 - 1) ((2 : ℂ) • K2 - 1) * PSPerp =
            -((2 : ℂ) • (blockLastOp K2 K2 * PSPerp) - PSPerp) := by
          rw [neg_mul, ← blockLastOp_sub, blockLastOp_one, sub_mul, one_mul, ← blockLastOp_smul,
            smul_mul_assoc]
        rw [hrhs]
      have hC_comm_S : C * S = S * C := by
        dsimp only [C]
        simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, hS_sq, mul_one]
        congr 1
        rw [← mul_assoc S S W, hS_sq, one_mul, add_comm W]
      have hC_comm_PS : C * PS = PS * C := by
        dsimp only [PS]
        simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hC_comm_S]
      have hC_comm_PSPerp : C * PSPerp = PSPerp * C := by
        dsimp only [PSPerp]
        simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, hC_comm_S]
      have hC2_PS : C * C * PS = ((Real.cos (2 * γnext) ^ 2 : ℂ)) • PS := by
        calc C * C * PS = C * (C * (PS * PS)) := by rw [hPS_idemp, mul_assoc]
          _ = C * ((C * PS) * PS) := by rw [mul_assoc C PS]
          _ = C * ((PS * C) * PS) := by rw [hC_comm_PS]
          _ = (C * PS) * (C * PS) := by simp only [mul_assoc]
          _ = (blockLastOp ((2 : ℂ) • K1 - 1) ((2 : ℂ) • K1 - 1) * PS) *
                (blockLastOp ((2 : ℂ) • K1 - 1) ((2 : ℂ) • K1 - 1) * PS) := by rw [hC_PS]
          _ = (blockLastOp ((2 : ℂ) • K1 - 1) ((2 : ℂ) • K1 - 1) *
                blockLastOp ((2 : ℂ) • K1 - 1) ((2 : ℂ) • K1 - 1)) * (PS * PS) := by
              rw [mul_assoc, ← mul_assoc PS (blockLastOp _ _), ← (hPS_comm_diag _).1, mul_assoc,
                mul_assoc]
          _ = ((Real.cos (2 * γnext) ^ 2 : ℂ)) • PS := by
              rw [hPS_idemp, blockLastOp_mul, hK1_sq, ← blockLastOp_smul, blockLastOp_one,
                smul_mul_assoc, one_mul]
      have hC2_PSPerp : C * C * PSPerp = ((Real.cos (2 * γnext) ^ 2 : ℂ)) • PSPerp := by
        calc C * C * PSPerp = C * (C * (PSPerp * PSPerp)) := by rw [hPSPerp_idemp, mul_assoc]
          _ = C * ((C * PSPerp) * PSPerp) := by rw [mul_assoc C PSPerp]
          _ = C * ((PSPerp * C) * PSPerp) := by rw [hC_comm_PSPerp]
          _ = (C * PSPerp) * (C * PSPerp) := by simp only [mul_assoc]
          _ = (-blockLastOp ((2 : ℂ) • K2 - 1) ((2 : ℂ) • K2 - 1) * PSPerp) *
                (-blockLastOp ((2 : ℂ) • K2 - 1) ((2 : ℂ) • K2 - 1) * PSPerp) := by rw [hC_PSPerp]
          _ = (blockLastOp ((2 : ℂ) • K2 - 1) ((2 : ℂ) • K2 - 1) *
                blockLastOp ((2 : ℂ) • K2 - 1) ((2 : ℂ) • K2 - 1)) * (PSPerp * PSPerp) := by
              simp only [neg_mul, mul_neg, neg_neg]
              rw [mul_assoc, ← mul_assoc PSPerp (blockLastOp _ _), ← (hPS_comm_diag _).2,
                mul_assoc, mul_assoc]
          _ = ((Real.cos (2 * γnext) ^ 2 : ℂ)) • PSPerp := by
              rw [hPSPerp_idemp, blockLastOp_mul, hK2_sq, ← blockLastOp_smul, blockLastOp_one,
                smul_mul_assoc, one_mul]
      calc C * C = C * C * 1 := (mul_one _).symm
        _ = C * C * (PS + PSPerp) := by rw [hPS_add]
        _ = C * C * PS + C * C * PSPerp := mul_add _ _ _
        _ = ((Real.cos (2 * γnext) ^ 2 : ℂ)) • (PS + PSPerp) := by
            rw [hC2_PS, hC2_PSPerp, smul_add]
        _ = ((Real.cos (2 * γnext) ^ 2 : ℂ)) • 1 := by rw [hPS_add]

/-- Abstract Hermitian projection quadratic collapse: for any endomorphism `W` and involution `S`
satisfying `((W S + S W) / 2)² = cos²(2 γ) • 1`, the operator `M = P_S P_W P_S` satisfies
`M² - M = -(sin(2 γ) / 2)² • P_S`. -/
public theorem projGram_quadratic_of_cosineOp_sq {E : Type*} [AddCommGroup E] [Module ℂ E]
    {W S PW PS M : Module.End ℂ E} (hS_sq : S * S = 1)
    (hPW : PW = ((1 / 2 : ℂ)) • (1 + W)) (hPS : PS = ((1 / 2 : ℂ)) • (1 + S))
    (hM : M = PS * PW * PS) {γ : ℝ}
    (hC_sq : (((1 / 2 : ℂ)) • (W * S + S * W)) * (((1 / 2 : ℂ)) • (W * S + S * W)) =
      ((Real.cos (2 * γ) ^ 2 : ℂ)) • (1 : Module.End ℂ E)) :
    M * M - M = -(((Real.sin (2 * γ) / 2) ^ 2 : ℂ)) • PS := by
  have hPS_idemp : PS * PS = PS := by rw [hPS]; exact half_one_add_involution_idemp hS_sq
  have hS_PS : S * PS = PS := by
    rw [hPS, mul_smul_comm, mul_add, mul_one, hS_sq, add_comm S 1]
  let C : Module.End ℂ E := ((1 / 2 : ℂ)) • (W * S + S * W)
  have hC_comm_S : C * S = S * C := by
    dsimp only [C]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, hS_sq, mul_one]
    congr 1
    rw [← mul_assoc S S W, hS_sq, one_mul, add_comm W]
  have hC_comm_PS : C * PS = PS * C := by
    rw [hPS]
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hC_comm_S]
  have hC_PS : C * PS = (2 : ℂ) • M - PS := by
    have hW_eq : W = (2 : ℂ) • PW - 1 := by
      rw [hPW, smul_smul]; norm_num
    have h1 : C * PS = PS * W * PS := by
      dsimp only [C]
      rw [smul_mul_assoc, add_mul, mul_assoc, mul_assoc, hS_PS]
      have h2 : W * PS + S * (W * PS) = (2 : ℂ) • (PS * W * PS) := by
        calc W * PS + S * (W * PS) = (1 + S) * (W * PS) := by rw [add_mul, one_mul]
          _ = (2 : ℂ) • (((1 / 2 : ℂ) • (1 + S)) * (W * PS)) := by
                rw [smul_mul_assoc, smul_smul]; norm_num
          _ = (2 : ℂ) • (PS * W * PS) := by rw [← hPS, mul_assoc]
      rw [h2, smul_smul]; norm_num
    rw [h1, hW_eq, mul_sub, sub_mul, mul_one, mul_smul_comm (2 : ℂ) PS PW,
      smul_mul_assoc (2 : ℂ) (PS * PW) PS, hPS_idemp, ← hM]
  have hM_PS : M * PS = M := by rw [hM, mul_assoc, hPS_idemp]
  have hPS_M : PS * M = M := by rw [hM, ← mul_assoc, ← mul_assoc, hPS_idemp]
  have hsq : ((2 : ℂ) • M - PS) * ((2 : ℂ) • M - PS) =
      ((Real.cos (2 * γ) ^ 2 : ℂ)) • PS := by
    calc ((2 : ℂ) • M - PS) * ((2 : ℂ) • M - PS)
        = (C * PS) * (C * PS) := by rw [hC_PS]
      _ = (C * C) * (PS * PS) := by
          rw [mul_assoc, ← mul_assoc PS C, ← hC_comm_PS, mul_assoc, mul_assoc]
      _ = ((Real.cos (2 * γ) ^ 2 : ℂ)) • PS := by
          rw [hPS_idemp, hC_sq, smul_mul_assoc, one_mul]
  have hexp : ((2 : ℂ) • M - PS) * ((2 : ℂ) • M - PS) = (4 : ℂ) • (M * M - M) + PS := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hM_PS, hPS_M, hPS_idemp,
      smul_sub, smul_smul]
    have h22 : (2 : ℂ) * 2 = 4 := by norm_num
    have h4' : (4 : ℂ) • M = (2 : ℂ) • M + (2 : ℂ) • M := by rw [← add_smul]; norm_num
    rw [h22, h4']
    abel
  have h4eq : (4 : ℂ) • (M * M - M) = ((Real.cos (2 * γ) ^ 2 - 1 : ℂ)) • PS := by
    have h := congrArg (fun X : Module.End ℂ E ↦ X - PS) hsq
    rw [hexp, add_sub_cancel_right] at h
    rw [h, sub_smul, one_smul]
  have hdiv := congrArg (fun X : Module.End ℂ E ↦ ((1 / 4 : ℂ)) • X) h4eq
  simp only [smul_smul] at hdiv
  have h14 : (1 / 4 : ℂ) * 4 = 1 := by ring
  rw [h14, one_smul] at hdiv
  rw [hdiv]
  congr 1
  have hsc : (Real.sin (2 * γ) : ℂ) ^ 2 + (Real.cos (2 * γ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (2 * γ)
  linear_combination (1 / 4 : ℂ) * hsc

/-- **Hermitian Projection Quadratic Collapse** (`main.tex:187,215`):
For `m = k + 2 ≥ 2` registers, `M = P_S P_W P_S` on `EuclideanSpace ℂ (Fin (k + 2) → Bool)`
satisfies `M² - M = -(sin(2 γ) / 2)² • P_S`. -/
public theorem reduced_projGram_quadratic {k : ℕ} (θ : Fin (k + 2) → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) (ts : Fin (k + 2) → ℕ) :
    let W := (reducedRecursiveReflection θ ts (k + 1) (Nat.lt_succ_self (k + 1))).toLinearMap
    let S := (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap
    let PW := ((1 / 2 : ℂ)) • (1 + W)
    let PS := ((1 / 2 : ℂ)) • (1 + S)
    let M := PS * PW * PS
    M * M - M =
      -(((Real.sin (2 * recursiveAngle θ ts (k + 1) (Nat.lt_succ_self (k + 1))) / 2) ^ 2 :
        ℂ)) • PS := by
  intro W S PW PS M
  have hS_sq : S * S = 1 := by
    refine LinearMap.ext fun v ↦ ?_
    have hsym := reducedLocalDiffuser_symm θ (Fin.last (k + 1))
    simpa [S, hsym] using (reducedLocalDiffuser θ (Fin.last (k + 1))).symm_apply_apply v
  have hC : (((1 / 2 : ℂ)) • (W * S + S * W)) * (((1 / 2 : ℂ)) • (W * S + S * W)) =
      ((Real.cos (2 * recursiveAngle θ ts (k + 1) (Nat.lt_succ_self (k + 1))) ^ 2 : ℂ)) •
        (1 : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool))) :=
    reduced_cosineOp_sq (k + 1) θ hθ ts
  exact projGram_quadratic_of_cosineOp_sq (W := W) (S := S) (PW := PW) (PS := PS) (M := M)
    hS_sq rfl rfl rfl hC

end CoreCollapse

/-! ### Eigenspaces, dimensions `2 ^ (m - 1)`, and exact `Submodule.principalAngles` collapse -/

section PrincipalAnglesCollapse

/-- The `+1` eigenspace of the reduced outermost diffuser `S_{k+1}` inside
`EuclideanSpace ℂ (Fin (k + 2) → Bool)`. -/
public noncomputable def reducedEigenspaceS {k : ℕ} (θ : Fin (k + 2) → ℝ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) :=
  Module.End.eigenspace (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap 1

/-- The `+1` eigenspace of the reduced recursive reflection `W_{k+1}` inside
`EuclideanSpace ℂ (Fin (k + 2) → Bool)`. -/
public noncomputable def reducedEigenspaceW {k : ℕ} (θ : Fin (k + 2) → ℝ)
    (ts : Fin (k + 2) → ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) :=
  Module.End.eigenspace
    (reducedRecursiveReflection θ ts (k + 1) (Nat.lt_succ_self (k + 1))).toLinearMap 1

/-- For any self-adjoint unitary involution `U`, the orthogonal projection onto its
`+1` eigenspace is `(1 / 2) • (1 + U)`. -/
private theorem starProjection_eigenspace_one_of_involution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (U : E ≃ₗᵢ[ℂ] E) (hU : U.symm = U) :
    (Module.End.eigenspace U.toLinearMap 1).starProjection.toLinearMap =
      ((1 / 2 : ℂ)) • (1 + U.toLinearMap) := by
  let K := Module.End.eigenspace U.toLinearMap 1
  have hUsq : ∀ v : E, U (U v) = v := fun v ↦ by simpa [hU] using U.symm_apply_apply v
  have hmem : ∀ v : E, ((1 / 2 : ℂ) • (v + U v)) ∈ K := by
    intro v
    rw [Module.End.mem_eigenspace_iff, one_smul]
    change U ((1 / 2 : ℂ) • (v + U v)) = (1 / 2 : ℂ) • (v + U v)
    rw [map_smul, map_add, hUsq, add_comm]
  have horth : ∀ v : E, (v - (1 / 2 : ℂ) • (v + U v)) ∈ Kᗮ := by
    intro v
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [Module.End.mem_eigenspace_iff, one_smul] at hw
    have hwU : U w = w := hw
    have hinner : ⟪w, U v⟫_ℂ = ⟪w, v⟫_ℂ := by
      calc ⟪w, U v⟫_ℂ = ⟪U w, U v⟫_ℂ := by rw [hwU]
        _ = ⟪w, v⟫_ℂ := U.inner_map_map w v
    rw [inner_sub_right, inner_smul_right, inner_add_right, hinner]
    ring
  refine LinearMap.ext fun v ↦ ?_
  let w := (1 / 2 : ℂ) • (v + U v)
  have hsplit : v = w + (v - w) := (add_sub_cancel w v).symm
  have hp1 : K.starProjection w = w := Submodule.starProjection_eq_self_iff.2 (hmem v)
  have hp2 : K.starProjection (v - w) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff K).2 (horth v)
  change K.starProjection v = w
  calc K.starProjection v = K.starProjection (w + (v - w)) := by rw [← hsplit]
    _ = K.starProjection w + K.starProjection (v - w) := map_add _ _ _
    _ = w := by rw [hp1, hp2, add_zero]

/-- Dimension of the `+1` eigenspace of any reduced local diffuser `reducedLocalDiffuser θ j` on
`EuclideanSpace ℂ (Fin (k + 1) → Bool)` is `2 ^ k` (`main.tex:187`). -/
public theorem finrank_eigenspace_reducedLocalDiffuser {k : ℕ} (θ : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) :
    Module.finrank ℂ (Module.End.eigenspace (reducedLocalDiffuser θ j).toLinearMap 1) = 2 ^ k := by
  let S := reducedLocalDiffuser θ j
  have hS : S.symm = S := reducedLocalDiffuser_symm θ j
  have hP := starProjection_eigenspace_one_of_involution S hS
  have htr_proj : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))
      (Module.End.eigenspace S.toLinearMap 1).starProjection.toLinearMap =
      (Module.finrank ℂ (Module.End.eigenspace S.toLinearMap 1) : ℂ) :=
    Submodule.trace_starProjection (Module.End.eigenspace S.toLinearMap 1)
  have htr_S : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) S.toLinearMap = 0 := by
    let e := EuclideanSpace.basisFun (Fin (k + 1) → Bool) ℂ
    rw [LinearMap.trace_eq_matrix_trace ℂ e.toBasis, Matrix.trace]
    have hdiag : ∀ b : Fin (k + 1) → Bool,
        LinearMap.toMatrix e.toBasis e.toBasis S.toLinearMap b b =
          if b j then -(Real.cos (2 * θ j) : ℂ) else (Real.cos (2 * θ j) : ℂ) := by
      intro b
      rw [LinearMap.toMatrix_apply]
      have hcoord : ∀ v : EuclideanSpace ℂ (Fin (k + 1) → Bool), e.toBasis.repr v b = v.ofLp b :=
        fun _ ↦ rfl
      have heb : e.toBasis b = Cslib.Quantum.ket b := by
        ext a
        change e.toBasis.repr (e.toBasis b) a = (Cslib.Quantum.ket b).ofLp a
        rw [e.toBasis.repr_self, Finsupp.single_apply, Cslib.Quantum.ket_apply]
        by_cases h : b = a
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hcoord, heb]
      change (reducedLocalDiffuser θ j (Cslib.Quantum.ket b)).ofLp b = _
      have hketb : Cslib.Quantum.ket b = tensorState (fun i ↦ Cslib.Quantum.ket (b i)) :=
        (tensorState_ket b).symm
      rw [hketb, reducedLocalDiffuser_tensorState, tensorState_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      have hrest : ∏ i ∈ Finset.univ.erase j,
          (Function.update (fun i ↦ Cslib.Quantum.ket (b i)) j
            ((ℂ ∙ qubitState (θ j)).reflection (Cslib.Quantum.ket (b j))) i).ofLp (b i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Cslib.Quantum.ket_apply]
        simp
      rw [hrest, mul_one]
      cases hbj : b j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [(reflection_qubitState_apply (θ j) _).2]
        simp [Cslib.Quantum.ket_apply]
      · simp only [↓reduceIte]
        rw [(reflection_qubitState_apply (θ j) _).1]
        simp [Cslib.Quantum.ket_apply]
    simp only [Matrix.diag_apply, hdiag]
    have hflip : ∀ b : Fin (k + 1) → Bool,
        (if b j = true then -(Real.cos (2 * θ j) : ℂ) else (Real.cos (2 * θ j) : ℂ)) +
        (if (Function.update b j (!b j)) j = true then -(Real.cos (2 * θ j) : ℂ)
          else (Real.cos (2 * θ j) : ℂ)) = 0 := by
      intro b
      rw [Function.update_self]
      cases b j <;> simp
    have hbij : ∑ b : Fin (k + 1) → Bool,
        (if (Function.update b j (!b j)) j = true then -(Real.cos (2 * θ j) : ℂ)
          else (Real.cos (2 * θ j) : ℂ)) =
        ∑ b : Fin (k + 1) → Bool,
        (if b j = true then -(Real.cos (2 * θ j) : ℂ) else (Real.cos (2 * θ j) : ℂ)) := by
      refine Fintype.sum_equiv
        { toFun := fun b ↦ Function.update b j (!b j)
          invFun := fun b ↦ Function.update b j (!b j)
          left_inv := fun b ↦ by
            funext i
            by_cases hij : i = j
            · subst hij; simp
            · simp [Function.update_of_ne hij]
          right_inv := fun b ↦ by
            funext i
            by_cases hij : i = j
            · subst hij; simp
            · simp [Function.update_of_ne hij] } _ _ (fun _ ↦ rfl)
    have h2sum : (2 : ℂ) * ∑ b : Fin (k + 1) → Bool,
        (if b j = true then -(Real.cos (2 * θ j) : ℂ) else (Real.cos (2 * θ j) : ℂ)) = 0 := by
      calc (2 : ℂ) * ∑ b : Fin (k + 1) → Bool,
            (if b j = true then -(Real.cos (2 * θ j) : ℂ) else (Real.cos (2 * θ j) : ℂ))
          = ∑ b : Fin (k + 1) → Bool,
              (if b j = true then -(Real.cos (2 * θ j) : ℂ) else (Real.cos (2 * θ j) : ℂ)) +
            ∑ b : Fin (k + 1) → Bool,
              (if (Function.update b j (!b j)) j = true then -(Real.cos (2 * θ j) : ℂ)
                else (Real.cos (2 * θ j) : ℂ)) := by rw [hbij, two_mul]
        _ = ∑ b : Fin (k + 1) → Bool,
              ((if b j = true then -(Real.cos (2 * θ j) : ℂ) else (Real.cos (2 * θ j) : ℂ)) +
              (if (Function.update b j (!b j)) j = true then -(Real.cos (2 * θ j) : ℂ)
                else (Real.cos (2 * θ j) : ℂ))) := (Finset.sum_add_distrib).symm
        _ = 0 := Finset.sum_eq_zero fun b _ ↦ hflip b
    exact mul_eq_zero.mp h2sum |>.resolve_left (by norm_num)
  rw [hP, map_smul, map_add, LinearMap.trace_one, htr_S, add_zero, finrank_euclideanSpace,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htr_proj
  have hcast :
      (Module.finrank ℂ (Module.End.eigenspace S.toLinearMap 1) : ℂ) = ((2 ^ k : ℕ) : ℂ) := by
    rw [← htr_proj, pow_succ]
    push_cast
    ring
  exact_mod_cast hcast

/-- `reducedEigenspaceS` has dimension `2 ^ (k + 1)` (`= 2 ^ (m - 1)`, `main.tex:187`). -/
public theorem finrank_reducedEigenspaceS {k : ℕ} (θ : Fin (k + 2) → ℝ) :
    Module.finrank ℂ (reducedEigenspaceS θ) = 2 ^ (k + 1) :=
  finrank_eigenspace_reducedLocalDiffuser θ (Fin.last (k + 1))

/-- `reducedEigenspaceW` has dimension `2 ^ (k + 1)` (`= 2 ^ (m - 1)`, `main.tex:187`). -/
public theorem finrank_reducedEigenspaceW {k : ℕ} (θ : Fin (k + 2) → ℝ)
    (ts : Fin (k + 2) → ℕ) :
    Module.finrank ℂ (reducedEigenspaceW θ ts) = 2 ^ (k + 1) := by
  let hk' : k < k + 2 := Nat.lt_of_succ_lt (Nat.lt_succ_self (k + 1))
  let W := reducedRecursiveReflection θ ts k hk'
  let S := reducedLocalDiffuser θ ⟨k, hk'⟩
  let U := (W * S) ^ (ts ⟨k, hk'⟩)
  have hmap : reducedEigenspaceW θ ts =
      (Module.End.eigenspace S.toLinearMap 1).map U.toLinearEquiv.toLinearMap := by
    ext v
    simp only [reducedEigenspaceW, reducedRecursiveReflection_succ, Submodule.mem_map,
      Module.End.mem_eigenspace_iff, one_smul, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · intro hv
      refine ⟨U.symm v, ?_, U.apply_symm_apply v⟩
      have h1 : U (S (U.symm v)) = v := hv
      have h2 := congrArg U.symm h1
      simpa only [LinearIsometryEquiv.symm_apply_apply] using h2
    · rintro ⟨w, hw, rfl⟩
      change U (S (U.symm (U w))) = U w
      rw [U.symm_apply_apply, hw]
  rw [hmap, LinearEquiv.finrank_map_eq]
  exact finrank_eigenspace_reducedLocalDiffuser θ ⟨k, hk'⟩

/-- Trace of the projected block operator `blockLastOp X X * P_S` equals `trace X`. -/
private theorem trace_blockLastOp_diag_mul_projS {k : ℕ} (θ : Fin (k + 2) → ℝ)
    (X : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) :
    let PS : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) :=
      ((1 / 2 : ℂ)) • (1 + (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap)
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) (blockLastOp X X * PS) =
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) X := by
  intro PS
  let α := θ (Fin.last (k + 1))
  let s : ℂ := (Real.sin α : ℂ)
  let c : ℂ := (Real.cos α : ℂ)
  let e2 := EuclideanSpace.basisFun (Fin (k + 2) → Bool) ℂ
  let e1 := EuclideanSpace.basisFun (Fin (k + 1) → Bool) ℂ
  rw [LinearMap.trace_eq_matrix_trace ℂ e2.toBasis, LinearMap.trace_eq_matrix_trace ℂ e1.toBasis,
    Matrix.trace, Matrix.trace]
  have hdiag : ∀ (b : Fin (k + 1) → Bool) (d : Bool),
      LinearMap.toMatrix e2.toBasis e2.toBasis (blockLastOp X X * PS)
          (Fin.snoc b d) (Fin.snoc b d) =
        (if d then s ^ 2 else c ^ 2) *
          LinearMap.toMatrix e1.toBasis e1.toBasis X b b := by
    intro b d
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hcoord2 : ∀ v : EuclideanSpace ℂ (Fin (k + 2) → Bool),
        e2.toBasis.repr v (Fin.snoc b d) = (lastSlice d v).ofLp b := fun v ↦ by
      rw [lastSlice_apply]; rfl
    have hcoord1 : ∀ v : EuclideanSpace ℂ (Fin (k + 1) → Bool),
        e1.toBasis.repr v b = v.ofLp b := fun _ ↦ rfl
    rw [hcoord2, hcoord1, mul_apply_eq_comp]
    have hslice_eb : ∀ d' : Bool,
        lastSlice d' (e2.toBasis (Fin.snoc b d)) = if d = d' then e1.toBasis b else 0 := by
      intro d'
      ext a
      have h2 : (lastSlice d' (e2.toBasis (Fin.snoc b d))).ofLp a =
          e2.toBasis.repr (e2.toBasis (Fin.snoc b d)) (Fin.snoc a d') := by
        rw [lastSlice_apply]; rfl
      rw [h2, e2.toBasis.repr_self, Finsupp.single_apply]
      by_cases hdd : d = d'
      · subst hdd
        simp only [↓reduceIte]
        have h1 : (e1.toBasis b).ofLp a = e1.toBasis.repr (e1.toBasis b) a := rfl
        rw [h1, e1.toBasis.repr_self, Finsupp.single_apply]
        by_cases hab : b = a
        · subst hab; simp
        · have hne : Fin.snoc (α := fun _ ↦ Bool) b d ≠ Fin.snoc (α := fun _ ↦ Bool) a d :=
            fun h ↦ hab (funext fun i ↦ by
              have hi := congrArg (fun f : Fin (k + 2) → Bool ↦ f i.castSucc) h
              simpa using hi)
          simp [hab, hne]
      · simp only [hdd, ↓reduceIte, PiLp.zero_apply]
        have hne : Fin.snoc (α := fun _ ↦ Bool) b d ≠ Fin.snoc (α := fun _ ↦ Bool) a d' :=
          fun h ↦ hdd (by
            have hl := congrArg (fun f : Fin (k + 2) → Bool ↦ f (Fin.last (k + 1))) h
            simpa using hl)
        simp [hne]
    cases d
    · rw [lastSlice_blockLastOp_false, (lastSlice_projS θ _).2, hslice_eb true, hslice_eb false]
      simp only [Bool.false_eq_true, ↓reduceIte, smul_zero, zero_add, map_smul, PiLp.smul_apply,
        smul_eq_mul]
      rfl
    · rw [lastSlice_blockLastOp_true, (lastSlice_projS θ _).1, hslice_eb true, hslice_eb false]
      simp only [↓reduceIte, Bool.true_eq_false, smul_zero, add_zero, map_smul, PiLp.smul_apply,
        smul_eq_mul]
      rfl
  let snocEq : ((Fin (k + 1) → Bool) × Bool) ≃ (Fin (k + 2) → Bool) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun b ↦ (Fin.init b, b (Fin.last (k + 1)))
      left_inv := fun ⟨b, d⟩ ↦ by simp
      right_inv := fun b ↦ Fin.snoc_init_self b }
  simp only [Matrix.diag_apply]
  calc ∑ i : Fin (k + 2) → Bool,
        LinearMap.toMatrix e2.toBasis e2.toBasis (blockLastOp X X * PS) i i
      = ∑ p : (Fin (k + 1) → Bool) × Bool,
          LinearMap.toMatrix e2.toBasis e2.toBasis (blockLastOp X X * PS)
            (Fin.snoc p.1 p.2) (Fin.snoc p.1 p.2) :=
        (Fintype.sum_equiv snocEq _ _ fun _ ↦ rfl).symm
    _ = ∑ b : Fin (k + 1) → Bool, ∑ d : Bool,
          LinearMap.toMatrix e2.toBasis e2.toBasis (blockLastOp X X * PS)
            (Fin.snoc b d) (Fin.snoc b d) := Fintype.sum_prod_type _
    _ = ∑ b : Fin (k + 1) → Bool, LinearMap.toMatrix e1.toBasis e1.toBasis X b b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Fintype.sum_bool, hdiag b true, hdiag b false]
        have hsc : s ^ 2 + c ^ 2 = 1 := by
          dsimp only [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq α
        simp only [↓reduceIte, Bool.false_eq_true]
        linear_combination (LinearMap.toMatrix e1.toBasis e1.toBasis X b b) * hsc

/-- **Exact Principal-Angle Collapse on the Reduced Space** (`main.tex:79,94,187,211`):
On `EuclideanSpace ℂ (Fin (k + 2) → Bool)` (`m = k + 2 ≥ 2`), the `2 ^ (k + 1)` principal angles
(`TauCeti`'s `Submodule.principalAngles`) between the reflected eigenspaces `reducedEigenspaceW`
and `reducedEigenspaceS` collapse to **just two distinct values**: `π / 2 - γ` and `γ`, each with
exact multiplicity `2 ^ k` (`= 2 ^ (m - 2)`). -/
public theorem reduced_principalAngles_collapse {k : ℕ} (θ : Fin (k + 2) → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) (ts : Fin (k + 2) → ℕ)
    (hγpos : 0 < recursiveAngle θ ts (k + 1) (Nat.lt_succ_self (k + 1))) (i : ℕ) :
    (reducedEigenspaceW θ ts).principalAngles (reducedEigenspaceS θ) i =
      if i < 2 ^ k then
        Real.pi / 2 - recursiveAngle θ ts (k + 1) (Nat.lt_succ_self (k + 1))
      else if i < 2 ^ (k + 1) then
        recursiveAngle θ ts (k + 1) (Nat.lt_succ_self (k + 1))
      else 0 := by
  let U := reducedEigenspaceW θ ts
  let V := reducedEigenspaceS θ
  let γ := recursiveAngle θ ts (k + 1) (Nat.lt_succ_self (k + 1))
  have hγ_mem := (recursiveAngle_bounds hθ ts (k + 1) (Nat.lt_succ_self (k + 1))).1
  have hγ_lt : γ < Real.pi / 4 := hγ_mem.2
  have hsin_pos : 0 < Real.sin γ :=
    Real.sin_pos_of_pos_of_lt_pi hγpos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos γ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_lt_cos : Real.sin γ < Real.cos γ := by
    have h1 : Real.cos γ = Real.sin (Real.pi / 2 - γ) := (Real.sin_pi_div_two_sub γ).symm
    rw [h1]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [hγpos]) (by linarith)
  have hsin2_pos : 0 < Real.sin (2 * γ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos2_pos : 0 < Real.cos (2 * γ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hdimU : Module.finrank ℂ U = 2 ^ (k + 1) := finrank_reducedEigenspaceW θ ts
  have hdimV : Module.finrank ℂ V = 2 ^ (k + 1) := finrank_reducedEigenspaceS θ
  let T : EuclideanSpace ℂ (Fin (k + 2) → Bool) →ₗ[ℂ] EuclideanSpace ℂ (Fin (k + 2) → Bool) :=
    (V.sinThetaMap U).toLinearMap
  let G : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) := LinearMap.adjoint T ∘ₗ T
  let PW : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) :=
    ((1 / 2 : ℂ)) •
      (1 + (reducedRecursiveReflection θ ts (k + 1) (Nat.lt_succ_self (k + 1))).toLinearMap)
  let PS : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) :=
    ((1 / 2 : ℂ)) • (1 + (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap)
  have hPU : U.starProjection.toLinearMap = PW :=
    starProjection_eigenspace_one_of_involution _ (reducedRecursiveReflection_symm θ ts _ _)
  have hPV : V.starProjection.toLinearMap = PS :=
    starProjection_eigenspace_one_of_involution _ (reducedLocalDiffuser_symm _ _)
  have hG_eq : G = PS - PS * PW * PS := by
    refine LinearMap.ext fun x ↦ ?_
    have hadj : (LinearMap.adjoint (V.sinThetaMap U).toLinearMap ∘ₗ
        (V.sinThetaMap U).toLinearMap) x =
        V.starProjection x - V.starProjection (U.starProjection (V.starProjection x)) := by
      rw [Submodule.sinThetaMap_def, ContinuousLinearMap.toLinearMap_comp, LinearMap.adjoint_comp,
        Uᗮ.starProjection_isSymmetric.adjoint_eq, V.starProjection_isSymmetric.adjoint_eq]
      have hidemU : ∀ y : EuclideanSpace ℂ (Fin (k + 2) → Bool),
          U.starProjection (U.starProjection y) = U.starProjection y := fun y ↦
        Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem y)
      have hidemV : ∀ y : EuclideanSpace ℂ (Fin (k + 2) → Bool),
          V.starProjection (V.starProjection y) = V.starProjection y := fun y ↦
        Submodule.starProjection_eq_self_iff.2 (V.starProjection_apply_mem y)
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        Submodule.starProjection_orthogonal_val, map_sub, hidemU, hidemV, sub_self, map_zero,
        sub_zero]
    change (LinearMap.adjoint (V.sinThetaMap U).toLinearMap ∘ₗ (V.sinThetaMap U).toLinearMap) x = _
    rw [hadj]
    have hp1 : V.starProjection x = PS x := LinearMap.congr_fun hPV x
    have hp2 : U.starProjection (V.starProjection x) = PW (PS x) := by
      rw [hp1]; exact LinearMap.congr_fun hPU (PS x)
    have hp3 : V.starProjection (U.starProjection (V.starProjection x)) = PS (PW (PS x)) := by
      rw [hp2]; exact LinearMap.congr_fun hPV (PW (PS x))
    rw [hp3, hp1]
    rfl
  have hPS_idemp : PS * PS = PS := by
    rw [← hPV]
    refine LinearMap.ext fun v ↦
      Submodule.starProjection_eq_self_iff.2 (V.starProjection_apply_mem v)
  have hM_quad : (PS * PW * PS) * (PS * PW * PS) - (PS * PW * PS) =
      -(((Real.sin (2 * γ) / 2) ^ 2 : ℂ)) • PS := by
    let W := (reducedRecursiveReflection θ ts (k + 1) (Nat.lt_succ_self (k + 1))).toLinearMap
    let S := (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap
    have hS_sq : S * S = 1 := by
      refine LinearMap.ext fun v ↦ ?_
      have hsym := reducedLocalDiffuser_symm θ (Fin.last (k + 1))
      simpa [S, hsym] using (reducedLocalDiffuser θ (Fin.last (k + 1))).symm_apply_apply v
    have hC : (((1 / 2 : ℂ)) • (W * S + S * W)) * (((1 / 2 : ℂ)) • (W * S + S * W)) =
        ((Real.cos (2 * γ) ^ 2 : ℂ)) •
          (1 : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool))) :=
      reduced_cosineOp_sq (k + 1) θ hθ ts
    exact projGram_quadratic_of_cosineOp_sq (W := W) (S := S) (PW := PW) (PS := PS)
      (M := PS * PW * PS) hS_sq rfl rfl rfl hC
  have hG_quad : G * G - G = -(((Real.sin (2 * γ) / 2) ^ 2 : ℂ)) • PS := by
    let M := PS * PW * PS
    have hMPS : M * PS = M := by dsimp only [M]; rw [mul_assoc, hPS_idemp]
    have hPSM : PS * M = M := by dsimp only [M]; rw [← mul_assoc, ← mul_assoc, hPS_idemp]
    rw [hG_eq]
    calc (PS - M) * (PS - M) - (PS - M)
        = (PS * PS - PS * M - M * PS + M * M) - (PS - M) := by
            simp only [sub_mul, mul_sub]; abel
      _ = M * M - M := by rw [hPS_idemp, hPSM, hMPS]; abel
      _ = -(((Real.sin (2 * γ) / 2) ^ 2 : ℂ)) • PS := hM_quad
  have hG_symm : G.IsSymmetric := T.isSymmetric_adjoint_comp_self
  have hkerG : Module.End.eigenspace G 0 = Vᗮ := by
    ext x
    rw [Module.End.mem_eigenspace_iff, zero_smul, ← Submodule.starProjection_apply_eq_zero_iff]
    constructor
    · intro hx
      have hquad := LinearMap.congr_fun hG_quad x
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, hx, map_zero, sub_self, neg_smul,
        LinearMap.neg_apply, LinearMap.smul_apply] at hquad
      rw [← neg_smul] at hquad
      have hcoef : -((Real.sin (2 * γ) / 2) ^ 2 : ℂ) ≠ 0 := by
        have hpos : (0 : ℝ) < (Real.sin (2 * γ) / 2) ^ 2 := by positivity
        have hne : ((Real.sin (2 * γ) / 2) ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        exact neg_ne_zero.mpr hne
      have hPSx : PS x = 0 := smul_eq_zero.mp hquad.symm |>.resolve_left hcoef
      exact (LinearMap.congr_fun hPV x).trans hPSx
    · intro hx
      have hPSx : PS x = 0 := (LinearMap.congr_fun hPV x).symm.trans hx
      rw [hG_eq]
      simp [LinearMap.sub_apply, mul_apply_eq_comp, hPSx]
  have h_eig_only : ∀ (μ : ℝ), μ ≠ 0 → μ ≠ Real.cos γ ^ 2 → μ ≠ Real.sin γ ^ 2 →
      Module.End.eigenspace G (μ : ℂ) = ⊥ := by
    intro μ hμ0 hμc hμs
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    have hPSx : PS x = x := by
      have h1 : PS (G x) = G x := by
        rw [hG_eq]
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
        have h1a : PS (PS x) = PS x := LinearMap.congr_fun hPS_idemp x
        have h1b : PS (PS (PW (PS x))) = PS (PW (PS x)) :=
          LinearMap.congr_fun hPS_idemp (PW (PS x))
        rw [h1a, h1b]
      rw [hx, map_smul] at h1
      exact smul_right_injective _ (by exact_mod_cast hμ0) h1
    have hq := LinearMap.congr_fun hG_quad x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hx, map_smul, smul_smul,
      LinearMap.smul_apply, hPSx] at hq
    have hfac : ((μ : ℂ) * (μ : ℂ) - (μ : ℂ) + ((Real.sin (2 * γ) / 2) ^ 2 : ℂ)) • x = 0 := by
      rw [add_smul, sub_smul, hq, neg_smul, neg_add_cancel]
    have hne : ((μ : ℂ) * (μ : ℂ) - (μ : ℂ) + ((Real.sin (2 * γ) / 2) ^ 2 : ℂ)) ≠ 0 := by
      have hr : μ * μ - μ + (Real.sin (2 * γ) / 2) ^ 2 =
          (μ - Real.cos γ ^ 2) * (μ - Real.sin γ ^ 2) := by
        have hsin2 : Real.sin (2 * γ) = 2 * Real.sin γ * Real.cos γ := Real.sin_two_mul γ
        have hsc := Real.sin_sq_add_cos_sq γ
        rw [hsin2]
        linear_combination μ * hsc
      have hr_ne : μ * μ - μ + (Real.sin (2 * γ) / 2) ^ 2 ≠ 0 := by
        rw [hr]
        exact mul_ne_zero (sub_ne_zero.mpr hμc) (sub_ne_zero.mpr hμs)
      exact_mod_cast hr_ne
    exact smul_eq_zero.mp hfac |>.resolve_left hne
  have htr_M : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) (PS * PW * PS) =
      ((2 ^ k : ℕ) : ℂ) := by
    let θ' := θ ∘ Fin.castSucc
    let ts' := ts ∘ Fin.castSucc
    let Wk := (reducedRecursiveReflection θ' ts' k (Nat.lt_succ_self k)).toLinearMap
    let Sk := (reducedLocalDiffuser θ' (Fin.last k)).toLinearMap
    let tk := ts (Fin.castSucc (Fin.last k))
    let A := (Wk * Sk) ^ tk * Sk * (Sk * Wk) ^ tk
    let B := Sk
    let PA := ((1 / 2 : ℂ)) • (1 + A)
    let PB := ((1 / 2 : ℂ)) • (1 + B)
    have hW_block :
        (reducedRecursiveReflection θ ts (k + 1) (Nat.lt_succ_self (k + 1))).toLinearMap =
          blockLastOp A B :=
      reducedRecursiveReflection_last_blockLast θ ts
    have hPW_block : PW = blockLastOp PA PB := by
      dsimp only [PW, PA, PB]
      rw [hW_block, ← blockLastOp_one, blockLastOp_add, blockLastOp_smul]
    let α := θ (Fin.last (k + 1))
    let s : ℂ := (Real.sin α : ℂ)
    let c : ℂ := (Real.cos α : ℂ)
    rw [hPW_block, projS_blockLastOp_projS, trace_blockLastOp_diag_mul_projS]
    have htr_PB : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) PB =
        ((2 ^ k : ℕ) : ℂ) := by
      have h1 := starProjection_eigenspace_one_of_involution
        (reducedLocalDiffuser θ' (Fin.last k)) (reducedLocalDiffuser_symm _ _)
      have h2 : LinearMap.trace ℂ _ (Module.End.eigenspace Sk 1).starProjection.toLinearMap =
          (Module.finrank ℂ (Module.End.eigenspace Sk 1) : ℂ) :=
        Submodule.trace_starProjection (Module.End.eigenspace Sk 1)
      rw [h1] at h2
      rw [finrank_eigenspace_reducedLocalDiffuser θ' (Fin.last k)] at h2
      exact h2
    have htr_PA : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) PA =
        ((2 ^ k : ℕ) : ℂ) := by
      let Uk : EuclideanSpace ℂ (Fin (k + 1) → Bool) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (Fin (k + 1) → Bool) :=
        (reducedRecursiveReflection θ' ts' k (Nat.lt_succ_self k) *
          reducedLocalDiffuser θ' (Fin.last k)) ^ tk
      have hUk_symm : Uk.symm = (reducedLocalDiffuser θ' (Fin.last k) *
          reducedRecursiveReflection θ' ts' k (Nat.lt_succ_self k)) ^ tk :=
        linearIsometryEquiv_pow_symm_eq _ _
          (reducedRecursiveReflection_symm θ' ts' k (Nat.lt_succ_self k))
          (reducedLocalDiffuser_symm θ' (Fin.last k)) tk
      have hlm : ∀ (X Y : EuclideanSpace ℂ (Fin (k + 1) → Bool) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (Fin (k + 1) → Bool)),
          (X * Y).toLinearMap = X.toLinearMap * Y.toLinearMap := fun _ _ ↦ rfl
      have hPA_conj : PA = Uk.toLinearEquiv.conj PB := by
        refine LinearMap.ext fun v ↦ ?_
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv]
        change ((1 / 2 : ℂ) • (v + A v)) = Uk ((1 / 2 : ℂ) • (Uk.symm v + B (Uk.symm v)))
        rw [map_smul, map_add, Uk.apply_symm_apply]
        congr 2
        have hAeq : A = Uk.toLinearMap * B * Uk.symm.toLinearMap := by
          dsimp only [A, B, Uk]
          rw [hUk_symm, linearIsometryEquiv_toLinearMap_pow, linearIsometryEquiv_toLinearMap_pow,
            hlm, hlm]
        exact LinearMap.congr_fun hAeq v
      rw [hPA_conj, LinearMap.trace_conj', htr_PB]
    change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))
      ((s ^ 2) • PA + (c ^ 2) • PB) = ((2 ^ k : ℕ) : ℂ)
    rw [map_add, LinearMap.map_smul _ (s ^ 2) PA, LinearMap.map_smul _ (c ^ 2) PB,
      htr_PA, htr_PB, smul_eq_mul, smul_eq_mul]
    have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp only [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq α
    linear_combination ((2 ^ k : ℕ) : ℂ) * hsc
  have htr_G : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) G =
      ((2 ^ k : ℕ) : ℂ) := by
    rw [hG_eq, map_sub, htr_M]
    have htr_PS : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) PS =
        ((2 ^ (k + 1) : ℕ) : ℂ) := by
      rw [← hPV, Submodule.trace_starProjection V, hdimV]
    rw [htr_PS, pow_succ]
    push_cast
    ring
  let nE := Module.finrank ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool))
  have hnE : nE = 2 ^ (k + 2) := by
    dsimp only [nE]
    rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let ev : Fin nE → ℝ := hG_symm.eigenvalues rfl
  have hev_mem : ∀ j : Fin nE, ev j = 0 ∨ ev j = Real.cos γ ^ 2 ∨ ev j = Real.sin γ ^ 2 := by
    intro j
    by_contra hall
    push Not at hall
    rcases hall with ⟨h0, hc, hs⟩
    have hbot := h_eig_only (ev j) h0 hc hs
    have hvec := hG_symm.apply_eigenvectorBasis rfl j
    have hmem : hG_symm.eigenvectorBasis rfl j ∈ Module.End.eigenspace G (ev j : ℂ) :=
      Module.End.mem_eigenspace_iff.2 hvec
    rw [hbot, Submodule.mem_bot] at hmem
    have hnorm := (hG_symm.eigenvectorBasis rfl).norm_eq_one j
    rw [hmem, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let s0 := Finset.univ.filter fun j : Fin nE ↦ ev j = 0
  let s1 := Finset.univ.filter fun j : Fin nE ↦ ev j = Real.cos γ ^ 2
  let s2 := Finset.univ.filter fun j : Fin nE ↦ ev j = Real.sin γ ^ 2
  have hcard_eq : ∀ r : ℝ,
      (Finset.univ.filter fun j : Fin nE ↦ ev j = r).card =
        Module.finrank ℂ (Module.End.eigenspace G (r : ℂ)) := by
    intro r
    have hfilt : (Finset.univ.filter fun j : Fin nE ↦ ev j = r) =
        (Finset.univ.filter fun j : Fin nE ↦ (ev j : ℂ) = (r : ℂ)) := by
      ext j; simp [Complex.ofReal_inj]
    rw [hfilt]
    exact hG_symm.card_filter_eigenvalues_eq (n := nE) rfl (r : ℂ)
  have hcard0 : s0.card = 2 ^ (k + 1) := by
    have hc : s0.card = Module.finrank ℂ (Module.End.eigenspace G 0) := by
      simpa [s0] using hcard_eq 0
    rw [hkerG] at hc
    have hcomp : Module.finrank ℂ V + Module.finrank ℂ Vᗮ = nE :=
      Submodule.finrank_add_finrank_orthogonal V
    have hVperp : Module.finrank ℂ Vᗮ = 2 ^ (k + 1) := by
      rw [hdimV, hnE] at hcomp
      have : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega
    exact hc.trans hVperp
  have hcard1 : s1.card = Module.finrank ℂ (Module.End.eigenspace G ((Real.cos γ ^ 2 : ℝ) : ℂ)) :=
    hcard_eq (Real.cos γ ^ 2)
  have hcard2 : s2.card = Module.finrank ℂ (Module.End.eigenspace G ((Real.sin γ ^ 2 : ℝ) : ℂ)) :=
    hcard_eq (Real.sin γ ^ 2)
  have hdisj01 : Disjoint s0 s1 := Finset.disjoint_filter.2 fun j _ h0 h1 ↦ by
    have : (0 : ℝ) = Real.cos γ ^ 2 := h0.symm.trans h1
    nlinarith [sq_pos_of_pos hcos_pos]
  have hdisj02 : Disjoint s0 s2 := Finset.disjoint_filter.2 fun j _ h0 h2 ↦ by
    have : (0 : ℝ) = Real.sin γ ^ 2 := h0.symm.trans h2
    nlinarith [sq_pos_of_pos hsin_pos]
  have hdisj12 : Disjoint s1 s2 := Finset.disjoint_filter.2 fun j _ h1 h2 ↦ by
    have : Real.cos γ ^ 2 = Real.sin γ ^ 2 := h1.symm.trans h2
    nlinarith
  have hunion : s0 ∪ s1 ∪ s2 = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, s0, s1, s2]
    rcases hev_mem j with h0 | h1 | h2
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h2
  have hsum_cards : s0.card + s1.card + s2.card = nE := by
    calc s0.card + s1.card + s2.card
        = (s0 ∪ s1).card + s2.card := by rw [Finset.card_union_of_disjoint hdisj01]
      _ = (s0 ∪ s1 ∪ s2).card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisj02, hdisj12⟩)]
      _ = nE := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  have htr_real : ∑ j : Fin nE, ev j = (2 ^ k : ℝ) := by
    have htrC := hG_symm.trace_eq_sum_eigenvalues (hn := (rfl : Module.finrank ℂ _ = nE))
    rw [htr_G] at htrC
    have hcast : ((2 ^ k : ℝ) : ℂ) = ((∑ j : Fin nE, ev j : ℝ) : ℂ) := by
      simpa using htrC
    exact_mod_cast hcast.symm
  have htr_split : ∑ j : Fin nE, ev j =
      (s1.card : ℝ) * Real.cos γ ^ 2 + (s2.card : ℝ) * Real.sin γ ^ 2 := by
    rw [← hunion,
      Finset.sum_union (Finset.disjoint_union_left.2 ⟨hdisj02, hdisj12⟩),
      Finset.sum_union hdisj01]
    have hsum0 : ∑ j ∈ s0, ev j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ (Finset.mem_filter.mp hj).2
    have hsum1 : ∑ j ∈ s1, ev j = (s1.card : ℝ) * Real.cos γ ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul]
    have hsum2 : ∑ j ∈ s2, ev j = (s2.card : ℝ) * Real.sin γ ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul]
    rw [hsum0, hsum1, hsum2, zero_add]
  have hs12_sum : s1.card + s2.card = 2 ^ (k + 1) := by
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega
  have hs1_eq : s1.card = 2 ^ k := by
    have hreal : ((s1.card : ℝ) - (s2.card : ℝ)) * Real.cos (2 * γ) = 0 := by
      have h1 : (s1.card : ℝ) + (s2.card : ℝ) = (2 ^ (k + 1) : ℝ) := by exact_mod_cast hs12_sum
      have h2 : (s1.card : ℝ) * Real.cos γ ^ 2 + (s2.card : ℝ) * Real.sin γ ^ 2 = (2 ^ k : ℝ) := by
        rw [← htr_split, htr_real]
      have hcos2 : Real.cos (2 * γ) = Real.cos γ ^ 2 - Real.sin γ ^ 2 := Real.cos_two_mul' γ
      have hsc : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      nlinarith
    have heqR : (s1.card : ℝ) = (s2.card : ℝ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hreal).resolve_right hcos2_pos.ne')
    have heqN : s1.card = s2.card := by exact_mod_cast heqR
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega
  have hs2_eq : s2.card = 2 ^ k := by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega
  let target : ℕ →₀ ℝ :=
    Finsupp.onFinset (Finset.range (2 ^ (k + 1)))
      (fun j ↦ if j < 2 ^ k then Real.cos γ else if j < 2 ^ (k + 1) then Real.sin γ else 0)
      (fun j hj ↦ by
        simp only [Finset.mem_range]
        by_contra hge
        push Not at hge
        have h1 : ¬ j < 2 ^ k := by
          have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
          omega
        have h2 : ¬ j < 2 ^ (k + 1) := not_lt.mpr hge
        exact hj (by simp [h1, h2]))
  have htarget_apply : ∀ j : ℕ, target j =
      if j < 2 ^ k then Real.cos γ else if j < 2 ^ (k + 1) then Real.sin γ else 0 := fun _ ↦ rfl
  have htarget_anti : Antitone target := by
    intro a b hab
    simp only [htarget_apply]
    split_ifs <;> first
      | exact le_rfl
      | exact le_of_lt hsin_lt_cos
      | exact le_of_lt hcos_pos
      | exact le_of_lt hsin_pos
      | omega
  have hsines_eq : V.principalSines U = target := by
    refine Finsupp.eq_of_antitone_of_ncard_eq (V.principalSines_antitone U) htarget_anti
      fun s hs ↦ ?_
    rw [Submodule.principalSines_def, LinearMap.ncard_ofPred_singularValues_eq T hs]
    have hG_def : LinearMap.adjoint T ∘ₗ T = G := rfl
    rw [hG_def, RCLike.ofReal_eq_complex_ofReal]
    by_cases hsc : s = Real.cos γ
    · subst hsc
      rw [← hcard1, hs1_eq]
      have hset : {j | target j = Real.cos γ} = (Finset.range (2 ^ k) : Set ℕ) := by
        ext j
        simp only [Set.mem_ofPred_eq, htarget_apply, Finset.mem_coe, Finset.mem_range]
        split_ifs with h1 h2
        · simp [h1]
        · exact ⟨fun h ↦ absurd h hsin_lt_cos.ne, fun h ↦ absurd h h1⟩
        · exact ⟨fun h ↦ absurd h.symm hcos_pos.ne', fun h ↦ absurd h h1⟩
      rw [hset, Set.ncard_coe_finset, Finset.card_range]
    · by_cases hss : s = Real.sin γ
      · subst hss
        rw [← hcard2, hs2_eq]
        have hset : {j | target j = Real.sin γ} =
            ((Finset.Ico (2 ^ k) (2 ^ (k + 1))) : Set ℕ) := by
          ext j
          simp only [Set.mem_ofPred_eq, htarget_apply, Finset.mem_coe, Finset.mem_Ico]
          split_ifs with h1 h2
          · exact ⟨fun h ↦ absurd h hsin_lt_cos.ne', fun h ↦ absurd h1 (not_lt.mpr h.1)⟩
          · exact ⟨fun _ ↦ ⟨not_lt.mp h1, h2⟩, fun _ ↦ rfl⟩
          · exact ⟨fun h ↦ absurd h.symm hsin_pos.ne', fun h ↦ absurd h.2 h2⟩
        rw [hset, Set.ncard_coe_finset, Nat.card_Ico]
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      · have hsq_ne0 : s ^ 2 ≠ 0 := (pow_pos hs 2).ne'
        have hsq_nec : s ^ 2 ≠ Real.cos γ ^ 2 := fun h ↦ hsc ((sq_eq_sq₀ hs.le hcos_pos.le).mp h)
        have hsq_nes : s ^ 2 ≠ Real.sin γ ^ 2 := fun h ↦ hss ((sq_eq_sq₀ hs.le hsin_pos.le).mp h)
        have hbot := h_eig_only (s ^ 2) hsq_ne0 hsq_nec hsq_nes
        have hset : {j | target j = s} = ∅ := by
          ext j
          simp only [Set.mem_ofPred_eq, htarget_apply, Set.mem_empty_iff_false, iff_false]
          split_ifs
          · exact Ne.symm hsc
          · exact Ne.symm hss
          · exact hs.ne
        rw [hbot, finrank_bot, hset, Set.ncard_empty]
  have hcomm : U.principalAngles V = V.principalAngles U :=
    Submodule.principalAngles_comm U V (hdimU.trans hdimV.symm)
  rw [hcomm, Submodule.principalAngles_apply, hsines_eq, htarget_apply]
  split_ifs
  · rw [← Real.sin_pi_div_two_sub, Real.arcsin_sin (by linarith [hγ_lt, Real.pi_pos])
      (by linarith [hγpos])]
  · exact Real.arcsin_sin (by linarith [hγpos, Real.pi_pos]) (by linarith [hγ_lt, Real.pi_pos])
  · exact Real.arcsin_zero

/-- The `+1` eigenspace of `W_{k+1}` restricted to the invariant subspace `invariantSubspace h`
in the full partitioned register space `RegSpace ι` (`main.tex:187`). -/
public noncomputable def eigenspaceW {k : ℕ} {ι : Fin (k + 2) → Type*} [∀ i, Fintype (ι i)]
    {x ψ : ∀ i : Fin (k + 2), EuclideanSpace ℂ (ι i)} (h : RegisterSetup x ψ)
    (ts : Fin (k + 2) → ℕ) : Submodule ℂ (invariantSubspace h) :=
  (reducedEigenspaceW (localAngle x ψ) ts).map (reducedEmbedEquiv h).toLinearEquiv.toLinearMap

/-- The `+1` eigenspace of `S_{ψ_{k+1}}` restricted to `invariantSubspace h` (`main.tex:187`). -/
public noncomputable def eigenspaceS {k : ℕ} {ι : Fin (k + 2) → Type*} [∀ i, Fintype (ι i)]
    {x ψ : ∀ i : Fin (k + 2), EuclideanSpace ℂ (ι i)} (h : RegisterSetup x ψ) :
    Submodule ℂ (invariantSubspace h) :=
  (reducedEigenspaceS (localAngle x ψ)).map (reducedEmbedEquiv h).toLinearEquiv.toLinearMap

/-- Membership in `eigenspaceW h ts` is equivalent to being a `+1` eigenvector of
`recursiveReflection x ψ ts (k + 1) _` in `RegSpace ι`. -/
public theorem mem_eigenspaceW_iff {k : ℕ} {ι : Fin (k + 2) → Type*} [∀ i, Fintype (ι i)]
    {x ψ : ∀ i : Fin (k + 2), EuclideanSpace ℂ (ι i)} (h : RegisterSetup x ψ)
    (ts : Fin (k + 2) → ℕ) (v : invariantSubspace h) :
    v ∈ eigenspaceW h ts ↔
      recursiveReflection x ψ ts (k + 1) (Nat.lt_succ_self (k + 1)) (v : RegSpace ι) = v := by
  rw [eigenspaceW, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [reducedEigenspaceW, Module.End.mem_eigenspace_iff, one_smul] at hw
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, coe_reducedEmbedEquiv]
    rw [recursiveReflection_reducedEmbed h ts (k + 1) (Nat.lt_succ_self (k + 1)) w]
    exact congrArg (reducedEmbed h) hw
  · intro hv
    refine ⟨(reducedEmbedEquiv h).symm v, ?_, (reducedEmbedEquiv h).apply_symm_apply v⟩
    rw [reducedEigenspaceW, Module.End.mem_eigenspace_iff, one_smul]
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    apply (reducedEmbed h).injective
    rw [← recursiveReflection_reducedEmbed h ts (k + 1) (Nat.lt_succ_self (k + 1)),
      reducedEmbed_reducedEmbedEquiv_symm h v, hv]

/-- Membership in `eigenspaceS h` is equivalent to being a `+1` eigenvector of
`localDiffuser ψ (Fin.last (k + 1))` in `RegSpace ι`. -/
public theorem mem_eigenspaceS_iff {k : ℕ} {ι : Fin (k + 2) → Type*} [∀ i, Fintype (ι i)]
    {x ψ : ∀ i : Fin (k + 2), EuclideanSpace ℂ (ι i)} (h : RegisterSetup x ψ)
    (v : invariantSubspace h) :
    v ∈ eigenspaceS h ↔ localDiffuser ψ (Fin.last (k + 1)) (v : RegSpace ι) = v := by
  rw [eigenspaceS, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [reducedEigenspaceS, Module.End.mem_eigenspace_iff, one_smul] at hw
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, coe_reducedEmbedEquiv]
    rw [localDiffuser_reducedEmbed h (Fin.last (k + 1)) w]
    exact congrArg (reducedEmbed h) hw
  · intro hv
    refine ⟨(reducedEmbedEquiv h).symm v, ?_, (reducedEmbedEquiv h).apply_symm_apply v⟩
    rw [reducedEigenspaceS, Module.End.mem_eigenspace_iff, one_smul]
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    apply (reducedEmbed h).injective
    rw [← localDiffuser_reducedEmbed h (Fin.last (k + 1)),
      reducedEmbed_reducedEmbedEquiv_symm h v, hv]

/-- Unitary invariance of `Submodule.principalAngles` under any `LinearIsometryEquiv`. -/
public theorem principalAngles_map_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (f : E ≃ₗᵢ[ℂ] F) (U V : Submodule ℂ E) :
    (U.map f.toLinearEquiv.toLinearMap).principalAngles (V.map f.toLinearEquiv.toLinearMap) =
      U.principalAngles V := by
  have hsines : (U.map f.toLinearEquiv.toLinearMap).principalSines
      (V.map f.toLinearEquiv.toLinearMap) = U.principalSines V := by
    rw [Submodule.principalSines_def, Submodule.principalSines_def]
    have hmap_proj : ∀ (K : Submodule ℂ E) (x : E),
        (K.map f.toLinearEquiv.toLinearMap).starProjection (f x) = f (K.starProjection x) := by
      intro K x
      let Kf := K.map f.toLinearEquiv.toLinearMap
      have hmem : f (K.starProjection x) ∈ Kf :=
        Submodule.mem_map_of_mem (K.starProjection_apply_mem x)
      have horth : f x - f (K.starProjection x) ∈ Kfᗮ := by
        rw [Submodule.mem_orthogonal]
        intro y hy
        obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hy
        rw [← map_sub, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
          f.inner_map_map]
        exact Submodule.inner_right_of_mem_orthogonal hu (K.sub_starProjection_mem_orthogonal x)
      have hsplit : f x = f (K.starProjection x) + (f x - f (K.starProjection x)) :=
        (add_sub_cancel _ _).symm
      calc Kf.starProjection (f x)
          = Kf.starProjection (f (K.starProjection x) + (f x - f (K.starProjection x))) := by
              rw [← hsplit]
        _ = Kf.starProjection (f (K.starProjection x)) +
              Kf.starProjection (f x - f (K.starProjection x)) := map_add _ _ _
        _ = f (K.starProjection x) := by
            rw [Submodule.starProjection_eq_self_iff.2 hmem,
              (Submodule.starProjection_apply_eq_zero_iff Kf).2 horth, add_zero]
    have hmap_orth : ∀ (K : Submodule ℂ E) (x : E),
        (K.map f.toLinearEquiv.toLinearMap)ᗮ.starProjection (f x) = f (Kᗮ.starProjection x) := by
      intro K x
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
        hmap_proj, map_sub]
    have hnorm : ∀ x : E,
        ‖(((U.map f.toLinearEquiv.toLinearMap).sinThetaMap
          (V.map f.toLinearEquiv.toLinearMap)).toLinearMap ∘ₗ f.toLinearMap) x‖ =
        ‖(U.sinThetaMap V).toLinearMap x‖ := by
      intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
        ContinuousLinearMap.coe_coe, Submodule.sinThetaMap_apply, hmap_proj, hmap_orth, f.norm_map]
    have h1 : (((U.map f.toLinearEquiv.toLinearMap).sinThetaMap
        (V.map f.toLinearEquiv.toLinearMap)).toLinearMap ∘ₗ f.toLinearMap).singularValues =
        (U.sinThetaMap V).toLinearMap.singularValues :=
      LinearMap.singularValues_eq_of_norm_apply_eq hnorm
    have h2 : (((U.map f.toLinearEquiv.toLinearMap).sinThetaMap
        (V.map f.toLinearEquiv.toLinearMap)).toLinearMap ∘ₗ f.toLinearMap).singularValues =
        ((U.map f.toLinearEquiv.toLinearMap).sinThetaMap
          (V.map f.toLinearEquiv.toLinearMap)).toLinearMap.singularValues := by
      rw [← LinearMap.singularValues_adjoint, LinearMap.adjoint_comp]
      have h3 : (LinearMap.adjoint f.toLinearMap ∘ₗ
          LinearMap.adjoint ((U.map f.toLinearEquiv.toLinearMap).sinThetaMap
            (V.map f.toLinearEquiv.toLinearMap)).toLinearMap).singularValues =
          (LinearMap.adjoint ((U.map f.toLinearEquiv.toLinearMap).sinThetaMap
            (V.map f.toLinearEquiv.toLinearMap)).toLinearMap).singularValues := by
        refine LinearMap.singularValues_eq_of_norm_apply_eq fun y ↦ ?_
        have hadj : LinearMap.adjoint f.toLinearMap = f.symm.toLinearMap := by
          refine ((LinearMap.eq_adjoint_iff f.symm.toLinearMap f.toLinearMap).2 fun a b ↦ ?_).symm
          calc ⟪f.symm a, b⟫_ℂ = ⟪f (f.symm a), f b⟫_ℂ := (f.inner_map_map _ _).symm
            _ = ⟪a, f b⟫_ℂ := by rw [f.apply_symm_apply]
        rw [LinearMap.comp_apply, hadj]
        exact f.symm.norm_map _
      rw [h3, LinearMap.singularValues_adjoint]
    exact h2.symm.trans h1
  rw [Submodule.principalAngles_def, Submodule.principalAngles_def, hsines]

/-- **Main Eigenspace Dimension & Principal-Angle Collapse Theorem on `RegSpace ι`**
(`main.tex:79,94,187,211`):
For any `m = k + 2 ≥ 2` partitioned registers satisfying `RegisterSetup x ψ` with local overlap
angles `θ_i ∈ (0, π / 4)` and `γ = recursiveAngle θ ts (k + 1) > 0`:
1. The reflected eigenspaces `eigenspaceW h ts` and `eigenspaceS h` inside the `2 ^ m`-dimensional
   invariant subspace `invariantSubspace h` each have dimension `2 ^ (m - 1) = 2 ^ (k + 1)`.
2. All `2 ^ (m - 1)` principal angles (`Submodule.principalAngles`) between `eigenspaceW h ts`
   and `eigenspaceS h` collapse to just two distinct values: `π / 2 - γ` and `γ`, each occurring
   with multiplicity `2 ^ (m - 2) = 2 ^ k`. -/
public theorem principalAngles_collapse {k : ℕ} {ι : Fin (k + 2) → Type*} [∀ i, Fintype (ι i)]
    {x ψ : ∀ i : Fin (k + 2), EuclideanSpace ℂ (ι i)} (h : RegisterSetup x ψ)
    (hθ : ∀ i, localAngle x ψ i ∈ Set.Ioo 0 (Real.pi / 4)) (ts : Fin (k + 2) → ℕ)
    (hγpos : 0 < recursiveAngle (localAngle x ψ) ts (k + 1) (Nat.lt_succ_self (k + 1))) :
    Module.finrank ℂ (eigenspaceW h ts) = 2 ^ (k + 1) ∧
    Module.finrank ℂ (eigenspaceS h) = 2 ^ (k + 1) ∧
    ∀ i : ℕ,
      (eigenspaceW h ts).principalAngles (eigenspaceS h) i =
        if i < 2 ^ k then
          Real.pi / 2 - recursiveAngle (localAngle x ψ) ts (k + 1) (Nat.lt_succ_self (k + 1))
        else if i < 2 ^ (k + 1) then
          recursiveAngle (localAngle x ψ) ts (k + 1) (Nat.lt_succ_self (k + 1))
        else 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eigenspaceW, LinearEquiv.finrank_map_eq]
    exact finrank_reducedEigenspaceW (localAngle x ψ) ts
  · rw [eigenspaceS, LinearEquiv.finrank_map_eq]
    exact finrank_reducedEigenspaceS (localAngle x ψ)
  · intro i
    have hmap := principalAngles_map_linearIsometryEquiv (reducedEmbedEquiv h)
      (reducedEigenspaceW (localAngle x ψ) ts) (reducedEigenspaceS (localAngle x ψ))
    rw [eigenspaceW, eigenspaceS, hmap]
    exact reduced_principalAngles_collapse (localAngle x ψ) hθ ts hγpos i

end PrincipalAnglesCollapse

end Papers.arxiv_2604_15435
