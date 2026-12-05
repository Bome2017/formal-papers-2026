module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex May, Philip Verduyn Lunel, "Quantum
   gate lower bounds for loss-tolerant position verification", arXiv:2608.16495,
   https://arxiv.org/abs/2608.16495. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16495.Reduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample, shared gate helpers, and joint non-vacuity witnesses

Provides explicit, unconditional standard-Lean-axiom constructions complementing Section 4.2 of
Alex May and Philip Verduyn Lunel, *Quantum gate lower bounds for loss-tolerant position
verification* (`arXiv:2608.16495`), together with the standard size-`4` gate-set helpers shared
with `BoundaryAttack.lean`:

* `reduction_strict_ineq_counterexample`: Case-1 counterexample disproving the literal strict
  inequality `ε' < (E + 2s L) / (2s)` written in Theorems `thm:reduction` (`main.tex:896`) and
  `thm:reduction_imperfect` (`main.tex:1038`) at `E = L = η = 0`, where the RHS vanishes and no
  `SMP*` protocol can have error `< 0`.
* `innerProduct_gate_lower_bound_nonvacuous`: unconditional joint non-vacuity witness on `n = 1`
  with strictly positive preparation noise `η = sin²(π/8) / 8 > 0`, strictly positive error
  `ε > 0`, and genuine `x`-dependent quantum gates satisfying every hypothesis of
  `innerProduct_gate_lower_bound` (Corollary `corrolary:IPapplication`).

## Main results

* `reduction_strict_ineq_counterexample`: disproof of strict `<` at `E = L = η = 0`.
* `innerProduct_gate_lower_bound_nonvacuous`: joint non-vacuity of Corollary
  `corrolary:IPapplication` on non-ideal `η > 0` inputs.
-/

public section

namespace Papers.arxiv_2608_16495

open Matrix Finset Cslib Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Standard size-4 gate set and CNOT-copy matrix lemmas -/

/-- Size-`4` gate set `{I, H, R_B, CNOT}` used across the explicit witness and attack protocols. -/
noncomputable def stdGateSet : Fin 4 → GateOp
  | 0 => .single (1 : Gate 1)
  | 1 => .single Gate.hadamard
  | 2 => .single breidbartGate
  | 3 => .double Gate.cnot

/-- `2 × 2` matrix of the three single-qubit gates `{I, H, R_B}` in `stdGateSet`. -/
noncomputable def singleGateMat : Fin 3 → Matrix Bool Bool ℂ
  | 0 => 1
  | 1 => Gate.hadamardMatrix
  | 2 => breidbartMatrix

/-- Single-qubit gate choice applying gate `i ∈ {0, 1, 2}` from `stdGateSet` to wire `0`. -/
def singleGateChoice {q : ℕ} (hq : 0 < q) : Fin 3 → GateChoice q stdGateSet
  | 0 => ⟨0, ⟨0, hq⟩⟩
  | 1 => ⟨1, ⟨0, hq⟩⟩
  | 2 => ⟨2, ⟨0, hq⟩⟩

/-- Two-qubit CNOT gate choice from `stdGateSet` with control wire `0` and target wire `1`. -/
def cnotChoice {q : ℕ} (hq : 1 < q) : GateChoice q stdGateSet :=
  ⟨3, ⟨(⟨0, Nat.lt_trans Nat.zero_lt_one hq⟩, ⟨1, hq⟩),
    fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩

private theorem singleGateChoice_apply {q : ℕ} (hq : 0 < q) (i : Fin 3) (s t : Fin q → Bool) :
    ((singleGateChoice hq i).matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) s t =
      if ∀ j : Fin q, j ≠ ⟨0, hq⟩ → s j = t j then
        singleGateMat i (s ⟨0, hq⟩) (t ⟨0, hq⟩)
      else 0 := by
  have hcond : (∀ j : Fin q, (¬∃ k : Fin 1, GatePlacement.wireEmb1 ⟨0, hq⟩ k = j) → s j = t j) ↔
      (∀ j : Fin q, j ≠ ⟨0, hq⟩ → s j = t j) := by
    constructor <;> intro h j hj
    · exact h j fun ⟨k, hk⟩ => hj (by rw [← hk, GatePlacement.wireEmb1_apply])
    · exact h j fun heq => hj ⟨0, by rw [GatePlacement.wireEmb1_apply, heq]⟩
  fin_cases i
  · dsimp only [singleGateChoice, singleGateMat]
    rw [GateChoice.matrix_eq]
    dsimp only [stdGateSet]
    rw [GatePlacement.matrix_single, place_apply]
    simp only [hcond]
    split_ifs
    · change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (s ∘ GatePlacement.wireEmb1 ⟨0, hq⟩)
        (t ∘ GatePlacement.wireEmb1 ⟨0, hq⟩) = (1 : Matrix Bool Bool ℂ) (s ⟨0, hq⟩) (t ⟨0, hq⟩)
      simp only [Matrix.one_apply, funext_iff, Function.comp_apply, GatePlacement.wireEmb1_apply]
      by_cases h0 : s ⟨0, hq⟩ = t ⟨0, hq⟩ <;> simp [h0]
    · rfl
  · dsimp only [singleGateChoice, singleGateMat]
    rw [GateChoice.matrix_eq]
    dsimp only [stdGateSet]
    rw [GatePlacement.matrix_single, place_apply]
    simp only [hcond]
    split_ifs
    · rw [Gate.hadamard_apply]
      simp only [Function.comp_apply, GatePlacement.wireEmb1_apply]
      rfl
    · rfl
  · dsimp only [singleGateChoice, singleGateMat]
    rw [GateChoice.matrix_eq]
    dsimp only [stdGateSet]
    rw [GatePlacement.matrix_single, place_apply]
    simp only [hcond]
    split_ifs
    · rw [breidbartGate_apply]
      simp only [Function.comp_apply, GatePlacement.wireEmb1_apply]
    · rfl

private theorem cnotChoice_apply {q : ℕ} (hq : 1 < q) (s r : Fin q → Bool) :
    ((cnotChoice hq).matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) s r =
      if r = Function.update s ⟨1, hq⟩ (s ⟨1, hq⟩ ^^ s ⟨0, Nat.lt_trans Nat.zero_lt_one hq⟩)
      then 1 else 0 := by
  let w0 : Fin q := ⟨0, Nat.lt_trans Nat.zero_lt_one hq⟩
  let w1 : Fin q := ⟨1, hq⟩
  have hw01 : w0 ≠ w1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let p : { p : Fin q × Fin q // p.1 ≠ p.2 } := ⟨(w0, w1), hw01⟩
  dsimp only [cnotChoice]
  rw [GateChoice.matrix_eq]
  dsimp only [stdGateSet]
  rw [GatePlacement.matrix_double, place_apply]
  change (if ∀ j : Fin q, (¬∃ k : Fin 2, GatePlacement.wireEmb2 p k = j) → s j = r j then
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (s ∘ GatePlacement.wireEmb2 p) (r ∘ GatePlacement.wireEmb2 p)
    else 0) = if r = Function.update s w1 (s w1 ^^ s w0) then 1 else 0
  have hiff : ((∀ j : Fin q, (¬∃ k : Fin 2, GatePlacement.wireEmb2 p k = j) → s j = r j) ∧
      s ∘ GatePlacement.wireEmb2 p =
        Function.update (r ∘ GatePlacement.wireEmb2 p) 1
          ((r ∘ GatePlacement.wireEmb2 p) 1 ^^ (r ∘ GatePlacement.wireEmb2 p) 0)) ↔
      r = Function.update s w1 (s w1 ^^ s w0) := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj0 : j = w0
      · subst hj0
        have h0 := congrFun hon 0
        simp only [Function.comp_apply, GatePlacement.wireEmb2_apply, Fin.val_zero, ↓reduceIte,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), p] at h0
        rw [Function.update_of_ne hw01, h0]
      · by_cases hj1 : j = w1
        · subst hj1
          have h0 := congrFun hon 0
          have h1 := congrFun hon 1
          simp only [Function.comp_apply, GatePlacement.wireEmb2_apply, Fin.val_zero, Fin.val_one,
            ↓reduceIte, Nat.one_ne_zero, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Function.update_self, p] at h0 h1
          rw [Function.update_self, h1, h0]
          cases r w1 <;> cases r w0 <;> decide
        · rw [Function.update_of_ne hj1]
          refine (hoff j ?_).symm
          rintro ⟨k, hk⟩
          fin_cases k
          · simp only [GatePlacement.wireEmb2_apply, ↓reduceIte, p] at hk
            exact hj0 hk.symm
          · simp only [GatePlacement.wireEmb2_apply, Nat.one_ne_zero, ↓reduceIte, p] at hk
            exact hj1 hk.symm
    · intro hr
      subst hr
      refine ⟨?_, ?_⟩
      · intro j hj
        have hj1 : j ≠ w1 := fun h => hj ⟨1, by
          simp only [GatePlacement.wireEmb2_apply, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, p, h]⟩
        rw [Function.update_of_ne hj1]
      · funext k
        fin_cases k
        · change s (GatePlacement.wireEmb2 p 0) =
            Function.update (Function.update s w1 (s w1 ^^ s w0) ∘ GatePlacement.wireEmb2 p) 1 _ 0
          rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          simp only [Function.comp_apply, GatePlacement.wireEmb2_apply, Fin.val_zero, ↓reduceIte,
            Function.update_of_ne hw01, p]
        · change s (GatePlacement.wireEmb2 p 1) =
            Function.update (Function.update s w1 (s w1 ^^ s w0) ∘ GatePlacement.wireEmb2 p) 1
              ((Function.update s w1 (s w1 ^^ s w0) ∘ GatePlacement.wireEmb2 p) 1 ^^
                (Function.update s w1 (s w1 ^^ s w0) ∘ GatePlacement.wireEmb2 p) 0) 1
          rw [Function.update_self]
          simp only [Function.comp_apply, GatePlacement.wireEmb2_apply, Fin.val_one, Fin.val_zero,
            Nat.one_ne_zero, ↓reduceIte, Function.update_self, Function.update_of_ne hw01, p]
          cases s w1 <;> cases s w0 <;> decide
  have hcnot : (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (s ∘ GatePlacement.wireEmb2 p) (r ∘ GatePlacement.wireEmb2 p) =
      if s ∘ GatePlacement.wireEmb2 p =
        Function.update (r ∘ GatePlacement.wireEmb2 p) 1
          ((r ∘ GatePlacement.wireEmb2 p) 1 ^^ (r ∘ GatePlacement.wireEmb2 p) 0)
      then 1 else 0 := by
    dsimp only [Gate.cnot, Gate.ofInvolutive]
    rw [Gate.ofPerm_apply]
    rfl
  rw [hcnot]
  by_cases hr : r = Function.update s w1 (s w1 ^^ s w0)
  · subst hr
    obtain ⟨h1, h2⟩ := hiff.mpr rfl
    simp only [h2, ↓reduceIte]
    exact ite_eq_left_iff.mpr fun h => absurd h1 h
  · simp only [hr, ↓reduceIte]
    split_ifs with h1 h2
    · exact absurd (hiff.mp ⟨h1, h2⟩) hr
    · rfl
    · rfl

theorem cnot_mul_single_apply {q : ℕ} (hq : 1 < q) (i : Fin 3) (s t : Fin q → Bool) :
    (((cnotChoice hq).matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) *
      ((singleGateChoice (Nat.lt_trans Nat.zero_lt_one hq) i).matrix :
        Matrix (Fin q → Bool) (Fin q → Bool) ℂ)) s t =
      if ((s ⟨1, hq⟩ ^^ s ⟨0, Nat.lt_trans Nat.zero_lt_one hq⟩) = t ⟨1, hq⟩ ∧
          ∀ j : Fin q, j ≠ ⟨0, Nat.lt_trans Nat.zero_lt_one hq⟩ → j ≠ ⟨1, hq⟩ → s j = t j) then
        singleGateMat i (s ⟨0, Nat.lt_trans Nat.zero_lt_one hq⟩)
          (t ⟨0, Nat.lt_trans Nat.zero_lt_one hq⟩)
      else 0 := by
  let w0 : Fin q := ⟨0, Nat.lt_trans Nat.zero_lt_one hq⟩
  let w1 : Fin q := ⟨1, hq⟩
  have hw01 : w0 ≠ w1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let s' := Function.update s w1 (s w1 ^^ s w0)
  rw [Matrix.mul_apply]
  have hterm (r : Fin q → Bool) :
      ((cnotChoice hq).matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) s r *
        ((singleGateChoice (Nat.lt_trans Nat.zero_lt_one hq) i).matrix :
          Matrix (Fin q → Bool) (Fin q → Bool) ℂ) r t =
      if r = s' then
        ((singleGateChoice (Nat.lt_trans Nat.zero_lt_one hq) i).matrix :
          Matrix (Fin q → Bool) (Fin q → Bool) ℂ) s' t
      else 0 := by
    rw [cnotChoice_apply hq s r]
    split_ifs with hr
    · subst hr; rw [one_mul]
    · rw [zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ s']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [singleGateChoice_apply (Nat.lt_trans Nat.zero_lt_one hq) i s' t]
  have hs'0 : s' w0 = s w0 := Function.update_of_ne hw01 _ _
  have hcond : (∀ j : Fin q, j ≠ w0 → s' j = t j) ↔
      ((s w1 ^^ s w0) = t w1 ∧ ∀ j : Fin q, j ≠ w0 → j ≠ w1 → s j = t j) := by
    constructor
    · intro h
      refine ⟨?_, fun j hj0 hj1 => ?_⟩
      · simpa [s', Function.update_self] using h w1 hw01.symm
      · simpa [s', Function.update_of_ne hj1] using h j hj0
    · rintro ⟨h1, hrest⟩ j hj0
      by_cases hj1 : j = w1
      · subst hj1; simpa [s', Function.update_self] using h1
      · simpa [s', Function.update_of_ne hj1] using hrest j hj0 hj1
  rw [hs'0]
  by_cases h1 : ∀ j : Fin q, j ≠ w0 → s' j = t j
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
      ite_eq_left_iff.mpr (fun hn => absurd (hcond.mp h1) hn)]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
      ite_eq_right_iff.mpr (fun hp => absurd (hcond.mpr hp) h1)]

/-- Evaluating a quadratic form `K (σ_Q ⊗ |ab0⟩⟨ab0|) K†` at a diagonal output `(rOut, rOut)`. -/
theorem quad_kronecker_single {ιOut ιR : Type*} [Fintype ιR] [DecidableEq ιR]
    (K : Matrix ιOut (Bool × ιR) ℂ) (σQ : Matrix Bool Bool ℂ) (rOut : ιOut) (ab0 : ιR) :
    (K * (σQ ⊗ₖ Matrix.single ab0 ab0 (1 : ℂ)) * Kᴴ) rOut rOut =
      ∑ b₁ : Bool, ∑ b₂ : Bool, K rOut (b₁, ab0) * σQ b₁ b₂ * star (K rOut (b₂, ab0)) := by
  have hinner (b₂ : Bool) (ab₂ : ιR) :
      (K * (σQ ⊗ₖ Matrix.single ab0 ab0 (1 : ℂ))) rOut (b₂, ab₂) =
      if ab₂ = ab0 then ∑ b₁ : Bool, K rOut (b₁, ab0) * σQ b₁ b₂ else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hab2 : ab₂ = ab0
    · rw [hab2]
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_eq_single ab0]
      · simp [Matrix.kroneckerMap_apply]
      · intro ab₁ _ hab₁; simp [Matrix.kroneckerMap_apply, Ne.symm hab₁]
      · simp
    · simp only [hab2, ↓reduceIte]
      refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun ab₁ _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hab2]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hinner, Matrix.conjTranspose_apply]
  have houter (b₂ : Bool) :
      (∑ ab₂ : ιR,
        (if ab₂ = ab0 then ∑ b₁ : Bool, K rOut (b₁, ab0) * σQ b₁ b₂ else 0) *
          star (K rOut (b₂, ab₂))) =
      ∑ b₁ : Bool, K rOut (b₁, ab0) * σQ b₁ b₂ * star (K rOut (b₂, ab0)) := by
    rw [Finset.sum_eq_single ab0]
    · simp only [↓reduceIte, Finset.sum_mul]
    · intro ab₂ _ hab₂; simp [hab₂]
    · simp
  simp_rw [houter]
  exact Finset.sum_comm

theorem det_nil_krausOp {q : ℕ} (G : Fin 4 → GateOp) :
    (RandomizedAdaptiveCircuit.deterministic (AdaptiveCircuit.nil : AdaptiveCircuit q G [])).krausOp
      ((), ()) = 1 := by
  let u : Transcript q G [] := ()
  refine (RandomizedAdaptiveCircuit.deterministic_krausOp _ u).trans ?_
  refine (AdaptiveCircuit.krausOp_eq_ite_transcriptOp _ u).trans ?_
  have h1 : (AdaptiveCircuit.nil : AdaptiveCircuit q G []).consistent u = true :=
    AdaptiveCircuit.consistent_nil
  have h2 : (transcriptOp u : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) = 1 :=
    transcriptOp_nil
  simp only [h1, ↓reduceIte, h2]

theorem det_gate2_krausOp {q : ℕ} (G : Fin 4 → GateOp) (g₁ g₂ : GateChoice q G) :
    (RandomizedAdaptiveCircuit.deterministic (.gate g₁ (.gate g₂ .nil))).krausOp
      ((), (g₁, (g₂, ()))) =
    (g₂.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) * g₁.matrix := by
  let u : Transcript q G [] := ()
  let t₁ : Transcript q G [.gate] := (g₂, u)
  let t₀ : Transcript q G [.gate, .gate] := (g₁, t₁)
  refine (RandomizedAdaptiveCircuit.deterministic_krausOp _ t₀).trans ?_
  refine (AdaptiveCircuit.krausOp_eq_ite_transcriptOp _ t₀).trans ?_
  have h0 : (AdaptiveCircuit.nil : AdaptiveCircuit q G []).consistent u = true :=
    AdaptiveCircuit.consistent_nil
  have h1 : (AdaptiveCircuit.gate g₂ .nil).consistent t₁ = true :=
    (AdaptiveCircuit.consistent_gate _ _ _ _).trans (by simp [h0])
  have h2 : (AdaptiveCircuit.gate g₁ (.gate g₂ .nil)).consistent t₀ = true :=
    (AdaptiveCircuit.consistent_gate _ _ _ _).trans (by simp [h1])
  have htop0 : (transcriptOp u : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) = 1 := transcriptOp_nil
  have htop1 : (transcriptOp t₁ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) = g₂.matrix :=
    (transcriptOp_gate g₂ u).trans (by rw [htop0, Matrix.one_mul])
  have htop2 : (transcriptOp t₀ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) =
      (g₂.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) * g₁.matrix :=
    (transcriptOp_gate g₁ t₁).trans (by rw [htop1])
  simp only [h2, ↓reduceIte, htop2]

theorem det_meas2_gate2_krausOp {q : ℕ} (G : Fin 4 → GateOp)
    (w₁ w₂ : Fin q) (b₁ b₂ : Bool) (g₁ : Bool → Bool → GateChoice q G) (g₂ : GateChoice q G) :
    (RandomizedAdaptiveCircuit.deterministic
      (.meas w₁ fun c₁ => .meas w₂ fun c₂ => .gate (g₁ c₁ c₂) (.gate g₂ .nil))).krausOp
      ((), ((w₁, b₁), ((w₂, b₂), (g₁ b₁ b₂, (g₂, ()))))) =
    (g₂.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) * (g₁ b₁ b₂).matrix *
      projBit w₂ b₂ * projBit w₁ b₁ := by
  let u : Transcript q G [] := ()
  let t₁ : Transcript q G [.gate] := (g₂, u)
  let t₂ : Transcript q G [.gate, .gate] := (g₁ b₁ b₂, t₁)
  let t₃ : Transcript q G [.meas, .gate, .gate] := ((w₂, b₂), t₂)
  let t₄ : Transcript q G [.meas, .meas, .gate, .gate] := ((w₁, b₁), t₃)
  refine (RandomizedAdaptiveCircuit.deterministic_krausOp _ t₄).trans ?_
  refine (AdaptiveCircuit.krausOp_eq_ite_transcriptOp _ t₄).trans ?_
  have h0 : (AdaptiveCircuit.nil : AdaptiveCircuit q G []).consistent u = true :=
    AdaptiveCircuit.consistent_nil
  have h1 : (AdaptiveCircuit.gate g₂ .nil).consistent t₁ = true :=
    (AdaptiveCircuit.consistent_gate _ _ _ _).trans (by simp [h0])
  have h2 : (AdaptiveCircuit.gate (g₁ b₁ b₂) (.gate g₂ .nil)).consistent t₂ = true :=
    (AdaptiveCircuit.consistent_gate _ _ _ _).trans (by simp [h1])
  have h3 : (AdaptiveCircuit.meas w₂ fun c₂ => .gate (g₁ b₁ c₂) (.gate g₂ .nil)).consistent t₃ =
      true := (AdaptiveCircuit.consistent_meas _ _ _ _ _).trans (by simp [h2])
  have h4 : (AdaptiveCircuit.meas w₁ fun c₁ => .meas w₂ fun c₂ =>
      .gate (g₁ c₁ c₂) (.gate g₂ .nil)).consistent t₄ = true :=
    (AdaptiveCircuit.consistent_meas _ _ _ _ _).trans (by simp [h3])
  have htop0 : (transcriptOp u : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) = 1 := transcriptOp_nil
  have htop1 : (transcriptOp t₁ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) = g₂.matrix :=
    (transcriptOp_gate g₂ u).trans (by rw [htop0, Matrix.one_mul])
  have htop2 : (transcriptOp t₂ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) =
      (g₂.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) * (g₁ b₁ b₂).matrix :=
    (transcriptOp_gate (g₁ b₁ b₂) t₁).trans (by rw [htop1])
  have htop3 : (transcriptOp t₃ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) =
      (g₂.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) * (g₁ b₁ b₂).matrix * projBit w₂ b₂ :=
    (transcriptOp_meas w₂ b₂ t₂).trans (by rw [htop2])
  have htop4 : (transcriptOp t₄ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) =
      (g₂.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) * (g₁ b₁ b₂).matrix *
        projBit w₂ b₂ * projBit w₁ b₁ :=
    (transcriptOp_meas w₁ b₁ t₃).trans (by rw [htop3])
  simp only [h4, ↓reduceIte, htop4]

theorem jointKraus_eq_zero_of_bob_ne {n : ℕ} {f : BitString n → BitString n → Bool}
    (P : GateBoundedFBB84Protocol f) (x y y' : BitString n) (hy' : y' ≠ y)
    (kA : P.toFBB84Protocol.κA) (ωB : (P.bobCircuit y').Ω)
    (tB : Transcript P.qB P.gateSet P.schedB) :
    P.toFBB84Protocol.jointKraus x y (kA, ⟨y', (ωB, tB)⟩) = 0 := by
  ext ⟨⟨m₀, m₁⟩, ⟨m₀', m₁'⟩⟩ ⟨q, sA, sB⟩
  rw [FBB84Protocol.jointKraus_apply, GateBoundedFBB84Protocol.toFBB84Protocol_bobKraus]
  simp only [hy', ↓reduceDIte]
  exact mul_zero _

theorem jointKraus_eq_zero_of_alice_ne {n : ℕ} {f : BitString n → BitString n → Bool}
    (P : GateBoundedFBB84Protocol f) (x x' y : BitString n) (hx' : x' ≠ x)
    (ωA : (P.aliceCircuit x').Ω) (tA : Transcript (P.ancA + 1) P.gateSet P.schedA)
    (kB : P.toFBB84Protocol.κB) :
    P.toFBB84Protocol.jointKraus x y (⟨x', (ωA, tA)⟩, kB) = 0 := by
  ext ⟨⟨m₀, m₁⟩, ⟨m₀', m₁'⟩⟩ ⟨q, sA, sB⟩
  rw [FBB84Protocol.jointKraus_apply, GateBoundedFBB84Protocol.toFBB84Protocol_aliceKraus]
  simp only [hx', ↓reduceDIte]
  exact zero_mul _

/-! ### Born-rule evaluations for `{I, H, R_B}` on BB84 states -/

theorem singleGateMat_zero_born_bb84 (z : Bool) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
      singleGateMat 0 z b₁ * bb84Proj false z b₁ b₂ * star (singleGateMat 0 z b₂)).re = 1 := by
  have hterm (b₁ b₂ : Bool) :
      singleGateMat 0 z b₁ * bb84Proj false z b₁ b₂ * star (singleGateMat 0 z b₂) =
      if b₁ = z ∧ b₂ = z then bb84Proj false z z z else 0 := by
    dsimp only [singleGateMat]
    by_cases h1 : b₁ = z <;> by_cases h2 : b₂ = z
    · subst h1; subst h2; simp
    · subst h1; simp [h2, Ne.symm h2]
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1]
  simp_rw [hterm]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single z]
    · simp [bb84Proj_eq_pureState, pureState_apply, bb84Ket_apply]
    · intro b₂ _ hb₂; simp [hb₂]
    · simp
  · intro b₁ _ hb₁; exact Finset.sum_eq_zero fun b₂ _ => by simp [hb₁]
  · simp

theorem singleGateMat_one_born_bb84 (z : Bool) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
      singleGateMat 1 z b₁ * bb84Proj true z b₁ b₂ * star (singleGateMat 1 z b₂)).re = 1 := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hfactor :
      ∑ b₁ : Bool, ∑ b₂ : Bool,
        singleGateMat 1 z b₁ * bb84Proj true z b₁ b₂ * star (singleGateMat 1 z b₂) =
      (∑ b₁ : Bool, Gate.hadamardMatrix z b₁ * (bb84Ket true z).ofLp b₁) *
        star (∑ b₂ : Bool, Gate.hadamardMatrix z b₂ * (bb84Ket true z).ofLp b₂) := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [bb84Proj_eq_pureState, pureState_apply, star_mul']
    dsimp only [singleGateMat]
    ring
  have hsum : ∑ b : Bool, Gate.hadamardMatrix z b * (bb84Ket true z).ofLp b = 1 := by
    rw [Fintype.sum_bool]
    cases z
    · simp only [Gate.hadamardMatrix, bb84Ket_apply, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, one_mul]
      linear_combination h2 + h2
    · simp only [Gate.hadamardMatrix, bb84Ket_apply, Bool.and_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, mul_neg, neg_neg]
      linear_combination h2 + h2
  rw [hfactor, hsum]
  simp

theorem singleGateMat_two_born_bb84 (θ z : Bool) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
      singleGateMat 2 z b₁ * bb84Proj θ z b₁ b₂ * star (singleGateMat 2 z b₂)).re = bb84CosSq :=
  breidbartMatrix_born_bb84 θ z

theorem singleGateMat_sum_born_eq_one (i : Fin 3) {σQ : Matrix Bool Bool ℂ}
    (hσ : IsDensityMatrix σQ) :
    (∑ c : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      singleGateMat i c b₁ * σQ b₁ b₂ * star (singleGateMat i c b₂)).re = 1 := by
  have hU : singleGateMat i ∈ unitaryGroup Bool ℂ := by
    fin_cases i
    · exact one_mem _
    · exact Gate.hadamardMatrix_mem_unitaryGroup
    · exact breidbartMatrix_mem_unitaryGroup
  have htr : ∑ c : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      singleGateMat i c b₁ * σQ b₁ b₂ * star (singleGateMat i c b₂) =
      (singleGateMat i * σQ * (singleGateMat i)ᴴ).trace := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
  rw [htr, Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
    (Matrix.mem_unitaryGroup_iff').mp hU, Matrix.one_mul, hσ.trace_eq_one, Complex.one_re]

/-! ### Reusable 2-qubit copy protocol (for Case-1 counterexample and IP non-vacuity) -/

private def route2 : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun s := (s 0, s 1)
  invFun p := ![p.1, p.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

private def route0 : (Fin 0 → Bool) ≃ Unit × Unit where
  toFun _ := ((), ())
  invFun _ := Fin.elim0
  left_inv s := by funext i; exact i.elim0
  right_inv := fun ⟨(), ()⟩ => rfl

private noncomputable def bitOnlyPOVM : POVM LossyOutcome (Bool × Unit) where
  effect
    | .bit b => Matrix.single (b, ()) (b, ()) (1 : ℂ)
    | .loss => 0
  posSemidef o := by
    cases o with
    | bit b =>
      simpa only [POVM.basis_effect] using (POVM.basis (ι := Bool × Unit)).posSemidef (b, ())
    | loss => exact Matrix.PosSemidef.zero
  sum_effect := by
    rw [LossyOutcome.sum_univ, add_zero]
    ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
    cases u₁; cases u₂
    simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
    cases a₁ <;> cases a₂ <;> simp

private noncomputable def twoQubitCopyProtocol {n : ℕ}
    (f : BitString n → BitString n → Bool) (gateIdx : BitString n → Fin 3) :
    GateBoundedFBB84Protocol f where
  ancA := 1
  qB := 0
  ιM₀ := Bool
  ιM₀' := Bool
  ιM₁ := Unit
  ιM₁' := Unit
  routeA := route2
  routeB := route0
  resourceState := Matrix.single (fun _ => false, Fin.elim0) (fun _ => false, Fin.elim0) 1
  isDensityMatrix_resource := by
    refine ⟨?_, ?_⟩
    · simpa only [POVM.basis_effect] using
        (POVM.basis (ι := (Fin 1 → Bool) × (Fin 0 → Bool))).posSemidef (fun _ => false, Fin.elim0)
    · simp [Matrix.trace, Matrix.single]
  gateSet := stdGateSet
  schedA := [.gate, .gate]
  schedB := []
  aliceCircuit x :=
    RandomizedAdaptiveCircuit.deterministic
      (.gate (singleGateChoice (by decide) (gateIdx x)) (.gate (cnotChoice (by decide)) .nil))
  bobCircuit _ := RandomizedAdaptiveCircuit.deterministic .nil
  alicePOVM _ _ := bitOnlyPOVM
  bobPOVM _ _ := bitOnlyPOVM

private theorem twoQubitCopyProtocol_lossProbOn_eq_zero {n : ℕ}
    (f : BitString n → BitString n → Bool) (gateIdx : BitString n → Fin 3)
    (x y : BitString n) (σQ : Matrix Bool Bool ℂ) :
    (twoQubitCopyProtocol f gateIdx).toFBB84Protocol.lossProbOn x y σQ = 0 := by
  rw [FBB84Protocol.lossProbOn_eq_trace]
  have hzero : ((twoQubitCopyProtocol f gateIdx).toFBB84Protocol.alicePOVM x y).effect .loss ⊗ₖ
      ((twoQubitCopyProtocol f gateIdx).toFBB84Protocol.bobPOVM x y).effect .loss = 0 := by
    ext p q
    rw [Matrix.kroneckerMap_apply, GateBoundedFBB84Protocol.toFBB84Protocol_alicePOVM,
      GateBoundedFBB84Protocol.toFBB84Protocol_bobPOVM]
    change (0 : ℂ) * (0 : ℂ) = 0
    exact mul_zero 0
  rw [hzero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]

private theorem twoQubitCopyProtocol_lossProb_eq_zero {n : ℕ} {η : ℝ}
    (f : BitString n → BitString n → Bool) (gateIdx : BitString n → Fin 3)
    (inputs : EtaIdealInputs η) (μ : PMF (BitString n × BitString n)) :
    (twoQubitCopyProtocol f gateIdx).toFBB84Protocol.lossProb inputs μ = 0 := by
  rw [FBB84Protocol.lossProb_eq_sum]
  refine Finset.sum_eq_zero fun xy _ => ?_
  rw [FBB84Protocol.lossProbAt_eq_avg, twoQubitCopyProtocol_lossProbOn_eq_zero,
    twoQubitCopyProtocol_lossProbOn_eq_zero]
  ring

private theorem twoQubitCopyProtocol_correctProbOn {n : ℕ}
    (f : BitString n → BitString n → Bool) (gateIdx : BitString n → Fin 3)
    (x y : BitString n) (z : Bool) (σQ : Matrix Bool Bool ℂ) :
    (twoQubitCopyProtocol f gateIdx).toFBB84Protocol.correctProbOn x y z σQ =
      (∑ b₁ : Bool, ∑ b₂ : Bool,
        singleGateMat (gateIdx x) z b₁ * σQ b₁ b₂ * star (singleGateMat (gateIdx x) z b₂)).re := by
  let P := twoQubitCopyProtocol f gateIdx
  let tA0 : Transcript 2 stdGateSet [.gate, .gate] :=
    (singleGateChoice (by decide) (gateIdx x), (cnotChoice (by decide), ()))
  have hsingle_trace (M : Matrix
      ((P.toFBB84Protocol.ιM₀ × P.toFBB84Protocol.ιM₁) ×
        (P.toFBB84Protocol.ιM₀' × P.toFBB84Protocol.ιM₁'))
      ((P.toFBB84Protocol.ιM₀ × P.toFBB84Protocol.ιM₁) ×
        (P.toFBB84Protocol.ιM₀' × P.toFBB84Protocol.ιM₁')) ℂ) :
      (((P.toFBB84Protocol.alicePOVM x y).effect (.bit z) ⊗ₖ
        (P.toFBB84Protocol.bobPOVM x y).effect (.bit z)) * M).trace =
        M ((z, ()), (z, ())) ((z, ()), (z, ())) := by
    let p0 : (P.toFBB84Protocol.ιM₀ × P.toFBB84Protocol.ιM₁) ×
        (P.toFBB84Protocol.ιM₀' × P.toFBB84Protocol.ιM₁') := ((z, ()), (z, ()))
    have heff (p q : (P.toFBB84Protocol.ιM₀ × P.toFBB84Protocol.ιM₁) ×
        (P.toFBB84Protocol.ιM₀' × P.toFBB84Protocol.ιM₁')) :
        ((P.toFBB84Protocol.alicePOVM x y).effect (.bit z) ⊗ₖ
          (P.toFBB84Protocol.bobPOVM x y).effect (.bit z)) p q =
        if p = p0 ∧ q = p0 then 1 else 0 := by
      rcases p with ⟨⟨pA, ⟨⟩⟩, ⟨pB, ⟨⟩⟩⟩
      rcases q with ⟨⟨qA, ⟨⟩⟩, ⟨qB, ⟨⟩⟩⟩
      let pA' : Bool := pA; let pB' : Bool := pB
      let qA' : Bool := qA; let qB' : Bool := qB
      rw [Matrix.kroneckerMap_apply, GateBoundedFBB84Protocol.toFBB84Protocol_alicePOVM,
        GateBoundedFBB84Protocol.toFBB84Protocol_bobPOVM]
      change (bitOnlyPOVM.effect (.bit z)) (pA', ()) (qA', ()) *
          (bitOnlyPOVM.effect (.bit z)) (pB', ()) (qB', ()) =
        if ((pA', ()), (pB', ())) = ((z, ()), (z, ())) ∧
            ((qA', ()), (qB', ())) = ((z, ()), (z, ())) then 1 else 0
      cases z <;> cases pA' <;> cases pB' <;> cases qA' <;> cases qB' <;> simp [bitOnlyPOVM]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, heff]
    rw [Finset.sum_eq_single p0]
    · rw [Finset.sum_eq_single p0]
      · simp [p0]
      · intro q _ hq; simp [hq]
      · simp
    · intro p _ hp
      exact Finset.sum_eq_zero fun q _ => by simp [hp]
    · simp
  let kA0 : P.toFBB84Protocol.κA := ⟨x, ((), tA0)⟩
  let kB0 : P.toFBB84Protocol.κB := ⟨y, ((), ())⟩
  let rOut : (P.toFBB84Protocol.ιM₀ × P.toFBB84Protocol.ιM₁) ×
      (P.toFBB84Protocol.ιM₀' × P.toFBB84Protocol.ιM₁') := ((z, ()), (z, ()))
  rw [FBB84Protocol.correctProbOn_eq_trace, hsingle_trace, FBB84Protocol.midState_eq_sum]
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  change (∑ kA : P.toFBB84Protocol.κA, ∑ kB : P.toFBB84Protocol.κB,
      (P.toFBB84Protocol.jointKraus x y (kA, kB) *
        (σQ ⊗ₖ P.toFBB84Protocol.resourceState) *
        (P.toFBB84Protocol.jointKraus x y (kA, kB))ᴴ) rOut rOut).re = _
  rw [Finset.sum_eq_single kA0]
  · rw [Finset.sum_eq_single kB0]
    · let sA0 : P.toFBB84Protocol.ιA := fun _ => false
      let sB0 : P.toFBB84Protocol.ιB := Fin.elim0
      have hK0 (b : Bool) :
          P.toFBB84Protocol.jointKraus x y (kA0, kB0) rOut (b, (sA0, sB0)) =
            singleGateMat (gateIdx x) z b := by
        refine (FBB84Protocol.jointKraus_apply P.toFBB84Protocol x y (kA0, kB0)
          z () z () b sA0 sB0).trans ?_
        let cA : AdaptiveCircuit 2 stdGateSet [.gate, .gate] :=
          .gate (singleGateChoice (by decide) (gateIdx x)) (.gate (cnotChoice (by decide)) .nil)
        have hAlice :
            ((RandomizedAdaptiveCircuit.deterministic cA).krausOp ((), tA0)).submatrix
              route2.symm id (z, z) (qubitConsEquiv 1 (b, (fun _ => false : Fin 1 → Bool))) =
            singleGateMat (gateIdx x) z b := by
          rw [Matrix.submatrix_apply, id_eq]
          change (RandomizedAdaptiveCircuit.deterministic cA).krausOp
            ((), (singleGateChoice (by decide) (gateIdx x), (cnotChoice (by decide), ())))
            (route2.symm (z, z)) (qubitConsEquiv 1 (b, (fun _ => false : Fin 1 → Bool))) = _
          rw [det_gate2_krausOp, cnot_mul_single_apply (by decide : 1 < 2) (gateIdx x)
            (route2.symm (z, z)) (qubitConsEquiv 1 (b, (fun _ => false : Fin 1 → Bool)))]
          have h0 : route2.symm (z, z) ⟨0, by decide⟩ = z := rfl
          have h1 : route2.symm (z, z) ⟨1, by decide⟩ = z := rfl
          have ht0 : qubitConsEquiv 1 (b, (fun _ => false : Fin 1 → Bool)) ⟨0, by decide⟩ = b := by
            rw [qubitConsEquiv_apply]; rfl
          have ht1 : qubitConsEquiv 1 (b, (fun _ => false : Fin 1 → Bool)) ⟨1, by decide⟩ =
              false := by
            rw [qubitConsEquiv_apply]; rfl
          have hxor : (z ^^ z) = false := by cases z <;> decide
          have hforall : ∀ j : Fin 2, j ≠ ⟨0, by decide⟩ → j ≠ ⟨1, by decide⟩ →
              route2.symm (z, z) j = qubitConsEquiv 1 (b, (fun _ => false : Fin 1 → Bool)) j := by
            intro j hj0 hj1; fin_cases j
            · exact absurd rfl hj0
            · exact absurd rfl hj1
          rw [h0, h1, ht0, ht1, hxor]
          simp
        have hBob :
            ((RandomizedAdaptiveCircuit.deterministic
                (AdaptiveCircuit.nil : AdaptiveCircuit 0 stdGateSet [])).krausOp ((), ())).submatrix
              route0.symm id ((), ()) (Fin.elim0 : Fin 0 → Bool) = 1 := by
          rw [Matrix.submatrix_apply, id_eq, det_nil_krausOp,
            show route0.symm ((), ()) = (Fin.elim0 : Fin 0 → Bool) by funext i; exact i.elim0]
          exact Matrix.one_apply_eq _
        rw [GateBoundedFBB84Protocol.toFBB84Protocol_aliceKraus,
          GateBoundedFBB84Protocol.toFBB84Protocol_bobKraus]
        simp only [kA0, kB0, ↓reduceDIte, P, twoQubitCopyProtocol]
        change ((RandomizedAdaptiveCircuit.deterministic cA).krausOp ((), tA0)).submatrix
            route2.symm id (z, z) (qubitConsEquiv 1 (b, (fun _ => false : Fin 1 → Bool))) *
          ((RandomizedAdaptiveCircuit.deterministic
              (AdaptiveCircuit.nil : AdaptiveCircuit 0 stdGateSet [])).krausOp ((), ())).submatrix
            route0.symm id ((), ()) (Fin.elim0 : Fin 0 → Bool) = singleGateMat (gateIdx x) z b
        rw [hAlice, hBob, mul_one]
      congr 1
      have hres : P.toFBB84Protocol.resourceState = Matrix.single (sA0, sB0) (sA0, sB0) (1 : ℂ) :=
        rfl
      rw [hres, quad_kronecker_single]
      simp_rw [hK0]
    · intro kB _ hkB
      rcases kB with ⟨y', ⟨ωB, tB⟩⟩
      have hy' : y' ≠ y := by
        intro hy; subst y'
        have hω : ωB = () := by change Unit at ωB; cases ωB; rfl
        have ht : tB = () := by change Unit at tB; cases tB; rfl
        exact hkB (Sigma.ext rfl (heq_of_eq (Prod.ext hω ht)))
      rw [jointKraus_eq_zero_of_bob_ne P x y y' hy' kA0 ωB tB]; simp
    · simp
  · intro kA _ hkA
    rcases kA with ⟨x', ⟨ωA, tA⟩⟩
    by_cases hx' : x' = x
    · subst x'
      have hω : ωA = () := by change Unit at ωA; cases ωA; rfl
      have htA : tA ≠ tA0 := fun ht => hkA (Sigma.ext rfl (heq_of_eq (Prod.ext hω ht)))
      have hωeq : (⟨x, (ωA, tA)⟩ : P.toFBB84Protocol.κA) = ⟨x, ((), tA)⟩ :=
        Sigma.ext rfl (heq_of_eq (Prod.ext hω rfl))
      rw [hωeq]
      let cA_circ : AdaptiveCircuit 2 stdGateSet [.gate, .gate] :=
        .gate (singleGateChoice (by decide) (gateIdx x)) (.gate (cnotChoice (by decide)) .nil)
      have hcons_ne : ∀ tA' : Transcript 2 stdGateSet [.gate, .gate],
          tA' ≠ tA0 → cA_circ.consistent tA' = false := by
        intro tA' htA'
        rcases tA' with ⟨g1, t1⟩
        dsimp only [cA_circ]
        rw [AdaptiveCircuit.consistent_gate]
        rcases t1 with ⟨g2, u⟩
        rw [AdaptiveCircuit.consistent_gate]
        have hnil : (AdaptiveCircuit.nil : AdaptiveCircuit 2 stdGateSet []).consistent u = true :=
          AdaptiveCircuit.consistent_nil
        rw [hnil]
        by_cases h1 : g1 = singleGateChoice (by decide) (gateIdx x)
        · by_cases h2 : g2 = cnotChoice (by decide)
          · exact absurd (by subst h1; subst h2; rfl) htA'
          · simp [h1, h2]
        · simp [h1]
      have hcons : cA_circ.consistent tA = false := hcons_ne tA htA
      refine Finset.sum_eq_zero fun kB _ => ?_
      have hzero : P.toFBB84Protocol.jointKraus x y (⟨x, ((), tA)⟩, kB) = 0 := by
        ext ⟨⟨m₀, m₁⟩, ⟨m₀', m₁'⟩⟩ ⟨q, sA, sB⟩
        rw [FBB84Protocol.jointKraus_apply, GateBoundedFBB84Protocol.toFBB84Protocol_aliceKraus]
        simp only [↓reduceDIte, P, twoQubitCopyProtocol]
        have hdet : (RandomizedAdaptiveCircuit.deterministic cA_circ).krausOp ((), tA) = 0 :=
          (RandomizedAdaptiveCircuit.deterministic_krausOp cA_circ tA).trans <|
            (AdaptiveCircuit.krausOp_eq_ite_transcriptOp cA_circ tA).trans (by simp [hcons])
        change ((RandomizedAdaptiveCircuit.deterministic cA_circ).krausOp ((), tA)).submatrix
            route2.symm id (m₀, m₀') (qubitConsEquiv 1 (q, sA)) * _ = 0
        rw [hdet]
        simp
      rw [hzero]
      simp
    · refine Finset.sum_eq_zero fun kB _ => ?_
      rw [jointKraus_eq_zero_of_alice_ne P x x' y hx' ωA tA kB]; simp
  · simp

/-! ### Witness 1: Case-1 counterexample to strict `<` (`main.tex:896, 1038`) -/

/-- **Case-1 counterexample** to the literal strict inequality `ε' < (E + 2s L) / (2s)` written in
Theorems `thm:reduction` (`main.tex:896`) and `thm:reduction_imperfect` (`main.tex:1038`).

On the constant function `f(x, y) = false` (`n = 1`), the `2`-qubit CNOT-copy protocol achieves
`C = 1`, `L = 0`, `E = 0` on exact ideal BB84 inputs (`η = 0`), so `(E + 2s L) / (2s) = 0` and
no `SMP*` protocol can satisfy `ε' < 0`. This motivates the sharp non-strict `≤` repair formalized
in `reduction_to_smpStar` and `reduction_imperfect_to_smpStar`. -/
theorem reduction_strict_ineq_counterexample :
    ∃ P : GateBoundedFBB84Protocol (fun _ _ : BitString 1 => false),
      P.qA ≤ 2 ∧ P.qB ≤ 2 ∧
      P.toFBB84Protocol.correctProb idealBB84Inputs (uniformInputDist 1) = 1 ∧
      P.toFBB84Protocol.lossProb idealBB84Inputs (uniformInputDist 1) = 0 ∧
      P.toFBB84Protocol.errorProb idealBB84Inputs (uniformInputDist 1) = 0 ∧
      ∀ ε' : ℝ,
        ε' < (P.toFBB84Protocol.errorProb idealBB84Inputs (uniformInputDist 1) +
          2 * bb84SinSq * P.toFBB84Protocol.lossProb idealBB84Inputs (uniformInputDist 1)) /
          (2 * bb84SinSq) →
        ∀ S : SMPStarProtocol (fun _ _ : BitString 1 => false),
          ¬ S.IsCorrect (uniformInputDist 1) ε' := by
  let P := twoQubitCopyProtocol (fun _ _ : BitString 1 => false) (fun _ => 0)
  have hC : P.toFBB84Protocol.correctProb idealBB84Inputs (uniformInputDist 1) = 1 := by
    rw [FBB84Protocol.correctProb_eq_sum]
    have hpoint (xy : BitString 1 × BitString 1) :
        P.toFBB84Protocol.correctProbAt idealBB84Inputs xy.1 xy.2 = 1 := by
      rw [FBB84Protocol.correctProbAt_eq_avg, idealBB84Inputs_state, idealBB84Inputs_state,
        twoQubitCopyProtocol_correctProbOn, twoQubitCopyProtocol_correctProbOn,
        singleGateMat_zero_born_bb84, singleGateMat_zero_born_bb84]
      norm_num
    simp_rw [hpoint, mul_one]
    have hsum : ∑ xy : BitString 1 × BitString 1, uniformInputDist 1 xy = 1 := by
      simpa only [tsum_fintype] using (uniformInputDist 1).tsum_coe
    have hne : ∀ xy ∈ (Finset.univ : Finset (BitString 1 × BitString 1)),
        uniformInputDist 1 xy ≠ ⊤ := fun xy _ => (uniformInputDist 1).apply_ne_top xy
    rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]
  have hL : P.toFBB84Protocol.lossProb idealBB84Inputs (uniformInputDist 1) = 0 :=
    twoQubitCopyProtocol_lossProb_eq_zero _ _ _ _
  have hE : P.toFBB84Protocol.errorProb idealBB84Inputs (uniformInputDist 1) = 0 := by
    linarith [P.toFBB84Protocol.errorProb_add_correct_add_loss idealBB84Inputs (uniformInputDist 1)]
  refine ⟨P, by rw [GateBoundedFBB84Protocol.qA_eq]; decide, by decide, hC, hL, hE, ?_⟩
  intro ε' hε' S
  rw [hE, hL] at hε'
  have hneg : ε' < 0 := by
    have : (0 + 2 * bb84SinSq * 0) / (2 * bb84SinSq) = 0 := by ring
    linarith
  exact S.not_isCorrect_of_neg (uniformInputDist 1) hneg

/-! ### Joint non-vacuity of Corollary `corrolary:IPapplication` -/

/-- Depolarized `η`-ideal BB84 input family `ρ^θ_z = (1 - η) V^θ_z + η V^θ_{¬z}` for `0 ≤ η ≤ 1`. -/
private noncomputable def depolarizedBB84Inputs {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    EtaIdealInputs η where
  state θ z := ((1 - η : ℝ) : ℂ) • bb84Proj θ z + (η : ℂ) • bb84Proj θ (!z)
  isDensityMatrix θ z := by
    refine ⟨(posSemidef_ofReal_smul (bb84Proj_posSemidef θ z) (by linarith)).add
      (posSemidef_ofReal_smul (bb84Proj_posSemidef θ (!z)) hη0), ?_⟩
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      (bb84Proj_isDensityMatrix θ z).trace_eq_one, (bb84Proj_isDensityMatrix θ (!z)).trace_eq_one]
    simp only [smul_eq_mul, mul_one, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one]
  traceDistance_le θ z := by
    let p : Bool → ℝ := fun b => if b then η else 1 - η
    let ρ : Bool → Matrix Bool Bool ℂ := fun b => if b then bb84Proj θ (!z) else bb84Proj θ z
    let σ : Bool → Matrix Bool Bool ℂ := fun _ => bb84Proj θ z
    have hρ : ((1 - η : ℝ) : ℂ) • bb84Proj θ z + (η : ℂ) • bb84Proj θ (!z) =
        ∑ b : Bool, (p b : ℂ) • ρ b := by
      rw [Fintype.sum_bool]
      simp only [p, ρ, ↓reduceIte, Bool.false_eq_true]
      rw [add_comm]
    have hσ : bb84Proj θ z = ∑ b : Bool, (p b : ℂ) • σ b := by
      rw [Fintype.sum_bool]
      simp only [p, σ, ↓reduceIte, Bool.false_eq_true, ← add_smul, ← Complex.ofReal_add]
      have : η + (1 - η) = 1 := by ring
      rw [this, Complex.ofReal_one, one_smul]
    have hp_nn : ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ p b := fun b _ => by
      cases b <;> dsimp [p] <;> linarith
    rw [hρ, hσ]
    calc traceDistance (∑ b : Bool, (p b : ℂ) • ρ b) (∑ b : Bool, (p b : ℂ) • σ b)
        ≤ ∑ b : Bool, p b * traceDistance (ρ b) (σ b) :=
          traceDistance_sum_smul_le Finset.univ p hp_nn ρ σ
      _ = η * traceDistance (bb84Proj θ (!z)) (bb84Proj θ z) := by
          rw [Fintype.sum_bool]
          simp [p, ρ, σ, traceDistance_self]
      _ ≤ η * 1 :=
          mul_le_mul_of_nonneg_left
            (traceDistance_le_one (bb84Proj_isDensityMatrix θ (!z)) (bb84Proj_isDensityMatrix θ z))
            hη0
      _ = η := mul_one η

/-- **Joint non-vacuity witness** for `innerProduct_gate_lower_bound` (Corollary
`corrolary:IPapplication`, `main.tex:1066–1082`): exhibits a concrete `n = 1` protocol on genuinely
imperfect `η`-ideal inputs (`η = sin²(π/8) / 8 > 0`), with `q = 2`, `C_G = 2`, `C_M = 0`, `L = 0`,
and strictly positive error `ε > 0`, jointly satisfying every hypothesis of
`innerProduct_gate_lower_bound` inside the security region `ε(1 - L)/s + 2L + η/s < 1`. -/
theorem innerProduct_gate_lower_bound_nonvacuous :
    ∃ (η : ℝ) (inputs : EtaIdealInputs η) (P : GateBoundedFBB84Protocol (innerProduct 1))
      (q : ℕ) (ε : ℝ),
      0 < η ∧ P.qA ≤ q ∧ P.qB ≤ q ∧
      P.toFBB84Protocol.errorProb inputs (uniformInputDist 1) =
        ε * (1 - P.toFBB84Protocol.lossProb inputs (uniformInputDist 1)) ∧
      ε * (1 - P.toFBB84Protocol.lossProb inputs (uniformInputDist 1)) / bb84SinSq +
        2 * P.toFBB84Protocol.lossProb inputs (uniformInputDist 1) + η / bb84SinSq < 1 ∧
      let L := P.toFBB84Protocol.lossProb inputs (uniformInputDist 1)
      let ε' := (1 / 2) * (ε * (1 - L) / bb84SinSq + 2 * L + η / bb84SinSq)
      (1 : ℝ) + 2 * Real.logb 2 (1 - 2 * ε') ≤
        (Real.logb 2 q + 1) * (2 * (P.totalGates : ℝ) + (P.totalMeas : ℝ)) := by
  let η : ℝ := bb84SinSq / 8
  have hs : 0 < bb84SinSq := bb84SinSq_pos
  have hη0 : 0 < η := by dsimp [η]; linarith
  have hη1 : η ≤ 1 := by dsimp [η]; linarith [two_mul_bb84SinSq_le_one]
  let inputs : EtaIdealInputs η := depolarizedBB84Inputs hη0.le hη1
  let P := twoQubitCopyProtocol (innerProduct 1) (fun x => if x 0 then 2 else 0)
  have hL : P.toFBB84Protocol.lossProb inputs (uniformInputDist 1) = 0 :=
    twoQubitCopyProtocol_lossProb_eq_zero _ _ inputs (uniformInputDist 1)
  have hL_ideal : P.toFBB84Protocol.lossProb idealBB84Inputs (uniformInputDist 1) = 0 :=
    twoQubitCopyProtocol_lossProb_eq_zero _ _ idealBB84Inputs (uniformInputDist 1)
  have hC_ideal : P.toFBB84Protocol.correctProb idealBB84Inputs (uniformInputDist 1) =
      (1 + bb84CosSq) / 2 := by
    rw [FBB84Protocol.correctProb_eq_sum]
    have hpt (x y : BitString 1) :
        P.toFBB84Protocol.correctProbAt idealBB84Inputs x y =
          if x 0 then bb84CosSq else 1 := by
      rw [FBB84Protocol.correctProbAt_eq_avg, idealBB84Inputs_state, idealBB84Inputs_state,
        twoQubitCopyProtocol_correctProbOn, twoQubitCopyProtocol_correctProbOn]
      cases hx : x 0
      · have hf : innerProduct 1 x y = false := by
          rw [innerProduct_apply]
          dsimp [dotProduct]
          rw [Fin.sum_univ_one, hx]
          rfl
        simp only [Bool.false_eq_true, ↓reduceIte, hf, singleGateMat_zero_born_bb84]
        norm_num
      · simp only [↓reduceIte, singleGateMat_two_born_bb84]
        ring
    simp_rw [uniformInputDist_toReal, hpt]
    rw [Fintype.sum_prod_type]
    have hcard1 : ∀ (g : BitString 1 → ℝ),
        ∑ x : BitString 1, g x = g (fun _ => false) + g (fun _ => true) := fun g => by
      let e : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
      rw [← e.symm.sum_comp, Fintype.sum_bool, add_comm]
      rfl
    simp_rw [hcard1]
    norm_num
    ring
  have hE_ideal : P.toFBB84Protocol.errorProb idealBB84Inputs (uniformInputDist 1) =
      bb84SinSq / 2 := by
    have hcons := P.toFBB84Protocol.errorProb_add_correct_add_loss idealBB84Inputs
      (uniformInputDist 1)
    have hcs := bb84CosSq_eq_one_sub_bb84SinSq
    linarith
  have hcont := (abs_le.mp
    (imperfect_preparation_continuity P.toFBB84Protocol inputs (uniformInputDist 1))).2
  let ε : ℝ := P.toFBB84Protocol.errorProb inputs (uniformInputDist 1)
  have hE : P.toFBB84Protocol.errorProb inputs (uniformInputDist 1) =
      ε * (1 - P.toFBB84Protocol.lossProb inputs (uniformInputDist 1)) := by
    rw [hL]; ring
  have hε_le : ε ≤ 5 * bb84SinSq / 8 := by
    dsimp [ε, η] at hcont ⊢
    rw [hL, hL_ideal, hE_ideal] at hcont
    linarith
  have hsec : ε * (1 - P.toFBB84Protocol.lossProb inputs (uniformInputDist 1)) / bb84SinSq +
      2 * P.toFBB84Protocol.lossProb inputs (uniformInputDist 1) + η / bb84SinSq < 1 := by
    rw [hL]
    have h1 : ε / bb84SinSq ≤ 5 / 8 := by
      rw [div_le_iff₀ hs]; linarith
    have h2 : η / bb84SinSq = 1 / 8 := by
      dsimp [η]; field_simp [hs.ne']
    simp only [sub_zero, mul_one, mul_zero, add_zero]
    linarith
  have hqA : P.qA ≤ 2 := by rw [GateBoundedFBB84Protocol.qA_eq]; decide
  have hqB : P.qB ≤ 2 := by decide
  refine ⟨η, inputs, P, 2, ε, hη0, hqA, hqB, hE, hsec, ?_⟩
  simpa only [Nat.cast_one] using innerProduct_gate_lower_bound P inputs hqA hqB hE hsec

end Papers.arxiv_2608_16495
