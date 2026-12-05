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
import Papers.arxiv_2608_16495.Witnesses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal security region: `O(1)`-gate boundary attack

Formalizes the constant-resource boundary attack from Section 4.2 ("Optimal security region",
`main.tex:1084–1099`) of Alex May and Philip Verduyn Lunel, *Quantum gate lower bounds for
loss-tolerant position verification* (`arXiv:2608.16495`).

For every `n`, every Boolean function `f : {0, 1}^n × {0, 1}^n → {0, 1}`, every input distribution
`μ`, and every `p ∈ [0, 1]`, we construct an explicit gate-bounded `f`-BB84 protocol using constant
resources (`qA = 4`, `qB = 2`, `C_G = 2`, `C_M = 2`, zero entanglement — only a classically
correlated 2-bit flag register) that achieves `L = (1 - p) / 2` and `E = p sin²(π/8)` on ideal
BB84 inputs, saturating `E / s + 2 L = 1`.

## Main results

* `exists_constant_gate_boundary_attack`: explicit `O(1)`-gate, `O(1)`-qubit attack saturating
  `E / s + 2 L = 1` for every `n`, `f`, `μ`, and `p ∈ [0, 1]`.
-/

public section

namespace Papers.arxiv_2608_16495

open Matrix Finset Cslib Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

private def route4 : (Fin 4 → Bool) ≃ (Bool × (Bool × Bool)) × Bool where
  toFun s := ((s 0, (s 2, s 3)), s 1)
  invFun p := ![p.1.1, p.2, p.1.2.1, p.1.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl

private def route2B : (Fin 2 → Bool) ≃ Unit × (Bool × Bool) where
  toFun s := ((), (s 0, s 1))
  invFun p := ![p.2.1, p.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv := fun ⟨(), ⟨_, _⟩⟩ => rfl

private noncomputable def flagWeight (p : ℝ) : Bool × Bool → ℝ
  | (false, false) => p
  | (true, false) => (1 - p) / 2
  | (true, true) => (1 - p) / 2
  | (false, true) => 0

private def flagGateIdx : Bool → Bool → Fin 3
  | false, _ => 2
  | true, false => 0
  | true, true => 1

private def flagResp (θ : Bool) : Bool × Bool → Bool → LossyOutcome
  | (false, false), c => .bit c
  | (true, b), c => if b = θ then .bit c else .loss
  | (false, true), _ => .loss

private def ancFlagVec (fl : Bool × Bool) : Fin 3 → Bool := ![false, fl.1, fl.2]

private def bobFlagVec (fl : Bool × Bool) : Fin 2 → Bool := ![fl.1, fl.2]

private noncomputable def aliceFlagPOVM (θ : Bool) :
    POVM LossyOutcome ((Bool × (Bool × Bool)) × Unit) where
  effect o :=
    ∑ p : (Bool × (Bool × Bool)) × Unit,
      if flagResp θ p.1.2 p.1.1 = o then Matrix.single p p (1 : ℂ) else 0
  posSemidef o := Matrix.posSemidef_sum _ fun p _ => by
    split_ifs
    · simpa only [POVM.basis_effect] using
        (POVM.basis (ι := (Bool × (Bool × Bool)) × Unit)).posSemidef p
    · exact Matrix.PosSemidef.zero
  sum_effect := by
    rw [Finset.sum_comm]
    have hinner (p : (Bool × (Bool × Bool)) × Unit) :
        (∑ o : LossyOutcome,
          if flagResp θ p.1.2 p.1.1 = o then Matrix.single p p (1 : ℂ) else 0) =
        Matrix.single p p (1 : ℂ) := by
      rw [Finset.sum_eq_single (flagResp θ p.1.2 p.1.1)]
      · simp
      · intro o _ ho; simp [Ne.symm ho]
      · simp
    simp_rw [hinner]
    simpa only [POVM.basis_effect] using
      (POVM.basis (ι := (Bool × (Bool × Bool)) × Unit)).sum_effect

private noncomputable def bobFlagPOVM (θ : Bool) :
    POVM LossyOutcome (Bool × (Bool × Bool)) where
  effect o :=
    ∑ p : Bool × (Bool × Bool),
      if flagResp θ p.2 p.1 = o then Matrix.single p p (1 : ℂ) else 0
  posSemidef o := Matrix.posSemidef_sum _ fun p _ => by
    split_ifs
    · simpa only [POVM.basis_effect] using (POVM.basis (ι := Bool × (Bool × Bool))).posSemidef p
    · exact Matrix.PosSemidef.zero
  sum_effect := by
    rw [Finset.sum_comm]
    have hinner (p : Bool × (Bool × Bool)) :
        (∑ o : LossyOutcome,
          if flagResp θ p.2 p.1 = o then Matrix.single p p (1 : ℂ) else 0) =
        Matrix.single p p (1 : ℂ) := by
      rw [Finset.sum_eq_single (flagResp θ p.2 p.1)]
      · simp
      · intro o _ ho; simp [Ne.symm ho]
      · simp
    simp_rw [hinner]
    simpa only [POVM.basis_effect] using (POVM.basis (ι := Bool × (Bool × Bool))).sum_effect

private noncomputable def boundaryAttackProtocol {n : ℕ}
    (f : BitString n → BitString n → Bool) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    GateBoundedFBB84Protocol f where
  ancA := 3
  qB := 2
  ιM₀ := Bool × (Bool × Bool)
  ιM₀' := Bool
  ιM₁ := Unit
  ιM₁' := Bool × Bool
  routeA := route4
  routeB := route2B
  resourceState :=
    ∑ fl : Bool × Bool, ((flagWeight p fl : ℝ) : ℂ) •
      Matrix.single (ancFlagVec fl, bobFlagVec fl) (ancFlagVec fl, bobFlagVec fl) (1 : ℂ)
  isDensityMatrix_resource := by
    refine ⟨?_, ?_⟩
    · refine Matrix.posSemidef_sum _ fun fl _ => ?_
      have hw : 0 ≤ flagWeight p fl := by
        rcases fl with ⟨a, b⟩; cases a <;> cases b <;> dsimp [flagWeight] <;> linarith
      have hs : (Matrix.single (ancFlagVec fl, bobFlagVec fl)
          (ancFlagVec fl, bobFlagVec fl) (1 : ℂ)).PosSemidef := by
        simpa only [POVM.basis_effect] using
          (POVM.basis (ι := (Fin 3 → Bool) × (Fin 2 → Bool))).posSemidef
            (ancFlagVec fl, bobFlagVec fl)
      exact posSemidef_ofReal_smul hs hw
    · rw [Matrix.trace_sum]
      have hterm (fl : Bool × Bool) :
          (((flagWeight p fl : ℝ) : ℂ) • Matrix.single (ancFlagVec fl, bobFlagVec fl)
            (ancFlagVec fl, bobFlagVec fl) (1 : ℂ)).trace = ((flagWeight p fl : ℝ) : ℂ) := by
        rw [Matrix.trace_smul, smul_eq_mul]
        have hs : (Matrix.single (ancFlagVec fl, bobFlagVec fl)
            (ancFlagVec fl, bobFlagVec fl) (1 : ℂ)).trace = 1 := by
          simp [Matrix.trace, Matrix.single]
        rw [hs, mul_one]
      simp_rw [hterm, ← Complex.ofReal_sum]
      have hsum : ∑ fl : Bool × Bool, flagWeight p fl = 1 := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        dsimp [flagWeight]; ring
      rw [hsum, Complex.ofReal_one]
  gateSet := stdGateSet
  schedA := [.meas, .meas, .gate, .gate]
  schedB := []
  aliceCircuit _ :=
    RandomizedAdaptiveCircuit.deterministic
      (.meas 2 fun b₁ => .meas 3 fun b₂ =>
        .gate (singleGateChoice (by decide) (flagGateIdx b₁ b₂))
          (.gate (cnotChoice (by decide)) .nil))
  bobCircuit _ := RandomizedAdaptiveCircuit.deterministic .nil
  alicePOVM x y := aliceFlagPOVM (f x y)
  bobPOVM x y := bobFlagPOVM (f x y)

private theorem boundaryAttackProtocol_midState_diag {n : ℕ}
    (f : BitString n → BitString n → Bool) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : BitString n) (σQ : Matrix Bool Bool ℂ)
    (cA cB : Bool) (flA flB : Bool × Bool) :
    (boundaryAttackProtocol f p hp0 hp1).toFBB84Protocol.midState x y σQ
      (((cA, flA), ()), (cB, flB)) (((cA, flA), ()), (cB, flB)) =
      if cA = cB ∧ flA = flB then
        ((flagWeight p flA : ℝ) : ℂ) *
          ∑ b₁ : Bool, ∑ b₂ : Bool,
            singleGateMat (flagGateIdx flA.1 flA.2) cA b₁ * σQ b₁ b₂ *
              star (singleGateMat (flagGateIdx flA.1 flA.2) cA b₂)
      else 0 := by
  let P := boundaryAttackProtocol f p hp0 hp1
  let tOf (fl : Bool × Bool) : Transcript 4 stdGateSet [.meas, .meas, .gate, .gate] :=
    ((2, fl.1), ((3, fl.2),
      (singleGateChoice (by decide) (flagGateIdx fl.1 fl.2), (cnotChoice (by decide), ()))))
  let kAOf (fl : Bool × Bool) : P.toFBB84Protocol.κA := ⟨x, ((), tOf fl)⟩
  let kB0 : P.toFBB84Protocol.κB := ⟨y, ((), ())⟩
  let rOut : (P.toFBB84Protocol.ιM₀ × P.toFBB84Protocol.ιM₁) ×
      (P.toFBB84Protocol.ιM₀' × P.toFBB84Protocol.ιM₁') := (((cA, flA), ()), (cB, flB))
  let aVec (fl' : Bool × Bool) : P.toFBB84Protocol.ιA := ancFlagVec fl'
  let bVec (fl' : Bool × Bool) : P.toFBB84Protocol.ιB := bobFlagVec fl'
  have hK_on_flag (fl fl' : Bool × Bool) (b : Bool) :
      P.toFBB84Protocol.jointKraus x y (kAOf fl, kB0) rOut (b, (aVec fl', bVec fl')) =
      if (cA = cB ∧ flA = fl ∧ fl' = fl ∧ flB = fl) then
        singleGateMat (flagGateIdx fl.1 fl.2) cA b
      else 0 := by
    refine (FBB84Protocol.jointKraus_apply P.toFBB84Protocol x y (kAOf fl, kB0)
      (cA, flA) () cB flB b (aVec fl') (bVec fl')).trans ?_
    let cA_circ : AdaptiveCircuit 4 stdGateSet [.meas, .meas, .gate, .gate] :=
      .meas 2 fun b₁ => .meas 3 fun b₂ =>
        .gate (singleGateChoice (by decide) (flagGateIdx b₁ b₂))
          (.gate (cnotChoice (by decide)) .nil)
    have hAlice :
        ((RandomizedAdaptiveCircuit.deterministic cA_circ).krausOp ((), tOf fl)).submatrix
          route4.symm id ((cA, flA), cB) (qubitConsEquiv 3 (b, ancFlagVec fl')) =
        if fl' = fl ∧ cA = cB ∧ flA = fl' then
          singleGateMat (flagGateIdx fl.1 fl.2) cA b
        else 0 := by
      rw [Matrix.submatrix_apply, id_eq]
      change (RandomizedAdaptiveCircuit.deterministic cA_circ).krausOp
        ((), ((2, fl.1), ((3, fl.2),
          (singleGateChoice (by decide) (flagGateIdx fl.1 fl.2), (cnotChoice (by decide), ())))))
        (route4.symm ((cA, flA), cB)) (qubitConsEquiv 3 (b, ancFlagVec fl')) = _
      rw [det_meas2_gate2_krausOp]
      let U : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ :=
        ((cnotChoice (by decide : 1 < 4)).matrix : Matrix (Fin 4 → Bool) _ ℂ) *
          ((singleGateChoice (by decide : 0 < 4) (flagGateIdx fl.1 fl.2)).matrix :
            Matrix (Fin 4 → Bool) _ ℂ)
      let s := route4.symm ((cA, flA), cB)
      let t := qubitConsEquiv 3 (b, ancFlagVec fl')
      have hproj : (U * projBit (3 : Fin 4) fl.2 * projBit (2 : Fin 4) fl.1) s t =
          if (fl' = fl) then U s t else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single t]
        · rw [Matrix.mul_apply, Finset.sum_eq_single t]
          · have ht2 : t 2 = fl'.1 := by dsimp only [t]; rw [qubitConsEquiv_apply]; rfl
            have ht3 : t 3 = fl'.2 := by dsimp only [t]; rw [qubitConsEquiv_apply]; rfl
            simp only [projBit_apply, ↓reduceIte, ht2, ht3]
            by_cases hfl' : fl' = fl
            · subst hfl'; simp
            · have hnot : ¬ (fl'.1 = fl.1 ∧ fl'.2 = fl.2) := fun ⟨h1, h2⟩ => hfl' (Prod.ext h1 h2)
              by_cases h1 : fl'.1 = fl.1
              · have h2 : fl'.2 ≠ fl.2 := fun h2 => hnot ⟨h1, h2⟩
                simp [hfl', h1, h2]
              · simp [hfl', h1]
          · intro r _ hr; simp [projBit_apply, hr]
          · simp
        · intro r _ hr; simp [projBit_apply, hr]
        · simp
      have hU : U s t =
          if (cA = cB ∧ flA = fl') then
            singleGateMat (flagGateIdx fl.1 fl.2) cA b
          else 0 := by
        dsimp only [U]
        rw [cnot_mul_single_apply (by decide : 1 < 4) (flagGateIdx fl.1 fl.2) s t]
        have hs0 : s ⟨0, by decide⟩ = cA := rfl
        have hs1 : s ⟨1, by decide⟩ = cB := rfl
        have ht0 : t ⟨0, by decide⟩ = b := by dsimp only [t]; rw [qubitConsEquiv_apply]; rfl
        have ht1 : t ⟨1, by decide⟩ = false := by dsimp only [t]; rw [qubitConsEquiv_apply]; rfl
        have hxor : ((cB ^^ cA) = false) ↔ cA = cB := by cases cA <;> cases cB <;> decide
        have hrest : (∀ j : Fin 4, j ≠ ⟨0, by decide⟩ → j ≠ ⟨1, by decide⟩ → s j = t j) ↔
            flA = fl' := by
          constructor
          · intro h
            have h2 : flA.1 = fl'.1 := by
              have := h 2 (by decide) (by decide)
              simpa [s, t, route4, qubitConsEquiv_apply, ancFlagVec] using this
            have h3 : flA.2 = fl'.2 := by
              have := h 3 (by decide) (by decide)
              simpa [s, t, route4, qubitConsEquiv_apply, ancFlagVec] using this
            exact Prod.ext h2 h3
          · intro h j hj0 hj1
            subst h
            fin_cases j
            · exact absurd rfl hj0
            · exact absurd rfl hj1
            · simp [s, t, route4, qubitConsEquiv_apply, ancFlagVec]
            · simp [s, t, route4, qubitConsEquiv_apply, ancFlagVec]
        rw [hs0, hs1, ht0, ht1]
        by_cases hc : cA = cB ∧ flA = fl'
        · have h1 := hxor.mpr hc.1
          have h2 := hrest.mpr hc.2
          rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨h1, h2⟩ hn),
            ite_eq_left_iff.mpr (fun hn => absurd hc hn)]
        · have hnot : ¬ ((cB ^^ cA) = false ∧ ∀ j : Fin 4, j ≠ ⟨0, by decide⟩ →
              j ≠ ⟨1, by decide⟩ → s j = t j) := fun ⟨h1, hr⟩ => hc ⟨hxor.mp h1, hrest.mp hr⟩
          rw [ite_eq_right_iff.mpr (fun hp => absurd hp hnot),
            ite_eq_right_iff.mpr (fun hp => absurd hp hc)]
      change (U * projBit (3 : Fin 4) fl.2 * projBit (2 : Fin 4) fl.1) s t = _
      rw [hproj, hU]
      by_cases h1 : fl' = fl <;> by_cases h2 : cA = cB ∧ flA = fl' <;> simp [h1, h2]
    have hBob :
        ((RandomizedAdaptiveCircuit.deterministic
            (AdaptiveCircuit.nil : AdaptiveCircuit 2 stdGateSet [])).krausOp ((), ())).submatrix
          route2B.symm id ((), flB) (bobFlagVec fl') =
        if flB = fl' then 1 else 0 := by
      rw [Matrix.submatrix_apply, id_eq, det_nil_krausOp, Matrix.one_apply]
      have hiff : route2B.symm ((), flB) = bobFlagVec fl' ↔ flB = fl' := by
        constructor
        · intro h; exact Prod.ext (congrFun h 0) (congrFun h 1)
        · intro h; subst h; funext i; fin_cases i <;> rfl
      simp only [hiff]
    rw [GateBoundedFBB84Protocol.toFBB84Protocol_aliceKraus,
      GateBoundedFBB84Protocol.toFBB84Protocol_bobKraus]
    simp only [kAOf, kB0, ↓reduceDIte, P, boundaryAttackProtocol]
    change ((RandomizedAdaptiveCircuit.deterministic cA_circ).krausOp ((), tOf fl)).submatrix
        route4.symm id ((cA, flA), cB) (qubitConsEquiv 3 (b, ancFlagVec fl')) *
      ((RandomizedAdaptiveCircuit.deterministic
          (AdaptiveCircuit.nil : AdaptiveCircuit 2 stdGateSet [])).krausOp ((), ())).submatrix
        route2B.symm id ((), flB) (bobFlagVec fl') = _
    rw [hAlice, hBob]
    by_cases hc : cA = cB ∧ flA = fl ∧ fl' = fl ∧ flB = fl
    · rcases hc with ⟨h1, h2, h3, h4⟩
      subst h1; subst h2; subst h3; subst h4; simp
    · simp only [hc, ↓reduceIte]
      split_ifs with h1 h2
      · exact absurd ⟨h1.2.1, h1.2.2.trans h1.1, h1.1, h2.trans h1.1⟩ hc
      · simp
      · simp
      · simp
  have hbranch (fl : Bool × Bool) :
      (P.toFBB84Protocol.jointKraus x y (kAOf fl, kB0) *
        (σQ ⊗ₖ P.toFBB84Protocol.resourceState) *
        (P.toFBB84Protocol.jointKraus x y (kAOf fl, kB0))ᴴ) rOut rOut =
      if (cA = cB ∧ flA = fl ∧ flB = fl) then
        ((flagWeight p fl : ℝ) : ℂ) *
          ∑ b₁ : Bool, ∑ b₂ : Bool,
            singleGateMat (flagGateIdx fl.1 fl.2) cA b₁ * σQ b₁ b₂ *
              star (singleGateMat (flagGateIdx fl.1 fl.2) cA b₂)
      else 0 := by
    let K := P.toFBB84Protocol.jointKraus x y (kAOf fl, kB0)
    let termMat (fl' : Bool × Bool) : Matrix (Bool × (P.toFBB84Protocol.ιA × P.toFBB84Protocol.ιB))
        (Bool × (P.toFBB84Protocol.ιA × P.toFBB84Protocol.ιB)) ℂ :=
      ((flagWeight p fl' : ℝ) : ℂ) •
        (σQ ⊗ₖ (Matrix.single (aVec fl', bVec fl') (aVec fl', bVec fl') (1 : ℂ) :
            Matrix (P.toFBB84Protocol.ιA × P.toFBB84Protocol.ιB)
              (P.toFBB84Protocol.ιA × P.toFBB84Protocol.ιB) ℂ))
    have hres : σQ ⊗ₖ P.toFBB84Protocol.resourceState = ∑ fl' : Bool × Bool, termMat fl' := by
      ext ⟨b₁, ab₁⟩ ⟨b₂, ab₂⟩
      let ab1' : (Fin 3 → Bool) × (Fin 2 → Bool) := ab₁
      let ab2' : (Fin 3 → Bool) × (Fin 2 → Bool) := ab₂
      change σQ b₁ b₂ * (∑ fl' : Bool × Bool, ((flagWeight p fl' : ℝ) : ℂ) •
          Matrix.single (ancFlagVec fl', bobFlagVec fl')
            (ancFlagVec fl', bobFlagVec fl') (1 : ℂ)) ab1' ab2' =
        (∑ fl' : Bool × Bool, ((flagWeight p fl' : ℝ) : ℂ) •
          (σQ ⊗ₖ Matrix.single (ancFlagVec fl', bobFlagVec fl')
            (ancFlagVec fl', bobFlagVec fl') (1 : ℂ))) (b₁, ab1') (b₂, ab2')
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun fl' _ => by ring
    change (K * (σQ ⊗ₖ P.toFBB84Protocol.resourceState) * Kᴴ) rOut rOut = _
    rw [hres, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    have hfl'_term (fl' : Bool × Bool) :
        (K * termMat fl' * Kᴴ) rOut rOut =
        ((flagWeight p fl' : ℝ) : ℂ) *
          ∑ b₁ : Bool, ∑ b₂ : Bool,
            K rOut (b₁, (aVec fl', bVec fl')) * σQ b₁ b₂ *
              star (K rOut (b₂, (aVec fl', bVec fl'))) := by
      dsimp only [termMat]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        quad_kronecker_single K σQ rOut (aVec fl', bVec fl')]
    simp_rw [hfl'_term]
    rw [Finset.sum_eq_single fl]
    · simp_rw [show ∀ b, K rOut (b, (aVec fl, bVec fl)) =
          if (cA = cB ∧ flA = fl ∧ fl = fl ∧ flB = fl) then
            singleGateMat (flagGateIdx fl.1 fl.2) cA b else 0 from hK_on_flag fl fl]
      by_cases hc : cA = cB ∧ flA = fl ∧ flB = fl
      · simp [hc]
      · simp [hc]
    · intro fl' _ hfl'
      have hzero (b : Bool) : K rOut (b, (aVec fl', bVec fl')) = 0 :=
        (hK_on_flag fl fl' b).trans (by simp [hfl'])
      simp [hzero]
    · simp
  rw [FBB84Protocol.midState_eq_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  change ∑ kA : P.toFBB84Protocol.κA, ∑ kB : P.toFBB84Protocol.κB,
    (P.toFBB84Protocol.jointKraus x y (kA, kB) *
      (σQ ⊗ₖ P.toFBB84Protocol.resourceState) *
      (P.toFBB84Protocol.jointKraus x y (kA, kB))ᴴ) rOut rOut = _
  rw [Finset.sum_eq_single (kAOf flA)]
  · rw [Finset.sum_eq_single kB0]
    · rw [hbranch flA]
      by_cases hc : cA = cB ∧ flA = flB
      · rcases hc with ⟨h1, h2⟩
        subst h1; subst h2; simp
      · split_ifs with h1
        · exact absurd ⟨h1.1, h1.2.2.symm⟩ hc
        · simp
    · intro kB _ hkB
      rcases kB with ⟨y', ⟨ωB, tB⟩⟩
      have hy' : y' ≠ y := by
        intro hy; subst y'
        have hω : ωB = () := by change Unit at ωB; cases ωB; rfl
        have ht : tB = () := by change Unit at tB; cases tB; rfl
        exact hkB (Sigma.ext rfl (heq_of_eq (Prod.ext hω ht)))
      rw [jointKraus_eq_zero_of_bob_ne P x y y' hy' (kAOf flA) ωB tB]; simp
    · simp
  · intro kA _ hkA
    rcases kA with ⟨x', ⟨ωA, tA⟩⟩
    by_cases hx' : x' = x
    · subst x'
      have hω : ωA = () := by change Unit at ωA; cases ωA; rfl
      have htA : tA ≠ tOf flA := fun ht => hkA (Sigma.ext rfl (heq_of_eq (Prod.ext hω ht)))
      have hωeq : (⟨x, (ωA, tA)⟩ : P.toFBB84Protocol.κA) = ⟨x, ((), tA)⟩ :=
        Sigma.ext rfl (heq_of_eq (Prod.ext hω rfl))
      rw [hωeq]
      let cA_circ : AdaptiveCircuit 4 stdGateSet [.meas, .meas, .gate, .gate] :=
        .meas 2 fun b₁ => .meas 3 fun b₂ =>
          .gate (singleGateChoice (by decide) (flagGateIdx b₁ b₂))
            (.gate (cnotChoice (by decide)) .nil)
      have hcons_iff (tA' : Transcript 4 stdGateSet [.meas, .meas, .gate, .gate]) :
          cA_circ.consistent tA' = true → ∃ fl : Bool × Bool, tA' = tOf fl := by
        intro hcons
        rcases tA' with ⟨⟨w₁, b₁⟩, t1⟩
        dsimp only [cA_circ] at hcons
        rw [AdaptiveCircuit.consistent_meas] at hcons
        rcases t1 with ⟨⟨w₂, b₂⟩, t2⟩
        rw [AdaptiveCircuit.consistent_meas] at hcons
        rcases t2 with ⟨g₁, t3⟩
        rw [AdaptiveCircuit.consistent_gate] at hcons
        rcases t3 with ⟨g₂, u⟩
        rw [AdaptiveCircuit.consistent_gate] at hcons
        have hnil : (AdaptiveCircuit.nil : AdaptiveCircuit 4 stdGateSet []).consistent u = true :=
          AdaptiveCircuit.consistent_nil
        rw [hnil] at hcons
        simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcons
        rcases hcons with ⟨hw₁, hw₂, hg₁, hg₂⟩
        subst hw₁; subst hw₂; subst hg₁; subst hg₂
        exact ⟨(b₁, b₂), rfl⟩
      by_cases hcons : cA_circ.consistent tA = true
      · obtain ⟨fl, hfl⟩ := hcons_iff tA hcons
        have hfl_ne : flA ≠ fl := fun h => htA (hfl.trans (congrArg tOf h.symm))
        have hkA_eq : (⟨x, ((), tA)⟩ : P.toFBB84Protocol.κA) = kAOf fl :=
          Sigma.ext rfl (heq_of_eq (Prod.ext rfl hfl))
        rw [hkA_eq, Finset.sum_eq_single kB0]
        · rw [hbranch fl]
          simp [hfl_ne]
        · intro kB _ hkB
          rcases kB with ⟨y', ⟨ωB, tB⟩⟩
          have hy' : y' ≠ y := by
            intro hy; subst y'
            have hωB : ωB = () := by change Unit at ωB; cases ωB; rfl
            have htB : tB = () := by change Unit at tB; cases tB; rfl
            exact hkB (Sigma.ext rfl (heq_of_eq (Prod.ext hωB htB)))
          rw [jointKraus_eq_zero_of_bob_ne P x y y' hy' (kAOf fl) ωB tB]; simp
        · simp
      · refine Finset.sum_eq_zero fun kB _ => ?_
        have hfalse : cA_circ.consistent tA = false := Bool.eq_false_iff.mpr hcons
        have hzero : P.toFBB84Protocol.jointKraus x y (⟨x, ((), tA)⟩, kB) = 0 := by
          ext ⟨⟨m₀, m₁⟩, ⟨m₀', m₁'⟩⟩ ⟨q, sA, sB⟩
          rw [FBB84Protocol.jointKraus_apply, GateBoundedFBB84Protocol.toFBB84Protocol_aliceKraus]
          simp only [↓reduceDIte, P, boundaryAttackProtocol]
          have hdet : (RandomizedAdaptiveCircuit.deterministic cA_circ).krausOp ((), tA) = 0 :=
            (RandomizedAdaptiveCircuit.deterministic_krausOp cA_circ tA).trans <|
              (AdaptiveCircuit.krausOp_eq_ite_transcriptOp cA_circ tA).trans (by simp [hfalse])
          change ((RandomizedAdaptiveCircuit.deterministic cA_circ).krausOp ((), tA)).submatrix
              route4.symm id (m₀, m₀') (qubitConsEquiv 3 (q, sA)) * _ = 0
          rw [hdet]
          simp
        rw [hzero]
        simp
    · refine Finset.sum_eq_zero fun kB _ => ?_
      rw [jointKraus_eq_zero_of_alice_ne P x x' y hx' ωA tA kB]; simp
  · simp

private theorem boundaryAttackProtocol_outcome_trace {n : ℕ}
    (f : BitString n → BitString n → Bool) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : BitString n) (o : LossyOutcome) (σQ : Matrix Bool Bool ℂ) :
    ((((boundaryAttackProtocol f p hp0 hp1).toFBB84Protocol.alicePOVM x y).effect o ⊗ₖ
      ((boundaryAttackProtocol f p hp0 hp1).toFBB84Protocol.bobPOVM x y).effect o) *
      (boundaryAttackProtocol f p hp0 hp1).toFBB84Protocol.midState x y σQ).trace =
      ∑ c : Bool, ∑ fl : Bool × Bool,
        if flagResp (f x y) fl c = o then
          ((flagWeight p fl : ℝ) : ℂ) *
            ∑ b₁ : Bool, ∑ b₂ : Bool,
              singleGateMat (flagGateIdx fl.1 fl.2) c b₁ * σQ b₁ b₂ *
                star (singleGateMat (flagGateIdx fl.1 fl.2) c b₂)
        else 0 := by
  let P := boundaryAttackProtocol f p hp0 hp1
  let EA := (aliceFlagPOVM (f x y)).effect o
  let EB := (bobFlagPOVM (f x y)).effect o
  let M' : Matrix (((Bool × (Bool × Bool)) × Unit) × (Bool × (Bool × Bool)))
      (((Bool × (Bool × Bool)) × Unit) × (Bool × (Bool × Bool))) ℂ :=
    P.toFBB84Protocol.midState x y σQ
  change ((EA ⊗ₖ EB) * M').trace = _
  have hA (a a' : (Bool × (Bool × Bool)) × Unit) :
      EA a a' = if a = a' ∧ flagResp (f x y) a.1.2 a.1.1 = o then 1 else 0 := by
    dsimp only [EA, aliceFlagPOVM]
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · by_cases h2 : a = a'
      · subst h2
        by_cases h1 : flagResp (f x y) a.1.2 a.1.1 = o <;> simp [h1]
      · by_cases h1 : flagResp (f x y) a.1.2 a.1.1 = o <;> simp [h1, h2]
    · intro q _ hq
      by_cases h1 : flagResp (f x y) q.1.2 q.1.1 = o <;> simp [h1, hq]
    · simp
  have hB (b b' : Bool × (Bool × Bool)) :
      EB b b' = if b = b' ∧ flagResp (f x y) b.2 b.1 = o then 1 else 0 := by
    dsimp only [EB, bobFlagPOVM]
    rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · by_cases h2 : b = b'
      · subst h2
        by_cases h1 : flagResp (f x y) b.2 b.1 = o <;> simp [h1]
      · by_cases h1 : flagResp (f x y) b.2 b.1 = o <;> simp [h1, h2]
    · intro q _ hq
      by_cases h1 : flagResp (f x y) q.2 q.1 = o <;> simp [h1, hq]
    · simp
  have hdiag (a : (Bool × (Bool × Bool)) × Unit) (b : Bool × (Bool × Bool)) :
      ((EA ⊗ₖ EB) * M') (a, b) (a, b) =
      if (flagResp (f x y) a.1.2 a.1.1 = o ∧ flagResp (f x y) b.2 b.1 = o) then
        M' (a, b) (a, b)
      else 0 := by
    rw [Matrix.mul_apply]
    have heff (a' : (Bool × (Bool × Bool)) × Unit) (b' : Bool × (Bool × Bool)) :
        (EA ⊗ₖ EB) (a, b) (a', b') =
        if (a = a' ∧ b = b' ∧ flagResp (f x y) a.1.2 a.1.1 = o ∧ flagResp (f x y) b.2 b.1 = o)
        then 1 else 0 := by
      rw [Matrix.kroneckerMap_apply, hA a a', hB b b']
      by_cases h1 : a = a'
      · subst h1
        by_cases h2 : b = b'
        · subst h2
          by_cases h3 : flagResp (f x y) a.1.2 a.1.1 = o <;>
            by_cases h4 : flagResp (f x y) b.2 b.1 = o <;> simp [h3, h4]
        · simp [h2]
      · simp [h1]
    rw [Finset.sum_eq_single (a, b)]
    · rw [heff a b]
      by_cases h : flagResp (f x y) a.1.2 a.1.1 = o ∧ flagResp (f x y) b.2 b.1 = o <;> simp [h]
    · intro ab' _ hab'
      rcases ab' with ⟨a', b'⟩
      rw [heff a' b']
      have hne : ¬ (a = a' ∧ b = b') := fun ⟨h1, h2⟩ => hab' (Prod.ext h1.symm h2.symm)
      by_cases h1 : a = a'
      · have h2 : b ≠ b' := fun h2 => hne ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    · simp
  have hMdiag (cA cB : Bool) (flA flB : Bool × Bool) :
      M' (((cA, flA), ()), (cB, flB)) (((cA, flA), ()), (cB, flB)) =
      if (cA = cB ∧ flA = flB) then
        ((flagWeight p flA : ℝ) : ℂ) *
          ∑ b₁ : Bool, ∑ b₂ : Bool,
            singleGateMat (flagGateIdx flA.1 flA.2) cA b₁ * σQ b₁ b₂ *
              star (singleGateMat (flagGateIdx flA.1 flA.2) cA b₂)
      else 0 :=
    boundaryAttackProtocol_midState_diag f p hp0 hp1 x y σQ cA cB flA flB
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply]
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]
  have hunit (xA : Bool × (Bool × Bool)) :
      (∑ u : Unit, ∑ b : Bool × (Bool × Bool),
        if flagResp (f x y) (xA, u).1.2 (xA, u).1.1 = o ∧ flagResp (f x y) b.2 b.1 = o then
          M' ((xA, u), b) ((xA, u), b)
        else 0) =
      ∑ b : Bool × (Bool × Bool),
        if flagResp (f x y) xA.2 xA.1 = o ∧ flagResp (f x y) b.2 b.1 = o then
          M' ((xA, ()), b) ((xA, ()), b)
        else 0 := by
    rw [Finset.sum_eq_single ()]
    · intro u _ hu; cases u; exact absurd rfl hu
    · simp
  simp_rw [hunit]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun cA _ => Finset.sum_congr rfl fun flA _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single cA]
  · rw [Finset.sum_eq_single flA]
    · rw [hMdiag cA cA flA flA]
      simp
    · intro flB _ hflB
      rw [hMdiag cA cA flA flB]
      simp [Ne.symm hflB]
    · simp
  · intro cB _ hcB
    refine Finset.sum_eq_zero fun flB _ => ?_
    rw [hMdiag cA cB flA flB]
    simp [Ne.symm hcB]
  · simp

/-- **Optimal security region (`O(1)`-gate boundary attack)** (`main.tex:1084–1099`):
for every `n`, every Boolean function `f : {0, 1}^n × {0, 1}^n → {0, 1}`, every input distribution
`μ`, and every `p ∈ [0, 1]`, there exists a gate-bounded `f`-BB84 protocol using constant
resources (`qA = 4`, `qB = 2`, `C_G = 2`, `C_M = 2`, zero entanglement) that achieves
`L = (1 - p) / 2` and `E = p sin²(π/8)` on ideal BB84 inputs, saturating `E / s + 2 L = 1`. -/
theorem exists_constant_gate_boundary_attack {n : ℕ}
    (f : BitString n → BitString n → Bool) (μ : PMF (BitString n × BitString n))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ P : GateBoundedFBB84Protocol f,
      P.qA = 4 ∧ P.qB = 2 ∧ P.totalGates = 2 ∧ P.totalMeas = 2 ∧
      P.toFBB84Protocol.correctProb idealBB84Inputs μ = p * bb84CosSq + (1 - p) / 2 ∧
      P.toFBB84Protocol.lossProb idealBB84Inputs μ = (1 - p) / 2 ∧
      P.toFBB84Protocol.errorProb idealBB84Inputs μ = p * bb84SinSq ∧
      P.toFBB84Protocol.errorProb idealBB84Inputs μ / bb84SinSq +
        2 * P.toFBB84Protocol.lossProb idealBB84Inputs μ = 1 := by
  let P := boundaryAttackProtocol f p hp0 hp1
  have hμ : ∑ xy : BitString n × BitString n, (μ xy).toReal = 1 := by
    have hsum : ∑ xy : BitString n × BitString n, μ xy = 1 := by
      simpa only [tsum_fintype] using μ.tsum_coe
    have hne : ∀ xy ∈ (Finset.univ : Finset (BitString n × BitString n)), μ xy ≠ ⊤ :=
      fun xy _ => μ.apply_ne_top xy
    rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]
  have hC_on (x y : BitString n) (z : Bool) :
      P.toFBB84Protocol.correctProbOn x y z (bb84Proj (f x y) z) =
        p * bb84CosSq + (1 - p) / 2 := by
    rw [FBB84Protocol.correctProbOn_eq_trace,
      boundaryAttackProtocol_outcome_trace f p hp0 hp1 x y (.bit z) (bb84Proj (f x y) z),
      Complex.re_sum, Finset.sum_eq_single z]
    · have hre (r : ℝ) (w : ℂ) : ((r : ℂ) * w).re = r * w.re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hflC (a b : Bool) :
          (if flagResp (f x y) (a, b) z = .bit z then
              ((flagWeight p (a, b) : ℝ) : ℂ) *
                ∑ b₁ : Bool, ∑ b₂ : Bool,
                  singleGateMat (flagGateIdx a b) z b₁ * bb84Proj (f x y) z b₁ b₂ *
                    star (singleGateMat (flagGateIdx a b) z b₂)
            else 0).re =
          if a = false ∧ b = false then p * bb84CosSq
          else if a = true ∧ b = f x y then (1 - p) / 2
          else 0 := by
        cases a <;> cases b
        · simp only [flagResp, flagWeight, flagGateIdx, ↓reduceIte, hre,
            singleGateMat_two_born_bb84, and_self]
        · simp [flagResp]
        · cases hf : f x y
          · simp only [flagResp, flagWeight, flagGateIdx, ↓reduceIte, hre,
              singleGateMat_zero_born_bb84, mul_one, Bool.true_eq_false, false_and, and_self]
          · simp [flagResp]
        · cases hf : f x y
          · simp [flagResp]
          · simp only [flagResp, flagWeight, flagGateIdx, ↓reduceIte, hre,
              singleGateMat_one_born_bb84, mul_one, Bool.true_eq_false, and_self]
      rw [Fintype.sum_prod_type, Complex.re_sum]
      have hinner (a : Bool) :
          (∑ b : Bool,
            if flagResp (f x y) (a, b) z = .bit z then
              ((flagWeight p (a, b) : ℝ) : ℂ) *
                ∑ b₁ : Bool, ∑ b₂ : Bool,
                  singleGateMat (flagGateIdx a b) z b₁ * bb84Proj (f x y) z b₁ b₂ *
                    star (singleGateMat (flagGateIdx a b) z b₂)
            else 0).re =
          ∑ b : Bool,
            if a = false ∧ b = false then p * bb84CosSq
            else if a = true ∧ b = f x y then (1 - p) / 2
            else 0 := by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun b _ => hflC a b
      simp_rw [hinner]
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      cases f x y <;> simp <;> ring
    · intro c _ hc
      have hzero (fl : Bool × Bool) : flagResp (f x y) fl c ≠ .bit z := by
        rcases fl with ⟨a, b⟩
        cases a <;> cases b <;> dsimp [flagResp]
        · intro h; injection h with h'; exact hc h'
        · intro h; cases h
        · split_ifs
          · intro h; injection h with h'; exact hc h'
          · intro h; cases h
        · split_ifs
          · intro h; injection h with h'; exact hc h'
          · intro h; cases h
      simp [hzero]
    · simp
  have hL_on (x y : BitString n) (z : Bool) :
      P.toFBB84Protocol.lossProbOn x y (bb84Proj (f x y) z) = (1 - p) / 2 := by
    rw [FBB84Protocol.lossProbOn_eq_trace,
      boundaryAttackProtocol_outcome_trace f p hp0 hp1 x y .loss (bb84Proj (f x y) z)]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hfl_eval (a b : Bool) :
        (∑ c : Bool,
          if flagResp (f x y) (a, b) c = .loss then
            ((flagWeight p (a, b) : ℝ) : ℂ) *
              ∑ b₁ : Bool, ∑ b₂ : Bool,
                singleGateMat (flagGateIdx a b) c b₁ * bb84Proj (f x y) z b₁ b₂ *
                  star (singleGateMat (flagGateIdx a b) c b₂)
          else 0).re =
        if a = true ∧ b ≠ f x y then (1 - p) / 2 else 0 := by
      have hre (r : ℝ) (w : ℂ) : ((r : ℂ) * w).re = r * w.re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      cases a <;> cases b
      · simp [flagResp]
      · simp [flagResp, flagWeight]
      · cases hf : f x y
        · simp [flagResp]
        · simp only [flagResp, flagWeight, Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum,
            hre, singleGateMat_sum_born_eq_one (flagGateIdx true false)
              (bb84Proj_isDensityMatrix true z), mul_one]
          simp
      · cases hf : f x y
        · simp only [flagResp, flagWeight, Bool.true_eq_false, ↓reduceIte, ← Finset.mul_sum,
            hre, singleGateMat_sum_born_eq_one (flagGateIdx true true)
              (bb84Proj_isDensityMatrix false z), mul_one]
          simp
        · simp [flagResp]
    rw [Complex.re_sum]
    have hinner (a : Bool) :
        (∑ b : Bool, ∑ c : Bool,
          if flagResp (f x y) (a, b) c = .loss then
            ((flagWeight p (a, b) : ℝ) : ℂ) *
              ∑ b₁ : Bool, ∑ b₂ : Bool,
                singleGateMat (flagGateIdx a b) c b₁ * bb84Proj (f x y) z b₁ b₂ *
                  star (singleGateMat (flagGateIdx a b) c b₂)
          else 0).re =
        ∑ b : Bool, if a = true ∧ b ≠ f x y then (1 - p) / 2 else 0 := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun b _ => hfl_eval a b
    simp_rw [hinner]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    cases f x y <;> simp
  have hC : P.toFBB84Protocol.correctProb idealBB84Inputs μ = p * bb84CosSq + (1 - p) / 2 := by
    rw [FBB84Protocol.correctProb_eq_sum]
    have hpt (xy : BitString n × BitString n) :
        P.toFBB84Protocol.correctProbAt idealBB84Inputs xy.1 xy.2 =
          p * bb84CosSq + (1 - p) / 2 := by
      rw [FBB84Protocol.correctProbAt_eq_avg, idealBB84Inputs_state, idealBB84Inputs_state,
        hC_on, hC_on]
      ring
    simp_rw [hpt, ← Finset.sum_mul, hμ, one_mul]
  have hL : P.toFBB84Protocol.lossProb idealBB84Inputs μ = (1 - p) / 2 := by
    rw [FBB84Protocol.lossProb_eq_sum]
    have hpt (xy : BitString n × BitString n) :
        P.toFBB84Protocol.lossProbAt idealBB84Inputs xy.1 xy.2 = (1 - p) / 2 := by
      rw [FBB84Protocol.lossProbAt_eq_avg, idealBB84Inputs_state, idealBB84Inputs_state,
        hL_on, hL_on]
      ring
    simp_rw [hpt, ← Finset.sum_mul, hμ, one_mul]
  have hE : P.toFBB84Protocol.errorProb idealBB84Inputs μ = p * bb84SinSq := by
    have hcons := P.toFBB84Protocol.errorProb_add_correct_add_loss idealBB84Inputs μ
    have hcs := bb84CosSq_eq_one_sub_bb84SinSq
    nlinarith
  have hsat : P.toFBB84Protocol.errorProb idealBB84Inputs μ / bb84SinSq +
      2 * P.toFBB84Protocol.lossProb idealBB84Inputs μ = 1 := by
    rw [hE, hL]
    have hs : bb84SinSq ≠ 0 := bb84SinSq_pos.ne'
    field_simp [hs]
    ring
  refine ⟨P, by rw [GateBoundedFBB84Protocol.qA_eq]; rfl, rfl,
    by rw [GateBoundedFBB84Protocol.totalGates_eq]; rfl,
    by rw [GateBoundedFBB84Protocol.totalMeas_eq]; rfl, hC, hL, hE, hsat⟩

end Papers.arxiv_2608_16495
