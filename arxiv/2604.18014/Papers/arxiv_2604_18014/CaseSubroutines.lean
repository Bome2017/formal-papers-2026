module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Feng, Yongzhen Xu, Lvzhou Li, Gongde
   Guo, Song Lin, "Exponential quantum space advantage for Shannon entropy estimation in data
   streams", arXiv:2604.18014, https://arxiv.org/abs/2604.18014. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18014.AmplitudeEstimation
public import Papers.arxiv_2604_18014.Defs
public import Papers.arxiv_2604_18014.EntropyEstimator
public import Papers.arxiv_2604_18014.ExpectationQuery
public import Papers.arxiv_2604_18014.QuantumOracle
public import Papers.arxiv_2604_18014.StreamingQAE
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 1 and Case 2 Streaming QAE Subroutines for Algorithm 2 (`arXiv:2604.18014`)

This module constructs and verifies the single-shot streaming QAE circuits used in Stage 2 of
Algorithm 2 (`arXiv:2604.18014`, Supplemental Note 3):

- **Case 1 (`case1SingleShotAlg`, `2 * m_x ≤ m`)**: compiles the 2-pass oracle `O` and `O†` into
  a `(4 * M - 2)`-pass `QuantumStreamAlg` whose output distribution equals `qaeSingleShotPMF` for
  the uniform position distribution (`case1SingleShotAlg_outputPMF_eq`).
- **Case 2 (`case2SingleShotAlg`, `m < 2 * m_x < 2 * m`)**: compiles QIPC + Oracle `O` (3 passes)
  and `O†` + left-to-right `QIPC†` (3 passes) into a `(6 * M - 3)`-pass `QuantumStreamAlg` whose
  output distribution equals `qaeSingleShotPMF` for the uniform distribution over non-majority
  positions (`case2SingleShotAlg_outputPMF_eq`).
-/

public section

namespace Papers.arxiv_2604_18014

open Finset Real Complex

private theorem runPassPrefix_lift_with_init {α ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (U : QuantumStreamUnitary α κ) (V : QuantumStreamUnitary α ι)
    (L : (EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι) →
      (EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ))
    (hLid : L LinearIsometry.id = LinearIsometry.id)
    (hLcomp : ∀ X Y, (L X).comp (L Y) = L (X.comp Y))
    (pU : Fin U.passes) (pV : Fin V.passes)
    (P : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (A_U : Fin U.streamLen → α) (A_V : Fin V.streamLen → α)
    (h0 : ∀ (hkU : 0 < U.streamLen) (hkV : 0 < V.streamLen),
      U.stepUnitary pU ⟨0, hkU⟩ (A_U ⟨0, hkU⟩) =
        (L (V.stepUnitary pV ⟨0, hkV⟩ (A_V ⟨0, hkV⟩))).comp P)
    (hsucc : ∀ (k : ℕ) (_hk0 : k ≠ 0) (hkU : k < U.streamLen) (hkV : k < V.streamLen),
      U.stepUnitary pU ⟨k, hkU⟩ (A_U ⟨k, hkU⟩) =
        L (V.stepUnitary pV ⟨k, hkV⟩ (A_V ⟨k, hkV⟩))) :
    ∀ (k : ℕ) (hkU : k ≤ U.streamLen) (hkV : k ≤ V.streamLen),
      U.runPassPrefix pU A_U k hkU =
        (L (V.runPassPrefix pV A_V k hkV)).comp (if 0 < k then P else LinearIsometry.id) := by
  intro k hkU hkV
  induction k with
  | zero =>
    rw [U.runPassPrefix_zero, V.runPassPrefix_zero]
    simp only [lt_irrefl, ↓reduceIte, hLid, LinearIsometry.comp_id]
  | succ k ih =>
    rw [U.runPassPrefix_succ, V.runPassPrefix_succ,
      ih (Nat.le_of_succ_le hkU) (Nat.le_of_succ_le hkV)]
    by_cases hk0 : k = 0
    · subst hk0
      rw [V.runPassPrefix_zero, h0 hkU hkV]
      simp only [lt_irrefl, Nat.zero_lt_succ, ↓reduceIte, hLid, LinearIsometry.comp_id]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [hsucc k hk0 hkU hkV]
      simp only [hkpos, Nat.zero_lt_succ, ↓reduceIte, ← LinearIsometry.comp_assoc, hLcomp]

/-! ### Case 1 (`2 * m_x ≤ m`): 2-Pass Preparation & `(4 * M - 2)`-Pass Streaming QAE -/

/-- Workspace basis for Case 1: `OracleBasis m n × Bool`. -/
abbrev Case1Basis (m n : ℕ) := (Fin m × Fin n × Fin (m + 1)) × Bool

/-- Distinguished zero basis state of `Case1Basis m n`. -/
def case1Zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : Case1Basis m n :=
  ((⟨0, hm⟩, ⟨0, hn⟩, 0), false)

/-- Uniform superposition `(1 / √m) ∑_q |q, 0, 0, false⟩` in `Case1Basis m n`. -/
noncomputable def case1UniformVec {m n : ℕ} (_hm : 0 < m) (hn : 0 < n) :
    EuclideanSpace ℂ (Case1Basis m n) :=
  ∑ q : Fin m, ((Real.sqrt (1 / (m : ℝ)) : ℝ) : ℂ) •
    Cslib.Quantum.ket ((q, ⟨0, hn⟩, (0 : Fin (m + 1))), false)

theorem norm_case1UniformVec {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ‖case1UniformVec hm hn‖ = 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq : ‖case1UniformVec hm hn‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hcoord : ∀ (w : Fin m × Fin n × Fin (m + 1)) (b : Bool),
        (case1UniformVec hm hn).ofLp (w, b) =
          if w = (w.1, ⟨0, hn⟩, 0) ∧ b = false then ((Real.sqrt (1 / (m : ℝ)) : ℝ) : ℂ) else 0 := by
      intro w b
      unfold case1UniformVec
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
      by_cases hwb : w = (w.1, ⟨0, hn⟩, 0) ∧ b = false
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hwb), Finset.sum_eq_single w.1]
        · rw [← hwb.1, hwb.2]; simp
        · intro q _ hq
          have hne : (w, b) ≠ ((q, ⟨0, hn⟩, 0), false) := fun h => hq (by
            have := congrArg (fun t => t.1.1) h
            exact this.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hwb)]
        refine Finset.sum_eq_zero fun q _ => ?_
        have hne : (w, b) ≠ ((q, ⟨0, hn⟩, 0), false) := by
          intro h
          have hq : w.1 = q := congrArg (fun t => t.1.1) h
          subst hq
          exact hwb ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        simp [hne]
    simp_rw [Fintype.sum_bool, hcoord]
    rw [Fintype.sum_prod_type]
    have hq_sum : ∀ q : Fin m,
        ∑ x : Fin n × Fin (m + 1),
          (‖if (q, x) = (q, ⟨0, hn⟩, 0) ∧ true = false then
              ((Real.sqrt (1 / (m : ℝ)) : ℝ) : ℂ) else 0‖ ^ 2 +
            ‖if (q, x) = (q, ⟨0, hn⟩, 0) ∧ True then
              ((Real.sqrt (1 / (m : ℝ)) : ℝ) : ℂ) else 0‖ ^ 2) = 1 / (m : ℝ) := by
      intro q
      rw [Finset.sum_eq_single (⟨0, hn⟩, (0 : Fin (m + 1)))]
      · simp only [Bool.true_eq_false, and_false, ↓reduceIte, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, and_true, zero_add,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact Real.sq_sqrt (by positivity)
      · intro x _ hx
        have hne : (q, x) ≠ (q, ⟨0, hn⟩, 0) := fun h => hx (congrArg Prod.snd h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only
    refine (Finset.sum_congr rfl fun q _ => hq_sum q).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hm_pos.ne'
  nlinarith [norm_nonneg (case1UniformVec hm hn)]

/-- Lift a permutation on `OracleBasis m n` to `Case1Basis m n` acting trivially on `Bool`. -/
def liftOracleToCase1 {m n : ℕ} (σ : Equiv.Perm (OracleBasis m n)) :
    Equiv.Perm (Case1Basis m n) where
  toFun p := (σ p.1, p.2)
  invFun p := (σ.symm p.1, p.2)
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv := fun ⟨_, _⟩ => by simp

/-- Lift a unitary on `ι` to act on the first coordinate of `ι × Bool`. -/
noncomputable def liftBool {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (ι × Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool) where
  toLinearMap :=
    { toFun := fun ψ => (WithLp.toLp 2 fun p : ι × Bool =>
        (U (WithLp.toLp 2 fun x => ψ.ofLp (x, p.2))).ofLp p.1 : EuclideanSpace ℂ (ι × Bool))
      map_add' := fun u v => by
        ext ⟨x, b⟩
        simp only [WithLp.ofLp_add, Pi.add_apply]
        have hadd : (WithLp.toLp 2 fun y => u.ofLp (y, b) + v.ofLp (y, b) : EuclideanSpace ℂ ι) =
            (WithLp.toLp 2 fun y => u.ofLp (y, b)) + (WithLp.toLp 2 fun y => v.ofLp (y, b)) := rfl
        change (U (WithLp.toLp 2 fun y => u.ofLp (y, b) + v.ofLp (y, b))).ofLp x = _
        rw [hadd, map_add, WithLp.ofLp_add, Pi.add_apply]
      map_smul' := fun c v => by
        ext ⟨x, b⟩
        simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
        have hsm : (WithLp.toLp 2 fun y => c • v.ofLp (y, b) : EuclideanSpace ℂ ι) =
            c • (WithLp.toLp 2 fun y => v.ofLp (y, b)) := rfl
        change (U (WithLp.toLp 2 fun y => c • v.ofLp (y, b))).ofLp x = _
        rw [hsm, map_smul, WithLp.ofLp_smul, Pi.smul_apply] }
  norm_map' := fun ψ => by
    let out : EuclideanSpace ℂ (ι × Bool) := WithLp.toLp 2 fun p =>
      (U (WithLp.toLp 2 fun x => ψ.ofLp (x, p.2))).ofLp p.1
    change ‖out‖ = ‖ψ‖
    have hsq : ‖out‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_comm (s := (Finset.univ : Finset ι))]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 : ∑ x : ι, ‖(U (WithLp.toLp 2 fun y => ψ.ofLp (y, b))).ofLp x‖ ^ 2 =
          ‖U (WithLp.toLp 2 fun y => ψ.ofLp (y, b))‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq _).symm
      rw [show (∑ x : ι, ‖out.ofLp (x, b)‖ ^ 2) =
          ∑ x : ι, ‖(U (WithLp.toLp 2 fun y => ψ.ofLp (y, b))).ofLp x‖ ^ 2 from rfl,
        h1, U.norm_map, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg ψ, norm_nonneg out]

private theorem liftBool_comp {ι : Type*} [Fintype ι]
    (U V : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    (liftBool U).comp (liftBool V) = liftBool (U.comp V) := by
  ext ψ ⟨x, b⟩
  rfl

private theorem liftBool_id {ι : Type*} [Fintype ι] :
    liftBool (LinearIsometry.id : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι) =
      LinearIsometry.id := by
  ext ψ ⟨x, b⟩
  rfl

private theorem oracleStreamCore_run_eq_comp {m n : ℕ} (hn : 0 < n) (dir : Bool)
    (A : Fin m → Fin n) :
    let V := oracleStreamCore m n hn dir
    let A_V : Fin V.streamLen → Fin n := A
    V.run A_V =
      (V.runPassPrefix ⟨1, show 1 < V.passes from Nat.one_lt_two⟩ A_V V.streamLen le_rfl).comp
        (V.runPassPrefix ⟨0, show 0 < V.passes from Nat.zero_lt_two⟩ A_V V.streamLen le_rfl) := by
  intro V A_V
  rw [V.run_eq_runPassesPrefix]
  change V.runPassesPrefix A_V 2 (show 2 ≤ V.passes from le_rfl) = _
  rw [V.runPassesPrefix_succ A_V 1 (show 1 + 1 ≤ V.passes from le_rfl),
    V.runPassesPrefix_succ A_V 0 (show 0 + 1 ≤ V.passes from (by decide : 0 + 1 ≤ 2)),
    V.runPassesPrefix_zero, LinearIsometry.comp_id]
  change (V.runPass ⟨1, show 1 < V.passes from Nat.one_lt_two⟩ A_V).comp
    (V.runPass ⟨0, show 0 < V.passes from Nat.zero_lt_two⟩ A_V) = _
  rw [V.runPass_eq_postPass_comp, V.runPass_eq_postPass_comp]
  have hp0 : V.postPass ⟨0, show 0 < V.passes from Nat.zero_lt_two⟩ = LinearIsometry.id := rfl
  have hp1 : V.postPass ⟨1, show 1 < V.passes from Nat.one_lt_two⟩ = LinearIsometry.id := rfl
  rw [hp0, hp1, LinearIsometry.id_comp, LinearIsometry.id_comp]

private theorem lift_oracleStreamCore_run {m n : ℕ} {κ : Type*} [Fintype κ]
    (L : (EuclideanSpace ℂ (OracleBasis m n) →ₗᵢ[ℂ] EuclideanSpace ℂ (OracleBasis m n)) →
      (EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ))
    (hL : ∀ U V, (L U).comp (L V) = L (U.comp V))
    (hn : 0 < n) (dir : Bool) (A : Fin m → Fin n) :
    let V := oracleStreamCore m n hn dir
    let A_V : Fin V.streamLen → Fin n := A
    L (V.run A_V) =
      (L (V.runPassPrefix ⟨1, show 1 < V.passes from Nat.one_lt_two⟩ A_V V.streamLen le_rfl)).comp
        (L (V.runPassPrefix ⟨0, show 0 < V.passes from Nat.zero_lt_two⟩
          A_V V.streamLen le_rfl)) := by
  intro V A_V
  rw [hL, oracleStreamCore_run_eq_comp hn dir A]

/-- Controlled rotation unitary for Case 1 (`y(r) = rescaleToUnit (log₂ e) (log₂ m) (X(m, r))`). -/
noncomputable def case1Rot (m n : ℕ) :
    EuclideanSpace ℂ (Case1Basis m n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Case1Basis m n) :=
  liftControlledRotation (m := m) (ιAnc := Fin n) (ιVal := Fin (m + 1))
    (fun r => rescaleToUnit entShiftA (entBoundB m) (suffixEstimator m r.val))
    (fun _ => rescaleToUnit_nonneg _ _ _) (fun _ => rescaleToUnit_le_one _ _ _)

/-- Exact inverse of `case1Rot m n`. -/
noncomputable def case1RotInv (m n : ℕ) :
    EuclideanSpace ℂ (Case1Basis m n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Case1Basis m n) :=
  liftControlledRotationInv (m := m) (ιAnc := Fin n) (ιVal := Fin (m + 1))
    (fun r => rescaleToUnit entShiftA (entBoundB m) (suffixEstimator m r.val))
    (fun _ => rescaleToUnit_nonneg _ _ _) (fun _ => rescaleToUnit_le_one _ _ _)

/-- **Case 1 state-preparation unitary `W₁`** (2 left-to-right passes):
prepares `|0⟩ ↦ |Φ^(0)⟩`, runs 2-pass Oracle `O`, and applies `case1Rot`. -/
@[expose] noncomputable def case1PrepUnitary (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    QuantumStreamUnitary (Fin n) (Case1Basis m n) where
  passes := 2
  streamLen := m
  qubits := oracleQubits m n + 1
  card_le_two_pow := by
    rw [Fintype.card_prod, Fintype.card_bool, pow_succ]
    exact Nat.mul_le_mul_right 2 (card_oracleBasis_le m n)
  stepUnitary p j x :=
    let step := liftBool ((oracleStreamUnitary m n hn).stepUnitary p j x)
    if p.val = 0 ∧ j.val = 0 then
      step.comp (statePrepUnitary (case1Zero hm hn) (case1UniformVec hm hn)
        (norm_case1UniformVec hm hn))
    else step
  postPass p := if p.val = 0 then LinearIsometry.id else case1Rot m n

/-- **Case 1 inverse preparation unitary `W₁†`** (2 left-to-right passes):
applies `case1RotInv`, runs 2-pass adjoint Oracle `O†`, and uncomputes `statePrepUnitaryInv`. -/
@[expose] noncomputable def case1PrepInvUnitary (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    QuantumStreamUnitary (Fin n) (Case1Basis m n) where
  passes := 2
  streamLen := m
  qubits := oracleQubits m n + 1
  card_le_two_pow := by
    rw [Fintype.card_prod, Fintype.card_bool, pow_succ]
    exact Nat.mul_le_mul_right 2 (card_oracleBasis_le m n)
  stepUnitary p j x :=
    let step := liftBool ((oracleStreamAdjointUnitary m n hn).stepUnitary p j x)
    if p.val = 0 ∧ j.val = 0 then
      step.comp (case1RotInv m n)
    else step
  postPass p :=
    if p.val = 0 then LinearIsometry.id
    else statePrepUnitaryInv (case1Zero hm hn) (case1UniformVec hm hn) (norm_case1UniformVec hm hn)

private theorem case1PrepUnitary_run_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Fin m → Fin n) :
    (case1PrepUnitary m n hm hn).run A =
      (case1Rot m n).comp
        ((liftBool ((oracleStreamUnitary m n hn).run A)).comp
          (statePrepUnitary (case1Zero hm hn) (case1UniformVec hm hn)
            (norm_case1UniformVec hm hn))) := by
  let U := case1PrepUnitary m n hm hn
  let V := oracleStreamUnitary m n hn
  let A_U : Fin U.streamLen → Fin n := A
  let A_V : Fin V.streamLen → Fin n := A
  let p0 : Fin U.passes := ⟨0, show 0 < U.passes from Nat.zero_lt_two⟩
  let p1 : Fin U.passes := ⟨1, show 1 < U.passes from Nat.one_lt_two⟩
  let q0 : Fin V.passes := ⟨0, show 0 < V.passes from Nat.zero_lt_two⟩
  let q1 : Fin V.passes := ⟨1, show 1 < V.passes from Nat.one_lt_two⟩
  let P := statePrepUnitary (case1Zero hm hn) (case1UniformVec hm hn) (norm_case1UniformVec hm hn)
  have hp0 := runPassPrefix_lift_with_init U V liftBool liftBool_id liftBool_comp p0 q0 P A_U A_V
    (fun hkU hkV => by
      change (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then
        (liftBool (V.stepUnitary q0 ⟨0, hkV⟩ (A_V ⟨0, hkV⟩))).comp P else
        liftBool (V.stepUnitary q0 ⟨0, hkV⟩ (A_V ⟨0, hkV⟩))) = _
      simp only [and_self, ↓reduceIte])
    (fun k hk0 hkU hkV => by
      change (if (0 : ℕ) = 0 ∧ k = 0 then _ else
        liftBool (V.stepUnitary q0 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩))) = _
      simp only [hk0, and_false, ↓reduceIte])
  have hp1 : ∀ (k : ℕ) (hkU : k ≤ U.streamLen) (hkV : k ≤ V.streamLen),
      U.runPassPrefix p1 A_U k hkU = liftBool (V.runPassPrefix q1 A_V k hkV) := by
    intro k hkU hkV
    induction k with
    | zero =>
      rw [U.runPassPrefix_zero, V.runPassPrefix_zero]
      exact liftBool_id.symm
    | succ k ih =>
      rw [U.runPassPrefix_succ, V.runPassPrefix_succ,
        ih (Nat.le_of_succ_le hkU) (Nat.le_of_succ_le hkV)]
      have hstep : U.stepUnitary p1 ⟨k, hkU⟩ (A_U ⟨k, hkU⟩) =
          liftBool (V.stepUnitary q1 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩)) := by
        change (if (1 : ℕ) = 0 ∧ k = 0 then
          (liftBool (V.stepUnitary q1 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩))).comp P else
          liftBool (V.stepUnitary q1 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩))) = _
        simp only [one_ne_zero, false_and, ↓reduceIte]
      rw [hstep, liftBool_comp]
  have hrun : U.run A_U = (U.runPass p1 A_U).comp (U.runPass p0 A_U) := by
    rw [U.run_eq_runPassesPrefix]
    change U.runPassesPrefix A_U 2 (show 2 ≤ U.passes from le_rfl) = _
    rw [U.runPassesPrefix_succ A_U 1 (show 1 + 1 ≤ U.passes from le_rfl),
      U.runPassesPrefix_succ A_U 0 (show 0 + 1 ≤ U.passes from (by decide : 0 + 1 ≤ 2)),
      U.runPassesPrefix_zero, LinearIsometry.comp_id]
  change U.run A_U = (case1Rot m n).comp ((liftBool (V.run A_V)).comp P)
  rw [hrun, U.runPass_eq_postPass_comp, U.runPass_eq_postPass_comp,
    hp0 U.streamLen le_rfl le_rfl, hp1 U.streamLen le_rfl le_rfl]
  have hpost0 : U.postPass p0 = LinearIsometry.id := rfl
  have hpost1 : U.postPass p1 = case1Rot m n := rfl
  have hUpos : 0 < U.streamLen := hm
  rw [hpost0, hpost1]
  simp only [hUpos, ↓reduceIte, LinearIsometry.id_comp]
  rw [show liftBool (V.run A_V) = _ from lift_oracleStreamCore_run liftBool liftBool_comp hn true A]
  simp only [LinearIsometry.comp_assoc]
  rfl

private theorem case1PrepInvUnitary_run_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n) :
    (case1PrepInvUnitary m n hm hn).run A =
      (statePrepUnitaryInv (case1Zero hm hn) (case1UniformVec hm hn)
        (norm_case1UniformVec hm hn)).comp
        ((liftBool ((oracleStreamAdjointUnitary m n hn).run A)).comp (case1RotInv m n)) := by
  let U := case1PrepInvUnitary m n hm hn
  let V := oracleStreamAdjointUnitary m n hn
  let A_U : Fin U.streamLen → Fin n := A
  let A_V : Fin V.streamLen → Fin n := A
  let p0 : Fin U.passes := ⟨0, show 0 < U.passes from Nat.zero_lt_two⟩
  let p1 : Fin U.passes := ⟨1, show 1 < U.passes from Nat.one_lt_two⟩
  let q0 : Fin V.passes := ⟨0, show 0 < V.passes from Nat.zero_lt_two⟩
  let q1 : Fin V.passes := ⟨1, show 1 < V.passes from Nat.one_lt_two⟩
  have hp0 := runPassPrefix_lift_with_init U V liftBool liftBool_id liftBool_comp p0 q0
    (case1RotInv m n) A_U A_V
    (fun hkU hkV => by
      change (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then
        (liftBool (V.stepUnitary q0 ⟨0, hkV⟩ (A_V ⟨0, hkV⟩))).comp (case1RotInv m n)
        else liftBool (V.stepUnitary q0 ⟨0, hkV⟩ (A_V ⟨0, hkV⟩))) = _
      simp only [and_self, ↓reduceIte])
    (fun k hk0 hkU hkV => by
      change (if (0 : ℕ) = 0 ∧ k = 0 then _ else
        liftBool (V.stepUnitary q0 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩))) = _
      simp only [hk0, and_false, ↓reduceIte])
  have hp1 : ∀ (k : ℕ) (hkU : k ≤ U.streamLen) (hkV : k ≤ V.streamLen),
      U.runPassPrefix p1 A_U k hkU = liftBool (V.runPassPrefix q1 A_V k hkV) := by
    intro k hkU hkV
    induction k with
    | zero =>
      rw [U.runPassPrefix_zero, V.runPassPrefix_zero]
      exact liftBool_id.symm
    | succ k ih =>
      rw [U.runPassPrefix_succ, V.runPassPrefix_succ,
        ih (Nat.le_of_succ_le hkU) (Nat.le_of_succ_le hkV)]
      have hstep : U.stepUnitary p1 ⟨k, hkU⟩ (A_U ⟨k, hkU⟩) =
          liftBool (V.stepUnitary q1 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩)) := by
        change (if (1 : ℕ) = 0 ∧ k = 0 then
          (liftBool (V.stepUnitary q1 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩))).comp (case1RotInv m n) else
          liftBool (V.stepUnitary q1 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩))) = _
        simp only [one_ne_zero, false_and, ↓reduceIte]
      rw [hstep, liftBool_comp]
  have hrun : U.run A_U = (U.runPass p1 A_U).comp (U.runPass p0 A_U) := by
    rw [U.run_eq_runPassesPrefix]
    change U.runPassesPrefix A_U 2 (show 2 ≤ U.passes from le_rfl) = _
    rw [U.runPassesPrefix_succ A_U 1 (show 1 + 1 ≤ U.passes from le_rfl),
      U.runPassesPrefix_succ A_U 0 (show 0 + 1 ≤ U.passes from (by decide : 0 + 1 ≤ 2)),
      U.runPassesPrefix_zero, LinearIsometry.comp_id]
  change U.run A_U =
    (statePrepUnitaryInv (case1Zero hm hn) (case1UniformVec hm hn)
      (norm_case1UniformVec hm hn)).comp ((liftBool (V.run A_V)).comp (case1RotInv m n))
  rw [hrun, U.runPass_eq_postPass_comp, U.runPass_eq_postPass_comp,
    hp0 U.streamLen le_rfl le_rfl, hp1 U.streamLen le_rfl le_rfl]
  have hpost0 : U.postPass p0 = LinearIsometry.id := rfl
  have hpost1 : U.postPass p1 =
      statePrepUnitaryInv (case1Zero hm hn) (case1UniformVec hm hn)
        (norm_case1UniformVec hm hn) := rfl
  have hUpos : 0 < U.streamLen := hm
  rw [hpost0, hpost1]
  simp only [hUpos, ↓reduceIte, LinearIsometry.id_comp]
  rw [show liftBool (V.run A_V) = _ from
    lift_oracleStreamCore_run liftBool liftBool_comp hn false A]
  simp only [LinearIsometry.comp_assoc]
  rfl

/-- **Case 1 single-shot streaming QAE algorithm**: `(4 * M - 2)` passes over the stream,
`qaePrecisionExp (log₂ e) (log₂ m) 1 ε + oracleQubits m n + 1` qubits. -/
@[expose] noncomputable def case1SingleShotAlg (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (ε : ℝ) :
    QuantumStreamAlg (Fin n)
      (ZMod (qaeGridSize entShiftA (entBoundB m) 1 ε) × Case1Basis m n) ℝ :=
  qaeStreamAlg (qaeGridSize entShiftA (entBoundB m) 1 ε)
    (qaePrecisionExp entShiftA (entBoundB m) 1 ε) le_rfl
    (case1PrepUnitary m n hm hn) (case1PrepInvUnitary m n hm hn) Nat.zero_lt_two rfl rfl
    (case1Zero hm hn) (fun z => z.2)

/-- Exact faithfulness of `case1SingleShotAlg`: its output distribution equals `qaeSingleShotPMF`
on `expectationPrepState (oracleOfStream hn A) (fun _ => 1 / m) (log₂ e) (log₂ m)`. -/
theorem case1SingleShotAlg_outputPMF_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (ε : ℝ)
    (A : Fin m → Fin n) :
    let M := qaeGridSize entShiftA (entBoundB m) 1 ε
    let p : Fin m → ℝ := fun _ => 1 / (m : ℝ)
    have hp0 : ∀ q, 0 ≤ p q := fun _ => by positivity
    have hpsum : ∑ q : Fin m, p q = 1 := by
      simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hm.ne')
    (case1SingleShotAlg m n hm hn ε).outputPMF A =
      qaeSingleShotPMF M (expectationPrepState (oracleOfStream hn A) p entShiftA (entBoundB m))
        (norm_expectationPrepState (oracleOfStream hn A) hp0 hpsum entShiftA (entBoundB m))
        (fun z => z.2) := by
  intro M p hp0 hpsum
  have hinv : ∀ v, (case1PrepUnitary m n hm hn).run A ((case1PrepInvUnitary m n hm hn).run A v) =
      v := by
    intro v
    rw [case1PrepUnitary_run_eq, case1PrepInvUnitary_run_eq]
    have hcomp :
        ((case1Rot m n).comp
          ((liftBool ((oracleStreamUnitary m n hn).run A)).comp
            (statePrepUnitary (case1Zero hm hn) (case1UniformVec hm hn)
              (norm_case1UniformVec hm hn)))).comp
        ((statePrepUnitaryInv (case1Zero hm hn) (case1UniformVec hm hn)
          (norm_case1UniformVec hm hn)).comp
          ((liftBool ((oracleStreamAdjointUnitary m n hn).run A)).comp (case1RotInv m n))) =
        LinearIsometry.id := by
      rw [LinearIsometry.comp_assoc, LinearIsometry.comp_assoc,
        ← LinearIsometry.comp_assoc (statePrepUnitary _ _ _), statePrepUnitary_comp_inv,
        LinearIsometry.id_comp, ← LinearIsometry.comp_assoc (liftBool _), liftBool_comp,
        oracleStream_comp_adjoint, liftBool_id, LinearIsometry.id_comp]
      exact liftControlledRotation_comp_inv _ _ _
    exact congrArg (fun f => f v) hcomp
  have hprep :
      (case1PrepUnitary m n hm hn).run A (Cslib.Quantum.ket (case1Zero hm hn)) =
        expectationPrepState (oracleOfStream hn A) p entShiftA (entBoundB m) := by
    rw [case1PrepUnitary_run_eq, LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometry.coe_comp, Function.comp_apply, statePrepUnitary_ket,
      expectationPrepState_eq_liftControlledRotation]
    unfold case1UniformVec
    rw [map_sum]
    have hterm : ∀ q : Fin m,
        liftBool ((oracleStreamUnitary m n hn).run A)
          (((Real.sqrt (1 / (m : ℝ)) : ℝ) : ℂ) •
            Cslib.Quantum.ket ((q, ⟨0, hn⟩, (0 : Fin (m + 1))), false)) =
          ((Real.sqrt (p q) : ℝ) : ℂ) •
            Cslib.Quantum.ket ((q, (oracleOfStream hn A).ancZero,
              (oracleOfStream hn A).encodePos q), false) := by
      intro q
      rw [map_smul]
      congr 1
      ext ⟨w, b⟩
      change (((oracleStreamUnitary m n hn).run A)
        (WithLp.toLp 2 fun x =>
          (Cslib.Quantum.ket ((q, ⟨0, hn⟩, (0 : Fin (m + 1))), false)).ofLp (x, b))).ofLp w = _
      cases b
      · have hslice : (WithLp.toLp 2 fun x =>
            (Cslib.Quantum.ket ((q, ⟨0, hn⟩, (0 : Fin (m + 1))), false)).ofLp (x, false) :
            EuclideanSpace ℂ (OracleBasis m n)) = Cslib.Quantum.ket (q, ⟨0, hn⟩, 0) := by
          ext x; simp [Cslib.Quantum.ket_apply]
        rw [hslice]
        have hop := (oracleOfStream hn A).op_ket q
        change ((oracleOfStream hn A).op (Cslib.Quantum.ket (q, ⟨0, hn⟩, 0))).ofLp w = _
        rw [show (q, ⟨0, hn⟩, (0 : Fin (m + 1))) =
            (q, (oracleOfStream hn A).ancZero, (oracleOfStream hn A).valZero) from rfl, hop]
        simp [Cslib.Quantum.ket_apply]
      · have hslice : (WithLp.toLp 2 fun x =>
            (Cslib.Quantum.ket ((q, ⟨0, hn⟩, (0 : Fin (m + 1))), false)).ofLp (x, true) :
            EuclideanSpace ℂ (OracleBasis m n)) = 0 := by
          ext x; simp [Cslib.Quantum.ket_apply]
        rw [hslice, map_zero]
        simp [Cslib.Quantum.ket_apply]
    simp_rw [hterm]
    rfl
  exact qaeStreamAlg_outputPMF_eq M (qaePrecisionExp entShiftA (entBoundB m) 1 ε)
    (two_le_qaeGridSize _ _ _ _) le_rfl (case1PrepUnitary m n hm hn)
    (case1PrepInvUnitary m n hm hn) Nat.zero_lt_two rfl rfl hm (case1Zero hm hn) (fun z => z.2) A
    (fun _ => True) trivial (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) (fun v _ => hinv v)
    (expectationPrepState (oracleOfStream hn A) p entShiftA (entBoundB m)) hprep
    (norm_expectationPrepState (oracleOfStream hn A) hp0 hpsum entShiftA (entBoundB m))

/-! ### Case 2 (`m < 2 * m_x ∧ m_x < m`): 3-Pass QIPC+Oracle & `(6 * M - 3)`-Pass Streaming QAE -/

/-- Workspace basis for Case 2: `(Fin m × (Fin (m + 1) × Fin n) × Fin (m + 1)) × Bool`, where the
first ancilla `Fin (m + 1)` is the QIPC prefix counter register `R`, `Fin n` is the oracle element
register `v`, `Fin (m + 1)` is the oracle suffix counter `r`, and `Bool` is the rotation flag. -/
abbrev Case2Basis (m n : ℕ) := (Fin m × (Fin (m + 1) × Fin n) × Fin (m + 1)) × Bool

/-- Qubit count of the Case 2 workspace (excluding the QAE precision register). -/
def case2WorkQubits (m n : ℕ) : ℕ :=
  Nat.clog 2 (m * (m + 1) * n * (m + 1) * 2)

theorem card_case2Basis_le (m n : ℕ) :
    Fintype.card (Case2Basis m n) ≤ 2 ^ case2WorkQubits m n := by
  simp only [Case2Basis, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, case2WorkQubits]
  have hrew : m * ((m + 1) * n * (m + 1)) * 2 = m * (m + 1) * n * (m + 1) * 2 := by ring
  rw [hrew]
  exact Nat.le_pow_clog (by norm_num) _

theorem case2WorkQubits_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (case2WorkQubits m n : ℝ) ≤ 3 * Real.logb 2 m + Real.logb 2 n + 4 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod_pos : 1 ≤ m * (m + 1) * n * (m + 1) * 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm (Nat.succ_pos m)) hn) (Nat.succ_pos m))
      (by norm_num)
  have h1 := clog_two_le_logb_add_one hprod_pos
  have hle : ((m * (m + 1) * n * (m + 1) * 2 : ℕ) : ℝ) ≤ 8 * (m : ℝ) ^ 3 * (n : ℝ) := by
    push_cast
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2m : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    calc (m : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * ((m : ℝ) + 1) * 2
        ≤ (m : ℝ) * (2 * (m : ℝ)) * (n : ℝ) * (2 * (m : ℝ)) * 2 := by gcongr
      _ = 8 * (m : ℝ) ^ 3 * (n : ℝ) := by ring
  have h2 : Real.logb 2 ((m * (m + 1) * n * (m + 1) * 2 : ℕ) : ℝ) ≤
      Real.logb 2 (8 * (m : ℝ) ^ 3 * (n : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  rw [Real.logb_mul (by positivity) hn_pos.ne', Real.logb_mul (by norm_num) (by positivity),
    show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at h2
  push_cast at h1 h2
  unfold case2WorkQubits
  linarith

/-- Distinguished zero basis state of `Case2Basis m n`. -/
def case2Zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : Case2Basis m n :=
  ((⟨0, hm⟩, (0, ⟨0, hn⟩), 0), false)

/-- Uniform superposition `(1 / √(m - m_x)) ∑_{q < m - m_x} |q⟩` on `Fin m`. -/
noncomputable def case2PrefixVec {m : ℕ} (m_x : ℕ) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun q : Fin m =>
    if q.val < m - m_x then ((Real.sqrt (1 / ((m - m_x : ℕ) : ℝ)) : ℝ) : ℂ) else 0

theorem norm_case2PrefixVec {m m_x : ℕ} (hlt : m_x < m) :
    ‖case2PrefixVec (m := m) m_x‖ = 1 := by
  have hrem_pos : (0 : ℝ) < ((m - m_x : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hsq : ‖case2PrefixVec (m := m) m_x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hfilt : (Finset.univ.filter fun q : Fin m => q.val < m - m_x).card = m - m_x := by
      have hbij : (Finset.univ.filter fun q : Fin m => q.val < m - m_x) =
          (Finset.univ : Finset (Fin (m - m_x))).image (fun i => ⟨i.val, by omega⟩) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hq => ⟨⟨q.val, hq⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.isLt⟩
      rw [hbij, Finset.card_image_of_injective
        (f := fun i : Fin (m - m_x) => (⟨i.val, by omega⟩ : Fin m)) _
        (fun a b h => Fin.ext (show a.val = b.val from congrArg (Fin.val (n := m)) h))]
      simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin m => q.val < m - m_x)]
    have h0 : ∑ q ∈ Finset.univ.filter (fun q : Fin m => ¬ q.val < m - m_x),
        ‖(case2PrefixVec (m := m) m_x).ofLp q‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      change ‖if q.val < m - m_x then _ else 0‖ ^ 2 = 0
      simp [(Finset.mem_filter.mp hq).2]
    have h1 : ∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < m - m_x),
        ‖(case2PrefixVec (m := m) m_x).ofLp q‖ ^ 2 = 1 := by
      have hpt : ∀ q ∈ Finset.univ.filter (fun q : Fin m => q.val < m - m_x),
          ‖(case2PrefixVec (m := m) m_x).ofLp q‖ ^ 2 = 1 / ((m - m_x : ℕ) : ℝ) := by
        intro q hq
        change ‖if q.val < m - m_x then
          ((Real.sqrt (1 / ((m - m_x : ℕ) : ℝ)) : ℝ) : ℂ) else 0‖ ^ 2 = _
        simp only [(Finset.mem_filter.mp hq).2, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
          sq_abs]
        exact Real.sq_sqrt (by positivity)
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hfilt, nsmul_eq_mul]
      exact mul_one_div_cancel hrem_pos.ne'
    rw [h0, add_zero, h1]
  nlinarith [norm_nonneg (case2PrefixVec (m := m) m_x)]

/-- Lift any unitary on `Fin m` to act on the position register `p.1.1` of `Case2Basis m n`,
leaving `(R, v, r, b)` untouched. -/
noncomputable def liftFinMToCase2 {m n : ℕ}
    (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Case2Basis m n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Case2Basis m n) where
  toLinearMap :=
    { toFun := fun ψ => (WithLp.toLp 2 fun p : Case2Basis m n =>
        (U (WithLp.toLp 2 fun q => ψ.ofLp ((q, p.1.2.1, p.1.2.2), p.2))).ofLp p.1.1 :
        EuclideanSpace ℂ (Case2Basis m n))
      map_add' := fun u v => by
        ext ⟨⟨q, a, r⟩, b⟩
        simp only [WithLp.ofLp_add, Pi.add_apply]
        have hadd : (WithLp.toLp 2 fun q' =>
            u.ofLp ((q', a, r), b) + v.ofLp ((q', a, r), b) : EuclideanSpace ℂ (Fin m)) =
            (WithLp.toLp 2 fun q' => u.ofLp ((q', a, r), b)) +
              (WithLp.toLp 2 fun q' => v.ofLp ((q', a, r), b)) := rfl
        change (U (WithLp.toLp 2 fun q' =>
          u.ofLp ((q', a, r), b) + v.ofLp ((q', a, r), b))).ofLp q = _
        rw [hadd, map_add, WithLp.ofLp_add, Pi.add_apply]
      map_smul' := fun c v => by
        ext ⟨⟨q, a, r⟩, b⟩
        simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
        have hsm : (WithLp.toLp 2 fun q' => c • v.ofLp ((q', a, r), b) : EuclideanSpace ℂ (Fin m)) =
            c • (WithLp.toLp 2 fun q' => v.ofLp ((q', a, r), b)) := rfl
        change (U (WithLp.toLp 2 fun q' => c • v.ofLp ((q', a, r), b))).ofLp q = _
        rw [hsm, map_smul, WithLp.ofLp_smul, Pi.smul_apply] }
  norm_map' := fun ψ => by
    let out : EuclideanSpace ℂ (Case2Basis m n) := WithLp.toLp 2 fun p =>
      (U (WithLp.toLp 2 fun q => ψ.ofLp ((q, p.1.2.1, p.1.2.2), p.2))).ofLp p.1.1
    change ‖out‖ = ‖ψ‖
    have hsq : ‖out‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let e : Case2Basis m n ≃ ((Fin (m + 1) × Fin n) × Fin (m + 1) × Bool) × Fin m :=
        { toFun := fun p => ((p.1.2.1, p.1.2.2, p.2), p.1.1)
          invFun := fun p => ((p.2, p.1.1, p.1.2.1), p.1.2.2)
          left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
      rw [← e.symm.sum_comp, ← e.symm.sum_comp]
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ⟨a, r, b⟩ _ => ?_
      have h1 : ∑ q : Fin m, ‖(U (WithLp.toLp 2 fun q' => ψ.ofLp ((q', a, r), b))).ofLp q‖ ^ 2 =
          ‖U (WithLp.toLp 2 fun q' => ψ.ofLp ((q', a, r), b))‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq _).symm
      change ∑ q : Fin m, ‖(U (WithLp.toLp 2 fun q' => ψ.ofLp ((q', a, r), b))).ofLp q‖ ^ 2 =
        ∑ q : Fin m, ‖ψ.ofLp ((q, a, r), b)‖ ^ 2
      rw [h1, U.norm_map, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg ψ, norm_nonneg out]

private theorem liftFinMToCase2_comp {m n : ℕ}
    (U V : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) :
    (liftFinMToCase2 (n := n) U).comp (liftFinMToCase2 V) = liftFinMToCase2 (U.comp V) := by
  ext ψ ⟨⟨q, a, r⟩, b⟩; rfl

private theorem liftFinMToCase2_id {m n : ℕ} :
    liftFinMToCase2 (n := n) (LinearIsometry.id : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] _) =
      LinearIsometry.id := by
  ext ψ ⟨⟨q, a, r⟩, b⟩; rfl

/-- Lift an oracle permutation on `OracleBasis m n` to `Case2Basis m n` leaving `R` and `Bool`
untouched. -/
def liftOracleToCase2 {m n : ℕ} (σ : Equiv.Perm (OracleBasis m n)) :
    Equiv.Perm (Case2Basis m n) where
  toFun p :=
    let w := σ (p.1.1, p.1.2.1.2, p.1.2.2)
    ((w.1, (p.1.2.1.1, w.2.1), w.2.2), p.2)
  invFun p :=
    let w := σ.symm (p.1.1, p.1.2.1.2, p.1.2.2)
    ((w.1, (p.1.2.1.1, w.2.1), w.2.2), p.2)
  left_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ => by simp
  right_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ => by simp

/-- Lift a `Fin m × Fin (m + 1)` QIPC permutation to `Case2Basis m n` leaving `(v, r, b)` fixed. -/
def liftQipcToCase2 {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin (m + 1))) :
    Equiv.Perm (Case2Basis m n) where
  toFun p :=
    let qr := σ (p.1.1, p.1.2.1.1)
    ((qr.1, (qr.2, p.1.2.1.2), p.1.2.2), p.2)
  invFun p :=
    let qr := σ.symm (p.1.1, p.1.2.1.1)
    ((qr.1, (qr.2, p.1.2.1.2), p.1.2.2), p.2)
  left_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ => by simp
  right_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ => by simp

/-- Lift a `Fin m` permutation (QIPC step) to `Case2Basis m n` leaving `(R, v, r, b)` fixed. -/
def liftFinMPermToCase2 {m n : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Case2Basis m n) where
  toFun p := ((σ p.1.1, p.1.2.1, p.1.2.2), p.2)
  invFun p := ((σ.symm p.1.1, p.1.2.1, p.1.2.2), p.2)
  left_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ => by simp
  right_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ => by simp

/-- Uncompute the known constant `m_x` from the QIPC register `R` in `Case2Basis m n`. -/
def case2SubRPerm {m n : ℕ} (m_x : ℕ) : Equiv.Perm (Case2Basis m n) where
  toFun p := ((p.1.1, ((finAddPerm (Nat.succ_pos m) m_x).symm p.1.2.1.1, p.1.2.1.2), p.1.2.2), p.2)
  invFun p := ((p.1.1, (finAddPerm (Nat.succ_pos m) m_x p.1.2.1.1, p.1.2.1.2), p.1.2.2), p.2)
  left_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ => by simp
  right_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ => by simp

/-- Controlled rotation unitary for Case 2. -/
noncomputable def case2Rot (m n : ℕ) :
    EuclideanSpace ℂ (Case2Basis m n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Case2Basis m n) :=
  liftControlledRotation (m := m) (ιAnc := Fin (m + 1) × Fin n) (ιVal := Fin (m + 1))
    (fun r => rescaleToUnit entShiftA (entBoundB m) (suffixEstimator m r.val))
    (fun _ => rescaleToUnit_nonneg _ _ _) (fun _ => rescaleToUnit_le_one _ _ _)

/-- Exact inverse of `case2Rot m n`. -/
noncomputable def case2RotInv (m n : ℕ) :
    EuclideanSpace ℂ (Case2Basis m n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Case2Basis m n) :=
  liftControlledRotationInv (m := m) (ιAnc := Fin (m + 1) × Fin n) (ιVal := Fin (m + 1))
    (fun r => rescaleToUnit entShiftA (entBoundB m) (suffixEstimator m r.val))
    (fun _ => rescaleToUnit_nonneg _ _ _) (fun _ => rescaleToUnit_le_one _ _ _)

/-- Lift an `OracleBasis m n` unitary `U` to act on `(q, v, r)` in `Case2Basis m n`. -/
noncomputable def liftOracleOpToCase2 {m n : ℕ}
    (U : EuclideanSpace ℂ (OracleBasis m n) →ₗᵢ[ℂ] EuclideanSpace ℂ (OracleBasis m n)) :
    EuclideanSpace ℂ (Case2Basis m n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Case2Basis m n) where
  toLinearMap :=
    { toFun := fun ψ => (WithLp.toLp 2 fun p : Case2Basis m n =>
        (U (WithLp.toLp 2 fun w : OracleBasis m n =>
          ψ.ofLp ((w.1, (p.1.2.1.1, w.2.1), w.2.2), p.2))).ofLp (p.1.1, p.1.2.1.2, p.1.2.2) :
        EuclideanSpace ℂ (Case2Basis m n))
      map_add' := fun u v => by
        ext ⟨⟨q, ⟨R, v₀⟩, r⟩, b⟩
        simp only [WithLp.ofLp_add, Pi.add_apply]
        have hadd : (WithLp.toLp 2 fun w : OracleBasis m n =>
            u.ofLp ((w.1, (R, w.2.1), w.2.2), b) + v.ofLp ((w.1, (R, w.2.1), w.2.2), b) :
            EuclideanSpace ℂ (OracleBasis m n)) =
            (WithLp.toLp 2 fun w : OracleBasis m n => u.ofLp ((w.1, (R, w.2.1), w.2.2), b)) +
              (WithLp.toLp 2 fun w : OracleBasis m n => v.ofLp ((w.1, (R, w.2.1), w.2.2), b)) := rfl
        change (U (WithLp.toLp 2 fun w : OracleBasis m n =>
            u.ofLp ((w.1, (R, w.2.1), w.2.2), b) + v.ofLp ((w.1, (R, w.2.1), w.2.2), b))).ofLp
            (q, v₀, r) = _
        rw [hadd, map_add, WithLp.ofLp_add, Pi.add_apply]
      map_smul' := fun c v => by
        ext ⟨⟨q, ⟨R, v₀⟩, r⟩, b⟩
        simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
        have hsm : (WithLp.toLp 2 fun w : OracleBasis m n =>
            c • v.ofLp ((w.1, (R, w.2.1), w.2.2), b) : EuclideanSpace ℂ (OracleBasis m n)) =
            c • (WithLp.toLp 2 fun w : OracleBasis m n =>
              v.ofLp ((w.1, (R, w.2.1), w.2.2), b)) := rfl
        change (U (WithLp.toLp 2 fun w : OracleBasis m n =>
            c • v.ofLp ((w.1, (R, w.2.1), w.2.2), b))).ofLp (q, v₀, r) = _
        rw [hsm, map_smul, WithLp.ofLp_smul, Pi.smul_apply] }
  norm_map' := fun ψ => by
    let out : EuclideanSpace ℂ (Case2Basis m n) := WithLp.toLp 2 fun p =>
      (U (WithLp.toLp 2 fun w : OracleBasis m n =>
        ψ.ofLp ((w.1, (p.1.2.1.1, w.2.1), w.2.2), p.2))).ofLp (p.1.1, p.1.2.1.2, p.1.2.2)
    change ‖out‖ = ‖ψ‖
    have hsq : ‖out‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let e : Case2Basis m n ≃ (Fin (m + 1) × Bool) × OracleBasis m n :=
        { toFun := fun p => ((p.1.2.1.1, p.2), (p.1.1, p.1.2.1.2, p.1.2.2))
          invFun := fun p => ((p.2.1, (p.1.1, p.2.2.1), p.2.2.2), p.1.2)
          left_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl }
      rw [← e.symm.sum_comp, ← e.symm.sum_comp]
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ⟨R, b⟩ _ => ?_
      have h1 : ∑ w : OracleBasis m n,
          ‖(U (WithLp.toLp 2 fun w' : OracleBasis m n =>
            ψ.ofLp ((w'.1, (R, w'.2.1), w'.2.2), b))).ofLp w‖ ^ 2 =
          ‖U (WithLp.toLp 2 fun w' : OracleBasis m n =>
            ψ.ofLp ((w'.1, (R, w'.2.1), w'.2.2), b))‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq _).symm
      change ∑ w : OracleBasis m n,
          ‖(U (WithLp.toLp 2 fun w' : OracleBasis m n =>
            ψ.ofLp ((w'.1, (R, w'.2.1), w'.2.2), b))).ofLp w‖ ^ 2 =
        ∑ w : OracleBasis m n, ‖ψ.ofLp ((w.1, (R, w.2.1), w.2.2), b)‖ ^ 2
      rw [h1, U.norm_map, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg ψ, norm_nonneg out]

private theorem liftOracleOpToCase2_comp {m n : ℕ}
    (U V : EuclideanSpace ℂ (OracleBasis m n) →ₗᵢ[ℂ] EuclideanSpace ℂ (OracleBasis m n)) :
    (liftOracleOpToCase2 U).comp (liftOracleOpToCase2 V) = liftOracleOpToCase2 (U.comp V) := by
  ext ψ ⟨⟨q, ⟨R, v⟩, r⟩, b⟩; rfl

private theorem liftOracleOpToCase2_id {m n : ℕ} :
    liftOracleOpToCase2 (LinearIsometry.id :
      EuclideanSpace ℂ (OracleBasis m n) →ₗᵢ[ℂ] _) = LinearIsometry.id := by
  ext ψ ⟨⟨q, ⟨R, v⟩, r⟩, b⟩; rfl

/-- Oracle `QuantumQueryOracle` for Case 2 (adding the idle QIPC register `R : Fin (m + 1)` into
`ιAnc := Fin (m + 1) × Fin n` with `ancZero = (0, 0)`). -/
@[expose] noncomputable def case2OracleOfStream {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n) :
    QuantumQueryOracle m (Fin (m + 1) × Fin n) (Fin (m + 1)) where
  val q := streamSuffixEstimator (List.ofFn A) ⟨q.val, by simp⟩
  qubits := Nat.clog 2 (m * (m + 1) * n * (m + 1))
  card_le_two_pow := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hrew : m * ((m + 1) * n * (m + 1)) = m * (m + 1) * n * (m + 1) := by ring
    rw [hrew]
    exact Nat.le_pow_clog (by norm_num) _
  ancZero := (0, ⟨0, hn⟩)
  valZero := 0
  encodePos q := (oracleOfStream hn A).encodePos q
  decodeVal r := suffixEstimator m r.val
  decode_encodePos q := (oracleOfStream hn A).decode_encodePos q
  op :=
    let e : (Fin m × (Fin (m + 1) × Fin n) × Fin (m + 1)) ≃ Fin (m + 1) × OracleBasis m n :=
      { toFun := fun p => (p.2.1.1, (p.1, p.2.1.2, p.2.2))
        invFun := fun p => (p.2.1, (p.1, p.2.2.1), p.2.2.2)
        left_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
    { toLinearMap :=
        { toFun := fun ψ => (WithLp.toLp 2 fun p =>
            ((oracleStreamUnitary m n hn).run A
              (WithLp.toLp 2 fun w => ψ.ofLp (e.symm (p.2.1.1, w)))).ofLp
              (p.1, p.2.1.2, p.2.2) : EuclideanSpace ℂ _)
          map_add' := fun u v => by
            ext ⟨q, ⟨R, v₀⟩, r⟩
            simp only [WithLp.ofLp_add, Pi.add_apply]
            have hadd : (WithLp.toLp 2 fun w =>
                u.ofLp (e.symm (R, w)) + v.ofLp (e.symm (R, w)) :
                EuclideanSpace ℂ (OracleBasis m n)) =
                (WithLp.toLp 2 fun w => u.ofLp (e.symm (R, w))) +
                  (WithLp.toLp 2 fun w => v.ofLp (e.symm (R, w))) := rfl
            change ((oracleStreamUnitary m n hn).run A
              (WithLp.toLp 2 fun w => u.ofLp (e.symm (R, w)) + v.ofLp (e.symm (R, w)))).ofLp
              (q, v₀, r) = _
            rw [hadd, map_add, WithLp.ofLp_add, Pi.add_apply]
          map_smul' := fun c v => by
            ext ⟨q, ⟨R, v₀⟩, r⟩
            simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
            have hsm : (WithLp.toLp 2 fun w => c • v.ofLp (e.symm (R, w)) :
                EuclideanSpace ℂ (OracleBasis m n)) =
                c • (WithLp.toLp 2 fun w => v.ofLp (e.symm (R, w))) := rfl
            change ((oracleStreamUnitary m n hn).run A
              (WithLp.toLp 2 fun w => c • v.ofLp (e.symm (R, w)))).ofLp (q, v₀, r) = _
            rw [hsm, map_smul, WithLp.ofLp_smul, Pi.smul_apply] }
      norm_map' := fun ψ => by
        let out : EuclideanSpace ℂ (Fin m × (Fin (m + 1) × Fin n) × Fin (m + 1)) :=
          WithLp.toLp 2 fun p =>
            ((oracleStreamUnitary m n hn).run A
              (WithLp.toLp 2 fun w => ψ.ofLp (e.symm (p.2.1.1, w)))).ofLp (p.1, p.2.1.2, p.2.2)
        change ‖out‖ = ‖ψ‖
        have hsq : ‖out‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            ← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun R _ => ?_
          have h1 : ∑ w : OracleBasis m n,
              ‖((oracleStreamUnitary m n hn).run A
                (WithLp.toLp 2 fun w' => ψ.ofLp (e.symm (R, w')))).ofLp w‖ ^ 2 =
              ‖(oracleStreamUnitary m n hn).run A
                (WithLp.toLp 2 fun w' => ψ.ofLp (e.symm (R, w')))‖ ^ 2 :=
            (EuclideanSpace.norm_sq_eq _).symm
          change ∑ w : OracleBasis m n,
              ‖((oracleStreamUnitary m n hn).run A
                (WithLp.toLp 2 fun w' => ψ.ofLp (e.symm (R, w')))).ofLp w‖ ^ 2 = _
          rw [h1, LinearIsometry.norm_map, EuclideanSpace.norm_sq_eq]
        nlinarith [norm_nonneg ψ, norm_nonneg out] }
  op_ket q := by
    ext ⟨q', ⟨R', v'⟩, r'⟩
    change ((oracleStreamUnitary m n hn).run A
      (WithLp.toLp 2 fun w : OracleBasis m n =>
        (Cslib.Quantum.ket (q, ((0 : Fin (m + 1)), ⟨0, hn⟩), (0 : Fin (m + 1)))).ofLp
          (w.1, (R', w.2.1), w.2.2))).ofLp (q', v', r') = _
    by_cases hR : R' = 0
    · subst hR
      have hslice : (WithLp.toLp 2 fun w : OracleBasis m n =>
          (Cslib.Quantum.ket (q, ((0 : Fin (m + 1)), ⟨0, hn⟩), (0 : Fin (m + 1)))).ofLp
            (w.1, ((0 : Fin (m + 1)), w.2.1), w.2.2) : EuclideanSpace ℂ (OracleBasis m n)) =
          Cslib.Quantum.ket (q, ⟨0, hn⟩, 0) := by
        ext ⟨a, b, c⟩; simp [Cslib.Quantum.ket_apply]
      rw [hslice]
      have hop := (oracleOfStream hn A).op_ket q
      change ((oracleOfStream hn A).op
        (Cslib.Quantum.ket (q, (oracleOfStream hn A).ancZero,
          (oracleOfStream hn A).valZero))).ofLp (q', v', r') = _
      rw [hop]
      simp [Cslib.Quantum.ket_apply, oracleOfStream_ancZero]
    · have hslice : (WithLp.toLp 2 fun w : OracleBasis m n =>
          (Cslib.Quantum.ket (q, ((0 : Fin (m + 1)), ⟨0, hn⟩), (0 : Fin (m + 1)))).ofLp
            (w.1, (R', w.2.1), w.2.2) : EuclideanSpace ℂ (OracleBasis m n)) = 0 := by
        ext ⟨a, b, c⟩; simp [Cslib.Quantum.ket_apply, hR]
      rw [hslice, map_zero]
      simp [Cslib.Quantum.ket_apply, hR]

theorem case2OracleOfStream_val {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n) (q : Fin m) :
    (case2OracleOfStream hn A).val q = streamSuffixEstimator (List.ofFn A) ⟨q.val, by simp⟩ :=
  rfl

theorem case2OracleOfStream_ancZero {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n) :
    (case2OracleOfStream hn A).ancZero = (0, ⟨0, hn⟩) :=
  rfl

theorem case2OracleOfStream_encodePos {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n) (q : Fin m) :
    (case2OracleOfStream hn A).encodePos q = (oracleOfStream hn A).encodePos q :=
  rfl

/-- **Case 2 state-preparation unitary `W₂`** (3 left-to-right passes):
Pass 0 prepares `|φ⟩` and runs 1-pass QIPC; Passes 1–2 run 2-pass Oracle `O` and `case2Rot`. -/
@[expose] noncomputable def case2PrepUnitary (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (x : Fin n) (m_x : ℕ) (hlt : m_x < m) :
    QuantumStreamUnitary (Fin n) (Case2Basis m n) where
  passes := 3
  streamLen := m
  qubits := case2WorkQubits m n
  card_le_two_pow := card_case2Basis_le m n
  stepUnitary p j a :=
    if p.val = 0 then
      let qstep := permUnitary (liftFinMPermToCase2 (if a = x then qipcStepPerm j else 1))
      if j.val = 0 then
        qstep.comp (liftFinMToCase2 (statePrepUnitary ⟨0, hm⟩ (case2PrefixVec m_x)
          (norm_case2PrefixVec hlt)))
      else qstep
    else if p.val = 1 then
      liftOracleOpToCase2 ((oracleStreamUnitary m n hn).stepUnitary ⟨0, Nat.zero_lt_two⟩ j a)
    else
      liftOracleOpToCase2 ((oracleStreamUnitary m n hn).stepUnitary ⟨1, Nat.one_lt_two⟩ j a)
  postPass p := if p.val = 2 then case2Rot m n else LinearIsometry.id

/-- **Case 2 left-to-right inverse preparation unitary `W₂†`** (3 left-to-right passes):
Passes 0–1 run `case2RotInv` + 2-pass adjoint Oracle `O†`; Pass 2 runs 1-pass left-to-right
`QIPC†` + `sub_R m_x` + `statePrepUnitaryInv`. -/
@[expose] noncomputable def case2PrepInvUnitary (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (x : Fin n) (m_x : ℕ) (hlt : m_x < m) :
    QuantumStreamUnitary (Fin n) (Case2Basis m n) where
  passes := 3
  streamLen := m
  qubits := case2WorkQubits m n
  card_le_two_pow := card_case2Basis_le m n
  stepUnitary p j a :=
    if p.val = 0 then
      let ostep := liftOracleOpToCase2
        ((oracleStreamAdjointUnitary m n hn).stepUnitary ⟨0, Nat.zero_lt_two⟩ j a)
      if j.val = 0 then ostep.comp (case2RotInv m n) else ostep
    else if p.val = 1 then
      liftOracleOpToCase2 ((oracleStreamAdjointUnitary m n hn).stepUnitary ⟨1, Nat.one_lt_two⟩ j a)
    else
      permUnitary (liftQipcToCase2 (if a = x then qipcInvStepPerm j else 1))
  postPass p :=
    if p.val = 2 then
      (liftFinMToCase2 (statePrepUnitaryInv ⟨0, hm⟩ (case2PrefixVec m_x)
        (norm_case2PrefixVec hlt))).comp (permUnitary (case2SubRPerm m_x))
    else LinearIsometry.id

private theorem case2PrepUnitary_run_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x : Fin n) (m_x : ℕ) (hlt : m_x < m) (A : Fin m → Fin n) :
    (case2PrepUnitary m n hm hn x m_x hlt).run A =
      (case2Rot m n).comp
        ((liftOracleOpToCase2 ((oracleStreamUnitary m n hn).run A)).comp
          ((permUnitary (liftFinMPermToCase2 (qipcForwardPerm A x))).comp
            (liftFinMToCase2 (statePrepUnitary ⟨0, hm⟩ (case2PrefixVec m_x)
              (norm_case2PrefixVec hlt))))) := by
  let U := case2PrepUnitary m n hm hn x m_x hlt
  let V := oracleStreamUnitary m n hn
  let A_U : Fin U.streamLen → Fin n := A
  let A_V : Fin V.streamLen → Fin n := A
  let p0 : Fin U.passes := ⟨0, show 0 < U.passes from Nat.zero_lt_succ 2⟩
  let p1 : Fin U.passes := ⟨1, show 1 < U.passes from Nat.succ_lt_succ Nat.zero_lt_two⟩
  let p2 : Fin U.passes := ⟨2, show 2 < U.passes from Nat.lt_succ_self 2⟩
  let q0 : Fin V.passes := ⟨0, show 0 < V.passes from Nat.zero_lt_two⟩
  let q1 : Fin V.passes := ⟨1, show 1 < V.passes from Nat.one_lt_two⟩
  let P := liftFinMToCase2 (n := n) (statePrepUnitary ⟨0, hm⟩ (case2PrefixVec m_x)
    (norm_case2PrefixVec hlt))
  have hp0 : ∀ (k : ℕ) (hkU : k ≤ U.streamLen) (hkm : k ≤ m),
      U.runPassPrefix p0 A_U k hkU =
        (permUnitary (liftFinMPermToCase2 (qipcPrefixPerm A x k hkm))).comp
          (if 0 < k then P else LinearIsometry.id) := by
    intro k hkU hkm
    induction k with
    | zero =>
      rw [U.runPassPrefix_zero, qipcPrefixPerm_zero]
      simp only [lt_irrefl, ↓reduceIte, LinearIsometry.comp_id]
      have h1 : liftFinMPermToCase2 (n := n) (1 : Equiv.Perm (Fin m)) = 1 := by
        ext ⟨⟨_, _, _⟩, _⟩ <;> rfl
      rw [h1, permUnitary_one]
    | succ k ih =>
      rw [U.runPassPrefix_succ, ih (Nat.le_of_succ_le hkU) (Nat.le_of_succ_le hkm)]
      have htrans : ∀ σ τ : Equiv.Perm (Fin m),
          (liftFinMPermToCase2 (n := n) σ).trans (liftFinMPermToCase2 τ) =
            liftFinMPermToCase2 (σ.trans τ) := fun σ τ => by ext ⟨⟨_, _, _⟩, _⟩ <;> rfl
      by_cases hk0 : k = 0
      · subst hk0
        have hstep : U.stepUnitary p0 ⟨0, hkU⟩ (A_U ⟨0, hkU⟩) =
            (permUnitary (liftFinMPermToCase2
              (if A ⟨0, hkm⟩ = x then qipcStepPerm ⟨0, hkm⟩ else 1))).comp P := rfl
        rw [hstep, qipcPrefixPerm_succ, qipcPrefixPerm_zero]
        simp only [lt_irrefl, Nat.zero_lt_succ, ↓reduceIte, Equiv.Perm.one_def,
          Equiv.refl_trans, LinearIsometry.comp_id, LinearIsometry.comp_assoc]
        have h1 : liftFinMPermToCase2 (n := n) (Equiv.refl (Fin m)) = 1 := by
          ext ⟨⟨_, _, _⟩, _⟩ <;> rfl
        rw [h1, permUnitary_one, LinearIsometry.comp_id]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hstep : U.stepUnitary p0 ⟨k, hkU⟩ (A_U ⟨k, hkU⟩) =
            permUnitary (liftFinMPermToCase2
              (if A ⟨k, hkm⟩ = x then qipcStepPerm ⟨k, hkm⟩ else 1)) := by
          change (if (0 : ℕ) = 0 then
            (if k = 0 then
              (permUnitary (liftFinMPermToCase2
                (if A ⟨k, hkm⟩ = x then qipcStepPerm ⟨k, hkm⟩ else 1))).comp P
             else permUnitary (liftFinMPermToCase2
                (if A ⟨k, hkm⟩ = x then qipcStepPerm ⟨k, hkm⟩ else 1)))
            else LinearIsometry.id) = _
          simp only [↓reduceIte, hk0]
        rw [hstep, qipcPrefixPerm_succ]
        simp only [hkpos, Nat.zero_lt_succ, ↓reduceIte,
          ← LinearIsometry.comp_assoc, permUnitary_comp, htrans]
  have hp1 : ∀ (k : ℕ) (hkU : k ≤ U.streamLen) (hkV : k ≤ V.streamLen),
      U.runPassPrefix p1 A_U k hkU = liftOracleOpToCase2 (V.runPassPrefix q0 A_V k hkV) := by
    intro k hkU hkV
    induction k with
    | zero =>
      rw [U.runPassPrefix_zero, V.runPassPrefix_zero]
      exact liftOracleOpToCase2_id.symm
    | succ k ih =>
      rw [U.runPassPrefix_succ, V.runPassPrefix_succ,
        ih (Nat.le_of_succ_le hkU) (Nat.le_of_succ_le hkV)]
      have hstep : U.stepUnitary p1 ⟨k, hkU⟩ (A_U ⟨k, hkU⟩) =
          liftOracleOpToCase2 (V.stepUnitary q0 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩)) := by
        change (if (1 : ℕ) = 0 then LinearIsometry.id else if (1 : ℕ) = 1 then
          liftOracleOpToCase2 (V.stepUnitary q0 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩)) else
          LinearIsometry.id) = _
        simp only [one_ne_zero, ↓reduceIte]
      rw [hstep, liftOracleOpToCase2_comp]
  have hp2 : ∀ (k : ℕ) (hkU : k ≤ U.streamLen) (hkV : k ≤ V.streamLen),
      U.runPassPrefix p2 A_U k hkU = liftOracleOpToCase2 (V.runPassPrefix q1 A_V k hkV) := by
    intro k hkU hkV
    induction k with
    | zero =>
      rw [U.runPassPrefix_zero, V.runPassPrefix_zero]
      exact liftOracleOpToCase2_id.symm
    | succ k ih =>
      rw [U.runPassPrefix_succ, V.runPassPrefix_succ,
        ih (Nat.le_of_succ_le hkU) (Nat.le_of_succ_le hkV)]
      have hstep : U.stepUnitary p2 ⟨k, hkU⟩ (A_U ⟨k, hkU⟩) =
          liftOracleOpToCase2 (V.stepUnitary q1 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩)) := by
        change (if (2 : ℕ) = 0 then LinearIsometry.id else if (2 : ℕ) = 1 then LinearIsometry.id
          else liftOracleOpToCase2 (V.stepUnitary q1 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩))) = _
        simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      rw [hstep, liftOracleOpToCase2_comp]
  have hrun : U.run A_U = (U.runPass p2 A_U).comp ((U.runPass p1 A_U).comp (U.runPass p0 A_U)) := by
    rw [U.run_eq_runPassesPrefix]
    change U.runPassesPrefix A_U 3 (show 3 ≤ U.passes from le_rfl) = _
    rw [U.runPassesPrefix_succ A_U 2 (show 2 + 1 ≤ U.passes from le_rfl),
      U.runPassesPrefix_succ A_U 1 (show 1 + 1 ≤ U.passes from (by decide : 1 + 1 ≤ 3)),
      U.runPassesPrefix_succ A_U 0 (show 0 + 1 ≤ U.passes from (by decide : 0 + 1 ≤ 3)),
      U.runPassesPrefix_zero, LinearIsometry.comp_id]
  change U.run A_U = (case2Rot m n).comp
    ((liftOracleOpToCase2 (V.run A_V)).comp
      ((permUnitary (liftFinMPermToCase2 (qipcForwardPerm A x))).comp P))
  rw [hrun, U.runPass_eq_postPass_comp, U.runPass_eq_postPass_comp, U.runPass_eq_postPass_comp,
    hp0 U.streamLen le_rfl le_rfl, hp1 U.streamLen le_rfl le_rfl, hp2 U.streamLen le_rfl le_rfl]
  have hpost0 : U.postPass p0 = LinearIsometry.id := rfl
  have hpost1 : U.postPass p1 = LinearIsometry.id := rfl
  have hpost2 : U.postPass p2 = case2Rot m n := rfl
  have hUpos : 0 < U.streamLen := hm
  rw [hpost0, hpost1, hpost2]
  simp only [hUpos, ↓reduceIte, LinearIsometry.id_comp]
  rw [show liftOracleOpToCase2 (V.run A_V) = _ from
    lift_oracleStreamCore_run liftOracleOpToCase2 liftOracleOpToCase2_comp hn true A]
  simp only [LinearIsometry.comp_assoc]
  rfl

private theorem case2PrepInvUnitary_run_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x : Fin n) (m_x : ℕ) (hlt : m_x < m) (A : Fin m → Fin n) :
    (case2PrepInvUnitary m n hm hn x m_x hlt).run A =
      (liftFinMToCase2 (statePrepUnitaryInv ⟨0, hm⟩ (case2PrefixVec m_x)
        (norm_case2PrefixVec hlt))).comp
        ((permUnitary (case2SubRPerm m_x)).comp
          ((permUnitary (liftQipcToCase2 (qipcInvPrefixPerm A x m le_rfl))).comp
            ((liftOracleOpToCase2 ((oracleStreamAdjointUnitary m n hn).run A)).comp
              (case2RotInv m n)))) := by
  let U := case2PrepInvUnitary m n hm hn x m_x hlt
  let V := oracleStreamAdjointUnitary m n hn
  let A_U : Fin U.streamLen → Fin n := A
  let A_V : Fin V.streamLen → Fin n := A
  let p0 : Fin U.passes := ⟨0, show 0 < U.passes from Nat.zero_lt_succ 2⟩
  let p1 : Fin U.passes := ⟨1, show 1 < U.passes from Nat.succ_lt_succ Nat.zero_lt_two⟩
  let p2 : Fin U.passes := ⟨2, show 2 < U.passes from Nat.lt_succ_self 2⟩
  let q0 : Fin V.passes := ⟨0, show 0 < V.passes from Nat.zero_lt_two⟩
  let q1 : Fin V.passes := ⟨1, show 1 < V.passes from Nat.one_lt_two⟩
  have hp0 := runPassPrefix_lift_with_init U V liftOracleOpToCase2 liftOracleOpToCase2_id
    liftOracleOpToCase2_comp p0 q0 (case2RotInv m n) A_U A_V
    (fun hkU hkV => by
      change (if (0 : ℕ) = 0 then (if (0 : ℕ) = 0 then
        (liftOracleOpToCase2 (V.stepUnitary q0 ⟨0, hkV⟩ (A_V ⟨0, hkV⟩))).comp (case2RotInv m n)
        else liftOracleOpToCase2 (V.stepUnitary q0 ⟨0, hkV⟩ (A_V ⟨0, hkV⟩)))
        else liftOracleOpToCase2 (V.stepUnitary q0 ⟨0, hkV⟩ (A_V ⟨0, hkV⟩))) = _
      simp only [↓reduceIte])
    (fun k hk0 hkU hkV => by
      change (if (0 : ℕ) = 0 then
        (if k = 0 then
          (liftOracleOpToCase2 (V.stepUnitary q0 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩))).comp (case2RotInv m n)
         else liftOracleOpToCase2 (V.stepUnitary q0 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩)))
        else LinearIsometry.id) = _
      simp only [↓reduceIte, hk0])
  have hp1 : ∀ (k : ℕ) (hkU : k ≤ U.streamLen) (hkV : k ≤ V.streamLen),
      U.runPassPrefix p1 A_U k hkU = liftOracleOpToCase2 (V.runPassPrefix q1 A_V k hkV) := by
    intro k hkU hkV
    induction k with
    | zero =>
      rw [U.runPassPrefix_zero, V.runPassPrefix_zero]
      exact liftOracleOpToCase2_id.symm
    | succ k ih =>
      rw [U.runPassPrefix_succ, V.runPassPrefix_succ,
        ih (Nat.le_of_succ_le hkU) (Nat.le_of_succ_le hkV)]
      have hstep : U.stepUnitary p1 ⟨k, hkU⟩ (A_U ⟨k, hkU⟩) =
          liftOracleOpToCase2 (V.stepUnitary q1 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩)) := by
        change (if (1 : ℕ) = 0 then LinearIsometry.id else if (1 : ℕ) = 1 then
          liftOracleOpToCase2 (V.stepUnitary q1 ⟨k, hkV⟩ (A_V ⟨k, hkV⟩)) else
          LinearIsometry.id) = _
        simp only [one_ne_zero, ↓reduceIte]
      rw [hstep, liftOracleOpToCase2_comp]
  have hp2 : ∀ (k : ℕ) (hkU : k ≤ U.streamLen) (hkm : k ≤ m),
      U.runPassPrefix p2 A_U k hkU =
        permUnitary (liftQipcToCase2 (qipcInvPrefixPerm A x k hkm)) := by
    intro k hkU hkm
    induction k with
    | zero =>
      rw [U.runPassPrefix_zero, qipcInvPrefixPerm_zero]
      have h1 : liftQipcToCase2 (n := n) (1 : Equiv.Perm (Fin m × Fin (m + 1))) = 1 := by
        ext ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ <;> rfl
      rw [h1, permUnitary_one]
    | succ k ih =>
      rw [U.runPassPrefix_succ, ih (Nat.le_of_succ_le hkU) (Nat.le_of_succ_le hkm),
        qipcInvPrefixPerm_succ]
      have htrans : ∀ σ τ : Equiv.Perm (Fin m × Fin (m + 1)),
          (liftQipcToCase2 (n := n) σ).trans (liftQipcToCase2 τ) = liftQipcToCase2 (σ.trans τ) :=
        fun σ τ => by ext ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ <;> rfl
      have hstep : U.stepUnitary p2 ⟨k, hkU⟩ (A_U ⟨k, hkU⟩) =
          permUnitary (liftQipcToCase2
            (if A ⟨k, hkm⟩ = x then qipcInvStepPerm ⟨k, hkm⟩ else 1)) := rfl
      rw [hstep, permUnitary_comp, htrans]
  have hrun : U.run A_U = (U.runPass p2 A_U).comp ((U.runPass p1 A_U).comp (U.runPass p0 A_U)) := by
    rw [U.run_eq_runPassesPrefix]
    change U.runPassesPrefix A_U 3 (show 3 ≤ U.passes from le_rfl) = _
    rw [U.runPassesPrefix_succ A_U 2 (show 2 + 1 ≤ U.passes from le_rfl),
      U.runPassesPrefix_succ A_U 1 (show 1 + 1 ≤ U.passes from (by decide : 1 + 1 ≤ 3)),
      U.runPassesPrefix_succ A_U 0 (show 0 + 1 ≤ U.passes from (by decide : 0 + 1 ≤ 3)),
      U.runPassesPrefix_zero, LinearIsometry.comp_id]
  change U.run A_U =
    (liftFinMToCase2 (statePrepUnitaryInv ⟨0, hm⟩ (case2PrefixVec m_x)
      (norm_case2PrefixVec hlt))).comp
      ((permUnitary (case2SubRPerm m_x)).comp
        ((permUnitary (liftQipcToCase2 (qipcInvPrefixPerm A x m le_rfl))).comp
          ((liftOracleOpToCase2 (V.run A_V)).comp (case2RotInv m n))))
  rw [hrun, U.runPass_eq_postPass_comp, U.runPass_eq_postPass_comp, U.runPass_eq_postPass_comp,
    hp0 U.streamLen le_rfl le_rfl, hp1 U.streamLen le_rfl le_rfl, hp2 U.streamLen le_rfl le_rfl]
  have hpost0 : U.postPass p0 = LinearIsometry.id := rfl
  have hpost1 : U.postPass p1 = LinearIsometry.id := rfl
  have hpost2 : U.postPass p2 =
      (liftFinMToCase2 (statePrepUnitaryInv ⟨0, hm⟩ (case2PrefixVec m_x)
        (norm_case2PrefixVec hlt))).comp (permUnitary (case2SubRPerm m_x)) := rfl
  have hUpos : 0 < U.streamLen := hm
  rw [hpost0, hpost1, hpost2]
  simp only [hUpos, ↓reduceIte, LinearIsometry.id_comp]
  rw [show liftOracleOpToCase2 (V.run A_V) = _ from
    lift_oracleStreamCore_run liftOracleOpToCase2 liftOracleOpToCase2_comp hn false A]
  simp only [LinearIsometry.comp_assoc]
  rfl

/-- **Case 2 single-shot streaming QAE algorithm**: `(6 * M - 3)` passes over the stream,
`qaePrecisionExp (log₂ e) (log₂ m) 1 ε + case2WorkQubits m n` qubits. -/
@[expose] noncomputable def case2SingleShotAlg (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (x : Fin n) (m_x : ℕ) (hlt : m_x < m) (ε : ℝ) :
    QuantumStreamAlg (Fin n)
      (ZMod (qaeGridSize entShiftA (entBoundB m) 1 ε) × Case2Basis m n) ℝ :=
  qaeStreamAlg (qaeGridSize entShiftA (entBoundB m) 1 ε)
    (qaePrecisionExp entShiftA (entBoundB m) 1 ε) le_rfl
    (case2PrepUnitary m n hm hn x m_x hlt) (case2PrepInvUnitary m n hm hn x m_x hlt)
    (Nat.zero_lt_succ 2) rfl rfl (case2Zero hm hn) (fun z => z.2)

/-- Exact faithfulness of `case2SingleShotAlg`: when `m_x = (List.ofFn A).count x < m`, its output
distribution equals `qaeSingleShotPMF` on `expectationPrepState` with the uniform distribution over
non-majority positions `{q | A q ≠ x}`. -/
theorem case2SingleShotAlg_outputPMF_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (ε : ℝ)
    (A : Fin m → Fin n) (x : Fin n) (m_x : ℕ)
    (hmx_eq : m_x = (Finset.univ.filter fun j : Fin m => A j = x).card)
    (hlt : m_x < m) :
    let M := qaeGridSize entShiftA (entBoundB m) 1 ε
    let p : Fin m → ℝ := fun q => if A q ≠ x then 1 / ((m - m_x : ℕ) : ℝ) else 0
    have hp0 : ∀ q, 0 ≤ p q := fun q => by dsimp only [p]; split_ifs <;> positivity
    have hpsum : ∑ q : Fin m, p q = 1 := by
      have hcard_ne : (Finset.univ.filter fun q : Fin m => A q ≠ x).card = m - m_x := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (fun q => A q = x)
        rw [Finset.card_univ, Fintype.card_fin, ← hmx_eq] at htot
        simp only [← ne_eq] at htot
        omega
      have hrem_pos : (0 : ℝ) < ((m - m_x : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
      simp only [p, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, hcard_ne]
      exact mul_one_div_cancel hrem_pos.ne'
    (case2SingleShotAlg m n hm hn x m_x hlt ε).outputPMF A =
      qaeSingleShotPMF M
        (expectationPrepState (case2OracleOfStream hn A) p entShiftA (entBoundB m))
        (norm_expectationPrepState (case2OracleOfStream hn A) hp0 hpsum entShiftA (entBoundB m))
        (fun z => z.2) := by
  intro M p hp0 hpsum
  let SubR0 : EuclideanSpace ℂ (Case2Basis m n) → Prop :=
    fun v => ∀ z : Case2Basis m n, z.1.2.1.1 ≠ 0 → v.ofLp z = 0
  -- Key step: on `SubR0`, `sub_R m_x ∘ qipcInv` equals `qipcForwardPerm⁻¹` and preserves `SubR0`.
  have hqipc_inv_on_R0 : ∀ v : EuclideanSpace ℂ (Case2Basis m n), SubR0 v →
      permUnitary (case2SubRPerm m_x)
        (permUnitary (liftQipcToCase2 (qipcInvPrefixPerm A x m le_rfl)) v) =
      permUnitary (liftFinMPermToCase2 (qipcForwardPerm A x).symm) v := by
    intro v hv
    have hdecomp : v = ∑ z : Case2Basis m n, v.ofLp z • Cslib.Quantum.ket z := by
      ext y
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single y]
      · simp [Cslib.Quantum.ket_apply]
      · intro z _ hz; simp [Cslib.Quantum.ket_apply, Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hR : z.1.2.1.1 = 0
    · rcases z with ⟨⟨q, ⟨R, v₀⟩, r⟩, b⟩
      dsimp only at hR
      subst hR
      rw [permUnitary_ket, permUnitary_ket, permUnitary_ket]
      congr 1; congr 1
      obtain ⟨hI, hR'⟩ := qipcInvPrefixPerm_full A x q
      rw [← hmx_eq] at hR'
      simp only [liftQipcToCase2, case2SubRPerm, liftFinMPermToCase2, Equiv.coe_fn_mk, hI, hR']
    · rw [hv z hR, zero_smul, zero_smul]
  have hP_rot : ∀ v, SubR0 v → SubR0 (case2Rot m n v) := by
    intro v hv ⟨w, b⟩ hz
    cases b
    · rw [case2Rot, liftControlledRotation_apply_false, hv (w, false) hz, hv (w, true) hz]; ring
    · rw [case2Rot, liftControlledRotation_apply_true, hv (w, false) hz, hv (w, true) hz]; ring
  have hP_rotInv : ∀ v, SubR0 v → SubR0 (case2RotInv m n v) := by
    intro v hv ⟨w, b⟩ hz
    cases b
    · rw [case2RotInv, liftControlledRotationInv_apply_false, hv (w, false) hz, hv (w, true) hz]
      ring
    · rw [case2RotInv, liftControlledRotationInv_apply_true, hv (w, false) hz, hv (w, true) hz]
      ring
  have hP_oracle : ∀ (U : EuclideanSpace ℂ (OracleBasis m n) →ₗᵢ[ℂ] _) v,
      SubR0 v → SubR0 (liftOracleOpToCase2 U v) := by
    intro U v hv z hz
    have hzero : (WithLp.toLp 2 fun w : OracleBasis m n =>
        v.ofLp ((w.1, (z.1.2.1.1, w.2.1), w.2.2), z.2) :
        EuclideanSpace ℂ (OracleBasis m n)) = 0 := by
      ext w; exact hv ((w.1, (z.1.2.1.1, w.2.1), w.2.2), z.2) hz
    change (U (WithLp.toLp 2 fun w : OracleBasis m n =>
        v.ofLp ((w.1, (z.1.2.1.1, w.2.1), w.2.2), z.2))).ofLp (z.1.1, z.1.2.1.2, z.1.2.2) = 0
    rw [hzero, map_zero]; rfl
  have hP_finM : ∀ (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] _) v,
      SubR0 v → SubR0 (liftFinMToCase2 (n := n) U v) := by
    intro U v hv z hz
    have hzero : (WithLp.toLp 2 fun q : Fin m =>
        v.ofLp ((q, z.1.2.1, z.1.2.2), z.2) : EuclideanSpace ℂ (Fin m)) = 0 := by
      ext q; exact hv ((q, z.1.2.1, z.1.2.2), z.2) hz
    change (U (WithLp.toLp 2 fun q : Fin m => v.ofLp ((q, z.1.2.1, z.1.2.2), z.2))).ofLp z.1.1 = 0
    rw [hzero, map_zero]; rfl
  have hP_finMPerm : ∀ (σ : Equiv.Perm (Fin m)) v,
      SubR0 v → SubR0 (permUnitary (liftFinMPermToCase2 (n := n) σ) v) := by
    intro σ v hv z hz
    rw [permUnitary_apply]
    exact hv ((σ.symm z.1.1, z.1.2.1, z.1.2.2), z.2) hz
  have hP_z0 : SubR0 (Cslib.Quantum.ket (case2Zero hm hn)) := by
    intro z hz
    have hne : z ≠ case2Zero hm hn := fun h => hz (by rw [h]; rfl)
    simp [Cslib.Quantum.ket_apply, hne]
  have hP_W : ∀ v, SubR0 v → SubR0 ((case2PrepUnitary m n hm hn x m_x hlt).run A v) := by
    intro v hv
    rw [case2PrepUnitary_run_eq]
    exact hP_rot _ (hP_oracle _ _ (hP_finMPerm _ _ (hP_finM _ _ hv)))
  have hP_Winv : ∀ v, SubR0 v → SubR0 ((case2PrepInvUnitary m n hm hn x m_x hlt).run A v) := by
    intro v hv
    rw [case2PrepInvUnitary_run_eq]
    simp only [LinearIsometry.coe_comp, Function.comp_apply]
    have hv1 : SubR0 (liftOracleOpToCase2 ((oracleStreamAdjointUnitary m n hn).run A)
        (case2RotInv m n v)) := hP_oracle _ _ (hP_rotInv _ hv)
    rw [hqipc_inv_on_R0 _ hv1]
    exact hP_finM _ _ (hP_finMPerm _ _ hv1)
  have hP_flip : ∀ v, SubR0 v → SubR0 (phaseFlipGood (fun z => z.2) v) := by
    intro v hv z hz
    rw [phaseFlipGood_apply, hv z hz]
    split_ifs <;> simp
  have hP_refl : ∀ v, SubR0 v →
      SubR0 (reflectAbout (Cslib.Quantum.ket (case2Zero hm hn))
        (Cslib.Quantum.norm_ket (case2Zero hm hn)) v) := by
    intro v hv z hz
    rw [reflectAbout_apply]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hP_z0 z hz, hv z hz, mul_zero, sub_zero]
  have hinv : ∀ v, SubR0 v →
      (case2PrepUnitary m n hm hn x m_x hlt).run A
        ((case2PrepInvUnitary m n hm hn x m_x hlt).run A v) = v := by
    intro v hv
    rw [case2PrepUnitary_run_eq, case2PrepInvUnitary_run_eq]
    simp only [LinearIsometry.coe_comp, Function.comp_apply]
    have hv1 : SubR0 (liftOracleOpToCase2 ((oracleStreamAdjointUnitary m n hn).run A)
        (case2RotInv m n v)) := hP_oracle _ _ (hP_rotInv _ hv)
    rw [hqipc_inv_on_R0 _ hv1]
    have hprep_id :
        liftFinMToCase2 (n := n) (statePrepUnitary ⟨0, hm⟩ (case2PrefixVec m_x)
          (norm_case2PrefixVec hlt))
          (liftFinMToCase2 (statePrepUnitaryInv ⟨0, hm⟩ (case2PrefixVec m_x)
            (norm_case2PrefixVec hlt))
            (permUnitary (liftFinMPermToCase2 (qipcForwardPerm A x).symm)
              (liftOracleOpToCase2 ((oracleStreamAdjointUnitary m n hn).run A)
                (case2RotInv m n v)))) =
        permUnitary (liftFinMPermToCase2 (qipcForwardPerm A x).symm)
          (liftOracleOpToCase2 ((oracleStreamAdjointUnitary m n hn).run A)
            (case2RotInv m n v)) := by
      have h := congrArg (fun f : EuclideanSpace ℂ (Case2Basis m n) →ₗᵢ[ℂ] _ =>
          f (permUnitary (liftFinMPermToCase2 (qipcForwardPerm A x).symm)
            (liftOracleOpToCase2 ((oracleStreamAdjointUnitary m n hn).run A)
              (case2RotInv m n v))))
        (liftFinMToCase2_comp (n := n)
          (statePrepUnitary ⟨0, hm⟩ (case2PrefixVec m_x) (norm_case2PrefixVec hlt))
          (statePrepUnitaryInv ⟨0, hm⟩ (case2PrefixVec m_x) (norm_case2PrefixVec hlt)))
      rw [statePrepUnitary_comp_inv, liftFinMToCase2_id] at h
      exact h
    rw [hprep_id]
    have hqipc_id :
        permUnitary (liftFinMPermToCase2 (n := n) (qipcForwardPerm A x))
          (permUnitary (liftFinMPermToCase2 (qipcForwardPerm A x).symm)
            (liftOracleOpToCase2 ((oracleStreamAdjointUnitary m n hn).run A)
              (case2RotInv m n v))) =
        liftOracleOpToCase2 ((oracleStreamAdjointUnitary m n hn).run A) (case2RotInv m n v) := by
      have hcomp := permUnitary_comp
        (liftFinMPermToCase2 (n := n) (qipcForwardPerm A x).symm)
        (liftFinMPermToCase2 (n := n) (qipcForwardPerm A x))
      have h1 : (liftFinMPermToCase2 (n := n) (qipcForwardPerm A x).symm).trans
          (liftFinMPermToCase2 (n := n) (qipcForwardPerm A x)) = 1 := by
        ext ⟨⟨q, a, r⟩, b⟩ <;> simp [liftFinMPermToCase2]
      rw [h1, permUnitary_one] at hcomp
      exact congrArg (fun f : EuclideanSpace ℂ (Case2Basis m n) →ₗᵢ[ℂ] _ =>
        f (liftOracleOpToCase2 ((oracleStreamAdjointUnitary m n hn).run A)
          (case2RotInv m n v))) hcomp
    rw [hqipc_id]
    have hor_id :
        liftOracleOpToCase2 ((oracleStreamUnitary m n hn).run A)
          (liftOracleOpToCase2 ((oracleStreamAdjointUnitary m n hn).run A)
            (case2RotInv m n v)) = case2RotInv m n v := by
      have h := liftOracleOpToCase2_comp
        ((oracleStreamUnitary m n hn).run A) ((oracleStreamAdjointUnitary m n hn).run A)
      rw [oracleStream_comp_adjoint, liftOracleOpToCase2_id] at h
      exact congrArg (fun f : EuclideanSpace ℂ (Case2Basis m n) →ₗᵢ[ℂ] _ =>
        f (case2RotInv m n v)) h
    rw [hor_id]
    exact congrArg (fun f => f v) (liftControlledRotation_comp_inv _ _ _)
  -- Compute `W₂ |case2Zero⟩ = expectationPrepState (case2OracleOfStream hn A) p a b`.
  have hprep :
      (case2PrepUnitary m n hm hn x m_x hlt).run A (Cslib.Quantum.ket (case2Zero hm hn)) =
        expectationPrepState (case2OracleOfStream hn A) p entShiftA (entBoundB m) := by
    rw [case2PrepUnitary_run_eq, expectationPrepState_eq_liftControlledRotation]
    simp only [LinearIsometry.coe_comp, Function.comp_apply]
    change case2Rot m n _ = case2Rot m n _
    congr 1
    -- Step 1: prepare `∑_{q < m - m_x} c |q, (0, 0), 0, false⟩`.
    have hs1 :
        liftFinMToCase2 (n := n)
          (statePrepUnitary ⟨0, hm⟩ (case2PrefixVec m_x) (norm_case2PrefixVec hlt))
          (Cslib.Quantum.ket (case2Zero hm hn)) =
        ∑ q : Fin m, (case2PrefixVec m_x).ofLp q •
          Cslib.Quantum.ket ((q, ((0 : Fin (m + 1)), ⟨0, hn⟩), (0 : Fin (m + 1))), false) := by
      ext ⟨⟨q, ⟨R, v₀⟩, r⟩, b⟩
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hanc : R = 0 ∧ v₀ = ⟨0, hn⟩ ∧ r = 0 ∧ b = false
      · rcases hanc with ⟨rfl, rfl, rfl, rfl⟩
        have hslice : (WithLp.toLp 2 fun q' : Fin m =>
            (Cslib.Quantum.ket (case2Zero hm hn)).ofLp ((q', (0, ⟨0, hn⟩), 0), false) :
            EuclideanSpace ℂ (Fin m)) = Cslib.Quantum.ket ⟨0, hm⟩ := by
          ext q'; simp [Cslib.Quantum.ket_apply, case2Zero]
        change (statePrepUnitary ⟨0, hm⟩ (case2PrefixVec m_x) (norm_case2PrefixVec hlt)
          (WithLp.toLp 2 fun q' : Fin m =>
            (Cslib.Quantum.ket (case2Zero hm hn)).ofLp ((q', (0, ⟨0, hn⟩), 0), false))).ofLp q = _
        rw [hslice, statePrepUnitary_ket, Finset.sum_eq_single q]
        · simp [Cslib.Quantum.ket_apply]
        · intro q' _ hq'; simp [Cslib.Quantum.ket_apply, Ne.symm hq']
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hslice : (WithLp.toLp 2 fun q' : Fin m =>
            (Cslib.Quantum.ket (case2Zero hm hn)).ofLp ((q', (R, v₀), r), b) :
            EuclideanSpace ℂ (Fin m)) = 0 := by
          ext q'
          have hne : ((q', (R, v₀), r), b) ≠ case2Zero hm hn := by
            intro h; apply hanc
            refine ⟨?_, ?_, ?_, ?_⟩
            · exact congrArg (fun t => t.1.2.1.1) h
            · exact congrArg (fun t => t.1.2.1.2) h
            · exact congrArg (fun t => t.1.2.2) h
            · exact congrArg Prod.snd h
          simp [Cslib.Quantum.ket_apply, hne]
        change (statePrepUnitary ⟨0, hm⟩ (case2PrefixVec m_x) (norm_case2PrefixVec hlt)
          (WithLp.toLp 2 fun q' : Fin m =>
            (Cslib.Quantum.ket (case2Zero hm hn)).ofLp ((q', (R, v₀), r), b))).ofLp q = _
        rw [hslice, map_zero]
        symm
        refine Finset.sum_eq_zero fun q' _ => ?_
        have hne : ((q, (R, v₀), r), b) ≠ ((q', (0, ⟨0, hn⟩), 0), false) := by
          intro h; apply hanc
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact congrArg (fun t => t.1.2.1.1) h
          · exact congrArg (fun t => t.1.2.1.2) h
          · exact congrArg (fun t => t.1.2.2) h
          · exact congrArg Prod.snd h
        simp [Cslib.Quantum.ket_apply, hne]
    rw [hs1, map_sum, map_sum]
    -- Step 2: QIPC permutes `{q < m - m_x}` onto `{A q' ≠ x}`, then Oracle computes `r_{q'}`.
    conv_rhs => rw [← Equiv.sum_comp (qipcForwardPerm A x)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, map_smul, permUnitary_ket]
    have hcoeff : (case2PrefixVec m_x).ofLp q =
        ((Real.sqrt (p (qipcForwardPerm A x q)) : ℝ) : ℂ) := by
      have hiff := qipcForwardPerm_lt_iff A x q
      rw [← hmx_eq] at hiff
      dsimp only [case2PrefixVec, p]
      by_cases hltq : q.val < m - m_x
      · have hne : A (qipcForwardPerm A x q) ≠ x := hiff.mpr hltq
        simp [hltq, hne]
      · have hnotne : ¬ A (qipcForwardPerm A x q) ≠ x := mt hiff.mp hltq
        simp [hltq, hnotne]
    rw [hcoeff]
    congr 1
    ext ⟨⟨q', ⟨R', v'⟩, r'⟩, b'⟩
    change ((oracleStreamUnitary m n hn).run A
      (WithLp.toLp 2 fun w : OracleBasis m n =>
        (Cslib.Quantum.ket (((qipcForwardPerm A x q, (0, ⟨0, hn⟩), 0), false) :
          Case2Basis m n)).ofLp ((w.1, (R', w.2.1), w.2.2), b'))).ofLp (q', v', r') = _
    by_cases hRb : R' = 0 ∧ b' = false
    · rcases hRb with ⟨rfl, rfl⟩
      have hslice : (WithLp.toLp 2 fun w : OracleBasis m n =>
          (Cslib.Quantum.ket (((qipcForwardPerm A x q, (0, ⟨0, hn⟩), 0), false) :
            Case2Basis m n)).ofLp ((w.1, ((0 : Fin (m + 1)), w.2.1), w.2.2), false) :
          EuclideanSpace ℂ (OracleBasis m n)) =
          Cslib.Quantum.ket (qipcForwardPerm A x q, ⟨0, hn⟩, 0) := by
        ext ⟨a, b, c⟩; simp [Cslib.Quantum.ket_apply]
      rw [hslice]
      have hop := (oracleOfStream hn A).op_ket (qipcForwardPerm A x q)
      change ((oracleOfStream hn A).op
        (Cslib.Quantum.ket (qipcForwardPerm A x q, (oracleOfStream hn A).ancZero,
          (oracleOfStream hn A).valZero))).ofLp (q', v', r') = _
      rw [hop]
      simp [Cslib.Quantum.ket_apply, case2OracleOfStream_ancZero, case2OracleOfStream_encodePos,
        oracleOfStream_ancZero]
    · have hslice : (WithLp.toLp 2 fun w : OracleBasis m n =>
          (Cslib.Quantum.ket (((qipcForwardPerm A x q, (0, ⟨0, hn⟩), 0), false) :
            Case2Basis m n)).ofLp ((w.1, (R', w.2.1), w.2.2), b') :
          EuclideanSpace ℂ (OracleBasis m n)) = 0 := by
        ext ⟨a, b, c⟩
        have hne : ((a, (R', b), c), b') ≠ ((qipcForwardPerm A x q, (0, ⟨0, hn⟩), 0), false) := by
          intro h; apply hRb
          exact ⟨congrArg (fun t => t.1.2.1.1) h, congrArg Prod.snd h⟩
        simp [Cslib.Quantum.ket_apply, hne]
      rw [hslice, map_zero]
      have hne : ((q', (R', v'), r'), b') ≠
          ((qipcForwardPerm A x q, (case2OracleOfStream hn A).ancZero,
            (case2OracleOfStream hn A).encodePos (qipcForwardPerm A x q)), false) := by
        intro h; apply hRb
        exact ⟨congrArg (fun t => t.1.2.1.1) h, congrArg Prod.snd h⟩
      simp [Cslib.Quantum.ket_apply, hne]
  exact qaeStreamAlg_outputPMF_eq M (qaePrecisionExp entShiftA (entBoundB m) 1 ε)
    (two_le_qaeGridSize _ _ _ _) le_rfl (case2PrepUnitary m n hm hn x m_x hlt)
    (case2PrepInvUnitary m n hm hn x m_x hlt) (Nat.zero_lt_succ 2) rfl rfl hm (case2Zero hm hn)
    (fun z => z.2) A SubR0 hP_z0 hP_W hP_Winv hP_flip hP_refl hinv
    (expectationPrepState (case2OracleOfStream hn A) p entShiftA (entBoundB m)) hprep
    (norm_expectationPrepState (case2OracleOfStream hn A) hp0 hpsum entShiftA (entBoundB m))

end Papers.arxiv_2604_18014
