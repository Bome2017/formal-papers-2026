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
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Query Expectation Estimation (Lemma 1, `arXiv:2604.18014`)

This module proves **Lemma 1** (`main.tex:253-266`, Supplemental Note 1 `main.tex:403-475`)
by combining the controlled-rotation unitary `liftControlledRotation` with the unconditional
Brassard–Høyer–Mosca–Tapp QAE and median-trick amplification from `AmplitudeEstimation.lean`:

- Exact controlled rotation `liftControlledRotation` mapping `|q, ancZero, encodePos q, false⟩`
  to `√(1 - Y_q) |..., false⟩ + √(Y_q) |..., true⟩` with `Y_q = (X_q + a) / (a + b) ∈ [0, 1]`.
- Exact success probability `ν = (μ + a) / (a + b)` (`measureProb_expectationPrepState`).
- General lower-bound guarantee `expectationEstimatorPMF_isApprox` for any known `0 < L ≤ μ`
  (used with `L = 1` in Algorithm 2 / Theorem 1).
- **Lemma 1 (`lemma_expectation`)**: `(ε, δ)`-approximation of `μ = E[X_q]` using
  `O(log(1/δ) √((a + b)(μ + a)) / (ε μ))` oracle queries and
  `O(O.qubits + log((a + b) / (ε μ)))` qubits (independent of `δ`).
-/

public section

namespace Papers.arxiv_2604_18014

open Finset Real Complex

/-- Exact controlled `R_y(2 arcsin √(y_v))` rotation unitary on `(Fin m × ιAnc × ιVal) × Bool`
(`main.tex:427-430`). -/
noncomputable def liftControlledRotation {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [Fintype ιVal]
    (y : ιVal → ℝ) (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ v, y v ≤ 1) :
    EuclideanSpace ℂ ((Fin m × ιAnc × ιVal) × Bool) →ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin m × ιAnc × ιVal) × Bool) where
  toLinearMap :=
    { toFun := fun ψ => (WithLp.toLp 2 fun p : (Fin m × ιAnc × ιVal) × Bool =>
        let v := p.1.2.2
        match p.2 with
        | false =>
            (Real.sqrt (1 - y v) : ℂ) * ψ.ofLp (p.1, false) -
              (Real.sqrt (y v) : ℂ) * ψ.ofLp (p.1, true)
        | true =>
            (Real.sqrt (y v) : ℂ) * ψ.ofLp (p.1, false) +
              (Real.sqrt (1 - y v) : ℂ) * ψ.ofLp (p.1, true) :
        EuclideanSpace ℂ ((Fin m × ιAnc × ιVal) × Bool))
      map_add' := fun u v => by
        ext ⟨w, b⟩
        simp only [WithLp.ofLp_add, Pi.add_apply]
        cases b <;> ring
      map_smul' := fun c v => by
        ext ⟨w, b⟩
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        cases b <;> ring }
  norm_map' := fun ψ => by
    let out : EuclideanSpace ℂ ((Fin m × ιAnc × ιVal) × Bool) :=
      WithLp.toLp 2 fun p : (Fin m × ιAnc × ιVal) × Bool =>
        let v := p.1.2.2
        match p.2 with
        | false =>
            (Real.sqrt (1 - y v) : ℂ) * ψ.ofLp (p.1, false) -
              (Real.sqrt (y v) : ℂ) * ψ.ofLp (p.1, true)
        | true =>
            (Real.sqrt (y v) : ℂ) * ψ.ofLp (p.1, false) +
              (Real.sqrt (1 - y v) : ℂ) * ψ.ofLp (p.1, true)
    change ‖out‖ = ‖ψ‖
    have hsq : ‖out‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type (f := fun p => ‖out.ofLp p‖ ^ 2),
        Fintype.sum_prod_type (f := fun p => ‖ψ.ofLp p‖ ^ 2)]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Fintype.sum_bool, out]
      set v := w.2.2
      set c : ℝ := Real.sqrt (1 - y v)
      set s : ℝ := Real.sqrt (y v)
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        rw [Real.sq_sqrt (by linarith [hy1 v]), Real.sq_sqrt (hy0 v)]; ring
      set a0 : ℂ := ψ.ofLp (w, false)
      set a1 : ℂ := ψ.ofLp (w, true)
      have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      simp only [hnorm, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        add_zero]
      have hcalc :
          (s * a0.re + c * a1.re) ^ 2 + (s * a0.im + c * a1.im) ^ 2 +
            ((c * a0.re - s * a1.re) ^ 2 + (c * a0.im - s * a1.im) ^ 2) =
          (c ^ 2 + s ^ 2) * (a1.re ^ 2 + a1.im ^ 2 + (a0.re ^ 2 + a0.im ^ 2)) := by ring
      rw [hcalc, hcs, one_mul]
    nlinarith [norm_nonneg ψ, norm_nonneg out]

theorem liftControlledRotation_apply_false {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [Fintype ιVal]
    (y : ιVal → ℝ) (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ v, y v ≤ 1)
    (ψ : EuclideanSpace ℂ ((Fin m × ιAnc × ιVal) × Bool)) (w : Fin m × ιAnc × ιVal) :
    (liftControlledRotation (m := m) (ιAnc := ιAnc) y hy0 hy1 ψ).ofLp (w, false) =
      (Real.sqrt (1 - y w.2.2) : ℂ) * ψ.ofLp (w, false) -
        (Real.sqrt (y w.2.2) : ℂ) * ψ.ofLp (w, true) := by
  rfl

theorem liftControlledRotation_apply_true {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [Fintype ιVal]
    (y : ιVal → ℝ) (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ v, y v ≤ 1)
    (ψ : EuclideanSpace ℂ ((Fin m × ιAnc × ιVal) × Bool)) (w : Fin m × ιAnc × ιVal) :
    (liftControlledRotation (m := m) (ιAnc := ιAnc) y hy0 hy1 ψ).ofLp (w, true) =
      (Real.sqrt (y w.2.2) : ℂ) * ψ.ofLp (w, false) +
        (Real.sqrt (1 - y w.2.2) : ℂ) * ψ.ofLp (w, true) := by
  rfl

/-- Clamped affine rescaling `clamp01 ((x + a) / (a + b)) ∈ [0, 1]` used in Lemma 1. -/
noncomputable def rescaleToUnit (a b x : ℝ) : ℝ :=
  max 0 (min 1 ((x + a) / (a + b)))

theorem rescaleToUnit_nonneg (a b x : ℝ) : 0 ≤ rescaleToUnit a b x :=
  le_max_left _ _

theorem rescaleToUnit_le_one (a b x : ℝ) : rescaleToUnit a b x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem rescaleToUnit_eq_of_mem {a b x : ℝ} (hab : 0 < a + b) (hlo : -a ≤ x) (hhi : x ≤ b) :
    rescaleToUnit a b x = (x + a) / (a + b) := by
  have h0 : 0 ≤ (x + a) / (a + b) := div_nonneg (by linarith) hab.le
  have h1 : (x + a) / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  simp [rescaleToUnit, min_eq_right h1, max_eq_right h0]

/-- State `U |0⟩` prepared by applying a coherent sampler `p : Fin m → ℝ`, oracle `O`, and
controlled rotation `R_y(2 arcsin √Y_q)` (`main.tex:421-438`). -/
noncomputable def expectationPrepState {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [DecidableEq ιAnc] [Fintype ιVal] [DecidableEq ιVal]
    (O : QuantumQueryOracle m ιAnc ιVal) (p : Fin m → ℝ) (a b : ℝ) :
    EuclideanSpace ℂ ((Fin m × ιAnc × ιVal) × Bool) :=
  let y := fun v : ιVal => rescaleToUnit a b (O.decodeVal v)
  let base : EuclideanSpace ℂ ((Fin m × ιAnc × ιVal) × Bool) :=
    ∑ q : Fin m,
      (Real.sqrt (p q) : ℂ) •
        Cslib.Quantum.ket ((q, O.ancZero, O.encodePos q), false)
  liftControlledRotation y (fun _ => rescaleToUnit_nonneg a b _)
    (fun _ => rescaleToUnit_le_one a b _) base

/-- Explicit expansion of `expectationPrepState` as `liftControlledRotation` applied to the
coherent oracle superposition. -/
theorem expectationPrepState_eq_liftControlledRotation {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [DecidableEq ιAnc] [Fintype ιVal] [DecidableEq ιVal]
    (O : QuantumQueryOracle m ιAnc ιVal) (p : Fin m → ℝ) (a b : ℝ) :
    expectationPrepState O p a b =
      liftControlledRotation (fun v : ιVal => rescaleToUnit a b (O.decodeVal v))
        (fun _ => rescaleToUnit_nonneg a b _) (fun _ => rescaleToUnit_le_one a b _)
        (∑ q : Fin m,
          (Real.sqrt (p q) : ℂ) •
            Cslib.Quantum.ket ((q, O.ancZero, O.encodePos q), false)) := by
  rfl

/-- `expectationPrepState` is a unit vector when `p` is a probability distribution on `Fin m`. -/
theorem norm_expectationPrepState {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [DecidableEq ιAnc] [Fintype ιVal] [DecidableEq ιVal]
    (O : QuantumQueryOracle m ιAnc ιVal) {p : Fin m → ℝ}
    (hp0 : ∀ q, 0 ≤ p q) (hpsum : ∑ q : Fin m, p q = 1) (a b : ℝ) :
    ‖expectationPrepState O p a b‖ = 1 := by
  unfold expectationPrepState
  rw [LinearIsometry.norm_map]
  have hsq :
      ‖∑ q : Fin m, (Real.sqrt (p q) : ℂ) •
          Cslib.Quantum.ket ((q, O.ancZero, O.encodePos q), false)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ z : (Fin m × ιAnc × ιVal) × Bool,
        (∑ q : Fin m, (Real.sqrt (p q) : ℂ) •
          Cslib.Quantum.ket ((q, O.ancZero, O.encodePos q), false)).ofLp z =
        if z = ((z.1.1, O.ancZero, O.encodePos z.1.1), false) then
          (Real.sqrt (p z.1.1) : ℂ)
        else 0 := by
      intro z
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
      by_cases hz : z = ((z.1.1, O.ancZero, O.encodePos z.1.1), false)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hz), Finset.sum_eq_single z.1.1]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hz), mul_one]
        · intro q _ hq
          have hne : z ≠ ((q, O.ancZero, O.encodePos q), false) := fun h => hq (by
            have := congrArg (fun t => t.1.1) h
            exact this.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
        refine Finset.sum_eq_zero fun q _ => ?_
        have hne : z ≠ ((q, O.ancZero, O.encodePos q), false) := by
          intro h
          have hq : z.1.1 = q := congrArg (fun t => t.1.1) h
          subst hq
          exact hz h
        simp [hne]
    simp_rw [hcoord]
    have hsum_eq :
        ∑ z : (Fin m × ιAnc × ιVal) × Bool,
            ‖if z = ((z.1.1, O.ancZero, O.encodePos z.1.1), false) then
              (Real.sqrt (p z.1.1) : ℂ) else 0‖ ^ 2 =
          ∑ q : Fin m, p q := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      simp_rw [Finset.sum_add_distrib]
      have htrue :
          ∑ a_1 : ιAnc, ∑ b_1 : ιVal,
              ‖if ((q, a_1, b_1), true) = ((q, O.ancZero, O.encodePos q), false) then
                (Real.sqrt (p q) : ℂ) else 0‖ ^ 2 = 0 := by
        simp
      have hfalse :
          ∑ a_1 : ιAnc, ∑ b_1 : ιVal,
              ‖if ((q, a_1, b_1), false) = ((q, O.ancZero, O.encodePos q), false) then
                (Real.sqrt (p q) : ℂ) else 0‖ ^ 2 = p q := by
        rw [Finset.sum_eq_single O.ancZero]
        · rw [Finset.sum_eq_single (O.encodePos q)]
          · simp [Complex.norm_real, Real.sq_sqrt (hp0 q)]
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun v _ => ?_
          simp [ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htrue, hfalse, zero_add]
    rw [hsum_eq, hpsum]
  nlinarith [norm_nonneg (∑ q : Fin m, (Real.sqrt (p q) : ℂ) •
    Cslib.Quantum.ket ((q, O.ancZero, O.encodePos q), false))]

/-- The probability of measuring `true` in the ancilla flag qubit of `expectationPrepState` is
exactly `ν = (∑ q, p q * X_q + a) / (a + b)` (`main.tex:436-438`). -/
theorem measureProb_expectationPrepState {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [DecidableEq ιAnc] [Fintype ιVal] [DecidableEq ιVal]
    (O : QuantumQueryOracle m ιAnc ιVal) {p : Fin m → ℝ}
    (hp0 : ∀ q, 0 ≤ p q) (hpsum : ∑ q : Fin m, p q = 1)
    {a b : ℝ} (hab : 0 < a + b)
    (hbounds : ∀ q : Fin m, -a ≤ O.val q ∧ O.val q ≤ b) :
    Cslib.Quantum.measureProb (expectationPrepState O p a b)
      (Finset.univ.filter fun z => z.2 = true) =
        ((∑ q : Fin m, p q * O.val q) + a) / (a + b) := by
  let y := fun v : ιVal => rescaleToUnit a b (O.decodeVal v)
  have htrue_coord : ∀ w : Fin m × ιAnc × ιVal,
      (expectationPrepState O p a b).ofLp (w, true) =
        if w = (w.1, O.ancZero, O.encodePos w.1) then
          (Real.sqrt (y (O.encodePos w.1)) : ℂ) * (Real.sqrt (p w.1) : ℂ)
        else 0 := by
    intro w
    simp only [expectationPrepState, liftControlledRotation, LinearIsometry.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, y]
    have hbase_t :
        (∑ q : Fin m, (Real.sqrt (p q) : ℂ) •
          Cslib.Quantum.ket ((q, O.ancZero, O.encodePos q), false)).ofLp (w, true) = 0 := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [Cslib.Quantum.ket_apply]
    have hbase_f :
        (∑ q : Fin m, (Real.sqrt (p q) : ℂ) •
          Cslib.Quantum.ket ((q, O.ancZero, O.encodePos q), false)).ofLp (w, false) =
        if w = (w.1, O.ancZero, O.encodePos w.1) then (Real.sqrt (p w.1) : ℂ) else 0 := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
      by_cases hw : w = (w.1, O.ancZero, O.encodePos w.1)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), Finset.sum_eq_single w.1]
        · have hw' : (w, false) = ((w.1, O.ancZero, O.encodePos w.1), false) :=
            congrArg (fun u => (u, false)) hw
          rw [ite_eq_left_of_eq_true _ _ (eq_true hw'), mul_one]
        · intro q _ hq
          have hne : w ≠ (q, O.ancZero, O.encodePos q) := fun h => hq (congrArg Prod.fst h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
        refine Finset.sum_eq_zero fun q _ => ?_
        have hne : w ≠ (q, O.ancZero, O.encodePos q) := by
          intro h
          have hq : w.1 = q := congrArg Prod.fst h
          subst hq; exact hw h
        simp [hne]
    rw [hbase_t, hbase_f, mul_zero, add_zero]
    split_ifs with hw
    · have hv : w.2.2 = O.encodePos w.1 := congrArg (fun t => t.2.2) hw
      rw [hv]
    · simp
  rw [Cslib.Quantum.measureProb]
  have hfilter :
      Finset.univ.filter (fun z : (Fin m × ιAnc × ιVal) × Bool => z.2 = true) =
        Finset.univ.image (fun w : Fin m × ιAnc × ιVal => (w, true)) := by
    ext ⟨w, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    cases b <;> simp
  rw [hfilter, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
  simp_rw [htrue_coord]
  rw [Fintype.sum_prod_type]
  have hsum_q :
      ∑ q : Fin m, ∑ a_1 : ιAnc × ιVal,
          ‖if (q, a_1) = (q, O.ancZero, O.encodePos q) then
            (Real.sqrt (y (O.encodePos q)) : ℂ) * (Real.sqrt (p q) : ℂ) else 0‖ ^ 2 =
        ∑ q : Fin m, p q * ((O.val q + a) / (a + b)) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (O.ancZero, O.encodePos q)]
    · simp only [↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (hp0 q)]
      rw [Real.sq_sqrt (rescaleToUnit_nonneg a b _)]
      rw [O.decode_encodePos, rescaleToUnit_eq_of_mem hab (hbounds q).1 (hbounds q).2]
      ring
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_q]
  simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    hpsum, one_mul]

/-- Precision power-of-two exponent `qaePrecisionExp a b L ε` chosen so that
`M = 2 ^ ℓ ≥ ⌈4π √((a + b)(L + a)) / (ε L)⌉₊` and `M ≥ 2`. -/
noncomputable def qaePrecisionExp (a b L ε : ℝ) : ℕ :=
  max 1 (Nat.clog 2 (Nat.ceil (4 * Real.pi * Real.sqrt ((a + b) * (L + a)) / (ε * L))))

/-- The precision grid size `M = 2 ^ qaePrecisionExp a b L ε ≥ 2`. -/
@[expose] noncomputable def qaeGridSize (a b L ε : ℝ) : ℕ :=
  2 ^ qaePrecisionExp a b L ε

theorem two_le_qaeGridSize (a b L ε : ℝ) : 2 ≤ qaeGridSize a b L ε := by
  unfold qaeGridSize qaePrecisionExp
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ max 1 _ := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)

instance instNeZeroQaeGridSize (a b L ε : ℝ) : NeZero (qaeGridSize a b L ε) :=
  ⟨by have := two_le_qaeGridSize a b L ε; omega⟩

/-- Lower bound `4π √((a + b)(L + a)) / (ε L) ≤ qaeGridSize a b L ε`. -/
theorem le_qaeGridSize (a b L ε : ℝ) :
    4 * Real.pi * Real.sqrt ((a + b) * (L + a)) / (ε * L) ≤ (qaeGridSize a b L ε : ℝ) := by
  unfold qaeGridSize qaePrecisionExp
  set N : ℕ := Nat.ceil (4 * Real.pi * Real.sqrt ((a + b) * (L + a)) / (ε * L))
  calc 4 * Real.pi * Real.sqrt ((a + b) * (L + a)) / (ε * L)
      ≤ (N : ℝ) := Nat.le_ceil _
    _ ≤ ((2 ^ Nat.clog 2 N : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num) N
    _ ≤ ((2 ^ max 1 (Nat.clog 2 N) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _)

/-- Upper bound on `qaeGridSize a b L ε`: at most `2 * (4π √((a + b)(L + a)) / (ε L) + 1)`. -/
theorem qaeGridSize_le {a b L ε : ℝ}
    (hpos : 0 ≤ 4 * Real.pi * Real.sqrt ((a + b) * (L + a)) / (ε * L)) :
    (qaeGridSize a b L ε : ℝ) ≤
      2 * (4 * Real.pi * Real.sqrt ((a + b) * (L + a)) / (ε * L) + 1) := by
  unfold qaeGridSize qaePrecisionExp
  set N : ℕ := Nat.ceil (4 * Real.pi * Real.sqrt ((a + b) * (L + a)) / (ε * L))
  by_cases hN : N ≤ 1
  · have hclog : Nat.clog 2 N = 0 := by
      have : N ≤ 2 ^ 0 := by omega
      exact Nat.le_zero.mp ((Nat.clog_le_iff_le_pow (by norm_num)).mpr this)
    rw [hclog, max_eq_left (Nat.zero_le 1)]
    norm_num
    linarith
  · push Not at hN
    have hclog_pos : 1 ≤ Nat.clog 2 N := by
      have : 2 ^ 0 < N := by omega
      exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
    rw [max_eq_right hclog_pos]
    have hpow_lt : 2 ^ (Nat.clog 2 N - 1) < N :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hpow_le : 2 ^ Nat.clog 2 N ≤ 2 * (N - 1) := by
      have h1 : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hclog_pos]
      omega
    have hN_lt : (N : ℝ) - 1 < 4 * Real.pi * Real.sqrt ((a + b) * (L + a)) / (ε * L) := by
      have := Nat.ceil_lt_add_one hpos
      linarith
    have hcast : ((2 ^ Nat.clog 2 N : ℕ) : ℝ) ≤ 2 * ((N : ℝ) - 1) := by
      have hle' : ((2 ^ Nat.clog 2 N : ℕ) : ℝ) ≤ ((2 * (N - 1) : ℕ) : ℝ) := by
        exact_mod_cast hpow_le
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hle'
      exact hle'
    linarith

/-- The amplified quantum expectation estimation output distribution for Lemma 1: runs `2 * r`
independent executions of QAE with grid size `M = qaeGridSize a b L ε`, takes the median `νHat`,
and returns `(a + b) * νHat - a`. -/
noncomputable def expectationEstimatorPMF {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [DecidableEq ιAnc] [Fintype ιVal] [DecidableEq ιVal]
    (O : QuantumQueryOracle m ιAnc ιVal) (p : Fin m → ℝ)
    (hp0 : ∀ q, 0 ≤ p q) (hpsum : ∑ q : Fin m, p q = 1)
    (a b L ε δ : ℝ) : PMF ℝ :=
  let M := qaeGridSize a b L ε
  let r := medianPairs δ
  let ψ := expectationPrepState O p a b
  let hψ := norm_expectationPrepState O hp0 hpsum a b
  let single := qaeSingleShotPMF M ψ hψ (fun z => z.2)
  ((Cslib.Probability.PMF.iid single (2 * r)).map Cslib.median).map
    (fun νHat => (a + b) * νHat - a)

/-- Explicit expansion of `expectationEstimatorPMF` in terms of `qaeSingleShotPMF` and
`Cslib.median`. -/
theorem expectationEstimatorPMF_eq_map_median {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [DecidableEq ιAnc] [Fintype ιVal] [DecidableEq ιVal]
    (O : QuantumQueryOracle m ιAnc ιVal) (p : Fin m → ℝ)
    (hp0 : ∀ q, 0 ≤ p q) (hpsum : ∑ q : Fin m, p q = 1)
    (a b L ε δ : ℝ) :
    expectationEstimatorPMF O p hp0 hpsum a b L ε δ =
      ((Cslib.Probability.PMF.iid
        (qaeSingleShotPMF (qaeGridSize a b L ε) (expectationPrepState O p a b)
          (norm_expectationPrepState O hp0 hpsum a b) (fun z => z.2))
        (2 * medianPairs δ)).map Cslib.median).map
        (fun νHat => (a + b) * νHat - a) := by
  rfl

/-- **Core error guarantee of the quantum expectation estimator (for any lower bound `0 < L ≤ μ`)**:
if `-a ≤ X_q ≤ b`, `0 ≤ a`, `0 < L ≤ μ = ∑ q, p q * X_q`, `0 < ε ≤ 1`, `0 < δ`, then
`expectationEstimatorPMF` produces an `(ε, δ)`-approximation of `μ`. -/
theorem expectationEstimatorPMF_isApprox {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [DecidableEq ιAnc] [Fintype ιVal] [DecidableEq ιVal]
    (O : QuantumQueryOracle m ιAnc ιVal) {p : Fin m → ℝ}
    (hp0 : ∀ q, 0 ≤ p q) (hpsum : ∑ q : Fin m, p q = 1)
    {a b L ε δ : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (hLμ : L ≤ ∑ q : Fin m, p q * O.val q)
    (hbounds : ∀ q : Fin m, -a ≤ O.val q ∧ O.val q ≤ b)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) :
    IsApproxPMF ε δ (∑ q : Fin m, p q * O.val q)
      (expectationEstimatorPMF O p hp0 hpsum a b L ε δ) := by
  set μ : ℝ := ∑ q : Fin m, p q * O.val q
  have hμ_pos : 0 < μ := hL.trans_le hLμ
  have hμ_le_b : μ ≤ b := by
    calc μ = ∑ q : Fin m, p q * O.val q := rfl
      _ ≤ ∑ q : Fin m, p q * b :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hbounds q).2 (hp0 q)
      _ = b := by rw [← Finset.sum_mul, hpsum, one_mul]
  have hab : 0 < a + b := by linarith
  set M := qaeGridSize a b L ε
  set r := medianPairs δ
  set ν := (μ + a) / (a + b)
  have hν_eq :
      Cslib.Quantum.measureProb (expectationPrepState O p a b)
        (Finset.univ.filter fun z => z.2 = true) = ν :=
    measureProb_expectationPrepState O hp0 hpsum hab hbounds
  have hM_ge_L : 4 * Real.pi * Real.sqrt ((a + b) * (L + a)) / (ε * L) ≤ (M : ℝ) :=
    le_qaeGridSize a b L ε
  have hmono : Real.sqrt ((a + b) * (μ + a)) / (ε * μ) ≤
      Real.sqrt ((a + b) * (L + a)) / (ε * L) := by
    rw [div_le_div_iff₀ (mul_pos hε0 hμ_pos) (mul_pos hε0 hL)]
    have hsq :
        (Real.sqrt ((a + b) * (μ + a)) * (ε * L)) ^ 2 ≤
          (Real.sqrt ((a + b) * (L + a)) * (ε * μ)) ^ 2 := by
      have h1_nn : 0 ≤ (a + b) * (μ + a) := mul_nonneg hab.le (by linarith)
      have h2_nn : 0 ≤ (a + b) * (L + a) := mul_nonneg hab.le (by linarith)
      rw [mul_pow, mul_pow (Real.sqrt _), Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn]
      have hdiff :
          (a + b) * (L + a) * (ε * μ) ^ 2 - (a + b) * (μ + a) * (ε * L) ^ 2 =
            (a + b) * ε ^ 2 * (μ - L) * (L * μ + a * (μ + L)) := by ring
      have hnonneg : 0 ≤ (a + b) * ε ^ 2 * (μ - L) * (L * μ + a * (μ + L)) := by
        have hμL : 0 ≤ μ - L := by linarith
        positivity
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hM_ge_μ : 4 * Real.pi * Real.sqrt ((a + b) * (μ + a)) / (ε * μ) ≤ (M : ℝ) := by
    calc 4 * Real.pi * Real.sqrt ((a + b) * (μ + a)) / (ε * μ)
        = 4 * Real.pi * (Real.sqrt ((a + b) * (μ + a)) / (ε * μ)) := by ring
      _ ≤ 4 * Real.pi * (Real.sqrt ((a + b) * (L + a)) / (ε * L)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 4 * Real.pi * Real.sqrt ((a + b) * (L + a)) / (ε * L) := by ring
      _ ≤ (M : ℝ) := hM_ge_L
  have hM_pos : (0 : ℝ) < M :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_qaeGridSize a b L ε))
  have herr_le :
      2 * Real.pi * Real.sqrt ν / (M : ℝ) + Real.pi ^ 2 / (M : ℝ) ^ 2 ≤ ε * μ / (a + b) := by
    have h1 : 2 * Real.pi * Real.sqrt ν / (M : ℝ) ≤ ε * μ / (2 * (a + b)) := by
      rw [div_le_div_iff₀ hM_pos (by positivity)]
      have hsqrt_nu : Real.sqrt ν * (a + b) = Real.sqrt ((a + b) * (μ + a)) := by
        calc Real.sqrt ν * (a + b)
            = Real.sqrt ν * Real.sqrt ((a + b) ^ 2) := by rw [Real.sqrt_sq hab.le]
          _ = Real.sqrt (ν * (a + b) ^ 2) := (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt ((a + b) * (μ + a)) := by
              congr 1; simp only [ν]; field_simp [hab.ne']
      have hM' : 4 * Real.pi * Real.sqrt ((a + b) * (μ + a)) ≤ (M : ℝ) * (ε * μ) :=
        (div_le_iff₀ (mul_pos hε0 hμ_pos)).mp hM_ge_μ
      calc 2 * Real.pi * Real.sqrt ν * (2 * (a + b))
          = 4 * Real.pi * (Real.sqrt ν * (a + b)) := by ring
        _ = 4 * Real.pi * Real.sqrt ((a + b) * (μ + a)) := by rw [hsqrt_nu]
        _ ≤ ε * μ * (M : ℝ) := by linarith
    have h2 : Real.pi ^ 2 / (M : ℝ) ^ 2 ≤ ε * μ / (2 * (a + b)) := by
      have hM_sq : (4 * Real.pi) ^ 2 * ((a + b) * (μ + a)) / (ε * μ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        have hsq' := pow_le_pow_left₀ (by positivity) hM_ge_μ 2
        have hnn : 0 ≤ (a + b) * (μ + a) := mul_nonneg hab.le (by linarith)
        rw [div_pow, mul_pow, Real.sq_sqrt hnn] at hsq'
        exact hsq'
      have h16 : 16 * Real.pi ^ 2 * ((a + b) * (μ + a)) ≤ (M : ℝ) ^ 2 * (ε * μ) ^ 2 := by
        have := (div_le_iff₀ (pow_pos (mul_pos hε0 hμ_pos) 2)).mp hM_sq
        linarith
      rw [div_le_div_iff₀ (pow_pos hM_pos 2) (by positivity)]
      have hεμ_le : ε * μ ≤ 8 * (μ + a) := by nlinarith
      exact le_of_mul_le_mul_right (by
        calc Real.pi ^ 2 * (2 * (a + b)) * (ε * μ)
            ≤ Real.pi ^ 2 * (2 * (a + b)) * (8 * (μ + a)) :=
              mul_le_mul_of_nonneg_left hεμ_le (by positivity)
          _ = 16 * Real.pi ^ 2 * ((a + b) * (μ + a)) := by ring
          _ ≤ (M : ℝ) ^ 2 * (ε * μ) ^ 2 := h16
          _ = ε * μ * (M : ℝ) ^ 2 * (ε * μ) := by ring) (mul_pos hε0 hμ_pos)
    have hsum_half : ε * μ / (2 * (a + b)) + ε * μ / (2 * (a + b)) = ε * μ / (a + b) := by
      field_simp [hab.ne']; ring
    linarith
  let single := qaeSingleShotPMF M (expectationPrepState O p a b)
    (norm_expectationPrepState O hp0 hpsum a b) (fun z => z.2)
  have hsingle : (single.toOuterMeasure {v | ε * μ / (a + b) < |v - ν|}).toReal ≤ 1 / 3 := by
    have hsub : {v : ℝ | ε * μ / (a + b) < |v - ν|} ⊆
        {v : ℝ | 2 * Real.pi * Real.sqrt ν / (M : ℝ) + Real.pi ^ 2 / (M : ℝ) ^ 2 < |v - ν|} :=
      fun v hv => lt_of_le_of_lt herr_le hv
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ fun v hv => hsub hv.1)).trans ?_
    have h := qae_single_shot_fail_le_one_third M (two_le_qaeGridSize a b L ε)
      (expectationPrepState O p a b) (norm_expectationPrepState O hp0 hpsum a b) (fun z => z.2)
    rwa [hν_eq] at h
  have hmed := pmf_median_amplify_le single hsingle r
  rw [isApproxPMF_iff]
  unfold expectationEstimatorPMF
  rw [PMF.toOuterMeasure_map_apply]
  have hpre :
      ((fun νHat => (a + b) * νHat - a) ⁻¹' {vHat | ¬ IsApproxValue ε μ vHat}) =
        {νHat | ε * μ / (a + b) < |νHat - ν|} := by
    ext νHat
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, isApproxValue_iff_abs_le, not_le]
    have hdiff : (a + b) * νHat - a - μ = (a + b) * (νHat - ν) := by
      simp only [ν]; field_simp [hab.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos hab, div_lt_iff₀ hab, mul_comm (|νHat - ν|)]
  rw [hpre]
  exact hmed.trans (eight_ninths_pow_medianPairs_le hδ0)

/-- Number of oracle queries `O` / `O†` made by `expectationEstimatorPMF` with grid size `M` and
`2 * r` independent QAE repetitions: each repetition performs `1` initial call to `U` and `M - 1`
controlled Grover iterates `Q` (each invoking `U` and `U†` once), for `2 * r * (2 * M - 1)` total
oracle queries. -/
noncomputable def expectationQueryCount (a b L ε δ : ℝ) : ℕ :=
  2 * medianPairs δ * (2 * qaeGridSize a b L ε - 1)

/-- Number of qubits used by `expectationEstimatorPMF`: `oracleQubits` for the oracle workspace,
`1` rotation target qubit, and `qaePrecisionExp a b L ε` precision register qubits
(independent of `δ`, since repetitions reuse the quantum register sequentially). -/
noncomputable def expectationQubitCount (oracleQubits : ℕ) (a b L ε : ℝ) : ℕ :=
  oracleQubits + 1 + qaePrecisionExp a b L ε

/-- Explicit upper bound `medianPairs δ ≤ 10 * log₂ (1 / δ)` for `0 < δ ≤ 1 / 2`. -/
theorem medianPairs_le_ten_mul_logb {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (medianPairs δ : ℝ) ≤ 10 * Real.logb 2 (1 / δ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_δ : 1 ≤ Real.logb 2 (1 / δ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog98 : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 9 by norm_num)
    have hinv : Real.log (8 / 9) = -Real.log (9 / 8) := by rw [← Real.log_inv]; norm_num
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hceil_lt : (medianPairs δ : ℝ) < Real.log (1 / δ) / Real.log (9 / 8) + 1 := by
    rw [medianPairs_eq]
    exact Nat.ceil_lt_add_one (div_nonneg
      (Real.log_nonneg (by rw [one_le_div hδ0]; linarith)) (by linarith))
  have hdiv : Real.log (1 / δ) / Real.log (9 / 8) ≤ 9 * Real.logb 2 (1 / δ) := by
    rw [Real.logb]
    have hln : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    calc Real.log (1 / δ) / Real.log (9 / 8)
        ≤ Real.log (1 / δ) / (1 / 9) :=
          div_le_div_of_nonneg_left hln (by norm_num) hlog98
      _ = 9 * Real.log (1 / δ) := by ring
      _ ≤ 9 * (Real.log (1 / δ) / Real.log 2) := by
          have : Real.log (1 / δ) ≤ Real.log (1 / δ) / Real.log 2 := by
            rw [le_div_iff₀ hlog2_pos]; nlinarith
          linarith
  linarith

/-- **Lemma 1 (Quantum query algorithm, `main.tex:253-266`)**:
for any bounded random variable `-a ≤ X_q ≤ b` (`a ≥ 0`) with positive expectation
`μ = ∑ q, p q * X_q > 0`, oracle access `O`, and parameters `0 < ε ≤ 1`, `0 < δ ≤ 1 / 2`,
the quantum expectation estimator produces an `(ε, δ)`-approximation of `μ` using
- `O(log(1/δ) √((a + b)(μ + a)) / (ε μ))` oracle queries, and
- `O(O.qubits + log((a + b) / (ε μ)))` qubits (independent of `δ`). -/
theorem lemma_expectation {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [DecidableEq ιAnc] [Fintype ιVal] [DecidableEq ιVal]
    (O : QuantumQueryOracle m ιAnc ιVal) {p : Fin m → ℝ}
    (hp0 : ∀ q, 0 ≤ p q) (hpsum : ∑ q : Fin m, p q = 1)
    {a b ε δ : ℝ} (ha : 0 ≤ a)
    (hbounds : ∀ q : Fin m, -a ≤ O.val q ∧ O.val q ≤ b)
    (hμ_pos : 0 < ∑ q : Fin m, p q * O.val q)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let μ := ∑ q : Fin m, p q * O.val q
    IsApproxPMF ε δ μ (expectationEstimatorPMF O p hp0 hpsum a b μ ε δ) ∧
    (expectationQueryCount a b μ ε δ : ℝ) ≤
      1500 * (Real.logb 2 (1 / δ) * Real.sqrt ((a + b) * (μ + a)) / (ε * μ)) ∧
    (expectationQubitCount O.qubits a b μ ε : ℝ) ≤
      (O.qubits : ℝ) + Real.logb 2 ((a + b) / (ε * μ)) + 8 := by
  set μ : ℝ := ∑ q : Fin m, p q * O.val q with hμ_def
  have hμ_le_b : μ ≤ b := by
    calc μ = ∑ q : Fin m, p q * O.val q := rfl
      _ ≤ ∑ q : Fin m, p q * b :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hbounds q).2 (hp0 q)
      _ = b := by rw [← Finset.sum_mul, hpsum, one_mul]
  have hab : 0 < a + b := by linarith
  have happrox := expectationEstimatorPMF_isApprox O hp0 hpsum ha hμ_pos le_rfl hbounds hε0 hε1 hδ0
  have hmed_le := medianPairs_le_ten_mul_logb hδ0 hδ1
  have hlog2_δ : 1 ≤ Real.logb 2 (1 / δ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  set R : ℝ := Real.sqrt ((a + b) * (μ + a)) / (ε * μ)
  have hR_ge1 : 1 ≤ R := by
    simp only [R]
    rw [one_le_div (mul_pos hε0 hμ_pos)]
    have h1 : ε * μ ≤ μ := by nlinarith
    have h2 : μ ^ 2 ≤ (a + b) * (μ + a) := by nlinarith
    have h3 : μ ≤ Real.sqrt ((a + b) * (μ + a)) :=
      calc μ = Real.sqrt (μ ^ 2) := (Real.sqrt_sq hμ_pos.le).symm
        _ ≤ Real.sqrt ((a + b) * (μ + a)) := Real.sqrt_le_sqrt h2
    linarith
  have hM_le : (qaeGridSize a b μ ε : ℝ) ≤ 28 * R := by
    have h1 := qaeGridSize_le (a := a) (b := b) (L := μ) (ε := ε) (by positivity)
    have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d4]
    have hrew : 4 * Real.pi * Real.sqrt ((a + b) * (μ + a)) / (ε * μ) = 4 * Real.pi * R := by
      simp only [R]; ring
    rw [hrew] at h1
    nlinarith
  have hqueries : (expectationQueryCount a b μ ε δ : ℝ) ≤
      1500 * (Real.logb 2 (1 / δ) * Real.sqrt ((a + b) * (μ + a)) / (ε * μ)) := by
    unfold expectationQueryCount
    have hle1 : 2 * medianPairs δ * (2 * qaeGridSize a b μ ε - 1) ≤
        4 * medianPairs δ * qaeGridSize a b μ ε := by
      have hsub : 2 * qaeGridSize a b μ ε - 1 ≤ 2 * qaeGridSize a b μ ε := Nat.sub_le _ _
      calc 2 * medianPairs δ * (2 * qaeGridSize a b μ ε - 1)
          ≤ 2 * medianPairs δ * (2 * qaeGridSize a b μ ε) := Nat.mul_le_mul_left _ hsub
        _ = 4 * medianPairs δ * qaeGridSize a b μ ε := by ring
    have hle2 : ((2 * medianPairs δ * (2 * qaeGridSize a b μ ε - 1) : ℕ) : ℝ) ≤
        4 * (medianPairs δ : ℝ) * (qaeGridSize a b μ ε : ℝ) := by
      exact_mod_cast hle1
    have hprod : 4 * (medianPairs δ : ℝ) * (qaeGridSize a b μ ε : ℝ) ≤
        4 * (10 * Real.logb 2 (1 / δ)) * (28 * R) := by
      have h1 := mul_le_mul hmed_le hM_le (by positivity) (by positivity)
      linarith
    have hrewR : Real.logb 2 (1 / δ) * R =
        Real.logb 2 (1 / δ) * Real.sqrt ((a + b) * (μ + a)) / (ε * μ) := by
      simp only [R]; ring
    rw [← hrewR]
    nlinarith [mul_nonneg (show 0 ≤ Real.logb 2 (1 / δ) by linarith) (show 0 ≤ R by linarith)]
  have hqubits : (expectationQubitCount O.qubits a b μ ε : ℝ) ≤
      (O.qubits : ℝ) + Real.logb 2 ((a + b) / (ε * μ)) + 8 := by
    unfold expectationQubitCount
    push_cast
    have hR_le : R ≤ (a + b) / (ε * μ) := by
      simp only [R]
      refine div_le_div_of_nonneg_right ?_ (mul_pos hε0 hμ_pos).le
      rw [Real.sqrt_le_left hab.le]
      nlinarith
    have hpow_le : (2 : ℝ) ^ qaePrecisionExp a b μ ε ≤ 28 * ((a + b) / (ε * μ)) := by
      calc (2 : ℝ) ^ qaePrecisionExp a b μ ε
          = (qaeGridSize a b μ ε : ℝ) := by unfold qaeGridSize; norm_cast
        _ ≤ 28 * R := hM_le
        _ ≤ 28 * ((a + b) / (ε * μ)) := mul_le_mul_of_nonneg_left hR_le (by norm_num)
    have hlog_exp : (qaePrecisionExp a b μ ε : ℝ) ≤
        Real.logb 2 ((a + b) / (ε * μ)) + 5 := by
      have h1 : Real.logb 2 ((2 : ℝ) ^ qaePrecisionExp a b μ ε) ≤
          Real.logb 2 (28 * ((a + b) / (ε * μ))) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_mul (by norm_num) (div_pos hab (mul_pos hε0 hμ_pos)).ne'] at h1
      have hlog28 : Real.logb 2 28 ≤ 5 := by
        calc Real.logb 2 28 ≤ Real.logb 2 ((2 : ℝ) ^ (5 : ℕ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
          _ = 5 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      linarith
    linarith
  exact ⟨happrox, hqueries, hqubits⟩

end Papers.arxiv_2604_18014
