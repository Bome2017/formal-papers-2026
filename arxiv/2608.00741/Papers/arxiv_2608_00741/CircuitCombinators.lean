module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.QuantumOracle

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Oracle Circuit Composition and Probability Combinators

This module provides reusable circuit composition and finite-probability combinators on top of
`QuantumOracleCircuit`:

- `QuantumOracleCircuit.exists_pad`: pads any circuit `C` with `C.queries ≤ T` to exact query
  count `T` on the same workspace `W` with identical final state vector `run U`.
- `QuantumOracleCircuit.exists_seq_var`: adaptively composes a first-stage circuit `C₁` with a
  second-stage family `C₂ x₁` whose workspace type `W₂ x₁` and query count `≤ T₂` may depend on
  the first-stage outcome `x₁`.
- `pmf_map_toOuterMeasure_toReal` and `pmf_sigmaBind_bad_le`: finite-probability pushforward and
  conditional union-bound helpers.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Finite Probability Pushforward and Conditional Union Bound -/

/-- Pushing a finite PMF forward along `f` pulls back event probabilities. -/
theorem pmf_map_toOuterMeasure_toReal {α β : Type*} [Finite α] [Finite β]
    (μ : PMF α) (f : α → β) (E : Set β) :
    ((μ.map f).toOuterMeasure E).toReal = (μ.toOuterMeasure (f ⁻¹' E)).toReal := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have _ : Fintype β := Fintype.ofFinite β
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hterm : ∀ b : β, ((μ.map f) b).toReal = ∑ a : α, if b = f a then (μ a).toReal else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hterm]
  calc ∑ b : β, (if b ∈ E then ∑ a : α, if b = f a then (μ a).toReal else 0 else 0)
      = ∑ b : β, ∑ a : α, if b = f a ∧ b ∈ E then (μ a).toReal else 0 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : b ∈ E <;> simp [hb]
    _ = ∑ a : α, ∑ b : β, if b = f a ∧ b ∈ E then (μ a).toReal else 0 := Finset.sum_comm
    _ = ∑ a : α, if a ∈ f ⁻¹' E then (μ a).toReal else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single (f a)]
        · simp [Set.mem_preimage]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Pointwise mass of a sigma-paired `PMF.bind`. -/
theorem pmf_sigmaBind_apply_toReal {α : Type*} [Finite α]
    {β : α → Type*} [∀ a, Finite (β a)]
    (μ : PMF α) (K : ∀ a, PMF (β a)) (p : Σ a, β a) :
    ((μ.bind fun a ↦ (K a).map fun b ↦ (⟨a, b⟩ : Σ a, β a)) p).toReal =
      (μ p.1).toReal * (K p.1 p.2).toReal := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have _ : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rcases p with ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [ENNReal.toReal_mul]
    · intro b' _ hb'
      have hne : (⟨a, b⟩ : Σ x, β x) ≠ ⟨a, b'⟩ := fun h ↦ by
        cases h; exact hb' rfl
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    have hz : ((K a').map fun b' ↦ (⟨a', b'⟩ : Σ x, β x)) ⟨a, b⟩ = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      have hne : (⟨a, b⟩ : Σ x, β x) ≠ ⟨a', b'⟩ := fun h ↦ ha' (congrArg Sigma.fst h).symm
      simp [hne]
    rw [hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conditional union bound for a sigma-paired `PMF.bind`:
if `Pr_{a ~ μ}[¬ Good a] ≤ p₁` and `∀ a, Good a → Pr_{b ~ K a}[Bad ⟨a, b⟩] ≤ p₂`,
then `Pr_{q ~ bind}[Bad q] ≤ p₁ + p₂`. -/
theorem pmf_sigmaBind_bad_le {α : Type*} [Finite α]
    {β : α → Type*} [∀ a, Finite (β a)]
    (μ : PMF α) (K : ∀ a, PMF (β a))
    (Good : α → Prop) (Bad : (Σ a, β a) → Prop) {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂)
    (h1 : (μ.toOuterMeasure {a | ¬ Good a}).toReal ≤ p₁)
    (h2 : ∀ a, Good a → ((K a).toOuterMeasure {b | Bad ⟨a, b⟩}).toReal ≤ p₂) :
    ((μ.bind fun a ↦ (K a).map fun b ↦ (⟨a, b⟩ : Σ x, β x)).toOuterMeasure
        {q | Bad q}).toReal ≤ p₁ + p₂ := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have _ : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_sigma]
  simp_rw [Set.mem_ofPred_eq, pmf_sigmaBind_apply_toReal]
  have hslice : ∀ a : α,
      ∑ b : β a, (if Bad ⟨a, b⟩ then (μ a).toReal * (K a b).toReal else 0) ≤
        (if ¬ Good a then (μ a).toReal else 0) + (μ a).toReal * p₂ := by
    intro a
    by_cases hg : Good a
    · simp only [hg, not_true_eq_false, ite_false, zero_add]
      have hmul : ∑ b : β a, (if Bad ⟨a, b⟩ then (μ a).toReal * (K a b).toReal else 0) =
          (μ a).toReal * ((K a).toOuterMeasure {b | Bad ⟨a, b⟩}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by by_cases hb : Bad ⟨a, b⟩ <;> simp [hb]
      rw [hmul]
      exact mul_le_mul_of_nonneg_left (h2 a hg) ENNReal.toReal_nonneg
    · simp only [hg, not_false_eq_true, ite_true]
      have hle : ∑ b : β a, (if Bad ⟨a, b⟩ then (μ a).toReal * (K a b).toReal else 0) ≤
          (μ a).toReal := by
        calc ∑ b : β a, (if Bad ⟨a, b⟩ then (μ a).toReal * (K a b).toReal else 0)
            ≤ ∑ b : β a, (μ a).toReal * (K a b).toReal :=
              Finset.sum_le_sum fun b _ ↦ by
                split_ifs <;> [exact le_rfl; exact mul_nonneg ENNReal.toReal_nonneg
                  ENNReal.toReal_nonneg]
          _ = (μ a).toReal * ∑ b : β a, (K a b).toReal := (Finset.mul_sum _ _ _).symm
          _ = (μ a).toReal := by rw [Cslib.Probability.PMF.sum_toReal, mul_one]
      linarith [mul_nonneg (ENNReal.toReal_nonneg (a := μ a)) hp₂]
  calc ∑ a : α, ∑ b : β a, (if Bad ⟨a, b⟩ then (μ a).toReal * (K a b).toReal else 0)
      ≤ ∑ a : α, ((if ¬ Good a then (μ a).toReal else 0) + (μ a).toReal * p₂) :=
        Finset.sum_le_sum fun a _ ↦ hslice a
    _ = (μ.toOuterMeasure {a | ¬ Good a}).toReal + p₂ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ by by_cases h : ¬ Good a <;> simp [h]
    _ ≤ p₁ + p₂ := by linarith

/-! ### Padding and Heterogeneous-Workspace Sequential Composition -/

/-- Any `QuantumOracleCircuit S W` witnesses `Nonempty (S × OracleMode × W)`. -/
theorem QuantumOracleCircuit.nonempty_state {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) : Nonempty (S × OracleMode × W) := by
  by_contra h
  have h0 : ‖C.init‖ = 0 := by
    rw [EuclideanSpace.norm_eq]
    have : IsEmpty (S × OracleMode × W) := not_nonempty_iff.mp h
    simp
  linarith [C.init_norm]

/-- Pad a `QuantumOracleCircuit S W` with `C.queries ≤ T` to exact query count `T` on the same
workspace `W`, preserving `run U` identically for every oracle `U`. -/
theorem QuantumOracleCircuit.exists_pad {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (T : ℕ) (hT : C.queries ≤ T) :
    ∃ C' : QuantumOracleCircuit S W,
      C'.queries = T ∧
      ∀ U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S, C'.run U = C.run U := by
  classical
  let pad : ℕ := T - C.queries
  by_cases hpad0 : pad = 0
  · have hEq : C.queries = T := by omega
    refine ⟨{
      queries := T
      init := C.init
      init_norm := C.init_norm
      step := fun idx ↦ C.step ⟨idx.1, by omega⟩
      final := C.final }, rfl, fun U ↦ ?_⟩
    have hpref : ∀ (t : ℕ) (ht : t ≤ T),
        ({ queries := T, init := C.init, init_norm := C.init_norm,
           step := fun idx ↦ C.step ⟨idx.1, by omega⟩,
           final := C.final } : QuantumOracleCircuit S W).runPrefix U t ht =
          C.runPrefix U t (by omega) := by
      intro t
      induction t with
      | zero => intro _; rw [runPrefix_zero, runPrefix_zero]
      | succ t ih =>
        intro ht
        rw [runPrefix_succ, runPrefix_succ, ih (Nat.le_of_succ_le ht)]
    rw [run_eq, run_eq, hpref T le_rfl]
    exact congrArg C.final (C.runPrefix_congr U hEq.symm (by omega) le_rfl)
  · obtain ⟨⟨s₀, _, w₀⟩⟩ := C.nonempty_state
    obtain ⟨prepInit, hprep⟩ := exists_unitary_map_unit (ket (s₀, OracleMode.id, w₀)) C.init
      (norm_ket _) C.init_norm
    by_cases hq0 : C.queries = 0
    · let C' : QuantumOracleCircuit S W := {
        queries := T
        init := ket (s₀, OracleMode.id, w₀)
        init_norm := norm_ket _
        step := fun _ ↦ LinearIsometryEquiv.refl ℂ _
        final := prepInit.trans C.final }
      refine ⟨C', rfl, fun U ↦ ?_⟩
      have hinv : ∀ (t : ℕ) (ht : t ≤ T), C'.runPrefix U t ht = ket (s₀, OracleMode.id, w₀) := by
        intro t
        induction t with
        | zero => intro _; rw [runPrefix_zero]
        | succ t ih =>
          intro ht
          rw [runPrefix_succ, ih (Nat.le_of_succ_le ht)]
          change oracleCall U (ket (s₀, OracleMode.id, w₀)) = ket (s₀, OracleMode.id, w₀)
          rw [show ket (s₀, OracleMode.id, w₀) = prodState (ket s₀) (ket (OracleMode.id, w₀))
            from (prodState_ket _ _).symm, oracleCall_prodState_ket, prodState_ket]
      rw [run_eq, run_eq, hinv T le_rfl]
      change C.final (prepInit (ket (s₀, OracleMode.id, w₀))) = _
      rw [hprep, C.runPrefix_congr U hq0 le_rfl (by omega), runPrefix_zero]
    · have hqpos : 1 ≤ C.queries := Nat.pos_of_ne_zero hq0
      let C' : QuantumOracleCircuit S W := {
        queries := T
        init := ket (s₀, OracleMode.id, w₀)
        init_norm := norm_ket _
        step := fun idx ↦
          if idx.1 < pad then LinearIsometryEquiv.refl ℂ _
          else if idx.1 = pad then prepInit.trans (C.step ⟨0, hqpos⟩)
          else C.step ⟨idx.1 - pad, by omega⟩
        final := C.final }
      refine ⟨C', rfl, fun U ↦ ?_⟩
      have hC'q : C'.queries = T := rfl
      have hpad_inv : ∀ (t : ℕ) (ht : t ≤ pad),
          C'.runPrefix U t (by rw [hC'q]; omega) = ket (s₀, OracleMode.id, w₀) := by
        intro t
        induction t with
        | zero => intro _; rw [runPrefix_zero]
        | succ t ih =>
          intro ht
          rw [runPrefix_succ, ih (Nat.le_of_succ_le ht)]
          have hlt : t < pad := ht
          have hst : C'.step ⟨t, by rw [hC'q]; omega⟩ = LinearIsometryEquiv.refl ℂ _ := by
            simp [C', hlt]
          rw [hst, LinearIsometryEquiv.coe_refl, id_eq]
          rw [show ket (s₀, OracleMode.id, w₀) = prodState (ket s₀) (ket (OracleMode.id, w₀))
            from (prodState_ket _ _).symm, oracleCall_prodState_ket, prodState_ket]
      have hmain : ∀ (j : ℕ) (hj : j ≤ C.queries), 1 ≤ j →
          C'.runPrefix U (pad + j) (by rw [hC'q]; omega) = C.runPrefix U j hj := by
        intro j
        induction j with
        | zero => intro _ h; omega
        | succ j ih =>
          intro hj _
          have hadd : pad + (j + 1) = (pad + j) + 1 := by ring
          rw [C'.runPrefix_congr U hadd (by rw [hC'q]; omega) (by rw [hC'q]; omega),
            runPrefix_succ, runPrefix_succ]
          by_cases hj0 : j = 0
          · subst hj0
            simp only [Nat.add_zero]
            rw [hpad_inv pad le_rfl]
            have hst : C'.step ⟨pad, by rw [hC'q]; omega⟩ = prepInit.trans (C.step ⟨0, hqpos⟩) := by
              simp [C']
            rw [hst, LinearIsometryEquiv.trans_apply, hprep, runPrefix_zero]
          · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
            rw [ih (Nat.le_of_succ_le hj) hj1]
            have hnotlt : ¬ (pad + j < pad) := by omega
            have hne : pad + j ≠ pad := by omega
            have hsub : pad + j - pad = j := by omega
            have hst : C'.step ⟨pad + j, by rw [hC'q]; omega⟩ = C.step ⟨j, hj⟩ := by
              simp only [C', hnotlt, hne, ite_false]
              congr 1; exact Fin.ext hsub
            rw [hst]
      rw [run_eq, run_eq]
      have htot : C'.queries = pad + C.queries := by change T = pad + C.queries; omega
      rw [C'.runPrefix_congr U htot le_rfl (htot ▸ le_rfl), hmain C.queries le_rfl hqpos]

/-- Adaptive sequential composition with a heterogeneous second-stage workspace `W₂ x₁` and
bounded query counts `(C₂ x₁).queries ≤ T₂`. -/
theorem QuantumOracleCircuit.exists_seq_var {S W₁ : Type} [Fintype S] [Fintype W₁]
    (C₁ : QuantumOracleCircuit S W₁) (T₂ : ℕ)
    (W₂ : S × OracleMode × W₁ → Type) [∀ x₁, Fintype (W₂ x₁)]
    (C₂ : ∀ x₁, QuantumOracleCircuit S (W₂ x₁))
    (hT₂ : ∀ x₁, (C₂ x₁).queries ≤ T₂) :
    ∃ (W : Type) (_ : Fintype W) (C : QuantumOracleCircuit S W)
      (out : S × OracleMode × W → Σ x₁ : S × OracleMode × W₁, S × OracleMode × W₂ x₁),
      C.queries = C₁.queries + T₂ ∧
      ∀ U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S,
        (C.outputDist U).map out =
          (C₁.outputDist U).bind fun x₁ ↦
            ((C₂ x₁).outputDist U).map fun x₂ ↦ (⟨x₁, x₂⟩ : Σ x₁, S × OracleMode × W₂ x₁) := by
  classical
  -- Pad each `C₂ x₁` to exact query count `T₂`
  have hpad_ex : ∀ x₁, ∃ C' : QuantumOracleCircuit S (W₂ x₁),
      C'.queries = T₂ ∧ ∀ U, C'.run U = (C₂ x₁).run U := fun x₁ ↦
    (C₂ x₁).exists_pad T₂ (hT₂ x₁)
  choose C₂p hq₂p hrun₂p using hpad_ex
  let W₂tot : Type := Σ x₁ : S × OracleMode × W₁, W₂ x₁
  have hneW₂tot : Nonempty W₂tot := by
    obtain ⟨x₀⟩ := C₁.nonempty_state
    obtain ⟨⟨_, _, w₀⟩⟩ := (C₂ x₀).nonempty_state
    exact ⟨⟨x₀, w₀⟩⟩
  let embedVec (x₁ : S × OracleMode × W₁)
      (ψ : EuclideanSpace ℂ (S × OracleMode × W₂ x₁)) :
      EuclideanSpace ℂ (S × OracleMode × W₂tot) :=
    WithLp.toLp 2 fun ⟨s, m, ⟨y, w⟩⟩ ↦ if h : y = x₁ then ψ.ofLp (s, m, h ▸ w) else 0
  let liftV (x₁ : S × OracleMode × W₁)
      (V : EuclideanSpace ℂ (S × OracleMode × W₂ x₁) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S × OracleMode × W₂ x₁)) :
      EuclideanSpace ℂ (S × OracleMode × W₂tot) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S × OracleMode × W₂tot) :=
    { toFun := fun φ ↦ WithLp.toLp 2 fun ⟨s, m, ⟨y, w⟩⟩ ↦
        if h : y = x₁ then
          (V (WithLp.toLp 2 fun ⟨s', m', w'⟩ ↦ φ.ofLp (s', m', ⟨x₁, w'⟩))).ofLp (s, m, h ▸ w)
        else φ.ofLp (s, m, ⟨y, w⟩)
      map_add' := fun φ₁ φ₂ ↦ by
        ext ⟨s, m, ⟨y, w⟩⟩
        by_cases h : y = x₁
        · subst h
          have ha : (WithLp.toLp 2 fun p : S × OracleMode × W₂ y ↦
              (φ₁ + φ₂).ofLp (p.1, p.2.1, ⟨y, p.2.2⟩)) =
              (WithLp.toLp 2 fun p ↦ φ₁.ofLp (p.1, p.2.1, ⟨y, p.2.2⟩)) +
              (WithLp.toLp 2 fun p ↦ φ₂.ofLp (p.1, p.2.1, ⟨y, p.2.2⟩)) := rfl
          simp only [PiLp.add_apply, dite_true]
          change (V (WithLp.toLp 2 fun p ↦ (φ₁ + φ₂).ofLp (p.1, p.2.1, ⟨y, p.2.2⟩))).ofLp
            (s, m, w) = _
          rw [ha, map_add]; rfl
        · simp [h]
      map_smul' := fun c φ ↦ by
        ext ⟨s, m, ⟨y, w⟩⟩
        by_cases h : y = x₁
        · subst h
          have hs : (WithLp.toLp 2 fun p : S × OracleMode × W₂ y ↦
              (c • φ).ofLp (p.1, p.2.1, ⟨y, p.2.2⟩)) =
              c • (WithLp.toLp 2 fun p ↦ φ.ofLp (p.1, p.2.1, ⟨y, p.2.2⟩)) := rfl
          simp only [PiLp.smul_apply, RingHom.id_apply, dite_true]
          change (V (WithLp.toLp 2 fun p ↦ (c • φ).ofLp (p.1, p.2.1, ⟨y, p.2.2⟩))).ofLp
            (s, m, w) = _
          rw [hs, map_smul]; rfl
        · simp [h]
      invFun := fun φ ↦ WithLp.toLp 2 fun ⟨s, m, ⟨y, w⟩⟩ ↦
        if h : y = x₁ then
          (V.symm (WithLp.toLp 2 fun ⟨s', m', w'⟩ ↦ φ.ofLp (s', m', ⟨x₁, w'⟩))).ofLp (s, m, h ▸ w)
        else φ.ofLp (s, m, ⟨y, w⟩)
      left_inv := fun φ ↦ by
        ext ⟨s, m, ⟨y, w⟩⟩
        by_cases h : y = x₁
        · subst h
          simp only [dite_true]
          have hrestr : (WithLp.toLp 2 fun x : S × OracleMode × W₂ y ↦
              (V (WithLp.toLp 2 fun q ↦ φ.ofLp (q.1, q.2.1, ⟨y, q.2.2⟩))).ofLp
                (x.1, x.2.1, x.2.2)) =
              V (WithLp.toLp 2 fun q ↦ φ.ofLp (q.1, q.2.1, ⟨y, q.2.2⟩)) := by
            ext ⟨s', m', w'⟩; rfl
          rw [hrestr, V.symm_apply_apply]
        · simp [h]
      right_inv := fun φ ↦ by
        ext ⟨s, m, ⟨y, w⟩⟩
        by_cases h : y = x₁
        · subst h
          simp only [dite_true]
          have hrestr : (WithLp.toLp 2 fun x : S × OracleMode × W₂ y ↦
              (V.symm (WithLp.toLp 2 fun q ↦ φ.ofLp (q.1, q.2.1, ⟨y, q.2.2⟩))).ofLp
                (x.1, x.2.1, x.2.2)) =
              V.symm (WithLp.toLp 2 fun q ↦ φ.ofLp (q.1, q.2.1, ⟨y, q.2.2⟩)) := by
            ext ⟨s', m', w'⟩; rfl
          rw [hrestr, V.apply_symm_apply]
        · simp [h]
      norm_map' := fun φ ↦ by
        change ‖WithLp.toLp 2 fun p : S × OracleMode × W₂tot ↦ _‖ = ‖φ‖
        have hsq : ‖WithLp.toLp 2 fun p : S × OracleMode × W₂tot ↦
            if h : p.2.2.1 = x₁ then
              (V (WithLp.toLp 2 fun ⟨s', m', w'⟩ ↦ φ.ofLp (s', m', ⟨x₁, w'⟩))).ofLp
                (p.1, p.2.1, h ▸ p.2.2.2)
            else φ.ofLp p‖ ^ 2 = ‖φ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          have hsplit : ∀ f : (S × OracleMode × W₂tot) → ℝ,
              ∑ p, f p = ∑ y : S × OracleMode × W₁,
                ∑ s : S, ∑ m : OracleMode, ∑ w : W₂ y, f (s, m, ⟨y, w⟩) := fun f ↦ by
            have hsig : ∀ g : W₂tot → ℝ, ∑ q : W₂tot, g q = ∑ y, ∑ w : W₂ y, g ⟨y, w⟩ :=
              fun g ↦ Fintype.sum_sigma g
            conv_lhs =>
              rw [Fintype.sum_prod_type]
              arg 2; ext s; rw [Fintype.sum_prod_type]
              arg 2; ext m; rw [hsig]
            conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          rw [hsplit, hsplit]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases h : y = x₁
          · subst h
            have hV := congrArg (· ^ 2) (V.norm_map
              (WithLp.toLp 2 fun q : S × OracleMode × W₂ y ↦
                φ.ofLp (q.1, q.2.1, ⟨y, q.2.2⟩)))
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hV
            simp_rw [Fintype.sum_prod_type] at hV
            simpa using hV
          · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦
              Finset.sum_congr rfl fun w _ ↦ by simp [h]
        nlinarith [norm_nonneg (WithLp.toLp 2 fun p : S × OracleMode × W₂tot ↦
            if h : p.2.2.1 = x₁ then
              (V (WithLp.toLp 2 fun ⟨s', m', w'⟩ ↦ φ.ofLp (s', m', ⟨x₁, w'⟩))).ofLp
                (p.1, p.2.1, h ▸ p.2.2.2)
            else φ.ofLp p), norm_nonneg φ] }
  have hlift_embed : ∀ x₁ V ψ, liftV x₁ V (embedVec x₁ ψ) = embedVec x₁ (V ψ) := by
    intro x₁ V ψ
    ext ⟨s, m, ⟨y, w⟩⟩
    by_cases h : y = x₁
    · subst h
      have hrestr : (WithLp.toLp 2 fun q : S × OracleMode × W₂ y ↦
          (embedVec y ψ).ofLp (q.1, q.2.1, ⟨y, q.2.2⟩)) = ψ := by ext q; simp [embedVec]
      simp only [liftV, embedVec, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, dite_true]
    · simp [liftV, embedVec, h]
  have horacle_embed : ∀ x₁ U ψ, oracleCall U (embedVec x₁ ψ) = embedVec x₁ (oracleCall U ψ) := by
    intro x₁ U ψ
    have hbasis : ∀ (s : S) (m : OracleMode) (w : W₂ x₁),
        oracleCall U (embedVec x₁ (ket (s, m, w))) =
          embedVec x₁ (oracleCall U (ket (s, m, w))) := by
      intro s m w
      have h1 : embedVec x₁ (ket (s, m, w)) = prodState (ket s) (ket (m, (⟨x₁, w⟩ : W₂tot))) := by
        ext ⟨s', m', ⟨y, w'⟩⟩
        by_cases h : y = x₁
        · subst h
          have hsig_eq : (⟨y, w'⟩ : W₂tot) = ⟨y, w⟩ ↔ w' = w := by
            constructor
            · intro hEq; cases hEq; rfl
            · rintro rfl; rfl
          simp only [embedVec, dite_true, prodState_apply, ket_apply, Prod.mk.injEq, hsig_eq]
          by_cases h1 : s' = s <;> by_cases h2 : m' = m <;> by_cases h3 : w' = w <;>
            simp [h1, h2, h3]
        · simp only [embedVec, h, dite_false, prodState_apply, ket_apply, Prod.mk.injEq]
          have hne : (⟨y, w'⟩ : W₂tot) ≠ ⟨x₁, w⟩ := fun hEq ↦ h (congrArg Sigma.fst hEq)
          simp [hne]
      have h2 : ket (s, m, w) = prodState (ket s) (ket (m, w)) := (prodState_ket _ _).symm
      rw [h1, oracleCall_prodState_ket, h2, oracleCall_prodState_ket]
      ext ⟨s', m', ⟨y, w'⟩⟩
      by_cases h : y = x₁
      · subst h
        have hsig_eq : (⟨y, w'⟩ : W₂tot) = ⟨y, w⟩ ↔ w' = w := by
          constructor
          · intro hEq; cases hEq; rfl
          · rintro rfl; rfl
        simp only [embedVec, dite_true, prodState_apply, ket_apply, Prod.mk.injEq, hsig_eq]
      · simp only [embedVec, h, dite_false, prodState_apply, ket_apply, Prod.mk.injEq]
        have hne : (⟨y, w'⟩ : W₂tot) ≠ ⟨x₁, w⟩ := fun hEq ↦ h (congrArg Sigma.fst hEq)
        simp [hne]
    have hsum_e : ∀ (ι : Type) [Fintype ι] (f : ι → EuclideanSpace ℂ (S × OracleMode × W₂ x₁)),
        embedVec x₁ (∑ i : ι, f i) = ∑ i : ι, embedVec x₁ (f i) := fun ι _ f ↦ by
      ext ⟨s, m, ⟨y, w⟩⟩; simp only [embedVec, ofLp_sum]
      by_cases h : y = x₁ <;> simp [h]
    have hsmul_e : ∀ (a : ℂ) (u : EuclideanSpace ℂ (S × OracleMode × W₂ x₁)),
        embedVec x₁ (a • u) = a • embedVec x₁ u := fun a u ↦ by
      ext ⟨s, m, ⟨y, w⟩⟩; by_cases h : y = x₁ <;> simp [embedVec, h]
    calc oracleCall U (embedVec x₁ ψ)
        = oracleCall U (embedVec x₁ (∑ p, ψ.ofLp p • ket p)) := by rw [sum_smul_ket ψ]
      _ = ∑ p, ψ.ofLp p • oracleCall U (embedVec x₁ (ket p)) := by
          rw [hsum_e]; simp only [hsmul_e, map_sum, map_smul]
      _ = ∑ p, ψ.ofLp p • embedVec x₁ (oracleCall U (ket p)) :=
          Finset.sum_congr rfl fun p _ ↦ by rw [hbasis p.1 p.2.1 p.2.2]
      _ = embedVec x₁ (oracleCall U (∑ p, ψ.ofLp p • ket p)) := by
          rw [map_sum, hsum_e]; simp only [map_smul, hsmul_e]
      _ = embedVec x₁ (oracleCall U ψ) := by rw [sum_smul_ket ψ]
  let embedC (x₁ : S × OracleMode × W₁) : QuantumOracleCircuit S W₂tot :=
    { queries := T₂
      init := embedVec x₁ (C₂p x₁).init
      init_norm := by
        have hsq : ‖embedVec x₁ (C₂p x₁).init‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsplit : ∑ p : S × OracleMode × W₂tot, ‖(embedVec x₁ (C₂p x₁).init).ofLp p‖ ^ 2 =
              ∑ y : S × OracleMode × W₁, ∑ s : S, ∑ m : OracleMode, ∑ w : W₂ y,
                ‖(embedVec x₁ (C₂p x₁).init).ofLp (s, m, ⟨y, w⟩)‖ ^ 2 := by
            have hsig : ∀ g : W₂tot → ℝ, ∑ q : W₂tot, g q = ∑ y, ∑ w : W₂ y, g ⟨y, w⟩ :=
              fun g ↦ Fintype.sum_sigma g
            conv_lhs =>
              rw [Fintype.sum_prod_type]
              arg 2; ext s; rw [Fintype.sum_prod_type]
              arg 2; ext m; rw [hsig]
            conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          rw [hsplit, Finset.sum_eq_single x₁]
          · have h1 := congrArg (· ^ 2) (C₂p x₁).init_norm
            rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
            simp_rw [Fintype.sum_prod_type] at h1
            simpa [embedVec] using h1
          · intro y _ hy
            exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ by simp [embedVec, hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        nlinarith [norm_nonneg (embedVec x₁ (C₂p x₁).init)]
      step := fun idx ↦ liftV x₁ ((C₂p x₁).step ⟨idx.1, by rw [hq₂p x₁]; exact idx.2⟩)
      final := liftV x₁ (C₂p x₁).final }
  have hembed_run : ∀ x₁ U, (embedC x₁).run U = embedVec x₁ ((C₂ x₁).run U) := by
    intro x₁ U
    have hpref : ∀ (t : ℕ) (ht : t ≤ T₂),
        (embedC x₁).runPrefix U t ht =
          embedVec x₁ ((C₂p x₁).runPrefix U t (by rw [hq₂p x₁]; exact ht)) := by
      intro t
      induction t with
      | zero => intro _; rw [runPrefix_zero, runPrefix_zero]
      | succ t ih =>
        intro ht
        rw [runPrefix_succ, runPrefix_succ, ih (Nat.le_of_succ_le ht)]
        change oracleCall U (liftV x₁ ((C₂p x₁).step ⟨t, _⟩)
          (embedVec x₁ ((C₂p x₁).runPrefix U t _))) = _
        rw [hlift_embed, horacle_embed]
    rw [run_eq, hpref T₂ le_rfl, ← hrun₂p x₁ U, run_eq]
    change liftV x₁ (C₂p x₁).final (embedVec x₁ ((C₂p x₁).runPrefix U T₂ _)) = _
    rw [hlift_embed]
    exact congrArg (embedVec x₁ ∘ (C₂p x₁).final)
      ((C₂p x₁).runPrefix_congr U (hq₂p x₁).symm _ le_rfl)
  have : Nonempty S := ⟨(Classical.choice C₁.nonempty_state).1⟩
  have : Nonempty W₁ := ⟨(Classical.choice C₁.nonempty_state).2.2⟩
  obtain ⟨Cseq, outseq, hqseq, houtseq⟩ :=
    QuantumOracleCircuit.exists_seq C₁ T₂ embedC (fun _ ↦ rfl)
  -- Default fallback element in `W₂ x₁` for the zero-mass off-diagonal branch of `out`
  let defW₂ (x₁ : S × OracleMode × W₁) : W₂ x₁ :=
    (Classical.choice (C₂ x₁).nonempty_state).2.2
  let out : S × OracleMode × (W₁ × (S × OracleMode × W₂tot)) →
      Σ x₁ : S × OracleMode × W₁, S × OracleMode × W₂ x₁ := fun z ↦
    let p := outseq z
    if h : p.2.2.2.1 = p.1 then ⟨p.1, (p.2.1, p.2.2.1, h ▸ p.2.2.2.2)⟩
    else ⟨p.1, (p.2.1, p.2.2.1, defW₂ p.1)⟩
  refine ⟨W₁ × (S × OracleMode × W₂tot), inferInstance, Cseq, out, hqseq, fun U ↦ ?_⟩
  let proj : ((S × OracleMode × W₁) × (S × OracleMode × W₂tot)) →
      Σ x₁ : S × OracleMode × W₁, S × OracleMode × W₂ x₁ := fun p ↦
    if h : p.2.2.2.1 = p.1 then ⟨p.1, (p.2.1, p.2.2.1, h ▸ p.2.2.2.2)⟩
    else ⟨p.1, (p.2.1, p.2.2.1, defW₂ p.1)⟩
  have hcomp : out = proj ∘ outseq := rfl
  rw [hcomp, ← PMF.map_comp, houtseq U, PMF.map_bind]
  ext ⟨a, s, m, w⟩
  simp only [PMF.bind_apply, PMF.map_comp, tsum_fintype]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  by_cases hx : x₁ = a
  · subst hx
    congr 1
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    rw [Finset.sum_eq_single (s, m, (⟨x₁, w⟩ : W₂tot))]
    · rw [Finset.sum_eq_single (s, m, w)]
      · simp only [proj, ite_true]
        rw [QuantumOracleCircuit.outputDist_apply, QuantumOracleCircuit.outputDist_apply,
          hembed_run x₁ U]
        simp [embedVec]
      · intro x₂ _ hx₂; simp [hx₂.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x₂ _ hx₂
      rcases x₂ with ⟨s', m', ⟨y, w'⟩⟩
      by_cases hy : y = x₁
      · subst hy
        have hne : (⟨y, (s, m, w)⟩ : Σ x, S × OracleMode × W₂ x) ≠
            proj (y, (s', m', ⟨y, w'⟩)) := by
          simp only [proj, dite_true]
          intro hEq
          cases hEq
          exact hx₂ rfl
        simp [hne]
      · have hz : (embedC x₁).outputDist U (s', m', ⟨y, w'⟩) = 0 := by
          rw [QuantumOracleCircuit.outputDist_apply, hembed_run x₁ U]
          simp [embedVec, hy]
        simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hL : (((embedC x₁).outputDist U).map (proj ∘ fun x₂ ↦ (x₁, x₂))) ⟨a, (s, m, w)⟩ = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun y₂ _ ↦ ?_
      have hne : (⟨a, (s, m, w)⟩ : Σ x, S × OracleMode × W₂ x) ≠ proj (x₁, y₂) := by
        intro hEq
        have hf : a = (proj (x₁, y₂)).1 := congrArg Sigma.fst hEq
        have hpf : (proj (x₁, y₂)).1 = x₁ := by dsimp [proj]; split_ifs <;> rfl
        exact hx (hf.trans hpf).symm
      simp [hne]
    have hR : (((C₂ x₁).outputDist U).map fun x₂ ↦
        (⟨x₁, x₂⟩ : Σ x, S × OracleMode × W₂ x)) ⟨a, (s, m, w)⟩ = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun x₂ _ ↦ ?_
      have hne : (⟨a, (s, m, w)⟩ : Σ x, S × OracleMode × W₂ x) ≠ ⟨x₁, x₂⟩ := fun hEq ↦
        hx (congrArg Sigma.fst hEq).symm
      simp [hne]
    rw [hL, hR]

end Papers.arxiv_2608_00741
