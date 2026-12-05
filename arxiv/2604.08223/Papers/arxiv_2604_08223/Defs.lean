module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, "The Quantum Query
   Complexity of Finding a Tarski Fixed Point on the 2D Grid", arXiv:2604.08223,
   https://arxiv.org/abs/2604.08223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.GeneralizedSearchComposition

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions: Grid Tarski Problem, XOR Quantum Query Model, and Ordered Search

This module formalizes the foundational definitions of Reed Phillips, *The Quantum Query Complexity
of Finding a Tarski Fixed Point on the 2D Grid* (`arXiv:2604.08223`), Sections 1, 3, 4.1, and 4.2:

1. **Grid lattice and `TARSKI(n, k)`** (`main.tex:43-59`):
   - `GridLattice n k := Fin k → Fin n` equipped with the coordinatewise product partial order.
   - `IsTarskiFixedPoint`, `MonotoneGridFns`, `exists_tarskiFixedPoint` (finite Knaster–Tarski),
     `UniqueTarskiDomain`, `uniqueTarskiFn`, and `tarskiSpectralAdversary`.
2. **Bitwise-XOR quantum query model** (`main.tex:115-139`, Eqs. `(3)`–`(4)`):
   - `xorPerm`, `xorOracleStep`, `XorQuantumAlgorithm`, `exists_full_query_xorAlgorithm`,
     `quantumQueryComplexityRel`, `quantumQueryComplexity`,
     `boundedErrorQuantumQueryComplexity`, and `tarskiQuantumQueryComplexity`.
3. **Recall of spectral adversary, generalized search, and composition definitions**
   (`def:distinguisher-matrix`, `def:composite-function`, `def:generalized-search-function`,
   `def:uniform-adversary-matrix`, `def:tile-distinguisher-matrix`,
   `def:composition-adversary-matrix`, `main.tex:142-269`).
4. **Ordered search, hidden-symbol ordered search, and nested ordered search**
   (`OS_m`, `HSOS_m`, `NOS_{a, b}`, `main.tex:334-356`).
-/

public section

namespace Papers.arxiv_2604_08223

open Finset Function Matrix Cslib.Quantum PaperLib.Matrix PaperLib.Quantum

/-! ### 1. Grid Lattice and the `TARSKI(n, k)` Search Problem (`main.tex:43-59`) -/

/-- The `k`-dimensional grid lattice `\mathcal{L}_n^k = [n]^k`, modeled as `Fin k → Fin n` with
the coordinatewise product order `a ≤ b ↔ ∀ i, a i ≤ b i`. -/
abbrev GridLattice (n k : ℕ) : Type := Fin k → Fin n

/-- A vertex `x ∈ \mathcal{L}_n^k` is a Tarski fixed point of `f` if `f x = x`. -/
@[expose] def IsTarskiFixedPoint {n k : ℕ} (f : GridLattice n k → GridLattice n k)
    (x : GridLattice n k) : Prop :=
  Function.IsFixedPt f x

/-- Characterization of `IsTarskiFixedPoint` as `f x = x`. -/
@[simp]
theorem isTarskiFixedPoint_iff {n k : ℕ} (f : GridLattice n k → GridLattice n k)
    (x : GridLattice n k) :
    IsTarskiFixedPoint f x ↔ f x = x :=
  Iff.rfl

/-- The domain of all monotone grid functions `f : \mathcal{L}_n^k → \mathcal{L}_n^k`. -/
@[expose] def MonotoneGridFns (n k : ℕ) : Set (GridLattice n k → GridLattice n k) :=
  {f | Monotone f}

/-- **Finite Knaster–Tarski theorem on the grid lattice**: for `1 ≤ n`, every monotone function
`f : GridLattice n k → GridLattice n k` has at least one fixed point. -/
theorem exists_tarskiFixedPoint {n k : ℕ} (hn : 1 ≤ n)
    {f : GridLattice n k → GridLattice n k} (hf : Monotone f) :
    ∃ x : GridLattice n k, IsTarskiFixedPoint f x := by
  let bot : GridLattice n k := fun _ ↦ ⟨0, hn⟩
  have hchain : ∀ t : ℕ, f^[t] bot ≤ f^[t + 1] bot := by
    intro t
    induction t with
    | zero =>
      intro i
      exact Nat.zero_le (f bot i).val
    | succ t ih =>
      calc
        f^[t + 1] bot = f (f^[t] bot) := Function.iterate_succ_apply' f t bot
        _ ≤ f (f^[t + 1] bot) := hf ih
        _ = f^[t + 1 + 1] bot := (Function.iterate_succ_apply' f (t + 1) bot).symm
  let coordSum (x : GridLattice n k) : ℕ := ∑ i : Fin k, (x i).val
  have hsum_bound (x : GridLattice n k) : coordSum x ≤ k * (n - 1) := by
    calc
      coordSum x ≤ ∑ _i : Fin k, (n - 1) :=
        sum_le_sum fun i _ ↦ by have := (x i).isLt; omega
      _ = k * (n - 1) := by simp [sum_const]
  by_contra hno
  push Not at hno
  have hstrict : ∀ t : ℕ, t ≤ coordSum (f^[t] bot) := by
    intro t
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hle := hchain t
      have hne : f^[t + 1] bot ≠ f^[t] bot := by
        simpa [Function.iterate_succ_apply', IsTarskiFixedPoint, Function.IsFixedPt] using
          hno (f^[t] bot)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
      have hlt_i₀ : (f^[t] bot i₀).val < (f^[t + 1] bot i₀).val :=
        lt_of_le_of_ne (hle i₀) (fun h ↦ hi₀ (Fin.ext h.symm))
      have hsum_lt : coordSum (f^[t] bot) < coordSum (f^[t + 1] bot) :=
        sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, mem_univ i₀, hlt_i₀⟩
      omega
  have h1 := hstrict (k * n + 1)
  have h2 := hsum_bound (f^[k * n + 1] bot)
  have h3 : k * (n - 1) ≤ k * n := Nat.mul_le_mul_left k (Nat.sub_le n 1)
  omega

/-- Monotone grid functions `f : \mathcal{L}_n^k → \mathcal{L}_n^k` possessing a unique fixed
point (`main.tex:116`). -/
@[expose] def UniqueTarskiDomain (n k : ℕ) : Set (GridLattice n k → GridLattice n k) :=
  {f | Monotone f ∧ ∃! x : GridLattice n k, IsTarskiFixedPoint f x}

/-- The unique fixed point of `f ∈ UniqueTarskiDomain n k`. -/
@[expose] noncomputable def uniqueTarskiFn (n k : ℕ) (f : UniqueTarskiDomain n k) :
    GridLattice n k :=
  f.2.2.choose

/-- `uniqueTarskiFn n k f` is a fixed point of `f`. -/
theorem isTarskiFixedPoint_uniqueTarskiFn {n k : ℕ} (f : UniqueTarskiDomain n k) :
    IsTarskiFixedPoint f.1 (uniqueTarskiFn n k f) :=
  f.2.2.choose_spec.1

/-- Any fixed point of `f ∈ UniqueTarskiDomain n k` equals `uniqueTarskiFn n k f`. -/
theorem eq_uniqueTarskiFn_of_isTarskiFixedPoint {n k : ℕ} (f : UniqueTarskiDomain n k)
    {x : GridLattice n k} (hx : IsTarskiFixedPoint f.1 x) :
    x = uniqueTarskiFn n k f :=
  f.2.2.choose_spec.2 x hx

/-- The nonnegative spectral adversary bound `SA(TARSKI(n, k))` on unique-fixed-point monotone
instances (`main.tex:116`, `main.tex:589`). -/
@[expose] noncomputable def tarskiSpectralAdversary (n k : ℕ) : ℝ :=
  valueSpectralAdversary (UniqueTarskiDomain n k) (uniqueTarskiFn n k)

/-- Expression of `tarskiSpectralAdversary` as `valueSpectralAdversary` on `UniqueTarskiDomain`. -/
theorem tarskiSpectralAdversary_eq (n k : ℕ) :
    tarskiSpectralAdversary n k =
      valueSpectralAdversary (UniqueTarskiDomain n k) (uniqueTarskiFn n k) :=
  rfl

/-! ### 2. Bitwise-XOR Quantum Query Model (`main.tex:115-139`, Eqs. `(3)`–`(4)`) -/

/-- Involutive bitwise-XOR permutation `a ↦ a ⊕ v` on `B`-bit strings `Fin B → Bool`. -/
@[expose] def xorPerm {B : ℕ} (v : Fin B → Bool) : Equiv.Perm (Fin B → Bool) where
  toFun a j := xor (a j) (v j)
  invFun a j := xor (a j) (v j)
  left_inv a := by ext j; dsimp only; cases a j <;> cases v j <;> rfl
  right_inv a := by ext j; dsimp only; cases a j <;> cases v j <;> rfl

/-- Evaluation of `xorPerm v`. -/
@[simp]
theorem xorPerm_apply {B : ℕ} (v a : Fin B → Bool) (j : Fin B) :
    xorPerm v a j = xor (a j) (v j) :=
  rfl

/-- `(xorPerm v).symm` equals `xorPerm v`. -/
@[simp]
theorem xorPerm_symm {B : ℕ} (v : Fin B → Bool) :
    (xorPerm v).symm = xorPerm v :=
  rfl

/-- Per-character bitwise-XOR unitary step `|a⟩ ↦ |a ⊕ enc(g)⟩` (`eq:def_U_x`, `main.tex:123`). -/
@[expose] noncomputable def xorOracleStep {G : Type*} {B : ℕ} (enc : G → Fin B → Bool) (g : G) :
    EuclideanSpace ℂ (Fin B → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin B → Bool) :=
  permStep (fun c ↦ xorPerm (enc c)) g

/-- Coordinate evaluation of `xorOracleStep enc g`. -/
theorem xorOracleStep_apply {G : Type*} {B : ℕ} (enc : G → Fin B → Bool) (g : G)
    (φ : EuclideanSpace ℂ (Fin B → Bool)) (a : Fin B → Bool) :
    (xorOracleStep enc g φ).ofLp a = φ.ofLp (xorPerm (enc g) a) := by
  simp [xorOracleStep]

/-- Coordinate formula for the bitwise-XOR query oracle `valueOracle (xorOracleStep enc) s`. -/
theorem valueOracle_xorOracleStep_apply {ι G W : Type*} [Fintype ι] [Fintype W] {B : ℕ}
    (enc : G → Fin B → Bool) (s : ι → G)
    (ψ : ValueState ι (Fin B → Bool) W) (i : ι) (a : Fin B → Bool) (z : W) :
    (valueOracle (xorOracleStep enc) s ψ).ofLp (i, a, z) =
      ψ.ofLp (i, xorPerm (enc (s i)) a, z) := by
  simp [xorOracleStep]

/-- A quantum query algorithm in the §3 bitwise-XOR oracle model (`main.tex:118-138`), consisting
of a binary encoding `enc : G → (Fin B → Bool)` of input alphabet `G`, finite workspace `W`, unit
initial state `ψ₀`, input-independent unitary steps `U t`, and classical readout `out`. -/
structure XorQuantumAlgorithm (ι G H : Type*) [Fintype ι] where
  /-- Bit-width `B` of the answer register `Fin B → Bool`. -/
  B : ℕ
  /-- Finite workspace register type `W`. -/
  W : Type
  /-- Finite instance on the workspace register `W`. -/
  instFintypeW : Fintype W
  /-- Decidable equality on the workspace register `W`. -/
  instDecidableEqW : DecidableEq W
  /-- Binary representation of input alphabet symbols `g ∈ G`. -/
  enc : G → Fin B → Bool
  /-- Distinct alphabet characters have distinct binary encodings. -/
  enc_injective : Function.Injective enc
  /-- Sequence of input-independent unitary operations `U_0, U_1, …`. -/
  U : (let _ := instFintypeW; ℕ →
    ValueState ι (Fin B → Bool) W ≃ₗᵢ[ℂ] ValueState ι (Fin B → Bool) W)
  /-- Fixed initial quantum state `|ϕ_0⟩`. -/
  ψ₀ : ValueState ι (Fin B → Bool) W
  /-- Normalization `∑_{i, a, z} |α_{i, a, z}|^2 = 1` (`main.tex:119`). -/
  norm_ψ₀ : (let _ := instFintypeW; ‖ψ₀‖ = 1)
  /-- Classical readout mapping final computational basis states `(i, a, z)` to answers in `H`. -/
  out : ι × (Fin B → Bool) × W → H

attribute [instance] XorQuantumAlgorithm.instFintypeW XorQuantumAlgorithm.instDecidableEqW

/-- Final quantum state of `A` on input `s : ι → G` after `T` bitwise-XOR oracle queries. -/
@[expose] noncomputable def XorQuantumAlgorithm.finalState {ι G H : Type*} [Fintype ι]
    (A : XorQuantumAlgorithm ι G H) (s : ι → G) (T : ℕ) :
    ValueState ι (Fin A.B → Bool) A.W :=
  runValue (xorOracleStep A.enc) (fun t ↦ (A.U t).toLinearIsometry) A.ψ₀ s T

/-- `A.finalState s T` equals `runValue` with `xorOracleStep A.enc`. -/
theorem XorQuantumAlgorithm.finalState_eq_runValue {ι G H : Type*} [Fintype ι]
    (A : XorQuantumAlgorithm ι G H) (s : ι → G) (T : ℕ) :
    A.finalState s T =
      runValue (xorOracleStep A.enc) (fun t ↦ (A.U t).toLinearIsometry) A.ψ₀ s T :=
  rfl

/-- Probability that `A` outputs an answer `h ∈ H` satisfying `P h` after `T` queries on `s`. -/
@[expose] noncomputable def XorQuantumAlgorithm.successProb {ι G H : Type*} [Fintype ι]
    (A : XorQuantumAlgorithm ι G H) (s : ι → G) (T : ℕ) (P : H → Prop) : ℝ := by
  classical
  exact measureProb (A.finalState s T) (univ.filter fun q ↦ P (A.out q))

/-- Expression of `A.successProb s T P` in terms of `measureProb` on `univ.filter`. -/
theorem XorQuantumAlgorithm.successProb_eq_measureProb {ι G H : Type*} [Fintype ι]
    (A : XorQuantumAlgorithm ι G H) (s : ι → G) (T : ℕ) (P : H → Prop)
    [DecidablePred (fun q : ι × (Fin A.B → Bool) × A.W ↦ P (A.out q))] :
    A.successProb s T P =
      measureProb (A.finalState s T) (univ.filter fun q ↦ P (A.out q)) := by
  dsimp only [XorQuantumAlgorithm.successProb]
  congr 1
  ext q
  simp

/-- Trivial `|ι|`-query classical-in-quantum algorithm that queries every coordinate of `s` into
the workspace register and outputs a valid witness with probability `1`. This guarantees that the
set of query counts in `quantumQueryComplexityRel` is always nonempty (avoiding `sInf ∅ = 0`). -/
theorem exists_full_query_xorAlgorithm {ι G H : Type*} [Nonempty ι] [Fintype ι] [Finite G]
    [Nonempty H] (S : Set (ι → G)) (R : S → H → Prop) (hR : ∀ s : S, ∃ h : H, R s h) :
    ∃ A : XorQuantumAlgorithm ι G H,
      ∀ s : S, 1 ≤ A.successProb s.1 (Fintype.card ι) (R s) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let B := Fintype.card G
  let eG := Fintype.equivFin G
  let enc : G → Fin B → Bool := fun g j ↦ decide (eG g = j)
  have henc_inj : Function.Injective enc := by
    intro g₁ g₂ h
    have hj := congrFun h (eG g₁)
    simp only [enc, decide_true] at hj
    exact eG.injective (of_decide_eq_true hj.symm).symm
  let N := Fintype.card ι
  let eι : ι ≃ Fin N := Fintype.equivFin ι
  let W : Type := Fin N → Fin B → Bool
  let i₀ : ι := Classical.arbitrary ι
  let a₀ : Fin B → Bool := fun _ ↦ false
  let w₀ : W := fun _ _ ↦ false
  let swapReg (k : Fin N) : Equiv.Perm (ι × (Fin B → Bool) × W) :=
    { toFun := fun ⟨i, a, w⟩ ↦
        let i_t := eι.symm k
        let i' := if i = i₀ then i_t else if i = i_t then i₀ else i
        (i', w k, Function.update w k a)
      invFun := fun ⟨i, a, w⟩ ↦
        let i_t := eι.symm k
        let i' := if i = i₀ then i_t else if i = i_t then i₀ else i
        (i', w k, Function.update w k a)
      left_inv := fun ⟨i, a, w⟩ ↦ by
        dsimp only
        set i_t := eι.symm k
        have hi : (if (if i = i₀ then i_t else if i = i_t then i₀ else i) = i₀ then i_t
            else if (if i = i₀ then i_t else if i = i_t then i₀ else i) = i_t then i₀
            else if i = i₀ then i_t else if i = i_t then i₀ else i) = i := by
          by_cases h1 : i = i₀
          · subst h1; simp
          · by_cases h2 : i = i_t
            · subst h2; simp [h1]
            · simp [h1, h2]
        simp only [hi, Function.update_self, Function.update_idem, Function.update_eq_self]
      right_inv := fun ⟨i, a, w⟩ ↦ by
        dsimp only
        set i_t := eι.symm k
        have hi : (if (if i = i₀ then i_t else if i = i_t then i₀ else i) = i₀ then i_t
            else if (if i = i₀ then i_t else if i = i_t then i₀ else i) = i_t then i₀
            else if i = i₀ then i_t else if i = i_t then i₀ else i) = i := by
          by_cases h1 : i = i₀
          · subst h1; simp
          · by_cases h2 : i = i_t
            · subst h2; simp [h1]
            · simp [h1, h2]
        simp only [hi, Function.update_self, Function.update_idem, Function.update_eq_self] }
  let permToIso (π : Equiv.Perm (ι × (Fin B → Bool) × W)) :
      ValueState ι (Fin B → Bool) W ≃ₗᵢ[ℂ] ValueState ι (Fin B → Bool) W :=
    permStep (fun _ : Unit ↦ π) ()
  let stepPerm (t : ℕ) : Equiv.Perm (ι × (Fin B → Bool) × W) :=
    if t = 0 then
      if h0 : 0 < N then swapReg ⟨0, h0⟩ else Equiv.refl _
    else if htN : t < N then
      (swapReg ⟨t - 1, by omega⟩).trans (swapReg ⟨t, htN⟩)
    else if t = N then
      swapReg ⟨N - 1, by have : 0 < N := Fintype.card_pos; omega⟩
    else Equiv.refl _
  let ψ₀ : ValueState ι (Fin B → Bool) W := ket (i₀, a₀, w₀)
  have hψ₀ : ‖ψ₀‖ = 1 := norm_ket (i₀, a₀, w₀)
  let h_def : H := Classical.arbitrary H
  let decodeW (w : W) : H :=
    if hs : ∃ s : S, ∀ k : Fin N, w k = enc (s.1 (eι.symm k)) then
      (hR hs.choose).choose
    else h_def
  let A : XorQuantumAlgorithm ι G H :=
    { B := B
      W := W
      instFintypeW := inferInstance
      instDecidableEqW := inferInstance
      enc := enc
      enc_injective := henc_inj
      U := fun t ↦ permToIso (stepPerm t)
      ψ₀ := ψ₀
      norm_ψ₀ := hψ₀
      out := fun ⟨_, _, w⟩ ↦ decodeW w }
  refine ⟨A, fun s ↦ ?_⟩
  have hperm_ket (π : Equiv.Perm (ι × (Fin B → Bool) × W))
      (p : ι × (Fin B → Bool) × W) :
      permToIso π (ket p) = ket (π p) := by
    ext q
    simp only [permToIso, permStep_apply, ket_apply, Equiv.symm_apply_eq]
  have horacle_ket : ∀ p : ι × (Fin B → Bool) × W,
      valueOracle (xorOracleStep enc) s.1 (ket p) =
        ket (p.1, xorPerm (enc (s.1 p.1)) p.2.1, p.2.2) := fun ⟨p₁, p₂, p₃⟩ ↦ by
    ext ⟨i, a, w⟩
    simp only [valueOracle_xorOracleStep_apply, ket_apply, Prod.mk.injEq]
    have hxor : xorPerm (enc (s.1 i)) a = p₂ ↔ a = xorPerm (enc (s.1 i)) p₂ :=
      ⟨fun h ↦ by rw [← h]; exact ((xorPerm _).left_inv a).symm,
       fun h ↦ by rw [h]; exact (xorPerm _).left_inv p₂⟩
    by_cases hi : i = p₁
    · subst hi; simp only [true_and, hxor]
    · simp only [hi, false_and, ↓reduceIte]
  have hN_pos : 0 < N := Fintype.card_pos
  let wPartial (t : ℕ) : W := fun k ↦ if k.val < t then enc (s.1 (eι.symm k)) else a₀
  have hrun_t : ∀ t : ℕ, t ≤ N →
      A.finalState s.1 t =
        if ht : t < N then
          (ket (swapReg ⟨t, ht⟩ (i₀, a₀, wPartial t)) : ValueState ι (Fin B → Bool) W)
        else
          (ket (i₀, a₀, wPartial N) : ValueState ι (Fin B → Bool) W) := by
    intro t ht
    induction t with
    | zero =>
      have hw0 : wPartial 0 = w₀ := by ext k j; simp [wPartial, a₀, w₀]
      simp only [XorQuantumAlgorithm.finalState, runValue, A, hN_pos, ↓reduceDIte, stepPerm,
        ↓reduceIte, LinearIsometryEquiv.coe_toLinearIsometry, ψ₀, hperm_ket, hw0]
    | succ t ih =>
      have ht_lt : t < N := by omega
      have ih' := ih ht_lt.le
      rw [dite_eq_left ht_lt] at ih'
      change permToIso (stepPerm (t + 1))
        (valueOracle (xorOracleStep enc) s.1 (A.finalState s.1 t)) = _
      rw [ih']
      have hswap_eval : swapReg ⟨t, ht_lt⟩ (i₀, a₀, wPartial t) =
          (eι.symm ⟨t, ht_lt⟩, a₀,
            Function.update (wPartial t) ⟨t, ht_lt⟩ a₀) := by
        have hwt : wPartial t ⟨t, ht_lt⟩ = a₀ := by simp [wPartial]
        simp [swapReg, hwt]
      have hupd_self :
          Function.update (wPartial t) ⟨t, ht_lt⟩ a₀ = wPartial t := by
        ext k j
        by_cases hk : k = ⟨t, ht_lt⟩
        · subst hk; simp [wPartial]
        · simp [Function.update, hk]
      have hxor_a₀ : xorPerm (enc (s.1 (eι.symm ⟨t, ht_lt⟩))) a₀ =
          enc (s.1 (eι.symm ⟨t, ht_lt⟩)) := by
        ext j; simp [a₀]
      have hw_next : Function.update (wPartial t) ⟨t, ht_lt⟩
          (enc (s.1 (eι.symm ⟨t, ht_lt⟩))) = wPartial (t + 1) := by
        ext k j
        by_cases hk : k = ⟨t, ht_lt⟩
        · subst hk; simp [wPartial]
        · have hne_val : k.val ≠ t := fun h ↦ hk (Fin.ext h)
          simp only [Function.update_of_ne hk, wPartial]
          by_cases hlt : k.val < t
          · have hlt' : k.val < t + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬k.val < t + 1 := by omega
            simp [hlt, hlt']
      rw [hswap_eval, hupd_self, horacle_ket, hxor_a₀, hperm_ket]
      have hback : swapReg ⟨t, ht_lt⟩
          (eι.symm ⟨t, ht_lt⟩, enc (s.1 (eι.symm ⟨t, ht_lt⟩)), wPartial t) =
          (i₀, a₀, wPartial (t + 1)) := by
        have hwt : wPartial t ⟨t, ht_lt⟩ = a₀ := by simp [wPartial]
        have hi' : (if eι.symm ⟨t, ht_lt⟩ = i₀ then eι.symm ⟨t, ht_lt⟩ else i₀) = i₀ := by
          split_ifs with h
          · exact h
          · rfl
        simp [swapReg, hi', hwt, hw_next]
      by_cases ht1 : t + 1 < N
      · have hstep : stepPerm (t + 1) =
            (swapReg ⟨t, ht_lt⟩).trans (swapReg ⟨t + 1, ht1⟩) := by
          simp [stepPerm, ht1]
        rw [dite_eq_left ht1, hstep]
        dsimp only [Equiv.trans_apply]
        rw [hback]
      · have ht_eq : t + 1 = N := by omega
        rw [dite_eq_right ht1]
        have hstep : stepPerm (t + 1) = swapReg ⟨t, ht_lt⟩ := by
          dsimp only [stepPerm]
          rw [ite_eq_right (Nat.succ_ne_zero t), dite_eq_right ht1, ite_eq_left ht_eq]
          exact congrArg swapReg (Fin.ext (by dsimp only; rw [← ht_eq]; rfl))
        dsimp only
        rw [hstep, hback, ht_eq]
  have hfinal := hrun_t N le_rfl
  rw [dite_eq_right (lt_irrefl N)] at hfinal
  have hwN : wPartial N = fun k ↦ enc (s.1 (eι.symm k)) := by
    ext k j
    simp [wPartial, k.isLt]
  have hdec : decodeW (wPartial N) = (hR s).choose := by
    dsimp only [decodeW]
    split_ifs with hex
    · have huniq : hex.choose = s := by
        ext i
        have h1 := hex.choose_spec (eι i)
        have h2 : wPartial N (eι i) = enc (s.1 i) := by
          rw [hwN]; dsimp only; rw [eι.symm_apply_apply]
        have h3 : enc (hex.choose.1 i) = enc (s.1 i) := calc
          enc (hex.choose.1 i)
              = enc (hex.choose.1 (eι.symm (eι i))) := by rw [eι.symm_apply_apply]
          _ = wPartial N (eι i) := h1.symm
          _ = enc (s.1 i) := h2
        exact henc_inj h3
      rw [huniq]
    · exact (hex ⟨s, fun k ↦ by rw [hwN]⟩).elim
  have hR_out : R s (A.out (i₀, a₀, wPartial N)) := by
    dsimp only [A]
    rw [hdec]
    exact (hR s).choose_spec
  dsimp only [XorQuantumAlgorithm.successProb]
  rw [hfinal]
  have hmem : (i₀, a₀, wPartial N) ∈ univ.filter (fun q ↦ R s (A.out q)) :=
    mem_filter.mpr ⟨mem_univ _, hR_out⟩
  rw [measureProb]
  let ψN : ValueState ι (Fin B → Bool) W := ket (i₀, a₀, wPartial N)
  refine (?_ : (1 : ℝ) ≤ ‖ψN.ofLp (i₀, a₀, wPartial N)‖ ^ 2).trans
    (single_le_sum (f := fun q ↦ ‖ψN.ofLp q‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem)
  simp [ψN, ket]

/-- The `ε`-error **quantum query complexity** `Q_ε(R)` of a search relation `R : S → H → Prop`
(`main.tex:134-138`, `main.tex:159`). -/
@[expose] noncomputable def quantumQueryComplexityRel {ι G H : Type*} [Fintype ι]
    (S : Set (ι → G)) (R : S → H → Prop) (ε : ℝ) : ℕ := by
  classical
  exact sInf {T : ℕ | ∃ A : XorQuantumAlgorithm ι G H,
    ∀ s : S, 1 - ε ≤ A.successProb s.1 T (R s)}

/-- The `ε`-error **quantum query complexity** `Q_ε(f)` of a function `f : S → H`
(`main.tex:159-165`). -/
@[expose] noncomputable def quantumQueryComplexity {ι G H : Type*} [Fintype ι]
    (S : Set (ι → G)) (f : S → H) (ε : ℝ) : ℕ :=
  quantumQueryComplexityRel S (fun s h ↦ h = f s) ε

/-- The **bounded-error quantum query complexity** `Q_{1/3}(f)` (`main.tex:138`, `main.tex:165`). -/
@[expose] noncomputable def boundedErrorQuantumQueryComplexity {ι G H : Type*}
    [Fintype ι] (S : Set (ι → G)) (f : S → H) : ℕ :=
  quantumQueryComplexity S f (1 / 3)

/-- The **bounded-error quantum query complexity of `TARSKI(n, k)`** (`main.tex:50-59`): minimum
number of queries of a quantum query algorithm finding a fixed point `f(x) = x` with probability
at least `2 / 3` on every monotone function `f : \mathcal{L}_n^k → \mathcal{L}_n^k`. -/
@[expose] noncomputable def tarskiQuantumQueryComplexity (n k : ℕ) : ℕ :=
  quantumQueryComplexityRel (MonotoneGridFns n k)
    (fun f x ↦ IsTarskiFixedPoint f.1 x) (1 / 3)

/-- Expression of `tarskiQuantumQueryComplexity n k` via `quantumQueryComplexityRel`. -/
theorem tarskiQuantumQueryComplexity_eq_rel (n k : ℕ) :
    tarskiQuantumQueryComplexity n k =
      quantumQueryComplexityRel (MonotoneGridFns n k)
        (fun f x ↦ IsTarskiFixedPoint f.1 x) (1 / 3) :=
  rfl

/-- When `n = 0` and `1 ≤ k`, `GridLattice 0 k` is empty so
`tarskiQuantumQueryComplexity 0 k = 0`. -/
theorem tarskiQuantumQueryComplexity_zero_left {k : ℕ} (hk : 1 ≤ k) :
    tarskiQuantumQueryComplexity 0 k = 0 := by
  have hemp : IsEmpty (GridLattice 0 k) := ⟨fun x ↦ (x ⟨0, hk⟩).elim0⟩
  have hset : {T : ℕ | ∃ A : XorQuantumAlgorithm (GridLattice 0 k)
      (GridLattice 0 k) (GridLattice 0 k),
      ∀ f : MonotoneGridFns 0 k,
        1 - 1 / 3 ≤ A.successProb f.1 T (IsTarskiFixedPoint f.1)} = ∅ := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨A, _⟩
    have hψ0 : A.ψ₀ = 0 := by ext ⟨x, _, _⟩; exact (hemp.false x).elim
    have hn1 : ‖A.ψ₀‖ = 1 := A.norm_ψ₀
    rw [hψ0, norm_zero] at hn1
    norm_num at hn1
  dsimp only [tarskiQuantumQueryComplexity, quantumQueryComplexityRel]
  rw [hset, Nat.sInf_empty]

/-- Every `ε ≥ 0` admits a `T`-query algorithm achieving `quantumQueryComplexityRel S R ε`
whenever `ι` is nonempty, `H` is nonempty, and every `s ∈ S` has a valid output. -/
theorem exists_optimal_xorAlgorithm_rel {ι G H : Type*} [Nonempty ι] [Fintype ι] [Finite G]
    [Nonempty H] (S : Set (ι → G)) (R : S → H → Prop) (hR : ∀ s : S, ∃ h : H, R s h)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∃ A : XorQuantumAlgorithm ι G H,
      ∀ s : S, 1 - ε ≤ A.successProb s.1 (quantumQueryComplexityRel S R ε) (R s) := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_full_query_xorAlgorithm S R hR
  have hne : {T : ℕ | ∃ A : XorQuantumAlgorithm ι G H,
      ∀ s : S, 1 - ε ≤ A.successProb s.1 T (R s)}.Nonempty :=
    ⟨Fintype.card ι, A₀, fun s ↦ (by linarith : 1 - ε ≤ 1).trans (hA₀ s)⟩
  exact Nat.sInf_mem hne

/-- Upper bound witness rule for `quantumQueryComplexityRel`: exhibiting a `T`-query algorithm
with success probability at least `1 - ε` proves `quantumQueryComplexityRel S R ε ≤ T`. -/
theorem quantumQueryComplexityRel_le_of_algorithm {ι G H : Type*} [Fintype ι]
    {S : Set (ι → G)} {R : S → H → Prop} {ε : ℝ} {T : ℕ}
    (A : XorQuantumAlgorithm ι G H)
    (hA : ∀ s : S, 1 - ε ≤ A.successProb s.1 T (R s)) :
    quantumQueryComplexityRel S R ε ≤ T := by
  classical
  exact Nat.sInf_le ⟨A, hA⟩

/-! ### 3. Recall of Adversary, Generalized Search, and Composition Definitions (`§3–§4.1`) -/

/-- Recall of `def:distinguisher-matrix` (`main.tex:142-151`): the `|S| × |S|` distinguisher
matrix `D^f_i` on `S ⊆ G^ι`. -/
noncomputable abbrev subsetDistinguisherMatrix {ι G : Type*} [DecidableEq G]
    (S : Set (ι → G)) (i : ι) : Matrix S S ℝ :=
  distinguisherMatrix Subtype.val i

/-- Recall of `SA(f)` (`main.tex:156-158`): optimal nonnegative spectral adversary bound for
`f : S → H`. -/
noncomputable abbrev spectralAdversary {ι G H : Type*} [Fintype ι] [Finite G]
    (S : Set (ι → G)) (f : S → H) : ℝ :=
  valueSpectralAdversary S f

/-- Recall of `def:composite-function` (`main.tex:178-192`): domain `S_h ⊆ Φ^{Sigma ι}` of the
composite function `h = f ∘ (g_1, …, g_k)`. -/
@[expose] def compositeDomain {κ Φ Ω : Type*} {ι : κ → Type*}
    (S_f : Set (κ → Ω)) (S_g : ∀ p : κ, Set (ι p → Φ))
    (g : ∀ p : κ, S_g p → Ω) : Set (Sigma ι → Φ) :=
  {s | ∃ (hmem : ∀ p : κ, (fun q ↦ s ⟨p, q⟩) ∈ S_g p),
    (fun p : κ ↦ g p ⟨fun q ↦ s ⟨p, q⟩, hmem p⟩) ∈ S_f}

/-- Recall of `eq:composition-explicit-definition` (`main.tex:188-191`): the composite function
`h = f ∘ (g_1, …, g_k) : S_h → Ψ`. -/
@[expose] noncomputable def compositeFunction {κ Φ Ω Ψ : Type*} {ι : κ → Type*}
    (S_f : Set (κ → Ω)) (f : S_f → Ψ) (S_g : ∀ p : κ, Set (ι p → Φ))
    (g : ∀ p : κ, S_g p → Ω) :
    compositeDomain S_f S_g g → Ψ :=
  fun s ↦ f ⟨fun p ↦ g p ⟨fun q ↦ s.1 ⟨p, q⟩, s.2.choose p⟩, s.2.choose_spec⟩

/-- Pointwise evaluation of `compositeFunction`. -/
theorem compositeFunction_apply {κ Φ Ω Ψ : Type*} {ι : κ → Type*}
    (S_f : Set (κ → Ω)) (f : S_f → Ψ) (S_g : ∀ p : κ, Set (ι p → Φ))
    (g : ∀ p : κ, S_g p → Ω) (s : compositeDomain S_f S_g g) :
    compositeFunction S_f f S_g g s =
      f ⟨fun p ↦ g p ⟨fun q ↦ s.1 ⟨p, q⟩, s.2.choose p⟩, s.2.choose_spec⟩ :=
  rfl

/-- Membership of `(compVal Subtype.val g x)` in `compositeDomain`. -/
theorem compositeParamMem {κ Φ Ω : Type*} {ι Var : κ → Type*}
    (S_f : Set (κ → Ω)) (g : ∀ p : κ, GeneralizedSearch (ι p) Φ Ω (Var p))
    (x : S_f × (∀ p : κ, Var p)) :
    compVal Subtype.val g x ∈
      compositeDomain S_f (fun p ↦ (g p).domain) (fun _ s ↦ (s.2.choose).1) :=
  ⟨fun p ↦ ⟨(x.1.1 p, x.2 p), rfl⟩, by
    have heq : (fun p : κ ↦
        ((⟨(x.1.1 p, x.2 p), rfl⟩ :
          ∃ y : Ω × Var p, (g p).inst y = fun q ↦ (g p).inst (x.1.1 p, x.2 p) q).choose).1) =
        x.1.1 := by
      funext p
      have hspec := (⟨(x.1.1 p, x.2 p), rfl⟩ :
        ∃ y : Ω × Var p, (g p).inst y = fun q ↦ (g p).inst (x.1.1 p, x.2 p) q).choose_spec
      exact congrArg Prod.fst ((g p).inst_injective hspec)
    dsimp only
    exact Set.mem_of_eq_of_mem heq x.1.2⟩

/-- When each `g_p` is a `GeneralizedSearch`, `S_f × (∀ p, Var p)` parameterizes
`compositeDomain` bijectively. -/
@[expose] noncomputable def compositeParamEquiv {κ Φ Ω : Type*} {ι Var : κ → Type*}
    (S_f : Set (κ → Ω)) (g : ∀ p : κ, GeneralizedSearch (ι p) Φ Ω (Var p)) :
    (S_f × (∀ p : κ, Var p)) ≃
      compositeDomain S_f (fun p ↦ (g p).domain)
        (fun _ s ↦ (s.2.choose).1) where
  toFun x := ⟨compVal Subtype.val g x, compositeParamMem S_f g x⟩
  invFun s :=
    let hmem := s.2.choose
    let y : ∀ p : κ, Ω × Var p := fun p ↦ (hmem p).choose
    ⟨⟨fun p ↦ (y p).1, s.2.choose_spec⟩, fun p ↦ (y p).2⟩
  left_inv x := by
    ext1
    · ext p
      have hspec : (g p).inst (((compositeParamMem S_f g x).choose p).choose) =
          (g p).inst (x.1.1 p, x.2 p) :=
        ((compositeParamMem S_f g x).choose p).choose_spec
      exact congrArg Prod.fst ((g p).inst_injective hspec)
    · funext p
      have hspec : (g p).inst (((compositeParamMem S_f g x).choose p).choose) =
          (g p).inst (x.1.1 p, x.2 p) :=
        ((compositeParamMem S_f g x).choose p).choose_spec
      exact congrArg Prod.snd ((g p).inst_injective hspec)
  right_inv s := by
    ext ⟨p, q⟩
    have hspec := (s.2.choose p).choose_spec
    exact congrFun hspec q

/-! ### 4. Ordered Search, Hidden-Symbol Ordered Search, and `NOS_{a, b}` (`main.tex:334-356`) -/

/-- Output/input alphabet `\{\uparrow, \downarrow, *\}` for ordered search (`main.tex:335`). -/
inductive OSSymbol : Type
  /-- Symbol `↑` appearing before `*`. -/
  | up : OSSymbol
  /-- Symbol `↓` appearing after `*`. -/
  | down : OSSymbol
  /-- Target marker `*`. -/
  | star : OSSymbol
  deriving DecidableEq

/-- Explicit equivalence `Fin 3 ≃ OSSymbol`. -/
@[expose] def fin3EquivOSSymbol : Fin 3 ≃ OSSymbol where
  toFun
    | ⟨0, _⟩ => .up
    | ⟨1, _⟩ => .down
    | ⟨_ + 2, _⟩ => .star
  invFun
    | .up => 0
    | .down => 1
    | .star => 2
  left_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨_ + 3, h⟩ => absurd h (by omega)
  right_inv s := by cases s <;> rfl

instance instFintypeOSSymbol : Fintype OSSymbol :=
  Fintype.ofEquiv (Fin 3) fin3EquivOSSymbol

instance instNontrivialOSSymbol : Nontrivial OSSymbol :=
  ⟨⟨.up, .down, by decide⟩⟩

/-- Input alphabet `\{\rightarrow, \leftarrow, \uparrow, \downarrow, *\}` for hidden-symbol
ordered search (`main.tex:343`). -/
inductive HSOSSymbol : Type
  /-- Arrow `→` appearing before the hidden symbol. -/
  | rightArrow : HSOSSymbol
  /-- Arrow `←` appearing after the hidden symbol. -/
  | leftArrow : HSOSSymbol
  /-- Hidden symbol `↑`. -/
  | up : HSOSSymbol
  /-- Hidden symbol `↓`. -/
  | down : HSOSSymbol
  /-- Hidden symbol `*`. -/
  | star : HSOSSymbol
  deriving DecidableEq

/-- Explicit equivalence `Fin 5 ≃ HSOSSymbol`. -/
@[expose] def fin5EquivHSOSSymbol : Fin 5 ≃ HSOSSymbol where
  toFun
    | ⟨0, _⟩ => .rightArrow
    | ⟨1, _⟩ => .leftArrow
    | ⟨2, _⟩ => .up
    | ⟨3, _⟩ => .down
    | ⟨_ + 4, _⟩ => .star
  invFun
    | .rightArrow => 0
    | .leftArrow => 1
    | .up => 2
    | .down => 3
    | .star => 4
  left_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨_ + 5, h⟩ => absurd h (by omega)
  right_inv s := by cases s <;> rfl

instance instFintypeHSOSSymbol : Fintype HSOSSymbol :=
  Fintype.ofEquiv (Fin 5) fin5EquivHSOSSymbol

/-- Embedding of `OSSymbol` (`\{\uparrow, \downarrow, *\}`) into `HSOSSymbol`. -/
@[expose] def embedOSSymbol : OSSymbol → HSOSSymbol
  | .up => .up
  | .down => .down
  | .star => .star

/-- `embedOSSymbol` maps `.up` to `.up`. -/
@[simp]
theorem embedOSSymbol_up : embedOSSymbol .up = .up :=
  rfl

/-- `embedOSSymbol` maps `.down` to `.down`. -/
@[simp]
theorem embedOSSymbol_down : embedOSSymbol .down = .down :=
  rfl

/-- `embedOSSymbol` maps `.star` to `.star`. -/
@[simp]
theorem embedOSSymbol_star : embedOSSymbol .star = .star :=
  rfl

/-- `embedOSSymbol` is injective. -/
theorem embedOSSymbol_injective : Function.Injective embedOSSymbol := by
  intro a b h
  cases a <;> cases b <;> simp [embedOSSymbol] at h <;> rfl

/-- The `k`-th ordered-search string `\uparrow^{k-1} * \downarrow^{m-k}` of length `m`
(`main.tex:335-338`, 0-indexed by `k : Fin m`). -/
@[expose] def osString (m : ℕ) (k : Fin m) : Fin m → OSSymbol :=
  fun i ↦ if i < k then .up else if i = k then .star else .down

/-- Coordinate evaluation of `osString m k` at `i : Fin m`. -/
theorem osString_apply (m : ℕ) (k i : Fin m) :
    osString m k i = if i < k then .up else if i = k then .star else .down :=
  rfl

/-- `osString m` is injective: distinct target positions yield distinct strings. -/
theorem osString_injective (m : ℕ) : Function.Injective (osString m) := by
  intro k₁ k₂ h
  have hk := congrFun h k₁
  simp only [osString, lt_irrefl, ↓reduceIte] at hk
  by_cases hlt : k₁ < k₂
  · simp [hlt] at hk
  · by_cases heq : k₁ = k₂
    · exact heq
    · simp [hlt, heq] at hk

/-- Domain `\{\uparrow^{k-1} * \downarrow^{m-k} \mid 1 \le k \le m\}` of `OS_m` (`main.tex:335`). -/
@[expose] def OSDomain (m : ℕ) : Set (Fin m → OSSymbol) :=
  Set.range (osString m)

/-- Bijection `Fin m ≃ OSDomain m` given by `osString m`. -/
@[expose] noncomputable def osDomainEquiv (m : ℕ) : Fin m ≃ OSDomain m :=
  Equiv.ofInjective (osString m) (osString_injective m)

/-- **Ordered search** `OS_m : OSDomain m → Fin m`, mapping `\uparrow^{k-1} * \downarrow^{m-k}`
to `k` (`main.tex:334-340`). -/
@[expose] noncomputable def orderedSearch (m : ℕ) (s : OSDomain m) : Fin m :=
  (osDomainEquiv m).symm s

/-- Evaluation of `orderedSearch m` on `osString m k`. -/
@[simp]
theorem orderedSearch_osString (m : ℕ) (k : Fin m) :
    orderedSearch m ⟨osString m k, ⟨k, rfl⟩⟩ = k := by
  change (osDomainEquiv m).symm (osDomainEquiv m k) = k
  exact (osDomainEquiv m).symm_apply_apply k

/-- `orderedSearch m` inverts `osDomainEquiv m`. -/
@[simp]
theorem orderedSearch_osDomainEquiv (m : ℕ) (k : Fin m) :
    orderedSearch m (osDomainEquiv m k) = k :=
  (osDomainEquiv m).symm_apply_apply k

/-- The `(σ, j)`-instance `\rightarrow^{j-1} σ \leftarrow^{m-j}` of hidden-symbol ordered search
`HSOS_m` (`main.tex:343-350`). -/
@[expose] def hsosString (m : ℕ) (p : OSSymbol × Fin m) : Fin m → HSOSSymbol :=
  fun i ↦ if i < p.2 then .rightArrow else if i = p.2 then embedOSSymbol p.1 else .leftArrow

/-- Coordinate evaluation of `hsosString m p` at `i : Fin m`. -/
theorem hsosString_apply (m : ℕ) (p : OSSymbol × Fin m) (i : Fin m) :
    hsosString m p i =
      if i < p.2 then .rightArrow else if i = p.2 then embedOSSymbol p.1 else .leftArrow :=
  rfl

/-- For `1 ≤ m`, `hsosString m` is injective. -/
theorem hsosString_injective {m : ℕ} : Function.Injective (hsosString m) := by
  intro ⟨σ₁, j₁⟩ ⟨σ₂, j₂⟩ h
  have hj := congrFun h j₁
  simp only [hsosString, lt_irrefl, ↓reduceIte] at hj
  by_cases hlt : j₁ < j₂
  · cases σ₁ <;> simp [hlt, embedOSSymbol] at hj
  · by_cases heq : j₁ = j₂
    · subst heq
      simp only [lt_irrefl, ↓reduceIte] at hj
      exact Prod.ext (embedOSSymbol_injective hj) rfl
    · cases σ₁ <;> simp [hlt, heq, embedOSSymbol] at hj

/-- **Hidden-symbol ordered search** `HSOS_m` packaged as a `GeneralizedSearch` with `m` variants
(`main.tex:342-350`). -/
@[expose] def hsosGenSearch (m : ℕ) : GeneralizedSearch (Fin m) HSOSSymbol OSSymbol (Fin m) where
  inst := hsosString m
  inst_injective := hsosString_injective
  coord_eq_iff i σ₁ σ₂ τ₁ τ₂ j₁ j₂ hστ := by
    have hemb_ne_R (σ : OSSymbol) : embedOSSymbol σ ≠ .rightArrow := by cases σ <;> decide
    have hemb_ne_L (σ : OSSymbol) : embedOSSymbol σ ≠ .leftArrow := by cases σ <;> decide
    have hgt_eval {σ : OSSymbol} {a b : Fin m} (h : b < a) :
        hsosString m (σ, b) a = .leftArrow := by
      simp [hsosString, not_lt_of_gt h, ne_of_gt h]
    rcases lt_trichotomy i j₁ with h1 | rfl | h1 <;>
      rcases lt_trichotomy i j₂ with h2 | rfl | h2
    · simp [hsosString, h1, h2]
    · simp [hsosString, h1, (hemb_ne_R σ₂).symm, (hemb_ne_R τ₂).symm]
    · simp_rw [hgt_eval h2]; simp [hsosString, h1]
    · simp [hsosString, h2, hemb_ne_R σ₁, hemb_ne_R τ₁]
    · simp only [hsosString, lt_irrefl, ↓reduceIte, embedOSSymbol_injective.eq_iff]
      exact hστ
    · simp_rw [hgt_eval h2]; simp [hsosString, hemb_ne_L σ₁, hemb_ne_L τ₁]
    · simp_rw [hgt_eval h1]; simp [hsosString, h2]
    · simp_rw [hgt_eval h1]; simp [hsosString, (hemb_ne_L σ₂).symm, (hemb_ne_L τ₂).symm]
    · simp_rw [hgt_eval h1, hgt_eval h2]

/-- The instance map of `hsosGenSearch m` is `hsosString m`. -/
@[simp]
theorem hsosGenSearch_inst (m : ℕ) : (hsosGenSearch m).inst = hsosString m :=
  rfl

/-- Domain `\{\rightarrow^{k-1} x \leftarrow^{m-k} \mid 1 \le k \le m,
x \in \{\uparrow, \downarrow, *\}\}` of `HSOS_m` (`main.tex:343`). -/
@[expose] def HSOSDomain (m : ℕ) : Set (Fin m → HSOSSymbol) :=
  (hsosGenSearch m).domain

/-- Bijection `(OSSymbol × Fin m) ≃ HSOSDomain m`. -/
@[expose] noncomputable def hsosDomainEquiv (m : ℕ) : (OSSymbol × Fin m) ≃ HSOSDomain m :=
  Equiv.ofInjective (hsosString m) hsosString_injective

/-- **Hidden-symbol ordered search** `HSOS_m : HSOSDomain m → OSSymbol` (`main.tex:342-348`). -/
@[expose] noncomputable def hiddenSymbolOrderedSearch (m : ℕ) (s : HSOSDomain m) : OSSymbol :=
  ((hsosDomainEquiv m).symm s).1

/-- Evaluation of `hiddenSymbolOrderedSearch m` on `hsosString m (σ, j)`. -/
@[simp]
theorem hiddenSymbolOrderedSearch_hsosString (m : ℕ) (σ : OSSymbol) (j : Fin m) :
    hiddenSymbolOrderedSearch m ⟨hsosString m (σ, j), ⟨(σ, j), rfl⟩⟩ = σ := by
  change ((hsosDomainEquiv m).symm (hsosDomainEquiv m (σ, j))).1 = σ
  rw [(hsosDomainEquiv m).symm_apply_apply]

/-- `hiddenSymbolOrderedSearch m` recovers the first component of `hsosDomainEquiv m p`. -/
@[simp]
theorem hiddenSymbolOrderedSearch_hsosDomainEquiv (m : ℕ) (p : OSSymbol × Fin m) :
    hiddenSymbolOrderedSearch m (hsosDomainEquiv m p) = p.1 := by
  dsimp only [hiddenSymbolOrderedSearch]
  rw [(hsosDomainEquiv m).symm_apply_apply]

/-- Domain of **nested ordered search** `NOS_{a, b} = OS_a ∘ (HSOS_b, …, HSOS_b)`
(`main.tex:354-356`). -/
@[expose] noncomputable def NOSDomain (a b : ℕ) :
    Set ((Sigma fun _ : Fin a ↦ Fin b) → HSOSSymbol) :=
  compositeDomain (OSDomain a) (fun _ ↦ HSOSDomain b) (fun _ ↦ hiddenSymbolOrderedSearch b)

/-- **Nested ordered search** `NOS_{a, b} : NOSDomain a b → Fin a` (`main.tex:354-356`). -/
@[expose] noncomputable def nestedOrderedSearch (a b : ℕ) : NOSDomain a b → Fin a :=
  compositeFunction (OSDomain a) (orderedSearch a) (fun _ ↦ HSOSDomain b)
    (fun _ ↦ hiddenSymbolOrderedSearch b)

/-- Pointwise evaluation of `nestedOrderedSearch a b`. -/
theorem nestedOrderedSearch_apply (a b : ℕ) (s : NOSDomain a b) :
    nestedOrderedSearch a b s =
      orderedSearch a ⟨fun p ↦ hiddenSymbolOrderedSearch b
        ⟨fun q ↦ s.1 ⟨p, q⟩, s.2.choose p⟩, s.2.choose_spec⟩ :=
  rfl

end Papers.arxiv_2604_08223
