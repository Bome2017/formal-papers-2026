module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitomi Mori, Yuta Kikuchi, Marcello
   Benedetti, Matthias Rosenkranz, "Sparsity-dependent Complexity Lower Bound of Quantum Linear
   System Solvers", arXiv:2601.16697, https://arxiv.org/abs/2601.16697, DOI:
   https://doi.org/10.1088/2058-9565/ae89e0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16697.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Query Walsh–Hadamard Simulation of Sparse-Matrix Oracles

Simulates any `T`-query sparse-matrix quantum algorithm (`SparseMatrixAlg`) whose matrix family
`A x` has an input-independent position oracle and 1-bit-dependent encoded entries by a `T`-query
Boolean phase-oracle algorithm (`Cslib.Quantum.run`) via Walsh–Hadamard diagonalization of bitwise
XOR.

## Main definitions

* `Papers.arxiv_2601_16697.bitDot`: mod-2 inner product on `BitString b`.
* `Papers.arxiv_2601_16697.embedSparseState`: isometric embedding of `SparseState` into
  `Cslib.Quantum.State`.

## Main results

* `Papers.arxiv_2601_16697.sim_sparseMatrixAlg_of_oneBitDependent`: exact `T`-to-`T` simulation
  of a 1-bit-dependent sparse-matrix query algorithm by a Boolean phase-oracle algorithm.
-/

public section

namespace Papers.arxiv_2601_16697

open Finset Matrix Cslib Cslib.Quantum

/-- Dot product modulo 2 of two `b`-bit strings. -/
def bitDot {b : ℕ} (u v : BitString b) : Bool :=
  Cslib.parityOn univ (fun k => u k && v k)

/-- Symmetry of `bitDot`. -/
theorem bitDot_comm {b : ℕ} (u v : BitString b) : bitDot u v = bitDot v u := by
  simp only [bitDot]
  exact Cslib.parityOn_congr fun k _ => Bool.and_comm (u k) (v k)

/-- Additivity of `bitDot` with respect to bitwise XOR in the second argument. -/
theorem bitDot_xor_right {b : ℕ} (u v w : BitString b) :
    bitDot u (fun k => v k ^^ w k) = (bitDot u v ^^ bitDot u w) := by
  have hfun : (fun k => u k && (v k ^^ w k)) =
      (fun k => u k && v k) + (fun k => u k && w k) := by
    funext k
    change (u k && (v k ^^ w k)) = ((u k && v k) ^^ (u k && w k))
    cases u k <;> cases v k <;> cases w k <;> rfl
  simp only [bitDot, hfun, Cslib.parityOn_add]

/-- Relation between `bitDot` and `Matrix.dotProduct` on `Bool`. -/
private theorem bitDot_eq_dotProduct {b : ℕ} (u v : BitString b) :
    bitDot u v = u ⬝ᵥ v := by
  rw [bitDot, Cslib.parityOn_eq_sum]
  rfl

/-- Orthogonality identity for the Walsh–Hadamard transform on `BitString b`. -/
private theorem sum_walsh_orthog {b : ℕ} (z z' : BitString b) :
    ∑ u : BitString b,
      (if bitDot u z then (-1 : ℂ) else 1) * (if bitDot u z' then (-1 : ℂ) else 1) =
      if z = z' then (2 : ℂ) ^ b else 0 := by
  have hterm (u : BitString b) :
      (if bitDot u z then (-1 : ℂ) else 1) * (if bitDot u z' then (-1 : ℂ) else 1) =
        if bitDot (fun k => z k ^^ z' k) u then (-1 : ℂ) else 1 := by
    rw [bitDot_comm (fun k => z k ^^ z' k) u, bitDot_xor_right]
    cases bitDot u z <;> cases bitDot u z' <;> norm_num
  simp_rw [hterm, bitDot_eq_dotProduct]
  rw [Cslib.BitString.sum_ite_dotProduct (R := ℂ) (fun k => z k ^^ z' k), Fintype.card_fin]
  have heq : ((fun k => z k ^^ z' k) = 0) ↔ z = z' := by
    constructor
    · intro h
      funext k
      have hk : (z k ^^ z' k) = false := congrFun h k
      cases hzk : z k <;> cases hz'k : z' k <;> simp_all
    · rintro rfl
      funext k
      change (z k ^^ z k) = false
      simp
  simp [heq]

/-- Walsh–Hadamard transform `H^{⊗ b}` on `EuclideanSpace ℂ (BitString b)`. -/
private noncomputable def walshHadamard (b : ℕ) :
    EuclideanSpace ℂ (BitString b) →ₗᵢ[ℂ] EuclideanSpace ℂ (BitString b) where
  toFun ψ := WithLp.toLp 2 fun u =>
    ((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ *
      ∑ z : BitString b, (if bitDot u z then (-1 : ℂ) else 1) * ψ.ofLp z
  map_add' ψ φ := by
    ext u
    simp [mul_add, sum_add_distrib]
  map_smul' c ψ := by
    ext u
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl fun z _ => by ring
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun u : BitString b =>
        ((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ *
          ∑ z : BitString b, (if bitDot u z then (-1 : ℂ) else 1) * ψ.ofLp z :
          EuclideanSpace ℂ (BitString b))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
      have hnorm_c : ‖((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹‖ ^ 2 = ((2 : ℝ) ^ b)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt hpos.le]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h1 : ∀ u : BitString b,
          ‖((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ *
            ∑ z : BitString b, (if bitDot u z then (-1 : ℂ) else 1) * ψ.ofLp z‖ ^ 2 =
          ((2 : ℝ) ^ b)⁻¹ *
            (∑ z : BitString b, ∑ z' : BitString b,
              ((if bitDot u z then (-1 : ℂ) else 1) *
                (if bitDot u z' then (-1 : ℂ) else 1)) *
              (ψ.ofLp z * star (ψ.ofLp z'))).re := by
        intro u
        rw [norm_mul, mul_pow, hnorm_c]
        congr 1
        rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
          ← Complex.mul_conj, Complex.mul_re]
        have hre : ((∑ z : BitString b, (if bitDot u z then (-1 : ℂ) else 1) * ψ.ofLp z) *
            (starRingEnd ℂ) (∑ z' : BitString b,
              (if bitDot u z' then (-1 : ℂ) else 1) * ψ.ofLp z')).re =
            (∑ z : BitString b, ∑ z' : BitString b,
              ((if bitDot u z then (-1 : ℂ) else 1) *
                (if bitDot u z' then (-1 : ℂ) else 1)) *
              (ψ.ofLp z * star (ψ.ofLp z'))).re := by
          congr 1
          rw [map_sum, sum_mul]
          refine sum_congr rfl fun z _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun z' _ => ?_
          rw [map_mul]
          have hconj : (starRingEnd ℂ) (if bitDot u z' then (-1 : ℂ) else 1) =
              if bitDot u z' then (-1 : ℂ) else 1 := by
            split_ifs <;> simp
          rw [hconj, Complex.star_def]
          ring
        simpa [Complex.mul_re] using hre
      simp only [h1]
      rw [← mul_sum, ← Complex.re_sum]
      have hswap : (∑ u : BitString b, ∑ z : BitString b, ∑ z' : BitString b,
            ((if bitDot u z then (-1 : ℂ) else 1) *
              (if bitDot u z' then (-1 : ℂ) else 1)) *
            (ψ.ofLp z * star (ψ.ofLp z'))) =
          ∑ z : BitString b, ∑ z' : BitString b,
            (∑ u : BitString b, (if bitDot u z then (-1 : ℂ) else 1) *
              (if bitDot u z' then (-1 : ℂ) else 1)) *
            (ψ.ofLp z * star (ψ.ofLp z')) := by
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun z' _ => ?_
        rw [sum_mul]
      rw [hswap]
      simp_rw [sum_walsh_orthog]
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
      have hreal : (∑ z : BitString b, (2 : ℂ) ^ b * (ψ.ofLp z * star (ψ.ofLp z))).re =
          (2 : ℝ) ^ b * ∑ z : BitString b, ‖ψ.ofLp z‖ ^ 2 := by
        have hre_mul : (((2 : ℂ) ^ b) * ∑ z : BitString b, ψ.ofLp z * star (ψ.ofLp z)).re =
            (2 : ℝ) ^ b * (∑ z : BitString b, ψ.ofLp z * star (ψ.ofLp z)).re := by
          have h := Complex.re_ofReal_mul ((2 : ℝ) ^ b)
            (∑ z : BitString b, ψ.ofLp z * star (ψ.ofLp z))
          simpa using h
        rw [← mul_sum, hre_mul, Complex.re_sum]
        congr 1
        refine sum_congr rfl fun z _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hreal, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    change ‖(WithLp.toLp 2 fun u : BitString b =>
      ((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ *
        ∑ z : BitString b, (if bitDot u z then (-1 : ℂ) else 1) * ψ.ofLp z :
        EuclideanSpace ℂ (BitString b))‖ = ‖ψ‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Walsh–Hadamard diagonalization of bitwise XOR on `BitString b`: conjugating the diagonal
phase `u ↦ (-1)^{⟨u, Δ⟩}` by `walshHadamard b` gives the XOR shift `z ↦ z ⊕ Δ`. -/
private theorem walshHadamard_phase_walshHadamard {b : ℕ} (Δ : BitString b)
    (ψ : EuclideanSpace ℂ (BitString b)) (z : BitString b) :
    (walshHadamard b (WithLp.toLp 2 fun u =>
      (if bitDot u Δ then (-1 : ℂ) else 1) * (walshHadamard b ψ).ofLp u)).ofLp z =
      ψ.ofLp (fun k => z k ^^ Δ k) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  simp only [walshHadamard, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp]
  have hpull : ∑ u : BitString b, (if bitDot u z then (-1 : ℂ) else 1) *
      ((if bitDot u Δ then (-1 : ℂ) else 1) *
        (((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ *
          ∑ z' : BitString b, (if bitDot u z' then (-1 : ℂ) else 1) * ψ.ofLp z')) =
      ((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ *
        ∑ z' : BitString b,
          (∑ u : BitString b, (if bitDot u (fun k => z k ^^ Δ k) then (-1 : ℂ) else 1) *
            (if bitDot u z' then (-1 : ℂ) else 1)) * ψ.ofLp z' := by
    rw [mul_sum]
    calc _ = ∑ u : BitString b, ∑ z' : BitString b,
            ((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ *
              (((if bitDot u (fun k => z k ^^ Δ k) then (-1 : ℂ) else 1) *
                (if bitDot u z' then (-1 : ℂ) else 1)) * ψ.ofLp z') := by
          refine sum_congr rfl fun u _ => ?_
          rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun z' _ => ?_
          have hsign : (if bitDot u z then (-1 : ℂ) else 1) *
              (if bitDot u Δ then (-1 : ℂ) else 1) =
              if bitDot u (fun k => z k ^^ Δ k) then (-1 : ℂ) else 1 := by
            rw [bitDot_xor_right]
            cases bitDot u z <;> cases bitDot u Δ <;> norm_num
          calc (if bitDot u z then (-1 : ℂ) else 1) *
                ((if bitDot u Δ then (-1 : ℂ) else 1) *
                  (((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ *
                    ((if bitDot u z' then (-1 : ℂ) else 1) * ψ.ofLp z')))
              = ((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ *
                  (((if bitDot u z then (-1 : ℂ) else 1) *
                    (if bitDot u Δ then (-1 : ℂ) else 1)) *
                    (if bitDot u z' then (-1 : ℂ) else 1) * ψ.ofLp z') := by ring
            _ = _ := by rw [hsign]
      _ = ∑ z' : BitString b, ((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ *
            ((∑ u : BitString b, (if bitDot u (fun k => z k ^^ Δ k) then (-1 : ℂ) else 1) *
              (if bitDot u z' then (-1 : ℂ) else 1)) * ψ.ofLp z') := by
          rw [sum_comm]
          refine sum_congr rfl fun z' _ => ?_
          rw [← mul_sum, ← sum_mul]
  have hcomm : ∀ u : BitString b, bitDot z u = bitDot u z := fun u => by
    simp [bitDot, Bool.and_comm]
  simp_rw [hcomm]
  rw [hpull]
  simp_rw [sum_walsh_orthog]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  have hinv : ((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ * (2 : ℂ) ^ b =
      1 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    have hne : ((2 : ℂ) ^ b) ≠ 0 := pow_ne_zero b (by norm_num)
    push_cast
    exact inv_mul_cancel₀ hne
  calc _ = (((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ b) : ℝ) : ℂ)⁻¹ * (2 : ℂ) ^ b) *
        ψ.ofLp (fun k => z k ^^ Δ k) := by ring
    _ = ψ.ofLp (fun k => z k ^^ Δ k) := by rw [hinv, one_mul]

/-- Embedding of `SparseState N s b W` into `State M (Fin N × SparseAux N s b W)` on the slice
`(⟨0, hM⟩, false, ·)`. -/
noncomputable def embedSparseState {N s b M : ℕ} {W : Type*} [Fintype W] (hM : 0 < M) :
    SparseState N s b W →ₗᵢ[ℂ] State M (Fin N × SparseAux N s b W) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ
    ⟨fun p => (⟨0, hM⟩, false, p), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩

/-- Coordinate formula for `embedSparseState`. -/
theorem embedSparseState_apply {N s b M : ℕ} {W : Type*} [Fintype W] (hM : 0 < M)
    (ψ : SparseState N s b W) (q : Fin M) (c : Bool) (p : Fin N × SparseAux N s b W) :
    (embedSparseState hM ψ).ofLp (q, c, p) =
      if q = ⟨0, hM⟩ ∧ c = false then ψ.ofLp p else 0 := by
  let f : (Fin N × SparseAux N s b W) ↪ (Fin M × Bool × (Fin N × SparseAux N s b W)) :=
    ⟨fun p => (⟨0, hM⟩, false, p), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  by_cases h : q = ⟨0, hM⟩ ∧ c = false
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    change (LinearIsometry.piLpExtendByZero 2 ℂ ℂ f ψ).ofLp (f p) = ψ.ofLp p
    exact f.injective.extend_apply ψ.ofLp 0 p
  · simp only [h, ↓reduceIte]
    refine LinearIsometry.piLpExtendByZero_apply_eq_zero (fun ⟨p', hp'⟩ => h ?_) ψ
    exact ⟨(Prod.mk.inj hp').1.symm, (Prod.mk.inj (Prod.mk.inj hp').2).1.symm⟩

/-- **One-query simulation theorem**: if a family of matrices `A x` (`x : BitString M`, `0 < M`)
has an `x`-independent position oracle `pos` and every encoded entry `enc (A x i j)` depends on
at most one bit `x (idx i j)` of `x`, then any `T`-query `SparseMatrixAlg` accessing `𝒫_{A x}`
can be simulated by a `T`-query Boolean phase-oracle algorithm (`Cslib.Quantum.run`) with the
exact embedded output state. -/
theorem sim_sparseMatrixAlg_of_oneBitDependent {N s b M : ℕ} {W : Type*} [Fintype W]
    (hM : 0 < M) (pos : Fin N → Fin s → Fin N) (enc : ℂ → BitString b)
    (A : BitString M → Matrix (Fin N) (Fin N) ℂ)
    (idx : Fin N → Fin N → Fin M) (v₀ v₁ : Fin N → Fin N → BitString b)
    (hdep : ∀ (x : BitString M) (i j : Fin N),
      enc (A x i j) = if x (idx i j) then v₁ i j else v₀ i j)
    (alg : SparseMatrixAlg N s b W) :
    ∃ (U : ℕ → State M (Fin N × SparseAux N s b W) →ₗᵢ[ℂ]
        State M (Fin N × SparseAux N s b W)),
      ∀ x : BitString M,
        run U (embedSparseState hM alg.init) x alg.queries =
          embedSparseState hM (runSparseAlg alg pos enc (A x)) := by
  let P := Fin N × SparseAux N s b W
  -- Lift an isometry on `SparseState` to `State M P` acting on every `(q, c)` slice.
  let liftSlice (L : SparseState N s b W →ₗᵢ[ℂ] SparseState N s b W) :
      State M P →ₗᵢ[ℂ] State M P :=
    { toFun := fun ψ => WithLp.toLp 2 fun (q, c, p) =>
        (L (WithLp.toLp 2 fun p' => ψ.ofLp (q, c, p'))).ofLp p
      map_add' := fun ψ φ => by
        ext ⟨q, c, p⟩
        have harg : (WithLp.toLp 2 fun p' => (ψ + φ).ofLp (q, c, p')) =
            (WithLp.toLp 2 fun p' => ψ.ofLp (q, c, p')) +
            (WithLp.toLp 2 fun p' => φ.ofLp (q, c, p')) := by ext _; rfl
        change (L _).ofLp p = _
        rw [harg, map_add]; rfl
      map_smul' := fun a ψ => by
        ext ⟨q, c, p⟩
        have harg : (WithLp.toLp 2 fun p' => (a • ψ).ofLp (q, c, p')) =
            a • (WithLp.toLp 2 fun p' => ψ.ofLp (q, c, p')) := by ext _; rfl
        change (L _).ofLp p = _
        rw [harg, map_smul]; rfl
      norm_map' := fun ψ => by
        have hsq : ‖(WithLp.toLp 2 fun (q, c, p) =>
            (L (WithLp.toLp 2 fun p' => ψ.ofLp (q, c, p'))).ofLp p : State M P)‖ ^ 2 =
            ‖ψ‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          refine sum_congr rfl fun q _ => sum_congr rfl fun c _ => ?_
          have hL := congrArg (· ^ 2) (L.norm_map (WithLp.toLp 2 fun p' => ψ.ofLp (q, c, p')))
          simpa only [EuclideanSpace.norm_sq_eq] using hL
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hlift_embed (L : SparseState N s b W →ₗᵢ[ℂ] SparseState N s b W)
      (ψ : SparseState N s b W) :
      liftSlice L (embedSparseState hM ψ) = embedSparseState hM (L ψ) := by
    ext ⟨q, c, p⟩
    change (L (WithLp.toLp 2 fun p' => (embedSparseState hM ψ).ofLp (q, c, p'))).ofLp p = _
    rw [embedSparseState_apply]
    by_cases h : q = ⟨0, hM⟩ ∧ c = false
    · rcases h with ⟨rfl, rfl⟩
      have harg : (WithLp.toLp 2 fun p' =>
          (embedSparseState hM ψ).ofLp (⟨0, hM⟩, false, p')) = ψ := by
        ext p'; simp [embedSparseState_apply]
      simp [harg]
    · have harg : (WithLp.toLp 2 fun p' => (embedSparseState hM ψ).ofLp (q, c, p')) = 0 := by
        ext p'; simp [embedSparseState_apply, h]
      simp [h, harg]
  -- Step 1: `x`-independent permutation handling `pos`, `posInv`, and the `v₀` shift on `val`.
  let basePerm : Equiv.Perm P :=
    { toFun := fun (i, op, j, ν, z, w) =>
        match op with
        | .pos => (i, .pos, finAddMod j (pos i ν), ν, z, w)
        | .posInv => (i, .posInv, finSubMod j (pos i ν), ν, z, w)
        | .val => (i, .val, j, ν, fun k => z k ^^ v₀ i j k, w)
        | .noop => (i, .noop, j, ν, z, w)
      invFun := fun (i, op, j, ν, z, w) =>
        match op with
        | .pos => (i, .pos, finSubMod j (pos i ν), ν, z, w)
        | .posInv => (i, .posInv, finAddMod j (pos i ν), ν, z, w)
        | .val => (i, .val, j, ν, fun k => z k ^^ v₀ i j k, w)
        | .noop => (i, .noop, j, ν, z, w)
      left_inv := fun (i, op, j, ν, z, w) => by
        cases op <;> simp [finSubMod_finAddMod, finAddMod_finSubMod]
      right_inv := fun (i, op, j, ν, z, w) => by
        cases op <;> simp [finSubMod_finAddMod, finAddMod_finSubMod] }
  let Vbase : SparseState N s b W →ₗᵢ[ℂ] SparseState N s b W :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ basePerm).toLinearIsometry
  -- Step 2: Walsh–Hadamard on `z : BitString b` restricted to `op = .val`.
  let Vwalsh : SparseState N s b W →ₗᵢ[ℂ] SparseState N s b W :=
    { toFun := fun ψ => WithLp.toLp 2 fun (i, op, j, ν, z, w) =>
        match op with
        | .val => (walshHadamard b (WithLp.toLp 2 fun z' =>
            ψ.ofLp (i, .val, j, ν, z', w))).ofLp z
        | op' => ψ.ofLp (i, op', j, ν, z, w)
      map_add' := fun ψ φ => by
        ext ⟨i, op, j, ν, z, w⟩
        cases op
        · rfl
        · rfl
        · have harg : (WithLp.toLp 2 fun z' => (ψ + φ).ofLp (i, .val, j, ν, z', w)) =
              (WithLp.toLp 2 fun z' => ψ.ofLp (i, .val, j, ν, z', w)) +
              (WithLp.toLp 2 fun z' => φ.ofLp (i, .val, j, ν, z', w)) := by ext _; rfl
          change (walshHadamard b _).ofLp z = _
          rw [harg, map_add]; rfl
        · rfl
      map_smul' := fun a ψ => by
        ext ⟨i, op, j, ν, z, w⟩
        cases op
        · rfl
        · rfl
        · have harg : (WithLp.toLp 2 fun z' => (a • ψ).ofLp (i, .val, j, ν, z', w)) =
              a • (WithLp.toLp 2 fun z' => ψ.ofLp (i, .val, j, ν, z', w)) := by ext _; rfl
          change (walshHadamard b _).ofLp z = _
          rw [harg, map_smul]; rfl
        · rfl
      norm_map' := fun ψ => by
        have hsq : ‖(WithLp.toLp 2 fun (i, op, j, ν, z, w) =>
            match op with
            | .val => (walshHadamard b (WithLp.toLp 2 fun z' =>
                ψ.ofLp (i, .val, j, ν, z', w))).ofLp z
            | op' => ψ.ofLp (i, op', j, ν, z, w) : SparseState N s b W)‖ ^ 2 =
            ‖ψ‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ => sum_congr rfl fun op _ =>
            sum_congr rfl fun j _ => sum_congr rfl fun ν _ => ?_
          cases op
          · rfl
          · rfl
          · rw [sum_comm]
            conv_rhs => rw [sum_comm]
            refine sum_congr rfl fun w _ => ?_
            have hw := congrArg (· ^ 2) ((walshHadamard b).norm_map
              (WithLp.toLp 2 fun z' => ψ.ofLp (i, .val, j, ν, z', w)))
            simpa only [EuclideanSpace.norm_sq_eq] using hw
          · rfl
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  -- Step 3: Routing permutation moving `(idx i j, bitDot u Δ)` into the query & control registers.
  let Δ (i j : Fin N) : BitString b := fun k => v₀ i j k ^^ v₁ i j k
  let idxOf : P → Fin M := fun (i, _, j, _, _, _) => idx i j
  let ctrlOf : P → Bool := fun (i, op, j, _, u, _) =>
    match op with
    | .val => bitDot u (Δ i j)
    | _ => false
  let routePerm : Equiv.Perm (Fin M × Bool × P) :=
    { toFun := fun (q, c, p) => (finAddMod q (idxOf p), c ^^ ctrlOf p, p)
      invFun := fun (q, c, p) => (finSubMod q (idxOf p), c ^^ ctrlOf p, p)
      left_inv := fun (q, c, p) => by simp [finSubMod_finAddMod]
      right_inv := fun (q, c, p) => by simp [finAddMod_finSubMod] }
  let Upre : State M P →ₗᵢ[ℂ] State M P :=
    (permute routePerm).toLinearIsometry.comp (liftSlice (Vwalsh.comp Vbase))
  let Upost : State M P →ₗᵢ[ℂ] State M P :=
    (liftSlice Vwalsh).comp (permute routePerm.symm).toLinearIsometry
  -- Key single-step identity: `Upost (phaseOracle x (Upre (embed ψ))) = embed (oracleStep ψ)`.
  have hstep_sim (x : BitString M) (ψ : SparseState N s b W) :
      Upost (phaseOracle x (Upre (embedSparseState hM ψ))) =
        embedSparseState hM (sparseOracleStep pos enc (A x) ψ) := by
    set φ : SparseState N s b W := Vwalsh (Vbase ψ)
    have hpre : Upre (embedSparseState hM ψ) = permute routePerm (embedSparseState hM φ) := by
      simp only [Upre, LinearIsometry.coe_comp, Function.comp_apply,
        LinearIsometryEquiv.coe_toLinearIsometry, hlift_embed, φ]
    rw [hpre]
    -- Evaluate the routed phase oracle on `embed φ`.
    let phased : SparseState N s b W := WithLp.toLp 2 fun p =>
      (if ctrlOf p && x (idxOf p) then (-1 : ℂ) else 1) * φ.ofLp p
    have hmid : permute routePerm.symm (phaseOracle x (permute routePerm (embedSparseState hM φ))) =
        embedSparseState hM phased := by
      ext ⟨q, c, p⟩
      simp only [permute_apply, Equiv.symm_symm, phaseOracle_apply, routePerm, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk, phased]
      rw [embedSparseState_apply, embedSparseState_apply]
      simp only [finSubMod_finAddMod, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      by_cases hqc : q = ⟨0, hM⟩ ∧ c = false
      · rcases hqc with ⟨rfl, rfl⟩
        simp [finAddMod_zero_left]
      · simp [hqc]
    have hpost : Upost (phaseOracle x (permute routePerm (embedSparseState hM φ))) =
        embedSparseState hM (Vwalsh phased) := by
      simp only [Upost, LinearIsometry.coe_comp, Function.comp_apply,
        LinearIsometryEquiv.coe_toLinearIsometry, hmid, hlift_embed]
    rw [hpost]
    congr 1
    ext ⟨i, op, j, ν, z, w⟩
    cases op with
    | pos =>
      simp [Vwalsh, phased, φ, Vbase, basePerm, sparseOracleStep_apply, ctrlOf]
    | posInv =>
      simp [Vwalsh, phased, φ, Vbase, basePerm, sparseOracleStep_apply, ctrlOf]
    | noop =>
      simp [Vwalsh, phased, φ, Vbase, basePerm, sparseOracleStep_apply, ctrlOf]
    | val =>
      have hVwalsh_apply : (Vwalsh phased).ofLp (i, .val, j, ν, z, w) =
          (walshHadamard b (WithLp.toLp 2 fun u =>
            (if bitDot u (Δ i j) && x (idx i j) then (-1 : ℂ) else 1) *
              (walshHadamard b (WithLp.toLp 2 fun z' =>
                (Vbase ψ).ofLp (i, .val, j, ν, z', w))).ofLp u)).ofLp z := rfl
      rw [hVwalsh_apply]
      have harg : (WithLp.toLp 2 fun u =>
            (if bitDot u (Δ i j) && x (idx i j) then (-1 : ℂ) else 1) *
              (walshHadamard b (WithLp.toLp 2 fun z' =>
                (Vbase ψ).ofLp (i, .val, j, ν, z', w))).ofLp u) =
          (WithLp.toLp 2 fun u =>
            (if bitDot u (if x (idx i j) then Δ i j else fun _ => false) then (-1 : ℂ) else 1) *
              (walshHadamard b (WithLp.toLp 2 fun z' =>
                (Vbase ψ).ofLp (i, .val, j, ν, z', w))).ofLp u) := by
        ext u
        cases hx : x (idx i j)
        · have hzero : bitDot u (fun _ => false) = false := by
            simp only [bitDot, Bool.and_false]
            change Cslib.parityOn univ (fun _ : Fin b => false) = false
            simp [Cslib.parityOn]
          simp [hzero]
        · simp
      rw [harg, walshHadamard_phase_walshHadamard]
      simp only [Vbase, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, basePerm,
        Equiv.coe_fn_symm_mk, sparseOracleStep_apply, sparseOraclePerm_symm_val]
      apply congrArg ψ.ofLp
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))))
      funext k
      rw [hdep x i j]
      cases hx : x (idx i j)
      · change ((z k ^^ false) ^^ v₀ i j k) = (z k ^^ v₀ i j k)
        simp
      · simp only [↓reduceIte, Δ]
        cases z k <;> cases v₀ i j k <;> cases v₁ i j k <;> rfl
  -- Assemble the `T`-query algorithm `U`.
  let U : ℕ → State M P →ₗᵢ[ℂ] State M P := fun t =>
    if alg.queries = 0 then
      if t = 0 then liftSlice (alg.step 0) else LinearIsometry.id
    else if t = 0 then Upre.comp (liftSlice (alg.step 0))
    else if t < alg.queries then Upre.comp ((liftSlice (alg.step t)).comp Upost)
    else if t = alg.queries then (liftSlice (alg.step alg.queries)).comp Upost
    else LinearIsometry.id
  refine ⟨U, fun x => ?_⟩
  rcases Nat.eq_zero_or_pos alg.queries with hT0 | hTpos
  · simp only [runSparseAlg_eq_steps, hT0, run, runSparseAlgSteps_zero, U, ↓reduceIte, hlift_embed]
  · -- Invariant for `t < T`: `run U (embed init) x t = Upre (embed (runSparseAlgSteps t))`.
    have hinv : ∀ t < alg.queries,
        run U (embedSparseState hM alg.init) x t =
          Upre (embedSparseState hM (runSparseAlgSteps alg pos enc (A x) t)) := by
      intro t ht
      induction t with
      | zero =>
        simp only [run, runSparseAlgSteps_zero, U, Nat.ne_of_gt hTpos, ↓reduceIte,
          LinearIsometry.coe_comp, Function.comp_apply, hlift_embed]
      | succ t ih =>
        rw [run, runSparseAlgSteps_succ, ih (by omega)]
        simp only [U, Nat.ne_of_gt hTpos, Nat.succ_ne_zero, ht, ↓reduceIte,
          LinearIsometry.coe_comp, Function.comp_apply, hstep_sim, hlift_embed]
    cases hT : alg.queries with
    | zero => omega
    | succ T' =>
      rw [runSparseAlg_eq_steps, hT, run, runSparseAlgSteps_succ]
      have hprev := hinv T' (by omega)
      rw [hprev]
      simp only [U, hT, Nat.succ_ne_zero, lt_self_iff_false, ↓reduceIte, LinearIsometry.coe_comp,
        Function.comp_apply, hstep_sim, hlift_embed]

end Papers.arxiv_2601_16697
