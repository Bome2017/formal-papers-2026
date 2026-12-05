module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longcheng Li, Qian Li, Xingjian Li, Qipeng
   Liu, "Impossibility of Perfectly Complete Many-Round Key Agreement in the QROM",
   arXiv:2608.03824, https://arxiv.org/abs/2608.03824. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Quantum Random Oracle Model, Polynomial Method, and QCCC Key Agreement

Formalizes Section 2.1 (`prop:polynomial-method`), Section 2.2 (QROM and QCCC key agreement),
and Section 3.1 (`lem:rectangularity`) of "Impossibility of Perfectly Complete Many-Round Key
Agreement in the QROM" (`arXiv:2608.03824`).

## Main definitions

* `Papers.arxiv_2608_03824.PartyReg`: local quantum register `ι × Bool × W` (oracle query
  address, response qubit, and finite workspace).
* `Papers.arxiv_2608_03824.bitOracle` and `Papers.arxiv_2608_03824.bitOracleMatrix`: the
  standard Boolean-output quantum oracle `O_{H_z} |x, u⟩ = |x, u ⊕ H_z(x)⟩`.
* `Papers.arxiv_2608_03824.PostselectedQueryAlg`: a quantum query algorithm with arbitrary
  oracle-independent linear operators / projections and `d` oracle queries.
* `Papers.arxiv_2608_03824.QCCCInteraction` and `Papers.arxiv_2608_03824.QCCCProtocol`:
  finite-round quantum computation with classical communication (QCCC) key-agreement protocol
  with independent mixed initial private states, arbitrary local CPTP channels and Kraus
  instruments, superposition oracle queries, and final key POVMs.

## Main results

* `Papers.arxiv_2608_03824.bbcmw_acceptance_prob_totalDegree` and
  `Papers.arxiv_2608_03824.postselected_norm_sq_totalDegree`: Lemma 2.2
  (`prop:polynomial-method`, BBCMW01), both for standard acceptance probabilities (via
  `Cslib.Quantum.measureProb_run_mem_lowDegree`) and for arbitrary postselected branches.
* `Papers.arxiv_2608_03824.QCCCProtocol.transcript_rectangularity`: Lemma 3.2
  (`lem:rectangularity`), proving `Pr[T = t, K_A = a, K_B = b | z] = A_{t, a}(z) * B_{t, b}(z)`
  with `A_{t, a}, B_{t, b} ≥ 0`, `deg(A_{t, a}) ≤ 2 q_A`, and `deg(B_{t, b}) ≤ 2 q_B`.
-/

public section

namespace Papers.arxiv_2608_03824

open Finset Matrix Cslib.BitString Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Standard bit-XOR quantum oracle `O_{H_z}` -/

/-- A party's local quantum basis register `ι × Bool × W`: query address `ι`, response qubit
`Bool`, and finite local workspace `W`. -/
abbrev PartyReg (ι W : Type*) := ι × Bool × W

/-- The standard bit-XOR quantum oracle `O_{H_z} |x, u, w⟩ = |x, u ⊕ H_z(x), w⟩` as a linear map
on `EuclideanSpace ℂ (PartyReg ι W)`. -/
noncomputable def bitOracle {ι W : Type*} (z : ι → Bool) :
    EuclideanSpace ℂ (PartyReg ι W) →ₗ[ℂ] EuclideanSpace ℂ (PartyReg ι W) where
  toFun ψ := WithLp.toLp 2 fun p ↦ ψ.ofLp (p.1, xor p.2.1 (z p.1), p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate action of `bitOracle`. -/
theorem bitOracle_apply {ι W : Type*} (z : ι → Bool) (ψ : EuclideanSpace ℂ (PartyReg ι W))
    (x : ι) (u : Bool) (w : W) :
    (bitOracle z ψ).ofLp (x, u, w) = ψ.ofLp (x, xor u (z x), w) := by
  unfold bitOracle
  rfl

/-- Action of `bitOracle z` on computational basis states:
`O_{H_z} |x, u, w⟩ = |x, u ⊕ z(x), w⟩`. -/
theorem bitOracle_ket {ι W : Type*} [DecidableEq ι] [DecidableEq W] (z : ι → Bool)
    (x : ι) (u : Bool) (w : W) :
    bitOracle z (ket (x, u, w)) = ket (x, xor u (z x), w) := by
  have hxor (a b c : Bool) : (xor a b = c) ↔ (a = xor c b) := by
    cases a <;> cases b <;> cases c <;> decide
  ext ⟨x', u', w'⟩
  simp only [bitOracle_apply, ket_apply, Prod.mk.injEq]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨rfl, hu, rfl⟩
    exact ⟨rfl, (hxor u' (z x') u).mp hu, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, (hxor _ (z x') u).mpr rfl, rfl⟩

/-- Matrix representation of the bit-XOR quantum oracle `O_{H_z}` on `PartyReg ι W`. -/
noncomputable def bitOracleMatrix {ι W : Type*} [DecidableEq ι] [DecidableEq W]
    (z : ι → Bool) : Matrix (PartyReg ι W) (PartyReg ι W) ℂ :=
  Matrix.of fun p q ↦ if p = (q.1, xor q.2.1 (z q.1), q.2.2) then 1 else 0

/-- Entry formula for `bitOracleMatrix`. -/
theorem bitOracleMatrix_apply {ι W : Type*} [DecidableEq ι] [DecidableEq W]
    (z : ι → Bool) (p q : PartyReg ι W) :
    bitOracleMatrix z p q = if p = (q.1, xor q.2.1 (z q.1), q.2.2) then 1 else 0 := by
  unfold bitOracleMatrix
  rfl

/-- `bitOracleMatrix z` acts on state vectors as `bitOracle z`. -/
theorem bitOracleMatrix_mulVec {ι W : Type*} [Fintype ι] [Fintype W]
    [DecidableEq ι] [DecidableEq W] (z : ι → Bool) (ψ : EuclideanSpace ℂ (PartyReg ι W)) :
    bitOracleMatrix z *ᵥ ψ.ofLp = (bitOracle z ψ).ofLp := by
  funext ⟨x, u, w⟩
  simp only [mulVec, dotProduct, bitOracleMatrix_apply, bitOracle_apply]
  rw [Finset.sum_eq_single (x, xor u (z x), w)]
  · have hxor : xor (xor u (z x)) (z x) = u := by cases u <;> cases z x <;> rfl
    simp [hxor]
  · intro ⟨x', u', w'⟩ _ hne
    have hnot : ¬ ((x, u, w) = (x', xor u' (z x'), w')) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      apply hne
      have hxor : xor (xor u' (z x)) (z x) = u' := by cases u' <;> cases z x <;> rfl
      simp [hxor]
    simp [hnot]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The bit-XOR oracle matrix is Hermitian (`O_{H_z}ᴴ = O_{H_z}`). -/
theorem bitOracleMatrix_conjTranspose {ι W : Type*} [DecidableEq ι] [DecidableEq W]
    (z : ι → Bool) : (bitOracleMatrix (W := W) z)ᴴ = bitOracleMatrix (W := W) z := by
  ext ⟨x₁, u₁, w₁⟩ ⟨x₂, u₂, w₂⟩
  simp only [conjTranspose_apply, bitOracleMatrix_apply, Prod.mk.injEq]
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hw : w₁ = w₂
    · subst hw
      have hiff : (u₂ = xor u₁ (z x₁)) ↔ (u₁ = xor u₂ (z x₁)) := by
        cases u₁ <;> cases u₂ <;> cases z x₁ <;> decide
      by_cases hu : u₁ = xor u₂ (z x₁)
      · have hu' : u₂ = xor u₁ (z x₁) := hiff.mpr hu
        split_ifs with h1 h2 h3
        · exact star_one ℂ
        · exact absurd ⟨rfl, hu, rfl⟩ h2
        · exact absurd ⟨rfl, hu', rfl⟩ h1
        · exact absurd ⟨rfl, hu', rfl⟩ h1
      · have hu' : ¬ (u₂ = xor u₁ (z x₁)) := mt hiff.mp hu
        split_ifs with h1 h2 h3
        · exact absurd h1.2.1 hu'
        · exact absurd h1.2.1 hu'
        · exact absurd h3.2.1 hu
        · exact star_zero ℂ
    · have hw' : ¬ (w₂ = w₁) := Ne.symm hw
      simp [hw, hw']
  · have hx' : ¬ (x₂ = x₁) := Ne.symm hx
    simp [hx, hx']

/-- The bit-XOR oracle matrix is an involution (`O_{H_z} * O_{H_z} = 1`). -/
theorem bitOracleMatrix_mul_self {ι W : Type*} [Fintype ι] [Fintype W]
    [DecidableEq ι] [DecidableEq W] (z : ι → Bool) :
    bitOracleMatrix (W := W) z * bitOracleMatrix (W := W) z = 1 := by
  ext ⟨x₁, u₁, w₁⟩ ⟨x₂, u₂, w₂⟩
  simp only [Matrix.mul_apply, bitOracleMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (x₁, xor u₁ (z x₁), w₁)]
  · have hxor : xor (xor u₁ (z x₁)) (z x₁) = u₁ := by cases u₁ <;> cases z x₁ <;> rfl
    have h1 : (x₁, u₁, w₁) = (x₁, xor (xor u₁ (z x₁)) (z x₁), w₁) := by simp [hxor]
    simp only [h1, ↓reduceIte, one_mul]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨hu, rfl⟩
      have : u₁ = u₂ := by cases u₁ <;> cases u₂ <;> cases hzx : z x₁ <;> simp_all
      simp [this]
    · intro h
      rcases Prod.mk.inj h with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      simp [hxor]
  · intro ⟨x, u, w⟩ _ hne
    have hnot : ¬ ((x₁, u₁, w₁) = (x, xor u (z x), w)) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      apply hne
      have hxor : xor (xor u (z x₁)) (z x₁) = u := by cases u <;> cases z x₁ <;> rfl
      simp [hxor]
    simp [hnot]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `bitOracleMatrix z` satisfies the isometry identity `Oᴴ * O = 1`. -/
theorem bitOracleMatrix_conjTranspose_mul_self {ι W : Type*} [Fintype ι] [Fintype W]
    [DecidableEq ι] [DecidableEq W] (z : ι → Bool) :
    (bitOracleMatrix (W := W) z)ᴴ * bitOracleMatrix (W := W) z = 1 := by
  rw [bitOracleMatrix_conjTranspose, bitOracleMatrix_mul_self]

/-- Every matrix entry of `bitOracleMatrix z` has degree at most `1` as a function of `z`. -/
theorem bitOracleMatrix_entry_mem_lowDegree {ι W : Type*} [DecidableEq ι] [DecidableEq W]
    (p q : PartyReg ι W) :
    (fun z : ι → Bool ↦ bitOracleMatrix z p q) ∈ lowDegree ℂ ι 1 := by
  rcases p with ⟨x₁, u₁, w₁⟩
  rcases q with ⟨x₂, u₂, w₂⟩
  by_cases hxw : x₁ = x₂ ∧ w₁ = w₂
  · rcases hxw with ⟨rfl, rfl⟩
    by_cases hu : u₁ = u₂
    · subst hu
      have hfun : (fun z : ι → Bool ↦ bitOracleMatrix z (x₁, u₁, w₁) (x₁, u₁, w₁)) =
          1 - fun z ↦ bitVal ℂ (z x₁) := by
        funext z
        simp only [bitOracleMatrix_apply, Pi.sub_apply, Pi.one_apply, Prod.mk.injEq, true_and,
          and_true]
        cases hz : z x₁ <;> cases u₁ <;> simp
      rw [hfun]
      exact one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℂ) x₁)
    · have hfun : (fun z : ι → Bool ↦ bitOracleMatrix z (x₁, u₁, w₁) (x₁, u₂, w₁)) =
          fun z ↦ bitVal ℂ (z x₁) := by
        funext z
        simp only [bitOracleMatrix_apply, Prod.mk.injEq, true_and, and_true]
        cases hz : z x₁ <;> cases u₁ <;> cases u₂ <;> simp_all
      rw [hfun]
      exact bitVal_mem_lowDegree (R := ℂ) x₁
  · have hfun : (fun z : ι → Bool ↦ bitOracleMatrix z (x₁, u₁, w₁) (x₂, u₂, w₂)) = fun _ ↦ 0 := by
      funext z
      simp only [bitOracleMatrix_apply, Prod.mk.injEq]
      split_ifs with h
      · exact (hxw ⟨h.1, h.2.2⟩).elim
      · rfl
    rw [hfun]
    exact const_mem_lowDegree 1 0

/-! ### Polynomial method (`prop:polynomial-method`, BBCMW01) -/

/-- **Lemma 2.2 (`prop:polynomial-method`, BBCMW01 — standard acceptance probability)**:
after `d` quantum oracle queries in `Cslib.Quantum.run`, the acceptance probability of any
outcome set `S` has multilinear degree at most `2 * d`. -/
theorem bbcmw_acceptance_prob_totalDegree {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (d : ℕ)
    (S : Finset (Fin N × Bool × W)) :
    totalDegree (fun x ↦ measureProb (Cslib.Quantum.run U ψ₀ x d) S) ≤ 2 * d :=
  totalDegree_le_of_mem_lowDegree (measureProb_run_mem_lowDegree U ψ₀ d S)

/-- A quantum query algorithm with arbitrary oracle-independent linear steps (unitaries,
isometries, projections, Kraus operators / postselections) and `d` queries to the bit-XOR
oracle `O_{H_z}`. -/
inductive PostselectedQueryAlg (ι W : Type*) : ℕ → Type _ where
  /-- Initial oracle-independent state vector. -/
  | init (ψ₀ : EuclideanSpace ℂ (PartyReg ι W)) : PostselectedQueryAlg ι W 0
  /-- Apply an arbitrary oracle-independent linear operator (unitary, projection, Kraus op). -/
  | linOp {d : ℕ}
      (L : EuclideanSpace ℂ (PartyReg ι W) →ₗ[ℂ] EuclideanSpace ℂ (PartyReg ι W))
      (prev : PostselectedQueryAlg ι W d) : PostselectedQueryAlg ι W d
  /-- Apply one query to the bit-XOR oracle `O_{H_z}`. -/
  | query {d : ℕ} (prev : PostselectedQueryAlg ι W d) : PostselectedQueryAlg ι W (d + 1)

/-- Evaluate the (possibly subnormalized) postselected branch vector of `alg` on oracle `z`. -/
noncomputable def PostselectedQueryAlg.eval {ι W : Type*} :
    {d : ℕ} → PostselectedQueryAlg ι W d → (ι → Bool) → EuclideanSpace ℂ (PartyReg ι W)
  | _, .init ψ₀, _ => ψ₀
  | _, .linOp L prev, z => L (prev.eval z)
  | _, .query prev, z => bitOracle z (prev.eval z)

/-- Every amplitude of a `d`-query postselected quantum branch has degree at most `d` in `z`. -/
theorem postselected_amplitude_mem_lowDegree {ι W : Type*} [Finite ι] [Finite W]
    {d : ℕ} (alg : PostselectedQueryAlg ι W d) (p : PartyReg ι W) :
    (fun z ↦ (alg.eval z).ofLp p) ∈ lowDegree ℂ ι d := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype W := Fintype.ofFinite W
  induction alg generalizing p with
  | init ψ₀ => exact const_mem_lowDegree 0 (ψ₀.ofLp p)
  | linOp L prev ih =>
    have hlin : (fun z ↦ (L (prev.eval z)).ofLp p) =
        ∑ q : PartyReg ι W,
          (L (EuclideanSpace.single q 1)).ofLp p • fun z ↦ (prev.eval z).ofLp q := by
      funext z
      have hrepr : prev.eval z =
          ∑ q : PartyReg ι W, (prev.eval z).ofLp q • EuclideanSpace.single q (1 : ℂ) := by
        simpa [EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (PartyReg ι W) ℂ).sum_repr (prev.eval z)).symm
      conv_lhs => rw [hrepr]
      simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    change (fun z ↦ (L (prev.eval z)).ofLp p) ∈ lowDegree ℂ ι _
    rw [hlin]
    exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (ih q)
  | @query d' prev ih =>
    have hq : (fun z ↦ (bitOracle z (prev.eval z)).ofLp p) =
        ∑ q : PartyReg ι W,
          (fun z ↦ bitOracleMatrix z p q) * (fun z ↦ (prev.eval z).ofLp q) := by
      funext z
      have hmv := congrFun (bitOracleMatrix_mulVec z (prev.eval z)) p
      simpa only [mulVec, dotProduct, Finset.sum_apply, Pi.mul_apply] using hmv.symm
    change (fun z ↦ (bitOracle z (prev.eval z)).ofLp p) ∈ lowDegree ℂ ι (d' + 1)
    rw [hq]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    have hmul := mul_mem_lowDegree (bitOracleMatrix_entry_mem_lowDegree p q) (ih q)
    rwa [Nat.add_comm 1 d'] at hmul

/-- **Lemma 2.2 (`prop:polynomial-method`, BBCMW01 — postselected branch)**:
the squared norm of any fixed postselected branch of a `d`-query quantum algorithm has
multilinear degree at most `2 * d`. -/
theorem postselected_norm_sq_totalDegree {ι W : Type*} [Fintype ι] [Fintype W]
    {d : ℕ} (alg : PostselectedQueryAlg ι W d) :
    totalDegree (fun z ↦ ‖alg.eval z‖ ^ 2) ≤ 2 * d := by
  refine totalDegree_le_of_mem_lowDegree ?_
  have hsq : (fun z ↦ ‖alg.eval z‖ ^ 2) =
      ∑ p : PartyReg ι W,
        ((fun z ↦ ((alg.eval z).ofLp p).re) ^ 2 + (fun z ↦ ((alg.eval z).ofLp p).im) ^ 2) := by
    funext z
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.pow_apply, Complex.sq_norm, Complex.normSq_apply]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsq]
  exact sum_mem_lowDegree _ fun p _ ↦ Submodule.add_mem _
    (pow_mem_lowDegree (re_mem_lowDegree (postselected_amplitude_mem_lowDegree alg p)) 2)
    (pow_mem_lowDegree (im_mem_lowDegree (postselected_amplitude_mem_lowDegree alg p)) 2)

/-! ### Degree tracking for matrix-valued density evolutions -/

private theorem matrix_mul_entry_mem_lowDegree {ι α β γ : Type*} [Fintype β]
    {d₁ d₂ : ℕ} {A : (ι → Bool) → Matrix α β ℂ} {B : (ι → Bool) → Matrix β γ ℂ}
    (hA : ∀ i j, (fun z ↦ A z i j) ∈ lowDegree ℂ ι d₁)
    (hB : ∀ j k, (fun z ↦ B z j k) ∈ lowDegree ℂ ι d₂)
    (i : α) (k : γ) :
    (fun z ↦ (A z * B z) i k) ∈ lowDegree ℂ ι (d₁ + d₂) := by
  have hfun : (fun z ↦ (A z * B z) i k) =
      ∑ j : β, (fun z ↦ A z i j) * (fun z ↦ B z j k) := by
    funext z
    simp [Matrix.mul_apply]
  rw [hfun]
  exact sum_mem_lowDegree _ fun j _ ↦ mul_mem_lowDegree (hA i j) (hB j k)

private theorem matrix_const_conj_mem_lowDegree {ι α : Type*} [Fintype α] {d : ℕ}
    (K : Matrix α α ℂ) {ρ : (ι → Bool) → Matrix α α ℂ}
    (hρ : ∀ i j, (fun z ↦ ρ z i j) ∈ lowDegree ℂ ι d) (i j : α) :
    (fun z ↦ (K * ρ z * Kᴴ) i j) ∈ lowDegree ℂ ι d := by
  have h1 : ∀ a b, (fun z ↦ (K * ρ z) a b) ∈ lowDegree ℂ ι d := by
    intro a b
    simpa only [Nat.zero_add] using matrix_mul_entry_mem_lowDegree
      (fun u v ↦ const_mem_lowDegree (R := ℂ) (ι := ι) 0 (K u v)) hρ a b
  simpa only [Nat.add_zero] using matrix_mul_entry_mem_lowDegree h1
    (fun u v ↦ const_mem_lowDegree (R := ℂ) (ι := ι) 0 (Kᴴ u v)) i j

private theorem matrix_bitOracle_conj_mem_lowDegree {ι W : Type*} [Fintype ι] [Fintype W]
    [DecidableEq ι] [DecidableEq W] {d : ℕ}
    {ρ : (ι → Bool) → Matrix (PartyReg ι W) (PartyReg ι W) ℂ}
    (hρ : ∀ i j, (fun z ↦ ρ z i j) ∈ lowDegree ℂ ι d)
    (i j : PartyReg ι W) :
    (fun z ↦ (bitOracleMatrix (W := W) z * ρ z * (bitOracleMatrix (W := W) z)ᴴ) i j) ∈
      lowDegree ℂ ι (d + 2) := by
  simp_rw [bitOracleMatrix_conjTranspose (W := W)]
  have h1 : ∀ a b, (fun z ↦ (bitOracleMatrix (W := W) z * ρ z) a b) ∈ lowDegree ℂ ι (1 + d) :=
    fun a b ↦ matrix_mul_entry_mem_lowDegree bitOracleMatrix_entry_mem_lowDegree hρ a b
  have h2 := matrix_mul_entry_mem_lowDegree h1
    (fun u v ↦ bitOracleMatrix_entry_mem_lowDegree (W := W) u v) i j
  have hdeg : 1 + d + 1 = d + 2 := by omega
  rwa [hdeg] at h2

private theorem povm_densityProb_mem_lowDegree {ι A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq S] {d : ℕ} (M : POVM A S) {ρ : (ι → Bool) → Matrix S S ℂ}
    (hρ : ∀ i j, (fun z ↦ ρ z i j) ∈ lowDegree ℂ ι d) (a : A) :
    (fun z ↦ M.densityProb (ρ z) a) ∈ lowDegree ℝ ι d := by
  have htr : (fun z ↦ (M.effect a * ρ z).trace) ∈ lowDegree ℂ ι d := by
    have hsum : (fun z ↦ (M.effect a * ρ z).trace) =
        ∑ i : S, fun z ↦ (M.effect a * ρ z) i i := by
      funext z
      simp [Matrix.trace]
    rw [hsum]
    refine sum_mem_lowDegree _ fun i _ ↦ ?_
    simpa only [Nat.zero_add] using matrix_mul_entry_mem_lowDegree
      (fun u v ↦ const_mem_lowDegree (R := ℂ) (ι := ι) 0 (M.effect a u v)) hρ i i
  exact re_mem_lowDegree htr

/-! ### Finite-round QCCC key-agreement protocols in the QROM -/

/-- A finite-round interactive QCCC execution between Alice (workspace `W_A`) and Bob
(workspace `W_B`) over Boolean random oracle domain `ι`, producing a classical public transcript
of finite type `T`. Parties may interleave arbitrary transcript-conditioned CPTP Kraus channels,
coherent queries to `O_{H_z}`, and classical-message quantum instruments. -/
inductive QCCCInteraction (ι W_A W_B : Type) [Fintype ι] [Fintype W_A] [Fintype W_B]
    [DecidableEq ι] [DecidableEq W_A] [DecidableEq W_B] : Type → Type 1 where
  /-- Empty transcript at the start of the protocol. -/
  | start : QCCCInteraction ι W_A W_B Unit
  /-- Alice applies a transcript-conditioned local CPTP Kraus channel. -/
  | aliceChannel {T E : Type} [instE : Fintype E] (prior : QCCCInteraction ι W_A W_B T)
      (kraus : T → E → Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ)
      (tp : ∀ t, ∑ e, (kraus t e)ᴴ * kraus t e = 1) :
      QCCCInteraction ι W_A W_B T
  /-- Bob applies a transcript-conditioned local CPTP Kraus channel. -/
  | bobChannel {T E : Type} [instE : Fintype E] (prior : QCCCInteraction ι W_A W_B T)
      (kraus : T → E → Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)
      (tp : ∀ t, ∑ e, (kraus t e)ᴴ * kraus t e = 1) :
      QCCCInteraction ι W_A W_B T
  /-- Alice conditionally makes one coherent quantum query to `O_{H_z}`. -/
  | aliceQuery {T : Type} (prior : QCCCInteraction ι W_A W_B T)
      (enabled : T → Bool) : QCCCInteraction ι W_A W_B T
  /-- Bob conditionally makes one coherent quantum query to `O_{H_z}`. -/
  | bobQuery {T : Type} (prior : QCCCInteraction ι W_A W_B T)
      (enabled : T → Bool) : QCCCInteraction ι W_A W_B T
  /-- Alice executes a local quantum instrument and sends classical message `m : M`. -/
  | aliceSend {T M E : Type} [instM : Fintype M] [instE : Fintype E]
      (prior : QCCCInteraction ι W_A W_B T)
      (kraus : T → M → E → Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ)
      (tp : ∀ t, ∑ m, ∑ e, (kraus t m e)ᴴ * kraus t m e = 1) :
      QCCCInteraction ι W_A W_B (T × M)
  /-- Bob executes a local quantum instrument and sends classical message `m : M`. -/
  | bobSend {T M E : Type} [instM : Fintype M] [instE : Fintype E]
      (prior : QCCCInteraction ι W_A W_B T)
      (kraus : T → M → E → Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)
      (tp : ∀ t, ∑ m, ∑ e, (kraus t m e)ᴴ * kraus t m e = 1) :
      QCCCInteraction ι W_A W_B (T × M)

namespace QCCCInteraction

variable {ι W_A W_B : Type} [Fintype ι] [Fintype W_A] [Fintype W_B]
  [DecidableEq ι] [DecidableEq W_A] [DecidableEq W_B]

/-- Every interaction's transcript type is canonically finite. -/
private theorem nonempty_fintypeOf {T : Type} (inter : QCCCInteraction ι W_A W_B T) :
    Nonempty (Fintype T) := by
  induction inter with
  | start => exact ⟨inferInstance⟩
  | aliceChannel _ _ _ ih => exact ih
  | bobChannel _ _ _ ih => exact ih
  | aliceQuery _ _ ih => exact ih
  | bobQuery _ _ ih => exact ih
  | aliceSend _ _ _ ih => exact ih.map fun instT ↦ @instFintypeProd _ _ instT inferInstance
  | bobSend _ _ _ ih => exact ih.map fun instT ↦ @instFintypeProd _ _ instT inferInstance

/-- Number of quantum oracle queries made by Alice along transcript `t`. -/
@[expose] def aliceQueries : {T : Type} → QCCCInteraction ι W_A W_B T → T → ℕ
  | _, .start, _ => 0
  | _, .aliceChannel (instE := _) p _ _, t => p.aliceQueries t
  | _, .bobChannel (instE := _) p _ _, t => p.aliceQueries t
  | _, .aliceQuery p en, t => p.aliceQueries t + if en t then 1 else 0
  | _, .bobQuery p _, t => p.aliceQueries t
  | _, .aliceSend (instM := _) (instE := _) p _ _, (t, _) => p.aliceQueries t
  | _, .bobSend (instM := _) (instE := _) p _ _, (t, _) => p.aliceQueries t

/-- Number of quantum oracle queries made by Bob along transcript `t`. -/
@[expose] def bobQueries : {T : Type} → QCCCInteraction ι W_A W_B T → T → ℕ
  | _, .start, _ => 0
  | _, .aliceChannel (instE := _) p _ _, t => p.bobQueries t
  | _, .bobChannel (instE := _) p _ _, t => p.bobQueries t
  | _, .aliceQuery p _, t => p.bobQueries t
  | _, .bobQuery p en, t => p.bobQueries t + if en t then 1 else 0
  | _, .aliceSend (instM := _) (instE := _) p _ _, (t, _) => p.bobQueries t
  | _, .bobSend (instM := _) (instE := _) p _ _, (t, _) => p.bobQueries t

/-- Genuine bipartite unnormalized post-interaction joint density matrix on
`PartyReg ι W_A × PartyReg ι W_B` conditioned on oracle `z` and classical transcript `t`. -/
noncomputable def jointState
    (ρ₀ : Matrix (PartyReg ι W_A × PartyReg ι W_B) (PartyReg ι W_A × PartyReg ι W_B) ℂ)
    (z : ι → Bool) :
    {T : Type} → QCCCInteraction ι W_A W_B T → T →
      Matrix (PartyReg ι W_A × PartyReg ι W_B) (PartyReg ι W_A × PartyReg ι W_B) ℂ
  | _, .start, _ => ρ₀
  | _, .aliceChannel (instE := _) p K _, t =>
    ∑ e, (K t e ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)) *
      p.jointState ρ₀ z t *
      (K t e ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ))ᴴ
  | _, .bobChannel (instE := _) p K _, t =>
    ∑ e, ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ K t e) *
      p.jointState ρ₀ z t *
      ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ K t e)ᴴ
  | _, .aliceQuery p en, t =>
    if en t then
      (bitOracleMatrix z ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)) *
        p.jointState ρ₀ z t *
        (bitOracleMatrix z ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ))ᴴ
    else p.jointState ρ₀ z t
  | _, .bobQuery p en, t =>
    if en t then
      ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ bitOracleMatrix z) *
        p.jointState ρ₀ z t *
        ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ bitOracleMatrix z)ᴴ
    else p.jointState ρ₀ z t
  | _, .aliceSend (instM := _) (instE := _) p K _, (t, m) =>
    ∑ e, (K t m e ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)) *
      p.jointState ρ₀ z t *
      (K t m e ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ))ᴴ
  | _, .bobSend (instM := _) (instE := _) p K _, (t, m) =>
    ∑ e, ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ K t m e) *
      p.jointState ρ₀ z t *
      ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ K t m e)ᴴ

/-- Alice's local unnormalized branch density matrix given classical transcript `t` and oracle `z`,
with incoming messages hardwired to `t`. -/
noncomputable def aliceState
    (ρA : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) (z : ι → Bool) :
    {T : Type} → QCCCInteraction ι W_A W_B T → T →
      Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ
  | _, .start, _ => ρA
  | _, .aliceChannel (instE := _) p K _, t =>
    ∑ e, K t e * p.aliceState ρA z t * (K t e)ᴴ
  | _, .bobChannel (instE := _) p _ _, t => p.aliceState ρA z t
  | _, .aliceQuery p en, t =>
    if en t then bitOracleMatrix z * p.aliceState ρA z t * (bitOracleMatrix z)ᴴ
    else p.aliceState ρA z t
  | _, .bobQuery p _, t => p.aliceState ρA z t
  | _, .aliceSend (instM := _) (instE := _) p K _, (t, m) =>
    ∑ e, K t m e * p.aliceState ρA z t * (K t m e)ᴴ
  | _, .bobSend (instM := _) (instE := _) p _ _, (t, _) => p.aliceState ρA z t

/-- Bob's local unnormalized branch density matrix given classical transcript `t` and oracle `z`,
with incoming messages hardwired to `t`. -/
noncomputable def bobState
    (ρB : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ) (z : ι → Bool) :
    {T : Type} → QCCCInteraction ι W_A W_B T → T →
      Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ
  | _, .start, _ => ρB
  | _, .aliceChannel (instE := _) p _ _, t => p.bobState ρB z t
  | _, .bobChannel (instE := _) p K _, t =>
    ∑ e, K t e * p.bobState ρB z t * (K t e)ᴴ
  | _, .aliceQuery p _, t => p.bobState ρB z t
  | _, .bobQuery p en, t =>
    if en t then bitOracleMatrix z * p.bobState ρB z t * (bitOracleMatrix z)ᴴ
    else p.bobState ρB z t
  | _, .aliceSend (instM := _) (instE := _) p _ _, (t, _) => p.bobState ρB z t
  | _, .bobSend (instM := _) (instE := _) p K _, (t, m) =>
    ∑ e, K t m e * p.bobState ρB z t * (K t m e)ᴴ

private theorem sum_kronecker_left {α β γ : Type*} {s : Finset γ}
    (A : γ → Matrix α α ℂ) (B : Matrix β β ℂ) :
    (∑ i ∈ s, A i ⊗ₖ B) = (∑ i ∈ s, A i) ⊗ₖ B := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

private theorem sum_kronecker_right {α β γ : Type*} {s : Finset γ}
    (A : Matrix α α ℂ) (B : γ → Matrix β β ℂ) :
    (∑ i ∈ s, A ⊗ₖ B i) = A ⊗ₖ (∑ i ∈ s, B i) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- **Product-state factorization of QCCC executions**: starting from an independent product state
`ρA ⊗ₖ ρB`, every post-transcript joint state factors as `aliceState ρA z t ⊗ₖ bobState ρB z t`. -/
theorem jointState_kronecker {T : Type} (inter : QCCCInteraction ι W_A W_B T)
    (ρA : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ)
    (ρB : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ) (z : ι → Bool) (t : T) :
    inter.jointState (ρA ⊗ₖ ρB) z t = inter.aliceState ρA z t ⊗ₖ inter.bobState ρB z t := by
  induction inter with
  | start => rfl
  | aliceChannel p K _ ih =>
    simp only [jointState, aliceState, bobState, ih t, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, sum_kronecker_left]
  | bobChannel p K _ ih =>
    simp only [jointState, aliceState, bobState, ih t, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, sum_kronecker_right]
  | aliceQuery p en ih =>
    cases hen : en t <;>
      simp [jointState, aliceState, bobState, hen, ih t, conjTranspose_kronecker,
        ← mul_kronecker_mul]
  | bobQuery p en ih =>
    cases hen : en t <;>
      simp [jointState, aliceState, bobState, hen, ih t, conjTranspose_kronecker,
        ← mul_kronecker_mul]
  | aliceSend p K _ ih =>
    rcases t with ⟨t, m⟩
    simp only [jointState, aliceState, bobState, ih t, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, sum_kronecker_left]
  | bobSend p K _ ih =>
    rcases t with ⟨t, m⟩
    simp only [jointState, aliceState, bobState, ih t, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, sum_kronecker_right]

private theorem posSemidef_sum_kraus {α E : Type*} [Fintype α] [Fintype E]
    (K : E → Matrix α α ℂ) {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    (∑ e : E, K e * ρ * (K e)ᴴ).PosSemidef := by
  classical
  refine Finset.induction_on (Finset.univ : Finset E) ?_ ?_
  · simp [Matrix.PosSemidef.zero]
  · intro a s has hs
    rw [Finset.sum_insert has]
    exact (hρ.mul_mul_conjTranspose_same (K a)).add hs

/-- Alice's local branch density matrix stays positive semidefinite. -/
theorem posSemidef_aliceState {T : Type} (inter : QCCCInteraction ι W_A W_B T)
    {ρA : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ} (hρA : ρA.PosSemidef)
    (z : ι → Bool) (t : T) : (inter.aliceState ρA z t).PosSemidef := by
  induction inter with
  | start => exact hρA
  | aliceChannel p K _ ih => exact posSemidef_sum_kraus (K t) (ih t)
  | bobChannel p K _ ih => exact ih t
  | aliceQuery p en ih =>
    cases hen : en t
    · simpa [aliceState, hen] using ih t
    · simpa [aliceState, hen] using (ih t).mul_mul_conjTranspose_same (bitOracleMatrix z)
  | bobQuery p en ih => exact ih t
  | aliceSend p K _ ih => exact posSemidef_sum_kraus (K t.1 t.2) (ih t.1)
  | bobSend p K _ ih => exact ih t.1

/-- Bob's local branch density matrix stays positive semidefinite. -/
theorem posSemidef_bobState {T : Type} (inter : QCCCInteraction ι W_A W_B T)
    {ρB : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ} (hρB : ρB.PosSemidef)
    (z : ι → Bool) (t : T) : (inter.bobState ρB z t).PosSemidef := by
  induction inter with
  | start => exact hρB
  | aliceChannel p K _ ih => exact ih t
  | bobChannel p K _ ih => exact posSemidef_sum_kraus (K t) (ih t)
  | aliceQuery p en ih => exact ih t
  | bobQuery p en ih =>
    cases hen : en t
    · simpa [bobState, hen] using ih t
    · simpa [bobState, hen] using (ih t).mul_mul_conjTranspose_same (bitOracleMatrix z)
  | aliceSend p K _ ih => exact ih t.1
  | bobSend p K _ ih => exact posSemidef_sum_kraus (K t.1 t.2) (ih t.1)

private theorem trace_sum_kraus_kronecker_left {α β E : Type*} [Fintype α] [Fintype β] [Fintype E]
    [DecidableEq α] [DecidableEq β] (K : E → Matrix α α ℂ)
    (hK : ∑ e, (K e)ᴴ * K e = 1) (ρ : Matrix (α × β) (α × β) ℂ) :
    (∑ e, (K e ⊗ₖ (1 : Matrix β β ℂ)) * ρ * (K e ⊗ₖ (1 : Matrix β β ℂ))ᴴ).trace = ρ.trace := by
  rw [Matrix.trace_sum]
  calc
    ∑ e, ((K e ⊗ₖ (1 : Matrix β β ℂ)) * ρ * (K e ⊗ₖ (1 : Matrix β β ℂ))ᴴ).trace
        = ∑ e, ((K e ⊗ₖ (1 : Matrix β β ℂ))ᴴ * (K e ⊗ₖ (1 : Matrix β β ℂ)) * ρ).trace := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Matrix.trace_mul_cycle]
    _ = ((∑ e, ((K e)ᴴ * K e) ⊗ₖ (1 : Matrix β β ℂ)) * ρ).trace := by
          rw [← Matrix.trace_sum, ← Finset.sum_mul]
          congr 2
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    _ = (((∑ e, (K e)ᴴ * K e) ⊗ₖ (1 : Matrix β β ℂ)) * ρ).trace := by
          rw [sum_kronecker_left]
    _ = ρ.trace := by rw [hK, Matrix.one_kronecker_one, Matrix.one_mul]

private theorem trace_sum_kraus_kronecker_right {α β E : Type*} [Fintype α] [Fintype β] [Fintype E]
    [DecidableEq α] [DecidableEq β] (K : E → Matrix β β ℂ)
    (hK : ∑ e, (K e)ᴴ * K e = 1) (ρ : Matrix (α × β) (α × β) ℂ) :
    (∑ e, ((1 : Matrix α α ℂ) ⊗ₖ K e) * ρ * ((1 : Matrix α α ℂ) ⊗ₖ K e)ᴴ).trace = ρ.trace := by
  rw [Matrix.trace_sum]
  calc
    ∑ e, (((1 : Matrix α α ℂ) ⊗ₖ K e) * ρ * ((1 : Matrix α α ℂ) ⊗ₖ K e)ᴴ).trace
        = ∑ e, (((1 : Matrix α α ℂ) ⊗ₖ K e)ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ K e) * ρ).trace := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Matrix.trace_mul_cycle]
    _ = ((∑ e, (1 : Matrix α α ℂ) ⊗ₖ ((K e)ᴴ * K e)) * ρ).trace := by
          rw [← Matrix.trace_sum, ← Finset.sum_mul]
          congr 2
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    _ = (((1 : Matrix α α ℂ) ⊗ₖ (∑ e, (K e)ᴴ * K e)) * ρ).trace := by
          rw [sum_kronecker_right]
    _ = ρ.trace := by rw [hK, Matrix.one_kronecker_one, Matrix.one_mul]

/-- Total probability conservation: summing the traces of `jointState` over all complete
transcripts preserves the initial trace. -/
theorem sum_trace_jointState {T : Type} [Fintype T] (inter : QCCCInteraction ι W_A W_B T)
    (ρ₀ : Matrix (PartyReg ι W_A × PartyReg ι W_B) (PartyReg ι W_A × PartyReg ι W_B) ℂ)
    (z : ι → Bool) :
    ∑ t : T, (inter.jointState ρ₀ z t).trace = ρ₀.trace := by
  suffices ∀ (inst : Fintype T),
      @Finset.sum T ℂ _ (@Finset.univ T inst) (fun t ↦ (inter.jointState ρ₀ z t).trace) =
        ρ₀.trace from this ‹Fintype T›
  induction inter with
  | start =>
    intro inst
    rw [Subsingleton.elim inst inferInstance]
    simp [jointState]
  | aliceChannel p K tp ih =>
    intro inst
    simp only [jointState]
    calc
      @Finset.sum _ ℂ _ (@Finset.univ _ inst)
          (fun t ↦ (∑ e, (K t e ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)) *
            p.jointState ρ₀ z t *
            (K t e ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ))ᴴ).trace)
          = @Finset.sum _ ℂ _ (@Finset.univ _ inst) (fun t ↦ (p.jointState ρ₀ z t).trace) :=
            Finset.sum_congr rfl fun t _ ↦ trace_sum_kraus_kronecker_left (K t) (tp t) _
      _ = ρ₀.trace := ih inst
  | bobChannel p K tp ih =>
    intro inst
    simp only [jointState]
    calc
      @Finset.sum _ ℂ _ (@Finset.univ _ inst)
          (fun t ↦ (∑ e, ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ K t e) *
            p.jointState ρ₀ z t *
            ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ K t e)ᴴ).trace)
          = @Finset.sum _ ℂ _ (@Finset.univ _ inst) (fun t ↦ (p.jointState ρ₀ z t).trace) :=
            Finset.sum_congr rfl fun t _ ↦ trace_sum_kraus_kronecker_right (K t) (tp t) _
      _ = ρ₀.trace := ih inst
  | aliceQuery p en ih =>
    intro inst
    simp only [jointState]
    calc
      @Finset.sum _ ℂ _ (@Finset.univ _ inst)
          (fun t ↦ (if en t then
              (bitOracleMatrix z ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)) *
                p.jointState ρ₀ z t *
                (bitOracleMatrix z ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ))ᴴ
            else p.jointState ρ₀ z t).trace)
          = @Finset.sum _ ℂ _ (@Finset.univ _ inst) (fun t ↦ (p.jointState ρ₀ z t).trace) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            cases hen : en t
            · simp
            · simp only [↓reduceIte]
              rw [Matrix.trace_mul_cycle, conjTranspose_kronecker, conjTranspose_one,
                ← mul_kronecker_mul, bitOracleMatrix_conjTranspose_mul_self, Matrix.one_mul,
                Matrix.one_kronecker_one, Matrix.one_mul]
      _ = ρ₀.trace := ih inst
  | bobQuery p en ih =>
    intro inst
    simp only [jointState]
    calc
      @Finset.sum _ ℂ _ (@Finset.univ _ inst)
          (fun t ↦ (if en t then
              ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ bitOracleMatrix z) *
                p.jointState ρ₀ z t *
                ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ bitOracleMatrix z)ᴴ
            else p.jointState ρ₀ z t).trace)
          = @Finset.sum _ ℂ _ (@Finset.univ _ inst) (fun t ↦ (p.jointState ρ₀ z t).trace) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            cases hen : en t
            · simp
            · simp only [↓reduceIte]
              rw [Matrix.trace_mul_cycle, conjTranspose_kronecker, conjTranspose_one,
                ← mul_kronecker_mul, bitOracleMatrix_conjTranspose_mul_self, Matrix.one_mul,
                Matrix.one_kronecker_one, Matrix.one_mul]
      _ = ρ₀.trace := ih inst
  | @aliceSend T' M E _ _ p K tp ih =>
    intro inst
    have : Fintype T' := p.nonempty_fintypeOf.some
    rw [Subsingleton.elim inst (@instFintypeProd T' M this inferInstance)]
    rw [Fintype.sum_prod_type]
    simp only [jointState]
    calc
      ∑ t : T', ∑ m : M, (∑ e : E, (K t m e ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)) *
          p.jointState ρ₀ z t *
          (K t m e ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ))ᴴ).trace
          = ∑ t : T', (p.jointState ρ₀ z t).trace := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Matrix.trace_sum]
            have hsum :
                (∑ m : M, ∑ e : E,
                  (K t m e ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)) *
                    p.jointState ρ₀ z t *
                    (K t m e ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ))ᴴ) =
                ∑ me : M × E,
                  (K t me.1 me.2 ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)) *
                    p.jointState ρ₀ z t *
                    (K t me.1 me.2 ⊗ₖ (1 : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ))ᴴ := by
              rw [Fintype.sum_prod_type]
            rw [hsum]
            exact trace_sum_kraus_kronecker_left (fun me : M × E ↦ K t me.1 me.2)
              (by simpa [Fintype.sum_prod_type] using tp t) _
      _ = ρ₀.trace := ih this
  | @bobSend T' M E _ _ p K tp ih =>
    intro inst
    have : Fintype T' := p.nonempty_fintypeOf.some
    rw [Subsingleton.elim inst (@instFintypeProd T' M this inferInstance)]
    rw [Fintype.sum_prod_type]
    simp only [jointState]
    calc
      ∑ t : T', ∑ m : M, (∑ e : E, ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ K t m e) *
          p.jointState ρ₀ z t *
          ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ K t m e)ᴴ).trace
          = ∑ t : T', (p.jointState ρ₀ z t).trace := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Matrix.trace_sum]
            have hsum :
                (∑ m : M, ∑ e : E,
                  ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ K t m e) *
                    p.jointState ρ₀ z t *
                    ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ K t m e)ᴴ) =
                ∑ me : M × E,
                  ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ K t me.1 me.2) *
                    p.jointState ρ₀ z t *
                    ((1 : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) ⊗ₖ K t me.1 me.2)ᴴ := by
              rw [Fintype.sum_prod_type]
            rw [hsum]
            exact trace_sum_kraus_kronecker_right (fun me : M × E ↦ K t me.1 me.2)
              (by simpa [Fintype.sum_prod_type] using tp t) _
      _ = ρ₀.trace := ih this

/-- Every entry of Alice's branch density matrix has degree at most `2 * aliceQueries t`. -/
theorem aliceState_entry_mem_lowDegree {T : Type}
    (inter : QCCCInteraction ι W_A W_B T)
    (ρA : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) (t : T)
    (i j : PartyReg ι W_A) :
    (fun z ↦ inter.aliceState ρA z t i j) ∈ lowDegree ℂ ι (2 * inter.aliceQueries t) := by
  induction inter generalizing i j with
  | start => exact const_mem_lowDegree 0 (ρA i j)
  | aliceChannel p K _ ih =>
    have hfun : (fun z ↦ (∑ e, K t e * p.aliceState ρA z t * (K t e)ᴴ) i j) =
        ∑ e, fun z ↦ (K t e * p.aliceState ρA z t * (K t e)ᴴ) i j := by
      funext z
      simp [Matrix.sum_apply]
    simp only [aliceState, aliceQueries]
    rw [hfun]
    exact sum_mem_lowDegree _ fun e _ ↦ matrix_const_conj_mem_lowDegree (K t e) (ih t) i j
  | bobChannel p K _ ih => exact ih t i j
  | aliceQuery p en ih =>
    simp only [aliceState, aliceQueries]
    cases hen : en t
    · simpa [hen] using ih t i j
    · simp only [↓reduceIte, Nat.mul_add, mul_one]
      exact matrix_bitOracle_conj_mem_lowDegree (ih t) i j
  | bobQuery p en ih => exact ih t i j
  | aliceSend p K _ ih =>
    rcases t with ⟨t, m⟩
    have hfun : (fun z ↦ (∑ e, K t m e * p.aliceState ρA z t * (K t m e)ᴴ) i j) =
        ∑ e, fun z ↦ (K t m e * p.aliceState ρA z t * (K t m e)ᴴ) i j := by
      funext z
      simp [Matrix.sum_apply]
    simp only [aliceState, aliceQueries]
    rw [hfun]
    exact sum_mem_lowDegree _ fun e _ ↦ matrix_const_conj_mem_lowDegree (K t m e) (ih t) i j
  | bobSend p K _ ih => exact ih t.1 i j

/-- Every entry of Bob's post-transcript density matrix has degree at most `2 * bobQueries t`. -/
theorem bobState_entry_mem_lowDegree {T : Type}
    (inter : QCCCInteraction ι W_A W_B T)
    (ρB : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ) (t : T)
    (i j : PartyReg ι W_B) :
    (fun z ↦ inter.bobState ρB z t i j) ∈ lowDegree ℂ ι (2 * inter.bobQueries t) := by
  induction inter generalizing i j with
  | start => exact const_mem_lowDegree 0 (ρB i j)
  | aliceChannel p K _ ih => exact ih t i j
  | bobChannel p K _ ih =>
    have hfun : (fun z ↦ (∑ e, K t e * p.bobState ρB z t * (K t e)ᴴ) i j) =
        ∑ e, fun z ↦ (K t e * p.bobState ρB z t * (K t e)ᴴ) i j := by
      funext z
      simp [Matrix.sum_apply]
    simp only [bobState, bobQueries]
    rw [hfun]
    exact sum_mem_lowDegree _ fun e _ ↦ matrix_const_conj_mem_lowDegree (K t e) (ih t) i j
  | aliceQuery p en ih => exact ih t i j
  | bobQuery p en ih =>
    simp only [bobState, bobQueries]
    cases hen : en t
    · simpa [hen] using ih t i j
    · simp only [↓reduceIte, Nat.mul_add, mul_one]
      exact matrix_bitOracle_conj_mem_lowDegree (ih t) i j
  | aliceSend p K _ ih => exact ih t.1 i j
  | bobSend p K _ ih =>
    rcases t with ⟨t, m⟩
    have hfun : (fun z ↦ (∑ e, K t m e * p.bobState ρB z t * (K t m e)ᴴ) i j) =
        ∑ e, fun z ↦ (K t m e * p.bobState ρB z t * (K t m e)ᴴ) i j := by
      funext z
      simp [Matrix.sum_apply]
    simp only [bobState, bobQueries]
    rw [hfun]
    exact sum_mem_lowDegree _ fun e _ ↦ matrix_const_conj_mem_lowDegree (K t m e) (ih t) i j

theorem aliceState_start (ρA : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) (z : ι → Bool)
    (u : Unit) : (QCCCInteraction.start (W_B := W_B)).aliceState ρA z u = ρA := by
  conv_lhs => unfold aliceState

theorem aliceState_aliceChannel {T E : Type} [Fintype E] (p : QCCCInteraction ι W_A W_B T)
    (K : T → E → Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ)
    (tp : ∀ t, ∑ e, (K t e)ᴴ * K t e = 1)
    (ρA : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) (z : ι → Bool) (t : T) :
    (p.aliceChannel K tp).aliceState ρA z t =
      ∑ e, K t e * p.aliceState ρA z t * (K t e)ᴴ := by
  conv_lhs => unfold aliceState

theorem aliceState_bobChannel {T E : Type} [Fintype E] (p : QCCCInteraction ι W_A W_B T)
    (K : T → E → Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)
    (tp : ∀ t, ∑ e, (K t e)ᴴ * K t e = 1)
    (ρA : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) (z : ι → Bool) (t : T) :
    (p.bobChannel K tp).aliceState ρA z t = p.aliceState ρA z t := by
  conv_lhs => unfold aliceState

theorem aliceState_aliceQuery {T : Type} (p : QCCCInteraction ι W_A W_B T)
    (en : T → Bool) (ρA : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) (z : ι → Bool) (t : T) :
    (p.aliceQuery en).aliceState ρA z t =
      if en t then bitOracleMatrix z * p.aliceState ρA z t * (bitOracleMatrix z)ᴴ
      else p.aliceState ρA z t := by
  conv_lhs => unfold aliceState

theorem aliceState_bobQuery {T : Type} (p : QCCCInteraction ι W_A W_B T)
    (en : T → Bool) (ρA : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) (z : ι → Bool) (t : T) :
    (p.bobQuery en).aliceState ρA z t = p.aliceState ρA z t := by
  conv_lhs => unfold aliceState

theorem aliceState_aliceSend {T M E : Type} [Fintype M] [Fintype E]
    (p : QCCCInteraction ι W_A W_B T)
    (K : T → M → E → Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ)
    (tp : ∀ t, ∑ m, ∑ e, (K t m e)ᴴ * K t m e = 1)
    (ρA : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) (z : ι → Bool) (t : T) (m : M) :
    (p.aliceSend K tp).aliceState ρA z (t, m) =
      ∑ e, K t m e * p.aliceState ρA z t * (K t m e)ᴴ := by
  conv_lhs => unfold aliceState

theorem aliceState_bobSend {T M E : Type} [Fintype M] [Fintype E]
    (p : QCCCInteraction ι W_A W_B T)
    (K : T → M → E → Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)
    (tp : ∀ t, ∑ m, ∑ e, (K t m e)ᴴ * K t m e = 1)
    (ρA : Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ) (z : ι → Bool) (t : T) (m : M) :
    (p.bobSend K tp).aliceState ρA z (t, m) = p.aliceState ρA z t := by
  conv_lhs => unfold aliceState

theorem bobState_start (ρB : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ) (z : ι → Bool)
    (u : Unit) : (QCCCInteraction.start (W_A := W_A)).bobState ρB z u = ρB := by
  conv_lhs => unfold bobState

theorem bobState_aliceChannel {T E : Type} [Fintype E] (p : QCCCInteraction ι W_A W_B T)
    (K : T → E → Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ)
    (tp : ∀ t, ∑ e, (K t e)ᴴ * K t e = 1)
    (ρB : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ) (z : ι → Bool) (t : T) :
    (p.aliceChannel K tp).bobState ρB z t = p.bobState ρB z t := by
  conv_lhs => unfold bobState

theorem bobState_bobChannel {T E : Type} [Fintype E] (p : QCCCInteraction ι W_A W_B T)
    (K : T → E → Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)
    (tp : ∀ t, ∑ e, (K t e)ᴴ * K t e = 1)
    (ρB : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ) (z : ι → Bool) (t : T) :
    (p.bobChannel K tp).bobState ρB z t =
      ∑ e, K t e * p.bobState ρB z t * (K t e)ᴴ := by
  conv_lhs => unfold bobState

theorem bobState_aliceQuery {T : Type} (p : QCCCInteraction ι W_A W_B T)
    (en : T → Bool) (ρB : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ) (z : ι → Bool) (t : T) :
    (p.aliceQuery en).bobState ρB z t = p.bobState ρB z t := by
  conv_lhs => unfold bobState

theorem bobState_bobQuery {T : Type} (p : QCCCInteraction ι W_A W_B T)
    (en : T → Bool) (ρB : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ) (z : ι → Bool) (t : T) :
    (p.bobQuery en).bobState ρB z t =
      if en t then bitOracleMatrix z * p.bobState ρB z t * (bitOracleMatrix z)ᴴ
      else p.bobState ρB z t := by
  conv_lhs => unfold bobState

theorem bobState_aliceSend {T M E : Type} [Fintype M] [Fintype E]
    (p : QCCCInteraction ι W_A W_B T)
    (K : T → M → E → Matrix (PartyReg ι W_A) (PartyReg ι W_A) ℂ)
    (tp : ∀ t, ∑ m, ∑ e, (K t m e)ᴴ * K t m e = 1)
    (ρB : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ) (z : ι → Bool) (t : T) (m : M) :
    (p.aliceSend K tp).bobState ρB z (t, m) = p.bobState ρB z t := by
  conv_lhs => unfold bobState

theorem bobState_bobSend {T M E : Type} [Fintype M] [Fintype E]
    (p : QCCCInteraction ι W_A W_B T)
    (K : T → M → E → Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ)
    (tp : ∀ t, ∑ m, ∑ e, (K t m e)ᴴ * K t m e = 1)
    (ρB : Matrix (PartyReg ι W_B) (PartyReg ι W_B) ℂ) (z : ι → Bool) (t : T) (m : M) :
    (p.bobSend K tp).bobState ρB z (t, m) =
      ∑ e, K t m e * p.bobState ρB z t * (K t m e)ᴴ := by
  conv_lhs => unfold bobState

end QCCCInteraction

/-- A finite-round QCCC key-agreement protocol in the QROM over Boolean oracle domain `ι`. -/
structure QCCCProtocol (ι : Type) [Fintype ι] [DecidableEq ι] : Type 1 where
  /-- Alice's finite local workspace register. -/
  WorkA : Type
  /-- Fintype instance for Alice's workspace. -/
  [fintypeWorkA : Fintype WorkA]
  /-- DecidableEq instance for Alice's workspace. -/
  [decEqWorkA : DecidableEq WorkA]
  /-- Bob's finite local workspace register. -/
  WorkB : Type
  /-- Fintype instance for Bob's workspace. -/
  [fintypeWorkB : Fintype WorkB]
  /-- DecidableEq instance for Bob's workspace. -/
  [decEqWorkB : DecidableEq WorkB]
  /-- Finite alphabet of complete classical transcripts. -/
  Transcript : Type
  /-- Fintype instance for complete transcripts. -/
  [fintypeTranscript : Fintype Transcript]
  /-- DecidableEq instance for complete transcripts. -/
  [decEqTranscript : DecidableEq Transcript]
  /-- Finite classical key alphabet. -/
  Key : Type
  /-- Fintype instance for the key alphabet. -/
  [fintypeKey : Fintype Key]
  /-- DecidableEq instance for the key alphabet. -/
  [decEqKey : DecidableEq Key]
  /-- Alice's initial private quantum state (mixed, capturing arbitrary private randomness). -/
  initA : Matrix (PartyReg ι WorkA) (PartyReg ι WorkA) ℂ
  /-- Proof that Alice's initial state is a valid density matrix. -/
  initA_density : IsDensityMatrix initA
  /-- Bob's initial private quantum state (independent of Alice's). -/
  initB : Matrix (PartyReg ι WorkB) (PartyReg ι WorkB) ℂ
  /-- Proof that Bob's initial state is a valid density matrix. -/
  initB_density : IsDensityMatrix initB
  /-- The finite-round QCCC interaction between Alice and Bob. -/
  interaction : QCCCInteraction ι WorkA WorkB Transcript
  /-- Worst-case upper bound `q_A` on Alice's quantum oracle queries. -/
  qA : ℕ
  /-- Alice makes at most `qA` queries along every transcript. -/
  qA_bound : ∀ t, interaction.aliceQueries t ≤ qA
  /-- Worst-case upper bound `q_B` on Bob's quantum oracle queries. -/
  qB : ℕ
  /-- Bob makes at most `qB` queries along every transcript. -/
  qB_bound : ∀ t, interaction.bobQueries t ≤ qB
  /-- Alice's transcript-conditioned final key measurement POVM. -/
  keyPOVM_A : Transcript → POVM Key (PartyReg ι WorkA)
  /-- Bob's transcript-conditioned final key measurement POVM. -/
  keyPOVM_B : Transcript → POVM Key (PartyReg ι WorkB)

namespace QCCCProtocol

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : QCCCProtocol ι)

instance instFintypeWorkA : Fintype P.WorkA := P.fintypeWorkA
instance instDecidableEqWorkA : DecidableEq P.WorkA := P.decEqWorkA
instance instFintypeWorkB : Fintype P.WorkB := P.fintypeWorkB
instance instDecidableEqWorkB : DecidableEq P.WorkB := P.decEqWorkB
instance instFintypeTranscript : Fintype P.Transcript := P.fintypeTranscript
instance instDecidableEqTranscript : DecidableEq P.Transcript := P.decEqTranscript
instance instFintypeKey : Fintype P.Key := P.fintypeKey
instance instDecidableEqKey : DecidableEq P.Key := P.decEqKey

/-- The conditional branch probability `Pr[T = t, K_A = a, K_B = b | z]`, defined directly from
the genuine bipartite joint state `jointState (initA ⊗ₖ initB) z t` and joint key measurement
`keyPOVM_A t ⊗ₖ keyPOVM_B t`. -/
noncomputable def jointProb (z : ι → Bool) (t : P.Transcript) (a b : P.Key) : ℝ :=
  ((P.keyPOVM_A t).kronecker (P.keyPOVM_B t)).densityProb
    (P.interaction.jointState (P.initA ⊗ₖ P.initB) z t) (a, b)

/-- Alice's local factor `A_{t, a}(z)` in transcript rectangularity. -/
noncomputable def aliceFactor (t : P.Transcript) (a : P.Key) (z : ι → Bool) : ℝ :=
  (P.keyPOVM_A t).densityProb (P.interaction.aliceState P.initA z t) a

/-- Bob's local factor `B_{t, b}(z)` in transcript rectangularity. -/
noncomputable def bobFactor (t : P.Transcript) (b : P.Key) (z : ι → Bool) : ℝ :=
  (P.keyPOVM_B t).densityProb (P.interaction.bobState P.initB z t) b

/-- The conditional transcript probability `Pr[T = t | z]`. -/
noncomputable def transcriptProb (z : ι → Bool) (t : P.Transcript) : ℝ :=
  ∑ a : P.Key, ∑ b : P.Key, P.jointProb z t a b

/-- The unconditioned key-agreement probability `Pr[K_A = K_B]` over the uniform random oracle
`z ∈ {0, 1}^N` and protocol execution. -/
noncomputable def agreeProb : ℝ :=
  (1 / (2 ^ Fintype.card ι : ℝ)) *
    ∑ z : ι → Bool, ∑ t : P.Transcript, ∑ k : P.Key, P.jointProb z t k k

/-- The unconditioned key-disagreement probability `Pr[K_A ≠ K_B]`. -/
noncomputable def disagreeProb : ℝ :=
  (1 / (2 ^ Fintype.card ι : ℝ)) *
    ∑ z : ι → Bool, ∑ t : P.Transcript,
      ∑ a : P.Key, ∑ b : P.Key, if a ≠ b then P.jointProb z t a b else 0

/-- A QCCC key-agreement protocol is **perfectly complete** if `Pr[K_A = K_B] = 1`. -/
def IsPerfectlyComplete : Prop := P.agreeProb = 1

/-- Alice's local factor equals the POVM density probability on Alice's local branch state. -/
theorem aliceFactor_eq_densityProb (t : P.Transcript) (a : P.Key) (z : ι → Bool) :
    P.aliceFactor t a z =
      (P.keyPOVM_A t).densityProb (P.interaction.aliceState P.initA z t) a := by
  unfold aliceFactor
  rfl

/-- Bob's local factor equals the POVM density probability on Bob's local branch state. -/
theorem bobFactor_eq_densityProb (t : P.Transcript) (b : P.Key) (z : ι → Bool) :
    P.bobFactor t b z =
      (P.keyPOVM_B t).densityProb (P.interaction.bobState P.initB z t) b := by
  unfold bobFactor
  rfl

/-- Transcript probability equals the sum of branch probabilities over all key pairs `(a, b)`. -/
theorem transcriptProb_eq_sum (z : ι → Bool) (t : P.Transcript) :
    P.transcriptProb z t = ∑ a : P.Key, ∑ b : P.Key, P.jointProb z t a b := by
  unfold transcriptProb
  rfl

/-- A protocol is perfectly complete if the diagonal key-agreement probabilities sum to `1` on
every fixed oracle `z`. -/
theorem isPerfectlyComplete_of_forall_sum_diag_eq_one
    (h : ∀ z : ι → Bool, ∑ t : P.Transcript, ∑ k : P.Key, P.jointProb z t k k = 1) :
    P.IsPerfectlyComplete := by
  rw [IsPerfectlyComplete, agreeProb]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
    mul_one]
  have hpos : (2 ^ Fintype.card ι : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hpos]

/-- Alice's local factor is nonnegative on the entire Boolean cube. -/
theorem aliceFactor_nonneg (t : P.Transcript) (a : P.Key) (z : ι → Bool) :
    0 ≤ P.aliceFactor t a z :=
  (P.keyPOVM_A t).densityProb_nonneg
    (P.interaction.posSemidef_aliceState P.initA_density.posSemidef z t) a

/-- Bob's local factor is nonnegative on the entire Boolean cube. -/
theorem bobFactor_nonneg (t : P.Transcript) (b : P.Key) (z : ι → Bool) :
    0 ≤ P.bobFactor t b z :=
  (P.keyPOVM_B t).densityProb_nonneg
    (P.interaction.posSemidef_bobState P.initB_density.posSemidef z t) b

/-- **Transcript rectangularity factorization (`eq:rectangle`)**:
`Pr[T = t, K_A = a, K_B = b | z] = A_{t, a}(z) * B_{t, b}(z)`. -/
theorem jointProb_eq_mul (z : ι → Bool) (t : P.Transcript) (a b : P.Key) :
    P.jointProb z t a b = P.aliceFactor t a z * P.bobFactor t b z := by
  simp only [jointProb, aliceFactor, bobFactor, POVM.densityProb, POVM.kronecker,
    QCCCInteraction.jointState_kronecker, ← mul_kronecker_mul, Matrix.trace_kronecker]
  have hA := ((P.keyPOVM_A t).posSemidef a).trace_mul_nonneg
    (P.interaction.posSemidef_aliceState P.initA_density.posSemidef z t)
  have hB := ((P.keyPOVM_B t).posSemidef b).trace_mul_nonneg
    (P.interaction.posSemidef_bobState P.initB_density.posSemidef z t)
  have hAim : ((P.keyPOVM_A t).effect a * P.interaction.aliceState P.initA z t).trace.im = 0 :=
    (Complex.nonneg_iff.mp hA).2.symm
  have hBim : ((P.keyPOVM_B t).effect b * P.interaction.bobState P.initB z t).trace.im = 0 :=
    (Complex.nonneg_iff.mp hB).2.symm
  simp [Complex.mul_re, hAim, hBim]

/-- Every branch probability is nonnegative. -/
theorem jointProb_nonneg (z : ι → Bool) (t : P.Transcript) (a b : P.Key) :
    0 ≤ P.jointProb z t a b := by
  rw [jointProb_eq_mul]
  exact mul_nonneg (P.aliceFactor_nonneg t a z) (P.bobFactor_nonneg t b z)

/-- For every oracle `z`, the branch probabilities over `(t, a, b)` sum to `1`. -/
theorem sum_jointProb_eq_one (z : ι → Bool) :
    ∑ t : P.Transcript, ∑ a : P.Key, ∑ b : P.Key, P.jointProb z t a b = 1 := by
  have hsum : ∀ t : P.Transcript,
      ∑ a : P.Key, ∑ b : P.Key, P.jointProb z t a b =
        (P.interaction.jointState (P.initA ⊗ₖ P.initB) z t).trace.re := by
    intro t
    have h := ((P.keyPOVM_A t).kronecker (P.keyPOVM_B t)).sum_densityProb
      (P.interaction.jointState (P.initA ⊗ₖ P.initB) z t)
    rwa [Fintype.sum_prod_type] at h
  simp_rw [hsum, ← Complex.re_sum, QCCCInteraction.sum_trace_jointState,
    Matrix.trace_kronecker, P.initA_density.trace_eq_one, P.initB_density.trace_eq_one,
    mul_one, Complex.one_re]

/-- `Pr[K_A = K_B] + Pr[K_A ≠ K_B] = 1`. -/
theorem agreeProb_add_disagreeProb : P.agreeProb + P.disagreeProb = 1 := by
  rw [agreeProb, disagreeProb, ← mul_add, ← Finset.sum_add_distrib]
  have hinner : ∀ z : ι → Bool, ∀ t : P.Transcript,
      (∑ k : P.Key, P.jointProb z t k k) +
        (∑ a : P.Key, ∑ b : P.Key, if a ≠ b then P.jointProb z t a b else 0) =
        ∑ a : P.Key, ∑ b : P.Key, P.jointProb z t a b := by
    intro z t
    have hdiag : (∑ k : P.Key, P.jointProb z t k k) =
        ∑ a : P.Key, ∑ b : P.Key, if a = b then P.jointProb z t a b else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ a]
      simp
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a = b <;> simp [hab]
  have htot :
      (∑ z : ι → Bool,
        ((∑ t : P.Transcript, ∑ k : P.Key, P.jointProb z t k k) +
          ∑ t : P.Transcript, ∑ a : P.Key, ∑ b : P.Key,
            if a ≠ b then P.jointProb z t a b else 0)) =
        (2 ^ Fintype.card ι : ℝ) := by
    calc
      _ = ∑ z : ι → Bool, ∑ t : P.Transcript, ∑ a : P.Key, ∑ b : P.Key, P.jointProb z t a b := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun t _ ↦ hinner z t
      _ = ∑ _z : ι → Bool, (1 : ℝ) := Finset.sum_congr rfl fun z _ ↦ P.sum_jointProb_eq_one z
      _ = (2 ^ Fintype.card ι : ℝ) := by
            simp [Fintype.card_bool]
  rw [htot]
  have hpos : (2 ^ Fintype.card ι : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

/-- Perfect completeness implies `Pr[K_A ≠ K_B] = 0`. -/
theorem disagreeProb_eq_zero_of_isPerfectlyComplete (hperf : P.IsPerfectlyComplete) :
    P.disagreeProb = 0 := by
  have h := P.agreeProb_add_disagreeProb
  rw [IsPerfectlyComplete] at hperf
  linarith

/-- Under perfect completeness, every disagreeing branch probability vanishes pointwise. -/
theorem jointProb_eq_zero_of_isPerfectlyComplete_ne (hperf : P.IsPerfectlyComplete)
    (z : ι → Bool) (t : P.Transcript) {a b : P.Key} (hab : a ≠ b) :
    P.jointProb z t a b = 0 := by
  have hdis := P.disagreeProb_eq_zero_of_isPerfectlyComplete hperf
  rw [disagreeProb] at hdis
  have hfactor : (1 / (2 ^ Fintype.card ι : ℝ)) ≠ 0 := by positivity
  have hsum0 : (∑ z' : ι → Bool, ∑ t' : P.Transcript,
      ∑ a' : P.Key, ∑ b' : P.Key, if a' ≠ b' then P.jointProb z' t' a' b' else 0) = 0 :=
    (mul_eq_zero.mp hdis).resolve_left hfactor
  have hnonneg_b (z' : ι → Bool) (t' : P.Transcript) (a' b' : P.Key) :
      0 ≤ if a' ≠ b' then P.jointProb z' t' a' b' else 0 := by
    split_ifs
    · exact P.jointProb_nonneg z' t' a' b'
    · exact le_rfl
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦
    Finset.sum_nonneg fun t' _ ↦ Finset.sum_nonneg fun a' _ ↦
      Finset.sum_nonneg fun b' _ ↦ hnonneg_b z' t' a' b').mp hsum0 z (Finset.mem_univ z)
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦
    Finset.sum_nonneg fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦
      hnonneg_b z t' a' b').mp hz t (Finset.mem_univ t)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
    Finset.sum_nonneg fun b' _ ↦ hnonneg_b z t a' b').mp ht a (Finset.mem_univ a)
  have hb := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
    hnonneg_b z t a b').mp ha b (Finset.mem_univ b)
  simpa [hab] using hb

/-- Degree bound for Alice's factor: `deg(A_{t, a}) ≤ 2 q_A`. -/
theorem totalDegree_aliceFactor_le (t : P.Transcript) (a : P.Key) :
    totalDegree (P.aliceFactor t a) ≤ 2 * P.qA := by
  refine totalDegree_le_of_mem_lowDegree ?_
  have hmem := povm_densityProb_mem_lowDegree (P.keyPOVM_A t)
    (P.interaction.aliceState_entry_mem_lowDegree P.initA t) a
  exact lowDegree_mono (Nat.mul_le_mul_left 2 (P.qA_bound t)) hmem

/-- Degree bound for Bob's factor: `deg(B_{t, b}) ≤ 2 q_B`. -/
theorem totalDegree_bobFactor_le (t : P.Transcript) (b : P.Key) :
    totalDegree (P.bobFactor t b) ≤ 2 * P.qB := by
  refine totalDegree_le_of_mem_lowDegree ?_
  have hmem := povm_densityProb_mem_lowDegree (P.keyPOVM_B t)
    (P.interaction.bobState_entry_mem_lowDegree P.initB t) b
  exact lowDegree_mono (Nat.mul_le_mul_left 2 (P.qB_bound t)) hmem

/-- **Lemma 3.2 (`lem:rectangularity`, Transcript rectangularity)**: for every complete transcript
`t` and pair of keys `a, b`, there exist nonnegative functions `A_{t, a}, B_{t, b}` of degrees at
most `2 q_A` and `2 q_B` such that `Pr[T = t, K_A = a, K_B = b | z] = A_{t, a}(z) * B_{t, b}(z)`
for all `z ∈ {0, 1}^N`. -/
theorem transcript_rectangularity (t : P.Transcript) (a b : P.Key) :
    ∃ A B : (ι → Bool) → ℝ,
      (∀ z, 0 ≤ A z) ∧ (∀ z, 0 ≤ B z) ∧
      (∀ z, P.jointProb z t a b = A z * B z) ∧
      totalDegree A ≤ 2 * P.qA ∧ totalDegree B ≤ 2 * P.qB :=
  ⟨P.aliceFactor t a, P.bobFactor t b,
    P.aliceFactor_nonneg t a, P.bobFactor_nonneg t b,
    fun z ↦ P.jointProb_eq_mul z t a b,
    P.totalDegree_aliceFactor_le t a, P.totalDegree_bobFactor_le t b⟩

end QCCCProtocol

end Papers.arxiv_2608_03824

end
