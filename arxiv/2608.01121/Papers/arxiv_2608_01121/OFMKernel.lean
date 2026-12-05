module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Kristel Michielsen,
   "Polynomial Time Quantum Approximation Schemes for Constrained Optimisation",
   arXiv:2608.01121 (v1), https://arxiv.org/abs/2608.01121v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01121.Defs
public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.EdgeColoring.Vizing

import PaperLib.Analysis.ODE.UnitaryPropagator
import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# The Onah--Firt--Michielsen (OFM) Kernel, Block-$XY$ Mixer, and CE--QAOA (`arXiv:2608.01121v1`)

This module develops the foundational Hilbert-space, symmetry, unitary, and circuit-depth
properties of the Onah--Firt--Michielsen (OFM) kernel and Constraint-Enhanced QAOA (CE--QAOA) from
Sections 2.1--2.2 and Appendix C.1 of Onah and Michielsen (`arXiv:2608.01121v1`):

1. **One-hot encoding and kernel penalty structure** (`def:kernel-requirement`): injectivity of
   `oneHotWordEmbed` and `oneHotLift`, orthonormality of `oneHotKet`, isometric norm identity on
   `oneHotLift`, dimension `finrank_oneHotSubspace`, normalization of `ofmInitialState`, and the
   symmetry-invariant `OFMKernel.penaltyLevel` partition.
2. **Block-$XY$ mixer action and $O(1)$ norm** (`eq:mixerm`): `blockXYMixerHam_oneHotKet`,
   `blockXYMixerHam_oneHotLift`, invariance of `oneHotSubspace`, self-adjointness, the sharp
   bound `norm_blockXYMixerHam_oneHotLift_le` attained on `ofmInitialState`
   (`norm_blockXYMixerHam_ofmInitialState`), and pairwise block commutativity.
3. **Assignment and TSP specializations** (`sec:ofm-kernel`): concrete `assignmentOFMKernel` and
   `tspOFMKernel` instances using the squared column-occupancy residual penalty, together with
   `assignmentFeasible_equiv_perm` onto `Equiv.Perm (Fin n)`.
4. **CE--QAOA unitarity and state normalization** (`sec:ce-qaoa-setup`): unitarity of
   `blockXYMixerUnitary`, `ceMixerUnitaryMat`, and `ceProblemUnitaryMat`, unit norm
   `norm_ceQAOAWordState_sq`, `isProbDist_ceQAOADist`, and bounds on `ceQAOAOptMass`.
5. **Gate count and parallel exchange depth** (`rem:gatedepth`): `exchangeCount_eq`
   (`Θ(n^3)`), `exists_parallel_exchange_schedule_even`, `exists_parallel_exchange_schedule`, and
   `totalSequentialDepth_le` (`G(n, p) = O(p * n)`).
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2608_01121

/-! ### Section 1: One-Hot Encoding, Initial State, and Penalty Level Structure -/

section OneHotAndKernel

/-- The one-hot word encoding `oneHotWordEmbed` is injective for all `m, nLoc : ℕ`. -/
theorem oneHotWordEmbed_injective {m nLoc : ℕ} :
    Function.Injective (oneHotWordEmbed (m := m) (nLoc := nLoc)) := by
  intro x y hxy
  ext b
  have hb := congrArg (fun f ↦ f (finProdFinEquiv (b, x b))) hxy
  simp only [oneHotWordEmbed_finProdFinEquiv] at hb
  have hb' : y b = x b := of_decide_eq_true (by simpa using hb.symm)
  exact congrArg Fin.val hb'.symm

/-- Injectivity equivalence for `oneHotWordEmbed`. -/
@[simp]
lemma oneHotWordEmbed_inj {m nLoc : ℕ} {x y : Fin m → Fin nLoc} :
    oneHotWordEmbed x = oneHotWordEmbed y ↔ x = y :=
  oneHotWordEmbed_injective.eq_iff

/-- The one-hot basis kets `oneHotKet x` are orthonormal in `QubitSpace (m * nLoc)`. -/
theorem oneHotKet_orthonormal {m nLoc : ℕ} (x y : Fin m → Fin nLoc) :
    ⟪oneHotKet x, oneHotKet y⟫_ℂ = if x = y then 1 else 0 := by
  rw [oneHotKet_def, oneHotKet_def, QuantumInformation.inner_ket_ket]
  simp only [oneHotWordEmbed_inj]

/-- Injectivity of `oneHotKet`. -/
theorem oneHotKet_injective {m nLoc : ℕ} :
    Function.Injective (oneHotKet (m := m) (nLoc := nLoc)) := by
  intro x y hxy
  rw [oneHotKet_def, oneHotKet_def] at hxy
  exact oneHotWordEmbed_injective (QuantumInformation.ket_injective hxy)

/-- Injectivity equivalence for `oneHotKet`. -/
@[simp]
lemma oneHotKet_inj {m nLoc : ℕ} {x y : Fin m → Fin nLoc} :
    oneHotKet x = oneHotKet y ↔ x = y :=
  oneHotKet_injective.eq_iff

/-- Every one-hot basis ket has unit norm. -/
@[simp]
lemma norm_oneHotKet {m nLoc : ℕ} (x : Fin m → Fin nLoc) : ‖oneHotKet x‖ = 1 := by
  rw [oneHotKet_def, QuantumInformation.norm_ket]

/-- Every one-hot basis ket is a normalized quantum state. -/
lemma isNormalizedState_oneHotKet {m nLoc : ℕ} (x : Fin m → Fin nLoc) :
    QuantumInformation.IsNormalizedState (oneHotKet x) := by
  rw [QuantumInformation.isNormalizedState_iff, norm_oneHotKet]

/-- Inner product with `oneHotKet x` recovers the `x`-th amplitude of `oneHotLift m nLoc v`. -/
lemma inner_oneHotKet_oneHotLift {m nLoc : ℕ} (x : Fin m → Fin nLoc)
    (v : (Fin m → Fin nLoc) → ℂ) :
    ⟪oneHotKet x, oneHotLift m nLoc v⟫_ℂ = v x := by
  rw [oneHotLift_apply, inner_sum]
  simp_rw [inner_smul_right, oneHotKet_orthonormal, mul_ite, mul_one, mul_zero]
  simp

/-- `oneHotLift m nLoc` is injective on word-amplitude vectors. -/
theorem oneHotLift_injective (m nLoc : ℕ) : Function.Injective (oneHotLift m nLoc) := by
  intro u v huv
  funext x
  calc u x = ⟪oneHotKet x, oneHotLift m nLoc u⟫_ℂ := (inner_oneHotKet_oneHotLift x u).symm
    _ = ⟪oneHotKet x, oneHotLift m nLoc v⟫_ℂ := by rw [huv]
    _ = v x := inner_oneHotKet_oneHotLift x v

/-- Every lifted word-amplitude vector lies in `oneHotSubspace m nLoc`. -/
theorem oneHotLift_mem_oneHotSubspace (m nLoc : ℕ) (v : (Fin m → Fin nLoc) → ℂ) :
    oneHotLift m nLoc v ∈ oneHotSubspace m nLoc := by
  rw [oneHotLift_apply, oneHotSubspace_def]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- The range of `oneHotLift m nLoc` equals `oneHotSubspace m nLoc`. -/
theorem range_oneHotLift_eq_oneHotSubspace (m nLoc : ℕ) :
    LinearMap.range (oneHotLift m nLoc) = oneHotSubspace m nLoc := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact oneHotLift_mem_oneHotSubspace m nLoc v
  · rw [oneHotSubspace_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    refine ⟨Pi.single x 1, ?_⟩
    rw [oneHotLift_apply]
    refine (Finset.sum_eq_single x (fun y _ hy ↦ ?_)
      (fun hx ↦ absurd (Finset.mem_univ x) hx)).trans ?_
    · simp [Pi.single_eq_of_ne hy]
    · simp

/-- Membership in `oneHotSubspace m nLoc` is equivalent to lying in the image of `oneHotLift`. -/
theorem mem_oneHotSubspace_iff_exists_oneHotLift {m nLoc : ℕ}
    {ψ : QuantumInformation.QubitSpace (m * nLoc)} :
    ψ ∈ oneHotSubspace m nLoc ↔ ∃ v : (Fin m → Fin nLoc) → ℂ, oneHotLift m nLoc v = ψ := by
  rw [← range_oneHotLift_eq_oneHotSubspace, LinearMap.mem_range]

/-- Inner product formula on `oneHotSubspace` via `oneHotLift`. -/
theorem inner_oneHotLift (m nLoc : ℕ) (u v : (Fin m → Fin nLoc) → ℂ) :
    ⟪oneHotLift m nLoc u, oneHotLift m nLoc v⟫_ℂ =
      ∑ x : Fin m → Fin nLoc, starRingEnd ℂ (u x) * v x := by
  rw [oneHotLift_apply, oneHotLift_apply, sum_inner]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [inner_sum]
  simp_rw [inner_smul_left, inner_smul_right, oneHotKet_orthonormal, mul_ite, mul_one, mul_zero]
  simp

/-- `oneHotLift m nLoc` is an `ℓ²` isometry: `‖oneHotLift m nLoc v‖² = ∑ x, ‖v x‖²`. -/
theorem norm_sq_oneHotLift (m nLoc : ℕ) (v : (Fin m → Fin nLoc) → ℂ) :
    ‖oneHotLift m nLoc v‖ ^ 2 = ∑ x : Fin m → Fin nLoc, ‖v x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, inner_oneHotLift, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
    Complex.ofReal_re]

/-- Dimension of the one-hot subspace: `dim_ℂ(H_OH) = nLoc ^ m`. -/
theorem finrank_oneHotSubspace (m nLoc : ℕ) :
    Module.finrank ℂ (oneHotSubspace m nLoc) = nLoc ^ m := by
  let e : ((Fin m → Fin nLoc) → ℂ) ≃ₗ[ℂ] oneHotSubspace m nLoc :=
    (LinearEquiv.ofInjective (oneHotLift m nLoc) (oneHotLift_injective m nLoc)).trans
      (LinearEquiv.ofEq _ _ (range_oneHotLift_eq_oneHotSubspace m nLoc))
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- `ofmInitialState m nLoc` is the lift of the uniform vector `ofmInitialVec m nLoc`. -/
theorem ofmInitialState_eq_oneHotLift (m nLoc : ℕ) :
    ofmInitialState m nLoc = oneHotLift m nLoc (ofmInitialVec m nLoc) := by
  rw [ofmInitialState_def, oneHotLift_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ofmInitialVec_apply]

/-- The uniform initial state `ofmInitialState m nLoc` lies in `oneHotSubspace m nLoc`. -/
theorem ofmInitialState_mem_oneHotSubspace (m nLoc : ℕ) :
    ofmInitialState m nLoc ∈ oneHotSubspace m nLoc := by
  rw [ofmInitialState_eq_oneHotLift]
  exact oneHotLift_mem_oneHotSubspace m nLoc _

private lemma sum_norm_sq_ofmInitialVec_of_pow_pos {m nLoc : ℕ} (hpow : 0 < nLoc ^ m) :
    ∑ x : Fin m → Fin nLoc, ‖ofmInitialVec m nLoc x‖ ^ 2 = 1 := by
  have hpowR : (0 : ℝ) < (nLoc : ℝ) ^ m := by exact_mod_cast hpow
  simp only [ofmInitialVec_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hpowR.le, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  exact mul_inv_cancel₀ hpowR.ne'

/-- When `0 < nLoc`, the initial state `ofmInitialState m nLoc` is normalized (`‖|s_0⟩‖ = 1`). -/
theorem isNormalizedState_ofmInitialState (m nLoc : ℕ) (hn : 0 < nLoc) :
    QuantumInformation.IsNormalizedState (ofmInitialState m nLoc) := by
  rw [QuantumInformation.isNormalizedState_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    ofmInitialState_eq_oneHotLift, norm_sq_oneHotLift]
  exact sum_norm_sq_ofmInitialVec_of_pow_pos (Nat.pow_pos hn)

/-- Distinct penalty levels `L_{t₁}` and `L_{t₂}` of an OFM kernel are disjoint. -/
theorem OFMKernel.penaltyLevel_disjoint {m nLoc : ℕ} (K : OFMKernel m nLoc) {t₁ t₂ : ℕ}
    (ht : t₁ ≠ t₂) : Disjoint (K.penaltyLevel t₁) (K.penaltyLevel t₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [OFMKernel.mem_penaltyLevel] at hx₁ hx₂
  exact ht (hx₁.symm.trans hx₂)

/-- Every word `x` belongs to `K.penaltyLevel (K.hPen x)` with `K.hPen x ≤ K.tMax`. -/
theorem OFMKernel.mem_penaltyLevel_of_le_tMax {m nLoc : ℕ} (K : OFMKernel m nLoc)
    (x : Fin m → Fin nLoc) : ∃ t ∈ Finset.range (K.tMax + 1), x ∈ K.penaltyLevel t :=
  ⟨K.hPen x, Finset.mem_range.mpr (Nat.lt_succ_of_le (K.hPen_le_tMax x)),
    OFMKernel.mem_penaltyLevel.mpr rfl⟩

/-- The encoded word space partitions into penalty levels `L_t` for `0 ≤ t ≤ tMax`. -/
theorem OFMKernel.univ_eq_biUnion_penaltyLevel {m nLoc : ℕ} (K : OFMKernel m nLoc) :
    (Finset.univ : Finset (Fin m → Fin nLoc)) =
      (Finset.range (K.tMax + 1)).biUnion K.penaltyLevel := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, OFMKernel.mem_penaltyLevel,
    true_iff]
  exact ⟨K.hPen x, Nat.lt_succ_of_le (K.hPen_le_tMax x), rfl⟩

/-- Every globally feasible word lies in the zero-penalty level `L_0`. -/
theorem OFMKernel.feasible_subset_penaltyLevel_zero {m nLoc : ℕ} (K : OFMKernel m nLoc) :
    K.feasible ⊆ K.penaltyLevel 0 := by
  intro x hx
  rw [OFMKernel.mem_penaltyLevel]
  exact K.hPen_eq_zero_of_feasible x hx

/-- Each penalty level `L_t` is invariant under block permutations `S_m`. -/
theorem OFMKernel.comp_perm_mem_penaltyLevel_iff {m nLoc : ℕ} (K : OFMKernel m nLoc)
    (π : Equiv.Perm (Fin m)) (t : ℕ) (x : Fin m → Fin nLoc) :
    x ∘ π ∈ K.penaltyLevel t ↔ x ∈ K.penaltyLevel t := by
  simp only [OFMKernel.mem_penaltyLevel, K.hPen_block_symm]

/-- Each penalty level `L_t` is invariant under global symbol relabelings `S_{nLoc}`. -/
theorem OFMKernel.perm_comp_mem_penaltyLevel_iff {m nLoc : ℕ} (K : OFMKernel m nLoc)
    (σ : Equiv.Perm (Fin nLoc)) (t : ℕ) (x : Fin m → Fin nLoc) :
    σ ∘ x ∈ K.penaltyLevel t ↔ x ∈ K.penaltyLevel t := by
  simp only [OFMKernel.mem_penaltyLevel, K.hPen_symbol_symm]

end OneHotAndKernel

/-! ### Section 2: Block-$XY$ Mixer Action, Symmetry, $O(1)$ Norm, and Block Commutativity -/

section BlockXYMixer

private lemma blockXYReducedMat_symm (nLoc : ℕ) (i j : Fin nLoc) :
    blockXYReducedMat nLoc i j = blockXYReducedMat nLoc j i := by
  simp only [blockXYReducedMat_apply, eq_comm (a := i) (b := j)]

/-- The reduced single-block `XY` restriction matrix `blockXYReducedMat nLoc` is Hermitian. -/
theorem blockXYReducedMat_isHermitian (nLoc : ℕ) :
    (blockXYReducedMat nLoc).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, blockXYReducedMat_symm nLoc j i]
  simp only [blockXYReducedMat_apply]
  split_ifs <;> simp

private lemma xyTerm_ket {N : ℕ} {p q : Fin N} (hpq : p ≠ q) (z : Fin N → Bool) :
    (QuantumInformation.pauliXOp p ∘ₗ QuantumInformation.pauliXOp q +
      QuantumInformation.pauliYOp p ∘ₗ QuantumInformation.pauliYOp q)
      (QuantumInformation.ket z) =
      if z p = z q then 0
      else (2 : ℂ) • QuantumInformation.ket
        (QuantumInformation.bitFlip p (QuantumInformation.bitFlip q z)) := by
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    QuantumInformation.pauliXOp_ket, QuantumInformation.pauliXOp_ket,
    QuantumInformation.pauliYOp_ket, map_smul, QuantumInformation.pauliYOp_ket,
    QuantumInformation.bitFlip_ne z hpq, smul_smul]
  have hmul :
      (Complex.I * (QuantumInformation.bitSpin (z q) : ℂ)) *
          (Complex.I * (QuantumInformation.bitSpin (z p) : ℂ)) =
        -((QuantumInformation.bitSpin (z p) * QuantumInformation.bitSpin (z q) : ℝ) : ℂ) := by
    push_cast
    linear_combination (QuantumInformation.bitSpin (z p) : ℂ) *
      (QuantumInformation.bitSpin (z q) : ℂ) * Complex.I_sq
  rw [hmul]
  nth_rw 1 [← one_smul ℂ (QuantumInformation.ket _)]
  rw [← add_smul]
  cases hzp : z p <;> cases hzq : z q
  · simp only [QuantumInformation.bitSpin_false, mul_one, Complex.ofReal_one,
      add_neg_cancel, zero_smul, ↓reduceIte]
  · simp only [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true,
      mul_neg, mul_one, Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_add_one_eq_two,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true,
      neg_mul, one_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_add_one_eq_two,
      Bool.true_eq_false, ↓reduceIte]
  · simp only [QuantumInformation.bitSpin_true, mul_neg, neg_neg, mul_one,
      Complex.ofReal_one, add_neg_cancel, zero_smul, ↓reduceIte]

private lemma bitFlip_bitFlip_oneHotWordEmbed {m nLoc : ℕ} (x : Fin m → Fin nLoc)
    (b : Fin m) {u w : Fin nLoc} (hu : x b = u) (huw : u ≠ w) :
    QuantumInformation.bitFlip (finProdFinEquiv (b, u))
      (QuantumInformation.bitFlip (finProdFinEquiv (b, w)) (oneHotWordEmbed x)) =
      oneHotWordEmbed (Function.update x b w) := by
  ext k
  obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [QuantumInformation.bitFlip_eval, oneHotWordEmbed_finProdFinEquiv,
    finProdFinEquiv.apply_eq_iff_eq, Prod.ext_iff, Function.update_apply]
  by_cases hcb : c = b
  · subst hcb
    by_cases hju : j = u
    · subst hju; simp [hu, huw, huw.symm]
    · by_cases hjw : j = w
      · subst hjw; simp [hu, hju, Ne.symm hju]
      · simp [hu, hju, hjw, Ne.symm hju, Ne.symm hjw]
  · simp [hcb]

/-- Action of the single-block normalized `XY` mixer `blockXYMixerHam b` on a one-hot basis ket
`|x⟩`: it swaps the occupied symbol `x b` to each `w ≠ x b` with amplitude `2 / (nLoc - 1)`. -/
theorem blockXYMixerHam_oneHotKet {m nLoc : ℕ} (b : Fin m) (x : Fin m → Fin nLoc) :
    blockXYMixerHam b (oneHotKet x) =
      ∑ w : Fin nLoc, blockXYReducedMat nLoc (x b) w • oneHotKet (Function.update x b w) := by
  rw [blockXYMixerHam_def, LinearMap.smul_apply, LinearMap.sum_apply]
  have hterm :
      (∑ u : Fin nLoc, (∑ v : Fin nLoc,
        if u < v then
          QuantumInformation.pauliXOp (finProdFinEquiv (b, u)) ∘ₗ
            QuantumInformation.pauliXOp (finProdFinEquiv (b, v)) +
          QuantumInformation.pauliYOp (finProdFinEquiv (b, u)) ∘ₗ
            QuantumInformation.pauliYOp (finProdFinEquiv (b, v))
        else 0) (oneHotKet x)) =
        ∑ w : Fin nLoc,
          (if x b = w then 0 else (2 : ℂ) • oneHotKet (Function.update x b w)) := by
    have hpt : ∀ u v : Fin nLoc,
        (if u < v then
          QuantumInformation.pauliXOp (finProdFinEquiv (b, u)) ∘ₗ
            QuantumInformation.pauliXOp (finProdFinEquiv (b, v)) +
          QuantumInformation.pauliYOp (finProdFinEquiv (b, u)) ∘ₗ
            QuantumInformation.pauliYOp (finProdFinEquiv (b, v))
        else 0) (oneHotKet x) =
          (if u = x b ∧ u < v then (2 : ℂ) • oneHotKet (Function.update x b v) else 0) +
          (if v = x b ∧ u < v then (2 : ℂ) • oneHotKet (Function.update x b u) else 0) := by
      intro u v
      by_cases huv : u < v
      · have hpq : finProdFinEquiv (b, u) ≠ finProdFinEquiv (b, v) := fun h ↦
          huv.ne (congrArg Prod.snd (finProdFinEquiv.injective h))
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd huv hn), oneHotKet_def,
          xyTerm_ket hpq (oneHotWordEmbed x), oneHotWordEmbed_finProdFinEquiv,
          oneHotWordEmbed_finProdFinEquiv]
        by_cases hu : u = x b
        · subst hu
          by_cases hv : v = x b
          · exact False.elim (huv.ne hv.symm)
          · simp only [huv, huv.ne, ↓reduceIte, and_self, hv, and_true, decide_true,
              decide_false, Bool.true_eq_false, add_zero]
            rw [oneHotKet_def, bitFlip_bitFlip_oneHotWordEmbed x b rfl huv.ne]
        · by_cases hv : v = x b
          · subst hv
            simp only [huv, huv.ne', ↓reduceIte, and_self, hu, false_and, zero_add,
              decide_false, decide_true, Bool.false_eq_true]
            rw [QuantumInformation.bitFlip_comm, oneHotKet_def,
              bitFlip_bitFlip_oneHotWordEmbed x b rfl huv.ne']
          · simp [hu, hv, Ne.symm hu, Ne.symm hv]
      · simp [huv]
    simp_rw [LinearMap.sum_apply, hpt, Finset.sum_add_distrib]
    have h1 :
        (∑ u : Fin nLoc, ∑ v : Fin nLoc,
          if u = x b ∧ u < v then (2 : ℂ) • oneHotKet (Function.update x b v) else 0) =
          ∑ w : Fin nLoc,
            if x b < w then (2 : ℂ) • oneHotKet (Function.update x b w) else 0 := by
      simp_rw [show ∀ u : Fin nLoc, (∑ v : Fin nLoc,
          if u = x b ∧ u < v then (2 : ℂ) • oneHotKet (Function.update x b v) else 0) =
          if u = x b then
            ∑ v : Fin nLoc, if u < v then (2 : ℂ) • oneHotKet (Function.update x b v) else 0
          else 0 from fun u ↦ by by_cases hu : u = x b <;> simp [hu]]
      simp
    have h2 :
        (∑ u : Fin nLoc, ∑ v : Fin nLoc,
          if v = x b ∧ u < v then (2 : ℂ) • oneHotKet (Function.update x b u) else 0) =
          ∑ w : Fin nLoc,
            if w < x b then (2 : ℂ) • oneHotKet (Function.update x b w) else 0 := by
      rw [Finset.sum_comm]
      simp_rw [show ∀ v : Fin nLoc, (∑ u : Fin nLoc,
          if v = x b ∧ u < v then (2 : ℂ) • oneHotKet (Function.update x b u) else 0) =
          if v = x b then
            ∑ u : Fin nLoc, if u < v then (2 : ℂ) • oneHotKet (Function.update x b u) else 0
          else 0 from fun v ↦ by by_cases hv : v = x b <;> simp [hv]]
      simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rcases lt_trichotomy (x b) w with hlt | heq | hgt
    · simp [hlt, hlt.asymm, hlt.ne]
    · simp [heq]
    · simp [hgt, hgt.asymm, hgt.ne']
  rw [hterm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : x b = w
  · simp [hw]
  · simp only [blockXYReducedMat_apply, hw, ↓reduceIte, smul_smul, div_eq_mul_inv]
    congr 1; push_cast; ring

private def blockSwapEquiv (m nLoc : ℕ) (b : Fin m) :
    ((Fin m → Fin nLoc) × Fin nLoc) ≃ ((Fin m → Fin nLoc) × Fin nLoc) where
  toFun p := (Function.update p.1 b p.2, p.1 b)
  invFun p := (Function.update p.1 b p.2, p.1 b)
  left_inv p := Prod.ext (by ext c; by_cases hc : c = b <;> simp [hc]) (by simp)
  right_inv p := Prod.ext (by ext c; by_cases hc : c = b <;> simp [hc]) (by simp)

/-- Action of `blockXYMixerHam b` on `oneHotLift m nLoc v` as a block-update sum. -/
theorem blockXYMixerHam_oneHotLift_eq_sum_update {m nLoc : ℕ} (b : Fin m)
    (v : (Fin m → Fin nLoc) → ℂ) :
    blockXYMixerHam b (oneHotLift m nLoc v) =
      oneHotLift m nLoc
        (fun x ↦ ∑ w : Fin nLoc, blockXYReducedMat nLoc (x b) w * v (Function.update x b w)) := by
  rw [oneHotLift_apply, map_sum]
  simp_rw [map_smul, blockXYMixerHam_oneHotKet, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type']
  have hswap :
      (∑ p : (Fin m → Fin nLoc) × Fin nLoc,
        (v p.1 * blockXYReducedMat nLoc (p.1 b) p.2) • oneHotKet (Function.update p.1 b p.2)) =
        ∑ q : (Fin m → Fin nLoc) × Fin nLoc,
          (blockXYReducedMat nLoc (q.1 b) q.2 * v (Function.update q.1 b q.2)) •
            oneHotKet q.1 := by
    refine Fintype.sum_equiv (blockSwapEquiv m nLoc b) _ _ fun p ↦ ?_
    have hup : Function.update (Function.update p.1 b p.2) b (p.1 b) = p.1 := by
      ext c; by_cases hc : c = b <;> simp [hc]
    simp [blockSwapEquiv, hup, mul_comm, eq_comm]
  have hprod :
      (∑ q : (Fin m → Fin nLoc) × Fin nLoc,
        (blockXYReducedMat nLoc (q.1 b) q.2 * v (Function.update q.1 b q.2)) • oneHotKet q.1) =
        ∑ y : Fin m → Fin nLoc, ∑ j : Fin nLoc,
          (blockXYReducedMat nLoc (y b) j * v (Function.update y b j)) • oneHotKet y :=
    Fintype.sum_prod_type fun q : (Fin m → Fin nLoc) × Fin nLoc ↦
      (blockXYReducedMat nLoc (q.1 b) q.2 * v (Function.update q.1 b q.2)) • oneHotKet q.1
  rw [hswap, hprod, oneHotLift_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_smul]

/-- Action of `blockXYMixerHam b` on `oneHotLift m nLoc v` in terms of the reduced block-`XY`
operator matrix. -/
theorem blockXYMixerHam_oneHotLift {m nLoc : ℕ} (b : Fin m) (v : (Fin m → Fin nLoc) → ℂ) :
    blockXYMixerHam b (oneHotLift m nLoc v) =
      oneHotLift m nLoc (fun x ↦
        ∑ y : Fin m → Fin nLoc,
          (if ∀ c ≠ b, x c = y c then blockXYReducedMat nLoc (x b) (y b) else 0) * v y) := by
  rw [blockXYMixerHam_oneHotLift_eq_sum_update]
  congr 1; funext x
  have hsingle : ∀ w : Fin nLoc,
      blockXYReducedMat nLoc (x b) w * v (Function.update x b w) =
        ∑ y : Fin m → Fin nLoc,
          if y = Function.update x b w then blockXYReducedMat nLoc (x b) (y b) * v y else 0 :=
    fun w ↦ by simp
  simp_rw [hsingle]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hco : ∀ c ≠ b, x c = y c
  · have heq : ∀ w : Fin nLoc, y = Function.update x b w ↔ w = y b := fun w ↦
      ⟨fun h ↦ by rw [h, Function.update_self], fun hw ↦ by
        ext c; by_cases hc : c = b
        · subst hc; simp [hw]
        · simp [hc, hco c hc]⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hco hn]
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hne : ∀ w : Fin nLoc, y ≠ Function.update x b w := fun w hw ↦ hco fun c hc ↦ by
      have hcw := congrFun hw c; simp only [Function.update_of_ne hc] at hcw; exact hcw.symm
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hco]
    simp only [hne, ↓reduceIte, Finset.sum_const_zero, zero_mul]

/-- `blockXYMixerHam b` preserves the one-hot subspace `oneHotSubspace m nLoc`. -/
theorem blockXYMixerHam_mem_oneHotSubspace {m nLoc : ℕ} (b : Fin m)
    {ψ : QuantumInformation.QubitSpace (m * nLoc)} (hψ : ψ ∈ oneHotSubspace m nLoc) :
    blockXYMixerHam b ψ ∈ oneHotSubspace m nLoc := by
  obtain ⟨v, rfl⟩ := mem_oneHotSubspace_iff_exists_oneHotLift.mp hψ
  rw [blockXYMixerHam_oneHotLift]
  exact oneHotLift_mem_oneHotSubspace m nLoc _

/-- The total CE--QAOA mixer `totalMixerHam m nLoc` preserves `oneHotSubspace m nLoc`. -/
theorem totalMixerHam_mem_oneHotSubspace {m nLoc : ℕ}
    {ψ : QuantumInformation.QubitSpace (m * nLoc)} (hψ : ψ ∈ oneHotSubspace m nLoc) :
    totalMixerHam m nLoc ψ ∈ oneHotSubspace m nLoc := by
  rw [totalMixerHam_def, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun b _ ↦ blockXYMixerHam_mem_oneHotSubspace b hψ

private lemma isSymmetric_sum' {H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (T : ι → H →ₗ[ℂ] H) (hT : ∀ i ∈ s, (T i).IsSymmetric) :
    (∑ i ∈ s, T i).IsSymmetric := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LinearMap.IsSymmetric.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

private lemma isSymmetric_comp_of_commute {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcomm : QuantumInformation.commutatorOp A B = 0) : (A ∘ₗ B).IsSymmetric := by
  intro ψ φ
  have hAB : A ∘ₗ B = B ∘ₗ A := sub_eq_zero.mp hcomm
  calc ⟪(A ∘ₗ B) ψ, φ⟫_ℂ = ⟪A (B ψ), φ⟫_ℂ := rfl
    _ = ⟪B ψ, A φ⟫_ℂ := hA (B ψ) φ
    _ = ⟪ψ, B (A φ)⟫_ℂ := hB ψ (A φ)
    _ = ⟪ψ, (B ∘ₗ A) φ⟫_ℂ := rfl
    _ = ⟪ψ, (A ∘ₗ B) φ⟫_ℂ := by rw [hAB]

/-- Each block-`XY` mixer Hamiltonian `blockXYMixerHam b` is self-adjoint (`IsSymmetric`). -/
theorem blockXYMixerHam_isSymmetric {m nLoc : ℕ} (b : Fin m) :
    (blockXYMixerHam (m := m) (nLoc := nLoc) b).IsSymmetric := by
  rw [blockXYMixerHam_def]
  refine LinearMap.IsSymmetric.smul (Complex.conj_ofReal _) ?_
  refine isSymmetric_sum' Finset.univ _ fun u _ ↦ isSymmetric_sum' Finset.univ _ fun v _ ↦ ?_
  split_ifs
  · exact (isSymmetric_comp_of_commute (QuantumInformation.isSymmetric_pauliXOp _)
      (QuantumInformation.isSymmetric_pauliXOp _)
      (QuantumInformation.commutatorOp_pauliXOp _ _)).add
      (isSymmetric_comp_of_commute (QuantumInformation.isSymmetric_pauliYOp _)
        (QuantumInformation.isSymmetric_pauliYOp _)
        (QuantumInformation.commutatorOp_pauliYOp _ _))
  · exact LinearMap.IsSymmetric.zero

/-- The total CE--QAOA mixer Hamiltonian `totalMixerHam m nLoc` is self-adjoint. -/
theorem totalMixerHam_isSymmetric (m nLoc : ℕ) : (totalMixerHam m nLoc).IsSymmetric := by
  rw [totalMixerHam_def]
  exact isSymmetric_sum' Finset.univ _ fun b _ ↦ blockXYMixerHam_isSymmetric b

/-- `O(1)` operator-norm bound on `oneHotSubspace`:
`‖blockXYMixerHam b (oneHotLift m nLoc v)‖ ≤ 2 * ‖oneHotLift m nLoc v‖`. -/
theorem norm_blockXYMixerHam_oneHotLift_le {m nLoc : ℕ} (b : Fin m)
    (v : (Fin m → Fin nLoc) → ℂ) :
    ‖blockXYMixerHam b (oneHotLift m nLoc v)‖ ≤ 2 * ‖oneHotLift m nLoc v‖ := by
  rw [blockXYMixerHam_oneHotLift_eq_sum_update]
  by_cases hn : nLoc ≤ 1
  · have hzero :
        (fun x ↦ ∑ w : Fin nLoc,
          blockXYReducedMat nLoc (x b) w * v (Function.update x b w)) = 0 := by
      funext x
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hxw : x b = w := Fin.ext (by have := (x b).2; have := w.2; omega)
      simp [hxw]
    rw [hzero, map_zero, norm_zero]; positivity
  · have hn2 : 2 ≤ nLoc := Nat.lt_of_not_ge hn
    have hden : (0 : ℝ) < (nLoc : ℝ) - 1 := by
      have : (2 : ℝ) ≤ nLoc := by exact_mod_cast hn2
      linarith
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_oneHotLift, mul_pow,
      norm_sq_oneHotLift]
    have hpt : ∀ x : Fin m → Fin nLoc,
        ‖∑ w : Fin nLoc, blockXYReducedMat nLoc (x b) w * v (Function.update x b w)‖ ^ 2 ≤
          (4 / ((nLoc : ℝ) - 1)) *
            ∑ w ∈ Finset.univ.erase (x b), ‖v (Function.update x b w)‖ ^ 2 := by
      intro x
      have hrewrite :
          (∑ w : Fin nLoc, blockXYReducedMat nLoc (x b) w * v (Function.update x b w)) =
            (((2 : ℝ) / ((nLoc : ℝ) - 1) : ℝ) : ℂ) *
              ∑ w ∈ Finset.univ.erase (x b), v (Function.update x b w) := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (x b))]
        simp only [blockXYReducedMat_apply, ↓reduceIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hw)]
      rw [hrewrite, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg zero_le_two hden.le), mul_pow]
      have hcs :
          ‖∑ w ∈ Finset.univ.erase (x b), v (Function.update x b w)‖ ^ 2 ≤
            ((nLoc : ℝ) - 1) *
              ∑ w ∈ Finset.univ.erase (x b), ‖v (Function.update x b w)‖ ^ 2 := by
        have hsq1 :
            ‖∑ w ∈ Finset.univ.erase (x b), v (Function.update x b w)‖ ^ 2 ≤
              (∑ w ∈ Finset.univ.erase (x b), ‖v (Function.update x b w)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        have hsq2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (x b))
          (fun _ ↦ (1 : ℝ)) (fun w ↦ ‖v (Function.update x b w)‖)
        have hcard : ((Finset.univ.erase (x b)).card : ℝ) = (nLoc : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega), Nat.cast_one]
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hsq2
        exact hsq1.trans hsq2
      calc (2 / ((nLoc : ℝ) - 1)) ^ 2 *
              ‖∑ w ∈ Finset.univ.erase (x b), v (Function.update x b w)‖ ^ 2
          ≤ (2 / ((nLoc : ℝ) - 1)) ^ 2 *
              (((nLoc : ℝ) - 1) *
                ∑ w ∈ Finset.univ.erase (x b), ‖v (Function.update x b w)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (4 / ((nLoc : ℝ) - 1)) *
              ∑ w ∈ Finset.univ.erase (x b), ‖v (Function.update x b w)‖ ^ 2 := by
            field_simp [hden.ne']; ring
    have hreindex :
        (∑ x : Fin m → Fin nLoc,
          ∑ w ∈ Finset.univ.erase (x b), ‖v (Function.update x b w)‖ ^ 2) =
          ((nLoc : ℝ) - 1) * ∑ y : Fin m → Fin nLoc, ‖v y‖ ^ 2 := by
      have hite :
          (∑ x : Fin m → Fin nLoc,
            ∑ w ∈ Finset.univ.erase (x b), ‖v (Function.update x b w)‖ ^ 2) =
            ∑ x : Fin m → Fin nLoc, ∑ w : Fin nLoc,
              if w ≠ x b then ‖v (Function.update x b w)‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext w; simp [Finset.mem_erase]) fun _ _ ↦ rfl
      rw [hite, ← Fintype.sum_prod_type']
      have hequiv :
          (∑ p : (Fin m → Fin nLoc) × Fin nLoc,
            if p.2 ≠ p.1 b then ‖v (Function.update p.1 b p.2)‖ ^ 2 else 0) =
            ∑ q : (Fin m → Fin nLoc) × Fin nLoc, if q.2 ≠ q.1 b then ‖v q.1‖ ^ 2 else 0 :=
        Fintype.sum_equiv (blockSwapEquiv m nLoc b) _ _ fun p ↦ by
          simp [blockSwapEquiv, ne_comm]
      have hprod :
          (∑ q : (Fin m → Fin nLoc) × Fin nLoc,
            if q.2 ≠ q.1 b then ‖v q.1‖ ^ 2 else 0) =
            ∑ y : Fin m → Fin nLoc, ∑ j : Fin nLoc, if j ≠ y b then ‖v y‖ ^ 2 else 0 :=
        Fintype.sum_prod_type fun q : (Fin m → Fin nLoc) × Fin nLoc ↦
          if q.2 ≠ q.1 b then ‖v q.1‖ ^ 2 else 0
      rw [hequiv, hprod]
      have hy : ∀ y : Fin m → Fin nLoc,
          (∑ j : Fin nLoc, if j ≠ y b then ‖v y‖ ^ 2 else 0) =
            ((nLoc : ℝ) - 1) * ‖v y‖ ^ 2 := fun y ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hfilt : (Finset.univ.filter fun j : Fin nLoc ↦ j ≠ y b) =
            Finset.univ.erase (y b) := by ext j; simp [Finset.mem_erase]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
      simp_rw [hy, ← Finset.mul_sum]
    calc (∑ x : Fin m → Fin nLoc,
            ‖∑ w : Fin nLoc, blockXYReducedMat nLoc (x b) w * v (Function.update x b w)‖ ^ 2)
        ≤ (4 / ((nLoc : ℝ) - 1)) *
            ∑ x : Fin m → Fin nLoc,
              ∑ w ∈ Finset.univ.erase (x b), ‖v (Function.update x b w)‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (4 / ((nLoc : ℝ) - 1)) * (((nLoc : ℝ) - 1) * ∑ y : Fin m → Fin nLoc, ‖v y‖ ^ 2) := by
          rw [hreindex]
      _ = 2 ^ 2 * ∑ y : Fin m → Fin nLoc, ‖v y‖ ^ 2 := by
          field_simp [hden.ne']; ring

/-- `O(1)` operator-norm bound on `oneHotSubspace`:
for every `ψ ∈ oneHotSubspace m nLoc`, `‖blockXYMixerHam b ψ‖ ≤ 2 * ‖ψ‖`. -/
theorem norm_blockXYMixerHam_le_of_mem_oneHotSubspace {m nLoc : ℕ} (b : Fin m)
    {ψ : QuantumInformation.QubitSpace (m * nLoc)} (hψ : ψ ∈ oneHotSubspace m nLoc) :
    ‖blockXYMixerHam b ψ‖ ≤ 2 * ‖ψ‖ := by
  obtain ⟨v, rfl⟩ := mem_oneHotSubspace_iff_exists_oneHotLift.mp hψ
  exact norm_blockXYMixerHam_oneHotLift_le b v

/-- When `2 ≤ nLoc`, `ofmInitialState m nLoc` is an eigenvector of `blockXYMixerHam b` with
eigenvalue `2`. -/
theorem blockXYMixerHam_ofmInitialState {m nLoc : ℕ} (hn : 2 ≤ nLoc) (b : Fin m) :
    blockXYMixerHam b (ofmInitialState m nLoc) = (2 : ℂ) • ofmInitialState m nLoc := by
  rw [ofmInitialState_eq_oneHotLift, blockXYMixerHam_oneHotLift_eq_sum_update, ← map_smul]
  congr 1; funext x
  have hden : ((nLoc : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ nLoc := by exact_mod_cast hn
    linarith
  simp only [ofmInitialVec_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul]
  have hrow : (∑ w : Fin nLoc, blockXYReducedMat nLoc (x b) w) = (2 : ℂ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (x b))]
    simp only [blockXYReducedMat_apply, ↓reduceIte, zero_add]
    have hconst :
        (∑ w ∈ Finset.univ.erase (x b),
          if x b = w then 0 else (((2 : ℝ) / ((nLoc : ℝ) - 1) : ℝ) : ℂ)) =
          ∑ _ ∈ Finset.univ.erase (x b), (((2 : ℝ) / ((nLoc : ℝ) - 1) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun w hw ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hw)
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hcard : ((nLoc - 1 : ℕ) : ℂ) = ((nLoc : ℝ) - 1 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; push_cast; ring
    have hdenC : ((nLoc : ℂ) - 1) ≠ 0 := by exact_mod_cast hden
    rw [hcard]; push_cast; field_simp [hdenC]
  rw [hrow, mul_comm]

/-- Sharpness of the `O(1)` bound on `oneHotSubspace`: for `2 ≤ nLoc` and any block `b : Fin m`,
`‖blockXYMixerHam b (ofmInitialState m nLoc)‖ = 2 * ‖ofmInitialState m nLoc‖`. -/
theorem norm_blockXYMixerHam_ofmInitialState {m nLoc : ℕ} (hn : 2 ≤ nLoc) (b : Fin m) :
    ‖blockXYMixerHam b (ofmInitialState m nLoc)‖ = 2 * ‖ofmInitialState m nLoc‖ := by
  rw [blockXYMixerHam_ofmInitialState hn b, norm_smul, Complex.norm_ofNat]

/-- Sharpness witness for `2 ≤ nLoc` and `1 ≤ m` on block `0`. -/
theorem norm_blockXYMixerHam_ofmInitialState_of_pos {m nLoc : ℕ} (hn : 2 ≤ nLoc) (hm : 1 ≤ m) :
    ‖blockXYMixerHam ⟨0, hm⟩ (ofmInitialState m nLoc)‖ = 2 * ‖ofmInitialState m nLoc‖ :=
  norm_blockXYMixerHam_ofmInitialState hn ⟨0, hm⟩

private lemma commutatorOp_sum_left' {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (s : Finset ι) (A : ι → V →ₗ[R] V) (B : V →ₗ[R] V) :
    QuantumInformation.commutatorOp (∑ i ∈ s, A i) B =
      ∑ i ∈ s, QuantumInformation.commutatorOp (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuantumInformation.commutatorOp_add_left, ih]

private lemma commutatorOp_sum_right' {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (A : V →ₗ[R] V) (s : Finset ι) (B : ι → V →ₗ[R] V) :
    QuantumInformation.commutatorOp A (∑ i ∈ s, B i) =
      ∑ i ∈ s, QuantumInformation.commutatorOp A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuantumInformation.commutatorOp_add_right, ih]

private lemma commutatorOp_xyTerm_of_disjoint {N : ℕ} {p₁ q₁ p₂ q₂ : Fin N}
    (hp₁₂ : p₁ ≠ p₂) (hp₁q₂ : p₁ ≠ q₂) (hq₁p₂ : q₁ ≠ p₂) (hq₁q₂ : q₁ ≠ q₂) :
    QuantumInformation.commutatorOp
      (QuantumInformation.pauliXOp p₁ ∘ₗ QuantumInformation.pauliXOp q₁ +
        QuantumInformation.pauliYOp p₁ ∘ₗ QuantumInformation.pauliYOp q₁)
      (QuantumInformation.pauliXOp p₂ ∘ₗ QuantumInformation.pauliXOp q₂ +
        QuantumInformation.pauliYOp p₂ ∘ₗ QuantumInformation.pauliYOp q₂) = 0 := by
  have hcomm : ∀ (A₁ B₁ A₂ B₂ : QuantumInformation.QubitSpace N →ₗ[ℂ]
      QuantumInformation.QubitSpace N),
      QuantumInformation.commutatorOp A₁ A₂ = 0 → QuantumInformation.commutatorOp A₁ B₂ = 0 →
      QuantumInformation.commutatorOp B₁ A₂ = 0 → QuantumInformation.commutatorOp B₁ B₂ = 0 →
      QuantumInformation.commutatorOp (A₁ ∘ₗ B₁) (A₂ ∘ₗ B₂) = 0 := by
    intro A₁ B₁ A₂ B₂ h11 h12 h21 h22
    rw [QuantumInformation.commutatorOp_eq_zero_iff_commute] at h11 h12 h21 h22 ⊢
    exact (h11.mul_right h12).mul_left (h21.mul_right h22)
  have hyx : ∀ a b : Fin N, a ≠ b → QuantumInformation.commutatorOp
      (QuantumInformation.pauliYOp a) (QuantumInformation.pauliXOp b) = 0 := fun a b hab ↦ by
    rw [QuantumInformation.commutatorOp_skew,
      QuantumInformation.commutatorOp_pauliXOp_pauliYOp_of_ne hab.symm, neg_zero]
  rw [QuantumInformation.commutatorOp_add_left, QuantumInformation.commutatorOp_add_right,
    QuantumInformation.commutatorOp_add_right,
    hcomm _ _ _ _ (QuantumInformation.commutatorOp_pauliXOp p₁ p₂)
      (QuantumInformation.commutatorOp_pauliXOp p₁ q₂)
      (QuantumInformation.commutatorOp_pauliXOp q₁ p₂)
      (QuantumInformation.commutatorOp_pauliXOp q₁ q₂),
    hcomm _ _ _ _ (QuantumInformation.commutatorOp_pauliXOp_pauliYOp_of_ne hp₁₂)
      (QuantumInformation.commutatorOp_pauliXOp_pauliYOp_of_ne hp₁q₂)
      (QuantumInformation.commutatorOp_pauliXOp_pauliYOp_of_ne hq₁p₂)
      (QuantumInformation.commutatorOp_pauliXOp_pauliYOp_of_ne hq₁q₂),
    hcomm _ _ _ _ (hyx p₁ p₂ hp₁₂) (hyx p₁ q₂ hp₁q₂) (hyx q₁ p₂ hq₁p₂) (hyx q₁ q₂ hq₁q₂),
    hcomm _ _ _ _ (QuantumInformation.commutatorOp_pauliYOp p₁ p₂)
      (QuantumInformation.commutatorOp_pauliYOp p₁ q₂)
      (QuantumInformation.commutatorOp_pauliYOp q₁ p₂)
      (QuantumInformation.commutatorOp_pauliYOp q₁ q₂)]
  simp

/-- Block-`XY` mixers on distinct blocks `b₁ ≠ b₂` act on disjoint qubits and hence commute. -/
theorem commutatorOp_blockXYMixerHam_of_ne {m nLoc : ℕ} {b₁ b₂ : Fin m} (hb : b₁ ≠ b₂) :
    QuantumInformation.commutatorOp
      (blockXYMixerHam (m := m) (nLoc := nLoc) b₁)
      (blockXYMixerHam (m := m) (nLoc := nLoc) b₂) = 0 := by
  rw [blockXYMixerHam_def, blockXYMixerHam_def,
    QuantumInformation.commutatorOp_smul_left, QuantumInformation.commutatorOp_smul_right,
    commutatorOp_sum_left']
  have hzero : ∀ u₁ v₁ u₂ v₂ : Fin nLoc,
      QuantumInformation.commutatorOp
        (if u₁ < v₁ then
          QuantumInformation.pauliXOp (finProdFinEquiv (b₁, u₁)) ∘ₗ
            QuantumInformation.pauliXOp (finProdFinEquiv (b₁, v₁)) +
          QuantumInformation.pauliYOp (finProdFinEquiv (b₁, u₁)) ∘ₗ
            QuantumInformation.pauliYOp (finProdFinEquiv (b₁, v₁)) else 0)
        (if u₂ < v₂ then
          QuantumInformation.pauliXOp (finProdFinEquiv (b₂, u₂)) ∘ₗ
            QuantumInformation.pauliXOp (finProdFinEquiv (b₂, v₂)) +
          QuantumInformation.pauliYOp (finProdFinEquiv (b₂, u₂)) ∘ₗ
            QuantumInformation.pauliYOp (finProdFinEquiv (b₂, v₂)) else 0) = 0 := by
    intro u₁ v₁ u₂ v₂
    split_ifs
    · have hne : ∀ s t : Fin nLoc, finProdFinEquiv (b₁, s) ≠ finProdFinEquiv (b₂, t) :=
        fun s t h ↦ hb (congrArg Prod.fst (finProdFinEquiv.injective h))
      exact commutatorOp_xyTerm_of_disjoint (hne u₁ u₂) (hne u₁ v₂) (hne v₁ u₂) (hne v₁ v₂)
    · simp
    · simp
    · simp
  simp [commutatorOp_sum_left', commutatorOp_sum_right', hzero]

/-- Any two block-`XY` mixer Hamiltonians `blockXYMixerHam b₁` and `blockXYMixerHam b₂`
commute. -/
theorem commutatorOp_blockXYMixerHam {m nLoc : ℕ} (b₁ b₂ : Fin m) :
    QuantumInformation.commutatorOp
      (blockXYMixerHam (m := m) (nLoc := nLoc) b₁)
      (blockXYMixerHam (m := m) (nLoc := nLoc) b₂) = 0 := by
  by_cases hb : b₁ = b₂
  · subst hb; exact QuantumInformation.commutatorOp_self _
  · exact commutatorOp_blockXYMixerHam_of_ne hb

end BlockXYMixer

/-! ### Section 3: Assignment and Travelling-Salesman OFM Kernel Specializations -/

section AssignmentAndTSPKernels

private lemma occCount_le (n : ℕ) (x : Fin n → Fin n) (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ x i = j).card ≤ n := by
  calc (Finset.univ.filter fun i : Fin n ↦ x i = j).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

/-- Concrete OFM kernel for assignment-type problems (`m = nLoc = n ≥ 1`) with arbitrary real
objective `obj : (Fin n → Fin n) → ℝ`, permutation feasibility `assignmentFeasible n`, and
squared column-occupancy residual penalty `hPen(x) = ∑_j (|{i : x_i = j}| - 1)^2` with
`tMax = n ^ 3`. -/
def assignmentOFMKernel (n : ℕ) [NeZero n] (obj : (Fin n → Fin n) → ℝ) : OFMKernel n n where
  hPen x := ∑ j : Fin n, ((((Finset.univ.filter fun i ↦ x i = j).card : ℤ) - 1) ^ 2).natAbs
  hObj := obj
  hPenPrime := fun _ ↦ 0
  feasible := assignmentFeasible n
  feasible_nonempty := ⟨id, mem_assignmentFeasible.mpr Function.injective_id⟩
  tMax := n ^ 3
  hPen_le_tMax x := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hterm : ∀ j : Fin n,
        ((((Finset.univ.filter fun i ↦ x i = j).card : ℤ) - 1) ^ 2).natAbs ≤ n ^ 2 := by
      intro j
      have hc : (Finset.univ.filter fun i : Fin n ↦ x i = j).card ≤ n := occCount_le n x j
      have hsq : (((Finset.univ.filter fun i ↦ x i = j).card : ℤ) - 1) ^ 2 ≤ (n : ℤ) ^ 2 := by
        have hcZ : ((Finset.univ.filter fun i ↦ x i = j).card : ℤ) ≤ n := by exact_mod_cast hc
        have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
        nlinarith
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg (sq_nonneg _)]
      exact_mod_cast hsq
    calc (∑ j : Fin n, ((((Finset.univ.filter fun i ↦ x i = j).card : ℤ) - 1) ^ 2).natAbs)
        ≤ ∑ _ : Fin n, n ^ 2 := by refine Finset.sum_le_sum fun j _ ↦ hterm j
      _ = n * n ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = n ^ 3 := by ring
  hPen_block_symm π x := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcard :
        (Finset.univ.filter fun i : Fin n ↦ (x ∘ π) i = j).card =
          (Finset.univ.filter fun i : Fin n ↦ x i = j).card := by
      refine Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
        (fun i hi ↦ ⟨π.symm i, by simpa using hi, by simp⟩)
      simpa using hi
    rw [hcard]
  hPen_symbol_symm σ x := by
    have hsymm : ∀ j : Fin n,
        (Finset.univ.filter fun i : Fin n ↦ (σ ∘ x) i = j).card =
          (Finset.univ.filter fun i : Fin n ↦ x i = σ.symm j).card := fun j ↦ by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      exact (σ.eq_symm_apply).symm
    simp_rw [hsymm]
    exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
  hPen_eq_zero_of_feasible x hx := by
    rw [mem_assignmentFeasible] at hx
    have hbij : Function.Bijective x := (Fintype.bijective_iff_injective_and_card x).mpr ⟨hx, rfl⟩
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨i₀, hi₀⟩ := hbij.surjective j
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i = j) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ hx (h.trans hi₀.symm), fun h ↦ h ▸ hi₀⟩
    rw [hfilt, Finset.card_singleton]; simp
  hPenPrime_eq_zero_of_feasible _ _ := rfl

@[simp]
lemma assignmentOFMKernel_hObj (n : ℕ) [NeZero n] (obj : (Fin n → Fin n) → ℝ) :
    (assignmentOFMKernel n obj).hObj = obj := by dsimp [assignmentOFMKernel]

@[simp]
lemma assignmentOFMKernel_feasible (n : ℕ) [NeZero n] (obj : (Fin n → Fin n) → ℝ) :
    (assignmentOFMKernel n obj).feasible = assignmentFeasible n := by dsimp [assignmentOFMKernel]

lemma assignmentOFMKernel_hPen (n : ℕ) [NeZero n] (obj : (Fin n → Fin n) → ℝ)
    (x : Fin n → Fin n) :
    (assignmentOFMKernel n obj).hPen x =
      ∑ j : Fin n, ((((Finset.univ.filter fun i ↦ x i = j).card : ℤ) - 1) ^ 2).natAbs := by
  dsimp [assignmentOFMKernel]

@[simp]
lemma assignmentOFMKernel_hPenPrime (n : ℕ) [NeZero n] (obj : (Fin n → Fin n) → ℝ) :
    (assignmentOFMKernel n obj).hPenPrime = 0 := by dsimp [assignmentOFMKernel]; rfl

@[simp]
lemma assignmentOFMKernel_tMax (n : ℕ) [NeZero n] (obj : (Fin n → Fin n) → ℝ) :
    (assignmentOFMKernel n obj).tMax = n ^ 3 := by dsimp [assignmentOFMKernel]

/-- The squared column-occupancy residual penalty of `assignmentOFMKernel` vanishes if and only
if the word `x` is a permutation (`x ∈ assignmentFeasible n`). -/
theorem assignmentOFMKernel_hPen_eq_zero_iff (n : ℕ) [NeZero n] (obj : (Fin n → Fin n) → ℝ)
    (x : Fin n → Fin n) :
    (assignmentOFMKernel n obj).hPen x = 0 ↔ x ∈ assignmentFeasible n := by
  constructor
  · intro h0
    rw [assignmentOFMKernel_hPen, Finset.sum_eq_zero_iff] at h0
    have hsurj : Function.Surjective x := by
      intro j
      have hj := h0 j (Finset.mem_univ j)
      rw [Int.natAbs_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hj
      have hcard : (Finset.univ.filter fun i : Fin n ↦ x i = j).card = 1 := by exact_mod_cast hj
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_one)
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    rw [mem_assignmentFeasible]
    exact ((Fintype.bijective_iff_surjective_and_card x).mpr ⟨hsurj, rfl⟩).injective
  · intro hx
    rw [← assignmentOFMKernel_feasible n obj] at hx
    exact (assignmentOFMKernel n obj).hPen_eq_zero_of_feasible x hx

/-- Canonical equivalence between `assignmentFeasible n` and `Equiv.Perm (Fin n)`. -/
noncomputable def assignmentFeasible_equiv_perm (n : ℕ) :
    {x // x ∈ assignmentFeasible n} ≃ Equiv.Perm (Fin n) where
  toFun x := Equiv.ofBijective x.1
    ((Fintype.bijective_iff_injective_and_card x.1).mpr ⟨mem_assignmentFeasible.mp x.2, rfl⟩)
  invFun σ := ⟨σ, mem_assignmentFeasible.mpr σ.injective⟩
  left_inv x := Subtype.ext rfl
  right_inv σ := by ext i; rfl

@[simp]
lemma assignmentFeasible_equiv_perm_apply (n : ℕ) (x : {x // x ∈ assignmentFeasible n})
    (i : Fin n) : (assignmentFeasible_equiv_perm n x) i = x.1 i := by
  dsimp [assignmentFeasible_equiv_perm]

@[simp]
lemma assignmentFeasible_equiv_perm_symm_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((assignmentFeasible_equiv_perm n).symm σ).1 = σ := by
  dsimp [assignmentFeasible_equiv_perm]

/-- Concrete OFM kernel for the Travelling Salesman Problem (`m = nLoc = n ≥ 1`) with cost
matrix `W : Matrix (Fin n) (Fin n) ℝ`, specializing `assignmentOFMKernel` to `tspWordCost W`. -/
def tspOFMKernel (n : ℕ) [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) : OFMKernel n n :=
  assignmentOFMKernel n (tspWordCost W)

lemma tspOFMKernel_def (n : ℕ) [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) :
    tspOFMKernel n W = assignmentOFMKernel n (tspWordCost W) := by rfl

@[simp]
lemma tspOFMKernel_hObj (n : ℕ) [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) :
    (tspOFMKernel n W).hObj = tspWordCost W := by
  rw [tspOFMKernel_def, assignmentOFMKernel_hObj]

@[simp]
lemma tspOFMKernel_feasible (n : ℕ) [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) :
    (tspOFMKernel n W).feasible = assignmentFeasible n := by
  rw [tspOFMKernel_def, assignmentOFMKernel_feasible]

lemma tspOFMKernel_hPen (n : ℕ) [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Fin n) :
    (tspOFMKernel n W).hPen x =
      ∑ j : Fin n, ((((Finset.univ.filter fun i ↦ x i = j).card : ℤ) - 1) ^ 2).natAbs := by
  rw [tspOFMKernel_def, assignmentOFMKernel_hPen]

@[simp]
lemma tspOFMKernel_hPenPrime (n : ℕ) [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) :
    (tspOFMKernel n W).hPenPrime = 0 := by
  rw [tspOFMKernel_def, assignmentOFMKernel_hPenPrime]

@[simp]
lemma tspOFMKernel_tMax (n : ℕ) [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) :
    (tspOFMKernel n W).tMax = n ^ 3 := by
  rw [tspOFMKernel_def, assignmentOFMKernel_tMax]

/-- On any permutation `σ : Equiv.Perm (Fin n)`, the objective of `tspOFMKernel n W` equals
the cyclic tour cost `tspTourCost W σ`. -/
theorem tspOFMKernel_hObj_perm (n : ℕ) [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : (tspOFMKernel n W).hObj σ = tspTourCost W σ := by
  rw [tspOFMKernel_hObj, tspTourCost_apply]

/-- On any permutation `σ : Equiv.Perm (Fin n)`, the total diagonal energy of `tspOFMKernel n W`
equals the cyclic tour cost `tspTourCost W σ`. -/
theorem tspOFMKernel_energy_perm (n : ℕ) [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : (tspOFMKernel n W).energy σ = tspTourCost W σ := by
  have hmem : (σ : Fin n → Fin n) ∈ (tspOFMKernel n W).feasible := by
    rw [tspOFMKernel_feasible, mem_assignmentFeasible]
    exact σ.injective
  rw [OFMKernel.energy_apply, (tspOFMKernel n W).hPen_eq_zero_of_feasible σ hmem,
    tspOFMKernel_hObj_perm, tspOFMKernel_hPenPrime]
  simp

end AssignmentAndTSPKernels

/-! ### Section 4: CE--QAOA Unitary Evolution, Normalization, and Optimal Sampling Mass -/

section CEQAOASetup

/-- The single-block `XY` mixer unitary `blockXYMixerUnitary nLoc β` belongs to
`Matrix.unitaryGroup (Fin nLoc) ℂ`. -/
theorem blockXYMixerUnitary_mem_unitaryGroup (nLoc : ℕ) (β : ℝ) :
    blockXYMixerUnitary nLoc β ∈ Matrix.unitaryGroup (Fin nLoc) ℂ := by
  rw [blockXYMixerUnitary_def]
  let A : Matrix (Fin nLoc) (Fin nLoc) ℂ := -(Complex.I * (β : ℂ)) • blockXYReducedMat nLoc
  have hskew : Aᴴ = -A := by
    simp only [A, Matrix.conjTranspose_smul, star_neg, star_mul, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, (blockXYReducedMat_isHermitian nLoc).eq]
    have hs : (β : ℂ) * -Complex.I = -(Complex.I * (β : ℂ)) := by ring
    rw [hs, neg_smul]
  simpa only [one_smul] using Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hskew 1

/-- The total product CE--QAOA mixer unitary `ceMixerUnitaryMat m nLoc β` belongs to
`Matrix.unitaryGroup (Fin m → Fin nLoc) ℂ`. -/
theorem ceMixerUnitaryMat_mem_unitaryGroup (m nLoc : ℕ) (β : ℝ) :
    ceMixerUnitaryMat m nLoc β ∈ Matrix.unitaryGroup (Fin m → Fin nLoc) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hB : blockXYMixerUnitary nLoc β * (blockXYMixerUnitary nLoc β)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (blockXYMixerUnitary_mem_unitaryGroup nLoc β)
  have hentry : ∀ y : Fin m → Fin nLoc,
      ceMixerUnitaryMat m nLoc β x y * star (ceMixerUnitaryMat m nLoc β) y z =
        ∏ b : Fin m,
          blockXYMixerUnitary nLoc β (x b) (y b) * (blockXYMixerUnitary nLoc β)ᴴ (y b) (z b) := by
    intro y
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ceMixerUnitaryMat_apply,
      ceMixerUnitaryMat_apply, star_prod, ← Finset.prod_mul_distrib]
    rfl
  have hsum :
      (∑ y : Fin m → Fin nLoc,
        ceMixerUnitaryMat m nLoc β x y * star (ceMixerUnitaryMat m nLoc β) y z) =
        ∏ b : Fin m, ∑ w : Fin nLoc,
          blockXYMixerUnitary nLoc β (x b) w * (blockXYMixerUnitary nLoc β)ᴴ w (z b) :=
    (Finset.sum_congr rfl fun y _ ↦ hentry y).trans
      ((Fintype.prod_sum fun (b : Fin m) (w : Fin nLoc) ↦
        blockXYMixerUnitary nLoc β (x b) w * (blockXYMixerUnitary nLoc β)ᴴ w (z b)).symm)
  have hrow : ∀ b : Fin m,
      (∑ w : Fin nLoc,
        blockXYMixerUnitary nLoc β (x b) w * (blockXYMixerUnitary nLoc β)ᴴ w (z b)) =
        if x b = z b then 1 else 0 := fun b ↦ by rw [← Matrix.mul_apply, hB, Matrix.one_apply]
  rw [hsum]; simp_rw [hrow]
  by_cases hxz : x = z
  · subst hxz; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxz]
    obtain ⟨b, hb⟩ : ∃ b : Fin m, x b ≠ z b := by
      by_contra h; push Not at h; exact hxz (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right_iff.mpr fun h ↦ absurd h hb)

/-- The diagonal problem unitary `ceProblemUnitaryMat K γ` belongs to
`Matrix.unitaryGroup (Fin m → Fin nLoc) ℂ`. -/
theorem ceProblemUnitaryMat_mem_unitaryGroup {m nLoc : ℕ} (K : OFMKernel m nLoc) (γ : ℝ) :
    ceProblemUnitaryMat K γ ∈ Matrix.unitaryGroup (Fin m → Fin nLoc) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, ceProblemUnitaryMat_def, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  have hnorm : ‖Complex.exp (-Complex.I * (γ : ℂ) * (K.energy x : ℂ))‖ = 1 := by
    have hre : (-Complex.I * (γ : ℂ) * (K.energy x : ℂ)).re = 0 := by simp [mul_assoc]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  change Complex.exp (-Complex.I * (γ : ℂ) * (K.energy x : ℂ)) *
    starRingEnd ℂ (Complex.exp (-Complex.I * (γ : ℂ) * (K.energy x : ℂ))) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp

private lemma sum_norm_sq_mulVec_of_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (v : α → ℂ) :
    ∑ x : α, ‖(U *ᵥ v) x‖ ^ 2 = ∑ x : α, ‖v x‖ ^ 2 := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hdot : dotProduct (star (U *ᵥ v)) (U *ᵥ v) = dotProduct (star v) v := by
    calc dotProduct (star (U *ᵥ v)) (U *ᵥ v)
        = dotProduct (star v ᵥ* Uᴴ) (U *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = dotProduct (star v) (Uᴴ *ᵥ (U *ᵥ v)) :=
          (Matrix.dotProduct_mulVec (star v) Uᴴ (U *ᵥ v)).symm
      _ = dotProduct (star v) ((Uᴴ * U) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct (star v) v := by rw [hUU, Matrix.one_mulVec]
  have hre : ∀ u : α → ℂ, ∑ x : α, ‖u x‖ ^ 2 = (dotProduct (star u) u).re := fun u ↦ by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  rw [hre (U *ᵥ v), hre v, hdot]

/-- The depth-`p` CE--QAOA word amplitude vector has unit `ℓ²` norm. -/
theorem norm_ceQAOAWordState_sq {m nLoc p : ℕ} (K : OFMKernel m nLoc) (β γ : Fin p → ℝ) :
    ∑ x : Fin m → Fin nLoc, ‖ceQAOAWordState K β γ x‖ ^ 2 = 1 := by
  induction p with
  | zero =>
    rw [ceQAOAWordState_zero]
    obtain ⟨x₀, _⟩ := K.feasible_nonempty
    have : Nonempty (Fin m → Fin nLoc) := ⟨x₀⟩
    have hpow : 0 < nLoc ^ m := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using
        Fintype.card_pos (α := Fin m → Fin nLoc)
    exact sum_norm_sq_ofmInitialVec_of_pow_pos hpow
  | succ p ih =>
    rw [ceQAOAWordState_succ,
      sum_norm_sq_mulVec_of_mem_unitaryGroup (ceMixerUnitaryMat_mem_unitaryGroup m nLoc _),
      sum_norm_sq_mulVec_of_mem_unitaryGroup (ceProblemUnitaryMat_mem_unitaryGroup K _)]
    exact ih _ _

/-- The ideal depth-`p` CE--QAOA sampling distribution `ceQAOADist K β γ` is a probability
distribution on `Fin m → Fin nLoc`. -/
theorem isProbDist_ceQAOADist {m nLoc p : ℕ} (K : OFMKernel m nLoc) (β γ : Fin p → ℝ) :
    ProbabilityTheory.IsProbDist (ceQAOADist K β γ) := by
  rw [ProbabilityTheory.isProbDist_iff]
  simp_rw [ceQAOADist_apply]
  exact ⟨fun x ↦ sq_nonneg _, norm_ceQAOAWordState_sq K β γ⟩

/-- The depth-`p` CE--QAOA state `ceQAOAState K β γ` is a normalized quantum state. -/
theorem isNormalizedState_ceQAOAState {m nLoc p : ℕ} (K : OFMKernel m nLoc) (β γ : Fin p → ℝ) :
    QuantumInformation.IsNormalizedState (ceQAOAState K β γ) := by
  rw [QuantumInformation.isNormalizedState_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    ceQAOAState_def, norm_sq_oneHotLift]
  exact norm_ceQAOAWordState_sq K β γ

/-- The depth-`p` CE--QAOA state `ceQAOAState K β γ` remains inside the one-hot subspace
`oneHotSubspace m nLoc`. -/
theorem ceQAOAState_mem_oneHotSubspace {m nLoc p : ℕ} (K : OFMKernel m nLoc) (β γ : Fin p → ℝ) :
    ceQAOAState K β γ ∈ oneHotSubspace m nLoc := by
  rw [ceQAOAState_def]
  exact oneHotLift_mem_oneHotSubspace m nLoc _

/-- The ideal optimal sampling mass `ceQAOAOptMass K β γ` is nonnegative. -/
theorem ceQAOAOptMass_nonneg {m nLoc p : ℕ} (K : OFMKernel m nLoc) (β γ : Fin p → ℝ) :
    0 ≤ ceQAOAOptMass K β γ := by
  rw [ceQAOAOptMass_def]
  simp_rw [ceQAOADist_apply]
  exact Finset.sum_nonneg fun x _ ↦ sq_nonneg _

/-- The ideal optimal sampling mass `ceQAOAOptMass K β γ` is at most `1`. -/
theorem ceQAOAOptMass_le_one {m nLoc p : ℕ} (K : OFMKernel m nLoc) (β γ : Fin p → ℝ) :
    ceQAOAOptMass K β γ ≤ 1 := by
  rw [ceQAOAOptMass_def]
  calc ∑ x ∈ K.optSet, ceQAOADist K β γ x
      ≤ ∑ x : Fin m → Fin nLoc, ceQAOADist K β γ x :=
        Finset.sum_le_univ_sum_of_nonneg (isProbDist_ceQAOADist K β γ).nonneg
    _ = 1 := (isProbDist_ceQAOADist K β γ).sum_eq_one

end CEQAOASetup

/-! ### Section 5: Gate Count, Parallel Exchange Schedules, and Effective Depth -/

section GateDepthAndEdgeColoring

/-- Exact exchange gate count per mixing layer in the `n`-block complete-`XY` mixer:
`n * Nat.choose n 2 = n * (n * (n - 1) / 2)`. -/
theorem exchangeCount_eq (n : ℕ) : n * Nat.choose n 2 = n * (n * (n - 1) / 2) := by
  rw [Nat.choose_two_right]

/-- Upper `O(n^3)` bound on the exchange gate count per mixing layer:
`2 * (n * Nat.choose n 2) ≤ n ^ 3`. -/
theorem two_mul_exchangeCount_le (n : ℕ) : 2 * (n * Nat.choose n 2) ≤ n ^ 3 := by
  rw [exchangeCount_eq]
  have hdiv : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
  calc 2 * (n * (n * (n - 1) / 2))
      = n * (2 * (n * (n - 1) / 2)) := by ring
    _ ≤ n * (n * (n - 1)) := Nat.mul_le_mul_left n hdiv
    _ ≤ n * (n * n) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    _ = n ^ 3 := by ring

/-- Matching `Ω(n^3)` lower bound on the exchange gate count per mixing layer for `2 ≤ n`:
`n ^ 3 ≤ 4 * (n * Nat.choose n 2)`. -/
theorem pow_three_le_four_mul_exchangeCount {n : ℕ} (hn : 2 ≤ n) :
    n ^ 3 ≤ 4 * (n * Nat.choose n 2) := by
  rw [exchangeCount_eq]
  have hmul2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n; omega
  have hlin : n ≤ 2 * (n - 1) := by omega
  calc n ^ 3 = n * (n * n) := by ring
    _ ≤ n * (2 * (n * (n - 1))) :=
        Nat.mul_le_mul_left n ((Nat.mul_le_mul_left n hlin).trans_eq (by ring))
    _ = 4 * (n * (n * (n - 1) / 2)) := by
        calc n * (2 * (n * (n - 1)))
            = n * (2 * (2 * (n * (n - 1) / 2))) := by rw [hmul2]
          _ = 4 * (n * (n * (n - 1) / 2)) := by ring

/-- For even `n`, the complete graph `K_n` admits an explicit `(n - 1)`-round proper edge coloring
via round-robin `1`-factorization. -/
theorem exists_parallel_exchange_schedule_even {n : ℕ} (heven : Even n) :
    ∃ c : (⊤ : SimpleGraph (Fin n)).EdgeLabeling (Fin (n - 1)),
      (⊤ : SimpleGraph (Fin n)).IsProperEdgeColoring c := by
  have hkfac : (⊤ : SimpleGraph (Fin n)).IsKFactorable 1 (n - 1) := by
    rcases heven with ⟨k, hk⟩
    rcases k with _ | m
    · have hzero : n = 0 := by omega
      subst hzero
      rw [show (⊤ : SimpleGraph (Fin 0)) = ⊥ from Subsingleton.elim _ _]
      exact SimpleGraph.isKFactorable_bot_zero (Fin 0) 1
    · have hcard : Fintype.card (Fin n) = 2 * m + 2 := by rw [Fintype.card_fin]; omega
      rw [show n - 1 = 2 * m + 1 by omega]
      exact SimpleGraph.isKFactorable_top_of_card_eq_two_mul_add_two hcard
  exact SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
    hkfac.colorable_lineGraph

/-- Parallel exchange-round schedule for `rem:gatedepth`: for every `1 ≤ n`, the complete graph
`K_n` admits a proper edge coloring with `k ≤ n` colors (so each mixing layer executes in
`k ≤ n` parallel exchange rounds). -/
theorem exists_parallel_exchange_schedule (n : ℕ) (hn : 1 ≤ n) :
    ∃ (k : ℕ) (c : (⊤ : SimpleGraph (Fin n)).EdgeLabeling (Fin k)),
      (⊤ : SimpleGraph (Fin n)).IsProperEdgeColoring c ∧ k ≤ n := by
  have hcol : (⊤ : SimpleGraph (Fin n)).lineGraph.Colorable
      ((⊤ : SimpleGraph (Fin n)).maxDegree + 1) :=
    SimpleGraph.colorable_lineGraph_maxDegree_add_one (⊤ : SimpleGraph (Fin n))
  obtain ⟨c, hc⟩ := SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  refine ⟨(⊤ : SimpleGraph (Fin n)).maxDegree + 1, c, hc, ?_⟩
  have hmax : (⊤ : SimpleGraph (Fin n)).maxDegree ≤ n - 1 := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ (n - 1) fun v ↦ ?_
    have hlt := (⊤ : SimpleGraph (Fin n)).degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt
    omega
  omega

/-- Effective sequential depth bound for `p` CE--QAOA layers (`G(n, p) = O(p * n)`). -/
theorem totalSequentialDepth_le {p k n : ℕ} (hk : k ≤ n) : p * k ≤ p * n :=
  Nat.mul_le_mul_left p hk

/-- Distinct edges assigned the same color by a proper edge coloring share no endpoints, so their
two-qubit exchange operations act on disjoint qubits. -/
theorem disjoint_of_isProperEdgeColoring_eq {V α : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) (hcol : c e₁ = c e₂) :
    ∀ v : V, v ∈ (e₁ : Sym2 V) → v ∉ (e₂ : Sym2 V) := by
  intro v hv₁ hv₂
  exact hc (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, v, hv₁, hv₂⟩) hcol

/-- Two-qubit `XY` exchange terms acting on disjoint qubit pairs commute. -/
theorem commutatorOp_exchangeTerm_eq_zero_of_disjoint {N : ℕ} {p₁ q₁ p₂ q₂ : Fin N}
    (hp₁₂ : p₁ ≠ p₂) (hp₁q₂ : p₁ ≠ q₂) (hq₁p₂ : q₁ ≠ p₂) (hq₁q₂ : q₁ ≠ q₂) :
    QuantumInformation.commutatorOp
      (QuantumInformation.pauliXOp p₁ ∘ₗ QuantumInformation.pauliXOp q₁ +
        QuantumInformation.pauliYOp p₁ ∘ₗ QuantumInformation.pauliYOp q₁)
      (QuantumInformation.pauliXOp p₂ ∘ₗ QuantumInformation.pauliXOp q₂ +
        QuantumInformation.pauliYOp p₂ ∘ₗ QuantumInformation.pauliYOp q₂) = 0 :=
  commutatorOp_xyTerm_of_disjoint hp₁₂ hp₁q₂ hq₁p₂ hq₁q₂

end GateDepthAndEdgeColoring

end Papers.arxiv_2608_01121
