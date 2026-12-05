module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eros De Simone, Giuseppe Bifulco, Lorenza
   Di Mauro, Antonio Policicchio, Raoul Heese, "Sparse Quantum Voxel Encoding for
   Readout-Efficient Molecular Geometry Reconstruction on NISQ Devices", arXiv:2607.26925,
   https://arxiv.org/abs/2607.26925. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2607_26925.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum State Encoding, Born-Rule Decoding, Outcome Partition, and SNR

Formalization of the quantum basis-state encoding and measurement readout properties from
*Sparse Quantum Voxel Encoding for Readout-Efficient Molecular Geometry Reconstruction on NISQ
Devices* (`arXiv:2607.26925`), Section 3.1,
Section 3.2, Section 4.2, and Section 4.3.

## Main results

* `two_pow_qubitCount_sub_one_lt`: minimality of `n = ⌈log₂(V³ T)⌉` qubits.
* `norm_equalSuperpositionState`, `norm_voxelQuantumState`: unit-norm normalization of
  `|ψ_{M^*}⟩`.
* `voxelQuantumState_comp_equiv`: permutation invariance of `|ψ_{M^*}⟩` under atom relabeling.
* `bornProb_equalSuperposition`: exact Born-rule identity
  `|\langle b | \psi_S \rangle|^2 = (1 / |S|) \sum_{c \in S} \delta_{b, c}`.
* `measure_equalSuperposition_map_equivFin`, `measure_voxelQuantumState_map_equivFin`:
  measuring `|ψ_{M^*}⟩` in the computational basis via `Cslib.Quantum.measure` and decoding via
  `Cslib.BitString.equivFin` yields `PMF.uniformOfFinset` over `M^*`.
* `card_correctAtom_outcomes`, `card_emptyVoxel_outcomes`, `card_invalidIndex_outcomes`:
  exact three-way partition of the `2^n` computational basis states.
* `signalToNoiseRatio`, `signalToNoiseRatio_eq_mul_div`, `signalToNoiseRatio_mono_space`:
  ground-truth-free SNR proxy.
-/

public section

namespace Papers.arxiv_2607_26925

open Cslib Cslib.Quantum Finset

/-- Minimality of the qubit count `n = ⌈log₂(V³ T)⌉`: for `V³ T > 1`, `n - 1` qubits do not
suffice (`2^(n - 1) < V³ T`). -/
theorem two_pow_qubitCount_sub_one_lt {V T : ℕ} (hC : 1 < V ^ 3 * T) :
    2 ^ (qubitCount V T - 1) < V ^ 3 * T := by
  rw [qubitCount_eq]
  have hpos : 0 < Nat.clog 2 (V ^ 3 * T) := Nat.clog_pos one_lt_two hC
  by_contra hle
  have hle' : V ^ 3 * T ≤ 2 ^ (Nat.clog 2 (V ^ 3 * T) - 1) := not_lt.mp hle
  have hclog : Nat.clog 2 (V ^ 3 * T) ≤ Nat.clog 2 (V ^ 3 * T) - 1 :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr hle'
  omega

/-- The little-endian bitstring decoding formula (`main.tex`, Eq. (10) `\label{eq:b}`):
`b = ∑_{q=0}^{n-1} 2^q b_q`, matching `Cslib.BitString.equivFin`. -/
theorem bitstring_decode_formula (n : ℕ) (x : BitString n) :
    (BitString.equivFin n x : ℕ) = ∑ q : Fin n, 2 ^ (q : ℕ) * (x q).toNat := by
  rw [BitString.val_equivFin_eq_sum]
  refine Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- Squared norm of `equalSuperpositionState S` equals `1` for any nonempty support `S`. -/
theorem norm_sq_equalSuperpositionState {n : ℕ} {S : Finset (Fin (2 ^ n))} (hS : S.Nonempty) :
    ‖equalSuperpositionState S‖ ^ 2 = 1 := by
  rw [← measureProb_univ]
  unfold measureProb
  have hterm : ∀ x : BitString n,
      ‖(equalSuperpositionState S).ofLp x‖ ^ 2 =
        if BitString.equivFin n x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
    intro x
    rw [equalSuperpositionState_ofLp]
    split_ifs with hx
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  simp_rw [hterm]
  rw [Fintype.sum_equiv (BitString.equivFin n) _
    (fun b ↦ if b ∈ S then (S.card : ℝ)⁻¹ else 0) (fun _ ↦ rfl)]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  exact mul_inv_cancel₀ hcard

/-- The equal-superposition state `|ψ_S⟩` is a normalized pure quantum state (`‖|ψ_S⟩‖ = 1`)
whenever `S` is nonempty (`main.tex`, Eq. (9) `\label{eq:quantum_state}`). -/
theorem norm_equalSuperpositionState {n : ℕ} {S : Finset (Fin (2 ^ n))} (hS : S.Nonempty) :
    ‖equalSuperpositionState S‖ = 1 := by
  have hsq : ‖equalSuperpositionState S‖ ^ 2 = 1 := norm_sq_equalSuperpositionState hS
  have hnn : 0 ≤ ‖equalSuperpositionState S‖ := norm_nonneg _
  nlinarith

/-- The encoded molecular quantum state `|ψ_{M^*}⟩` is normalized (`‖|ψ_{M^*}⟩‖ = 1`) for any
nonempty collision-free molecule (`main.tex`, Eq. (9) `\label{eq:quantum_state}`). -/
theorem norm_voxelQuantumState {G : VoxelGrid} {A T : ℕ} {M : Molecule A T}
    (hA : 0 < A) (hcf : G.CollisionFree M) :
    ‖voxelQuantumState G M‖ = 1 := by
  rw [voxelQuantumState_eq]
  apply norm_equalSuperpositionState
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcard := G.card_encodedBasisSupport hcf
  rw [hemp, Finset.card_empty] at hcard
  omega

/-- The encoded quantum state `|ψ_{M^*}⟩` is invariant under permutations of the atom ordering
(`main.tex`, Section 3.1). -/
theorem voxelQuantumState_comp_equiv (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (σ : Equiv.Perm (Fin A)) :
    voxelQuantumState G (M ∘ σ) = voxelQuantumState G M := by
  rw [voxelQuantumState_eq, voxelQuantumState_eq, G.encodedBasisSupport_comp_equiv M σ]

/-- Inner product of a computational basis ket `|b⟩` with any `n`-qubit state `ψ` equals the
amplitude `ψ.ofLp x` at `x = (equivFin n).symm b`. -/
private theorem inner_ket_eq_ofLp {n : ℕ} (x : BitString n) (ψ : Qubits n) :
    inner ℂ (ket x) ψ = ψ.ofLp x := by
  rw [PiLp.inner_apply]
  have hsum : ∑ i : BitString n, inner ℂ ((ket x).ofLp i) (ψ.ofLp i) =
      ∑ i : BitString n, if i = x then ψ.ofLp i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ket_apply]
    split_ifs <;> simp
  rw [hsum]
  simp

/-- Exact Born-rule measurement probability formula (`main.tex`, Eq. (11) `\label{eq:pM}`):
`|\langle b | \psi_S \rangle|^2 = (1 / |S|) ∑_{c ∈ S} δ_{b, c}`. -/
theorem bornProb_equalSuperposition {n : ℕ} (S : Finset (Fin (2 ^ n))) (b : Fin (2 ^ n)) :
    ‖inner ℂ (ket ((BitString.equivFin n).symm b)) (equalSuperpositionState S)‖ ^ 2 =
      (S.card : ℝ)⁻¹ * ∑ c ∈ S, if b = c then (1 : ℝ) else 0 := by
  rw [inner_ket_eq_ofLp, equalSuperpositionState_ofLp, Equiv.apply_symm_apply]
  have hdelta : (∑ c ∈ S, if b = c then (1 : ℝ) else 0) = if b ∈ S then 1 else 0 := by
    simp
  rw [hdelta]
  split_ifs with hb
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), mul_one]
  · simp

/-- Exact Born-rule measurement probability for the encoded molecular state `|ψ_{M^*}⟩`
(`main.tex`, Eq. (11) `\label{eq:pM}`). -/
theorem bornProb_voxelQuantumState (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (b : Fin (2 ^ qubitCount G.res T)) :
    ‖inner ℂ (ket ((BitString.equivFin (qubitCount G.res T)).symm b))
        (voxelQuantumState G M)‖ ^ 2 =
      ((G.encodedBasisSupport M).card : ℝ)⁻¹ *
        ∑ c ∈ G.encodedBasisSupport M, if b = c then (1 : ℝ) else 0 := by
  rw [voxelQuantumState_eq]
  exact bornProb_equalSuperposition (G.encodedBasisSupport M) b

/-- Computational-basis measurement of `|ψ_S⟩` via `Cslib.Quantum.measure`, followed by binary
decoding `Cslib.BitString.equivFin` (`main.tex`, Eqs. (10)–(11)), produces the exact uniform
distribution `Cslib.Probability.PMF.uniformOfFinset S hS` over the support `S`. -/
theorem measure_equalSuperposition_map_equivFin {n : ℕ} {S : Finset (Fin (2 ^ n))}
    (hS : S.Nonempty) :
    (Cslib.Quantum.measure (equalSuperpositionState S) (norm_equalSuperpositionState hS)).map
        (BitString.equivFin n) =
      Cslib.Probability.PMF.uniformOfFinset S hS := by
  ext b
  rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFinset_apply]
  rw [tsum_eq_single ((BitString.equivFin n).symm b)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, measure_apply, equalSuperpositionState_ofLp]
    split_ifs with hb
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hS.card_pos),
        ENNReal.ofReal_natCast]
    · simp
  · intro x hx
    have hne : b ≠ BitString.equivFin n x := fun h ↦
      hx (by rw [h, Equiv.symm_apply_apply])
    simp [hne]

/-- Decoded computational-basis measurement distribution of an encoded collision-free molecule
`M` is uniform over its `A`-element encoded support `M^*` (`main.tex`, Section 3.2). -/
noncomputable def decodedVoxelMeasurementPMF (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (hA : 0 < A) (hcf : G.CollisionFree M) : PMF (Fin (2 ^ qubitCount G.res T)) :=
  (Cslib.Quantum.measure (voxelQuantumState G M) (norm_voxelQuantumState hA hcf)).map
    (BitString.equivFin (qubitCount G.res T))

/-- The decoded measurement PMF of `voxelQuantumState G M` equals
`Cslib.Probability.PMF.uniformOfFinset` on `G.encodedBasisSupport M`. -/
theorem decodedVoxelMeasurementPMF_eq_uniformOfFinset (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (hA : 0 < A) (hcf : G.CollisionFree M) :
    decodedVoxelMeasurementPMF G M hA hcf =
      Cslib.Probability.PMF.uniformOfFinset (G.encodedBasisSupport M) (by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have hc := G.card_encodedBasisSupport hcf
        rw [h, Finset.card_empty] at hc
        omega) := by
  unfold decodedVoxelMeasurementPMF
  simp only [voxelQuantumState_eq]
  exact measure_equalSuperposition_map_equivFin _

/-- In the ideal noise-free setting, each encoded atom `a ∈ Fin A` is measured with exact
probability `1 / A` (`main.tex`, Section 3.2). -/
theorem decodedVoxelMeasurementPMF_apply_atom (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (hA : 0 < A) (hcf : G.CollisionFree M) (a : Fin A) :
    (decodedVoxelMeasurementPMF G M hA hcf
      (configToBasisIndex G.res T (G.atomIndex (M a)))).toReal = (A : ℝ)⁻¹ := by
  rw [decodedVoxelMeasurementPMF_eq_uniformOfFinset G M hA hcf,
    Cslib.Probability.PMF.uniformOfFinset_apply]
  have hmem : configToBasisIndex G.res T (G.atomIndex (M a)) ∈ G.encodedBasisSupport M :=
    (G.mem_encodedBasisSupport_iff M _).mpr ⟨a, rfl⟩
  simp [hmem, G.card_encodedBasisSupport hcf]

/-- In the ideal noise-free setting, every basis outcome outside `M^*` (including empty voxels and
invalid indices `b ≥ V³ T`) has probability `0`. -/
theorem decodedVoxelMeasurementPMF_apply_of_notMem (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (hA : 0 < A) (hcf : G.CollisionFree M) {b : Fin (2 ^ qubitCount G.res T)}
    (hb : b ∉ G.encodedBasisSupport M) :
    decodedVoxelMeasurementPMF G M hA hcf b = 0 := by
  rw [decodedVoxelMeasurementPMF_eq_uniformOfFinset G M hA hcf,
    Cslib.Probability.PMF.uniformOfFinset_apply]
  simp [hb]

/-! ### Three-Way Outcome Partition and Signal-to-Noise Ratio -/

/-- Number of basis states classified as `correctAtom` equals `|S|`. -/
theorem card_correctAtom_outcomes {n : ℕ} (C : ℕ) (S : Finset (Fin (2 ^ n))) :
    (Finset.univ.filter fun b ↦ classifyOutcome C S b = OutcomeClass.correctAtom).card =
      S.card := by
  have heq : (Finset.univ.filter fun b ↦ classifyOutcome C S b = OutcomeClass.correctAtom) = S := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hb : b ∈ S
    · simp [classifyOutcome_of_mem hb, hb]
    · by_cases hlt : b.val < C
      · simp [classifyOutcome_of_notMem_lt hb hlt, hb]
      · simp [classifyOutcome_of_notMem_le hb (not_lt.mp hlt), hb]
  rw [heq]

/-- Number of basis states classified as `emptyVoxel` equals `C - |S|` when `S ⊆ {0, ..., C - 1}`
and `C ≤ 2^n`. -/
theorem card_emptyVoxel_outcomes {n : ℕ} {C : ℕ} {S : Finset (Fin (2 ^ n))}
    (hC : C ≤ 2 ^ n) (hS : ∀ b ∈ S, b.val < C) :
    (Finset.univ.filter fun b ↦ classifyOutcome C S b = OutcomeClass.emptyVoxel).card =
      C - S.card := by
  set validSet : Finset (Fin (2 ^ n)) := Finset.univ.filter (fun b ↦ b.val < C)
  have hsub : S ⊆ validSet := fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS b hb⟩
  have hvalidCard : validSet.card = C := by
    have hbi : Finset.univ.image (Fin.castLE hC) = validSet := by
      ext b
      simp only [validSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨x, rfl⟩
        exact x.isLt
      · intro hb
        exact ⟨⟨b.val, hb⟩, Fin.ext rfl⟩
    rw [← hbi, Finset.card_image_of_injective _ (Fin.castLE_injective hC), Finset.card_univ,
      Fintype.card_fin]
  have heq : (Finset.univ.filter fun b ↦ classifyOutcome C S b = OutcomeClass.emptyVoxel) =
      validSet \ S := by
    ext b
    simp only [validSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hb : b ∈ S
    · simp [classifyOutcome_of_mem hb, hb]
    · by_cases hlt : b.val < C
      · simp [classifyOutcome_of_notMem_lt hb hlt, hb, hlt]
      · simp [classifyOutcome_of_notMem_le hb (not_lt.mp hlt), hlt]
  rw [heq, Finset.card_sdiff_of_subset hsub, hvalidCard]

/-- Number of basis states classified as `invalidIndex` equals `2^n - C` when
`S ⊆ {0, ..., C - 1}` and `C ≤ 2^n`. -/
theorem card_invalidIndex_outcomes {n : ℕ} {C : ℕ} {S : Finset (Fin (2 ^ n))}
    (hC : C ≤ 2 ^ n) (hS : ∀ b ∈ S, b.val < C) :
    (Finset.univ.filter fun b ↦ classifyOutcome C S b = OutcomeClass.invalidIndex).card =
      2 ^ n - C := by
  set validSet : Finset (Fin (2 ^ n)) := Finset.univ.filter (fun b ↦ b.val < C)
  have hvalidCard : validSet.card = C := by
    have hbi : Finset.univ.image (Fin.castLE hC) = validSet := by
      ext b
      simp only [validSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨x, rfl⟩
        exact x.isLt
      · intro hb
        exact ⟨⟨b.val, hb⟩, Fin.ext rfl⟩
    rw [← hbi, Finset.card_image_of_injective _ (Fin.castLE_injective hC), Finset.card_univ,
      Fintype.card_fin]
  have heq : (Finset.univ.filter fun b ↦ classifyOutcome C S b = OutcomeClass.invalidIndex) =
      Finset.univ \ validSet := by
    ext b
    simp only [validSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hb : b ∈ S
    · have hlt := hS b hb
      simp [classifyOutcome_of_mem hb, hlt]
    · by_cases hlt : b.val < C
      · simp [classifyOutcome_of_notMem_lt hb hlt, hlt]
      · simp [classifyOutcome_of_notMem_le hb (not_lt.mp hlt), hlt]
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, hvalidCard]

/-- The counts of valid, empty-voxel, and invalid-index shots in any sequence of `s` shots sum
to `s`, and `wasted = empty + invalid` (`main.tex`, Section 4.2). -/
theorem shot_counts_partition {n s : ℕ} (C : ℕ) (S : Finset (Fin (2 ^ n)))
    (shots : Fin s → Fin (2 ^ n)) :
    (Finset.univ.filter fun t ↦ classifyOutcome C S (shots t) = OutcomeClass.correctAtom).card +
      (Finset.univ.filter fun t ↦ (classifyOutcome C S (shots t)).isWasted = true).card = s ∧
    (Finset.univ.filter fun t ↦
        (classifyOutcome C S (shots t)).isWasted = true).card =
      (Finset.univ.filter fun t ↦
        classifyOutcome C S (shots t) = OutcomeClass.emptyVoxel).card +
      (Finset.univ.filter fun t ↦
        classifyOutcome C S (shots t) = OutcomeClass.invalidIndex).card := by
  have h1 : (Finset.univ.filter fun t ↦
        classifyOutcome C S (shots t) = OutcomeClass.correctAtom).card +
      (Finset.univ.filter fun t ↦
        (classifyOutcome C S (shots t)).isWasted = true).card = s := by
    have hcompl : (Finset.univ.filter fun t ↦
          (classifyOutcome C S (shots t)).isWasted = true) =
        Finset.univ.filter fun t ↦
          ¬ (classifyOutcome C S (shots t) = OutcomeClass.correctAtom) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases classifyOutcome C S (shots t) <;> simp
    rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have h2 : (Finset.univ.filter fun t ↦
        (classifyOutcome C S (shots t)).isWasted = true).card =
      (Finset.univ.filter fun t ↦
        classifyOutcome C S (shots t) = OutcomeClass.emptyVoxel).card +
      (Finset.univ.filter fun t ↦
        classifyOutcome C S (shots t) = OutcomeClass.invalidIndex).card := by
    have hunion : (Finset.univ.filter fun t ↦
          (classifyOutcome C S (shots t)).isWasted = true) =
        (Finset.univ.filter fun t ↦
          classifyOutcome C S (shots t) = OutcomeClass.emptyVoxel) ∪
        (Finset.univ.filter fun t ↦
          classifyOutcome C S (shots t) = OutcomeClass.invalidIndex) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases classifyOutcome C S (shots t) <;> simp
    have hdisj : Disjoint
        (Finset.univ.filter fun t ↦ classifyOutcome C S (shots t) = OutcomeClass.emptyVoxel)
        (Finset.univ.filter fun t ↦ classifyOutcome C S (shots t) = OutcomeClass.invalidIndex) := by
      rw [Finset.disjoint_filter]
      intro t _ hE hI
      rw [hE] at hI
      cases hI
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  exact ⟨h1, h2⟩

/-- Ground-truth-free Signal-to-Noise Ratio (`main.tex`, Section 4.3, Eq. at line 354):
`SNR = ⟨N_valid⟩_A / ⟨N_empty⟩_{C - A} = (N_valid / A) / (N_empty / (C - A))`. -/
noncomputable def signalToNoiseRatio (A C : ℕ) (nValid nEmpty : ℝ) : ℝ :=
  (nValid / (A : ℝ)) / (nEmpty / ((C - A : ℕ) : ℝ))

/-- Algebraic ratio form `SNR = (N_valid * (C - A)) / (N_empty * A)`. -/
theorem signalToNoiseRatio_eq_mul_div {A C : ℕ} {nValid nEmpty : ℝ}
    (hA : 0 < A) (hAC : A < C) (hEmpty : nEmpty ≠ 0) :
    signalToNoiseRatio A C nValid nEmpty =
      (nValid * ((C - A : ℕ) : ℝ)) / (nEmpty * (A : ℝ)) := by
  unfold signalToNoiseRatio
  have hA' : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hCA' : ((C - A : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hAC).ne'
  field_simp

/-- Increasing the encoding space size `C` (with fixed valid and empty-voxel shot counts)
monotonically increases the Signal-to-Noise Ratio by spreading noise over more unoccupied states
(`main.tex`, Section 4.3). -/
theorem signalToNoiseRatio_mono_space {A C₁ C₂ : ℕ} {nValid nEmpty : ℝ}
    (hA : 0 < A) (hAC₁ : A < C₁) (hC : C₁ ≤ C₂) (hValid : 0 ≤ nValid) (hEmpty : 0 < nEmpty) :
    signalToNoiseRatio A C₁ nValid nEmpty ≤ signalToNoiseRatio A C₂ nValid nEmpty := by
  rw [signalToNoiseRatio_eq_mul_div hA hAC₁ hEmpty.ne',
    signalToNoiseRatio_eq_mul_div hA (lt_of_lt_of_le hAC₁ hC) hEmpty.ne']
  have hden : 0 < nEmpty * (A : ℝ) := mul_pos hEmpty (Nat.cast_pos.mpr hA)
  apply div_le_div_of_nonneg_right _ hden.le
  apply mul_le_mul_of_nonneg_left _ hValid
  exact_mod_cast Nat.sub_le_sub_right hC A

end Papers.arxiv_2607_26925

end
