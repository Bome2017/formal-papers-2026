module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Eli Goldin, "A Note on
   Boosting Uncloneable Encryption in Microcrypt", arXiv:2605.27647,
   https://arxiv.org/abs/2605.27647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Papers.arxiv_2605_27647.QuantumChannels
public import TauCeti.RepresentationTheory.Compact.Averaging
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Haar Averaging and Signed-Permutation 1-Design Twirl Identities

Haar probability integration on `Matrix.unitaryGroup ι ℂ` via `TauCeti.haarProb`, together with
two finite 1-design signed-permutation twirl theorems used in Section 4 of `arXiv:2605.27647`:

* `traceDistance_complementUniformState_maxMixed` and `avg_signedPermUnitary_basisState`:
  subspace 1-design twirling on `Sᶜ` yields `|Sᶜ|⁻¹ P_{Sᶜ}`, at exact trace distance `|S| / |ι|`
  from the maximally mixed state (driving the PRU-to-pseudorandom-SKE proof).
* `haarMatrixIntegral_onSecond_eq`: exact `t = 1` random purification channel identity
  `𝔼_{U ~ Haar(κ)} [(I_ι ⊗ U) ρ (I_ι ⊗ U†)] = Tr_κ(ρ) ⊗ (I / |κ|)`.
-/

public section

namespace Papers.arxiv_2605_27647

open Matrix Finset Cslib.Quantum Cslib.Probability MeasureTheory
open scoped Kronecker ComplexOrder MatrixOrder NNReal ENNReal

/-! ### Signed-Permutation 1-Design Twirls -/

/-- A signed-permutation unitary acting as the identity on `S` and permuting/signing `Sᶜ`. -/
noncomputable def signedPermUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (π : Equiv.Perm {y : ι // y ∉ S}) (ε : {y : ι // y ∉ S} → Bool) :
    unitaryGroup ι ℂ :=
  let M : Matrix ι ι ℂ := Matrix.of fun i j =>
    if hi : i ∈ S then
      if i = j then 1 else 0
    else if hj : j ∈ S then
      0
    else if π ⟨j, hj⟩ = ⟨i, hi⟩ then
      if ε ⟨j, hj⟩ then -1 else 1
    else 0
  ⟨M, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply, M,
      Matrix.of_apply]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp [hi]
        · simp [hi, hij]
      · intro k _ hk
        by_cases hkS : k ∈ S <;> simp [hi, hkS, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · let k₀ : ι := (π ⟨i, hi⟩).1
      have hk₀ : k₀ ∉ S := (π ⟨i, hi⟩).2
      rw [Finset.sum_eq_single k₀]
      · by_cases hj : j ∈ S
        · have hij : i ≠ j := fun h => hi (h ▸ hj)
          simp [hk₀, hi, hj, hij]
        · by_cases hij : i = j
          · subst hij
            simp only [hk₀, hi, ↓reduceDIte, ↓reduceIte, k₀]
            cases ε ⟨i, hi⟩ <;> simp
          · have hne : π ⟨j, hj⟩ ≠ ⟨k₀, hk₀⟩ := fun h =>
              hij (congrArg Subtype.val (π.injective h)).symm
            simp [hk₀, hi, hj, hij, hne]
      · intro k _ hk
        by_cases hkS : k ∈ S
        · have hki : k ≠ i := fun h => hi (h ▸ hkS)
          simp [hkS, hki]
        · have hne : π ⟨i, hi⟩ ≠ ⟨k, hkS⟩ := fun h =>
            hk (congrArg Subtype.val h).symm
          simp [hkS, hi, hne]
      · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- A signed-permutation unitary fixes every basis index in `S` on the right. -/
theorem signedPermUnitary_apply_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (π : Equiv.Perm {y : ι // y ∉ S}) (ε : {y : ι // y ∉ S} → Bool)
    {i j : ι} (hj : j ∈ S) :
    (signedPermUnitary S π ε : Matrix ι ι ℂ) i j = if i = j then 1 else 0 := by
  simp only [signedPermUnitary, Matrix.of_apply]
  by_cases hi : i ∈ S
  · simp [hi]
  · have hne : i ≠ j := fun h => hi (h ▸ hj)
    simp [hi, hj, hne]

/-- The orthogonal projector onto the complement `Sᶜ` of `S`. -/
def complementProj {ι : Type*} [DecidableEq ι] (S : Finset ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => if i ∈ S then 0 else 1

private theorem card_filter_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    (Finset.univ.filter fun i : ι => i ∉ S).card = Fintype.card ι - S.card := by
  rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hmem : (Finset.univ.filter fun i : ι => i ∈ S) = S := by ext i; simp
  rw [hmem]

/-- Normalized complement projector `|Sᶜ|⁻¹ • P_{Sᶜ}` as a density state. -/
noncomputable def complementUniformState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (hS : S.card < Fintype.card ι) : DensityState ι where
  mat := ((Fintype.card ι - S.card : ℕ) : ℂ)⁻¹ • complementProj S
  isDensity := by
    have hpos : 0 < Fintype.card ι - S.card := Nat.sub_pos_of_lt hS
    have hpsd : (complementProj S).PosSemidef := by
      rw [complementProj, posSemidef_diagonal_iff]
      intro i
      split_ifs <;> simp
    refine ⟨?_, ?_⟩
    · have hsmul : ((Fintype.card ι - S.card : ℕ) : ℂ)⁻¹ • complementProj S =
          ((Fintype.card ι - S.card : ℕ) : ℝ)⁻¹ • complementProj S := by
        ext i j; simp [Complex.real_smul]
      rw [hsmul]
      exact hpsd.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
    · rw [trace_smul, complementProj, trace_diagonal]
      have hcard : (∑ i : ι, if i ∈ S then (0 : ℂ) else 1) =
          ((Fintype.card ι - S.card : ℕ) : ℂ) := by
        calc ∑ i : ι, (if i ∈ S then (0 : ℂ) else 1)
            = ∑ _i ∈ Finset.univ.filter (fun i : ι => i ∉ S), (1 : ℂ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [h]
          _ = ((Fintype.card ι - S.card : ℕ) : ℂ) := by simp [card_filter_not_mem]
      rw [hcard, smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]

/-- Exact trace distance between `complementUniformState S` and `maxMixed ι` is `|S| / |ι|`. -/
theorem traceDistance_complementUniformState_maxMixed {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (S : Finset ι) (hS : S.card < Fintype.card ι) :
    (complementUniformState S hS).dist (maxMixed ι) =
      (S.card : ℝ) / (Fintype.card ι : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hM : (0 : ℝ) < (Fintype.card ι - S.card : ℕ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS)
  have hM_eq : ((Fintype.card ι - S.card : ℕ) : ℝ) = (Fintype.card ι : ℝ) - (S.card : ℝ) :=
    Nat.cast_sub hS.le
  let d : ι → ℝ := fun i =>
    if i ∈ S then -(1 / (Fintype.card ι : ℝ))
    else 1 / ((Fintype.card ι - S.card : ℕ) : ℝ) - 1 / (Fintype.card ι : ℝ)
  have hdiff : (complementUniformState S hS).mat - (maxMixed ι).mat =
      Matrix.diagonal (fun i => (d i : ℂ)) := by
    ext i j
    simp only [complementUniformState, complementProj, maxMixed_mat, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, d]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ S <;> simp [hi]
    · simp [hij]
  have hnorm : (Matrix.diagonal (fun i => (d i : ℂ))).traceNorm = ∑ i : ι, |d i| := by
    have hspec : (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ *
        (Matrix.diagonal (fun i => (d i : ℂ))) =
        Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal]
      congr 1; funext i
      simp [sq]
    have hsqrt : CFC.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)))ᴴ *
        (Matrix.diagonal (fun i => (d i : ℂ)))) =
        Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) := by
      rw [hspec]
      refine CFC.sqrt_unique ?_ ?_
      · rw [diagonal_mul_diagonal]
        congr 1; funext i
        norm_cast; rw [← sq, sq_abs]
      · rw [Matrix.nonneg_iff_posSemidef, posSemidef_diagonal_iff]
        intro i; simp
    unfold Matrix.traceNorm
    rw [hsqrt, trace_diagonal, Complex.re_sum]
    simp
  have hpos_d : ∀ i, i ∉ S → 0 ≤ d i := by
    intro i hi
    simp only [d, hi, ↓reduceIte, sub_nonneg]
    exact one_div_le_one_div_of_le hM (by linarith [show (0 : ℝ) ≤ S.card from Nat.cast_nonneg _])
  have hsum_abs : ∑ i : ι, |d i| = 2 * ((S.card : ℝ) / (Fintype.card ι : ℝ)) := by
    have hterm : ∀ i : ι, |d i| =
        if i ∈ S then 1 / (Fintype.card ι : ℝ)
        else 1 / ((Fintype.card ι - S.card : ℕ) : ℝ) - 1 / (Fintype.card ι : ℝ) := by
      intro i
      by_cases hi : i ∈ S
      · simp only [d, hi, ↓reduceIte, abs_neg, abs_of_pos (one_div_pos.mpr hN)]
      · simp only [d, hi, ↓reduceIte]
        exact abs_of_nonneg (by simpa [d, hi] using hpos_d i hi)
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : (Finset.univ.filter fun i : ι => i ∈ S).card = S.card := by simp
    rw [hc1, card_filter_not_mem]
    have hNe : (Fintype.card ι : ℝ) ≠ 0 := hN.ne'
    have hMe : ((Fintype.card ι - S.card : ℕ) : ℝ) ≠ 0 := hM.ne'
    rw [hM_eq] at hMe ⊢
    field_simp [hNe, hMe]
    ring
  rw [DensityState.dist_eq, traceDistance, hdiff, hnorm, hsum_abs]
  ring

/-- Averaging `densityConj (signedPermUnitary S π ε)` over all `(π, ε)` maps any basis state
`|x⟩⟨x|` with `x ∉ S` to `complementUniformState S`. -/
theorem avg_signedPermUnitary_basisState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (hS : S.card < Fintype.card ι) {x : ι} (hx : x ∉ S) :
    (uniformMixState (α := Equiv.Perm {y : ι // y ∉ S} × ({y : ι // y ∉ S} → Bool))
      fun p => (CPTPChannel.ofUnitary (signedPermUnitary S p.1 p.2)).applyState
        (basisState x)).mat = (complementUniformState S hS).mat := by
  let T := {y : ι // y ∉ S}
  have hTcard : Fintype.card T = Fintype.card ι - S.card := by
    simp [T, Fintype.card_subtype_compl]
  have hTpos : 0 < Fintype.card T := hTcard ▸ Nat.sub_pos_of_lt hS
  have : Nonempty T := Fintype.card_pos_iff.mp hTpos
  ext i j
  simp only [uniformMixState_mat,
    CPTPChannel.ofUnitary_applyState_mat, basisState_mat, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul]
  have hmat_entry : ∀ p : Equiv.Perm T × (T → Bool),
      ((signedPermUnitary S p.1 p.2 : Matrix ι ι ℂ) * pureState (ket x) *
        (signedPermUnitary S p.1 p.2 : Matrix ι ι ℂ)ᴴ) i j =
      (signedPermUnitary S p.1 p.2 : Matrix ι ι ℂ) i x *
        star ((signedPermUnitary S p.1 p.2 : Matrix ι ι ℂ) j x) := by
    intro p
    simp only [Matrix.mul_apply, pureState_apply, ket_apply, conjTranspose_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hmat_entry]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  by_cases hi : i ∈ S
  · have hzero : ∀ π : Equiv.Perm T, ∀ ε : T → Bool,
        (signedPermUnitary S π ε : Matrix ι ι ℂ) i x = 0 := by
      intro π ε
      have hne : i ≠ x := fun h => hx (h ▸ hi)
      simp [signedPermUnitary, hi, hne]
    simp only [hzero, zero_mul, Finset.sum_const_zero, mul_zero,
      complementUniformState, complementProj, Matrix.smul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [hij]
  · by_cases hj : j ∈ S
    · have hzero : ∀ π : Equiv.Perm T, ∀ ε : T → Bool,
          (signedPermUnitary S π ε : Matrix ι ι ℂ) j x = 0 := by
        intro π ε
        have hne : j ≠ x := fun h => hx (h ▸ hj)
        simp [signedPermUnitary, hj, hne]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [hzero, complementUniformState, complementProj, hij]
    · by_cases hij : i = j
      · subst hij
        have hval : ∀ π : Equiv.Perm T, ∀ ε : T → Bool,
            (signedPermUnitary S π ε : Matrix ι ι ℂ) i x *
              star ((signedPermUnitary S π ε : Matrix ι ι ℂ) i x) =
            if π ⟨x, hx⟩ = ⟨i, hi⟩ then 1 else 0 := by
          intro π ε
          simp only [signedPermUnitary, hi, hx, ↓reduceDIte, Matrix.of_apply]
          by_cases h : π ⟨x, hx⟩ = ⟨i, hi⟩
          · simp only [h, ite_true]
            cases ε ⟨x, hx⟩ <;> simp
          · simp [h]
        simp_rw [hval]
        have hsum_eps : ∀ π : Equiv.Perm T,
            ∑ _ε : T → Bool, (if π ⟨x, hx⟩ = ⟨i, hi⟩ then (1 : ℂ) else 0) =
            (Fintype.card (T → Bool) : ℂ) * (if π ⟨x, hx⟩ = ⟨i, hi⟩ then 1 else 0) := fun π => by
          simp
        rw [Finset.sum_congr rfl fun π _ => hsum_eps π, ← Finset.mul_sum]
        have hperm_count : (∑ π : Equiv.Perm T, if π ⟨x, hx⟩ = ⟨i, hi⟩ then (1 : ℂ) else 0) *
            (Fintype.card T : ℂ) = (Fintype.card (Equiv.Perm T) : ℂ) := by
          have hbij : ∀ y : T,
              (∑ π : Equiv.Perm T, if π ⟨x, hx⟩ = y then (1 : ℂ) else 0) =
              (∑ π : Equiv.Perm T, if π ⟨x, hx⟩ = ⟨i, hi⟩ then (1 : ℂ) else 0) := by
            intro y
            let σ : Equiv.Perm T := Equiv.swap y ⟨i, hi⟩
            refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
            have heq : ((σ * π) ⟨x, hx⟩ = ⟨i, hi⟩) ↔ (π ⟨x, hx⟩ = y) := by
              constructor
              · intro h
                have := congrArg σ h
                simpa [σ, Equiv.Perm.mul_apply] using this
              · intro h
                simp [σ, Equiv.Perm.mul_apply, h]
            simp only [Equiv.coe_mulLeft]
            change (if π ⟨x, hx⟩ = y then (1 : ℂ) else 0) =
              if (σ * π) ⟨x, hx⟩ = ⟨i, hi⟩ then 1 else 0
            exact (if_congr heq rfl rfl).symm
          have htot : (∑ y : T, ∑ π : Equiv.Perm T, if π ⟨x, hx⟩ = y then (1 : ℂ) else 0) =
              (Fintype.card (Equiv.Perm T) : ℂ) := by
            rw [Finset.sum_comm]
            simp
          rw [← htot]
          calc (∑ π : Equiv.Perm T, if π ⟨x, hx⟩ = ⟨i, hi⟩ then (1 : ℂ) else 0) *
                  (Fintype.card T : ℂ)
              = ∑ _y : T, ∑ π : Equiv.Perm T, if π ⟨x, hx⟩ = ⟨i, hi⟩ then (1 : ℂ) else 0 := by
                simp [mul_comm]
            _ = ∑ y : T, ∑ π : Equiv.Perm T, if π ⟨x, hx⟩ = y then (1 : ℂ) else 0 :=
                Finset.sum_congr rfl fun y _ => (hbij y).symm
        simp only [complementUniformState, complementProj, Matrix.smul_apply,
          Matrix.diagonal_apply, hi, ↓reduceIte, smul_eq_mul, mul_one]
        have hcard_prod : ((Fintype.card (Equiv.Perm T × (T → Bool)) : ℝ) : ℂ) =
            (Fintype.card (Equiv.Perm T) : ℂ) * (Fintype.card (T → Bool) : ℂ) := by
          rw [Fintype.card_prod]; push_cast; rfl
        have hTne : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hTpos.ne'
        have hPne : (Fintype.card (Equiv.Perm T) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hEne : (Fintype.card (T → Bool) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hsum_val : (∑ π : Equiv.Perm T, if π ⟨x, hx⟩ = ⟨i, hi⟩ then (1 : ℂ) else 0) =
            (Fintype.card (Equiv.Perm T) : ℂ) / (Fintype.card T : ℂ) :=
          eq_div_of_mul_eq hTne hperm_count
        rw [Complex.ofReal_inv, hcard_prod, hsum_val, ← hTcard]
        field_simp [hTne, hPne, hEne]
      · have hzero : ∀ π : Equiv.Perm T, ∀ ε : T → Bool,
            (signedPermUnitary S π ε : Matrix ι ι ℂ) i x *
              star ((signedPermUnitary S π ε : Matrix ι ι ℂ) j x) = 0 := by
          intro π ε
          simp only [signedPermUnitary, hi, hj, hx, ↓reduceDIte, Matrix.of_apply]
          by_cases h1 : π ⟨x, hx⟩ = ⟨i, hi⟩
          · simp [h1, hij]
          · simp [h1]
        rw [Finset.sum_eq_zero (fun π _ => Finset.sum_eq_zero (fun ε _ => hzero π ε))]
        simp [complementUniformState, complementProj, hij]

/-- Averaging `densityConj (1 ⊗ U)` over all signed permutations `U` on `κ` maps any joint matrix
`M` to `partialTraceRight M ⊗ (I / |κ|)`. -/
theorem avg_signedPerm_onSecond {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ] (M : Matrix (ι × κ) (ι × κ) ℂ) :
    ((Fintype.card (Equiv.Perm {y : κ // y ∉ (∅ : Finset κ)} ×
        ({y : κ // y ∉ (∅ : Finset κ)} → Bool)) : ℂ)⁻¹) •
      ∑ p : Equiv.Perm {y : κ // y ∉ (∅ : Finset κ)} × ({y : κ // y ∉ (∅ : Finset κ)} → Bool),
        ((1 : Matrix ι ι ℂ) ⊗ₖ (signedPermUnitary ∅ p.1 p.2 : Matrix κ κ ℂ)) * M *
          ((1 : Matrix ι ι ℂ) ⊗ₖ (signedPermUnitary ∅ p.1 p.2 : Matrix κ κ ℂ))ᴴ =
      partialTraceRight M ⊗ₖ (maxMixed κ).mat := by
  let T := {y : κ // y ∉ (∅ : Finset κ)}
  let eT : κ ≃ T :=
    { toFun := fun k => ⟨k, by simp⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hTcard : Fintype.card T = Fintype.card κ := Fintype.card_congr eT.symm
  have hKne : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hTne : (Fintype.card T : ℂ) ≠ 0 := by rw [hTcard]; exact hKne
  have hPne : (Fintype.card (Equiv.Perm T) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hEne : (Fintype.card (T → Bool) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨i, k⟩ ⟨i', k'⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, kroneckerMap_apply,
    partialTraceRight_apply, maxMixed_mat, Matrix.one_apply]
  have hterm : ∀ π : Equiv.Perm T, ∀ ε : T → Bool,
      (((1 : Matrix ι ι ℂ) ⊗ₖ (signedPermUnitary ∅ π ε : Matrix κ κ ℂ)) * M *
        ((1 : Matrix ι ι ℂ) ⊗ₖ (signedPermUnitary ∅ π ε : Matrix κ κ ℂ))ᴴ) (i, k) (i', k') =
      (if ε (π.symm (eT k)) then (-1 : ℂ) else 1) *
        (if ε (π.symm (eT k')) then (-1 : ℂ) else 1) *
        M (i, (π.symm (eT k)).1) (i', (π.symm (eT k')).1) := by
    intro π ε
    simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hU : ∀ a b : κ, (signedPermUnitary ∅ π ε : Matrix κ κ ℂ) a b =
        if π (eT b) = eT a then (if ε (eT b) then -1 else 1) else 0 := by
      intro a b
      simp [signedPermUnitary, eT]
    simp_rw [hU]
    rw [Finset.sum_eq_single i']
    · simp only [ite_true, one_mul]
      rw [Finset.sum_eq_single (π.symm (eT k')).1]
      · have h1 : π (eT (π.symm (eT k')).1) = eT k' := by
          change π (π.symm (eT k')) = eT k'; simp
        simp only [h1, ite_true]
        rw [Finset.sum_eq_single i]
        · simp only [ite_true, one_mul]
          rw [Finset.sum_eq_single (π.symm (eT k)).1]
          · have h2 : π (eT (π.symm (eT k)).1) = eT k := by
              change π (π.symm (eT k)) = eT k; simp
            simp only [h2, ite_true]
            change (if ε (π.symm (eT k)) then (-1 : ℂ) else 1) *
                M (i, (π.symm (eT k)).1) (i', (π.symm (eT k')).1) *
                star (if ε (π.symm (eT k')) then (-1 : ℂ) else 1) = _
            cases ε (π.symm (eT k')) <;> cases ε (π.symm (eT k)) <;>
              simp only [↓reduceIte, Bool.false_eq_true, star_neg, star_one] <;> ring
          · intro b _ hb
            have hne : π (eT b) ≠ eT k := fun h => hb (by
              have := congrArg (fun t => (π.symm t).1) h
              simpa [eT] using this)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        have hne : π (eT b) ≠ eT k' := fun h => hb (by
          have := congrArg (fun t => (π.symm t).1) h
          simpa [eT] using this)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Fintype.sum_prod_type]
  simp_rw [hterm]
  by_cases hkk : k = k'
  · subst hkk
    have hsq : ∀ π : Equiv.Perm T, ∀ ε : T → Bool,
        (if ε (π.symm (eT k)) then (-1 : ℂ) else 1) *
          (if ε (π.symm (eT k)) then (-1 : ℂ) else 1) = 1 := fun π ε => by
      cases ε (π.symm (eT k)) <;> simp
    simp_rw [hsq, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hperm_sum : (∑ π : Equiv.Perm T, M (i, (π.symm (eT k)).1) (i', (π.symm (eT k)).1)) *
        (Fintype.card T : ℂ) =
        (Fintype.card (Equiv.Perm T) : ℂ) * ∑ b : κ, M (i, b) (i', b) := by
      have hshift : ∀ t : T,
          ∑ π : Equiv.Perm T, M (i, (π.symm t).1) (i', (π.symm t).1) =
          ∑ π : Equiv.Perm T, M (i, (π.symm (eT k)).1) (i', (π.symm (eT k)).1) := by
        intro t
        let σ : Equiv.Perm T := Equiv.swap (eT k) t
        refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
        have hinv : (σ * π).symm (eT k) = π.symm t := by
          simp [Equiv.Perm.mul_def, σ]
        simp [Equiv.coe_mulLeft, hinv]
      calc (∑ π : Equiv.Perm T, M (i, (π.symm (eT k)).1) (i', (π.symm (eT k)).1)) *
              (Fintype.card T : ℂ)
          = ∑ _t : T, ∑ π : Equiv.Perm T, M (i, (π.symm (eT k)).1) (i', (π.symm (eT k)).1) := by
            simp [mul_comm]
        _ = ∑ t : T, ∑ π : Equiv.Perm T, M (i, (π.symm t).1) (i', (π.symm t).1) :=
            Finset.sum_congr rfl fun t _ => (hshift t).symm
        _ = ∑ π : Equiv.Perm T, ∑ t : T, M (i, (π.symm t).1) (i', (π.symm t).1) :=
            Finset.sum_comm
        _ = ∑ π : Equiv.Perm T, ∑ b : κ, M (i, b) (i', b) := by
            refine Finset.sum_congr rfl fun π _ => ?_
            exact Fintype.sum_equiv (π.symm.trans eT.symm) _ _ fun _ => rfl
        _ = (Fintype.card (Equiv.Perm T) : ℂ) * ∑ b : κ, M (i, b) (i', b) := by
            simp
    have hval : ∑ π : Equiv.Perm T, M (i, (π.symm (eT k)).1) (i', (π.symm (eT k)).1) =
        ((Fintype.card (Equiv.Perm T) : ℂ) * ∑ b : κ, M (i, b) (i', b)) / (Fintype.card T : ℂ) :=
      eq_div_of_mul_eq hTne hperm_sum
    have hcard_prod : (Fintype.card (Equiv.Perm T × (T → Bool)) : ℂ) =
        (Fintype.card (Equiv.Perm T) : ℂ) * (Fintype.card (T → Bool) : ℂ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    change ((Fintype.card (Equiv.Perm T × (T → Bool)) : ℂ)⁻¹) *
        ((Fintype.card (T → Bool) : ℂ) *
          ∑ π : Equiv.Perm T, M (i, (π.symm (eT k)).1) (i', (π.symm (eT k)).1)) = _
    rw [hcard_prod, hval, hTcard]
    simp only [ite_true, mul_one]
    field_simp [hKne, hPne, hEne]
  · have hzero : ∀ π : Equiv.Perm T,
        ∑ ε : T → Bool, (if ε (π.symm (eT k)) then (-1 : ℂ) else 1) *
          (if ε (π.symm (eT k')) then (-1 : ℂ) else 1) *
          M (i, (π.symm (eT k)).1) (i', (π.symm (eT k')).1) = 0 := by
      intro π
      let a := π.symm (eT k)
      let b := π.symm (eT k')
      have hab : a ≠ b := fun h => hkk (eT.injective (π.symm.injective h))
      let flip : (T → Bool) ≃ (T → Bool) :=
        { toFun := fun ε t => if t = a then !ε t else ε t
          invFun := fun ε t => if t = a then !ε t else ε t
          left_inv := fun ε => funext fun t => by dsimp only; split_ifs <;> simp
          right_inv := fun ε => funext fun t => by dsimp only; split_ifs <;> simp }
      have hneg : ∑ ε : T → Bool, (if ε a then (-1 : ℂ) else 1) *
          (if ε b then (-1 : ℂ) else 1) =
          -(∑ ε : T → Bool, (if ε a then (-1 : ℂ) else 1) *
            (if ε b then (-1 : ℂ) else 1)) := by
        calc ∑ ε : T → Bool, (if ε a then (-1 : ℂ) else 1) * (if ε b then (-1 : ℂ) else 1)
            = ∑ ε : T → Bool, (if flip ε a then (-1 : ℂ) else 1) *
                (if flip ε b then (-1 : ℂ) else 1) :=
              (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
          _ = ∑ ε : T → Bool, -((if ε a then (-1 : ℂ) else 1) *
                (if ε b then (-1 : ℂ) else 1)) := by
              refine Finset.sum_congr rfl fun ε _ => ?_
              have hba : b ≠ a := hab.symm
              simp only [flip, Equiv.coe_fn_mk, ite_true, hba, ite_false]
              cases ε a <;> cases ε b <;> simp
          _ = -(∑ ε : T → Bool, (if ε a then (-1 : ℂ) else 1) *
                (if ε b then (-1 : ℂ) else 1)) := Finset.sum_neg_distrib _
      have h0 : ∑ ε : T → Bool, (if ε a then (-1 : ℂ) else 1) *
          (if ε b then (-1 : ℂ) else 1) = 0 := by
        have : (2 : ℂ) * ∑ ε : T → Bool, (if ε a then (-1 : ℂ) else 1) *
            (if ε b then (-1 : ℂ) else 1) = 0 := by
          linear_combination hneg
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      rw [← Finset.sum_mul, h0, zero_mul]
    rw [Finset.sum_eq_zero (fun π _ => hzero π)]
    simp [hkk]

/-! ### Normalized Haar Integration on `Matrix.unitaryGroup ι ℂ` -/

/-- Normalized Haar integral of a vector-valued function on `Matrix.unitaryGroup ι ℂ`. -/
noncomputable def haarIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : unitaryGroup ι ℂ → V) : V :=
  let _ : MeasurableSpace (unitaryGroup ι ℂ) := borel (unitaryGroup ι ℂ)
  have _ : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩
  ∫ U, f U ∂TauCeti.haarProb (unitaryGroup ι ℂ)

/-- Left translation invariance of `haarIntegral`. -/
theorem haarIntegral_mulLeft {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : unitaryGroup ι ℂ → V) (W : unitaryGroup ι ℂ) :
    haarIntegral (fun U => f (W * U)) = haarIntegral f := by
  let _ : MeasurableSpace (unitaryGroup ι ℂ) := borel (unitaryGroup ι ℂ)
  have _ : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩
  exact integral_mul_left_eq_self (μ := TauCeti.haarProb (unitaryGroup ι ℂ)) f W

/-- Right translation invariance of `haarIntegral`. -/
theorem haarIntegral_mulRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : unitaryGroup ι ℂ → V) (W : unitaryGroup ι ℂ) :
    haarIntegral (fun U => f (U * W)) = haarIntegral f := by
  let _ : MeasurableSpace (unitaryGroup ι ℂ) := borel (unitaryGroup ι ℂ)
  have _ : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩
  exact integral_mul_right_eq_self (μ := TauCeti.haarProb (unitaryGroup ι ℂ)) f W

/-- Haar integral of a constant function is that constant. -/
theorem haarIntegral_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (v : V) :
    haarIntegral (ι := ι) (fun _ => v) = v := by
  let _ : MeasurableSpace (unitaryGroup ι ℂ) := borel (unitaryGroup ι ℂ)
  have _ : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩
  simpa only [haarIntegral, TauCeti.haarAverage_apply, ContinuousMap.const_apply] using
    TauCeti.haarAverage_const (unitaryGroup ι ℂ) (𝕜 := ℝ) v

/-- Linearity of `haarIntegral` for continuous functions: `∫ (f + g) = ∫ f + ∫ g`. -/
theorem haarIntegral_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : unitaryGroup ι ℂ → V} (hf : Continuous f) (hg : Continuous g) :
    haarIntegral (fun U => f U + g U) = haarIntegral f + haarIntegral g := by
  let _ : MeasurableSpace (unitaryGroup ι ℂ) := borel (unitaryGroup ι ℂ)
  have _ : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩
  exact integral_add (TauCeti.integrable_continuousMap (unitaryGroup ι ℂ) ⟨f, hf⟩)
    (TauCeti.integrable_continuousMap (unitaryGroup ι ℂ) ⟨g, hg⟩)

/-- Linearity of `haarIntegral` for continuous functions: `∫ (f - g) = ∫ f - ∫ g`. -/
theorem haarIntegral_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : unitaryGroup ι ℂ → V} (hf : Continuous f) (hg : Continuous g) :
    haarIntegral (fun U => f U - g U) = haarIntegral f - haarIntegral g := by
  let _ : MeasurableSpace (unitaryGroup ι ℂ) := borel (unitaryGroup ι ℂ)
  have _ : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩
  exact integral_sub (TauCeti.integrable_continuousMap (unitaryGroup ι ℂ) ⟨f, hf⟩)
    (TauCeti.integrable_continuousMap (unitaryGroup ι ℂ) ⟨g, hg⟩)

/-- Scalar multiplication commutes with `haarIntegral` over `ℂ` (or `ℝ`). -/
theorem haarIntegral_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (f : unitaryGroup ι ℂ → ℂ) :
    haarIntegral (fun U => c * f U) = c * haarIntegral f := by
  let _ : MeasurableSpace (unitaryGroup ι ℂ) := borel (unitaryGroup ι ℂ)
  have _ : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩
  simpa only [haarIntegral, smul_eq_mul] using
    integral_smul (μ := TauCeti.haarProb (unitaryGroup ι ℂ)) c f

/-- Finite sums commute with `haarIntegral` for continuous functions. -/
theorem haarIntegral_finset_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Finset α) (f : α → unitaryGroup ι ℂ → V) (hf : ∀ a ∈ s, Continuous (f a)) :
    haarIntegral (fun U => ∑ a ∈ s, f a U) = ∑ a ∈ s, haarIntegral (f a) := by
  let _ : MeasurableSpace (unitaryGroup ι ℂ) := borel (unitaryGroup ι ℂ)
  have _ : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩
  exact integral_finsetSum s fun a ha =>
    TauCeti.integrable_continuousMap (unitaryGroup ι ℂ) ⟨f a, hf a ha⟩

/-- Norm bound for `haarIntegral` of a bounded function. -/
theorem norm_haarIntegral_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : unitaryGroup ι ℂ → V} {C : ℝ} (hC : ∀ U, ‖f U‖ ≤ C) :
    ‖haarIntegral f‖ ≤ C := by
  let _ : MeasurableSpace (unitaryGroup ι ℂ) := borel (unitaryGroup ι ℂ)
  have _ : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩
  simpa only [haarIntegral, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := TauCeti.haarProb (unitaryGroup ι ℂ))
      (Filter.Eventually.of_forall hC)

/-- Real part commutes with `haarIntegral` for continuous complex functions. -/
theorem haarIntegral_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : unitaryGroup ι ℂ → ℂ} (hf : Continuous f) :
    (haarIntegral f).re = haarIntegral (fun U => (f U).re) := by
  let _ : MeasurableSpace (unitaryGroup ι ℂ) := borel (unitaryGroup ι ℂ)
  have _ : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩
  exact (Complex.reCLM.integral_comp_comm
    (TauCeti.integrable_continuousMap (unitaryGroup ι ℂ) ⟨f, hf⟩)).symm

/-- Imaginary part commutes with `haarIntegral` for continuous complex functions. -/
theorem haarIntegral_im {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : unitaryGroup ι ℂ → ℂ} (hf : Continuous f) :
    (haarIntegral f).im = haarIntegral (fun U => (f U).im) := by
  let _ : MeasurableSpace (unitaryGroup ι ℂ) := borel (unitaryGroup ι ℂ)
  have _ : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩
  exact (Complex.imCLM.integral_comp_comm
    (TauCeti.integrable_continuousMap (unitaryGroup ι ℂ) ⟨f, hf⟩)).symm

/-- Nonnegativity of `haarIntegral` on pointwise nonnegative real functions. -/
theorem haarIntegral_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : unitaryGroup ι ℂ → ℝ} (hf : ∀ U, 0 ≤ f U) :
    0 ≤ haarIntegral f := by
  let _ : MeasurableSpace (unitaryGroup ι ℂ) := borel (unitaryGroup ι ℂ)
  have _ : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩
  exact integral_nonneg hf

/-- Entrywise normalized Haar integral of a matrix-valued function on `unitaryGroup ι ℂ`. -/
noncomputable def haarMatrixIntegral {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (f : unitaryGroup ι ℂ → Matrix α β ℂ) : Matrix α β ℂ :=
  Matrix.of fun a b => haarIntegral (fun U => f U a b)

/-- Haar average of a continuous family of density states on `α`. -/
noncomputable def haarAvgState {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α]
    (ρ : unitaryGroup ι ℂ → DensityState α)
    (hρ : ∀ a b, Continuous (fun U => (ρ U).mat a b)) : DensityState α where
  mat := haarMatrixIntegral fun U => (ρ U).mat
  isDensity := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext a b
        simp only [conjTranspose_apply, haarMatrixIntegral, Matrix.of_apply, Complex.star_def]
        have hH : ∀ U, (ρ U).mat b a = star ((ρ U).mat a b) := fun U => by
          simpa [conjTranspose_apply] using
            (congrFun (congrFun (ρ U).posSemidef.isHermitian b) a).symm
        apply Complex.ext
        · simp only [Complex.conj_re, haarIntegral_re (hρ b a), haarIntegral_re (hρ a b)]
          congr 1; funext U; rw [hH U]; simp
        · simp only [Complex.conj_im, haarIntegral_im (hρ b a), haarIntegral_im (hρ a b)]
          have hneg : haarIntegral (fun U => -((ρ U).mat b a).im) =
              -haarIntegral (fun U => ((ρ U).mat b a).im) := by
            have h0 := haarIntegral_add (f := fun U => -((ρ U).mat b a).im)
              (g := fun U => ((ρ U).mat b a).im)
              ((Complex.continuous_im.comp (hρ b a)).neg)
              (Complex.continuous_im.comp (hρ b a))
            have hz : (fun U => -((ρ U).mat b a).im + ((ρ U).mat b a).im) = fun _ => 0 := by
              funext U; ring
            rw [hz, haarIntegral_const] at h0
            linarith
          rw [← hneg]
          congr 1; funext U
          have him : ((ρ U).mat b a).im = -((ρ U).mat a b).im := by
            have := congrArg Complex.im (hH U)
            simpa using this
          linarith
      · have hgo_sum : ∀ (s : Finset α) (f : α → unitaryGroup ι ℂ → ℂ),
            (∀ a ∈ s, Continuous (f a)) → Continuous (fun U => ∑ a ∈ s, f a U) := by
          intro s f hf; classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            have h1 : (fun U => ∑ y ∈ insert a s, f y U) = fun U => f a U + ∑ y ∈ s, f y U := by
              funext U; exact Finset.sum_insert ha
            rw [h1]
            exact (hf a (Finset.mem_insert_self a s)).add
              (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
        have hc : ∀ a b, Continuous (fun U => star (x a) * ((ρ U).mat a b * x b)) := fun a b =>
          continuous_const.mul ((hρ a b).mul continuous_const)
        have hsum_c : ∀ a, Continuous (fun U => ∑ b, star (x a) * ((ρ U).mat a b * x b)) :=
          fun a => hgo_sum Finset.univ (fun b U => star (x a) * ((ρ U).mat a b * x b))
            (fun b _ => hc a b)
        have hrew : (fun U => ∑ a, star (x a) * ∑ b, (ρ U).mat a b * x b) =
            fun U => ∑ a, ∑ b, star (x a) * ((ρ U).mat a b * x b) := by
          funext U; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        have hquad : star x ⬝ᵥ (haarMatrixIntegral fun U => (ρ U).mat) *ᵥ x =
            haarIntegral (fun U => star x ⬝ᵥ (ρ U).mat *ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, haarMatrixIntegral, Matrix.of_apply]
          rw [hrew, haarIntegral_finset_sum Finset.univ _ (fun a _ => hsum_c a)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [haarIntegral_finset_sum Finset.univ _ (fun b _ => hc a b), Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [haarIntegral_smul,
            show (fun U => (ρ U).mat a b * x b) = fun U => x b * (ρ U).mat a b from
              funext fun U => mul_comm _ _,
            haarIntegral_smul]
          ring
        have hq_cont : Continuous (fun U => star x ⬝ᵥ (ρ U).mat *ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          rw [hrew]
          exact hgo_sum Finset.univ (fun a U => ∑ b, star (x a) * ((ρ U).mat a b * x b))
            (fun a _ => hsum_c a)
        rw [hquad, Complex.le_def]
        refine ⟨?_, ?_⟩
        · rw [Complex.zero_re, haarIntegral_re hq_cont]
          exact haarIntegral_nonneg fun U =>
            (Complex.le_def.mp
              ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (ρ U).posSemidef).2 x)).1
        · rw [Complex.zero_im, haarIntegral_im hq_cont]
          have hz : (fun U => (star x ⬝ᵥ (ρ U).mat *ᵥ x).im) = fun _ => 0 := by
            funext U
            exact (Complex.le_def.mp
              ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (ρ U).posSemidef).2 x)).2.symm
          rw [hz, haarIntegral_const]
    · simp only [Matrix.trace, Matrix.diag_apply, haarMatrixIntegral, Matrix.of_apply]
      rw [← haarIntegral_finset_sum Finset.univ (fun a U => (ρ U).mat a a) (fun a _ => hρ a a)]
      have h1 : (fun U => ∑ a : α, (ρ U).mat a a) = fun _ => (1 : ℂ) := by
        funext U; exact (ρ U).trace_eq_one
      rw [h1, haarIntegral_const]

/-- Matrix entries of `haarAvgState`. -/
theorem haarAvgState_mat {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α]
    (ρ : unitaryGroup ι ℂ → DensityState α)
    (hρ : ∀ a b, Continuous (fun U => (ρ U).mat a b)) :
    (haarAvgState ρ hρ).mat = haarMatrixIntegral fun U => (ρ U).mat := by
  rfl

@[simp]
theorem haarMatrixIntegral_apply {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (f : unitaryGroup ι ℂ → Matrix α β ℂ) (a : α) (b : β) :
    haarMatrixIntegral f a b = haarIntegral (fun U => f U a b) := by
  rfl

/-- Left translation invariance of `haarMatrixIntegral`. -/
theorem haarMatrixIntegral_mulLeft {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (f : unitaryGroup ι ℂ → Matrix α β ℂ) (W : unitaryGroup ι ℂ) :
    haarMatrixIntegral (fun U => f (W * U)) = haarMatrixIntegral f := by
  ext a b
  exact haarIntegral_mulLeft (fun U => f U a b) W

/-- Right translation invariance of `haarMatrixIntegral`. -/
theorem haarMatrixIntegral_mulRight {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (f : unitaryGroup ι ℂ → Matrix α β ℂ) (W : unitaryGroup ι ℂ) :
    haarMatrixIntegral (fun U => f (U * W)) = haarMatrixIntegral f := by
  ext a b
  exact haarIntegral_mulRight (fun U => f U a b) W

/-- Haar matrix integral of a constant matrix is that matrix. -/
theorem haarMatrixIntegral_const {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix α β ℂ) :
    haarMatrixIntegral (ι := ι) (fun _ => M) = M := by
  ext a b
  exact haarIntegral_const (M a b)

/-- Entrywise continuous matrix maps commute with left/right multiplication under Haar average. -/
theorem haarMatrixIntegral_mul_left {ι α β γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (A : Matrix α β ℂ) {f : unitaryGroup ι ℂ → Matrix β γ ℂ}
    (hf : ∀ b c, Continuous (fun U => f U b c)) :
    haarMatrixIntegral (fun U => A * f U) = A * haarMatrixIntegral f := by
  ext a c
  simp only [haarMatrixIntegral_apply, Matrix.mul_apply]
  rw [haarIntegral_finset_sum Finset.univ (fun b U => A a b * f U b c)
    (fun b _ => continuous_const.mul (hf b c))]
  refine Finset.sum_congr rfl fun b _ => haarIntegral_smul (A a b) (fun U => f U b c)

/-- Right multiplication commutes with `haarMatrixIntegral`. -/
theorem haarMatrixIntegral_mul_right {ι α β γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    {f : unitaryGroup ι ℂ → Matrix α β ℂ} (B : Matrix β γ ℂ)
    (hf : ∀ a b, Continuous (fun U => f U a b)) :
    haarMatrixIntegral (fun U => f U * B) = haarMatrixIntegral f * B := by
  ext a c
  simp only [haarMatrixIntegral_apply, Matrix.mul_apply]
  rw [haarIntegral_finset_sum Finset.univ (fun b U => f U a b * B b c)
    (fun b _ => (hf a b).mul continuous_const)]
  refine Finset.sum_congr rfl fun b _ => by
    simpa only [mul_comm] using haarIntegral_smul (B b c) (fun U => f U a b)

/-- Partial trace over the right system commutes with `haarMatrixIntegral`. -/
theorem haarMatrixIntegral_partialTraceRight {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] {f : unitaryGroup ι ℂ → Matrix (α × β) (α × β) ℂ}
    (hf : ∀ p q, Continuous (fun U => f U p q)) :
    haarMatrixIntegral (fun U => partialTraceRight (f U)) =
      partialTraceRight (haarMatrixIntegral f) := by
  ext a a'
  simp only [haarMatrixIntegral_apply, partialTraceRight_apply]
  exact haarIntegral_finset_sum Finset.univ (fun b U => f U (a, b) (a', b))
    (fun b _ => hf (a, b) (a', b))

/-- Exact `t = 1` random purification channel identity:
`𝔼_{U ~ Haar(κ)} [(I_ι ⊗ U) ρ (I_ι ⊗ U†)] = Tr_κ(ρ) ⊗ (I / |κ|)`. -/
theorem haarMatrixIntegral_onSecond_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    haarMatrixIntegral (fun U : unitaryGroup κ ℂ =>
      ((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ)) * ρ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ))ᴴ) =
      partialTraceRight ρ ⊗ₖ (maxMixed κ).mat := by
  let f : unitaryGroup κ ℂ → Matrix (ι × κ) (ι × κ) ℂ := fun U =>
    ((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ)) * ρ *
      ((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ))ᴴ
  have hf_cont : ∀ p q, Continuous (fun U : unitaryGroup κ ℂ => f U p q) := by
    have hU : Continuous (fun U : unitaryGroup κ ℂ => (U : Matrix κ κ ℂ)) := continuous_subtype_val
    have hK : Continuous (fun U : unitaryGroup κ ℂ =>
        (1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ)) := by
      refine continuous_pi fun p => continuous_pi fun q => ?_
      simp only [kroneckerMap_apply]
      exact continuous_const.mul ((continuous_apply q.2).comp ((continuous_apply p.2).comp hU))
    have hF : Continuous f :=
      (hK.matrix_mul continuous_const).matrix_mul hK.matrix_conjTranspose
    intro p q
    exact (continuous_apply q).comp ((continuous_apply p).comp hF)
  let M : Matrix (ι × κ) (ι × κ) ℂ := haarMatrixIntegral f
  have hinv : ∀ W : unitaryGroup κ ℂ,
      ((1 : Matrix ι ι ℂ) ⊗ₖ (W : Matrix κ κ ℂ)) * M *
        ((1 : Matrix ι ι ℂ) ⊗ₖ (W : Matrix κ κ ℂ))ᴴ = M := by
    intro W
    have hmul_cont : ∀ p q, Continuous (fun U : unitaryGroup κ ℂ =>
        (((1 : Matrix ι ι ℂ) ⊗ₖ (W : Matrix κ κ ℂ)) * f U) p q) := by
      intro p q
      simp only [Matrix.mul_apply]
      have hsum : ∀ s : Finset (ι × κ),
          Continuous (fun U : unitaryGroup κ ℂ =>
            ∑ r ∈ s, ((1 : Matrix ι ι ℂ) ⊗ₖ (W : Matrix κ κ ℂ)) p r * f U r q) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous fun _ : unitaryGroup κ ℂ => (0 : ℂ))
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_const.mul (hf_cont a q)).add ih
      exact hsum Finset.univ
    rw [← haarMatrixIntegral_mul_left _ hf_cont,
      ← haarMatrixIntegral_mul_right _ hmul_cont]
    have hcomp : (fun U => ((1 : Matrix ι ι ℂ) ⊗ₖ (W : Matrix κ κ ℂ)) * f U *
        ((1 : Matrix ι ι ℂ) ⊗ₖ (W : Matrix κ κ ℂ))ᴴ) = (fun U => f (W * U)) := by
      funext U
      have hWU : ((1 : Matrix ι ι ℂ) ⊗ₖ (W : Matrix κ κ ℂ)) *
          ((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ)) =
          (1 : Matrix ι ι ℂ) ⊗ₖ ((W * U : unitaryGroup κ ℂ) : Matrix κ κ ℂ) := by
        rw [← mul_kronecker_mul, Matrix.one_mul, Submonoid.coe_mul]
      calc ((1 : Matrix ι ι ℂ) ⊗ₖ (W : Matrix κ κ ℂ)) * f U *
              ((1 : Matrix ι ι ℂ) ⊗ₖ (W : Matrix κ κ ℂ))ᴴ
          = (((1 : Matrix ι ι ℂ) ⊗ₖ (W : Matrix κ κ ℂ)) *
              ((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ))) * ρ *
              (((1 : Matrix ι ι ℂ) ⊗ₖ (W : Matrix κ κ ℂ)) *
                ((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ)))ᴴ := by
            simp only [f, conjTranspose_mul, Matrix.mul_assoc]
        _ = f (W * U) := by rw [hWU]
    rw [hcomp]
    exact haarMatrixIntegral_mulLeft f W
  have hM_eq : M = partialTraceRight M ⊗ₖ (maxMixed κ).mat := by
    let P := Equiv.Perm {y : κ // y ∉ (∅ : Finset κ)} × ({y : κ // y ∉ (∅ : Finset κ)} → Bool)
    have hPne : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc M = ((Fintype.card P : ℂ)⁻¹) • ((Fintype.card P : ℂ) • M) := by
            rw [smul_smul, inv_mul_cancel₀ hPne, one_smul]
      _ = ((Fintype.card P : ℂ)⁻¹) • ∑ _p : P, M := by
            congr 1; rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      _ = ((Fintype.card P : ℂ)⁻¹) • ∑ p : P,
            ((1 : Matrix ι ι ℂ) ⊗ₖ (signedPermUnitary ∅ p.1 p.2 : Matrix κ κ ℂ)) * M *
              ((1 : Matrix ι ι ℂ) ⊗ₖ (signedPermUnitary ∅ p.1 p.2 : Matrix κ κ ℂ))ᴴ := by
            congr 1; refine Finset.sum_congr rfl fun p _ => (hinv _).symm
      _ = partialTraceRight M ⊗ₖ (maxMixed κ).mat := avg_signedPerm_onSecond M
  have htr : partialTraceRight M = partialTraceRight ρ := by
    rw [← haarMatrixIntegral_partialTraceRight hf_cont]
    have hconst : (fun U => partialTraceRight (f U)) = fun _ => partialTraceRight ρ := by
      funext U
      have hU : (U : Matrix κ κ ℂ)ᴴ * (U : Matrix κ κ ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.2
      simpa only [f, Finset.sum_singleton] using
        partialTraceRight_kraus {()} (fun _ => (U : Matrix κ κ ℂ))
          (by simpa using hU) ρ
    rw [hconst, haarMatrixIntegral_const]
  change M = partialTraceRight ρ ⊗ₖ (maxMixed κ).mat
  rw [hM_eq, htr]

end Papers.arxiv_2605_27647
