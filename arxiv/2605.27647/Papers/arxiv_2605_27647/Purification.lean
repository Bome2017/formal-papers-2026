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

public import Papers.arxiv_2605_27647.PRUScheme
public import Papers.arxiv_2605_27647.HaarTwirl
public import Papers.arxiv_2605_27647.QuantumPurify
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random Purification Channel (Theorem 4.1) and Identical-Copy Construction (Construction 3)

This module formalizes the first half of Section 4 of Bartusek and Goldin (`main.tex` L660–710):

* **Theorem 4.1 (`RandomPurificationChannelExists`, `thm:purechannel`, `main.tex` L664–668)**:
  the cited random purification channel theorem of Tang and Wright / Girardi et al., stated as an
  explicit `Prop` hypothesis over all `t, nA, nB, k` (with uniform polynomial cost bound
  `C * (t + nA + nB + k + 1) ^ d` and trace-distance accuracy `≤ 2^{-k}`).
* **Unconditional `t = 1` case (`randomPurificationChannel_one`)**: exact (`ε = 0`) proof of the
  `t = 1` random purification identity via `HaarTwirl.haarMatrixIntegral_onSecond_eq`.
* **Construction 3 (`identicalCopyScheme`, `main.tex` L685–710)**: purifying an arbitrary reusable
  uncloneable encryption scheme `S` via `QProg.purify (S.enc n)` and scrambling the purification
  register `B` with a pseudorandom unitary `U_k`, together with:
  - an explicit `PureEncPurification` witness (`identicalCopyPurification`) using a catalytic
    `|0^n⟩` key register uncomputed by Pauli-`X` gates (`identicalCopyScheme_isPure`),
  - unconditional perfect correctness (`identicalCopyScheme_isCorrect`), and
  - normal-form preservation (`identicalCopyScheme_isNormalForm`).

## Main definitions

* `reducedLeft`, `applyOnRightUnitary`, `haarPurifiedTensor`.
* `RandomPurificationChannelExists`: statement of Theorem 4.1 (`thm:purechannel`).
* `encPurif`, `envW`, `purePhi`: Stinespring purification of `S.enc n`.
* `identicalCopyScheme`: Construction 3 (`main.tex` L685–701).
* `identicalCopyPurification`: `PureEncPurification` witness for Construction 3.

## Main results

* `randomPurificationChannel_one`: exact `t = 1` random purification identity.
* `purePhi_eq_pureDensity`: `purePhi S n ek m` is a genuine normalized pure state.
* `reducedLeft_purePhi`: tracing out `envW S n` from `purePhi S n ek m` recovers
  `S.encState n ek m`.
* `identicalCopyScheme_isPure`: Construction 3 is pure (`IsPure`).
* `identicalCopyScheme_isCorrect`: Construction 3 preserves perfect correctness
  (`main.tex` L703–709).
* `identicalCopyScheme_isNormalForm`: Construction 3 preserves normal form (`main.tex` L680).

## References

* J. Bartusek and E. Goldin, *A Note on Boosting Uncloneable Encryption in Microcrypt*,
  arXiv:2605.27647, Section 4 (Theorem 4.1, Construction 3).
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

/-! ### Polarization Helper for Linear Maps on Density Matrices -/

/-- Two `ℂ`-linear maps out of `Matrix α α ℂ` that agree on all `DensityState α` matrices are
equal everywhere (by standard complex polarization of matrix units `E_{u, v}`). -/
private theorem linearMap_eq_of_applyState_eq {α β : Type} [Fintype α]
    [AddCommGroup β] [Module ℂ β]
    (L₁ L₂ : Matrix α α ℂ →ₗ[ℂ] β)
    (h : ∀ ρ : DensityState α, L₁ ρ.mat = L₂ ρ.mat) : L₁ = L₂ := by
  classical
  have hE : ∀ u v : α, L₁ (Matrix.single u v (1 : ℂ)) = L₂ (Matrix.single u v (1 : ℂ)) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      let ψ : EuclideanSpace ℂ α := WithLp.toLp 2 fun x => if x = u then (1 : ℂ) else 0
      have hψ : ‖ψ‖ = 1 := by
        have hsq : ‖ψ‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          rw [Finset.sum_eq_single u]
          · simp [ψ]
          · intro x _ hx; simp [ψ, hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hnn := norm_nonneg ψ
        nlinarith
      have hmat : (pureDensity ψ hψ).mat = Matrix.single u u (1 : ℂ) := by
        ext a b
        simp only [pureDensity_mat, pureState_apply, Matrix.single_apply, ψ]
        by_cases ha : a = u
        · rw [ha]
          by_cases hb : b = u
          · rw [hb]; simp
          · simp [hb, Ne.symm hb]
        · simp [ha, Ne.symm ha]
      rw [← hmat]
      exact h (pureDensity ψ hψ)
    · let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      have hc2 : c * (starRingEnd ℂ) c = (1 / 2 : ℂ) := by
        dsimp only [c]
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast; ring
      have hc_norm : ‖c‖ ^ 2 = 1 / 2 := by
        dsimp only [c]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
      let ψ₁ : EuclideanSpace ℂ α :=
        WithLp.toLp 2 fun x => if x = u then c else if x = v then c else 0
      let ψ₂ : EuclideanSpace ℂ α :=
        WithLp.toLp 2 fun x => if x = u then c else if x = v then Complex.I * c else 0
      let ψu : EuclideanSpace ℂ α := WithLp.toLp 2 fun x => if x = u then 1 else 0
      let ψv : EuclideanSpace ℂ α := WithLp.toLp 2 fun x => if x = v then 1 else 0
      have hnorm_pair : ∀ (z : ℂ), ‖z‖ = 1 →
          ‖(WithLp.toLp 2 (fun x : α => if x = u then c else if x = v then z * c else 0) :
            EuclideanSpace ℂ α)‖ = 1 := by
        intro z hz
        have hsq : ‖(WithLp.toLp 2 (fun x : α => if x = u then c else if x = v then z * c else 0) :
            EuclideanSpace ℂ α)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩)]
          have hrest : ∑ x ∈ (Finset.univ.erase u).erase v,
              ‖if x = u then c else if x = v then z * c else 0‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun x hx => by
              have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
              have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [hxu, hxv]
          simp only [↓reduceIte, Ne.symm huv, hrest, add_zero, norm_mul, hz, one_mul, hc_norm]
          norm_num
        have hnn := norm_nonneg (WithLp.toLp 2
          (fun x : α => if x = u then c else if x = v then z * c else 0) : EuclideanSpace ℂ α)
        nlinarith
      have hψ₁ : ‖ψ₁‖ = 1 := by
        simpa [ψ₁] using hnorm_pair 1 (by simp)
      have hψ₂ : ‖ψ₂‖ = 1 := hnorm_pair Complex.I (by simp)
      have hψu : ‖ψu‖ = 1 := by
        have hsq : ‖ψu‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single u]
          · simp [ψu]
          · intro x _ hx; simp [ψu, hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hnn := norm_nonneg ψu; nlinarith
      have hψv : ‖ψv‖ = 1 := by
        have hsq : ‖ψv‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single v]
          · simp [ψv]
          · intro x _ hx; simp [ψv, hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hnn := norm_nonneg ψv; nlinarith
      have hpol : Matrix.single u v (1 : ℂ) =
          (pureDensity ψ₁ hψ₁).mat + Complex.I • (pureDensity ψ₂ hψ₂).mat -
            (((1 : ℂ) + Complex.I) / 2) •
              ((pureDensity ψu hψu).mat + (pureDensity ψv hψv).mat) := by
        ext a b
        simp only [Matrix.single_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          pureDensity_mat, pureState_apply, smul_eq_mul, ψ₁, ψ₂, ψu, ψv]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        by_cases ha : a = u
        · rw [ha]
          by_cases hb : b = u
          · rw [hb]
            simp [huv, Ne.symm huv]
            linear_combination -(1 + Complex.I) * hc2
          · by_cases hbv : b = v
            · rw [hbv]
              simp [huv, Ne.symm huv]
              linear_combination -(1 - Complex.I * Complex.I) * hc2 + (1 / 2 : ℂ) * hI2
            · simp [hb, hbv, Ne.symm hbv]
        · by_cases hav : a = v
          · rw [hav]
            by_cases hb : b = u
            · rw [hb]
              simp [huv, Ne.symm huv]
              linear_combination -(c * (starRingEnd ℂ) c) * hI2
            · by_cases hbv : b = v
              · rw [hbv]
                simp [huv, Ne.symm huv]
                linear_combination
                  -(1 + Complex.I) * hc2 + Complex.I * (c * (starRingEnd ℂ) c) * hI2
              · simp [hb, hbv, Ne.symm hbv]
          · simp [ha, hav, Ne.symm ha]
      rw [hpol, map_sub, map_sub, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        map_add, map_add, h (pureDensity ψ₁ hψ₁), h (pureDensity ψ₂ hψ₂),
        h (pureDensity ψu hψu), h (pureDensity ψv hψv)]
  ext M
  have hM : M = ∑ u : α, ∑ v : α, M u v • Matrix.single u v (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro v _ hv; simp [hv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u _ hu; refine Finset.sum_eq_zero fun v _ => by simp [hu]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  conv_lhs => rw [hM]
  conv_rhs => rw [hM]
  simp only [map_sum, map_smul, hE]

/-! ### Theorem 4.1: Random Purification Channel and Exact `t = 1` Identity -/

/-- Reduced density state `σ_A = Tr_B(ρ_{AB})` on the left `nA` qubits. -/
noncomputable def reducedLeft (nA nB : ℕ) (ρ : QubitState (nA + nB)) : QubitState nA :=
  (QProg.traceRight nA nB).eval.applyState ρ

/-- Channel applying `I_A ⊗ U_B` on `nA + nB` qubits. -/
noncomputable def applyOnRightUnitary (nA nB : ℕ) (U : unitaryGroup (Fin nB → Bool) ℂ) :
    CPTPChannel (Fin (nA + nB) → Bool) (Fin (nA + nB) → Bool) :=
  (CPTPChannel.reindex (splitBitsEquiv nA nB).symm).comp
    ((CPTPChannel.onRight (Fin nA → Bool) (CPTPChannel.ofUnitary U)).comp
      (CPTPChannel.reindex (splitBitsEquiv nA nB)))

/-- `applyOnRightUnitary nA nB U` equals `CPTPChannel.ofUnitary (tensorUnitary 1 U)`. -/
theorem applyOnRightUnitary_eq_ofUnitary (nA nB : ℕ) (U : unitaryGroup (Fin nB → Bool) ℂ) :
    applyOnRightUnitary nA nB U =
      CPTPChannel.ofUnitary (tensorUnitary (1 : unitaryGroup (Fin nA → Bool) ℂ) U) := by
  rw [← tensor_ofUnitary, ofUnitary_one, CPTPChannel.tensor_id_left]
  rfl

/-- Matrix-entry continuity of `U ↦ ((applyOnRightUnitary nA nB U).applyState ρ).mat a b`. -/
theorem continuous_applyOnRightUnitary_mat (nA nB : ℕ) (ρ : QubitState (nA + nB))
    (a b : Fin (nA + nB) → Bool) :
    Continuous (fun U : unitaryGroup (Fin nB → Bool) ℂ =>
      ((applyOnRightUnitary nA nB U).applyState ρ).mat a b) := by
  have hsum : ∀ {α : Type} (s : Finset α) (f : α → unitaryGroup (Fin nB → Bool) ℂ → ℂ),
      (∀ x ∈ s, Continuous (f x)) → Continuous (fun U => ∑ x ∈ s, f x U) := by
    intro α s f hf; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert x s hx ih =>
      have h1 : (fun U => ∑ y ∈ insert x s, f y U) = fun U => f x U + ∑ y ∈ s, f y U := by
        funext U; exact Finset.sum_insert hx
      rw [h1]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
  have hvalU : Continuous (fun U : unitaryGroup (Fin nB → Bool) ℂ =>
      (U : Matrix (Fin nB → Bool) (Fin nB → Bool) ℂ)) := continuous_subtype_val
  have hU : ∀ r c : Fin nB → Bool,
      Continuous (fun U : unitaryGroup (Fin nB → Bool) ℂ => (U : Matrix _ _ ℂ) r c) :=
    fun r c => (continuous_apply c).comp ((continuous_apply r).comp hvalU)
  have hrew : (fun U : unitaryGroup (Fin nB → Bool) ℂ =>
      ((applyOnRightUnitary nA nB U).applyState ρ).mat a b) =
    fun U : unitaryGroup (Fin nB → Bool) ℂ => ∑ y : Fin nB → Bool,
      (∑ x : Fin nB → Bool, (U : Matrix _ _ ℂ) (splitBitsEquiv nA nB a).2 x *
        ρ.mat ((splitBitsEquiv nA nB).symm ((splitBitsEquiv nA nB a).1, x))
              ((splitBitsEquiv nA nB).symm ((splitBitsEquiv nA nB b).1, y))) *
        star ((U : Matrix _ _ ℂ) (splitBitsEquiv nA nB b).2 y) := by
    funext U
    simp only [applyOnRightUnitary, CPTPChannel.applyState_mat, CPTPChannel.comp_toLinearMap,
      LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.ofUnitary_toLinearMap, Equiv.symm_symm,
      Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  rw [hrew]
  refine hsum Finset.univ _ fun y _ => ?_
  refine (hsum Finset.univ _ fun x _ => (hU _ x).mul continuous_const).mul ?_
  exact continuous_star.comp (hU _ y)

/-- Matrix-entry continuity of
`U ↦ (tensorPowQubits t ((applyOnRightUnitary nA nB U).applyState ρ))` in `U`. -/
theorem continuous_tensorPow_applyOnRightUnitary_mat (t nA nB : ℕ) (ρ : QubitState (nA + nB))
    (a b : Fin (t * (nA + nB)) → Bool) :
    Continuous (fun U : unitaryGroup (Fin nB → Bool) ℂ =>
      (tensorPowQubits t ((applyOnRightUnitary nA nB U).applyState ρ)).mat a b) := by
  induction t with
  | zero =>
    have hconst : (fun U : unitaryGroup (Fin nB → Bool) ℂ =>
        (tensorPowQubits 0 ((applyOnRightUnitary nA nB U).applyState ρ)).mat a b) =
      fun _ => (reindexState (bitEquiv (finCongr (Nat.zero_mul (nA + nB)).symm))
        (zeroState 0)).mat a b := by
      funext U; rw [tensorPowQubits_zero]
    rw [hconst]; exact continuous_const
  | succ t ih =>
    have hstep : (fun U : unitaryGroup (Fin nB → Bool) ℂ =>
        (tensorPowQubits (t + 1) ((applyOnRightUnitary nA nB U).applyState ρ)).mat a b) =
      fun U =>
        (tensorPowQubits t ((applyOnRightUnitary nA nB U).applyState ρ)).mat
          (splitBitsEquiv (t * (nA + nB)) (nA + nB)
            ((bitEquiv (finCongr (Nat.succ_mul t (nA + nB)).symm)).symm a)).1
          (splitBitsEquiv (t * (nA + nB)) (nA + nB)
            ((bitEquiv (finCongr (Nat.succ_mul t (nA + nB)).symm)).symm b)).1 *
        ((applyOnRightUnitary nA nB U).applyState ρ).mat
          (splitBitsEquiv (t * (nA + nB)) (nA + nB)
            ((bitEquiv (finCongr (Nat.succ_mul t (nA + nB)).symm)).symm a)).2
          (splitBitsEquiv (t * (nA + nB)) (nA + nB)
            ((bitEquiv (finCongr (Nat.succ_mul t (nA + nB)).symm)).symm b)).2 := by
      funext U
      rw [tensorPowQubits_succ, reindexState_mat, submatrix_apply, joinState_mat,
        submatrix_apply, kroneckerMap_apply]
    rw [hstep]
    exact (ih _ _).mul (continuous_applyOnRightUnitary_mat nA nB ρ _ _)

/-- Haar-averaged `t`-copy random purification state
`𝔼_{U ~ Haar(2^{nB})} [((I_A ⊗ U_B) ρ (I_A ⊗ U_B†))^{⊗ t}]` (`main.tex` L666). -/
noncomputable def haarPurifiedTensor (t nA nB : ℕ) (ρ : QubitState (nA + nB)) :
    QubitState (t * (nA + nB)) :=
  haarAvgState
    (fun U : unitaryGroup (Fin nB → Bool) ℂ =>
      tensorPowQubits t ((applyOnRightUnitary nA nB U).applyState ρ))
    (continuous_tensorPow_applyOnRightUnitary_mat t nA nB ρ)

/-- Equation lemma for `haarPurifiedTensor`. -/
theorem haarPurifiedTensor_eq (t nA nB : ℕ) (ρ : QubitState (nA + nB)) :
    haarPurifiedTensor t nA nB ρ =
      haarAvgState
        (fun U : unitaryGroup (Fin nB → Bool) ℂ =>
          tensorPowQubits t ((applyOnRightUnitary nA nB U).applyState ρ))
        (continuous_tensorPow_applyOnRightUnitary_mat t nA nB ρ) := by
  rfl

/-- **Theorem 4.1 (`thm:purechannel`, `main.tex` L664–668)**: Existence of an efficient
`ε`-approximate random purification channel `Sim_t` (Tang–Wright / Girardi et al.), stated as a
uniform polynomial-cost `Prop` over `(t, nA, nB, k)` with error `2^{-k}`. Passed as an explicit
hypothesis (no new axiom introduced). -/
@[expose]
def RandomPurificationChannelExists : Prop :=
  ∃ (C d : ℕ), ∀ (t nA nB k : ℕ),
    ∃ Sim : QProg (t * nA) (t * (nA + nB)),
      Sim.cost ≤ C * (t + nA + nB + k + 1) ^ d ∧
      ∀ (ψ : EuclideanSpace ℂ (Fin (nA + nB) → Bool)) (hψ : ‖ψ‖ = 1),
        (Sim.eval.applyState (tensorPowQubits t (reducedLeft nA nB (pureDensity ψ hψ)))).dist
          (haarPurifiedTensor t nA nB (pureDensity ψ hψ)) ≤ (1 / 2 : ℝ) ^ k

/-- Exact `t = 1` random purification identity (unconditional, error `0`):
`𝔼_{U ~ Haar(2^{nB})} [(I_A ⊗ U_B) ρ (I_A ⊗ U_B†)] = Tr_B(ρ) ⊗ (I / 2^{nB})`. -/
theorem haarPurifiedOne_eq (nA nB : ℕ) (ρ : QubitState (nA + nB)) :
    haarAvgState
      (fun U : unitaryGroup (Fin nB → Bool) ℂ => (applyOnRightUnitary nA nB U).applyState ρ)
      (continuous_applyOnRightUnitary_mat nA nB ρ) =
    joinState (reducedLeft nA nB ρ) (maxMixedQubits nB) := by
  let ρSplit : Matrix ((Fin nA → Bool) × (Fin nB → Bool)) ((Fin nA → Bool) × (Fin nB → Bool)) ℂ :=
    ρ.mat.submatrix (splitBitsEquiv nA nB).symm (splitBitsEquiv nA nB).symm
  have htwirl := haarMatrixIntegral_onSecond_eq (ι := Fin nA → Bool) (κ := Fin nB → Bool) ρSplit
  apply DensityState.ext; ext a b
  rw [haarAvgState_mat, haarMatrixIntegral_apply]
  have hentry : ∀ U : unitaryGroup (Fin nB → Bool) ℂ,
      ((applyOnRightUnitary nA nB U).applyState ρ).mat a b =
      (((1 : Matrix (Fin nA → Bool) (Fin nA → Bool) ℂ) ⊗ₖ
          (U : Matrix (Fin nB → Bool) (Fin nB → Bool) ℂ)) *
        ρSplit *
        ((1 : Matrix (Fin nA → Bool) (Fin nA → Bool) ℂ) ⊗ₖ
          (U : Matrix (Fin nB → Bool) (Fin nB → Bool) ℂ))ᴴ)
        (splitBitsEquiv nA nB a) (splitBitsEquiv nA nB b) := by
    intro U
    simp only [applyOnRightUnitary, CPTPChannel.applyState_mat, CPTPChannel.comp_toLinearMap,
      LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.ofUnitary_toLinearMap, Equiv.symm_symm,
      Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, kroneckerMap_apply,
      Matrix.one_apply, ρSplit, submatrix_apply, Fintype.sum_prod_type]
    have hL : ∀ y : Fin nB → Bool,
        (∑ p₁ : Fin nA → Bool, ∑ p₂ : Fin nB → Bool,
          (if (splitBitsEquiv nA nB a).1 = p₁ then (1 : ℂ) else 0) *
            (U : Matrix _ _ ℂ) (splitBitsEquiv nA nB a).2 p₂ *
            ρ.mat ((splitBitsEquiv nA nB).symm (p₁, p₂))
                  ((splitBitsEquiv nA nB).symm ((splitBitsEquiv nA nB b).1, y))) =
        ∑ p₂ : Fin nB → Bool,
          (U : Matrix _ _ ℂ) (splitBitsEquiv nA nB a).2 p₂ *
            ρ.mat ((splitBitsEquiv nA nB).symm ((splitBitsEquiv nA nB a).1, p₂))
                  ((splitBitsEquiv nA nB).symm ((splitBitsEquiv nA nB b).1, y)) := by
      intro y
      rw [Finset.sum_eq_single (splitBitsEquiv nA nB a).1]
      · simp
      · intro p₁ _ hp₁; simp [Ne.symm hp₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    symm
    rw [Finset.sum_eq_single (splitBitsEquiv nA nB b).1]
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp only [↓reduceIte, one_mul, hL y]
    · intro q₁ _ hq₁
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [Ne.symm hq₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hentry]
  have hev := congrFun (congrFun htwirl (splitBitsEquiv nA nB a)) (splitBitsEquiv nA nB b)
  rw [haarMatrixIntegral_apply] at hev
  rw [hev]
  simp only [joinState_mat, submatrix_apply, kroneckerMap_apply, reducedLeft, QProg.eval_traceRight,
    CPTPChannel.comp_applyState, CPTPChannel.partialTraceRight_applyState_mat,
    CPTPChannel.reindex_applyState, reindexState_mat, ρSplit, maxMixed_mat, maxMixedQubits_mat]
  simp [Fintype.card_bool]

private theorem tensorPowQubits_one_eq {d : ℕ} (σ : QubitState d) :
    tensorPowQubits 1 σ = reindexState (bitEquiv (finCongr (Nat.one_mul d).symm)) σ := by
  apply DensityState.ext; ext u v
  rw [tensorPowQubits_succ, tensorPowQubits_zero, reindexState_mat, submatrix_apply,
    joinState_mat, submatrix_apply, kroneckerMap_apply, reindexState_mat, submatrix_apply,
    zeroState_eq, basisState_mat_apply, reindexState_mat, submatrix_apply]
  have h1 : ∀ z : Fin (1 * d) → Bool,
      (bitEquiv (finCongr (Nat.zero_mul d).symm)).symm
        (splitBitsEquiv (0 * d) d
          ((bitEquiv (finCongr (Nat.succ_mul 0 d).symm)).symm z)).1 = fun _ => false :=
    fun _ => Subsingleton.elim _ _
  have h2 : ∀ z : Fin (1 * d) → Bool,
      (splitBitsEquiv (0 * d) d ((bitEquiv (finCongr (Nat.succ_mul 0 d).symm)).symm z)).2 =
        (bitEquiv (finCongr (Nat.one_mul d).symm)).symm z := fun z => funext fun i => by
    simp only [splitBitsEquiv_snd, bitEquiv_symm_apply]
    exact congrArg z (Fin.ext (by simp))
  rw [h1 u, h1 v, h2 u, h2 v]; simp

/-- **Unconditional `t = 1` random purification channel**: preparing `maxMixedQubits nB` on `B`
implements `Sim_1` with exact error `0` and cost `≤ 3 * nA + 4 * nB + 1`. -/
theorem randomPurificationChannel_one (nA nB : ℕ) :
    let Sim₁ : QProg (1 * nA) (1 * (nA + nB)) :=
      ((QProg.reindex (finCongr (Nat.one_mul nA))).comp
        ((QProg.reindex (finCongr (Nat.add_zero nA).symm)).comp
          ((QProg.id nA).tensor (QProg.prepareMaxMixed nB)))).comp
        (QProg.reindex (finCongr (Nat.one_mul (nA + nB)).symm))
    Sim₁.cost ≤ 3 * nA + 4 * nB + 1 ∧
    ∀ ρ : QubitState (nA + nB),
      Sim₁.eval.applyState (tensorPowQubits 1 (reducedLeft nA nB ρ)) =
        haarPurifiedTensor 1 nA nB ρ := by
  intro Sim₁
  refine ⟨?_, fun ρ => ?_⟩
  · dsimp only [Sim₁]
    simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id,
      QProg.cost_prepareMaxMixed]
    omega
  · have h1_id : ∀ {d : ℕ} (σ : QubitState d),
        (QProg.reindex (finCongr (Nat.one_mul d))).eval.applyState (tensorPowQubits 1 σ) = σ := by
      intro d σ
      rw [tensorPowQubits_one_eq, QProg.eval_reindex, CPTPChannel.reindex_applyState]
      apply DensityState.ext; ext u v
      simp only [reindexState_mat, submatrix_apply]
      have hf : ∀ w : Fin d → Bool,
          (bitEquiv (finCongr (Nat.one_mul d).symm)).symm
            ((bitEquiv (finCongr (Nat.one_mul d))).symm w) = w := fun w => funext fun i => by
        simp only [bitEquiv_symm_apply]; exact congrArg w (Fin.ext (by simp))
      rw [hf u, hf v]
    have hadd0 : (QProg.reindex (finCongr (Nat.add_zero nA).symm)).eval.applyState
          (reducedLeft nA nB ρ) = joinState (reducedLeft nA nB ρ) (zeroState 0) := by
      apply DensityState.ext; ext u v
      simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
        submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
      have h1 : ∀ z : Fin (nA + 0) → Bool,
          (bitEquiv (finCongr (Nat.add_zero nA).symm)).symm z =
            (splitBitsEquiv nA 0 z).1 := fun z => funext fun i => by
        simp only [bitEquiv_symm_apply, splitBitsEquiv_fst]
        exact congrArg z (Fin.ext (by simp))
      have h2 : ∀ z : Fin (nA + 0) → Bool,
          (splitBitsEquiv nA 0 z).2 = fun _ => false := fun _ => Subsingleton.elim _ _
      rw [h1 u, h1 v, h2 u, h2 v]; simp
    dsimp only [Sim₁]
    simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
    rw [h1_id, hadd0, QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState,
      QProg.eval_prepareMaxMixed, QProg.eval_reindex, CPTPChannel.reindex_applyState,
      ← haarPurifiedOne_eq nA nB ρ]
    apply DensityState.ext; ext u v
    rw [reindexState_mat, submatrix_apply, haarPurifiedTensor, haarAvgState_mat,
      haarMatrixIntegral_apply, haarAvgState_mat, haarMatrixIntegral_apply]
    congr 1; funext U
    rw [tensorPowQubits_one_eq, reindexState_mat, submatrix_apply]

/-! ### Unitary Pauli-`X` Bit-Flip Program (`flipBitsProg`) -/

/-- Involutive bit-flip permutation `y ↦ y ⊕ x`. -/
@[expose]
def xorPerm {n : ℕ} (x : Fin n → Bool) : Equiv.Perm (Fin n → Bool) where
  toFun y i := y i ^^ x i
  invFun y i := y i ^^ x i
  left_inv y := funext fun i => by simp
  right_inv y := funext fun i => by simp

/-- Unitary `QProg` applying Pauli-`X` on every wire where `x i = true`. -/
noncomputable def flipBitsProg : {n : ℕ} → (Fin n → Bool) → QProg n n
  | 0, _ => QProg.id 0
  | n + 1, x =>
    (flipBitsProg (fun i : Fin n => x (Fin.castSucc i))).tensor
      (if x (Fin.last n) then QProg.singleGate StdGate.not 0 else QProg.id 1)

/-- Gate-cost upper bound for `flipBitsProg`: at most `n` elementary gates. -/
theorem cost_flipBitsProg_le {n : ℕ} (x : Fin n → Bool) : (flipBitsProg x).cost ≤ n := by
  induction n with
  | zero => simp [flipBitsProg]
  | succ n ih =>
    simp only [flipBitsProg, QProg.cost_tensor]
    have h1 := ih (fun i => x (Fin.castSucc i))
    cases x (Fin.last n) <;> simp <;> omega

/-- Exact unitary semantics of `flipBitsProg x`: implements `equivUnitary (xorPerm x)`. -/
theorem eval_flipBitsProg {n : ℕ} (x : Fin n → Bool) :
    (flipBitsProg x).eval = CPTPChannel.ofUnitary (equivUnitary (xorPerm x)) := by
  rw [ofUnitary_equivUnitary]
  induction n with
  | zero =>
    rw [flipBitsProg, QProg.eval_id]
    have heq : xorPerm x = Equiv.refl _ := by ext y i; exact Fin.elim0 i
    rw [heq, reindex_refl]
  | succ n ih =>
    have hlast : (if x (Fin.last n) then QProg.singleGate StdGate.not 0 else QProg.id 1).eval =
        CPTPChannel.reindex (xorPerm (fun _ : Fin 1 => x (Fin.last n))) := by
      cases hb : x (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, QProg.eval_id]
        have heq : xorPerm (fun _ : Fin 1 => false) = Equiv.refl _ := by
          ext y i; simp [xorPerm]
        rw [heq, reindex_refl]
      · simp only [↓reduceIte]
        let emb : Fin 1 ↪ Fin 1 := ⟨![0], fun i j _ => Subsingleton.elim i j⟩
        let σ : Equiv.Perm (Fin 1 → Bool) :=
          Function.Involutive.toPerm (fun u : Fin 1 → Bool => fun _ => !u 0)
            (fun u => by funext i; fin_cases i; simp)
        let g : PlacedGate 1 := ⟨1, Gate.ofPerm σ, emb⟩
        have hcol : ∀ z w : Fin 1 → Bool,
            (g.matrix : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) z w =
            if z = (fun i => !w i) then 1 else 0 := by
          intro z w
          rw [← PlacedGate.eval_ket_apply, PlacedGate.eval_ofPerm_ket σ emb w, ket_apply]
          have hy : (splitEquiv emb).symm (σ (w ∘ emb), (splitEquiv emb w).2) = fun i => !w i := by
            ext i
            have hi : i = 0 := Fin.ext (by omega); subst hi
            have h0 := splitEquiv_symm_apply_wire emb (σ (w ∘ emb)) (splitEquiv emb w).2 0
            have he0 : emb 0 = 0 := rfl
            rw [he0] at h0
            rw [h0]
            simp [σ, Function.Involutive.toPerm, he0]
          rw [hy]
        apply CPTPChannel.ext; ext M a b
        rw [QProg.eval_singleGate, StdGate.toGate_not, CPTPChannel.ofUnitary_toLinearMap,
          CPTPChannel.reindex_toLinearMap_apply]
        change (g.matrix.val * M * g.matrix.valᴴ) a b = _
        simp only [Matrix.mul_apply, conjTranspose_apply, hcol]
        have h1 : ∀ z : Fin 1 → Bool,
            (∑ w : Fin 1 → Bool, (if a = fun i => !w i then (1 : ℂ) else 0) * M w z) =
            M (fun i => !a i) z := by
          intro z
          rw [Finset.sum_eq_single (fun i => !a i)]
          · simp
          · intro w _ hne
            have hna : a ≠ fun i => !w i := fun h => hne (funext fun i => by
              have hi := congrFun h i; simp [hi])
            simp [hna]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h1]
        rw [Finset.sum_eq_single (fun i => !b i)]
        · have hx : ∀ u : Fin 1 → Bool,
              (xorPerm (fun _ : Fin 1 => true)).symm u = fun i => !u i := fun u =>
            funext fun i => by simp [xorPerm]
          rw [hx a, hx b]; simp
        · intro z _ hne
          have hnb : b ≠ fun i => !z i := fun h => hne (funext fun i => by
            have hi := congrFun h i; simp [hi])
          simp [hnb]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [flipBitsProg, QProg.eval_tensor, ih (fun i => x (Fin.castSucc i)), hlast]
    apply CPTPChannel.ext; ext M a b
    simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.tensor_eq,
      CPTPChannel.onLeft_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply,
      Equiv.symm_symm, Matrix.of_apply]
    have hsp : ∀ z : Fin (n + 1) → Bool,
        (splitBitsEquiv n 1).symm
          ((xorPerm (fun i => x (Fin.castSucc i))).symm (splitBitsEquiv n 1 z).1,
           (xorPerm (fun _ => x (Fin.last n))).symm (splitBitsEquiv n 1 z).2) =
        (xorPerm x).symm z := fun z => by
      ext i
      rw [splitBitsEquiv_symm_apply]
      by_cases hi : i.val < n
      · have hcast : i = Fin.castAdd 1 ⟨i.val, hi⟩ := Fin.ext rfl
        rw [hcast, appendBits_fst]
        simp only [xorPerm, Equiv.coe_fn_symm_mk, splitBitsEquiv_fst]
        rfl
      · have hlast' : i = Fin.natAdd n 0 := Fin.ext (by have := i.isLt; simp; omega)
        rw [hlast', appendBits_snd]
        simp only [xorPerm, Equiv.coe_fn_symm_mk, splitBitsEquiv_snd]
        have hfl : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext (by simp)
        rw [hfl]
    rw [hsp a, hsp b]

/-- Action of `flipBitsProg x` on a computational basis state `|y⟩`: produces `|y ⊕ x⟩`. -/
theorem eval_flipBitsProg_basisState {n : ℕ} (x y : Fin n → Bool) :
    (flipBitsProg x).eval.applyState (basisState y) = basisState (fun i => y i ^^ x i) := by
  rw [eval_flipBitsProg, ofUnitary_equivUnitary, CPTPChannel.reindex_applyState]
  apply DensityState.ext; ext a b
  simp only [reindexState_mat, submatrix_apply, basisState_mat_apply]
  have hiff : ∀ u : Fin n → Bool, (xorPerm x).symm u = y ↔ u = fun i => y i ^^ x i := fun u => by
    rw [Equiv.symm_apply_eq]
    dsimp only [xorPerm, Equiv.coe_fn_mk]
    rfl
  simp [hiff]

/-! ### Stinespring Purification of `S.enc` and Construction 3 (`identicalCopyScheme`) -/

/-- Constructive Stinespring purification of `S.enc n` via `QProg.purify`. -/
@[expose]
noncomputable def encPurif (S : QuantumEncScheme) (n : ℕ) : QProg.Purification (S.enc n) :=
  QProg.purify (S.enc n)

/-- Purification environment width `envW S n` (size of register `B` in `main.tex` L691). -/
noncomputable abbrev envW (S : QuantumEncScheme) (n : ℕ) : ℕ :=
  (encPurif S n).env

/-- Polynomial bound on `envW S`. -/
theorem polyEnvW (S : QuantumEncScheme) : PolynomiallyBounded (envW S) := by
  refine ((S.polyEk.add S.polyM).add S.polyEnc).mono_of_le fun n => ?_
  have hd := (encPurif S n).hdim
  have ha := (encPurif S n).anc_le
  dsimp only [envW]
  omega

/-- Polynomial bound on `(encPurif S n).anc`. -/
theorem polyPurifAnc (S : QuantumEncScheme) : PolynomiallyBounded (fun n => (encPurif S n).anc) :=
  S.polyEnc.mono_of_le fun n => (encPurif S n).anc_le

/-- Polynomial bound on `(encPurif S n).prog.cost`. -/
theorem polyPurifCost (S : QuantumEncScheme) :
    PolynomiallyBounded (fun n => (encPurif S n).prog.cost) := by
  have hS := (S.polyEk.add S.polyM).add S.polyEnc
  have hbd := (((PolynomiallyBounded.const 4).mul S.polyEnc).mul (hS.mul hS)).add S.polyEnc
  refine hbd.mono_of_le fun n => ?_
  have hc := (encPurif S n).cost_le
  calc (encPurif S n).prog.cost
      ≤ 4 * (S.enc n).cost * ((S.ℓ_ek n + S.ℓ_m n) + (S.enc n).cost) ^ 2 + (S.enc n).cost := hc
    _ = 4 * (S.enc n).cost *
          (((S.ℓ_ek n + S.ℓ_m n) + (S.enc n).cost) * ((S.ℓ_ek n + S.ℓ_m n) + (S.enc n).cost)) +
        (S.enc n).cost := by ring

/-- Purified encryption state `|φ_{ek, m}⟩⟨φ_{ek, m}|_{AB} = E^re |ek, m, 0^a⟩`
(`main.tex` L690–691). -/
noncomputable def purePhi (S : QuantumEncScheme) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) :
    QubitState (S.ℓ_ct n + envW S n) :=
  (encPurif S n).prog.eval.applyState
    (joinState (basisState (appendBits ek m)) (zeroState (encPurif S n).anc))

/-- Equation lemma for `purePhi`. -/
theorem purePhi_eq (S : QuantumEncScheme) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) :
    purePhi S n ek m =
      (encPurif S n).prog.eval.applyState
        (joinState (basisState (appendBits ek m)) (zeroState (encPurif S n).anc)) := by
  rfl

/-- `purePhi S n ek m` is a genuine normalized pure state `pureDensity ψ hψ`. -/
theorem purePhi_eq_pureDensity (S : QuantumEncScheme) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) :
    ∃ (ψ : EuclideanSpace ℂ (Fin (S.ℓ_ct n + envW S n) → Bool)) (hψ : ‖ψ‖ = 1),
      purePhi S n ek m = pureDensity ψ hψ := by
  dsimp only [envW]
  let P := encPurif S n
  let x₀ : Fin ((S.ℓ_ek n + S.ℓ_m n) + P.anc) → Bool :=
    appendBits (appendBits ek m) (fun _ => false)
  let ψ : EuclideanSpace ℂ (Fin (S.ℓ_ct n + P.env) → Bool) :=
    WithLp.toLp 2 fun z => (P.unitary : Matrix _ _ ℂ) ((bitEquiv (finCongr P.hdim)).symm z) x₀
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp P.unitary.2) x₀) x₀
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte] at hU
      have hre : ((∑ z : Fin (S.ℓ_ct n + P.env) → Bool, ‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum]
        have hterm : ∀ z : Fin (S.ℓ_ct n + P.env) → Bool,
            ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) =
            star ((P.unitary : Matrix _ _ ℂ) ((bitEquiv (finCongr P.hdim)).symm z) x₀) *
              (P.unitary : Matrix _ _ ℂ) ((bitEquiv (finCongr P.hdim)).symm z) x₀ := fun z => by
          dsimp only [ψ, WithLp.ofLp_toLp]
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [hterm]
        rw [Equiv.sum_comp (bitEquiv (finCongr P.hdim)).symm
          (fun y => star ((P.unitary : Matrix _ _ ℂ) y x₀) * (P.unitary : Matrix _ _ ℂ) y x₀)]
        exact hU
      exact Complex.ofReal_injective (by simpa using hre)
    have hnn : 0 ≤ ‖ψ‖ := norm_nonneg ψ
    nlinarith
  refine ⟨ψ, hψ, ?_⟩
  apply DensityState.ext; ext a b
  dsimp only [envW] at a b ⊢
  rw [purePhi, P.eval_prog, CPTPChannel.comp_applyState, CPTPChannel.reindex_applyState,
    reindexState_mat, submatrix_apply, zeroState_eq, joinState_basisState,
    CPTPChannel.ofUnitary_applyState_mat]
  erw [pureDensity_mat, pureState_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, basisState_mat_apply, ψ]
  rw [Finset.sum_eq_single x₀]
  · rw [Finset.sum_eq_single x₀]
    · simp only [x₀, and_self, ↓reduceIte, mul_one, P]
    · intro k _ hk
      rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hk), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    have hz : ∑ k, (P.unitary : Matrix _ _ ℂ) ((bitEquiv (finCongr P.hdim)).symm a) k *
        (if k = x₀ ∧ l = x₀ then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hl]
    rw [hz, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Tracing out register `B` (`envW S n`) from `purePhi S n ek m` recovers `S.encState n ek m`
(`main.tex` L692 & L706). -/
theorem reducedLeft_purePhi (S : QuantumEncScheme) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) :
    reducedLeft (S.ℓ_ct n) (envW S n) (purePhi S n ek m) = S.encState n ek m := by
  rw [reducedLeft, purePhi]
  dsimp only [envW]
  rw [QuantumEncScheme.encState_eq, ← (encPurif S n).eval_purify]
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_appendZero_applyState]

/-- Wire bijection routing `((A, B), K) ≃ (A, (K, B))`. -/
def idRouteToCtrl (a b k : ℕ) : Fin ((a + b) + k) ≃ Fin (a + (k + b)) :=
  let e1 := finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let e2 : (Fin a ⊕ Fin b) ⊕ Fin k ≃ Fin a ⊕ (Fin k ⊕ Fin b) :=
    { toFun
        | Sum.inl (Sum.inl x) => Sum.inl x
        | Sum.inl (Sum.inr y) => Sum.inr (Sum.inr y)
        | Sum.inr z => Sum.inr (Sum.inl z)
      invFun
        | Sum.inl x => Sum.inl (Sum.inl x)
        | Sum.inr (Sum.inl z) => Sum.inr z
        | Sum.inr (Sum.inr y) => Sum.inl (Sum.inr y)
      left_inv := fun w => by rcases w with (x | y) | z <;> rfl
      right_inv := fun w => by rcases w with x | (z | y) <;> rfl }
  let e3 := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  (e1.trans e2).trans e3

/-- Wire bijection routing `(m, ((ek, anc), k)) ≃ (((ek, m), anc), k)`. -/
def idPureInRoute (m ek anc k : ℕ) :
    Fin (m + ((ek + anc) + k)) ≃ Fin (((ek + m) + anc) + k) :=
  let e1 := finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
      (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))))
  let e2 : Fin m ⊕ ((Fin ek ⊕ Fin anc) ⊕ Fin k) ≃ ((Fin ek ⊕ Fin m) ⊕ Fin anc) ⊕ Fin k :=
    { toFun
        | Sum.inl x => Sum.inl (Sum.inl (Sum.inr x))
        | Sum.inr (Sum.inl (Sum.inl e)) => Sum.inl (Sum.inl (Sum.inl e))
        | Sum.inr (Sum.inl (Sum.inr a)) => Sum.inl (Sum.inr a)
        | Sum.inr (Sum.inr r) => Sum.inr r
      invFun
        | Sum.inl (Sum.inl (Sum.inl e)) => Sum.inr (Sum.inl (Sum.inl e))
        | Sum.inl (Sum.inl (Sum.inr x)) => Sum.inl x
        | Sum.inl (Sum.inr a) => Sum.inr (Sum.inl (Sum.inr a))
        | Sum.inr r => Sum.inr (Sum.inr r)
      left_inv := fun w => by rcases w with x | ((e | a) | r) <;> rfl
      right_inv := fun w => by rcases w with ((e | x) | a) | r <;> rfl }
  let e3 := (Equiv.sumCongr ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv
  (e1.trans e2).trans e3

/-- Controlled-PRU scrambling gadget acting on `((A, B), K) → ((A, B), K)`: applies
`I_A ⊗ U_k` to `(A, B)` controlled on `k` in register `K`. -/
noncomputable def scrambleOnBProg (a b n : ℕ) (U : PseudorandomUnitary) (hU : U.ℓ n = b) :
    QProg ((a + b) + n) ((a + b) + n) :=
  let castIn : QProg (n + b) (n + U.ℓ n) :=
    QProg.reindex (finCongr (by rw [hU] : n + b = n + U.ℓ n))
  let castOut : QProg (n + U.ℓ n) (n + b) :=
    QProg.reindex (finCongr (by rw [hU] : n + U.ℓ n = n + b))
  let ctrlOnB : QProg (n + b) (n + b) := (castIn.comp (U.applyProg n)).comp castOut
  ((QProg.reindex (idRouteToCtrl a b n)).comp ((QProg.id a).tensor ctrlOnB)).comp
    (QProg.reindex (idRouteToCtrl a b n).symm)

/-- Cost upper bound for `scrambleOnBProg`. -/
theorem cost_scrambleOnBProg_le (a b n : ℕ) (U : PseudorandomUnitary) (hU : U.ℓ n = b) :
    (scrambleOnBProg a b n U hU).cost ≤ 4 * a + 6 * b + 6 * n + (U.applyProg n).cost := by
  dsimp only [scrambleOnBProg]
  simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id]
  omega

/-- `scrambleOnBProg` is a unitary channel. -/
private theorem eval_scrambleOnBProg_unitary (a b n : ℕ) (U : PseudorandomUnitary)
    (hU : U.ℓ n = b) :
    ∃ W : unitaryGroup (Fin ((a + b) + n) → Bool) ℂ,
      (scrambleOnBProg a b n U hU).eval = CPTPChannel.ofUnitary W := by
  let castU : unitaryGroup (Fin (n + b) → Bool) ℂ :=
    reindexUnitary (by rw [hU] : n + U.ℓ n = n + b) (ctrlUnitary (U.unitary n))
  have hctrl : (((QProg.reindex (finCongr (by rw [hU] : n + b = n + U.ℓ n))).comp
      (U.applyProg n)).comp
      (QProg.reindex (finCongr (by rw [hU] : n + U.ℓ n = n + b)))).eval =
      CPTPChannel.ofUnitary castU := by
    rw [QProg.eval_comp, QProg.eval_comp, U.eval_applyProg, QProg.eval_reindex, QProg.eval_reindex]
    dsimp only [castU]
    rw [ofUnitary_reindexUnitary]
    have hsym : (bitEquiv (finCongr (by rw [hU] : n + U.ℓ n = n + b))).symm =
        bitEquiv (finCongr (by rw [hU] : n + b = n + U.ℓ n)) := by
      ext z i; simp [bitEquiv_symm_apply, bitEquiv_apply]
    rw [hsym]
  let W₁ : unitaryGroup (Fin (a + (n + b)) → Bool) ℂ :=
    tensorUnitary (1 : unitaryGroup (Fin a → Bool) ℂ) castU
  let W : unitaryGroup (Fin ((a + b) + n) → Bool) ℂ :=
    ⟨W₁.val.submatrix (bitEquiv (idRouteToCtrl a b n)) (bitEquiv (idRouteToCtrl a b n)), by
      rw [Matrix.mem_unitaryGroup_iff']; ext x y
      have hW := Matrix.mem_unitaryGroup_iff'.mp W₁.2
      simp only [Matrix.mul_apply, Matrix.star_apply, submatrix_apply, Matrix.one_apply]
      rw [Equiv.sum_comp (bitEquiv (idRouteToCtrl a b n))
        (fun z => star (W₁.val z (bitEquiv (idRouteToCtrl a b n) x)) *
          W₁.val z (bitEquiv (idRouteToCtrl a b n) y))]
      have hv := congrFun (congrFun hW (bitEquiv (idRouteToCtrl a b n) x))
        (bitEquiv (idRouteToCtrl a b n) y)
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hv⟩
  refine ⟨W, ?_⟩
  dsimp only [scrambleOnBProg]
  rw [QProg.eval_comp, QProg.eval_comp, QProg.eval_tensor, QProg.eval_id, hctrl, ← ofUnitary_one,
    tensor_ofUnitary, QProg.eval_reindex, QProg.eval_reindex]
  apply CPTPChannel.ext; ext M x y
  simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.ofUnitary_toLinearMap,
    Matrix.mul_apply, conjTranspose_apply, submatrix_apply, W]
  have hbit : ∀ z : Fin ((a + b) + n) → Bool,
      (bitEquiv (idRouteToCtrl a b n).symm).symm z = bitEquiv (idRouteToCtrl a b n) z :=
    fun z => by ext i; simp [bitEquiv_symm_apply, bitEquiv_apply]
  simp_rw [hbit]
  symm
  refine Fintype.sum_equiv (bitEquiv (idRouteToCtrl a b n)) _ _ fun j => ?_
  congr 1
  refine Fintype.sum_equiv (bitEquiv (idRouteToCtrl a b n)) _ _ fun j₁ => ?_
  simp only [Equiv.symm_apply_apply, W₁]

/-- `scrambleOnBProg` acts on `ρ_{AB} ⊗ |k⟩⟨k|_K` as
`((I_A ⊗ U_k) ρ_{AB} (I_A ⊗ U_k†)) ⊗ |k⟩⟨k|_K`. -/
theorem eval_scrambleOnBProg_joinState_basisState (a b n : ℕ) (U : PseudorandomUnitary)
    (hU : U.ℓ n = b) (ρ : QubitState (a + b)) (k : Fin n → Bool) :
    (scrambleOnBProg a b n U hU).eval.applyState (joinState ρ (basisState k)) =
      joinState ((applyOnRightUnitary a b (reindexUnitary hU (U.unitary n k))).applyState ρ)
        (basisState k) := by
  let ctrlOnB : QProg (n + b) (n + b) :=
    ((QProg.reindex (finCongr (by rw [hU] : n + b = n + U.ℓ n))).comp (U.applyProg n)).comp
      (QProg.reindex (finCongr (by rw [hU] : n + U.ℓ n = n + b)))
  -- Show `ctrlOnB` on `|k⟩⟨k| ⊗ M` equals `|k⟩⟨k| ⊗ (U_k M U_k†)` for EVERY matrix `M` via
  -- polarization (`linearMap_eq_of_applyState_eq`).
  let prependK : Matrix (Fin b → Bool) (Fin b → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin (n + b) → Bool) (Fin (n + b) → Bool) ℂ :=
    { toFun := fun M =>
        (CPTPChannel.reindex (splitBitsEquiv n b).symm).toLinearMap ((basisState k).mat ⊗ₖ M)
      map_add' := fun M₁ M₂ => by rw [kronecker_add, map_add]
      map_smul' := fun c M => by simp [kronecker_smul, map_smul] }
  let L₁ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin (n + b) → Bool) (Fin (n + b) → Bool) ℂ :=
    ctrlOnB.eval.toLinearMap.comp prependK
  let L₂ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin (n + b) → Bool) (Fin (n + b) → Bool) ℂ :=
    prependK.comp (CPTPChannel.ofUnitary (reindexUnitary hU (U.unitary n k))).toLinearMap
  have hL : L₁ = L₂ := by
    refine linearMap_eq_of_applyState_eq L₁ L₂ fun σ => ?_
    have hpre : prependK σ.mat = (joinState (basisState k) σ).mat := by
      ext u v
      simp [prependK, CPTPChannel.reindex_toLinearMap_apply, joinState_mat, submatrix_apply]
    have hpre2 : prependK
          ((CPTPChannel.ofUnitary (reindexUnitary hU (U.unitary n k))).applyState σ).mat =
        (joinState (basisState k)
          ((CPTPChannel.ofUnitary (reindexUnitary hU (U.unitary n k))).applyState σ)).mat := by
      ext u v
      simp [prependK, CPTPChannel.reindex_toLinearMap_apply, joinState_mat, submatrix_apply]
    dsimp only [L₁, L₂, LinearMap.comp_apply]
    rw [hpre, ← CPTPChannel.applyState_mat, ← CPTPChannel.applyState_mat, hpre2]
    congr 1
    dsimp only [ctrlOnB]
    simp only [QProg.eval_comp, U.eval_applyProg]
    simpa only [CPTPChannel.comp_applyState] using
      reindex_ctrlUnitary_applyState hU (U.unitary n) k σ
  have hL_apply : ∀ M : Matrix (Fin b → Bool) (Fin b → Bool) ℂ,
      ctrlOnB.eval.toLinearMap
        ((CPTPChannel.reindex (splitBitsEquiv n b).symm).toLinearMap ((basisState k).mat ⊗ₖ M)) =
      (CPTPChannel.reindex (splitBitsEquiv n b).symm).toLinearMap
        ((basisState k).mat ⊗ₖ
          (CPTPChannel.ofUnitary (reindexUnitary hU (U.unitary n k))).toLinearMap M) :=
    fun M => congrArg (fun L : _ →ₗ[ℂ] _ => L M) hL
  -- Now evaluate `scrambleOnBProg` entrywise using `hL_apply`.
  dsimp only [scrambleOnBProg]
  have hctrl_def :
      ((QProg.reindex (finCongr (by rw [hU] : n + b = n + U.ℓ n))).comp (U.applyProg n)).comp
        (QProg.reindex (finCongr (by rw [hU] : n + U.ℓ n = n + b))) = ctrlOnB := rfl
  rw [hctrl_def, QProg.eval_comp, QProg.eval_comp, QProg.eval_tensor, QProg.eval_id,
    CPTPChannel.tensor_id_left, QProg.eval_reindex, QProg.eval_reindex]
  apply DensityState.ext; ext p q
  simp only [CPTPChannel.applyState_mat, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply,
    Equiv.symm_symm, joinState_mat, submatrix_apply, kroneckerMap_apply,
    applyOnRightUnitary]
  have hsp : ∀ z : Fin ((a + b) + n) → Bool,
      let w := bitEquiv (idRouteToCtrl a b n) z
      (splitBitsEquiv a (n + b) w).1 = (splitBitsEquiv a b (splitBitsEquiv (a + b) n z).1).1 ∧
      (splitBitsEquiv n b (splitBitsEquiv a (n + b) w).2).1 = (splitBitsEquiv (a + b) n z).2 ∧
      (splitBitsEquiv n b (splitBitsEquiv a (n + b) w).2).2 =
        (splitBitsEquiv a b (splitBitsEquiv (a + b) n z).1).2 := fun z => by
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;>
      simp only [bitEquiv_apply, splitBitsEquiv_fst,
        splitBitsEquiv_snd, idRouteToCtrl, Equiv.symm_trans_apply,
        Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
        Equiv.coe_fn_symm_mk, Equiv.symm_symm, Sum.map_inl, Sum.map_inr,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hinv : ∀ (xa : Fin a → Bool) (xk : Fin n → Bool) (xb : Fin b → Bool),
      (bitEquiv (idRouteToCtrl a b n)).symm
        ((splitBitsEquiv a (n + b)).symm (xa, (splitBitsEquiv n b).symm (xk, xb))) =
      (splitBitsEquiv (a + b) n).symm ((splitBitsEquiv a b).symm (xa, xb), xk) := fun xa xk xb => by
    ext i
    simp only [bitEquiv_symm_apply, splitBitsEquiv_symm_apply]
    revert i
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · rw [appendBits_fst]
      revert j
      refine Fin.addCases (fun u => ?_) (fun u => ?_)
      · rw [appendBits_fst]
        simp only [idRouteToCtrl, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
          Equiv.coe_fn_mk, Sum.map_inl, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_apply_left, appendBits_fst]
      · rw [appendBits_snd]
        simp only [idRouteToCtrl, Equiv.trans_apply, Equiv.sumCongr_apply,
          Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right, appendBits_snd]
    · rw [appendBits_snd]
      simp only [idRouteToCtrl, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
        Equiv.coe_fn_mk, Sum.map_inr, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, appendBits_fst, appendBits_snd]
  have hbit : ∀ z : Fin ((a + b) + n) → Bool,
      (bitEquiv (idRouteToCtrl a b n).symm).symm z = bitEquiv (idRouteToCtrl a b n) z :=
    fun z => by ext i; simp [bitEquiv_symm_apply, bitEquiv_apply]
  rcases hsp p with ⟨hpA, hpK, hpB⟩
  rcases hsp q with ⟨hqA, hqK, hqB⟩
  simp_rw [hbit]
  let Mp : Matrix (Fin b → Bool) (Fin b → Bool) ℂ :=
    Matrix.of fun u v =>
      ρ.mat ((splitBitsEquiv a b).symm ((splitBitsEquiv a b (splitBitsEquiv (a + b) n p).1).1, u))
            ((splitBitsEquiv a b).symm ((splitBitsEquiv a b (splitBitsEquiv (a + b) n q).1).1, v))
  have hMat : (Matrix.of fun u v : Fin (n + b) → Bool =>
      ρ.mat (splitBitsEquiv (a + b) n ((bitEquiv (idRouteToCtrl a b n)).symm
          ((splitBitsEquiv a (n + b)).symm
            ((splitBitsEquiv a (n + b) (bitEquiv (idRouteToCtrl a b n) p)).1, u)))).1
        (splitBitsEquiv (a + b) n ((bitEquiv (idRouteToCtrl a b n)).symm
          ((splitBitsEquiv a (n + b)).symm
            ((splitBitsEquiv a (n + b) (bitEquiv (idRouteToCtrl a b n) q)).1, v)))).1 *
      (basisState k).mat (splitBitsEquiv (a + b) n ((bitEquiv (idRouteToCtrl a b n)).symm
          ((splitBitsEquiv a (n + b)).symm
            ((splitBitsEquiv a (n + b) (bitEquiv (idRouteToCtrl a b n) p)).1, u)))).2
        (splitBitsEquiv (a + b) n ((bitEquiv (idRouteToCtrl a b n)).symm
          ((splitBitsEquiv a (n + b)).symm
            ((splitBitsEquiv a (n + b) (bitEquiv (idRouteToCtrl a b n) q)).1, v)))).2) =
      (CPTPChannel.reindex (splitBitsEquiv n b).symm).toLinearMap ((basisState k).mat ⊗ₖ Mp) := by
    ext u v
    have hu := Equiv.symm_apply_apply (splitBitsEquiv n b) u
    have hv := Equiv.symm_apply_apply (splitBitsEquiv n b) v
    simp only [Matrix.of_apply, CPTPChannel.reindex_toLinearMap_apply, Equiv.symm_symm,
      kroneckerMap_apply, Mp, hpA, hqA]
    conv_lhs => rw [← hu, ← hv, hinv, hinv]
    simp only [Equiv.apply_symm_apply]
    ring
  rw [hMat, hL_apply Mp]
  simp only [CPTPChannel.reindex_toLinearMap_apply, Equiv.symm_symm, kroneckerMap_apply,
    hpK, hpB, hqK, hqB, Mp]
  ring

/-- **Construction 3 (`identicalCopyScheme`, `main.tex` L685–701)**: given an encryption scheme `S`
and a pseudorandom unitary `U` acting on `envW S n` qubits, outputs a pure scheme with:
* `Gen^id = S.gen`,
* `Enc^id(ek, m)` purifying `S.enc(ek, m)` to `|φ_{ek,m}⟩_{AB}`, sampling `k ← {0,1}^n`, applying
  `I_A ⊗ U_k` on `(A, B)`, tracing out `k`, and appending a clean catalytic `|0^n⟩` register, and
* `Dec^id(dk, ρ_{ABK}) = S.dec(dk, Tr_{BK}(ρ_{ABK}))`. -/
@[expose]
noncomputable def identicalCopyScheme (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) : QuantumEncScheme where
  ℓ_ek := S.ℓ_ek
  ℓ_dk := S.ℓ_dk
  ℓ_m := S.ℓ_m
  ℓ_ct n := (S.ℓ_ct n + envW S n) + n
  polyEk := S.polyEk
  polyDk := S.polyDk
  polyM := S.polyM
  polyCt := (S.polyCt.add (polyEnvW S)).add PolynomiallyBounded.id
  gen := S.gen
  enc n :=
    let P := encPurif S n
    let prepPhi : QProg (S.ℓ_ek n + S.ℓ_m n) (S.ℓ_ct n + envW S n) :=
      (QProg.appendZero (S.ℓ_ek n + S.ℓ_m n) P.anc).comp P.prog
    let addK : QProg (S.ℓ_ct n + envW S n) ((S.ℓ_ct n + envW S n) + n) :=
      (QProg.reindex (finCongr (Nat.add_zero (S.ℓ_ct n + envW S n)).symm)).comp
        ((QProg.id (S.ℓ_ct n + envW S n)).tensor (QProg.prepareMaxMixed n))
    let cleanK : QProg ((S.ℓ_ct n + envW S n) + n) ((S.ℓ_ct n + envW S n) + n) :=
      (QProg.traceRight (S.ℓ_ct n + envW S n) n).comp (QProg.appendZero (S.ℓ_ct n + envW S n) n)
    ((prepPhi.comp addK).comp (scrambleOnBProg (S.ℓ_ct n) (envW S n) n U (hU n))).comp cleanK
  dec n :=
    ((QProg.id (S.ℓ_dk n)).tensor
      ((QProg.traceRight (S.ℓ_ct n + envW S n) n).comp
        (QProg.traceRight (S.ℓ_ct n) (envW S n)))).comp (S.dec n)
  polyGen := S.polyGen
  polyEnc := by
    have hbd := (((polyPurifAnc S).add (polyPurifCost S)).add
      ((((PolynomiallyBounded.const 10).mul (S.polyCt.add (polyEnvW S))).add
        ((PolynomiallyBounded.const 15).mul PolynomiallyBounded.id)).add U.polyCost))
    refine hbd.mono_of_le fun n => ?_
    have hsc := cost_scrambleOnBProg_le (S.ℓ_ct n) (envW S n) n U (hU n)
    dsimp only
    simp only [QProg.cost_comp, QProg.cost_appendZero, QProg.cost_reindex, QProg.cost_tensor,
      QProg.cost_id, QProg.cost_prepareMaxMixed, QProg.cost_traceRight]
    omega
  polyDec := by
    have hbd := ((polyEnvW S).add PolynomiallyBounded.id).add S.polyDec
    refine hbd.mono_of_le fun n => ?_
    simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_id, QProg.cost_traceRight]
    omega

/-- Exact encryption state formula for Construction 3: uniform mixture over `k ∈ {0,1}^n` of
`((I_A ⊗ U_k) |φ_{ek,m}⟩⟨φ_{ek,m}| (I_A ⊗ U_k†)) ⊗ |0^n⟩⟨0^n|`. -/
theorem identicalCopyScheme_encState_eq (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) :
    (identicalCopyScheme S U hU).encState n ek m =
      uniformMixState fun k : Fin n → Bool =>
        joinState
          ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
              (reindexUnitary (hU n) (U.unitary n k))).applyState (purePhi S n ek m))
          (zeroState n) := by
  erw [QuantumEncScheme.encState_eq]
  change (((((QProg.appendZero (S.ℓ_ek n + S.ℓ_m n) (encPurif S n).anc).comp
        (encPurif S n).prog).comp
      ((QProg.reindex (finCongr (Nat.add_zero (S.ℓ_ct n + envW S n)).symm)).comp
        ((QProg.id (S.ℓ_ct n + envW S n)).tensor (QProg.prepareMaxMixed n)))).comp
      (scrambleOnBProg (S.ℓ_ct n) (envW S n) n U (hU n))).comp
      ((QProg.traceRight (S.ℓ_ct n + envW S n) n).comp
        (QProg.appendZero (S.ℓ_ct n + envW S n) n))).eval.applyState
      (basisState (appendBits ek m)) = _
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_appendZero_applyState]
  rw [← purePhi_eq]
  have hre0 : (QProg.reindex (finCongr (Nat.add_zero (S.ℓ_ct n + envW S n)).symm)).eval.applyState
        (purePhi S n ek m) = joinState (purePhi S n ek m) (zeroState 0) := by
    apply DensityState.ext; ext u v
    simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
      submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
    have h1 : ∀ z : Fin ((S.ℓ_ct n + envW S n) + 0) → Bool,
        (bitEquiv (finCongr (Nat.add_zero (S.ℓ_ct n + envW S n)).symm)).symm z =
          (splitBitsEquiv (S.ℓ_ct n + envW S n) 0 z).1 := fun z => funext fun i => by
      simp only [bitEquiv_symm_apply, splitBitsEquiv_fst]
      exact congrArg z (Fin.ext (by simp))
    have h2 : ∀ z : Fin ((S.ℓ_ct n + envW S n) + 0) → Bool,
        (splitBitsEquiv (S.ℓ_ct n + envW S n) 0 z).2 = fun _ => false := fun _ =>
      Subsingleton.elim _ _
    rw [h1 u, h1 v, h2 u, h2 v]; simp
  have hmax : maxMixedQubits n = uniformMixState (fun k : Fin n → Bool => basisState k) := by
    apply DensityState.ext; ext u v
    rw [maxMixedQubits_mat, uniformMixState_mat]
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, basisState_mat_apply,
      smul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [Finset.sum_eq_single u]
    · by_cases huv : u = v
      · subst huv; simp
      · simp [huv, Ne.symm huv]
    · intro k _ hku; simp [Ne.symm hku]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hjoin_mix : ∀ (ρ : QubitState (S.ℓ_ct n + envW S n)) (f : (Fin n → Bool) → QubitState n),
      joinState ρ (uniformMixState f) = uniformMixState fun k => joinState ρ (f k) := by
    intro ρ f; apply DensityState.ext; ext u v
    simp only [joinState_mat, submatrix_apply, kroneckerMap_apply, uniformMixState_mat,
      Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => mul_smul_comm _ _ _
  have hjoin_mixL : ∀ (f : (Fin n → Bool) → QubitState (S.ℓ_ct n + envW S n)) (σ : QubitState n),
      joinState (uniformMixState f) σ = uniformMixState fun k => joinState (f k) σ := by
    intro f σ; apply DensityState.ext; ext u v
    simp only [joinState_mat, submatrix_apply, kroneckerMap_apply, uniformMixState_mat,
      Matrix.smul_apply, Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => smul_mul_assoc _ _ _
  rw [hre0, QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState,
    QProg.eval_prepareMaxMixed, hmax, hjoin_mix, CPTPChannel.applyState_uniformMixState,
    CPTPChannel.applyState_uniformMixState, hjoin_mixL]
  congr 1; funext k
  rw [eval_scrambleOnBProg_joinState_basisState, QProg.eval_traceRight_joinState]

private noncomputable def idPureProg (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (k : Fin n → Bool) :
    QProg (S.ℓ_m n + ((S.ℓ_ek n + (encPurif S n).anc) + n)) ((S.ℓ_ct n + envW S n) + n) :=
  let P := encPurif S n
  let stepIn : QProg (S.ℓ_m n + ((S.ℓ_ek n + P.anc) + n))
      (((S.ℓ_ek n + S.ℓ_m n) + P.anc) + n) :=
    QProg.reindex (idPureInRoute (S.ℓ_m n) (S.ℓ_ek n) P.anc n)
  let prepAndRun : QProg (((S.ℓ_ek n + S.ℓ_m n) + P.anc) + n) ((S.ℓ_ct n + envW S n) + n) :=
    ((((flipBitsProg ek).tensor (QProg.id (S.ℓ_m n))).tensor (QProg.id P.anc)).comp P.prog).tensor
      (flipBitsProg k)
  let uncompK : QProg ((S.ℓ_ct n + envW S n) + n) ((S.ℓ_ct n + envW S n) + n) :=
    (QProg.id (S.ℓ_ct n + envW S n)).tensor (flipBitsProg k)
  ((stepIn.comp prepAndRun).comp (scrambleOnBProg (S.ℓ_ct n) (envW S n) n U (hU n))).comp uncompK

private noncomputable def idPureUnitary (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (k : Fin n → Bool) :
    unitaryGroup (Fin (S.ℓ_m n + ((S.ℓ_ek n + (encPurif S n).anc) + n)) → Bool) ℂ :=
  let P := encPurif S n
  have hdimN : S.ℓ_m n + ((S.ℓ_ek n + P.anc) + n) = (S.ℓ_ct n + envW S n) + n := by
    have hd := P.hdim; have hPenv : P.env = envW S n := rfl; omega
  have hdimL : ((S.ℓ_ek n + S.ℓ_m n) + P.anc) + n = (S.ℓ_ct n + envW S n) + n := by
    have hd := P.hdim; have hPenv : P.env = envW S n := rfl; omega
  let U₁ : unitaryGroup (Fin (((S.ℓ_ek n + S.ℓ_m n) + P.anc) + n) → Bool) ℂ :=
    tensorUnitary
      (P.unitary * tensorUnitary (tensorUnitary (equivUnitary (xorPerm ek)) 1) 1)
      (equivUnitary (xorPerm k))
  let W := Classical.choose (eval_scrambleOnBProg_unitary (S.ℓ_ct n) (envW S n) n U (hU n))
  let U₂ : unitaryGroup (Fin ((S.ℓ_ct n + envW S n) + n) → Bool) ℂ :=
    tensorUnitary 1 (equivUnitary (xorPerm k)) * W
  let Ufull : unitaryGroup (Fin ((S.ℓ_ct n + envW S n) + n) → Bool) ℂ :=
    U₂ * reindexUnitary hdimL U₁
  let eAll : (Fin (S.ℓ_m n + ((S.ℓ_ek n + P.anc) + n)) → Bool) ≃
      (Fin ((S.ℓ_ct n + envW S n) + n) → Bool) :=
    (bitEquiv (idPureInRoute (S.ℓ_m n) (S.ℓ_ek n) P.anc n)).trans (bitEquiv (finCongr hdimL))
  let ePerm : Equiv.Perm (Fin ((S.ℓ_ct n + envW S n) + n) → Bool) :=
    (bitEquiv (finCongr hdimN)).symm.trans eAll
  reindexUnitary hdimN.symm (Ufull * equivUnitary ePerm)

private theorem eval_idPureProg (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (k : Fin n → Bool)
    (hdimN : S.ℓ_m n + ((S.ℓ_ek n + (encPurif S n).anc) + n) = (S.ℓ_ct n + envW S n) + n) :
    (idPureProg S U hU n ek k).eval =
      (CPTPChannel.reindex (bitEquiv (finCongr hdimN))).comp
        (CPTPChannel.ofUnitary (idPureUnitary S U hU n ek k)) := by
  let P := encPurif S n
  have hdimL : ((S.ℓ_ek n + S.ℓ_m n) + P.anc) + n = (S.ℓ_ct n + envW S n) + n := by
    have hd := P.hdim; have hPenv : P.env = envW S n := rfl; omega
  let U₁ : unitaryGroup (Fin (((S.ℓ_ek n + S.ℓ_m n) + P.anc) + n) → Bool) ℂ :=
    tensorUnitary
      (P.unitary * tensorUnitary (tensorUnitary (equivUnitary (xorPerm ek)) 1) 1)
      (equivUnitary (xorPerm k))
  let W := Classical.choose (eval_scrambleOnBProg_unitary (S.ℓ_ct n) (envW S n) n U (hU n))
  have hW : (scrambleOnBProg (S.ℓ_ct n) (envW S n) n U (hU n)).eval = CPTPChannel.ofUnitary W :=
    Classical.choose_spec (eval_scrambleOnBProg_unitary (S.ℓ_ct n) (envW S n) n U (hU n))
  let U₂ : unitaryGroup (Fin ((S.ℓ_ct n + envW S n) + n) → Bool) ℂ :=
    tensorUnitary 1 (equivUnitary (xorPerm k)) * W
  let Ufull : unitaryGroup (Fin ((S.ℓ_ct n + envW S n) + n) → Bool) ℂ :=
    U₂ * reindexUnitary hdimL U₁
  let eAll : (Fin (S.ℓ_m n + ((S.ℓ_ek n + P.anc) + n)) → Bool) ≃
      (Fin ((S.ℓ_ct n + envW S n) + n) → Bool) :=
    (bitEquiv (idPureInRoute (S.ℓ_m n) (S.ℓ_ek n) P.anc n)).trans (bitEquiv (finCongr hdimL))
  let ePerm : Equiv.Perm (Fin ((S.ℓ_ct n + envW S n) + n) → Bool) :=
    (bitEquiv (finCongr hdimN)).symm.trans eAll
  have hleft_eval :
      ((((flipBitsProg ek).tensor (QProg.id (S.ℓ_m n))).tensor (QProg.id P.anc)).comp
        P.prog).eval =
      (CPTPChannel.reindex (bitEquiv (finCongr P.hdim))).comp
        (CPTPChannel.ofUnitary
          (P.unitary * tensorUnitary (tensorUnitary (equivUnitary (xorPerm ek)) 1) 1)) := by
    rw [QProg.eval_comp, P.eval_prog, QProg.eval_tensor, QProg.eval_tensor, eval_flipBitsProg,
      QProg.eval_id, QProg.eval_id, ← ofUnitary_one, ← ofUnitary_one, tensor_ofUnitary,
      tensor_ofUnitary, CPTPChannel.comp_assoc, ofUnitary_mul]
  have hprep_eval :
      (((((flipBitsProg ek).tensor (QProg.id (S.ℓ_m n))).tensor (QProg.id P.anc)).comp
        P.prog).tensor (flipBitsProg k)).eval =
      (CPTPChannel.ofUnitary (reindexUnitary hdimL U₁)).comp
        (CPTPChannel.reindex (bitEquiv (finCongr hdimL))) := by
    rw [QProg.eval_tensor, hleft_eval, eval_flipBitsProg, ofUnitary_reindexUnitary]
    have hcomm : (CPTPChannel.reindex (splitBitsEquiv (S.ℓ_ct n + P.env) n).symm).comp
        ((((CPTPChannel.reindex (bitEquiv (finCongr P.hdim))).comp
            (CPTPChannel.ofUnitary
              (P.unitary * tensorUnitary (tensorUnitary (equivUnitary (xorPerm ek)) 1) 1))).tensor
            (CPTPChannel.ofUnitary (equivUnitary (xorPerm k)))).comp
          (CPTPChannel.reindex (splitBitsEquiv ((S.ℓ_ek n + S.ℓ_m n) + P.anc) n))) =
        (CPTPChannel.reindex (bitEquiv (finCongr hdimL))).comp (CPTPChannel.ofUnitary U₁) := by
      dsimp only [envW, P] at hdimL ⊢
      rw [← tensor_ofUnitary]
      apply CPTPChannel.ext; ext M u v
      have hsp : ∀ z : Fin ((S.ℓ_ct n + (encPurif S n).env) + n) → Bool,
          ((bitEquiv (finCongr (encPurif S n).hdim)).symm
              (splitBitsEquiv (S.ℓ_ct n + (encPurif S n).env) n z).1,
           (splitBitsEquiv (S.ℓ_ct n + (encPurif S n).env) n z).2) =
          splitBitsEquiv ((S.ℓ_ek n + S.ℓ_m n) + (encPurif S n).anc) n
            ((bitEquiv (finCongr hdimL)).symm z) := fun z => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · simp only [bitEquiv_symm_apply, splitBitsEquiv_fst]
          exact congrArg z (Fin.ext rfl)
        · simp only [bitEquiv_symm_apply, splitBitsEquiv_snd]
          have hd := (encPurif S n).hdim
          exact congrArg z (Fin.ext (by
            simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega))
      have hsp1 : ∀ z, (bitEquiv (finCongr (encPurif S n).hdim)).symm
            (splitBitsEquiv (S.ℓ_ct n + (encPurif S n).env) n z).1 =
          (splitBitsEquiv ((S.ℓ_ek n + S.ℓ_m n) + (encPurif S n).anc) n
            ((bitEquiv (finCongr hdimL)).symm z)).1 := fun z => congrArg Prod.fst (hsp z)
      have hsp2 : ∀ z, (splitBitsEquiv (S.ℓ_ct n + (encPurif S n).env) n z).2 =
          (splitBitsEquiv ((S.ℓ_ek n + S.ℓ_m n) + (encPurif S n).anc) n
            ((bitEquiv (finCongr hdimL)).symm z)).2 := fun z => congrArg Prod.snd (hsp z)
      simp only [CPTPChannel.comp_toLinearMap, CPTPChannel.tensor_eq, LinearMap.comp_apply,
        CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
        CPTPChannel.onRight_toLinearMap_apply, Equiv.symm_symm, hsp1, hsp2]
      rfl
    dsimp only [envW] at hdimL ⊢
    erw [hcomm]
    rw [CPTPChannel.comp_assoc, CPTPChannel.comp_assoc]
    have hcancel : (CPTPChannel.reindex (bitEquiv (finCongr hdimL)).symm).comp
        (CPTPChannel.reindex (bitEquiv (finCongr hdimL))) = CPTPChannel.id := by
      apply CPTPChannel.ext; ext M a b
      simp [CPTPChannel.comp_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
        CPTPChannel.id_toLinearMap]
    rw [← CPTPChannel.comp_assoc (CPTPChannel.reindex _), hcancel, CPTPChannel.comp_id]
  have huncomp : ((QProg.id (S.ℓ_ct n + envW S n)).tensor (flipBitsProg k)).eval =
      CPTPChannel.ofUnitary (tensorUnitary 1 (equivUnitary (xorPerm k))) := by
    rw [QProg.eval_tensor, QProg.eval_id, ← ofUnitary_one, eval_flipBitsProg, tensor_ofUnitary]
  dsimp only [idPureProg, idPureUnitary]
  conv_lhs =>
    rw [QProg.eval_comp, QProg.eval_comp, QProg.eval_comp, huncomp, hW, hprep_eval,
      QProg.eval_reindex]
    rw [← CPTPChannel.comp_assoc (CPTPChannel.ofUnitary _), ofUnitary_mul,
      CPTPChannel.comp_assoc (CPTPChannel.ofUnitary _),
      ← CPTPChannel.comp_assoc (CPTPChannel.ofUnitary _), ofUnitary_mul]
  conv_rhs =>
    rw [ofUnitary_reindexUnitary]
  have hre1 : (CPTPChannel.reindex (bitEquiv (finCongr hdimN))).comp
      (CPTPChannel.reindex (bitEquiv (finCongr hdimN.symm))) = CPTPChannel.id := by
    apply CPTPChannel.ext; ext M a b
    have hsym : ∀ z : Fin ((S.ℓ_ct n + envW S n) + n) → Bool,
        (bitEquiv (finCongr hdimN.symm)).symm ((bitEquiv (finCongr hdimN)).symm z) = z := by
      intro z; ext i; simp [bitEquiv_symm_apply]
    simp [CPTPChannel.comp_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.id_toLinearMap, hsym]
  have hre2 : CPTPChannel.reindex (bitEquiv (finCongr hdimN.symm)).symm =
      CPTPChannel.reindex (bitEquiv (finCongr hdimN)) := by
    apply CPTPChannel.ext; ext M a b
    have hsym : ∀ z : Fin ((S.ℓ_ct n + envW S n) + n) → Bool,
        bitEquiv (finCongr hdimN.symm) z = (bitEquiv (finCongr hdimN)).symm z := fun z => by
      ext i; simp [bitEquiv_apply, bitEquiv_symm_apply]
    simp [CPTPChannel.reindex_toLinearMap_apply, hsym]
  rw [← CPTPChannel.comp_assoc (CPTPChannel.reindex (bitEquiv (finCongr hdimN))), hre1,
    CPTPChannel.id_comp, hre2, ← CPTPChannel.comp_assoc]
  conv_lhs => rw [CPTPChannel.comp_assoc]
  conv_rhs => rw [← ofUnitary_mul, ofUnitary_equivUnitary, CPTPChannel.comp_assoc]
  congr 1
  apply CPTPChannel.ext; ext M a b
  simp [CPTPChannel.comp_toLinearMap, CPTPChannel.reindex_toLinearMap_apply]

private theorem cost_idPureProg_le (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (k : Fin n → Bool) :
    (idPureProg S U hU n ek k).cost ≤
      (encPurif S n).prog.cost + 12 * S.ℓ_ek n + 12 * S.ℓ_m n + 12 * (encPurif S n).anc +
        12 * S.ℓ_ct n + 12 * envW S n + 15 * n + (U.applyProg n).cost + 1 := by
  have hf1 := cost_flipBitsProg_le ek
  have hf2 := cost_flipBitsProg_le k
  have hsc := cost_scrambleOnBProg_le (S.ℓ_ct n) (envW S n) n U (hU n)
  dsimp only [idPureProg]
  simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id]
  omega

private theorem eval_idPureInRoute_basisState {m ek anc k : ℕ} (x : Fin m → Bool) :
    (QProg.reindex (idPureInRoute m ek anc k)).eval.applyState
        (basisState (appendBits x (fun _ : Fin ((ek + anc) + k) => false))) =
      joinState (joinState (joinState (zeroState ek) (basisState x)) (zeroState anc))
        (zeroState k) := by
  simp only [zeroState_eq, joinState_basisState, QProg.eval_reindex_basisState]
  congr 1; ext i; rw [bitEquiv_apply]
  revert i
  refine Fin.addCases (fun j => ?_) (fun j => ?_)
  · rw [appendBits_fst]
    revert j
    refine Fin.addCases (fun u => ?_) (fun u => ?_)
    · rw [appendBits_fst]
      revert u
      refine Fin.addCases (fun v => ?_) (fun v => ?_)
      · simp [idPureInRoute, appendBits_fst, appendBits_snd]
      · simp [idPureInRoute, appendBits_fst, appendBits_snd]
    · simp [idPureInRoute, appendBits_snd]
  · simp [idPureInRoute, appendBits_snd]

private theorem eval_idPureProg_basisState (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) (k : Fin n → Bool) :
    (idPureProg S U hU n ek k).eval.applyState
        (basisState (appendBits m (fun _ : Fin ((S.ℓ_ek n + (encPurif S n).anc) + n) => false))) =
      joinState
        ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
            (reindexUnitary (hU n) (U.unitary n k))).applyState (purePhi S n ek m))
        (zeroState n) := by
  dsimp only [idPureProg]
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
  rw [eval_idPureInRoute_basisState, QProg.eval_tensor_joinState, QProg.eval_comp,
    CPTPChannel.comp_applyState, QProg.eval_tensor_joinState, QProg.eval_tensor_joinState,
    zeroState_eq (S.ℓ_ek n), zeroState_eq n, eval_flipBitsProg_basisState,
    eval_flipBitsProg_basisState, QProg.eval_id, CPTPChannel.id_applyState, QProg.eval_id,
    CPTPChannel.id_applyState]
  have hxor0 : ∀ {d : ℕ} (x : Fin d → Bool), (fun i => false ^^ x i) = x := fun x =>
    funext fun i => Bool.false_xor (x i)
  have hxorself : ∀ {d : ℕ} (x : Fin d → Bool), (fun i => x i ^^ x i) = fun _ => false :=
    fun x => funext fun i => Bool.xor_self (x i)
  rw [hxor0 ek, hxor0 k, joinState_basisState, ← zeroState_eq, ← purePhi_eq,
    eval_scrambleOnBProg_joinState_basisState, QProg.eval_tensor_joinState, QProg.eval_id,
    CPTPChannel.id_applyState, eval_flipBitsProg_basisState, hxorself k, ← zeroState_eq]

/-- Explicit `PureEncPurification` witness for Construction 3 (`main.tex` L698):
for each `(ek, k)`, prepares `ek` and `k` by Pauli-`X`, runs `E^re` and `I_A ⊗ U_k`, and
uncomputes `k` back to `|0^n⟩` via Pauli-`X` so the entire circuit is unitary. -/
noncomputable def identicalCopyPurification (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) :
    PureEncPurification (identicalCopyScheme S U hU) where
  ℓ_r n := n
  polyR := PolynomiallyBounded.id
  anc n := (S.ℓ_ek n + (encPurif S n).anc) + n
  polyAnc := (S.polyEk.add (polyPurifAnc S)).add PolynomiallyBounded.id
  hdim n := by
    change S.ℓ_m n + ((S.ℓ_ek n + (encPurif S n).anc) + n) = (S.ℓ_ct n + envW S n) + n
    have hd := (encPurif S n).hdim
    dsimp only [envW]
    omega
  unitaryProg n ek k := idPureProg S U hU n ek k
  unitaryMat n ek k := idPureUnitary S U hU n ek k
  eval_prog n ek k := eval_idPureProg S U hU n ek k (by
    have hd := (encPurif S n).hdim; dsimp only [envW]; omega)
  costBound n :=
    (encPurif S n).prog.cost + 12 * S.ℓ_ek n + 12 * S.ℓ_m n + 12 * (encPurif S n).anc +
      12 * S.ℓ_ct n + 12 * envW S n + 15 * n + (U.applyProg n).cost + 1
  polyCost := by
    have h1 := ((polyPurifCost S).add ((PolynomiallyBounded.const 12).mul S.polyEk)).add
      ((PolynomiallyBounded.const 12).mul S.polyM)
    have h2 := (((PolynomiallyBounded.const 12).mul (polyPurifAnc S)).add
      ((PolynomiallyBounded.const 12).mul S.polyCt)).add
      ((PolynomiallyBounded.const 12).mul (polyEnvW S))
    have h3 := (((PolynomiallyBounded.const 15).mul PolynomiallyBounded.id).add U.polyCost).add
      (PolynomiallyBounded.const 1)
    have htot := (h1.add h2).add h3
    refine htot.mono_of_le fun n => ?_
    dsimp only
    omega
  cost_le n ek k := cost_idPureProg_le S U hU n ek k
  enc_eq_uniformMix n ek m := by
    erw [identicalCopyScheme_encState_eq]
    congr 1; funext k
    exact (eval_idPureProg_basisState S U hU n ek m k).symm

/-- Randomness length of `identicalCopyPurification` is `λ`. -/
theorem identicalCopyPurification_ℓ_r (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (n : ℕ) :
    (identicalCopyPurification S U hU).ℓ_r n = n := by
  rfl

/-- Exact formula for `pureState` of `identicalCopyPurification`. -/
theorem identicalCopyPurification_pureState_eq (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool)
    (k : Fin ((identicalCopyPurification S U hU).ℓ_r n) → Bool) :
    (identicalCopyPurification S U hU).pureState n ek m k =
      joinState
        ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
            (reindexUnitary (hU n) (U.unitary n
              (bitEquiv (finCongr (identicalCopyPurification_ℓ_r S U hU n)) k)))).applyState
          (purePhi S n ek m))
        (zeroState n) := by
  have hk_id : bitEquiv (finCongr (identicalCopyPurification_ℓ_r S U hU n)) k =
      (k : Fin n → Bool) := by
    ext i; rw [bitEquiv_apply]; rfl
  rw [hk_id]
  erw [PureEncPurification.pureState_eq]
  exact eval_idPureProg_basisState S U hU n ek m k

/-- Construction 3 is pure (`main.tex` Corollary 4.3, L680). -/
theorem identicalCopyScheme_isPure (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) :
    (identicalCopyScheme S U hU).IsPure :=
  ⟨identicalCopyPurification S U hU⟩

/-- Key-generation distribution of Construction 3 coincides with `S.genDist`. -/
theorem identicalCopyScheme_genDist_eq (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (n : ℕ) :
    (identicalCopyScheme S U hU).genDist n = S.genDist n := by
  rw [QuantumEncScheme.genDist_eq, QuantumEncScheme.genDist_eq]
  rfl

/-- Construction 3 preserves normal form (`main.tex` Corollary 4.3, L680). -/
theorem identicalCopyScheme_isNormalForm (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (hNF : S.IsNormalForm) :
    (identicalCopyScheme S U hU).IsNormalForm := by
  rw [QuantumEncScheme.isNormalForm_iff_support] at hNF ⊢
  rcases hNF with ⟨h, hsupp⟩
  refine ⟨h, fun n ek dk hs => ?_⟩
  rw [identicalCopyScheme_genDist_eq] at hs
  exact hsupp n ek dk hs

/-- **Perfect correctness of Construction 3 (`main.tex` L703–709)**: tracing out `(B, 0^n)` after
applying `I_A ⊗ U_k` recovers `S.encState n ek m` for every `k`, so `Dec^id` recovers `m` with
probability `1`. -/
theorem identicalCopyScheme_isCorrect (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (hCorr : S.IsCorrect) :
    (identicalCopyScheme S U hU).IsCorrect := by
  rw [QuantumEncScheme.isCorrect_iff_support] at hCorr ⊢
  intro n m ek dk hsupp
  change Fin (S.ℓ_m n) → Bool at m
  change Fin (S.ℓ_ek n) → Bool at ek
  change Fin (S.ℓ_dk n) → Bool at dk
  rw [identicalCopyScheme_genDist_eq] at hsupp
  erw [QuantumEncScheme.decDist_eq]
  rw [identicalCopyScheme_encState_eq]
  dsimp only [identicalCopyScheme]
  erw [QProg.eval_comp, CPTPChannel.comp_applyState]
  have htr : ((QProg.traceRight (S.ℓ_ct n + envW S n) n).comp
        (QProg.traceRight (S.ℓ_ct n) (envW S n))).eval.applyState
      (uniformMixState fun k : Fin n → Bool =>
        joinState
          ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
              (reindexUnitary (hU n) (U.unitary n k))).applyState (purePhi S n ek m))
          (zeroState n)) =
      S.encState n ek m := by
    rw [CPTPChannel.applyState_uniformMixState]
    have hconst : (fun k : Fin n → Bool =>
        ((QProg.traceRight (S.ℓ_ct n + envW S n) n).comp
          (QProg.traceRight (S.ℓ_ct n) (envW S n))).eval.applyState
          (joinState
            ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
                (reindexUnitary (hU n) (U.unitary n k))).applyState (purePhi S n ek m))
            (zeroState n))) = fun _ => S.encState n ek m := by
      funext k
      rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_traceRight_joinState]
      have hUtr : (QProg.traceRight (S.ℓ_ct n) (envW S n)).eval.applyState
          ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
            (reindexUnitary (hU n) (U.unitary n k))).applyState (purePhi S n ek m)) =
          reducedLeft (S.ℓ_ct n) (envW S n) (purePhi S n ek m) := by
        rw [reducedLeft, QProg.eval_traceRight, applyOnRightUnitary]
        simp only [← CPTPChannel.comp_applyState]
        refine congrArg (fun Φ : CPTPChannel _ _ => Φ.applyState (purePhi S n ek m)) ?_
        have hcancel : (CPTPChannel.reindex (splitBitsEquiv (S.ℓ_ct n) (envW S n))).comp
            (CPTPChannel.reindex (splitBitsEquiv (S.ℓ_ct n) (envW S n)).symm) = CPTPChannel.id := by
          apply CPTPChannel.ext; ext M a b
          simp [CPTPChannel.comp_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
            CPTPChannel.id_toLinearMap]
        rw [CPTPChannel.comp_assoc, ← CPTPChannel.comp_assoc (CPTPChannel.reindex _), hcancel,
          CPTPChannel.id_comp, ← CPTPChannel.comp_assoc,
          partialTraceRight_comp_onRight_ofUnitary]
      rw [hUtr, reducedLeft_purePhi]
    rw [hconst]
    apply DensityState.ext; ext a b
    rw [uniformMixState_mat]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Complex.real_smul]
    have hne : (Fintype.card (Fin n → Bool) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast
    field_simp [hne]
  erw [QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState, htr]
  erw [← QuantumEncScheme.decDist_eq]
  exact hCorr n m ek dk hsupp

end

end Papers.arxiv_2605_27647
