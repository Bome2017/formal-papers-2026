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
public import Papers.arxiv_2604_18014.ExpectationQuery
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming QAE Compiler and Unitary Building Blocks (`arXiv:2604.18014`)

This module constructs the unitary building blocks and the streaming QAE compiler used by
Algorithm 1, QIPC, and Algorithm 2 (`arXiv:2604.18014`, Supplemental Notes 2–3):

- Basis permutation unitaries (`permUnitary`), cyclic modular shifts (`finAddPerm`),
  Householder state preparation (`statePrepUnitary`, `statePrepUnitaryInv`), and the exact
  inverse of controlled rotation (`liftControlledRotationInv`).
- Controlled tensor unitaries (`ctrlRight`) and inverse QFT (`invQftLeft`).
- The streaming QAE compiler (`qaeStreamAlg`) turning any `(W, W†)` streaming pair into a genuine
  `(2 * M - 1) * W.passes`-pass `QuantumStreamAlg` whose output distribution equals
  `qaeSingleShotPMF` (`qaeStreamAlg_outputPMF_eq`).
-/

public section

namespace Papers.arxiv_2604_18014

open Finset Real Complex
open scoped InnerProductSpace Matrix

/-! ### Permutation unitaries, cyclic shifts, and Householder state preparation -/

/-- The unitary linear isometry on `EuclideanSpace ℂ ι` induced by a bijection `σ : Equiv.Perm ι`,
sending `|x⟩ ↦ |σ x⟩`. -/
noncomputable def permUnitary {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearMap :=
    { toFun := fun ψ => (WithLp.toLp 2 fun x => ψ.ofLp (σ.symm x) : EuclideanSpace ℂ ι)
      map_add' := fun u v => by
        ext x
        simp only [WithLp.ofLp_add, Pi.add_apply]
      map_smul' := fun c v => by
        ext x
        simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply] }
  norm_map' := fun ψ => by
    change ‖(WithLp.toLp 2 fun x => ψ.ofLp (σ.symm x) : EuclideanSpace ℂ ι)‖ = ‖ψ‖
    have hsq :
        ‖(WithLp.toLp 2 fun x => ψ.ofLp (σ.symm x) : EuclideanSpace ℂ ι)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp σ.symm (fun x => ‖ψ.ofLp x‖ ^ 2)
    nlinarith [norm_nonneg ψ,
      norm_nonneg (WithLp.toLp 2 (fun x => ψ.ofLp (σ.symm x)) : EuclideanSpace ℂ ι)]

theorem permUnitary_apply {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (permUnitary σ ψ).ofLp x = ψ.ofLp (σ.symm x) := by
  rfl

theorem permUnitary_one {ι : Type*} [Fintype ι] :
    permUnitary (1 : Equiv.Perm ι) = LinearIsometry.id := by
  ext ψ x
  rfl

theorem permUnitary_comp {ι : Type*} [Fintype ι] (σ τ : Equiv.Perm ι) :
    (permUnitary τ).comp (permUnitary σ) = permUnitary (σ.trans τ) := by
  ext ψ x
  rfl

theorem permUnitary_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (x : ι) :
    permUnitary σ (Cslib.Quantum.ket x) = Cslib.Quantum.ket (σ x) := by
  ext y
  rw [permUnitary_apply, Cslib.Quantum.ket_apply, Cslib.Quantum.ket_apply]
  by_cases hy : y = σ x
  · subst hy; simp
  · have hne : σ.symm y ≠ x := fun h => hy (by rw [← h, Equiv.apply_symm_apply])
    simp [hy, hne]

/-- Cyclic addition by `d` modulo `k` as a permutation of `Fin k` (for `k > 0`). -/
def finAddPerm {k : ℕ} (hk : 0 < k) (d : ℕ) : Equiv.Perm (Fin k) where
  toFun x := ⟨(x.val + d) % k, Nat.mod_lt _ hk⟩
  invFun x := ⟨(x.val + (k - d % k)) % k, Nat.mod_lt _ hk⟩
  left_inv x := by
    ext
    dsimp only
    have hlt : d % k < k := Nat.mod_lt d hk
    have h1 : ((x.val + d) % k + (k - d % k)) % k = (x.val + d + (k - d % k)) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : x.val + d + (k - d % k) = x.val + (d / k + 1) * k := by
      have hd : d = k * (d / k) + d % k := (Nat.div_add_mod d k).symm
      rw [add_mul, one_mul, mul_comm (d / k) k]
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
  right_inv x := by
    ext
    dsimp only
    have hlt : d % k < k := Nat.mod_lt d hk
    have h1 : ((x.val + (k - d % k)) % k + d) % k = (x.val + (k - d % k) + d) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : x.val + (k - d % k) + d = x.val + (d / k + 1) * k := by
      have hd : d = k * (d / k) + d % k := (Nat.div_add_mod d k).symm
      rw [add_mul, one_mul, mul_comm (d / k) k]
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]

theorem finAddPerm_val {k : ℕ} (hk : 0 < k) (d : ℕ) (x : Fin k) :
    (finAddPerm hk d x).val = (x.val + d) % k := by
  rfl

theorem finAddPerm_zero {k : ℕ} (hk : 0 < k) : finAddPerm hk 0 = 1 := by
  ext x
  simp [finAddPerm, Nat.mod_eq_of_lt x.isLt]

theorem finAddPerm_trans {k : ℕ} (hk : 0 < k) (a b : ℕ) :
    (finAddPerm hk a).trans (finAddPerm hk b) = finAddPerm hk (a + b) := by
  ext x
  dsimp only [Equiv.trans_apply, finAddPerm, Equiv.coe_fn_mk]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Scaling a linear isometry by a unit-modulus complex number `α` (`‖α‖ = 1`). -/
noncomputable def smulUnitIsometry {ι : Type*} [Fintype ι] (α : ℂ) (hα : ‖α‖ = 1)
    (U : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearMap := α • U.toLinearMap
  norm_map' := fun v => by
    change ‖α • U v‖ = ‖v‖
    rw [norm_smul, hα, one_mul, U.norm_map]

/-- Reflection about a unit vector is involutive (`S_v ∘ S_v = id`). -/
theorem reflectAbout_comp_self {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    (reflectAbout v hv).comp (reflectAbout v hv) = LinearIsometry.id := by
  ext w x
  have hv1 : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have h : reflectAbout v hv (reflectAbout v hv w) = w := by
    rw [reflectAbout_apply, reflectAbout_apply, inner_sub_right, inner_smul_right, hv1, mul_one]
    module
  rw [LinearIsometry.coe_comp, Function.comp_apply, h]
  rfl

private noncomputable def householderPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : EuclideanSpace ℂ ι) : ℂ :=
  let c := ⟪Cslib.Quantum.ket z₀, ψ⟫_ℂ
  if c = 0 then 1 else -(star c / (‖c‖ : ℂ))

private theorem norm_householderPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : EuclideanSpace ℂ ι) :
    ‖householderPhase z₀ ψ‖ = 1 := by
  unfold householderPhase
  dsimp only
  set c := ⟪Cslib.Quantum.ket z₀, ψ⟫_ℂ
  split_ifs with hc
  · simp
  · have hpos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
    rw [norm_neg, norm_div, Complex.star_def, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']

private theorem householderPhase_mul_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : EuclideanSpace ℂ ι) :
    householderPhase z₀ ψ * ⟪Cslib.Quantum.ket z₀, ψ⟫_ℂ = -(‖⟪Cslib.Quantum.ket z₀, ψ⟫_ℂ‖ : ℂ) := by
  unfold householderPhase
  dsimp only
  set c := ⟪Cslib.Quantum.ket z₀, ψ⟫_ℂ
  split_ifs with hc
  · simp [hc]
  · have hpos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
    have hc_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hmul : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc -(star c / (‖c‖ : ℂ)) * c = -((star c * c) / (‖c‖ : ℂ)) := by ring
      _ = -(((‖c‖ : ℂ) ^ 2) / (‖c‖ : ℂ)) := by rw [hmul, Complex.ofReal_pow]
      _ = -(‖c‖ : ℂ) := by field_simp [hc_ne]

private noncomputable def householderVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  let u := Cslib.Quantum.ket z₀ - householderPhase z₀ ψ • ψ
  ((‖u‖⁻¹ : ℝ) : ℂ) • u

private theorem norm_householder_diff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    ‖Cslib.Quantum.ket z₀ - householderPhase z₀ ψ • ψ‖ ^ 2 =
      2 + 2 * ‖⟪Cslib.Quantum.ket z₀, ψ⟫_ℂ‖ := by
  set e₀ : EuclideanSpace ℂ ι := Cslib.Quantum.ket z₀
  set ω : ℂ := householderPhase z₀ ψ
  have he₀ : ‖e₀‖ = 1 := Cslib.Quantum.norm_ket z₀
  have hω : ‖ω‖ = 1 := norm_householderPhase z₀ ψ
  have hωc : ω * ⟪e₀, ψ⟫_ℂ = -(‖⟪e₀, ψ⟫_ℂ‖ : ℂ) := householderPhase_mul_inner z₀ ψ
  have hω_sq : ω * (starRingEnd ℂ) ω = 1 := by
    rw [Complex.mul_conj', hω]; norm_num
  have hconj : (starRingEnd ℂ) ω * ⟪ψ, e₀⟫_ℂ = -(‖⟪e₀, ψ⟫_ℂ‖ : ℂ) := by
    have h1 : (starRingEnd ℂ) (ω * ⟪e₀, ψ⟫_ℂ) = (starRingEnd ℂ) (-(‖⟪e₀, ψ⟫_ℂ‖ : ℂ)) :=
      congrArg (starRingEnd ℂ) hωc
    rw [map_mul, inner_conj_symm, map_neg, Complex.conj_ofReal] at h1
    exact h1
  have hin : ⟪e₀ - ω • ψ, e₀ - ω • ψ⟫_ℂ = ((2 + 2 * ‖⟪e₀, ψ⟫_ℂ‖ : ℝ) : ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      he₀, hψ, ← mul_assoc, hω_sq, hωc, hconj]
    simp only [one_pow, map_one, one_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hre := congrArg Complex.re hin
  simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hre
  exact hre

private theorem norm_householderVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    ‖householderVec z₀ ψ‖ = 1 := by
  unfold householderVec
  set u := Cslib.Quantum.ket z₀ - householderPhase z₀ ψ • ψ
  have hu_pos : 0 < ‖u‖ := by
    have hsq := norm_householder_diff_sq z₀ ψ hψ
    have hge : (2 : ℝ) ≤ ‖u‖ ^ 2 := by linarith [norm_nonneg ⟪Cslib.Quantum.ket z₀, ψ⟫_ℂ]
    nlinarith [norm_nonneg u]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
    inv_mul_cancel₀ hu_pos.ne']

/-- **Householder state-preparation unitary** mapping `|z₀⟩ ↦ ψ` for any unit vector `ψ`. -/
noncomputable def statePrepUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  smulUnitIsometry (-(star (householderPhase z₀ ψ)))
    (by rw [norm_neg, Complex.star_def, Complex.norm_conj]; exact norm_householderPhase z₀ ψ)
    (reflectAbout (householderVec z₀ ψ) (norm_householderVec z₀ ψ hψ))

/-- Exact inverse (adjoint) of `statePrepUnitary z₀ ψ hψ`. -/
noncomputable def statePrepUnitaryInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  smulUnitIsometry (-(householderPhase z₀ ψ))
    (by rw [norm_neg]; exact norm_householderPhase z₀ ψ)
    (reflectAbout (householderVec z₀ ψ) (norm_householderVec z₀ ψ hψ))

theorem statePrepUnitary_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    statePrepUnitary z₀ ψ hψ (Cslib.Quantum.ket z₀) = ψ := by
  set e₀ : EuclideanSpace ℂ ι := Cslib.Quantum.ket z₀
  set ω : ℂ := householderPhase z₀ ψ
  set u : EuclideanSpace ℂ ι := e₀ - ω • ψ
  have he₀ : ‖e₀‖ = 1 := Cslib.Quantum.norm_ket z₀
  have hω : ‖ω‖ = 1 := norm_householderPhase z₀ ψ
  have hu_sq : ‖u‖ ^ 2 = 2 + 2 * ‖⟪e₀, ψ⟫_ℂ‖ := norm_householder_diff_sq z₀ ψ hψ
  have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u, norm_nonneg ⟪e₀, ψ⟫_ℂ]
  have hconj : (starRingEnd ℂ) ω * ⟪ψ, e₀⟫_ℂ = -(‖⟪e₀, ψ⟫_ℂ‖ : ℂ) := by
    have h1 := congrArg (starRingEnd ℂ) (householderPhase_mul_inner z₀ ψ)
    rw [map_mul, inner_conj_symm, map_neg, Complex.conj_ofReal] at h1
    exact h1
  have hu_in : ⟪u, e₀⟫_ℂ = ((‖u‖ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, he₀, hconj, hu_sq]
    simp only [one_pow, map_one, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hrefl :
      reflectAbout (householderVec z₀ ψ) (norm_householderVec z₀ ψ hψ) e₀ = -ω • ψ := by
    rw [reflectAbout_apply]
    change (2 * ⟪((‖u‖⁻¹ : ℝ) : ℂ) • u, e₀⟫_ℂ) • (((‖u‖⁻¹ : ℝ) : ℂ) • u) - e₀ = -ω • ψ
    rw [inner_smul_left, Complex.conj_ofReal, hu_in, smul_smul]
    have hcoeff :
        2 * (((‖u‖⁻¹ : ℝ) : ℂ) * ((‖u‖ ^ 2 / 2 : ℝ) : ℂ)) * ((‖u‖⁻¹ : ℝ) : ℂ) = 1 := by
      have hne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      push_cast
      field_simp [hne]
    rw [hcoeff, one_smul]
    simp only [u]
    module
  change -(star ω) • reflectAbout (householderVec z₀ ψ) (norm_householderVec z₀ ψ hψ) e₀ = ψ
  rw [hrefl, smul_smul]
  have h1 : -(star ω) * -ω = 1 := by
    rw [neg_mul_neg, Complex.star_def, Complex.conj_mul', hω]; norm_num
  rw [h1, one_smul]

theorem statePrepUnitaryInv_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    (statePrepUnitaryInv z₀ ψ hψ).comp (statePrepUnitary z₀ ψ hψ) = LinearIsometry.id := by
  set ω : ℂ := householderPhase z₀ ψ
  have hω : ‖ω‖ = 1 := norm_householderPhase z₀ ψ
  have hmul : -ω * -(star ω) = 1 := by
    rw [neg_mul_neg, Complex.star_def, Complex.mul_conj', hω]; norm_num
  ext v x
  change ((-ω) • reflectAbout (householderVec z₀ ψ) (norm_householderVec z₀ ψ hψ)
    ((-(star ω)) • reflectAbout (householderVec z₀ ψ) (norm_householderVec z₀ ψ hψ) v)).ofLp x =
    v.ofLp x
  rw [map_smul, smul_smul, hmul, one_smul]
  have href := congrArg (fun f => (f v).ofLp x)
    (reflectAbout_comp_self (householderVec z₀ ψ) (norm_householderVec z₀ ψ hψ))
  simpa using href

theorem statePrepUnitary_comp_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    (statePrepUnitary z₀ ψ hψ).comp (statePrepUnitaryInv z₀ ψ hψ) = LinearIsometry.id := by
  set ω : ℂ := householderPhase z₀ ψ
  have hω : ‖ω‖ = 1 := norm_householderPhase z₀ ψ
  have hmul : -(star ω) * -ω = 1 := by
    rw [neg_mul_neg, Complex.star_def, Complex.conj_mul', hω]; norm_num
  ext v x
  change ((-(star ω)) • reflectAbout (householderVec z₀ ψ) (norm_householderVec z₀ ψ hψ)
    ((-ω) • reflectAbout (householderVec z₀ ψ) (norm_householderVec z₀ ψ hψ) v)).ofLp x =
    v.ofLp x
  rw [map_smul, smul_smul, hmul, one_smul]
  have href := congrArg (fun f => (f v).ofLp x)
    (reflectAbout_comp_self (householderVec z₀ ψ) (norm_householderVec z₀ ψ hψ))
  simpa using href

/-- Exact inverse (adjoint) of `liftControlledRotation y hy0 hy1`. -/
noncomputable def liftControlledRotationInv {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [Fintype ιVal]
    (y : ιVal → ℝ) (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ v, y v ≤ 1) :
    EuclideanSpace ℂ ((Fin m × ιAnc × ιVal) × Bool) →ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin m × ιAnc × ιVal) × Bool) where
  toLinearMap :=
    { toFun := fun ψ => (WithLp.toLp 2 fun p : (Fin m × ιAnc × ιVal) × Bool =>
        let v := p.1.2.2
        match p.2 with
        | false =>
            (Real.sqrt (1 - y v) : ℂ) * ψ.ofLp (p.1, false) +
              (Real.sqrt (y v) : ℂ) * ψ.ofLp (p.1, true)
        | true =>
            -(Real.sqrt (y v) : ℂ) * ψ.ofLp (p.1, false) +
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
            (Real.sqrt (1 - y v) : ℂ) * ψ.ofLp (p.1, false) +
              (Real.sqrt (y v) : ℂ) * ψ.ofLp (p.1, true)
        | true =>
            -(Real.sqrt (y v) : ℂ) * ψ.ofLp (p.1, false) +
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
      simp only [hnorm, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul,
        sub_zero, add_zero]
      have hcalc :
          (-s * a0.re + c * a1.re) ^ 2 + (-s * a0.im + c * a1.im) ^ 2 +
            ((c * a0.re + s * a1.re) ^ 2 + (c * a0.im + s * a1.im) ^ 2) =
          (c ^ 2 + s ^ 2) * (a1.re ^ 2 + a1.im ^ 2 + (a0.re ^ 2 + a0.im ^ 2)) := by ring
      rw [hcalc, hcs, one_mul]
    nlinarith [norm_nonneg ψ, norm_nonneg out]

theorem liftControlledRotationInv_apply_false {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [Fintype ιVal]
    (y : ιVal → ℝ) (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ v, y v ≤ 1)
    (ψ : EuclideanSpace ℂ ((Fin m × ιAnc × ιVal) × Bool)) (w : Fin m × ιAnc × ιVal) :
    (liftControlledRotationInv (m := m) (ιAnc := ιAnc) y hy0 hy1 ψ).ofLp (w, false) =
      (Real.sqrt (1 - y w.2.2) : ℂ) * ψ.ofLp (w, false) +
        (Real.sqrt (y w.2.2) : ℂ) * ψ.ofLp (w, true) := by
  rfl

theorem liftControlledRotationInv_apply_true {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [Fintype ιVal]
    (y : ιVal → ℝ) (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ v, y v ≤ 1)
    (ψ : EuclideanSpace ℂ ((Fin m × ιAnc × ιVal) × Bool)) (w : Fin m × ιAnc × ιVal) :
    (liftControlledRotationInv (m := m) (ιAnc := ιAnc) y hy0 hy1 ψ).ofLp (w, true) =
      -(Real.sqrt (y w.2.2) : ℂ) * ψ.ofLp (w, false) +
        (Real.sqrt (1 - y w.2.2) : ℂ) * ψ.ofLp (w, true) := by
  rfl

theorem liftControlledRotationInv_comp {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [Fintype ιVal]
    (y : ιVal → ℝ) (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ v, y v ≤ 1) :
    (liftControlledRotationInv (m := m) (ιAnc := ιAnc) y hy0 hy1).comp
      (liftControlledRotation (m := m) (ιAnc := ιAnc) y hy0 hy1) = LinearIsometry.id := by
  ext ψ ⟨w, b⟩
  set v := w.2.2
  have hcs : ((Real.sqrt (1 - y v) : ℂ) ^ 2 + (Real.sqrt (y v) : ℂ) ^ 2) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.sq_sqrt (by linarith [hy1 v]), Real.sq_sqrt (hy0 v)]
    norm_num
  cases b
  · simp only [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.id_apply,
      liftControlledRotationInv_apply_false, liftControlledRotation_apply_false,
      liftControlledRotation_apply_true]
    linear_combination ψ.ofLp (w, false) * hcs
  · simp only [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.id_apply,
      liftControlledRotationInv_apply_true, liftControlledRotation_apply_false,
      liftControlledRotation_apply_true]
    linear_combination ψ.ofLp (w, true) * hcs

theorem liftControlledRotation_comp_inv {m : ℕ} {ιAnc ιVal : Type*}
    [Fintype ιAnc] [Fintype ιVal]
    (y : ιVal → ℝ) (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ v, y v ≤ 1) :
    (liftControlledRotation (m := m) (ιAnc := ιAnc) y hy0 hy1).comp
      (liftControlledRotationInv (m := m) (ιAnc := ιAnc) y hy0 hy1) = LinearIsometry.id := by
  ext ψ ⟨w, b⟩
  set v := w.2.2
  have hcs : ((Real.sqrt (1 - y v) : ℂ) ^ 2 + (Real.sqrt (y v) : ℂ) ^ 2) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.sq_sqrt (by linarith [hy1 v]), Real.sq_sqrt (hy0 v)]
    norm_num
  cases b
  · simp only [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.id_apply,
      liftControlledRotation_apply_false, liftControlledRotationInv_apply_false,
      liftControlledRotationInv_apply_true]
    linear_combination ψ.ofLp (w, false) * hcs
  · simp only [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.id_apply,
      liftControlledRotation_apply_true, liftControlledRotationInv_apply_false,
      liftControlledRotationInv_apply_true]
    linear_combination ψ.ofLp (w, true) * hcs

/-! ### Compiling a streaming state-preparation pair `(W, W†)` into streaming QAE -/

/-- Apply a unitary `U` on `ι` controlled by predicate `cond : κ → Bool` on the first register of
`κ × ι`. -/
noncomputable def ctrlRight {κ ι : Type*} [Fintype κ] [Fintype ι]
    (cond : κ → Bool) (U : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (κ × ι) →ₗᵢ[ℂ] EuclideanSpace ℂ (κ × ι) where
  toLinearMap :=
    { toFun := fun ψ => (WithLp.toLp 2 fun p : κ × ι =>
        if cond p.1 then (U (WithLp.toLp 2 fun x => ψ.ofLp (p.1, x))).ofLp p.2
        else ψ.ofLp p : EuclideanSpace ℂ (κ × ι))
      map_add' := fun u v => by
        ext ⟨k, x⟩
        simp only [WithLp.ofLp_add, Pi.add_apply]
        change (if cond k = true then
            (U (WithLp.toLp 2 fun y => u.ofLp (k, y) + v.ofLp (k, y))).ofLp x
          else u.ofLp (k, x) + v.ofLp (k, x)) = _
        have hadd : (WithLp.toLp 2 fun y => u.ofLp (k, y) + v.ofLp (k, y) : EuclideanSpace ℂ ι) =
            (WithLp.toLp 2 fun y => u.ofLp (k, y)) + (WithLp.toLp 2 fun y => v.ofLp (k, y)) := rfl
        split_ifs
        · rw [hadd, map_add, WithLp.ofLp_add, Pi.add_apply]
        · rfl
      map_smul' := fun c v => by
        ext ⟨k, x⟩
        simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
        change (if cond k = true then
            (U (WithLp.toLp 2 fun y => c • v.ofLp (k, y))).ofLp x
          else c • v.ofLp (k, x)) = _
        have hsm : (WithLp.toLp 2 fun y => c • v.ofLp (k, y) : EuclideanSpace ℂ ι) =
            c • (WithLp.toLp 2 fun y => v.ofLp (k, y)) := rfl
        split_ifs
        · rw [hsm, map_smul, WithLp.ofLp_smul, Pi.smul_apply]
        · rfl }
  norm_map' := fun ψ => by
    let out : EuclideanSpace ℂ (κ × ι) := WithLp.toLp 2 fun p =>
      if cond p.1 then (U (WithLp.toLp 2 fun x => ψ.ofLp (p.1, x))).ofLp p.2 else ψ.ofLp p
    change ‖out‖ = ‖ψ‖
    have hsq : ‖out‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hc : cond k = true
      · simp only [out, hc, ↓reduceIte]
        have h1 : ∑ x : ι, ‖(U (WithLp.toLp 2 fun y => ψ.ofLp (k, y))).ofLp x‖ ^ 2 =
            ‖U (WithLp.toLp 2 fun y => ψ.ofLp (k, y))‖ ^ 2 :=
          (EuclideanSpace.norm_sq_eq _).symm
        rw [h1, U.norm_map, EuclideanSpace.norm_sq_eq]
      · simp [out, hc]
    nlinarith [norm_nonneg ψ, norm_nonneg out]

/-- Apply `QFT_M† ⊗ I` to `ZMod M × ι`. -/
noncomputable def invQftLeft (M : ℕ) [NeZero M] (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ (ZMod M × ι) →ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod M × ι) where
  toLinearMap :=
    { toFun := fun ψ => (WithLp.toLp 2 fun p : ZMod M × ι =>
        ∑ k : ZMod M,
          star (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) p.1 k * ψ.ofLp (k, p.2) :
        EuclideanSpace ℂ (ZMod M × ι))
      map_add' := fun u v => by
        ext ⟨y, x⟩
        simp only [WithLp.ofLp_add, Pi.add_apply]
        change ∑ k : ZMod M, _ * (u.ofLp (k, x) + v.ofLp (k, x)) = _
        simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext ⟨y, x⟩
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        change ∑ k : ZMod M, _ * (c * v.ofLp (k, x)) = c * ∑ k : ZMod M, _ * v.ofLp (k, x)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  norm_map' := fun ψ => by
    let U : Matrix (ZMod M) (ZMod M) ℂ := star (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ)
    have hUunit : star U * U = 1 := by
      simp only [U, star_star]
      exact Matrix.mem_unitaryGroup_iff.mp (Cslib.Quantum.qft M).2
    let out : EuclideanSpace ℂ (ZMod M × ι) := WithLp.toLp 2 fun p =>
      ∑ k : ZMod M, U p.1 k * ψ.ofLp (k, p.2)
    change ‖out‖ = ‖ψ‖
    have hsq : ‖out‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_comm (s := (Finset.univ : Finset (ZMod M)))]
      refine Finset.sum_congr rfl fun x _ => ?_
      let v : ZMod M → ℂ := fun k => ψ.ofLp (k, x)
      have hinner : dotProduct (star (U *ᵥ v)) (U *ᵥ v) = dotProduct (star v) v := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        have hU' : Uᴴ * U = 1 := hUunit
        rw [hU', Matrix.vecMul_one]
      have hre := congrArg Complex.re hinner
      have hdot : ∀ w : ZMod M → ℂ, (dotProduct (star w) w).re = ∑ k : ZMod M, ‖w k‖ ^ 2 := by
        intro w
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hdot, hdot] at hre
      exact hre
    nlinarith [norm_nonneg ψ, norm_nonneg out]

private theorem ctrlRight_comp {κ ι : Type*} [Fintype κ] [Fintype ι]
    (cond : κ → Bool) (U V : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    (ctrlRight cond U).comp (ctrlRight cond V) = ctrlRight cond (U.comp V) := by
  ext ψ ⟨k, x⟩
  change (if cond k = true then
      (U (WithLp.toLp 2 fun y =>
        if cond k = true then (V (WithLp.toLp 2 fun z => ψ.ofLp (k, z))).ofLp y
        else ψ.ofLp (k, y))).ofLp x
    else (if cond k = true then (V (WithLp.toLp 2 fun z => ψ.ofLp (k, z))).ofLp x
      else ψ.ofLp (k, x))) =
    (if cond k = true then
      (U (V (WithLp.toLp 2 fun z => ψ.ofLp (k, z)))).ofLp x
    else ψ.ofLp (k, x))
  by_cases hc : cond k = true
  · simp only [hc, ↓reduceIte]
  · simp [hc]

private theorem ctrlRight_id {κ ι : Type*} [Fintype κ] [Fintype ι] (cond : κ → Bool) :
    ctrlRight cond (LinearIsometry.id : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι) =
      LinearIsometry.id := by
  ext ψ ⟨k, x⟩
  change (if cond k = true then ψ.ofLp (k, x) else ψ.ofLp (k, x)) = ψ.ofLp (k, x)
  split_ifs <;> rfl

/-- Uniform superposition `(1 / √M) ∑_k |k, z₀⟩` used as the initial state of streaming QAE. -/
noncomputable def qaeInitState (M : ℕ) {ι : Type*} [DecidableEq ι]
    (z₀ : ι) : EuclideanSpace ℂ (ZMod M × ι) :=
  WithLp.toLp 2 fun p =>
    if p.2 = z₀ then ((Real.sqrt M : ℂ)⁻¹) else 0

theorem norm_qaeInitState (M : ℕ) [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) : ‖qaeInitState M z₀‖ = 1 := by
  have hMpos : 0 < M := NeZero.pos M
  have hsq : ‖qaeInitState M z₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner : ∀ k : ZMod M, ∑ x : ι, ‖(qaeInitState M z₀).ofLp (k, x)‖ ^ 2 = (M : ℝ)⁻¹ := by
      intro k
      rw [Finset.sum_eq_single z₀]
      · change ‖if z₀ = z₀ then ((Real.sqrt M : ℂ)⁻¹) else 0‖ ^ 2 = (M : ℝ)⁻¹
        simp only [↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
      · intro x _ hx
        change ‖if x = z₀ then ((Real.sqrt M : ℂ)⁻¹) else 0‖ ^ 2 = 0
        simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hMpos.ne')
  nlinarith [norm_nonneg (qaeInitState M z₀)]

/-- **Streaming QAE Compiler**: given a multi-pass state-preparation unitary `W` (`pW > 0` passes)
and its multi-pass inverse `Winv` (`pW` passes) on workspace `ι`, a precision grid size `M ≥ 1`
(`M ≤ 2 ^ qM`), and a good-state predicate `good : ι → Bool`, compiles a genuine
`(2 * M - 1) * pW`-pass `QuantumStreamAlg` on `ZMod M × ι` (`qM + W.qubits` qubits):
- Passes `0 .. pW - 1`: `I ⊗ W` (prepares `(1/√M) ∑_k |k⟩ ⊗ ψ`);
- For `j = 0 .. M - 2`: `2 * pW` passes implementing controlled-`Q` when `j < k.val`
  (applying `S_χ` then `Winv` then `reflectAbout |z₀⟩` then `W`);
- Final `postPass`: `QFT_M† ⊗ I`. -/
@[expose] noncomputable def qaeStreamAlg {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (M qM : ℕ) [NeZero M] (hMqM : M ≤ 2 ^ qM)
    (W Winv : QuantumStreamUnitary α ι) (hpW : 0 < W.passes)
    (hpasses_eq : Winv.passes = W.passes) (hlen_eq : Winv.streamLen = W.streamLen)
    (z₀ : ι) (good : ι → Bool) :
    QuantumStreamAlg α (ZMod M × ι) ℝ where
  passes := (2 * M - 1) * W.passes
  streamLen := W.streamLen
  qubits := qM + W.qubits
  card_le_two_pow := by
    rw [Fintype.card_prod, ZMod.card, pow_add]
    exact Nat.mul_le_mul hMqM W.card_le_two_pow
  stepUnitary p j a :=
    let blk := p.val / W.passes
    let sub := p.val % W.passes
    have hsub : sub < W.passes := Nat.mod_lt _ hpW
    if blk = 0 then
      ctrlRight (fun _ : ZMod M => true) (W.stepUnitary ⟨sub, hsub⟩ j a)
    else
      let itr := (blk - 1) / 2
      let cond : ZMod M → Bool := fun k => decide (itr < k.val)
      if (blk - 1) % 2 = 0 then
        let uStep := Winv.stepUnitary ⟨sub, hpasses_eq.symm ▸ hsub⟩ (hlen_eq.symm ▸ j) a
        if sub = 0 ∧ j.val = 0 then
          ctrlRight cond (uStep.comp (phaseFlipGood good))
        else
          ctrlRight cond uStep
      else
        let uStep := W.stepUnitary ⟨sub, hsub⟩ j a
        ctrlRight cond uStep
  postPass p :=
    let blk := p.val / W.passes
    let sub := p.val % W.passes
    have hsub : sub < W.passes := Nat.mod_lt _ hpW
    let base : EuclideanSpace ℂ (ZMod M × ι) →ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod M × ι) :=
      if blk = 0 then
        ctrlRight (fun _ : ZMod M => true) (W.postPass ⟨sub, hsub⟩)
      else
        let itr := (blk - 1) / 2
        let cond : ZMod M → Bool := fun k => decide (itr < k.val)
        if (blk - 1) % 2 = 0 then
          let uPost := Winv.postPass ⟨sub, hpasses_eq.symm ▸ hsub⟩
          if sub + 1 = W.passes then
            ctrlRight cond
              ((reflectAbout (Cslib.Quantum.ket z₀) (Cslib.Quantum.norm_ket z₀)).comp uPost)
          else
            ctrlRight cond uPost
        else
          ctrlRight cond (W.postPass ⟨sub, hsub⟩)
    if p.val + 1 = (2 * M - 1) * W.passes then
      (invQftLeft M ι).comp base
    else
      base
  initState := qaeInitState M z₀
  norm_initState := norm_qaeInitState M z₀
  decode := fun p => qaeEstimate M p.1

private theorem qaeStreamAlg_runPass_blk0 {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (M qM : ℕ) [NeZero M] (hMqM : M ≤ 2 ^ qM)
    (W Winv : QuantumStreamUnitary α ι) (hpW : 0 < W.passes)
    (hpasses_eq : Winv.passes = W.passes) (hlen_eq : Winv.streamLen = W.streamLen)
    (z₀ : ι) (good : ι → Bool) (A : Fin W.streamLen → α)
    (s : ℕ) (hs : s < W.passes) (hnotlast : s + 1 ≠ (2 * M - 1) * W.passes) :
    let Qalg := qaeStreamAlg M qM hMqM W Winv hpW hpasses_eq hlen_eq z₀ good
    have hsQ : s < Qalg.passes := by
      change s < (2 * M - 1) * W.passes
      have hM : 1 ≤ M := NeZero.one_le
      have : 1 ≤ 2 * M - 1 := by omega
      calc s < W.passes := hs
        _ = 1 * W.passes := (one_mul _).symm
        _ ≤ (2 * M - 1) * W.passes := Nat.mul_le_mul_right _ this
    Qalg.runPass ⟨s, hsQ⟩ A =
      ctrlRight (fun _ : ZMod M => true) (W.runPass ⟨s, hs⟩ A) := by
  intro Qalg hsQ
  let A' : Fin Qalg.streamLen → α := A
  change Qalg.runPass ⟨s, hsQ⟩ A' = _
  have hdiv : s / W.passes = 0 := Nat.div_eq_of_lt hs
  have hmod : s % W.passes = s := Nat.mod_eq_of_lt hs
  rw [Qalg.runPass_eq_postPass_comp ⟨s, hsQ⟩ A', W.runPass_eq_postPass_comp ⟨s, hs⟩ A]
  have hpref : ∀ (k : ℕ) (hk : k ≤ W.streamLen),
      have hkQ : k ≤ Qalg.streamLen := hk
      Qalg.runPassPrefix ⟨s, hsQ⟩ A' k hkQ =
      ctrlRight (fun _ : ZMod M => true) (W.runPassPrefix ⟨s, hs⟩ A k hk) := by
    intro k hk hkQ
    induction k with
    | zero =>
      rw [Qalg.runPassPrefix_zero ⟨s, hsQ⟩ A' hkQ, W.runPassPrefix_zero ⟨s, hs⟩ A hk]
      exact (ctrlRight_id _).symm
    | succ k ih =>
      rw [Qalg.runPassPrefix_succ ⟨s, hsQ⟩ A' k hkQ, W.runPassPrefix_succ ⟨s, hs⟩ A k hk,
        ih (Nat.le_of_succ_le hk)]
      have hstep :
          Qalg.stepUnitary ⟨s, hsQ⟩ ⟨k, hkQ⟩ (A' ⟨k, hkQ⟩) =
          ctrlRight (fun _ : ZMod M => true) (W.stepUnitary ⟨s, hs⟩ ⟨k, hk⟩ (A ⟨k, hk⟩)) := by
        simp [Qalg, A', qaeStreamAlg, hdiv, hmod]
      rw [hstep, ctrlRight_comp]
  rw [show Qalg.runPassPrefix ⟨s, hsQ⟩ A' Qalg.streamLen le_rfl =
      Qalg.runPassPrefix ⟨s, hsQ⟩ A' W.streamLen le_rfl from rfl,
    hpref W.streamLen le_rfl]
  have hpost :
      Qalg.postPass ⟨s, hsQ⟩ =
      ctrlRight (fun _ : ZMod M => true) (W.postPass ⟨s, hs⟩) := by
    simp [Qalg, qaeStreamAlg, hdiv, hmod, hnotlast]
  rw [hpost, ctrlRight_comp]

private theorem fin_cast_eqRec {a b : ℕ} (h : a = b) (k : ℕ) (hk : k < a) :
    (h ▸ (⟨k, hk⟩ : Fin a) : Fin b) = ⟨k, h ▸ hk⟩ := by
  subst h; rfl

private theorem fin_cast_eqRec_symm {a b : ℕ} (h : b = a) (k : ℕ) (hk : k < a) :
    (h ▸ (⟨k, h.symm ▸ hk⟩ : Fin b) : Fin a) = ⟨k, hk⟩ := by
  subst h; rfl

private theorem qaeStreamAlg_runPass_even {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (M qM : ℕ) [NeZero M] (hMqM : M ≤ 2 ^ qM)
    (W Winv : QuantumStreamUnitary α ι) (hpW : 0 < W.passes)
    (hpasses_eq : Winv.passes = W.passes) (hlen_eq : Winv.streamLen = W.streamLen)
    (hlen_pos : 0 < W.streamLen)
    (z₀ : ι) (good : ι → Bool) (A : Fin W.streamLen → α)
    (itr s : ℕ) (hitr : itr + 1 < M) (hs : s < W.passes) :
    let Qalg := qaeStreamAlg M qM hMqM W Winv hpW hpasses_eq hlen_eq z₀ good
    let pIdx := (1 + 2 * itr) * W.passes + s
    have hpLt : pIdx < Qalg.passes := by
      change pIdx < (2 * M - 1) * W.passes
      have : 1 + 2 * itr + 1 ≤ 2 * M - 1 := by omega
      calc pIdx < (1 + 2 * itr) * W.passes + W.passes := Nat.add_lt_add_left hs _
        _ = (1 + 2 * itr + 1) * W.passes := by ring
        _ ≤ (2 * M - 1) * W.passes := Nat.mul_le_mul_right _ this
    Qalg.runPass ⟨pIdx, hpLt⟩ A =
    ctrlRight (fun k : ZMod M => decide (itr < k.val))
      ((if s + 1 = W.passes then
          reflectAbout (Cslib.Quantum.ket z₀) (Cslib.Quantum.norm_ket z₀)
        else LinearIsometry.id).comp
        ((Winv.runPass ⟨s, hpasses_eq.symm ▸ hs⟩ (fun j => A (hlen_eq ▸ j))).comp
          (if s = 0 then phaseFlipGood good else LinearIsometry.id))) := by
  intro Qalg pIdx hpLt
  let A' : Fin Qalg.streamLen → α := A
  change Qalg.runPass ⟨pIdx, hpLt⟩ A' = _
  have hdiv : pIdx / W.passes = 1 + 2 * itr := by
    simp only [pIdx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpW, Nat.div_eq_of_lt hs, zero_add]
  have hmod : pIdx % W.passes = s := by
    simp only [pIdx]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hnotlast : pIdx + 1 ≠ (2 * M - 1) * W.passes := by
    have h1 : 1 + 2 * itr + 1 < 2 * M - 1 := by omega
    have h2 : pIdx + 1 ≤ (1 + 2 * itr + 1) * W.passes := by
      have : s + 1 ≤ W.passes := hs
      calc pIdx + 1 = (1 + 2 * itr) * W.passes + (s + 1) := by ring
        _ ≤ (1 + 2 * itr) * W.passes + W.passes := Nat.add_le_add_left this _
        _ = (1 + 2 * itr + 1) * W.passes := by ring
    have h3 : (1 + 2 * itr + 1) * W.passes < (2 * M - 1) * W.passes :=
      Nat.mul_lt_mul_of_pos_right h1 hpW
    omega
  have hblk_ne : 1 + 2 * itr ≠ 0 := by omega
  have hpar : (1 + 2 * itr - 1) % 2 = 0 := by omega
  have hitr_eq : (1 + 2 * itr - 1) / 2 = itr := by omega
  let cond : ZMod M → Bool := fun k => decide (itr < k.val)
  rw [Qalg.runPass_eq_postPass_comp ⟨pIdx, hpLt⟩ A',
    Winv.runPass_eq_postPass_comp ⟨s, hpasses_eq.symm ▸ hs⟩ (fun j => A (hlen_eq ▸ j))]
  have hpref : ∀ (k : ℕ) (hk : k ≤ W.streamLen),
      have hkQ : k ≤ Qalg.streamLen := hk
      Qalg.runPassPrefix ⟨pIdx, hpLt⟩ A' k hkQ =
      ctrlRight cond
        ((Winv.runPassPrefix ⟨s, hpasses_eq.symm ▸ hs⟩ (fun j => A (hlen_eq ▸ j)) k
          (hlen_eq.symm ▸ hk)).comp
          (if s = 0 ∧ 0 < k then phaseFlipGood good else LinearIsometry.id)) := by
    intro k hk hkQ
    induction k with
    | zero =>
      rw [Qalg.runPassPrefix_zero ⟨pIdx, hpLt⟩ A' hkQ,
        Winv.runPassPrefix_zero ⟨s, hpasses_eq.symm ▸ hs⟩ (fun j => A (hlen_eq ▸ j))
          (hlen_eq.symm ▸ hk)]
      simp only [lt_irrefl, and_false, ↓reduceIte, LinearIsometry.comp_id]
      exact (ctrlRight_id _).symm
    | succ k ih =>
      rw [Qalg.runPassPrefix_succ ⟨pIdx, hpLt⟩ A' k hkQ,
        Winv.runPassPrefix_succ ⟨s, hpasses_eq.symm ▸ hs⟩ (fun j => A (hlen_eq ▸ j)) k
          (hlen_eq.symm ▸ hk),
        ih (Nat.le_of_succ_le hk)]
      have hstep :
          Qalg.stepUnitary ⟨pIdx, hpLt⟩ ⟨k, hkQ⟩ (A' ⟨k, hkQ⟩) =
          ctrlRight cond
            ((Winv.stepUnitary ⟨s, hpasses_eq.symm ▸ hs⟩ ⟨k, hlen_eq.symm ▸ hk⟩ (A ⟨k, hk⟩)).comp
              (if s = 0 ∧ k = 0 then phaseFlipGood good else LinearIsometry.id)) := by
        simp only [Qalg, A', qaeStreamAlg, hdiv, hmod, hblk_ne, ↓reduceIte, hpar, hitr_eq]
        have heq_j : (hlen_eq.symm ▸ (⟨k, hk⟩ : Fin W.streamLen) : Fin Winv.streamLen) =
            ⟨k, hlen_eq.symm ▸ hk⟩ :=
          fin_cast_eqRec hlen_eq.symm k hk
        rw [heq_j]
        split_ifs with h0
        · rfl
        · rw [LinearIsometry.comp_id]
      have hAeq : A (hlen_eq ▸ (⟨k, hlen_eq.symm ▸ hk⟩ : Fin Winv.streamLen)) = A ⟨k, hk⟩ := by
        rw [fin_cast_eqRec_symm hlen_eq k hk]
      rw [hstep, ctrlRight_comp, ← hAeq]
      congr 1
      by_cases hk0 : k = 0
      · subst hk0
        rw [Winv.runPassPrefix_zero]
        by_cases hs0 : s = 0
        · simp [hs0]
        · simp [hs0]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        by_cases hs0 : s = 0
        · simp [hs0, hk0, hkpos, LinearIsometry.comp_assoc]
        · simp [hs0, hk0, hkpos]
  rw [show Qalg.runPassPrefix ⟨pIdx, hpLt⟩ A' Qalg.streamLen le_rfl =
      Qalg.runPassPrefix ⟨pIdx, hpLt⟩ A' W.streamLen le_rfl from rfl,
    hpref W.streamLen le_rfl]
  simp only [hlen_pos, and_true]
  have hpost :
      Qalg.postPass ⟨pIdx, hpLt⟩ =
      ctrlRight cond
        ((if s + 1 = W.passes then
            reflectAbout (Cslib.Quantum.ket z₀) (Cslib.Quantum.norm_ket z₀)
          else LinearIsometry.id).comp (Winv.postPass ⟨s, hpasses_eq.symm ▸ hs⟩)) := by
    have h1 : Qalg.postPass ⟨pIdx, hpLt⟩ =
        if s + 1 = W.passes then
          ctrlRight cond
            ((reflectAbout (Cslib.Quantum.ket z₀) (Cslib.Quantum.norm_ket z₀)).comp
              (Winv.postPass ⟨s, hpasses_eq.symm ▸ hs⟩))
        else
          ctrlRight cond (Winv.postPass ⟨s, hpasses_eq.symm ▸ hs⟩) := by
      change (if pIdx + 1 = (2 * M - 1) * W.passes then _ else _) = _
      simp only [hnotlast, ↓reduceIte, hdiv, hmod, hblk_ne, hpar, hitr_eq, cond]
    rw [h1]
    split_ifs
    · rfl
    · rw [LinearIsometry.id_comp]
  rw [hpost, ctrlRight_comp]
  congr 1
  have hlen_congr :
      Winv.runPassPrefix ⟨s, hpasses_eq.symm ▸ hs⟩ (fun j => A (hlen_eq ▸ j)) W.streamLen
          (hlen_eq.symm ▸ le_rfl) =
        Winv.runPassPrefix ⟨s, hpasses_eq.symm ▸ hs⟩ (fun j => A (hlen_eq ▸ j)) Winv.streamLen
          le_rfl :=
    Winv.runPassPrefix_congr _ _ _ _ hlen_eq.symm
  rw [hlen_congr, LinearIsometry.comp_assoc, LinearIsometry.comp_assoc]

private theorem qaeStreamAlg_runPass_odd {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (M qM : ℕ) [NeZero M] (hMqM : M ≤ 2 ^ qM)
    (W Winv : QuantumStreamUnitary α ι) (hpW : 0 < W.passes)
    (hpasses_eq : Winv.passes = W.passes) (hlen_eq : Winv.streamLen = W.streamLen)
    (z₀ : ι) (good : ι → Bool) (A : Fin W.streamLen → α)
    (itr s : ℕ) (hitr : itr + 1 < M) (hs : s < W.passes) :
    let Qalg := qaeStreamAlg M qM hMqM W Winv hpW hpasses_eq hlen_eq z₀ good
    let pIdx := (2 + 2 * itr) * W.passes + s
    have hpLt : pIdx < Qalg.passes := by
      change pIdx < (2 * M - 1) * W.passes
      have : 2 + 2 * itr + 1 ≤ 2 * M - 1 := by omega
      calc pIdx < (2 + 2 * itr) * W.passes + W.passes := Nat.add_lt_add_left hs _
        _ = (2 + 2 * itr + 1) * W.passes := by ring
        _ ≤ (2 * M - 1) * W.passes := Nat.mul_le_mul_right _ this
    Qalg.runPass ⟨pIdx, hpLt⟩ A =
    (if pIdx + 1 = (2 * M - 1) * W.passes then invQftLeft M ι else LinearIsometry.id).comp
      (ctrlRight (fun k : ZMod M => decide (itr < k.val)) (W.runPass ⟨s, hs⟩ A)) := by
  intro Qalg pIdx hpLt
  let A' : Fin Qalg.streamLen → α := A
  change Qalg.runPass ⟨pIdx, hpLt⟩ A' = _
  have hdiv : pIdx / W.passes = 2 + 2 * itr := by
    simp only [pIdx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpW, Nat.div_eq_of_lt hs, zero_add]
  have hmod : pIdx % W.passes = s := by
    simp only [pIdx]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hblk_ne : 2 + 2 * itr ≠ 0 := by omega
  have hpar : (2 + 2 * itr - 1) % 2 ≠ 0 := by omega
  have hitr_eq : (2 + 2 * itr - 1) / 2 = itr := by omega
  let cond : ZMod M → Bool := fun k => decide (itr < k.val)
  rw [Qalg.runPass_eq_postPass_comp ⟨pIdx, hpLt⟩ A', W.runPass_eq_postPass_comp ⟨s, hs⟩ A]
  have hpref : ∀ (k : ℕ) (hk : k ≤ W.streamLen),
      have hkQ : k ≤ Qalg.streamLen := hk
      Qalg.runPassPrefix ⟨pIdx, hpLt⟩ A' k hkQ =
      ctrlRight cond (W.runPassPrefix ⟨s, hs⟩ A k hk) := by
    intro k hk hkQ
    induction k with
    | zero =>
      rw [Qalg.runPassPrefix_zero ⟨pIdx, hpLt⟩ A' hkQ, W.runPassPrefix_zero ⟨s, hs⟩ A hk]
      exact (ctrlRight_id _).symm
    | succ k ih =>
      rw [Qalg.runPassPrefix_succ ⟨pIdx, hpLt⟩ A' k hkQ, W.runPassPrefix_succ ⟨s, hs⟩ A k hk,
        ih (Nat.le_of_succ_le hk)]
      have hstep :
          Qalg.stepUnitary ⟨pIdx, hpLt⟩ ⟨k, hkQ⟩ (A' ⟨k, hkQ⟩) =
          ctrlRight cond (W.stepUnitary ⟨s, hs⟩ ⟨k, hk⟩ (A ⟨k, hk⟩)) := by
        simp only [Qalg, A', qaeStreamAlg, hdiv, hmod, hblk_ne, ↓reduceIte, hpar, hitr_eq, cond]
      rw [hstep, ctrlRight_comp]
  rw [show Qalg.runPassPrefix ⟨pIdx, hpLt⟩ A' Qalg.streamLen le_rfl =
      Qalg.runPassPrefix ⟨pIdx, hpLt⟩ A' W.streamLen le_rfl from rfl,
    hpref W.streamLen le_rfl]
  have hpost :
      Qalg.postPass ⟨pIdx, hpLt⟩ =
      (if pIdx + 1 = (2 * M - 1) * W.passes then invQftLeft M ι else LinearIsometry.id).comp
        (ctrlRight cond (W.postPass ⟨s, hs⟩)) := by
    simp only [Qalg, qaeStreamAlg, hdiv, hmod, hblk_ne, ↓reduceIte, hpar, hitr_eq]
    split_ifs <;> simp [LinearIsometry.id_comp, cond]
  rw [hpost, LinearIsometry.comp_assoc, ctrlRight_comp]

/-- **Exact faithfulness of `qaeStreamAlg`**: if `W` prepares `ψ = W.run A |z₀⟩` and `Winv` inverts
`W` on an invariant subspace `P` containing `|z₀⟩` and closed under `W`, `Winv`, `phaseFlipGood`,
and `reflectAbout |z₀⟩`, then for `M ≥ 2` the compiled streaming algorithm `qaeStreamAlg` produces
the exact QAE state `qaeState M ψ hψ good` and hence the exact `qaeSingleShotPMF` distribution. -/
theorem qaeStreamAlg_outputPMF_eq {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (M qM : ℕ) [NeZero M] (hM2 : 2 ≤ M) (hMqM : M ≤ 2 ^ qM)
    (W Winv : QuantumStreamUnitary α ι) (hpW : 0 < W.passes)
    (hpasses_eq : Winv.passes = W.passes) (hlen_eq : Winv.streamLen = W.streamLen)
    (hlen_pos : 0 < W.streamLen)
    (z₀ : ι) (good : ι → Bool) (A : Fin W.streamLen → α)
    (P : EuclideanSpace ℂ ι → Prop)
    (hP_z₀ : P (Cslib.Quantum.ket z₀))
    (hP_W : ∀ v, P v → P (W.run A v))
    (hP_Winv : ∀ v, P v → P (Winv.run (fun j => A (hlen_eq ▸ j)) v))
    (hP_flip : ∀ v, P v → P (phaseFlipGood good v))
    (hP_refl : ∀ v, P v → P (reflectAbout (Cslib.Quantum.ket z₀) (Cslib.Quantum.norm_ket z₀) v))
    (hinv : ∀ v, P v → W.run A (Winv.run (fun j => A (hlen_eq ▸ j)) v) = v)
    (ψ : EuclideanSpace ℂ ι) (hψ_eq : W.run A (Cslib.Quantum.ket z₀) = ψ)
    (hψ : ‖ψ‖ = 1) :
    (qaeStreamAlg M qM hMqM W Winv hpW hpasses_eq hlen_eq z₀ good).outputPMF A =
      qaeSingleShotPMF M ψ hψ good := by
  let Qalg := qaeStreamAlg M qM hMqM W Winv hpW hpasses_eq hlen_eq z₀ good
  let A' : Fin Qalg.streamLen → α := A
  change Qalg.outputPMF A' = _
  let Wop := W.run A
  let WinvOp := Winv.run (fun j => A (hlen_eq ▸ j))
  let Qop := Wop.comp
    ((reflectAbout (Cslib.Quantum.ket z₀) (Cslib.Quantum.norm_ket z₀)).comp
      (WinvOp.comp (phaseFlipGood good)))
  have hQop_eq : ∀ v, P v → Qop v = groverIterate ψ hψ good v := by
    intro v hv
    have hv1 : P (phaseFlipGood good v) := hP_flip v hv
    have hinv_v : Wop (WinvOp (phaseFlipGood good v)) = phaseFlipGood good v := hinv _ hv1
    have hinner : ⟪Cslib.Quantum.ket z₀, WinvOp (phaseFlipGood good v)⟫_ℂ =
        ⟪ψ, phaseFlipGood good v⟫_ℂ := by
      calc ⟪Cslib.Quantum.ket z₀, WinvOp (phaseFlipGood good v)⟫_ℂ
          = ⟪Wop (Cslib.Quantum.ket z₀), Wop (WinvOp (phaseFlipGood good v))⟫_ℂ :=
            (Wop.inner_map_map _ _).symm
        _ = ⟪ψ, phaseFlipGood good v⟫_ℂ := by rw [hψ_eq, hinv_v]
    rw [groverIterate_apply]
    simp only [Qop, LinearIsometry.coe_comp, Function.comp_apply,
      reflectAbout_apply, map_sub, map_smul, hinv_v, hinner]
    rw [hψ_eq]
  have hQpow_eq : ∀ k : ℕ, P ((Qop ^ k) ψ) ∧ (Qop ^ k) ψ = ((groverIterate ψ hψ good) ^ k) ψ := by
    intro k
    induction k with
    | zero =>
      refine ⟨hψ_eq ▸ hP_W _ hP_z₀, rfl⟩
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change P (Qop ((Qop ^ k) ψ)) ∧ Qop ((Qop ^ k) ψ) =
        groverIterate ψ hψ good (((groverIterate ψ hψ good) ^ k) ψ)
      have hPnext : P (Qop ((Qop ^ k) ψ)) :=
        hP_W _ (hP_refl _ (hP_Winv _ (hP_flip _ ih.1)))
      exact ⟨hPnext, by rw [hQop_eq _ ih.1, ih.2]⟩
  -- Helper: running the first `W.passes` passes applies `ctrlRight true Wop`.
  have hblk0 :
      Qalg.runPassesPrefix A' W.passes (by
        change W.passes ≤ (2 * M - 1) * W.passes
        have : 1 ≤ 2 * M - 1 := by omega
        calc W.passes = 1 * W.passes := (one_mul _).symm
          _ ≤ (2 * M - 1) * W.passes := Nat.mul_le_mul_right _ this) =
      ctrlRight (fun _ : ZMod M => true) Wop := by
    have hrec : ∀ (s : ℕ) (hs : s ≤ W.passes),
        have hsQ : s ≤ Qalg.passes := by
          change s ≤ (2 * M - 1) * W.passes
          have : 1 ≤ 2 * M - 1 := by omega
          calc s ≤ W.passes := hs
            _ = 1 * W.passes := (one_mul _).symm
            _ ≤ (2 * M - 1) * W.passes := Nat.mul_le_mul_right _ this
        Qalg.runPassesPrefix A' s hsQ =
        ctrlRight (fun _ : ZMod M => true) (W.runPassesPrefix A s hs) := by
      intro s hs hsQ
      induction s with
      | zero =>
        rw [Qalg.runPassesPrefix_zero A' hsQ, W.runPassesPrefix_zero A hs]
        exact (ctrlRight_id _).symm
      | succ s ih =>
        rw [Qalg.runPassesPrefix_succ A' s hsQ, W.runPassesPrefix_succ A s hs,
          ih (Nat.le_of_succ_le hs)]
        have hnotlast : s + 1 ≠ (2 * M - 1) * W.passes := by
          have : 2 ≤ 2 * M - 1 := by omega
          have : 2 * W.passes ≤ (2 * M - 1) * W.passes := Nat.mul_le_mul_right _ this
          omega
        rw [qaeStreamAlg_runPass_blk0 M qM hMqM W Winv hpW hpasses_eq hlen_eq z₀ good A s hs
          hnotlast, ctrlRight_comp]
    rw [hrec W.passes le_rfl, ← W.run_eq_runPassesPrefix A]
  -- Helper: running iteration `itr` (passes `(1 + 2*itr)*pW .. (3 + 2*itr)*pW - 1`).
  have hitr_step : ∀ (itr : ℕ) (hitr : itr + 1 < M),
      let b0 := (1 + 2 * itr) * W.passes
      let b2 := (3 + 2 * itr) * W.passes
      have hb0 : b0 ≤ Qalg.passes := by
        change (1 + 2 * itr) * W.passes ≤ (2 * M - 1) * W.passes
        exact Nat.mul_le_mul_right _ (by omega)
      have hb2 : b2 ≤ Qalg.passes := by
        change (3 + 2 * itr) * W.passes ≤ (2 * M - 1) * W.passes
        exact Nat.mul_le_mul_right _ (by omega)
      Qalg.runPassesPrefix A' b2 hb2 =
        (if itr + 2 = M then invQftLeft M ι else LinearIsometry.id).comp
          ((ctrlRight (fun k : ZMod M => decide (itr < k.val)) Qop).comp
            (Qalg.runPassesPrefix A' b0 hb0)) := by
    intro itr hitr b0 b2 hb0 hb2
    let cond : ZMod M → Bool := fun k => decide (itr < k.val)
    let b1 := (2 + 2 * itr) * W.passes
    have hb1 : b1 ≤ Qalg.passes := by
      change (2 + 2 * itr) * W.passes ≤ (2 * M - 1) * W.passes
      exact Nat.mul_le_mul_right _ (by omega)
    have hfirst : ∀ (s : ℕ) (hs : s ≤ W.passes),
        have hsQ : b0 + s ≤ Qalg.passes := by
          calc b0 + s ≤ b0 + W.passes := Nat.add_le_add_left hs _
            _ = b1 := by ring
            _ ≤ Qalg.passes := hb1
        Qalg.runPassesPrefix A' (b0 + s) hsQ =
        (ctrlRight cond
          ((if s = W.passes then
              reflectAbout (Cslib.Quantum.ket z₀) (Cslib.Quantum.norm_ket z₀)
            else LinearIsometry.id).comp
            ((Winv.runPassesPrefix (fun j => A (hlen_eq ▸ j)) s (hpasses_eq.symm ▸ hs)).comp
              (if 0 < s then phaseFlipGood good else LinearIsometry.id)))).comp
          (Qalg.runPassesPrefix A' b0 hb0) := by
      intro s hs hsQ
      induction s with
      | zero =>
        rw [Winv.runPassesPrefix_zero]
        simp only [add_zero, show (0 : ℕ) ≠ W.passes by omega, ↓reduceIte,
          lt_irrefl, LinearIsometry.comp_id, ctrlRight_id, LinearIsometry.id_comp]
      | succ s ih =>
        have hstep_eq :
            Qalg.runPassesPrefix A' (b0 + (s + 1)) hsQ =
              (Qalg.runPass ⟨b0 + s, by omega⟩ A').comp
                (Qalg.runPassesPrefix A' (b0 + s) (by omega)) :=
          Qalg.runPassesPrefix_succ A' (b0 + s) hsQ
        rw [hstep_eq,
          Winv.runPassesPrefix_succ (fun j => A (hlen_eq ▸ j)) s (hpasses_eq.symm ▸ hs),
          ih (Nat.le_of_succ_le hs)]
        rw [qaeStreamAlg_runPass_even M qM hMqM W Winv hpW hpasses_eq hlen_eq hlen_pos z₀ good A
          itr s hitr hs]
        rw [← LinearIsometry.comp_assoc, ctrlRight_comp]
        congr 1; congr 1
        have hsn : s ≠ W.passes := by omega
        simp only [hsn, ↓reduceIte, LinearIsometry.id_comp]
        by_cases hs0 : s = 0
        · subst hs0
          rw [Winv.runPassesPrefix_zero]
          simp only [↓reduceIte, lt_irrefl, Nat.zero_lt_succ, LinearIsometry.comp_id]
        · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
          simp only [hs0, ↓reduceIte, hspos, Nat.zero_lt_succ, LinearIsometry.comp_id,
            LinearIsometry.comp_assoc]
    have hmid : Qalg.runPassesPrefix A' b1 hb1 =
        (ctrlRight cond
          ((reflectAbout (Cslib.Quantum.ket z₀) (Cslib.Quantum.norm_ket z₀)).comp
            (WinvOp.comp (phaseFlipGood good)))).comp
          (Qalg.runPassesPrefix A' b0 hb0) := by
      have h1 := hfirst W.passes le_rfl
      have hb1_eq : b0 + W.passes = b1 := by ring
      have hW_eq :
          Winv.runPassesPrefix (fun j => A (hlen_eq ▸ j)) W.passes (hpasses_eq.symm ▸ le_rfl) =
            WinvOp := by
        rw [show WinvOp = Winv.runPassesPrefix (fun j => A (hlen_eq ▸ j)) Winv.passes le_rfl from
          Winv.run_eq_runPassesPrefix _]
        exact Winv.runPassesPrefix_congr _ _ _ hpasses_eq.symm
      rw [← Qalg.runPassesPrefix_congr A' (by omega) hb1 hb1_eq]
      simpa only [↓reduceIte, hpW, hW_eq] using h1
    have hsecond : ∀ (s : ℕ) (hs : s ≤ W.passes),
        have hsQ : b1 + s ≤ Qalg.passes := by
          calc b1 + s ≤ b1 + W.passes := Nat.add_le_add_left hs _
            _ = b2 := by ring
            _ ≤ Qalg.passes := hb2
        Qalg.runPassesPrefix A' (b1 + s) hsQ =
        (if b1 + s = (2 * M - 1) * W.passes then invQftLeft M ι else LinearIsometry.id).comp
          ((ctrlRight cond (W.runPassesPrefix A s hs)).comp
            (Qalg.runPassesPrefix A' b1 hb1)) := by
      intro s hs hsQ
      induction s with
      | zero =>
        have hne : b1 ≠ (2 * M - 1) * W.passes := by
          have : 2 + 2 * itr < 2 * M - 1 := by omega
          have : (2 + 2 * itr) * W.passes < (2 * M - 1) * W.passes :=
            Nat.mul_lt_mul_of_pos_right this hpW
          omega
        rw [W.runPassesPrefix_zero A hs]
        simp only [add_zero, hne, ↓reduceIte, ctrlRight_id, LinearIsometry.id_comp]
      | succ s ih =>
        have hstep_eq :
            Qalg.runPassesPrefix A' (b1 + (s + 1)) hsQ =
              (Qalg.runPass ⟨b1 + s, by omega⟩ A').comp
                (Qalg.runPassesPrefix A' (b1 + s) (by omega)) :=
          Qalg.runPassesPrefix_succ A' (b1 + s) hsQ
        rw [hstep_eq, W.runPassesPrefix_succ A s hs, ih (Nat.le_of_succ_le hs)]
        have hne : b1 + s ≠ (2 * M - 1) * W.passes := by
          have h1 : b1 + s < b2 := by
            calc b1 + s < b1 + W.passes := Nat.add_lt_add_left hs _
              _ = b2 := by ring
          have h2 : b2 ≤ (2 * M - 1) * W.passes := hb2
          omega
        simp only [hne, ↓reduceIte, LinearIsometry.id_comp]
        rw [qaeStreamAlg_runPass_odd M qM hMqM W Winv hpW hpasses_eq hlen_eq z₀ good A itr s hitr
          hs, LinearIsometry.comp_assoc, ← LinearIsometry.comp_assoc (ctrlRight cond _),
          ctrlRight_comp]
        rfl
    have hfin := hsecond W.passes le_rfl
    have hb2_eq : b1 + W.passes = b2 := by ring
    have hiff : b2 = (2 * M - 1) * W.passes ↔ itr + 2 = M := by
      constructor
      · intro h
        have hmul : (3 + 2 * itr) * W.passes = (2 * M - 1) * W.passes := h
        have hEq : 3 + 2 * itr = 2 * M - 1 := Nat.eq_of_mul_eq_mul_right hpW hmul
        omega
      · intro h
        change (3 + 2 * itr) * W.passes = (2 * M - 1) * W.passes
        congr 1; omega
    have hfin' :
        Qalg.runPassesPrefix A' b2 hb2 =
        (if itr + 2 = M then invQftLeft M ι else LinearIsometry.id).comp
          ((ctrlRight cond (W.runPassesPrefix A W.passes le_rfl)).comp
            (Qalg.runPassesPrefix A' b1 hb1)) := by
      rw [← Qalg.runPassesPrefix_congr A' (by omega) hb2 hb2_eq]
      simpa only [hb2_eq, hiff] using hfin
    rw [hfin', hmid, ← LinearIsometry.comp_assoc (ctrlRight cond _), ctrlRight_comp,
      ← W.run_eq_runPassesPrefix A]
  -- Induction over iterations `t = 0 .. M - 1`.
  have hall : ∀ (t : ℕ) (ht : t ≤ M - 1) (k : ZMod M) (x : ι),
      (Qalg.runPassesPrefix A' ((1 + 2 * t) * W.passes) (by
        change (1 + 2 * t) * W.passes ≤ (2 * M - 1) * W.passes
        exact Nat.mul_le_mul_right _ (by omega)) (qaeInitState M z₀)).ofLp (k, x) =
      if t = M - 1 then
        (invQftLeft M ι (WithLp.toLp 2 fun p : ZMod M × ι =>
          ((Real.sqrt M : ℂ)⁻¹) * ((Qop ^ (min t p.1.val)) ψ).ofLp p.2)).ofLp (k, x)
      else
        ((Real.sqrt M : ℂ)⁻¹) * ((Qop ^ (min t k.val)) ψ).ofLp x := by
    intro t ht
    induction t with
    | zero =>
      intro k x
      have hne : (0 : ℕ) ≠ M - 1 := by omega
      simp only [hne, ↓reduceIte, mul_zero, add_zero, one_mul, Nat.zero_min, pow_zero]
      rw [hblk0]
      change (Wop (WithLp.toLp 2 fun y => (qaeInitState M z₀).ofLp (k, y))).ofLp x =
        ((Real.sqrt M : ℂ)⁻¹) * ψ.ofLp x
      have hvec : (WithLp.toLp 2 fun y => (qaeInitState M z₀).ofLp (k, y) : EuclideanSpace ℂ ι) =
          ((Real.sqrt M : ℂ)⁻¹) • Cslib.Quantum.ket z₀ := by
        ext y
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
        change (if y = z₀ then ((Real.sqrt M : ℂ)⁻¹) else 0) = _
        split_ifs <;> simp
      rw [hvec, map_smul, hψ_eq, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    | succ t ih =>
      have ht_lt : t + 1 < M := by omega
      have ht_ne : t ≠ M - 1 := by omega
      have hpre_state :
          Qalg.runPassesPrefix A' ((1 + 2 * t) * W.passes) (by
            change (1 + 2 * t) * W.passes ≤ (2 * M - 1) * W.passes
            exact Nat.mul_le_mul_right _ (by omega)) (qaeInitState M z₀) =
          WithLp.toLp 2 fun p : ZMod M × ι =>
            ((Real.sqrt M : ℂ)⁻¹) * ((Qop ^ (min t p.1.val)) ψ).ofLp p.2 := by
        ext ⟨k, x⟩
        simpa only [ht_ne, ↓reduceIte] using ih (Nat.le_of_succ_le ht) k x
      have hstep := hitr_step t ht_lt
      have heq_p : (1 + 2 * (t + 1)) * W.passes = (3 + 2 * t) * W.passes := by ring
      have hctrl_apply :
          ctrlRight (fun k : ZMod M => decide (t < k.val)) Qop
            (WithLp.toLp 2 fun p : ZMod M × ι =>
              ((Real.sqrt M : ℂ)⁻¹) * ((Qop ^ (min t p.1.val)) ψ).ofLp p.2) =
          WithLp.toLp 2 fun p : ZMod M × ι =>
            ((Real.sqrt M : ℂ)⁻¹) * ((Qop ^ (min (t + 1) p.1.val)) ψ).ofLp p.2 := by
        ext ⟨k, x⟩
        change (if decide (t < k.val) = true then
            (Qop (WithLp.toLp 2 fun y =>
              ((Real.sqrt M : ℂ)⁻¹) * ((Qop ^ (min t k.val)) ψ).ofLp y)).ofLp x
          else ((Real.sqrt M : ℂ)⁻¹) * ((Qop ^ (min t k.val)) ψ).ofLp x) =
          ((Real.sqrt M : ℂ)⁻¹) * ((Qop ^ (min (t + 1) k.val)) ψ).ofLp x
        by_cases htk : t < k.val
        · simp only [htk, decide_true, ↓reduceIte,
            show min t k.val = t by omega, show min (t + 1) k.val = t + 1 by omega]
          have hv : (WithLp.toLp 2 fun y => ((Real.sqrt M : ℂ)⁻¹) * ((Qop ^ t) ψ).ofLp y :
              EuclideanSpace ℂ ι) = ((Real.sqrt M : ℂ)⁻¹) • ((Qop ^ t) ψ) := rfl
          rw [hv, map_smul, pow_succ']
          rfl
        · simp only [htk, decide_false, Bool.false_eq_true, ↓reduceIte,
            show min t k.val = k.val by omega, show min (t + 1) k.val = k.val by omega]
      intro k x
      have hrun_eq :
          Qalg.runPassesPrefix A' ((1 + 2 * (t + 1)) * W.passes) (by
            change (1 + 2 * (t + 1)) * W.passes ≤ (2 * M - 1) * W.passes
            exact Nat.mul_le_mul_right _ (by omega)) (qaeInitState M z₀) =
          (if t + 2 = M then invQftLeft M ι else LinearIsometry.id)
            (WithLp.toLp 2 fun p : ZMod M × ι =>
              ((Real.sqrt M : ℂ)⁻¹) * ((Qop ^ (min (t + 1) p.1.val)) ψ).ofLp p.2) := by
        have h1 := congrArg (fun f => f (qaeInitState M z₀)) hstep
        simp only [LinearIsometry.coe_comp, Function.comp_apply, hpre_state, hctrl_apply] at h1
        rw [Qalg.runPassesPrefix_congr A' _ _ heq_p]
        exact h1
      rw [hrun_eq]
      have hiff : t + 2 = M ↔ t + 1 = M - 1 := by omega
      simp only [hiff]
      split_ifs <;> rfl
  -- Conclude `Qalg.finalState A' = qaeState M ψ hψ good`.
  have hfinal : Qalg.finalState A' = qaeState M ψ hψ good := by
    ext ⟨y, x⟩
    have hMpos : 0 < M := NeZero.pos M
    have hsqrt_ne : (Real.sqrt M : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hMpos)).ne'
    have hlast := hall (M - 1) le_rfl y x
    simp only [↓reduceIte] at hlast
    have hpeq : (1 + 2 * (M - 1)) * W.passes = Qalg.passes := by
      change (1 + 2 * (M - 1)) * W.passes = (2 * M - 1) * W.passes
      congr 1; omega
    have hst : Qalg.finalState A' =
        Qalg.runPassesPrefix A' ((1 + 2 * (M - 1)) * W.passes) (by omega) (qaeInitState M z₀) := by
      rw [Qalg.finalState_eq_run A', Qalg.run_eq_runPassesPrefix A',
        Qalg.runPassesPrefix_congr A' _ _ hpeq.symm]
      rfl
    rw [hst, hlast, qaeState_ofLp_eq]
    change ∑ k : ZMod M,
        star (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) y k *
          (((Real.sqrt M : ℂ)⁻¹) * ((Qop ^ (min (M - 1) k.val)) ψ).ofLp x) =
      (M : ℂ)⁻¹ * ∑ k : ZMod M,
        (star (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) y k * (Real.sqrt M : ℂ)) *
          (((groverIterate ψ hψ good) ^ k.val) ψ).ofLp x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmin : min (M - 1) k.val = k.val := by have := ZMod.val_lt k; omega
    rw [hmin, (hQpow_eq k.val).2]
    have hM_eq : (M : ℂ)⁻¹ * (Real.sqrt M : ℂ) = (Real.sqrt M : ℂ)⁻¹ := by
      have hs2 : (Real.sqrt M : ℂ) * (Real.sqrt M : ℂ) = (M : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M), Complex.ofReal_natCast]
      have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
      field_simp [hsqrt_ne, hMc]
      rw [sq]; exact hs2
    calc star (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) y k *
          ((Real.sqrt M : ℂ)⁻¹ * (((groverIterate ψ hψ good) ^ k.val) ψ).ofLp x)
        = ((Real.sqrt M : ℂ)⁻¹) *
            (star (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) y k *
              (((groverIterate ψ hψ good) ^ k.val) ψ).ofLp x) := by ring
      _ = ((M : ℂ)⁻¹ * (Real.sqrt M : ℂ)) *
            (star (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) y k *
              (((groverIterate ψ hψ good) ^ k.val) ψ).ofLp x) := by rw [← hM_eq]
      _ = _ := by ring
  rw [Qalg.outputPMF_eq_measure_map A', qaeSingleShotPMF_eq]
  congr 1
  ext p
  simp only [Cslib.Quantum.measure_apply, hfinal]

end Papers.arxiv_2604_18014
