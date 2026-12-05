module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Papers.arxiv_2609_21438.EnergyFunctional

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tempered Weighted Hilbert Spaces, Rellich Compactness, and Lemma 5

Formalization of Section 5.2 of J. Fransson and A. P. Sowa, *Entanglement-Inducing Quantum Markov
Processes* (`arXiv:2609.21438v1`): the weighted Hilbert spaces $h^\sigma$, unitary isomorphism
$h^\sigma \simeq \ell^2(\mathbb{N}^+)$, orthonormal basis $e_n = n^{-\sigma}\delta_n$, dual space
identification $(h^\sigma)^* \simeq h^{-\sigma}$, Rellich compactness of
$h^{\sigma_1} \hookrightarrow h^{\sigma_2}$, the tempered quadratic estimate, and Lemma 5.
-/

public section

namespace Papers.arxiv_2609_21438

open Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Real Topology

/-! ### Section 1: Weighted Coefficient Fiber and Weighted Hilbert Spaces $h^\sigma$ -/

/-- Complex scalar coordinate weighted by $n^\sigma$ on index $n \in \mathbb{N}^+$. -/
@[ext]
structure WeightedCoeff (σ : ℝ) (n : ℕ+) where
  /-- Underlying complex coordinate. -/
  val : ℂ

section WeightedCoeffInstances

variable {σ : ℝ} {n : ℕ+}

noncomputable instance instNormedAddCommGroupWeightedCoeff :
    NormedAddCommGroup (WeightedCoeff σ n) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ k x := by ext; exact succ_nsmul _ _
  neg_add_cancel x := by ext; exact neg_add_cancel _
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' k x := by
    ext; change (k.succ : ℤ) • x.val = (k : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' k x := by
    ext; change Int.negSucc k • x.val = -((k.succ : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul]
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  add_comm x y := by ext; exact add_comm _ _
  norm x := ‖x.val‖ * (n : ℝ) ^ σ
  dist x y := ‖x.val - y.val‖ * (n : ℝ) ^ σ
  dist_self x := by simp
  dist_comm x y := by rw [norm_sub_rev]
  dist_triangle x y z := by
    have htri : ‖x.val - z.val‖ ≤ ‖x.val - y.val‖ + ‖y.val - z.val‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    nlinarith [Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) σ]
  eq_of_dist_eq_zero {x y} h := by
    have hpos : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) σ
    exact WeightedCoeff.ext (sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
      hpos.ne')))
  dist_eq x y := by
    change ‖x.val - y.val‖ * (n : ℝ) ^ σ = ‖-x.val + y.val‖ * (n : ℝ) ^ σ
    rw [show -x.val + y.val = -(x.val - y.val) by ring, norm_neg]

@[simp] theorem weightedCoeff_val_zero : (0 : WeightedCoeff σ n).val = 0 := by rfl
@[simp] theorem weightedCoeff_val_add (x y : WeightedCoeff σ n) :
    (x + y).val = x.val + y.val := by rfl
@[simp] theorem weightedCoeff_val_neg (x : WeightedCoeff σ n) : (-x).val = -x.val := by rfl
@[simp] theorem weightedCoeff_val_sub (x y : WeightedCoeff σ n) :
    (x - y).val = x.val - y.val := by rfl

private lemma wc_norm (x : WeightedCoeff σ n) : ‖x‖ = ‖x.val‖ * (n : ℝ) ^ σ := rfl

private lemma wc_norm_sq (x : WeightedCoeff σ n) :
    ‖x‖ ^ 2 = ‖x.val‖ ^ 2 * (n : ℝ) ^ (2 * σ) := by
  rw [wc_norm, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ σ) 2,
    ← Real.rpow_mul (Nat.cast_nonneg (n : ℕ)),
    show σ * ((2 : ℕ) : ℝ) = 2 * σ by push_cast; ring]

noncomputable instance instInnerProductSpaceWeightedCoeff :
    InnerProductSpace ℂ (WeightedCoeff σ n) where
  smul c x := ⟨c * x.val⟩
  one_smul x := by ext; exact one_mul _
  mul_smul c d x := by ext; exact mul_assoc _ _ _
  smul_zero c := by ext; exact mul_zero _
  smul_add c x y := by ext; exact mul_add _ _ _
  add_smul c d x := by ext; exact add_mul _ _ _
  zero_smul x := by ext; exact zero_mul _
  norm_smul_le c x := by
    change ‖c * x.val‖ * (n : ℝ) ^ σ ≤ ‖c‖ * (‖x.val‖ * (n : ℝ) ^ σ)
    rw [norm_mul, mul_assoc]
  inner x y := star x.val * y.val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ)
  norm_sq_eq_re_inner x := by
    rw [wc_norm_sq]
    change _ = (star x.val * x.val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ)).re
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  conj_inner_symm x y := by
    change star (star y.val * x.val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ)) =
      star x.val * y.val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ)
    rw [star_mul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]; ring
  add_left x y z := by
    change star (x.val + y.val) * z.val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ) =
      star x.val * z.val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ) +
        star y.val * z.val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ)
    rw [star_add]; ring
  smul_left x y c := by
    change star (c * x.val) * y.val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ) =
      star c * (star x.val * y.val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ))
    rw [star_mul]; ring

@[simp] theorem weightedCoeff_val_smul (c : ℂ) (x : WeightedCoeff σ n) :
    (c • x).val = c * x.val := by rfl

private lemma rpow_cancel_complex (n : ℕ+) (a : ℝ) :
    (((n : ℝ) ^ (-a) : ℝ) : ℂ) * (((n : ℝ) ^ a : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (Nat.cast_pos.mpr n.pos), neg_add_cancel,
    Real.rpow_zero, Complex.ofReal_one]

/-- Isometric linear equivalence between `WeightedCoeff σ n` and `ℂ`. -/
noncomputable def weightedCoeffEquivComplex (σ : ℝ) (n : ℕ+) : WeightedCoeff σ n ≃ₗᵢ[ℂ] ℂ where
  toFun x := (((n : ℝ) ^ σ : ℝ) : ℂ) * x.val
  invFun z := ⟨(((n : ℝ) ^ (-σ) : ℝ) : ℂ) * z⟩
  map_add' x y := by rw [weightedCoeff_val_add]; ring
  map_smul' c x := by rw [weightedCoeff_val_smul]; simp only [RingHom.id_apply, smul_eq_mul]; ring
  left_inv x := by
    ext; change (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((((n : ℝ) ^ σ : ℝ) : ℂ) * x.val) = x.val
    rw [← mul_assoc, rpow_cancel_complex, one_mul]
  right_inv z := by
    change (((n : ℝ) ^ σ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, mul_comm (((n : ℝ) ^ σ : ℝ) : ℂ), rpow_cancel_complex, one_mul]
  norm_map' x := by
    change ‖(((n : ℝ) ^ σ : ℝ) : ℂ) * x.val‖ = ‖x‖
    rw [wc_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (n : ℕ)) σ), mul_comm]

instance instCompleteSpaceWeightedCoeff : CompleteSpace (WeightedCoeff σ n) :=
  ((weightedCoeffEquivComplex σ n).toIsometryEquiv.isometry.isUniformInducing.completeSpace_congr
    (weightedCoeffEquivComplex σ n).surjective).mpr inferInstance

end WeightedCoeffInstances

/-- Tempered Sobolev-type Hilbert space $h^\sigma = \ell^2(\mathbb{N}^+, n^{2\sigma})$
(Section 5.2). -/
noncomputable abbrev WeightedSpace (σ : ℝ) := lp (WeightedCoeff σ) 2

theorem weightedSpace_norm_sq (σ : ℝ) (f : WeightedSpace σ) :
    ‖f‖ ^ 2 = ∑' n : ℕ+, ‖(f n).val‖ ^ 2 * (n : ℝ) ^ (2 * σ) := by
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]; exact tsum_congr fun n ↦ wc_norm_sq (f n)

theorem weightedSpace_summable_norm_sq (σ : ℝ) (f : WeightedSpace σ) :
    Summable fun n : ℕ+ ↦ ‖(f n).val‖ ^ 2 * (n : ℝ) ^ (2 * σ) := by
  have h := (lp.memℓp f).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.congr fun n ↦ wc_norm_sq (f n)

theorem weightedSpace_inner (σ : ℝ) (f g : WeightedSpace σ) :
    ⟪f, g⟫_ℂ = ∑' n : ℕ+, star (f n).val * (g n).val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ) := by
  rw [← (lp.hasSum_inner f g).tsum_eq]
  exact tsum_congr fun _ ↦ rfl

private lemma mem_weightedSpace_of_summable {σ : ℝ} {x : ℕ+ → ℂ}
    (hx : Summable fun n : ℕ+ ↦ ‖x n‖ ^ 2 * (n : ℝ) ^ (2 * σ)) :
    (fun n ↦ (⟨x n⟩ : WeightedCoeff σ n)) ∈ WeightedSpace σ := by
  change Memℓp (fun n ↦ (⟨x n⟩ : WeightedCoeff σ n)) 2
  rw [memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]
  refine hx.congr fun n ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]; exact (wc_norm_sq ⟨x n⟩).symm

private lemma mem_fockSpace_of_summable {x : ℕ+ → ℂ} (hx : Summable fun n : ℕ+ ↦ ‖x n‖ ^ 2) :
    x ∈ FockSpace := by
  change Memℓp x 2
  rw [memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]
  simpa using hx

private lemma norm_rpow_mul_sq (n : ℕ+) (a : ℝ) (z : ℂ) :
    ‖(((n : ℝ) ^ a : ℝ) : ℂ) * z‖ ^ 2 = ‖z‖ ^ 2 * (n : ℝ) ^ (2 * a) := by
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (n : ℕ)) a), mul_pow,
    ← Real.rpow_natCast ((n : ℝ) ^ a) 2, ← Real.rpow_mul (Nat.cast_nonneg (n : ℕ)),
    show a * ((2 : ℕ) : ℝ) = 2 * a by push_cast; ring, mul_comm]

/-- Unitary isomorphism $h^\sigma \simeq \ell^2(\mathbb{N}^+) = \mathbb{H}^\odot$. -/
noncomputable def weightedSpaceEquivFock (σ : ℝ) : WeightedSpace σ ≃ₗᵢ[ℂ] FockSpace where
  toFun f := ⟨fun n ↦ (((n : ℝ) ^ σ : ℝ) : ℂ) * (f n).val,
    mem_fockSpace_of_summable <| (weightedSpace_summable_norm_sq σ f).congr fun n ↦
      (norm_rpow_mul_sq n σ (f n).val).symm⟩
  invFun ψ := ⟨fun n ↦ ⟨(((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ψ n⟩,
    mem_weightedSpace_of_summable <| (fock_summable_norm_sq ψ).congr fun n ↦ by
      rw [norm_rpow_mul_sq, mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr n.pos),
        show 2 * -σ + 2 * σ = 0 by ring, Real.rpow_zero, mul_one]⟩
  map_add' f g := by
    ext n
    change (((n : ℝ) ^ σ : ℝ) : ℂ) * ((f n).val + (g n).val) =
      (((n : ℝ) ^ σ : ℝ) : ℂ) * (f n).val + (((n : ℝ) ^ σ : ℝ) : ℂ) * (g n).val
    ring
  map_smul' c f := by ext n; simp; ring
  left_inv f := by
    ext n; change (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((((n : ℝ) ^ σ : ℝ) : ℂ) * (f n).val) = (f n).val
    rw [← mul_assoc, rpow_cancel_complex, one_mul]
  right_inv ψ := by
    ext n; change (((n : ℝ) ^ σ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ψ n) = ψ n
    rw [← mul_assoc, mul_comm (((n : ℝ) ^ σ : ℝ) : ℂ), rpow_cancel_complex, one_mul]
  norm_map' f := by
    let y : FockSpace := ⟨fun n ↦ (((n : ℝ) ^ σ : ℝ) : ℂ) * (f n).val,
      mem_fockSpace_of_summable <| (weightedSpace_summable_norm_sq σ f).congr fun n ↦
        (norm_rpow_mul_sq n σ (f n).val).symm⟩
    have hsq : ‖y‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [fock_norm_sq_eq_tsum, weightedSpace_norm_sq]
      exact tsum_congr fun n ↦ norm_rpow_mul_sq n σ (f n).val
    change ‖y‖ = ‖f‖; nlinarith [norm_nonneg f, norm_nonneg y]

@[simp] theorem weightedSpaceEquivFock_apply (σ : ℝ) (f : WeightedSpace σ) (n : ℕ+) :
    weightedSpaceEquivFock σ f n = (((n : ℝ) ^ σ : ℝ) : ℂ) * (f n).val := by rfl

@[simp] theorem weightedSpaceEquivFock_symm_apply (σ : ℝ) (ψ : FockSpace) (n : ℕ+) :
    ((weightedSpaceEquivFock σ).symm ψ n).val = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ψ n := by rfl

/-- Canonical orthonormal basis $e_n = n^{-\sigma}\delta_n$ of $h^\sigma$. -/
noncomputable def weightedBasis (σ : ℝ) : HilbertBasis ℕ+ ℂ (WeightedSpace σ) :=
  HilbertBasis.ofRepr ((weightedSpaceEquivFock σ).trans ketHilbertBasis.repr)

@[simp] theorem weightedBasis_apply (σ : ℝ) (n m : ℕ+) :
    ((weightedBasis σ n) m).val = if m = n then (((n : ℝ) ^ (-σ) : ℝ) : ℂ) else 0 := by
  have hrep : weightedBasis σ n = (weightedSpaceEquivFock σ).symm (ket n) := by
    rw [← (weightedBasis σ).repr_symm_single n]
    change (weightedSpaceEquivFock σ).symm (ketHilbertBasis.repr.symm (lp.single 2 n 1)) = _
    rw [ketHilbertBasis.repr_symm_single, ketHilbertBasis_apply]
  rw [hrep, weightedSpaceEquivFock_symm_apply, ket_apply]
  split_ifs with h
  · subst h; rw [mul_one]
  · rw [mul_zero]

/-! ### Section 2: Dual Space $(h^\sigma)^* \simeq h^{-\sigma}$ and Rellich Compactness -/

private noncomputable def conjWeightMap (σ : ℝ) (f : WeightedSpace (-σ)) : WeightedSpace σ :=
  ⟨fun n ↦ ⟨star (f n).val * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ)⟩,
    mem_weightedSpace_of_summable <| (weightedSpace_summable_norm_sq (-σ) f).congr fun n ↦ by
      rw [mul_comm (star (f n).val), norm_rpow_mul_sq, norm_star, mul_assoc,
        ← Real.rpow_add (Nat.cast_pos.mpr n.pos),
        show 2 * (-2 * σ) + 2 * σ = 2 * -σ by ring]⟩

private lemma conjWeightMap_apply (σ : ℝ) (f : WeightedSpace (-σ)) (n : ℕ+) :
    (conjWeightMap σ f n).val = star (f n).val * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) := rfl

private lemma conjWeightMap_norm (σ : ℝ) (f : WeightedSpace (-σ)) :
    ‖conjWeightMap σ f‖ = ‖f‖ := by
  have hsq : ‖conjWeightMap σ f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [weightedSpace_norm_sq, weightedSpace_norm_sq]
    refine tsum_congr fun n ↦ ?_
    rw [conjWeightMap_apply, mul_comm (star (f n).val), norm_rpow_mul_sq, norm_star, mul_assoc,
      ← Real.rpow_add (Nat.cast_pos.mpr n.pos), show 2 * (-2 * σ) + 2 * σ = 2 * -σ by ring]
  nlinarith [norm_nonneg (conjWeightMap σ f), norm_nonneg f]

private noncomputable def conjWeightInv (σ : ℝ) (h : WeightedSpace σ) : WeightedSpace (-σ) :=
  ⟨fun n ↦ ⟨star (h n).val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ)⟩,
    mem_weightedSpace_of_summable <| (weightedSpace_summable_norm_sq σ h).congr fun n ↦ by
      rw [mul_comm (star (h n).val), norm_rpow_mul_sq, norm_star, mul_assoc,
        ← Real.rpow_add (Nat.cast_pos.mpr n.pos),
        show 2 * (2 * σ) + 2 * -σ = 2 * σ by ring]⟩

private lemma conjWeightInv_apply (σ : ℝ) (h : WeightedSpace σ) (n : ℕ+) :
    (conjWeightInv σ h n).val = star (h n).val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ) := rfl

/-- Canonical $\mathbb{C}$-linear isometric duality equivalence
$h^{-\sigma} \simeq (h^\sigma)^*$, sending $f \in h^{-\sigma}$ to the unweighted pairing
$g \mapsto \sum_n f(n) g(n)$. -/
noncomputable def weightedDualEquiv (σ : ℝ) :
    WeightedSpace (-σ) ≃ₗᵢ[ℂ] StrongDual ℂ (WeightedSpace σ) where
  toFun f := InnerProductSpace.toDual ℂ (WeightedSpace σ) (conjWeightMap σ f)
  invFun L := conjWeightInv σ ((InnerProductSpace.toDual ℂ (WeightedSpace σ)).symm L)
  map_add' f₁ f₂ := by
    have hadd : conjWeightMap σ (f₁ + f₂) = conjWeightMap σ f₁ + conjWeightMap σ f₂ := by
      ext n
      rw [lp.coeFn_add, Pi.add_apply, weightedCoeff_val_add, conjWeightMap_apply,
        conjWeightMap_apply, conjWeightMap_apply, lp.coeFn_add, Pi.add_apply,
        weightedCoeff_val_add, star_add]
      ring
    rw [hadd, map_add]
  map_smul' c f := by
    have hsm : conjWeightMap σ (c • f) = (star c) • conjWeightMap σ f := by
      ext n
      rw [lp.coeFn_smul, Pi.smul_apply, weightedCoeff_val_smul, conjWeightMap_apply,
        conjWeightMap_apply, lp.coeFn_smul, Pi.smul_apply, weightedCoeff_val_smul, star_mul]
      ring
    rw [hsm, (InnerProductSpace.toDual ℂ (WeightedSpace σ)).map_smulₛₗ]; simp
  left_inv f := by
    dsimp only; rw [LinearIsometryEquiv.symm_apply_apply]
    ext n
    rw [conjWeightInv_apply, conjWeightMap_apply, star_mul, star_star, Complex.star_def,
      Complex.conj_ofReal, show -2 * σ = -(2 * σ) by ring]
    calc (((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * (f n).val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ)
        = (f n).val * ((((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ)) := by
          ring
      _ = (f n).val := by rw [rpow_cancel_complex, mul_one]
  right_inv L := by
    dsimp only; set h := (InnerProductSpace.toDual ℂ (WeightedSpace σ)).symm L
    have hinv : conjWeightMap σ (conjWeightInv σ h) = h := by
      ext n
      rw [conjWeightMap_apply, conjWeightInv_apply, star_mul, star_star, Complex.star_def,
        Complex.conj_ofReal, show -2 * σ = -(2 * σ) by ring]
      calc (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ) * (h n).val * (((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)
          = (h n).val * ((((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ)) := by
            ring
        _ = (h n).val := by rw [rpow_cancel_complex, mul_one]
    rw [hinv, LinearIsometryEquiv.apply_symm_apply]
  norm_map' f := by
    change ‖InnerProductSpace.toDual ℂ (WeightedSpace σ) (conjWeightMap σ f)‖ = ‖f‖
    rw [LinearIsometryEquiv.norm_map, conjWeightMap_norm]

/-- The duality isomorphism `weightedDualEquiv σ` evaluates as the unweighted pairing
$(f, g) \mapsto \sum_n f(n) g(n)$. -/
theorem weightedDualEquiv_apply (σ : ℝ) (f : WeightedSpace (-σ)) (g : WeightedSpace σ) :
    weightedDualEquiv σ f g = ∑' n : ℕ+, (f n).val * (g n).val := by
  change ⟪conjWeightMap σ f, g⟫_ℂ = _
  rw [weightedSpace_inner]
  refine tsum_congr fun n ↦ ?_
  rw [conjWeightMap_apply, star_mul, star_star, Complex.star_def, Complex.conj_ofReal,
    show -2 * σ = -(2 * σ) by ring]
  calc (((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * (f n).val * (g n).val * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ)
      = (f n).val * (g n).val *
          ((((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ)) := by ring
    _ = (f n).val * (g n).val := by rw [rpow_cancel_complex, mul_one]

private noncomputable def weightedInclusionLM {σ₁ σ₂ : ℝ} (hσ : σ₂ ≤ σ₁) :
    WeightedSpace σ₁ →ₗ[ℂ] WeightedSpace σ₂ where
  toFun f := ⟨fun n ↦ ⟨(f n).val⟩,
    mem_weightedSpace_of_summable <| Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n.pos) (by linarith)) (sq_nonneg _))
      (weightedSpace_summable_norm_sq σ₁ f)⟩
  map_add' f g := by ext n; change (f n).val + (g n).val = (f n).val + (g n).val; rfl
  map_smul' c f := by ext n; change c * (f n).val = c * (f n).val; rfl

private lemma weightedInclusionLM_apply {σ₁ σ₂ : ℝ} (hσ : σ₂ ≤ σ₁)
    (f : WeightedSpace σ₁) (n : ℕ+) :
    (weightedInclusionLM hσ f n).val = (f n).val := rfl

/-- Natural continuous inclusion $I : h^{\sigma_1} \hookrightarrow h^{\sigma_2}$ for
$\sigma_2 \le \sigma_1$. -/
noncomputable def weightedInclusion {σ₁ σ₂ : ℝ} (hσ : σ₂ ≤ σ₁) :
    WeightedSpace σ₁ →L[ℂ] WeightedSpace σ₂ :=
  LinearMap.mkContinuous (weightedInclusionLM hσ) 1 fun f ↦ by
    have hsq : ‖weightedInclusionLM hσ f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [weightedSpace_norm_sq, weightedSpace_norm_sq]
      exact Summable.tsum_le_tsum (fun n ↦ by
          rw [weightedInclusionLM_apply]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n.pos) (by linarith))
            (sq_nonneg _))
        (weightedSpace_summable_norm_sq σ₂ _) (weightedSpace_summable_norm_sq σ₁ f)
    rw [one_mul]; nlinarith [norm_nonneg f, norm_nonneg (weightedInclusionLM hσ f)]

@[simp] theorem weightedInclusion_apply {σ₁ σ₂ : ℝ} (hσ : σ₂ ≤ σ₁)
    (f : WeightedSpace σ₁) (n : ℕ+) :
    (weightedInclusion hσ f n).val = (f n).val := by
  rw [weightedInclusion, LinearMap.mkContinuous_apply, weightedInclusionLM_apply]

theorem norm_weightedInclusion_le {σ₁ σ₂ : ℝ} (hσ : σ₂ ≤ σ₁) :
    ‖weightedInclusion hσ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le (weightedInclusionLM hσ) zero_le_one _

/-- Rank-1 coordinate projection sending $f \in h^{\sigma_1}$ to
$f(n) \delta_n \in h^{\sigma_2}$. -/
private noncomputable def weightedSingleOp (σ₁ σ₂ : ℝ) (n : ℕ+) :
    WeightedSpace σ₁ →L[ℂ] WeightedSpace σ₂ :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight ((((n : ℝ) ^ (-σ₁) : ℝ) : ℂ) •
    (lp.single 2 n (⟨1⟩ : WeightedCoeff σ₂ n)))).comp
      ((weightedCoeffEquivComplex σ₁ n).toLinearIsometry.toContinuousLinearMap.comp
        (lp.evalCLM ℂ (WeightedCoeff σ₁) 2 n))

private lemma weightedSingleOp_apply (σ₁ σ₂ : ℝ) (n : ℕ+) (f : WeightedSpace σ₁) (m : ℕ+) :
    (weightedSingleOp σ₁ σ₂ n f m).val = if m = n then (f n).val else 0 := by
  have hval : (weightedSingleOp σ₁ σ₂ n f m).val =
      ((((n : ℝ) ^ σ₁ : ℝ) : ℂ) * (f n).val) *
        ((((n : ℝ) ^ (-σ₁) : ℝ) : ℂ) * (lp.single 2 n (⟨1⟩ : WeightedCoeff σ₂ n) m).val) := by
    simp only [weightedSingleOp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, lp.coeFn_smul,
      Pi.smul_apply, weightedCoeff_val_smul]
    rfl
  rw [hval, lp.single_apply]
  by_cases h : m = n
  · subst h
    rw [Pi.single_eq_same, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hone : (⟨1⟩ : WeightedCoeff σ₂ m).val = 1 := rfl
    rw [hone]
    calc (((m : ℝ) ^ σ₁ : ℝ) : ℂ) * (f m).val * ((((m : ℝ) ^ (-σ₁) : ℝ) : ℂ) * 1)
        = ((((m : ℝ) ^ (-σ₁) : ℝ) : ℂ) * (((m : ℝ) ^ σ₁ : ℝ) : ℂ)) * (f m).val := by ring
      _ = (f m).val := by rw [rpow_cancel_complex, one_mul]
  · rw [Pi.single_eq_of_ne h, ite_eq_right_iff.mpr fun hm ↦ absurd hm h, weightedCoeff_val_zero]
    ring

private lemma isCompactOperator_weightedSingleOp (σ₁ σ₂ : ℝ) (n : ℕ+) :
    IsCompactOperator (weightedSingleOp σ₁ σ₂ n) :=
  (isCompactOperator_of_locallyCompactSpace_rng
    ((ContinuousLinearMap.id ℂ ℂ).smulRight ((((n : ℝ) ^ (-σ₁) : ℝ) : ℂ) •
      (lp.single 2 n (⟨1⟩ : WeightedCoeff σ₂ n))))).comp_clm _

/-- Finite-rank truncation $I_N : h^{\sigma_1} \to h^{\sigma_2}$ keeping coordinates $n \le N$. -/
noncomputable def weightedTrunc (σ₁ σ₂ : ℝ) (N : ℕ) :
    WeightedSpace σ₁ →L[ℂ] WeightedSpace σ₂ :=
  ∑ n ∈ pnatIcc N, weightedSingleOp σ₁ σ₂ n

theorem weightedTrunc_apply (σ₁ σ₂ : ℝ) (N : ℕ) (f : WeightedSpace σ₁) (m : ℕ+) :
    (weightedTrunc σ₁ σ₂ N f m).val = if (m : ℕ) ≤ N then (f m).val else 0 := by
  have heval : (weightedTrunc σ₁ σ₂ N f m).val =
      ∑ n ∈ pnatIcc N, (weightedSingleOp σ₁ σ₂ n f m).val := by
    unfold weightedTrunc; rw [FunLike.coe_sum, Finset.sum_apply]
    have hsum_lp : ∀ s : Finset ℕ+,
        ((∑ n ∈ s, weightedSingleOp σ₁ σ₂ n f) m).val =
          ∑ n ∈ s, (weightedSingleOp σ₁ σ₂ n f m).val := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply,
          weightedCoeff_val_add, ih]
    exact hsum_lp (pnatIcc N)
  rw [heval]; simp_rw [weightedSingleOp_apply]
  by_cases hm : (m : ℕ) ≤ N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h,
      Finset.sum_eq_single m (fun n _ hnm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hnm)
        (fun h ↦ absurd (mem_pnatIcc.mpr hm) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    exact Finset.sum_eq_zero fun n hn ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (h ▸ mem_pnatIcc.mp hn) hm

/-- Every finite-rank truncation $I_N$ is a compact operator. -/
theorem isCompactOperator_weightedTrunc (σ₁ σ₂ : ℝ) (N : ℕ) :
    IsCompactOperator (weightedTrunc σ₁ σ₂ N) := by
  classical
  unfold weightedTrunc
  induction (pnatIcc N) using Finset.induction_on with
  | empty => simpa using isCompactOperator_zero (M₁ := WeightedSpace σ₁) (M₂ := WeightedSpace σ₂)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (isCompactOperator_weightedSingleOp σ₁ σ₂ a).add ih

/-- Operator-norm tail bound $\|I - I_N\|_{h^{\sigma_1} \to h^{\sigma_2}} \le
(N + 1)^{\sigma_2 - \sigma_1}$ for $\sigma_2 \le \sigma_1$. -/
theorem norm_weightedInclusion_sub_weightedTrunc_le {σ₁ σ₂ : ℝ} (hσ : σ₂ ≤ σ₁) (N : ℕ) :
    ‖weightedInclusion hσ - weightedTrunc σ₁ σ₂ N‖ ≤ ((N + 1 : ℝ) ^ (σ₂ - σ₁)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have hsq : ‖(weightedInclusion hσ - weightedTrunc σ₁ σ₂ N) f‖ ^ 2 ≤
      (((N + 1 : ℝ) ^ (σ₂ - σ₁)) * ‖f‖) ^ 2 := by
    rw [weightedSpace_norm_sq, mul_pow, weightedSpace_norm_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (weightedSpace_summable_norm_sq σ₂ _)
      ((weightedSpace_summable_norm_sq σ₁ f).mul_left _)
    have hval : (((weightedInclusion hσ - weightedTrunc σ₁ σ₂ N) f) n).val =
        if (n : ℕ) ≤ N then 0 else (f n).val := by
      rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, weightedCoeff_val_sub, weightedInclusion_apply,
        weightedTrunc_apply]
      split_ifs <;> simp
    rw [hval]; split_ifs with hn
    · simp only [norm_zero, zero_pow two_ne_zero, zero_mul]; positivity
    · push Not at hn
      have hge : (N + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow : (n : ℝ) ^ (2 * σ₂) ≤ ((N + 1 : ℝ) ^ (σ₂ - σ₁)) ^ 2 * (n : ℝ) ^ (2 * σ₁) := by
        rw [← Real.rpow_natCast ((N + 1 : ℝ) ^ (σ₂ - σ₁)) 2, ← Real.rpow_mul (by positivity),
          show (σ₂ - σ₁) * ((2 : ℕ) : ℝ) = 2 * (σ₂ - σ₁) by push_cast; ring]
        have h1 : (n : ℝ) ^ (2 * (σ₂ - σ₁)) ≤ (N + 1 : ℝ) ^ (2 * (σ₂ - σ₁)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
        calc (n : ℝ) ^ (2 * σ₂) = (n : ℝ) ^ (2 * (σ₂ - σ₁)) * (n : ℝ) ^ (2 * σ₁) := by
              rw [← Real.rpow_add (Nat.cast_pos.mpr n.pos)]; congr 1; ring
          _ ≤ (N + 1 : ℝ) ^ (2 * (σ₂ - σ₁)) * (n : ℝ) ^ (2 * σ₁) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
      calc ‖(f n).val‖ ^ 2 * (n : ℝ) ^ (2 * σ₂)
          ≤ ‖(f n).val‖ ^ 2 * (((N + 1 : ℝ) ^ (σ₂ - σ₁)) ^ 2 * (n : ℝ) ^ (2 * σ₁)) :=
            mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
        _ = ((N + 1 : ℝ) ^ (σ₂ - σ₁)) ^ 2 * (‖(f n).val‖ ^ 2 * (n : ℝ) ^ (2 * σ₁)) := by ring
  nlinarith [norm_nonneg ((weightedInclusion hσ - weightedTrunc σ₁ σ₂ N) f),
    mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (N + 1 : ℝ)) (σ₂ - σ₁)) (norm_nonneg f)]

/-- **Rellich compactness theorem** (Section 5.2): if $\sigma_1 > \sigma_2$, then the natural
inclusion $I : h^{\sigma_1} \hookrightarrow h^{\sigma_2}$ is a compact operator. -/
theorem isCompactOperator_weightedInclusion {σ₁ σ₂ : ℝ} (hσ : σ₂ < σ₁) :
    IsCompactOperator (weightedInclusion hσ.le) := by
  have htend : Tendsto (fun N : ℕ ↦ weightedTrunc σ₁ σ₂ N) atTop (𝓝 (weightedInclusion hσ.le)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) ^ (σ₂ - σ₁))) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (show 0 < σ₁ - σ₂ by linarith)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
        fun N ↦ by dsimp only [Function.comp_apply]; congr 1; ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) h0
    rw [norm_sub_rev]; exact norm_weightedInclusion_sub_weightedTrunc_le hσ.le N
  exact isCompactOperator_of_tendsto htend
    (Eventually.of_forall (isCompactOperator_weightedTrunc σ₁ σ₂))

/-- Natural continuous embedding $\mathbb{H}^\odot = h^0 \hookrightarrow h^{-\sigma}$ for
$\sigma \ge 0$. -/
noncomputable def fockToWeightedNeg {σ : ℝ} (hσ : 0 ≤ σ) : FockSpace →L[ℂ] WeightedSpace (-σ) :=
  (weightedInclusion (by linarith : -σ ≤ 0)).comp
    (weightedSpaceEquivFock 0).symm.toLinearIsometry.toContinuousLinearMap

@[simp] theorem fockToWeightedNeg_apply {σ : ℝ} (hσ : 0 ≤ σ) (ψ : FockSpace) (n : ℕ+) :
    (fockToWeightedNeg hσ ψ n).val = ψ n := by
  rw [fockToWeightedNeg, ContinuousLinearMap.comp_apply, weightedInclusion_apply]
  change ((weightedSpaceEquivFock 0).symm ψ n).val = ψ n
  rw [weightedSpaceEquivFock_symm_apply]; simp

theorem norm_fockToWeightedNeg_sq {σ : ℝ} (hσ : 0 ≤ σ) (ψ : FockSpace) :
    ‖fockToWeightedNeg hσ ψ‖ ^ 2 = ∑' n : ℕ+, ‖ψ n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
  rw [weightedSpace_norm_sq]; exact tsum_congr fun n ↦ by rw [fockToWeightedNeg_apply]; ring_nf

theorem norm_fockToWeightedNeg_le {σ : ℝ} (hσ : 0 ≤ σ) (ψ : FockSpace) :
    ‖fockToWeightedNeg hσ ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖fockToWeightedNeg hσ ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [norm_fockToWeightedNeg_sq, fock_norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      ((weightedSpace_summable_norm_sq (-σ) (fockToWeightedNeg hσ ψ)).congr fun n ↦ by
        rw [fockToWeightedNeg_apply]; ring_nf) (fock_summable_norm_sq ψ)
    have hpow : (n : ℝ) ^ (-2 * σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast n.pos) (by linarith)
    nlinarith [sq_nonneg ‖ψ n‖]
  nlinarith [norm_nonneg (fockToWeightedNeg hσ ψ), norm_nonneg ψ]

theorem isCompactOperator_fockToWeightedNeg {σ : ℝ} (hσ : 0 < σ) :
    IsCompactOperator (fockToWeightedNeg hσ.le) :=
  (isCompactOperator_weightedInclusion (show -σ < 0 by linarith)).comp_clm _

/-! ### Section 3: Tempered Quadratic Estimate and Lemma 5 -/

/-- Tempered symmetric product $\psi \odot \phi \in h^{-\sigma}$ for
$\psi, \phi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$. -/
noncomputable def temperedSymMul {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) : WeightedSpace (-σ) :=
  fockToWeightedNeg hσ (symMulFock hψ hφ)

/-- **Tempered quadratic estimate**: for
$\psi, \phi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$ and $\sigma \ge 0$,
$\|\psi \odot \phi\|_{-\sigma}^2 \le \binom{2N}{N} \|\psi\|_{-\sigma}^2 \|\phi\|_{-\sigma}^2$. -/
theorem norm_temperedSymMul_sq_le {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) :
    ‖temperedSymMul hσ hψ hφ‖ ^ 2 ≤
      (Nat.choose (2 * N) N : ℝ) * ‖fockToWeightedNeg hσ ψ‖ ^ 2 * ‖fockToWeightedNeg hσ φ‖ ^ 2 := by
  let ψ' : FockSpace := weightedSpaceEquivFock (-σ) (fockToWeightedNeg hσ ψ)
  let φ' : FockSpace := weightedSpaceEquivFock (-σ) (fockToWeightedNeg hσ φ)
  have hψ' : ψ' ∈ particleSubspace N := (mem_particleSubspace_iff N ψ').mpr fun n hn ↦ by
    dsimp only [ψ']; rw [weightedSpaceEquivFock_apply, fockToWeightedNeg_apply,
      (mem_particleSubspace_iff N ψ).mp hψ n hn, mul_zero]
  have hφ' : φ' ∈ particleSubspace N := (mem_particleSubspace_iff N φ').mpr fun n hn ↦ by
    dsimp only [φ']; rw [weightedSpaceEquivFock_apply, fockToWeightedNeg_apply,
      (mem_particleSubspace_iff N φ).mp hφ n hn, mul_zero]
  have heq : weightedSpaceEquivFock (-σ) (temperedSymMul hσ hψ hφ) = symMulFock hψ' hφ' := by
    ext m
    rw [weightedSpaceEquivFock_apply, temperedSymMul, fockToWeightedNeg_apply, symMulFock_apply,
      symMulFock_apply, dirichletProd_eq_tsum_fiber, dirichletProd_eq_tsum_fiber, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have hm : (m : ℝ) = (p.1.1 : ℝ) * (p.1.2 : ℝ) := by
      exact_mod_cast (congrArg PNat.val p.2).symm
    dsimp only [ψ', φ']
    rw [weightedSpaceEquivFock_apply, weightedSpaceEquivFock_apply, fockToWeightedNeg_apply,
      fockToWeightedNeg_apply, hm, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_mul]; ring
  have hnorm := norm_symMulFock_sq_le hψ' hφ'
  rw [← heq, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map] at hnorm
  exact hnorm

/-- Weak convergence $\psi_k \rightharpoonup \psi_\infty$ in `FockSpace`. -/
def WeaklyConverges (ψ : ℕ → FockSpace) (ψlim : FockSpace) : Prop :=
  ∀ φ : FockSpace, Tendsto (fun k ↦ ⟪φ, ψ k⟫_ℂ) atTop (𝓝 ⟪φ, ψlim⟫_ℂ)

/-- Equivalence of `WeaklyConverges` with convergence in `WeakDual ℂ FockSpace` via Riesz
representation. -/
theorem weaklyConverges_iff_toDual (ψ : ℕ → FockSpace) (ψlim : FockSpace) :
    WeaklyConverges ψ ψlim ↔
      Tendsto (fun k ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℂ FockSpace (ψ k)))
        atTop (𝓝 (StrongDual.toWeakDual (InnerProductSpace.toDual ℂ FockSpace ψlim))) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  have heval : ∀ x φ : FockSpace,
      topDualPairing ℂ FockSpace (StrongDual.toWeakDual (InnerProductSpace.toDual ℂ FockSpace x))
        φ = ⟪x, φ⟫_ℂ := fun _ _ ↦ rfl
  simp_rw [heval]
  exact ⟨fun h φ ↦ by simpa [inner_conj_symm] using (h φ).star,
    fun h φ ↦ by simpa [inner_conj_symm] using (h φ).star⟩

/-- Uniform boundedness of weakly convergent sequences in `FockSpace` (Banach–Steinhaus). -/
theorem weaklyConverges_bounded {ψ : ℕ → FockSpace} {ψlim : FockSpace}
    (hweak : WeaklyConverges ψ ψlim) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖ψ k‖ ≤ C := by
  let T : ℕ → FockSpace →L[ℂ] ℂ := fun k ↦ InnerProductSpace.toDual ℂ FockSpace (ψ k)
  have hpt : ∀ φ : FockSpace, ∃ C : ℝ, ∀ k : ℕ, ‖T k φ‖ ≤ C := fun φ ↦ by
    have ht : Tendsto (fun k ↦ ‖T k φ‖) atTop
        (𝓝 ‖InnerProductSpace.toDual ℂ FockSpace ψlim φ‖) := by
      simpa [T, InnerProductSpace.toDual_apply_apply, inner_conj_symm] using ((hweak φ).star).norm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht 1 one_pos)
    let S := (Finset.range (N + 1)).image (fun k ↦ ‖T k φ‖)
    have hSne : S.Nonempty := ⟨‖T 0 φ‖,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), rfl⟩⟩
    let B1 : ℝ := S.sup' hSne id
    let B2 : ℝ := ‖InnerProductSpace.toDual ℂ FockSpace ψlim φ‖ + 1
    refine ⟨max B1 B2, fun k ↦ ?_⟩
    by_cases hk : k < N + 1
    · have hmem : ‖T k φ‖ ∈ S := Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
      have hle : ‖T k φ‖ ≤ B1 := Finset.le_sup' (s := S) (f := id) hmem
      exact hle.trans (le_max_left B1 B2)
    · have hdist := hN k (by omega)
      rw [Real.dist_eq, abs_lt] at hdist
      exact (by linarith : ‖T k φ‖ ≤ B2).trans (le_max_right B1 B2)
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨max C 0, le_max_right _ _, fun k ↦ ?_⟩
  have hk := hC k
  rw [show ‖T k‖ = ‖ψ k‖ from LinearIsometryEquiv.norm_map _ _] at hk
  exact hk.trans (le_max_left _ _)

/-- Weak lower semicontinuity of the norm: if $\psi_k \rightharpoonup \psi_\infty$ and
$\|\psi_k\| \le C$, then $\|\psi_\infty\| \le C$. -/
theorem norm_le_of_weaklyConverges {ψ : ℕ → FockSpace} {ψlim : FockSpace}
    (hweak : WeaklyConverges ψ ψlim) {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ k, ‖ψ k‖ ≤ C) :
    ‖ψlim‖ ≤ C := by
  have hlim : Tendsto (fun k ↦ ‖⟪ψlim, ψ k⟫_ℂ‖) atTop (𝓝 (‖ψlim‖ ^ 2)) := by
    have h := (hweak ψlim).norm
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg ψlim)] at h
    exact h
  have hle : ‖ψlim‖ ^ 2 ≤ ‖ψlim‖ * C := le_of_tendsto hlim (Eventually.of_forall fun k ↦
    (norm_inner_le_norm ψlim (ψ k)).trans (mul_le_mul_of_nonneg_left (hbdd k) (norm_nonneg _)))
  by_cases h0 : ‖ψlim‖ = 0
  · rw [h0]; exact hC
  · have hpos : 0 < ‖ψlim‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0); nlinarith

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [zero_add] at hadd; exact hadd.congr fun k ↦ (Finset.sum_insert ha).symm

/-- Strong convergence in $h^{-\sigma}$ ($\sigma > 0$) from weak convergence in `FockSpace`. -/
theorem tendsto_fockToWeightedNeg_of_weaklyConverges {ψ : ℕ → FockSpace} {ψlim : FockSpace}
    (hweak : WeaklyConverges ψ ψlim) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun k ↦ fockToWeightedNeg hσ.le (ψ k)) atTop (𝓝 (fockToWeightedNeg hσ.le ψlim)) := by
  obtain ⟨C, hC0, hC⟩ := weaklyConverges_bounded hweak
  have hinf : ‖ψlim‖ ≤ C := norm_le_of_weaklyConverges hweak hC0 hC
  rw [Metric.tendsto_atTop]; intro ε hε
  have htail_lim : Tendsto (fun M : ℕ ↦ ((M + 1 : ℝ) ^ (-2 * σ)) * (2 * C) ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 2 * σ by linarith)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [neg_mul] using h.mul_const ((2 * C) ^ 2)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htail_lim (ε ^ 2 / 2) (by positivity)
  have hM' : ((M + 1 : ℝ) ^ (-2 * σ)) * (2 * C) ^ 2 < ε ^ 2 / 2 := by
    have := hM M le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have hhead_lim : Tendsto (fun k : ℕ ↦
      ∑ n ∈ pnatIcc M, ‖(ψ k - ψlim) n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero (pnatIcc M) fun n _ ↦ ?_
    have hk : Tendsto (fun k ↦ ⟪ket n, ψ k⟫_ℂ - ⟪ket n, ψlim⟫_ℂ) atTop (𝓝 0) := by
      have h := (hweak (ket n)).sub (tendsto_const_nhds (x := ⟪ket n, ψlim⟫_ℂ))
      rwa [sub_self] at h
    have hkn : Tendsto (fun k ↦ ‖(ψ k - ψlim) n‖ ^ 2) atTop (𝓝 0) := by
      simpa [inner_ket_left, lp.coeFn_sub, Pi.sub_apply] using hk.norm.pow 2
    simpa using hkn.mul_const ((n : ℝ) ^ (-2 * σ))
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hhead_lim (ε ^ 2 / 2) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have hsq : ‖fockToWeightedNeg hσ.le (ψ k - ψlim)‖ ^ 2 < ε ^ 2 := by
    rw [norm_fockToWeightedNeg_sq]
    have hs' : Summable fun n : ℕ+ ↦ ‖(ψ k - ψlim) n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) :=
      (weightedSpace_summable_norm_sq (-σ) (fockToWeightedNeg hσ.le (ψ k - ψlim))).congr fun n ↦ by
        rw [fockToWeightedNeg_apply]; ring_nf
    have hs1 : Summable fun n : ℕ+ ↦ if n ∈ pnatIcc M then
        ‖(ψ k - ψlim) n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) else 0 :=
      summable_of_ne_finset_zero (s := pnatIcc M)
        fun _ hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn
    have hs2 : Summable fun n : ℕ+ ↦ if n ∈ pnatIcc M then 0 else
        ‖(ψ k - ψlim) n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) :=
      (hs'.sub hs1).congr fun n ↦ by split_ifs <;> ring
    have hsplit : (∑' n : ℕ+, ‖(ψ k - ψlim) n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) =
        (∑ n ∈ pnatIcc M, ‖(ψ k - ψlim) n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) +
          ∑' n : ℕ+, if n ∈ pnatIcc M then 0 else ‖(ψ k - ψlim) n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
      have hts1 : (∑' n : ℕ+, if n ∈ pnatIcc M then
          ‖(ψ k - ψlim) n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) else 0) =
          ∑ n ∈ pnatIcc M, ‖(ψ k - ψlim) n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
        rw [tsum_eq_sum (s := pnatIcc M) (fun _ hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn)]
        exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd hn h
      rw [← hts1, ← hs1.tsum_add hs2]; exact tsum_congr fun n ↦ by split_ifs <;> ring
    have hhead : (∑ n ∈ pnatIcc M, ‖(ψ k - ψlim) n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) < ε ^ 2 / 2 := by
      have := hK k hk
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at this
    have hterm_le : ∀ n : ℕ+, (if n ∈ pnatIcc M then 0 else
        ‖(ψ k - ψlim) n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) ≤
        ((M + 1 : ℝ) ^ (-2 * σ)) * ‖(ψ k - ψlim) n‖ ^ 2 := fun n ↦ by
      split_ifs with hn
      · positivity
      · have hge : (M + 1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Nat.lt_of_not_ge (mem_pnatIcc.not.mp hn))
        have hp : (n : ℝ) ^ (-2 * σ) ≤ (M + 1 : ℝ) ^ (-2 * σ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
        nlinarith [sq_nonneg ‖(ψ k - ψlim) n‖]
    have htail : (∑' n : ℕ+, if n ∈ pnatIcc M then 0 else
        ‖(ψ k - ψlim) n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) ≤ ((M + 1 : ℝ) ^ (-2 * σ)) * (2 * C) ^ 2 := by
      calc _ ≤ ∑' n : ℕ+, ((M + 1 : ℝ) ^ (-2 * σ)) * ‖(ψ k - ψlim) n‖ ^ 2 :=
            Summable.tsum_le_tsum hterm_le hs2 ((fock_summable_norm_sq (ψ k - ψlim)).mul_left _)
        _ = ((M + 1 : ℝ) ^ (-2 * σ)) * ‖ψ k - ψlim‖ ^ 2 := by
            rw [tsum_mul_left, ← fock_norm_sq_eq_tsum]
        _ ≤ ((M + 1 : ℝ) ^ (-2 * σ)) * (2 * C) ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sub_le (ψ k) ψlim).trans (by linarith [hC k, hinf])) 2) (by positivity)
    linarith
  nlinarith [norm_nonneg (fockToWeightedNeg hσ.le (ψ k - ψlim))]

/-- Fixed particle-number subspaces are sequentially weakly closed. -/
theorem particleSubspace_weakly_closed {N : ℕ} {ψ : ℕ → FockSpace} {ψlim : FockSpace}
    (hmem : ∀ k, ψ k ∈ particleSubspace N) (hweak : WeaklyConverges ψ ψlim) :
    ψlim ∈ particleSubspace N := by
  rw [mem_particleSubspace_iff]; intro n hn
  have h0 : ∀ k, ⟪ket n, ψ k⟫_ℂ = 0 := fun k ↦ by
    rw [inner_ket_left]; exact (mem_particleSubspace_iff N (ψ k)).mp (hmem k) n hn
  have ht := hweak (ket n); simp_rw [h0, inner_ket_left] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- **Lemma 5**: if $\psi_k \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$
converges weakly to $\psi_\infty$, then $\psi_\infty \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$ and
$\psi_k \odot \psi_k \to \psi_\infty \odot \psi_\infty$ strongly in $h^{-\sigma}$ for every
$\sigma > 0$. -/
theorem lemma_weak_conv_prod {N : ℕ} {ψ : ℕ → FockSpace} {ψlim : FockSpace}
    (hmem : ∀ k, ψ k ∈ particleSubspace N) (hweak : WeaklyConverges ψ ψlim)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ hlim : ψlim ∈ particleSubspace N,
      Tendsto (fun k ↦ temperedSymMul hσ.le (hmem k) (hmem k)) atTop
        (𝓝 (temperedSymMul hσ.le hlim hlim)) := by
  have hlim : ψlim ∈ particleSubspace N := particleSubspace_weakly_closed hmem hweak
  refine ⟨hlim, ?_⟩
  obtain ⟨C, hC0, hC⟩ := weaklyConverges_bounded hweak
  have hinf : ‖ψlim‖ ≤ C := norm_le_of_weaklyConverges hweak hC0 hC
  have hdiff_lim : Tendsto (fun k ↦ ‖fockToWeightedNeg hσ.le (ψ k - ψlim)‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_fockToWeightedNeg_of_weaklyConverges hweak hσ)).congr fun k ↦ by rw [← map_sub]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let K : ℝ := Real.sqrt (Nat.choose (2 * N) N : ℝ) * (2 * C)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [mul_zero] using hdiff_lim.const_mul K)
  have hsub_mem : ψ k - ψlim ∈ particleSubspace N := (particleSubspace N).sub_mem (hmem k) hlim
  have hdecomp : temperedSymMul hσ.le (hmem k) (hmem k) - temperedSymMul hσ.le hlim hlim =
      temperedSymMul hσ.le (hmem k) hsub_mem + temperedSymMul hσ.le hsub_mem hlim := by
    unfold temperedSymMul; rw [← map_sub, ← map_add]; congr 1
    rw [symMulFock_sub_right (hmem k) (hmem k) hlim, symMulFock_sub_left (hmem k) hlim hlim,
      symMulFock_comm (hmem k) hlim]; abel
  have hbound : ∀ {u v : FockSpace} (hu : u ∈ particleSubspace N) (hv : v ∈ particleSubspace N),
      ‖temperedSymMul hσ.le hu hv‖ ≤
        Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖fockToWeightedNeg hσ.le u‖ *
          ‖fockToWeightedNeg hσ.le v‖ := fun {u v} hu hv ↦ by
    have hsq := norm_temperedSymMul_sq_le hσ.le hu hv
    have hrhs_sq : (Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖fockToWeightedNeg hσ.le u‖ *
        ‖fockToWeightedNeg hσ.le v‖) ^ 2 =
        (Nat.choose (2 * N) N : ℝ) * ‖fockToWeightedNeg hσ.le u‖ ^ 2 *
          ‖fockToWeightedNeg hσ.le v‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hrhs0 : 0 ≤ Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖fockToWeightedNeg hσ.le u‖ *
        ‖fockToWeightedNeg hσ.le v‖ := by positivity
    nlinarith [norm_nonneg (temperedSymMul hσ.le hu hv)]
  calc ‖temperedSymMul hσ.le (hmem k) (hmem k) - temperedSymMul hσ.le hlim hlim‖
      ≤ ‖temperedSymMul hσ.le (hmem k) hsub_mem‖ + ‖temperedSymMul hσ.le hsub_mem hlim‖ :=
        hdecomp ▸ norm_add_le _ _
    _ ≤ Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖fockToWeightedNeg hσ.le (ψ k)‖ *
          ‖fockToWeightedNeg hσ.le (ψ k - ψlim)‖ +
        Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖fockToWeightedNeg hσ.le (ψ k - ψlim)‖ *
          ‖fockToWeightedNeg hσ.le ψlim‖ :=
        add_le_add (hbound (hmem k) hsub_mem) (hbound hsub_mem hlim)
    _ ≤ K * ‖fockToWeightedNeg hσ.le (ψ k - ψlim)‖ := by
        have hkC : ‖fockToWeightedNeg hσ.le (ψ k)‖ ≤ C :=
          (norm_fockToWeightedNeg_le hσ.le (ψ k)).trans (hC k)
        have hinfC : ‖fockToWeightedNeg hσ.le ψlim‖ ≤ C :=
          (norm_fockToWeightedNeg_le hσ.le ψlim).trans hinf
        have h1 :
            0 ≤ Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖fockToWeightedNeg hσ.le (ψ k - ψlim)‖ :=
          by positivity
        dsimp only [K]; nlinarith

end Papers.arxiv_2609_21438
