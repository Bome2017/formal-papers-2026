module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, Guosheng Fu, "An
   entropy-stable oscillation-eliminating dgsem for the euler equations on curvilinear meshes",
   arXiv:2602.16732 (v1), https://arxiv.org/abs/2602.16732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16732.OEDGAbstract
public import Papers.arxiv_2602_16732.EulerEntropy
public import Papers.arxiv_2602_16732.ReferenceDG
public import PaperLib.Analysis.Approximation.LegendreProjection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cartesian and Curvilinear Oscillation-Eliminating DG Discretizations

Formalization of Section 4.1 (`\eqref{eq:oe_modal_expansion}`–`\eqref{eq:oe scale factor}`) and
Section 4.2 (`\eqref{eq:oe_curve_apply_damp}`–Algorithm 1 `\label{alg:oe_curve}`) of Jielin Yang
and Guosheng Fu, *An Entropy-Stable Oscillation-Eliminating DGSEM for the Euler Equations on
Curvilinear Meshes* (`arXiv:2602.16732v1`), proved under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_16732
open scoped InnerProductSpace RealInnerProductSpace Polynomial

private lemma piLp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ α) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (⟨⟨fun x : EuclideanSpace ℝ α ↦ x a, rfl⟩, fun _ _ ↦ rfl⟩ : EuclideanSpace ℝ α →+ ℝ) f s
private lemma piLp_eq_sum_single {α : Type*} [Fintype α] [DecidableEq α]
    (x : EuclideanSpace ℝ α) : x = ∑ a : α, x a • EuclideanSpace.single a (1 : ℝ) := by
  ext a; rw [piLp_sum_apply]; simp

/-! ### 1. Cartesian Modal OEDG -/
section CartesianModal
/-- Orthonormal Legendre basis polynomial on `[-1, 1]`. -/
def refLegendreON (m : ℕ) (ξ : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * Polynomial.shiftedLegendreOrthonormal m ((ξ + 1) / 2)
theorem refLegendreON_def (m : ℕ) : refLegendreON m = fun ξ ↦
    (1 / Real.sqrt 2) * Polynomial.shiftedLegendreOrthonormal m ((ξ + 1) / 2) := by rfl
@[simp, grind =] theorem refLegendreON_apply (m : ℕ) (ξ : ℝ) : refLegendreON m ξ =
    (1 / Real.sqrt 2) * Polynomial.shiftedLegendreOrthonormal m ((ξ + 1) / 2) := by rfl
theorem refLegendreON_zero (ξ : ℝ) : refLegendreON 0 ξ = 1 / Real.sqrt 2 := by
  simp only [refLegendreON_apply, Polynomial.shiftedLegendreOrthonormal_zero, mul_one]
theorem continuous_refLegendreON (m : ℕ) : Continuous (refLegendreON m) := continuous_const.mul
  ((Polynomial.continuous_shiftedLegendreOrthonormal m).comp
    ((continuous_id.add continuous_const).div_const 2))
/-- Orthonormality of `refLegendreON` on `[-1, 1]`. -/
theorem integral_refLegendreON_mul (m k : ℕ) :
    ∫ ξ in (-1 : ℝ)..1, refLegendreON m ξ * refLegendreON k ξ = if m = k then 1 else 0 := by
  let P := Polynomial.shiftedLegendreOrthonormal
  have hsub := intervalIntegral.integral_comp_mul_add (fun x ↦ P m x * P k x)
    (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ) (a := (-1 : ℝ)) (b := 1)
  rw [show (fun ξ : ℝ ↦ refLegendreON m ξ * refLegendreON k ξ) = fun ξ ↦ (1 / 2 : ℝ) * (P m
    ((1 / 2 : ℝ) * ξ + 1 / 2) * P k ((1 / 2 : ℝ) * ξ + 1 / 2)) from funext fun ξ ↦ by
      simp only [refLegendreON_apply, show (ξ + 1) / 2 = (1 / 2 : ℝ) * ξ + 1 / 2 by ring]
      rw [mul_mul_mul_comm, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)],
    intervalIntegral.integral_const_mul, hsub]
  norm_num [P, Polynomial.integral_shiftedLegendreOrthonormal_mul]
/-- Tensor-product orthonormal modal basis on `[-1, 1]^2`. -/
def cartModalBasis (i j : ℕ) (ξ η : ℝ) : ℝ := refLegendreON i ξ * refLegendreON j η
theorem cartModalBasis_def (i j : ℕ) :
    cartModalBasis i j = fun ξ η ↦ refLegendreON i ξ * refLegendreON j η := by rfl
@[simp, grind =] theorem cartModalBasis_apply (i j : ℕ) (ξ η : ℝ) :
    cartModalBasis i j ξ η = refLegendreON i ξ * refLegendreON j η := by rfl
theorem cartModalBasis_zero_zero (ξ η : ℝ) : cartModalBasis 0 0 ξ η = 1 / 2 := by
  rw [cartModalBasis_apply, refLegendreON_zero, refLegendreON_zero, one_div_mul_one_div,
    Real.mul_self_sqrt (by norm_num)]
/-- Orthonormality of `cartModalBasis` on `[-1, 1]^2`. -/
theorem integral_cartModalBasis_mul (i₁ j₁ i₂ j₂ : ℕ) : ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
    cartModalBasis i₁ j₁ ξ η * cartModalBasis i₂ j₂ ξ η =
      if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
  have hi (ξ : ℝ) : (∫ η in (-1 : ℝ)..1, cartModalBasis i₁ j₁ ξ η * cartModalBasis i₂ j₂ ξ η) =
      (refLegendreON i₁ ξ * refLegendreON i₂ ξ) * (if j₁ = j₂ then 1 else 0) := by
    rw [show (fun η ↦ cartModalBasis i₁ j₁ ξ η * cartModalBasis i₂ j₂ ξ η) = fun η ↦ (refLegendreON
      i₁ ξ * refLegendreON i₂ ξ) * (refLegendreON j₁ η * refLegendreON j₂ η) from funext fun η ↦
      by simp only [cartModalBasis_apply]; ring, intervalIntegral.integral_const_mul,
      integral_refLegendreON_mul]
  simp_rw [hi, intervalIntegral.integral_mul_const, integral_refLegendreON_mul]
  by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
/-- Modal polynomial evaluation on `[-1, 1]^2` from Cartesian modal coefficients. -/
def cartModalEval (N : ℕ) (uHat : EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))) (ξ η : ℝ) : ℝ :=
  ∑ ij : Fin (N + 1) × Fin (N + 1), uHat ij * cartModalBasis ij.1.1 ij.2.1 ξ η
theorem cartModalEval_def (N : ℕ) (uHat : EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))) :
    cartModalEval N uHat = fun ξ η ↦
      ∑ ij : Fin (N + 1) × Fin (N + 1), uHat ij * cartModalBasis ij.1.1 ij.2.1 ξ η := by rfl
@[simp, grind =] theorem cartModalEval_apply (N : ℕ) (uHat : EuclideanSpace ℝ (Fin (N + 1) ×
    Fin (N + 1))) (ξ η : ℝ) : cartModalEval N uHat ξ η =
      ∑ ij : Fin (N + 1) × Fin (N + 1), uHat ij * cartModalBasis ij.1.1 ij.2.1 ξ η := by rfl
private lemma integral_refLegendreON (m : ℕ) :
    ∫ t in (-1 : ℝ)..1, refLegendreON m t = Real.sqrt 2 * (if m = 0 then 1 else 0) := by
  have hsq := mul_one_div_cancel (Real.sqrt_ne_zero'.mpr two_pos)
  rw [show (fun t ↦ refLegendreON m t) = fun t ↦ Real.sqrt 2 * (refLegendreON m t *
    refLegendreON 0 t) from funext fun t ↦ by rw [refLegendreON_zero, mul_left_comm, hsq,
    mul_one], intervalIntegral.integral_const_mul, integral_refLegendreON_mul]
theorem integral_cartModalEval_eq (N : ℕ) (uHat : EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))) :
    ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, cartModalEval N uHat ξ η = 2 * uHat (0, 0) := by
  have hint (ξ : ℝ) : ∫ η in (-1 : ℝ)..1, cartModalEval N uHat ξ η = ∑ ij, uHat ij *
      refLegendreON ij.1.1 ξ * (∫ η in (-1 : ℝ)..1, refLegendreON ij.2.1 η) := by
    simp_rw [cartModalEval_apply, cartModalBasis_apply, ← mul_assoc]
    rw [intervalIntegral.integral_finsetSum fun ij _ ↦ (continuous_const.mul
      (continuous_refLegendreON ij.2.1)).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun ij _ ↦ intervalIntegral.integral_const_mul _ _
  simp_rw [hint]; rw [intervalIntegral.integral_finsetSum fun ij _ ↦ ((continuous_const.mul
    (continuous_refLegendreON ij.1.1)).mul continuous_const).intervalIntegrable _ _,
    Finset.sum_eq_single (0, 0) (fun ij _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp only [Fin.val_zero, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, integral_refLegendreON, ite_true, mul_one]
    rw [mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring
  · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_refLegendreON, integral_refLegendreON]; by_cases h1 : ij.1.1 = 0 <;>
      by_cases h2 : ij.2.1 = 0 <;>
      first | exact absurd (Prod.ext (Fin.ext h1) (Fin.ext h2)) hij | simp [h1, h2]
/-- Nested modal subspace filtration on `EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))`. -/
def cartModalSubmodule (N m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))) :=
  Submodule.span ℝ {x | ∃ i j : Fin (N + 1), max i.1 j.1 ≤ m ∧ x = EuclideanSpace.single (i, j) 1}
theorem cartModalSubmodule_def (N m : ℕ) : cartModalSubmodule N m = Submodule.span ℝ {x | ∃ i j :
    Fin (N + 1), max i.1 j.1 ≤ m ∧ x = EuclideanSpace.single (i, j) (1 : ℝ)} := by rfl
@[simp, grind =] theorem mem_cartModalSubmodule_iff (N m : ℕ) (u : EuclideanSpace ℝ
    (Fin (N + 1) × Fin (N + 1))) :
    u ∈ cartModalSubmodule N m ↔ ∀ i j : Fin (N + 1), m < max i.1 j.1 → u (i, j) = 0 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rw [cartModalSubmodule_def] at hu; refine Submodule.span_induction ?_ (fun _ _ _ ↦ by simp)
      (fun x y _ _ hx hy i' j' hlt ↦ by simp [hx i' j' hlt, hy i' j' hlt])
      (fun c x _ hx i' j' hlt ↦ by simp [hx i' j' hlt]) hu
    rintro _ ⟨i, j, hij, rfl⟩ i' j' hlt; simp [show (i', j') ≠ (i, j) from fun h ↦ by
      cases h; omega]
  · rw [piLp_eq_sum_single u]; refine Submodule.sum_mem _ fun ⟨i, j⟩ _ ↦ ?_
    by_cases hle : max i.1 j.1 ≤ m
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, hle, rfl⟩)
    · rw [hu i j (Nat.lt_of_not_le hle), zero_smul]; exact Submodule.zero_mem _
theorem cartModalSubmodule_mono (N : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    cartModalSubmodule N m ≤ cartModalSubmodule N n := fun _ hu ↦
  (mem_cartModalSubmodule_iff N n _).mpr fun i j hlt ↦
    (mem_cartModalSubmodule_iff N m _).mp hu i j (lt_of_le_of_lt hmn hlt)
theorem cartModalSubmodule_top (N : ℕ) : cartModalSubmodule N N = ⊤ := eq_top_iff.mpr fun u _ ↦
  (mem_cartModalSubmodule_iff N N u).mpr fun i j hlt ↦
    absurd hlt (not_lt.mpr (max_le (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2)))
theorem cartOE_proj_apply (N k : ℕ) (u : EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1)))
    (i j : Fin (N + 1)) : oeProj (cartModalSubmodule N) k u (i, j) =
      if max i.1 j.1 ≤ k then u (i, j) else 0 := by
  let t : EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1)) :=
    WithLp.toLp 2 (fun ij ↦ if max ij.1.1 ij.2.1 ≤ k then u ij else 0)
  have hm : t ∈ cartModalSubmodule N k := (mem_cartModalSubmodule_iff N k _).mpr fun _ _ hlt ↦
    ite_eq_right_iff.mpr fun hle ↦ absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)
  have ho : ∀ v ∈ cartModalSubmodule N k, ⟪u - t, v⟫_ℝ = 0 := fun v hv ↦ by
    rw [mem_cartModalSubmodule_iff] at hv; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun ⟨i', j'⟩ _ ↦ ?_; by_cases hle : max i'.1 j'.1 ≤ k
    · change v (i', j') * star (u (i', j') - if max i'.1 j'.1 ≤ k then u (i', j') else 0) = 0
      simp [hle]
    · rw [hv i' j' (Nat.lt_of_not_le hle), zero_mul]
  rw [oeProj_natCast, Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm ho]
theorem cartOE_zeroComp_apply (N : ℕ) (u : EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1)))
    (i j : Fin (N + 1)) : oeZeroComp (cartModalSubmodule N) u (i, j) =
      if i = 0 ∧ j = 0 then u (0, 0) else 0 := by
  rw [oeZeroComp_apply, ← Nat.cast_zero, cartOE_proj_apply]
  by_cases h : i = 0 ∧ j = 0; · obtain ⟨rfl, rfl⟩ := h; simp
  have hlt : ¬ max i.1 j.1 ≤ 0 := fun hle ↦ h ⟨Fin.ext (Nat.eq_zero_of_le_zero (le_trans
    (le_max_left _ _) hle)), Fin.ext (Nat.eq_zero_of_le_zero (le_trans (le_max_right _ _) hle))⟩
  simp [h, hlt]
theorem cartOE_delta_apply (N : ℕ) (u : EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))) {k : ℕ}
    (hk : 1 ≤ k) (i j : Fin (N + 1)) : oeDelta (cartModalSubmodule N) u k (i, j) =
      if max i.1 j.1 = k then u (i, j) else 0 := by
  rw [oeDelta_apply, PiLp.sub_apply, cartOE_proj_apply, cartOE_proj_apply]
  split_ifs <;> first | omega | simp [sub_self, sub_zero]
section
variable (N : ℕ) (δ : ℕ → ℝ) (s Δt : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1)))
/-- Explicit coordinate formula for the scaled Cartesian OE flow. -/
theorem cartOE_flow_apply (i j : Fin (N + 1)) :
    oeFlow (cartModalSubmodule N) N (fun m ↦ s * δ m) Δt u (i, j) = if i = 0 ∧ j = 0 then u (0, 0)
      else Real.exp (-s * Δt * ∑ m ∈ Finset.range (max i.1 j.1 + 1), δ m) * u (i, j) := by
  let S k := ∑ m ∈ Finset.range (k + 1), δ m
  rw [oeFlow_apply, PiLp.add_apply, cartOE_zeroComp_apply, piLp_sum_apply]
  have ht (k : ℕ) (hk : k ∈ Finset.Icc 1 N) : (Real.exp (-Δt * ∑ m ∈ Finset.range (k + 1),
      s * δ m) • oeDelta (cartModalSubmodule N) u k) (i, j) = if max i.1 j.1 = k then
        Real.exp (-s * Δt * S k) * u (i, j) else 0 := by
    rw [PiLp.smul_apply, smul_eq_mul, cartOE_delta_apply N u (Finset.mem_Icc.mp hk).1 i j,
      ← Finset.mul_sum, show -Δt * (s * S k) = -s * Δt * S k by ring]; split_ifs <;> simp
  rw [Finset.sum_congr rfl ht]; by_cases h0 : i = 0 ∧ j = 0; · obtain ⟨rfl, rfl⟩ := h0; simp
  have hi0 : i.1 ≠ 0 ∨ j.1 ≠ 0 := by
    by_contra h; push Not at h; exact h0 ⟨Fin.ext h.1, Fin.ext h.2⟩
  have hm : max i.1 j.1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by rcases hi0 with h | h <;> omega,
    max_le (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2)⟩; simp [h0, hm, S]
theorem cartOE_flow_zeroComp_eq :
    oeFlow (cartModalSubmodule N) N (fun m ↦ s * δ m) Δt u (0, 0) = u (0, 0) := by
  rw [cartOE_flow_apply]; simp
/-- Explicit Cartesian OE operator representation in the modal basis. -/
theorem cartModalEval_oeFlow_eq (ξ η : ℝ) :
    cartModalEval N (oeFlow (cartModalSubmodule N) N (fun m ↦ s * δ m) Δt u) ξ η =
      u (0, 0) * cartModalBasis 0 0 ξ η + ∑ ij ∈ Finset.univ.filter (fun p : Fin (N + 1) ×
        Fin (N + 1) ↦ 1 ≤ max p.1.1 p.2.1), Real.exp (-s * Δt * ∑ m ∈ Finset.range
          (max ij.1.1 ij.2.1 + 1), δ m) * u ij * cartModalBasis ij.1.1 ij.2.1 ξ η := by
  have hs : (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))) = insert (0, 0)
      (Finset.univ.filter fun p : Fin (N + 1) × Fin (N + 1) ↦ 1 ≤ max p.1.1 p.2.1) := by
    ext ⟨i, j⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      true_iff, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]; omega
  rw [cartModalEval_apply]; nth_rw 1 [hs]; rw [Finset.sum_insert (by simp), cartOE_flow_zeroComp_eq]
  congr 1; refine Finset.sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_
  rw [cartOE_flow_apply, ite_eq_right_iff.mpr fun ⟨hi, hj⟩ ↦ by
    have := (Finset.mem_filter.mp hij).2; simp [hi, hj] at this]
theorem integral_cartModalEval_oeFlow_eq : ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
    cartModalEval N (oeFlow (cartModalSubmodule N) N (fun m ↦ s * δ m) Δt u) ξ η =
      ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, cartModalEval N u ξ η := by
  rw [integral_cartModalEval_eq, integral_cartModalEval_eq, cartOE_flow_zeroComp_eq]
end
/-- Cell-averaged Euler maximum wave speed `‖ū‖ + c̄`. -/
def eulerCellWaveSpeed (γ : ℝ) (uAvg : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (eulerVelX uAvg ^ 2 + eulerVelY uAvg ^ 2) + eulerSoundSpeed2D γ uAvg
theorem eulerCellWaveSpeed_def (γ : ℝ) (uAvg : Fin 4 → ℝ) : eulerCellWaveSpeed γ uAvg =
    Real.sqrt (eulerVelX uAvg ^ 2 + eulerVelY uAvg ^ 2) + eulerSoundSpeed2D γ uAvg := by rfl
@[simp, grind =] theorem eulerCellWaveSpeed_apply (γ : ℝ) (uAvg : Fin 4 → ℝ) :
    eulerCellWaveSpeed γ uAvg =
      Real.sqrt (eulerVelX uAvg ^ 2 + eulerVelY uAvg ^ 2) + eulerSoundSpeed2D γ uAvg := by rfl
theorem eulerCellWaveSpeed_nonneg (γ : ℝ) (uAvg : Fin 4 → ℝ) : 0 ≤ eulerCellWaveSpeed γ uAvg := by
  rw [eulerCellWaveSpeed_apply, eulerSoundSpeed2D_eq]; positivity
end CartesianModal

/-! ### 2. Mapped Weighted LGL Hilbert Carrier and Subspace Filtrations -/
section WeightedLGLHilbert
section
variable (N : ℕ) (J : Fin (N + 1) → Fin (N + 1) → ℝ)
/-- Isometric multiplier embedding nodal arrays on `Ω_e` into weighted `EuclideanSpace ℝ`. -/
def weightedLGLMap (u : Fin (N + 1) → Fin (N + 1) → ℝ) : EuclideanSpace ℝ (Fin (N + 1) ×
    Fin (N + 1)) := WithLp.toLp 2 (fun ij ↦
  Real.sqrt (gllWeights N ij.1 * gllWeights N ij.2 * J ij.1 ij.2) * u ij.1 ij.2)
theorem weightedLGLMap_def : weightedLGLMap N J = fun u ↦ WithLp.toLp 2 (fun ij ↦
    Real.sqrt (gllWeights N ij.1 * gllWeights N ij.2 * J ij.1 ij.2) * u ij.1 ij.2) := by rfl
@[simp, grind =] theorem weightedLGLMap_apply (u : Fin (N + 1) → Fin (N + 1) → ℝ) (ij : _) :
    weightedLGLMap N J u ij =
      Real.sqrt (gllWeights N ij.1 * gllWeights N ij.2 * J ij.1 ij.2) * u ij.1 ij.2 := by rfl
theorem weightedLGLMap_add (u v : Fin (N + 1) → Fin (N + 1) → ℝ) :
    weightedLGLMap N J (u + v) = weightedLGLMap N J u + weightedLGLMap N J v := by
  ext ij; simp [mul_add]
theorem weightedLGLMap_smul (c : ℝ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    weightedLGLMap N J (c • u) = c • weightedLGLMap N J u := by ext ij; simp; ring
/-- Inverse map from `EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))` back to nodal arrays. -/
def weightedLGLUnmap (x : EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))) (i j : Fin (N + 1)) : ℝ :=
  x (i, j) / Real.sqrt (gllWeights N i * gllWeights N j * J i j)
theorem weightedLGLUnmap_def : weightedLGLUnmap N J = fun x i j ↦
    x (i, j) / Real.sqrt (gllWeights N i * gllWeights N j * J i j) := by rfl
@[simp, grind =] theorem weightedLGLUnmap_apply (x : EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1)))
    (i j : Fin (N + 1)) : weightedLGLUnmap N J x i j =
      x (i, j) / Real.sqrt (gllWeights N i * gllWeights N j * J i j) := by rfl
/-- Weighted LGL `L^2` norm on `Ω_e`. -/
def weightedLGLNorm (u : Fin (N + 1) → Fin (N + 1) → ℝ) : ℝ := ‖weightedLGLMap N J u‖
theorem weightedLGLNorm_def : weightedLGLNorm N J = fun u ↦ ‖weightedLGLMap N J u‖ := by rfl
@[simp, grind =] theorem weightedLGLNorm_apply (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    weightedLGLNorm N J u = ‖weightedLGLMap N J u‖ := by rfl
/-- Weighted LGL cell average on `Ω_e`. -/
def weightedLGLAvg (u : Fin (N + 1) → Fin (N + 1) → ℝ) : ℝ :=
  (∑ q₁, ∑ q₂, gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂ * u q₁ q₂) /
    (∑ q₁, ∑ q₂, gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂)
theorem weightedLGLAvg_def : weightedLGLAvg N J = fun u ↦
    (∑ q₁, ∑ q₂, gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂ * u q₁ q₂) /
      (∑ q₁, ∑ q₂, gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂) := by rfl
@[simp, grind =] theorem weightedLGLAvg_apply (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    weightedLGLAvg N J u = (∑ q₁, ∑ q₂, gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂ * u q₁ q₂) /
      (∑ q₁, ∑ q₂, gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂) := by rfl
/-- Nodal `L^∞` deviation `‖u - ū‖_∞` on `Ω_e`. -/
def weightedLGLLinfDev (u : Fin (N + 1) → Fin (N + 1) → ℝ) : ℝ := Finset.sup' Finset.univ
  Finset.univ_nonempty fun idx : Fin (N + 1) × Fin (N + 1) ↦ |u idx.1 idx.2 - weightedLGLAvg N J u|
theorem weightedLGLLinfDev_def : weightedLGLLinfDev N J = fun u ↦ Finset.sup' Finset.univ
    Finset.univ_nonempty fun idx : Fin (N + 1) × Fin (N + 1) ↦
      |u idx.1 idx.2 - weightedLGLAvg N J u| := by rfl
@[simp, grind =] theorem weightedLGLLinfDev_apply (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    weightedLGLLinfDev N J u = Finset.sup' Finset.univ Finset.univ_nonempty fun idx : Fin (N + 1) ×
      Fin (N + 1) ↦ |u idx.1 idx.2 - weightedLGLAvg N J u| := by rfl
theorem weightedLGLLinfDev_nonneg (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    0 ≤ weightedLGLLinfDev N J u := le_trans (abs_nonneg _) (Finset.le_sup' (fun idx : Fin (N + 1) ×
      Fin (N + 1) ↦ |u idx.1 idx.2 - weightedLGLAvg N J u|) (Finset.mem_univ (0, 0)))
theorem weightedLGLLinfDev_eq_zero_iff (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    weightedLGLLinfDev N J u = 0 ↔ ∀ i j, u i j = weightedLGLAvg N J u := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ le_antisymm (Finset.sup'_le _ _ fun idx _ ↦ by
    simp [h idx.1 idx.2]) (weightedLGLLinfDev_nonneg N J u)⟩
  have hle := Finset.le_sup' (fun idx : Fin (N + 1) × Fin (N + 1) ↦
    |u idx.1 idx.2 - weightedLGLAvg N J u|) (Finset.mem_univ (i, j))
  rw [← weightedLGLLinfDev_apply, h] at hle; exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
/-- Mapped physical-space polynomial filtration spanned by `{x^a y^b | a ≤ m ∧ b ≤ m}`. -/
def curvPolySubmodule (xNode yNode : Fin (N + 1) → Fin (N + 1) → ℝ) (m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))) := Submodule.span ℝ {x | ∃ a b : ℕ,
  a ≤ m ∧ b ≤ m ∧ x = weightedLGLMap N J (fun i j ↦ xNode i j ^ a * yNode i j ^ b)}
theorem curvPolySubmodule_def (xNode yNode : Fin (N + 1) → Fin (N + 1) → ℝ) (m : ℕ) :
    curvPolySubmodule N J xNode yNode m = Submodule.span ℝ {x | ∃ a b : ℕ, a ≤ m ∧ b ≤ m ∧
      x = weightedLGLMap N J (fun i j ↦ xNode i j ^ a * yNode i j ^ b)} := by rfl
theorem curvPolySubmodule_mono (xNode yNode : Fin (N + 1) → Fin (N + 1) → ℝ) {m n : ℕ}
    (hmn : m ≤ n) : curvPolySubmodule N J xNode yNode m ≤ curvPolySubmodule N J xNode yNode n :=
  Submodule.span_mono fun _ ⟨a, b, ha, hb, h⟩ ↦ ⟨a, b, ha.trans hmn, hb.trans hmn, h⟩
theorem const_mem_curvPolySubmodule_zero (xNode yNode : Fin (N + 1) → Fin (N + 1) → ℝ) (c : ℝ) :
    weightedLGLMap N J (fun _ _ ↦ c) ∈ curvPolySubmodule N J xNode yNode 0 := by
  rw [show weightedLGLMap N J (fun _ _ ↦ c) = c • weightedLGLMap N J (fun i j ↦ xNode i j ^ 0 *
    yNode i j ^ 0) by rw [← weightedLGLMap_smul]; congr 1; ext i j; simp]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 0, le_rfl, le_rfl, rfl⟩)
/-- Mapped reference-element polynomial filtration `{v : v ∘ Φ^e ∈ ℚ_m(Ω_ref)}`. -/
def refWeightedSubmodule (m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))) :=
  curvPolySubmodule N J (fun i _ ↦ gllNodes N i) (fun _ j ↦ gllNodes N j) m
theorem refWeightedSubmodule_def (m : ℕ) : refWeightedSubmodule N J m =
    curvPolySubmodule N J (fun i _ ↦ gllNodes N i) (fun _ j ↦ gllNodes N j) m := by rfl
theorem refWeightedSubmodule_mono {m n : ℕ} (hmn : m ≤ n) :
    refWeightedSubmodule N J m ≤ refWeightedSubmodule N J n := curvPolySubmodule_mono N J _ _ hmn
theorem const_mem_refWeightedSubmodule_zero (c : ℝ) :
    weightedLGLMap N J (fun _ _ ↦ c) ∈ refWeightedSubmodule N J 0 :=
  const_mem_curvPolySubmodule_zero N J _ _ c
@[simp, grind =] theorem mem_refWeightedSubmodule_zero_iff
    (x : EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))) :
    x ∈ refWeightedSubmodule N J 0 ↔ ∃ c : ℝ, x = weightedLGLMap N J (fun _ _ ↦ c) := by
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ const_mem_refWeightedSubmodule_zero N J c⟩
  rw [refWeightedSubmodule_def, curvPolySubmodule_def] at hx
  refine Submodule.span_induction ?_ ⟨0, by ext ij; simp⟩
    (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by rw [h₁, h₂, ← weightedLGLMap_add]; rfl⟩)
    (fun a _ _ ⟨c, hc⟩ ↦ ⟨a * c, by rw [hc, ← weightedLGLMap_smul]; rfl⟩) hx
  rintro _ ⟨a, b, ha, hb, rfl⟩; rw [Nat.le_zero.mp ha, Nat.le_zero.mp hb]; exact ⟨1, by simp⟩
theorem refPoly_mul_mem_refWeightedSubmodule {m : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ m) : weightedLGLMap N J (fun i j ↦ p.eval (gllNodes N i) *
      q.eval (gllNodes N j)) ∈ refWeightedSubmodule N J m := by
  rw [show weightedLGLMap N J (fun i j ↦ p.eval (gllNodes N i) * q.eval (gllNodes N j)) =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), (p.coeff a * q.coeff b) •
        weightedLGLMap N J (fun i j ↦ gllNodes N i ^ a * gllNodes N j ^ b) by
    ext ⟨i, j⟩; rw [piLp_sum_apply, weightedLGLMap_apply, Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le hp), Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq),
      Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [piLp_sum_apply, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, weightedLGLMap_apply]; ring]
  exact Submodule.sum_mem _ fun a ha ↦ Submodule.sum_mem _ fun b hb ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨a, b, Nat.lt_succ_iff.mp (Finset.mem_range.mp ha),
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hb), rfl⟩)
end
section
variable {N : ℕ} {J : Fin (N + 1) → Fin (N + 1) → ℝ}
private lemma weightedLGL_weight_pos (hN : 1 ≤ N) (hJ : ∀ i j, 0 < J i j) (i j : Fin (N + 1)) :
    0 < gllWeights N i * gllWeights N j * J i j :=
  mul_pos (mul_pos (gllWeights_pos hN i) (gllWeights_pos hN j)) (hJ i j)
private lemma weightedLGLMass_pos (hN : 1 ≤ N) (hJ : ∀ i j, 0 < J i j) :
    0 < ∑ q₁ : Fin (N + 1), ∑ q₂ : Fin (N + 1), gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂ :=
  Finset.sum_pos (fun q₁ _ ↦ Finset.sum_pos (fun q₂ _ ↦ weightedLGL_weight_pos hN hJ q₁ q₂)
    Finset.univ_nonempty) Finset.univ_nonempty
theorem weightedLGLUnmap_weightedLGLMap (hN : 1 ≤ N) (hJ : ∀ i j, 0 < J i j)
    (u : Fin (N + 1) → Fin (N + 1) → ℝ) : weightedLGLUnmap N J (weightedLGLMap N J u) = u := by
  ext i j; rw [weightedLGLUnmap_apply, weightedLGLMap_apply]
  exact mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (weightedLGL_weight_pos hN hJ i j))
theorem weightedLGLMap_weightedLGLUnmap (hN : 1 ≤ N) (hJ : ∀ i j, 0 < J i j)
    (x : EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))) :
    weightedLGLMap N J (weightedLGLUnmap N J x) = x := by
  ext ⟨i, j⟩; rw [weightedLGLMap_apply, weightedLGLUnmap_apply]; dsimp only
  exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (weightedLGL_weight_pos hN hJ i j))
/-- Exact LGL weighted inner product identity on `Ω_e`. -/
theorem weightedLGLMap_inner_eq (hN : 1 ≤ N) (hJ : ∀ i j, 0 ≤ J i j)
    (u v : Fin (N + 1) → Fin (N + 1) → ℝ) : ⟪weightedLGLMap N J u, weightedLGLMap N J v⟫_ℝ =
      ∑ q₁, ∑ q₂, gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂ * u q₁ q₂ * v q₁ q₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
  simp only [star_trivial, weightedLGLMap_apply]; rw [mul_mul_mul_comm, Real.mul_self_sqrt
    (mul_nonneg (mul_nonneg (gllWeights_pos hN q₁).le (gllWeights_pos hN q₂).le) (hJ q₁ q₂))]; ring
theorem weightedLGLNorm_sq_eq (hN : 1 ≤ N) (hJ : ∀ i j, 0 ≤ J i j)
    (u : Fin (N + 1) → Fin (N + 1) → ℝ) : weightedLGLNorm N J u ^ 2 =
      ∑ q₁, ∑ q₂, gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂ * u q₁ q₂ ^ 2 := by
  rw [weightedLGLNorm_apply, ← real_inner_self_eq_norm_sq, weightedLGLMap_inner_eq hN hJ]
  exact Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ by ring
theorem weightedLGLAvg_const (hN : 1 ≤ N) (hJ : ∀ i j, 0 < J i j) (c : ℝ) :
    weightedLGLAvg N J (fun _ _ ↦ c) = c := by
  simp only [weightedLGLAvg_apply, ← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ (weightedLGLMass_pos hN hJ).ne'
theorem weightedLGLLinfDev_const (hN : 1 ≤ N) (hJ : ∀ i j, 0 < J i j) (c : ℝ) :
    weightedLGLLinfDev N J (fun _ _ ↦ c) = 0 :=
  (weightedLGLLinfDev_eq_zero_iff N J _).mpr fun _ _ ↦ (weightedLGLAvg_const hN hJ c).symm
private lemma lagrange_basis_natDegree_le (N : ℕ) (i₀ : Fin (N + 1)) :
    (Lagrange.basis Finset.univ (gllNodes N) i₀).natDegree ≤ N := by
  simpa using Polynomial.natDegree_le_of_degree_le
    (by rw [Lagrange.degree_basis (injective_gllNodes N).injOn (Finset.mem_univ i₀)]; simp)
theorem refWeightedSubmodule_top (hN : 1 ≤ N) (hJ : ∀ i j, 0 < J i j) :
    refWeightedSubmodule N J N = ⊤ := by
  rw [eq_top_iff]; refine fun x _ ↦ ?_; rw [piLp_eq_sum_single x]
  refine Submodule.sum_mem _ fun ⟨i₀, j₀⟩ _ ↦ Submodule.smul_mem _ _ ?_
  let p := Lagrange.basis Finset.univ (gllNodes N) i₀
  let q := Lagrange.basis Finset.univ (gllNodes N) j₀
  have hsing : EuclideanSpace.single (i₀, j₀) (1 : ℝ) = (Real.sqrt (gllWeights N i₀ *
      gllWeights N j₀ * J i₀ j₀))⁻¹ • weightedLGLMap N J (fun i j ↦ p.eval (gllNodes N i) *
        q.eval (gllNodes N j)) := by
    ext ⟨i, j⟩; rw [PiLp.smul_apply, smul_eq_mul, weightedLGLMap_apply, show (EuclideanSpace.single
      (i₀, j₀) (1 : ℝ)) (i, j) = if i = i₀ ∧ j = j₀ then 1 else 0 by simp [Prod.ext_iff, eq_comm]]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; dsimp only [p, q]
      simp only [Lagrange.eval_basis_self (injective_gllNodes N).injOn (Finset.mem_univ _),
        mul_one, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (weightedLGL_weight_pos hN hJ i j))]
    · dsimp only [p, q]; by_cases hi : i = i₀
      · simp only [Lagrange.eval_basis_of_ne (fun hj ↦ h ⟨hi, hj.symm⟩) (Finset.mem_univ _),
          mul_zero]
      · simp only [Lagrange.eval_basis_of_ne (Ne.symm hi) (Finset.mem_univ _), zero_mul, mul_zero]
  exact hsing ▸ Submodule.smul_mem _ _ (refPoly_mul_mem_refWeightedSubmodule N J
    (lagrange_basis_natDegree_le N i₀) (lagrange_basis_natDegree_le N j₀))
end
end WeightedLGLHilbert

/-! ### 3. Curvilinear OEDG, Damping Coefficients, Shock Indicator, and Selective Filter -/
section CurvilinearOEDG
section
variable (N : ℕ) (V : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))))
  (J : Fin (N + 1) → Fin (N + 1) → ℝ) (δ : ℕ → ℝ) (s Δt : ℝ)
  (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ) (k : Fin 4)
/-- Component-wise curvilinear Euler OE operator. -/
def curvEulerOE : Fin (N + 1) → Fin (N + 1) → ℝ :=
  weightedLGLUnmap N J (oeFlow V N (fun m ↦ s * δ m) Δt (weightedLGLMap N J (U k)))
theorem curvEulerOE_def : curvEulerOE N V J δ s Δt = fun U k ↦
    weightedLGLUnmap N J (oeFlow V N (fun m ↦ s * δ m) Δt (weightedLGLMap N J (U k))) := by rfl
@[simp, grind =] theorem curvEulerOE_apply : curvEulerOE N V J δ s Δt U k =
    weightedLGLUnmap N J (oeFlow V N (fun m ↦ s * δ m) Δt (weightedLGLMap N J (U k))) := by rfl
end

section
variable {N : ℕ} (V : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))))
  {J : Fin (N + 1) → Fin (N + 1) → ℝ} (δ : ℕ → ℝ)
theorem curvEulerOE_conserves_weighted_sum (hN : 1 ≤ N) (hJ : ∀ i j, 0 < J i j)
    (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) (hconst : weightedLGLMap N J (fun _ _ ↦ 1) ∈ V 0)
    (s Δt : ℝ) (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ) (k : Fin 4) :
    ∑ q₁, ∑ q₂, gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂ * curvEulerOE N V J δ s Δt U k q₁ q₂ =
      ∑ q₁, ∑ q₂, gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂ * U k q₁ q₂ := by
  have hi := inner_oeFlow_eq_of_mem_V0 V hmono N (fun m ↦ s * δ m) Δt (weightedLGLMap N J (U k))
    hconst
  rw [← weightedLGLMap_weightedLGLUnmap hN hJ (oeFlow V N _ Δt _), weightedLGLMap_inner_eq hN
    fun i j ↦ (hJ i j).le, weightedLGLMap_inner_eq hN fun i j ↦ (hJ i j).le] at hi
  simpa [curvEulerOE_apply] using hi
theorem curvEulerOE_norm_le (hN : 1 ≤ N) (hJ : ∀ i j, 0 < J i j)
    (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) {s Δt : ℝ} (hs : 0 ≤ s) (hΔt : 0 ≤ Δt)
    (hδ : ∀ m ≤ N, 0 ≤ δ m) {U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ} {k : Fin 4}
    (hu : weightedLGLMap N J (U k) ∈ V N) :
    weightedLGLNorm N J (curvEulerOE N V J δ s Δt U k) ≤ weightedLGLNorm N J (U k) := by
  rw [weightedLGLNorm_apply, weightedLGLNorm_apply, curvEulerOE_apply,
    weightedLGLMap_weightedLGLUnmap hN hJ]
  exact norm_oeFlow_le V hmono N (fun m ↦ s * δ m) hΔt (fun m hm ↦ mul_nonneg hs (hδ m hm)) hu
theorem curvEulerOE_const_eq (hN : 1 ≤ N) (hJ : ∀ i j, 0 < J i j)
    (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) (hconst : weightedLGLMap N J (fun _ _ ↦ 1) ∈ V 0)
    (s Δt : ℝ) (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ) {k : Fin 4} {c : ℝ}
    (hc : U k = fun _ _ ↦ c) : curvEulerOE N V J δ s Δt U k = U k := by
  have hx : weightedLGLMap N J (U k) ∈ V 0 := (show weightedLGLMap N J (U k) =
    c • weightedLGLMap N J (fun _ _ ↦ 1) by rw [hc, ← weightedLGLMap_smul]; congr 1; ext; simp) ▸
      Submodule.smul_mem _ _ hconst
  rw [curvEulerOE_apply, oeFlow_apply, oeZeroComp_eq_self_of_mem V hx,
    Finset.sum_eq_zero fun m _ ↦ by rw [oeDelta_apply, oeProj_natCast_eq_self_of_mem V
      (hmono (Nat.zero_le m) hx), oeProj_natCast_eq_self_of_mem V (hmono (Nat.zero_le _) hx),
      sub_self, smul_zero], add_zero, weightedLGLUnmap_weightedLGLMap hN hJ]
end
section
variable (N : ℕ) (ds jump : Fin (N + 1) → ℝ)
/-- Face-averaged absolute jump `(1 / |f|) ∫_f |jump| dS` approximated by LGL face quadrature. -/
def faceAbsJumpAvg : ℝ := (∑ q, gllWeights N q * ds q * |jump q|) / (∑ q, gllWeights N q * ds q)
theorem faceAbsJumpAvg_def : faceAbsJumpAvg N ds = fun jump ↦
    (∑ q, gllWeights N q * ds q * |jump q|) / (∑ q, gllWeights N q * ds q) := by rfl
@[simp, grind =] theorem faceAbsJumpAvg_apply : faceAbsJumpAvg N ds jump =
    (∑ q, gllWeights N q * ds q * |jump q|) / (∑ q, gllWeights N q * ds q) := by rfl
end
theorem faceAbsJumpAvg_nonneg {N : ℕ} (hN : 1 ≤ N) {ds : Fin (N + 1) → ℝ} (hds : ∀ q, 0 ≤ ds q)
    (jump : Fin (N + 1) → ℝ) : 0 ≤ faceAbsJumpAvg N ds jump :=
  div_nonneg (Finset.sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (gllWeights_pos hN q).le (hds q))
    (abs_nonneg _)) (Finset.sum_nonneg fun q _ ↦ mul_nonneg (gllWeights_pos hN q).le (hds q))
private lemma two_mul_nat_sub_one_pos {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < 2 * (N : ℝ) - 1 := by
  have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith
section
variable (N : ℕ) (he : ℝ) (m : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) (jX jY : ℕ → Fin (N + 1) → ℝ)
/-- Cartesian scalar face damping coefficient. -/
def cartScalarFaceSigma : ℝ := let d := weightedLGLLinfDev N (fun _ _ ↦ 1) u; if d ≤ 0 then 0 else
  ((2 * (m : ℝ) + 1) * he ^ m) / (2 * (2 * (N : ℝ) - 1) * (m.factorial : ℝ)) *
    (∑ n ∈ Finset.range (m + 1), ((1 / 2 : ℝ) * ∑ q, gllWeights N q * |jX n q|) / d +
      ∑ n ∈ Finset.range (m + 1), ((1 / 2 : ℝ) * ∑ q, gllWeights N q * |jY n q|) / d)
theorem cartScalarFaceSigma_def : cartScalarFaceSigma N he m = fun u jX jY ↦
    let d := weightedLGLLinfDev N (fun _ _ ↦ 1) u; if d ≤ 0 then 0 else ((2 * (m : ℝ) + 1) *
      he ^ m) / (2 * (2 * (N : ℝ) - 1) * (m.factorial : ℝ)) * (∑ n ∈ Finset.range (m + 1),
        ((1 / 2 : ℝ) * ∑ q, gllWeights N q * |jX n q|) / d + ∑ n ∈ Finset.range (m + 1),
          ((1 / 2 : ℝ) * ∑ q, gllWeights N q * |jY n q|) / d) := by rfl
@[simp, grind =] theorem cartScalarFaceSigma_apply : cartScalarFaceSigma N he m u jX jY =
    let d := weightedLGLLinfDev N (fun _ _ ↦ 1) u; if d ≤ 0 then 0 else ((2 * (m : ℝ) + 1) *
      he ^ m) / (2 * (2 * (N : ℝ) - 1) * (m.factorial : ℝ)) * (∑ n ∈ Finset.range (m + 1),
        ((1 / 2 : ℝ) * ∑ q, gllWeights N q * |jX n q|) / d + ∑ n ∈ Finset.range (m + 1),
          ((1 / 2 : ℝ) * ∑ q, gllWeights N q * |jY n q|) / d) := by rfl
end
section
variable (N : ℕ) (he : ℝ) (m : ℕ) (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ)
  (jumpX jumpY : Fin 4 → Fin 4 → ℕ → Fin (N + 1) → ℝ) (f : Fin 4)
/-- Cartesian Euler face damping coefficient maximizing across state components. -/
def cartEulerFaceSigma : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
  (fun r ↦ cartScalarFaceSigma N he m (U r) (jumpX f r) (jumpY f r))
theorem cartEulerFaceSigma_def : cartEulerFaceSigma N he m = fun U jumpX jumpY f ↦ Finset.sup'
    Finset.univ Finset.univ_nonempty (fun r ↦ cartScalarFaceSigma N he m (U r) (jumpX f r)
      (jumpY f r)) := by rfl
@[simp, grind =] theorem cartEulerFaceSigma_apply : cartEulerFaceSigma N he m U jumpX jumpY f =
    Finset.sup' Finset.univ Finset.univ_nonempty (fun r ↦ cartScalarFaceSigma N he m (U r)
      (jumpX f r) (jumpY f r)) := by rfl
end
section
variable (N : ℕ) (γ he : ℝ) (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ)
  (jumpX jumpY : Fin 4 → Fin 4 → ℕ → Fin (N + 1) → ℝ) (m : ℕ)
/-- Cartesian element damping coefficient summed over element faces. -/
def cartOEDeltaCoeff : ℝ := (eulerCellWaveSpeed γ (fun r ↦ weightedLGLAvg N (fun _ _ ↦ 1) (U r)) /
  he) * ∑ f : Fin 4, cartEulerFaceSigma N he m U jumpX jumpY f
theorem cartOEDeltaCoeff_def : cartOEDeltaCoeff N γ he = fun U jumpX jumpY m ↦
    (eulerCellWaveSpeed γ (fun r ↦ weightedLGLAvg N (fun _ _ ↦ 1) (U r)) / he) *
      ∑ f : Fin 4, cartEulerFaceSigma N he m U jumpX jumpY f := by rfl
@[simp, grind =] theorem cartOEDeltaCoeff_apply : cartOEDeltaCoeff N γ he U jumpX jumpY m =
    (eulerCellWaveSpeed γ (fun r ↦ weightedLGLAvg N (fun _ _ ↦ 1) (U r)) / he) *
      ∑ f : Fin 4, cartEulerFaceSigma N he m U jumpX jumpY f := by rfl
end
theorem cartScalarFaceSigma_nonneg {N : ℕ} (hN : 1 ≤ N) {he : ℝ} (hhe : 0 < he) (m : ℕ)
    (u : Fin (N + 1) → Fin (N + 1) → ℝ) (jumpX jumpY : ℕ → Fin (N + 1) → ℝ) :
    0 ≤ cartScalarFaceSigma N he m u jumpX jumpY := by
  rw [cartScalarFaceSigma_apply]; dsimp only; split_ifs with hdev; · exact le_rfl
  have hdp := lt_of_not_ge hdev; have hN1 := two_mul_nat_sub_one_pos hN
  refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> exact Finset.sum_nonneg fun n _ ↦
    div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ ↦
      mul_nonneg (gllWeights_pos hN q).le (abs_nonneg _))) hdp.le
theorem cartEulerFaceSigma_nonneg {N : ℕ} (hN : 1 ≤ N) {he : ℝ} (hhe : 0 < he) (m : ℕ)
    (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ)
    (jumpX jumpY : Fin 4 → Fin 4 → ℕ → Fin (N + 1) → ℝ) (f : Fin 4) :
    0 ≤ cartEulerFaceSigma N he m U jumpX jumpY f :=
  le_trans (cartScalarFaceSigma_nonneg hN hhe m (U 0) (jumpX f 0) (jumpY f 0)) (Finset.le_sup'
    (fun r ↦ cartScalarFaceSigma N he m (U r) (jumpX f r) (jumpY f r)) (Finset.mem_univ 0))
theorem cartOEDeltaCoeff_nonneg {N : ℕ} (hN : 1 ≤ N) (γ : ℝ) {he : ℝ} (hhe : 0 < he)
    (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ)
    (jumpX jumpY : Fin 4 → Fin 4 → ℕ → Fin (N + 1) → ℝ) (m : ℕ) :
    0 ≤ cartOEDeltaCoeff N γ he U jumpX jumpY m :=
  mul_nonneg (div_nonneg (eulerCellWaveSpeed_nonneg _ _) hhe.le)
    (Finset.sum_nonneg fun f _ ↦ cartEulerFaceSigma_nonneg hN hhe m U jumpX jumpY f)
section
variable (N : ℕ) (he : ℝ) (J : Fin (N + 1) → Fin (N + 1) → ℝ) (ds : Fin (N + 1) → ℝ)
  (f : Fin 4) (m : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) (uNbr : Fin (N + 1) → ℝ)
  (derivJump : (ℕ × ℕ) → Fin (N + 1) → ℝ)
/-- Curvilinear scalar face damping coefficient summing mixed-derivative jumps. -/
def curvScalarFaceSigma : ℝ := let d := weightedLGLLinfDev N J u; if d ≤ 0 then 0 else
  ((2 * (m : ℝ) + 1) * he ^ m) / (2 * (2 * (N : ℝ) - 1) * (m.factorial : ℝ)) * ∑ α ∈
    (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun α ↦ α.1 + α.2 ≤ m),
      faceAbsJumpAvg N ds (if α = (0, 0) then (fun q ↦ gridBdryTrace N u f q - uNbr q) else
        derivJump α) / d
theorem curvScalarFaceSigma_def : curvScalarFaceSigma N he J ds f m = fun u uNbr derivJump ↦
    let d := weightedLGLLinfDev N J u; if d ≤ 0 then 0 else ((2 * (m : ℝ) + 1) * he ^ m) /
    (2 * (2 * (N : ℝ) - 1) * (m.factorial : ℝ)) * ∑ α ∈ (Finset.range (m + 1) ×ˢ
    Finset.range (m + 1)).filter (fun α ↦ α.1 + α.2 ≤ m), faceAbsJumpAvg N ds (if α = (0, 0)
    then (fun q ↦ gridBdryTrace N u f q - uNbr q) else derivJump α) / d := by rfl
@[simp, grind =] theorem curvScalarFaceSigma_apply : curvScalarFaceSigma N he J ds f m u uNbr
    derivJump = let d := weightedLGLLinfDev N J u; if d ≤ 0 then 0 else ((2 * (m : ℝ) + 1) *
    he ^ m) / (2 * (2 * (N : ℝ) - 1) * (m.factorial : ℝ)) * ∑ α ∈ (Finset.range (m + 1) ×ˢ
    Finset.range (m + 1)).filter (fun α ↦ α.1 + α.2 ≤ m), faceAbsJumpAvg N ds (if α = (0, 0)
    then (fun q ↦ gridBdryTrace N u f q - uNbr q) else derivJump α) / d := by rfl
end
section
variable (N : ℕ) (he : ℝ) (J : Fin (N + 1) → Fin (N + 1) → ℝ) (ds : Fin 4 → Fin (N + 1) → ℝ)
  (m : ℕ) (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ) (uNbr : Fin 4 → Fin 4 → Fin (N + 1) → ℝ)
  (derivJump : Fin 4 → Fin 4 → (ℕ × ℕ) → Fin (N + 1) → ℝ) (f : Fin 4)
/-- Curvilinear Euler face damping coefficient maximizing across state components. -/
def curvEulerFaceSigma : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
  (fun r ↦ curvScalarFaceSigma N he J (ds f) f m (U r) (uNbr r f) (derivJump r f))
theorem curvEulerFaceSigma_def : curvEulerFaceSigma N he J ds m = fun U uNbr derivJump f ↦
    Finset.sup' Finset.univ Finset.univ_nonempty (fun r ↦ curvScalarFaceSigma N he J (ds f) f m
      (U r) (uNbr r f) (derivJump r f)) := by rfl
@[simp, grind =] theorem curvEulerFaceSigma_apply :
    curvEulerFaceSigma N he J ds m U uNbr derivJump f = Finset.sup' Finset.univ
      Finset.univ_nonempty (fun r ↦ curvScalarFaceSigma N he J (ds f) f m (U r) (uNbr r f)
        (derivJump r f)) := by rfl
end
section
variable (N : ℕ) (γ he : ℝ) (J : Fin (N + 1) → Fin (N + 1) → ℝ) (ds : Fin 4 → Fin (N + 1) → ℝ)
  (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ) (uNbr : Fin 4 → Fin 4 → Fin (N + 1) → ℝ)
  (derivJump : Fin 4 → Fin 4 → (ℕ × ℕ) → Fin (N + 1) → ℝ) (m : ℕ)
/-- Curvilinear element damping coefficient summed over element faces. -/
def curvOEDeltaCoeff : ℝ := (eulerCellWaveSpeed γ (fun r ↦ weightedLGLAvg N J (U r)) / he) *
  ∑ f : Fin 4, curvEulerFaceSigma N he J ds m U uNbr derivJump f
theorem curvOEDeltaCoeff_def : curvOEDeltaCoeff N γ he J ds = fun U uNbr derivJump m ↦
    (eulerCellWaveSpeed γ (fun r ↦ weightedLGLAvg N J (U r)) / he) *
      ∑ f : Fin 4, curvEulerFaceSigma N he J ds m U uNbr derivJump f := by rfl
@[simp, grind =] theorem curvOEDeltaCoeff_apply : curvOEDeltaCoeff N γ he J ds U uNbr derivJump m =
    (eulerCellWaveSpeed γ (fun r ↦ weightedLGLAvg N J (U r)) / he) *
      ∑ f : Fin 4, curvEulerFaceSigma N he J ds m U uNbr derivJump f := by rfl
end
section
variable {N : ℕ} {he : ℝ} (J : Fin (N + 1) → Fin (N + 1) → ℝ)
theorem curvScalarFaceSigma_nonneg (hN : 1 ≤ N) (hhe : 0 < he) {ds : Fin (N + 1) → ℝ}
    (hds : ∀ q, 0 ≤ ds q) (f : Fin 4) (m : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (uNbr : Fin (N + 1) → ℝ) (derivJump : (ℕ × ℕ) → Fin (N + 1) → ℝ) :
    0 ≤ curvScalarFaceSigma N he J ds f m u uNbr derivJump := by
  rw [curvScalarFaceSigma_apply]; dsimp only; split_ifs with hdev; · exact le_rfl
  have hdp := lt_of_not_ge hdev; have hN1 := two_mul_nat_sub_one_pos hN
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun α _ ↦
    div_nonneg (faceAbsJumpAvg_nonneg hN hds _) hdp.le)
theorem curvEulerFaceSigma_nonneg (hN : 1 ≤ N) (hhe : 0 < he) {ds : Fin 4 → Fin (N + 1) → ℝ}
    (hds : ∀ f q, 0 ≤ ds f q) (m : ℕ) (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ)
    (uNbr : Fin 4 → Fin 4 → Fin (N + 1) → ℝ)
    (derivJump : Fin 4 → Fin 4 → (ℕ × ℕ) → Fin (N + 1) → ℝ) (f : Fin 4) :
    0 ≤ curvEulerFaceSigma N he J ds m U uNbr derivJump f :=
  le_trans (curvScalarFaceSigma_nonneg J hN hhe (hds f) f m (U 0) (uNbr 0 f) (derivJump 0 f))
    (Finset.le_sup' (fun r ↦ curvScalarFaceSigma N he J (ds f) f m (U r) (uNbr r f)
      (derivJump r f)) (Finset.mem_univ (0 : Fin 4)))
theorem curvOEDeltaCoeff_nonneg (hN : 1 ≤ N) (γ : ℝ) (hhe : 0 < he)
    {ds : Fin 4 → Fin (N + 1) → ℝ} (hds : ∀ f q, 0 ≤ ds f q)
    (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ) (uNbr : Fin 4 → Fin 4 → Fin (N + 1) → ℝ)
    (derivJump : Fin 4 → Fin 4 → (ℕ × ℕ) → Fin (N + 1) → ℝ) (m : ℕ) :
    0 ≤ curvOEDeltaCoeff N γ he J ds U uNbr derivJump m :=
  mul_nonneg (div_nonneg (eulerCellWaveSpeed_nonneg _ _) hhe.le)
    (Finset.sum_nonneg fun f _ ↦ curvEulerFaceSigma_nonneg J hN hhe hds m U uNbr derivJump f)
end
private lemma curvScalarFaceSigma_zero_eq (N : ℕ) (he : ℝ) (J : Fin (N + 1) → Fin (N + 1) → ℝ)
    (ds : Fin (N + 1) → ℝ) (f : Fin 4) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (uNbr : Fin (N + 1) → ℝ) (derivJump : (ℕ × ℕ) → Fin (N + 1) → ℝ) :
    curvScalarFaceSigma N he J ds f 0 u uNbr derivJump = let dev := weightedLGLLinfDev N J u
      if dev ≤ 0 then 0 else (1 / (2 * (2 * (N : ℝ) - 1))) *
        (faceAbsJumpAvg N ds (fun q ↦ gridBdryTrace N u f q - uNbr q) / dev) := by
  rw [curvScalarFaceSigma_apply]; dsimp only; split_ifs with hdev; · rfl
  rw [show ((Finset.range 1 ×ˢ Finset.range 1).filter (fun α : ℕ × ℕ ↦ α.1 + α.2 ≤ 0)) = {(0, 0)}
    by ext ⟨a, b⟩; simp [Prod.ext_iff], Finset.sum_singleton,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; simp
section
variable (N : ℕ) (J : Fin (N + 1) → Fin (N + 1) → ℝ) (ds : Fin 4 → Fin (N + 1) → ℝ)
  (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ) (uNbr : Fin 4 → Fin 4 → Fin (N + 1) → ℝ) (C : ℝ)
/-- Zero-order curvilinear shock indicator summed over element faces. -/
def oeShockIndicator : ℝ := ∑ f : Fin 4, curvEulerFaceSigma N 1 J ds 0 U uNbr 0 f
theorem oeShockIndicator_def : oeShockIndicator N J ds = fun U uNbr ↦
    ∑ f : Fin 4, curvEulerFaceSigma N 1 J ds 0 U uNbr 0 f := by rfl
@[simp, grind =] theorem oeShockIndicator_apply : oeShockIndicator N J ds U uNbr =
    ∑ f : Fin 4, curvEulerFaceSigma N 1 J ds 0 U uNbr 0 f := by rfl
/-- Troubled-cell predicate flagging elements whose shock indicator exceeds `C`. -/
def IsTroubledCell : Prop := C < oeShockIndicator N J ds U uNbr
theorem isTroubledCell_def :
    IsTroubledCell N J ds U uNbr C = (C < oeShockIndicator N J ds U uNbr) := by rfl
@[simp, grind =] theorem isTroubledCell_iff :
    IsTroubledCell N J ds U uNbr C ↔ C < oeShockIndicator N J ds U uNbr := by rfl
theorem oeShockIndicator_eq_explicit : oeShockIndicator N J ds U uNbr =
    ∑ f : Fin 4, Finset.sup' Finset.univ Finset.univ_nonempty fun r : Fin 4 ↦
      let dev := weightedLGLLinfDev N J (U r)
      if dev ≤ 0 then 0 else (1 / (2 * (2 * (N : ℝ) - 1))) *
        (faceAbsJumpAvg N (ds f) (fun q ↦ gridBdryTrace N (U r) f q - uNbr r f q) / dev) := by
  rw [oeShockIndicator_apply]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp_rw [curvEulerFaceSigma_apply, curvScalarFaceSigma_zero_eq]
theorem oeShockIndicator_const_eq_zero (hconst : ∀ r i j, U r i j = weightedLGLAvg N J (U r)) :
    oeShockIndicator N J ds U uNbr = 0 := by
  rw [oeShockIndicator_apply]; refine Finset.sum_eq_zero fun f _ ↦ ?_; rw [curvEulerFaceSigma_apply]
  have hz (r : Fin 4) : curvScalarFaceSigma N 1 J (ds f) f 0 (U r) (uNbr r f) 0 = 0 := by
    rw [curvScalarFaceSigma_zero_eq]; exact ite_eq_left_iff.mpr fun h ↦
      absurd ((weightedLGLLinfDev_eq_zero_iff N J (U r)).mpr (hconst r)).le h
  exact le_antisymm (Finset.sup'_le _ _ fun r _ ↦ (hz r).le) (le_trans (hz 0).ge
    (Finset.le_sup' (fun r ↦ curvScalarFaceSigma N 1 J (ds f) f 0 (U r) (uNbr r f) 0)
      (Finset.mem_univ (0 : Fin 4))))
end
theorem oeShockIndicator_eq_sum_curvEulerFaceSigma_zero (N : ℕ) (he : ℝ)
    (J : Fin (N + 1) → Fin (N + 1) → ℝ) (ds : Fin 4 → Fin (N + 1) → ℝ)
    (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ) (uNbr : Fin 4 → Fin 4 → Fin (N + 1) → ℝ)
    (derivJump : Fin 4 → Fin 4 → (ℕ × ℕ) → Fin (N + 1) → ℝ) : oeShockIndicator N J ds U uNbr =
      ∑ f : Fin 4, curvEulerFaceSigma N he J ds 0 U uNbr derivJump f := by
  rw [oeShockIndicator_apply]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp_rw [curvEulerFaceSigma_apply, curvScalarFaceSigma_zero_eq]
theorem oeShockIndicator_nonneg {N : ℕ} (hN : 1 ≤ N) (J : Fin (N + 1) → Fin (N + 1) → ℝ)
    {ds : Fin 4 → Fin (N + 1) → ℝ} (hds : ∀ f q, 0 ≤ ds f q)
    (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ) (uNbr : Fin 4 → Fin 4 → Fin (N + 1) → ℝ) :
    0 ≤ oeShockIndicator N J ds U uNbr := by
  rw [oeShockIndicator_apply]
  exact Finset.sum_nonneg fun f _ ↦ curvEulerFaceSigma_nonneg J hN zero_lt_one hds 0 U uNbr 0 f
section
variable (N : ℕ) (V : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1))))
  (γ he : ℝ) (J : Fin (N + 1) → Fin (N + 1) → ℝ) (ds : Fin 4 → Fin (N + 1) → ℝ)
  (derivJump : Fin 4 → Fin 4 → (ℕ × ℕ) → Fin (N + 1) → ℝ) (s Δt C : ℝ)
  (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ) (uNbr : Fin 4 → Fin 4 → Fin (N + 1) → ℝ)
/-- Selective curvilinear OEDG operator gated by the shock indicator threshold. -/
def selectiveCurvOEDG : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ :=
  if oeShockIndicator N J ds U uNbr > C then
    curvEulerOE N V J (curvOEDeltaCoeff N γ he J ds U uNbr derivJump) s Δt U else U
theorem selectiveCurvOEDG_def : selectiveCurvOEDG N V γ he J ds derivJump s Δt C = fun U uNbr ↦
    if oeShockIndicator N J ds U uNbr > C then
      curvEulerOE N V J (curvOEDeltaCoeff N γ he J ds U uNbr derivJump) s Δt U else U := by rfl
@[simp, grind =] theorem selectiveCurvOEDG_apply :
    selectiveCurvOEDG N V γ he J ds derivJump s Δt C U uNbr =
      if oeShockIndicator N J ds U uNbr > C then
        curvEulerOE N V J (curvOEDeltaCoeff N γ he J ds U uNbr derivJump) s Δt U else U := by rfl
end
section
variable {N : ℕ} (V : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1) × Fin (N + 1)))) (γ : ℝ)
  {J : Fin (N + 1) → Fin (N + 1) → ℝ} (ds : Fin 4 → Fin (N + 1) → ℝ)
  (derivJump : Fin 4 → Fin 4 → (ℕ × ℕ) → Fin (N + 1) → ℝ)
  (U : Fin 4 → Fin (N + 1) → Fin (N + 1) → ℝ) (uNbr : Fin 4 → Fin 4 → Fin (N + 1) → ℝ)
/-- Constant-state preservation of selective curvilinear OEDG for nonnegative threshold `C`. -/
theorem selectiveCurvOEDG_const_eq (he s Δt : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hconst : ∀ r i j, U r i j = weightedLGLAvg N J (U r)) :
    selectiveCurvOEDG N V γ he J ds derivJump s Δt C U uNbr = U := by
  rw [selectiveCurvOEDG_apply, oeShockIndicator_const_eq_zero N J ds U uNbr hconst]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hC)
/-- Exact weighted cell-average conservation across all 4 Euler components. -/
theorem selectiveCurvOEDG_conserves_weighted_avg (hN : 1 ≤ N) (he : ℝ)
    (hJ : ∀ i j, 0 < J i j) (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    (hconst : weightedLGLMap N J (fun _ _ ↦ 1) ∈ V 0) (s Δt C : ℝ) (k : Fin 4) :
    ∑ q₁, ∑ q₂, gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂ *
        selectiveCurvOEDG N V γ he J ds derivJump s Δt C U uNbr k q₁ q₂ =
      ∑ q₁, ∑ q₂, gllWeights N q₁ * gllWeights N q₂ * J q₁ q₂ * U k q₁ q₂ := by
  rw [selectiveCurvOEDG_apply]; split_ifs
  · exact curvEulerOE_conserves_weighted_sum V _ hN hJ hmono hconst s Δt U k
  · rfl
theorem selectiveCurvOEDG_weightedLGLAvg_eq (hN : 1 ≤ N) (he : ℝ) (hJ : ∀ i j, 0 < J i j)
    (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) (hconst : weightedLGLMap N J (fun _ _ ↦ 1) ∈ V 0)
    (s Δt C : ℝ) (k : Fin 4) :
    weightedLGLAvg N J (selectiveCurvOEDG N V γ he J ds derivJump s Δt C U uNbr k) =
      weightedLGLAvg N J (U k) := by
  simp only [weightedLGLAvg_apply, selectiveCurvOEDG_conserves_weighted_avg V γ ds derivJump U uNbr
    hN he hJ hmono hconst s Δt C k]
/-- Weighted `L^2` contraction across both branches of selective curvilinear OEDG. -/
theorem selectiveCurvOEDG_norm_le (hN : 1 ≤ N) {he : ℝ} (hhe : 0 < he) (hJ : ∀ i j, 0 < J i j)
    (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) (hds : ∀ f q, 0 ≤ ds f q) {s Δt : ℝ} (hs : 0 ≤ s)
    (hΔt : 0 ≤ Δt) (C : ℝ) {k : Fin 4} (hu : weightedLGLMap N J (U k) ∈ V N) :
    weightedLGLNorm N J (selectiveCurvOEDG N V γ he J ds derivJump s Δt C U uNbr k) ≤
      weightedLGLNorm N J (U k) := by
  rw [selectiveCurvOEDG_apply]; split_ifs
  · exact curvEulerOE_norm_le V _ hN hJ hmono hs hΔt
      (fun m _ ↦ curvOEDeltaCoeff_nonneg J hN γ hhe hds U uNbr derivJump m) hu
  · exact le_rfl
end
private lemma strict_norm_oeFlow_sq_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : ℕ → Submodule ℝ E) [∀ m, (V m).HasOrthogonalProjection] (hmono : ∀ {m n}, m ≤ n →
    V m ≤ V n) {N : ℕ} (δ : ℕ → ℝ) {s Δt : ℝ} (hs : 0 < s) (hΔt : 0 < Δt) (hδ0 : 0 < δ 0)
    (hδ : ∀ m ≤ N, 0 ≤ δ m) {x : E} (hxN : x ∈ V N) (hx0 : x ∉ V 0) :
    ‖oeFlow V N (fun m ↦ s * δ m) Δt x‖ ^ 2 < ‖x‖ ^ 2 := by
  let S k := ∑ m ∈ Finset.range (k + 1), s * δ m
  have hxsq : ‖x‖ ^ 2 = ‖oeZeroComp V x‖ ^ 2 + ∑ k ∈ Finset.Icc 1 N, ‖oeDelta V x k‖ ^ 2 := by
    have h0 := norm_sq_oeFlow V hmono N (fun m ↦ s * δ m) 0 x
    rw [oeFlow_zero V N _ hxN] at h0; simpa using h0
  rw [norm_sq_oeFlow V hmono, hxsq, add_lt_add_iff_left]
  obtain ⟨k₀, hk₀, hknz⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun hz ↦ hx0 <|
    by have ht := oeTelescoping V N x hxN; rw [hz, add_zero] at ht; exact ht ▸ oeZeroComp_mem V x
  have hle (k : ℕ) (hk : k ∈ Finset.Icc 1 N) : 0 ≤ S k := Finset.sum_nonneg fun m hm ↦ mul_nonneg
    hs.le (hδ m ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans (Finset.mem_Icc.mp hk).2))
  refine Finset.sum_lt_sum (fun k hk ↦ mul_le_of_le_one_left (sq_nonneg _) <| by
    have h1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΔt.le)
      (hle k hk))
    nlinarith [h1, Real.exp_pos (-Δt * S k)]) ⟨k₀, hk₀, ?_⟩
  have h0le : s * δ 0 ≤ S k₀ := Finset.single_le_sum (fun m hm ↦ mul_nonneg hs.le (hδ m
    ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans (Finset.mem_Icc.mp hk₀).2)))
    (Finset.mem_range.mpr (Nat.succ_pos _))
  have he1 : Real.exp (-Δt * S k₀) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hs hδ0])
  have he2 : Real.exp (-Δt * S k₀) ^ 2 < 1 := by nlinarith [he1, Real.exp_pos (-Δt * S k₀)]
  nlinarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hknz)]
private lemma weightedLGLAvg_bounds {N : ℕ} (hN : 1 ≤ N) {J u : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hJ : ∀ i j, 0 < J i j) {a b : ℝ} (hu : ∀ i j, a ≤ u i j ∧ u i j ≤ b) :
    a ≤ weightedLGLAvg N J u ∧ weightedLGLAvg N J u ≤ b := by
  rw [weightedLGLAvg_apply]; have hm := weightedLGLMass_pos hN hJ
  have hw (q₁ q₂) := (weightedLGL_weight_pos hN hJ q₁ q₂).le
  refine ⟨(le_div_iff₀ hm).mpr ?_, (div_le_iff₀ hm).mpr ?_⟩ <;> rw [Finset.mul_sum] <;>
    refine Finset.sum_le_sum fun q₁ _ ↦ ?_ <;> rw [Finset.mul_sum] <;>
      exact Finset.sum_le_sum fun q₂ _ ↦ by nlinarith [hw q₁ q₂, (hu q₁ q₂).1, (hu q₁ q₂).2]
/-- Concrete non-vacuity witness on `curvedBilinearX`/`Y` at `N = 2` (`s = 0.2`, `C = 0.02`). -/
theorem selectiveCurvOEDG_curvedBilinear_witness :
    let xNode := fun i j : Fin 3 ↦ curvedBilinearX (gllNodes 2 i) (gllNodes 2 j)
    let yNode := fun i j : Fin 3 ↦ curvedBilinearY (gllNodes 2 i) (gllNodes 2 j)
    let J := fun i j : Fin 3 ↦ nodalPartialXi 2 xNode i j * nodalPartialEta 2 yNode i j -
      nodalPartialEta 2 xNode i j * nodalPartialXi 2 yNode i j
    let V := refWeightedSubmodule 2 J; let ds : Fin 4 → Fin 3 → ℝ := fun _ _ ↦ 1
    let U : Fin 4 → Fin 3 → Fin 3 → ℝ := fun r i _ ↦ match r with
      | 0 => if i = 0 then 1 else 3 | 1 => 0 | 2 => 0 | 3 => 3
    let uNbr : Fin 4 → Fin 4 → Fin 3 → ℝ := fun _ _ _ ↦ 1
    let derivJump : Fin 4 → Fin 4 → (ℕ × ℕ) → Fin 3 → ℝ := fun _ _ _ _ ↦ 0
    let Uσ := selectiveCurvOEDG 2 V (7 / 5) 1 J ds derivJump (1 / 5) (1 / 10) (1 / 50) U uNbr
    (1 / 50 : ℝ) < oeShockIndicator 2 J ds U uNbr ∧ Uσ ≠ U ∧ (∀ k : Fin 4, ∑ q₁ : Fin 3, ∑ q₂ :
      Fin 3, gllWeights 2 q₁ * gllWeights 2 q₂ * J q₁ q₂ * Uσ k q₁ q₂ = ∑ q₁ : Fin 3, ∑ q₂ :
        Fin 3, gllWeights 2 q₁ * gllWeights 2 q₂ * J q₁ q₂ * U k q₁ q₂) ∧ (∀ k : Fin 4,
      weightedLGLNorm 2 J (Uσ k) ≤ weightedLGLNorm 2 J (U k)) ∧
      weightedLGLNorm 2 J (Uσ 0) < weightedLGLNorm 2 J (U 0) := by
  intro xNode yNode J V ds U uNbr derivJump Uσ; have h2 : (1 : ℕ) ≤ 2 := by decide
  have hJ : ∀ i j, 0 < J i j := curvedBilinear_witness_two.2.2.2.2.1; clear_value J xNode yNode
  have hmono : ∀ {m n}, m ≤ n → V m ≤ V n := fun {_ _} ↦ refWeightedSubmodule_mono 2 J
  have hu_mem (k : Fin 4) : weightedLGLMap 2 J (U k) ∈ V 2 := by
    dsimp only [V]; rw [refWeightedSubmodule_top h2 hJ]; trivial
  have hb (i j : Fin 3) : 1 ≤ U 0 i j ∧ U 0 i j ≤ 3 := by dsimp [U]; split_ifs <;> norm_num
  have havg := weightedLGLAvg_bounds h2 hJ hb
  have hdev_pos : 0 < weightedLGLLinfDev 2 J (U 0) := by
    by_contra hle; have h := (weightedLGLLinfDev_eq_zero_iff 2 J (U 0)).mp
      (le_antisymm (not_lt.mp hle) (weightedLGLLinfDev_nonneg 2 J (U 0)))
    have h0 := h 0 0; have h1 := h (Fin.last 2) 0; dsimp [U] at h0 h1; linarith
  have hdev_le : weightedLGLLinfDev 2 J (U 0) ≤ 2 := by
    rw [weightedLGLLinfDev_apply]; exact Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ abs_sub_le_iff.mpr
      ⟨by linarith [(hb i j).2, havg.1], by linarith [(hb i j).1, havg.2]⟩
  have hj1 : faceAbsJumpAvg 2 (ds 1) (fun q ↦ gridBdryTrace 2 (U 0) 1 q - uNbr 0 1 q) = 2 := by
    have htr (q : Fin 3) : |gridBdryTrace 2 (U 0) 1 q - uNbr 0 1 q| = 2 := by
      simp only [gridBdryTrace_one, U, uNbr]; norm_num [show (Fin.last 2 : Fin 3) ≠ 0 by decide]
    simp_rw [faceAbsJumpAvg_apply, ds, htr, mul_one, ← Finset.sum_mul, sum_gllWeights h2]
    norm_num
  have hind : (1 / 50 : ℝ) < oeShockIndicator 2 J ds U uNbr := by
    rw [oeShockIndicator_eq_sum_curvEulerFaceSigma_zero 2 1 J ds U uNbr derivJump]
    have hf1 : (1 / 6 : ℝ) ≤ curvEulerFaceSigma 2 1 J ds 0 U uNbr derivJump 1 := by
      rw [curvEulerFaceSigma_apply]; refine le_trans ?_ (Finset.le_sup' (f := fun r ↦
        curvScalarFaceSigma 2 1 J (ds 1) 1 0 (U r) (uNbr r 1) (derivJump r 1))
        (Finset.mem_univ (0 : Fin 4)))
      rw [curvScalarFaceSigma_zero_eq]; dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdev_pos), hj1]
      linarith [(one_le_div hdev_pos).mpr hdev_le]
    linarith [Finset.single_le_sum (fun f _ ↦ curvEulerFaceSigma_nonneg J h2 zero_lt_one
      (fun _ _ ↦ zero_le_one) 0 U uNbr derivJump f) (Finset.mem_univ (1 : Fin 4))]
  have hstrict : weightedLGLNorm 2 J (Uσ 0) < weightedLGLNorm 2 J (U 0) := by
    have hu0_not_v0 : weightedLGLMap 2 J (U 0) ∉ V 0 := fun hmem ↦ by
      obtain ⟨c, hc⟩ := (mem_refWeightedSubmodule_zero_iff 2 J _).mp hmem
      have hf := congr_arg (weightedLGLUnmap 2 J) hc
      simp_rw [weightedLGLUnmap_weightedLGLMap h2 hJ] at hf
      have h0 := congr_fun (congr_fun hf 0) 0
      have h1 := congr_fun (congr_fun hf (Fin.last 2)) 0; dsimp [U] at h0 h1; linarith
    have huAvg_adm : (fun r ↦ weightedLGLAvg 2 J (U r)) ∈ eulerAdmissible2D := by
      rw [mem_eulerAdmissible2D_iff, show U 1 = fun _ _ ↦ 0 from rfl, show U 3 = fun _ _ ↦ 3 from
        rfl, weightedLGLAvg_const h2 hJ 0, weightedLGLAvg_const h2 hJ 3]
      exact ⟨by linarith [havg.1], by norm_num⟩
    let δc := curvOEDeltaCoeff 2 (7 / 5) 1 J ds U uNbr derivJump
    have hdelta0_pos : 0 < δc 0 := by
      rw [show δc 0 = _ from curvOEDeltaCoeff_apply .., div_one,
        ← oeShockIndicator_eq_sum_curvEulerFaceSigma_zero, eulerCellWaveSpeed_apply,
        eulerSoundSpeed2D_eq]
      exact mul_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr
        (eulerSoundSpeedSq2D_pos (by norm_num : (1 : ℝ) < 7 / 5) huAvg_adm))) (by linarith)
    rw [weightedLGLNorm_apply, weightedLGLNorm_apply, show weightedLGLMap 2 J (Uσ 0) = oeFlow V 2
      (fun m ↦ (1 / 5 : ℝ) * δc m) (1 / 10) (weightedLGLMap 2 J (U 0)) by
      dsimp only [Uσ]; rw [selectiveCurvOEDG_apply, ite_eq_left_iff.mpr fun h ↦ absurd hind h,
        curvEulerOE_apply, weightedLGLMap_weightedLGLUnmap h2 hJ]]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (strict_norm_oeFlow_sq_lt V hmono δc
      (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (0 : ℝ) < 1 / 10) hdelta0_pos (fun m _ ↦
        curvOEDeltaCoeff_nonneg J h2 (7 / 5) zero_lt_one (fun _ _ ↦ zero_le_one) U uNbr derivJump m)
      (hu_mem 0) hu0_not_v0)
  exact ⟨hind, fun heq ↦ by rw [heq] at hstrict; exact lt_irrefl _ hstrict, fun k ↦
    selectiveCurvOEDG_conserves_weighted_avg V (7 / 5) ds derivJump U uNbr h2 1 hJ hmono
      (const_mem_refWeightedSubmodule_zero 2 J 1) (1 / 5) (1 / 10) (1 / 50) k,
    fun k ↦ selectiveCurvOEDG_norm_le V (7 / 5) ds derivJump U uNbr h2 zero_lt_one hJ hmono
      (fun _ _ ↦ zero_le_one) (by norm_num) (by norm_num) (1 / 50) (hu_mem k), hstrict⟩
end CurvilinearOEDG
end Papers.arxiv_2602_16732
