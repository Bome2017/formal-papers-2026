module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Letac, Mauro Piccioni, Jacek
   Wesołowski, "GIG random matrices and a Yang-Baxter extension of the Matsumoto-Yor property",
   arXiv:2602.12713, https://arxiv.org/abs/2602.12713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12713.Defs
public import Papers.arxiv_2602_12713.JacobianAndDirect

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv

/-!
# Linear Independence, Scaling Identities, and Separation of Matrix Functional Equations

This module formalizes Sections 2.3–2.4 (`\eqref{LIN1}`–`\eqref{LIN7}`, `\eqref{gu}`–`\eqref{gy}`,
and `\eqref{as}`–`\eqref{lambda}`, lines 376–456) of Letac, Piccioni, and Wesołowski
(`arXiv:2602.12713`), proved under standard Lean axioms:

1. **Cone scaling helpers (`symOne`, `posDefCone_smul`, `symmetricInv_mem_posDefCone`,
   `symmetricInv_smul`)**: basic invariance and scaling formulas on `posDefCone r`.
2. **Linear independence and scaling identities (`linear_indep_one_tau_inv_log`,
   `scaling_identities_of_radial_gig`)**: linear independence of `1, τ, τ⁻¹, log τ` on `(0, ∞)`
   and homogeneity / log-scaling laws `\eqref{LIN1}`–`\eqref{LIN7}` for
   `a, b, l, cU, cV, cX, cY`.
3. **Evaluation at `τ = 1` and equation separation (`eval_at_one_of_radial_gig`,
   `separate_matrix_functional_eqs`)**: deriving `\eqref{gu}`–`\eqref{gy}` and decoupling
   `\eqref{gs}` into the four matrix functional equations `\eqref{as}`–`\eqref{lambda}`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2602_12713

private abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

section ConeHelpers

/-- The identity matrix viewed in `SymMat r`. -/
@[expose] def symOne (r : ℕ) : SymMat r :=
  ⟨1, by
    rw [← Submodule.mem_toAddSubgroup, selfAdjoint.toAddSubgroup_submodule]
    exact IsSelfAdjoint.one _⟩

/-- Coercion of `symOne r` to `Matrix (Fin r) (Fin r) ℝ` is `1`. -/
@[simp]
theorem coe_symOne (r : ℕ) : (symOne r : Matrix (Fin r) (Fin r) ℝ) = 1 :=
  rfl

/-- `symOne r` lies in `posDefCone r`. -/
theorem symOne_mem_posDefCone (r : ℕ) : symOne r ∈ posDefCone r :=
  Matrix.PosDef.one

/-- `posDefCone r` is closed under positive scalar multiplication. -/
theorem posDefCone_smul {r : ℕ} {w : SymMat r} (hw : w ∈ posDefCone r) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ • w ∈ posDefCone r :=
  mem_posDefCone_iff.mpr (hw.smul hρ)

/-- `posDefCone r` is closed under `TauCeti.symmetricInv`. -/
theorem symmetricInv_mem_posDefCone {r : ℕ} {w : SymMat r} (hw : w ∈ posDefCone r) :
    TauCeti.symmetricInv w ∈ posDefCone r := by
  rw [mem_posDefCone_iff, TauCeti.coe_symmetricInv]
  exact hw.inv

private lemma mat_smul_inv {r : ℕ} {M : Mat r} (hM : M.PosDef) {c : ℝ} (hc : c ≠ 0) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ :=
  Matrix.inv_eq_left_inv <| by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hM.det_pos.ne'.isUnit]

/-- Homogeneity of `TauCeti.symmetricInv` on `posDefCone r`:
`(ρ • w)⁻¹ = ρ⁻¹ • w⁻¹` for `ρ > 0`. -/
theorem symmetricInv_smul {r : ℕ} {w : SymMat r} (hw : w ∈ posDefCone r) {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.symmetricInv (ρ • w) = ρ⁻¹ • TauCeti.symmetricInv w := by
  apply Subtype.ext
  rw [TauCeti.coe_symmetricInv, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    TauCeti.coe_symmetricInv]
  exact mat_smul_inv hw hρ.ne'

end ConeHelpers

/-! ### Section 2.3: Linear Independence and Scaling Identities (`\eqref{LIN1}`–`\eqref{LIN7}`) -/

section ScalingIdentities

/-- Linear independence of `τ ↦ 1, τ, τ⁻¹, Real.log τ` on `(0, ∞)`. -/
theorem linear_indep_one_tau_inv_log {c₁ c₂ c₃ c₄ : ℝ}
    (h : ∀ τ : ℝ, 0 < τ → c₁ + c₂ * τ + c₃ / τ + c₄ * Real.log τ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  have hpoly : ∀ τ : ℝ, 0 < τ → c₂ * τ ^ 2 + c₄ * τ - c₃ = 0 := fun τ hτ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ c₁ + c₂ * t + c₃ / t + c₄ * Real.log t)
        (c₂ - c₃ / τ ^ 2 + c₄ / τ) τ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ c₂ * t) c₂ τ := by
        simpa using (hasDerivAt_id τ).const_mul c₂
      have h2 : HasDerivAt (fun t : ℝ ↦ c₃ / t) (-c₃ / τ ^ 2) τ := by
        simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_inv hτ.ne').const_mul c₃)
      have h3 : HasDerivAt (fun t : ℝ ↦ c₄ * Real.log t) (c₄ / τ) τ := by
        simpa [div_eq_mul_inv] using ((Real.hasDerivAt_log hτ.ne').const_mul c₄)
      convert ((h1.const_add c₁).add h2).add h3 using 1
      ring
    have hev : (fun t : ℝ ↦ c₁ + c₂ * t + c₃ / t + c₄ * Real.log t) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hτ] with t ht using h t ht
    have hzero : c₂ - c₃ / τ ^ 2 + c₄ / τ = 0 := by rw [← hd.deriv, hev.deriv_eq, deriv_const]
    calc c₂ * τ ^ 2 + c₄ * τ - c₃ = (c₂ - c₃ / τ ^ 2 + c₄ / τ) * τ ^ 2 := by
          field_simp [hτ.ne']
          ring
      _ = 0 := by rw [hzero, zero_mul]
  have p1 := hpoly 1 (by norm_num)
  have p2 := hpoly 2 (by norm_num)
  have p3 := hpoly 3 (by norm_num)
  have h0 := h 1 zero_lt_one
  rw [Real.log_one] at h0
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Scaling homogeneity identities for `a`, `b`, `l`, and `cU, cV, cX, cY` under radial dilations
`ρ • w` on `posDefCone r`. -/
theorem scaling_identities_of_radial_gig {r : ℕ} {α β : ℝ} (hα : α ≠ 0)
    {gU gV gX gY : SymMat r → ℝ} {a b l cU cV cX cY : SymMat r → ℝ}
    (hhu : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionInv gU w τ = -l w * Real.log τ - α * b w * τ - a w / τ + cU w)
    (hhv : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionInv gV w τ = l w * Real.log τ - b w * τ - β * a w / τ + cV w)
    (hhx : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionDirect gX w τ = -l w * Real.log τ - α * a w * τ - b w / τ + cX w)
    (hhy : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionDirect gY w τ = l w * Real.log τ - a w * τ - β * b w / τ + cY w) :
    ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ →
      a (ρ • w) = ρ * a w ∧ b (ρ • w) = ρ⁻¹ * b w ∧ l (ρ • w) = l w ∧
      cU (ρ • w) = cU w + l w * Real.log ρ ∧ cV (ρ • w) = cV w - l w * Real.log ρ ∧
      cX (ρ • w) = cX w - l w * Real.log ρ ∧ cY (ρ • w) = cY w + l w * Real.log ρ := by
  intro w hw ρ hρ
  have hρw := posDefCone_smul hw hρ
  have hρne := hρ.ne'
  have hsec_inv (g : SymMat r → ℝ) (τ : ℝ) :
      radialSectionInv g (ρ • w) (ρ * τ) = radialSectionInv g w τ := by
    simp only [radialSectionInv_def, symmetricInv_smul hw hρ, smul_smul]
    congr 2
    field_simp [hρne]
  have hsec_dir (g : SymMat r → ℝ) (τ : ℝ) :
      radialSectionDirect g (ρ • w) (τ / ρ) = radialSectionDirect g w τ := by
    simp only [radialSectionDirect_def, smul_smul, div_mul_cancel₀ _ hρne]
  obtain ⟨hU1, hU2, hU3, hU4⟩ := linear_indep_one_tau_inv_log
      (c₁ := cU (ρ • w) - l (ρ • w) * Real.log ρ - cU w)
      (c₂ := α * b w - α * ρ * b (ρ • w))
      (c₃ := a w - ρ⁻¹ * a (ρ • w)) (c₄ := l w - l (ρ • w)) fun τ hτ ↦ by
    have hsec := hsec_inv gU τ
    rw [hhu (ρ • w) hρw (ρ * τ) (mul_pos hρ hτ), hhu w hw τ hτ, Real.log_mul hρne hτ.ne'] at hsec
    have : a (ρ • w) / (ρ * τ) = (ρ⁻¹ * a (ρ • w)) / τ := by field_simp [hρne, hτ.ne']
    rw [this] at hsec
    simp only [div_eq_mul_inv] at hsec ⊢
    linarith
  have hl : l (ρ • w) = l w := by linarith
  have ha : a (ρ • w) = ρ * a w := by
    have : ρ⁻¹ * a (ρ • w) = a w := by linarith
    calc a (ρ • w) = ρ * (ρ⁻¹ * a (ρ • w)) := by field_simp [hρne]
      _ = ρ * a w := by rw [this]
  have hb : b (ρ • w) = ρ⁻¹ * b w := by
    have h2 : ρ * b (ρ • w) = b w := mul_left_cancel₀ hα (by linarith)
    calc b (ρ • w) = ρ⁻¹ * (ρ * b (ρ • w)) := by field_simp [hρne]
      _ = ρ⁻¹ * b w := by rw [h2]
  have hcU : cU (ρ • w) = cU w + l w * Real.log ρ := by rw [hl] at hU1; linarith
  obtain ⟨hV1, _, _, _⟩ := linear_indep_one_tau_inv_log
      (c₁ := cV (ρ • w) + l (ρ • w) * Real.log ρ - cV w)
      (c₂ := b w - ρ * b (ρ • w))
      (c₃ := β * a w - β * ρ⁻¹ * a (ρ • w)) (c₄ := l (ρ • w) - l w) fun τ hτ ↦ by
    have hsec := hsec_inv gV τ
    rw [hhv (ρ • w) hρw (ρ * τ) (mul_pos hρ hτ), hhv w hw τ hτ, Real.log_mul hρne hτ.ne'] at hsec
    have : β * a (ρ • w) / (ρ * τ) = (β * ρ⁻¹ * a (ρ • w)) / τ := by field_simp [hρne, hτ.ne']
    rw [this] at hsec
    simp only [div_eq_mul_inv] at hsec ⊢
    linarith
  obtain ⟨hX1, _, _, _⟩ := linear_indep_one_tau_inv_log
      (c₁ := cX (ρ • w) + l (ρ • w) * Real.log ρ - cX w)
      (c₂ := α * a w - α * ρ⁻¹ * a (ρ • w))
      (c₃ := b w - ρ * b (ρ • w)) (c₄ := l w - l (ρ • w)) fun τ hτ ↦ by
    have hsec := hsec_dir gX τ
    rw [hhx (ρ • w) hρw (τ / ρ) (div_pos hτ hρ), hhx w hw τ hτ, Real.log_div hτ.ne' hρne] at hsec
    have : b (ρ • w) / (τ / ρ) = (ρ * b (ρ • w)) / τ := by field_simp [hρne, hτ.ne']
    rw [this] at hsec
    simp only [div_eq_mul_inv] at hsec ⊢
    linarith
  obtain ⟨hY1, _, _, _⟩ := linear_indep_one_tau_inv_log
      (c₁ := cY (ρ • w) - l (ρ • w) * Real.log ρ - cY w)
      (c₂ := a w - ρ⁻¹ * a (ρ • w))
      (c₃ := β * b w - β * ρ * b (ρ • w)) (c₄ := l (ρ • w) - l w) fun τ hτ ↦ by
    have hsec := hsec_dir gY τ
    rw [hhy (ρ • w) hρw (τ / ρ) (div_pos hτ hρ), hhy w hw τ hτ, Real.log_div hτ.ne' hρne] at hsec
    have : β * b (ρ • w) / (τ / ρ) = (β * ρ * b (ρ • w)) / τ := by field_simp [hρne, hτ.ne']
    rw [this] at hsec
    simp only [div_eq_mul_inv] at hsec ⊢
    linarith
  rw [hl] at hV1 hX1 hY1
  exact ⟨ha, hb, hl, hcU, by linarith, by linarith, by linarith⟩

end ScalingIdentities

/-! ### Section 2.4: Separate Equations (`\eqref{gu}`–`\eqref{lambda}`) -/

section SeparateEquations

private lemma symPsi_smul_smul {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {x y : SymMat r} (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) {ρ : ℝ} (hρ : 0 < ρ) :
    symPsi α β (ρ • x) (ρ • y) =
      (ρ⁻¹ • (symPsi α β x y).1, ρ⁻¹ • (symPsi α β x y).2) := by
  have hρx := posDefCone_smul hx hρ
  have hρy := posDefCone_smul hy hρ
  have hscale_sum :
      (α • ρ • (x : Mat r) + ρ • (y : Mat r))⁻¹ = ρ⁻¹ • (α • (x : Mat r) + y)⁻¹ := by
    rw [smul_smul, mul_comm α ρ, ← smul_smul, ← smul_add]
    exact mat_smul_inv (posDef_smul_add hx hy hα) hρ.ne'
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · dsimp only
    simp only [coe_symPsi_fst hρx hρy hα hβ, coe_symPsi_fst hx hy hα hβ, psiMap_fst,
      Submodule.coe_smul_of_tower]
    rw [hscale_sum, mat_smul_inv hy hρ.ne', smul_smul, mul_comm β ρ, ← smul_smul, ← smul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    field_simp [hρ.ne']
  · dsimp only
    simp only [coe_symPsi_snd hρx hρy hα hβ, coe_symPsi_snd hx hy hα hβ, psiMap_snd,
      Submodule.coe_smul_of_tower]
    rw [hscale_sum, mat_smul_inv hx hρ.ne', smul_smul, mul_comm β ρ, ← smul_smul, ← smul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    field_simp [hρ.ne']

/-- Log-density expressions on `posDefCone r` obtained by evaluating the radial decompositions
at `τ = 1`. -/
theorem eval_at_one_of_radial_gig {r : ℕ} {α β : ℝ}
    {gU gV gX gY : SymMat r → ℝ} {a b l cU cV cX cY : SymMat r → ℝ}
    (hhu : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionInv gU w τ = -l w * Real.log τ - α * b w * τ - a w / τ + cU w)
    (hhv : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionInv gV w τ = l w * Real.log τ - b w * τ - β * a w / τ + cV w)
    (hhx : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionDirect gX w τ = -l w * Real.log τ - α * a w * τ - b w / τ + cX w)
    (hhy : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionDirect gY w τ = l w * Real.log τ - a w * τ - β * b w / τ + cY w) :
    ∀ x ∈ posDefCone r,
      gU x = -α * b (TauCeti.symmetricInv x) - a (TauCeti.symmetricInv x) +
        cU (TauCeti.symmetricInv x) ∧
      gV x = -b (TauCeti.symmetricInv x) - β * a (TauCeti.symmetricInv x) +
        cV (TauCeti.symmetricInv x) ∧
      gX x = -α * a x - b x + cX x ∧ gY x = -a x - β * b x + cY x := by
  intro x hx
  have hxinv := symmetricInv_mem_posDefCone hx
  have hinv_inv : TauCeti.symmetricInv (TauCeti.symmetricInv x) = x :=
    TauCeti.symmetricInv_symmetricInv hx.det_pos.ne'
  have h1 := hhu _ hxinv 1 zero_lt_one
  have h2 := hhv _ hxinv 1 zero_lt_one
  have h3 := hhx x hx 1 zero_lt_one
  have h4 := hhy x hx 1 zero_lt_one
  simp only [radialSectionInv_def, radialSectionDirect_def, one_smul, hinv_inv, Real.log_one,
    mul_zero, zero_sub, mul_one, div_one] at h1 h2 h3 h4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Separated matrix functional equations for `a`, `b`, `cU, cV, cX, cY`, and `l` on
`posDefCone r`. -/
theorem separate_matrix_functional_eqs {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {gU gV gX gY : SymMat r → ℝ}
    (hgs : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      gU (symPsi α β x y).1 + gV (symPsi α β x y).2 = gX x + gY y)
    {a b l cU cV cX cY : SymMat r → ℝ}
    (hhu : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionInv gU w τ = -l w * Real.log τ - α * b w * τ - a w / τ + cU w)
    (hhv : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionInv gV w τ = l w * Real.log τ - b w * τ - β * a w / τ + cV w)
    (hhx : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionDirect gX w τ = -l w * Real.log τ - α * a w * τ - b w / τ + cX w)
    (hhy : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionDirect gY w τ = l w * Real.log τ - a w * τ - β * b w / τ + cY w) :
    ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      a (TauCeti.symmetricInv (symPsi α β x y).1) +
        β * a (TauCeti.symmetricInv (symPsi α β x y).2) = α * a x + a y ∧
      α * b (TauCeti.symmetricInv (symPsi α β x y).1) +
        b (TauCeti.symmetricInv (symPsi α β x y).2) = b x + β * b y ∧
      cU (TauCeti.symmetricInv (symPsi α β x y).1) +
        cV (TauCeti.symmetricInv (symPsi α β x y).2) = cX x + cY y ∧
      l (TauCeti.symmetricInv (symPsi α β x y).1) -
        l (TauCeti.symmetricInv (symPsi α β x y).2) = l y - l x := by
  have hscale := scaling_identities_of_radial_gig hα.ne' hhu hhv hhx hhy
  have heval := eval_at_one_of_radial_gig hhu hhv hhx hhy
  intro x hx y hy
  set u := (symPsi α β x y).1
  set v := (symPsi α β x y).2
  have huv := symPsi_mem_posDefCone hx hy hα.le hβ.le
  have huinv := symmetricInv_mem_posDefCone huv.1
  have hvinv := symmetricInv_mem_posDefCone huv.2
  obtain ⟨h1, h2, h3, h4⟩ := linear_indep_one_tau_inv_log
    (c₁ := (cU (TauCeti.symmetricInv u) + cV (TauCeti.symmetricInv v)) - (cX x + cY y))
    (c₂ := (α * a x + a y) - (a (TauCeti.symmetricInv u) + β * a (TauCeti.symmetricInv v)))
    (c₃ := (b x + β * b y) - (α * b (TauCeti.symmetricInv u) + b (TauCeti.symmetricInv v)))
    (c₄ := (l (TauCeti.symmetricInv u) - l (TauCeti.symmetricInv v)) - (l y - l x)) fun ρ hρ ↦ by
    have heq := hgs (ρ • x) (posDefCone_smul hx hρ) (ρ • y) (posDefCone_smul hy hρ)
    rw [symPsi_smul_smul hα.le hβ.le hx hy hρ] at heq
    obtain ⟨hgU, _, _, _⟩ := heval (ρ⁻¹ • u) (posDefCone_smul huv.1 (inv_pos.mpr hρ))
    obtain ⟨_, hgV, _, _⟩ := heval (ρ⁻¹ • v) (posDefCone_smul huv.2 (inv_pos.mpr hρ))
    obtain ⟨_, _, hgX, _⟩ := heval (ρ • x) (posDefCone_smul hx hρ)
    obtain ⟨_, _, _, hgY⟩ := heval (ρ • y) (posDefCone_smul hy hρ)
    rw [hgU, hgV, hgX, hgY, symmetricInv_smul huv.1 (inv_pos.mpr hρ),
      symmetricInv_smul huv.2 (inv_pos.mpr hρ), inv_inv] at heq
    obtain ⟨ha_u, hb_u, _, hcU_u, _, _, _⟩ := hscale _ huinv ρ hρ
    obtain ⟨ha_v, hb_v, _, _, hcV_v, _, _⟩ := hscale _ hvinv ρ hρ
    obtain ⟨ha_x, hb_x, _, _, _, hcX_x, _⟩ := hscale x hx ρ hρ
    obtain ⟨ha_y, hb_y, _, _, _, _, hcY_y⟩ := hscale y hy ρ hρ
    rw [ha_u, hb_u, hcU_u, ha_v, hb_v, hcV_v, ha_x, hb_x, hcX_x, ha_y, hb_y, hcY_y] at heq
    simp only [div_eq_mul_inv]
    linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end SeparateEquations

end Papers.arxiv_2602_12713
