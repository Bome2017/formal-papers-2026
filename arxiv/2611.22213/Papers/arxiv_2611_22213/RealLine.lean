module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jürgen Leiterer, "On continuous unitriangular matrices on R^2", arXiv:2611.22213 (v1),
https://arxiv.org/abs/2611.22213v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2611_22213.Basic
public import Papers.arxiv_2611_22213.ContinuousLog

/-!
# Continuous Unitriangular Matrices on the Real Line

This file formalizes Section 6 ("The real line") of Jürgen Leiterer,
*"On continuous unitriangular matrices on $\mathbb{R}^2$"* (`arXiv:2611.22213v1`).

## Main declarations

* `Complex.exists_continuous_add_mul_ne_zero_real`: Bass stable rank `1` for
  $C(\mathbb{R}, \mathbb{C})$: if $p, q : C(\mathbb{R}, \mathbb{C})$ have no common zeros, then
  there exists $f : C(\mathbb{R}, \mathbb{C})$ with $q + fp \ne 0$ everywhere on $\mathbb{R}$.
* `Matrix.SpecialLinearGroup.sl2_factor_four_real_lower`: 4-factor alternating unitriangular
  decomposition $A = L(f_1) U(f_2) L(f_3) U(f_4)$ for any continuous
  $A : \mathbb{R} \to \mathrm{SL}(2, \mathbb{C})$.
* `Matrix.SpecialLinearGroup.sl2_factor_four_real_upper`: 4-factor alternating unitriangular
  decomposition $A = U(g_1) L(g_2) U(g_3) L(g_4)$ for any continuous
  $A : \mathbb{R} \to \mathrm{SL}(2, \mathbb{C})$.
* `Matrix.SpecialLinearGroup.sl2_factor_four_lower_iff_inv_upper`,
  `Matrix.SpecialLinearGroup.sl2_factor_four_real_upper_of_lower`,
  `Matrix.SpecialLinearGroup.sl2_factor_four_real_lower_of_upper`: equivalence between $L U L U$
  factorization of $A$ and $U L U L$ factorization of $A^{-1}$ on an arbitrary topological space,
  and the resulting passage between the two 4-factor decompositions on $\mathbb{R}$.
* `Matrix.SpecialLinearGroup.vMin_real_eq_four`: $V_{\min}(\mathbb{R}) = 4$.

## Source correspondence

Source file: `Sept2026.tex` (`arXiv:2611.22213v1`), Section 6:

* Theorem `\label{11.10.2611}`: `Complex.exists_continuous_add_mul_ne_zero_real`.
* Theorem `\label{11.10.2613'}` (i): `Matrix.SpecialLinearGroup.sl2_factor_four_real_lower`.
* Theorem `\label{11.10.2613'}` (ii): `Matrix.SpecialLinearGroup.sl2_factor_four_real_upper`.
* Remark `\label{21.10.26*}`: `Matrix.SpecialLinearGroup.sl2_factor_four_lower_iff_inv_upper`,
  `Matrix.SpecialLinearGroup.sl2_factor_four_real_upper_of_lower`,
  `Matrix.SpecialLinearGroup.sl2_factor_four_real_lower_of_upper`.
* Line 592 ($V_{\min}(\mathbb{R}) = 4$): `Matrix.SpecialLinearGroup.vMin_real_eq_four`.

## Formalization Notes

None.
-/

public section

open scoped MatrixGroups

namespace Complex

/-- For continuous functions `p q : C(ℝ, ℂ)` with no common zeros, i.e.
`{z : ℝ | p z = 0} ∩ {z : ℝ | q z = 0} = ∅`, there exists `f : C(ℝ, ℂ)` such that
`q z + f z * p z ≠ 0` for all `z : ℝ`. -/
theorem exists_continuous_add_mul_ne_zero_real (p q : C(ℝ, ℂ))
    (hpq : {z : ℝ | p z = 0} ∩ {z : ℝ | q z = 0} = ∅) :
    ∃ f : C(ℝ, ℂ), ∀ z : ℝ, q z + f z * p z ≠ 0 := by
  by_cases hΓ : {z : ℝ | p z = 0} = ∅
  · have hp₀ : ∀ z : ℝ, p z ≠ 0 := by
      intro z hz
      have hmem : z ∈ ({z : ℝ | p z = 0} : Set ℝ) := hz
      rw [hΓ] at hmem
      exact hmem
    refine ⟨⟨fun z ↦ (1 - q z) / p z,
      (continuous_const.sub q.continuous).div p.continuous hp₀⟩, fun z ↦ ?_⟩
    simp only [ContinuousMap.coe_mk, div_mul_cancel₀ _ (hp₀ z), add_sub_cancel]
    exact one_ne_zero
  · let Γ : Set ℝ := {z : ℝ | p z = 0}
    have hΓ_closed : IsClosed Γ := isClosed_eq p.continuous continuous_const
    let u₀ : C(Γ, ℂ) := q.restrict Γ
    have hu₀ : ∀ z : Γ, u₀ z ≠ 0 := by
      intro ⟨z, hz⟩ hqz
      have hmem : z ∈ {z : ℝ | p z = 0} ∩ {z : ℝ | q z = 0} := ⟨hz, hqz⟩
      rw [hpq] at hmem
      exact hmem
    obtain ⟨u, hu⟩ := exists_continuousMap_exp_eq_of_isClosed_real hΓ_closed u₀ hu₀
    obtain ⟨h, f, -, -, hqf⟩ := exists_continuous_add_mul_eq_exp_of_isClosed
      p q hΓ_closed Set.Subset.rfl u (fun z ↦ hu z)
    refine ⟨f, fun z ↦ ?_⟩
    rw [hqf z]
    exact exp_ne_zero (h z)

end Complex

namespace Matrix.SpecialLinearGroup

private lemma continuous_sl2Entry {M : Type*} [TopologicalSpace M]
    (A : C(M, SL(2, ℂ))) (i j : Fin 2) :
    Continuous fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) i j :=
  (_root_.continuous_apply j).comp
    ((_root_.continuous_apply i).comp (continuous_induced_dom.comp A.continuous))

private lemma sl2_det_fin_two {M : Type*} [TopologicalSpace M] (A : C(M, SL(2, ℂ))) (z : M) :
    (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
      (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact (A z).det_coe

/-- Every continuous map `A : C(ℝ, SL(2, ℂ))` admits a 4-factor alternating unitriangular
factorization `A = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄`. -/
theorem sl2_factor_four_real_lower (A : C(ℝ, SL(2, ℂ))) :
    ∃ f₁ f₂ f₃ f₄ : C(ℝ, ℂ),
      A = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄ := by
  let a : C(ℝ, ℂ) := ⟨fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0, continuous_sl2Entry A 0 0⟩
  let b : C(ℝ, ℂ) := ⟨fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1, continuous_sl2Entry A 0 1⟩
  have hab : {z : ℝ | a z = 0} ∩ {z : ℝ | b z = 0} = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha hb
    have hdet := sl2_det_fin_two A z
    change a z * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
      b z * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 at hdet
    rw [ha, hb] at hdet
    norm_num at hdet
  obtain ⟨g, hg⟩ := Complex.exists_continuous_add_mul_ne_zero_real a b hab
  let f₄ : C(ℝ, ℂ) := -g
  let B : C(ℝ, SL(2, ℂ)) := A * sl2UpperMap (-f₄)
  have hB : ∀ z : ℝ, (B z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 := by
    intro z
    have hentry : (B z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = b z + g z * a z := by
      simp only [B, ContinuousMap.coe_mul, Pi.mul_apply, coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, sl2UpperMap_apply, sl2Upper_apply_zero_one, sl2Upper_apply_one_one,
        mul_one, f₄, neg_neg, a, b, ContinuousMap.coe_mk]
      ring
    rw [hentry]
    exact hg z
  obtain ⟨f₁, f₂, f₃, hf⟩ := sl2_factor_three_lower_of_b_ne_zero B hB
  refine ⟨f₁, f₂, f₃, f₄, ?_⟩
  have hmul := congrArg (· * sl2UpperMap f₄) hf
  simpa [B, mul_assoc, ← sl2UpperMap_add] using hmul

/-- Every continuous map `A : C(ℝ, SL(2, ℂ))` admits a 4-factor alternating unitriangular
factorization `A = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄`. -/
theorem sl2_factor_four_real_upper (A : C(ℝ, SL(2, ℂ))) :
    ∃ g₁ g₂ g₃ g₄ : C(ℝ, ℂ),
      A = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄ := by
  let d : C(ℝ, ℂ) := ⟨fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 1, continuous_sl2Entry A 1 1⟩
  let c : C(ℝ, ℂ) := ⟨fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 0, continuous_sl2Entry A 1 0⟩
  have hdc : {z : ℝ | d z = 0} ∩ {z : ℝ | c z = 0} = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hd hc
    have hdet := sl2_det_fin_two A z
    change (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * d z -
      (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * c z = 1 at hdet
    rw [hd, hc] at hdet
    norm_num at hdet
  obtain ⟨h, hh⟩ := Complex.exists_continuous_add_mul_ne_zero_real d c hdc
  let g₄ : C(ℝ, ℂ) := -h
  let B : C(ℝ, SL(2, ℂ)) := A * sl2LowerMap (-g₄)
  have hB : ∀ z : ℝ, (B z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
    intro z
    have hentry : (B z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = c z + h z * d z := by
      simp only [B, ContinuousMap.coe_mul, Pi.mul_apply, coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, sl2LowerMap_apply, sl2Lower_apply_zero_zero, sl2Lower_apply_one_zero,
        mul_one, g₄, neg_neg, c, d, ContinuousMap.coe_mk]
      ring
    rw [hentry]
    exact hh z
  obtain ⟨g₁, g₂, g₃, hg⟩ := sl2_factor_three_upper_of_c_ne_zero B hB
  refine ⟨g₁, g₂, g₃, g₄, ?_⟩
  have hmul := congrArg (· * sl2LowerMap g₄) hg
  simpa [B, mul_assoc, ← sl2LowerMap_add] using hmul

/-- On any topological space `M`, a continuous map `A : C(M, SL(2, ℂ))` admits a 4-factor
`L U L U` decomposition if and only if `A⁻¹` admits a 4-factor `U L U L` decomposition. -/
theorem sl2_factor_four_lower_iff_inv_upper {M : Type*} [TopologicalSpace M]
    (A : C(M, SL(2, ℂ))) :
    (∃ f₁ f₂ f₃ f₄ : C(M, ℂ),
      A = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄) ↔
    (∃ g₁ g₂ g₃ g₄ : C(M, ℂ),
      A⁻¹ = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄) := by
  constructor
  · rintro ⟨f₁, f₂, f₃, f₄, rfl⟩
    refine ⟨-f₄, -f₃, -f₂, -f₁, ?_⟩
    simp only [_root_.mul_inv_rev, sl2UpperMap_inv, sl2LowerMap_inv, mul_assoc]
  · rintro ⟨g₁, g₂, g₃, g₄, hA⟩
    refine ⟨-g₄, -g₃, -g₂, -g₁, ?_⟩
    have h := congrArg (·⁻¹) hA
    simpa only [inv_inv, _root_.mul_inv_rev, sl2UpperMap_inv, sl2LowerMap_inv, mul_assoc] using h

/-- Derivation of the 4-factor `U L U L` decomposition on `ℝ` by applying the `L U L U`
decomposition to `A⁻¹`. -/
theorem sl2_factor_four_real_upper_of_lower (A : C(ℝ, SL(2, ℂ))) :
    ∃ g₁ g₂ g₃ g₄ : C(ℝ, ℂ),
      A = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄ := by
  simpa only [inv_inv] using
    (sl2_factor_four_lower_iff_inv_upper A⁻¹).mp (sl2_factor_four_real_lower A⁻¹)

/-- Derivation of the 4-factor `L U L U` decomposition on `ℝ` by applying the `U L U L`
decomposition to `A⁻¹`. -/
theorem sl2_factor_four_real_lower_of_upper (A : C(ℝ, SL(2, ℂ))) :
    ∃ f₁ f₂ f₃ f₄ : C(ℝ, ℂ),
      A = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄ :=
  (sl2_factor_four_lower_iff_inv_upper A).mpr (sl2_factor_four_real_upper A⁻¹)

/-- For the real line `ℝ`, $V_{\min}(\mathbb{R}) = 4$. -/
theorem vMin_real_eq_four : vMin ℝ = 4 := by
  refine le_antisymm ?_ four_le_vMin
  rw [vMin_def]
  refine sInf_le ⟨4, rfl, fun A _ ↦ ?_⟩
  obtain ⟨f₁, f₂, f₃, f₄, hf⟩ := sl2_factor_four_real_lower A
  refine ⟨[sl2LowerMap f₁, sl2UpperMap f₂, sl2LowerMap f₃, sl2UpperMap f₄], by simp, ?_, ?_⟩
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> simp
  · rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one, ← mul_assoc, ← mul_assoc, ← hf]

end Matrix.SpecialLinearGroup

end
