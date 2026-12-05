module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_07403.SymmetricTwoStrainDefs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Converse Uniqueness and Constructive Existence of Symmetric Two-Strain Equilibria
(`arXiv:2601.07403`, Section 3.4)

This module completes Section 3.4 of `arXiv:2601.07403` on top of `SymmetricTwoStrainDefs.lean`:

1. **Converse uniqueness up to scalar root**: every admissible $\mathbb{Z}_2$-symmetric steady
   state `E` of `vectorField p` with `0 < E 1` equals `symmTwoStrainState p x` for
   $x = (\alpha / M)(V_1 + V_{12}) \in (0, \alpha)$ satisfying `symmResidual p x = 0`
   (`eq_symmTwoStrainState_of_symmetric_equilibrium`).
2. **Continuity and boundary values of `symmResidual`**: `continuousOn_symmResidual`,
   `symmResidual_zero`, and `symmResidual_alpha_neg`.
3. **Constructive existence for $\mathcal{R}_0 > 1$**: intermediate-value theorem proof that
   whenever `1 < p.R0`, there exists $x \in (0, \alpha)$ such that `symmTwoStrainState p x` is an
   admissible, $\mathbb{Z}_2$-symmetric equilibrium of `vectorField p` with all 14 compartments
   strictly positive (`exists_positive_symmetric_equilibrium_of_one_lt_R0`).

## Main declarations

- `Papers.arxiv_2601_07403.eq_symmTwoStrainState_of_symmetric_equilibrium`.
- `Papers.arxiv_2601_07403.continuousOn_symmResidual`,
  `Papers.arxiv_2601_07403.symmResidual_zero`,
  `Papers.arxiv_2601_07403.symmResidual_alpha_neg`.
- `Papers.arxiv_2601_07403.exists_positive_symmetric_equilibrium_of_one_lt_R0`.

## Source correspondence

Corresponds to `twostrainbg.tex`, Section 3.4 (lines 645–671).

## Formalization Notes

See `SymmetricTwoStrainDefs.lean` and `README.md#formalization-notes` Item 2 for the factor-of-2 and
line-651 $S^{**}$
denominator repairs reflected in `symmTwoStrainState` and `symmResidual`.
-/

public section

namespace Papers.arxiv_2601_07403

open Filter Set Topology

/-- **Converse characterization of positive $\mathbb{Z}_2$-symmetric two-strain equilibria
(`Section 3.4`)**: every admissible steady state `E` of `vectorField p` satisfying `z2Swap E = E`
and `0 < E 1` equals `symmTwoStrainState p x` for $x = (\alpha / M)(V_1 + V_{12}) \in (0, \alpha)$
solving `symmResidual p x = 0`. -/
theorem eq_symmTwoStrainState_of_symmetric_equilibrium (p : ModelParams) {E : DengueState}
    (hAdm : IsAdmissibleState E) (hsymm : z2Swap E = E) (hvF : vectorField p E = 0)
    (hI1_pos : 0 < E 1) :
    let x := (p.α / vectorPop E) * (E 11 + E 13)
    x ∈ Ioo 0 p.α ∧ symmResidual p x = 0 ∧ E = symmTwoStrainState p x := by
  have hnn := hAdm.1
  have hM_pos := hAdm.2.2
  have hα := p.α_pos; have hβ := p.β_pos; have hμ := p.μ_pos; have hκ := p.κ_pos
  have hΛN := p.ΛN_pos; have hΛM := p.ΛM_pos
  have hγb := p.γbar_pos; have hνb := p.νbar_pos; have hδb := p.δbar_pos
  have hE2 : E 2 = E 1 := (by simpa using congrArg (fun z : DengueState ↦ z 2) hsymm :
    E 1 = E 2).symm
  have hE4 : E 4 = E 3 := (by simpa using congrArg (fun z : DengueState ↦ z 4) hsymm :
    E 3 = E 4).symm
  have hE6 : E 6 = E 5 := (by simpa using congrArg (fun z : DengueState ↦ z 6) hsymm :
    E 5 = E 6).symm
  have hE8 : E 8 = E 7 := (by simpa using congrArg (fun z : DengueState ↦ z 8) hsymm :
    E 7 = E 8).symm
  have hE12 : E 12 = E 11 := (by simpa using congrArg (fun z : DengueState ↦ z 12) hsymm :
    E 11 = E 12).symm
  have hfv : ∀ i : Fin 14, vectorField p E i = 0 := fun i ↦ by rw [hvF]; rfl
  set x : ℝ := (p.α / vectorPop E) * (E 11 + E 13)
  have hrate2 : (p.α / vectorPop E) * (E 12 + E 13) = x := by dsimp only [x]; rw [hE12]
  have hσ_rate : (p.σ / vectorPop E) * (E 12 + E 13) = symmP p * x := by
    have h1 : p.σ = symmP p * p.α := by rw [symmP_def, div_mul_cancel₀ _ hα.ne']
    calc (p.σ / vectorPop E) * (E 12 + E 13)
        = symmP p * ((p.α / vectorPop E) * (E 12 + E 13)) := by rw [h1]; ring
      _ = symmP p * x := by rw [hrate2]
  have hx_pos : 0 < x := by
    have hf1 := hfv 1
    rw [vectorField_1] at hf1
    have hmul : (p.α / vectorPop E) * E 0 * (E 11 + E 13) = x * E 0 := by dsimp only [x]; ring
    rw [hmul] at hf1
    have hprod : x * E 0 = p.γbar * E 1 := by linarith
    have hγI1 : 0 < p.γbar * E 1 := mul_pos hγb hI1_pos
    have hprod_pos : 0 < x * E 0 := by linarith
    have hx_nonneg : 0 ≤ x :=
      mul_nonneg (div_nonneg hα.le hM_pos.le) (add_nonneg (hnn 11) (hnn 13))
    by_contra hx0
    have hxeq : x = 0 := le_antisymm (not_lt.1 hx0) hx_nonneg
    rw [hxeq, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hx_lt_α : x < p.α := by
    have hf10 := hfv 10
    rw [vectorField_10] at hf10
    have hU_pos : 0 < E 10 := by
      by_contra hU0
      have hUeq : E 10 = 0 := le_antisymm (not_lt.1 hU0) (hnn 10)
      rw [hUeq] at hf10
      linarith
    have hstrict : E 11 + E 13 < vectorPop E := by
      rw [vectorPop_def]; linarith [hU_pos, hnn 12]
    calc x = p.α * ((E 11 + E 13) / vectorPop E) := by dsimp only [x]; ring
      _ < p.α * 1 := mul_lt_mul_of_pos_left ((div_lt_one hM_pos).2 hstrict) hα
      _ = p.α := mul_one p.α
  have hm2 : 0 < p.μ + 2 * x := by linarith
  have hmp : 0 < p.μ + symmP p * x := by nlinarith [symmP_pos p]
  have hE0 : E 0 = p.ΛN / (p.μ + 2 * x) := by
    have hf0 := hfv 0
    rw [vectorField_0] at hf0
    have htot : (p.α / vectorPop E) * E 0 * (E 11 + E 12 + 2 * E 13) = 2 * x * E 0 := by
      dsimp only [x]; rw [hE12]; ring
    rw [htot] at hf0
    rw [eq_div_iff hm2.ne']; linarith
  have hE1 : E 1 = symmI1 p x := by
    have hf1 := hfv 1
    rw [vectorField_1] at hf1
    have hmul : (p.α / vectorPop E) * E 0 * (E 11 + E 13) = x * E 0 := by dsimp only [x]; ring
    rw [hmul, hE0] at hf1
    rw [symmI1_def, eq_div_iff (mul_pos hγb hm2).ne']
    have hmul2 : p.γbar * E 1 = (p.ΛN / (p.μ + 2 * x)) * x := by linarith
    field_simp [hm2.ne'] at hmul2 ⊢
    linarith
  have hE3 : E 3 = symmR1 p x := by
    have hf3 := hfv 3
    rw [vectorField_3, hE1] at hf3
    rw [symmR1_def, symmI1_def] at *
    have heq : p.νbar * E 3 = p.γ * (p.ΛN * x / (p.γbar * (p.μ + 2 * x))) := by linarith
    field_simp [hνb.ne', hγb.ne', hm2.ne'] at heq ⊢
    linarith
  have hE5 : E 5 = symmS1 p x := by
    have hf5 := hfv 5
    rw [vectorField_5] at hf5
    have hσm : (p.σ / vectorPop E) * E 5 * (E 12 + E 13) = symmP p * x * E 5 := by
      rw [← hσ_rate]; ring
    rw [hσm, hE3, symmR1_def] at hf5
    rw [symmS1_def]
    have heq : (p.μ + symmP p * x) * E 5 =
        p.ν * (p.γ * p.ΛN * x / (p.νbar * p.γbar * (p.μ + 2 * x))) := by linarith
    field_simp [hmp.ne', hνb.ne', hγb.ne', hm2.ne'] at heq ⊢
    linarith
  have hE7 : E 7 = symmI12 p x := by
    have hf7 := hfv 7
    rw [vectorField_7] at hf7
    have hσm : (p.σ / vectorPop E) * E 5 * (E 12 + E 13) = symmP p * x * E 5 := by
      rw [← hσ_rate]; ring
    rw [hσm, hE5, symmS1_def] at hf7
    rw [symmI12_def]
    have heq : p.δbar * E 7 = symmP p * x * (p.ν * p.γ * p.ΛN * x /
        (p.νbar * p.γbar * (p.μ + 2 * x) * (p.μ + symmP p * x))) := by linarith
    field_simp [hδb.ne', hνb.ne', hγb.ne', hm2.ne', hmp.ne'] at heq ⊢
    linarith
  have hE9 : E 9 = symmR p x := by
    have hf9 := hfv 9
    rw [vectorField_9, hE8, hE7, symmI12_def] at hf9
    rw [symmR_def]
    have heq : p.μ * E 9 = 2 * p.γ * ((symmP p * p.ν * p.γ * p.ΛN * x ^ 2) /
        (p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x))) := by linarith
    field_simp [hμ.ne', hνb.ne', hγb.ne', hδb.ne', hm2.ne', hmp.ne'] at heq ⊢
    linarith
  have hN_eq : humanPop E = symmHumanPop p x := by
    have hsumV : vectorField p E 0 + vectorField p E 1 + vectorField p E 2 + vectorField p E 3 +
        vectorField p E 4 + vectorField p E 5 + vectorField p E 6 + vectorField p E 7 +
        vectorField p E 8 + vectorField p E 9 = 0 := by
      simp only [hfv]; ring
    have hpop : vectorField p E 0 + vectorField p E 1 + vectorField p E 2 + vectorField p E 3 +
        vectorField p E 4 + vectorField p E 5 + vectorField p E 6 + vectorField p E 7 +
        vectorField p E 8 + vectorField p E 9 = p.ΛN - p.μ * humanPop E - p.δ * (E 7 + E 8) :=
      humanPop_vectorField p E
    rw [hsumV, hE8, hE7] at hpop
    rw [symmHumanPop_def, eq_div_iff hμ.ne']
    linarith
  have hM_eq : vectorPop E = p.dfeU := by
    have hsumM := vectorPop_vectorField p E
    have hsumV : vectorField p E 10 + vectorField p E 11 + vectorField p E 12 +
        vectorField p E 13 = 0 := by simp only [hfv]; ring
    rw [vectorPop_def (vectorField p E), hsumV] at hsumM
    rw [ModelParams.dfeU_def, eq_div_iff hκ.ne']
    linarith
  have hI_sum : E 1 + E 8 = symmF p x := by
    rw [hE1, hE8, hE7, ← symmF_eq_add p hx_pos.le]
  have hI_sum2 : E 2 + E 7 = symmF p x := by
    rw [hE2, hE7, hE1, ← symmF_eq_add p hx_pos.le]
  set b := (p.β / symmHumanPop p x) * symmF p x
  have hb_nonneg : 0 ≤ b := mul_nonneg (div_nonneg p.β_pos.le (symmHumanPop_pos p hx_pos.le).le)
    (symmF_pos p hx_pos).le
  have hd1_pos : 0 < p.κ + 2 * b := by linarith
  have hd2_pos : 0 < p.κ + b := by linarith
  have hE10 : E 10 = p.ΛM / (p.κ + 2 * b) := by
    have hf10 := hfv 10
    rw [vectorField_10, hN_eq, hE2, hE8, hE1, hE7] at hf10
    have hsum2 : symmI1 p x + symmI1 p x + symmI12 p x + symmI12 p x = 2 * symmF p x := by
      rw [symmF_eq_add p hx_pos.le]; ring
    rw [hsum2] at hf10
    have hmul : (p.κ + 2 * b) * E 10 = p.ΛM := by dsimp only [b]; linarith
    rw [eq_div_iff hd1_pos.ne']; linarith
  have hE11 : E 11 = (b * (p.ΛM / (p.κ + 2 * b))) / (p.κ + b) := by
    have hf11 := hfv 11
    rw [vectorField_11, hN_eq, hI_sum, hI_sum2, hE10] at hf11
    have hmul : (p.κ + b) * E 11 = b * (p.ΛM / (p.κ + 2 * b)) := by dsimp only [b]; linarith
    rw [eq_div_iff hd2_pos.ne']; linarith
  have hE13 : E 13 = (2 * p.β / (p.κ * symmHumanPop p x)) * E 11 * symmF p x := by
    have hf13 := hfv 13
    rw [vectorField_13, hN_eq, hI_sum, hI_sum2, hE12] at hf13
    have hmul : p.κ * E 13 = 2 * (p.β / symmHumanPop p x) * E 11 * symmF p x := by linarith
    field_simp [hκ.ne', (symmHumanPop_pos p hx_pos.le).ne'] at hmul ⊢
    linarith
  have hE10_s : E 10 = symmTwoStrainState p x 10 := by
    rw [symmTwoStrainState_10, hE10]
    have heq : 2 * (p.β / symmHumanPop p x) * symmF p x = 2 * b := by dsimp only [b]; ring
    rw [heq]
  have hE11_s : E 11 = symmTwoStrainState p x 11 := by
    rw [symmTwoStrainState_11, hE11]
    have h1 : 2 * (p.β / symmHumanPop p x) * symmF p x = 2 * b := by dsimp only [b]; ring
    have h2 : (p.β / symmHumanPop p x) * (p.ΛM / (p.κ + 2 * b)) * symmF p x =
        b * (p.ΛM / (p.κ + 2 * b)) := by dsimp only [b]; ring
    have h3 : (p.β / symmHumanPop p x) * symmF p x = b := rfl
    rw [h1, h2, h3]
  have hE_eq : E = symmTwoStrainState p x := by
    ext i
    fin_cases i
    · change E 0 = symmTwoStrainState p x 0; rw [symmTwoStrainState_0]; exact hE0
    · change E 1 = symmTwoStrainState p x 1; rw [symmTwoStrainState_1]; exact hE1
    · change E 2 = symmTwoStrainState p x 2; rw [symmTwoStrainState_2]; exact hE2.trans hE1
    · change E 3 = symmTwoStrainState p x 3; rw [symmTwoStrainState_3]; exact hE3
    · change E 4 = symmTwoStrainState p x 4; rw [symmTwoStrainState_4]; exact hE4.trans hE3
    · change E 5 = symmTwoStrainState p x 5; rw [symmTwoStrainState_5]; exact hE5
    · change E 6 = symmTwoStrainState p x 6; rw [symmTwoStrainState_6]; exact hE6.trans hE5
    · change E 7 = symmTwoStrainState p x 7; rw [symmTwoStrainState_7]; exact hE7
    · change E 8 = symmTwoStrainState p x 8; rw [symmTwoStrainState_8]; exact hE8.trans hE7
    · change E 9 = symmTwoStrainState p x 9; rw [symmTwoStrainState_9]; exact hE9
    · change E 10 = symmTwoStrainState p x 10; exact hE10_s
    · change E 11 = symmTwoStrainState p x 11; exact hE11_s
    · change E 12 = symmTwoStrainState p x 12; rw [symmTwoStrainState_12]; exact hE12.trans hE11_s
    · change E 13 = symmTwoStrainState p x 13; rw [symmTwoStrainState_13, hE13, hE11_s]
  have hv_sum : E 11 + E 13 = p.dfeU * (b / (p.κ + b)) := by
    rw [hE13, hE11, ModelParams.dfeU_def]
    have h2b : (2 * p.β / (p.κ * symmHumanPop p x)) *
        (b * (p.ΛM / (p.κ + 2 * b)) / (p.κ + b)) * symmF p x =
        (2 * b / p.κ) * (b * (p.ΛM / (p.κ + 2 * b)) / (p.κ + b)) := by
      dsimp only [b]; field_simp [hκ.ne', (symmHumanPop_pos p hx_pos.le).ne']
    rw [h2b]
    field_simp [hκ.ne', hd1_pos.ne', hd2_pos.ne']
  have hab_eq : p.α * b / (p.κ + b) = x := by
    calc p.α * b / (p.κ + b)
        = (p.α / p.dfeU) * (p.dfeU * (b / (p.κ + b))) := by field_simp [p.dfeU_pos.ne']
      _ = (p.α / vectorPop E) * (E 11 + E 13) := by rw [hv_sum, hM_eq]
      _ = x := rfl
  have hres : symmResidual p x = 0 := by
    have hn_pos := symmHumanPop_pos p hx_pos.le
    have h1 : p.α * b = x * (p.κ + b) := (div_eq_iff hd2_pos.ne').1 hab_eq
    have hb_def : b = (p.β / symmHumanPop p x) * (x * symmReducedG p x) := by
      dsimp only [b]; rw [symmF_eq_mul_symmReducedG]
    rw [hb_def] at h1
    have h2 : (p.α - x) * p.β * symmReducedG p x * (x / symmHumanPop p x) =
        p.κ * symmHumanPop p x * (x / symmHumanPop p x) := by
      field_simp [hn_pos.ne'] at h1 ⊢; linarith
    have hxN : x / symmHumanPop p x ≠ 0 := (div_pos hx_pos hn_pos).ne'
    have h3 : (p.α - x) * p.β * symmReducedG p x = p.κ * symmHumanPop p x :=
      mul_right_cancel₀ hxN h2
    rw [symmResidual_def, sub_eq_zero]
    exact h3
  exact ⟨⟨hx_pos, hx_lt_α⟩, hres, hE_eq⟩

/-- Continuity of `symmResidual p` on `[0, ∞)`. -/
lemma continuousOn_symmResidual (p : ModelParams) :
    ContinuousOn (symmResidual p) (Ici 0) := by
  have hm2 : ∀ x ∈ Ici (0 : ℝ), p.γbar * (p.μ + 2 * x) ≠ 0 := fun x hx ↦
    (mul_pos p.γbar_pos (by linarith [p.μ_pos, mem_Ici.1 hx])).ne'
  have hmp : ∀ x ∈ Ici (0 : ℝ), p.μ + symmP p * x ≠ 0 := fun x hx ↦
    (by nlinarith [p.μ_pos, symmP_pos p, mem_Ici.1 hx] : 0 < p.μ + symmP p * x).ne'
  have hmI12 : ∀ x ∈ Ici (0 : ℝ),
      p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x) ≠ 0 := fun x hx ↦
    (mul_pos (mul_pos (mul_pos (mul_pos p.νbar_pos p.γbar_pos) p.δbar_pos)
      (by linarith [p.μ_pos, mem_Ici.1 hx]))
      (by nlinarith [p.μ_pos, symmP_pos p, mem_Ici.1 hx])).ne'
  have hG : ContinuousOn (symmReducedG p) (Ici 0) := by
    rw [funext (symmReducedG_def p)]
    refine (continuousOn_const.div (continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))) hm2).mul ?_
    exact continuousOn_const.add
      ((continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hmp)
  have hI12 : ContinuousOn (symmI12 p) (Ici 0) := by
    rw [funext (symmI12_def p)]
    have hden1 : ContinuousOn (fun x : ℝ ↦ p.μ + 2 * x) (Ici 0) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    have hden2 : ContinuousOn (fun x : ℝ ↦ p.μ + symmP p * x) (Ici 0) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    exact (continuousOn_const.mul (continuousOn_id.pow 2)).div
      ((continuousOn_const.mul hden1).mul hden2) hmI12
  have hN : ContinuousOn (symmHumanPop p) (Ici 0) := by
    rw [funext (symmHumanPop_def p)]
    exact (continuousOn_const.sub (continuousOn_const.mul hI12)).div_const p.μ
  rw [funext (symmResidual_def p)]
  exact (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).mul hG).sub
    (continuousOn_const.mul hN)

/-- Value of `symmResidual p` at `x = 0`, proportional to `p.α * p.β - p.κ * p.γbar`. -/
lemma symmResidual_zero (p : ModelParams) :
    symmResidual p 0 = (p.dfeS / p.γbar) * (p.α * p.β - p.κ * p.γbar) := by
  have hμ := p.μ_pos.ne'; have hγ := p.γbar_pos.ne'
  simp only [symmResidual_def, symmReducedG_def, symmHumanPop_def, symmI12_def,
    ModelParams.dfeS_def]
  field_simp [hμ, hγ]
  ring

/-- At the upper boundary `x = p.α`, `symmResidual p p.α` is strictly negative. -/
lemma symmResidual_alpha_neg (p : ModelParams) :
    symmResidual p p.α < 0 := by
  have hpos := symmHumanPop_pos p p.α_pos.le
  simp only [symmResidual_def, sub_self, zero_mul, zero_sub, neg_lt_zero]
  exact mul_pos p.κ_pos hpos

/-- **Existence of a strictly positive symmetric two-strain equilibrium for $\mathcal{R}_0 > 1$
(`Section 3.4`)**: whenever `1 < p.R0`, there exists $x \in (0, \alpha)$ such that
`symmTwoStrainState p x` is an admissible, $\mathbb{Z}_2$-symmetric steady state of
`vectorField p` with all 14 compartments strictly positive. -/
theorem exists_positive_symmetric_equilibrium_of_one_lt_R0 (p : ModelParams) (hR0 : 1 < p.R0) :
    ∃ x ∈ Ioo 0 p.α,
      symmResidual p x = 0 ∧
      IsAdmissibleState (symmTwoStrainState p x) ∧
      z2Swap (symmTwoStrainState p x) = symmTwoStrainState p x ∧
      (∀ i : Fin 14, 0 < symmTwoStrainState p x i) ∧
      vectorField p (symmTwoStrainState p x) = 0 := by
  have hab : p.κ * p.γbar < p.α * p.β := p.one_lt_R0_iff.1 hR0
  have h0_pos : 0 < symmResidual p 0 := by
    rw [symmResidual_zero]
    exact mul_pos (div_pos p.dfeS_pos p.γbar_pos) (sub_pos.2 hab)
  have hα_neg : symmResidual p p.α < 0 := symmResidual_alpha_neg p
  have hcont : ContinuousOn (symmResidual p) (uIcc 0 p.α) := by
    rw [uIcc_of_le p.α_pos.le]
    exact (continuousOn_symmResidual p).mono (fun _ hx ↦ hx.1)
  have hmem0 : (0 : ℝ) ∈ uIcc (symmResidual p 0) (symmResidual p p.α) :=
    uIcc_of_ge (hα_neg.le.trans h0_pos.le) ▸ ⟨hα_neg.le, h0_pos.le⟩
  obtain ⟨x, hx_uIcc, hx_eq⟩ := intermediate_value_uIcc hcont hmem0
  have hx_Icc : x ∈ Icc 0 p.α := by rwa [uIcc_of_le p.α_pos.le] at hx_uIcc
  have hx_ne0 : x ≠ 0 := by intro rfl; linarith
  have hx_neα : x ≠ p.α := by intro rfl; linarith
  have hx_Ioo : x ∈ Ioo 0 p.α :=
    ⟨lt_of_le_of_ne hx_Icc.1 (Ne.symm hx_ne0), lt_of_le_of_ne hx_Icc.2 hx_neα⟩
  obtain ⟨hadm, hpos, hvF, _, _⟩ := vectorField_symmTwoStrainState_eq_zero p hx_Ioo.1 hx_eq
  exact ⟨x, hx_Ioo, hx_eq, hadm, z2Swap_symmTwoStrainState p x, hpos, hvF⟩

end Papers.arxiv_2601_07403
