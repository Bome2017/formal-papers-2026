module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty, "Accelerating scaling solutions from
   dark matter particle creation", arXiv:2604.21770 (v2), https://arxiv.org/abs/2604.21770, DOI:
   https://doi.org/10.1016/j.physletb.2026.140483. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21770.ModelBSetup
public import Papers.arxiv_2604_21770.ModelBBoundary
public import Papers.arxiv_2604_21770.ModelBCenter

/-!
# Dynamical Analysis of Model B (`Q = Γ ρ_dm`)

Main module for Section 3.1.2 and Table 1 (Model B, `vfB w α β` with `β = Γ / H₀`) of Halder et al.
(`arXiv:2604.21770v2`). Re-exports `ModelBSetup` (critical points `ptB0`–`ptB5`, caption expressions
`psiB_D`/`E`/`F`, boundary invariance, global ODE existence, phase-space exit, equilibrium
classification, and `jacB`), `ModelBBoundary` (`B₀` and hyperbolic `B₁`), and `ModelBCenter` (`B₁`
center-manifold stability at `α = β`, `B₂`, `B₃`, the `B₃` collapse erratum, and `B₅`), and
formalizes the interior accelerating scaling attractor `B₄`:

* Interior containment, equilibrium verification, deceleration parameter `q = -1`, and effective
  equations of state (`effectiveEosDm_ptB4`, `effectiveEosF_ptB4`, `effectiveEosF_ptB4_flrw`).
* Exact Table 1 caption trace, determinant, and real-eigenvalue formulas (`jacB_ptB4_trace`,
  `jacB_ptB4_det`, `psiB_F_pos`, `eval_charpoly_jacB_ptB4`, `jacB_ptB4_disc_pos`).
* Hurwitz local asymptotic stability and Lyapunov stability
  (`isLocallyAsymptoticallyStable_vfB_ptB4`, `isLyapunovStableIn_vfB_ptB4`) plus the Table 1
  `B₄` collapse at `α = β` (`ptB4_collapse_of_eq`).

## Main declarations

* `ptB4_mem_interior`, `ptB4_mem_physicalDomain`, `vfB_ptB4`, `decelerationParam_ptB4`
* `effectiveEosDm_ptB4`, `effectiveEosF_ptB4`, `effectiveEosF_ptB4_flrw`
* `jacB_ptB4_trace`, `jacB_ptB4_det`, `jacB_ptB4_trace_neg`, `jacB_ptB4_det_pos`,
  `psiB_F_pos`, `eval_charpoly_jacB_ptB4`, `jacB_ptB4_disc_pos`
* `isLocallyAsymptoticallyStable_vfB_ptB4`, `isLyapunovStableIn_vfB_ptB4`, `ptB4_collapse_of_eq`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3.1.2 (lines 545–655), Table 1 (lines 1297–1328), and Table 1 caption (lines 1342–1347).

## Formalization notes

- Table 1 (`Matter_Creation+interaction.tex`, lines 1320–1325) lists `B₄` as existing and stable
  with `q = -1` for `α ≥ β`; at `α = β` (`α > 0`), `B₄` collapses to `B₁(0, 1)` with `Ω_dm = 0`,
  zero Jacobian `jacB = 0`, and undetermined `q` (`ptB4_collapse_of_eq`).
-/

public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2604_21770

/-! ### 6. Accelerating Scaling Attractor `B₄`, Caption Eigenvalues, and `α = β` Threshold -/

/-- For `0 < β < α` and `0 ≤ w`, `B₄` lies in the strict interior `(0, 1) × (0, 1)`. -/
theorem ptB4_mem_interior {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    ptB4 w α β ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have hnum_x : 0 < (1 + w) * (α - β) := mul_pos (by linarith) (sub_pos.mpr hβα)
  have hden_x : 0 < (1 + w) * (α - β) + β := by linarith
  have hden_z : 0 < 3 + α - β := by linarith
  rw [ptB4_apply, mem_prod, mem_Ioo, mem_Ioo]
  refine ⟨⟨div_pos hnum_x hden_x, (div_lt_one hden_x).mpr (by linarith)⟩,
    ⟨div_pos (by norm_num) hden_z, (div_lt_one hden_z).mpr (by linarith)⟩⟩

/-- For `0 < β < α` and `0 ≤ w`, `B₄` belongs to `physicalDomain`. -/
theorem ptB4_mem_physicalDomain {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    ptB4 w α β ∈ physicalDomain := by
  rw [physicalDomain_def]
  exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (ptB4_mem_interior hβ hβα hw)

/-- For `0 < β < α` and `0 ≤ w`, `B₄` is an equilibrium of `vfB w α β`. -/
theorem vfB_ptB4 {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    vfB w α β (ptB4 w α β) = 0 := by
  have hdx : (1 + w) * (α - β) + β ≠ 0 := by nlinarith
  have hdz : 3 + α - β ≠ 0 := by linarith
  ext <;> simp only [vfB_apply, ptB4_apply, Prod.fst_zero, Prod.snd_zero] <;>
    field_simp [hdx, hdz] <;> ring

/-- At `B₄` (`0 < β < α`, `0 ≤ w`), the deceleration parameter is `q = -1` (de Sitter). -/
theorem decelerationParam_ptB4 {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    decelerationParam w α (ptB4 w α β).1 (ptB4 w α β).2 = -1 := by
  have hz := (ptB4_mem_interior hβ hβα hw).2
  have hz0 : regZ w α ((ptB4 w α β).1, (ptB4 w α β).2) = 0 := by
    rw [Prod.eta, ← vfB_snd w α β, vfB_ptB4 hβ hβα hw, Prod.snd_zero]
  exact (regZ_eq_zero_iff_decelerationParam_eq_neg_one hz.1.ne' hz.2.ne).mp hz0

private lemma ptB4_den_eq (w α β : ℝ) : (1 + w) * (α - β) + β = α + w * α - w * β := by ring

private lemma ptB4_one_sub_fst {w α β : ℝ} (hC : α + w * α - w * β ≠ 0) :
    1 - (ptB4 w α β).1 = β / (α + w * α - w * β) := by
  let C : ℝ := α + w * α - w * β
  have hC' : C ≠ 0 := hC
  have h1 : (ptB4 w α β).1 = (1 + w) * (α - β) / C := by rw [ptB4_apply, ptB4_den_eq]
  rw [h1]
  change 1 - (1 + w) * (α - β) / C = β / C
  field_simp [hC']
  dsimp [C]; ring

private lemma ptB4_one_sub_snd {w α β : ℝ} (hS : 3 + α - β ≠ 0) :
    1 - (ptB4 w α β).2 = (α - β) / (3 + α - β) := by
  let S : ℝ := 3 + α - β
  have hS' : S ≠ 0 := hS
  have h2 : (ptB4 w α β).2 = 3 / S := by rw [ptB4_apply]
  rw [h2]
  change 1 - 3 / S = (α - β) / S
  field_simp [hS']
  dsimp [S]; ring

/-- At `B₄` (`0 < β < α`, `0 ≤ w`), the effective DM equation-of-state parameter equals `-1`. -/
theorem effectiveEosDm_ptB4 {w α β κ H₀ H ρdm : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w)
    (hH₀ : H₀ ≠ 0) (hH : H ≠ 0)
    (hx : (ptB4 w α β).1 = κ ^ 2 * ρdm / (3 * H ^ 2))
    (hz : (ptB4 w α β).2 = H₀ / (H₀ + H)) :
    effectiveEosDm (interactionB (β * H₀) ρdm) (α * H₀) H ρdm = -1 := by
  have hx_mem := (ptB4_mem_interior hβ hβα hw).1
  have hz_mem := (ptB4_mem_interior hβ hβα hw).2
  rw [effectiveEosDm_in_vars hH₀ hH hx_mem.1.ne' hz_mem.1.ne' hz_mem.2.ne hx hz,
    qNorm_interactionB hH₀ hz_mem.1.ne' hz_mem.2.ne hx hz]
  let C : ℝ := α + w * α - w * β
  let S : ℝ := 3 + α - β
  have hC : C ≠ 0 := by dsimp [C]; nlinarith
  have hS : S ≠ 0 := by dsimp [S]; linarith
  have hαβ : α - β ≠ 0 := sub_ne_zero.mpr hβα.ne'
  have h1w : 1 + w ≠ 0 := by linarith
  have hx_eq : (ptB4 w α β).1 = (1 + w) * (α - β) / C := by rw [ptB4_apply, ptB4_den_eq]
  have hz_eq : (ptB4 w α β).2 = 3 / S := by rw [ptB4_apply]
  have h1z_eq : 1 - (ptB4 w α β).2 = (α - β) / S := ptB4_one_sub_snd hS
  rw [h1z_eq, hx_eq, hz_eq]
  field_simp [hC, hS, hαβ, h1w]
  ring

private lemma ptB4_effectiveEosF_eq {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    w - (β * (ptB4 w α β).1 * (ptB4 w α β).2 / (1 - (ptB4 w α β).2)) /
      (3 * (1 - (ptB4 w α β).1)) = -1 := by
  let C : ℝ := α + w * α - w * β
  let S : ℝ := 3 + α - β
  have hC : C ≠ 0 := by dsimp [C]; nlinarith
  have hS : S ≠ 0 := by dsimp [S]; linarith
  have hαβ : α - β ≠ 0 := sub_ne_zero.mpr hβα.ne'
  have hx_eq : (ptB4 w α β).1 = (1 + w) * (α - β) / C := by rw [ptB4_apply, ptB4_den_eq]
  have hz_eq : (ptB4 w α β).2 = 3 / S := by rw [ptB4_apply]
  have h1x_eq : 1 - (ptB4 w α β).1 = β / C := ptB4_one_sub_fst hC
  have h1z_eq : 1 - (ptB4 w α β).2 = (α - β) / S := ptB4_one_sub_snd hS
  rw [h1x_eq, h1z_eq, hx_eq, hz_eq]
  field_simp [hC, hS, hαβ, hβ.ne']
  ring

/-- At `B₄` (`0 < β < α`, `0 ≤ w`), the effective second-fluid EoS parameter equals `-1`. -/
theorem effectiveEosF_ptB4 {w α β κ H₀ H ρf : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w)
    (hH₀ : H₀ ≠ 0) (hH : H ≠ 0) (hκ : κ ≠ 0)
    (hΩ : 1 - (ptB4 w α β).1 = κ ^ 2 * ρf / (3 * H ^ 2))
    (hz : (ptB4 w α β).2 = H₀ / (H₀ + H)) :
    effectiveEosF w (interactionB (β * H₀) ρf * ((ptB4 w α β).1 / (1 - (ptB4 w α β).1)))
      H ρf = -1 := by
  have hx_mem := (ptB4_mem_interior hβ hβα hw).1
  have hz_mem := (ptB4_mem_interior hβ hβα hw).2
  have h1x : 1 - (ptB4 w α β).1 ≠ 0 := sub_ne_zero.mpr hx_mem.2.ne'
  have hρdm : (ptB4 w α β).1 =
      κ ^ 2 * (ρf * ((ptB4 w α β).1 / (1 - (ptB4 w α β).1))) / (3 * H ^ 2) := by
    have hρeq : κ ^ 2 * ρf = 3 * H ^ 2 * (1 - (ptB4 w α β).1) := by
      rw [hΩ]; field_simp [hH]
    calc (ptB4 w α β).1
        = (3 * H ^ 2 * (1 - (ptB4 w α β).1)) * ((ptB4 w α β).1 / (1 - (ptB4 w α β).1)) /
            (3 * H ^ 2) := by field_simp [hH, h1x]
      _ = (κ ^ 2 * ρf) * ((ptB4 w α β).1 / (1 - (ptB4 w α β).1)) / (3 * H ^ 2) := by rw [← hρeq]
      _ = κ ^ 2 * (ρf * ((ptB4 w α β).1 / (1 - (ptB4 w α β).1))) / (3 * H ^ 2) := by ring
  have hqnorm : κ ^ 2 * (interactionB (β * H₀) ρf * ((ptB4 w α β).1 / (1 - (ptB4 w α β).1))) /
      (3 * H ^ 3) = β * (ptB4 w α β).1 * (ptB4 w α β).2 / (1 - (ptB4 w α β).2) := by
    have hq := qNorm_interactionB (β := β) (ρdm := ρf * ((ptB4 w α β).1 / (1 - (ptB4 w α β).1)))
      hH₀ hz_mem.1.ne' hz_mem.2.ne hρdm hz
    simpa [interactionB_apply, mul_assoc] using hq
  rw [effectiveEosF_in_vars hH hx_mem.2.ne hκ hΩ, hqnorm]
  exact ptB4_effectiveEosF_eq hβ hβα hw

/-- At `B₄` (`0 < β < α`, `0 ≤ w`), `w_f^{eff} = -1` expressed directly in terms of `ρ_dm` and
`ρ_f` satisfying the Friedmann definitions of `x` and `1 - x`. -/
theorem effectiveEosF_ptB4_flrw {w α β κ H₀ H ρdm ρf : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w)
    (hH₀ : H₀ ≠ 0) (hH : H ≠ 0) (hκ : κ ≠ 0)
    (hx : (ptB4 w α β).1 = κ ^ 2 * ρdm / (3 * H ^ 2))
    (hΩ : 1 - (ptB4 w α β).1 = κ ^ 2 * ρf / (3 * H ^ 2))
    (hz : (ptB4 w α β).2 = H₀ / (H₀ + H)) :
    effectiveEosF w (interactionB (β * H₀) ρdm) H ρf = -1 := by
  have hx_mem := (ptB4_mem_interior hβ hβα hw).1
  have hz_mem := (ptB4_mem_interior hβ hβα hw).2
  rw [effectiveEosF_in_vars hH hx_mem.2.ne hκ hΩ,
    qNorm_interactionB hH₀ hz_mem.1.ne' hz_mem.2.ne hx hz]
  exact ptB4_effectiveEosF_eq hβ hβα hw

private lemma psiB_D_pos {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    0 < psiB_D w α β := by
  have hC : 0 < α + w * α - w * β := by nlinarith
  have hS : 0 < 3 + α - β := by linarith
  rw [psiB_D_apply]
  exact mul_pos (mul_pos (by norm_num) hS) (sq_pos_of_pos hC)

private lemma psiB_E_neg {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    psiB_E w α β < 0 := by
  have hpoly : 0 < (3 + 5 * w + 2 * w ^ 2) * α ^ 2 - w * (5 + 4 * w) * α * β +
      2 * w ^ 2 * β ^ 2 := by
    have heq : (3 + 5 * w + 2 * w ^ 2) * α ^ 2 - w * (5 + 4 * w) * α * β + 2 * w ^ 2 * β ^ 2 =
        3 * β ^ 2 + (6 + 5 * w) * β * (α - β) + (3 + 5 * w + 2 * w ^ 2) * (α - β) ^ 2 := by
      ring
    rw [heq]
    have h1 : 0 < 3 * β ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hβ)
    have h2 : 0 ≤ (6 + 5 * w) * β * (α - β) :=
      mul_nonneg (mul_nonneg (by linarith) hβ.le) (by linarith)
    have h3 : 0 ≤ (3 + 5 * w + 2 * w ^ 2) * (α - β) ^ 2 := by positivity
    linarith
  rw [psiB_E_apply]
  nlinarith

/-- Exact Table 1 caption trace identity for `B₄`:
`2 * (α - β) * psiB_E w α β / psiB_D w α β = (jacB w α β (ptB4 w α β)).trace`. -/
theorem jacB_ptB4_trace {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    2 * (α - β) * psiB_E w α β / psiB_D w α β = (jacB w α β (ptB4 w α β)).trace := by
  let C : ℝ := α + w * α - w * β
  let S : ℝ := 3 + α - β
  have hC : C ≠ 0 := by dsimp [C]; nlinarith
  have hS : S ≠ 0 := by dsimp [S]; linarith
  have hx : (ptB4 w α β).1 = (1 + w) * (α - β) / C := by rw [ptB4_apply, ptB4_den_eq]
  have hz : (ptB4 w α β).2 = 3 / S := by rw [ptB4_apply]
  have hD : psiB_D w α β = 4 * S * C ^ 2 := by rw [psiB_D_apply]
  rw [Matrix.trace_fin_two, jacB_apply, hx, hz, hD, psiB_E_apply]
  simp only [mat2_00, mat2_11]
  field_simp [hC, hS]
  dsimp [C, S]; ring

/-- Exact Table 1 caption determinant identity for `B₄`:
`(α - β) ^ 2 * (psiB_E w α β ^ 2 - psiB_F w α β) / psiB_D w α β ^ 2 =`
`(jacB w α β (ptB4 w α β)).det`. -/
theorem jacB_ptB4_det {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    (α - β) ^ 2 * (psiB_E w α β ^ 2 - psiB_F w α β) / psiB_D w α β ^ 2 =
      (jacB w α β (ptB4 w α β)).det := by
  let C : ℝ := α + w * α - w * β
  let S : ℝ := 3 + α - β
  have hC : C ≠ 0 := by dsimp [C]; nlinarith
  have hS : S ≠ 0 := by dsimp [S]; linarith
  have hx : (ptB4 w α β).1 = (1 + w) * (α - β) / C := by rw [ptB4_apply, ptB4_den_eq]
  have hz : (ptB4 w α β).2 = 3 / S := by rw [ptB4_apply]
  have hD : psiB_D w α β = 4 * S * C ^ 2 := by rw [psiB_D_apply]
  rw [Matrix.det_fin_two, jacB_apply, hx, hz, hD, psiB_E_apply, psiB_F_apply]
  simp only [mat2_00, mat2_01, mat2_10, mat2_11]
  field_simp [hC, hS]
  dsimp [C, S]; ring

/-- For `0 < β < α` and `0 ≤ w`, the Jacobian trace at `B₄` is strictly negative. -/
theorem jacB_ptB4_trace_neg {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    (jacB w α β (ptB4 w α β)).trace < 0 := by
  rw [← jacB_ptB4_trace hβ hβα hw]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos two_pos (sub_pos.mpr hβα)) (psiB_E_neg hβ hβα hw))
    (psiB_D_pos hβ hβα hw)

/-- For `0 < β < α` and `0 ≤ w`, the Jacobian determinant at `B₄` is strictly positive. -/
theorem jacB_ptB4_det_pos {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    0 < (jacB w α β (ptB4 w α β)).det := by
  have hid : psiB_E w α β ^ 2 - psiB_F w α β = 72 * (1 + w) * (α + w * α - w * β) ^ 4 := by
    rw [psiB_E_apply, psiB_F_apply]; ring
  rw [← jacB_ptB4_det hβ hβα hw, hid]
  have hC : 0 < α + w * α - w * β := by nlinarith
  have hnum : 0 < (α - β) ^ 2 * (72 * (1 + w) * (α + w * α - w * β) ^ 4) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hβα))
      (mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hC 4))
  exact div_pos hnum (sq_pos_of_pos (psiB_D_pos hβ hβα hw))

/-- For `0 < β < α` and `0 ≤ w`, the Table 1 caption discriminant `psiB_F w α β` is strictly
positive, so `B₄` always has real eigenvalues (never a spiral focus). -/
theorem psiB_F_pos {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    0 < psiB_F w α β := by
  set d : ℝ := α - β
  have hd : 0 < d := sub_pos.mpr hβα
  have hid : psiB_F w α β =
      9 * (1 + w) * (β + (1 + w) * d) ^ 2 *
        (β ^ 2 * (1 + 9 * w) + β * d * (2 + 14 * w + 12 * w ^ 2) +
          d ^ 2 * (1 + 5 * w + 8 * w ^ 2 + 4 * w ^ 3)) := by
    rw [psiB_F_apply]
    dsimp [d]
    ring
  have h1 : 0 < 9 * (1 + w) := by linarith
  have h2 : 0 < (β + (1 + w) * d) ^ 2 := sq_pos_of_pos (add_pos hβ (mul_pos (by linarith) hd))
  have h3a : 0 < β ^ 2 * (1 + 9 * w) := mul_pos (sq_pos_of_pos hβ) (by linarith)
  have h3b : 0 ≤ β * d * (2 + 14 * w + 12 * w ^ 2) :=
    mul_nonneg (mul_nonneg hβ.le hd.le) (by positivity)
  have h3c : 0 ≤ d ^ 2 * (1 + 5 * w + 8 * w ^ 2 + 4 * w ^ 3) :=
    mul_nonneg (sq_nonneg d) (by positivity)
  rw [hid]
  exact mul_pos (mul_pos h1 h2) (by linarith)

/-- Exact eigenvalues of `jacB` at `B₄` for `0 < β < α` and `0 ≤ w`:
`ψ_{1,2} = ((α - β) / D) (E ± √F)` (always real since `0 < psiB_F w α β`). -/
theorem eval_charpoly_jacB_ptB4 {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) (μ : ℂ) :
    ((jacB w α β (ptB4 w α β)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = (((α - β) * (psiB_E w α β + Real.sqrt (psiB_F w α β)) /
          psiB_D w α β : ℝ) : ℂ) ∨
      μ = (((α - β) * (psiB_E w α β - Real.sqrt (psiB_F w α β)) /
          psiB_D w α β : ℝ) : ℂ) := by
  have hD : psiB_D w α β ≠ 0 := (psiB_D_pos hβ hβα hw).ne'
  have hs : Real.sqrt (psiB_F w α β) ^ 2 = psiB_F w α β :=
    Real.sq_sqrt (psiB_F_pos hβ hβα hw).le
  refine eval_charpoly_finTwo_eq_iff_of_sum_prod ?_ ?_ μ
  · exact_mod_cast (by
      rw [← jacB_ptB4_trace hβ hβα hw]
      field_simp [hD]; ring)
  · exact_mod_cast (by
      have hprod : ((α - β) * (psiB_E w α β + Real.sqrt (psiB_F w α β)) / psiB_D w α β) *
          ((α - β) * (psiB_E w α β - Real.sqrt (psiB_F w α β)) / psiB_D w α β) =
          (α - β) ^ 2 * (psiB_E w α β ^ 2 - psiB_F w α β) / psiB_D w α β ^ 2 := by
        calc _ = (α - β) ^ 2 * (psiB_E w α β ^ 2 - Real.sqrt (psiB_F w α β) ^ 2) /
              psiB_D w α β ^ 2 := by field_simp [hD]; ring
          _ = _ := by rw [hs]
      rw [hprod, jacB_ptB4_det hβ hβα hw])

/-- For `0 < β < α` and `0 ≤ w`, the Jacobian discriminant `trace ^ 2 - 4 * det` at `B₄` is
strictly positive, confirming `B₄` is always a real-eigenvalue stable node. -/
theorem jacB_ptB4_disc_pos {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    4 * (jacB w α β (ptB4 w α β)).det < (jacB w α β (ptB4 w α β)).trace ^ 2 := by
  have hD : psiB_D w α β ≠ 0 := (psiB_D_pos hβ hβα hw).ne'
  have hdiff : (jacB w α β (ptB4 w α β)).trace ^ 2 - 4 * (jacB w α β (ptB4 w α β)).det =
      4 * (α - β) ^ 2 * psiB_F w α β / psiB_D w α β ^ 2 := by
    rw [← jacB_ptB4_trace hβ hβα hw, ← jacB_ptB4_det hβ hβα hw]
    field_simp [hD]
    ring
  have hpos : 0 < 4 * (α - β) ^ 2 * psiB_F w α β / psiB_D w α β ^ 2 :=
    div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hβα)))
      (psiB_F_pos hβ hβα hw)) (sq_pos_of_pos (psiB_D_pos hβ hβα hw))
  linarith

/-- **Main attractor theorem for Model B**: for `0 < β < α` and `0 ≤ w`, `B₄` is locally
asymptotically stable (and hence an accelerating scaling attractor in `(0, 1) × (0, 1)`). -/
theorem isLocallyAsymptoticallyStable_vfB_ptB4 {w α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    ODE.IsLocallyAsymptoticallyStable (vfB w α β) (ptB4 w α β) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (vfB_ptB4 hβ hβα hw) (hasFDerivAt_vfB w α β (ptB4 w α β))
    (jacB_ptB4_trace_neg hβ hβα hw) (jacB_ptB4_det_pos hβ hβα hw)

/-- `B₄` is Lyapunov stable in `physicalDomain` whenever `0 < β < α` and `0 ≤ w`. -/
theorem isLyapunovStableIn_vfB_ptB4 {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 ≤ w) :
    ODE.IsLyapunovStableIn (vfB w α β) physicalDomain (ptB4 w α β) :=
  isLyapunovStableIn_of_isLocallyAsymptoticallyStable_of_mem
    (isLocallyAsymptoticallyStable_vfB_ptB4 hβ hβα hw) (ptB4_mem_physicalDomain hβ hβα hw)

/-- **Table 1 erratum (`B₄` at `α = β`)**: when `α = β > 0`, `ptB4 w α α` collapses to
`ptB1 = (0, 1)` (`Ω_dm = 0`), does not lie in the coexistence interior `(0, 1) × (0, 1)`, has
identically zero Jacobian `jacB = 0` (eigenvalues `(0, 0)`), and has undetermined deceleration
parameter `q` (refuting Table 1's claim that `B₄` exists as a stable scaling attractor with
`q = -1` for `α ≥ β`). -/
theorem ptB4_collapse_of_eq {w α : ℝ} (hα : 0 < α) :
    ptB4 w α α = ptB1 ∧ (ptB4 w α α).1 = 0 ∧
      ptB4 w α α ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      jacB w α α (ptB4 w α α) = 0 ∧
      (∀ μ : ℂ,
        ((jacB w α α (ptB4 w α α)).map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0) ∧
      (∀ L : ℝ, ¬ Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
        (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (ptB4 w α α)) (𝓝 L)) := by
  have heq : ptB4 w α α = ptB1 := by
    ext <;> simp [ptB4_apply, ptB1_apply, zero_div]
  have hJ : jacB w α α (ptB4 w α α) = 0 := by
    rw [heq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacB_apply, ptB1_apply]
  refine ⟨heq, by rw [heq, ptB1_apply],
    fun h ↦ by rw [heq, ptB1_apply] at h; exact lt_irrefl _ h.1.1,
    hJ, fun μ ↦ ?_, fun L ↦ ?_⟩
  · rw [hJ]
    exact (eval_charpoly_finTwo_eq_iff_of_sum_prod (M := (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (r₁ := 0) (r₂ := 0) (by simp) (by simp) μ).trans (by simp)
  · rw [heq]; exact not_tendsto_decelerationParam_ptB1 hα L

end Papers.arxiv_2604_21770
