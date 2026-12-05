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

public import Papers.arxiv_2604_21770.FieldEquations

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Model B Setup, Invariance, Equilibrium Classification, and Jacobian

Setup, invariant-domain theory, equilibrium classification, and exact Fréchet derivative for
Model B (`vfB w α β`, `Q = Γ ρ_dm`, `β = Γ / H₀`) in Section 3.1.2 and Table 1 of Halder et al.
(`arXiv:2604.21770v2`):

* Critical points `ptB0`–`ptB5` and caption discriminant expressions `psiB_D`, `psiB_E`, `psiB_F`.
* Boundary invariance (`x = 0`, `z = 0`, `z = 1`), global forward ODE existence and positive
  invariance of `physicalDomain` (`β ≥ 0`), and boundary exit (`β < 0`).
* Equilibrium classification `vfB_eq_zero_iff_mem_physicalDomain` (`β ≤ 0 ∨ α ≤ β` interior
  non-existence) and exact Jacobian `jacB` (`hasFDerivAt_vfB`).

## Main declarations

* `ptB0`–`ptB5`, `psiB_D`, `psiB_E`, `psiB_F`, `jacB`, `vfB_snd`,
  `isPositivelyInvariant_vfB_boundaries`, `vfB_mem_physicalDomain_of_local`,
  `isGlobalForwardODESol_vfB`, `local_exit_vfB_of_neg`, `not_isPositivelyInvariant_vfB_of_neg`,
  `vfB_eq_zero_iff_mem_physicalDomain`, `no_scaling_equilibrium_vfB_of_nonpos_or_alpha_le_beta`,
  `hasFDerivAt_vfB`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3.1.2 (lines 545–655), Table 1 (lines 1297–1328), and caption (lines 1342–1347).
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### 1. Critical Points and Caption Auxiliary Expressions -/

/-- Critical point `B₀ = (0, 0)`. -/
def ptB0 : ℝ × ℝ := (0, 0)

/-- Definitional equality for `ptB0`. -/
theorem ptB0_def : ptB0 = (0, 0) := by rfl

/-- Evaluation lemma for `ptB0`. -/
@[simp, grind =] theorem ptB0_apply : ptB0 = (0, 0) := by rfl

/-- Critical point `B₁ = (0, 1)`. -/
def ptB1 : ℝ × ℝ := (0, 1)

/-- Definitional equality for `ptB1`. -/
theorem ptB1_def : ptB1 = (0, 1) := by rfl

/-- Evaluation lemma for `ptB1`. -/
@[simp, grind =] theorem ptB1_apply : ptB1 = (0, 1) := by rfl

/-- Critical point `B₂ = (1, 0)`. -/
def ptB2 : ℝ × ℝ := (1, 0)

/-- Definitional equality for `ptB2`. -/
theorem ptB2_def : ptB2 = (1, 0) := by rfl

/-- Evaluation lemma for `ptB2`. -/
@[simp, grind =] theorem ptB2_apply : ptB2 = (1, 0) := by rfl

/-- Critical point `B₃ = (1 - β / α, 1)`. -/
noncomputable def ptB3 (α β : ℝ) : ℝ × ℝ := (1 - β / α, 1)

/-- Definitional equality for `ptB3`. -/
theorem ptB3_def (α β : ℝ) : ptB3 α β = (1 - β / α, 1) := by rfl

/-- Evaluation lemma for `ptB3`. -/
@[simp, grind =] theorem ptB3_apply (α β : ℝ) : ptB3 α β = (1 - β / α, 1) := by rfl

/-- Interior scaling critical point `B₄ = ((1 + w)(α - β)/((1 + w)(α - β) + β), 3/(3 + α - β))`. -/
noncomputable def ptB4 (w α β : ℝ) : ℝ × ℝ :=
  ((1 + w) * (α - β) / ((1 + w) * (α - β) + β), 3 / (3 + α - β))

/-- Definitional equality for `ptB4`. -/
theorem ptB4_def (w α β : ℝ) :
    ptB4 w α β = ((1 + w) * (α - β) / ((1 + w) * (α - β) + β), 3 / (3 + α - β)) := by rfl

/-- Evaluation lemma for `ptB4`. -/
@[simp, grind =] theorem ptB4_apply (w α β : ℝ) :
    ptB4 w α β = ((1 + w) * (α - β) / ((1 + w) * (α - β) + β), 3 / (3 + α - β)) := by rfl

/-- Critical line `B₅(x_c) = (x_c, 0)` occurring when `w = 0`. -/
def ptB5 (xc : ℝ) : ℝ × ℝ := (xc, 0)

/-- Definitional equality for `ptB5`. -/
theorem ptB5_def (xc : ℝ) : ptB5 xc = (xc, 0) := by rfl

/-- Evaluation lemma for `ptB5`. -/
@[simp, grind =] theorem ptB5_apply (xc : ℝ) : ptB5 xc = (xc, 0) := by rfl

/-- Table 1 caption denominator `D` for the `B₄` eigenvalues `ψ_{1,2} = ((α - β)/D)(E ± √F)`. -/
def psiB_D (w α β : ℝ) : ℝ := 4 * (3 + α - β) * (α + w * α - w * β) ^ 2

/-- Definitional equality for `psiB_D`. -/
theorem psiB_D_def (w α β : ℝ) :
    psiB_D w α β = 4 * (3 + α - β) * (α + w * α - w * β) ^ 2 := by rfl

/-- Evaluation lemma for `psiB_D`. -/
@[simp, grind =] theorem psiB_D_apply (w α β : ℝ) :
    psiB_D w α β = 4 * (3 + α - β) * (α + w * α - w * β) ^ 2 := by rfl

/-- Table 1 caption trace numerator `E` for the `B₄` eigenvalues `ψ_{1,2}`. -/
def psiB_E (w α β : ℝ) : ℝ :=
  -3 * (1 + w) * ((3 + 5 * w + 2 * w ^ 2) * α ^ 2 - w * (5 + 4 * w) * α * β + 2 * w ^ 2 * β ^ 2)

/-- Definitional equality for `psiB_E`. -/
theorem psiB_E_def (w α β : ℝ) :
    psiB_E w α β =
      -3 * (1 + w) *
        ((3 + 5 * w + 2 * w ^ 2) * α ^ 2 - w * (5 + 4 * w) * α * β + 2 * w ^ 2 * β ^ 2) := by
  rfl

/-- Evaluation lemma for `psiB_E`. -/
@[simp, grind =] theorem psiB_E_apply (w α β : ℝ) :
    psiB_E w α β =
      -3 * (1 + w) *
        ((3 + 5 * w + 2 * w ^ 2) * α ^ 2 - w * (5 + 4 * w) * α * β + 2 * w ^ 2 * β ^ 2) := by
  rfl

/-- Table 1 caption discriminant `F` for the `B₄` eigenvalues `ψ_{1,2}`. -/
def psiB_F (w α β : ℝ) : ℝ :=
  9 * (1 + w) * (α + w * α - w * β) ^ 2 *
    ((1 + w) * (α + 2 * w * α) ^ 2 - 4 * w * (2 * w ^ 2 + w - 1) * α * β +
      4 * (w - 1) * w ^ 2 * β ^ 2)

/-- Definitional equality for `psiB_F`. -/
theorem psiB_F_def (w α β : ℝ) :
    psiB_F w α β =
      9 * (1 + w) * (α + w * α - w * β) ^ 2 *
        ((1 + w) * (α + 2 * w * α) ^ 2 - 4 * w * (2 * w ^ 2 + w - 1) * α * β +
          4 * (w - 1) * w ^ 2 * β ^ 2) := by
  rfl

/-- Evaluation lemma for `psiB_F`. -/
@[simp, grind =] theorem psiB_F_apply (w α β : ℝ) :
    psiB_F w α β =
      9 * (1 + w) * (α + w * α - w * β) ^ 2 *
        ((1 + w) * (α + 2 * w * α) ^ 2 - 4 * w * (2 * w ^ 2 + w - 1) * α * β +
          4 * (w - 1) * w ^ 2 * β ^ 2) := by
  rfl

/-! ### 2. Boundary Invariance (`β ≥ 0`) and Phase-Space Exit (`β < 0`) -/

/-- The horizontal component of `vfB w α β` vanishes along `x = 0`. -/
theorem vfB_fst_zero (w α β z : ℝ) : (vfB w α β (0, z)).1 = 0 := by simp [vfB_apply]

/-- The vertical component of `vfB w α β` vanishes along `z = 0`. -/
theorem vfB_snd_zero (w α β x : ℝ) : (vfB w α β (x, 0)).2 = 0 := by simp [vfB_apply]

/-- The vertical component of `vfB w α β` vanishes along `z = 1`. -/
theorem vfB_snd_one (w α β x : ℝ) : (vfB w α β (x, 1)).2 = 0 := by simp [vfB_apply]

/-- Along `x = 1`, the horizontal component of `vfB w α β` equals `-β * z`. -/
theorem vfB_fst_one (w α β z : ℝ) : (vfB w α β (1, z)).1 = -β * z := by
  simp [vfB_apply]

/-- Along `x = 1`, the horizontal drift `-β z` points inward (`≤ 0`) whenever `β ≥ 0` and
`z ≥ 0`. -/
theorem vfB_fst_one_nonpos {w α β z : ℝ} (hβ : 0 ≤ β) (hz : 0 ≤ z) :
    (vfB w α β (1, z)).1 ≤ 0 := by
  rw [vfB_fst_one]; nlinarith

/-- The second component of `vfB w α β` equals `regZ w α`. -/
theorem vfB_snd (w α β : ℝ) (p : ℝ × ℝ) : (vfB w α β p).2 = regZ w α p := by
  rw [vfB_def]

private lemma vfB_fst_eq_mul (w α β : ℝ) (p : ℝ × ℝ) :
    (vfB w α β p).1 = p.1 * (-β * p.2 + (1 - p.1) * (3 * w * (1 - p.2) + α * p.2)) := by
  simp only [vfB_apply]; ring

private lemma hasDerivWithinAt_fst_vfB {w α β : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (vfB w α β) univ p₀ T x) {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ (x r).1) ((vfB w α β (x s)).1) (Icc 0 T) s := by
  have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
    (hx.hasDerivWithinAt hs)
  simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using hd

private lemma hasDerivWithinAt_snd_vfB {w α β : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (vfB w α β) univ p₀ T x) {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ (x r).2) (regZ w α (x s)) (Icc 0 T) s := by
  have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
    (hx.hasDerivWithinAt hs)
  simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', vfB_snd] using hd

private lemma vfB_x_nonneg_of_nonneg {w α β : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (vfB w α β) univ p₀ T x) (hx₀ : 0 ≤ (x 0).1) :
    ∀ t ∈ Icc 0 T, 0 ≤ (x t).1 := by
  have hx_cont := hx.continuousOn
  have hx1_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hx_cont
  have hx2_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hx_cont
  exact nonneg_of_hasDerivWithinAt_mul_factor
    (g := fun s ↦ -β * (x s).2 + (1 - (x s).1) * (3 * w * (1 - (x s).2) + α * (x s).2))
    (by fun_prop)
    (fun s hs ↦ (hasDerivWithinAt_fst_vfB hx hs).congr_deriv (by
      rw [vfB_fst_eq_mul, mul_comm]))
    hx₀

/-- The boundary lines `x = 0`, `z = 0`, and `z = 1` are positively invariant manifolds of
`vfB w α β`. -/
theorem isPositivelyInvariant_vfB_boundaries (w α β : ℝ) :
    ODE.IsPositivelyInvariant (vfB w α β) {p : ℝ × ℝ | p.1 = 0} ∧
    ODE.IsPositivelyInvariant (vfB w α β) {p : ℝ × ℝ | p.2 = 0} ∧
    ODE.IsPositivelyInvariant (vfB w α β) {p : ℝ × ℝ | p.2 = 1} := by
  refine ⟨fun x hx hx₀ t ht ↦ ?_, fun x hx hx₀ t ht ↦ ?_, fun x hx hx₀ t ht ↦ ?_⟩
  · have hloc := hx.restrict_Icc ht
    have hge := vfB_x_nonneg_of_nonneg hloc (le_of_eq hx₀.symm) t ⟨ht, le_rfl⟩
    have hx_cont := hloc.continuousOn
    have hx1_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 t) :=
      continuous_fst.comp_continuousOn hx_cont
    have hx2_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 t) :=
      continuous_snd.comp_continuousOn hx_cont
    have hle := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ -(x s).1)
      (g := fun s ↦ -β * (x s).2 + (1 - (x s).1) * (3 * w * (1 - (x s).2) + α * (x s).2))
      (by fun_prop)
      (fun s hs ↦ (hasDerivWithinAt_fst_vfB hloc hs).neg.congr_deriv (by
        rw [vfB_fst_eq_mul]; ring))
      (by simp [show (x 0).1 = 0 from hx₀]) t ⟨ht, le_rfl⟩
    change (x t).1 = 0; linarith
  · have hloc := hx.restrict_Icc ht
    have hz := z_mem_Icc_of_regZ (f := vfB w α β) (vfB_snd w α β) hloc
      ⟨le_of_eq hx₀.symm, by linarith [show (x 0).2 = 0 from hx₀]⟩ t ⟨ht, le_rfl⟩
    have hx_cont := hloc.continuousOn
    have hx1_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 t) :=
      continuous_fst.comp_continuousOn hx_cont
    have hx2_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 t) :=
      continuous_snd.comp_continuousOn hx_cont
    have hle := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ -(x s).2)
      (g := fun s ↦ (3 / 2) * (1 - (x s).2) *
        ((1 + w * (1 - (x s).1)) * (1 - (x s).2) - α * (x s).1 * (x s).2 / 3))
      (by fun_prop)
      (fun s hs ↦ (hasDerivWithinAt_snd_vfB hloc hs).neg.congr_deriv (by
        simp only [regZ_apply]; ring))
      (by simp [show (x 0).2 = 0 from hx₀]) t ⟨ht, le_rfl⟩
    change (x t).2 = 0; linarith [hz.1]
  · have hloc := hx.restrict_Icc ht
    have hz := z_mem_Icc_of_regZ (f := vfB w α β) (vfB_snd w α β) hloc
      ⟨by linarith [show (x 0).2 = 1 from hx₀], le_of_eq hx₀⟩ t ⟨ht, le_rfl⟩
    have hx_cont := hloc.continuousOn
    have hx1_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 t) :=
      continuous_fst.comp_continuousOn hx_cont
    have hx2_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 t) :=
      continuous_snd.comp_continuousOn hx_cont
    have hle := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ (x s).2 - 1)
      (g := fun s ↦ -((3 / 2) * (x s).2 *
        ((1 + w * (1 - (x s).1)) * (1 - (x s).2) - α * (x s).1 * (x s).2 / 3)))
      (by fun_prop)
      (fun s hs ↦ ((hasDerivWithinAt_snd_vfB hloc hs).sub_const (1 : ℝ)).congr_deriv (by
        simp only [regZ_apply]; ring))
      (by simp [show (x 0).2 = 1 from hx₀]) t ⟨ht, le_rfl⟩
    change (x t).2 = 1; linarith [hz.2]

/-- Any local forward ODE solution of `vfB w α β` starting in `physicalDomain` remains in
`physicalDomain` on `[0, T]` whenever `0 ≤ β`. -/
theorem vfB_mem_physicalDomain_of_local {w α β : ℝ} (hβ : 0 ≤ β) {T : ℝ}
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ physicalDomain) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (vfB w α β) univ p₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ physicalDomain := by
  have hx0_mem : x 0 ∈ physicalDomain := by rwa [hx.apply_zero]
  have hx0_in := mem_physicalDomain_iff.mp hx0_mem
  have hz := z_mem_Icc_of_regZ (f := vfB w α β) (vfB_snd w α β) hx hx0_in.2
  have hx_nn := vfB_x_nonneg_of_nonneg hx hx0_in.1.1
  have hx_le : ∀ t ∈ Icc 0 T, (x t).1 ≤ 1 := le_bound_of_hasDerivWithinAt_le_mul_sub
    (B := 1) (M := 2) (K := 2 * (3 * |w| + |α|)) (by norm_num)
    (continuous_fst.comp_continuousOn hx.continuousOn)
    (fun s hs ↦ by
      have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt_Ici hs)
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using hd)
    hx0_in.1.2
    (fun s hs hxs ↦ by
      have hzs := hz s (Ico_subset_Icc_self hs)
      have h1z : |1 - (x s).2| ≤ 1 := by rw [abs_of_nonneg (by linarith [hzs.2])]; linarith [hzs.1]
      have hz_abs : |(x s).2| ≤ 1 := by rw [abs_of_nonneg hzs.1]; exact hzs.2
      have hlin : -(3 * w * (1 - (x s).2) + α * (x s).2) ≤ 3 * |w| + |α| := by
        have h1 : -(w * (1 - (x s).2)) ≤ |w| * |1 - (x s).2| := by
          calc -(w * (1 - (x s).2)) ≤ |-(w * (1 - (x s).2))| := le_abs_self _
            _ = |w| * |1 - (x s).2| := by rw [abs_neg, abs_mul]
        have h2 : -(α * (x s).2) ≤ |α| * |(x s).2| := by
          calc -(α * (x s).2) ≤ |-(α * (x s).2)| := le_abs_self _
            _ = |α| * |(x s).2| := by rw [abs_neg, abs_mul]
        nlinarith [abs_nonneg w, abs_nonneg α]
      have hsub : 0 ≤ (x s).1 - 1 := by linarith [hxs.1]
      have hprod : (x s).1 * (-(3 * w * (1 - (x s).2) + α * (x s).2)) ≤
          2 * (3 * |w| + |α|) := by
        nlinarith [hxs.1, hxs.2, abs_nonneg w, abs_nonneg α]
      have hmain : (x s).1 * (1 - (x s).1) * (3 * w * (1 - (x s).2) + α * (x s).2) ≤
          2 * (3 * |w| + |α|) * ((x s).1 - 1) := by
        calc (x s).1 * (1 - (x s).1) * (3 * w * (1 - (x s).2) + α * (x s).2)
            = ((x s).1 * (-(3 * w * (1 - (x s).2) + α * (x s).2))) * ((x s).1 - 1) := by ring
          _ ≤ (2 * (3 * |w| + |α|)) * ((x s).1 - 1) :=
              mul_le_mul_of_nonneg_right hprod hsub
      have hb : -β * (x s).1 * (x s).2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (by linarith [hxs.1])) hzs.1
      rw [vfB_apply]; linarith)
  exact fun t ht ↦ mem_physicalDomain_iff.mpr ⟨⟨hx_nn t ht, hx_le t ht⟩, hz t ht⟩

/-- Whenever `β ≥ 0`, `physicalDomain` is positively invariant for `vfB w α β` and every initial
state in `physicalDomain` admits a unique global forward ODE solution inside `physicalDomain`. -/
theorem isGlobalForwardODESol_vfB {w α β : ℝ} (hβ : 0 ≤ β) :
    ODE.IsPositivelyInvariant (vfB w α β) physicalDomain ∧
      ∀ p₀ ∈ physicalDomain, ∃ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (vfB w α β) physicalDomain p₀ x ∧
        ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (vfB w α β) physicalDomain p₀ y →
          EqOn y x (Ici 0) :=
  isGlobalForwardODESol_of_physicalDomain_trap (locallyLipschitzOn_vfB w α β)
    fun _ _ _ hp₀ _ hx ↦ vfB_mem_physicalDomain_of_local hβ hp₀ hx

/-- Local exit from `physicalDomain` across `x = 1` when `β < 0` and `0 < z₀`. -/
theorem local_exit_vfB_of_neg {w α β z₀ : ℝ} (hβ : β < 0) (hz₀ : 0 < z₀) :
    ∃ T > 0, ∃ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (vfB w α β) univ (1, z₀) T x ∧ x T ∉ physicalDomain :=
  local_exit_of_fst_one_pos (contDiff_vfB w α β) rfl (by rw [vfB_fst_one]; nlinarith)

/-- For `α > 0` and `β < 0`, an explicit global logistic trajectory on `z = 1` starting at
`(1, 1) ∈ physicalDomain` exits `physicalDomain`, proving failure of positive invariance. -/
theorem not_isPositivelyInvariant_vfB_of_neg {w α β : ℝ} (hα : 0 < α) (hβ : β < 0) :
    ¬ ODE.IsPositivelyInvariant (vfB w α β) physicalDomain := by
  intro hinv
  let r : ℝ := α - β
  let K : ℝ := 1 - β / α
  have hr : 0 < r := by dsimp [r]; linarith
  have hK_gt : 1 < K := by
    have hdiv : β / α < 0 := div_neg_of_neg_of_pos hβ hα
    dsimp [K]; linarith
  have hK_ne : K ≠ 0 := by linarith
  let L : ℝ → ℝ := fun t ↦ K / (1 + (K - 1) * Real.exp (-r * t))
  have hL0 : L 0 = 1 := by simp [L, div_self hK_ne]
  have hD_pos : ∀ t : ℝ, 0 < 1 + (K - 1) * Real.exp (-r * t) := fun t ↦
    add_pos zero_lt_one (mul_pos (sub_pos.mpr hK_gt) (Real.exp_pos _))
  have hL_sol : ODE.IsGlobalForwardODESol (vfB w α β) univ (L 0, 1) (fun t ↦ (L t, 1)) := by
    rw [ODE.isGlobalForwardODESol_iff]
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    have hD_deriv : HasDerivAt (fun s ↦ 1 + (K - 1) * Real.exp (-r * s))
        ((K - 1) * (Real.exp (-r * t) * (-r))) t := by
      have he := ((hasDerivAt_id t).const_mul (-r)).exp
      simpa using (he.const_mul (K - 1)).const_add (1 : ℝ)
    have hL_deriv : HasDerivAt L ((vfB w α β (L t, 1)).1) t := by
      refine ((hasDerivAt_const t K).div hD_deriv (hD_pos t).ne').congr_deriv ?_
      have hDt : 1 + (K - 1) * Real.exp (-r * t) ≠ 0 := (hD_pos t).ne'
      simp only [vfB_apply, sub_self, mul_zero, zero_add, mul_one]
      dsimp [L]
      field_simp [hDt]
      dsimp [K, r]
      field_simp [hα.ne']
      ring
    exact ((hL_deriv.prodMk (hasDerivAt_const t (1 : ℝ))).hasDerivWithinAt
      (s := Ici 0)).congr_deriv (Prod.ext rfl (vfB_snd_one w α β (L t)).symm)
  have hmem := hinv (fun t ↦ (L t, 1)) hL_sol
    (by rw [hL0]; exact mem_physicalDomain_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩)
    1 zero_le_one
  have hexp_lt : Real.exp (-r * 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hD_lt : 1 + (K - 1) * Real.exp (-r * 1) < K := by
    have : (K - 1) * Real.exp (-r * 1) < K - 1 := by nlinarith
    linarith
  have hL1_gt : 1 < L 1 := (one_lt_div (hD_pos 1)).mpr hD_lt
  linarith [(mem_physicalDomain_iff.mp hmem).1.2]

/-! ### 3. Complete Equilibrium Classification -/

/-- Exact equilibrium classification of `vfB w α β` on `physicalDomain` for `0 < α`, `0 < β`,
and `0 ≤ w`. -/
theorem vfB_eq_zero_iff_mem_physicalDomain {w α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 ≤ w)
    {p : ℝ × ℝ} (hp : p ∈ physicalDomain) :
    vfB w α β p = 0 ↔
      p = ptB0 ∨ p = ptB1 ∨ p = ptB2 ∨
      (β ≤ α ∧ p = ptB3 α β) ∨
      (β < α ∧ p = ptB4 w α β) ∨
      (w = 0 ∧ p.2 = 0) := by
  have hp_in := mem_physicalDomain_iff.mp hp
  constructor
  · intro hvf
    have h1 : -β * p.1 * p.2 + p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2) = 0 := by
      have := congrArg Prod.fst hvf; simpa [vfB_apply] using this
    have h2 : (3 / 2) * p.2 * (1 - p.2) *
        ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) = 0 := by
      have := congrArg Prod.snd hvf; simpa [vfB_apply] using this
    by_cases hp2_0 : p.2 = 0
    · rw [hp2_0] at h1
      rcases eq_or_lt_of_le hw with rfl | hw_pos
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hp2_0⟩))))
      · have h1' : (3 * w) * (p.1 * (1 - p.1)) = 0 := by linear_combination h1
        have hx01 : p.1 * (1 - p.1) = 0 := (mul_eq_zero.mp h1').resolve_left (by positivity)
        rcases mul_eq_zero.mp hx01 with hx0 | hx1
        · exact Or.inl (Prod.ext hx0 hp2_0)
        · exact Or.inr (Or.inr (Or.inl (by rw [ptB2_apply]; exact Prod.ext (by linarith) hp2_0)))
    · by_cases hp2_1 : p.2 = 1
      · rw [hp2_1] at h1
        have h1' : p.1 * (α - β - α * p.1) = 0 := by linarith
        rcases mul_eq_zero.mp h1' with hx0 | hlin
        · exact Or.inr (Or.inl (Prod.ext hx0 hp2_1))
        · have hx_eq : p.1 = 1 - β / α := by field_simp [hα.ne']; linarith
          have hβα : β ≤ α := by
            have : 0 ≤ α - β := by nlinarith [hp_in.1.1]
            linarith
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hβα, Prod.ext hx_eq hp2_1⟩)))
      · have hz_pos : 0 < p.2 := lt_of_le_of_ne hp_in.2.1 (Ne.symm hp2_0)
        have hz_lt1 : p.2 < 1 := lt_of_le_of_ne hp_in.2.2 hp2_1
        have hpre : (3 / 2) * p.2 * (1 - p.2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hp2_0) (sub_ne_zero.mpr (Ne.symm hp2_1))
        have hreg : (1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3 = 0 :=
          (mul_eq_zero.mp h2).resolve_left hpre
        have hreg' : α * p.1 * p.2 = 3 * (1 + w * (1 - p.1)) * (1 - p.2) := by linarith
        have hpos_rhs : 0 < 3 * (1 + w * (1 - p.1)) * (1 - p.2) := by
          have h1w : 0 < 1 + w * (1 - p.1) := by nlinarith [hp_in.1.2]
          nlinarith
        have hx_pos : 0 < p.1 := by
          by_contra hx_le; push Not at hx_le
          have : α * p.1 * p.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hα.le hx_le) hz_pos.le
          linarith
        have hbal : β * p.1 * p.2 = 3 * (1 + w) * (1 - p.1) * (1 - p.2) := by
          linear_combination -h1 + (1 - p.1) * hreg'
        have hsub : (α - β) * p.1 * p.2 = 3 * (1 - p.2) * p.1 := by
          linear_combination hreg' - hbal
        have hz_rel : (α - β) * p.2 = 3 * (1 - p.2) := by
          have hfac : ((α - β) * p.2 - 3 * (1 - p.2)) * p.1 = 0 := by linear_combination hsub
          have h0 := (mul_eq_zero.mp hfac).resolve_right hx_pos.ne'
          linarith
        have hαβ : β < α := by
          have : 0 < (α - β) * p.2 := by linarith
          by_contra hle; push Not at hle
          have : (α - β) * p.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hz_pos.le
          linarith
        have hden_z : 3 + α - β ≠ 0 := by linarith
        have hz_eq : p.2 = 3 / (3 + α - β) := by field_simp [hden_z]; linarith
        have h1z_eq : 1 - p.2 = (α - β) / (3 + α - β) := by rw [hz_eq]; field_simp [hden_z]; ring
        have hx_rel : β * p.1 = (1 + w) * (α - β) * (1 - p.1) := by
          rw [h1z_eq, hz_eq] at hbal
          have h3S : 3 / (3 + α - β) ≠ 0 := div_ne_zero (by norm_num) hden_z
          have heq : (β * p.1 - (1 + w) * (α - β) * (1 - p.1)) * (3 / (3 + α - β)) = 0 := by
            linear_combination hbal
          exact (mul_eq_zero.mp heq).resolve_right h3S |> fun h ↦ by linarith
        have hden_x : (1 + w) * (α - β) + β ≠ 0 := by nlinarith
        have hx_eq : p.1 = (1 + w) * (α - β) / ((1 + w) * (α - β) + β) := by
          field_simp [hden_x]; linarith
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hαβ, Prod.ext hx_eq hz_eq⟩))))
  · rintro (rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨hαβ, rfl⟩ | ⟨rfl, hp2⟩)
    · simp [vfB_apply, ptB0_apply]
    · simp [vfB_apply, ptB1_apply]
    · simp [vfB_apply, ptB2_apply]
    · ext
      · simp only [vfB_apply, ptB3_apply, Prod.fst_zero]; field_simp [hα.ne']; ring
      · simp only [vfB_apply, ptB3_apply, Prod.snd_zero]; ring
    · have hden_x : (1 + w) * (α - β) + β ≠ 0 := by nlinarith
      have hden_z : 3 + α - β ≠ 0 := by linarith
      ext <;> simp only [vfB_apply, ptB4_apply, Prod.fst_zero, Prod.snd_zero] <;>
        field_simp [hden_x, hden_z] <;> ring
    · ext <;> simp [vfB_apply, hp2]

/-- Whenever `0 ≤ w` and `β ≤ 0 ∨ α ≤ β`, `vfB w α β` admits no interior scaling equilibrium
in `(0, 1) × (0, 1)`. -/
theorem no_scaling_equilibrium_vfB_of_nonpos_or_alpha_le_beta {w α β : ℝ}
    (hw : 0 ≤ w) (hcond : β ≤ 0 ∨ α ≤ β) :
    ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, vfB w α β p ≠ 0 := by
  intro p hp hvf
  have hx : p.1 ∈ Ioo (0 : ℝ) 1 := hp.1
  have hz : p.2 ∈ Ioo (0 : ℝ) 1 := hp.2
  have h1 : -β * p.1 * p.2 + p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2) = 0 := by
    have := congrArg Prod.fst hvf; simpa [vfB_apply] using this
  have h2 : (3 / 2) * p.2 * (1 - p.2) *
      ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) = 0 := by
    have := congrArg Prod.snd hvf; simpa [vfB_apply] using this
  have hpre : (3 / 2) * p.2 * (1 - p.2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hz.1.ne') (sub_ne_zero.mpr hz.2.ne')
  have hreg : α * p.1 * p.2 = 3 * (1 + w * (1 - p.1)) * (1 - p.2) := by
    have := (mul_eq_zero.mp h2).resolve_left hpre; linarith
  have hbal : β * p.1 * p.2 = 3 * (1 + w) * (1 - p.1) * (1 - p.2) := by
    linear_combination -h1 + (1 - p.1) * hreg
  rcases hcond with hβ | hαβ
  · have hpos : 0 < 3 * (1 + w) * (1 - p.1) * (1 - p.2) :=
      mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (sub_pos.mpr hx.2))
        (sub_pos.mpr hz.2)
    have hnonpos : β * p.1 * p.2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hβ hx.1.le) hz.1.le
    linarith
  · have hsub : (α - β) * p.1 * p.2 = 3 * (1 - p.2) * p.1 := by
      linear_combination hreg - hbal
    have hz_rel : (α - β) * p.2 = 3 * (1 - p.2) := by
      have := mul_eq_zero.mp (show ((α - β) * p.2 - 3 * (1 - p.2)) * p.1 = 0 by
        linear_combination hsub)
      linarith [this.resolve_right hx.1.ne']
    have hpos : 0 < 3 * (1 - p.2) := mul_pos (by norm_num) (sub_pos.mpr hz.2)
    have hnonpos : (α - β) * p.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hz.1.le
    linarith

/-! ### 4. Jacobian Matrix `jacB` and Fréchet Derivative -/

/-- Exact `2 × 2` Jacobian matrix of `vfB w α β` at `p : ℝ × ℝ`. -/
noncomputable def jacB (w α β : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2
    (-β * p.2 + (1 - 2 * p.1) * (3 * w * (1 - p.2) + α * p.2))
    (-β * p.1 + p.1 * (1 - p.1) * (α - 3 * w))
    ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
    ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
      p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3)))

/-- Definitional equality for `jacB`. -/
theorem jacB_def (w α β : ℝ) (p : ℝ × ℝ) :
    jacB w α β p =
      mat2
        (-β * p.2 + (1 - 2 * p.1) * (3 * w * (1 - p.2) + α * p.2))
        (-β * p.1 + p.1 * (1 - p.1) * (α - 3 * w))
        ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) := by
  rfl

/-- Evaluation lemma for `jacB`. -/
@[simp, grind =] theorem jacB_apply (w α β : ℝ) (p : ℝ × ℝ) :
    jacB w α β p =
      mat2
        (-β * p.2 + (1 - 2 * p.1) * (3 * w * (1 - p.2) + α * p.2))
        (-β * p.1 + p.1 * (1 - p.1) * (α - 3 * w))
        ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) := by
  rfl

/-- `vfB w α β` has Fréchet derivative `ODE.prodMatrixCLM (jacB w α β p)` at every point `p`. -/
theorem hasFDerivAt_vfB (w α β : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (vfB w α β) (ODE.prodMatrixCLM (jacB w α β p)) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hz : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hf1 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ -β * q.1 * q.2 + q.1 * (1 - q.1) * (3 * w * (1 - q.2) + α * q.2))
      ((-β * p.2 + (1 - 2 * p.1) * (3 * w * (1 - p.2) + α * p.2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-β * p.1 + p.1 * (1 - p.1) * (α - 3 * w)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hA := (hx.const_mul (-β)).mul hz
    have hB1 := hx.mul ((hasFDerivAt_const (1 : ℝ) p).sub hx)
    have hB2 := (((hasFDerivAt_const (1 : ℝ) p).sub hz).const_mul (3 * w)).add (hz.const_mul α)
    convert hA.add (hB1.mul hB2) using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp; ring
  have hvf : vfB w α β = fun q : ℝ × ℝ ↦
      (-β * q.1 * q.2 + q.1 * (1 - q.1) * (3 * w * (1 - q.2) + α * q.2), regZ w α q) := by
    ext q <;> simp [vfB_apply, regZ_apply]
  rw [hvf, jacB_apply]
  exact hasFDerivAt_prod_of_clm hf1 (hasFDerivAt_regZ w α p)

end Papers.arxiv_2604_21770
