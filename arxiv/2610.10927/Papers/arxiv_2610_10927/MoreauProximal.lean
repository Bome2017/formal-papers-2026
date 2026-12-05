module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abbas Khademi, Felipe Lara, "Weakly
   Quasar-Convex Optimization", arXiv:2610.10927, https://arxiv.org/abs/2610.10927v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abbas Khademi and Felipe Lara,
"Weakly Quasar-Convex Optimization", arXiv:2610.10927 (v1),
https://arxiv.org/abs/2610.10927v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_10927/README.md.
-/

public import Papers.arxiv_2610_10927.Defs

/-!
# Moreau Envelope Preservation and Proximity Operator Properties for Weakly Quasar-Convex Functions

Structural properties of the Moreau envelope and the constrained/unconstrained proximity operator
for extended-real weakly quasar-convex functionals in real normed and inner product spaces.

## Main declarations

- `NonsmoothOptimization.moreauEnvelopeEReal_ne_top`,
  `NonsmoothOptimization.moreauEnvelopeEReal_ne_bot`,
  `NonsmoothOptimization.coe_moreauEnvelopeReal`,
  `NonsmoothOptimization.isProper_moreauEnvelopeEReal`,
  `NonsmoothOptimization.moreauEnvelopeEReal_eq_at_argmin`,
  `NonsmoothOptimization.moreauEnvelopeReal_eq_at_argmin`,
  `NonsmoothOptimization.argminUniv_moreauEnvelopeEReal_eq`,
  `NonsmoothOptimization.argminUniv_moreauEnvelopeReal_eq`: finiteness, value agreement at global
  minimizers, and global argmin preservation for the Moreau envelope.
- `NonsmoothOptimization.moreauWeakModulus`, `NonsmoothOptimization.moreauWeakModulus_def`,
  `NonsmoothOptimization.moreauWeakModulus_nonneg`, `NonsmoothOptimization.moreauStepCond_iff`,
  `NonsmoothOptimization.moreauStepCond_pos_iff`,
  `NonsmoothOptimization.inv_le_two_sub_div_mul`,
  `NonsmoothOptimization.moreauWeakModulus_le_div_one_sub`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex.moreauEnvelopeReal`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex.moreauEnvelopeEReal`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex.moreauEnvelopeReal_of_stepCond`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex.moreauEnvelopeEReal_of_stepCond`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex.moreauEnvelopeReal_div_one_sub`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex.moreauEnvelopeEReal_div_one_sub`:
  preservation of weak quasar-convexity under the Moreau envelope and step-size modulus bounds.
- `NonsmoothOptimization.proximalObjective`, `NonsmoothOptimization.proximalObjective_def`,
  `NonsmoothOptimization.proximalObjective_apply`,
  `NonsmoothOptimization.proximalObjective_ge_at_argmin`,
  `NonsmoothOptimization.liminf_proximalObjective_div_norm_sq_ge`,
  `NonsmoothOptimization.lowerSemicontinuous_proximalObjective`,
  `NonsmoothOptimization.nonempty_proximalSetOn`, `NonsmoothOptimization.isCompact_proximalSetOn`,
  `NonsmoothOptimization.nonempty_and_isCompact_proximalSetOn`,
  `NonsmoothOptimization.nonempty_and_isCompact_proximalSet`,
  `NonsmoothOptimization.nonempty_and_isCompact_proximalSetOn_of_wqc`,
  `NonsmoothOptimization.nonempty_and_isCompact_proximalSet_of_wqc`:
  quadratic supercoercivity and nonemptiness/compactness of proximal sets.
- `NonsmoothOptimization.apply_ne_top_of_mem_proximalSetOn`,
  `NonsmoothOptimization.mem_inter_effectiveDom_of_mem_proximalSetOn`,
  `NonsmoothOptimization.mem_effectiveDom_of_mem_proximalSet`,
  `NonsmoothOptimization.prox_descent_ereal`, `NonsmoothOptimization.apply_le_of_mem_proximalSetOn`,
  `NonsmoothOptimization.prox_descent_toReal`,
  `NonsmoothOptimization.sub_le_inner_add_sq_of_mem_proximalSetOn_general`,
  `NonsmoothOptimization.sub_le_inner_add_sq_of_mem_proximalSet`,
  `NonsmoothOptimization.IsWeaklyQuasarConvexOn.sub_le_inner_add_sq_of_mem_proximalSetOn`,
  `NonsmoothOptimization.ppm_constrained_prox_char`,
  `NonsmoothOptimization.norm_sub_le_div_sqrt_of_mem_proximalSetOn`,
  `NonsmoothOptimization.norm_sub_le_div_sqrt_of_mem_proximalSet`:
  proximal characterization, sufficient decrease, and radial contraction bounds.

## Source correspondence

Read against `arXiv:2610.10927v1`:
- `\label{lem:moreau-argmin}` (lines 877–879): `NonsmoothOptimization.moreauEnvelopeEReal_ne_bot`,
  `NonsmoothOptimization.moreauEnvelopeEReal_ne_top`,
  `NonsmoothOptimization.coe_moreauEnvelopeReal`,
  `NonsmoothOptimization.moreauEnvelopeEReal_eq_at_argmin`,
  `NonsmoothOptimization.moreauEnvelopeReal_eq_at_argmin`,
  `NonsmoothOptimization.argminUniv_moreauEnvelopeEReal_eq`,
  `NonsmoothOptimization.argminUniv_moreauEnvelopeReal_eq`
- `\label{prop:moreau-structural}` (lines 888–973): `NonsmoothOptimization.moreauWeakModulus`,
  `NonsmoothOptimization.moreauStepCond_iff`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex.moreauEnvelopeReal`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex.moreauEnvelopeEReal`
- `\label{rem:beta-range}` (lines 976–988): `NonsmoothOptimization.inv_le_two_sub_div_mul`,
  `NonsmoothOptimization.moreauWeakModulus_le_div_one_sub`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex.moreauEnvelopeReal_div_one_sub`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex.moreauEnvelopeEReal_div_one_sub`
- `\label{coercivity:2}` (lines 1002–1016): `NonsmoothOptimization.proximalObjective`,
  `NonsmoothOptimization.proximalObjective_ge_at_argmin`,
  `NonsmoothOptimization.liminf_proximalObjective_div_norm_sq_ge`
- `\label{prox:nonempty}` (lines 1030–1040): `NonsmoothOptimization.nonempty_proximalSetOn`,
  `NonsmoothOptimization.isCompact_proximalSetOn`,
  `NonsmoothOptimization.nonempty_and_isCompact_proximalSetOn`,
  `NonsmoothOptimization.nonempty_and_isCompact_proximalSetOn_of_wqc`
- `\label{prop:quasar-prox-char}` (lines 1048–1086):
  `NonsmoothOptimization.sub_le_inner_add_sq_of_mem_proximalSetOn_general`
- `\label{prop:quasar-prox-descent}` (lines 1095–1125):
  `NonsmoothOptimization.prox_descent_ereal`, `NonsmoothOptimization.prox_descent_toReal`,
  `NonsmoothOptimization.norm_sub_le_div_sqrt_of_mem_proximalSetOn`,
  `NonsmoothOptimization.norm_sub_le_div_sqrt_of_mem_proximalSet`
- `\label{Prop: 1}` (lines 1195–1204): `NonsmoothOptimization.ppm_constrained_prox_char`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### Moreau Envelope Finiteness and Argmin Preservation -/

section MoreauArgmin
variable {E : Type*} [NormedAddCommGroup E]

/-- Upper bound on the extended-real Moreau envelope at `x` evaluated at any trial point `y`. -/
theorem moreauEnvelopeEReal_le (β : ℝ) (h : E → EReal) (x y : E) :
    moreauEnvelopeEReal β h x ≤ h y + ((‖x - y‖ ^ 2 / (2 * β) : ℝ) : EReal) := by
  rw [moreauEnvelopeEReal_def]
  exact iInf_le (fun z ↦ h z + ((‖x - z‖ ^ 2 / (2 * β) : ℝ) : EReal)) y

/-- The extended-real Moreau envelope is everywhere bounded above by `h`. -/
theorem moreauEnvelopeEReal_le_self (β : ℝ) (h : E → EReal) (x : E) :
    moreauEnvelopeEReal β h x ≤ h x := by
  simpa using moreauEnvelopeEReal_le β h x x

/-- Lower bound characterization for the extended-real Moreau envelope. -/
theorem le_moreauEnvelopeEReal_iff {β : ℝ} {h : E → EReal} {x : E} {c : EReal} :
    c ≤ moreauEnvelopeEReal β h x ↔
      ∀ y : E, c ≤ h y + ((‖x - y‖ ^ 2 / (2 * β) : ℝ) : EReal) := by
  rw [moreauEnvelopeEReal_def, le_iInf_iff]

/-- The extended-real Moreau envelope of a proper functional never attains `⊤`. -/
theorem moreauEnvelopeEReal_ne_top {h : E → EReal} (hp : TauCeti.IsProper h) (β : ℝ) (x : E) :
    moreauEnvelopeEReal β h x ≠ ⊤ := by
  obtain ⟨y₀, hy₀⟩ := hp.exists_ne_top
  exact ne_top_of_le_ne_top (EReal.add_ne_top hy₀ (EReal.coe_ne_top _))
    (moreauEnvelopeEReal_le β h x y₀)

private theorem le_moreauEnvelopeEReal_at_argmin {h : E → EReal} {xBar : E}
    (hxBar : xBar ∈ argminUniv h) {β : ℝ} (hβ : 0 < β) (x : E) :
    h xBar ≤ moreauEnvelopeEReal β h x := by
  refine le_moreauEnvelopeEReal_iff.2 fun y ↦ ?_
  have hpen : (0 : EReal) ≤ ((‖x - y‖ ^ 2 / (2 * β) : ℝ) : EReal) :=
    EReal.coe_nonneg.2 (by positivity)
  simpa using add_le_add ((mem_argminUniv_iff.1 hxBar) y) hpen

/-- The extended-real Moreau envelope of a proper functional with a global minimizer never attains
`⊥` when `0 < β`. -/
theorem moreauEnvelopeEReal_ne_bot {h : E → EReal} (hp : TauCeti.IsProper h) {xBar : E}
    (hxBar : xBar ∈ argminUniv h) {β : ℝ} (hβ : 0 < β) (x : E) :
    moreauEnvelopeEReal β h x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (hp.ne_bot xBar) (le_moreauEnvelopeEReal_at_argmin hxBar hβ x)

/-- Coercing the real Moreau envelope back to `EReal` recovers `moreauEnvelopeEReal` when `h` is
proper with a global minimizer and `0 < β`. -/
theorem coe_moreauEnvelopeReal {h : E → EReal} (hp : TauCeti.IsProper h) {xBar : E}
    (hxBar : xBar ∈ argminUniv h) {β : ℝ} (hβ : 0 < β) (x : E) :
    (moreauEnvelopeReal β h x : EReal) = moreauEnvelopeEReal β h x := by
  rw [moreauEnvelopeReal_def]
  exact EReal.coe_toReal (moreauEnvelopeEReal_ne_top hp β x)
    (moreauEnvelopeEReal_ne_bot hp hxBar hβ x)

/-- The extended-real Moreau envelope of a proper functional with a global minimizer is proper for
every `0 < β`. -/
theorem isProper_moreauEnvelopeEReal {h : E → EReal} (hp : TauCeti.IsProper h) {xBar : E}
    (hxBar : xBar ∈ argminUniv h) {β : ℝ} (hβ : 0 < β) :
    TauCeti.IsProper (moreauEnvelopeEReal β h) :=
  TauCeti.isProper_iff.2 ⟨fun x ↦ moreauEnvelopeEReal_ne_bot hp hxBar hβ x,
    ⟨xBar, moreauEnvelopeEReal_ne_top hp β xBar⟩⟩

/-- At any global minimizer `xBar`, `moreauEnvelopeEReal β h xBar = h xBar` for `0 < β`. -/
theorem moreauEnvelopeEReal_eq_at_argmin {h : E → EReal} {xBar : E}
    (hxBar : xBar ∈ argminUniv h) {β : ℝ} (hβ : 0 < β) :
    moreauEnvelopeEReal β h xBar = h xBar :=
  le_antisymm (moreauEnvelopeEReal_le_self β h xBar)
    (le_moreauEnvelopeEReal_at_argmin hxBar hβ xBar)

/-- At any global minimizer `xBar`, `moreauEnvelopeReal β h xBar = (h xBar).toReal` for `0 < β`. -/
theorem moreauEnvelopeReal_eq_at_argmin {h : E → EReal} {xBar : E}
    (hxBar : xBar ∈ argminUniv h) {β : ℝ} (hβ : 0 < β) :
    moreauEnvelopeReal β h xBar = (h xBar).toReal := by
  rw [moreauEnvelopeReal_def, moreauEnvelopeEReal_eq_at_argmin hxBar hβ]

/-- For a proper lower semicontinuous functional `h` with a global minimizer and `0 < β`, the
global minimizers of `moreauEnvelopeEReal β h` coincide with those of `h`. -/
theorem argminUniv_moreauEnvelopeEReal_eq {h : E → EReal} (hp : TauCeti.IsProper h)
    (hlsc : LowerSemicontinuous h) {xBar : E} (hxBar : xBar ∈ argminUniv h) {β : ℝ}
    (hβ : 0 < β) : argminUniv (moreauEnvelopeEReal β h) = argminUniv h := by
  have hxBar_bot : h xBar ≠ ⊥ := hp.ne_bot xBar
  have hxBar_top : h xBar ≠ ⊤ := apply_ne_top_of_mem_argminUniv hp hxBar
  ext x; rw [mem_argminUniv_iff, mem_argminUniv_iff]
  constructor
  · intro hx y
    refine le_trans ?_ ((mem_argminUniv_iff.1 hxBar) y)
    have hx_eq : moreauEnvelopeEReal β h x = h xBar :=
      le_antisymm ((hx xBar).trans_eq (moreauEnvelopeEReal_eq_at_argmin hxBar hβ))
        (le_moreauEnvelopeEReal_at_argmin hxBar hβ x)
    have hseq : ∀ k : ℕ, ∃ yk : E, h yk + ((‖x - yk‖ ^ 2 / (2 * β) : ℝ) : EReal) <
        (((h xBar).toReal + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := fun k ↦ by
      have hlt : moreauEnvelopeEReal β h x <
          (((h xBar).toReal + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
        conv_lhs => rw [hx_eq, ← EReal.coe_toReal hxBar_top hxBar_bot]
        rw [EReal.coe_lt_coe_iff]
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      rw [moreauEnvelopeEReal_def, iInf_lt_iff] at hlt; exact hlt
    choose yk hyk using hseq
    have hyk_top : ∀ k : ℕ, h (yk k) ≠ ⊤ := fun k htop ↦ by
      have hk := hyk k; rw [htop, EReal.top_add_coe] at hk; exact not_top_lt hk
    have hyk_real : ∀ k : ℕ, (h (yk k)).toReal + ‖x - yk k‖ ^ 2 / (2 * β) ≤
        (h xBar).toReal + 1 / ((k : ℝ) + 1) := fun k ↦ by
      have hk := (hyk k).le
      rwa [← EReal.coe_toReal (hyk_top k) (hp.ne_bot (yk k)), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hk
    have hnorm_sq_le : ∀ k : ℕ, ‖x - yk k‖ ^ 2 ≤ (2 * β) / ((k : ℝ) + 1) := fun k ↦ by
      have hmin : (h xBar).toReal ≤ (h (yk k)).toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hxBar_top hxBar_bot,
          EReal.coe_toReal (hyk_top k) (hp.ne_bot (yk k))]
        exact (mem_argminUniv_iff.1 hxBar) (yk k)
      have hdiv : ‖x - yk k‖ ^ 2 / (2 * β) ≤ 1 / ((k : ℝ) + 1) := by linarith [hyk_real k]
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hdiv
      linarith
    have hyk_tendsto : Tendsto yk atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun k : ℕ ↦ (2 * β) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 * β : ℝ))).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hsq_tendsto : Tendsto (fun k : ℕ ↦ ‖yk k - x‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ sq_nonneg _)
          (fun k ↦ by simpa [norm_sub_rev] using hnorm_sq_le k) hlim
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tendsto.sqrt
    by_contra! hgt
    obtain ⟨q, hxBar_lt_q, q_lt_hx⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
    have hxBar_lt_q' : (h xBar).toReal < q := by
      rwa [← EReal.coe_lt_coe_iff, EReal.coe_toReal hxBar_top hxBar_bot]
    have hev_lsc : ∀ᶠ k in atTop, (q : EReal) < h (yk k) :=
      hyk_tendsto.eventually ((hlsc.isOpen_preimage (q : EReal)).mem_nhds q_lt_hx)
    have hev_small : ∀ᶠ k : ℕ in atTop, (h xBar).toReal + 1 / ((k : ℝ) + 1) < q := by
      have ht : Tendsto (fun k : ℕ ↦ (h xBar).toReal + 1 / ((k : ℝ) + 1))
          atTop (𝓝 ((h xBar).toReal)) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact ht.eventually (eventually_lt_nhds hxBar_lt_q')
    obtain ⟨k, hkq, hksmall⟩ := (hev_lsc.and hev_small).exists
    rw [← EReal.coe_toReal (hyk_top k) (hp.ne_bot (yk k)), EReal.coe_lt_coe_iff] at hkq
    have hpen_nonneg : 0 ≤ ‖x - yk k‖ ^ 2 / (2 * β) := by positivity
    linarith [hyk_real k]
  · intro hx y
    have hx_eq : h x = h xBar := le_antisymm (hx xBar) ((mem_argminUniv_iff.1 hxBar) x)
    calc
      moreauEnvelopeEReal β h x ≤ h x := moreauEnvelopeEReal_le_self β h x
      _ = h xBar := hx_eq
      _ ≤ moreauEnvelopeEReal β h y := le_moreauEnvelopeEReal_at_argmin hxBar hβ y

/-- For a proper lower semicontinuous functional `h` with a global minimizer and `0 < β`, the
global minimizers of `moreauEnvelopeReal β h` coincide with those of `h`. -/
theorem argminUniv_moreauEnvelopeReal_eq {h : E → EReal} (hp : TauCeti.IsProper h)
    (hlsc : LowerSemicontinuous h) {xBar : E} (hxBar : xBar ∈ argminUniv h) {β : ℝ}
    (hβ : 0 < β) : argminUniv (moreauEnvelopeReal β h) = argminUniv h := by
  rw [← argminUniv_moreauEnvelopeEReal_eq hp hlsc hxBar hβ]
  ext x; rw [mem_argminUniv_iff, mem_argminUniv_iff]
  refine forall_congr' fun y ↦ ?_
  rw [← EReal.coe_le_coe_iff, coe_moreauEnvelopeReal hp hxBar hβ x,
    coe_moreauEnvelopeReal hp hxBar hβ y]

end MoreauArgmin

/-! ### Preservation of Weak Quasar-Convexity under the Moreau Envelope -/

section MoreauModulus

/-- Weak quasar-convexity modulus `(2 - γ) * ρ / ((2 - γ) - γ * ρ * β)` of the Moreau envelope
`h^β`. -/
noncomputable def moreauWeakModulus (ρ γ β : ℝ) : ℝ := (2 - γ) * ρ / ((2 - γ) - γ * ρ * β)

/-- Definitional unfolding of `moreauWeakModulus`. -/
theorem moreauWeakModulus_def (ρ γ β : ℝ) :
    moreauWeakModulus ρ γ β = (2 - γ) * ρ / ((2 - γ) - γ * ρ * β) := rfl

/-- Nonnegativity of `moreauWeakModulus ρ γ β` under `0 ≤ ρ`, `γ ∈ Set.Ioc 0 1`, and
`γ * ρ * β < 2 - γ`. -/
theorem moreauWeakModulus_nonneg {ρ γ β : ℝ} (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1)
    (hcond : γ * ρ * β < 2 - γ) : 0 ≤ moreauWeakModulus ρ γ β := by
  rw [moreauWeakModulus_def]
  exact div_nonneg (mul_nonneg (by linarith [hγ.2]) hρ) (sub_pos.2 hcond).le

/-- Equivalence between the extended-convention step-size condition
`ρ = 0 ∨ β < (2 - γ) / (ρ * γ)` and the polynomial inequality `γ * ρ * β < 2 - γ`, for `0 ≤ ρ`
and `γ ∈ Set.Ioc 0 1`. -/
theorem moreauStepCond_iff {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1) (β : ℝ) :
    (ρ = 0 ∨ β < (2 - γ) / (ρ * γ)) ↔ γ * ρ * β < 2 - γ := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp; linarith [hγ.2]
  · have hργ_pos : 0 < ρ * γ := mul_pos hρ_pos hγ.1
    rw [or_iff_right hρ_pos.ne', lt_div_iff₀ hργ_pos]
    constructor <;> intro h <;> linarith

/-- Positivity-guarded step-size equivalence `0 < β ∧ (ρ = 0 ∨ β < (2 - γ) / (ρ * γ))` iff
`0 < β ∧ γ * ρ * β < 2 - γ`. -/
theorem moreauStepCond_pos_iff {ρ γ β : ℝ} (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1) :
    (0 < β ∧ (ρ = 0 ∨ β < (2 - γ) / (ρ * γ))) ↔ 0 < β ∧ γ * ρ * β < 2 - γ :=
  and_congr_right fun _ ↦ moreauStepCond_iff hρ hγ β

/-- Step-size threshold comparison `1 / ρ ≤ (2 - γ) / (γ * ρ)` for `0 < ρ` and `γ ∈ Set.Ioc 0 1`,
with equality if and only if `γ = 1`. -/
theorem inv_le_two_sub_div_mul {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : γ ∈ Set.Ioc 0 1) :
    1 / ρ ≤ (2 - γ) / (γ * ρ) ∧ (1 / ρ = (2 - γ) / (γ * ρ) ↔ γ = 1) := by
  have hγρ_pos : 0 < γ * ρ := mul_pos hγ.1 hρ
  constructor
  · rw [div_le_div_iff₀ hρ hγρ_pos]; nlinarith [hγ.2]
  · rw [div_eq_div_iff hρ.ne' hγρ_pos.ne']
    constructor <;> intro h
    · nlinarith [hρ]
    · subst h; ring

/-- Under `0 ≤ ρ`, `γ ∈ Set.Ioc 0 1`, `0 < β`, and `ρ * β < 1`, the structural condition
`γ * ρ * β < 2 - γ` holds and `moreauWeakModulus ρ γ β ≤ ρ / (1 - ρ * β)`. -/
theorem moreauWeakModulus_le_div_one_sub {ρ γ β : ℝ} (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1)
    (hβ : 0 < β) (hρβ : ρ * β < 1) :
    γ * ρ * β < 2 - γ ∧ moreauWeakModulus ρ γ β ≤ ρ / (1 - ρ * β) := by
  have hcond : γ * ρ * β < 2 - γ := by
    have hle : γ * (ρ * β) ≤ 1 * (ρ * β) :=
      mul_le_mul_of_nonneg_right hγ.2 (mul_nonneg hρ hβ.le)
    linarith [hγ.2]
  refine ⟨hcond, ?_⟩
  rw [moreauWeakModulus_def, div_le_div_iff₀ (sub_pos.2 hcond) (sub_pos.2 hρβ)]
  have hdiff : ρ * ((2 - γ) - γ * ρ * β) - (2 - γ) * ρ * (1 - ρ * β) =
      ((2 - γ) - γ) * (ρ ^ 2 * β) := by ring
  have hnonneg : 0 ≤ ((2 - γ) - γ) * (ρ ^ 2 * β) :=
    mul_nonneg (by linarith [hγ.2]) (mul_nonneg (sq_nonneg ρ) hβ.le)
  linarith

end MoreauModulus

section MoreauPreservation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma moreau_quad_complete_square {c β : ℝ} (hβ : 0 < β) (hcb : c * β < 1) (u v : E) :
    c * ‖u + v‖ ^ 2 - (1 / β) * ‖u‖ ^ 2 ≤ (c / (1 - c * β)) * ‖v‖ ^ 2 := by
  set A : ℝ := 1 / β - c
  have h1cb_pos : 0 < 1 - c * β := sub_pos.2 hcb
  have hA_eq : A = (1 - c * β) / β := by simp only [A]; field_simp
  have hA_pos : 0 < A := by rw [hA_eq]; exact div_pos h1cb_pos hβ
  have hid : c * ‖u + v‖ ^ 2 - (1 / β) * ‖u‖ ^ 2 =
      -A * ‖u - (c / A) • v‖ ^ 2 + (c / (1 - c * β)) * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, hA_eq]
    have h1cb_ne : 1 - c * β ≠ 0 := h1cb_pos.ne'
    have hβ_ne : β ≠ 0 := hβ.ne'
    field_simp; ring
  have hdrop : 0 ≤ A * ‖u - (c / A) • v‖ ^ 2 := mul_nonneg hA_pos.le (sq_nonneg _)
  linarith

/-- **Moreau envelope preserves weak quasar-convexity (real-valued form).** If `h : E → EReal` is
proper, lower semicontinuous, and `(ρ, γ)`-weakly quasar-convex at `xBar`, with `0 < β` and
`γ * ρ * β < 2 - γ`, then `moreauEnvelopeReal β h` is `(moreauWeakModulus ρ γ β, γ)`-weakly
quasar-convex at `xBar`. -/
theorem IsERealWeaklyQuasarConvex.moreauEnvelopeReal {ρ γ β : ℝ} {h : E → EReal} {xBar : E}
    (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar) (hlsc : LowerSemicontinuous h)
    (hβ : 0 < β) (hcond : γ * ρ * β < 2 - γ) :
    IsWeaklyQuasarConvex (moreauWeakModulus ρ γ β) γ
      (NonsmoothOptimization.moreauEnvelopeReal β h) xBar := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨hρ, hγ, hp, hxBar, hfor⟩
  have hxBar_env : xBar ∈ argminUniv (NonsmoothOptimization.moreauEnvelopeReal β h) := by
    rwa [argminUniv_moreauEnvelopeReal_eq hp hlsc hxBar hβ]
  refine isWeaklyQuasarConvex_iff.2 ⟨moreauWeakModulus_nonneg hρ hγ hcond, hγ, hxBar_env, ?_⟩
  intro x lam hlam
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : NonsmoothOptimization.moreauEnvelopeEReal β h x <
      ((NonsmoothOptimization.moreauEnvelopeReal β h x + ε : ℝ) : EReal) := by
    rw [← coe_moreauEnvelopeReal hp hxBar hβ x, EReal.coe_lt_coe_iff]; linarith
  rw [moreauEnvelopeEReal_def, iInf_lt_iff] at hlt
  obtain ⟨yStar, hyStar⟩ := hlt
  have hyStar_top : h yStar ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_add_coe] at hyStar; exact not_top_lt hyStar
  have hyStar_real : (h yStar).toReal + ‖x - yStar‖ ^ 2 / (2 * β) ≤
      NonsmoothOptimization.moreauEnvelopeReal β h x + ε := by
    have hle := hyStar.le
    rwa [← EReal.coe_toReal hyStar_top (hp.ne_bot yStar), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
  obtain ⟨hyLam_dom, hyLam_le⟩ := hfor yStar (mem_effectiveDom_iff.2 hyStar_top) lam hlam
  set zLam : E := lam • xBar + (1 - lam) • x
  set yLam : E := lam • xBar + (1 - lam) • yStar
  have hnorm_diff : ‖zLam - yLam‖ ^ 2 = (1 - lam) ^ 2 * ‖x - yStar‖ ^ 2 := by
    have hdiff : zLam - yLam = (1 - lam) • (x - yStar) := by simp only [zLam, yLam]; module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hlam.2), mul_pow]
  have hzLam_le : NonsmoothOptimization.moreauEnvelopeReal β h zLam ≤
      (h yLam).toReal + ‖zLam - yLam‖ ^ 2 / (2 * β) := by
    have hle := moreauEnvelopeEReal_le β h zLam yLam
    rwa [← coe_moreauEnvelopeReal hp hxBar hβ zLam,
      ← EReal.coe_toReal (mem_effectiveDom_iff.1 hyLam_dom) (hp.ne_bot yLam),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have h1glam_nonneg : 0 ≤ 1 - γ * lam := by nlinarith [hγ.2, hlam.1, hlam.2]
  have hstep4 :
      NonsmoothOptimization.moreauEnvelopeReal β h zLam ≤
        γ * lam * NonsmoothOptimization.moreauEnvelopeReal β h xBar +
          (1 - γ * lam) * (NonsmoothOptimization.moreauEnvelopeReal β h x + ε) +
          (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖yStar - xBar‖ ^ 2 +
          (((1 - lam) ^ 2 - (1 - γ * lam)) / (2 * β)) * ‖x - yStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (show (h yStar).toReal ≤ NonsmoothOptimization.moreauEnvelopeReal β h x + ε -
          ‖x - yStar‖ ^ 2 / (2 * β) by linarith [hyStar_real]) h1glam_nonneg
    have h_sq1 : ‖zLam - yLam‖ ^ 2 / (2 * β) =
        ((1 - lam) ^ 2 / (2 * β)) * ‖x - yStar‖ ^ 2 := by rw [hnorm_diff]; ring
    have h_mul1 :
        (1 - γ * lam) * (NonsmoothOptimization.moreauEnvelopeReal β h x + ε -
            ‖x - yStar‖ ^ 2 / (2 * β)) =
          (1 - γ * lam) * (NonsmoothOptimization.moreauEnvelopeReal β h x + ε) -
            ((1 - γ * lam) / (2 * β)) * ‖x - yStar‖ ^ 2 := by ring
    have h_diff_coeff :
        ((1 - lam) ^ 2 / (2 * β)) * ‖x - yStar‖ ^ 2 -
            ((1 - γ * lam) / (2 * β)) * ‖x - yStar‖ ^ 2 =
          (((1 - lam) ^ 2 - (1 - γ * lam)) / (2 * β)) * ‖x - yStar‖ ^ 2 := by ring
    rw [moreauEnvelopeReal_eq_at_argmin hxBar hβ]
    linarith [hzLam_le, hyLam_le, hmul, h_sq1, h_mul1, h_diff_coeff]
  have h2γ_pos : 0 < 2 - γ := by linarith [hγ.2]
  set c : ℝ := γ * ρ / (2 - γ)
  have hcb : c * β < 1 := by simp only [c]; rwa [div_mul_eq_mul_div, div_lt_one h2γ_pos]
  have hcs := moreau_quad_complete_square hβ hcb (yStar - x) (x - xBar)
  rw [show (yStar - x) + (x - xBar) = yStar - xBar by abel, norm_sub_rev (yStar) x] at hcs
  have hquad_bound :
      (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖yStar - xBar‖ ^ 2 +
          (((1 - lam) ^ 2 - (1 - γ * lam)) / (2 * β)) * ‖x - yStar‖ ^ 2 ≤
        (lam * (2 - γ - lam) / 2) * (c / (1 - c * β)) * ‖x - xBar‖ ^ 2 := by
    have h2γ_ne : 2 - γ ≠ 0 := h2γ_pos.ne'
    have hβ_ne : β ≠ 0 := hβ.ne'
    have hcoef1 : (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) =
        (lam * (2 - γ - lam) / 2) * c := by simp only [c]; field_simp
    have hcoef2 : ((1 - lam) ^ 2 - (1 - γ * lam)) / (2 * β) =
        -(lam * (2 - γ - lam) / 2) * (1 / β) := by field_simp; ring
    have hfac_nonneg : 0 ≤ lam * (2 - γ - lam) / 2 :=
      div_nonneg (mul_nonneg hlam.1 (by linarith [hγ.2, hlam.2])) (by norm_num)
    rw [hcoef1, hcoef2]
    calc
      (lam * (2 - γ - lam) / 2) * c * ‖yStar - xBar‖ ^ 2 +
          -(lam * (2 - γ - lam) / 2) * (1 / β) * ‖x - yStar‖ ^ 2
          = (lam * (2 - γ - lam) / 2) * (c * ‖yStar - xBar‖ ^ 2 - (1 / β) * ‖x - yStar‖ ^ 2) :=
            by ring
      _ ≤ (lam * (2 - γ - lam) / 2) * ((c / (1 - c * β)) * ‖x - xBar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs hfac_nonneg
      _ = (lam * (2 - γ - lam) / 2) * (c / (1 - c * β)) * ‖x - xBar‖ ^ 2 := by ring
  have hmod_eq :
      (lam * (2 - γ - lam) / 2) * (c / (1 - c * β)) =
        (γ * moreauWeakModulus ρ γ β / 2) * lam * (1 - lam / (2 - γ)) := by
    have h2γ_ne : 2 - γ ≠ 0 := h2γ_pos.ne'
    have h1cb_ne : 1 - c * β ≠ 0 := (sub_pos.2 hcb).ne'
    have hdenom_ne : (2 - γ) - γ * ρ * β ≠ 0 := (sub_pos.2 hcond).ne'
    rw [moreauWeakModulus_def]; simp only [c]; field_simp
  rw [hmod_eq] at hquad_bound
  have h_eps : (1 - γ * lam) * ε ≤ ε := by
    nlinarith [mul_nonneg (mul_nonneg hγ.1.le hlam.1) hε.le]
  have h_dist_eps :
      (1 - γ * lam) * (NonsmoothOptimization.moreauEnvelopeReal β h x + ε) =
        (1 - γ * lam) * NonsmoothOptimization.moreauEnvelopeReal β h x +
          (1 - γ * lam) * ε := by ring
  linarith [hstep4, hquad_bound, h_eps, h_dist_eps]

/-- **Moreau envelope preserves weak quasar-convexity (extended-real form).** Under the same
hypotheses as `IsERealWeaklyQuasarConvex.moreauEnvelopeReal`, `moreauEnvelopeEReal β h` is
`(moreauWeakModulus ρ γ β, γ)`-weakly quasar-convex at `xBar`. -/
theorem IsERealWeaklyQuasarConvex.moreauEnvelopeEReal {ρ γ β : ℝ} {h : E → EReal} {xBar : E}
    (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar) (hlsc : LowerSemicontinuous h)
    (hβ : 0 < β) (hcond : γ * ρ * β < 2 - γ) :
    IsERealWeaklyQuasarConvex (moreauWeakModulus ρ γ β) γ
      (NonsmoothOptimization.moreauEnvelopeEReal β h) xBar := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨_, _, hp, hxBar, _⟩
  have hfun : NonsmoothOptimization.moreauEnvelopeEReal β h =
      fun x ↦ (NonsmoothOptimization.moreauEnvelopeReal β h x : EReal) :=
    funext fun x ↦ (coe_moreauEnvelopeReal hp hxBar hβ x).symm
  rw [hfun, isERealWeaklyQuasarConvex_coe_iff]
  exact hwqc.moreauEnvelopeReal hlsc hβ hcond

/-- Wrapper for `IsERealWeaklyQuasarConvex.moreauEnvelopeReal` taking the step-size bound in the
disjunctive form `ρ = 0 ∨ β < (2 - γ) / (ρ * γ)`. -/
theorem IsERealWeaklyQuasarConvex.moreauEnvelopeReal_of_stepCond {ρ γ β : ℝ} {h : E → EReal}
    {xBar : E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar) (hlsc : LowerSemicontinuous h)
    (hβ : 0 < β) (hcond : ρ = 0 ∨ β < (2 - γ) / (ρ * γ)) :
    IsWeaklyQuasarConvex (moreauWeakModulus ρ γ β) γ
      (NonsmoothOptimization.moreauEnvelopeReal β h) xBar := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨hρ, hγ, _⟩
  exact hwqc.moreauEnvelopeReal hlsc hβ ((moreauStepCond_iff hρ hγ β).1 hcond)

/-- Wrapper for `IsERealWeaklyQuasarConvex.moreauEnvelopeEReal` taking the step-size bound in the
disjunctive form `ρ = 0 ∨ β < (2 - γ) / (ρ * γ)`. -/
theorem IsERealWeaklyQuasarConvex.moreauEnvelopeEReal_of_stepCond {ρ γ β : ℝ} {h : E → EReal}
    {xBar : E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar) (hlsc : LowerSemicontinuous h)
    (hβ : 0 < β) (hcond : ρ = 0 ∨ β < (2 - γ) / (ρ * γ)) :
    IsERealWeaklyQuasarConvex (moreauWeakModulus ρ γ β) γ
      (NonsmoothOptimization.moreauEnvelopeEReal β h) xBar := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨hρ, hγ, _⟩
  exact hwqc.moreauEnvelopeEReal hlsc hβ ((moreauStepCond_iff hρ hγ β).1 hcond)

/-- Under the conservative step-size condition `ρ * β < 1` (`0 < β`), `moreauEnvelopeReal β h` is
`(ρ / (1 - ρ * β), γ)`-weakly quasar-convex at `xBar`. -/
theorem IsERealWeaklyQuasarConvex.moreauEnvelopeReal_div_one_sub {ρ γ β : ℝ} {h : E → EReal}
    {xBar : E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar) (hlsc : LowerSemicontinuous h)
    (hβ : 0 < β) (hρβ : ρ * β < 1) :
    IsWeaklyQuasarConvex (ρ / (1 - ρ * β)) γ
      (NonsmoothOptimization.moreauEnvelopeReal β h) xBar := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨hρ, hγ, _⟩
  have hpair := moreauWeakModulus_le_div_one_sub hρ hγ hβ hρβ
  exact (hwqc.moreauEnvelopeReal hlsc hβ hpair.1).mono_rho hpair.2

/-- Under the conservative step-size condition `ρ * β < 1` (`0 < β`), `moreauEnvelopeEReal β h` is
`(ρ / (1 - ρ * β), γ)`-weakly quasar-convex at `xBar`. -/
theorem IsERealWeaklyQuasarConvex.moreauEnvelopeEReal_div_one_sub {ρ γ β : ℝ} {h : E → EReal}
    {xBar : E} (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar) (hlsc : LowerSemicontinuous h)
    (hβ : 0 < β) (hρβ : ρ * β < 1) :
    IsERealWeaklyQuasarConvex (ρ / (1 - ρ * β)) γ
      (NonsmoothOptimization.moreauEnvelopeEReal β h) xBar := by
  rcases isERealWeaklyQuasarConvex_iff.1 hwqc with ⟨hρ, hγ, _⟩
  have hpair := moreauWeakModulus_le_div_one_sub hρ hγ hβ hρβ
  exact (hwqc.moreauEnvelopeEReal hlsc hβ hpair.1).mono_rho hpair.2

end MoreauPreservation

/-! ### Supercoercivity and Existence/Compactness of Proximal Sets -/

section Coercivity
variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratically penalized proximal objective `y ↦ h y + ‖x - y‖ ^ 2 / (2 * β)`. -/
noncomputable def proximalObjective (β : ℝ) (h : E → EReal) (x y : E) : EReal :=
  h y + ((‖x - y‖ ^ 2 / (2 * β) : ℝ) : EReal)

/-- Definitional unfolding of `proximalObjective β h x`. -/
theorem proximalObjective_def (β : ℝ) (h : E → EReal) (x : E) :
    proximalObjective β h x = fun y ↦ h y + ((‖x - y‖ ^ 2 / (2 * β) : ℝ) : EReal) := rfl

@[simp]
theorem proximalObjective_apply (β : ℝ) (h : E → EReal) (x y : E) :
    proximalObjective β h x y = h y + ((‖x - y‖ ^ 2 / (2 * β) : ℝ) : EReal) := rfl

/-- Pointwise quadratic lower bound on `proximalObjective β h x` from a global minimizer
`xBar ∈ argminUniv h`. -/
theorem proximalObjective_ge_at_argmin {h : E → EReal} {xBar : E} (hxBar : xBar ∈ argminUniv h)
    (β : ℝ) (x y : E) :
    h xBar + ((‖x - y‖ ^ 2 / (2 * β) : ℝ) : EReal) ≤ proximalObjective β h x y := by
  rw [proximalObjective_apply]
  exact add_le_add ((mem_argminUniv_iff.1 hxBar) y) le_rfl

/-- **2-supercoercivity of the proximal objective** along the cobounded filter: for proper `h`
with a global minimizer `xBar` and `0 < β`, `liminf (Φ(y) / ‖y‖^2) ≥ 1 / (2 * β)` as `‖y‖ → ∞`.
Holds on every normed additive commutative group (including bounded spaces where `cobounded E = ⊥`,
giving `liminf = ⊤`). -/
theorem liminf_proximalObjective_div_norm_sq_ge {h : E → EReal} (hp : TauCeti.IsProper h)
    {xBar : E} (hxBar : xBar ∈ argminUniv h) {β : ℝ} (hβ : 0 < β) (x : E) :
    ((1 / (2 * β) : ℝ) : EReal) ≤
      Filter.liminf (fun y : E ↦ proximalObjective β h x y / ((‖y‖ ^ 2 : ℝ) : EReal))
        (Bornology.cobounded E) := by
  rcases (Bornology.cobounded E).eq_or_neBot with hbot | _
  · rw [hbot, liminf_bot]; exact le_top
  have hxBar_bot : h xBar ≠ ⊥ := hp.ne_bot xBar
  have hxBar_top : h xBar ≠ ⊤ := apply_ne_top_of_mem_argminUniv hp hxBar
  set m : ℝ := (h xBar).toReal
  let L : E → ℝ := fun y ↦ (1 - ‖x‖ / ‖y‖) ^ 2 / (2 * β) + m / ‖y‖ ^ 2
  have h_inv_norm : Tendsto (fun y : E ↦ ‖y‖⁻¹) (Bornology.cobounded E) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  have h_L_tendsto :
      Tendsto (fun y : E ↦ (L y : EReal)) (Bornology.cobounded E)
        (𝓝 ((1 / (2 * β) : ℝ) : EReal)) := by
    have h1 : Tendsto (fun y : E ↦ 1 - ‖x‖ / ‖y‖) (Bornology.cobounded E) (𝓝 1) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (tendsto_const_nhds.mul h_inv_norm)
    have h2 : Tendsto (fun y : E ↦ m / ‖y‖ ^ 2) (Bornology.cobounded E) (𝓝 0) := by
      simpa [div_eq_mul_inv, inv_pow] using tendsto_const_nhds.mul (h_inv_norm.pow 2)
    have hL_real : Tendsto L (Bornology.cobounded E) (𝓝 (1 / (2 * β))) := by
      simpa [L] using ((h1.pow 2).div_const (2 * β)).add h2
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp hL_real
  have hev_le : ∀ᶠ y : E in Bornology.cobounded E,
      (L y : EReal) ≤ proximalObjective β h x y / ((‖y‖ ^ 2 : ℝ) : EReal) := by
    refine (tendsto_norm_cobounded_atTop.eventually_ge_atTop (max 1 ‖x‖)).mono fun y hy ↦ ?_
    have hy1 : 1 ≤ ‖y‖ := (le_max_left _ _).trans hy
    have hyx : ‖x‖ ≤ ‖y‖ := (le_max_right _ _).trans hy
    have hy_pos : 0 < ‖y‖ := by linarith
    have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by rw [norm_sub_rev x y]; exact norm_sub_norm_le y x
    have hdiv_le : (1 - ‖x‖ / ‖y‖) ^ 2 ≤ ‖x - y‖ ^ 2 / ‖y‖ ^ 2 := by
      rw [show 1 - ‖x‖ / ‖y‖ = (‖y‖ - ‖x‖) / ‖y‖ by field_simp, div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.2 hyx) htri 2) (sq_nonneg _)
    have hreal_le : L y ≤ (m + ‖x - y‖ ^ 2 / (2 * β)) / ‖y‖ ^ 2 := by
      rw [show (m + ‖x - y‖ ^ 2 / (2 * β)) / ‖y‖ ^ 2 =
          (‖x - y‖ ^ 2 / ‖y‖ ^ 2) / (2 * β) + m / ‖y‖ ^ 2 by field_simp; ring]
      exact add_le_add (div_le_div_of_nonneg_right hdiv_le (by positivity)) le_rfl
    have hcoe_le : (L y : EReal) ≤
        (h xBar + ((‖x - y‖ ^ 2 / (2 * β) : ℝ) : EReal)) / ((‖y‖ ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hxBar_top hxBar_bot, ← EReal.coe_add, ← EReal.coe_div,
        EReal.coe_le_coe_iff]
      exact hreal_le
    exact hcoe_le.trans (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 (sq_nonneg _))
      (proximalObjective_ge_at_argmin hxBar β x y))
  calc
    ((1 / (2 * β) : ℝ) : EReal)
        = Filter.liminf (fun y : E ↦ (L y : EReal)) (Bornology.cobounded E) :=
          h_L_tendsto.liminf_eq.symm
    _ ≤ Filter.liminf (fun y : E ↦ proximalObjective β h x y / ((‖y‖ ^ 2 : ℝ) : EReal))
          (Bornology.cobounded E) := liminf_le_liminf hev_le

/-- Lower semicontinuity of `proximalObjective β h x` whenever `h` is lower semicontinuous. -/
theorem lowerSemicontinuous_proximalObjective {h : E → EReal} (hlsc : LowerSemicontinuous h)
    (β : ℝ) (x : E) : LowerSemicontinuous (proximalObjective β h x) := by
  have hpen_cont : Continuous (fun y : E ↦ ((‖x - y‖ ^ 2 / (2 * β) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp
      ((((continuous_const.sub continuous_id).norm).pow 2).div_const (2 * β))
  rw [proximalObjective_def]
  exact hlsc.add' hpen_cont.lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

end Coercivity

section ProximalExistence
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

private lemma proximalSublevel_data {K : Set E} (hK : IsClosed K) {h : E → EReal}
    (hp : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hdom : (K ∩ effectiveDom h).Nonempty) {xBar : E} (hxBar : xBar ∈ argminOn K h)
    {β : ℝ} (hβ : 0 < β) (x : E) :
    ∃ y₀ ∈ K, ∃ c : EReal, c = proximalObjective β h x y₀ ∧
      IsCompact {y ∈ K | proximalObjective β h x y ≤ c} ∧
      proximalSetOn K β h x ⊆ {y ∈ K | proximalObjective β h x y ≤ c} := by
  have ⟨y₀, hy₀K, hy₀dom⟩ := hdom
  set c : EReal := proximalObjective β h x y₀
  have hc_top : c ≠ ⊤ := EReal.add_ne_top (mem_effectiveDom_iff.1 hy₀dom) (EReal.coe_ne_top _)
  have hc_bot : c ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hp.ne_bot y₀, EReal.coe_ne_bot _⟩
  have hxBar_top : h xBar ≠ ⊤ := apply_ne_top_of_mem_argminOn hdom hxBar
  have hxBar_bot : h xBar ≠ ⊥ := hp.ne_bot xBar
  set S : Set E := {y ∈ K | proximalObjective β h x y ≤ c}
  have hS_closed : IsClosed S :=
    hK.inter ((lowerSemicontinuous_proximalObjective hlsc β x).isClosed_preimage c)
  set R : ℝ := Real.sqrt (max (2 * β * (c.toReal - (h xBar).toReal)) 0)
  have hS_bounded : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := x) (r := R)).subset fun y ⟨hyK, hyc⟩ ↦ ?_
    have hle : h xBar + ((‖x - y‖ ^ 2 / (2 * β) : ℝ) : EReal) ≤ c :=
      (add_le_add ((mem_argminOn_iff.1 hxBar).2 y hyK) le_rfl).trans hyc
    rw [← EReal.coe_toReal hxBar_top hxBar_bot, ← EReal.coe_toReal hc_top hc_bot,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hsq_le : ‖y - x‖ ^ 2 ≤ max (2 * β * (c.toReal - (h xBar).toReal)) 0 := by
      rw [norm_sub_rev]
      have h2β_pos : 0 < 2 * β := by positivity
      have hdiv : ‖x - y‖ ^ 2 / (2 * β) ≤ c.toReal - (h xBar).toReal := by linarith
      rw [div_le_iff₀ h2β_pos] at hdiv
      exact (by linarith : ‖x - y‖ ^ 2 ≤ 2 * β * (c.toReal - (h xBar).toReal)).trans
        (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le hsq_le
  have hsub : proximalSetOn K β h x ⊆ S := fun y hy ↦
    ⟨(mem_proximalSetOn_iff.1 hy).1, (mem_proximalSetOn_iff.1 hy).2 y₀ hy₀K⟩
  exact ⟨y₀, hy₀K, c, rfl, Metric.isCompact_of_isClosed_isBounded hS_closed hS_bounded, hsub⟩

/-- Nonemptiness of the constrained proximal set `proximalSetOn K β h x` for a closed set `K`,
proper lower semicontinuous `h` with `(K ∩ effectiveDom h).Nonempty`, `xBar ∈ argminOn K h`, and
`0 < β` in a proper normed space. -/
theorem nonempty_proximalSetOn {K : Set E} (hK : IsClosed K) {h : E → EReal}
    (hp : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hdom : (K ∩ effectiveDom h).Nonempty) {xBar : E} (hxBar : xBar ∈ argminOn K h)
    {β : ℝ} (hβ : 0 < β) (x : E) : (proximalSetOn K β h x).Nonempty := by
  obtain ⟨y₀, hy₀K, c, hc, hS_compact, _⟩ := proximalSublevel_data hK hp hlsc hdom hxBar hβ x
  set S : Set E := {y ∈ K | proximalObjective β h x y ≤ c}
  have hy₀S : y₀ ∈ S := ⟨hy₀K, hc.ge⟩
  obtain ⟨yStar, hyStarS, hyStarMin⟩ :=
    ((lowerSemicontinuous_proximalObjective hlsc β x).lowerSemicontinuousOn S).exists_isMinOn
      ⟨y₀, hy₀S⟩ hS_compact
  refine ⟨yStar, mem_proximalSetOn_iff.2 ⟨hyStarS.1, fun y hyK ↦ ?_⟩⟩
  by_cases hyS : y ∈ S
  · exact hyStarMin hyS
  · have hlt : c < proximalObjective β h x y := by by_contra! hle; exact hyS ⟨hyK, hle⟩
    exact hyStarS.2.trans hlt.le

/-- Compactness of the constrained proximal set `proximalSetOn K β h x` under the hypotheses of
`nonempty_proximalSetOn`. -/
theorem isCompact_proximalSetOn {K : Set E} (hK : IsClosed K) {h : E → EReal}
    (hp : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hdom : (K ∩ effectiveDom h).Nonempty) {xBar : E} (hxBar : xBar ∈ argminOn K h)
    {β : ℝ} (hβ : 0 < β) (x : E) : IsCompact (proximalSetOn K β h x) := by
  obtain ⟨_, _, _, _, hS_compact, hsub⟩ := proximalSublevel_data hK hp hlsc hdom hxBar hβ x
  obtain ⟨yStar, hyStar⟩ := nonempty_proximalSetOn hK hp hlsc hdom hxBar hβ x
  set m : EReal := proximalObjective β h x yStar
  have heq : proximalSetOn K β h x = K ∩ (proximalObjective β h x) ⁻¹' Set.Iic m := by
    ext y; rw [mem_proximalSetOn_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    refine and_congr_right fun _ ↦ ⟨fun hmin ↦ hmin yStar (mem_proximalSetOn_iff.1 hyStar).1,
      fun hym z hzK ↦ hym.trans ((mem_proximalSetOn_iff.1 hyStar).2 z hzK)⟩
  have hclosed : IsClosed (proximalSetOn K β h x) := by
    rw [heq]; exact hK.inter ((lowerSemicontinuous_proximalObjective hlsc β x).isClosed_preimage m)
  exact hS_compact.of_isClosed_subset hclosed hsub

/-- Nonemptiness and compactness of the constrained proximal set `proximalSetOn K β h x` for any
`0 < β` in a proper normed space. -/
theorem nonempty_and_isCompact_proximalSetOn {K : Set E} (hK : IsClosed K) {h : E → EReal}
    (hp : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hdom : (K ∩ effectiveDom h).Nonempty) {xBar : E} (hxBar : xBar ∈ argminOn K h)
    {β : ℝ} (hβ : 0 < β) (x : E) :
    (proximalSetOn K β h x).Nonempty ∧ IsCompact (proximalSetOn K β h x) :=
  ⟨nonempty_proximalSetOn hK hp hlsc hdom hxBar hβ x,
    isCompact_proximalSetOn hK hp hlsc hdom hxBar hβ x⟩

/-- Nonemptiness and compactness of the unconstrained proximal set `proximalSet β h x` for proper
lower semicontinuous `h` with a global minimizer and any `0 < β` in a proper normed space. -/
theorem nonempty_and_isCompact_proximalSet {h : E → EReal} (hp : TauCeti.IsProper h)
    (hlsc : LowerSemicontinuous h) {xBar : E} (hxBar : xBar ∈ argminUniv h)
    {β : ℝ} (hβ : 0 < β) (x : E) :
    (proximalSet β h x).Nonempty ∧ IsCompact (proximalSet β h x) := by
  have hdom : (Set.univ ∩ effectiveDom h).Nonempty := by
    simpa [Set.univ_inter] using effectiveDom_nonempty_of_isProper hp
  rw [proximalSet_def]
  exact nonempty_and_isCompact_proximalSetOn isClosed_univ hp hlsc hdom
    (by simpa [argminOn_univ] using hxBar) hβ x

section ProximalExistenceWQC
variable [NormedSpace ℝ E]

/-- Specialization of `nonempty_and_isCompact_proximalSetOn` to `(ρ, γ)`-weakly quasar-convex
extended-real functionals on a closed set `K` (no upper bound restriction on `β > 0`). -/
theorem nonempty_and_isCompact_proximalSetOn_of_wqc {ρ γ β : ℝ} {K : Set E} (hK : IsClosed K)
    {h : E → EReal} {xBar : E} (hwqc : IsERealWeaklyQuasarConvexOn ρ γ K h xBar)
    (hlsc : LowerSemicontinuous h) (hβ : 0 < β) (x : E) :
    (proximalSetOn K β h x).Nonempty ∧ IsCompact (proximalSetOn K β h x) := by
  rcases isERealWeaklyQuasarConvexOn_iff.1 hwqc with ⟨_, _, hp, hxBar, hxBar_top, _⟩
  have hdom : (K ∩ effectiveDom h).Nonempty :=
    ⟨xBar, (mem_argminOn_iff.1 hxBar).1, mem_effectiveDom_iff.2 hxBar_top⟩
  exact nonempty_and_isCompact_proximalSetOn hK hp hlsc hdom hxBar hβ x

/-- Specialization of `nonempty_and_isCompact_proximalSet` to globally `(ρ, γ)`-weakly
quasar-convex extended-real functionals (no upper bound restriction on `β > 0`). -/
theorem nonempty_and_isCompact_proximalSet_of_wqc {ρ γ β : ℝ} {h : E → EReal} {xBar : E}
    (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar) (hlsc : LowerSemicontinuous h)
    (hβ : 0 < β) (x : E) :
    (proximalSet β h x).Nonempty ∧ IsCompact (proximalSet β h x) := by
  rw [proximalSet_def]
  exact nonempty_and_isCompact_proximalSetOn_of_wqc isClosed_univ hwqc hlsc hβ x

end ProximalExistenceWQC
end ProximalExistence

/-! ### Proximal Characterization, Sufficient Decrease, and Contraction Bounds -/

section ProximalDomainAndDescent
variable {E : Type*} [NormedAddCommGroup E]

/-- Every point `xStar ∈ proximalSetOn K β h z` satisfies `h xStar ≠ ⊤` whenever
`K ∩ effectiveDom h` is nonempty (without requiring `z ∈ K` or `K ⊆ effectiveDom h`). -/
theorem apply_ne_top_of_mem_proximalSetOn {K : Set E} {β : ℝ} {h : E → EReal} {xBar z xStar : E}
    (hxBar : xBar ∈ K ∩ effectiveDom h) (hxStar : xStar ∈ proximalSetOn K β h z) :
    h xStar ≠ ⊤ := by
  have hxStar_min := (mem_proximalSetOn_iff.1 hxStar).2 xBar hxBar.1
  have hrhs_top : h xBar + ((‖z - xBar‖ ^ 2 / (2 * β) : ℝ) : EReal) ≠ ⊤ :=
    EReal.add_ne_top (mem_effectiveDom_iff.1 hxBar.2) (EReal.coe_ne_top _)
  intro htop
  rw [htop, EReal.top_add_coe, top_le_iff] at hxStar_min
  exact hrhs_top hxStar_min

/-- Every point `xStar ∈ proximalSetOn K β h z` lies in `K ∩ effectiveDom h` whenever `xBar` does
(without requiring `z ∈ K` or `K ⊆ effectiveDom h`). -/
theorem mem_inter_effectiveDom_of_mem_proximalSetOn {K : Set E} {β : ℝ} {h : E → EReal}
    {xBar z xStar : E} (hxBar : xBar ∈ K ∩ effectiveDom h)
    (hxStar : xStar ∈ proximalSetOn K β h z) : xStar ∈ K ∩ effectiveDom h :=
  ⟨(mem_proximalSetOn_iff.1 hxStar).1,
    mem_effectiveDom_iff.2 (apply_ne_top_of_mem_proximalSetOn hxBar hxStar)⟩

/-- Every point `xStar ∈ proximalSet β h z` lies in `effectiveDom h` for proper `h`. -/
theorem mem_effectiveDom_of_mem_proximalSet {h : E → EReal} (hp : TauCeti.IsProper h)
    {β : ℝ} {z xStar : E} (hxStar : xStar ∈ proximalSet β h z) : xStar ∈ effectiveDom h := by
  obtain ⟨x₀, hx₀⟩ := effectiveDom_nonempty_of_isProper hp
  rw [proximalSet_def] at hxStar
  exact (mem_inter_effectiveDom_of_mem_proximalSetOn ⟨Set.mem_univ x₀, hx₀⟩ hxStar).2

/-- **Sufficient decrease property (extended-real form).** For any `z ∈ K` and
`xStar ∈ proximalSetOn K β h z`, `h xStar + ‖xStar - z‖ ^ 2 / (2 * β) ≤ h z`. -/
theorem prox_descent_ereal {K : Set E} {β : ℝ} {h : E → EReal} {z xStar : E} (hz : z ∈ K)
    (hxStar : xStar ∈ proximalSetOn K β h z) :
    h xStar + ((‖xStar - z‖ ^ 2 / (2 * β) : ℝ) : EReal) ≤ h z := by
  have hle := (mem_proximalSetOn_iff.1 hxStar).2 z hz
  simpa [norm_sub_rev z xStar] using hle

/-- Monotonicity of proximal steps: for `z ∈ K`, `0 < β`, and `xStar ∈ proximalSetOn K β h z`,
`h xStar ≤ h z`. -/
theorem apply_le_of_mem_proximalSetOn {K : Set E} {β : ℝ} {h : E → EReal} {z xStar : E}
    (hz : z ∈ K) (hβ : 0 < β) (hxStar : xStar ∈ proximalSetOn K β h z) : h xStar ≤ h z := by
  have hpen : (0 : EReal) ≤ ((‖xStar - z‖ ^ 2 / (2 * β) : ℝ) : EReal) :=
    EReal.coe_nonneg.2 (div_nonneg (sq_nonneg _) (mul_nonneg two_pos.le hβ.le))
  exact (le_add_of_nonneg_right hpen).trans (prox_descent_ereal hz hxStar)

/-- **Sufficient decrease property (real-valued form).** For proper `h`, `z ∈ K ∩ effectiveDom h`,
and `xStar ∈ proximalSetOn K β h z`,
`(h xStar).toReal + ‖xStar - z‖ ^ 2 / (2 * β) ≤ (h z).toReal`. -/
theorem prox_descent_toReal {K : Set E} {β : ℝ} {h : E → EReal} {z xStar : E}
    (hp : TauCeti.IsProper h) (hzK : z ∈ K) (hz_dom : z ∈ effectiveDom h)
    (hxStar : xStar ∈ proximalSetOn K β h z) :
    (h xStar).toReal + ‖xStar - z‖ ^ 2 / (2 * β) ≤ (h z).toReal := by
  have hle := prox_descent_ereal hzK hxStar
  have hxStar_top : h xStar ≠ ⊤ := apply_ne_top_of_mem_proximalSetOn ⟨hzK, hz_dom⟩ hxStar
  have hz_top : h z ≠ ⊤ := mem_effectiveDom_iff.1 hz_dom
  rwa [← EReal.coe_toReal hxStar_top (hp.ne_bot xStar),
    ← EReal.coe_toReal hz_top (hp.ne_bot z), ← EReal.coe_add, EReal.coe_le_coe_iff] at hle

end ProximalDomainAndDescent

section ProximalInnerCharacterization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Constrained proximal characterization (general form).** If `h` is extended-real
`(ρ, γ)`-weakly quasar-convex on `K` at `xBar`, `0 < β`, and `xStar ∈ proximalSetOn K β h z`
(without requiring `z ∈ K`, `K ⊆ effectiveDom h`, closedness of `K`, or lower semicontinuity of
`h`), then `(h xStar).toReal - (h xBar).toReal` is at most
`(1 / (γ * β)) * ⟪xStar - z, xBar - xStar⟫_ℝ + (ρ / 2) * ‖xStar - xBar‖ ^ 2`. -/
theorem sub_le_inner_add_sq_of_mem_proximalSetOn_general {ρ γ β : ℝ} {K : Set E}
    {h : E → EReal} {xBar z xStar : E} (hwqc : IsERealWeaklyQuasarConvexOn ρ γ K h xBar)
    (hβ : 0 < β) (hxStar : xStar ∈ proximalSetOn K β h z) :
    (h xStar).toReal - (h xBar).toReal ≤
      (1 / (γ * β)) * ⟪xStar - z, xBar - xStar⟫_ℝ + (ρ / 2) * ‖xStar - xBar‖ ^ 2 := by
  rcases isERealWeaklyQuasarConvexOn_iff.1 hwqc with ⟨hρ, hγ, hp, hxBar, hxBar_top, hfor⟩
  have hxBar_dom : xBar ∈ K ∩ effectiveDom h :=
    ⟨(mem_argminOn_iff.1 hxBar).1, mem_effectiveDom_iff.2 hxBar_top⟩
  have hxStar_dom : xStar ∈ K ∩ effectiveDom h :=
    mem_inter_effectiveDom_of_mem_proximalSetOn hxBar_dom hxStar
  have hxStar_top : h xStar ≠ ⊤ := mem_effectiveDom_iff.1 hxStar_dom.2
  have hstep_lam : ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 →
      γ * ((h xStar).toReal - (h xBar).toReal) ≤
        (1 / β) * ⟪xStar - z, xBar - xStar⟫_ℝ + (γ * ρ / 2) * ‖xStar - xBar‖ ^ 2 +
          lam * (‖xStar - xBar‖ ^ 2 / (2 * β)) := fun {lam} hlam_pos hlam_le ↦ by
    obtain ⟨hxLam_dom, hxLam_le⟩ := hfor xStar hxStar_dom lam ⟨hlam_pos.le, hlam_le⟩
    set xLam : E := lam • xBar + (1 - lam) • xStar
    have hprox := (mem_proximalSetOn_iff.1 hxStar).2 xLam hxLam_dom.1
    rw [← EReal.coe_toReal hxStar_top (hp.ne_bot xStar),
      ← EReal.coe_toReal (mem_effectiveDom_iff.1 hxLam_dom.2) (hp.ne_bot xLam),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox
    have hnorm_xLam : ‖z - xLam‖ ^ 2 = lam * ‖xBar - z‖ ^ 2 + (1 - lam) * ‖xStar - z‖ ^ 2 -
        lam * (1 - lam) * ‖xBar - xStar‖ ^ 2 := by
      have hcomb_eq : z - xLam = -(lam • (xBar - z) + (1 - lam) • (xStar - z)) := by
        simp only [xLam]; module
      rw [hcomb_eq, norm_neg, norm_affine_combo_sq lam (xBar - z) (xStar - z),
        show (xBar - z) - (xStar - z) = xBar - xStar by abel]
    have hcomb_ineq : γ * lam * ((h xStar).toReal - (h xBar).toReal) ≤
        (lam / (2 * β)) * (‖xBar - z‖ ^ 2 - ‖xStar - z‖ ^ 2) +
          (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖xStar - xBar‖ ^ 2 -
          (lam * (1 - lam) / (2 * β)) * ‖xStar - xBar‖ ^ 2 := by
      rw [norm_sub_rev z xStar] at hprox; rw [norm_sub_rev xBar xStar] at hnorm_xLam
      have hdiv : ‖z - xLam‖ ^ 2 / (2 * β) = (lam / (2 * β)) * ‖xBar - z‖ ^ 2 +
          ((1 - lam) / (2 * β)) * ‖xStar - z‖ ^ 2 -
          (lam * (1 - lam) / (2 * β)) * ‖xStar - xBar‖ ^ 2 := by rw [hnorm_xLam]; ring
      have hdist : (lam / (2 * β)) * (‖xBar - z‖ ^ 2 - ‖xStar - z‖ ^ 2) =
          (lam / (2 * β)) * ‖xBar - z‖ ^ 2 - (lam / (2 * β)) * ‖xStar - z‖ ^ 2 := by ring
      have h1lam : ((1 - lam) / (2 * β)) * ‖xStar - z‖ ^ 2 =
          ‖xStar - z‖ ^ 2 / (2 * β) - (lam / (2 * β)) * ‖xStar - z‖ ^ 2 := by ring
      linarith [hprox, hxLam_le, hdiv, hdist, h1lam]
    have hdiv_lam : γ * ((h xStar).toReal - (h xBar).toReal) ≤
        (1 / (2 * β)) * (‖xBar - z‖ ^ 2 - ‖xStar - z‖ ^ 2) +
          (γ * ρ / 2) * (1 - lam / (2 - γ)) * ‖xStar - xBar‖ ^ 2 -
          ((1 - lam) / (2 * β)) * ‖xStar - xBar‖ ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hlam_pos
      have hlhs : lam * (γ * ((h xStar).toReal - (h xBar).toReal)) =
          γ * lam * ((h xStar).toReal - (h xBar).toReal) := by ring
      have hrhs : lam * ((1 / (2 * β)) * (‖xBar - z‖ ^ 2 - ‖xStar - z‖ ^ 2) +
            (γ * ρ / 2) * (1 - lam / (2 - γ)) * ‖xStar - xBar‖ ^ 2 -
            ((1 - lam) / (2 * β)) * ‖xStar - xBar‖ ^ 2) =
          (lam / (2 * β)) * (‖xBar - z‖ ^ 2 - ‖xStar - z‖ ^ 2) +
            (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖xStar - xBar‖ ^ 2 -
            (lam * (1 - lam) / (2 * β)) * ‖xStar - xBar‖ ^ 2 := by ring
      rw [hlhs, hrhs]; exact hcomb_ineq
    have h3pt := inner_sub_sub_eq_half_norm_sq xStar xBar z
    rw [norm_sub_rev z xBar, norm_sub_rev xBar xStar] at h3pt
    have h3pt' : (1 / (2 * β)) * (‖xBar - z‖ ^ 2 - ‖xStar - z‖ ^ 2) =
        (1 / β) * ⟪xStar - z, xBar - xStar⟫_ℝ + (1 / (2 * β)) * ‖xStar - xBar‖ ^ 2 := by
      rw [show ‖xBar - z‖ ^ 2 - ‖xStar - z‖ ^ 2 =
          2 * ⟪xStar - z, xBar - xStar⟫_ℝ + ‖xStar - xBar‖ ^ 2 by linarith]
      field_simp
    have h_lam_le : (γ * ρ / 2) * (1 - lam / (2 - γ)) * ‖xStar - xBar‖ ^ 2 ≤
        (γ * ρ / 2) * ‖xStar - xBar‖ ^ 2 := by
      have h2γ_pos : 0 < 2 - γ := by linarith [hγ.2]
      have hle1 : 1 - lam / (2 - γ) ≤ 1 := by linarith [div_pos hlam_pos h2γ_pos]
      have hcoeff_nonneg : 0 ≤ (γ * ρ / 2) * ‖xStar - xBar‖ ^ 2 := by
        have hγ0 : 0 ≤ γ := hγ.1.le; positivity
      nlinarith
    have hcancel : (1 / (2 * β)) * ‖xStar - xBar‖ ^ 2 - ((1 - lam) / (2 * β)) * ‖xStar - xBar‖ ^ 2 =
        lam * (‖xStar - xBar‖ ^ 2 / (2 * β)) := by ring
    linarith [hdiv_lam, h3pt', h_lam_le, hcancel]
  have h_γ_ineq : γ * ((h xStar).toReal - (h xBar).toReal) ≤
      (1 / β) * ⟪xStar - z, xBar - xStar⟫_ℝ + (γ * ρ / 2) * ‖xStar - xBar‖ ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set C : ℝ := ‖xStar - xBar‖ ^ 2 / (2 * β)
    have hC_nonneg : 0 ≤ C := by positivity
    have hC1 : 0 < C + 1 := by linarith
    set lam : ℝ := min 1 (ε / (C + 1))
    have hlamC : lam * C ≤ ε := by
      have h1 : lam ≤ ε / (C + 1) := min_le_right _ _
      have h2 : lam * C ≤ (ε / (C + 1)) * C := mul_le_mul_of_nonneg_right h1 hC_nonneg
      have h3 : (ε / (C + 1)) * C ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hC1]; nlinarith
      exact h2.trans h3
    exact (hstep_lam (lt_min zero_lt_one (div_pos hε hC1)) (min_le_left _ _)).trans (by linarith)
  refine le_of_mul_le_mul_left ?_ hγ.1
  have hγ_ne : γ ≠ 0 := hγ.1.ne'
  rw [show γ * ((1 / (γ * β)) * ⟪xStar - z, xBar - xStar⟫_ℝ + (ρ / 2) * ‖xStar - xBar‖ ^ 2) =
      (1 / β) * ⟪xStar - z, xBar - xStar⟫_ℝ + (γ * ρ / 2) * ‖xStar - xBar‖ ^ 2 by field_simp]
  exact h_γ_ineq

/-- Unconstrained specialization of `sub_le_inner_add_sq_of_mem_proximalSetOn_general` for
globally extended-real `(ρ, γ)`-weakly quasar-convex functionals. -/
theorem sub_le_inner_add_sq_of_mem_proximalSet {ρ γ β : ℝ} {h : E → EReal} {xBar z xStar : E}
    (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar) (hβ : 0 < β)
    (hxStar : xStar ∈ proximalSet β h z) :
    (h xStar).toReal - (h xBar).toReal ≤
      (1 / (γ * β)) * ⟪xStar - z, xBar - xStar⟫_ℝ + (ρ / 2) * ‖xStar - xBar‖ ^ 2 := by
  rw [proximalSet_def] at hxStar
  exact sub_le_inner_add_sq_of_mem_proximalSetOn_general hwqc hβ hxStar

/-- Real-valued specialization of `sub_le_inner_add_sq_of_mem_proximalSetOn_general` for
`IsWeaklyQuasarConvexOn ρ γ K h xBar`. -/
theorem IsWeaklyQuasarConvexOn.sub_le_inner_add_sq_of_mem_proximalSetOn {ρ γ β : ℝ} {K : Set E}
    {h : E → ℝ} {xBar z xStar : E} (hwqc : IsWeaklyQuasarConvexOn ρ γ K h xBar) (hβ : 0 < β)
    (hxStar : xStar ∈ proximalSetOn K β (fun y ↦ (h y : EReal)) z) :
    h xStar - h xBar ≤
      (1 / (γ * β)) * ⟪xStar - z, xBar - xStar⟫_ℝ + (ρ / 2) * ‖xStar - xBar‖ ^ 2 := by
  simpa using sub_le_inner_add_sq_of_mem_proximalSetOn_general
    (isERealWeaklyQuasarConvexOn_coe_iff.2 hwqc) hβ hxStar

/-- **Constrained proximal point characterization along an iterate sequence** `x : ℕ → E` with
`x (k + 1) ∈ proximalSetOn K (β k) h (x k)` and `β k > 0`. -/
theorem ppm_constrained_prox_char {ρ γ : ℝ} {K : Set E} {h : E → EReal} {xBar : E}
    (hwqc : IsERealWeaklyQuasarConvexOn ρ γ K h xBar) (x : ℕ → E) (β : ℕ → ℝ)
    (hβ : ∀ k : ℕ, 0 < β k) (hx : ∀ k : ℕ, x (k + 1) ∈ proximalSetOn K (β k) h (x k)) :
    ∀ k : ℕ, (h (x (k + 1))).toReal - (h xBar).toReal ≤
      (ρ / 2) * ‖x (k + 1) - xBar‖ ^ 2 +
        (1 / (γ * β k)) * ⟪x (k + 1) - x k, xBar - x (k + 1)⟫_ℝ := fun k ↦ by
  have hchar := sub_le_inner_add_sq_of_mem_proximalSetOn_general hwqc (hβ k) (hx k)
  linarith

/-- **Radial distance bound for proximal steps**: under `IsERealWeaklyQuasarConvexOn ρ γ K h xBar`,
`0 < β`, `xStar ∈ proximalSetOn K β h z`, and `γ * β * ρ < 1`, we have
`‖xStar - xBar‖ ≤ (1 / Real.sqrt (1 - γ * β * ρ)) * ‖z - xBar‖`. -/
theorem norm_sub_le_div_sqrt_of_mem_proximalSetOn {ρ γ β : ℝ} {K : Set E} {h : E → EReal}
    {xBar z xStar : E} (hwqc : IsERealWeaklyQuasarConvexOn ρ γ K h xBar) (hβ : 0 < β)
    (hxStar : xStar ∈ proximalSetOn K β h z) (hcond : γ * β * ρ < 1) :
    ‖xStar - xBar‖ ≤ (1 / Real.sqrt (1 - γ * β * ρ)) * ‖z - xBar‖ := by
  rcases isERealWeaklyQuasarConvexOn_iff.1 hwqc with ⟨_, hγ, hp, hxBar, hxBar_top, _⟩
  have hxBar_dom : xBar ∈ K ∩ effectiveDom h :=
    ⟨(mem_argminOn_iff.1 hxBar).1, mem_effectiveDom_iff.2 hxBar_top⟩
  have hxStar_dom : xStar ∈ K ∩ effectiveDom h :=
    mem_inter_effectiveDom_of_mem_proximalSetOn hxBar_dom hxStar
  have hxStar_top : h xStar ≠ ⊤ := mem_effectiveDom_iff.1 hxStar_dom.2
  have hval_ge : 0 ≤ (h xStar).toReal - (h xBar).toReal := by
    have hmin : h xBar ≤ h xStar := (mem_argminOn_iff.1 hxBar).2 xStar hxStar_dom.1
    rw [← EReal.coe_toReal hxBar_top (hp.ne_bot xBar),
      ← EReal.coe_toReal hxStar_top (hp.ne_bot xStar), EReal.coe_le_coe_iff] at hmin
    linarith
  have hchar := sub_le_inner_add_sq_of_mem_proximalSetOn_general hwqc hβ hxStar
  have h3pt := inner_sub_sub_eq_half_norm_sq xStar xBar z
  rw [norm_sub_rev xBar xStar] at h3pt
  have h_inner_ge :
      0 ≤ (1 / (2 * γ * β)) * (‖z - xBar‖ ^ 2 - ‖xStar - z‖ ^ 2 - ‖xStar - xBar‖ ^ 2) +
        (ρ / 2) * ‖xStar - xBar‖ ^ 2 := by
    have h_inner_eq : (1 / (γ * β)) * ⟪xStar - z, xBar - xStar⟫_ℝ =
        (1 / (2 * γ * β)) * (‖z - xBar‖ ^ 2 - ‖xStar - z‖ ^ 2 - ‖xStar - xBar‖ ^ 2) := by
      rw [h3pt]; ring
    linarith [hval_ge, hchar, h_inner_eq]
  have hγ_pos : 0 < γ := hγ.1
  have h2γβ_pos : 0 < 2 * γ * β := by positivity
  have hmul : 0 ≤ (‖z - xBar‖ ^ 2 - ‖xStar - z‖ ^ 2 - ‖xStar - xBar‖ ^ 2) +
      (γ * β * ρ) * ‖xStar - xBar‖ ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_left h_inner_ge h2γβ_pos.le
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    have hβ_ne : β ≠ 0 := hβ.ne'
    have hcalc : 2 * γ * β * ((1 / (2 * γ * β)) * (‖z - xBar‖ ^ 2 - ‖xStar - z‖ ^ 2 -
        ‖xStar - xBar‖ ^ 2) + (ρ / 2) * ‖xStar - xBar‖ ^ 2) =
        (‖z - xBar‖ ^ 2 - ‖xStar - z‖ ^ 2 - ‖xStar - xBar‖ ^ 2) +
          (γ * β * ρ) * ‖xStar - xBar‖ ^ 2 := by field_simp
    linarith [h0, hcalc]
  have h1c_pos : 0 < 1 - γ * β * ρ := sub_pos.2 hcond
  have hsq_le : (1 - γ * β * ρ) * ‖xStar - xBar‖ ^ 2 ≤ ‖z - xBar‖ ^ 2 := by
    linarith [sq_nonneg ‖xStar - z‖]
  have hdiv_sq : ‖xStar - xBar‖ ^ 2 ≤ ((1 / Real.sqrt (1 - γ * β * ρ)) * ‖z - xBar‖) ^ 2 := by
    calc
      ‖xStar - xBar‖ ^ 2 ≤ ‖z - xBar‖ ^ 2 / (1 - γ * β * ρ) :=
          (le_div_iff₀ h1c_pos).2 (by linarith)
      _ = ((1 / Real.sqrt (1 - γ * β * ρ)) * ‖z - xBar‖) ^ 2 := by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt h1c_pos.le]; ring
  have hsqrt := Real.sqrt_le_sqrt hdiv_sq
  have hrhs_nonneg : 0 ≤ (1 / Real.sqrt (1 - γ * β * ρ)) * ‖z - xBar‖ := by positivity
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nonneg] at hsqrt

/-- Unconstrained specialization of `norm_sub_le_div_sqrt_of_mem_proximalSetOn` for globally
extended-real `(ρ, γ)`-weakly quasar-convex functionals. -/
theorem norm_sub_le_div_sqrt_of_mem_proximalSet {ρ γ β : ℝ} {h : E → EReal} {xBar z xStar : E}
    (hwqc : IsERealWeaklyQuasarConvex ρ γ h xBar) (hβ : 0 < β)
    (hxStar : xStar ∈ proximalSet β h z) (hcond : γ * β * ρ < 1) :
    ‖xStar - xBar‖ ≤ (1 / Real.sqrt (1 - γ * β * ρ)) * ‖z - xBar‖ := by
  rw [proximalSet_def] at hxStar
  exact norm_sub_le_div_sqrt_of_mem_proximalSetOn hwqc hβ hxStar hcond

end ProximalInnerCharacterization

end NonsmoothOptimization
