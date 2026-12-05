module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Closing in on the
   kernel of an operator between Banach spaces", arXiv:2604.26259,
   https://arxiv.org/abs/2604.26259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2604_26259.Defs
public import Papers.arxiv_2604_26259.ZStability

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Sequences

/-!
# Inverse Normability and Uniform Z-Stability of Surjective Operators

Formalization of Proposition `apr21p1`, Theorem `apr21c1`, and Final Comments 1 and 2 from
Douglas S. Bridges, *Closing in on the kernel of an operator between Banach spaces*
(`arXiv:2604.26259`).

## Main declarations

* `Papers.arxiv_2604_26259.prop_apr21p1`: for a nonzero, injective, sequentially continuous,
  linear mapping `T` of a Banach space `X` onto a Banach space `Y` (generalizing the paper's
  separable hypothesis in classical logic), existence of `δ_r = inf C_r` for some `r > 0` is
  equivalent to normability of `T⁻¹`, in which case `0 < opNormOfLinear T⁻¹` and
  `δ_r = r * (opNormOfLinear T⁻¹)⁻¹` for every `r > 0`.
* `Papers.arxiv_2604_26259.thm_apr21c1`: if `X` and `Y` are Banach spaces and `T : X →ₗ[𝕜] Y` is
  nonzero, sequentially continuous, and surjective with located kernel, and
  `δ_r = inf { ‖T x‖ | r ≤ dist(x, ker T) }` exists for some `r > 0`, then `T` is uniformly
  Z-stable on `X`.
* `Papers.arxiv_2604_26259.thm_finite_dimensional_uniform_z_stable`: Final Comment 1 for
  nonzero bijective linear mappings between finite-dimensional normed spaces.
* `Papers.arxiv_2604_26259.thm_classical_uniform_z_stable`: Final Comment 2 showing every
  bounded surjective linear mapping between Banach spaces is uniformly Z-stable.

## Source correspondence

* `prop_apr21p1`: Proposition `apr21p1` (`close_to_the_kernel_010526.tex`, lines 381–439), with
  the formula `δ_r = r * ‖T‖⁻¹` corrected to `δ_r = r * ‖T⁻¹‖⁻¹` and generalized beyond
  separable `X`.
* `thm_apr21c1`: Theorem `apr21c1` (`close_to_the_kernel_010526.tex`, lines 487–520), generalized
  beyond separable `X`.
* `thm_finite_dimensional_uniform_z_stable`: Final Comment 1 (`close_to_the_kernel_010526.tex`,
  lines 533–538).
* `thm_classical_uniform_z_stable`: Final Comment 2 (`close_to_the_kernel_010526.tex`,
  lines 546–549).

## Formalization Notes

* In `prop_apr21p1` (`apr21p1`, lines 403–404 and 437), the paper states `‖T‖ > 0` and
  `δ_r = r ‖T‖⁻¹`, whereas `C_r = { ‖y‖ | r ≤ ‖T⁻¹ y‖ }` so Proposition `apr20p1` applies to
  `T⁻¹` and yields `‖T⁻¹‖ > 0` and `δ_r = r ‖T⁻¹‖⁻¹` (as used in the proof of `apr21c1` at
  line 511). See `README.md#formalization-notes` and `ExamplesAndErrata.lean`.
-/

namespace Papers.arxiv_2604_26259

@[expose] public section

section BijectiveInverseNormability

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} {Y : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- For a linear bijection `e : X ≃ₗ[𝕜] Y`, the outer image norm set
`normImageOuterSet e.toLinearMap r` coincides with `normPreimageLowerSet e.symm.toLinearMap r`. -/
private lemma normImageOuterSet_eq_normPreimageLowerSet_symm (e : X ≃ₗ[𝕜] Y) (r : ℝ) :
    normImageOuterSet e.toLinearMap r = normPreimageLowerSet e.symm.toLinearMap r := by
  ext s
  simp only [mem_normImageOuterSet_iff, mem_normPreimageLowerSet_iff, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, by simpa using hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.symm y, hy, by simp⟩

/-- If `T : X →ₗ[𝕜] Y` is bijective and sequentially continuous between Banach spaces, and
`IsGLB (normImageOuterSet T r) d` holds for some `r > 0`, then `0 < d`. -/
private lemma pos_of_isGLB_normImageOuter {T : X →ₗ[𝕜] Y}
    (hinj : Function.Injective T) (hsurj : Function.Surjective T) (hseq : SeqContinuous T)
    {r d : ℝ} (hr : 0 < r) (hglb : IsGLB (normImageOuterSet T r) d) :
    0 < d := by
  have hd_nonneg : 0 ≤ d := by
    refine hglb.2 ?_
    rintro _ ⟨x, _, rfl⟩
    exact norm_nonneg _
  by_contra hnot
  push Not at hnot
  have hd0 : d = 0 := le_antisymm hnot hd_nonneg
  subst hd0
  have hcont : Continuous T := hseq.continuous
  let e : X ≃ₗ[𝕜] Y := LinearEquiv.ofBijective T ⟨hinj, hsurj⟩
  let eCont : X ≃L[𝕜] Y := e.toContinuousLinearEquivOfContinuous hcont
  have hsymm_cont : Continuous eCont.symm := eCont.symm.continuous
  have hstep : ∀ n : ℕ, ∃ x : X, r ≤ ‖x‖ ∧ ‖T x‖ < ((1 / 2 : ℝ) ^ n) := by
    intro n
    have hpos_n : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have hnot_lb : ¬ (((1 / 2 : ℝ) ^ n) ∈ lowerBounds (normImageOuterSet T r)) := by
      intro hlb
      linarith [hglb.2 hlb]
    simp only [lowerBounds, mem_normImageOuterSet_iff, Set.mem_ofPred_eq,
      not_forall, not_le] at hnot_lb
    obtain ⟨s, ⟨x, hx, rfl⟩, hlt⟩ := hnot_lb
    exact ⟨x, hx, hlt⟩
  choose u hu_norm hu_T using hstep
  have htend_T : Filter.Tendsto (fun n ↦ T (u n)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hu_T n).le) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu_eq : ∀ n, u n = eCont.symm (T (u n)) := by
    intro n
    have h1 : eCont (u n) = T (u n) := rfl
    rw [← h1, ContinuousLinearEquiv.symm_apply_apply]
  have htend_u : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n ↦ eCont.symm (T (u n))) Filter.atTop (nhds (eCont.symm 0)) :=
      hsymm_cont.continuousAt.tendsto.comp htend_T
    rw [map_zero] at h1
    simpa only [← hu_eq] using h1
  have htend_norm : Filter.Tendsto (fun n ↦ ‖u n‖) Filter.atTop (nhds 0) := by
    simpa using htend_u.norm
  have hge : r ≤ 0 := ge_of_tendsto' htend_norm hu_norm
  exact absurd hr (not_lt.mpr hge)

/-- **Proposition `apr21p1`** (with repaired formula `δ_r = r * ‖T⁻¹‖⁻¹` and generalized beyond
separable `X` in classical logic): let `X` and `Y` be Banach spaces, and `T : X →ₗ[𝕜] Y` a
nonzero, injective, sequentially continuous, linear mapping of `X` onto `Y`. Then existence of
`δ_r = inf C_r` for some `r > 0` is equivalent to normability of `T⁻¹`, in which case
`0 < opNormOfLinear T⁻¹` and `δ_r = r * (opNormOfLinear T⁻¹)⁻¹` for every `r > 0`. -/
theorem prop_apr21p1 {T : X →ₗ[𝕜] Y}
    (hne : T ≠ 0) (hinj : Function.Injective T) (hseq : SeqContinuous T)
    (hsurj : Function.Surjective T) :
    let e : X ≃ₗ[𝕜] Y := LinearEquiv.ofBijective T ⟨hinj, hsurj⟩
    ((∃ r > 0, hasInfNormImageOuter T r) ↔ IsNormable e.symm.toLinearMap) ∧
    ((∃ r > 0, hasInfNormImageOuter T r) →
      0 < opNormOfLinear e.symm.toLinearMap ∧
      ∀ r > 0, ∀ d : ℝ, IsGLB (normImageOuterSet T r) d →
        d = r * (opNormOfLinear e.symm.toLinearMap)⁻¹) := by
  intro e
  have he_to : e.toLinearMap = T := rfl
  have hsymm_ne : e.symm.toLinearMap ≠ 0 := by
    intro h0
    apply hne
    ext x
    have hx : e.symm (T x) = 0 := by
      have : e.symm.toLinearMap (T x) = 0 := by simp [h0]
      exact this
    have hTx : T x = e (e.symm (T x)) := by simp [e]
    rw [hx, map_zero] at hTx
    exact hTx
  have hsymm_pos_of_normable :
      IsNormable e.symm.toLinearMap → 0 < opNormOfLinear e.symm.toLinearMap := by
    intro hnorm
    by_contra hle
    push Not at hle
    have h0 : opNormOfLinear e.symm.toLinearMap = 0 :=
      le_antisymm hle hnorm.opNormOfLinear_nonneg
    apply hsymm_ne
    ext y
    have hbound := hnorm.norm_apply_le y
    rw [h0, zero_mul] at hbound
    exact norm_le_zero_iff.mp hbound
  have hp20 := prop_apr20p1 e.symm.toLinearMap
  have hdir1 : (∃ r > 0, hasInfNormImageOuter T r) → IsNormable e.symm.toLinearMap := by
    rintro ⟨r, hr, d, hglb⟩
    have hd_pos : 0 < d := pos_of_isGLB_normImageOuter hinj hsurj hseq hr hglb
    have hglb' : IsGLB (normPreimageLowerSet e.symm.toLinearMap r) d := by
      rwa [← normImageOuterSet_eq_normPreimageLowerSet_symm e r, he_to]
    exact (hp20.1.mp ⟨r, hr, d, hd_pos, hglb'⟩).1
  have hdir2 : IsNormable e.symm.toLinearMap → (∃ r > 0, hasInfNormImageOuter T r) := by
    intro hnorm
    have hpos := hsymm_pos_of_normable hnorm
    obtain ⟨r, hr, d, _, hglb'⟩ := hp20.1.mpr ⟨hnorm, hpos⟩
    rw [← normImageOuterSet_eq_normPreimageLowerSet_symm e r, he_to] at hglb'
    exact ⟨r, hr, d, hglb'⟩
  refine ⟨⟨hdir1, hdir2⟩, ?_⟩
  intro hex
  have hnorm := hdir1 hex
  have hpos := hsymm_pos_of_normable hnorm
  refine ⟨hpos, fun r hr d hglb ↦ ?_⟩
  have hglb' : IsGLB (normPreimageLowerSet e.symm.toLinearMap r) d := by
    rwa [← normImageOuterSet_eq_normPreimageLowerSet_symm e r, he_to]
  have hop : opNormOfLinear e.symm.toLinearMap = r * d⁻¹ :=
    hp20.2.2 ⟨1, zero_lt_one, hp20.2.1.mp ⟨hnorm, hpos⟩ 1 zero_lt_one⟩ r hr d hglb'
  have hd_pos : 0 < d := pos_of_isGLB_normImageOuter hinj hsurj hseq hr hglb
  rw [hop, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

end BijectiveInverseNormability

section MainQuotientTheorem

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} {Y : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The quotient norm of `Submodule.Quotient.mk x` in `X ⧸ S` equals `Metric.infDist x S`. -/
private lemma submodule_quotient_norm_mk (S : Submodule 𝕜 X) (x : X) :
    ‖(Submodule.Quotient.mk x : X ⧸ S)‖ = Metric.infDist x (S : Set X) :=
  QuotientAddGroup.norm_mk x

/-- **Theorem `apr21c1`** (generalized beyond separable `X` in classical logic): let `X` and `Y`
be Banach spaces, and `T : X →ₗ[𝕜] Y` a nonzero, sequentially continuous, linear mapping of `X`
onto `Y` such that `ker T` is located in `X`. Suppose there exists `r > 0` such that
`δ_r = inf { ‖T x‖ | x ∈ X, dist(x, ker T) ≥ r }` exists. Then `T` is uniformly Z-stable on `X`. -/
theorem thm_apr21c1 {T : X →ₗ[𝕜] Y}
    (hne : T ≠ 0) (hseq : SeqContinuous T) (hsurj : Function.Surjective T)
    (hker : IsLocated (LinearMap.ker T : Set X))
    (hdelta : ∃ r > 0, hasInfKernelDistOuter T r) :
    IsUniformlyZStableOn T Set.univ := by
  have hker_ne : (LinearMap.ker T : Set X).Nonempty := hker.nonempty
  have hcont : Continuous T := hseq.continuous
  have hker_closed : IsClosed (LinearMap.ker T : Set X) := by
    have heq : (LinearMap.ker T : Set X) = T ⁻¹' {0} := by
      ext x
      simp [LinearMap.mem_ker]
    rw [heq]
    exact isClosed_singleton.preimage hcont
  let _ : IsClosed (LinearMap.ker T : Set X) := hker_closed
  let Q := X ⧸ LinearMap.ker T
  let Tbar : Q →ₗ[𝕜] Y := Submodule.liftQ (LinearMap.ker T) T le_rfl
  have hTbar_ne : Tbar ≠ 0 := by
    intro h0
    apply hne
    ext x
    have : Tbar (Submodule.Quotient.mk x) = 0 := by simp [h0]
    exact this
  have hTbar_inj : Function.Injective Tbar := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  have hTbar_surj : Function.Surjective Tbar := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hTbar_cont : Continuous Tbar := continuous_quot_lift _ hcont
  have hTbar_seq : SeqContinuous Tbar := hTbar_cont.seqContinuous
  have hset_eq : ∀ r : ℝ, normImageOuterSet Tbar r = kernelDistOuterSet T r := by
    intro r
    ext s
    simp only [mem_normImageOuterSet_iff, mem_kernelDistOuterSet_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker T) q
      rw [submodule_quotient_norm_mk] at hq
      exact ⟨x, hq, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Submodule.Quotient.mk x, ?_, rfl⟩
      rw [submodule_quotient_norm_mk]
      exact hx
  obtain ⟨r, hr, d, hglb⟩ := hdelta
  have hglb_bar : IsGLB (normImageOuterSet Tbar r) d := by
    rwa [hset_eq r]
  have hp21 := prop_apr21p1 hTbar_ne hTbar_inj hTbar_seq hTbar_surj
  set e : Q ≃ₗ[𝕜] Y := LinearEquiv.ofBijective Tbar ⟨hTbar_inj, hTbar_surj⟩
  have h2 := hp21.2 ⟨r, hr, d, hglb_bar⟩
  have hnorm_inv : IsNormable e.symm.toLinearMap := hp21.1.mp ⟨r, hr, d, hglb_bar⟩
  have hd_eq : d = r * (opNormOfLinear e.symm.toLinearMap)⁻¹ := h2.2 r hr d hglb_bar
  have hd_pos : 0 < d := by
    rw [hd_eq]
    have hpos_inv : 0 < opNormOfLinear e.symm.toLinearMap := h2.1
    positivity
  have hop_eq : opNormOfLinear e.symm.toLinearMap = r * d⁻¹ := by
    rw [hd_eq, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  intro ε hε
  refine ⟨r⁻¹ * d * ε, by positivity, fun x _ hTx_lt ↦ ?_⟩
  have hq_norm : Metric.infDist x (LinearMap.ker T : Set X) < ε := by
    have h1 : Metric.infDist x (LinearMap.ker T : Set X) = ‖Submodule.Quotient.mk x‖ :=
      (submodule_quotient_norm_mk (LinearMap.ker T) x).symm
    have h2 : Submodule.Quotient.mk x = e.symm.toLinearMap (T x) := by
      have : e (Submodule.Quotient.mk x) = T x := rfl
      rw [← this, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    have h3 : ‖e.symm.toLinearMap (T x)‖ ≤ opNormOfLinear e.symm.toLinearMap * ‖T x‖ :=
      hnorm_inv.norm_apply_le (T x)
    rw [hop_eq] at h3
    have h4 : (r * d⁻¹) * ‖T x‖ < (r * d⁻¹) * (r⁻¹ * d * ε) :=
      mul_lt_mul_of_pos_left hTx_lt (by positivity)
    have h5 : (r * d⁻¹) * (r⁻¹ * d * ε) = ε := by
      field_simp [hr.ne', hd_pos.ne']
    rw [h1, h2]
    linarith
  obtain ⟨z, hz_ker, hz_dist⟩ := (Metric.infDist_lt_iff hker_ne).mp hq_norm
  refine ⟨z, ?_, hz_dist⟩
  simpa [LinearMap.mem_ker] using hz_ker

omit [CompleteSpace X] [CompleteSpace Y] in
/-- **Finite-Dimensional Corollary** (Final Comment 1): if `T : X →ₗ[𝕜] Y` is a nonzero,
injective, surjective linear mapping between finite-dimensional normed spaces and `ker T` is
located in `X`, then `X ⧸ ker T` has positive finite dimension, `T⁻¹ : Y →ₗ[𝕜] X ⧸ ker T` is
normable with positive operator norm, and `T` is uniformly Z-stable on `X`. -/
theorem thm_finite_dimensional_uniform_z_stable
    [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] {T : X →ₗ[𝕜] Y}
    (hne : T ≠ 0) (hinj : Function.Injective T) (hsurj : Function.Surjective T)
    (hker : IsLocated (LinearMap.ker T : Set X)) :
    let eQ : (X ⧸ LinearMap.ker T) ≃ₗ[𝕜] Y :=
      (Submodule.quotEquivOfEqBot (LinearMap.ker T) (LinearMap.ker_eq_bot.mpr hinj)).trans
        (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩)
    0 < Module.finrank 𝕜 (X ⧸ LinearMap.ker T) ∧
    IsNormable eQ.symm.toLinearMap ∧
    0 < opNormOfLinear eQ.symm.toLinearMap ∧
    IsUniformlyZStableOn T Set.univ := by
  intro eQ
  have hker_bot : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hker_closed : IsClosed (LinearMap.ker T : Set X) := by
    rw [hker_bot]
    exact isClosed_singleton
  let _ : IsClosed (LinearMap.ker T : Set X) := hker_closed
  have hnt : Nontrivial X := by
    have hex : ∃ x : X, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext x
      simp [hall x]
    obtain ⟨x, hx⟩ := hex
    exact ⟨⟨x, 0, hx⟩⟩
  have hfinrank_pos : 0 < Module.finrank 𝕜 (X ⧸ LinearMap.ker T) := by
    have heq : Module.finrank 𝕜 (X ⧸ LinearMap.ker T) = Module.finrank 𝕜 X :=
      (Submodule.quotEquivOfEqBot (LinearMap.ker T) hker_bot).finrank_eq
    rw [heq]
    exact Module.finrank_pos
  let fCont : Y →L[𝕜] (X ⧸ LinearMap.ker T) :=
    ⟨eQ.symm.toLinearMap, LinearMap.continuous_of_finiteDimensional eQ.symm.toLinearMap⟩
  have hnorm_pair := isNormable_of_continuousLinearMap fCont
  have hnorm : IsNormable eQ.symm.toLinearMap := hnorm_pair.1
  have hpos_norm : 0 < opNormOfLinear eQ.symm.toLinearMap := by
    by_contra hle
    push Not at hle
    have hop0 : opNormOfLinear eQ.symm.toLinearMap = 0 :=
      le_antisymm hle hnorm.opNormOfLinear_nonneg
    apply hne
    ext x
    have h1 : eQ.symm (T x) = 0 := by
      have hb := hnorm.norm_apply_le (T x)
      rw [hop0, zero_mul] at hb
      exact norm_le_zero_iff.mp hb
    have h2 : eQ (eQ.symm (T x)) = T x := eQ.apply_symm_apply (T x)
    rw [h1, map_zero] at h2
    exact h2.symm
  have _ := hker.nonempty
  have hunif : IsUniformlyZStableOn T Set.univ := by
    intro ε hε
    refine ⟨ε / opNormOfLinear eQ.symm.toLinearMap, div_pos hε hpos_norm, fun x _ hTx_lt ↦ ?_⟩
    refine ⟨0, by simp, ?_⟩
    rw [dist_eq_norm, sub_zero]
    have hq_eq : Submodule.Quotient.mk x = eQ.symm.toLinearMap (T x) := by
      have : eQ (Submodule.Quotient.mk x) = T x := rfl
      rw [← this, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    have hnorm_mk : ‖(Submodule.Quotient.mk x : X ⧸ LinearMap.ker T)‖ = ‖x‖ := by
      rw [submodule_quotient_norm_mk, hker_bot]
      simp
    have hbound := hnorm.norm_apply_le (T x)
    have hlt : opNormOfLinear eQ.symm.toLinearMap * ‖T x‖ <
        opNormOfLinear eQ.symm.toLinearMap * (ε / opNormOfLinear eQ.symm.toLinearMap) :=
      mul_lt_mul_of_pos_left hTx_lt hpos_norm
    rw [mul_div_cancel₀ _ hpos_norm.ne'] at hlt
    rw [← hnorm_mk, hq_eq]
    linarith
  exact ⟨hfinrank_pos, hnorm, hpos_norm, hunif⟩

/-- **Classical Bounded-Operator Corollary** (Final Comment 2): every bounded linear mapping
of a Banach space onto a Banach space is uniformly Z-stable. -/
theorem thm_classical_uniform_z_stable {T : X →L[𝕜] Y}
    (hsurj : Function.Surjective T) :
    IsUniformlyZStable T := by
  obtain ⟨C, hC_pos, hC⟩ := T.exists_preimage_norm_le hsurj
  rw [isUniformlyZStable_def]
  intro ε hε
  refine ⟨ε / C, div_pos hε hC_pos, fun x hTx_lt ↦ ?_⟩
  obtain ⟨x', hx'_eq, hx'_norm⟩ := hC (T x)
  refine ⟨x - x', ?_, ?_⟩
  · simp [hx'_eq]
  · rw [dist_eq_norm, sub_sub_cancel]
    have h1 : C * ‖T x‖ < C * (ε / C) := mul_lt_mul_of_pos_left hTx_lt hC_pos
    rw [mul_div_cancel₀ _ hC_pos.ne'] at h1
    linarith

end MainQuotientTheorem

end

end Papers.arxiv_2604_26259
