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

public import Papers.arxiv_2604_26259.Defs

import Mathlib.Analysis.RCLike.Basic

/-!
# Z-Stability of Surjective Linear Maps and Equivalent Normability Criteria

Formalization of Propositions `apr17p1`, `apr17p2`, `apr17p3`, `apr22p1`, and `apr20p1` from
Douglas S. Bridges, *Closing in on the kernel of an operator between Banach spaces*
(`arXiv:2604.26259`).

## Main declarations

* `Papers.arxiv_2604_26259.prop_apr17p1`: a well-behaved map whose zero set is inhabited and
  located is Z-stable.
* `Papers.arxiv_2604_26259.prop_apr17p2`: a Z-stable map on a complete metric space is well
  behaved.
* `Papers.arxiv_2604_26259.prop_apr17p3`: every linear mapping of a normed space onto a Banach
  space is well behaved.
* `Papers.arxiv_2604_26259.prop_apr22p1`: every linear mapping of a normed space onto a Banach
  space with located kernel is Z-stable on the domain.
* `Papers.arxiv_2604_26259.prop_apr20p1`: equivalence of positive infimum `δ_r` on
  `{ ‖x‖ | r ≤ ‖T x‖ }` for some `r > 0`, normability of `T` with positive operator norm, and
  positive infimum `δ_r` for every `r > 0`, together with `opNormOfLinear T = r * δ_r⁻¹`.

## Source correspondence

* `prop_apr17p1`: Proposition `apr17p1` (`close_to_the_kernel_010526.tex`, lines 133–142).
* `prop_apr17p2`: Proposition `apr17p2` (`close_to_the_kernel_010526.tex`, lines 144–146).
* `prop_apr17p3`: Proposition `apr17p3` (`close_to_the_kernel_010526.tex`, lines 156–159).
* `prop_apr22p1`: Proposition `apr22p1` (`close_to_the_kernel_010526.tex`, lines 163–167).
* `prop_apr20p1`: Proposition `apr20p1` (`close_to_the_kernel_010526.tex`, lines 202–301),
  with condition `(c)` repaired to require `0 < δ_r`.

## Formalization Notes

* In `prop_apr20p1` (`apr20p1`, line 224), condition `(c)` omits positivity of `δ_r`; for a
  nonzero unbounded linear operator, `δ_r = 0` exists for all `r > 0` while `(a)` and `(b)`
  fail. See `README.md#formalization-notes` and `ExamplesAndErrata.lean`.
-/

namespace Papers.arxiv_2604_26259

public section

section BasicZStability

/-- **Proposition `apr17p1`**: If `f : X → Y` is well behaved and `f ⁻¹' {0}` is both inhabited
and located in `X`, then `f` is Z-stable. -/
theorem prop_apr17p1 {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {f : X → Y} (hwb : IsWellBehaved f)
    (hinh : (f ⁻¹' {0}).Nonempty) (hloc : IsLocated (f ⁻¹' {0})) :
    IsZStable f := by
  intro x ε hε
  have _ := hloc.isGLB_infDist x
  set d := Metric.infDist x (f ⁻¹' {0})
  by_cases hd : d < ε
  · refine ⟨1, zero_lt_one, fun _ ↦ ?_⟩
    exact (Metric.infDist_lt_iff hinh).mp hd
  · push Not at hd
    have hcomp : x ∈ metricComplement (f ⁻¹' {0}) := by
      rw [mem_metricComplement_iff]
      intro z hz
      have hle : d ≤ dist x z := Metric.infDist_le_dist_of_mem hz
      linarith
    have hpos : 0 < ‖f x‖ := hwb x hcomp
    refine ⟨‖f x‖, hpos, fun hlt ↦ ?_⟩
    exact absurd hlt (lt_irrefl _)

/-- **Proposition `apr17p2`** (generalized to arbitrary metric spaces `X` in classical logic):
if `f : X → Y` is Z-stable, then `f` is well behaved. -/
theorem prop_apr17p2 {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] {f : X → Y} (hzs : IsZStable f) :
    IsWellBehaved f := by
  intro x hx
  by_contra hnot
  push Not at hnot
  have hfx0 : f x = 0 := norm_le_zero_iff.mp hnot
  obtain ⟨δ, hδ, hstep⟩ := hzs x 1 zero_lt_one
  have hlt : ‖f x‖ < δ := by simpa [hfx0] using hδ
  obtain ⟨_, _, _⟩ := hstep hlt
  have hxmem : x ∈ f ⁻¹' {0} := by simp [hfx0]
  have hdist_pos : 0 < dist x x := (mem_metricComplement_iff.mp hx) x hxmem
  simp at hdist_pos

/-- **Proposition `apr17p3`** (generalized to arbitrary normed spaces `Y` in classical logic):
every surjective linear mapping between normed spaces is well behaved. -/
theorem prop_apr17p3 {𝕜 X Y : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : X →ₗ[𝕜] Y} (hT : Function.Surjective T) :
    IsWellBehaved T := by
  intro x hx
  by_contra hnot
  push Not at hnot
  have hTx0 : T x = 0 := norm_le_zero_iff.mp hnot
  obtain ⟨x₀, hx₀⟩ := hT (T x)
  have hx₀0 : T x₀ = 0 := hx₀.trans hTx0
  have hxmem : x ∈ (T : X → Y) ⁻¹' {0} := by
    have : T (x - x₀ + x₀) = 0 := by simp [hTx0]
    simpa [hx₀0] using this
  have hdist_pos : 0 < dist x x := (mem_metricComplement_iff.mp hx) x hxmem
  simp at hdist_pos

/-- **Proposition `apr22p1`** (generalized to arbitrary normed spaces `Y` in classical logic):
if `T` is a surjective linear mapping between normed spaces and `ker T` is located in `X`, then
`T` is Z-stable on `X`. -/
theorem prop_apr22p1 {𝕜 X Y : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : X →ₗ[𝕜] Y} (hT : Function.Surjective T)
    (hker : IsLocated (LinearMap.ker T : Set X)) :
    IsZStableOn T Set.univ := by
  have hpre : ((T : X → Y) ⁻¹' {0}) = (LinearMap.ker T : Set X) := by
    ext x
    simp [LinearMap.mem_ker]
  have hinh : ((T : X → Y) ⁻¹' {0}).Nonempty := ⟨0, by simp⟩
  have hloc : IsLocated ((T : X → Y) ⁻¹' {0}) := by rwa [hpre]
  rw [← isZStable_iff_isZStableOn_univ]
  exact prop_apr17p1 (prop_apr17p3 hT) hinh hloc

end BasicZStability

section NormabilityCharacterization

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} {Y : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Helper for `prop_apr20p1` `(a) → (b)`: if `d > 0` is a lower bound for
`normPreimageLowerSet T r` with `r > 0`, then `‖T x‖ ≤ r * d⁻¹` whenever `‖x‖ ≤ 1`. -/
private lemma norm_le_of_isGLB_normPreimageLower {T : X →ₗ[𝕜] Y} {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hglb : IsGLB (normPreimageLowerSet T r) d)
    {x : X} (hx : ‖x‖ ≤ 1) :
    ‖T x‖ ≤ r * d⁻¹ := by
  by_cases hTx : T x = 0
  · simp only [hTx, norm_zero]
    positivity
  · have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    set c : 𝕜 := ((r / ‖T x‖ : ℝ) : 𝕜)
    have hc_norm : ‖c‖ = r / ‖T x‖ := by
      simp [c, abs_of_pos hr]
    have hTcx : r ≤ ‖T (c • x)‖ := by
      rw [map_smul, norm_smul, hc_norm, div_mul_cancel₀ _ hTx_pos.ne']
    have hmem : ‖c • x‖ ∈ normPreimageLowerSet T r := ⟨c • x, hTcx, rfl⟩
    have hd_le : d ≤ ‖c • x‖ := hglb.1 hmem
    rw [norm_smul, hc_norm] at hd_le
    have h1 : d ≤ r / ‖T x‖ := by
      calc
        d ≤ (r / ‖T x‖) * ‖x‖ := hd_le
        _ ≤ (r / ‖T x‖) * 1 := mul_le_mul_of_nonneg_left hx (div_nonneg hr.le hTx_pos.le)
        _ = r / ‖T x‖ := mul_one _
    rw [le_div_iff₀ hTx_pos] at h1
    rw [le_mul_inv_iff₀ hd]
    linarith

/-- Helper for `prop_apr20p1` `(a) → (b)`: if `d > 0` is the greatest lower bound of
`normPreimageLowerSet T r` with `r > 0`, then `r * d⁻¹` is the least upper bound of
`unitBallImageNorms T`. -/
private lemma isLUB_unitBall_of_isGLB_normPreimageLower {T : X →ₗ[𝕜] Y} {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hglb : IsGLB (normPreimageLowerSet T r) d) :
    IsLUB (unitBallImageNorms T) (r * d⁻¹) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact norm_le_of_isGLB_normPreimageLower hr hd hglb hx
  · intro M hM
    have hM0 : 0 ≤ M := hM ⟨0, by simp, by simp⟩
    rw [mul_inv_le_iff₀ hd]
    by_contra hlt
    push Not at hlt
    set t : ℝ := (r - M * d) / (2 * (M + 1))
    have ht : 0 < t := div_pos (by linarith) (by linarith)
    have hnot_lb : ¬ (d + t ∈ lowerBounds (normPreimageLowerSet T r)) := by
      intro hlb
      linarith [hglb.2 hlb]
    simp only [lowerBounds, normPreimageLowerSet_def, Set.mem_ofPred_eq,
      not_forall, not_le] at hnot_lb
    obtain ⟨s, ⟨ξ, hTξ, rfl⟩, hξ_lt⟩ := hnot_lb
    have hTξ_pos : 0 < ‖T ξ‖ := lt_of_lt_of_le hr hTξ
    have hdt_pos : 0 < d + t := by linarith
    set α : ℝ := r / ((d + t) * ‖T ξ‖)
    have hα_pos : 0 < α := div_pos hr (mul_pos hdt_pos hTξ_pos)
    set x : X := (α : 𝕜) • ξ
    have hx_norm : ‖x‖ ≤ 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hα_pos]
      have h1 : α * ‖ξ‖ = (r / ‖T ξ‖) * (‖ξ‖ / (d + t)) := by
        simp only [α]
        field_simp [hdt_pos.ne', hTξ_pos.ne']
      rw [h1]
      have h2 : r / ‖T ξ‖ ≤ 1 := (div_le_one hTξ_pos).mpr hTξ
      have h3 : ‖ξ‖ / (d + t) ≤ 1 := (div_le_one hdt_pos).mpr hξ_lt.le
      calc
        (r / ‖T ξ‖) * (‖ξ‖ / (d + t)) ≤ 1 * 1 :=
          mul_le_mul h2 h3 (by positivity) zero_le_one
        _ = 1 := mul_one _
    have hTx_norm : ‖T x‖ = r / (d + t) := by
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hα_pos]
      simp only [α]
      field_simp [hdt_pos.ne', hTξ_pos.ne']
    have hTx_le_M : ‖T x‖ ≤ M := hM ⟨x, hx_norm, rfl⟩
    rw [hTx_norm, div_le_iff₀ hdt_pos] at hTx_le_M
    have hMt_bound : M * t < (r - M * d) / 2 := by
      have h1 : M * t = (M / (M + 1)) * ((r - M * d) / 2) := by
        simp only [t]
        field_simp
      rw [h1]
      have hfrac : M / (M + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    linarith

/-- Helper for `prop_apr20p1` `(b) → (c')`: if `T` is normable with `0 < opNormOfLinear T`,
then for every `r > 0`, `r * (opNormOfLinear T)⁻¹` is the greatest lower bound of
`normPreimageLowerSet T r`. -/
private lemma isGLB_normPreimageLower_of_isNormable {T : X →ₗ[𝕜] Y}
    (hT : IsNormable T) (hpos : 0 < opNormOfLinear T) {r : ℝ} (hr : 0 < r) :
    IsGLB (normPreimageLowerSet T r) (r * (opNormOfLinear T)⁻¹) := by
  set N := opNormOfLinear T
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hTx, rfl⟩
    have h1 : r ≤ N * ‖x‖ := hTx.trans (hT.norm_apply_le x)
    rw [mul_inv_le_iff₀ hpos]
    linarith
  · intro L hL
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set s : ℝ := min (N / 2) ((N ^ 2 * ε) / (2 * (r + N * ε)))
    have hs_pos : 0 < s := by
      refine lt_min (by linarith) (div_pos (by positivity) (by positivity))
    have hs_lt_N : s < N := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hNs_pos : 0 < N - s := by linarith
    have hnot_ub : ¬ (N - s ∈ upperBounds (unitBallImageNorms T)) := by
      intro hub
      linarith [hT.isLUB_opNormOfLinear.2 hub]
    simp only [upperBounds, unitBallImageNorms_def, Set.mem_ofPred_eq,
      not_forall, not_le] at hnot_ub
    obtain ⟨u, ⟨ξ₀, hξ₀_le, rfl⟩, hξ₀_gt⟩ := hnot_ub
    have hTξ₀_pos : 0 < ‖T ξ₀‖ := lt_trans hNs_pos hξ₀_gt
    have hξ₀_ne : ξ₀ ≠ 0 := by
      intro h0
      simp [h0] at hTξ₀_pos
    have hξ₀_pos : 0 < ‖ξ₀‖ := norm_pos_iff.mpr hξ₀_ne
    set ξ : X := ((‖ξ₀‖⁻¹ : ℝ) : 𝕜) • ξ₀
    have hξ_norm : ‖ξ‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hξ₀_pos),
        inv_mul_cancel₀ hξ₀_pos.ne']
    have hTξ_gt : N - s < ‖T ξ‖ := by
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hξ₀_pos)]
      have h1 : ‖T ξ₀‖ ≤ ‖ξ₀‖⁻¹ * ‖T ξ₀‖ := by
        calc
          ‖T ξ₀‖ = 1 * ‖T ξ₀‖ := (one_mul _).symm
          _ ≤ ‖ξ₀‖⁻¹ * ‖T ξ₀‖ :=
            mul_le_mul_of_nonneg_right ((one_le_inv₀ hξ₀_pos).mpr hξ₀_le) hTξ₀_pos.le
      linarith
    set α : ℝ := r / (N - s)
    have hα_pos : 0 < α := div_pos hr hNs_pos
    set x : X := (α : 𝕜) • ξ
    have hTx_ge : r ≤ ‖T x‖ := by
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hα_pos]
      have h1 : r < α * ‖T ξ‖ := by
        simp only [α]
        rw [div_mul_eq_mul_div, lt_div_iff₀ hNs_pos]
        nlinarith
      linarith
    have hL_le : L ≤ ‖x‖ := hL ⟨x, hTx_ge, rfl⟩
    have hx_eq : ‖x‖ = r / (N - s) := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hα_pos, hξ_norm, mul_one]
    have hdiv_lt : r / (N - s) < r * N⁻¹ + ε := by
      rw [div_lt_iff₀ hNs_pos]
      have hs_le : s ≤ (N ^ 2 * ε) / (2 * (r + N * ε)) := min_le_right _ _
      have h2 : s * (r + N * ε) ≤ N ^ 2 * ε / 2 := by
        rw [le_div_iff₀ (by positivity)] at hs_le
        linarith
      have h3 : (r * N⁻¹ + ε) * (N - s) = r + N * ε - s * (r * N⁻¹ + ε) := by
        field_simp [hpos.ne']
      have h4 : s * (r * N⁻¹ + ε) = (s * (r + N * ε)) * N⁻¹ := by
        field_simp [hpos.ne']
      rw [h3, h4]
      have h5 : (s * (r + N * ε)) * N⁻¹ ≤ (N ^ 2 * ε / 2) * N⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hpos.le)
      have h6 : (N ^ 2 * ε / 2) * N⁻¹ = N * ε / 2 := by
        field_simp [hpos.ne']
      have hNε : 0 < N * ε := mul_pos hpos hε
      linarith
    linarith

/-- **Proposition `apr20p1`** (with repaired condition `(c')` requiring `0 < δ_r`): for a linear
mapping `T : X →ₗ[𝕜] Y` between normed spaces over `𝕜`, the following are equivalent:
- `(a)` there exists `r > 0` such that `δ_r = inf { ‖x‖ | r ≤ ‖T x‖ }` exists and is positive;
- `(b)` `T` is normable with strictly positive operator norm;
- `(c')` for every `r > 0`, `δ_r = inf { ‖x‖ | r ≤ ‖T x‖ }` exists and is positive.
Moreover, whenever these hold, `opNormOfLinear T = r * δ_r⁻¹` for every `r > 0`. -/
theorem prop_apr20p1 (T : X →ₗ[𝕜] Y) :
    ((∃ r > 0, hasPosInfNormPreimageLower T r) ↔ (IsNormable T ∧ 0 < opNormOfLinear T)) ∧
    ((IsNormable T ∧ 0 < opNormOfLinear T) ↔ (∀ r > 0, hasPosInfNormPreimageLower T r)) ∧
    ((∃ r > 0, hasPosInfNormPreimageLower T r) →
      ∀ r > 0, ∀ d : ℝ, IsGLB (normPreimageLowerSet T r) d → opNormOfLinear T = r * d⁻¹) := by
  have hab : (∃ r > 0, hasPosInfNormPreimageLower T r) →
      (IsNormable T ∧ 0 < opNormOfLinear T) := by
    rintro ⟨r, hr, d, hd, hglb⟩
    have hlub := isLUB_unitBall_of_isGLB_normPreimageLower hr hd hglb
    have heq : opNormOfLinear T = r * d⁻¹ := by
      rw [opNormOfLinear_def]
      exact hlub.csSup_eq (unitBallImageNorms_nonempty T)
    exact ⟨⟨r * d⁻¹, hlub⟩, by rw [heq]; positivity⟩
  have hbc : (IsNormable T ∧ 0 < opNormOfLinear T) →
      (∀ r > 0, hasPosInfNormPreimageLower T r) := by
    rintro ⟨hT, hpos⟩ r hr
    exact ⟨r * (opNormOfLinear T)⁻¹, by positivity,
      isGLB_normPreimageLower_of_isNormable hT hpos hr⟩
  have hca : (∀ r > 0, hasPosInfNormPreimageLower T r) →
      (∃ r > 0, hasPosInfNormPreimageLower T r) :=
    fun h ↦ ⟨1, zero_lt_one, h 1 zero_lt_one⟩
  refine ⟨⟨hab, fun h ↦ hca (hbc h)⟩, ⟨hbc, fun h ↦ hab (hca h)⟩, ?_⟩
  rintro h r hr d hglb
  obtain ⟨hT, hpos⟩ := hab h
  have hd_eq : d = r * (opNormOfLinear T)⁻¹ :=
    hglb.unique (isGLB_normPreimageLower_of_isNormable hT hpos hr)
  rw [hd_eq, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

end NormabilityCharacterization

end

end Papers.arxiv_2604_26259
