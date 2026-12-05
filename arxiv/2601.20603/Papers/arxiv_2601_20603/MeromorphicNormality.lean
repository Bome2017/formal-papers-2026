module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter V Dovbush, Steven G Krantz, "A
   Canonical Characterization of Normal Functions", arXiv:2601.20603,
   https://arxiv.org/abs/2601.20603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20603.SphericalDerivative
public import Papers.arxiv_2601_20603.SphericalMetric
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Group

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.AutomorphismIsometry

/-!
# Marty's Theorem for Meromorphic Families, Yosida Class (A), and Normal Meromorphic Functions

Formalizes the one-variable meromorphic normality results of Section 1 of Peter V. Dovbush and
Steven G. Krantz, *A Canonical Characterization of Normal Functions* (`arXiv:2601.20603`,
`separate-normality.tex`):

1. **Marty's theorem for meromorphic families
   (`isSphericalNormalOn_meromorphic_iff_locally_bounded`)**:
   a family of meromorphic functions on an open set `U ⊆ ℂ` is normal in `C(U, OnePoint ℂ)` iff
   `sphericalMu` is uniformly bounded on every compact subset of `U`.
2. **Yosida class `(A)`, disc translates, and invariant families**:
   `IsYosidaClassA`, `discTranslate`, `IsInvariantMeromorphicFamily`,
   and `IsNormalMeromorphic`, together with `_def`/`_apply`/`_iff` APIs,
   `discTranslate_zero_pi`, and equivalence with `TauCeti.unitDiscAut`.
3. **Yosida–Noshiro and Lehto–Virtanen–Hayman characterizations**:
   `isYosidaClassA_iff_exists_bound`, `isYosidaClassA_iff_analyticAt_bound`,
   `isSphericalNormalOn_invariant_iff_bound_zero`,
   `isSphericalNormalOn_invariant_iff_analyticAt_bound_zero`,
   `isNormalMeromorphic_iff_bound`, `isNormalMeromorphic_iff_analyticAt_bound`,
   and `isNormalMeromorphic_iff_isYosidaClassA`.
4. **Concrete witnesses on `ball (0 : ℂ) 1`**:
   `z ↦ (z - 2⁻¹)⁻¹` is normal meromorphic (and in class `(A)`) with a pole at
   `2⁻¹ ∈ ball (0 : ℂ) 1`, explicit invariant normal bound families are inhabited, and
   `z ↦ Complex.exp (Complex.I / (1 - z))` is holomorphic on `ball (0 : ℂ) 1` yet not normal
   meromorphic.

## Main declarations

* `tendsto_sphericalChordalDist_div_dist_nhdsNE`,
  `lipschitzOnWith_spherical_of_sphericalMu_le`,
  `isSphericalNormalOn_meromorphic_iff_locally_bounded`
* `discTranslate`, `discTranslate_def`, `discTranslate_apply`,
  `discTranslate_zero_pi`, `discTranslate_eq_unitDiscStandardAutomorphism`,
  `exists_mem_unitDiscAut_discTranslate_eq`,
  `exists_discTranslate_eq_of_mem_unitDiscAut`
* `IsYosidaClassA`, `isYosidaClassA_def`, `isYosidaClassA_iff`,
  `IsInvariantMeromorphicFamily`, `isInvariantMeromorphicFamily_def`,
  `isInvariantMeromorphicFamily_iff`, `IsNormalMeromorphic`,
  `isNormalMeromorphic_def`, `isNormalMeromorphic_iff`
* `isYosidaClassA_iff_exists_bound`, `isYosidaClassA_iff_analyticAt_bound`,
  `isSphericalNormalOn_invariant_iff_bound_zero`,
  `isSphericalNormalOn_invariant_iff_analyticAt_bound_zero`,
  `isNormalMeromorphic_iff_bound`, `isNormalMeromorphic_iff_analyticAt_bound`,
  `isNormalMeromorphic_iff_isYosidaClassA`
* `isNormalMeromorphic_inv_sub_half`, `isYosidaClassA_inv_sub_half`,
  `not_isNormalMeromorphic_exp_I_div_one_sub`,
  `not_isYosidaClassA_exp_I_div_one_sub`

## Source correspondence

Corresponds to `separate-normality.tex` (`arXiv:2601.20603v2`,
Section 1):
* `lines 88–95` (Yosida class `(A)`): `IsYosidaClassA`.
* `lines 99–111` (Theorem 1.1, , and Remark 1.2):
  `isYosidaClassA_iff_exists_bound`, `isYosidaClassA_iff_analyticAt_bound`.
* Supporting Marty criterion for meromorphic families:
  `isSphericalNormalOn_meromorphic_iff_locally_bounded`.
* `lines 118–140` (disc automorphisms, translates, Hayman invariant families, Lehto–Virtanen
  normal meromorphic functions): `discTranslate`, `discTranslate_zero_pi`,
  `IsInvariantMeromorphicFamily`, `IsNormalMeromorphic`.
* `lines 142–155` (Theorem 1.3, , eq. `(1.1)`):
  `isSphericalNormalOn_invariant_iff_bound_zero`,
  `isSphericalNormalOn_invariant_iff_analyticAt_bound_zero`,
  `isNormalMeromorphic_iff_bound`, `isNormalMeromorphic_iff_isYosidaClassA`.

## Formalization notes

In `separate-normality.tex` (`arXiv:2601.20603v2`), `lines 88–106`
state Yosida class `(A)` for a meromorphic function `f` in terms of Montel normality, while
Remark 1.2 (`lines 108–111`) notes that the spherical metric on the range (`OnePoint ℂ`) is
invoked; for meromorphic functions with poles, spherical normality in `C(U, OnePoint ℂ)` is the
intended notion. Similarly, the expression `(1 - |z|^2) |f'(z)| / (1 + |f(z)|^2)` at poles in
`lines 103` and `151` is interpreted via its removable limit `sphericalMu f (ball 0 1) z / 2`.
-/

@[expose] public section

namespace Papers.arxiv_2601_20603

open BoundedContinuousFunction Complex Filter Metric OnePoint Set
open scoped ComplexConjugate NNReal Topology

section MartyMeromorphic

private lemma sqrt_one_add_inv_sq_mul_self {r : ℝ} (hr : 0 < r) :
    Real.sqrt (1 + r⁻¹ ^ 2) * r = Real.sqrt (1 + r ^ 2) := by
  calc
    Real.sqrt (1 + r⁻¹ ^ 2) * r = Real.sqrt (1 + r⁻¹ ^ 2) * Real.sqrt (r ^ 2) := by
      rw [Real.sqrt_sq hr.le]
    _ = Real.sqrt ((1 + r⁻¹ ^ 2) * r ^ 2) := (Real.sqrt_mul (by positivity) _).symm
    _ = Real.sqrt (1 + r ^ 2) := by congr 1; field_simp [hr.ne']; ring

/-- Along `𝓝[≠] a`, the ratio `sphericalChordalDist (meromorphicToSphere f U a)
(meromorphicToSphere f U z) / dist a z` converges to `sphericalMu f U a`. -/
theorem tendsto_sphericalChordalDist_div_dist_nhdsNE {f : ℂ → ℂ} {U : Set ℂ} {a : ℂ}
    (hU : IsOpen U) (hf : MeromorphicOn f U) (ha : a ∈ U) :
    Tendsto
      (fun z ↦ sphericalChordalDist (meromorphicToSphere f U a)
        (meromorphicToSphere f U z) / dist a z)
      (𝓝[≠] a) (𝓝 (sphericalMu f U a)) := by
  rcases le_or_gt 0 (meromorphicOrderAt f a) with hnonneg | hneg
  · let g : ℂ → ℂ := toMeromorphicNFOn f U
    have hnf : MeromorphicNFAt g a := meromorphicNFOn_toMeromorphicNFOn f U ha
    have hga : AnalyticAt ℂ g a := by
      rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt,
        meromorphicOrderAt_toMeromorphicNFOn hf ha]
      exact hnonneg
    have hlim_slope : Tendsto (fun z ↦ ‖slope g a z‖) (𝓝[≠] a) (𝓝 ‖deriv g a‖) :=
      (hasDerivAt_iff_tendsto_slope.mp hga.differentiableAt.hasDerivAt).norm
    have hlim_den : Tendsto (fun z ↦ Real.sqrt ((1 + ‖g a‖ ^ 2) * (1 + ‖g z‖ ^ 2)))
        (𝓝[≠] a) (𝓝 (1 + ‖g a‖ ^ 2)) := by
      have hcont : ContinuousAt
          (fun z ↦ Real.sqrt ((1 + ‖g a‖ ^ 2) * (1 + ‖g z‖ ^ 2))) a :=
        (continuousAt_const.mul (continuousAt_const.add (hga.continuousAt.norm.pow 2))).sqrt
      have hval : Real.sqrt ((1 + ‖g a‖ ^ 2) * (1 + ‖g a‖ ^ 2)) = 1 + ‖g a‖ ^ 2 :=
        Real.sqrt_mul_self (by positivity)
      simpa [hval] using hcont.continuousWithinAt.tendsto
    have hlim : Tendsto
        (fun z ↦ 2 * ‖slope g a z‖ / Real.sqrt ((1 + ‖g a‖ ^ 2) * (1 + ‖g z‖ ^ 2)))
        (𝓝[≠] a) (𝓝 (sphericalMu f U a)) := by
      rw [sphericalMu_apply_of_nonneg_order hnonneg]
      exact (hlim_slope.const_mul 2).div hlim_den (by positivity)
    have hev : (fun z ↦ sphericalChordalDist (meromorphicToSphere f U a)
          (meromorphicToSphere f U z) / dist a z) =ᶠ[𝓝[≠] a]
        fun z ↦ 2 * ‖slope g a z‖ / Real.sqrt ((1 + ‖g a‖ ^ 2) * (1 + ‖g z‖ ^ 2)) := by
      filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds hga.eventually_analyticAt,
        nhdsWithin_le_nhds (hU.mem_nhds ha)] with z hza hgz hzU
      have hordz : 0 ≤ meromorphicOrderAt f z := by
        rw [← meromorphicOrderAt_toMeromorphicNFOn hf hzU]; exact hgz.meromorphicOrderAt_nonneg
      rw [meromorphicToSphere_apply_of_nonneg_order hnonneg,
        meromorphicToSphere_apply_of_nonneg_order hordz]
      change sphericalChordalDist (g a : OnePoint ℂ) (g z : OnePoint ℂ) / dist a z = _
      rw [sphericalChordalDist_coe_coe, slope_def_field, norm_div, norm_sub_rev (g z) (g a),
        norm_sub_rev z a, dist_eq_norm]
      have hza_pos : 0 < ‖a - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hza))
      field_simp [hza_pos.ne']
    exact hlim.congr' hev.symm
  · let h : ℂ → ℂ := toMeromorphicNFOn f⁻¹ U
    have hpos_inv : 0 < meromorphicOrderAt f⁻¹ a := by
      lift meromorphicOrderAt f a to ℤ using hneg.ne_top with m hm
      rw [meromorphicOrderAt_inv, ← hm, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      exact WithTop.coe_lt_coe.mpr (neg_pos.mpr (WithTop.coe_lt_coe.mp (hm ▸ hneg)))
    have hnf : MeromorphicNFAt h a := meromorphicNFOn_toMeromorphicNFOn f⁻¹ U ha
    have hha : AnalyticAt ℂ h a := by
      rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt,
        meromorphicOrderAt_toMeromorphicNFOn hf.inv ha]
      exact hpos_inv.le
    have hha0 : h a = 0 := by
      by_contra hnz
      have hord0 : meromorphicOrderAt h a = 0 := hnf.meromorphicOrderAt_eq_zero_iff.mpr hnz
      rw [meromorphicOrderAt_toMeromorphicNFOn hf.inv ha] at hord0
      exact hpos_inv.ne' hord0
    have hlim_slope : Tendsto (fun z ↦ ‖slope h a z‖) (𝓝[≠] a) (𝓝 ‖deriv h a‖) :=
      (hasDerivAt_iff_tendsto_slope.mp hha.differentiableAt.hasDerivAt).norm
    have hlim_den : Tendsto (fun z ↦ Real.sqrt (1 + ‖h z‖ ^ 2)) (𝓝[≠] a) (𝓝 1) := by
      have hcont : ContinuousAt (fun z ↦ Real.sqrt (1 + ‖h z‖ ^ 2)) a :=
        (continuousAt_const.add (hha.continuousAt.norm.pow 2)).sqrt
      simpa [hha0] using hcont.continuousWithinAt.tendsto
    have hlim : Tendsto (fun z ↦ 2 * ‖slope h a z‖ / Real.sqrt (1 + ‖h z‖ ^ 2))
        (𝓝[≠] a) (𝓝 (sphericalMu f U a)) := by
      rw [sphericalMu_apply_of_neg_order hneg]
      have h0 : Tendsto (fun z ↦ 2 * ‖slope h a z‖ / Real.sqrt (1 + ‖h z‖ ^ 2))
          (𝓝[≠] a) (𝓝 (2 * ‖deriv h a‖ / 1)) :=
        (hlim_slope.const_mul 2).div hlim_den one_ne_zero
      rwa [div_one] at h0
    have hev : (fun z ↦ sphericalChordalDist (meromorphicToSphere f U a)
          (meromorphicToSphere f U z) / dist a z) =ᶠ[𝓝[≠] a]
        fun z ↦ 2 * ‖slope h a z‖ / Real.sqrt (1 + ‖h z‖ ^ 2) := by
      have hevh : h =ᶠ[𝓝[≠] a] f⁻¹ := hf.inv.toMeromorphicNFOn_eq_self_on_nhdsNE ha
      have hfan := (hf a ha).eventually_analyticAt
      have hfnz := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf a ha)).mp hneg.ne_top
      filter_upwards [hevh, hfan, hfnz, eventually_mem_nhdsWithin] with z hhz hfz hnz hza
      change h z = (f z)⁻¹ at hhz
      have hhz_pos : 0 < ‖h z‖ := norm_pos_iff.mpr (by rw [hhz]; exact inv_ne_zero hnz)
      rw [meromorphicToSphere_apply_of_neg_order hneg,
        meromorphicToSphere_eq_coe_of_analyticAt hf hfz, sphericalChordalDist_infty_coe,
        show f z = (h z)⁻¹ by rw [hhz, inv_inv], norm_inv, slope_def_field, norm_div, hha0,
        sub_zero, dist_eq_norm, norm_sub_rev z a]
      have hza_pos : 0 < ‖a - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hza))
      have hsq := sqrt_one_add_inv_sq_mul_self hhz_pos
      rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
      calc
        2 * Real.sqrt (1 + ‖h z‖ ^ 2)
          = 2 * (Real.sqrt (1 + ‖h z‖⁻¹ ^ 2) * ‖h z‖) := by rw [hsq]
        _ = 2 * (‖h z‖ / ‖a - z‖) * (Real.sqrt (1 + ‖h z‖⁻¹ ^ 2) * ‖a - z‖) := by
            field_simp [hza_pos.ne']
    exact hlim.congr' hev.symm

/-- If `f` is meromorphic on open `U ⊆ ℂ` and `sphericalMu f U ≤ M` on a convex subset `X ⊆ U`
with `0 ≤ M`, then `OnePoint.homeomorphSphere ∘ meromorphicToSphere f U` is `M`-Lipschitz on
`X`. -/
theorem lipschitzOnWith_spherical_of_sphericalMu_le {f : ℂ → ℂ} {U X : Set ℂ}
    (hU : IsOpen U) (hf : MeromorphicOn f U) (hXU : X ⊆ U) (hX : Convex ℝ X)
    {M : ℝ} (hM : 0 ≤ M) (hle : ∀ z ∈ X, sphericalMu f U z ≤ M) :
    LipschitzOnWith M.toNNReal (OnePoint.homeomorphSphere ∘ meromorphicToSphere f U) X := by
  refine lipschitzOnWith_of_convex_forall_locally_le hX hM fun μ hμ x hx ↦ ?_
  have hev := (tendsto_sphericalChordalDist_div_dist_nhdsNE hU hf (hXU hx)).eventually
    (gt_mem_nhds ((hle x hx).trans_lt hμ))
  rw [eventually_nhdsWithin_iff] at hev ⊢
  filter_upwards [hev] with z hz _
  change dist (OnePoint.homeomorphSphere (meromorphicToSphere f U x))
      (OnePoint.homeomorphSphere (meromorphicToSphere f U z)) ≤ μ * dist x z
  rw [← sphericalChordalDist_apply]
  rcases eq_or_ne z x with rfl | hzx
  · simp
  · exact ((div_lt_iff₀ (dist_pos.mpr hzx.symm)).mp (hz hzx)).le

private def cantorSeq
    (θ : ℕ → ∀ ψ : ℕ → ℕ, StrictMono ψ → { f : ℕ → ℕ // StrictMono f }) :
    ℕ → { f : ℕ → ℕ // StrictMono f }
  | 0 => ⟨id, strictMono_id⟩
  | m + 1 =>
    let prev := cantorSeq θ m
    let step := θ m prev.1 prev.2
    ⟨prev.1 ∘ step.1, prev.2.comp step.2⟩

private def cantorTail
    (θ : ℕ → ∀ ψ : ℕ → ℕ, StrictMono ψ → { f : ℕ → ℕ // StrictMono f })
    (m : ℕ) : ℕ → { f : ℕ → ℕ // StrictMono f }
  | 0 => ⟨id, strictMono_id⟩
  | d + 1 =>
    let cur := cantorSeq θ (m + d)
    let step := θ (m + d) cur.1 cur.2
    let prev := cantorTail θ m d
    ⟨prev.1 ∘ step.1, prev.2.comp step.2⟩

private lemma cantorSeq_add_eq
    (θ : ℕ → ∀ ψ : ℕ → ℕ, StrictMono ψ → { f : ℕ → ℕ // StrictMono f }) (m d : ℕ) :
    ∀ k, (cantorSeq θ (m + d)).1 k = (cantorSeq θ m).1 ((cantorTail θ m d).1 k) := by
  induction d with
  | zero => intro k; rfl
  | succ d ih =>
    intro k
    exact ih _

private lemma cantor_diagonal {α : Type*} (a : ℕ → α) (P : ℕ → (ℕ → α) → Prop)
    (hstep : ∀ m (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ P m (fun k ↦ a (ψ (θ k))))
    (hsub : ∀ m s (θ : ℕ → ℕ), StrictMono θ → P m s → P m (s ∘ θ))
    (hshift : ∀ m s N, P m (fun k ↦ s (k + N)) → P m s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P m (fun k ↦ a (φ k)) := by
  choose θ_fn hθ_mono hθ_P using hstep
  let θ : ℕ → ∀ ψ : ℕ → ℕ, StrictMono ψ → { f : ℕ → ℕ // StrictMono f } :=
    fun m ψ hψ ↦ ⟨θ_fn m ψ hψ, hθ_mono m ψ hψ⟩
  let φ : ℕ → ℕ := fun n ↦ (cantorSeq θ n).1 n
  have hφ_succ : ∀ n, φ n < φ (n + 1) := fun n ↦ by
    have hle := (θ n (cantorSeq θ n).1 (cantorSeq θ n).2).2.id_le (n + 1)
    exact (cantorSeq θ n).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle)
  refine ⟨φ, strictMono_nat_of_lt_succ hφ_succ, fun m ↦ ?_⟩
  let β : ℕ → ℕ := fun k ↦ (cantorTail θ (m + 1) k).1 (m + 1 + k)
  have hβ_mono : StrictMono β := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    change (cantorTail θ (m + 1) k).1 (m + 1 + k) <
      (cantorTail θ (m + 1) k).1
        ((θ (m + 1 + k) (cantorSeq θ (m + 1 + k)).1
          (cantorSeq θ (m + 1 + k)).2).1 (m + 1 + (k + 1)))
    have hle :=
      (θ (m + 1 + k) (cantorSeq θ (m + 1 + k)).1 (cantorSeq θ (m + 1 + k)).2).2.id_le
        (m + 1 + (k + 1))
    exact (cantorTail θ (m + 1) k).2 (Nat.lt_of_lt_of_le (Nat.lt_add_one _) hle)
  have hP_m1 : P m (fun k ↦ a ((cantorSeq θ (m + 1)).1 k)) :=
    hθ_P m (cantorSeq θ m).1 (cantorSeq θ m).2
  have hP_comp : P m (fun k ↦ a ((cantorSeq θ (m + 1)).1 (β k))) :=
    hsub m _ β hβ_mono hP_m1
  have heq : (fun k ↦ a (φ (k + (m + 1)))) = fun k ↦ a ((cantorSeq θ (m + 1)).1 (β k)) := by
    funext k
    dsimp only [φ, β]
    rw [show k + (m + 1) = m + 1 + k by omega, cantorSeq_add_eq]
  rw [← heq] at hP_comp
  exact hshift m (fun k ↦ a (φ k)) (m + 1) hP_comp

private lemma exists_rat_closedBall_cover {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ (c : ℕ → ℂ) (r : ℕ → ℝ), (∀ m, 0 < r m) ∧ (∀ m, closedBall (c m) (r m) ⊆ U) ∧
      U ⊆ ⋃ m, ball (c m) (r m) := by
  classical
  let T := { p : (ℚ × ℚ) × ℚ // (0 : ℝ) < p.2 ∧
    closedBall (((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) : ℂ) p.2 ⊆ U }
  have hz_mem : ∀ z ∈ U, ∃ p : T, z ∈ ball (((p.1.1.1 : ℝ) + (p.1.1.2 : ℝ) * I) : ℂ) p.1.2 := by
    intro z hzU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (show z.re - δ / 6 < z.re + δ / 6 by linarith)
    obtain ⟨q₂, hq₂l, hq₂r⟩ := exists_rat_btwn (show z.im - δ / 6 < z.im + δ / 6 by linarith)
    obtain ⟨r, hrl, hrr⟩ := exists_rat_btwn (show δ / 3 < 2 * δ / 3 by linarith)
    let c : ℂ := ((q₁ : ℝ) + (q₂ : ℝ) * I : ℂ)
    have hcz : ‖z - c‖ < δ / 3 := by
      have hre : |z.re - q₁| < δ / 6 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have him : |z.im - q₂| < δ / 6 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have hle : ‖z - c‖ ≤ |z.re - q₁| + |z.im - q₂| := by
        calc
          ‖z - c‖ ≤ |(z - c).re| + |(z - c).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |z.re - q₁| + |z.im - q₂| := by simp [c]
      linarith
    have hsub : closedBall c r ⊆ U := fun w hw ↦ hball <| mem_ball.mpr <| by
      have hwc : dist w c ≤ r := mem_closedBall.mp hw
      have hcz_dist : dist c z < δ / 3 := by rwa [dist_comm, dist_eq_norm]
      linarith [dist_triangle w c z]
    refine ⟨⟨((q₁, q₂), r), by linarith, hsub⟩, ?_⟩
    rw [mem_ball, dist_eq_norm]
    exact hcz.trans hrl
  obtain ⟨z₀, hz₀⟩ := hUne
  obtain ⟨p₀, _⟩ := hz_mem z₀ hz₀
  have : Nonempty T := ⟨p₀⟩
  obtain ⟨idx, hidx⟩ := exists_surjective_nat T
  refine ⟨fun m ↦ ((idx m).1.1.1 : ℝ) + ((idx m).1.1.2 : ℝ) * I, fun m ↦ (idx m).1.2,
    fun m ↦ (idx m).2.1, fun m ↦ (idx m).2.2, fun z hzU ↦ ?_⟩
  obtain ⟨p, hp⟩ := hz_mem z hzU
  obtain ⟨m, rfl⟩ := hidx p
  exact mem_iUnion.mpr ⟨m, hp⟩

private lemma spherical_lipschitz_subseq {U : Set ℂ} (hU : IsOpen U) {ℱ : Set (ℂ → ℂ)}
    (hℱ : ∀ f ∈ ℱ, MeromorphicOn f U)
    (hloc : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ f ∈ ℱ, ∀ z ∈ K, sphericalMu f U z ≤ M)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, f n ∈ ℱ) {c : ℂ} {r : ℝ}
    (hsub : closedBall c r ⊆ U) (ψ : ℕ → ℕ) :
    ∃ (θ : ℕ → ℕ) (g : closedBall c r → OnePoint ℂ),
      StrictMono θ ∧ Continuous g ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ z : closedBall c r,
        sphericalChordalDist (meromorphicToSphere (f (ψ (θ k))) U z) (g z) < ε := by
  let K : Set ℂ := closedBall c r
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall c r)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨M₀, hM₀⟩ := hloc K hsub (isCompact_closedBall c r)
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hMle : ∀ n, ∀ z ∈ K, sphericalMu (f n) U z ≤ M :=
    fun n z hz ↦ (hM₀ (f n) (hf n) z hz).trans (le_max_left _ _)
  let u : ℕ → K →ᵇ S := fun n ↦
    let hlip := lipschitzOnWith_spherical_of_sphericalMu_le hU (hℱ _ (hf n)) hsub
      (convex_closedBall c r) hM (hMle n)
    mkOfCompact ⟨fun z : K ↦ OnePoint.homeomorphSphere (meromorphicToSphere (f n) U z),
      hlip.continuousOn.domRestrict⟩
  let A : Set (K →ᵇ S) := { g | LipschitzWith M.toNNReal g }
  have hA_closed : IsClosed A := by
    have hEq : A = ⋂ (x : K) (y : K),
        { g : K →ᵇ S | dist (g x) (g y) ≤ (M.toNNReal : ℝ) * dist x y } := by
      ext g; simp only [A, Set.mem_ofPred_eq, mem_iInter, lipschitzWith_iff_dist_le_mul]
    rw [hEq]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le
      ((lipschitz_eval_const x).continuous.dist (lipschitz_eval_const y).continuous)
      continuous_const
  have hA_equi : Equicontinuous ((↑) : A → K → S) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ (M.toNNReal : ℝ) * t) ?_ _
      fun _ _ g ↦ g.2.dist_le_mul _ _
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (M.toNNReal : ℝ)
  have hu_mem : ∀ k, u (ψ k) ∈ A := fun k ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hlip := lipschitzOnWith_spherical_of_sphericalMu_le hU (hℱ _ (hf (ψ k))) hsub
      (convex_closedBall c r) hM (hMle (ψ k))
    simp only [u, mkOfCompact_apply, Subtype.dist_eq]
    exact hlip.dist_le_mul x.1 x.2 y.1 y.2
  obtain ⟨g₀, -, θ, hθ, hg₀⟩ := (arzela_ascoli₁ A hA_closed hA_equi).tendsto_subseq hu_mem
  refine ⟨θ, fun z ↦ OnePoint.homeomorphSphere.symm (g₀ z), hθ,
    OnePoint.homeomorphSphere.symm.continuous.comp g₀.continuous, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg₀ ε hε
  refine eventually_atTop.mpr ⟨N, fun k hk z ↦ ?_⟩
  rw [sphericalChordalDist_apply, OnePoint.homeomorphSphere.apply_symm_apply]
  exact (dist_coe_le_dist z).trans_lt (hN k hk)

private lemma sphericalChordalDist_inv_zero {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : MeromorphicOn f U) (hz : z ∈ U) (hord : meromorphicOrderAt f z ≠ ⊤) :
    sphericalChordalDist (meromorphicToSphere f⁻¹ U z) ((0 : ℂ) : OnePoint ℂ) =
      sphericalChordalDist (meromorphicToSphere f U z) ∞ := by
  rw [meromorphicToSphere_inv hf hz hord]
  induction h : meromorphicToSphere f U z using OnePoint.rec with
  | infty => simp
  | coe w =>
    by_cases hw : w = 0
    · simp [hw, sphericalChordalDist_coe_infty, sphericalChordalDist_infty_coe]
    · simp only [OnePoint.elim_some, hw, ↓reduceIte]
      rw [sphericalChordalDist_coe_coe, sphericalChordalDist_coe_infty]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hsq := sqrt_one_add_inv_sq_mul_self hw_pos
      rw [sub_zero, norm_inv, norm_zero, zero_pow two_ne_zero, add_zero, mul_one,
        div_eq_div_iff (by positivity) (by positivity)]
      calc
        2 * ‖w‖⁻¹ * Real.sqrt (1 + ‖w‖ ^ 2)
          = 2 * ‖w‖⁻¹ * (Real.sqrt (1 + ‖w‖⁻¹ ^ 2) * ‖w‖) := by rw [hsq]
        _ = 2 * Real.sqrt (1 + ‖w‖⁻¹ ^ 2) * (‖w‖⁻¹ * ‖w‖) := by ring
        _ = 2 * Real.sqrt (1 + ‖w‖⁻¹ ^ 2) := by rw [inv_mul_cancel₀ hw_pos.ne', mul_one]

private lemma eventually_sphericalMu_le_of_bounded_away_from_infty {U : Set ℂ}
    {f : ℕ → ℂ → ℂ} (hf : ∀ k, MeromorphicOn (f k) U) {z : ℕ → ℂ} {z₀ : ℂ}
    (hz : Tendsto z atTop (𝓝 z₀)) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hsub : closedBall z₀ r ⊆ U)
    (haway : ∀ᶠ k in atTop, ∀ w ∈ closedBall z₀ r,
      δ ≤ sphericalChordalDist (meromorphicToSphere (f k) U w) ∞) :
    ∃ C : ℝ, ∀ᶠ k in atTop, sphericalMu (f k) U (z k) ≤ C := by
  refine ⟨16 / (δ * r), ?_⟩
  filter_upwards [haway, hz (ball_mem_nhds z₀ (half_pos hr))] with k hk_away hk_z
  have hnonneg : ∀ w ∈ closedBall z₀ r, 0 ≤ meromorphicOrderAt (f k) w := fun w hw ↦ by
    by_contra hlt
    push Not at hlt
    have hle := hk_away w hw
    rw [meromorphicToSphere_apply_of_neg_order hlt, sphericalChordalDist_self] at hle
    linarith
  let g : ℂ → ℂ := toMeromorphicNFOn (f k) U
  have hball_sub : ball (z k) (r / 2) ⊆ closedBall z₀ r := fun w hw ↦
    mem_closedBall.mpr (by linarith [dist_triangle w (z k) z₀, mem_ball.mp hw, mem_ball.mp hk_z])
  have hg_diff : DifferentiableOn ℂ g (ball (z k) (r / 2)) := fun w hw ↦ by
    have hw_cl := hball_sub hw
    have hnf : MeromorphicNFAt g w := meromorphicNFOn_toMeromorphicNFOn (f k) U (hsub hw_cl)
    have hord : 0 ≤ meromorphicOrderAt g w := by
      rw [meromorphicOrderAt_toMeromorphicNFOn (hf k) (hsub hw_cl)]; exact hnonneg w hw_cl
    exact (hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp hord).differentiableWithinAt
  have hg_bound : ∀ w ∈ closedBall z₀ r, ‖g w‖ ≤ 2 / δ := fun w hw ↦ by
    have hdist : δ ≤ sphericalChordalDist (g w : OnePoint ℂ) ∞ := by
      simpa [g, meromorphicToSphere_apply_of_nonneg_order (hnonneg w hw)] using hk_away w hw
    rw [sphericalChordalDist_coe_infty, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))] at hdist
    have hsqrt : Real.sqrt (1 + ‖g w‖ ^ 2) ≤ 2 / δ := (le_div_iff₀' hδ).mpr hdist
    have hsq : 1 + ‖g w‖ ^ 2 ≤ (2 / δ) ^ 2 := by
      calc 1 + ‖g w‖ ^ 2 = Real.sqrt (1 + ‖g w‖ ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (2 / δ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by linarith)
  have hz_cl : z k ∈ closedBall z₀ r := mem_closedBall.mpr (by linarith [mem_ball.mp hk_z])
  have hmaps : MapsTo g (ball (z k) (r / 2)) (closedBall (g (z k)) (4 / δ)) := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖g w - g (z k)‖ ≤ ‖g w‖ + ‖g (z k)‖ := norm_sub_le _ _
      _ ≤ 2 / δ + 2 / δ := add_le_add (hg_bound w (hball_sub hw)) (hg_bound (z k) hz_cl)
      _ = 4 / δ := by ring
  have hderiv := Complex.norm_deriv_le_div_of_mapsTo_ball hg_diff hmaps (half_pos hr)
  rw [sphericalMu_apply_of_nonneg_order (hnonneg (z k) hz_cl)]
  calc
    2 * ‖deriv g (z k)‖ / (1 + ‖g (z k)‖ ^ 2) ≤ 2 * ‖deriv g (z k)‖ :=
      div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    _ ≤ 2 * ((4 / δ) / (r / 2)) := mul_le_mul_of_nonneg_left hderiv zero_le_two
    _ = 16 / (δ * r) := by field_simp [hδ.ne', hr.ne']; ring

private lemma bounded_sphericalMu_of_spherical_limit {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} (hf : ∀ k, MeromorphicOn (f k) U) {z : ℕ → ℂ} {z₀ : ℂ}
    (hz : Tendsto z atTop (𝓝 z₀)) (hz₀ : z₀ ∈ U) {G : ℂ → OnePoint ℂ}
    (hG_at : ContinuousAt G z₀)
    (hG_conv : ∀ K ⊆ U, IsCompact K → ∀ ε > 0,
      ∀ᶠ k in atTop, ∀ w ∈ K, sphericalChordalDist (meromorphicToSphere (f k) U w) (G w) < ε) :
    ∃ C : ℝ, ∀ᶠ k in atTop, sphericalMu (f k) U (z k) ≤ C := by
  by_cases hG_inf : G z₀ = ∞
  · have hev_G : ∀ᶠ w in 𝓝 z₀, sphericalChordalDist (G w) ∞ < 1 / 4 := by
      have hcont : ContinuousAt (fun w ↦ sphericalChordalDist (G w) ∞) z₀ := by
        simp_rw [sphericalChordalDist_apply]
        exact (OnePoint.homeomorphSphere.continuous.continuousAt.comp hG_at).dist
          continuousAt_const
      have hval : sphericalChordalDist (G z₀) ∞ < 1 / 4 := by
        rw [hG_inf, sphericalChordalDist_self]; norm_num
      exact hcont.eventually (gt_mem_nhds hval)
    obtain ⟨r, hr, hball_U⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    obtain ⟨r₁, hr₁, hball_G⟩ := Metric.mem_nhds_iff.mp hev_G
    let ρ : ℝ := min (r / 2) (r₁ / 2)
    have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hr₁)
    have hρ_U : closedBall z₀ ρ ⊆ U :=
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))).trans hball_U
    have hρ_G : closedBall z₀ ρ ⊆ ball z₀ r₁ :=
      closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁))
    have hev_conv :=
      hG_conv (closedBall z₀ ρ) hρ_U (isCompact_closedBall z₀ ρ) (1 / 4) (by norm_num)
    have hev_near : ∀ᶠ k in atTop, ∀ w ∈ closedBall z₀ ρ,
        sphericalChordalDist (meromorphicToSphere (f k) U w) ∞ < 1 / 2 := by
      filter_upwards [hev_conv] with k hk w hw
      have h1 : sphericalChordalDist (meromorphicToSphere (f k) U w) (G w) < 1 / 4 := hk w hw
      have h2 : sphericalChordalDist (G w) ∞ < 1 / 4 := hball_G (hρ_G hw)
      have htri :=
        (sphericalChordalDist_triangle (meromorphicToSphere (f k) U w) (G w) ∞).trans_lt
          (add_lt_add h1 h2)
      exact htri.trans_eq (by norm_num)
    have hev_away : ∀ᶠ k in atTop, ∀ w ∈ closedBall z₀ ρ,
        (3 / 2 : ℝ) ≤ sphericalChordalDist (meromorphicToSphere (f k)⁻¹ U w) ∞ := by
      filter_upwards [hev_near] with k hk w hw
      have hord : meromorphicOrderAt (f k) w ≠ ⊤ := fun htop ↦ by
        have h0 := (meromorphicToSphere_inv_of_order_eq_top (hf k) (hρ_U hw) htop).2
        have hlt := hk w hw
        rw [h0, sphericalChordalDist_coe_infty] at hlt
        norm_num at hlt
      have hinv := sphericalChordalDist_inv_zero (hf k) (hρ_U hw) hord
      have htri := sphericalChordalDist_triangle ((0 : ℂ) : OnePoint ℂ)
        (meromorphicToSphere (f k)⁻¹ U w) ∞
      rw [sphericalChordalDist_comm ((0 : ℂ) : OnePoint ℂ)
        (meromorphicToSphere (f k)⁻¹ U w)] at htri
      have h02 : sphericalChordalDist ((0 : ℂ) : OnePoint ℂ) ∞ = 2 := by
        rw [sphericalChordalDist_coe_infty]; norm_num
      linarith only [hinv, htri, h02, hk w hw]
    obtain ⟨C, hC⟩ := eventually_sphericalMu_le_of_bounded_away_from_infty (fun k ↦ (hf k).inv)
      hz hρ (by norm_num) hρ_U hev_away
    refine ⟨C, ?_⟩
    filter_upwards [hC, hz (hU.mem_nhds hz₀)] with k hk hzk
    rwa [← sphericalMu_inv hU (hf k) hzk]
  · have hpos : 0 < sphericalChordalDist (G z₀) ∞ :=
      lt_of_le_of_ne (sphericalChordalDist_nonneg _ _)
        (Ne.symm fun h ↦ hG_inf (sphericalChordalDist_eq_zero_iff.mp h))
    let ε₀ : ℝ := sphericalChordalDist (G z₀) ∞ / 3
    have hε₀ : 0 < ε₀ := by positivity
    have hev_G : ∀ᶠ w in 𝓝 z₀, sphericalChordalDist (G w) (G z₀) < ε₀ := by
      have hcont : ContinuousAt (fun w ↦ sphericalChordalDist (G w) (G z₀)) z₀ := by
        simp_rw [sphericalChordalDist_apply]
        exact (OnePoint.homeomorphSphere.continuous.continuousAt.comp hG_at).dist
          continuousAt_const
      have hval : sphericalChordalDist (G z₀) (G z₀) < ε₀ := by
        simpa [sphericalChordalDist_self] using hε₀
      exact hcont.eventually (gt_mem_nhds hval)
    obtain ⟨r, hr, hball_U⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    obtain ⟨r₁, hr₁, hball_G⟩ := Metric.mem_nhds_iff.mp hev_G
    let ρ : ℝ := min (r / 2) (r₁ / 2)
    have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hr₁)
    have hρ_U : closedBall z₀ ρ ⊆ U :=
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))).trans hball_U
    have hρ_G : closedBall z₀ ρ ⊆ ball z₀ r₁ :=
      closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁))
    have hev_conv := hG_conv (closedBall z₀ ρ) hρ_U (isCompact_closedBall z₀ ρ) ε₀ hε₀
    have hev_away : ∀ᶠ k in atTop, ∀ w ∈ closedBall z₀ ρ,
        ε₀ ≤ sphericalChordalDist (meromorphicToSphere (f k) U w) ∞ := by
      filter_upwards [hev_conv] with k hk w hw
      have h1 : sphericalChordalDist (meromorphicToSphere (f k) U w) (G w) < ε₀ := hk w hw
      have h2 : sphericalChordalDist (G w) (G z₀) < ε₀ := hball_G (hρ_G hw)
      have htri := sphericalChordalDist_triangle (G z₀) (G w) (meromorphicToSphere (f k) U w)
      have htri' := sphericalChordalDist_triangle (G z₀) (meromorphicToSphere (f k) U w) ∞
      rw [sphericalChordalDist_comm (G z₀) (G w),
        sphericalChordalDist_comm (G w) (meromorphicToSphere (f k) U w)] at htri
      have h3 : 3 * ε₀ = sphericalChordalDist (G z₀) ∞ := by ring
      linarith only [h1, h2, htri, htri', h3]
    exact eventually_sphericalMu_le_of_bounded_away_from_infty hf hz hρ hε₀ hρ_U hev_away

/-- **Marty's theorem for meromorphic families.** On an open set `U ⊆ ℂ`, a family `ℱ` of
functions meromorphic on `U` is spherically normal on `U` if and only if the spherical derivatives
`sphericalMu f U` (`f ∈ ℱ`) are uniformly bounded on every compact subset `K ⊆ U`. -/
theorem isSphericalNormalOn_meromorphic_iff_locally_bounded {U : Set ℂ} (hU : IsOpen U)
    {ℱ : Set (ℂ → ℂ)} (hℱ : ∀ f ∈ ℱ, MeromorphicOn f U) :
    IsSphericalNormalOn ((fun f ↦ meromorphicToSphere f U) '' ℱ) U ↔
      ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ f ∈ ℱ, ∀ z ∈ K, sphericalMu f U z ≤ M := by
  classical
  constructor
  · intro hnorm
    by_contra hnot
    push Not at hnot
    obtain ⟨K, hKU, hK_cpt, hK_unbdd⟩ := hnot
    choose f hf z hz hmu using fun n : ℕ ↦ hK_unbdd n
    obtain ⟨z₀, hz₀_K, ψ, hψ, hz_lim⟩ := hK_cpt.isSeqCompact hz
    obtain ⟨θ, G, hθ, hG_cont, hG_conv⟩ := hnorm (fun k ↦ meromorphicToSphere (f (ψ k)) U)
      fun k ↦ ⟨f (ψ k), hf (ψ k), rfl⟩
    obtain ⟨C, hC⟩ := bounded_sphericalMu_of_spherical_limit hU (fun k ↦ hℱ _ (hf _))
      (hz_lim.comp hθ.tendsto_atTop) (hKU hz₀_K) (hG_cont.continuousAt (hU.mem_nhds (hKU hz₀_K)))
      (fun K' hK'U hK' ε hε ↦ hG_conv K' hK'U hK' ε hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    obtain ⟨k, hkC⟩ := exists_nat_gt (max (N : ℝ) C)
    have hkN : N ≤ k := Nat.le_of_lt (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) hkC))
    have hleC := hN k hkN
    dsimp only [Function.comp_apply] at hleC
    have hlt_mu : (k : ℝ) < sphericalMu (f (ψ (θ k))) U (z (ψ (θ k))) :=
      lt_of_le_of_lt (Nat.cast_le.mpr ((hψ.comp hθ).id_le k)) (hmu (ψ (θ k)))
    have hC_lt : C < k := lt_of_le_of_lt (le_max_right _ _) hkC
    linarith only [hleC, hlt_mu, hC_lt]
  · intro hloc F hF
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · refine ⟨id, fun _ ↦ ∞, strictMono_id, continuousOn_empty _, fun K hK _ _ _ ↦ ?_⟩
      rw [subset_empty_iff.mp hK]; simp
    choose f hf hFeq using hF
    obtain ⟨c, r, hr, hsub, hcover⟩ := exists_rat_closedBall_cover hU hUne
    let P : ℕ → (ℕ → ℂ → OnePoint ℂ) → Prop := fun m s ↦
      ∃ g : closedBall (c m) (r m) → OnePoint ℂ, Continuous g ∧
        ∀ ε > 0, ∀ᶠ k in atTop, ∀ z : closedBall (c m) (r m),
          sphericalChordalDist (s k z) (g z) < ε
    have hstep : ∀ m (ψ : ℕ → ℕ), StrictMono ψ →
        ∃ θ : ℕ → ℕ, StrictMono θ ∧ P m (fun k ↦ F (ψ (θ k))) := by
      intro m ψ _
      obtain ⟨θ, g, hθ, hg_cont, hg_conv⟩ :=
        spherical_lipschitz_subseq hU hℱ hloc hf (hsub m) ψ
      refine ⟨θ, hθ, g, hg_cont, fun ε hε ↦ ?_⟩
      filter_upwards [hg_conv ε hε] with k hk z
      simpa [← hFeq (ψ (θ k))] using hk z
    have hsub_P : ∀ m s (θ : ℕ → ℕ), StrictMono θ → P m s → P m (s ∘ θ) := by
      rintro m s θ hθ ⟨g, hg_cont, hg_conv⟩
      exact ⟨g, hg_cont, fun ε hε ↦ hθ.tendsto_atTop.eventually (hg_conv ε hε)⟩
    have hshift_P : ∀ m s N, P m (fun k ↦ s (k + N)) → P m s := by
      rintro m s N ⟨g, hg_cont, hg_conv⟩
      refine ⟨g, hg_cont, fun ε hε ↦ ?_⟩
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hg_conv ε hε)
      refine eventually_atTop.mpr ⟨K₀ + N, fun k hk ↦ ?_⟩
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (show N ≤ k by omega)
      exact hK₀ k' (by omega)
    obtain ⟨φ, hφ, hP⟩ := cantor_diagonal F P hstep hsub_P hshift_P
    let G : ℂ → OnePoint ℂ := fun z ↦ limUnder atTop fun k ↦ F (φ k) z
    have hG_eq : ∀ m, ∃ g : closedBall (c m) (r m) → OnePoint ℂ, Continuous g ∧
        (∀ w : closedBall (c m) (r m), G w = g w) ∧
        ∀ ε > 0, ∀ᶠ k in atTop, ∀ w : closedBall (c m) (r m),
          sphericalChordalDist (F (φ k) w) (G w) < ε := fun m ↦ by
      obtain ⟨g, hg_cont, hg_conv⟩ := hP m
      have hG_agree : ∀ w : closedBall (c m) (r m), G w = g w := fun w ↦ by
        have ht : Tendsto (fun k ↦ F (φ k) w) atTop (𝓝 (g w)) := by
          rw [← tendsto_sphericalChordalDist_iff, Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hg_conv ε hε)
          refine ⟨N, fun k hk ↦ ?_⟩
          simpa [Real.dist_eq, abs_of_nonneg (sphericalChordalDist_nonneg _ _)] using hN k hk w
        exact ht.limUnder_eq
      refine ⟨g, hg_cont, hG_agree, fun ε hε ↦ ?_⟩
      filter_upwards [hg_conv ε hε] with k hk w
      simpa [hG_agree w] using hk w
    have hG_cont : ContinuousOn G U := by
      rw [hU.continuousOn_iff]
      intro z hzU
      obtain ⟨m, hm⟩ := mem_iUnion.mp (hcover hzU)
      obtain ⟨g, hg_cont, hG_agree, _⟩ := hG_eq m
      have hG_cont_cl : ContinuousOn G (closedBall (c m) (r m)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        change Continuous (fun x : closedBall (c m) (r m) ↦ G x)
        rw [show (fun x : closedBall (c m) (r m) ↦ G x) = g from funext hG_agree]
        exact hg_cont
      exact (hG_cont_cl.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hm)
    refine ⟨φ, G, hφ, hG_cont, fun K hKU hK_cpt ε hε ↦ ?_⟩
    obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover (fun m ↦ ball (c m) (r m))
      (fun _ ↦ isOpen_ball) (hKU.trans hcover)
    have hall : ∀ᶠ k in atTop, ∀ m ∈ t, ∀ w : closedBall (c m) (r m),
        sphericalChordalDist (F (φ k) w) (G w) < ε :=
      (eventually_all_finset t).mpr fun m _ ↦ by
        obtain ⟨_, _, _, hconv⟩ := hG_eq m
        exact hconv ε hε
    filter_upwards [hall] with k hk z hzK
    obtain ⟨m, hmt, hzm⟩ := mem_iUnion₂.mp (ht hzK)
    exact hk m hmt ⟨z, ball_subset_closedBall hzm⟩

end MartyMeromorphic

section DiscTranslatesAndDefinitions

/-- The Möbius disc translate `f(e^{iθ} (a - z) / (1 - conj a * z))` of a function `f : ℂ → ℂ`
with parameters `a : ℂ` and `θ : ℝ`. -/
noncomputable def discTranslate (f : ℂ → ℂ) (a : ℂ) (θ : ℝ) (z : ℂ) : ℂ :=
  f (Complex.exp (Complex.I * θ) * ((a - z) / (1 - starRingEnd ℂ a * z)))

/-- Definitional unfolding of `discTranslate`. -/
lemma discTranslate_def (f : ℂ → ℂ) (a : ℂ) (θ : ℝ) :
    discTranslate f a θ =
      fun z ↦ f (Complex.exp (Complex.I * θ) * ((a - z) / (1 - starRingEnd ℂ a * z))) :=
  rfl

/-- Pointwise evaluation formula for `discTranslate`. -/
@[simp, grind =]
lemma discTranslate_apply (f : ℂ → ℂ) (a : ℂ) (θ : ℝ) (z : ℂ) :
    discTranslate f a θ z =
      f (Complex.exp (Complex.I * θ) * ((a - z) / (1 - starRingEnd ℂ a * z))) :=
  rfl

/-- Translating with parameters `a = 0` and `θ = π` recovers `f`. -/
theorem discTranslate_zero_pi (f : ℂ → ℂ) : discTranslate f 0 Real.pi = f := by
  ext z
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  simp [discTranslate_apply, hexp]

private lemma discTranslate_aut_eq_standard (a : ℂ) (θ : ℝ) (z : ℂ) :
    Complex.exp (Complex.I * θ) * ((a - z) / (1 - starRingEnd ℂ a * z)) =
      ((-Circle.exp θ : Circle) : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z)) := by
  rw [Circle.coe_neg, Circle.coe_exp, mul_comm (θ : ℂ) Complex.I]
  ring

/-- Scalar equivalence on `ℂ` between `discTranslate` and standard `Circle × UnitDisc`
automorphism formulas. -/
theorem discTranslate_eq_standardAutFormula (f : ℂ → ℂ) (a : ℂ) (θ : ℝ) (z : ℂ) :
    discTranslate f a θ z =
      f (((-Circle.exp θ : Circle) : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z))) := by
  rw [discTranslate_apply, discTranslate_aut_eq_standard]

/-- Scalar equivalence on `ℂ` from standard `Circle × UnitDisc` automorphism formulas back to
`discTranslate`. -/
theorem standardAutFormula_eq_discTranslate (f : ℂ → ℂ) (u : Circle) (a : Complex.UnitDisc)
    (z : ℂ) :
    f ((u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))) =
      discTranslate f (a : ℂ) (Complex.arg (-u : Circle)) z := by
  rw [discTranslate_eq_standardAutFormula, Circle.exp_arg (-u), neg_neg]

/-- On `Complex.UnitDisc`, `discTranslate f a θ` coincides with composition by
`TauCeti.unitDiscStandardAutomorphismEquiv (-Circle.exp θ) a`. -/
theorem discTranslate_eq_unitDiscStandardAutomorphism (f : ℂ → ℂ) (a : Complex.UnitDisc)
    (θ : ℝ) (z : Complex.UnitDisc) :
    discTranslate f (a : ℂ) θ (z : ℂ) =
      f (TauCeti.unitDiscStandardAutomorphismEquiv (-Circle.exp θ) a z : ℂ) := by
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, discTranslate_eq_standardAutFormula]

/-- Every `discTranslate` with `a ∈ ball (0 : ℂ) 1` and `θ : ℝ` is represented on
`Complex.UnitDisc` by an element of `TauCeti.unitDiscAut`. -/
theorem exists_mem_unitDiscAut_discTranslate_eq {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    ∃ e ∈ TauCeti.unitDiscAut, ∀ (f : ℂ → ℂ) (z : Complex.UnitDisc),
      discTranslate f a θ (z : ℂ) = f (e z : ℂ) := by
  let a' : Complex.UnitDisc := Complex.UnitDisc.mk a (mem_ball_zero_iff.mp ha)
  refine ⟨TauCeti.unitDiscStandardAutomorphismEquiv (-Circle.exp θ) a',
    TauCeti.mem_unitDiscAut_iff.mpr ⟨-Circle.exp θ, a', rfl⟩, fun f z ↦ ?_⟩
  exact discTranslate_eq_unitDiscStandardAutomorphism f a' θ z

/-- Every element of `TauCeti.unitDiscAut` acts on `Complex.UnitDisc` as a `discTranslate`
with `a ∈ ball (0 : ℂ) 1` and `θ : ℝ`. -/
theorem exists_discTranslate_eq_of_mem_unitDiscAut {e : Equiv.Perm Complex.UnitDisc}
    (he : e ∈ TauCeti.unitDiscAut) :
    ∃ a ∈ ball (0 : ℂ) 1, ∃ θ : ℝ, ∀ (f : ℂ → ℂ) (z : Complex.UnitDisc),
      f (e z : ℂ) = discTranslate f a θ (z : ℂ) := by
  obtain ⟨u, a, rfl⟩ := TauCeti.mem_unitDiscAut_iff.mp he
  refine ⟨(a : ℂ), mem_ball_zero_iff.mpr a.norm_lt_one, Complex.arg (-u : Circle), fun f z ↦ ?_⟩
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply]
  exact standardAutFormula_eq_discTranslate f u a z

private lemma mapsTo_ball_discAutMap {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    MapsTo (fun z ↦ Complex.exp (Complex.I * θ) * ((a - z) / (1 - starRingEnd ℂ a * z)))
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  have hmaps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
    (mem_ball_zero_iff.mp ha) hz
  rw [mem_ball_zero_iff] at hmaps ⊢
  dsimp only at hmaps ⊢
  rw [discTranslate_aut_eq_standard, norm_mul, Circle.norm_coe, one_mul]
  exact hmaps

private lemma analyticOnNhd_discAutMap {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    AnalyticOnNhd ℂ
      (fun z ↦ Complex.exp (Complex.I * θ) * ((a - z) / (1 - starRingEnd ℂ a * z)))
      (ball (0 : ℂ) 1) := by
  have hdiff : DifferentiableOn ℂ
      (fun z ↦ ((-Circle.exp θ : Circle) : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z)))
      (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).mul
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp ha))
  refine (hdiff.analyticOnNhd isOpen_ball).congr isOpen_ball fun z _ ↦ ?_
  exact (discTranslate_aut_eq_standard a θ z).symm

/-- Translating a function meromorphic on `ball (0 : ℂ) 1` by `a ∈ ball (0 : ℂ) 1` and `θ : ℝ`
yields a function meromorphic on `ball (0 : ℂ) 1`. -/
theorem meromorphicOn_discTranslate {f : ℂ → ℂ} (hf : MeromorphicOn f (ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    MeromorphicOn (discTranslate f a θ) (ball (0 : ℂ) 1) :=
  hf.comp_analyticOnNhd (analyticOnNhd_discAutMap ha θ) (mapsTo_ball_discAutMap ha θ)

/-- Poincaré-weighted spherical derivative invariance under disc translates. -/
theorem mul_sphericalMu_discTranslate {f : ℂ → ℂ} (hf : MeromorphicOn f (ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (θ : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * sphericalMu (discTranslate f a θ) (ball (0 : ℂ) 1) z =
      (1 - ‖Complex.exp (Complex.I * θ) * ((a - z) / (1 - starRingEnd ℂ a * z))‖ ^ 2) *
        sphericalMu f (ball (0 : ℂ) 1)
          (Complex.exp (Complex.I * θ) * ((a - z) / (1 - starRingEnd ℂ a * z))) := by
  let φ : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * θ) * ((a - w) / (1 - starRingEnd ℂ a * w))
  have hcomp : discTranslate f a θ = f ∘ φ := rfl
  have hmu := sphericalMu_comp_analyticOnNhd isOpen_ball isOpen_ball hz
    (mapsTo_ball_discAutMap ha θ) (analyticOnNhd_discAutMap ha θ) hf
  rw [hcomp, hmu]
  have hisom :=
    TauCeti.norm_deriv_div_one_sub_norm_sq_unitDiscStandardAutomorphismFormula_of_norm_lt_one
      (Circle.norm_coe (-Circle.exp θ)) (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hz)
  have hφ_deriv : deriv φ z =
      deriv (fun ξ : ℂ ↦ ((-Circle.exp θ : Circle) : ℂ) *
        ((ξ - a) / (1 - starRingEnd ℂ a * ξ))) z := by
    congr 1; funext ξ; exact discTranslate_aut_eq_standard a θ ξ
  have hφ_val : φ z = ((-Circle.exp θ : Circle) : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z)) :=
    discTranslate_aut_eq_standard a θ z
  rw [← hφ_deriv, ← hφ_val] at hisom
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero)
  have hφ_pos : 0 < 1 - ‖φ z‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _)
    (mem_ball_zero_iff.mp (mapsTo_ball_discAutMap ha θ hz)) two_ne_zero)
  have hderiv : (1 - ‖z‖ ^ 2) * ‖deriv φ z‖ = 1 - ‖φ z‖ ^ 2 := by
    rw [div_eq_div_iff hφ_pos.ne' hz_pos.ne', one_mul] at hisom
    exact (mul_comm _ _).trans hisom
  calc
    (1 - ‖z‖ ^ 2) * (sphericalMu f (ball (0 : ℂ) 1) (φ z) * ‖deriv φ z‖)
      = sphericalMu f (ball (0 : ℂ) 1) (φ z) * ((1 - ‖z‖ ^ 2) * ‖deriv φ z‖) := by ring
    _ = (1 - ‖φ z‖ ^ 2) * sphericalMu f (ball (0 : ℂ) 1) (φ z) := by rw [hderiv]; ring

/-- Value of `sphericalMu (discTranslate f a θ) (ball (0 : ℂ) 1) 0`. -/
theorem sphericalMu_discTranslate_zero {f : ℂ → ℂ} (hf : MeromorphicOn f (ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    sphericalMu (discTranslate f a θ) (ball (0 : ℂ) 1) 0 =
      (1 - ‖a‖ ^ 2) * sphericalMu f (ball (0 : ℂ) 1) (Complex.exp (Complex.I * θ) * a) := by
  have h := mul_sphericalMu_discTranslate hf ha θ (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1)
  have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ)) * a‖ = ‖a‖ := by
    rw [norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [hexp_norm] using h

/-- A function `f : ℂ → ℂ` belongs to Yosida class `(A)` if it is meromorphic on `ball (0 : ℂ) 1`
and the family `{ z ↦ f ((z - a) / (conj a * z - 1)) | a ∈ ball (0 : ℂ) 1 }` is spherically
normal on `ball (0 : ℂ) 1`. -/
def IsYosidaClassA (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f (ball (0 : ℂ) 1) ∧
    IsSphericalNormalOn
      ((fun g ↦ meromorphicToSphere g (ball (0 : ℂ) 1)) ''
        { g : ℂ → ℂ | ∃ a ∈ ball (0 : ℂ) 1,
          g = fun z ↦ f ((z - a) / (starRingEnd ℂ a * z - 1)) })
      (ball (0 : ℂ) 1)

/-- Definitional unfolding of `IsYosidaClassA`. -/
lemma isYosidaClassA_def (f : ℂ → ℂ) :
    IsYosidaClassA f =
      (MeromorphicOn f (ball (0 : ℂ) 1) ∧
        IsSphericalNormalOn
          ((fun g ↦ meromorphicToSphere g (ball (0 : ℂ) 1)) ''
            { g : ℂ → ℂ | ∃ a ∈ ball (0 : ℂ) 1,
              g = fun z ↦ f ((z - a) / (starRingEnd ℂ a * z - 1)) })
          (ball (0 : ℂ) 1)) :=
  rfl

/-- Characterization of `IsYosidaClassA`. -/
@[simp, grind =]
lemma isYosidaClassA_iff {f : ℂ → ℂ} :
    IsYosidaClassA f ↔
      MeromorphicOn f (ball (0 : ℂ) 1) ∧
        IsSphericalNormalOn
          ((fun g ↦ meromorphicToSphere g (ball (0 : ℂ) 1)) ''
            { g : ℂ → ℂ | ∃ a ∈ ball (0 : ℂ) 1,
              g = fun z ↦ f ((z - a) / (starRingEnd ℂ a * z - 1)) })
          (ball (0 : ℂ) 1) :=
  Iff.rfl

private lemma yosida_family_eq_discTranslate_zero (f : ℂ → ℂ) :
    { g : ℂ → ℂ | ∃ a ∈ ball (0 : ℂ) 1,
      g = fun z ↦ f ((z - a) / (starRingEnd ℂ a * z - 1)) } =
    { g : ℂ → ℂ | ∃ a ∈ ball (0 : ℂ) 1, g = discTranslate f a 0 } := by
  ext g
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  have heq : (fun z ↦ f ((z - a) / (starRingEnd ℂ a * z - 1))) = discTranslate f a 0 := by
    funext z
    rw [discTranslate_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      ← neg_div_neg_eq (z - a) (starRingEnd ℂ a * z - 1), neg_sub, neg_sub]
  rw [heq]

/-- A family `ℱ` of functions `ℂ → ℂ` is an invariant meromorphic family on the unit disc if every
`f ∈ ℱ` is meromorphic on `ball (0 : ℂ) 1` and `ℱ` is closed under `discTranslate f a θ` for all
`a ∈ ball (0 : ℂ) 1` and `θ : ℝ`. -/
def IsInvariantMeromorphicFamily (ℱ : Set (ℂ → ℂ)) : Prop :=
  (∀ f ∈ ℱ, MeromorphicOn f (ball (0 : ℂ) 1)) ∧
    ∀ f ∈ ℱ, ∀ a ∈ ball (0 : ℂ) 1, ∀ θ : ℝ, discTranslate f a θ ∈ ℱ

/-- Definitional unfolding of `IsInvariantMeromorphicFamily`. -/
lemma isInvariantMeromorphicFamily_def (ℱ : Set (ℂ → ℂ)) :
    IsInvariantMeromorphicFamily ℱ =
      ((∀ f ∈ ℱ, MeromorphicOn f (ball (0 : ℂ) 1)) ∧
        ∀ f ∈ ℱ, ∀ a ∈ ball (0 : ℂ) 1, ∀ θ : ℝ, discTranslate f a θ ∈ ℱ) :=
  rfl

/-- Characterization of `IsInvariantMeromorphicFamily`. -/
@[simp, grind =]
lemma isInvariantMeromorphicFamily_iff {ℱ : Set (ℂ → ℂ)} :
    IsInvariantMeromorphicFamily ℱ ↔
      (∀ f ∈ ℱ, MeromorphicOn f (ball (0 : ℂ) 1)) ∧
        ∀ f ∈ ℱ, ∀ a ∈ ball (0 : ℂ) 1, ∀ θ : ℝ, discTranslate f a θ ∈ ℱ :=
  Iff.rfl

/-- Extract meromorphy on `ball (0 : ℂ) 1` from `IsInvariantMeromorphicFamily`. -/
lemma IsInvariantMeromorphicFamily.meromorphicOn {ℱ : Set (ℂ → ℂ)}
    (hℱ : IsInvariantMeromorphicFamily ℱ) {f : ℂ → ℂ} (hf : f ∈ ℱ) :
    MeromorphicOn f (ball (0 : ℂ) 1) :=
  hℱ.1 f hf

/-- Extract invariance under `discTranslate` from `IsInvariantMeromorphicFamily`. -/
lemma IsInvariantMeromorphicFamily.discTranslate_mem {ℱ : Set (ℂ → ℂ)}
    (hℱ : IsInvariantMeromorphicFamily ℱ) {f : ℂ → ℂ} (hf : f ∈ ℱ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    discTranslate f a θ ∈ ℱ :=
  hℱ.2 f hf a ha θ

/-- A function `f : ℂ → ℂ` is normal meromorphic on `ball (0 : ℂ) 1` if it is meromorphic on
`ball (0 : ℂ) 1` and its disc translates `{ discTranslate f a θ | a ∈ ball (0 : ℂ) 1, θ : ℝ }`
form a spherically normal family on `ball (0 : ℂ) 1`. -/
def IsNormalMeromorphic (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f (ball (0 : ℂ) 1) ∧
    IsSphericalNormalOn
      ((fun g ↦ meromorphicToSphere g (ball (0 : ℂ) 1)) ''
        { g : ℂ → ℂ | ∃ a ∈ ball (0 : ℂ) 1, ∃ θ : ℝ, g = discTranslate f a θ })
      (ball (0 : ℂ) 1)

/-- Definitional unfolding of `IsNormalMeromorphic`. -/
lemma isNormalMeromorphic_def (f : ℂ → ℂ) :
    IsNormalMeromorphic f =
      (MeromorphicOn f (ball (0 : ℂ) 1) ∧
        IsSphericalNormalOn
          ((fun g ↦ meromorphicToSphere g (ball (0 : ℂ) 1)) ''
            { g : ℂ → ℂ | ∃ a ∈ ball (0 : ℂ) 1, ∃ θ : ℝ, g = discTranslate f a θ })
          (ball (0 : ℂ) 1)) :=
  rfl

/-- Characterization of `IsNormalMeromorphic`. -/
@[simp, grind =]
lemma isNormalMeromorphic_iff {f : ℂ → ℂ} :
    IsNormalMeromorphic f ↔
      MeromorphicOn f (ball (0 : ℂ) 1) ∧
        IsSphericalNormalOn
          ((fun g ↦ meromorphicToSphere g (ball (0 : ℂ) 1)) ''
            { g : ℂ → ℂ | ∃ a ∈ ball (0 : ℂ) 1, ∃ θ : ℝ, g = discTranslate f a θ })
          (ball (0 : ℂ) 1) :=
  Iff.rfl

/-- Since `discTranslate f 0 Real.pi = f`, inserting `f` explicitly does not change the translate
family in `IsNormalMeromorphic`. -/
theorem isNormalMeromorphic_iff_insert {f : ℂ → ℂ} :
    IsNormalMeromorphic f ↔
      MeromorphicOn f (ball (0 : ℂ) 1) ∧
        IsSphericalNormalOn
          ((fun g ↦ meromorphicToSphere g (ball (0 : ℂ) 1)) ''
            insert f { g : ℂ → ℂ | ∃ a ∈ ball (0 : ℂ) 1, ∃ θ : ℝ, g = discTranslate f a θ })
          (ball (0 : ℂ) 1) := by
  have hmem : f ∈ { g : ℂ → ℂ | ∃ a ∈ ball (0 : ℂ) 1, ∃ θ : ℝ, g = discTranslate f a θ } :=
    ⟨0, by simp, Real.pi, (discTranslate_zero_pi f).symm⟩
  rw [insert_eq_of_mem hmem, isNormalMeromorphic_iff]

end DiscTranslatesAndDefinitions

section Characterizations

private lemma exists_max_norm_on_compact_ball {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ ball (0 : ℂ) 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z ∈ K, ‖z‖ ≤ r := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, one_pos, fun _ hz ↦ False.elim hz⟩
  · obtain ⟨z₀, hz₀_K, hz₀_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    exact ⟨‖z₀‖, norm_nonneg z₀, mem_ball_zero_iff.mp (hKU hz₀_K), fun z hz ↦ hz₀_max hz⟩

private lemma sphericalMu_le_of_weighted_le {f : ℂ → ℂ} (hf : MeromorphicOn f (ball (0 : ℂ) 1))
    {B : ℝ} (hB : 0 ≤ B)
    (hweighted : ∀ w ∈ ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) * (sphericalMu f (ball (0 : ℂ) 1) w / 2) ≤ B)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (θ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzr : ‖z‖ ≤ r) :
    sphericalMu (discTranslate f a θ) (ball (0 : ℂ) 1) z ≤ 2 * B / (1 - r ^ 2) := by
  let w := Complex.exp (Complex.I * θ) * ((a - z) / (1 - starRingEnd ℂ a * z))
  have hmul := mul_sphericalMu_discTranslate hf ha θ hz
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg z)
    (mem_ball_zero_iff.mp hz) two_ne_zero)
  have hr_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr0 hr1 two_ne_zero)
  have hr_le : 1 - r ^ 2 ≤ 1 - ‖z‖ ^ 2 := by
    have : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzr 2
    linarith
  have hbound : (1 - ‖z‖ ^ 2) * sphericalMu (discTranslate f a θ) (ball (0 : ℂ) 1) z ≤ 2 * B := by
    rw [hmul]
    have hw_le := hweighted w (mapsTo_ball_discAutMap ha θ hz)
    linarith
  calc
    sphericalMu (discTranslate f a θ) (ball (0 : ℂ) 1) z
      ≤ 2 * B / (1 - ‖z‖ ^ 2) := (le_div_iff₀' hz_pos).mpr hbound
    _ ≤ 2 * B / (1 - r ^ 2) := div_le_div_of_nonneg_left (by positivity) hr_pos hr_le

private lemma weighted_sphericalMu_le_of_analyticAt {f : ℂ → ℂ}
    (hf : MeromorphicOn f (ball (0 : ℂ) 1)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {B : ℝ}
    (hev : ∀ᶠ z in 𝓝[≠] a, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) ≤ B) :
    (1 - ‖a‖ ^ 2) * (sphericalMu f (ball (0 : ℂ) 1) a / 2) ≤ B := by
  have hev_le : ∀ᶠ z in 𝓝[≠] a,
      (1 - ‖z‖ ^ 2) * ((2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2)) / 2) ≤ B := by
    filter_upwards [hev] with z hz
    linarith [show (1 - ‖z‖ ^ 2) * ((2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2)) / 2) =
      (1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) by ring]
  have hlim : Tendsto
      (fun z ↦ (1 - ‖z‖ ^ 2) * ((2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2)) / 2))
      (𝓝[≠] a) (𝓝 ((1 - ‖a‖ ^ 2) * (sphericalMu f (ball (0 : ℂ) 1) a / 2))) :=
    ((continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).continuousWithinAt.tendsto).mul
      ((tendsto_sphericalMu_nhdsNE isOpen_ball hf ha).div_const 2)
  exact le_of_tendsto hlim hev_le

/-- **Yosida–Noshiro theorem.** A function `f` meromorphic on `ball (0 : ℂ) 1` belongs to Yosida
class `(A)` if and only if there exists `C > 0` such that
`(1 - ‖z‖ ^ 2) * (sphericalMu f (ball (0 : ℂ) 1) z / 2) < C` for all `z ∈ ball (0 : ℂ) 1`. -/
theorem isYosidaClassA_iff_exists_bound {f : ℂ → ℂ} (hf : MeromorphicOn f (ball (0 : ℂ) 1)) :
    IsYosidaClassA f ↔
      ∃ C : ℝ, 0 < C ∧ ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) * (sphericalMu f (ball (0 : ℂ) 1) z / 2) < C := by
  let ℱ : Set (ℂ → ℂ) := { g : ℂ → ℂ | ∃ a ∈ ball (0 : ℂ) 1, g = discTranslate f a 0 }
  have hℱ : ∀ g ∈ ℱ, MeromorphicOn g (ball (0 : ℂ) 1) := by
    rintro g ⟨a, ha, rfl⟩; exact meromorphicOn_discTranslate hf ha 0
  rw [isYosidaClassA_iff, yosida_family_eq_discTranslate_zero,
    and_iff_right hf, isSphericalNormalOn_meromorphic_iff_locally_bounded isOpen_ball hℱ]
  constructor
  · intro hloc
    obtain ⟨M, hM⟩ := hloc {0} (by simp) isCompact_singleton
    refine ⟨max (M / 2) 0 + 1, by positivity, fun z hz ↦ ?_⟩
    have h0 := hM (discTranslate f z 0) ⟨z, hz, rfl⟩ 0 (mem_singleton 0)
    have heq := sphericalMu_discTranslate_zero hf hz 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at heq
    rw [heq] at h0
    have hle : (1 - ‖z‖ ^ 2) * (sphericalMu f (ball (0 : ℂ) 1) z / 2) ≤ M / 2 := by linarith
    exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
  · rintro ⟨C, hC, hbdd⟩ K hKU hK_cpt
    obtain ⟨r, hr0, hr1, hr_max⟩ := exists_max_norm_on_compact_ball hK_cpt hKU
    refine ⟨2 * C / (1 - r ^ 2), ?_⟩
    rintro g ⟨a, ha, rfl⟩ z hzK
    exact sphericalMu_le_of_weighted_le hf hC.le (fun w hw ↦ (hbdd w hw).le) ha 0 hr0 hr1
      (hKU hzK) (hr_max z hzK)

/-- **Yosida–Noshiro theorem (analytic-locus form).** For `f` meromorphic on `ball (0 : ℂ) 1`,
`IsYosidaClassA f` is equivalent to the existence of `C > 0` bounding
`(1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2)` at all points `z ∈ ball (0 : ℂ) 1` where `f`
is analytic. -/
theorem isYosidaClassA_iff_analyticAt_bound {f : ℂ → ℂ} (hf : MeromorphicOn f (ball (0 : ℂ) 1)) :
    IsYosidaClassA f ↔
      ∃ C : ℝ, 0 < C ∧ ∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℂ f z →
        (1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) < C := by
  rw [isYosidaClassA_iff_exists_bound hf]
  constructor
  · rintro ⟨C, hC, hbdd⟩
    refine ⟨C, hC, fun z hz hfz ↦ ?_⟩
    have hlt := hbdd z hz
    rw [sphericalMu_eq_of_analyticAt hf hfz] at hlt
    simpa [mul_div_assoc] using hlt
  · rintro ⟨C, hC, hbdd⟩
    refine ⟨C + 1, by linarith, fun a ha ↦ ?_⟩
    have hev : ∀ᶠ z in 𝓝[≠] a, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) ≤ C := by
      filter_upwards [(hf a ha).eventually_analyticAt,
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds ha)] with z hfz hz using (hbdd z hz hfz).le
    exact (weighted_sphericalMu_le_of_analyticAt hf ha hev).trans_lt (lt_add_one C)

/-- **Criterion for normality of an invariant meromorphic family.** An invariant family `ℱ` of
meromorphic functions on `ball (0 : ℂ) 1` is spherically normal on `ball (0 : ℂ) 1` if and only if
`sphericalMu f (ball (0 : ℂ) 1) 0 / 2` is uniformly bounded across `f ∈ ℱ`. -/
theorem isSphericalNormalOn_invariant_iff_bound_zero {ℱ : Set (ℂ → ℂ)}
    (hℱ : IsInvariantMeromorphicFamily ℱ) :
    IsSphericalNormalOn ((fun f ↦ meromorphicToSphere f (ball (0 : ℂ) 1)) '' ℱ)
        (ball (0 : ℂ) 1) ↔
      ∃ B : ℝ, ∀ f ∈ ℱ, sphericalMu f (ball (0 : ℂ) 1) 0 / 2 ≤ B := by
  rw [isSphericalNormalOn_meromorphic_iff_locally_bounded isOpen_ball
    fun _ hf ↦ hℱ.meromorphicOn hf]
  constructor
  · intro hloc
    obtain ⟨M, hM⟩ := hloc {0} (by simp) isCompact_singleton
    exact ⟨M / 2, fun f hf ↦ by linarith [hM f hf 0 (mem_singleton 0)]⟩
  · rintro ⟨B, hB⟩ K hKU hK_cpt
    obtain ⟨r, hr0, hr1, hr_max⟩ := exists_max_norm_on_compact_ball hK_cpt hKU
    let B' : ℝ := max B 0
    refine ⟨2 * B' / (1 - r ^ 2), fun f hf z hzK ↦ ?_⟩
    have hfz := hB (discTranslate f z 0) (hℱ.discTranslate_mem hf (hKU hzK) 0)
    have heq := sphericalMu_discTranslate_zero (hℱ.meromorphicOn hf) (hKU hzK) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at heq
    rw [heq] at hfz
    have hz_pos : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg z)
      (mem_ball_zero_iff.mp (hKU hzK)) two_ne_zero)
    have hr_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr0 hr1 two_ne_zero)
    have hr_le : 1 - r ^ 2 ≤ 1 - ‖z‖ ^ 2 := by
      have : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg z) (hr_max z hzK) 2
      linarith
    have hbound : (1 - ‖z‖ ^ 2) * sphericalMu f (ball (0 : ℂ) 1) z ≤ 2 * B' := by
      have hB' : B ≤ B' := le_max_left _ _
      linarith
    calc
      sphericalMu f (ball (0 : ℂ) 1) z ≤ 2 * B' / (1 - ‖z‖ ^ 2) := (le_div_iff₀' hz_pos).mpr hbound
      _ ≤ 2 * B' / (1 - r ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg zero_le_two (le_max_right B 0)) hr_pos hr_le

/-- **Criterion for normality of an invariant meromorphic family (analytic-at-origin form).** An
invariant family `ℱ` of meromorphic functions on `ball (0 : ℂ) 1` is spherically normal on
`ball (0 : ℂ) 1` if and only if `‖deriv f 0‖ / (1 + ‖f 0‖ ^ 2)` is uniformly bounded across
all `f ∈ ℱ` that are analytic at `0`. -/
theorem isSphericalNormalOn_invariant_iff_analyticAt_bound_zero {ℱ : Set (ℂ → ℂ)}
    (hℱ : IsInvariantMeromorphicFamily ℱ) :
    IsSphericalNormalOn ((fun f ↦ meromorphicToSphere f (ball (0 : ℂ) 1)) '' ℱ)
        (ball (0 : ℂ) 1) ↔
      ∃ B : ℝ, ∀ f ∈ ℱ, AnalyticAt ℂ f 0 → ‖deriv f 0‖ / (1 + ‖f 0‖ ^ 2) ≤ B := by
  rw [isSphericalNormalOn_invariant_iff_bound_zero hℱ]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun f hf hf0 ↦ ?_⟩
    have hle := hB f hf
    rw [sphericalMu_eq_of_analyticAt (hℱ.meromorphicOn hf) hf0] at hle
    rwa [show 2 * ‖deriv f 0‖ / (1 + ‖f 0‖ ^ 2) / 2 = ‖deriv f 0‖ / (1 + ‖f 0‖ ^ 2) by ring]
      at hle
  · rintro ⟨B, hB⟩
    refine ⟨B, fun f hf ↦ ?_⟩
    have hmf := hℱ.meromorphicOn hf
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
    have hev_le : ∀ᶠ z in 𝓝[≠] 0, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) ≤ B := by
      filter_upwards [(hmf 0 h0).eventually_analyticAt,
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0)] with z hfz hz
      have hφ_an : AnalyticAt ℂ
          (fun w ↦ Complex.exp (Complex.I * (0 : ℝ)) * ((z - w) / (1 - starRingEnd ℂ z * w))) 0 :=
        analyticOnNhd_discAutMap hz 0 0 h0
      have hfz0 : AnalyticAt ℂ (discTranslate f z 0) 0 := by
        have hval : Complex.exp (Complex.I * (0 : ℝ)) * ((z - 0) / (1 - starRingEnd ℂ z * 0)) =
            z := by simp
        change AnalyticAt ℂ
          (f ∘ fun w ↦ Complex.exp (Complex.I * (0 : ℝ)) *
            ((z - w) / (1 - starRingEnd ℂ z * w))) 0
        exact (by rwa [hval] : AnalyticAt ℂ f _).comp hφ_an
      have hle := hB (discTranslate f z 0) (hℱ.discTranslate_mem hf hz 0) hfz0
      have hmu_g := sphericalMu_eq_of_analyticAt (meromorphicOn_discTranslate hmf hz 0) hfz0
      have heq0 := sphericalMu_discTranslate_zero hmf hz 0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at heq0
      rw [hmu_g, sphericalMu_eq_of_analyticAt hmf hfz] at heq0
      have hcalc : (1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) =
          ‖deriv (discTranslate f z 0) 0‖ / (1 + ‖discTranslate f z 0 0‖ ^ 2) := by
        calc
          (1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2)
            = ((1 - ‖z‖ ^ 2) * (2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2))) / 2 := by ring
          _ = (2 * ‖deriv (discTranslate f z 0) 0‖ / (1 + ‖discTranslate f z 0 0‖ ^ 2)) / 2 := by
              rw [← heq0]
          _ = ‖deriv (discTranslate f z 0) 0‖ / (1 + ‖discTranslate f z 0 0‖ ^ 2) := by ring
      exact hcalc ▸ hle
    have hfin := weighted_sphericalMu_le_of_analyticAt hmf h0 hev_le
    simpa using hfin

/-- **Lehto–Virtanen characterization of normal meromorphic functions.** A function `f` meromorphic
on `ball (0 : ℂ) 1` is normal meromorphic if and only if there exists a constant `B : ℝ` such that
`(1 - ‖z‖ ^ 2) * (sphericalMu f (ball (0 : ℂ) 1) z / 2) ≤ B` for all `z ∈ ball (0 : ℂ) 1`. -/
theorem isNormalMeromorphic_iff_bound {f : ℂ → ℂ} (hf : MeromorphicOn f (ball (0 : ℂ) 1)) :
    IsNormalMeromorphic f ↔
      ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) * (sphericalMu f (ball (0 : ℂ) 1) z / 2) ≤ B := by
  let ℱ : Set (ℂ → ℂ) := { g : ℂ → ℂ | ∃ a ∈ ball (0 : ℂ) 1, ∃ θ : ℝ, g = discTranslate f a θ }
  have hℱ : ∀ g ∈ ℱ, MeromorphicOn g (ball (0 : ℂ) 1) := by
    rintro g ⟨a, ha, θ, rfl⟩; exact meromorphicOn_discTranslate hf ha θ
  rw [isNormalMeromorphic_iff, and_iff_right hf,
    isSphericalNormalOn_meromorphic_iff_locally_bounded isOpen_ball hℱ]
  constructor
  · intro hloc
    obtain ⟨M, hM⟩ := hloc {0} (by simp) isCompact_singleton
    refine ⟨M / 2, fun z hz ↦ ?_⟩
    have h0 := hM (discTranslate f z 0) ⟨z, hz, 0, rfl⟩ 0 (mem_singleton 0)
    have heq := sphericalMu_discTranslate_zero hf hz 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at heq
    rw [heq] at h0
    linarith
  · rintro ⟨B, hB⟩ K hKU hK_cpt
    obtain ⟨r, hr0, hr1, hr_max⟩ := exists_max_norm_on_compact_ball hK_cpt hKU
    let B' : ℝ := max B 0
    refine ⟨2 * B' / (1 - r ^ 2), ?_⟩
    rintro g ⟨a, ha, θ, rfl⟩ z hzK
    exact sphericalMu_le_of_weighted_le hf (le_max_right B 0)
      (fun w hw ↦ (hB w hw).trans (le_max_left B 0)) ha θ hr0 hr1 (hKU hzK) (hr_max z hzK)

/-- **Lehto–Virtanen characterization (analytic-locus form).** For `f` meromorphic on
`ball (0 : ℂ) 1`, `IsNormalMeromorphic f` is equivalent to the existence of `B : ℝ` bounding
`(1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2)` at all points `z ∈ ball (0 : ℂ) 1` where `f`
is analytic. -/
theorem isNormalMeromorphic_iff_analyticAt_bound {f : ℂ → ℂ}
    (hf : MeromorphicOn f (ball (0 : ℂ) 1)) :
    IsNormalMeromorphic f ↔
      ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℂ f z →
        (1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) ≤ B := by
  rw [isNormalMeromorphic_iff_bound hf]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun z hz hfz ↦ ?_⟩
    have hle := hB z hz
    rw [sphericalMu_eq_of_analyticAt hf hfz] at hle
    rwa [show (1 - ‖z‖ ^ 2) * (2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) / 2) =
      (1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) by ring] at hle
  · rintro ⟨B, hB⟩
    refine ⟨B, fun a ha ↦ weighted_sphericalMu_le_of_analyticAt hf ha ?_⟩
    filter_upwards [(hf a ha).eventually_analyticAt,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds ha)] with z hfz hz using hB z hz hfz

/-- Equivalence between Lehto–Virtanen normal meromorphic functions and Yosida class `(A)`. -/
theorem isNormalMeromorphic_iff_isYosidaClassA {f : ℂ → ℂ} :
    IsNormalMeromorphic f ↔ IsYosidaClassA f := by
  by_cases hf : MeromorphicOn f (ball (0 : ℂ) 1)
  · rw [isNormalMeromorphic_iff_bound hf, isYosidaClassA_iff_exists_bound hf]
    constructor
    · rintro ⟨B, hB⟩
      exact ⟨max B 0 + 1, by positivity, fun z hz ↦
        lt_of_le_of_lt (hB z hz) (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))⟩
    · rintro ⟨C, _, hC⟩
      exact ⟨C, fun z hz ↦ (hC z hz).le⟩
  · exact ⟨fun h ↦ False.elim (hf h.1), fun h ↦ False.elim (hf h.1)⟩

end Characterizations

section Witnesses

private lemma meromorphicOn_inv_sub_half :
    MeromorphicOn (fun z : ℂ ↦ (z - (2⁻¹ : ℂ))⁻¹) (ball (0 : ℂ) 1) := by
  fun_prop

/-- The function `z ↦ (z - 2⁻¹)⁻¹` has a genuine pole at `2⁻¹ ∈ ball (0 : ℂ) 1`, so its
spherical lift takes the value `∞` inside the unit disc. -/
theorem pole_inv_sub_half :
    (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 ∧
      meromorphicOrderAt (fun z : ℂ ↦ (z - (2⁻¹ : ℂ))⁻¹) (2⁻¹ : ℂ) < 0 ∧
      meromorphicToSphere (fun z : ℂ ↦ (z - (2⁻¹ : ℂ))⁻¹) (ball (0 : ℂ) 1) (2⁻¹ : ℂ) = ∞ := by
  have hmem : (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]; norm_num
  have hord_sub : meromorphicOrderAt (fun z : ℂ ↦ z - (2⁻¹ : ℂ)) (2⁻¹ : ℂ) = 1 := by
    have ha : AnalyticAt ℂ (fun z : ℂ ↦ z - (2⁻¹ : ℂ)) (2⁻¹ : ℂ) := by fun_prop
    rw [ha.meromorphicOrderAt_eq, analyticOrderAt_id_sub_const_self]
    rfl
  have hord : meromorphicOrderAt (fun z : ℂ ↦ (z - (2⁻¹ : ℂ))⁻¹) (2⁻¹ : ℂ) < 0 := by
    change meromorphicOrderAt ((fun z : ℂ ↦ z - (2⁻¹ : ℂ))⁻¹) (2⁻¹ : ℂ) < 0
    rw [meromorphicOrderAt_inv, hord_sub]
    exact WithTop.coe_lt_zero.mpr (by norm_num)
  exact ⟨hmem, hord, meromorphicToSphere_apply_of_neg_order hord⟩

private lemma weighted_sphericalMu_inv_sub_half_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) *
      (sphericalMu (fun w : ℂ ↦ (w - (2⁻¹ : ℂ))⁻¹) (ball (0 : ℂ) 1) z / 2) ≤ 1 := by
  let f : ℂ → ℂ := fun w ↦ (w - (2⁻¹ : ℂ))⁻¹
  refine weighted_sphericalMu_le_of_analyticAt meromorphicOn_inv_sub_half hz ?_
  have hev_ne : ∀ᶠ w in 𝓝[≠] z, w ≠ (2⁻¹ : ℂ) := by
    by_cases hzh : z = (2⁻¹ : ℂ)
    · subst hzh; exact eventually_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzh)
  filter_upwards [hev_ne] with w hwh
  have hd : HasDerivAt f (-1 / (w - (2⁻¹ : ℂ)) ^ 2) w :=
    ((hasDerivAt_id w).sub_const (2⁻¹ : ℂ)).inv (sub_ne_zero.mpr hwh)
  have hnorm_deriv : ‖deriv f w‖ = ‖w - (2⁻¹ : ℂ)‖⁻¹ ^ 2 := by
    rw [hd.deriv, norm_div, norm_neg, norm_one, norm_pow, one_div, inv_pow]
  have hnorm_f : ‖f w‖ ^ 2 = ‖w - (2⁻¹ : ℂ)‖⁻¹ ^ 2 := by rw [norm_inv, inv_pow]
  have hw1 : 1 - ‖w‖ ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
  have hsph : ‖deriv f w‖ / (1 + ‖f w‖ ^ 2) ≤ 1 := by
    rw [hnorm_deriv, hnorm_f, div_le_one (by positivity)]
    exact le_add_of_nonneg_left zero_le_one
  calc
    (1 - ‖w‖ ^ 2) * ‖deriv f w‖ / (1 + ‖f w‖ ^ 2)
      = (1 - ‖w‖ ^ 2) * (‖deriv f w‖ / (1 + ‖f w‖ ^ 2)) := by ring
    _ ≤ 1 * 1 := mul_le_mul hw1 hsph (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- Non-vacuous positive witness with a pole: `z ↦ (z - 2⁻¹)⁻¹` is normal meromorphic on the
unit disc. -/
theorem isNormalMeromorphic_inv_sub_half :
    IsNormalMeromorphic (fun z : ℂ ↦ (z - (2⁻¹ : ℂ))⁻¹) :=
  (isNormalMeromorphic_iff_bound meromorphicOn_inv_sub_half).mpr
    ⟨1, fun _ hz ↦ weighted_sphericalMu_inv_sub_half_le hz⟩

/-- Non-vacuous positive witness with a pole: `z ↦ (z - 2⁻¹)⁻¹` belongs to Yosida class `(A)`. -/
theorem isYosidaClassA_inv_sub_half :
    IsYosidaClassA (fun z : ℂ ↦ (z - (2⁻¹ : ℂ))⁻¹) :=
  isNormalMeromorphic_iff_isYosidaClassA.mp isNormalMeromorphic_inv_sub_half

/-- The family of all meromorphic functions on `ball (0 : ℂ) 1` with Poincaré-weighted spherical
derivative bounded by `B` is an invariant meromorphic family and is spherically normal on
`ball (0 : ℂ) 1`. -/
theorem isInvariantMeromorphicFamily_and_normal_boundFamily (B : ℝ) :
    let ℱ : Set (ℂ → ℂ) := { f : ℂ → ℂ | MeromorphicOn f (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * (sphericalMu f (ball (0 : ℂ) 1) z / 2) ≤ B }
    IsInvariantMeromorphicFamily ℱ ∧
      IsSphericalNormalOn ((fun f ↦ meromorphicToSphere f (ball (0 : ℂ) 1)) '' ℱ)
        (ball (0 : ℂ) 1) := by
  intro ℱ
  have hinv : IsInvariantMeromorphicFamily ℱ := by
    refine ⟨fun f hf ↦ hf.1, fun f hf a ha θ ↦
      ⟨meromorphicOn_discTranslate hf.1 ha θ, fun z hz ↦ ?_⟩⟩
    rw [← mul_div_assoc, mul_sphericalMu_discTranslate hf.1 ha θ hz, mul_div_assoc]
    exact hf.2 _ (mapsTo_ball_discAutMap ha θ hz)
  refine ⟨hinv, (isSphericalNormalOn_invariant_iff_bound_zero hinv).mpr ⟨B, fun f hf ↦ ?_⟩⟩
  simpa using hf.2 0 (by simp)

/-- Witness of non-vacuity for `IsInvariantMeromorphicFamily`: when `B = 1`, the bound family
contains `z ↦ (z - 2⁻¹)⁻¹` as well as `id`. -/
theorem witnesses_mem_boundFamily_one :
    let ℱ : Set (ℂ → ℂ) := { f : ℂ → ℂ | MeromorphicOn f (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * (sphericalMu f (ball (0 : ℂ) 1) z / 2) ≤ 1 }
    (fun z : ℂ ↦ (z - (2⁻¹ : ℂ))⁻¹) ∈ ℱ ∧ id ∈ ℱ := by
  intro ℱ
  refine ⟨⟨meromorphicOn_inv_sub_half, fun _ hz ↦ weighted_sphericalMu_inv_sub_half_le hz⟩,
    ⟨analyticOnNhd_id.meromorphicOn, fun z hz ↦ ?_⟩⟩
  have hid : sphericalMu id (ball (0 : ℂ) 1) z = 2 / (1 + ‖z‖ ^ 2) := by
    change sphericalMu (fun w : ℂ ↦ w) (ball (0 : ℂ) 1) z = 2 / (1 + ‖z‖ ^ 2)
    rw [sphericalMu_eq_of_analyticOnNhd analyticOnNhd_id hz, deriv_id'', norm_one, mul_one]
  rw [hid]
  have h1 : 1 - ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
  calc
    (1 - ‖z‖ ^ 2) * (2 / (1 + ‖z‖ ^ 2) / 2) = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr h1

/-- Holomorphic separation witness: `z ↦ Complex.exp (Complex.I / (1 - z))` is analytic on
`ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_exp_I_div_one_sub :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.exp (Complex.I / (1 - z))) (ball (0 : ℂ) 1) := by
  intro z hz
  have hne : (1 : ℂ) - z ≠ 0 := fun h0 ↦ by
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [mem_ball_zero_iff, hz1, norm_one] at hz
    exact lt_irrefl 1 hz
  exact ((analyticAt_const.div (analyticAt_const.sub analyticAt_id) hne)).cexp

/-- Holomorphic separation witness: `z ↦ Complex.exp (Complex.I / (1 - z))` is holomorphic on
`ball (0 : ℂ) 1`, yet NOT normal meromorphic on `ball (0 : ℂ) 1`. -/
theorem not_isNormalMeromorphic_exp_I_div_one_sub :
    ¬ IsNormalMeromorphic (fun z : ℂ ↦ Complex.exp (Complex.I / (1 - z))) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I / (1 - z))
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := analyticOnNhd_exp_I_div_one_sub
  rw [isNormalMeromorphic_iff_bound hf_an.meromorphicOn]
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B)
  let t : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have ht0 : 0 < t := by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith
    dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  let z : ℂ := (t : ℂ)
  have hz_norm : ‖z‖ = t := by simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  have hz_mem : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; exact ht1
  have h1z : (1 : ℂ) - z = ((1 - t : ℝ) : ℂ) := by simp [z]
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hf_norm : ‖f z‖ = 1 := by
    have heq : Complex.I / (1 - z) = (((1 - t)⁻¹ : ℝ) : ℂ) * Complex.I := by
      rw [h1z, div_eq_mul_inv, mul_comm]; push_cast; rfl
    change ‖Complex.exp (Complex.I / (1 - z))‖ = 1
    rw [heq]; exact Complex.norm_exp_ofReal_mul_I _
  have hd : HasDerivAt f (f z * (Complex.I / (1 - z) ^ 2)) z := by
    have hne : (1 : ℂ) - z ≠ 0 := by rw [h1z]; exact Complex.ofReal_ne_zero.mpr h1t_pos.ne'
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
    have hquot : HasDerivAt (fun w : ℂ ↦ Complex.I / (1 - w))
        (Complex.I / (1 - z) ^ 2) z := by
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using (hden.inv hne).const_mul Complex.I
    exact hquot.cexp
  have hderiv_norm : ‖deriv f z‖ = (1 - t)⁻¹ ^ 2 := by
    rw [hd.deriv, norm_mul, hf_norm, one_mul, norm_div, Complex.norm_I, norm_pow, h1z,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1t_pos, one_div, inv_pow]
  have hmu : sphericalMu f (ball (0 : ℂ) 1) z = 2 * (1 - t)⁻¹ ^ 2 / 2 := by
    rw [sphericalMu_eq_of_analyticOnNhd hf_an hz_mem, hderiv_norm, hf_norm]; ring
  have hbound := hB z hz_mem
  rw [hmu, hz_norm] at hbound
  have hval : (1 - t ^ 2) * ((2 * (1 - t)⁻¹ ^ 2 / 2) / 2) = (1 + t) / (2 * (1 - t)) := by
    have h1t_ne : 1 - t ≠ 0 := h1t_pos.ne'
    field_simp [h1t_ne]; ring
  rw [hval] at hbound
  have h1t_eq : 1 - t = 1 / ((n : ℝ) + 2) := by dsimp [t]; ring
  have hbig : ((n : ℝ) + 2) / 2 < (1 + t) / (2 * (1 - t)) := by
    rw [h1t_eq]
    have hnum : (n : ℝ) + 2 < ((n : ℝ) + 2) * (1 + t) :=
      lt_mul_of_one_lt_right (by positivity) (by linarith)
    calc
      ((n : ℝ) + 2) / 2 < (((n : ℝ) + 2) * (1 + t)) / 2 := by gcongr
      _ = (1 + t) / (2 * (1 / ((n : ℝ) + 2))) := by field_simp
  linarith

/-- Holomorphic separation witness: `z ↦ Complex.exp (Complex.I / (1 - z))` does not belong to
Yosida class `(A)`. -/
theorem not_isYosidaClassA_exp_I_div_one_sub :
    ¬ IsYosidaClassA (fun z : ℂ ↦ Complex.exp (Complex.I / (1 - z))) := by
  rw [← isNormalMeromorphic_iff_isYosidaClassA]
  exact not_isNormalMeromorphic_exp_I_div_one_sub

end Witnesses

end Papers.arxiv_2601_20603
