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

public import Papers.arxiv_2601_20603.HartogsPowerSeries
public import Papers.arxiv_2601_20603.MultivariableMarty
public import Papers.arxiv_2601_20603.PolydiscHartogs
public import Papers.arxiv_2601_20603.RadialNormalFunctions

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Radial Separate Normality on the Unit Ball and Hartogs Partial-Sum Bridge

Formalizes Alexander's radial separate-normality theorem for holomorphic families on the complex
unit ball, the repaired radial-orbit characterization of normal holomorphic functions, and the
partial-sum normality bridge to Hartogs's formal power series convergence theorem from Section 3 of
Peter V. Dovbush and Steven G. Krantz, *A Canonical Characterization of Normal Functions*
(`arXiv:2601.20603`, `separate-normality.tex`):

1. **Multivariable Montel theorem (`isMontelNormalOn_of_forall_compact_bound`)**: a family of
   holomorphic functions on a connected open subset `Ω` of a finite-dimensional complex inner
   product space that is uniformly bounded on every compact subset of `Ω` is Montel normal on `Ω`.
2. **Alexander's radial separate-normality theorem
   (`isMontelNormalOn_unitBall_of_forall_sphere_restrictOriginLine`,
   `isMontelNormalOn_unitBall_iff_forall_sphere_restrictOriginLine`)**: a family `ℱ` of holomorphic
   functions on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` is Montel normal on `𝔹ⁿ` if and only
   if its restriction to every complex line through the origin is Montel normal on `Metric.ball 0 1`
   in `ℂ`. Proved via Baire category on the unit sphere, cone-to-sphere homogeneous polynomial
   bounds (`HartogsPowerSeries`), multivariable Hartogs's lemma (`PolydiscHartogs`), and
   multivariable Marty's theorem (`MultivariableMarty`).
3. **Repaired radial-orbit characterization of normal functions on `𝔹ⁿ`
   (`isNormalOnUnitBall_iff_forall_sphere_isMontelNormalOn_translates`)**: a holomorphic function
   `f` on `𝔹ⁿ` is normal if and only if the family of restrictions of its `Aut(𝔹ⁿ)`-translates to
   every complex line through the origin is Montel normal on `Metric.ball (0 : ℂ) 1`.
4. **Partial-sum normality bridge for Hartogs's theorem
   (`isConvergentMvPowerSeries_of_isMontelNormalAt_partialSums`)**: if the homogeneous partial sums
   `f_m(z) = ∑_{k ≤ m} homogPart F k z` of a formal power series `F : MvPowerSeries (Fin n) ℂ` form
   a Montel normal family at `0`, then `F` is convergent.
5. **Two-dimensional concrete witnesses** (`isMontelNormalOn_scaledProjFamily_fin_two`,
   `not_isMontelNormalOn_unboundedProjFamily_fin_two`): explicit normal and non-normal families on
   `Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1`.

## Main declarations

* `isMontelNormalOn_of_forall_compact_bound`
* `isMontelNormalOn_unitBall_of_forall_sphere_restrictOriginLine`,
  `isMontelNormalOn_unitBall_iff_forall_sphere_restrictOriginLine`
* `isNormalOnUnitBall_iff_forall_sphere_isMontelNormalOn_translates`
* `isConvergentMvPowerSeries_of_isMontelNormalAt_partialSums`
* `isMontelNormalOn_scaledProjFamily_fin_two`,
  `not_isMontelNormalOn_unboundedProjFamily_fin_two`

## Source correspondence

Corresponds to `separate-normality.tex` (`arXiv:2601.20603v2`,
Section 3, `lines 355–462`):

* Theorem 3.1 (, global assertion, `lines 355–363`) and Theorem 3.3(b)
  (, `lines 376–384, 403`):
  `isMontelNormalOn_unitBall_of_forall_sphere_restrictOriginLine`,
  `isMontelNormalOn_unitBall_iff_forall_sphere_restrictOriginLine`.
  (The local assertion of Theorem 3.1, `lines 364–365`, is proved in `LocalSeparateNormality.lean`.)
* Repaired radial-orbit characterization for Theorem 3.3(a) (,
  `line 380`): `isNormalOnUnitBall_iff_forall_sphere_isMontelNormalOn_translates`.
* Corollary 3.5 (, `lines 429–462`) partial-sum normality bridge:
  `isConvergentMvPowerSeries_of_isMontelNormalAt_partialSums` (combined with the local version of
  Theorem 3.1 in `LocalSeparateNormality.lean`, and paired with
  `isConvergentMvPowerSeries_of_forall_restrictLine` in `HartogsPowerSeries.lean`).

## Formalization notes

See `Papers/arxiv_2601_20603/README.md` (`## Formalization Notes`) and `RadialNormalFunctions.lean`
for the converse of Theorem 3.3(a) in dimension `n ≥ 2`. Here the
global version of Theorem 3.1 / Theorem 3.3(b) is proved in full generality under standard Lean
axioms for all holomorphic families on `𝔹ⁿ` via Baire category, homogeneous Taylor series, and
multivariable Hartogs's lemma, and the local version of Theorem 3.1 is proved in
`LocalSeparateNormality.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2601_20603

open Complex Filter Metric Set
open scoped ENNReal NNReal Real ContDiff Topology

section Helpers

/-- **Multivariable Montel's theorem (locally uniformly bounded form)**: a family `ℱ` of
holomorphic functions on a connected open subset `Ω` of a finite-dimensional complex inner product
space that is uniformly bounded on every compact `K ⊆ Ω` is Montel normal on `Ω`. -/
theorem isMontelNormalOn_of_forall_compact_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ℱ : Set (E → ℂ)} {Ω : Set E}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f Ω)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ f ∈ ℱ, ∀ z ∈ K, ‖f z‖ ≤ M) :
    IsMontelNormalOn ℱ Ω := by
  rw [isMontelNormalOn_iff_forall_compact_bound_sphericalDeriv hΩ hconn hℱ]
  intro K hKΩ hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ _ hz ↦ False.elim hz⟩
  have hrad : ∀ z ∈ K, ∃ r > 0, Metric.ball z r ⊆ Ω :=
    fun z hz ↦ Metric.isOpen_iff.mp hΩ z (hKΩ hz)
  choose! r hr_pos hr_sub using hrad
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun z ↦ Metric.ball z (r z / 4))
    fun z hz ↦ Metric.ball_mem_nhds z (by linarith [hr_pos z hz])
  have ht_ne : t.Nonempty := by
    obtain ⟨w, hwK⟩ := hKne
    obtain ⟨z, hzt, _⟩ := mem_iUnion₂.mp (hcover hwK)
    exact ⟨z, hzt⟩
  let K' : Set E := ⋃ z ∈ t, Metric.closedBall z (r z / 2)
  have hK'_cpt : IsCompact K' := t.isCompact_biUnion fun z _ ↦ isCompact_closedBall z (r z / 2)
  have hK'Ω : K' ⊆ Ω := by
    intro x hx
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp hx
    have hrz : 0 < r z := hr_pos z (htK z hzt)
    exact hr_sub z (htK z hzt) (Metric.closedBall_subset_ball (by linarith) hxz)
  let δ : ℝ := t.inf' ht_ne fun z ↦ r z / 4
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff ht_ne).mpr fun z hzt ↦ by linarith [hr_pos z (htK z hzt)]
  have hball_sub : ∀ w ∈ K, Metric.closedBall w δ ⊆ K' := by
    intro w hwK x hxw
    obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.mp (hcover hwK)
    have hδ_le : δ ≤ r z / 4 := Finset.inf'_le (f := fun y ↦ r y / 4) hzt
    refine mem_iUnion₂.mpr ⟨z, hzt, ?_⟩
    rw [Metric.mem_closedBall] at hxw ⊢
    rw [Metric.mem_ball] at hwz
    have htri := dist_triangle x w z
    linarith
  obtain ⟨M₀, hM₀⟩ := hbdd K' hK'Ω hK'_cpt
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  refine ⟨M / δ, fun f hf w hwK ↦ ?_⟩
  have hf_at : AnalyticAt ℂ f w :=
    (hℱ f hf).analyticAt_of_finiteDimensional (hΩ.mem_nhds (hKΩ hwK))
  have hop : ‖fderiv ℂ f w‖ ≤ M / δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM_nn hδ_pos.le) fun v ↦ ?_
    by_cases hv : v = 0
    · subst hv; simp
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : E := ((‖v‖ : ℝ) : ℂ)⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
        inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • u := by simp [u, smul_smul, hv_pos.ne']
    let φ : ℂ → ℂ := fun ζ ↦ f (w + ζ • u)
    have hmaps : MapsTo (fun ζ : ℂ ↦ w + ζ • u) (Metric.closedBall (0 : ℂ) δ) K' := by
      intro ζ hζ
      refine hball_sub w hwK ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one]
      simpa using hζ
    have hφ_diff : DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) δ) :=
      (hℱ f hf).comp ((differentiable_id.smul_const u).const_add w).differentiableOn
        (hmaps.mono_right hK'Ω)
    have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hδ_pos
      (hφ_diff.mono closure_ball_subset_closedBall).diffContOnCl fun ζ hζ ↦
        (hM₀ f hf (w + ζ • u) (hmaps (Metric.sphere_subset_closedBall hζ))).trans
          (le_max_left M₀ 0)
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at hder
    have hline : HasDerivAt (fun ζ : ℂ ↦ w + ζ • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add w
    have hfd_w : HasFDerivAt f (fderiv ℂ f w) (w + (0 : ℂ) • u) := by
      simpa using hf_at.differentiableAt.hasFDerivAt
    have hdφ : deriv φ 0 = fderiv ℂ f w u := by
      have hc : HasDerivAt φ (fderiv ℂ f w u) 0 := by
        simpa only [Function.comp_def] using hfd_w.comp_hasDerivAt (0 : ℂ) hline
      exact hc.deriv
    have hfu : ‖fderiv ℂ f w u‖ ≤ M / δ := hdφ ▸ hder
    calc ‖fderiv ℂ f w v‖ = ‖v‖ * ‖fderiv ℂ f w u‖ := by
          conv_lhs => rw [hv_eq]
          rw [(fderiv ℂ f w).map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hv_pos.le]
      _ ≤ ‖v‖ * (M / δ) := mul_le_mul_of_nonneg_left hfu hv_pos.le
      _ = M / δ * ‖v‖ := mul_comm _ _
  rw [Complex.sphericalDeriv_def]
  have hden : (1 : ℝ) ≤ 1 + ‖f w‖ ^ 2 := by linarith [sq_nonneg ‖f w‖]
  exact (div_le_self (norm_nonneg _) hden).trans hop

private lemma eventuallyEq_iteratedDeriv_eq {φ ψ : ℂ → ℂ} {z : ℂ}
    (h : φ =ᶠ[𝓝 z] ψ) (m : ℕ) : iteratedDeriv m φ z = iteratedDeriv m ψ z := by
  have haux : ∀ k : ℕ, iteratedDeriv k φ =ᶠ[𝓝 z] iteratedDeriv k ψ := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have hd : ∀ᶠ w in 𝓝 z, deriv (iteratedDeriv k φ) w = deriv (iteratedDeriv k ψ) w :=
        ih.eventually_nhds.mono fun _ hw ↦ Filter.EventuallyEq.deriv_eq hw
      exact hd.mono fun w hw ↦ by simpa only [iteratedDeriv_succ] using hw
  exact (haux m).self_of_nhds

private lemma iteratedDeriv_slice_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {h : E → ℂ} {m : ℕ} (hh : ContDiffAt ℂ m h 0) (u : E) :
    iteratedDeriv m (fun ζ : ℂ ↦ h (ζ • u)) 0 = iteratedFDeriv ℂ m h 0 (fun _ ↦ u) := by
  have haux : ∀ k ≤ m, ∀ᶠ ζ in 𝓝 (0 : ℂ),
      iteratedDeriv k (fun t : ℂ ↦ h (t • u)) ζ = iteratedFDeriv ℂ k h (ζ • u) (fun _ ↦ u) := by
    intro k hk
    induction k with
    | zero => exact Filter.Eventually.of_forall fun _ ↦ by simp
    | succ k ih =>
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      have hcd_ev : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℂ (k + 1) h y :=
        (hh.of_le (by exact_mod_cast hk)).eventually (by simp)
      have hcont : Continuous (fun ζ : ℂ ↦ ζ • u) := continuous_id.smul continuous_const
      have hline_tend : Tendsto (fun ζ : ℂ ↦ ζ • u) (𝓝 (0 : ℂ)) (𝓝 (0 : E)) := by
        simpa using hcont.tendsto (0 : ℂ)
      have hcd_slice : ∀ᶠ ζ in 𝓝 (0 : ℂ), ContDiffAt ℂ (k + 1) h ((0 : E) + ζ • u) := by
        simpa only [zero_add] using hline_tend.eventually hcd_ev
      filter_upwards [(ih hk').eventually_nhds, hcd_slice] with ζ hζ_eq hζ_cd
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hζ_eq]
      simpa only [zero_add] using hζ_cd.deriv_fderiv_add_smul
  simpa using (haux m le_rfl).self_of_nhds

private lemma norm_homogTaylorPoly_le_of_eventuallyEq_line_bound {n : ℕ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ))
    {u : EuclideanSpace ℂ (Fin n)} {ρ M : ℝ} (hρ : 0 < ρ) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) ρ))
    (hφ_eq : φ =ᶠ[𝓝 (0 : ℂ)] fun ζ : ℂ ↦ h (ζ • u))
    (hφ_bdd : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, ‖φ ζ‖ ≤ M) (m : ℕ) :
    ‖homogTaylorPoly h m u‖ ≤ M / ρ ^ m := by
  have hcd0 : ContDiffAt ℂ ω h 0 :=
    (hh.contDiffOn_of_finiteDimensional Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hρ
    (hφ_diff.mono closure_ball_subset_closedBall).diffContOnCl
    fun ζ hζ ↦ hφ_bdd ζ (Metric.sphere_subset_closedBall hζ)
  have heq : iteratedDeriv m φ 0 = iteratedFDeriv ℂ m h 0 (fun _ ↦ u) :=
    (eventuallyEq_iteratedDeriv_eq hφ_eq m).trans
      (iteratedDeriv_slice_eq_iteratedFDeriv (hcd0.of_le le_top) u)
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [homogTaylorPoly_def, ← heq, norm_mul, norm_inv, Complex.norm_natCast]
  calc (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m φ 0‖
        ≤ (m.factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * M / ρ ^ m) :=
          mul_le_mul_of_nonneg_left hder (inv_nonneg.mpr hfac_pos.le)
    _ = M / ρ ^ m := by field_simp [hfac_pos.ne', hρ.ne']

private lemma norm_homogTaylorPoly_scale_bound {n : ℕ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    {K q : ℝ} {m : ℕ} (hm : 1 ≤ m) (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hsphere : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖homogTaylorPoly h m v‖ ≤ K * q ^ m)
    (z : EuclideanSpace ℂ (Fin n)) :
    ‖homogTaylorPoly h m z‖ ≤ K * (‖z‖ * q) ^ m := by
  by_cases hz0 : z = 0
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hz0, homogTaylorPoly_succ_zero, norm_zero]
    positivity
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let v : EuclideanSpace ℂ (Fin n) := ((‖z‖ : ℝ) : ℂ)⁻¹ • z
    have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hz_pos.le, inv_mul_cancel₀ hz_pos.ne']
    have hzeq : z = ((‖z‖ : ℝ) : ℂ) • v := by simp [v, smul_smul, hz_pos.ne']
    have hpoly : homogTaylorPoly h m z = ((‖z‖ : ℝ) : ℂ) ^ m * homogTaylorPoly h m v := by
      conv_lhs => rw [hzeq]
      exact homogTaylorPoly_smul h m ((‖z‖ : ℝ) : ℂ) v
    calc ‖homogTaylorPoly h m z‖ = ‖z‖ ^ m * ‖homogTaylorPoly h m v‖ := by
          rw [hpoly, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
      _ ≤ ‖z‖ ^ m * (K * q ^ m) := by gcongr; exact hsphere v hv
      _ = K * (‖z‖ * q) ^ m := by rw [mul_pow]; ring

private lemma exists_closedBall_subset_unitBall_of_isCompact {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK : IsCompact K) (hKball : K ⊆ Metric.ball (0 : E) 1) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ K ⊆ Metric.closedBall (0 : E) R := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1 / 2, by norm_num, by norm_num, empty_subset _⟩
  obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKball hz₀K)
  let R : ℝ := (‖z₀‖ + 1) / 2
  refine ⟨R, by dsimp only [R]; linarith [norm_nonneg z₀], by dsimp only [R]; linarith,
    fun z hzK ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle : ‖z‖ ≤ ‖z₀‖ := hz₀_max hzK
  dsimp only [R]; linarith

private lemma eventually_const_mul_pow_le {M r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) :
    ∀ᶠ j in atTop, M * r ^ m j ≤ (r + η) ^ m j := by
  have hrη_pos : 0 < r + η := by linarith
  have hq_nn : 0 ≤ r / (r + η) := div_nonneg hr hrη_pos.le
  have hq_lt : r / (r + η) < 1 := (div_lt_one hrη_pos).mpr (by linarith)
  have htend : Tendsto (fun k : ℕ ↦ (r / (r + η)) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
  have hM1_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hev : ∀ᶠ k in atTop, (r / (r + η)) ^ k ≤ (max M 1)⁻¹ :=
    (htend.eventually (gt_mem_nhds (inv_pos.mpr hM1_pos))).mono fun _ hk ↦ hk.le
  filter_upwards [hm_top.eventually hev] with j hj
  have hmul : max M 1 * (r / (r + η)) ^ m j ≤ 1 := by
    calc max M 1 * (r / (r + η)) ^ m j ≤ max M 1 * (max M 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hj hM1_pos.le
      _ = 1 := mul_inv_cancel₀ hM1_pos.ne'
  have hpow_pos : 0 < (r + η) ^ m j := pow_pos hrη_pos (m j)
  calc M * r ^ m j ≤ max M 1 * r ^ m j :=
        mul_le_mul_of_nonneg_right (le_max_left M 1) (pow_nonneg hr _)
    _ = max M 1 * (r / (r + η)) ^ m j * (r + η) ^ m j := by
        rw [div_pow]; field_simp [hpow_pos.ne']
    _ ≤ 1 * (r + η) ^ m j := mul_le_mul_of_nonneg_right hmul hpow_pos.le
    _ = (r + η) ^ m j := one_mul _

end Helpers

section AlexanderTheorem

private lemma line_uniform_bound_of_bounded_origin {n : ℕ}
    {g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : ∀ k, DifferentiableOn ℂ (g k) (Metric.ball 0 1))
    {B : ℝ} (hB : ∀ k, ‖g k 0‖ ≤ B)
    (hrad : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      IsMontelNormalOn { h : ℂ → ℂ | ∃ k, h = restrictOriginLine (g k) c } (Metric.ball (0 : ℂ) 1))
    {u : EuclideanSpace ℂ (Fin n)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ M : ℝ, ∀ k : ℕ, ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, ‖g k (ζ • u)‖ ≤ M := by
  have hu1 : ‖u‖ = 1 := by simpa using hu
  by_contra hnot
  have hstep : ∀ m : ℕ, ∃ k > m, ∃ ζ ∈ Metric.closedBall (0 : ℂ) ρ, (m : ℝ) < ‖g k (ζ • u)‖ := by
    intro m
    have hcb : ∀ i : ℕ, ∃ C : ℝ, ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, ‖g i (ζ • u)‖ ≤ C := by
      intro i
      have hcont : ContinuousOn (fun ζ : ℂ ↦ ‖g i (ζ • u)‖) (Metric.closedBall (0 : ℂ) ρ) := by
        simpa only [restrictOriginLine_def] using
          ((differentiableOn_restrictOriginLine (hg i) hu1.le).continuousOn.mono
            (Metric.closedBall_subset_ball hρ1)).norm
      obtain ⟨ζ₀, _, hmax⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn
        (Metric.nonempty_closedBall.mpr hρ0.le) hcont
      exact ⟨‖g i (ζ₀ • u)‖, fun ζ hζ ↦ hmax hζ⟩
    choose C hC using hcb
    let M₀ : ℝ := max (m : ℝ) (∑ i ∈ Finset.range (m + 1), max (C i) 0) + 1
    have hnot' : ∃ k : ℕ, ∃ ζ ∈ Metric.closedBall (0 : ℂ) ρ, M₀ < ‖g k (ζ • u)‖ := by
      by_contra hall
      push Not at hall
      exact hnot ⟨M₀, hall⟩
    obtain ⟨k, ζ, hζ, hgt⟩ := hnot'
    have hkm : m < k := by
      by_contra hle
      have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have hCk : ‖g k (ζ • u)‖ ≤ ∑ i ∈ Finset.range (m + 1), max (C i) 0 :=
        ((hC k ζ hζ).trans (le_max_left _ _)).trans
          (Finset.single_le_sum (fun i _ ↦ le_max_right (C i) 0) hk_mem)
      have : M₀ ≥ ∑ i ∈ Finset.range (m + 1), max (C i) 0 + 1 := by
        dsimp only [M₀]; linarith [le_max_right (m : ℝ) (∑ i ∈ Finset.range (m + 1), max (C i) 0)]
      linarith
    have hm_lt : (m : ℝ) < ‖g k (ζ • u)‖ := by
      have : (m : ℝ) < M₀ := by
        dsimp only [M₀]; linarith [le_max_left (m : ℝ) (∑ i ∈ Finset.range (m + 1), max (C i) 0)]
      linarith
    exact ⟨k, hkm, ζ, hζ, hm_lt⟩
  let step : ℕ → ℕ := fun m ↦ (hstep m).choose
  have hstep_gt (m : ℕ) : m < step m := (hstep m).choose_spec.1
  have hstep_ex (m : ℕ) : ∃ ζ ∈ Metric.closedBall (0 : ℂ) ρ, (m : ℝ) < ‖g (step m) (ζ • u)‖ :=
    (hstep m).choose_spec.2
  let ψ : ℕ → ℕ := Nat.rec (step 0) fun j prev ↦ step (max prev (j + 1))
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦
    lt_of_le_of_lt (le_max_left _ _) (hstep_gt (max (ψ j) (j + 1)))
  have hψ_ex : ∀ j : ℕ, ∃ ζ ∈ Metric.closedBall (0 : ℂ) ρ, (j : ℝ) < ‖g (ψ j) (ζ • u)‖ := by
    intro j
    cases j with
    | zero => exact hstep_ex 0
    | succ j =>
      obtain ⟨ζ, hζ, hgt⟩ := hstep_ex (max (ψ j) (j + 1))
      refine ⟨ζ, hζ, lt_of_le_of_lt ?_ hgt⟩
      exact_mod_cast le_max_right (ψ j) (j + 1)
  obtain ⟨σ, hσ_strict, hcase⟩ := hrad u hu (fun j ↦ restrictOriginLine (g (ψ j)) u)
    fun j ↦ ⟨ψ j, rfl⟩
  rcases hcase with ⟨h, hh_diff, hconv⟩ | hinf
  · have hK_sub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.closedBall_subset_ball hρ1
    have hK_cpt : IsCompact (Metric.closedBall (0 : ℂ) ρ) := isCompact_closedBall 0 ρ
    obtain ⟨ζ₀, _, hmax⟩ := hK_cpt.exists_isMaxOn (Metric.nonempty_closedBall.mpr hρ0.le)
      (hh_diff.continuousOn.mono hK_sub).norm
    have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_cpt).mp
      (hconv.mono hK_sub)
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif 1 zero_lt_one)
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (‖h ζ₀‖ + 1)
    let j : ℕ := max N N₂
    have hjN : N ≤ j := le_max_left N N₂
    have hjN₂ : N₂ ≤ j := le_max_right N N₂
    obtain ⟨ζ, hζ, hgt⟩ := hψ_ex (σ j)
    have hdist : dist (h ζ) (g (ψ (σ j)) (ζ • u)) < 1 := by
      simpa only [restrictOriginLine_apply] using hN j hjN ζ hζ
    rw [dist_eq_norm] at hdist
    have hle_h : ‖h ζ‖ ≤ ‖h ζ₀‖ := hmax hζ
    have hle_g : ‖g (ψ (σ j)) (ζ • u)‖ ≤ ‖h ζ₀‖ + 1 := by
      have htri := norm_add_le (g (ψ (σ j)) (ζ • u) - h ζ) (h ζ)
      rw [sub_add_cancel, norm_sub_rev] at htri
      linarith
    have hj_le_σj : j ≤ σ j := hσ_strict.id_le j
    have hσj_ge : ‖h ζ₀‖ + 1 ≤ (σ j : ℝ) :=
      hN₂.trans (by exact_mod_cast hjN₂.trans hj_le_σj)
    linarith
  · have h0_mem : ({0} : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 :=
      singleton_subset_iff.mpr (mem_ball_self zero_lt_one)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hinf {0} h0_mem isCompact_singleton (B + 1))
    have hge := hN N le_rfl 0 (mem_singleton 0)
    simp only [restrictOriginLine_apply, zero_smul] at hge
    linarith [hB (ψ (σ N))]

private lemma ball_uniform_bound_of_bounded_origin {n : ℕ} (hn : 1 ≤ n)
    {g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : ∀ k, DifferentiableOn ℂ (g k) (Metric.ball 0 1))
    {B : ℝ} (hB : ∀ k, ‖g k 0‖ ≤ B)
    (hrad : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      IsMontelNormalOn { h : ℂ → ℂ | ∃ k, h = restrictOriginLine (g k) c } (Metric.ball (0 : ℂ) 1))
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ M : ℝ, ∀ k : ℕ, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R, ‖g k z‖ ≤ M := by
  let R₁ : ℝ := (2 * R + 1) / 3
  let R₂ : ℝ := (R + 2) / 3
  have hR_R₁ : R < R₁ := by dsimp only [R₁]; linarith
  have hR₁_R₂ : R₁ < R₂ := by dsimp only [R₁, R₂]; linarith
  have hR₂_1 : R₂ < 1 := by dsimp only [R₂]; linarith
  have hR₁_pos : 0 < R₁ := hR0.trans hR_R₁
  have hR₂_pos : 0 < R₂ := hR₁_pos.trans hR₁_R₂
  let q : ℝ := R₁ / R₂
  have hq_nn : 0 ≤ q := div_nonneg hR₁_pos.le hR₂_pos.le
  have hq_lt1 : q < 1 := (div_lt_one hR₂_pos).mpr hR₁_R₂
  let θ : ℝ := (q + 1) / 2
  have hq_lt_θ : q < θ := by dsimp only [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  let S : ℕ → Set (EuclideanSpace ℂ (Fin n)) := fun N ↦
    {u | u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∧
      ∀ k : ℕ, ∀ ζ ∈ Metric.closedBall (0 : ℂ) R₂, ‖g k (ζ • u)‖ ≤ (N + 1 : ℕ)}
  have hS_closed : ∀ N, IsClosed (S N) := by
    intro N
    have heq : S N = Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩
        ⋂ k : ℕ, ⋂ ζ : ℂ, ⋂ (_ : ζ ∈ Metric.closedBall (0 : ℂ) R₂),
          (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩
            (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖g k (ζ • u)‖) ⁻¹' Set.Iic ((N + 1 : ℕ) : ℝ)) := by
      ext u; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Iic]
      exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun k ζ hζ ↦ ⟨hu, h k ζ hζ⟩⟩,
        fun ⟨hu, h⟩ ↦ ⟨hu, fun k ζ hζ ↦ (h k ζ hζ).2⟩⟩
    rw [heq]
    refine Metric.isClosed_sphere.inter (isClosed_iInter fun k ↦ isClosed_iInter fun ζ ↦
      isClosed_iInter fun hζ ↦ ?_)
    have hmaps : MapsTo (fun u : EuclideanSpace ℂ (Fin n) ↦ ζ • u)
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (Metric.ball 0 1) := fun u hu ↦ by
      have hu1 : ‖u‖ = 1 := by simpa using hu
      have hζ' : ‖ζ‖ ≤ R₂ := by simpa using hζ
      rw [mem_ball_zero_iff, norm_smul, hu1, mul_one]; linarith
    have hcont : ContinuousOn (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖g k (ζ • u)‖)
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
      ((hg k).continuousOn.comp (continuous_const_smul ζ).continuousOn hmaps).norm
    exact hcont.preimage_isClosed_of_isClosed Metric.isClosed_sphere isClosed_Iic
  have hS_cover : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ ⋃ N, S N := by
    intro u hu
    obtain ⟨M, hM⟩ := line_uniform_bound_of_bounded_origin hg hB hrad hu hR₂_pos hR₂_1
    obtain ⟨N, hMN⟩ := exists_nat_ge M
    refine Set.mem_iUnion.mpr ⟨N, hu, fun k ζ hζ ↦ ?_⟩
    have hle : M ≤ ((N + 1 : ℕ) : ℝ) := hMN.trans (by exact_mod_cast Nat.le_succ N)
    exact (hM k ζ hζ).trans hle
  obtain ⟨N₀, u₀, η, hu₀, hη, hsub⟩ :=
    exists_sphere_ball_subset_of_iUnion_eq_univ hn hS_closed hS_cover
  obtain ⟨C, hC_pos, hC⟩ := norm_le_of_homogeneous_of_norm_le_sphere_ball hu₀ hη
  let K₀ : ℝ := ((N₀ + 1 : ℕ) : ℝ)
  have hK₀_ge1 : 1 ≤ K₀ := by dsimp only [K₀]; exact_mod_cast Nat.succ_pos N₀
  have hpoly_glob : ∀ (k m : ℕ), 1 ≤ m → ∀ z : EuclideanSpace ℂ (Fin n),
      ‖homogTaylorPoly (g k) m z‖ ≤ K₀ * (‖z‖ * (C / R₂)) ^ m := by
    intro k m hm z
    refine norm_homogTaylorPoly_scale_bound hm (by positivity) (by positivity) (fun v hv ↦ ?_) z
    have hloc : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩ Metric.ball u₀ η,
        ‖homogTaylorPoly (g k) m u‖ ≤ K₀ / R₂ ^ m := fun u hu ↦ by
      have hu1 : ‖u‖ = 1 := by simpa using hu.1
      refine norm_homogTaylorPoly_le_of_line_bound (hg k) hR₂_pos (fun ζ hζ ↦ ?_)
        (fun ζ hζ ↦ (hsub hu).2 k ζ hζ) m
      have hζ' : ‖ζ‖ ≤ R₂ := by simpa using hζ
      rw [mem_ball_zero_iff, norm_smul, hu1, mul_one]; linarith
    have hres := hC m hm (K₀ / R₂ ^ m) (by positivity) (homogTaylorPoly (g k) m)
      (differentiable_homogTaylorPoly (g k) m) (fun c w ↦ homogTaylorPoly_smul (g k) m c w)
      hloc v hv
    calc ‖homogTaylorPoly (g k) m v‖ ≤ (K₀ / R₂ ^ m) * C ^ m := hres
      _ = K₀ * (C / R₂) ^ m := by
          rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  have htail : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ k : ℕ,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R,
        ‖homogTaylorPoly (g k) m z‖ ≤ θ ^ m := by
    by_contra hnot
    have hstep : ∀ j : ℕ, ∃ m ≥ j + 1, ∃ k : ℕ,
        ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R,
          θ ^ m < ‖homogTaylorPoly (g k) m z‖ := by
      intro j
      by_contra hno
      push Not at hno
      exact hnot ⟨j + 1, Nat.succ_pos j, hno⟩
    choose ms hms_ge ks zs hzs_mem hzs_gt using hstep
    have hms_pos : ∀ j, 1 ≤ ms j := fun j ↦ le_trans (Nat.succ_pos j) (hms_ge j)
    have hms_top : Tendsto ms atTop atTop :=
      tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans (hms_ge j)) tendsto_id
    let M_unif : ℝ := K₀ * max (R₁ * (C / R₂)) 1
    have hM_unif_pos : 0 < M_unif := by positivity
    have hbdd_U : ∀ᶠ j in atTop, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R₁,
        ‖homogTaylorPoly (g (ks j)) (ms j) z‖ ≤ M_unif ^ ms j := by
      refine Filter.Eventually.of_forall fun j z hz ↦ ?_
      have hz_lt : ‖z‖ < R₁ := mem_ball_zero_iff.mp hz
      have hK_pow : K₀ ≤ K₀ ^ ms j := by
        simpa only [pow_one] using pow_le_pow_right₀ hK₀_ge1 (hms_pos j)
      have hbase_le : ‖z‖ * (C / R₂) ≤ max (R₁ * (C / R₂)) 1 :=
        (mul_le_mul_of_nonneg_right hz_lt.le (by positivity)).trans (le_max_left _ _)
      calc ‖homogTaylorPoly (g (ks j)) (ms j) z‖
            ≤ K₀ * (‖z‖ * (C / R₂)) ^ ms j := hpoly_glob (ks j) (ms j) (hms_pos j) z
        _ ≤ K₀ ^ ms j * (max (R₁ * (C / R₂)) 1) ^ ms j :=
            mul_le_mul hK_pow (pow_le_pow_left₀ (by positivity) hbase_le _) (by positivity)
              (by positivity)
        _ = M_unif ^ ms j := (mul_pow _ _ _).symm
    have hpt_U : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R₁, ∀ η' > 0,
        ∀ᶠ j in atTop, ‖homogTaylorPoly (g (ks j)) (ms j) z‖ ≤ (q + η') ^ ms j := by
      intro z hz η' hη'
      by_cases hz0 : z = 0
      · refine Filter.Eventually.of_forall fun j ↦ ?_
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hms_pos j; omega : ms j ≠ 0)
        rw [hz0, hd, homogTaylorPoly_succ_zero, norm_zero]
        positivity
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hz_lt : ‖z‖ < R₁ := mem_ball_zero_iff.mp hz
        let u : EuclideanSpace ℂ (Fin n) := ((‖z‖ : ℝ) : ℂ)⁻¹ • z
        have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hz_pos.le, inv_mul_cancel₀ hz_pos.ne']
        have hu1 : ‖u‖ = 1 := by simpa using hu_sph
        obtain ⟨Mu, hMu⟩ := line_uniform_bound_of_bounded_origin hg hB hrad hu_sph hR₂_pos hR₂_1
        have hzeq : z = ((‖z‖ : ℝ) : ℂ) • u := by simp [u, smul_smul, hz_pos.ne']
        filter_upwards [eventually_const_mul_pow_le (M := max Mu 0) hq_nn hη' hms_top] with j hj
        have hlu : ‖homogTaylorPoly (g (ks j)) (ms j) u‖ ≤ max Mu 0 / R₂ ^ ms j := by
          refine norm_homogTaylorPoly_le_of_line_bound (hg (ks j)) hR₂_pos (fun ζ hζ ↦ ?_)
            (fun ζ hζ ↦ (hMu (ks j) ζ hζ).trans (le_max_left _ _)) (ms j)
          have hζ' : ‖ζ‖ ≤ R₂ := by simpa using hζ
          rw [mem_ball_zero_iff, norm_smul, hu1, mul_one]; linarith
        have hpoly : homogTaylorPoly (g (ks j)) (ms j) z =
            ((‖z‖ : ℝ) : ℂ) ^ ms j * homogTaylorPoly (g (ks j)) (ms j) u := by
          conv_lhs => rw [hzeq]
          exact homogTaylorPoly_smul (g (ks j)) (ms j) ((‖z‖ : ℝ) : ℂ) u
        have hdiv_le : ‖z‖ / R₂ ≤ q := div_le_div_of_nonneg_right hz_lt.le hR₂_pos.le
        have hbound_j : ‖homogTaylorPoly (g (ks j)) (ms j) z‖ ≤ max Mu 0 * q ^ ms j := by
          calc ‖homogTaylorPoly (g (ks j)) (ms j) z‖
                = ‖z‖ ^ ms j * ‖homogTaylorPoly (g (ks j)) (ms j) u‖ := by
                  rw [hpoly, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
            _ ≤ ‖z‖ ^ ms j * (max Mu 0 / R₂ ^ ms j) :=
                  mul_le_mul_of_nonneg_left hlu (pow_nonneg hz_pos.le _)
            _ = max Mu 0 * (‖z‖ / R₂) ^ ms j := by
                  rw [← mul_div_assoc, mul_comm (‖z‖ ^ ms j), mul_div_assoc, ← div_pow]
            _ ≤ max Mu 0 * q ^ ms j :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_le _)
                    (le_max_right Mu 0)
        exact hbound_j.trans hj
    have hev := eventually_forall_norm_le_of_limsup_norm_le_euclidean Metric.isOpen_ball
      (isCompact_closedBall 0 R) (Metric.closedBall_subset_ball hR_R₁)
      (fun j ↦ (differentiable_homogTaylorPoly (g (ks j)) (ms j)).differentiableOn)
      hms_pos hms_top hM_unif_pos hq_nn hbdd_U hpt_U (sub_pos.mpr hq_lt_θ)
    obtain ⟨j, hj⟩ := hev.exists
    have hle := hj (zs j) (hzs_mem j)
    rw [add_sub_cancel] at hle
    linarith [hzs_gt j]
  obtain ⟨m₀, _, hm₀⟩ := htail
  let b : ℕ → ℝ := fun m ↦
    if m = 0 then max B 0 else if m < m₀ then K₀ * (R * (C / R₂)) ^ m else θ ^ m
  have hb_sum : Summable b := by
    have hgeom : Summable (fun m : ℕ ↦ θ ^ m) := summable_geometric_of_lt_one hθ_pos.le hθ_lt1
    refine hgeom.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_lt_nat m₀).subset fun m hm ↦ ?_
    change m < m₀
    by_contra hge
    have hne0 : m ≠ 0 := by omega
    apply hm
    simp [b, hne0, hge]
  refine ⟨∑' m, b m, fun k z hz ↦ ?_⟩
  have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    Metric.closedBall_subset_ball hR1 hz
  have hz_norm : ‖z‖ ≤ R := by simpa using hz
  have hsum := hasSum_homogTaylorPoly_of_ball (hg k) hz_ball
  refine hsum.norm_le_of_bounded hb_sum.hasSum fun m ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    simpa [b] using (hB k).trans (le_max_left B 0)
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    by_cases hlt : m < m₀
    · simp only [b, hm0, ↓reduceIte, hlt]
      exact (hpoly_glob k m hm1 z).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hz_norm (by positivity)) m) (by positivity))
    · simp only [b, hm0, ↓reduceIte, hlt]
      exact hm₀ m (not_lt.mp hlt) k z hz

private lemma line_tendsto_infty_of_origin_infty {n : ℕ}
    {g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hinf0 : Tendsto (fun k ↦ ‖g k 0‖) atTop atTop)
    (hrad : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      IsMontelNormalOn { h : ℂ → ℂ | ∃ k, h = restrictOriginLine (g k) c } (Metric.ball (0 : ℂ) 1))
    {u : EuclideanSpace ℂ (Fin n)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
    {ρ : ℝ} (hρ1 : ρ < 1) (M : ℝ) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, M ≤ ‖g k (ζ • u)‖ := by
  by_contra hnot
  have hstep : ∀ N : ℕ, ∃ k ≥ N, ∃ ζ ∈ Metric.closedBall (0 : ℂ) ρ, ‖g k (ζ • u)‖ < M := by
    intro N
    by_contra hno
    push Not at hno
    exact hnot ⟨N, hno⟩
  let ψ : ℕ → ℕ := Nat.rec (hstep 0).choose fun _ prev ↦ (hstep (prev + 1)).choose
  have hψ_strict : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hstep (ψ j + 1)).choose_spec.1
  have hψ_ex : ∀ j : ℕ, ∃ ζ ∈ Metric.closedBall (0 : ℂ) ρ, ‖g (ψ j) (ζ • u)‖ < M := by
    intro j
    cases j with
    | zero => exact (hstep 0).choose_spec.2
    | succ j => exact (hstep (ψ j + 1)).choose_spec.2
  obtain ⟨σ, hσ_strict, hcase⟩ := hrad u hu (fun j ↦ restrictOriginLine (g (ψ j)) u)
    fun j ↦ ⟨ψ j, rfl⟩
  rcases hcase with ⟨h, _, hconv⟩ | hinf
  · have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have ht0 : Tendsto (fun j ↦ g (ψ (σ j)) 0) atTop (𝓝 (h 0)) := by
      simpa [restrictOriginLine_apply, zero_smul] using hconv.tendsto_at h0_mem
    have hnorm_lim : Tendsto (fun j ↦ ‖g (ψ (σ j)) 0‖) atTop (𝓝 ‖h 0‖) := ht0.norm
    have hnorm_top : Tendsto (fun j ↦ ‖g (ψ (σ j)) 0‖) atTop atTop :=
      hinf0.comp (hψ_strict.comp hσ_strict).tendsto_atTop
    obtain ⟨j, hj1, hj2⟩ :=
      ((hnorm_lim.eventually (Metric.ball_mem_nhds ‖h 0‖ zero_lt_one)).and
        (hnorm_top.eventually (Filter.eventually_ge_atTop (‖h 0‖ + 2)))).exists
    rw [Real.dist_eq] at hj1
    linarith [(abs_lt.mp hj1).2]
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hinf (Metric.closedBall 0 ρ) (Metric.closedBall_subset_ball hρ1)
        (isCompact_closedBall 0 ρ) M)
    obtain ⟨ζ, hζ, hlt⟩ := hψ_ex (σ N)
    have hge := hN N le_rfl ζ hζ
    simp only [restrictOriginLine_apply] at hge
    linarith

private lemma tendstoLocallyUniformlyToInftyOn_of_origin_infty {n : ℕ} (hn : 1 ≤ n)
    {g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : ∀ k, DifferentiableOn ℂ (g k) (Metric.ball 0 1))
    (h1 : ∀ k, 1 ≤ ‖g k 0‖)
    (hinf0 : Tendsto (fun k ↦ ‖g k 0‖) atTop atTop)
    (hrad : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      IsMontelNormalOn { h : ℂ → ℂ | ∃ k, h = restrictOriginLine (g k) c }
        (Metric.ball (0 : ℂ) 1)) :
    TendstoLocallyUniformlyToInftyOn g (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  have hcone : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∃ N : ℕ, 1 ≤ N ∧ ∀ k ≥ N, ∀ ζ ∈ Metric.closedBall (0 : ℂ) (min (1 / 2) (N : ℝ)⁻¹),
        1 ≤ ‖g k (ζ • u)‖ := by
    intro u hu
    obtain ⟨N₁, hN₁⟩ := line_tendsto_infty_of_origin_infty hinf0 hrad hu (ρ := 1 / 2)
      (by norm_num) 1
    refine ⟨max N₁ 1, le_max_right N₁ 1, fun k hk ζ hζ ↦ hN₁ k ((le_max_left N₁ 1).trans hk) ζ ?_⟩
    exact Metric.closedBall_subset_closedBall (min_le_left _ _) hζ
  obtain ⟨k₀, δ, hδ_pos, hδ_le1, hball_inv⟩ :=
    exists_ball_ne_zero_inv_norm_le_of_sphere_cone_lower_bound hn zero_lt_one hg h1 hcone
  let h : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun k z ↦ (g k z)⁻¹
  have hh_diff : ∀ k ≥ k₀, DifferentiableOn ℂ (h k)
      (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ) := fun k hk z hz ↦
    ((hg k).mono (Metric.ball_subset_ball hδ_le1) z hz).inv (hball_inv k hk z hz).1
  let Q : ℕ → ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun k m ↦ homogTaylorPoly (h k) m
  have hQ_glob : ∀ k ≥ k₀, ∀ (m : ℕ) (z : EuclideanSpace ℂ (Fin n)),
      ‖Q k m z‖ ≤ 2 * (‖z‖ * (2 / δ)) ^ m := by
    intro k hk m z
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Q, homogTaylorPoly_zero, pow_zero, mul_one]
      exact (hball_inv k hk 0 (Metric.mem_ball_self hδ_pos)).2
    · refine norm_homogTaylorPoly_scale_bound hm zero_le_two (by positivity) (fun v hv ↦ ?_) z
      have hv1 : ‖v‖ = 1 := by simpa using hv
      have hmaps : MapsTo (fun ζ : ℂ ↦ ζ • v) (Metric.closedBall (0 : ℂ) (δ / 2))
          (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ) := fun ζ hζ ↦ by
        have hζ' : ‖ζ‖ ≤ δ / 2 := by simpa using hζ
        rw [mem_ball_zero_iff, norm_smul, hv1, mul_one]; linarith
      have hle := norm_homogTaylorPoly_le_of_line_bound (hh_diff k hk) (half_pos hδ_pos) hmaps
        (fun ζ hζ ↦ (hball_inv k hk (ζ • v) (hmaps hζ)).2) m
      calc ‖homogTaylorPoly (h k) m v‖ ≤ 2 / (δ / 2) ^ m := hle
        _ = 2 * (2 / δ) ^ m := by rw [div_pow, div_pow]; field_simp [hδ_pos.ne']
  have hQ_pt : ∀ (z : EuclideanSpace ℂ (Fin n)) {R₂ M : ℝ}, 0 < R₂ → R₂ < 1 → 0 < M →
      ∃ K ≥ k₀, ∀ k ≥ K, ∀ m : ℕ, ‖Q k m z‖ ≤ M⁻¹ * (‖z‖ / R₂) ^ m := by
    intro z R₂ M hR₂0 hR₂1 hM
    by_cases hz0 : z = 0
    · obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
        (hinf0.eventually (Filter.eventually_ge_atTop M))
      refine ⟨max k₀ K₁, le_max_left _ _, fun k hk m ↦ ?_⟩
      cases m with
      | zero =>
        simp only [Q, hz0, homogTaylorPoly_zero, pow_zero, mul_one, h, norm_inv]
        exact inv_anti₀ hM (hK₁ k ((le_max_right _ _).trans hk))
      | succ m =>
        simp only [Q, hz0, homogTaylorPoly_succ_zero, norm_zero]
        positivity
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let u : EuclideanSpace ℂ (Fin n) := ((‖z‖ : ℝ) : ℂ)⁻¹ • z
      have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hz_pos.le, inv_mul_cancel₀ hz_pos.ne']
      have hu1 : ‖u‖ = 1 := by simpa using hu_sph
      obtain ⟨K₁, hK₁⟩ := line_tendsto_infty_of_origin_infty hinf0 hrad hu_sph hR₂1 M
      refine ⟨max k₀ K₁, le_max_left _ _, fun k hk m ↦ ?_⟩
      have hk0 : k₀ ≤ k := (le_max_left _ _).trans hk
      have hk1 : K₁ ≤ k := (le_max_right _ _).trans hk
      let φ : ℂ → ℂ := fun ζ ↦ (g k (ζ • u))⁻¹
      have hmaps : MapsTo (fun ζ : ℂ ↦ ζ • u) (Metric.closedBall (0 : ℂ) R₂)
          (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := fun ζ hζ ↦ by
        have hζ' : ‖ζ‖ ≤ R₂ := by simpa using hζ
        rw [mem_ball_zero_iff, norm_smul, hu1, mul_one]; linarith
      have hφ_diff : DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) R₂) := fun ζ hζ ↦
        ((hg k).comp (differentiable_id.smul_const u).differentiableOn hmaps ζ hζ).inv
          (norm_pos_iff.mp (lt_of_lt_of_le hM (hK₁ k hk1 ζ hζ)))
      have hφ_eq : φ =ᶠ[𝓝 (0 : ℂ)] fun ζ : ℂ ↦ h k (ζ • u) :=
        Filter.Eventually.of_forall fun _ ↦ rfl
      have hφ_bdd : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R₂, ‖φ ζ‖ ≤ M⁻¹ := fun ζ hζ ↦ by
        rw [show ‖φ ζ‖ = ‖g k (ζ • u)‖⁻¹ from norm_inv _]
        exact inv_anti₀ hM (hK₁ k hk1 ζ hζ)
      have hlu := norm_homogTaylorPoly_le_of_eventuallyEq_line_bound hδ_pos (hh_diff k hk0)
        hR₂0 hφ_diff hφ_eq hφ_bdd m
      have hzeq : z = ((‖z‖ : ℝ) : ℂ) • u := by simp [u, smul_smul, hz_pos.ne']
      have hpoly : Q k m z = ((‖z‖ : ℝ) : ℂ) ^ m * Q k m u := by
        conv_lhs => rw [hzeq]
        exact homogTaylorPoly_smul (h k) m ((‖z‖ : ℝ) : ℂ) u
      calc ‖Q k m z‖ = ‖z‖ ^ m * ‖Q k m u‖ := by
            rw [hpoly, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
        _ ≤ ‖z‖ ^ m * (M⁻¹ / R₂ ^ m) := mul_le_mul_of_nonneg_left hlu (pow_nonneg hz_pos.le _)
        _ = M⁻¹ * (‖z‖ / R₂) ^ m := by rw [div_pow]; ring
  rw [tendstoLocallyUniformlyToInftyOn_iff]
  intro K hKball hK_cpt M_target
  obtain ⟨R, hR0, hR1, hKR⟩ := exists_closedBall_subset_unitBall_of_isCompact hK_cpt hKball
  let M_pos : ℝ := max M_target 1
  have hM_pos : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε : ℝ := M_pos⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hM_pos
  let R₁ : ℝ := (2 * R + 1) / 3
  let R₂ : ℝ := (R + 2) / 3
  have hR_R₁ : R < R₁ := by dsimp only [R₁]; linarith
  have hR₁_R₂ : R₁ < R₂ := by dsimp only [R₁, R₂]; linarith
  have hR₂_1 : R₂ < 1 := by dsimp only [R₂]; linarith
  have hR₁_pos : 0 < R₁ := hR0.trans hR_R₁
  have hR₂_pos : 0 < R₂ := hR₁_pos.trans hR₁_R₂
  let q : ℝ := R₁ / R₂
  have hq_nn : 0 ≤ q := div_nonneg hR₁_pos.le hR₂_pos.le
  have hq_lt1 : q < 1 := (div_lt_one hR₂_pos).mpr hR₁_R₂
  let θ : ℝ := (q + 1) / 2
  have hq_lt_θ : q < θ := by dsimp only [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have htail : ∃ k₁ ≥ k₀, ∃ m₀ ≥ 1, ∀ k ≥ k₁, ∀ m ≥ m₀,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R, ‖Q k m z‖ ≤ θ ^ m := by
    by_contra hnot
    have hstep : ∀ j : ℕ, ∃ k ≥ max k₀ j, ∃ m ≥ j + 1,
        ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R, θ ^ m < ‖Q k m z‖ := by
      intro j
      by_contra hno
      push Not at hno
      exact hnot ⟨max k₀ j, le_max_left _ _, j + 1, Nat.succ_pos j, hno⟩
    choose ks hks_ge ms hms_ge zs hzs_mem hzs_gt using hstep
    have hms_pos : ∀ j, 1 ≤ ms j := fun j ↦ le_trans (Nat.succ_pos j) (hms_ge j)
    have hms_top : Tendsto ms atTop atTop :=
      tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans (hms_ge j)) tendsto_id
    have hks_top : Tendsto ks atTop atTop :=
      tendsto_atTop_mono (fun j ↦ (le_max_right k₀ j).trans (hks_ge j)) tendsto_id
    let M_unif : ℝ := 2 * max (R₁ * (2 / δ)) 1
    have hM_unif_pos : 0 < M_unif := by positivity
    have hbdd_U : ∀ᶠ j in atTop, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R₁,
        ‖Q (ks j) (ms j) z‖ ≤ M_unif ^ ms j := by
      refine Filter.Eventually.of_forall fun j z hz ↦ ?_
      have hz_lt : ‖z‖ < R₁ := mem_ball_zero_iff.mp hz
      have h2_pow : (2 : ℝ) ≤ 2 ^ ms j := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hms_pos j)
      have hbase_le : ‖z‖ * (2 / δ) ≤ max (R₁ * (2 / δ)) 1 :=
        (mul_le_mul_of_nonneg_right hz_lt.le (by positivity)).trans (le_max_left _ _)
      calc ‖Q (ks j) (ms j) z‖ ≤ 2 * (‖z‖ * (2 / δ)) ^ ms j :=
            hQ_glob (ks j) ((le_max_left k₀ j).trans (hks_ge j)) (ms j) z
        _ ≤ 2 ^ ms j * (max (R₁ * (2 / δ)) 1) ^ ms j :=
            mul_le_mul h2_pow (pow_le_pow_left₀ (by positivity) hbase_le _) (by positivity)
              (by positivity)
        _ = M_unif ^ ms j := (mul_pow _ _ _).symm
    have hpt_U : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R₁, ∀ η' > 0,
        ∀ᶠ j in atTop, ‖Q (ks j) (ms j) z‖ ≤ (q + η') ^ ms j := by
      intro z hz η' hη'
      have hz_lt : ‖z‖ < R₁ := mem_ball_zero_iff.mp hz
      obtain ⟨Kz, _, hKz⟩ := hQ_pt z hR₂_pos hR₂_1 zero_lt_one
      filter_upwards [hks_top.eventually (Filter.eventually_ge_atTop Kz)] with j hj
      calc ‖Q (ks j) (ms j) z‖ ≤ (1 : ℝ)⁻¹ * (‖z‖ / R₂) ^ ms j := hKz (ks j) hj (ms j)
        _ = (‖z‖ / R₂) ^ ms j := by simp
        _ ≤ (q + η') ^ ms j := pow_le_pow_left₀ (div_nonneg (norm_nonneg z) hR₂_pos.le)
            ((div_le_div_of_nonneg_right hz_lt.le hR₂_pos.le).trans (by linarith)) _
    have hev := eventually_forall_norm_le_of_limsup_norm_le_euclidean Metric.isOpen_ball
      (isCompact_closedBall 0 R) (Metric.closedBall_subset_ball hR_R₁)
      (fun j ↦ (differentiable_homogTaylorPoly (h (ks j)) (ms j)).differentiableOn)
      hms_pos hms_top hM_unif_pos hq_nn hbdd_U hpt_U (sub_pos.mpr hq_lt_θ)
    obtain ⟨j, hj⟩ := hev.exists
    have hle := hj (zs j) (hzs_mem j)
    rw [add_sub_cancel] at hle
    linarith [hzs_gt j]
  obtain ⟨k₁, hk₁_ge, m₀, _, hm₀⟩ := htail
  have hlow : ∀ (m : ℕ) (η : ℝ), 0 < η → ∃ K_m ≥ k₀, ∀ k ≥ K_m,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R, ‖Q k m z‖ ≤ η := by
    intro m η hη
    let 𝒢 : Set (EuclideanSpace ℂ (Fin n) → ℂ) := { f | ∃ k ≥ k₀, f = Q k m }
    have h𝒢_diff : ∀ f ∈ 𝒢, DifferentiableOn ℂ f
        (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (R + 1)) := by
      rintro _ ⟨k, _, rfl⟩
      exact (differentiable_homogTaylorPoly (h k) m).differentiableOn
    have h𝒢_norm : IsMontelNormalOn 𝒢 (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (R + 1)) := by
      refine isMontelNormalOn_of_forall_compact_bound Metric.isOpen_ball
        (convex_ball 0 (R + 1)).isPreconnected h𝒢_diff fun C hC _ ↦ ?_
      refine ⟨2 * ((R + 1) * (2 / δ)) ^ m, ?_⟩
      rintro _ ⟨k, hk, rfl⟩ z hzC
      have hz_lt : ‖z‖ < R + 1 := mem_ball_zero_iff.mp (hC hzC)
      exact (hQ_glob k hk m z).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hz_lt.le (by positivity)) m)
        zero_le_two)
    have hQ_zero : ∀ z : EuclideanSpace ℂ (Fin n), Tendsto (fun k ↦ Q k m z) atTop (𝓝 0) := by
      intro z
      rw [Metric.tendsto_atTop]
      intro ε' hε'
      let A : ℝ := (‖z‖ / R₂) ^ m + 1
      have hA_pos : 0 < A := by positivity
      obtain ⟨Kz, _, hKz⟩ := hQ_pt z hR₂_pos hR₂_1 (div_pos (mul_pos two_pos hA_pos) hε')
      refine ⟨Kz, fun k hk ↦ ?_⟩
      rw [dist_zero_right]
      have hle := hKz k hk m
      have hinv : (2 * A / ε')⁻¹ = ε' / (2 * A) := by rw [inv_div]
      rw [hinv] at hle
      calc ‖Q k m z‖ ≤ ε' / (2 * A) * (‖z‖ / R₂) ^ m := hle
        _ ≤ ε' / (2 * A) * A :=
            mul_le_mul_of_nonneg_left (by dsimp only [A]; linarith) (by positivity)
        _ = ε' / 2 := by field_simp [hA_pos.ne']
        _ < ε' := half_lt_self hε'
    by_contra hnot
    have hstep : ∀ N : ℕ, ∃ k ≥ max k₀ N,
        ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R, η < ‖Q k m z‖ := by
      intro N
      by_contra hno
      push Not at hno
      exact hnot ⟨max k₀ N, le_max_left _ _, hno⟩
    let ψ : ℕ → ℕ := Nat.rec (hstep 0).choose fun _ prev ↦ (hstep (prev + 1)).choose
    have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_succ_le ((le_max_right k₀ (ψ j + 1)).trans (hstep (ψ j + 1)).choose_spec.1)
    have hψ_ge : ∀ j, k₀ ≤ ψ j := fun j ↦ by
      cases j with
      | zero => exact (le_max_left _ _).trans (hstep 0).choose_spec.1
      | succ j => exact (le_max_left _ _).trans (hstep (ψ j + 1)).choose_spec.1
    have hψ_ex : ∀ j, ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R, η < ‖Q (ψ j) m z‖ :=
      fun j ↦ by
        cases j with
        | zero => exact (hstep 0).choose_spec.2
        | succ j => exact (hstep (ψ j + 1)).choose_spec.2
    obtain ⟨σ, hσ_strict, hcase⟩ := h𝒢_norm (fun j ↦ Q (ψ j) m) fun j ↦ ⟨ψ j, hψ_ge j, rfl⟩
    have hsubR : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R ⊆ Metric.ball 0 (R + 1) :=
      Metric.closedBall_subset_ball (by linarith)
    rcases hcase with ⟨L, _, hconv⟩ | hinf
    · have hL_zero : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R, L z = 0 := by
        intro z hz
        have ht1 := hconv.tendsto_at (hsubR hz)
        have ht2 := (hQ_zero z).comp (hψ_strict.comp hσ_strict).tendsto_atTop
        exact tendsto_nhds_unique ht1 ht2
      have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall 0 R)).mp (hconv.mono hsubR)
      rw [Metric.tendstoUniformlyOn_iff] at hunif
      obtain ⟨j, hj⟩ := (hunif η hη).exists
      obtain ⟨z, hz, hgt⟩ := hψ_ex (σ j)
      have hdist := hj z hz
      rw [hL_zero z hz, dist_zero_left] at hdist
      linarith
    · have ht0 := (hQ_zero 0).comp (hψ_strict.comp hσ_strict).tendsto_atTop
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((hinf {0} (singleton_subset_iff.mpr (mem_ball_self (by linarith)))
          isCompact_singleton 1).and (ht0.eventually (Metric.ball_mem_nhds 0 zero_lt_one)))
      have h1' := (hN N le_rfl).1 0 (mem_singleton 0)
      have h2' := (hN N le_rfl).2
      rw [dist_zero_right] at h2'
      dsimp only [Function.comp_apply] at h1' h2'
      linarith
  have hθ_tend : Tendsto (fun m : ℕ ↦ θ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt1
  have htail_small : 0 < ε / 2 * (1 - θ) := mul_pos (half_pos hε_pos) (sub_pos.mpr hθ_lt1)
  obtain ⟨m_tail, hm_tail⟩ := Filter.eventually_atTop.mp
    (hθ_tend.eventually (gt_mem_nhds htail_small))
  let m₁ : ℕ := max m₀ m_tail
  have hm₁_ge : m₀ ≤ m₁ := le_max_left _ _
  have hθ_m₁ : θ ^ m₁ / (1 - θ) < ε / 2 :=
    (div_lt_iff₀ (sub_pos.mpr hθ_lt1)).mpr (hm_tail m₁ (le_max_right _ _))
  have hall_low : ∃ k_low ≥ k₀, ∀ m ∈ Finset.range m₁, ∀ k ≥ k_low,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R,
        ‖Q k m z‖ ≤ (ε / 2) / ((m₁ : ℝ) + 1) := by
    have hη_pos : 0 < (ε / 2) / ((m₁ : ℝ) + 1) := by positivity
    choose Km hKm0 hKm using fun m ↦ hlow m ((ε / 2) / ((m₁ : ℝ) + 1)) hη_pos
    let k_low : ℕ := max k₀ ((Finset.range m₁).sup Km)
    refine ⟨k_low, le_max_left _ _, fun m hm k hk z hz ↦ ?_⟩
    have hle : Km m ≤ k := ((Finset.le_sup hm).trans (le_max_right _ _)).trans hk
    exact hKm m k hle z hz
  obtain ⟨k_low, _, hk_low⟩ := hall_low
  refine Filter.eventually_atTop.mpr ⟨max k₁ k_low, fun k hk z hzK ↦ ?_⟩
  have hk_k₁ : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk_k₀ : k₀ ≤ k := hk₁_ge.trans hk_k₁
  have hk_low' : k_low ≤ k := (le_max_right _ _).trans hk
  have hzR : z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R := hKR hzK
  have hz_norm : ‖z‖ ≤ R := by simpa using hzR
  let p_term : ℕ → ℂ := fun m ↦ Q k m z
  let H : ℂ → ℂ := fun ζ ↦ ∑' m : ℕ, ζ ^ m * p_term m
  have hp_tail : ∀ m ≥ m₁, ‖p_term m‖ ≤ θ ^ m := fun m hm ↦
    hm₀ k hk_k₁ m (hm₁_ge.trans hm) z hzR
  let q_series : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ p_term
  let ρ_inv : ℝ := θ⁻¹
  have hρ_inv_gt1 : 1 < ρ_inv := one_lt_inv_iff₀.mpr ⟨hθ_pos, hθ_lt1⟩
  let ρ_nn : ℝ≥0 := ⟨ρ_inv, by positivity⟩
  have hrad_ge : (ρ_nn : ℝ≥0∞) ≤ q_series.radius := by
    let B_ser : ℝ := max 1 ((Finset.range m₁).sup' (by
      have : 0 < m₁ := lt_of_lt_of_le (by omega) hm₁_ge
      exact Finset.nonempty_range_iff.mpr this.ne')
        fun m ↦ ‖p_term m‖ * ρ_inv ^ m)
    refine q_series.le_radius_of_bound B_ser fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    change ‖p_term m‖ * ρ_inv ^ m ≤ B_ser
    by_cases hm : m < m₁
    · exact (Finset.le_sup' (f := fun j ↦ ‖p_term j‖ * ρ_inv ^ j)
        (Finset.mem_range.mpr hm)).trans (le_max_right _ _)
    · have hle : ‖p_term m‖ * ρ_inv ^ m ≤ 1 := by
        calc ‖p_term m‖ * ρ_inv ^ m ≤ θ ^ m * θ⁻¹ ^ m :=
              mul_le_mul_of_nonneg_right (hp_tail m (not_lt.mp hm)) (by positivity)
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hθ_pos.ne', one_pow]
      exact hle.trans (le_max_left _ _)
  let R_disc : ℝ := min ρ_inv R⁻¹
  have hR_disc_gt1 : 1 < R_disc :=
    lt_min hρ_inv_gt1 (one_lt_inv_iff₀.mpr ⟨hR0, hR1⟩)
  have hmaps_disc : MapsTo (fun ζ : ℂ ↦ ζ • z) (Metric.ball (0 : ℂ) R_disc)
      (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := fun ζ hζ ↦ by
    have hζ_lt : ‖ζ‖ < R_disc := mem_ball_zero_iff.mp hζ
    have hζ_R : ‖ζ‖ < R⁻¹ := hζ_lt.trans_le (min_le_right _ _)
    rw [mem_ball_zero_iff, norm_smul]
    calc ‖ζ‖ * ‖z‖ ≤ ‖ζ‖ * R := mul_le_mul_of_nonneg_left hz_norm (norm_nonneg ζ)
      _ < R⁻¹ * R := mul_lt_mul_of_pos_right hζ_R hR0
      _ = 1 := inv_mul_cancel₀ hR0.ne'
  have hH_analytic : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) R_disc) := by
    have hH_eq : H = q_series.sum := by
      ext ζ
      change ∑' m : ℕ, ζ ^ m * p_term m = FormalMultilinearSeries.ofScalarsSum p_term ζ
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact tsum_congr fun m ↦ by simp [smul_eq_mul, mul_comm]
    rw [hH_eq]
    have hρ_nn_pos : (0 : ℝ≥0) < ρ_nn := zero_lt_one.trans hρ_inv_gt1
    have hpos : 0 < q_series.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hρ_nn_pos) hrad_ge
    refine (q_series.hasFPowerSeriesOnBall hpos).analyticOnNhd.mono fun ζ hζ ↦ ?_
    rw [mem_eball_zero_iff]
    have hζ_le : ‖ζ‖ < ρ_inv := (mem_ball_zero_iff.mp hζ).trans_le (min_le_left _ _)
    exact (eNorm_lt_coe.mpr (show ‖ζ‖₊ < ρ_nn from hζ_le)).trans_le hrad_ge
  have hprod_analytic : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ g k (ζ • z) * H ζ)
      (Metric.ball (0 : ℂ) R_disc) :=
    (((hg k).comp (differentiable_id.smul_const z).differentiableOn hmaps_disc).analyticOnNhd
      Metric.isOpen_ball).mul hH_analytic
  have hprod_ev : (fun ζ : ℂ ↦ g k (ζ • z) * H ζ) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    have h0_nhds : Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ ∈ 𝓝 ((0 : ℂ) • z) := by
      rw [zero_smul]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)
    have hcont_line : ContinuousAt (fun ζ : ℂ ↦ ζ • z) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hnhds_ball := hcont_line.preimage_mem_nhds h0_nhds
    filter_upwards [hnhds_ball] with ζ hζ_ball
    have hsum_inv := hasSum_homogTaylorPoly_of_ball (hh_diff k hk_k₀) hζ_ball
    have hH_val : H ζ = (g k (ζ • z))⁻¹ := by
      have hcongr : (fun m : ℕ ↦ ζ ^ m * p_term m) = fun m : ℕ ↦ Q k m (ζ • z) :=
        funext fun m ↦ (homogTaylorPoly_smul (h k) m ζ z).symm
      dsimp only [H]; rw [hcongr, hsum_inv.tsum_eq]
    rw [hH_val, mul_inv_cancel₀ (hball_inv k hk_k₀ (ζ • z) hζ_ball).1]
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R_disc := by
    simpa [mem_ball_zero_iff] using hR_disc_gt1
  have hprod_one : g k z * H 1 = 1 := by
    have heq := hprod_analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) R_disc).isPreconnected (Metric.mem_ball_self (by linarith))
      hprod_ev h1_mem
    simpa using heq
  have hgk_ne : g k z ≠ 0 := left_ne_zero_of_mul_eq_one hprod_one
  have hinv_eq : (g k z)⁻¹ = H 1 := by
    have hmul := congrArg (fun w : ℂ ↦ (g k z)⁻¹ * w) hprod_one
    simpa [← mul_assoc, inv_mul_cancel₀ hgk_ne] using hmul.symm
  have hgeom_tail : HasSum (fun m : ℕ ↦ θ ^ (m + m₁)) (θ ^ m₁ / (1 - θ)) := by
    have h1 := (hasSum_geometric_of_lt_one hθ_pos.le hθ_lt1).mul_left (θ ^ m₁)
    rw [← div_eq_mul_inv] at h1
    exact h1.congr_fun fun m ↦ by rw [pow_add, mul_comm]
  have hsumm_p : Summable (fun m : ℕ ↦ ‖p_term m‖) := by
    have hshift : Summable (fun m : ℕ ↦ ‖p_term (m + m₁)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ hp_tail (m + m₁) (Nat.le_add_left m₁ m)) hgeom_tail.summable
    exact (summable_nat_add_iff m₁).mp hshift
  have hH1_le : ‖H 1‖ ≤ ε := by
    have hH1_eq : H 1 = ∑' m : ℕ, p_term m := by
      dsimp only [H]; simp
    rw [hH1_eq]
    have hle_sum : ‖∑' m : ℕ, p_term m‖ ≤ ∑' m : ℕ, ‖p_term m‖ :=
      norm_tsum_le_tsum_norm hsumm_p
    rw [← hsumm_p.sum_add_tsum_nat_add m₁] at hle_sum
    have hlow_sum : ∑ m ∈ Finset.range m₁, ‖p_term m‖ ≤ ε / 2 := by
      calc ∑ m ∈ Finset.range m₁, ‖p_term m‖
            ≤ ∑ _m ∈ Finset.range m₁, ((ε / 2) / ((m₁ : ℝ) + 1)) :=
              Finset.sum_le_sum fun m hm ↦ hk_low m hm k hk_low' z hzR
        _ = (m₁ : ℝ) * ((ε / 2) / ((m₁ : ℝ) + 1)) := by simp
        _ ≤ ((m₁ : ℝ) + 1) * ((ε / 2) / ((m₁ : ℝ) + 1)) := by
              gcongr; linarith
        _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < (m₁ : ℝ) + 1).ne']
    have htail_sum : ∑' m : ℕ, ‖p_term (m + m₁)‖ ≤ θ ^ m₁ / (1 - θ) := by
      rw [← hgeom_tail.tsum_eq]
      exact ((summable_nat_add_iff m₁).mpr hsumm_p).tsum_le_tsum
        (fun m ↦ hp_tail (m + m₁) (Nat.le_add_left m₁ m)) hgeom_tail.summable
    linarith
  have hnorm_inv : ‖g k z‖⁻¹ ≤ M_pos⁻¹ := by
    rw [← norm_inv, hinv_eq]
    exact hH1_le
  have hge_Mpos : M_pos ≤ ‖g k z‖ :=
    (inv_le_inv₀ (norm_pos_iff.mpr hgk_ne) hM_pos).mp hnorm_inv
  exact (le_max_left M_target 1).trans hge_Mpos

/-- **Alexander's radial separate-normality theorem**: if `ℱ` is a family of holomorphic functions
on the Euclidean unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` whose restriction to
every complex line through the origin is Montel normal on `Metric.ball (0 : ℂ) 1`, then `ℱ` is
Montel normal on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
theorem isMontelNormalOn_unitBall_of_forall_sphere_restrictOriginLine {n : ℕ}
    {ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ)}
    (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f (Metric.ball 0 1))
    (hrad : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      IsMontelNormalOn { g : ℂ → ℂ | ∃ f ∈ ℱ, g = restrictOriginLine f c }
        (Metric.ball (0 : ℂ) 1)) :
    IsMontelNormalOn ℱ (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  rw [isMontelNormalOn_iff]
  intro f hf
  by_cases hbdd0 : ∃ B : ℝ, ∀ N : ℕ, ∃ k ≥ N, ‖f k 0‖ ≤ B
  · obtain ⟨B, hB⟩ := hbdd0
    let φ : ℕ → ℕ := Nat.rec (hB 0).choose fun _ prev ↦ (hB (prev + 1)).choose
    have hφ_strict : StrictMono φ :=
      strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hB (φ j + 1)).choose_spec.1
    have hφ_bdd : ∀ j, ‖f (φ j) 0‖ ≤ B := fun j ↦ by
      cases j with
      | zero => exact (hB 0).choose_spec.2
      | succ j => exact (hB (φ j + 1)).choose_spec.2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hmem : ∀ j, f (φ j) 0 ∈ Metric.closedBall (0 : ℂ) B := fun j ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hφ_bdd j
      obtain ⟨a, _, σ, hσ_strict, hconv⟩ :=
        (isCompact_closedBall (0 : ℂ) B).tendsto_subseq hmem
      refine ⟨φ ∘ σ, hφ_strict.comp hσ_strict, Or.inl ⟨fun _ ↦ a, differentiableOn_const a, ?_⟩⟩
      refine (tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_).tendstoLocallyUniformlyOn
      filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hconv ε hε)] with
        j hj z _
      have hz0 : z = 0 := Subsingleton.elim z 0
      simpa [hz0, dist_comm] using hj
    · let g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun j ↦ f (φ j)
      have hg_diff : ∀ j, DifferentiableOn ℂ (g j) (Metric.ball 0 1) := fun j ↦ hℱ _ (hf (φ j))
      have hrad_g : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          IsMontelNormalOn { h : ℂ → ℂ | ∃ j, h = restrictOriginLine (g j) c }
            (Metric.ball (0 : ℂ) 1) := fun c hc ↦
        (hrad c hc).mono_family fun _ ⟨j, hj⟩ ↦ ⟨f (φ j), hf (φ j), hj⟩
      have hnorm_range : IsMontelNormalOn (Set.range g)
          (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
        refine isMontelNormalOn_of_forall_compact_bound Metric.isOpen_ball
          (convex_ball 0 1).isPreconnected (fun _ ⟨j, hj⟩ ↦ hj ▸ hg_diff j) fun K hKball hK ↦ ?_
        obtain ⟨R, hR0, hR1, hKR⟩ := exists_closedBall_subset_unitBall_of_isCompact hK hKball
        obtain ⟨M, hM⟩ := ball_uniform_bound_of_bounded_origin hn hg_diff hφ_bdd hrad_g hR0 hR1
        exact ⟨M, fun _ ⟨j, hj⟩ z hzK ↦ hj ▸ hM j z (hKR hzK)⟩
      obtain ⟨σ, hσ_strict, hsub⟩ := hnorm_range g fun j ↦ ⟨j, rfl⟩
      exact ⟨φ ∘ σ, hφ_strict.comp hσ_strict, hsub⟩
  · push Not at hbdd0
    have hinf0 : Tendsto (fun k ↦ ‖f k 0‖) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        let ⟨N, hN⟩ := hbdd0 b; ⟨N, fun k hk ↦ (hN k hk).le⟩
    obtain ⟨N₁, hN₁⟩ := hbdd0 1
    let φ : ℕ → ℕ := fun k ↦ k + N₁
    have hφ_strict : StrictMono φ := fun _ _ h ↦ Nat.add_lt_add_right h N₁
    let g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun k ↦ f (φ k)
    have h1 : ∀ k, 1 ≤ ‖g k 0‖ := fun k ↦ (hN₁ (k + N₁) (Nat.le_add_left N₁ k)).le
    have hinf_g : Tendsto (fun k ↦ ‖g k 0‖) atTop atTop := hinf0.comp hφ_strict.tendsto_atTop
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨φ, hφ_strict, Or.inr ?_⟩
      rw [tendstoLocallyUniformlyToInftyOn_iff]
      intro K _ _ M
      filter_upwards [hinf_g.eventually (Filter.eventually_ge_atTop M)] with k hk z _
      have hz0 : z = 0 := Subsingleton.elim z 0
      simpa [hz0] using hk
    · have hg_diff : ∀ j, DifferentiableOn ℂ (g j) (Metric.ball 0 1) := fun j ↦ hℱ _ (hf (φ j))
      have hrad_g : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          IsMontelNormalOn { h : ℂ → ℂ | ∃ j, h = restrictOriginLine (g j) c }
            (Metric.ball (0 : ℂ) 1) := fun c hc ↦
        (hrad c hc).mono_family fun _ ⟨j, hj⟩ ↦ ⟨f (φ j), hf (φ j), hj⟩
      exact ⟨φ, hφ_strict,
        Or.inr (tendstoLocallyUniformlyToInftyOn_of_origin_infty hn hg_diff h1 hinf_g hrad_g)⟩

/-- **Full radial characterization of normal families on the unit ball**: a family `ℱ` of
holomorphic functions on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` is Montel normal on `𝔹ⁿ` if
and only if its restriction to every complex line through the origin is Montel normal on
`Metric.ball (0 : ℂ) 1`. -/
theorem isMontelNormalOn_unitBall_iff_forall_sphere_restrictOriginLine {n : ℕ}
    {ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ)}
    (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f (Metric.ball 0 1)) :
    IsMontelNormalOn ℱ (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) ↔
      ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        IsMontelNormalOn { g : ℂ → ℂ | ∃ f ∈ ℱ, g = restrictOriginLine f c }
          (Metric.ball (0 : ℂ) 1) := by
  refine ⟨fun hnorm c hc ↦ ?_,
    isMontelNormalOn_unitBall_of_forall_sphere_restrictOriginLine hℱ⟩
  have hc1 : ‖c‖ = 1 := by simpa using hc
  have hmaps : MapsTo (fun ζ : ℂ ↦ ζ • c) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := mapsTo_smul_unitBall hc1.le
  rw [isMontelNormalOn_iff]
  intro g hg
  choose f hf hfg using hg
  obtain ⟨φ, hφ_strict, hcase⟩ := hnorm f hf
  refine ⟨φ, hφ_strict, ?_⟩
  rcases hcase with ⟨L, hL_diff, hconv⟩ | hinf
  · refine Or.inl ⟨restrictOriginLine L c, differentiableOn_restrictOriginLine hL_diff hc1.le, ?_⟩
    have hcomp := hconv.comp (fun ζ : ℂ ↦ ζ • c) hmaps
      (continuous_id.smul continuous_const).continuousOn
    rw [restrictOriginLine_def]
    refine hcomp.congr fun k ζ _ ↦ ?_
    rw [hfg (φ k), restrictOriginLine_apply]
    rfl
  · refine Or.inr ?_
    rw [tendstoLocallyUniformlyToInftyOn_iff]
    intro K hKball hK_cpt M
    have hKc_cpt : IsCompact ((fun ζ : ℂ ↦ ζ • c) '' K) :=
      hK_cpt.image (continuous_id.smul continuous_const)
    have hKc_sub : (fun ζ : ℂ ↦ ζ • c) '' K ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      image_subset_iff.mpr (hKball.trans hmaps)
    filter_upwards [hinf _ hKc_sub hKc_cpt M] with k hk ζ hζK
    rw [hfg (φ k), restrictOriginLine_apply]
    exact hk (ζ • c) (mem_image_of_mem _ hζK)

/-- **Repaired radial-orbit characterization of normal holomorphic functions on `𝔹ⁿ`**: a
holomorphic function `f` on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` is normal on `𝔹ⁿ` if and
only if for every unit vector `c ∈ Metric.sphere 0 1`, the restricted `Aut(𝔹ⁿ)`-orbit
`{ ζ ↦ f (γ (ζ • c)) | γ ∈ Aut(𝔹ⁿ) }` is Montel normal on `Metric.ball (0 : ℂ) 1`. -/
theorem isNormalOnUnitBall_iff_forall_sphere_isMontelNormalOn_translates {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    IsNormalOnUnitBall f ↔
      ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        IsMontelNormalOn
          { g : ℂ → ℂ | ∃ γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
            IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ∧
            g = restrictOriginLine (f ∘ γ) c }
          (Metric.ball (0 : ℂ) 1) := by
  let ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ) := { h |
    ∃ γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
      IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ∧ h = f ∘ γ }
  have hℱ : ∀ h ∈ ℱ, DifferentiableOn ℂ h (Metric.ball 0 1) := by
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨hγ_diff, hγ_bij, -⟩ := isBiholomorphicOn_iff.mp hγ
    exact hf.comp hγ_diff hγ_bij.mapsTo
  rw [isNormalOnUnitBall_iff, isMontelNormalOn_unitBall_iff_forall_sphere_restrictOriginLine hℱ]
  refine forall₂_congr fun c _ ↦ ?_
  have hset : { g : ℂ → ℂ | ∃ h ∈ ℱ, g = restrictOriginLine h c } =
      { g : ℂ → ℂ | ∃ γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
        IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ∧
        g = restrictOriginLine (f ∘ γ) c } := by
    ext g
    simp only [ℱ, mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨γ, hγ, rfl⟩, hg⟩ ↦ ⟨γ, hγ, hg⟩, fun ⟨γ, hγ, hg⟩ ↦ ⟨f ∘ γ, ⟨γ, hγ, rfl⟩, hg⟩⟩
  rw [hset]

end AlexanderTheorem

section HartogsPartialSumBridge

/-- **Partial-sum normality bridge for Hartogs's formal power series theorem**: if the family of
homogeneous partial sums `f_m(z) = ∑_{k ≤ m} homogPart F k z` of a formal power series
`F : MvPowerSeries (Fin n) ℂ` is Montel normal at the origin `0`, then `F` is convergent. -/
theorem isConvergentMvPowerSeries_of_isMontelNormalAt_partialSums {n : ℕ}
    {F : MvPowerSeries (Fin n) ℂ}
    (hnorm : IsMontelNormalAt
      (Set.range fun m : ℕ ↦ fun z : EuclideanSpace ℂ (Fin n) ↦
        ∑ k ∈ Finset.range (m + 1), homogPart F k z) 0) :
    IsConvergentMvPowerSeries F := by
  let S_part : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun m z ↦
    ∑ k ∈ Finset.range (m + 1), homogPart F k z
  obtain ⟨U, hU_open, h0U, hU_norm⟩ := isMontelNormalAt_iff.mp hnorm
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  have hS0 : ∀ m : ℕ, S_part m 0 = F.coeff 0 := fun m ↦ by
    dsimp only [S_part]
    rw [Finset.sum_eq_single 0]
    · exact homogPart_zero F 0
    · intro k _ hk0
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      exact homogPart_succ_zero F j
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.succ_pos m))).elim
  have hbdd_ball : ∃ M : ℝ, ∀ m : ℕ, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (r / 2),
      ‖S_part m z‖ ≤ M := by
    by_contra hnot
    have hstep : ∀ N : ℕ, ∃ m : ℕ, ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (r / 2),
        (N : ℝ) < ‖S_part m z‖ := by
      intro N
      by_contra hno
      push Not at hno
      exact hnot ⟨N, hno⟩
    choose ms zs hzs_mem hzs_gt using hstep
    obtain ⟨σ, hσ_strict, hcase⟩ := hU_norm (fun j ↦ S_part (ms j)) fun j ↦ ⟨ms j, rfl⟩
    have hK_sub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hK_cpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (r / 2)) :=
      isCompact_closedBall 0 (r / 2)
    rcases hcase with ⟨L, hL_diff, hconv⟩ | hinf
    · obtain ⟨z₀, _, hmax⟩ := hK_cpt.exists_isMaxOn
        (Metric.nonempty_closedBall.mpr (half_pos hr_pos).le)
        (hL_diff.continuousOn.mono hK_sub).norm
      have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_cpt).mp
        (hconv.mono hK_sub)
      rw [Metric.tendstoUniformlyOn_iff] at hunif
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hunif 1 zero_lt_one)
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge (‖L z₀‖ + 1)
      let j : ℕ := max N₁ N₂
      have hdist : dist (L (zs (σ j))) (S_part (ms (σ j)) (zs (σ j))) < 1 :=
        hN₁ j (le_max_left _ _) (zs (σ j)) (hzs_mem (σ j))
      rw [dist_eq_norm] at hdist
      have hle_L : ‖L (zs (σ j))‖ ≤ ‖L z₀‖ := hmax (hzs_mem (σ j))
      have hle_S : ‖S_part (ms (σ j)) (zs (σ j))‖ ≤ ‖L z₀‖ + 1 := by
        have htri := norm_add_le (S_part (ms (σ j)) (zs (σ j)) - L (zs (σ j))) (L (zs (σ j)))
        rw [sub_add_cancel, norm_sub_rev] at htri
        linarith
      have hge : ‖L z₀‖ + 1 ≤ (σ j : ℝ) :=
        hN₂.trans (by exact_mod_cast (le_max_right N₁ N₂).trans (hσ_strict.id_le j))
      linarith [hzs_gt (σ j)]
    · obtain ⟨j, hj⟩ := (hinf {0} (singleton_subset_iff.mpr h0U) isCompact_singleton
        (‖F.coeff 0‖ + 1)).exists
      have hge := hj 0 (mem_singleton 0)
      dsimp only at hge
      rw [hS0] at hge
      linarith
  obtain ⟨M, hM⟩ := hbdd_ball
  let M' : ℝ := max M 0
  refine isConvergentMvPowerSeries_of_forall_sphere_restrictLine fun u hu ↦ ?_
  have hu1 : ‖u‖ = 1 := by simpa using hu
  rw [isConvergentPowerSeries_iff_exists_bound]
  refine ⟨r / 2, half_pos hr_pos, 2 * M', fun m ↦ ?_⟩
  have hru_mem : ((r / 2 : ℝ) : ℂ) • u ∈
      Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (r / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr_pos).le, hu1, mul_one]
  have hterm_le : ‖homogPart F m (((r / 2 : ℝ) : ℂ) • u)‖ ≤ 2 * M' := by
    cases m with
    | zero =>
      have h0 := hM 0 (((r / 2 : ℝ) : ℂ) • u) hru_mem
      have heq : S_part 0 (((r / 2 : ℝ) : ℂ) • u) = homogPart F 0 (((r / 2 : ℝ) : ℂ) • u) := by
        simp [S_part]
      rw [heq] at h0
      linarith [le_max_left M 0, le_max_right M 0]
    | succ m =>
      have hdiff : homogPart F (m + 1) (((r / 2 : ℝ) : ℂ) • u) =
          S_part (m + 1) (((r / 2 : ℝ) : ℂ) • u) - S_part m (((r / 2 : ℝ) : ℂ) • u) := by
        simp [S_part, Finset.sum_range_succ]
      rw [hdiff]
      have h1 := (hM (m + 1) _ hru_mem).trans (le_max_left M 0)
      have h2 := (hM m _ hru_mem).trans (le_max_left M 0)
      linarith [norm_sub_le (S_part (m + 1) (((r / 2 : ℝ) : ℂ) • u))
        (S_part m (((r / 2 : ℝ) : ℂ) • u))]
  rw [← homogPart_eq_restrictLine_coeff]
  rw [homogPart_smul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (half_pos hr_pos).le, mul_comm] at hterm_le
  exact hterm_le

end HartogsPartialSumBridge

section Witnesses

/-- Positive `n = 2` witness for Alexander's radial separate-normality theorem: the family
`{ z ↦ (k + 1 : ℂ)⁻¹ * z 0 + z 1 | k : ℕ }` on `Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1` is
holomorphic, normal on every complex line through the origin, and Montel normal on `𝔹²`. -/
theorem isMontelNormalOn_scaledProjFamily_fin_two :
    let ℱ : Set (EuclideanSpace ℂ (Fin 2) → ℂ) :=
      Set.range fun k : ℕ ↦ fun z : EuclideanSpace ℂ (Fin 2) ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * z 0 + z 1
    (∀ f ∈ ℱ, DifferentiableOn ℂ f (Metric.ball 0 1)) ∧
    (∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      IsMontelNormalOn { g : ℂ → ℂ | ∃ f ∈ ℱ, g = restrictOriginLine f c }
        (Metric.ball (0 : ℂ) 1)) ∧
    IsMontelNormalOn ℱ (Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  intro ℱ
  have hℱ_diff : ∀ f ∈ ℱ, DifferentiableOn ℂ f (Metric.ball 0 1) := by
    rintro _ ⟨k, rfl⟩
    have h0 : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable
    have h1 : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable
    exact ((h0.const_mul (((k + 1 : ℕ) : ℂ)⁻¹)).add h1).differentiableOn
  have hrad : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      IsMontelNormalOn { g : ℂ → ℂ | ∃ f ∈ ℱ, g = restrictOriginLine f c }
        (Metric.ball (0 : ℂ) 1) := by
    intro c hc
    have hc1 : ‖c‖ = 1 := by simpa using hc
    refine isMontelNormalOn_of_forall_compact_bound Metric.isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected
      (fun _ ⟨f, hf, hfg⟩ ↦ hfg ▸ differentiableOn_restrictOriginLine (hℱ_diff f hf) hc1.le)
      fun K hK _ ↦ ⟨2, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩ ζ hζK
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp (hK hζK)
    have hc0 : ‖c 0‖ ≤ 1 := (PiLp.norm_apply_le c 0).trans hc1.le
    have hc1' : ‖c 1‖ ≤ 1 := (PiLp.norm_apply_le c 1).trans hc1.le
    have hk_le : ‖(((k + 1 : ℕ) : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
    rw [restrictOriginLine_apply]
    dsimp only
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hterm0 : ‖(((k + 1 : ℕ) : ℂ)⁻¹) * (ζ * c 0)‖ ≤ 1 := by
      rw [norm_mul, norm_mul]
      calc ‖(((k + 1 : ℕ) : ℂ)⁻¹)‖ * (‖ζ‖ * ‖c 0‖) ≤ 1 * (1 * 1) :=
            mul_le_mul hk_le (mul_le_mul hζ_lt.le hc0 (norm_nonneg _) zero_le_one)
              (by positivity) zero_le_one
        _ = 1 := by norm_num
    have hterm1 : ‖ζ * c 1‖ ≤ 1 := by
      rw [norm_mul]
      calc ‖ζ‖ * ‖c 1‖ ≤ 1 * 1 := mul_le_mul hζ_lt.le hc1' (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    linarith [norm_add_le ((((k + 1 : ℕ) : ℂ)⁻¹) * (ζ * c 0)) (ζ * c 1)]
  exact ⟨hℱ_diff, hrad, isMontelNormalOn_unitBall_of_forall_sphere_restrictOriginLine hℱ_diff hrad⟩

/-- Separation witness in dimension `n = 2`: the family `{ z ↦ (k : ℂ) * z 0 | k : ℕ }` is normal
along the complex line `c = e₁` (where it vanishes identically), yet is not Montel normal on
`Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1`. -/
theorem not_isMontelNormalOn_unboundedProjFamily_fin_two :
    let ℱ : Set (EuclideanSpace ℂ (Fin 2) → ℂ) :=
      Set.range fun k : ℕ ↦ fun z : EuclideanSpace ℂ (Fin 2) ↦ (k : ℂ) * z 0
    IsMontelNormalOn { g : ℂ → ℂ | ∃ f ∈ ℱ, g = restrictOriginLine f (EuclideanSpace.single 1 1) }
      (Metric.ball (0 : ℂ) 1) ∧
    ¬ IsMontelNormalOn ℱ (Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  intro ℱ
  constructor
  · refine isMontelNormalOn_of_forall_compact_bound Metric.isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected ?_ fun _ _ _ ↦ ⟨0, ?_⟩
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      have h0 : restrictOriginLine (fun z : EuclideanSpace ℂ (Fin 2) ↦ (k : ℂ) * z 0)
          (EuclideanSpace.single 1 (1 : ℂ)) = fun _ ↦ 0 := by
        ext ζ
        simp
      rw [h0]
      exact differentiableOn_const 0
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩ ζ _
      simp
  · intro hnorm
    obtain ⟨φ, hφ_strict, hcase⟩ := hnorm (fun k z ↦ (k : ℂ) * z 0) fun k ↦ ⟨k, rfl⟩
    let p : EuclideanSpace ℂ (Fin 2) := ((2 : ℂ)⁻¹) • EuclideanSpace.single 0 (1 : ℂ)
    have hp_ball : p ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, norm_ofNat]
      simp; norm_num
    have hp0 : p 0 = (2 : ℂ)⁻¹ := by simp [p]
    rcases hcase with ⟨L, _, hconv⟩ | hinf
    · have ht := (hconv.tendsto_at hp_ball).norm
      have htop : Tendsto (fun k ↦ ‖(φ k : ℂ) * p 0‖) atTop atTop := by
        have hnat : Tendsto (fun k : ℕ ↦ ((φ k : ℕ) : ℝ) * 2⁻¹) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hφ_strict.tendsto_atTop).atTop_mul_const (by norm_num)
        refine hnat.congr fun k ↦ ?_
        rw [norm_mul, Complex.norm_natCast, hp0, norm_inv, norm_ofNat]
      obtain ⟨j, hj1, hj2⟩ := ((ht.eventually (Metric.ball_mem_nhds ‖L p‖ zero_lt_one)).and
        (htop.eventually (Filter.eventually_ge_atTop (‖L p‖ + 2)))).exists
      rw [Real.dist_eq] at hj1
      linarith [(abs_lt.mp hj1).2]
    · obtain ⟨j, hj⟩ := (hinf {0} (singleton_subset_iff.mpr (mem_ball_self zero_lt_one))
        isCompact_singleton 1).exists
      have hge := hj 0 (mem_singleton 0)
      simp at hge
      linarith

end Witnesses

end Papers.arxiv_2601_20603
