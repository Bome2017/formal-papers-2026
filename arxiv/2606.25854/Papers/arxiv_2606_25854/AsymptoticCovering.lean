module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25854.AsymptoticCoveringHelpers

/-!
# Asymptotic Spherical Covering Number and Covering Density (Lemma 9)

Definition and basic properties of `sphericalCoveringNumber`, asymptotic equivalence
$N(S^d, r)\,r^d \to \frac{\mathrm{vol}(S^d)}{\mathrm{vol}(B^d)}\vartheta(B^d)$ as $r \to 0^+$
via equatorial stereographic projection, and Lemma 9 identifying
`asymptoticCoveringRadius d` for `arXiv:2606.25854v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.sphericalCoveringNumber`,
  `Papers.arxiv_2606_25854.sphericalCoveringNumber_def`,
  `Papers.arxiv_2606_25854.sphericalCoveringNumber_le_card`,
  `Papers.arxiv_2606_25854.sphericalCoveringNumber_le_card_of_coveringRadius_le`,
  `Papers.arxiv_2606_25854.exists_finset_card_eq_sphericalCoveringNumber`,
  `Papers.arxiv_2606_25854.sphericalCoveringNumber_pos`,
  `Papers.arxiv_2606_25854.sphericalCoveringNumber_anti_radius`,
  `Papers.arxiv_2606_25854.infinite_spherePt`,
  `Papers.arxiv_2606_25854.exists_finset_card_eq_sphericalCoveringRadius_le`,
  `Papers.arxiv_2606_25854.sphericalCoveringRadius_pos_of_one_le`:
  minimum cardinality of a finite closed geodesic ball cover of $S^d$ and attainment/padding
  properties.
- `Papers.arxiv_2606_25854.tendsto_sphericalCoveringNumber_mul_pow`:
  asymptotic $r$-ball covering formula $N(S^d, r)\,r^d \to (\mathrm{vol}(S^d)/\mathrm{vol}(B^d))
  \,\vartheta(B^d)$ as $r \to 0^+$.
- `Papers.arxiv_2606_25854.tendsto_inf_normalizedCoveringRadius`,
  `Papers.arxiv_2606_25854.asymptoticCoveringRadius_eq`:
  Lemma 9: convergence of optimal normalized covering radii and
  evaluation $\overline{R}_d = ((\mathrm{vol}(S^d)/\mathrm{vol}(B^d))\,\vartheta(B^d))^{1/d}$.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`, Section 5.1 &
  Appendix B.2): `\label{lem:covering_density}` (`asymptoticCoveringRadius_eq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset Filter MeasureTheory Metric Topology
open scoped ENNReal Manifold Pointwise RealInnerProductSpace

/-! ### 1. Spherical geodesic covering numbers -/

/-- Minimum number of closed geodesic balls of radius `r` on $S^d$ covering $S^d$. -/
@[expose] noncomputable def sphericalCoveringNumber (d : ℕ) (r : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ C : Finset (SpherePt d),
    C.card = n ∧ ∀ y : SpherePt d, ∃ c ∈ C, TauCeti.sphereDist c y ≤ r}

theorem sphericalCoveringNumber_def (d : ℕ) (r : ℝ) :
    sphericalCoveringNumber d r =
      sInf {n : ℕ | ∃ C : Finset (SpherePt d),
        C.card = n ∧ ∀ y : SpherePt d, ∃ c ∈ C, TauCeti.sphereDist c y ≤ r} := rfl

/-- Any finite geodesic $r$-cover of $S^d$ upper-bounds `sphericalCoveringNumber d r`. -/
theorem sphericalCoveringNumber_le_card {d : ℕ} {r : ℝ} {C : Finset (SpherePt d)}
    (hC : ∀ y : SpherePt d, ∃ c ∈ C, TauCeti.sphereDist c y ≤ r) :
    sphericalCoveringNumber d r ≤ C.card :=
  Nat.sInf_le ⟨C, rfl, hC⟩

/-- Any nonempty finite set $C \subset S^d$ with $\mathrm{cov\,rad}(C) \le r$ has cardinality at
least `sphericalCoveringNumber d r`. -/
theorem sphericalCoveringNumber_le_card_of_coveringRadius_le {d : ℕ} {r : ℝ}
    {C : Finset (SpherePt d)} (hC : C.Nonempty) (hr : sphericalCoveringRadius C ≤ r) :
    sphericalCoveringNumber d r ≤ C.card :=
  sphericalCoveringNumber_le_card ((sphericalCoveringRadius_le_iff hC).mp hr)

/-- For every `r > 0`, there exists a nonempty finite subset of $S^d$ attaining
`sphericalCoveringNumber d r` with covering radius at most `r`. -/
theorem exists_finset_card_eq_sphericalCoveringNumber {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ∃ C : Finset (SpherePt d), C.card = sphericalCoveringNumber d r ∧
      C.Nonempty ∧ sphericalCoveringRadius C ≤ r := by
  have hcomp : IsCompact (Set.univ : Set (SpherePt d)) := isCompact_univ
  obtain ⟨C₀, hC₀⟩ := hcomp.elim_finite_subcover
    (fun c : SpherePt d ↦ TauCeti.sphereBallVolume c r)
    (fun c ↦ TauCeti.isOpen_sphereBall c r)
    (fun y _ ↦ mem_iUnion.mpr ⟨y, by simpa [TauCeti.mem_sphereBall] using hr⟩)
  have hcov₀ : ∀ y : SpherePt d, ∃ c ∈ C₀, TauCeti.sphereDist c y ≤ r := fun y ↦ by
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp (hC₀ (mem_univ y))
    rw [TauCeti.mem_sphereBall, TauCeti.sphereDist_symm] at hyc
    exact ⟨c, hc, hyc.le⟩
  have hmem : (sphericalCoveringNumber d r) ∈ {n : ℕ | ∃ C : Finset (SpherePt d),
      C.card = n ∧ ∀ y : SpherePt d, ∃ c ∈ C, TauCeti.sphereDist c y ≤ r} :=
    Nat.sInf_mem (s := {n : ℕ | ∃ C : Finset (SpherePt d),
      C.card = n ∧ ∀ y : SpherePt d, ∃ c ∈ C, TauCeti.sphereDist c y ≤ r})
      ⟨C₀.card, C₀, rfl, hcov₀⟩
  obtain ⟨C, hcard, hcov⟩ := hmem
  have hCne : C.Nonempty := by obtain ⟨c, hc, _⟩ := hcov (northPole d); exact ⟨c, hc⟩
  exact ⟨C, hcard, hCne, (sphericalCoveringRadius_le_iff hCne).mpr hcov⟩

/-- For `r > 0`, `1 ≤ sphericalCoveringNumber d r`. -/
theorem sphericalCoveringNumber_pos {d : ℕ} {r : ℝ} (hr : 0 < r) :
    1 ≤ sphericalCoveringNumber d r := by
  obtain ⟨C, hcard, hne, _⟩ := exists_finset_card_eq_sphericalCoveringNumber (d := d) hr
  exact hcard ▸ Finset.card_pos.mpr hne

/-- Antitonicity of `sphericalCoveringNumber` in the radius (`0 < r₁ ≤ r₂`). -/
theorem sphericalCoveringNumber_anti_radius {d : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    sphericalCoveringNumber d r₂ ≤ sphericalCoveringNumber d r₁ := by
  obtain ⟨C, hcard, hne, hcov⟩ := exists_finset_card_eq_sphericalCoveringNumber (d := d) hr₁
  exact hcard ▸ sphericalCoveringNumber_le_card_of_coveringRadius_le hne (hcov.trans hr)

/-- For `1 ≤ d`, the unit sphere `SpherePt d` is infinite. -/
theorem infinite_spherePt {d : ℕ} (hd : 1 ≤ d) : Infinite (SpherePt d) := by
  have _ : Fact (Module.finrank ℝ (EucSpace (d + 1)) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  let f : ℝ → SpherePt d := fun t ↦
    TauCeti.equatorialStereoInv d (northPole d) (t • EuclideanSpace.single ⟨0, hd⟩ 1)
  refine Infinite.of_injective f fun t₁ t₂ ht ↦ ?_
  have hcoord := congr_arg (fun v : EucSpace d ↦ v ⟨0, hd⟩)
    (TauCeti.equatorialStereoInv_injective d (northPole d) ht)
  simpa using hcoord

/-- Whenever `1 ≤ d`, `0 < r`, and `sphericalCoveringNumber d r ≤ n`, there exists an `n`-point
subset of $S^d$ with covering radius at most `r`. -/
theorem exists_finset_card_eq_sphericalCoveringRadius_le {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : sphericalCoveringNumber d r ≤ n) :
    ∃ X : Finset (SpherePt d), X.card = n ∧ sphericalCoveringRadius X ≤ r := by
  have _ : Infinite (SpherePt d) := infinite_spherePt hd
  obtain ⟨C, hCcard, _, hCcov⟩ := exists_finset_card_eq_sphericalCoveringNumber (d := d) hr
  have hle : C.card ≤ n := hCcard ▸ hn
  suffices h : ∀ (k : ℕ) (S : Finset (SpherePt d)), S.card ≤ n → n - S.card = k →
      ∃ X : Finset (SpherePt d), S ⊆ X ∧ X.card = n by
    obtain ⟨X, hCX, hXcard⟩ := h (n - C.card) C hle rfl
    exact ⟨X, hXcard, (sphericalCoveringRadius_anti hCX).trans hCcov⟩
  intro k
  induction k with
  | zero => intro S hS hk; exact ⟨S, Finset.Subset.rfl, by omega⟩
  | succ m ih =>
    intro S hS hk
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
    have hcard_ins : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hx
    obtain ⟨X, hsub, hXcard⟩ := ih (insert x S) (by omega) (by omega)
    exact ⟨X, (Finset.subset_insert x S).trans hsub, hXcard⟩

/-- Every finite subset of $S^d$ (`1 ≤ d`) has strictly positive covering radius. -/
theorem sphericalCoveringRadius_pos_of_one_le {d : ℕ} (hd : 1 ≤ d) (X : Finset (SpherePt d)) :
    0 < sphericalCoveringRadius X := by
  by_cases hX : X.Nonempty
  · have _ : Infinite (SpherePt d) := infinite_spherePt hd
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset X
    obtain ⟨x, hx, hxy⟩ := exists_mem_sphereDist_le_sphericalCoveringRadius hX y
    have hpos : 0 < TauCeti.sphereDist x y := TauCeti.sphereDist_pos_iff.mpr fun heq ↦ by
      subst heq; exact hy hx
    exact hpos.trans_le hxy
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX, sphericalCoveringRadius_empty]; exact Real.pi_pos

/-! ### 2. Asymptotics of the spherical covering number -/

private theorem eventually_sphericalCoveringNumber_mul_pow_lt {d : ℕ} (hd : 1 ≤ d) {b : ℝ}
    (hb : (TauCeti.roundSphereVolume d /
      volume.real (Metric.closedBall (0 : EucSpace d) 1)) *
      EuclideanSpace.ballCoveringDensity d < b) :
    ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), (sphericalCoveringNumber d r : ℝ) * r ^ d < b := by
  let VB := volume.real (Metric.closedBall (0 : EucSpace d) 1)
  let VS := TauCeti.roundSphereVolume d; let ϑ := EuclideanSpace.ballCoveringDensity d
  let f : ℝ → ℝ := fun t ↦
    ((1 + 3 * t) ^ d / ((1 - t) ^ d * (1 - 6 * t) ^ d)) *
      ((VS + 2 * (2 ^ d * (((1 + t) ^ d - 1) * VB))) / VB) * ϑ
  have hVB_pos : 0 < VB := EuclideanSpace.volume_real_closedBall_unit_pos d
  have hcont : ContinuousAt f 0 := by
    have hden : ((1 - (0 : ℝ)) ^ d * (1 - 6 * 0) ^ d) ≠ 0 := by norm_num
    fun_prop (disch := exact hden)
  have hf0 : f 0 = (VS / VB) * ϑ := by simp [f]
  obtain ⟨t₀, ht₀_pos, ht₀_lt⟩ :=
    Metric.continuousAt_iff.mp hcont (b - (VS / VB) * ϑ) (sub_pos.mpr hb)
  let τ : ℝ := min (t₀ / 2) (1 / 12)
  have hτ_pos : 0 < τ := by positivity
  have hτ6 : 6 * τ < 1 := by linarith [min_le_right (t₀ / 2) (1 / 12)]
  have hτ3 : 3 * τ < 1 := by linarith
  have hfτ : f τ < b := by
    have h1 := ht₀_lt (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self ht₀_pos))
    rw [Real.dist_eq, hf0] at h1; linarith [abs_lt.mp h1]
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  let δ : ℝ := τ / (2 * Real.sqrt d); have hδ_pos : 0 < δ := div_pos hτ_pos (by positivity)
  let η : ℝ := Real.sqrt d * δ
  have hη_eq : η = τ / 2 := by dsimp [η, δ]; field_simp [hd_pos.ne']
  have h2η : 2 * η ≤ τ := by linarith
  have hη_pos : 0 < η := by linarith
  have hfin : {p : Fin d → ℤ | (gridClosedCube δ p ∩ Metric.closedBall 0 1).Nonempty}.Finite :=
    finite_gridClosedCube_inter_closedBall hδ_pos
  let S := hfin.toFinset
  choose y₀_sub hy₀_sub using fun p : S ↦ hfin.mem_toFinset.mp p.2
  let y₀ : (Fin d → ℤ) → EucSpace d := fun p ↦ if hp : p ∈ S then y₀_sub ⟨p, hp⟩ else 0
  have hy₀_mem : ∀ p ∈ S, y₀ p ∈ gridClosedCube δ p ∩ Metric.closedBall 0 1 := fun p hp ↦ by
    simpa [y₀, hp] using hy₀_sub ⟨p, hp⟩
  have hcov_ball : Metric.closedBall (0 : EucSpace d) 1 ⊆ ⋃ p ∈ S, gridClosedCube δ p := by
    intro y hy; obtain ⟨p, hyp⟩ := exists_mem_gridHalfOpenCube hδ_pos y
    have hypQ := gridHalfOpenCube_subset_gridClosedCube δ p hyp
    exact mem_iUnion₂.mpr ⟨p, hfin.mem_toFinset.mpr ⟨y, hypQ, hy⟩, hypQ⟩
  let κ : (Fin d → ℤ) → ℝ := fun p ↦ (1 - τ) * (1 - 6 * η) / stereoWeight (y₀ p)
  have hκ_pos : ∀ p, 0 < κ p := fun p ↦
    div_pos (mul_pos (by linarith) (by linarith)) (stereoWeight_pos _)
  have hlim_sum : Tendsto
      (fun r : ℝ ↦ 2 * ∑ p ∈ S,
        (EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d (δ / 2)) (κ p * r) : ℝ) *
          r ^ d)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * ∑ p ∈ S, (((2 * (δ / 2)) ^ d / (κ p) ^ d) / VB) * ϑ)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum S fun p _ ↦
      tendsto_ballCoveringNumber_closedCube_scaled (half_pos hδ_pos) (hκ_pos p))
  have hsum_vol : 2 * ∑ p ∈ S, (((2 * (δ / 2)) ^ d / (κ p) ^ d) / VB) * ϑ ≤ f τ := by
    have h2δ : 2 * (δ / 2) = δ := by ring
    have h13_nn : 0 ≤ 1 + 3 * η := by linarith
    have hterm_le : ∀ p ∈ S, ENNReal.ofReal (stereoWeight (y₀ p) ^ d * δ ^ d) ≤
        ENNReal.ofReal ((1 + 3 * η) ^ d) *
          ∫⁻ y in gridHalfOpenCube δ p, ENNReal.ofReal (stereoWeight y ^ d) ∂volume := by
      intro p hp
      have hy₀B : ‖y₀ p‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using (hy₀_mem p hp).2
      have hpt : ∀ y ∈ gridHalfOpenCube δ p, ENNReal.ofReal (stereoWeight (y₀ p) ^ d) ≤
          ENNReal.ofReal ((1 + 3 * η) ^ d * stereoWeight y ^ d) := fun y hy ↦ by
        have hdist : ‖y - y₀ p‖ ≤ η := norm_sub_le_of_mem_gridClosedCube hδ_pos.le
          (gridHalfOpenCube_subset_gridClosedCube δ p hy) (hy₀_mem p hp).1
        obtain ⟨_, hsw⟩ := stereoWeight_bounds hy₀B hdist hη_pos.le (by linarith)
        have hm := pow_le_pow_left₀ (stereoWeight_pos _).le hsw d; rw [mul_pow] at hm
        exact ENNReal.ofReal_le_ofReal hm
      calc ENNReal.ofReal (stereoWeight (y₀ p) ^ d * δ ^ d)
          = ENNReal.ofReal (stereoWeight (y₀ p) ^ d) * volume (gridHalfOpenCube δ p) := by
            rw [volume_gridHalfOpenCube hδ_pos.le,
              ENNReal.ofReal_mul (pow_nonneg (stereoWeight_pos _).le d)]
        _ = ∫⁻ _y in gridHalfOpenCube δ p, ENNReal.ofReal (stereoWeight (y₀ p) ^ d) ∂volume :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in gridHalfOpenCube δ p,
              ENNReal.ofReal ((1 + 3 * η) ^ d * stereoWeight y ^ d) ∂volume :=
            setLIntegral_mono' (measurableSet_gridHalfOpenCube δ p) hpt
        _ = ENNReal.ofReal ((1 + 3 * η) ^ d) *
              ∫⁻ y in gridHalfOpenCube δ p, ENNReal.ofReal (stereoWeight y ^ d) ∂volume := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_congr fun y ↦ ENNReal.ofReal_mul (pow_nonneg h13_nn d)
    have hdisj : (S : Set (Fin d → ℤ)).PairwiseDisjoint (gridHalfOpenCube δ) :=
      fun _ _ _ _ hne ↦ disjoint_gridHalfOpenCube hδ_pos hne
    have hsub_ball : (⋃ p ∈ S, gridHalfOpenCube δ p) ⊆ Metric.closedBall 0 (1 + η) := by
      intro y hy; obtain ⟨p, hpS, hyH⟩ := mem_iUnion₂.mp hy
      have hy₀B : ‖y₀ p‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using (hy₀_mem p hpS).2
      have hdist : ‖y - y₀ p‖ ≤ η := norm_sub_le_of_mem_gridClosedCube hδ_pos.le
        (gridHalfOpenCube_subset_gridClosedCube δ p hyH) (hy₀_mem p hpS).1
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖y‖ = ‖y₀ p + (y - y₀ p)‖ := by abel_nf
        _ ≤ ‖y₀ p‖ + ‖y - y₀ p‖ := norm_add_le _ _
        _ ≤ 1 + η := add_le_add hy₀B hdist
    have hpow_eta : 1 ≤ (1 + η) ^ d := one_le_pow₀ (by linarith)
    have hsum_enn :
        ENNReal.ofReal (∑ p ∈ S, stereoWeight (y₀ p) ^ d * δ ^ d) ≤
          ENNReal.ofReal ((1 + 3 * η) ^ d * (VS / 2 + 2 ^ d * (((1 + η) ^ d - 1) * VB))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦
          mul_nonneg (pow_nonneg (stereoWeight_pos _).le d) (pow_nonneg hδ_pos.le d),
        ENNReal.ofReal_mul (pow_nonneg h13_nn d)]
      calc ∑ p ∈ S, ENNReal.ofReal (stereoWeight (y₀ p) ^ d * δ ^ d)
          ≤ ∑ p ∈ S, ENNReal.ofReal ((1 + 3 * η) ^ d) *
              ∫⁻ y in gridHalfOpenCube δ p, ENNReal.ofReal (stereoWeight y ^ d) ∂volume :=
            Finset.sum_le_sum hterm_le
        _ = ENNReal.ofReal ((1 + 3 * η) ^ d) *
              ∫⁻ y in ⋃ p ∈ S, gridHalfOpenCube δ p,
                ENNReal.ofReal (stereoWeight y ^ d) ∂volume := by
            rw [← Finset.mul_sum,
              lintegral_biUnion_finset hdisj fun p _ ↦ measurableSet_gridHalfOpenCube δ p]
        _ ≤ ENNReal.ofReal ((1 + 3 * η) ^ d) *
              ∫⁻ y in Metric.closedBall 0 (1 + η), ENNReal.ofReal (stereoWeight y ^ d) ∂volume :=
            mul_le_mul_of_nonneg_left (lintegral_mono_set hsub_ball) bot_le
        _ ≤ ENNReal.ofReal ((1 + 3 * η) ^ d) *
              ENNReal.ofReal (VS / 2 + 2 ^ d * (((1 + η) ^ d - 1) * VB)) :=
            mul_le_mul_of_nonneg_left (setLIntegral_stereoWeight_closedBall_one_add_le hd hη_pos.le)
              bot_le
    have hsum_real : ∑ p ∈ S, stereoWeight (y₀ p) ^ d * δ ^ d ≤
        (1 + 3 * η) ^ d * (VS / 2 + 2 ^ d * (((1 + η) ^ d - 1) * VB)) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg h13_nn d)
        (by linarith [TauCeti.roundSphereVolume_pos d,
          show 0 ≤ 2 ^ d * (((1 + η) ^ d - 1) * VB) from
            mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hpow_eta) hVB_pos.le)]))).mp
        hsum_enn
    have hrew : 2 * ∑ p ∈ S, (((2 * (δ / 2)) ^ d / (κ p) ^ d) / VB) * ϑ =
        2 * (∑ p ∈ S, stereoWeight (y₀ p) ^ d * δ ^ d) /
          (((1 - τ) ^ d * (1 - 6 * η) ^ d) * VB) * ϑ := by
      rw [h2δ, Finset.mul_sum, show (2 * ∑ p ∈ S, stereoWeight (y₀ p) ^ d * δ ^ d) /
          (((1 - τ) ^ d * (1 - 6 * η) ^ d) * VB) * ϑ =
          ∑ p ∈ S, (2 * (stereoWeight (y₀ p) ^ d * δ ^ d)) /
            (((1 - τ) ^ d * (1 - 6 * η) ^ d) * VB) * ϑ by
          rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [κ, div_pow, mul_pow]
      have hne1 : (1 - τ) ^ d ≠ 0 := (pow_pos (by linarith) d).ne'
      have hne2 : (1 - 6 * η) ^ d ≠ 0 := (pow_pos (by linarith) d).ne'
      have hne3 : stereoWeight (y₀ p) ^ d ≠ 0 := (pow_pos (stereoWeight_pos _) d).ne'
      field_simp [hne1, hne2, hne3, hVB_pos.ne']
    rw [hrew]
    have hϑ_pos : 0 < ϑ := EuclideanSpace.ballCoveringDensity_pos d
    have h1τ_pos : 0 < (1 - τ) ^ d := pow_pos (by linarith) d
    have h16η_pos : 0 < (1 - 6 * η) ^ d := pow_pos (by linarith) d
    have h16τ_pos : 0 < (1 - 6 * τ) ^ d := pow_pos (by linarith) d
    have hvol_le : 2 * (VS / 2 + 2 ^ d * (((1 + η) ^ d - 1) * VB)) ≤
        VS + 2 * (2 ^ d * (((1 + τ) ^ d - 1) * VB)) := by
      have h1e : (1 + η) ^ d ≤ (1 + τ) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
      have : ((1 + η) ^ d - 1) * VB ≤ ((1 + τ) ^ d - 1) * VB :=
        mul_le_mul_of_nonneg_right (by linarith) hVB_pos.le
      nlinarith [show (0 : ℝ) ≤ 2 ^ d from by positivity]
    have hnum_le : 2 * ((1 + 3 * η) ^ d * (VS / 2 + 2 ^ d * (((1 + η) ^ d - 1) * VB))) ≤
        (1 + 3 * τ) ^ d * (VS + 2 * (2 ^ d * (((1 + τ) ^ d - 1) * VB))) := by
      have h13 : (1 + 3 * η) ^ d ≤ (1 + 3 * τ) ^ d :=
        pow_le_pow_left₀ (by linarith) (by linarith) d
      have hnn_vol : 0 ≤ 2 * (VS / 2 + 2 ^ d * (((1 + η) ^ d - 1) * VB)) := by
        linarith [TauCeti.roundSphereVolume_pos d,
          show 0 ≤ 2 ^ d * (((1 + η) ^ d - 1) * VB) from
            mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hpow_eta) hVB_pos.le)]
      calc 2 * ((1 + 3 * η) ^ d * (VS / 2 + 2 ^ d * (((1 + η) ^ d - 1) * VB)))
          = (1 + 3 * η) ^ d * (2 * (VS / 2 + 2 ^ d * (((1 + η) ^ d - 1) * VB))) := by ring
        _ ≤ (1 + 3 * τ) ^ d * (VS + 2 * (2 ^ d * (((1 + τ) ^ d - 1) * VB))) :=
          mul_le_mul h13 hvol_le hnn_vol (by positivity)
    have hden_ge : (1 - τ) ^ d * (1 - 6 * τ) ^ d ≤ (1 - τ) ^ d * (1 - 6 * η) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d) h1τ_pos.le
    calc 2 * (∑ p ∈ S, stereoWeight (y₀ p) ^ d * δ ^ d) /
          (((1 - τ) ^ d * (1 - 6 * η) ^ d) * VB) * ϑ
        ≤ 2 * ((1 + 3 * η) ^ d * (VS / 2 + 2 ^ d * (((1 + η) ^ d - 1) * VB))) /
            (((1 - τ) ^ d * (1 - 6 * η) ^ d) * VB) * ϑ := by gcongr
      _ ≤ ((1 + 3 * τ) ^ d * (VS + 2 * (2 ^ d * (((1 + τ) ^ d - 1) * VB)))) /
            (((1 - τ) ^ d * (1 - 6 * τ) ^ d) * VB) * ϑ := by
          gcongr
          exact mul_nonneg (pow_nonneg (by linarith) d)
            (by linarith [TauCeti.roundSphereVolume_pos d,
              show 0 ≤ 2 ^ d * (((1 + τ) ^ d - 1) * VB) from
                mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
                  hVB_pos.le)])
      _ = f τ := by simp only [f]; ring
  have hlim_lt : 2 * ∑ p ∈ S, (((2 * (δ / 2)) ^ d / (κ p) ^ d) / VB) * ϑ < b :=
    hsum_vol.trans_lt hfτ
  have hsin_ev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), (1 - τ) * (r / 2) ≤ Real.sin (r / 2) := by
    have hslope := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    have hhalf : Tendsto (fun r : ℝ ↦ r / 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have ht : Tendsto (fun r : ℝ ↦ r / 2) (nhds (0 : ℝ)) (nhds ((0 : ℝ) / 2)) :=
          (continuous_id.div_const 2).continuousAt.tendsto
        rw [zero_div] at ht; exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        simp only [mem_compl_iff, mem_singleton_iff]; linarith
    have hcomp := (hslope.comp hhalf).eventually
      (lt_mem_nhds (by linarith [Real.cos_zero] : 1 - τ < Real.cos 0))
    filter_upwards [self_mem_nhdsWithin, hcomp] with r (hr : 0 < r) hlt
    simp only [Function.comp_apply, zero_add, Real.sin_zero, sub_zero, smul_eq_mul] at hlt
    have h1 := mul_lt_mul_of_pos_right hlt (by linarith : 0 < r / 2)
    rw [mul_comm ((r / 2)⁻¹), mul_assoc, inv_mul_cancel₀ (by linarith : r / 2 ≠ 0), mul_one] at h1
    exact h1.le
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos),
    nhdsWithin_le_nhds (gt_mem_nhds (half_pos hη_pos)),
    hsin_ev, hlim_sum.eventually (gt_mem_nhds hlim_lt)] with
    r (hr0 : 0 < r) (hr_pi : r < Real.pi) (hr_half : r < η / 2) hsin hlt
  have hr_η : 2 * r ≤ η := by linarith
  let z₀ := northPole d
  have _ : Fact (Module.finrank ℝ (EucSpace (d + 1)) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨P₁, hP₁card, hP₁cov⟩ := hemisphere_cover_upper_bound (-z₀) hτ_pos hτ3 hδ_pos h2η
    hr0 hr_pi.le hr_η hsin S y₀ hy₀_mem hcov_ball
  obtain ⟨P₂, hP₂card, hP₂cov⟩ := hemisphere_cover_upper_bound z₀ hτ_pos hτ3 hδ_pos h2η
    hr0 hr_pi.le hr_η hsin S y₀ hy₀_mem hcov_ball
  have hPcov : ∀ x : SpherePt d, ∃ c ∈ P₁ ∪ P₂, TauCeti.sphereDist c x ≤ r := fun x ↦ by
    have hxU : x ∈ TauCeti.equatorialStereoInv d (-z₀) '' Metric.closedBall 0 1 ∪
        TauCeti.equatorialStereoInv d z₀ '' Metric.closedBall 0 1 := by
      rw [univ_eq_union_hemispheres z₀]; exact mem_univ x
    rcases hxU with hx₁ | hx₂
    · obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.mp (hP₁cov hx₁)
      exact ⟨c, Finset.mem_union_left P₂ hc, hcx⟩
    · obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.mp (hP₂cov hx₂)
      exact ⟨c, Finset.mem_union_right P₁ hc, hcx⟩
  have hN_le : sphericalCoveringNumber d r ≤
      2 * ∑ p ∈ S, EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d (δ / 2))
        (κ p * r) := by
    calc sphericalCoveringNumber d r ≤ (P₁ ∪ P₂).card := sphericalCoveringNumber_le_card hPcov
      _ ≤ P₁.card + P₂.card := Finset.card_union_le P₁ P₂
      _ ≤ (∑ p ∈ S, EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d (δ / 2))
            (κ p * r)) +
          (∑ p ∈ S, EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d (δ / 2))
            (κ p * r)) := add_le_add hP₁card hP₂card
      _ = 2 * ∑ p ∈ S, EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d (δ / 2))
            (κ p * r) := (two_mul _).symm
  have hN_real : (sphericalCoveringNumber d r : ℝ) * r ^ d ≤
      2 * ∑ p ∈ S,
        (EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d (δ / 2)) (κ p * r) : ℝ) *
          r ^ d := by
    have hcast : (sphericalCoveringNumber d r : ℝ) ≤ 2 * ∑ p ∈ S,
        (EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d (δ / 2))
          (κ p * r) : ℝ) := by exact_mod_cast hN_le
    rw [← Finset.sum_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hcast (by positivity)
  exact hN_real.trans_lt hlt

private theorem eventually_lt_sphericalCoveringNumber_mul_pow {d : ℕ} (hd : 1 ≤ d) {a : ℝ}
    (ha : a < (TauCeti.roundSphereVolume d /
      volume.real (Metric.closedBall (0 : EucSpace d) 1)) *
      EuclideanSpace.ballCoveringDensity d) :
    ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), a < (sphericalCoveringNumber d r : ℝ) * r ^ d := by
  classical
  rcases lt_or_ge a 0 with ha_neg | ha_nn
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); exact ha_neg.trans_le (by positivity)
  · let VB := volume.real (Metric.closedBall (0 : EucSpace d) 1)
    let VS := TauCeti.roundSphereVolume d; let ϑ := EuclideanSpace.ballCoveringDensity d
    let g : ℝ → ℝ := fun t ↦
      (((1 - 3 * t) ^ d * (1 - t) ^ d) / (1 + 6 * t) ^ d) *
        ((VS - 2 * (2 ^ d * ((1 - (1 - 2 * t) ^ d) * VB))) / VB) * ϑ
    have hVB_pos : 0 < VB := EuclideanSpace.volume_real_closedBall_unit_pos d
    have hcont : ContinuousAt g 0 := by
      have hden : (1 + 6 * (0 : ℝ)) ^ d ≠ 0 := by norm_num
      fun_prop (disch := exact hden)
    have hg0 : g 0 = (VS / VB) * ϑ := by simp [g]
    obtain ⟨t₀, ht₀_pos, ht₀_lt⟩ :=
      Metric.continuousAt_iff.mp hcont ((VS / VB) * ϑ - a) (sub_pos.mpr ha)
    let σ : ℝ := min (t₀ / 2) (1 / 12)
    have hσ_pos : 0 < σ := by positivity
    have hσ_lt : σ < 1 / 6 := by linarith [min_le_right (t₀ / 2) (1 / 12)]
    have hσ_half : σ < 1 / 2 := by linarith
    have hgσ : a < g σ := by
      have h1 := ht₀_lt (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hσ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self ht₀_pos))
      rw [Real.dist_eq, hg0] at h1; linarith [abs_lt.mp h1]
    have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    let δ : ℝ := σ / (2 * Real.sqrt d); have hδ_pos : 0 < δ := div_pos hσ_pos (by positivity)
    let η : ℝ := Real.sqrt d * δ
    have hη_eq : η = σ / 2 := by dsimp [η, δ]; field_simp [hd_pos.ne']
    have hη_lt_σ : η < σ := by linarith
    have hη_pos : 0 < η := by linarith
    have h6η : 6 * η < 1 := by linarith
    have hfin : {p : Fin d → ℤ | (gridClosedCube δ p ∩ Metric.closedBall 0 1).Nonempty}.Finite :=
      finite_gridClosedCube_inter_closedBall hδ_pos
    let S : Finset (Fin d → ℤ) :=
      hfin.toFinset.filter fun p ↦ gridClosedCube δ p ⊆ Metric.ball 0 (1 - σ)
    have hS_sub : ∀ p ∈ S, gridClosedCube δ p ⊆ Metric.ball 0 (1 - σ) := fun p hp ↦
      (Finset.mem_filter.mp hp).2
    let κ : (Fin d → ℤ) → ℝ := fun p ↦ (1 + 6 * η) / stereoWeight (δ • intVec p)
    have hκ_pos : ∀ p, 0 < κ p := fun p ↦ div_pos (by linarith) (stereoWeight_pos _)
    have ha_cub : 0 < (1 - σ) * δ / 2 := by
      have h1 : 0 < 1 - σ := by linarith
      positivity
    have hlim_sum : Tendsto
        (fun r : ℝ ↦ 2 * ∑ p ∈ S,
          (EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d ((1 - σ) * δ / 2))
            (κ p * r) : ℝ) * r ^ d)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (2 * ∑ p ∈ S, (((2 * ((1 - σ) * δ / 2)) ^ d / (κ p) ^ d) / VB) * ϑ)) :=
      tendsto_const_nhds.mul (tendsto_finsetSum S fun p _ ↦
        tendsto_ballCoveringNumber_closedCube_scaled ha_cub (hκ_pos p))
    have hsum_vol :
        g σ ≤ 2 * ∑ p ∈ S, (((2 * ((1 - σ) * δ / 2)) ^ d / (κ p) ^ d) / VB) * ϑ := by
      have h2δ : 2 * ((1 - σ) * δ / 2) = (1 - σ) * δ := by ring
      have h13_nn : 0 ≤ 1 - 3 * η := by linarith
      have hterm_ge : ∀ p ∈ S,
          ENNReal.ofReal ((1 - 3 * η) ^ d) *
            ∫⁻ y in gridHalfOpenCube δ p, ENNReal.ofReal (stereoWeight y ^ d) ∂volume ≤
          ENNReal.ofReal (stereoWeight (δ • intVec p) ^ d * δ ^ d) := by
        intro p hp; let y₀ := δ • intVec p
        have hy₀_mem : y₀ ∈ gridClosedCube δ p := center_mem_gridClosedCube hδ_pos.le p
        have hy₀_norm : ‖y₀‖ ≤ 1 := by
          have h1 : ‖y₀‖ < 1 - σ := by
            simpa [Metric.mem_ball, dist_zero_right] using hS_sub p hp hy₀_mem
          linarith
        have hpt : ∀ y ∈ gridHalfOpenCube δ p,
            ENNReal.ofReal ((1 - 3 * η) ^ d * stereoWeight y ^ d) ≤
              ENNReal.ofReal (stereoWeight y₀ ^ d) := fun y hy ↦ by
          have hdist : ‖y - y₀‖ ≤ η := norm_sub_le_of_mem_gridClosedCube hδ_pos.le
            (gridHalfOpenCube_subset_gridClosedCube δ p hy) hy₀_mem
          obtain ⟨hsw, _⟩ := stereoWeight_bounds hy₀_norm hdist hη_pos.le (by linarith)
          have hm := pow_le_pow_left₀ (mul_nonneg h13_nn (stereoWeight_pos _).le) hsw d
          rw [mul_pow] at hm; exact ENNReal.ofReal_le_ofReal hm
        calc ENNReal.ofReal ((1 - 3 * η) ^ d) *
              ∫⁻ y in gridHalfOpenCube δ p, ENNReal.ofReal (stereoWeight y ^ d) ∂volume
            = ∫⁻ y in gridHalfOpenCube δ p,
                ENNReal.ofReal ((1 - 3 * η) ^ d * stereoWeight y ^ d) ∂volume := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (pow_nonneg h13_nn d)).symm
          _ ≤ ∫⁻ _y in gridHalfOpenCube δ p, ENNReal.ofReal (stereoWeight y₀ ^ d) ∂volume :=
              setLIntegral_mono' (measurableSet_gridHalfOpenCube δ p) hpt
          _ = ENNReal.ofReal (stereoWeight y₀ ^ d * δ ^ d) := by
              rw [setLIntegral_const, volume_gridHalfOpenCube hδ_pos.le,
                ENNReal.ofReal_mul (pow_nonneg (stereoWeight_pos _).le d)]
      have hdisj : (S : Set (Fin d → ℤ)).PairwiseDisjoint (gridHalfOpenCube δ) :=
        fun _ _ _ _ hne ↦ disjoint_gridHalfOpenCube hδ_pos hne
      have hball_sub : Metric.closedBall (0 : EucSpace d) (1 - 2 * σ) ⊆
          ⋃ p ∈ S, gridHalfOpenCube δ p := by
        intro y hy; obtain ⟨p, hyp⟩ := exists_mem_gridHalfOpenCube hδ_pos y
        have hypQ := gridHalfOpenCube_subset_gridClosedCube δ p hyp
        have hy_norm : ‖y‖ ≤ 1 - 2 * σ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hy
        have hp_ball : gridClosedCube δ p ⊆ Metric.ball 0 (1 - σ) := fun y' hy'Q ↦ by
          rw [Metric.mem_ball, dist_zero_right]
          have hdist : ‖y' - y‖ ≤ η := norm_sub_le_of_mem_gridClosedCube hδ_pos.le hy'Q hypQ
          calc ‖y'‖ = ‖y + (y' - y)‖ := by abel_nf
            _ ≤ ‖y‖ + ‖y' - y‖ := norm_add_le _ _
            _ ≤ (1 - 2 * σ) + η := add_le_add hy_norm hdist
            _ < 1 - σ := by linarith
        have hy_ball1 : y ∈ Metric.closedBall (0 : EucSpace d) 1 :=
          Metric.closedBall_subset_closedBall (by linarith) hy
        exact mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨y, hypQ, hy_ball1⟩,
          hp_ball⟩, hyp⟩
      have hsum_enn :
          ENNReal.ofReal ((1 - 3 * η) ^ d * (VS / 2 - 2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB))) ≤
            ENNReal.ofReal (∑ p ∈ S, stereoWeight (δ • intVec p) ^ d * δ ^ d) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦
            mul_nonneg (pow_nonneg (stereoWeight_pos _).le d) (pow_nonneg hδ_pos.le d),
          ENNReal.ofReal_mul (pow_nonneg h13_nn d)]
        calc ENNReal.ofReal ((1 - 3 * η) ^ d) *
              ENNReal.ofReal (VS / 2 - 2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB))
            ≤ ENNReal.ofReal ((1 - 3 * η) ^ d) *
                ∫⁻ y in Metric.closedBall 0 (1 - 2 * σ),
                  ENNReal.ofReal (stereoWeight y ^ d) ∂volume :=
              mul_le_mul_of_nonneg_left
                (le_setLIntegral_stereoWeight_closedBall_one_sub hd hσ_pos.le (by linarith))
                bot_le
          _ ≤ ENNReal.ofReal ((1 - 3 * η) ^ d) *
                ∫⁻ y in ⋃ p ∈ S, gridHalfOpenCube δ p,
                  ENNReal.ofReal (stereoWeight y ^ d) ∂volume :=
              mul_le_mul_of_nonneg_left (lintegral_mono_set hball_sub) bot_le
          _ = ∑ p ∈ S, ENNReal.ofReal ((1 - 3 * η) ^ d) *
                ∫⁻ y in gridHalfOpenCube δ p, ENNReal.ofReal (stereoWeight y ^ d) ∂volume := by
              rw [lintegral_biUnion_finset hdisj fun p _ ↦ measurableSet_gridHalfOpenCube δ p,
                Finset.mul_sum]
          _ ≤ ∑ p ∈ S, ENNReal.ofReal (stereoWeight (δ • intVec p) ^ d * δ ^ d) :=
              Finset.sum_le_sum hterm_ge
      have hsum_real : (1 - 3 * η) ^ d * (VS / 2 - 2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB)) ≤
          ∑ p ∈ S, stereoWeight (δ • intVec p) ^ d * δ ^ d := by
        by_cases hnn : 0 ≤ VS / 2 - 2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB)
        · exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun p _ ↦
            mul_nonneg (pow_nonneg (stereoWeight_pos _).le d) (pow_nonneg hδ_pos.le d))).mp hsum_enn
        · push Not at hnn
          exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h13_nn d) hnn.le).trans
            (Finset.sum_nonneg fun p _ ↦
              mul_nonneg (pow_nonneg (stereoWeight_pos _).le d) (pow_nonneg hδ_pos.le d))
      have hrew : 2 * ∑ p ∈ S, (((2 * ((1 - σ) * δ / 2)) ^ d / (κ p) ^ d) / VB) * ϑ =
          2 * ((1 - σ) ^ d * (∑ p ∈ S, stereoWeight (δ • intVec p) ^ d * δ ^ d)) /
            ((1 + 6 * η) ^ d * VB) * ϑ := by
        rw [h2δ, Finset.mul_sum, show 2 * ((1 - σ) ^ d * ∑ p ∈ S,
            stereoWeight (δ • intVec p) ^ d * δ ^ d) / ((1 + 6 * η) ^ d * VB) * ϑ =
            ∑ p ∈ S, 2 * ((1 - σ) ^ d * (stereoWeight (δ • intVec p) ^ d * δ ^ d)) /
              ((1 + 6 * η) ^ d * VB) * ϑ by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [κ, div_pow, mul_pow]
        have hne1 : (1 + 6 * η) ^ d ≠ 0 := (pow_pos (by linarith) d).ne'
        have hne2 : stereoWeight (δ • intVec p) ^ d ≠ 0 := (pow_pos (stereoWeight_pos _) d).ne'
        field_simp [hne1, hne2, hVB_pos.ne']
      rw [hrew]
      have hϑ_pos : 0 < ϑ := EuclideanSpace.ballCoveringDensity_pos d
      have hVS_diff_nn : 0 ≤ VS - 2 * (2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB)) := by
        by_contra hneg; push Not at hneg
        have hg_neg : g σ ≤ 0 := by
          dsimp [g]
          have hc1 : 0 ≤ ((1 - 3 * σ) ^ d * (1 - σ) ^ d) / (1 + 6 * σ) ^ d := by
            have : 0 ≤ 1 - 3 * σ := by linarith
            have : 0 ≤ 1 - σ := by linarith
            positivity
          have hc2 : (VS - 2 * (2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB))) / VB ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hneg.le hVB_pos.le
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc1 hc2) hϑ_pos.le
        linarith
      have h13 : (1 - 3 * σ) ^ d ≤ (1 - 3 * η) ^ d :=
        pow_le_pow_left₀ (by linarith) (by linarith) d
      have h16 : (1 + 6 * η) ^ d ≤ (1 + 6 * σ) ^ d :=
        pow_le_pow_left₀ (by linarith) (by linarith) d
      have h1σ_nn : 0 ≤ 1 - σ := by linarith
      have hnum_le :
          ((1 - 3 * σ) ^ d * (1 - σ) ^ d) * (VS - 2 * (2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB))) ≤
            2 * ((1 - σ) ^ d * (∑ p ∈ S, stereoWeight (δ • intVec p) ^ d * δ ^ d)) := by
        calc ((1 - 3 * σ) ^ d * (1 - σ) ^ d) * (VS - 2 * (2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB)))
            = (1 - σ) ^ d * (2 * ((1 - 3 * σ) ^ d *
                (VS / 2 - 2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB)))) := by ring
          _ ≤ (1 - σ) ^ d * (2 * ((1 - 3 * η) ^ d *
                (VS / 2 - 2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB)))) := by gcongr; linarith
          _ ≤ (1 - σ) ^ d * (2 * ∑ p ∈ S, stereoWeight (δ • intVec p) ^ d * δ ^ d) := by gcongr
          _ = 2 * ((1 - σ) ^ d * (∑ p ∈ S, stereoWeight (δ • intVec p) ^ d * δ ^ d)) := by ring
      calc g σ = ((1 - 3 * σ) ^ d * (1 - σ) ^ d) *
              (VS - 2 * (2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB))) / ((1 + 6 * σ) ^ d * VB) * ϑ := by
            simp only [g]; ring
        _ ≤ 2 * ((1 - σ) ^ d * (∑ p ∈ S, stereoWeight (δ • intVec p) ^ d * δ ^ d)) /
              ((1 + 6 * σ) ^ d * VB) * ϑ := by gcongr
        _ ≤ 2 * ((1 - σ) ^ d * (∑ p ∈ S, stereoWeight (δ • intVec p) ^ d * δ ^ d)) /
              ((1 + 6 * η) ^ d * VB) * ϑ := by
            gcongr
            exact mul_nonneg zero_le_two (mul_nonneg (pow_nonneg h1σ_nn d)
              (Finset.sum_nonneg fun p _ ↦
                mul_nonneg (pow_nonneg (stereoWeight_pos _).le d) (pow_nonneg hδ_pos.le d)))
    have hlim_gt : a < 2 * ∑ p ∈ S,
        (((2 * ((1 - σ) * δ / 2)) ^ d / (κ p) ^ d) / VB) * ϑ := hgσ.trans_le hsum_vol
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (div_pos hσ_pos (by norm_num : (0 : ℝ) < 4))),
      nhdsWithin_le_nhds (gt_mem_nhds
        (div_pos (mul_pos hσ_pos hδ_pos) (by norm_num : (0 : ℝ) < 4))),
      nhdsWithin_le_nhds (gt_mem_nhds hη_pos),
      hlim_sum.eventually (lt_mem_nhds hlim_gt)] with
      r (hr0 : 0 < r) (hrσ : r < σ / 4) (hrδ : r < σ * δ / 4) (hrη : r < η) hgt
    obtain ⟨C, hCcard, _, hCcov_rad⟩ := exists_finset_card_eq_sphericalCoveringNumber (d := d) hr0
    have hC_cov : ∀ x : SpherePt d, ∃ c ∈ C, TauCeti.sphereDist c x ≤ r := fun x ↦ by
      obtain ⟨c, hc, hcx⟩ := exists_mem_sphereDist_le_sphericalCoveringRadius
        (by rw [← Finset.card_pos, hCcard]; exact sphericalCoveringNumber_pos hr0) x
      exact ⟨c, hc, hcx.trans hCcov_rad⟩
    let z₀ := northPole d
    have _ : Fact (Module.finrank ℝ (EucSpace (d + 1)) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
    obtain hlow₁ := hemisphere_cover_lower_bound (-z₀) hσ_pos hσ_half hδ_pos hη_lt_σ h6η hr0 hrσ
      hrδ hrη.le S hS_sub hC_cov
    obtain hlow₂ := hemisphere_cover_lower_bound z₀ hσ_pos hσ_half hδ_pos hη_lt_σ h6η hr0 hrσ
      hrδ hrη.le S hS_sub hC_cov
    let C₁ := C.filter fun x : SpherePt d ↦
      ⟪(x : EucSpace (d + 1)), (-z₀ : EucSpace (d + 1))⟫ < 0
    let C₂ := C.filter fun x : SpherePt d ↦
      ⟪(x : EucSpace (d + 1)), (z₀ : EucSpace (d + 1))⟫ < 0
    have hdisjC : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      simp only [inner_neg_right, neg_lt_zero] at h1; linarith
    have hN_ge :
        2 * ∑ p ∈ S, EuclideanSpace.ballCoveringNumber
            (MeasureTheory.closedCube d ((1 - σ) * δ / 2)) (κ p * r) ≤
          sphericalCoveringNumber d r := by
      calc 2 * ∑ p ∈ S, EuclideanSpace.ballCoveringNumber
            (MeasureTheory.closedCube d ((1 - σ) * δ / 2)) (κ p * r)
          ≤ C₁.card + C₂.card := by rw [two_mul]; exact add_le_add hlow₁ hlow₂
        _ = (C₁ ∪ C₂).card := (Finset.card_union_of_disjoint hdisjC).symm
        _ ≤ C.card := Finset.card_le_card (Finset.union_subset
            (Finset.filter_subset _ C) (Finset.filter_subset _ C))
        _ = sphericalCoveringNumber d r := hCcard
    have hN_real :
        2 * ∑ p ∈ S,
          (EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d ((1 - σ) * δ / 2))
            (κ p * r) : ℝ) * r ^ d ≤
          (sphericalCoveringNumber d r : ℝ) * r ^ d := by
      have hcast : 2 * ∑ p ∈ S,
          (EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d ((1 - σ) * δ / 2))
            (κ p * r) : ℝ) ≤ (sphericalCoveringNumber d r : ℝ) := by exact_mod_cast hN_ge
      rw [← Finset.sum_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hcast (by positivity)
    exact hgt.trans_le hN_real

/-- **Asymptotic spherical covering number (`r → 0⁺`)**: for every `1 ≤ d`,
`sphericalCoveringNumber d r * r ^ d → (vol(S^d) / vol(B^d)) * ϑ(B^d)`. -/
theorem tendsto_sphericalCoveringNumber_mul_pow {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun r : ℝ ↦ (sphericalCoveringNumber d r : ℝ) * r ^ d)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((TauCeti.roundSphereVolume d /
        volume.real (Metric.closedBall (0 : EucSpace d) 1)) *
        EuclideanSpace.ballCoveringDensity d)) := by
  rw [tendsto_order]
  exact ⟨fun _ ha ↦ eventually_lt_sphericalCoveringNumber_mul_pow hd ha,
    fun _ hb ↦ eventually_sphericalCoveringNumber_mul_pow_lt hd hb⟩

/-! ### 3. Lemma 9: Asymptotic optimal normalized covering radius -/

/-- Convergence of the optimal `n`-point normalized covering radii on $S^d$ (`1 ≤ d`). -/
theorem tendsto_inf_normalizedCoveringRadius {d : ℕ} (hd : 1 ≤ d) :
    Tendsto
      (fun n : ℕ ↦ sInf (normalizedCoveringRadius '' {X : Finset (SpherePt d) | X.card = n}))
      atTop
      (nhds (((TauCeti.roundSphereVolume d /
        volume.real (Metric.closedBall (0 : EucSpace d) 1)) *
        EuclideanSpace.ballCoveringDensity d) ^ ((1 : ℝ) / (d : ℝ)))) := by
  let VB := volume.real (Metric.closedBall (0 : EucSpace d) 1)
  let A := (TauCeti.roundSphereVolume d / VB) * EuclideanSpace.ballCoveringDensity d
  let L := A ^ ((1 : ℝ) / (d : ℝ))
  have hA_pos : 0 < A := mul_pos
    (div_pos (TauCeti.roundSphereVolume_pos d) (EuclideanSpace.volume_real_closedBall_unit_pos d))
    (EuclideanSpace.ballCoveringDensity_pos d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hA_pos _
  have hL_pow : L ^ d = A := by
    dsimp [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le, one_div_mul_cancel hd_pos.ne',
      Real.rpow_one]
  have hset_ne : ∀ n : ℕ, 1 ≤ n →
      (normalizedCoveringRadius '' {X : Finset (SpherePt d) | X.card = n}).Nonempty := by
    intro n _
    have _ : Infinite (SpherePt d) := infinite_spherePt hd
    suffices h : ∀ m : ℕ, ∃ X : Finset (SpherePt d), X.card = m by
      obtain ⟨X, hX⟩ := h n; exact ⟨normalizedCoveringRadius X, X, hX, rfl⟩
    intro m; induction m with
    | zero => exact ⟨∅, rfl⟩
    | succ k ih =>
      obtain ⟨S, hS⟩ := ih; obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
      exact ⟨insert x S, by rw [Finset.card_insert_of_notMem hx, hS]⟩
  have hset_bdd : ∀ n : ℕ,
      BddBelow (normalizedCoveringRadius '' {X : Finset (SpherePt d) | X.card = n}) := by
    intro n; refine ⟨0, ?_⟩; rintro _ ⟨X, _, rfl⟩
    rw [normalizedCoveringRadius_def]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sphericalCoveringRadius_nonneg X)
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge a 0 with ha_neg | ha_nn
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      refine ha_neg.trans_le (le_csInf (hset_ne n hn) fun _ ⟨X, _, hX⟩ ↦ ?_)
      rw [← hX, normalizedCoveringRadius_def]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sphericalCoveringRadius_nonneg X)
    · have ha_pow : a ^ d < A := by rw [← hL_pow]; exact pow_lt_pow_left₀ ha ha_nn (by omega)
      obtain ⟨a', ha'₁, ha'₂⟩ := exists_between ha_pow
      have ha'_pos : 0 < a' := (pow_nonneg ha_nn d).trans_lt ha'₁
      let m := a' ^ ((1 : ℝ) / (d : ℝ))
      have ham : a < m := by
        have h1 : (a ^ d) ^ ((1 : ℝ) / (d : ℝ)) < m :=
          Real.rpow_lt_rpow (pow_nonneg ha_nn d) ha'₁ (by positivity)
        have h2 : (a ^ d) ^ ((1 : ℝ) / (d : ℝ)) = a := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha_nn, mul_one_div_cancel hd_pos.ne',
            Real.rpow_one]
        exact h2 ▸ h1
      have hev := (tendsto_sphericalCoveringNumber_mul_pow hd).eventually (lt_mem_nhds ha'₂)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (a' / r₀ ^ d)
      filter_upwards [Filter.eventually_ge_atTop (max 1 N₀)] with n hn
      have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
      have hnN : N₀ ≤ n := (le_max_right _ _).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hmin : m ≤ sInf (normalizedCoveringRadius ''
          {X : Finset (SpherePt d) | X.card = n}) := by
        refine le_csInf (hset_ne n hn1) ?_
        rintro _ ⟨X, hXcard, rfl⟩
        rw [normalizedCoveringRadius_def, hXcard]
        by_cases hcov : r₀ ≤ sphericalCoveringRadius X
        · have hnr : a' < (n : ℝ) * r₀ ^ d := by
            have hlt : a' / r₀ ^ d < (n : ℝ) := hN₀.trans_le (by exact_mod_cast hnN)
            exact (div_lt_iff₀ (pow_pos hr₀_pos d)).mp hlt
          have hrpow : m < (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * r₀ := by
            have h1 : m < ((n : ℝ) * r₀ ^ d) ^ ((1 : ℝ) / (d : ℝ)) :=
              Real.rpow_lt_rpow ha'_pos.le hnr (by positivity)
            rw [Real.mul_rpow hn_pos.le (pow_nonneg hr₀_pos.le d), ← Real.rpow_natCast,
              ← Real.rpow_mul hr₀_pos.le, mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h1
            exact h1
          exact (hrpow.trans_le (mul_le_mul_of_nonneg_left hcov
            (Real.rpow_nonneg hn_pos.le _))).le
        · push Not at hcov
          let r := sphericalCoveringRadius X
          have hr_pos : 0 < r := sphericalCoveringRadius_pos_of_one_le hd X
          have hdist0 : dist r 0 < r₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
          have ha'_lt := hr₀ hdist0 hr_pos
          have hXne : X.Nonempty := Finset.card_pos.mp (hXcard ▸ hn1)
          have hN_le : sphericalCoveringNumber d r ≤ n :=
            hXcard ▸ sphericalCoveringNumber_le_card_of_coveringRadius_le hXne le_rfl
          have hpow_lt : a' < ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * r) ^ d := by
            have hcast : (sphericalCoveringNumber d r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN_le
            have hmul : (sphericalCoveringNumber d r : ℝ) * r ^ d ≤ (n : ℝ) * r ^ d :=
              mul_le_mul_of_nonneg_right hcast (pow_nonneg hr_pos.le d)
            have heq : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * r) ^ d = (n : ℝ) * r ^ d := by
              rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
                one_div_mul_cancel hd_pos.ne', Real.rpow_one]
            exact ha'_lt.trans_le (hmul.trans_eq heq.symm)
          have hrpow : m ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * r := by
            have h1 := Real.rpow_le_rpow ha'_pos.le hpow_lt.le (by positivity : 0 ≤ (1 : ℝ) / d)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h1
            exact h1
          exact hrpow
      exact ham.trans_le hmin
  · have hb_pow : A < b ^ d := by rw [← hL_pow]; exact pow_lt_pow_left₀ hb hL_pos.le (by omega)
    obtain ⟨b', hb'₁, hb'₂⟩ := exists_between hb_pow
    have hb'_pos : 0 < b' := hA_pos.trans hb'₁
    have hmb : b' ^ ((1 : ℝ) / (d : ℝ)) < b := by
      have h1 : b' ^ ((1 : ℝ) / (d : ℝ)) < (b ^ d) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_lt_rpow hb'_pos.le hb'₂ (by positivity)
      have h2 : (b ^ d) ^ ((1 : ℝ) / (d : ℝ)) = b := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hL_pos.le.trans hb.le),
          mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      exact h2 ▸ h1
    have hev := (tendsto_sphericalCoveringNumber_mul_pow hd).eventually (gt_mem_nhds hb'₁)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (b' / r₀ ^ d)
    filter_upwards [Filter.eventually_ge_atTop (max 1 N₀)] with n hn
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hnN : N₀ ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    let r_n := (b' / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ))
    have hrn_pos : 0 < r_n := Real.rpow_pos_of_pos (div_pos hb'_pos hn_pos) _
    have hrn_pow : r_n ^ d = b' / (n : ℝ) := by
      dsimp [r_n]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hb'_pos hn_pos).le,
        one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have hrn_lt : r_n < r₀ := by
      have hlt : b' / (n : ℝ) < r₀ ^ d := by
        have hlt0 : b' / r₀ ^ d < (n : ℝ) := hN₀.trans_le (by exact_mod_cast hnN)
        have h1 : b' < (n : ℝ) * r₀ ^ d := (div_lt_iff₀ (pow_pos hr₀_pos d)).mp hlt0
        exact (div_lt_iff₀ hn_pos).mpr (by linarith)
      have hpow_lt : r_n ^ d < r₀ ^ d := hrn_pow.symm ▸ hlt
      by_contra hge; push Not at hge; exact hpow_lt.not_ge (pow_le_pow_left₀ hr₀_pos.le hge d)
    have hdist0 : dist r_n 0 < r₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hrn_pos]
    have hN_lt := hr₀ hdist0 hrn_pos
    have hN_real : (sphericalCoveringNumber d r_n : ℝ) < (n : ℝ) := by
      have hmul : (sphericalCoveringNumber d r_n : ℝ) * r_n ^ d < (n : ℝ) * r_n ^ d := by
        calc (sphericalCoveringNumber d r_n : ℝ) * r_n ^ d < b' := hN_lt
          _ = (n : ℝ) * (b' / (n : ℝ)) := (mul_div_cancel₀ b' hn_pos.ne').symm
          _ = (n : ℝ) * r_n ^ d := by rw [hrn_pow]
      exact lt_of_mul_lt_mul_right hmul (pow_nonneg hrn_pos.le d)
    have hN_le : sphericalCoveringNumber d r_n ≤ n := by
      have h1 : (sphericalCoveringNumber d r_n : ℝ) ≤ (n : ℝ) := hN_real.le; exact_mod_cast h1
    obtain ⟨X, hXcard, hXcov⟩ := exists_finset_card_eq_sphericalCoveringRadius_le hd hrn_pos hN_le
    have hnorm_le : normalizedCoveringRadius X ≤ b' ^ ((1 : ℝ) / (d : ℝ)) := by
      rw [normalizedCoveringRadius_def, hXcard]
      have hmul : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * sphericalCoveringRadius X ≤
          (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * r_n :=
        mul_le_mul_of_nonneg_left hXcov (Real.rpow_nonneg hn_pos.le _)
      have heq : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * r_n = b' ^ ((1 : ℝ) / (d : ℝ)) := by
        dsimp [r_n]
        rw [Real.div_rpow hb'_pos.le hn_pos.le, mul_div_cancel₀ _
          (Real.rpow_pos_of_pos hn_pos _).ne']
      exact hmul.trans_eq heq
    have hinf_le : sInf (normalizedCoveringRadius '' {X : Finset (SpherePt d) | X.card = n}) ≤
        normalizedCoveringRadius X := csInf_le (hset_bdd n) ⟨X, hXcard, rfl⟩
    exact (hinf_le.trans hnorm_le).trans_lt hmb

/-- **Lemma 9**: for every `1 ≤ d`,
$\overline{R}_d =
\left(\frac{\mathrm{vol}(S^d)}{\mathrm{vol}(B^d)}\,\vartheta(B^d)\right)^{1/d}$. -/
theorem asymptoticCoveringRadius_eq {d : ℕ} (hd : 1 ≤ d) :
    asymptoticCoveringRadius d =
      ((TauCeti.roundSphereVolume d /
        volume.real (Metric.closedBall (0 : EucSpace d) 1)) *
        EuclideanSpace.ballCoveringDensity d) ^ ((1 : ℝ) / (d : ℝ)) := by
  rw [asymptoticCoveringRadius_def]
  exact (tendsto_inf_normalizedCoveringRadius hd).liminf_eq

end Papers.arxiv_2606_25854
