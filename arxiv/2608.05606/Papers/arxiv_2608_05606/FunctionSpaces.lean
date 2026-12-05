module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fischer, Kaja Krhač, Timo Reis,
   Alexander Wierzba, "Analysis of a coupled magneto-quasistatic--mechanical model of an eddy
   current brake", arXiv:2608.05606, https://arxiv.org/abs/2608.05606. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.NormalTrace
public import Papers.arxiv_2608_05606.StandingHypotheses
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Subdomain $L^2$ Spaces, Tangential Boundary Spaces, and Weak Tangential Traces

Formalizes the function spaces and weak tangential trace operator from Sections 2.1 and 2.3 of
`paper_weak.tex` (`arXiv:2608.05606`): subdomain $L^2$ spaces,
restriction/zero-extension operators, $L^2_t(\partial\Omega)$,
$L^2_t(\partial\Omega, \zeta\,\mathrm{d}S)$, and `HasWeakTangentialTrace`. Source discrepancies:
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_05606
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Subdomain $L^2$ Spaces, Cross-Product Identities, and Restriction/Extension CLMs -/
section SubdomainL2
/-- Square-integrable $\mathbb{R}^3$-valued fields $L^2(D; \mathbb{R}^3)$. -/
abbrev L2On (D : Set Euclid3) := Lp Euclid3 2 (volume.restrict D)
/-- Square-integrable boundary fields $L^2(\partial\Omega; \mathbb{R}^3)$. -/
abbrev L2Surface (g : BrakeGeometry) := Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure g.domain)
private lemma isFiniteMeasure_euclideanSurfaceMeasure {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  ⟨by rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
      simpa [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet] using
        TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩
/-- The Euclidean surface measure on $\partial\Omega$ of a `BrakeGeometry` is finite. -/
theorem isFiniteMeasure_surfaceMeasure (g : BrakeGeometry) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure g.domain) :=
  isFiniteMeasure_euclideanSurfaceMeasure g.isBoundedLipschitz_domain
/-- `euclid3Cross` agrees identically with `vecCross`. -/
theorem euclid3Cross_eq_vecCross (u v : Euclid3) : euclid3Cross u v = vecCross u v :=
  (euclid3Cross_def u v).trans (vecCross_def u v).symm
/-- For a unit vector $n$ and $u \perp n$, $n \times (u \times n) = u$. -/
theorem vecCross_double_right_of_orthogonal {u n : Euclid3} (hn : ‖n‖ = 1) (hu : ⟪u, n⟫_ℝ = 0) :
    vecCross n (vecCross u n) = u := by
  simp only [← euclid3Cross_eq_vecCross]
  rw [euclid3Cross_double, real_inner_self_eq_norm_sq, hn, one_pow, one_smul, real_inner_comm u n,
    hu, zero_smul, sub_zero]
/-- For a unit vector $n$, $(n \times (u \times n)) \times n = u \times n$. -/
theorem vecCross_tangential_cross_normal {u n : Euclid3} (hn : ‖n‖ = 1) :
    vecCross (vecCross n (vecCross u n)) n = vecCross u n := by
  have h : vecCross n (vecCross u n) = u - ⟪n, u⟫_ℝ • n := by
    simp only [← euclid3Cross_eq_vecCross]
    rw [euclid3Cross_double, real_inner_self_eq_norm_sq, hn, one_pow, one_smul]
  rw [h, sub_eq_add_neg, vecCross_add_left, ← neg_smul, vecCross_smul_left, vecCross_self,
    smul_zero, add_zero]
/-- The tangential projection $n \times (u \times n)$ is orthogonal to $n$. -/
theorem inner_vecCross_tangential_normal (u n : Euclid3) :
    ⟪vecCross n (vecCross u n), n⟫_ℝ = 0 := by rw [real_inner_comm, inner_vecCross_self_left]
private lemma eLpNorm_le_of_measure_le_smul {μ ν : Measure Euclid3} {c : ℝ} (hc : 0 ≤ c)
    (hle : ν ≤ ENNReal.ofReal c • μ) (u : Lp Euclid3 2 μ) :
    eLpNorm (u : Euclid3 → Euclid3) 2 ν ≤
      ENNReal.ofReal (Real.sqrt c) * eLpNorm (u : Euclid3 → Euclid3) 2 μ :=
  (eLpNorm_mono_measure _ hle).trans <| (eLpNorm_smul_measure_le _ _ 2 μ).trans_eq <| by
    rw [smul_eq_mul, show (1 / (2 : ℝ≥0∞)).toReal = (2 : ℝ)⁻¹ by simp, Real.sqrt_eq_rpow,
      one_div, ENNReal.ofReal_rpow_of_nonneg hc (by positivity)]
private lemma memLp_of_measure_le_smul {μ ν : Measure Euclid3} {c : ℝ} (hc : 0 ≤ c)
    (hle : ν ≤ ENNReal.ofReal c • μ) (u : Lp Euclid3 2 μ) : MemLp (u : Euclid3 → Euclid3) 2 ν :=
  memLp_iff.mpr <| (eLpNorm_le_of_measure_le_smul hc hle u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u))
private lemma ae_of_measure_le_smul {μ ν : Measure Euclid3} {c : ℝ}
    (hle : ν ≤ ENNReal.ofReal c • μ) {p : Euclid3 → Prop} (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂ν, p x := by
  rw [ae_iff] at hp ⊢
  exact le_antisymm ((hle _).trans (by rw [smul_apply, smul_eq_mul, hp, mul_zero])) bot_le
private def lpOfMeasureLeSmulL {μ ν : Measure Euclid3} {c : ℝ} (hc : 0 ≤ c)
    (hle : ν ≤ ENNReal.ofReal c • μ) : Lp Euclid3 2 μ →L[ℝ] Lp Euclid3 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_of_measure_le_smul hc hle u).toLp (u : Euclid3 → Euclid3)
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_measure_le_smul hle (Lp.coeFn_add u v))
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_measure_le_smul hle (Lp.coeFn_smul r u)) }
    (Real.sqrt c) fun u ↦ by
      change ‖(memLp_of_measure_le_smul hc hle u).toLp (u : Euclid3 → Euclid3)‖ ≤ Real.sqrt c * ‖u‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_of_measure_le_smul hc hle u).coeFn_toLp]
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u))
        (eLpNorm_le_of_measure_le_smul hc hle u)).trans_eq <| by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg c)]
private lemma lpOfMeasureLeSmulL_apply_ae {μ ν : Measure Euclid3} {c : ℝ} (hc : 0 ≤ c)
    (hle : ν ≤ ENNReal.ofReal c • μ) (u : Lp Euclid3 2 μ) :
    ∀ᵐ x ∂ν, lpOfMeasureLeSmulL hc hle u x = u x := (memLp_of_measure_le_smul hc hle u).coeFn_toLp
private lemma lpOfMeasureLeSmulL_opNorm_le {μ ν : Measure Euclid3} {c : ℝ} (hc : 0 ≤ c)
    (hle : ν ≤ ENNReal.ofReal c • μ) : ‖lpOfMeasureLeSmulL hc hle‖ ≤ Real.sqrt c :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg c) _
/-- Bounded restriction map $L^2(t; \mathbb{R}^3) \to L^2(s; \mathbb{R}^3)$ for $s \subseteq t$. -/
def lpRestrictL {s t : Set Euclid3} (hst : s ⊆ t) : L2On t →L[ℝ] L2On s :=
  lpOfMeasureLeSmulL zero_le_one (by simpa using Measure.restrict_mono hst le_rfl)
/-- Almost-everywhere evaluation formula for `lpRestrictL`. -/
theorem lpRestrictL_apply_ae {s t : Set Euclid3} (hst : s ⊆ t) (u : L2On t) :
    ∀ᵐ x ∂volume.restrict s, lpRestrictL hst u x = u x :=
  lpOfMeasureLeSmulL_apply_ae zero_le_one (by simpa using Measure.restrict_mono hst le_rfl) u
/-- `lpRestrictL` is a contraction on $L^2$. -/
theorem norm_lpRestrictL_le {s t : Set Euclid3} (hst : s ⊆ t) (u : L2On t) :
    ‖lpRestrictL hst u‖ ≤ ‖u‖ := ((lpRestrictL hst).le_opNorm u).trans <| by
  have h1 : ‖lpRestrictL hst‖ ≤ 1 := by
    simpa [lpRestrictL] using lpOfMeasureLeSmulL_opNorm_le zero_le_one
      (by simpa using Measure.restrict_mono hst (le_rfl : (volume : Measure Euclid3) ≤ volume))
  simpa [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg u)
/-- Restriction vanishes iff the field vanishes a.e. on the subdomain. -/
theorem lpRestrictL_eq_zero_iff_ae_zero {s t : Set Euclid3} (hst : s ⊆ t) (u : L2On t) :
    lpRestrictL hst u = 0 ↔ ∀ᵐ x ∂volume.restrict s, u x = 0 := ⟨fun h ↦ by
  filter_upwards [lpRestrictL_apply_ae hst u, Lp.coeFn_zero Euclid3 2 (volume.restrict s)]
    with _ hx hz; rw [← hx, h, hz, Pi.zero_apply], fun h ↦ Lp.ext <| by
  filter_upwards [lpRestrictL_apply_ae hst u, Lp.coeFn_zero Euclid3 2 (volume.restrict s), h]
    with _ hx hz h0; rw [hx, hz, Pi.zero_apply, h0]⟩
/-- Isometric zero-extension operator $L^2(s; \mathbb{R}^3) \to L^2(t; \mathbb{R}^3)$. -/
def lpExtendZeroL {s t : Set Euclid3} (hs : MeasurableSet s) (hst : s ⊆ t) : L2On s →L[ℝ] L2On t :=
  (TauCeti.extendByZeroLpₗᵢ ℝ volume hs.nullMeasurableSet hst).toContinuousLinearMap
/-- Almost-everywhere evaluation formula for `lpExtendZeroL`. -/
theorem lpExtendZeroL_apply_ae {s t : Set Euclid3} (hs : MeasurableSet s) (hst : s ⊆ t)
    (u : L2On s) : ∀ᵐ x ∂volume.restrict t,
      lpExtendZeroL hs hst u x = s.indicator (u : Euclid3 → Euclid3) x :=
  TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hs.nullMeasurableSet hst u
/-- Zero-extension is an isometry on $L^2$. -/
theorem norm_lpExtendZeroL {s t : Set Euclid3} (hs : MeasurableSet s) (hst : s ⊆ t) (u : L2On s) :
    ‖lpExtendZeroL hs hst u‖ = ‖u‖ :=
  (TauCeti.extendByZeroLpₗᵢ ℝ volume hs.nullMeasurableSet hst).norm_map u
/-- Restricting a zero-extended field back to $s$ recovers the original field. -/
theorem lpRestrictL_lpExtendZeroL {s t : Set Euclid3} (hs : MeasurableSet s) (hst : s ⊆ t)
    (u : L2On s) : lpRestrictL hst (lpExtendZeroL hs hst u) = u := Lp.ext <| by
  filter_upwards [lpRestrictL_apply_ae hst (lpExtendZeroL hs hst u),
    TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ hs.nullMeasurableSet hst u] with _ h1 h2
  exact h1.trans h2
/-- Zero-extension vanishes a.e. on $t \setminus s$. -/
theorem lpExtendZeroL_ae_zero_sdiff {s t : Set Euclid3} (hs : MeasurableSet s) (hst : s ⊆ t)
    (u : L2On s) : ∀ᵐ x ∂volume.restrict (t \ s), lpExtendZeroL hs hst u x = 0 := by
  have hnot : ∀ᵐ x ∂volume.restrict (t \ s), x ∉ s := by
    rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ not_not.mp hx)
      (by rw [Measure.restrict_apply hs]; simp)
  filter_upwards [ae_mono (Measure.restrict_mono sdiff_subset le_rfl)
      (TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ hs.nullMeasurableSet hst u), hnot]
    with _ hx hns
  exact hx hns
/-- Adjunction between zero-extension and restriction on $L^2$. -/
theorem inner_lpExtendZeroL_left {s t : Set Euclid3} (hs : MeasurableSet s) (hst : s ⊆ t)
    (u : L2On s) (v : L2On t) : ⟪lpExtendZeroL hs hst u, v⟫_ℝ = ⟪u, lpRestrictL hst v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  calc ∫ x in t, ⟪lpExtendZeroL hs hst u x, v x⟫_ℝ
      = ∫ x in t, s.indicator (fun y ↦ ⟪u y, v y⟫_ℝ) x := integral_congr_ae <|
        (lpExtendZeroL_apply_ae hs hst u).mono fun x hx ↦ by
          dsimp only; rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs]
    _ = ∫ x in s, ⟪u x, v x⟫_ℝ := by
        rw [integral_indicator hs, Measure.restrict_restrict_of_subset hst]
    _ = ∫ x in s, ⟪u x, lpRestrictL hst v x⟫_ℝ :=
        integral_congr_ae <| (lpRestrictL_apply_ae hst v).mono fun _ hx ↦ by dsimp only; rw [hx]
/-- The disk $\Omega_{\mathrm d}$ is a subset of $\Omega_{\mathrm c}$. -/
theorem BrakeGeometry.disk_subset_conducting (g : BrakeGeometry) : g.disk ⊆ g.conducting :=
  g.conducting_def.symm ▸ subset_union_left
/-- The electromagnet $\Omega_{\mathrm{em}}$ is a subset of $\Omega_{\mathrm c}$. -/
theorem BrakeGeometry.electromagnet_subset_conducting (g : BrakeGeometry) :
    g.electromagnet ⊆ g.conducting := g.conducting_def.symm ▸ subset_union_right
private lemma inner_eq_add_of_restrict_add {a b c : Set Euclid3} (hac : a ⊆ c) (hbc : b ⊆ c)
    (hadd : volume.restrict c = volume.restrict a + volume.restrict b) (u v : L2On c) :
    ⟪u, v⟫_ℝ = ⟪lpRestrictL hac u, lpRestrictL hac v⟫_ℝ +
      ⟪lpRestrictL hbc u, lpRestrictL hbc v⟫_ℝ := by
  let f : Euclid3 → ℝ := fun x ↦ ⟪(u : Euclid3 → Euclid3) x, (v : Euclid3 → Euclid3) x⟫_ℝ
  have hint : Integrable f (volume.restrict c) := L2.integrable_inner u v
  have hsplit : ∫ x, f x ∂volume.restrict c =
      (∫ x, f x ∂volume.restrict a) + ∫ x, f x ∂volume.restrict b := by
    rw [hadd]; exact integral_add_measure (hint.mono_measure (Measure.restrict_mono hac le_rfl))
      (hint.mono_measure (Measure.restrict_mono hbc le_rfl))
  rw [L2.inner_def, L2.inner_def, L2.inner_def]; change ∫ x, f x ∂volume.restrict c = _
  rw [hsplit]; congr 1 <;> refine integral_congr_ae ?_
  · filter_upwards [lpRestrictL_apply_ae hac u, lpRestrictL_apply_ae hac v] with _ hu hv
    dsimp only [f]; rw [hu, hv]
  · filter_upwards [lpRestrictL_apply_ae hbc u, lpRestrictL_apply_ae hbc v] with _ hu hv
    dsimp only [f]; rw [hu, hv]
/-- Orthogonal inner-product splitting on $\Omega_{\mathrm c}$. -/
theorem inner_conducting_eq_add (g : BrakeGeometry) (u v : L2On g.conducting) : ⟪u, v⟫_ℝ =
    ⟪lpRestrictL g.disk_subset_conducting u, lpRestrictL g.disk_subset_conducting v⟫_ℝ +
      ⟪lpRestrictL g.electromagnet_subset_conducting u,
        lpRestrictL g.electromagnet_subset_conducting v⟫_ℝ :=
  inner_eq_add_of_restrict_add g.disk_subset_conducting g.electromagnet_subset_conducting
    g.volume_restrict_conducting_eq_add u v
/-- Orthogonal $L^2$-norm splitting on $\Omega_{\mathrm c}$. -/
theorem norm_sq_conducting_eq_add (g : BrakeGeometry) (u : L2On g.conducting) : ‖u‖ ^ 2 =
    ‖lpRestrictL g.disk_subset_conducting u‖ ^ 2 +
      ‖lpRestrictL g.electromagnet_subset_conducting u‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]; exact inner_conducting_eq_add g u u
/-- Orthogonal $L^2$-norm splitting on $\Omega$ into $\Omega_{\mathrm c}$ and $\Omega_0$. -/
theorem norm_sq_domain_eq_add (g : BrakeGeometry) (u : L2On g.domain) : ‖u‖ ^ 2 =
    ‖lpRestrictL g.conducting_subset_domain u‖ ^ 2 +
      ‖lpRestrictL g.nonconducting_subset_domain u‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_eq_add_of_restrict_add g.conducting_subset_domain g.nonconducting_subset_domain
    g.volume_restrict_domain_eq_add u u
/-- A field in $L^2(\Omega_{\mathrm c})$ vanishes if its disk and electromagnet parts vanish. -/
theorem eq_zero_of_restrict_disk_electromagnet (g : BrakeGeometry) {u : L2On g.conducting}
    (hd : lpRestrictL g.disk_subset_conducting u = 0)
    (hem : lpRestrictL g.electromagnet_subset_conducting u = 0) : u = 0 := by
  have h := norm_sq_conducting_eq_add g u
  rw [hd, hem, norm_zero, norm_zero, zero_pow two_ne_zero, add_zero] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
/-- Second-countability of $L^2(\mu; \mathbb{R}^3)$ for s-finite Borel measures $\mu$. -/
theorem secondCountableTopology_lp_euclid3 (μ : Measure Euclid3) [SFinite μ] :
    SecondCountableTopology (Lp Euclid3 2 μ) :=
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩; inferInstance
/-- Separability of $L^2(\mu; \mathbb{R}^3)$ for s-finite Borel measures $\mu$. -/
theorem separableSpace_lp_euclid3 (μ : Measure Euclid3) [SFinite μ] :
    SeparableSpace (Lp Euclid3 2 μ) :=
  have := secondCountableTopology_lp_euclid3 μ; inferInstance
/-- Separability of $L^2(D; \mathbb{R}^3)$ for every subset $D \subseteq \mathbb{R}^3$. -/
theorem separableSpace_l2On (D : Set Euclid3) : SeparableSpace (L2On D) :=
  separableSpace_lp_euclid3 (volume.restrict D)
end SubdomainL2

/-! ### 2. Tangential Boundary Spaces $L^2_t(\partial\Omega)$ and
$L^2_t(\partial\Omega, \zeta\,\mathrm{d}S)$ -/
section TangentialSpaces
private lemma memLp_pointwiseL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Euclid3} (F : Euclid3 → Euclid3 →L[ℝ] E)
    (hFm : ∀ g : Lp Euclid3 2 μ, AEStronglyMeasurable (fun y ↦ F y (g y)) μ)
    (hFb : ∀ y, ‖F y‖ ≤ 1) (g : Lp Euclid3 2 μ) : MemLp (fun y ↦ F y (g y)) 2 μ :=
  (Lp.memLp g).of_le (hFm g) (Eventually.of_forall fun y ↦ ((F y).le_opNorm (g y)).trans <| by
    simpa [one_mul] using mul_le_mul_of_nonneg_right (hFb y) (norm_nonneg (g y)))
private def mkLpPointwiseL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Euclid3} (F : Euclid3 → Euclid3 →L[ℝ] E)
    (hFm : ∀ g : Lp Euclid3 2 μ, AEStronglyMeasurable (fun y ↦ F y (g y)) μ)
    (hFb : ∀ y, ‖F y‖ ≤ 1) : Lp Euclid3 2 μ →L[ℝ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_pointwiseL F hFm hFb g).toLp _
      map_add' := fun g₁ g₂ ↦ by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ ((Lp.coeFn_add g₁ g₂).mono fun _ h ↦ by
          dsimp only [Pi.add_apply] at h ⊢; rw [h, map_add])
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ ((Lp.coeFn_smul c g).mono fun _ h ↦ by
          dsimp only [Pi.smul_apply] at h ⊢; rw [h, map_smul]) } 1 fun g ↦ by
    rw [one_mul]; refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(memLp_pointwiseL F hFm hFb g).coeFn_toLp] with y hy
    change ‖((memLp_pointwiseL F hFm hFb g).toLp _) y‖ ≤ ‖g y‖; rw [hy]
    exact ((F y).le_opNorm (g y)).trans <| by
      simpa [one_mul] using mul_le_mul_of_nonneg_right (hFb y) (norm_nonneg (g y))
private lemma mkLpPointwiseL_apply_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Euclid3} (F : Euclid3 → Euclid3 →L[ℝ] E)
    (hFm : ∀ g : Lp Euclid3 2 μ, AEStronglyMeasurable (fun y ↦ F y (g y)) μ)
    (hFb : ∀ y, ‖F y‖ ≤ 1) (g : Lp Euclid3 2 μ) :
    ∀ᵐ y ∂μ, mkLpPointwiseL F hFm hFb g y = F y (g y) := (memLp_pointwiseL F hFm hFb g).coeFn_toLp
private lemma mkLpPointwiseL_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Euclid3} (F : Euclid3 → Euclid3 →L[ℝ] E)
    (hFm : ∀ g : Lp Euclid3 2 μ, AEStronglyMeasurable (fun y ↦ F y (g y)) μ)
    (hFb : ∀ y, ‖F y‖ ≤ 1) (g : Lp Euclid3 2 μ) : ‖mkLpPointwiseL F hFm hFb g‖ ≤ ‖g‖ :=
  ((mkLpPointwiseL F hFm hFb).le_opNorm g).trans <| by
    have h1 : ‖mkLpPointwiseL F hFm hFb‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    simpa [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg g)
private def tangentialSubmodule (μ : Measure Euclid3) (Ω : Set Euclid3) :
    Submodule ℝ (Lp Euclid3 2 μ) where
  carrier := { g | ∀ᵐ y ∂μ, ⟪g y, lipschitzOutwardNormal Ω y⟫_ℝ = 0 }
  zero_mem' := (Lp.coeFn_zero Euclid3 2 μ).mono fun _ h ↦ by rw [h, Pi.zero_apply, inner_zero_left]
  add_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
    change ∀ᵐ y ∂μ, _; filter_upwards [Lp.coeFn_add g₁ g₂, h₁, h₂] with _ hadd hg₁ hg₂
    rw [hadd, Pi.add_apply, inner_add_left, hg₁, hg₂, add_zero]
  smul_mem' := fun c {g} hg ↦ by
    change ∀ᵐ y ∂μ, _; filter_upwards [Lp.coeFn_smul c g, hg] with _ hsm hgy
    rw [hsm, Pi.smul_apply, real_inner_smul_left, hgy, mul_zero]
private lemma isClosed_tangentialSubmodule (μ : Measure Euclid3) (Ω : Set Euclid3) :
    IsClosed (tangentialSubmodule μ Ω : Set (Lp Euclid3 2 μ)) := by
  have hm (g : Lp Euclid3 2 μ) :
      AEStronglyMeasurable (fun y ↦ innerSL ℝ (lipschitzOutwardNormal Ω y) (g y)) μ :=
    continuous_inner.comp_aestronglyMeasurable
      ((measurable_lipschitzOutwardNormal Ω).aestronglyMeasurable.prodMk
        (Lp.aestronglyMeasurable g))
  have hb (y : Euclid3) : ‖innerSL ℝ (lipschitzOutwardNormal Ω y)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [one_mul] using (abs_real_inner_le_norm _ _).trans <|
        mul_le_mul_of_nonneg_right (norm_lipschitzOutwardNormal_le_one Ω y) (norm_nonneg v)
  let L := mkLpPointwiseL (fun y ↦ innerSL ℝ (lipschitzOutwardNormal Ω y)) hm hb
  have hae (g : Lp Euclid3 2 μ) : ∀ᵐ y ∂μ, L g y = ⟪g y, lipschitzOutwardNormal Ω y⟫_ℝ :=
    (mkLpPointwiseL_apply_ae _ hm hb g).mono fun _ hy ↦ by simpa [L, real_inner_comm] using hy
  have heq : (tangentialSubmodule μ Ω : Set (Lp Euclid3 2 μ)) = L ⁻¹' {0} := by
    ext g; simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h ↦ Lp.ext ?_, fun h ↦ ?_⟩
    · filter_upwards [hae g, Lp.coeFn_zero ℝ 2 μ, h] with _ hy hz h0; rw [hy, hz, Pi.zero_apply, h0]
    · filter_upwards [hae g, Lp.coeFn_zero ℝ 2 μ] with _ hy hz; rw [← hy, h, hz, Pi.zero_apply]
  rw [heq]; exact isClosed_singleton.preimage L.continuous
private def tangentialProjOp (Ω : Set Euclid3) (y : Euclid3) : Euclid3 →L[ℝ] Euclid3 :=
  let n := lipschitzOutwardNormal Ω y; (euclid3CrossL n).comp (euclid3CrossL.flip n)
/-- Bounded tangential projection $\gamma_T : g \mapsto n \times (g \times n)$. -/
def tangentialProjOnL (Ω : Set Euclid3) :
    Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) →L[ℝ]
      Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  mkLpPointwiseL (tangentialProjOp Ω)
    (fun g ↦ (continuous_vecCross.comp_aestronglyMeasurable
      ((measurable_lipschitzOutwardNormal Ω).aestronglyMeasurable.prodMk
        (continuous_vecCross.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable g).prodMk
          (measurable_lipschitzOutwardNormal Ω).aestronglyMeasurable)))).congr <|
      Eventually.of_forall fun _ ↦ by simp [tangentialProjOp, euclid3Cross_eq_vecCross])
    (fun y ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp only [tangentialProjOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        euclid3CrossL_apply, euclid3Cross_eq_vecCross, one_mul]
      have hn := norm_lipschitzOutwardNormal_le_one Ω y
      have h1 : ‖v‖ * ‖lipschitzOutwardNormal Ω y‖ ≤ ‖v‖ := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hn (norm_nonneg v)
      exact (norm_vecCross_le _ _).trans <|
        (mul_le_mul_of_nonneg_left (norm_vecCross_le v _) (norm_nonneg _)).trans <| by
          simpa [one_mul] using mul_le_mul hn h1 (by positivity) zero_le_one)
/-- Almost-everywhere evaluation formula for `tangentialProjOnL`. -/
theorem tangentialProjOnL_apply_ae (Ω : Set Euclid3)
    (g : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, tangentialProjOnL Ω g y =
      vecCross (lipschitzOutwardNormal Ω y) (vecCross (g y) (lipschitzOutwardNormal Ω y)) :=
  (mkLpPointwiseL_apply_ae (tangentialProjOp Ω) _ _ g).mono fun _ hy ↦ by
    simpa [tangentialProjOnL, tangentialProjOp, euclid3Cross_eq_vecCross] using hy
private lemma norm_tangentialProjOnL_le (Ω : Set Euclid3)
    (g : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    ‖tangentialProjOnL Ω g‖ ≤ ‖g‖ := mkLpPointwiseL_norm_le _ _ _ g

namespace EddyCurrentBrake
variable {m : ℕ} (b : EddyCurrentBrake m)
/-- Euclidean surface measure $\mathrm{d}S$ on $\partial\Omega$. -/
abbrev surfaceMeasure : Measure Euclid3 := TauCeti.PDE.euclideanSurfaceMeasure b.geom.domain
/-- Weighted boundary dissipation measure $\zeta\,\mathrm{d}S$ on $\partial\Omega$. -/
def absorptionMeasure : Measure Euclid3 :=
  b.surfaceMeasure.withDensity fun y ↦ ENNReal.ofReal (b.absorption y)
lemma absorptionMeasure_def : b.absorptionMeasure =
    b.surfaceMeasure.withDensity fun y ↦ ENNReal.ofReal (b.absorption y) := by rfl
private lemma aemeasurable_ofReal_absorption :
    AEMeasurable (fun y ↦ ENNReal.ofReal (b.absorption y)) b.surfaceMeasure :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    b.absorption_memLp_top.aestronglyMeasurable.aemeasurable
private lemma absorptionMeasure_le_smul_surfaceMeasure : b.absorptionMeasure ≤
    ENNReal.ofReal (eLpNormEssSup b.absorption b.surfaceMeasure).toReal • b.surfaceMeasure := by
  rw [absorptionMeasure_def, ← withDensity_const]
  have hne : eLpNormEssSup b.absorption b.surfaceMeasure ≠ ⊤ :=
    (eLpNormEssSup_le_eLpNorm_top.trans_lt b.absorption_memLp_top.eLpNorm_lt_top).ne
  refine withDensity_mono <|
    (ae_le_eLpNormEssSup (f := b.absorption) (μ := b.surfaceMeasure)).mono fun _ hy ↦
      ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hne hy))
/-- The weighted boundary measure $\zeta\,\mathrm{d}S$ is finite. -/
theorem isFiniteMeasure_absorptionMeasure : IsFiniteMeasure b.absorptionMeasure := by
  have := isFiniteMeasure_surfaceMeasure b.geom
  refine ⟨lt_of_le_of_lt (b.absorptionMeasure_le_smul_surfaceMeasure Set.univ) ?_⟩
  rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
/-- In the lossless case $\zeta = 0$ a.e. on $\partial\Omega$, $\zeta\,\mathrm{d}S = 0$. -/
theorem absorptionMeasure_eq_zero_of_ae_zero (h0 : b.absorption =ᵐ[b.surfaceMeasure] 0) :
    b.absorptionMeasure = 0 := by
  have h : (fun y ↦ ENNReal.ofReal (b.absorption y)) =ᵐ[b.surfaceMeasure] 0 :=
    h0.mono fun _ hy ↦ by simp [hy]
  rw [absorptionMeasure_def, withDensity_congr_ae h, withDensity_zero]
/-- Characterization of $\zeta\,\mathrm{d}S$-a.e. vanishing via $\mathrm{d}S$-a.e. vanishing. -/
theorem ae_mul_absorption_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Euclid3 → E) :
    (∀ᵐ y ∂b.surfaceMeasure, b.absorption y • f y = 0) ↔ (∀ᵐ y ∂b.absorptionMeasure, f y = 0) := by
  rw [absorptionMeasure_def, ae_withDensity_iff' b.aemeasurable_ofReal_absorption]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, b.absorption_nonneg] with _ hy _ hne
    exact (smul_eq_zero.mp hy).resolve_left fun hz ↦ hne (by simp [hz])
  · filter_upwards [h, b.absorption_nonneg] with y hy hnn
    by_cases hz : b.absorption y = 0
    · simp [hz]
    · rw [hy (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact lt_of_le_of_ne hnn (Ne.symm hz)),
        smul_zero]
/-- Integral identity converting $\zeta\,\mathrm{d}S$-integrals to $\mathrm{d}S$-integrals. -/
theorem integral_absorptionMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Euclid3 → E) :
    ∫ y, g y ∂b.absorptionMeasure = ∫ y, b.absorption y • g y ∂b.surfaceMeasure := by
  rw [absorptionMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ b.aemeasurable_ofReal_absorption
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (b.absorption_nonneg.mono fun _ hy ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal hy])
/-- Square-integrable tangential boundary fields $L^2_t(\partial\Omega)$. -/
def TangentialL2 : Submodule ℝ (Lp Euclid3 2 b.surfaceMeasure) :=
  tangentialSubmodule b.surfaceMeasure b.geom.domain
@[simp] theorem mem_tangentialL2_iff (g : Lp Euclid3 2 b.surfaceMeasure) : g ∈ b.TangentialL2 ↔
    ∀ᵐ y ∂b.surfaceMeasure, ⟪g y, lipschitzOutwardNormal b.geom.domain y⟫_ℝ = 0 := by rfl
/-- $L^2_t(\partial\Omega)$ is closed in $L^2(\partial\Omega; \mathbb{R}^3)$. -/
theorem isClosed_tangentialL2 : IsClosed (b.TangentialL2 : Set (Lp Euclid3 2 b.surfaceMeasure)) :=
  isClosed_tangentialSubmodule b.surfaceMeasure b.geom.domain
instance instCompleteSpaceTangentialL2 : CompleteSpace b.TangentialL2 :=
  b.isClosed_tangentialL2.completeSpace_coe
instance instSecondCountableTopologyTangentialL2 : SecondCountableTopology b.TangentialL2 := by
  have := isFiniteMeasure_surfaceMeasure b.geom
  have := secondCountableTopology_lp_euclid3 b.surfaceMeasure
  exact Topology.IsInducing.subtypeVal.secondCountableTopology
instance instSeparableSpaceTangentialL2 : SeparableSpace b.TangentialL2 := inferInstance
/-- Bounded tangential projection $\gamma_T : L^2(\partial\Omega) \to L^2_t(\partial\Omega)$. -/
def tangentialProjL : Lp Euclid3 2 b.surfaceMeasure →L[ℝ] b.TangentialL2 :=
  (tangentialProjOnL b.geom.domain).codRestrict b.TangentialL2 fun g ↦
    (tangentialProjOnL_apply_ae b.geom.domain g).mono fun _ hy ↦ by
      rw [hy]; exact inner_vecCross_tangential_normal _ _
/-- Underlying $L^2(\partial\Omega)$ value of `tangentialProjL`. -/
@[simp] theorem tangentialProjL_val (g : Lp Euclid3 2 b.surfaceMeasure) :
    (b.tangentialProjL g : Lp Euclid3 2 b.surfaceMeasure) = tangentialProjOnL b.geom.domain g := by
  rfl
/-- Almost-everywhere evaluation formula for `tangentialProjL`. -/
theorem tangentialProjL_apply_ae (g : Lp Euclid3 2 b.surfaceMeasure) :
    ∀ᵐ y ∂b.surfaceMeasure, (b.tangentialProjL g : Lp Euclid3 2 b.surfaceMeasure) y =
      vecCross (lipschitzOutwardNormal b.geom.domain y)
        (vecCross (g y) (lipschitzOutwardNormal b.geom.domain y)) :=
  tangentialProjOnL_apply_ae b.geom.domain g
/-- `tangentialProjL` has operator norm at most $1$. -/
theorem norm_tangentialProjL_le (g : Lp Euclid3 2 b.surfaceMeasure) :
    ‖b.tangentialProjL g‖ ≤ ‖g‖ := norm_tangentialProjOnL_le b.geom.domain g
/-- Weighted tangential boundary Hilbert space $L^2_t(\partial\Omega, \zeta\,\mathrm{d}S)$. -/
def WeightedTangentialL2 : Submodule ℝ (Lp Euclid3 2 b.absorptionMeasure) :=
  tangentialSubmodule b.absorptionMeasure b.geom.domain
@[simp] theorem mem_weightedTangentialL2_iff (h : Lp Euclid3 2 b.absorptionMeasure) :
    h ∈ b.WeightedTangentialL2 ↔
      ∀ᵐ y ∂b.absorptionMeasure, ⟪h y, lipschitzOutwardNormal b.geom.domain y⟫_ℝ = 0 := by rfl
/-- $L^2_t(\partial\Omega, \zeta\,\mathrm{d}S)$ is closed. -/
theorem isClosed_weightedTangentialL2 :
    IsClosed (b.WeightedTangentialL2 : Set (Lp Euclid3 2 b.absorptionMeasure)) :=
  isClosed_tangentialSubmodule b.absorptionMeasure b.geom.domain
instance instCompleteSpaceWeightedTangentialL2 : CompleteSpace b.WeightedTangentialL2 :=
  b.isClosed_weightedTangentialL2.completeSpace_coe
instance instSecondCountableTopologyWeightedTangentialL2 :
    SecondCountableTopology b.WeightedTangentialL2 := by
  have := b.isFiniteMeasure_absorptionMeasure
  have := secondCountableTopology_lp_euclid3 b.absorptionMeasure
  exact Topology.IsInducing.subtypeVal.secondCountableTopology
instance instSeparableSpaceWeightedTangentialL2 : SeparableSpace b.WeightedTangentialL2 :=
  inferInstance
/-- Inner product formula on $L^2_t(\partial\Omega, \zeta\,\mathrm{d}S)$. -/
theorem weightedTangentialL2_inner_eq_integral (h k : b.WeightedTangentialL2) :
    ⟪h, k⟫_ℝ = ∫ y, b.absorption y *
      ⟪(h : Lp Euclid3 2 b.absorptionMeasure) y,
        (k : Lp Euclid3 2 b.absorptionMeasure) y⟫_ℝ ∂b.surfaceMeasure := by
  change ⟪(h : Lp Euclid3 2 b.absorptionMeasure), (k : Lp Euclid3 2 b.absorptionMeasure)⟫_ℝ = _
  rw [L2.inner_def, b.integral_absorptionMeasure_eq]; simp only [smul_eq_mul]
/-- Squared norm formula on $L^2_t(\partial\Omega, \zeta\,\mathrm{d}S)$. -/
theorem weightedTangentialL2_norm_sq_eq_integral (h : b.WeightedTangentialL2) : ‖h‖ ^ 2 =
    ∫ y, b.absorption y * ‖(h : Lp Euclid3 2 b.absorptionMeasure) y‖ ^ 2 ∂b.surfaceMeasure := by
  rw [← real_inner_self_eq_norm_sq, b.weightedTangentialL2_inner_eq_integral]
  simp only [real_inner_self_eq_norm_sq]
/-- In the lossless case $\zeta = 0$ a.e., `WeightedTangentialL2` is trivial. -/
theorem subsingleton_weightedTangentialL2_of_absorption_zero
    (h0 : b.absorption =ᵐ[b.surfaceMeasure] 0) : Subsingleton b.WeightedTangentialL2 := by
  have hμ := b.absorptionMeasure_eq_zero_of_ae_zero h0
  exact ⟨fun _ _ ↦ Subtype.ext <| Lp.ext <| by
    rw [Filter.EventuallyEq, ae_iff]; exact congrFun (congrArg DFunLike.coe hμ) _⟩
/-- Bounded inclusion $L^2_t(\partial\Omega) \to L^2_t(\partial\Omega, \zeta\,\mathrm{d}S)$. -/
def tangentialToWeightedL : b.TangentialL2 →L[ℝ] b.WeightedTangentialL2 :=
  ((lpOfMeasureLeSmulL ENNReal.toReal_nonneg b.absorptionMeasure_le_smul_surfaceMeasure).comp
    b.TangentialL2.subtypeL).codRestrict b.WeightedTangentialL2 fun g ↦ by
      rw [mem_weightedTangentialL2_iff]
      filter_upwards [lpOfMeasureLeSmulL_apply_ae ENNReal.toReal_nonneg
          b.absorptionMeasure_le_smul_surfaceMeasure g.1,
        ae_of_measure_le_smul b.absorptionMeasure_le_smul_surfaceMeasure
          ((b.mem_tangentialL2_iff g.1).mp g.2)] with _ h1 h2
      rw [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, h1, h2]
/-- Almost-everywhere evaluation formula for `tangentialToWeightedL`. -/
theorem tangentialToWeightedL_apply_ae (g : b.TangentialL2) :
    ∀ᵐ y ∂b.absorptionMeasure, (b.tangentialToWeightedL g : Lp Euclid3 2 b.absorptionMeasure) y =
      (g : Lp Euclid3 2 b.surfaceMeasure) y :=
  lpOfMeasureLeSmulL_apply_ae ENNReal.toReal_nonneg b.absorptionMeasure_le_smul_surfaceMeasure g.1
/-- The outward unit normal has norm $1$ almost everywhere for `absorptionMeasure`. -/
theorem norm_lipschitzOutwardNormal_ae_absorption :
    ∀ᵐ y ∂b.absorptionMeasure, ‖lipschitzOutwardNormal b.geom.domain y‖ = 1 :=
  ae_of_measure_le_smul b.absorptionMeasure_le_smul_surfaceMeasure
    b.geom.isBoundedLipschitz_domain.norm_lipschitzOutwardNormal_ae
end EddyCurrentBrake
end TangentialSpaces
/-! ### 3. Weak Tangential Traces and Fundamental Lemma Helpers -/
section WeakTangentialTrace
open scoped ContDiff
/-- Every real smooth compactly supported test field on $U$ belongs to $L^2(U; \mathbb{R}^3)$. -/
theorem memLp_of_isSmoothCompactRealVec3TestOn {U : Set Euclid3} {Φ : Euclid3 → Euclid3}
    (hΦ : IsSmoothCompactRealVec3TestOn U Φ) : MemLp Φ 2 (volume.restrict U) :=
  (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (hΦ i).2.1.continuous)
    ).memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun i ↦ (hΦ i).1.isCompact) fun _ hx ↦ by
        by_contra hnot; apply hx; ext i
        exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ Φ y i) fun hm ↦
          hnot (Set.mem_iUnion.mpr ⟨i, hm⟩))).mono_measure Measure.restrict_le_self
/-- The classical curl of a smooth compactly supported test field is in $L^2(U; \mathbb{R}^3)$. -/
theorem memLp_classicalCurlReal_of_isSmoothCompactRealVec3TestOn {U : Set Euclid3}
    {Φ : Euclid3 → Euclid3} (hΦ : IsSmoothCompactRealVec3TestOn U Φ) :
    MemLp (classicalCurlReal Φ) 2 (volume.restrict U) := by
  have hsub (i₁ j₁ i₂ j₂ : Fin 3) : IsSmoothCompactSupportedOn U
      (partialDerivReal i₁ (fun x ↦ Φ x j₁) - partialDerivReal i₂ (fun x ↦ Φ x j₂)) :=
    ⟨(hasCompactSupport_partialDerivReal i₁ (hΦ j₁).1).sub
        (hasCompactSupport_partialDerivReal i₂ (hΦ j₂).1),
      (contDiff_partialDerivReal i₁ (hΦ j₁).2.1).sub (contDiff_partialDerivReal i₂ (hΦ j₂).2.1),
      (tsupport_sub _ _).trans (union_subset ((tsupport_partialDerivReal_subset i₁ _).trans
        (hΦ j₁).2.2) ((tsupport_partialDerivReal_subset i₂ _).trans (hΦ j₂).2.2))⟩
  exact memLp_of_isSmoothCompactRealVec3TestOn fun
    | 0 => hsub 1 2 2 1 | 1 => hsub 2 0 0 2 | 2 => hsub 0 1 1 0
/-- Fundamental lemma of calculus of variations for $L^2$ fields on open $U$. -/
theorem ae_eq_zero_of_integral_inner_test_eq_zero {U : Set Euclid3} (hU : IsOpen U)
    {f : Euclid3 → Euclid3} (hf : MemLp f 2 (volume.restrict U))
    (h0 : ∀ Φ : Euclid3 → Euclid3, IsSmoothCompactRealVec3TestOn U Φ →
      ∫ x in U, ⟪f x, Φ x⟫_ℝ = 0) : ∀ᵐ x ∂volume.restrict U, f x = 0 := by
  have hcoord (i : Fin 3) : ∀ᵐ x ∂volume.restrict U, x ∈ U → f x i = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((((EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).comp_memLp' hf).locallyIntegrable
        one_le_two).locallyIntegrableOn U) fun g hg_cd hg_cs hg_supp ↦ ?_
    let Φ : Euclid3 → Euclid3 := fun x ↦ g x • EuclideanSpace.single i (1 : ℝ)
    have hΦ : IsSmoothCompactRealVec3TestOn U Φ := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [Φ] using (⟨hg_cs, hg_cd, hg_supp⟩ : IsSmoothCompactSupportedOn U g)
      · rw [show (fun x ↦ Φ x j) = 0 from funext fun _ ↦ by simp [Φ, hji]]
        exact ⟨HasCompactSupport.zero, contDiff_const, by simp⟩
    rw [← h0 Φ hΦ]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp [Φ, real_inner_smul_right, EuclideanSpace.inner_single_right])
  filter_upwards [ae_all_iff.mpr hcoord, ae_restrict_mem hU.measurableSet] with _ hx hxU
  ext i; exact hx i hxU
/-- Fundamental lemma of calculus of variations for $\mu$-integrable fields. -/
theorem ae_eq_zero_of_integral_inner_contDiff_eq_zero {μ : Measure Euclid3}
    {f : Euclid3 → Euclid3} (hf : Integrable f μ)
    (h0 : ∀ Φ : Euclid3 → Euclid3, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      ∫ x, ⟪f x, Φ x⟫_ℝ ∂μ = 0) : ∀ᵐ x ∂μ, f x = 0 := by
  have hcoord (i : Fin 3) : ∀ᵐ x ∂μ, f x i = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).integrable_comp hf).locallyIntegrable
      fun g hg_cd hg_cs ↦ ?_
    let Φ : Euclid3 → Euclid3 := fun x ↦ g x • EuclideanSpace.single i (1 : ℝ)
    rw [← h0 Φ (hg_cd.smul contDiff_const) hg_cs.smul_right]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp [Φ, real_inner_smul_right, EuclideanSpace.inner_single_right])
  filter_upwards [ae_all_iff.mpr hcoord] with _ hx; ext i; exact hx i
/-- Restriction of a real weak curl identity to a subset $U \subseteq \Omega$. -/
theorem hasRealWeakCurlOn_restrict_open {Ω U : Set Euclid3} {u w : Euclid3 → Euclid3}
    (h : HasRealWeakCurlOn Ω u w) (hUΩ : U ⊆ Ω) : HasRealWeakCurlOn U u w := by
  have hle := Measure.restrict_mono hUΩ (le_rfl : (volume : Measure Euclid3) ≤ volume)
  refine ⟨h.1.mono_measure hle, h.2.1.mono_measure hle, fun Φ hΦ ↦ ?_⟩
  have hΦΩ : IsSmoothCompactRealVec3TestOn Ω Φ := fun j ↦
    ⟨(hΦ j).1, (hΦ j).2.1, (hΦ j).2.2.trans hUΩ⟩
  have hΦ0 : ∀ x ∉ U, Φ x = 0 := fun _ hx ↦ by
    ext j; exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ Φ y j) fun hm ↦ hx ((hΦ j).2.2 hm)
  have hcurl0 : ∀ x ∉ U, classicalCurlReal Φ x = 0 := fun x hx ↦ by
    have hpd (i j : Fin 3) : partialDerivReal i (fun y ↦ Φ y j) x = 0 := by
      rw [partialDerivReal_apply,
        (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx ((hΦ j).2.2 hm)).fderiv_eq]; simp
    ext k; match k with
    | 0 => simp only [classicalCurlReal_apply_zero, hpd, sub_self, PiLp.zero_apply]
    | 1 => simp only [classicalCurlReal_apply_one, hpd, sub_self, PiLp.zero_apply]
    | 2 => simp only [classicalCurlReal_apply_two, hpd, sub_self, PiLp.zero_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hcurl0 x hx, inner_zero_right],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
      rw [hcurl0 x (fun hxU ↦ hx (hUΩ hxU)), inner_zero_right], h.2.2 Φ hΦΩ,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hΦ0 x (fun hxU ↦ hx (hUΩ hxU)), inner_zero_right],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
      rw [hΦ0 x hx, inner_zero_right]]
/-- Equivalence between distributional vanishing of $\mathrm{curl}\,H$ and a.e. vanishing of $c$. -/
theorem hasRealWeakCurlOn_zero_iff_ae_zero {Ω U : Set Euclid3} {H c : Euclid3 → Euclid3}
    (hcurl : HasRealWeakCurlOn Ω H c) (hU : IsOpen U) (hUΩ : U ⊆ Ω) :
    (∀ Φ : Euclid3 → Euclid3, IsSmoothCompactRealVec3TestOn U Φ →
        ∫ x in U, ⟪H x, classicalCurlReal Φ x⟫_ℝ = 0) ↔ ∀ᵐ x ∂volume.restrict U, c x = 0 := by
  have hUcurl := hasRealWeakCurlOn_restrict_open hcurl hUΩ
  refine ⟨fun h0 ↦ ae_eq_zero_of_integral_inner_test_eq_zero hU hUcurl.2.1 fun Φ hΦ ↦ by
      rw [← hUcurl.2.2 Φ hΦ, h0 Φ hΦ], fun hae Φ hΦ ↦ by
    rw [hUcurl.2.2 Φ hΦ]
    exact (integral_congr_ae (hae.mono fun _ hx ↦ by rw [hx, inner_zero_left])).trans (by simp)⟩
/-- Weak tangential trace predicate for $H \in H(\mathrm{curl}, \Omega)$ with weak curl $c$ and
tangential trace $h = \gamma_T H \in L^2_t(\partial\Omega)$. -/
def HasWeakTangentialTrace (Ω : Opens Euclid3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euclid3)) (H c : L2On (Ω : Set Euclid3))
    (h : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3))) : Prop :=
  (∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3),
    ⟪h y, lipschitzOutwardNormal (Ω : Set Euclid3) y⟫_ℝ = 0) ∧
  ∀ Φ : TauCeti.PDE.SobolevH1Vec Ω,
    ∫ x in (Ω : Set Euclid3),
      (⟪c x, sobolevH1VecValueEuclidL Ω Φ x⟫_ℝ - ⟪H x, sobolevH1VecCurlL Ω Φ x⟫_ℝ) =
    -∫ y, ⟪vecCross (h y) (lipschitzOutwardNormal (Ω : Set Euclid3) y),
        vecEuclidFrontierTraceL (by omega) hΩ Φ y⟫_ℝ
      ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3)
private def crossNormalOp (Ω : Set Euclid3) (y : Euclid3) : Euclid3 →L[ℝ] Euclid3 :=
  euclid3CrossL.flip (lipschitzOutwardNormal Ω y)
private def crossNormalBoundaryL (Ω : Set Euclid3) :
    Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) →L[ℝ]
      Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  mkLpPointwiseL (crossNormalOp Ω)
    (fun h ↦ (continuous_vecCross.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable h).prodMk
        (measurable_lipschitzOutwardNormal Ω).aestronglyMeasurable)).congr <|
      Eventually.of_forall fun _ ↦ by simp [crossNormalOp, euclid3Cross_eq_vecCross])
    (fun y ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp only [crossNormalOp, ContinuousLinearMap.flip_apply, euclid3CrossL_apply,
        euclid3Cross_eq_vecCross, one_mul]
      exact (norm_vecCross_le _ _).trans <| by
        simpa [mul_one] using
          mul_le_mul_of_nonneg_left (norm_lipschitzOutwardNormal_le_one Ω y) (norm_nonneg v))
private lemma crossNormalBoundaryL_apply_ae (Ω : Set Euclid3)
    (h : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω,
      crossNormalBoundaryL Ω h y = vecCross (h y) (lipschitzOutwardNormal Ω y) :=
  (mkLpPointwiseL_apply_ae (crossNormalOp Ω) _ _ h).mono fun _ hy ↦ by
    simpa [crossNormalBoundaryL, crossNormalOp, euclid3Cross_eq_vecCross] using hy
private lemma ibp_lhs_eq (Ω : Opens Euclid3) (H c : L2On (Ω : Set Euclid3))
    (Φ : TauCeti.PDE.SobolevH1Vec Ω) :
    ∫ x in (Ω : Set Euclid3), (⟪c x, sobolevH1VecValueEuclidL Ω Φ x⟫_ℝ -
      ⟪H x, sobolevH1VecCurlL Ω Φ x⟫_ℝ) =
    ⟪c, sobolevH1VecValueEuclidL Ω Φ⟫_ℝ - ⟪H, sobolevH1VecCurlL Ω Φ⟫_ℝ := by
  rw [integral_sub (L2.integrable_inner c _) (L2.integrable_inner H _), L2.inner_def, L2.inner_def]
private lemma ibp_rhs_eq {Ω : Opens Euclid3} (hΩ : IsBoundedLipschitzDomain (Ω : Set Euclid3))
    (h : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3)))
    (Φ : TauCeti.PDE.SobolevH1Vec Ω) :
    ∫ y, ⟪vecCross (h y) (lipschitzOutwardNormal (Ω : Set Euclid3) y),
        vecEuclidFrontierTraceL (by omega) hΩ Φ y⟫_ℝ
      ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3) =
    ⟪crossNormalBoundaryL (Ω : Set Euclid3) h, vecEuclidFrontierTraceL (by omega) hΩ Φ⟫_ℝ :=
  (integral_congr_ae <| (crossNormalBoundaryL_apply_ae (Ω : Set Euclid3) h).mono fun _ hy ↦
    congrArg (fun z ↦ ⟪z, _⟫_ℝ) hy.symm).trans (L2.inner_def _ _).symm
private def testFieldToH1 (Ω : Opens Euclid3) {Φ : Euclid3 → Euclid3}
    (hΦ : IsSmoothCompactRealVec3TestOn (Ω : Set Euclid3) Φ) : TauCeti.PDE.SobolevH1Vec Ω :=
  WithLp.toLp 2 fun i ↦ TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2
      (TestFunction.mk (fun x ↦ Φ x i) (hΦ i).2.1 (hΦ i).1 (subset_univ _)))
private lemma testFieldToH1_val_ae (Ω : Opens Euclid3) {Φ : Euclid3 → Euclid3}
    (hΦ : IsSmoothCompactRealVec3TestOn (Ω : Set Euclid3) Φ) :
    sobolevH1VecValueEuclidL Ω (testFieldToH1 Ω hΦ) =ᵐ[volume.restrict (Ω : Set Euclid3)] Φ := by
  filter_upwards [sobolevH1VecValueEuclidL_apply_ae Ω (testFieldToH1 Ω hΦ),
    ae_all_iff.mpr fun i ↦ TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : Ω ≤ ⊤) (TestFunction.mk (fun x ↦ Φ x i) (hΦ i).2.1 (hΦ i).1 (subset_univ _))]
    with _ hx hi; rw [hx]; ext i; exact hi i
private lemma testFieldToH1_curl_ae (Ω : Opens Euclid3) {Φ : Euclid3 → Euclid3}
    (hΦ : IsSmoothCompactRealVec3TestOn (Ω : Set Euclid3) Φ) :
    sobolevH1VecCurlL Ω (testFieldToH1 Ω hΦ) =ᵐ[volume.restrict (Ω : Set Euclid3)]
      classicalCurlReal Φ := by
  have hpd (i j : Fin 3) :
      TauCeti.PDE.w1pPartialDerivL j (testFieldToH1 Ω hΦ i) =ᵐ[volume.restrict (Ω : Set _)]
        partialDerivReal j (fun y ↦ Φ y i) := by
    let ψ : 𝓓((⊤ : Opens Euclid3), ℝ) :=
      TestFunction.mk (fun x ↦ Φ x i) (hΦ i).2.1 (hΦ i).1 (subset_univ _)
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j (testFieldToH1 Ω hΦ i),
      TauCeti.W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ),
      ae_restrict_of_ae (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ)]
      with _ h1 h2 h3
    rw [h1]; change ⟪(TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ))) _, EuclideanSpace.single j 1⟫_ℝ = _
    rw [h2, h3, inner_gradient_left, partialDerivReal_apply]; rfl
  filter_upwards [sobolevH1VecCurlL_apply_zero_ae Ω (testFieldToH1 Ω hΦ),
    sobolevH1VecCurlL_apply_one_ae Ω (testFieldToH1 Ω hΦ),
    sobolevH1VecCurlL_apply_two_ae Ω (testFieldToH1 Ω hΦ),
    hpd 2 1, hpd 1 2, hpd 0 2, hpd 2 0, hpd 1 0, hpd 0 1]
    with _ hc0 hc1 hc2 h21 h12 h02 h20 h10 h01
  ext k; match k with
  | 0 => change sobolevH1VecCurlL Ω _ _ 0 = _; rw [hc0, classicalCurlReal_apply_zero, h21, h12]
  | 1 => change sobolevH1VecCurlL Ω _ _ 1 = _; rw [hc1, classicalCurlReal_apply_one, h02, h20]
  | 2 => change sobolevH1VecCurlL Ω _ _ 2 = _; rw [hc2, classicalCurlReal_apply_two, h10, h01]
private lemma testFieldToH1_trace_zero {Ω : Opens Euclid3}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euclid3)) {Φ : Euclid3 → Euclid3}
    (hΦ : IsSmoothCompactRealVec3TestOn (Ω : Set Euclid3) Φ) :
    vecEuclidFrontierTraceL (by omega) hΩ (testFieldToH1 Ω hΦ) = 0 := Lp.ext <| by
  have htrΦ := vecEuclidFrontierTraceL_ae_eq_of_continuousOn (by omega) hΩ
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (hΦ i).2.1.continuous)).continuousOn
    (u := testFieldToH1 Ω hΦ) fun i ↦ TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume)
      (p := 2) (le_top : Ω ≤ ⊤)
      (TestFunction.mk (fun x ↦ Φ x i) (hΦ i).2.1 (hΦ i).1 (subset_univ _))
  have hfr : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3),
      y ∈ frontier (Ω : Set Euclid3) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [htrΦ, hfr, Lp.coeFn_zero Euclid3 2 _] with _ hy hyF hz
  rw [hy, hz, Pi.zero_apply]; ext i
  exact image_eq_zero_of_notMem_tsupport (f := fun z ↦ Φ z i) fun hm ↦
    hyF.2 (by rw [Ω.isOpen.interior_eq]; exact (hΦ i).2.2 hm)

namespace HasWeakTangentialTrace
variable {Ω : Opens Euclid3} {hΩ : IsBoundedLipschitzDomain (Ω : Set Euclid3)}
/-- Green's identity satisfied by a field with `HasWeakTangentialTrace`. -/
theorem ibp_eq {H c : L2On (Ω : Set Euclid3)}
    {h : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3))}
    (hwt : HasWeakTangentialTrace Ω hΩ H c h) (Φ : TauCeti.PDE.SobolevH1Vec Ω) :
    ∫ x in (Ω : Set Euclid3),
      (⟪c x, sobolevH1VecValueEuclidL Ω Φ x⟫_ℝ - ⟪H x, sobolevH1VecCurlL Ω Φ x⟫_ℝ) =
    -∫ y, ⟪vecCross (h y) (lipschitzOutwardNormal (Ω : Set Euclid3) y),
        vecEuclidFrontierTraceL (by omega) hΩ Φ y⟫_ℝ
      ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3) := hwt.2 Φ
/-- Every field satisfying `HasWeakTangentialTrace` has weak curl `c` in $\Omega$. -/
theorem hasRealWeakCurlOn {H c : L2On (Ω : Set Euclid3)}
    {h : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3))}
    (hwt : HasWeakTangentialTrace Ω hΩ H c h) : HasRealWeakCurlOn (Ω : Set Euclid3) H c := by
  refine ⟨Lp.memLp H, Lp.memLp c, fun Φ hΦ ↦ ?_⟩
  have hibp := hwt.2 (testFieldToH1 Ω hΦ)
  rw [ibp_lhs_eq, ibp_rhs_eq, testFieldToH1_trace_zero hΩ hΦ, inner_zero_right, neg_zero,
    sub_eq_zero, L2.inner_def, L2.inner_def] at hibp
  calc ∫ x in (Ω : Set Euclid3), ⟪H x, classicalCurlReal Φ x⟫_ℝ
      = ∫ x in (Ω : Set Euclid3), ⟪H x, sobolevH1VecCurlL Ω (testFieldToH1 Ω hΦ) x⟫_ℝ :=
        integral_congr_ae ((testFieldToH1_curl_ae Ω hΦ).symm.mono fun _ hx ↦ by dsimp only; rw [hx])
    _ = ∫ x in (Ω : Set Euclid3), ⟪c x, sobolevH1VecValueEuclidL Ω (testFieldToH1 Ω hΦ) x⟫_ℝ :=
        hibp.symm
    _ = ∫ x in (Ω : Set Euclid3), ⟪c x, Φ x⟫_ℝ :=
        integral_congr_ae ((testFieldToH1_val_ae Ω hΦ).mono fun _ hx ↦ by dsimp only; rw [hx])
/-- Restriction of `HasWeakTangentialTrace` weak curl to any subset $U \subseteq \Omega$. -/
theorem hasRealWeakCurlOn_subset {H c : L2On (Ω : Set Euclid3)}
    {h : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3))}
    (hwt : HasWeakTangentialTrace Ω hΩ H c h) {U : Set Euclid3} (hUΩ : U ⊆ (Ω : Set Euclid3)) :
    HasRealWeakCurlOn U H c := hasRealWeakCurlOn_restrict_open hwt.hasRealWeakCurlOn hUΩ
/-- Uniqueness of the weak curl $c$ in `HasWeakTangentialTrace`. -/
theorem unique_curl {H c₁ c₂ : L2On (Ω : Set Euclid3)}
    {h₁ h₂ : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3))}
    (ht₁ : HasWeakTangentialTrace Ω hΩ H c₁ h₁) (ht₂ : HasWeakTangentialTrace Ω hΩ H c₂ h₂) :
    c₁ = c₂ := by
  have hdiff : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3), (c₁ - c₂ : L2On (Ω : Set Euclid3)) x = 0 :=
    ae_eq_zero_of_integral_inner_test_eq_zero Ω.isOpen (Lp.memLp (c₁ - c₂)) fun Φ hΦ ↦ by
      let ΦL2 : L2On (Ω : Set Euclid3) := (memLp_of_isSmoothCompactRealVec3TestOn hΦ).toLp Φ
      have hEq (w : L2On (Ω : Set Euclid3)) :
          ∫ x in (Ω : Set Euclid3), ⟪w x, Φ x⟫_ℝ = ⟪w, ΦL2⟫_ℝ :=
        (integral_congr_ae ((memLp_of_isSmoothCompactRealVec3TestOn hΦ).coeFn_toLp.mono
          fun _ hx ↦ congrArg (fun z ↦ ⟪w _, z⟫_ℝ) hx)).symm.trans (L2.inner_def w ΦL2).symm
      rw [hEq (c₁ - c₂), inner_sub_left, ← hEq c₁, ← hEq c₂,
        ← ht₁.hasRealWeakCurlOn.2.2 Φ hΦ, ← ht₂.hasRealWeakCurlOn.2.2 Φ hΦ, sub_self]
  apply Lp.ext; filter_upwards [hdiff, Lp.coeFn_sub c₁ c₂] with _ h0 hsub
  exact sub_eq_zero.mp (by rwa [← Pi.sub_apply, ← hsub])
/-- Uniqueness of the tangential trace $h \in L^2_t(\partial\Omega)$. -/
theorem unique_trace {H c₁ c₂ : L2On (Ω : Set Euclid3)}
    {h₁ h₂ : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3))}
    (ht₁ : HasWeakTangentialTrace Ω hΩ H c₁ h₁) (ht₂ : HasWeakTangentialTrace Ω hΩ H c₂ h₂) :
    h₁ = h₂ := by
  have hc : c₁ = c₂ := ht₁.unique_curl ht₂; subst hc
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3)
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  have hcross0 : ∀ᵐ y ∂σ,
      (crossNormalBoundaryL (Ω : Set Euclid3) (h₁ - h₂) : Euclid3 → Euclid3) y = 0 :=
    ae_eq_zero_of_integral_inner_contDiff_eq_zero
      ((Lp.memLp (crossNormalBoundaryL (Ω : Set Euclid3) (h₁ - h₂))).integrable one_le_two)
      fun Φ hΦ_cd hΦ_cs ↦ by
        obtain ⟨Ψ, hΨ⟩ := hΩ.exists_sobolevH1Vec_trace_smul_lipschitz
          (ζ := fun _ ↦ (1 : ℝ)) ⟨0, (LipschitzWith.const 1).lipschitzOnWith⟩ hΦ_cd hΦ_cs
        have heq := neg_injective ((ht₁.2 Ψ).symm.trans (ht₂.2 Ψ))
        rw [ibp_rhs_eq hΩ h₁ Ψ, ibp_rhs_eq hΩ h₂ Ψ] at heq
        calc ∫ y, ⟪(crossNormalBoundaryL (Ω : Set Euclid3) (h₁ - h₂) : Euclid3 → Euclid3) y,
                Φ y⟫_ℝ ∂σ
            = ⟪crossNormalBoundaryL (Ω : Set Euclid3) (h₁ - h₂),
                vecEuclidFrontierTraceL (by omega) hΩ Ψ⟫_ℝ := by
              rw [L2.inner_def]
              exact integral_congr_ae (hΨ.mono fun _ hy ↦ by dsimp only; rw [hy]; simp)
          _ = 0 := by rw [map_sub, inner_sub_left, heq, sub_self]
  apply Lp.ext; filter_upwards [hcross0, crossNormalBoundaryL_apply_ae (Ω : Set Euclid3) (h₁ - h₂),
    Lp.coeFn_sub h₁ h₂, ht₁.1, ht₂.1, hΩ.norm_lipschitzOutwardNormal_ae]
    with y hcr hpt hsub h1n h2n hn
  have horth : ⟪(h₁ - h₂ : Lp Euclid3 2 σ) y, lipschitzOutwardNormal (Ω : Set Euclid3) y⟫_ℝ = 0 :=
    by rw [hsub, Pi.sub_apply, inner_sub_left, h1n, h2n, sub_zero]
  have hd : (h₁ - h₂ : Lp Euclid3 2 σ) y = 0 := by
    rw [← vecCross_double_right_of_orthogonal hn horth, ← hpt, hcr, vecCross_zero_right]
  rw [hsub, Pi.sub_apply] at hd; exact sub_eq_zero.mp hd
/-- Zero satisfies `HasWeakTangentialTrace`. -/
theorem zero : HasWeakTangentialTrace Ω hΩ 0 0 0 :=
  ⟨(Lp.coeFn_zero Euclid3 2 _).mono fun _ hy ↦ by rw [hy, Pi.zero_apply, inner_zero_left],
    fun Φ ↦ by rw [ibp_lhs_eq, ibp_rhs_eq, map_zero]; simp⟩
/-- Addition preserves `HasWeakTangentialTrace`. -/
theorem add {H₁ H₂ c₁ c₂ : L2On (Ω : Set Euclid3)}
    {h₁ h₂ : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3))}
    (ht₁ : HasWeakTangentialTrace Ω hΩ H₁ c₁ h₁) (ht₂ : HasWeakTangentialTrace Ω hΩ H₂ c₂ h₂) :
    HasWeakTangentialTrace Ω hΩ (H₁ + H₂) (c₁ + c₂) (h₁ + h₂) :=
  ⟨by filter_upwards [Lp.coeFn_add h₁ h₂, ht₁.1, ht₂.1] with _ hadd h1 h2
      rw [hadd, Pi.add_apply, inner_add_left, h1, h2, add_zero], fun Φ ↦ by
    have h1 := ht₁.2 Φ; have h2 := ht₂.2 Φ; rw [ibp_lhs_eq, ibp_rhs_eq] at h1 h2 ⊢
    rw [inner_add_left, inner_add_left, map_add, inner_add_left]; linarith⟩
/-- Scalar multiplication preserves `HasWeakTangentialTrace`. -/
theorem smul (r : ℝ) {H c : L2On (Ω : Set Euclid3)}
    {h : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3))}
    (ht : HasWeakTangentialTrace Ω hΩ H c h) :
    HasWeakTangentialTrace Ω hΩ (r • H) (r • c) (r • h) :=
  ⟨by filter_upwards [Lp.coeFn_smul r h, ht.1] with _ hsm hy
      rw [hsm, Pi.smul_apply, real_inner_smul_left, hy, mul_zero], fun Φ ↦ by
    have h1 := ht.2 Φ; rw [ibp_lhs_eq, ibp_rhs_eq] at h1 ⊢
    rw [real_inner_smul_left, real_inner_smul_left, map_smul, real_inner_smul_left, ← mul_sub, h1]
    ring⟩
/-- Negation preserves `HasWeakTangentialTrace`. -/
theorem neg {H c : L2On (Ω : Set Euclid3)}
    {h : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3))}
    (ht : HasWeakTangentialTrace Ω hΩ H c h) : HasWeakTangentialTrace Ω hΩ (-H) (-c) (-h) := by
  simpa only [neg_one_smul] using ht.smul (-1 : ℝ)
/-- Subtraction preserves `HasWeakTangentialTrace`. -/
theorem sub {H₁ H₂ c₁ c₂ : L2On (Ω : Set Euclid3)}
    {h₁ h₂ : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3))}
    (ht₁ : HasWeakTangentialTrace Ω hΩ H₁ c₁ h₁) (ht₂ : HasWeakTangentialTrace Ω hΩ H₂ c₂ h₂) :
    HasWeakTangentialTrace Ω hΩ (H₁ - H₂) (c₁ - c₂) (h₁ - h₂) := by
  simpa only [sub_eq_add_neg] using ht₁.add ht₂.neg
/-- Every $u \in H^1(\Omega; \mathbb{R}^3)$ satisfies `HasWeakTangentialTrace` with $\gamma_T u$. -/
theorem of_sobolevH1Vec (u : TauCeti.PDE.SobolevH1Vec Ω) :
    HasWeakTangentialTrace Ω hΩ (sobolevH1VecValueEuclidL Ω u) (sobolevH1VecCurlL Ω u)
      (tangentialProjOnL (Ω : Set Euclid3) (vecEuclidFrontierTraceL (by omega) hΩ u)) :=
  ⟨(tangentialProjOnL_apply_ae (Ω : Set Euclid3) _).mono fun _ hy ↦ by
      rw [hy]; exact inner_vecCross_tangential_normal _ _, fun Φ ↦ by
    rw [hΩ.integral_curl_ibp_sobolevH1Vec u Φ]; congr 1; refine integral_congr_ae ?_
    filter_upwards [tangentialProjOnL_apply_ae (Ω : Set Euclid3)
        (vecEuclidFrontierTraceL (by omega) hΩ u), hΩ.norm_lipschitzOutwardNormal_ae] with _ hy hn
    rw [hy, euclid3Cross_eq_vecCross, vecCross_tangential_cross_normal hn]⟩
end HasWeakTangentialTrace
end WeakTangentialTrace
end Papers.arxiv_2608_05606
end
