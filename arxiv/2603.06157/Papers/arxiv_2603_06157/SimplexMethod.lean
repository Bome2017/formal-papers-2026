module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Alexander Lohse,
   "Design of Hierarchical Excitable Networks", arXiv:2603.06157 (v2),
   https://arxiv.org/abs/2603.06157v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Papers.arxiv_2603_06157.BumpAndInvariant

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Maximal Solutions and Invariant Subspaces for Simplex Systems

Establishes `C^∞` smoothness (hence local uniqueness of integral curves) for `simplexVF`,
`superProj`, `subProj`, and `simplexSimplexAdaptedVF`, maximal integral curve
existence/uniqueness and time-translation, forward/backward linear Gronwall vanishing, and
invariance of coordinate hyperplanes (`x_i = 0`, `x_i > 0`, `X_j = 0`, `x^j_i = 0`,
`x^j_i > 0`) and equilibrium singletons (`arXiv:2603.06157v2`). Ashwin--Postlethwaite
Proposition 1 is completed in `SimplexMethodProp1`, and affine-slice invariance is in
`SimplexSimplexBase`.

## Main declarations

* `simplexVF_contDiff`, `superProj_contDiff`, `subProj_contDiff`,
  `simplexSimplexAdaptedVF_contDiff`: smoothness (`ContDiff ℝ m`) of the simplex, projection, and
  coupled simplex--simplex maps.
* `existsUnique_maximalIntegralCurve_of_contDiff`, `eqOn_inter_of_isIntegralCurve_of_contDiff`,
  `maximalIntegralCurve_unique_of_contDiff`, `isMaximalIntegralCurve_const`,
  `isIntegralCurve_shift`, `isMaximalIntegralCurve_shift`: existence, uniqueness, and time-shift
  of maximal integral curves for `C¹` vector fields on complete normed spaces.
* `eq_zero_of_hasDerivAt_eq_mul`, `pos_of_hasDerivAt_eq_mul`: coordinate vanishing and sign
  preservation along integral curves.
* `simplexVF_coord_zero`, `simplexVF_coord_pos`, `simplexVF_singleton_basisVec_invariant`,
  `simplexSimplexAdaptedVF_super_coord_zero`, `simplexSimplexAdaptedVF_sub_coord_zero`,
  `simplexSimplexAdaptedVF_sub_coord_pos`: invariance of coordinate hyperplanes, positive orthant
  coordinates, and equilibrium singletons `{basisVec i}`.

## Source correspondence

* `paper1_revision.tex:122-127, 218-233` (`\eqref{sys1}`, `\eqref{eq:simplex}`, coordinate
  subspace invariance).
* `paper1_revision.tex:312-319` (invariance of coordinate hyperplanes `{X_j = 0}` and
  `{x^j_i = 0}`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology

section SmoothnessAndMaximalCurves

/-- The Euclidean squared norm `x ↦ ‖x‖^2` on `EuclideanSpace ℝ ι` is `C^∞`. -/
private lemma contDiff_euclidean_norm_sq {ι : Type*} [Fintype ι] {m : ℕ∞} :
    ContDiff ℝ m (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp contDiff_id

/-- Coordinate projection `x ↦ x i` on `EuclideanSpace ℝ ι` is `C^∞`. -/
private lemma contDiff_euclidean_coord {ι : Type*} [Fintype ι] (i : ι) {m : ℕ∞} :
    ContDiff ℝ m (fun x : EuclideanSpace ℝ ι ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i).contDiff

/-- `simplexVF a` is `C^∞` on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem simplexVF_contDiff {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) {m : ℕ∞} :
    ContDiff ℝ m (simplexVF a) := by
  rw [contDiff_euclidean]
  intro i
  simp only [simplexVF_apply]
  refine (contDiff_euclidean_coord i).mul ?_
  refine (contDiff_const.sub contDiff_euclidean_norm_sq).add ?_
  refine ContDiff.sum fun k _ ↦ ?_
  exact contDiff_const.mul ((contDiff_euclidean_coord k).pow 2)

/-- `superProj` is a continuous linear map, hence `C^∞`. -/
@[fun_prop]
theorem superProj_contDiff {N : ℕ} {n : Fin N → ℕ} {m : ℕ∞} :
    ContDiff ℝ m (superProj (N := N) (n := n)) := by
  rw [contDiff_euclidean]
  intro j
  exact contDiff_euclidean_coord (Sum.inl j)

/-- `subProj · j` is `C^∞` for every `j : Fin N`. -/
@[fun_prop]
theorem subProj_contDiff {N : ℕ} {n : Fin N → ℕ} (j : Fin N) {m : ℕ∞} :
    ContDiff ℝ m (fun x : HierSpace N n ↦ subProj x j) := by
  rw [contDiff_euclidean]
  intro i
  exact contDiff_euclidean_coord (Sum.inr (⟨j, i⟩ : Σ j : Fin N, Fin (n j)))

/-- For `ε > 0`, `simplexSimplexAdaptedVF a α ε Φ Ψ Ω` is `C^∞` on `HierSpace N n`. -/
@[fun_prop]
theorem simplexSimplexAdaptedVF_contDiff {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    {ε : ℝ} (hε : 0 < ε) (Φ Ψ Ω : ℝ) {m : ℕ∞} :
    ContDiff ℝ m (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) := by
  rw [contDiff_euclidean]
  rintro (j | ⟨j, i⟩)
  · simp only [simplexSimplexAdaptedVF_inl]
    exact contDiff_const.mul
      ((contDiff_euclidean_coord j).comp ((simplexVF_contDiff a).comp superProj_contDiff))
  · simp only [simplexSimplexAdaptedVF_inr]
    have hb : ContDiff ℝ m fun x : HierSpace N n ↦ subBumpFn ε j (superProj x) :=
      (subBumpFn_contDiff hε j).comp superProj_contDiff
    have hs : ContDiff ℝ m fun x : HierSpace N n ↦ simplexVF (α j) (subProj x j) i :=
      (contDiff_euclidean_coord i).comp ((simplexVF_contDiff (α j)).comp (subProj_contDiff j))
    exact ((contDiff_const.mul hs).mul hb).sub
      ((contDiff_const.mul (contDiff_const.sub hb)).mul
        (contDiff_euclidean_coord (Sum.inr (⟨j, i⟩ : Σ j : Fin N, Fin (n j)))))

section AutonomousODE

open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

/-- A `C¹` vector field `v : E → E` defines a `C¹` section of `TangentBundle 𝓘(ℝ, E) E`. -/
private theorem contMDiff_model_vectorField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} (hv : ContDiff ℝ 1 v) :
    CMDiff 1 (fun x : E ↦
      (⟨x, (v x : TangentSpace 𝓘(ℝ, E) x)⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
  intro x
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have heq :
      (fun y : E ↦
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) x
          ⟨y, (v y : TangentSpace 𝓘(ℝ, E) y)⟩).2) = v := by
    funext y
    rw [TangentBundle.trivializationAt_apply_tangentCoordChange (I := 𝓘(ℝ, E))
      (v := (v y : TangentSpace 𝓘(ℝ, E) y))]
    exact DFunLike.congr_fun
      (tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, E)) y x y) (v y)
  rw [heq]
  exact hv.contDiffAt.contMDiffAt

/-- Forward uniqueness on `[0, ∞)` for `C¹` autonomous ODEs on a real normed space. -/
theorem eqOn_Ici_of_contDiff_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} (hv : ContDiff ℝ 1 v) {γ₁ γ₂ : ℝ → E}
    (hγ₁ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ₁ (v (γ₁ t)) (Ici 0) t)
    (hγ₂ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ₂ (v (γ₂ t)) (Ici 0) t)
    (h0 : γ₁ 0 = γ₂ 0) : EqOn γ₁ γ₂ (Ici 0) := by
  let vM : (x : E) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ v x
  have hvM : CMDiff 1 (fun x : E ↦ (⟨x, vM x⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_model_vectorField hv
  have h1 : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ₁ vM (Ici 0) :=
    TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mpr hγ₁
  have h2 : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ₂ vM (Ici 0) :=
    TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mpr hγ₂
  exact h1.eqOn_of_isPreconnected h2 isPreconnected_Ici le_rfl
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) (fun _ _ ↦ hvM.contMDiffAt) h0

/-- Maximal open-interval solution for a `C¹` autonomous ODE on a real Banach space, with
uniqueness for open-interval and half-open `[0, T)` solutions and compact escape at finite right
endpoints. -/
theorem exists_maximalSolution_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} (hv : ContDiff ℝ 1 v) (x₀ : E) :
    ∃ (J : Set ℝ) (γ : ℝ → E), IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = x₀ ∧
      (∀ t ∈ J, HasDerivAt γ (v (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → E), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → δ 0 = x₀ →
        (∀ t ∈ I, HasDerivAt δ (v (δ t)) t) → I ⊆ J ∧ EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → E), 0 < T → δ 0 = x₀ →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (v (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set E, IsCompact K → ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) := by
  let vM : (x : E) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ v x
  have hvM : CMDiff 1 (fun x : E ↦ (⟨x, vM x⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_model_vectorField hv
  let J : Set ℝ := maximalIntegralCurveInterval vM x₀
  let γ : ℝ → E := maximalIntegralCurve vM x₀
  have hJ_open : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hJ_ord : J.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hvM.contMDiffAt
  have hγ0 : γ 0 = x₀ := maximalIntegralCurve_zero
  have hγM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ vM J :=
    isMIntegralCurveOn_maximalIntegralCurve hvM
  have hγ_sol : ∀ t ∈ J, HasDerivAt γ (v (γ t)) t := fun t ht ↦
    ((TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hγM_ic) t ht).hasDerivAt
      (hJ_open.mem_nhds ht)
  have huniq_open :
      ∀ (I : Set ℝ) (δ : ℝ → E), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → δ 0 = x₀ →
        (∀ t ∈ I, HasDerivAt δ (v (δ t)) t) → I ⊆ J ∧ EqOn δ γ I := by
    intro I δ hI_open hI_ord h0I hδ0 hδ
    have hδM : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) δ vM I :=
      TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mpr
        fun s hs ↦ (hδ s hs).hasDerivWithinAt
    have hsub : I ⊆ J := fun t ht ↦ by
      rcases Metric.isOpen_iff.mp hI_open 0 h0I with ⟨ε₀, hε₀, hb₀⟩
      rcases Metric.isOpen_iff.mp hI_open t ht with ⟨ε₁, hε₁, hb₁⟩
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hb₀
      rw [Real.ball_eq_Ioo] at hb₁
      rcases le_total 0 t with h0t | ht0
      · have ha : -(ε₀ / 2) ∈ I := hb₀ ⟨by linarith, by linarith⟩
        have hb : t + ε₁ / 2 ∈ I := hb₁ ⟨by linarith, by linarith⟩
        have hIoo : Ioo (-(ε₀ / 2)) (t + ε₁ / 2) ⊆ I :=
          Ioo_subset_Icc_self.trans (hI_ord.out ha hb)
        exact (hδM.mono hIoo).subset_maximalIntegralCurveInterval
          ⟨by linarith, by linarith⟩ hδ0 ⟨by linarith, by linarith⟩
      · have ha : t - ε₁ / 2 ∈ I := hb₁ ⟨by linarith, by linarith⟩
        have hb : ε₀ / 2 ∈ I := hb₀ ⟨by linarith, by linarith⟩
        have hIoo : Ioo (t - ε₁ / 2) (ε₀ / 2) ⊆ I :=
          Ioo_subset_Icc_self.trans (hI_ord.out ha hb)
        exact (hδM.mono hIoo).subset_maximalIntegralCurveInterval
          ⟨by linarith, by linarith⟩ hδ0 ⟨by linarith, by linarith⟩
    refine ⟨hsub, hδM.eqOn_of_isPreconnected (hγM_ic.mono hsub) hI_ord.isPreconnected h0I
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) (fun _ _ ↦ hvM.contMDiffAt)
      (hδ0.trans hγ0.symm)⟩
  have huniq_Ico :
      ∀ (T : ℝ) (δ : ℝ → E), 0 < T → δ 0 = x₀ →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (v (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T) := by
    intro T δ hT hδ0 hδ
    have hδM : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) δ vM (Ico 0 T) :=
      TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mpr
        fun t ht ↦ (hδ t ht).mono Ico_subset_Ici_self
    have hagree : EqOn δ γ (J ∩ Ico 0 T) :=
      (hδM.mono inter_subset_right).eqOn_of_isPreconnected (hγM_ic.mono inter_subset_left)
        (hJ_ord.inter ordConnected_Ico).isPreconnected ⟨h0J, ⟨le_rfl, hT⟩⟩
        (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) (fun _ _ ↦ hvM.contMDiffAt)
        (hδ0.trans hγ0.symm)
    have hsub : Ico 0 T ⊆ J := by
      by_contra hnot
      have hbdd : BddAbove J := by
        by_contra hunb
        apply hnot
        intro t ht
        obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      have hb_lt_T : sSup J < T := by
        by_contra hTle
        apply hnot
        intro t ht
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between (lt_of_lt_of_le ht.2 (not_lt.mp hTle))
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      obtain ⟨a, ha, hb0, hIoo⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
      have hclust : MapClusterPt (δ (sSup J)) (𝓝[<] (sSup J)) γ := by
        have hcont_δ : Tendsto δ (𝓝[<] (sSup J)) (𝓝 (δ (sSup J))) :=
          (hδM.continuousWithinAt ⟨hb0.le, hb_lt_T⟩).mono_left
            (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hb0)
              fun r hr ↦ ⟨hr.1.le, hr.2.trans hb_lt_T⟩))
        have heq_ev : γ =ᶠ[𝓝[<] (sSup J)] δ := by
          filter_upwards [Ioo_mem_nhdsLT hb0] with r hr
          exact (hagree ⟨hIoo ⟨ha.trans hr.1, hr.2⟩, ⟨hr.1.le, hr.2.trans hb_lt_T⟩⟩).symm
        exact (hcont_δ.congr' heq_ev.symm).mapClusterPt
      exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hvM hlub (δ (sSup J)) hclust
    exact ⟨hsub, fun t ht ↦ hagree ⟨hsub ht, ht⟩⟩
  have hescape :
      BddAbove J → ∀ K : Set E, IsCompact K → ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K :=
    fun hbdd _ hK ↦
      eventually_notMem_nhdsLT_maximalIntegralCurve hvM (isLUB_csSup ⟨0, h0J⟩ hbdd) hK
  exact ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, huniq_open, huniq_Ico, hescape⟩

/-- Global forward existence and uniqueness on `[0, ∞)` under a priori confinement to a
compact set `K`. -/
theorem existsUnique_globalForward_of_compactTrapping {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} {v : E → E} (hv : ContDiff ℝ 1 v)
    {x₀ : E} (hK : IsCompact K)
    (htrap : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt γ (v (γ t)) (Ici 0) t) → ∀ t ∈ Ico 0 T, γ t ∈ K) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ (∀ t ∈ Ici (0 : ℝ), γ t ∈ K ∧ HasDerivAt γ (v (γ t)) t) ∧
      ∀ δ : ℝ → E, δ 0 = x₀ → (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (v (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    exists_maximalSolution_univ hv x₀
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hhalf : ε / 2 ∈ J := hball ⟨by linarith, by linarith⟩
      have hb_pos : 0 < sSup J := lt_of_lt_of_le (half_pos hε) (hlub.1 hhalf)
      have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      have hγ_trap : ∀ t ∈ Ico 0 (sSup J), γ t ∈ K :=
        htrap (sSup J) γ hb_pos hγ0 fun t ht ↦ (hγ_sol t (hIco_sub ht)).hasDerivWithinAt
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos) (hescape hbdd K hK)).exists
      exact ht_notK (hγ_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  refine ⟨γ, hγ0, fun t ht ↦ ?_, fun δ hδ0 hδ ↦ ?_⟩
  · have hK_t : γ t ∈ K :=
      htrap (t + 1) γ (by linarith [show 0 ≤ t from ht]) hγ0
        (fun s hs ↦ (hγ_sol s (hIci_sub hs.1)).hasDerivWithinAt) t ⟨ht, by linarith⟩
    exact ⟨hK_t, hγ_sol t (hIci_sub ht)⟩
  · exact eqOn_Ici_of_contDiff_univ hv hδ
      (fun t ht ↦ (hγ_sol t (hIci_sub ht)).hasDerivWithinAt) (hδ0.trans hγ0.symm)

/-- Local exponential convergence toward a linearly dissipative equilibrium along any forward
solution remaining in the dissipative subspace. -/
theorem expConv_of_hasFDerivAt_negDef_of_solution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : H → H} {xbar : H} {A : H →L[ℝ] H} {V : Submodule ℝ H}
    {c : ℝ} (hc : 0 < c) (hxbar : v xbar = 0) (hvA : HasFDerivAt v A xbar)
    (hneg : ∀ h ∈ V, ⟪A h, h⟫_ℝ ≤ -c * ‖h‖ ^ 2) :
    ∃ δ > 0, ∀ γ : ℝ → H, γ 0 - xbar ∈ V → ‖γ 0 - xbar‖ < δ →
      (∀ t ∈ Ici (0 : ℝ), γ t - xbar ∈ V) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (v (γ t)) (Ici 0) t) →
      ∀ t ∈ Ici (0 : ℝ), ‖γ t - xbar‖ ≤ ‖γ 0 - xbar‖ * Real.exp (-(c / 2) * t) := by
  have ho := hvA.isLittleO
  rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (ho (show 0 < c / 2 by positivity))
  refine ⟨δ, hδ, fun γ _ hγ0_lt hγV hγd t ht ↦ ?_⟩
  let u : ℝ → H := fun s ↦ γ s - xbar
  let W : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2
  let W' : ℝ → ℝ := fun s ↦ 2 * ⟪u s, v (γ s)⟫
  have hu_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (v (γ s)) (Ici s) s := fun s hs ↦
    ((hγd s hs).sub_const xbar).mono (Ici_subset_Ici.mpr hs)
  have hγ_cont : ContinuousOn γ (Ici 0) := fun s hs ↦ (hγd s hs).continuousWithinAt
  have hW_cont : ContinuousOn W (Ici 0) := (hγ_cont.sub continuousOn_const).norm.pow 2
  have hW_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq (hu_d s hs)
  let B : ℝ := (‖γ 0 - xbar‖ + δ) ^ 2 / 4
  have hB_pos : 0 < B := by
    have : 0 < ‖γ 0 - xbar‖ + δ := by linarith [norm_nonneg (γ 0 - xbar)]
    positivity
  have hW0_le : W 0 ≤ B := by
    dsimp [W, u, B]
    nlinarith [norm_nonneg (γ 0 - xbar)]
  have hdec : ∀ s ∈ Ici (0 : ℝ), W s ≤ B → W' s ≤ -c * W s := by
    intro s hs hWs
    have hnorm_lt : ‖u s‖ < δ := by
      have hB_lt : B < δ ^ 2 := by dsimp [B]; nlinarith [norm_nonneg (γ 0 - xbar)]
      nlinarith [norm_nonneg (u s), hWs.trans_lt hB_lt]
    have hrem : ‖v (γ s) - A (u s)‖ ≤ (c / 2) * ‖u s‖ := by
      have h1 := hball (y := γ s) (by rwa [dist_eq_norm])
      simpa only [hxbar, sub_zero, u] using h1
    have hinner_rem : ⟪u s, v (γ s) - A (u s)⟫ ≤ (c / 2) * ‖u s‖ ^ 2 :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hrem (norm_nonneg _)).trans_eq (by ring))
    have hinner_A : ⟪u s, A (u s)⟫ ≤ -c * ‖u s‖ ^ 2 := by
      rw [real_inner_comm]
      exact hneg (u s) (hγV s hs)
    have hsplit : ⟪u s, v (γ s)⟫ = ⟪u s, A (u s)⟫ + ⟪u s, v (γ s) - A (u s)⟫ := by
      rw [inner_sub_right]; ring
    dsimp [W', W]
    linarith
  have hbound :=
    (ODE.le_of_hasDerivWithinAt_le_neg_below_barrier hc hB_pos hW_cont hW_d hW0_le hdec ht).2
  rw [sub_zero] at hbound
  refine le_of_sq_le_sq ?_ (by positivity)
  have hexp_sq : (Real.exp (-(c / 2) * t)) ^ 2 = Real.exp (-c * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc ‖γ t - xbar‖ ^ 2 ≤ ‖γ 0 - xbar‖ ^ 2 * Real.exp (-c * t) := hbound
    _ = (‖γ 0 - xbar‖ * Real.exp (-(c / 2) * t)) ^ 2 := by rw [mul_pow, hexp_sq]

/-- Nonstrict scalar barrier comparison on `[0, T)`: if `y` is continuous on `Ico 0 T`,
`y 0 ≤ B`, and `y s > B → y' s ≤ 0` along right derivatives on `Ico 0 T`, then `y t ≤ B` for all
`t ∈ Ico 0 T`. -/
theorem le_of_hasDerivWithinAt_nonpos_of_gt {y y' : ℝ → ℝ} {T B : ℝ}
    (hy : ContinuousOn y (Ico 0 T))
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hy0 : y 0 ≤ B) (hdec : ∀ s ∈ Ico 0 T, B < y s → y' s ≤ 0) :
    ∀ t ∈ Ico 0 T, y t ≤ B := by
  intro t ht
  by_contra hnot
  have hyt : B < y t := not_le.mp hnot
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  let S : Set ℝ := {s ∈ Icc 0 t | y s ≤ B}
  have hS_closed : IsClosed S :=
    (hy.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht.1⟩, hy0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hgt_after : ∀ s ∈ Ioc tstar t, B < y s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have hle_c : ∀ c ∈ Ioo tstar t, y t ≤ y c := fun c hc ↦ by
    have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hy.mono (fun _ hr ↦ ⟨hmem.1.1.trans (hc.1.le.trans hr.1), hr.2.trans_lt ht.2⟩))
      (fun s hs ↦ hyd s ⟨hmem.1.1.trans (hc.1.le.trans hs.1), lt_trans hs.2 ht.2⟩)
      (fun s hs ↦ by
        simp only [neg_zero, zero_mul]
        exact hdec s ⟨hmem.1.1.trans (hc.1.le.trans hs.1), lt_trans hs.2 ht.2⟩
          (hgt_after s ⟨hc.1.trans_le hs.1, hs.2.le⟩))
      ⟨hc.2.le, le_rfl⟩
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using h
  have htend : Tendsto y (𝓝[>] tstar) (𝓝 (y tstar)) :=
    (hy tstar (hsub hmem.1)).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hlt)
        fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, lt_trans hs.2 ht.2⟩))
  have hyt_le : y t ≤ y tstar :=
    ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT hlt) hle_c)
  linarith [hmem.2]

end AutonomousODE

/-- Any `C¹` vector field `f : E → E` on a complete normed space possesses a unique maximal
integral curve starting at any `x₀ : E`, and every integral curve through `x₀` agrees with it
on its domain. -/
theorem existsUnique_maximalIntegralCurve_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ 1 f) (x₀ : E) :
    ∃ (J : Set ℝ) (γ : ℝ → E), IsMaximalIntegralCurve f J γ ∧ γ 0 = x₀ ∧
      ∀ I δ, IsIntegralCurve f I δ → δ 0 = x₀ → I ⊆ J ∧ EqOn δ γ I := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, huniq, -, -⟩ :=
    exists_maximalSolution_univ hf x₀
  have hIC : IsIntegralCurve f J γ := ⟨hJ_open, hJ_ord, h0J, hγ_sol⟩
  have hmax : IsMaximalIntegralCurve f J γ := by
    refine ⟨hIC, fun J' δ hδ hδ0 ↦ ?_⟩
    exact (huniq J' δ hδ.1 hδ.2.1 hδ.2.2.1 (hδ0.trans hγ0) hδ.2.2.2).1
  exact ⟨J, γ, hmax, hγ0, fun I δ hδ hδ0 ↦ huniq I δ hδ.1 hδ.2.1 hδ.2.2.1 hδ0 hδ.2.2.2⟩

/-- Uniqueness of overlapping integral curves for a `C¹` vector field `f` on `E`: any two
integral curves `γ₁, γ₂` with `γ₁ 0 = γ₂ 0` agree on `J₁ ∩ J₂`. -/
theorem eqOn_inter_of_isIntegralCurve_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ 1 f)
    {J₁ J₂ : Set ℝ} {γ₁ γ₂ : ℝ → E}
    (h₁ : IsIntegralCurve f J₁ γ₁) (h₂ : IsIntegralCurve f J₂ γ₂) (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (J₁ ∩ J₂) := by
  obtain ⟨J, γ, -, hγ0, huniq⟩ := existsUnique_maximalIntegralCurve_of_contDiff hf (γ₁ 0)
  obtain ⟨_, h1eq⟩ := huniq J₁ γ₁ h₁ rfl
  obtain ⟨_, h2eq⟩ := huniq J₂ γ₂ h₂ h0.symm
  intro t ⟨ht1, ht2⟩
  exact (h1eq ht1).trans (h2eq ht2).symm

/-- Uniqueness of maximal integral curves for a `C¹` vector field: if `γ₁, γ₂` are both maximal
with `γ₁ 0 = γ₂ 0`, then `J₁ = J₂` and `EqOn γ₁ γ₂ J₁`. -/
theorem maximalIntegralCurve_unique_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ 1 f)
    {J₁ J₂ : Set ℝ} {γ₁ γ₂ : ℝ → E}
    (h₁ : IsMaximalIntegralCurve f J₁ γ₁) (h₂ : IsMaximalIntegralCurve f J₂ γ₂)
    (h0 : γ₁ 0 = γ₂ 0) : J₁ = J₂ ∧ EqOn γ₁ γ₂ J₁ := by
  have h12 : J₁ ⊆ J₂ := h₂.2 J₁ γ₁ h₁.1 h0
  have h21 : J₂ ⊆ J₁ := h₁.2 J₂ γ₂ h₂.1 h0.symm
  refine ⟨Subset.antisymm h12 h21, fun t ht ↦ ?_⟩
  exact eqOn_inter_of_isIntegralCurve_of_contDiff hf h₁.1 h₂.1 h0 ⟨ht, h12 ht⟩

/-- Global integral curve of a constant equilibrium `ξ` (`f ξ = 0`). -/
theorem isMaximalIntegralCurve_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {ξ : E} (hξ : IsEquilibrium f ξ) :
    IsMaximalIntegralCurve f univ (fun _ ↦ ξ) := by
  refine ⟨⟨isOpen_univ, ordConnected_univ, mem_univ _, fun t _ ↦ ?_⟩, fun J' _ _ _ ↦ subset_univ J'⟩
  have h0 : f ξ = 0 := hξ
  simpa [h0] using hasDerivAt_const t ξ

/-- Time-translation of an integral curve `γ` on `J` by `s ∈ J` gives an integral curve
`t ↦ γ (s + t)` on `(· + s) ⁻¹' J`. -/
theorem isIntegralCurve_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {J : Set ℝ} {γ : ℝ → E} (hγ : IsIntegralCurve f J γ) {s : ℝ} (hs : s ∈ J) :
    IsIntegralCurve f ((fun t ↦ s + t) ⁻¹' J) (fun t ↦ γ (s + t)) := by
  refine ⟨hγ.1.preimage (continuous_const.add continuous_id), ?_, by simpa using hs, fun t ht ↦ ?_⟩
  · constructor
    intro a ha b hb x hx
    exact hγ.2.1.out ha hb ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hd : HasDerivAt (fun u : ℝ ↦ s + u) 1 t := (hasDerivAt_id' t).const_add s
    have hcomp : HasDerivAt (fun u : ℝ ↦ γ (s + u)) ((1 : ℝ) • f (γ (s + t))) t :=
      HasDerivAt.scomp t (hγ.2.2.2 (s + t) ht) hd
    simpa using hcomp

/-- Gluing two integral curves `γ` (on `J`) and `u ↦ δ (u - s)` (on `(· - s) ⁻¹' J'`)
that agree at `s ∈ J` gives an integral curve on `J ∪ (· - s) ⁻¹' J'`. -/
private lemma isIntegralCurve_glue_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ 1 f) {J J' : Set ℝ} {γ δ : ℝ → E}
    (hγ : IsIntegralCurve f J γ) (hδ : IsIntegralCurve f J' δ)
    {s : ℝ} (hs : s ∈ J) (h0 : δ 0 = γ s) :
    IsIntegralCurve f (J ∪ (fun u ↦ u - s) ⁻¹' J')
      (fun u ↦ by classical exact if u ∈ J then γ u else δ (u - s)) := by
  classical
  let J'' : Set ℝ := (fun u ↦ u - s) ⁻¹' J'
  let δ'' : ℝ → E := fun u ↦ δ (u - s)
  have hJ''_open : IsOpen J'' := hδ.1.preimage (continuous_id.sub continuous_const)
  have hJ''_ord : J''.OrdConnected := ⟨fun a ha b hb x hx ↦
    hδ.2.1.out ha hb ⟨sub_le_sub_right hx.1 s, sub_le_sub_right hx.2 s⟩⟩
  have hs_mem : s ∈ J'' := by simpa [J''] using hδ.2.2.1
  have hδ''_deriv : ∀ u ∈ J'', HasDerivAt δ'' (f (δ'' u)) u := fun u hu ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ r - s) 1 u := (hasDerivAt_id' u).sub_const s
    have hcomp : HasDerivAt δ'' ((1 : ℝ) • f (δ (u - s))) u :=
      HasDerivAt.scomp u (hδ.2.2.2 (u - s) hu) hd
    simpa [δ''] using hcomp
  have hagree : EqOn γ δ'' (J ∩ J'') := by
    let I₁ : Set ℝ := (fun t ↦ s + t) ⁻¹' J
    have hI₁ : IsIntegralCurve f I₁ (fun t ↦ γ (s + t)) := isIntegralCurve_shift hγ hs
    have h0' : (fun t ↦ γ (s + t)) 0 = δ 0 := by simp [h0]
    have heq := eqOn_inter_of_isIntegralCurve_of_contDiff hf hI₁ hδ h0'
    intro u ⟨hu1, hu2⟩
    have hmem1 : u - s ∈ I₁ := by simpa [I₁] using hu1
    have hres := heq ⟨hmem1, hu2⟩
    simpa [δ''] using hres
  have hord : (J ∪ J'').OrdConnected :=
    (hγ.2.1.isPreconnected.union' ⟨s, hs, hs_mem⟩ hJ''_ord.isPreconnected).ordConnected
  refine ⟨hγ.1.union hJ''_open, hord, Or.inl hγ.2.2.1, fun u hu ↦ ?_⟩
  rcases hu with huJ | huJ''
  · have hev : (fun r ↦ if r ∈ J then γ r else δ (r - s)) =ᶠ[𝓝 u] γ := by
      filter_upwards [hγ.1.mem_nhds huJ] with r hr
      simp [hr]
    have hval : (if u ∈ J then γ u else δ (u - s)) = γ u := by simp [huJ]
    dsimp only
    rw [hval]
    exact (hγ.2.2.2 u huJ).congr_of_eventuallyEq hev
  · have hev : (fun r ↦ if r ∈ J then γ r else δ (r - s)) =ᶠ[𝓝 u] δ'' := by
      filter_upwards [hJ''_open.mem_nhds huJ''] with r hr
      split_ifs with hrJ
      · exact hagree ⟨hrJ, hr⟩
      · rfl
    have hval : (if u ∈ J then γ u else δ (u - s)) = δ'' u := by
      split_ifs with huJ
      · exact hagree ⟨huJ, huJ''⟩
      · rfl
    dsimp only
    rw [hval]
    exact (hδ''_deriv u huJ'').congr_of_eventuallyEq hev

/-- Shifted maximal integral curve: if `γ` is maximal for `C¹` `f` and `s ∈ J`, then
`t ↦ γ (s + t)` is maximal on `(s + ·) ⁻¹' J`. -/
theorem isMaximalIntegralCurve_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ 1 f) {J : Set ℝ} {γ : ℝ → E}
    (hγ : IsMaximalIntegralCurve f J γ) {s : ℝ} (hs : s ∈ J) :
    IsMaximalIntegralCurve f ((fun t ↦ s + t) ⁻¹' J) (fun t ↦ γ (s + t)) := by
  refine ⟨isIntegralCurve_shift hγ.1 hs, fun J' δ hδ hδ0 t ht ↦ ?_⟩
  classical
  let glued := fun u ↦ if u ∈ J then γ u else δ (u - s)
  have hδ0' : δ 0 = γ s := by simpa using hδ0
  have hglue := isIntegralCurve_glue_shift hf hγ.1 hδ hs hδ0'
  have hglue0 : glued 0 = γ 0 := by
    simp [glued, hγ.1.2.2.1]
  have hsub := hγ.2 _ glued hglue hglue0
  have hmem : s + t ∈ J ∪ (fun u ↦ u - s) ⁻¹' J' := Or.inr (by simpa using ht)
  simpa using hsub hmem

/-- Compactness helper for `Icc a b` forward and backward Gronwall vanishing:
if a continuous scalar function `u` along an open interval `J ∋ 0` solves `u'(t) = g(t) * u(t)`
for a continuous `g : ℝ → ℝ` and `u 0 = 0`, then `u t = 0` for all `t ∈ J`. -/
theorem eq_zero_of_hasDerivAt_eq_mul {J : Set ℝ} (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    {u g : ℝ → ℝ} (hg : ContinuousOn g J)
    (hderiv : ∀ t ∈ J, HasDerivAt u (g t * u t) t) (hu0 : u 0 = 0) :
    ∀ t ∈ J, u t = 0 := by
  have hu_cont : ContinuousOn u J := fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hfwd : ∀ t ∈ J, 0 ≤ t → u t = 0 := by
    intro t ht ht0
    have hIcc : Icc 0 t ⊆ J := hJ_ord.out h0J ht
    have hK : IsCompact (abs ∘ g '' Icc 0 t) :=
      isCompact_Icc.image_of_continuousOn ((continuous_abs.comp_continuousOn hg).mono hIcc)
    obtain ⟨M, hM⟩ := hK.bddAbove
    let K : ℝ := max M 0
    have hK_bound : ∀ s ∈ Icc 0 t, |g s| ≤ K := fun s hs ↦
      le_trans (hM ⟨s, hs, rfl⟩) (le_max_left M 0)
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (K := K) (hu_cont.mono hIcc) (fun s hs ↦ (hderiv s (hIcc ⟨hs.1, hs.2.le⟩)).hasDerivWithinAt)
      hu0 (fun s hs ↦ ?_) t ⟨ht0, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK_bound s ⟨hs.1, hs.2.le⟩) (abs_nonneg _)
  have hbwd : ∀ t ∈ J, t ≤ 0 → u t = 0 := by
    intro t ht ht0
    let v : ℝ → ℝ := fun r ↦ u (-r)
    have hv_deriv : ∀ r ∈ Icc 0 (-t), HasDerivAt v (-g (-r) * v r) r := by
      intro r hr
      have hrJ : -r ∈ J := hJ_ord.out ht h0J ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hd : HasDerivAt (fun x ↦ u (-x)) ((-1 : ℝ) • (g (-r) * u (-r))) r :=
        (hderiv (-r) hrJ).scomp r (hasDerivAt_neg r)
      convert hd using 1
      simp only [smul_eq_mul, v]
      ring
    have hv_cont : ContinuousOn v (Icc 0 (-t)) := fun r hr ↦
      (hv_deriv r hr).continuousAt.continuousWithinAt
    have hIcc_neg : Icc t 0 ⊆ J := hJ_ord.out ht h0J
    have hK : IsCompact (abs ∘ g '' Icc t 0) :=
      isCompact_Icc.image_of_continuousOn ((continuous_abs.comp_continuousOn hg).mono hIcc_neg)
    obtain ⟨M, hM⟩ := hK.bddAbove
    let K : ℝ := max M 0
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
      hv_cont (fun r hr ↦ (hv_deriv r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt)
      (by simpa [v] using hu0) (fun r hr ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg]
        have hrJ : -r ∈ Icc t 0 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
        exact mul_le_mul_of_nonneg_right
          (le_trans (hM ⟨-r, hrJ, rfl⟩) (le_max_left M 0)) (abs_nonneg _))
      (-t) ⟨neg_nonneg.mpr ht0, le_rfl⟩
    simpa [v] using hzero
  intro t ht
  rcases le_total 0 t with ht0 | ht0
  · exact hfwd t ht ht0
  · exact hbwd t ht ht0

/-- Coordinate-sign preservation: if `u` solves `u'(t) = g(t) * u(t)` on `J` with `u 0 > 0`,
then `u t > 0` for all `t ∈ J` (since if `u t ≤ 0`, by IVT `u s = 0` for some `s ∈ J`, forcing
`u ≡ 0` by backward/forward uniqueness `eq_zero_of_hasDerivAt_eq_mul`). -/
theorem pos_of_hasDerivAt_eq_mul {J : Set ℝ} (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    {u g : ℝ → ℝ} (hg : ContinuousOn g J)
    (hderiv : ∀ t ∈ J, HasDerivAt u (g t * u t) t) (hu0 : 0 < u 0) :
    ∀ t ∈ J, 0 < u t := by
  have hu_cont : ContinuousOn u J := fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  intro t ht
  by_contra hle
  push Not at hle
  have hzero_exists : ∃ s ∈ J, u s = 0 := by
    rcases le_total 0 t with ht0 | ht0
    · have hIcc : Icc 0 t ⊆ J := hJ_ord.out h0J ht
      obtain ⟨s, hs, hus⟩ := intermediate_value_Icc' ht0 (hu_cont.mono hIcc) ⟨hle, hu0.le⟩
      exact ⟨s, hIcc hs, hus⟩
    · have hIcc : Icc t 0 ⊆ J := hJ_ord.out ht h0J
      obtain ⟨s, hs, hus⟩ := intermediate_value_Icc ht0 (hu_cont.mono hIcc) ⟨hle, hu0.le⟩
      exact ⟨s, hIcc hs, hus⟩
  obtain ⟨s, hsJ, hus⟩ := hzero_exists
  let J' := (fun r ↦ s + r) ⁻¹' J
  have hJ'_ord : J'.OrdConnected := ⟨fun a ha b hb x hx ↦
    hJ_ord.out ha hb ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have h0J' : (0 : ℝ) ∈ J' := by simpa [J'] using hsJ
  have hderiv' : ∀ r ∈ J', HasDerivAt (fun q ↦ u (s + q)) (g (s + r) * u (s + r)) r := by
    intro r hr
    have hd := (hasDerivAt_id' r).const_add s
    have hcomp : HasDerivAt (fun q ↦ u (s + q)) ((1 : ℝ) • (g (s + r) * u (s + r))) r :=
      (hderiv (s + r) hr).scomp r hd
    simpa [smul_eq_mul] using hcomp
  have hg' : ContinuousOn (fun r ↦ g (s + r)) J' :=
    hg.comp (continuous_const.add continuous_id).continuousOn fun r hr ↦ hr
  have hall := eq_zero_of_hasDerivAt_eq_mul hJ'_ord h0J' hg' hderiv' (by simpa using hus)
  have h0_mem : -s ∈ J' := by simpa [J'] using h0J
  have := hall (-s) h0_mem
  simp at this
  linarith

end SmoothnessAndMaximalCurves

section CoordinateInvariance

/-- Coordinate projection along an integral curve of `simplexVF a` satisfies
`(γ · i)' t = simplexVF a (γ t) i = γ t i * factor t`. -/
private lemma hasDerivAt_coord_of_simplexVF {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ}
    {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsIntegralCurve (simplexVF a) J γ)
    (i : Fin n) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun r ↦ γ r i)
      ((1 - ‖γ t‖ ^ 2 + ∑ k : Fin n, a k i * (γ t k) ^ 2) * γ t i) t := by
  have hd : HasDerivAt (fun r ↦ γ r i) (simplexVF a (γ t) i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt.comp_hasDerivAt t (hγ.2.2.2 t ht)
  convert hd using 1
  simp only [simplexVF_apply]
  ring

/-- Hyperplane invariance for `simplexVF a`: if `γ 0 i = 0`, then `γ t i = 0` for all `t ∈ J`. -/
theorem simplexVF_coord_zero {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ}
    {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsIntegralCurve (simplexVF a) J γ)
    {i : Fin n} (h0 : γ 0 i = 0) : ∀ t ∈ J, γ t i = 0 := by
  have hcont : ContinuousOn γ J := fun t ht ↦ (hγ.2.2.2 t ht).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun t ↦ 1 - ‖γ t‖ ^ 2 + ∑ k : Fin n, a k i * (γ t k) ^ 2) J := by
    refine (continuousOn_const.sub ((continuous_norm.pow 2).comp_continuousOn hcont)).add ?_
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
    exact continuousOn_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).continuous.comp_continuousOn hcont).pow 2)
  exact eq_zero_of_hasDerivAt_eq_mul hγ.2.1 hγ.2.2.1 hg
    (fun t ht ↦ hasDerivAt_coord_of_simplexVF hγ i ht) h0

/-- Positivity invariance for `simplexVF a`: if `0 < γ 0 i`, then `0 < γ t i` for all `t ∈ J`. -/
theorem simplexVF_coord_pos {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ}
    {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsIntegralCurve (simplexVF a) J γ)
    {i : Fin n} (h0 : 0 < γ 0 i) : ∀ t ∈ J, 0 < γ t i := by
  have hcont : ContinuousOn γ J := fun t ht ↦ (hγ.2.2.2 t ht).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun t ↦ 1 - ‖γ t‖ ^ 2 + ∑ k : Fin n, a k i * (γ t k) ^ 2) J := by
    refine (continuousOn_const.sub ((continuous_norm.pow 2).comp_continuousOn hcont)).add ?_
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
    exact continuousOn_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).continuous.comp_continuousOn hcont).pow 2)
  exact pos_of_hasDerivAt_eq_mul hγ.2.1 hγ.2.2.1 hg
    (fun t ht ↦ hasDerivAt_coord_of_simplexVF hγ i ht) h0

/-- Each equilibrium singleton `{basisVec i}` is flow-invariant under `simplexVF a`
whenever `a i i = 0`. -/
theorem simplexVF_singleton_basisVec_invariant {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, a i i = 0) (i : Fin n) :
    IsFlowInvariant (simplexVF a) {basisVec i} := by
  intro J γ hγ h0 t ht
  rw [mem_singleton_iff] at h0 ⊢
  have hconst := isMaximalIntegralCurve_const (simplexVF_basisVec hdiag i)
  have huniq := eqOn_inter_of_isIntegralCurve_of_contDiff (simplexVF_contDiff a) hγ.1 hconst.1
    (by simpa using h0)
  exact huniq ⟨ht, mem_univ _⟩

/-- Every maximal integral curve of `simplexSimplexAdaptedVF a α ε Φ Ψ Ω` preserves zero
superstructure coordinates `X_j = 0`. -/
theorem simplexSimplexAdaptedVF_super_coord_zero {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} {α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ}
    (ε Φ Ψ Ω : ℝ) {J : Set ℝ} {γ : ℝ → HierSpace N n}
    (hγ : IsIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ)
    {j : Fin N} (h0 : γ 0 (Sum.inl j) = 0) : ∀ t ∈ J, γ t (Sum.inl j) = 0 := by
  have hcont : ContinuousOn γ J := fun t ht ↦ (hγ.2.2.2 t ht).continuousAt.continuousWithinAt
  have hsuper_cont : ContinuousOn (fun t ↦ superProj (γ t)) J :=
    (superProj_contDiff (m := 1)).continuous.comp_continuousOn hcont
  let g : ℝ → ℝ := fun t ↦ Φ * (1 - ‖superProj (γ t)‖ ^ 2 +
    ∑ k : Fin N, a k j * (superProj (γ t) k) ^ 2)
  have hg : ContinuousOn g J := by
    refine continuousOn_const.mul ((continuousOn_const.sub
      ((continuous_norm.pow 2).comp_continuousOn hsuper_cont)).add ?_)
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) k).continuous.comp_continuousOn
        hsuper_cont).pow 2)
  refine eq_zero_of_hasDerivAt_eq_mul hγ.2.1 hγ.2.2.1 hg (fun t ht ↦ ?_) h0
  have hd : HasDerivAt (fun r ↦ γ r (Sum.inl j))
      (simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t) (Sum.inl j)) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n) (Sum.inl j)).hasFDerivAt.comp_hasDerivAt
      t (hγ.2.2.2 t ht)
  convert hd using 1
  simp only [simplexSimplexAdaptedVF_inl, simplexVF_apply, superProj_apply, g]
  ring

/-- Every integral curve of `simplexSimplexAdaptedVF a α ε Φ Ψ Ω` with `ε > 0` preserves
zero substructure coordinates `x^j_i = 0`. -/
theorem simplexSimplexAdaptedVF_sub_coord_zero {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} {α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ}
    {ε : ℝ} (hε : 0 < ε) (Φ Ψ Ω : ℝ)
    {J : Set ℝ} {γ : ℝ → HierSpace N n}
    (hγ : IsIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ)
    {j : Fin N} {i : Fin (n j)} (h0 : γ 0 (Sum.inr ⟨j, i⟩) = 0) :
    ∀ t ∈ J, γ t (Sum.inr ⟨j, i⟩) = 0 := by
  have hcont : ContinuousOn γ J := fun t ht ↦ (hγ.2.2.2 t ht).continuousAt.continuousWithinAt
  have hsuper_cont : ContinuousOn (fun t ↦ superProj (γ t)) J :=
    (superProj_contDiff (m := 1)).continuous.comp_continuousOn hcont
  have hsub_cont : ContinuousOn (fun t ↦ subProj (γ t) j) J :=
    (subProj_contDiff (m := 1) j).continuous.comp_continuousOn hcont
  let g : ℝ → ℝ := fun t ↦
    Ψ * (1 - ‖subProj (γ t) j‖ ^ 2 + ∑ k : Fin (n j), α j k i * (subProj (γ t) j k) ^ 2) *
      subBumpFn ε j (superProj (γ t)) - Ω * (1 - subBumpFn ε j (superProj (γ t)))
  have hb_cont : ContinuousOn (fun t ↦ subBumpFn ε j (superProj (γ t))) J :=
    (subBumpFn_contDiff (m := 1) hε j).continuous.comp_continuousOn hsuper_cont
  have hg : ContinuousOn g J := by
    refine ContinuousOn.sub ?_ (continuousOn_const.mul (continuousOn_const.sub hb_cont))
    refine ContinuousOn.mul ?_ hb_cont
    refine continuousOn_const.mul ((continuousOn_const.sub
      ((continuous_norm.pow 2).comp_continuousOn hsub_cont)).add ?_)
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n j)) k).continuous.comp_continuousOn
        hsub_cont).pow 2)
  refine eq_zero_of_hasDerivAt_eq_mul hγ.2.1 hγ.2.2.1 hg (fun t ht ↦ ?_) h0
  have hd : HasDerivAt (fun r ↦ γ r (Sum.inr ⟨j, i⟩))
      (simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t) (Sum.inr ⟨j, i⟩)) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
      (Sum.inr (⟨j, i⟩ : Σ j : Fin N, Fin (n j)))).hasFDerivAt.comp_hasDerivAt t (hγ.2.2.2 t ht)
  convert hd using 1
  simp only [simplexSimplexAdaptedVF_inr, simplexVF_apply, subProj_apply, g]
  ring

/-- Positivity of substructure coordinate `x^j_i > 0` along an integral curve of
`simplexSimplexAdaptedVF`. -/
theorem simplexSimplexAdaptedVF_sub_coord_pos {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} {α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ}
    {ε : ℝ} (hε : 0 < ε) (Φ Ψ Ω : ℝ)
    {J : Set ℝ} {γ : ℝ → HierSpace N n}
    (hγ : IsIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ)
    {j : Fin N} {i : Fin (n j)} (h0 : 0 < γ 0 (Sum.inr ⟨j, i⟩)) :
    ∀ t ∈ J, 0 < γ t (Sum.inr ⟨j, i⟩) := by
  have hcont : ContinuousOn γ J := fun t ht ↦ (hγ.2.2.2 t ht).continuousAt.continuousWithinAt
  have hsuper_cont : ContinuousOn (fun t ↦ superProj (γ t)) J :=
    (superProj_contDiff (m := 1)).continuous.comp_continuousOn hcont
  have hsub_cont : ContinuousOn (fun t ↦ subProj (γ t) j) J :=
    (subProj_contDiff (m := 1) j).continuous.comp_continuousOn hcont
  let g : ℝ → ℝ := fun t ↦
    Ψ * (1 - ‖subProj (γ t) j‖ ^ 2 + ∑ k : Fin (n j), α j k i * (subProj (γ t) j k) ^ 2) *
      subBumpFn ε j (superProj (γ t)) - Ω * (1 - subBumpFn ε j (superProj (γ t)))
  have hb_cont : ContinuousOn (fun t ↦ subBumpFn ε j (superProj (γ t))) J :=
    (subBumpFn_contDiff (m := 1) hε j).continuous.comp_continuousOn hsuper_cont
  have hg : ContinuousOn g J := by
    refine ContinuousOn.sub ?_ (continuousOn_const.mul (continuousOn_const.sub hb_cont))
    refine ContinuousOn.mul ?_ hb_cont
    refine continuousOn_const.mul ((continuousOn_const.sub
      ((continuous_norm.pow 2).comp_continuousOn hsub_cont)).add ?_)
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n j)) k).continuous.comp_continuousOn
        hsub_cont).pow 2)
  refine pos_of_hasDerivAt_eq_mul hγ.2.1 hγ.2.2.1 hg (fun t ht ↦ ?_) h0
  have hd : HasDerivAt (fun r ↦ γ r (Sum.inr ⟨j, i⟩))
      (simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t) (Sum.inr ⟨j, i⟩)) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
      (Sum.inr (⟨j, i⟩ : Σ j : Fin N, Fin (n j)))).hasFDerivAt.comp_hasDerivAt t (hγ.2.2.2 t ht)
  convert hd using 1
  simp only [simplexSimplexAdaptedVF_inr, simplexVF_apply, subProj_apply, g]
  ring

end CoordinateInvariance

end Papers.arxiv_2603_06157
