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

public import Papers.arxiv_2603_06157.SimplexMethodProp1

/-!
# Affine Slices, Lower-Level Realizations, and Superstructure Scaling

Constructs the heteroclinic subnetworks `subNetwork` inside each dynamically invariant affine
slice `affineSlice N n j` (`\mathbb{A}^j`), proves that the coupled vector field
`simplexSimplexAdaptedVF` (`Φ, Ψ, Ω > 0`) and unadapted `simplexSimplexVF` (`Φ = Ψ = Ω = 1`)
realize each lower-level digraph `G j` on its embedded coordinate equilibria `subEqSet j i`, and
establishes superstructure projection and time-rescaling lemmas for integral curves
(`arXiv:2603.06157v2`).

## Main declarations

* `isIntegralCurve_smul`, `isIntegralCurve_unscale`, `isMaximalIntegralCurve_smul`,
  `isMaximalIntegralCurve_smul_limits`, `isFlowInvariant_smul_iff`:
  positive time-rescaling `t ↦ γ (c * t)` (`c > 0`) of integral curves for `c • f` vs `f`.
* `superProj_isIntegralCurve`: superstructure projection `superProj ∘ γ` of any integral curve of
  `simplexSimplexAdaptedVF a α ε Φ Ψ Ω` is an integral curve of `fun X ↦ Φ • simplexVF a X`.
* `sliceEmbed_isMaximalIntegralCurve_iff`, `simplexSimplexAdaptedVF_affineSlice_invariant`:
  invariance of `\mathbb{A}^j` and bijection between curves in `\mathbb{A}^j` and
  `Ψ • simplexVF (α j)`.
* `subEqSet`, `subNetwork`, `subNetwork_flowInvariant`, `subNetwork_pairwise_disjoint`:
  embedded equilibrium singletons `{ξ^j_i}` and invariant heteroclinic subnetworks
  `N_j ⊂ \mathbb{A}^j`.
* `simplexSimplexAdaptedVF_sub_conn`, `simplexSimplexAdaptedVF_no_sub_slice_conn_of_neg`:
  each `G j` is realized inside `\mathbb{A}^j` with 2D connecting curves and 2D non-connection
  obstruction.

## Source correspondence

* `paper1_revision.tex:312-320` (invariance of affine slices `\mathbb{A}^j`, reduction of
  `\eqref{eq:simplex_simplex_b}` to lower-level `\G_j` realization, equilibria `\xi^j_i`, and
  invariant subnetworks `\Net_j`).
* `paper1_revision.tex:389-405` (`\eqref{eq:simplex_simplex_adapted}`, persistence of realizations
  under positive time-scale parameters `\Phi, \Psi, \Omega > 0`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology

section TimeRescalingAndProjection

/-- Helper for `MapClusterPt` under an invertible reparametrization `g, h : ℝ → ℝ`. -/
private lemma mapClusterPt_comp_of_tendsto_inv {X : Type*} [TopologicalSpace X]
    {F : Filter ℝ} {u : ℝ → X} {g h : ℝ → ℝ}
    (hg_tend : Tendsto g F F) (hh_tend : Tendsto h F F)
    (hgh : ∀ t, g (h t) = t) {z : X} :
    MapClusterPt z F (fun t ↦ u (g t)) ↔ MapClusterPt z F u := by
  simp only [mapClusterPt_iff_frequently, Filter.Frequently]
  constructor
  · intro hz U hU hev
    exact hz U hU (hg_tend hev)
  · intro hz U hU hev
    exact hz U hU (Filter.Eventually.mono (hh_tend hev) fun t ht ↦ by simpa [hgh t] using ht)

private lemma mapClusterPt_congr_eq {X : Type*} [TopologicalSpace X]
    {F : Filter ℝ} {u v : ℝ → X} (h : ∀ᶠ t in F, u t = v t) {z : X}
    (hz : MapClusterPt z F u) : MapClusterPt z F v := by
  rw [mapClusterPt_iff_frequently] at hz ⊢
  intro U hU
  exact (hz U hU).mp (Filter.Eventually.mono h fun _ heq hu ↦ heq ▸ hu)

/-- Positive time-rescaling of an integral curve: if `γ` is an integral curve of `f` on `J`, then
`t ↦ γ (c * t)` is an integral curve of `fun x ↦ c • f x` on `(c * ·) ⁻¹' J` for any `c > 0`. -/
theorem isIntegralCurve_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {J : Set ℝ} {γ : ℝ → E} (hγ : IsIntegralCurve f J γ) {c : ℝ} (hc : 0 < c) :
    IsIntegralCurve (fun x ↦ c • f x) ((fun t ↦ c * t) ⁻¹' J) (fun t ↦ γ (c * t)) := by
  refine ⟨hγ.1.preimage (continuous_const.mul continuous_id), ?_, by simpa using hγ.2.2.1,
    fun t ht ↦ ?_⟩
  · constructor
    intro a ha b hb x hx
    exact hγ.2.1.out ha hb
      ⟨mul_le_mul_of_nonneg_left hx.1 hc.le, mul_le_mul_of_nonneg_left hx.2 hc.le⟩
  · have hd : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    exact (hγ.2.2.2 (c * t) ht).scomp t hd

/-- Inverse positive time-rescaling: if `γ` is an integral curve of `fun x ↦ c • f x` on `J` with
`c > 0`, then `t ↦ γ (c⁻¹ * t)` is an integral curve of `f` on `(c⁻¹ * ·) ⁻¹' J`. -/
theorem isIntegralCurve_unscale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {c : ℝ} {J : Set ℝ} {γ : ℝ → E} (hγ : IsIntegralCurve (fun x ↦ c • f x) J γ)
    (hc : 0 < c) :
    IsIntegralCurve f ((fun t ↦ c⁻¹ * t) ⁻¹' J) (fun t ↦ γ (c⁻¹ * t)) := by
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  have hscaled := isIntegralCurve_smul hγ hc_inv
  refine ⟨hscaled.1, hscaled.2.1, hscaled.2.2.1, fun t ht ↦ ?_⟩
  have hd := hscaled.2.2.2 t ht
  have hsmul : c⁻¹ • c • f (γ (c⁻¹ * t)) = f (γ (c⁻¹ * t)) := by
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  simpa [hsmul] using hd

/-- Time-rescaling preserves maximality of integral curves for any `c > 0`. -/
theorem isMaximalIntegralCurve_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {J : Set ℝ} {γ : ℝ → E} (hγ : IsMaximalIntegralCurve f J γ) {c : ℝ} (hc : 0 < c) :
    IsMaximalIntegralCurve (fun x ↦ c • f x) ((fun t ↦ c * t) ⁻¹' J) (fun t ↦ γ (c * t)) := by
  refine ⟨isIntegralCurve_smul hγ.1 hc, fun J' δ hδ hδ0 t ht ↦ ?_⟩
  have hun : IsIntegralCurve f ((fun u ↦ c⁻¹ * u) ⁻¹' J') (fun u ↦ δ (c⁻¹ * u)) :=
    isIntegralCurve_unscale hδ hc
  have hun0 : (fun u ↦ δ (c⁻¹ * u)) 0 = γ 0 := by
    simpa using hδ0
  have hsub := hγ.2 _ _ hun hun0
  have hmem : c * t ∈ (fun u ↦ c⁻¹ * u) ⁻¹' J' := by
    change c⁻¹ * (c * t) ∈ J'
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  exact hsub hmem

/-- Scaling a vector field by a positive constant `c > 0` preserves maximal integral curves and
their forward/backward limit sets. -/
theorem isMaximalIntegralCurve_smul_limits {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {J : Set ℝ} {γ : ℝ → E} (hγ : IsMaximalIntegralCurve f J γ) {c : ℝ} (hc : 0 < c) :
    let J' := (fun t ↦ c * t) ⁻¹' J
    let γ' := fun t ↦ γ (c * t)
    IsMaximalIntegralCurve (fun x ↦ c • f x) J' γ' ∧
      trajOmegaLimit J' γ' = trajOmegaLimit J γ ∧
      trajAlphaLimit J' γ' = trajAlphaLimit J γ := by
  classical
  let J' : Set ℝ := (fun t ↦ c * t) ⁻¹' J
  let γ' : ℝ → E := fun t ↦ γ (c * t)
  have hmax' : IsMaximalIntegralCurve (fun x ↦ c • f x) J' γ' :=
    isMaximalIntegralCurve_smul hγ hc
  have hIci_iff : Ici (0 : ℝ) ⊆ J' ↔ Ici (0 : ℝ) ⊆ J := by
    constructor
    · intro h t ht
      have ht' : c⁻¹ * t ∈ Ici (0 : ℝ) := mul_nonneg (inv_pos.mpr hc).le ht
      have hmem : c * (c⁻¹ * t) ∈ J := h ht'
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmem
    · intro h t ht
      exact h (mul_nonneg hc.le ht)
  have hIic_iff : Iic (0 : ℝ) ⊆ J' ↔ Iic (0 : ℝ) ⊆ J := by
    constructor
    · intro h t ht
      have ht' : c⁻¹ * t ∈ Iic (0 : ℝ) := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hc).le ht
      have hmem : c * (c⁻¹ * t) ∈ J := h ht'
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmem
    · intro h t ht
      exact h (mul_nonpos_of_nonneg_of_nonpos hc.le ht)
  have htend_top : Tendsto (fun t : ℝ ↦ c * t) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_id
  have htend_top_inv : Tendsto (fun t : ℝ ↦ c⁻¹ * t) atTop atTop :=
    Tendsto.const_mul_atTop (inv_pos.mpr hc) tendsto_id
  have htend_bot : Tendsto (fun t : ℝ ↦ c * t) atBot atBot :=
    Tendsto.const_mul_atBot hc tendsto_id
  have htend_bot_inv : Tendsto (fun t : ℝ ↦ c⁻¹ * t) atBot atBot :=
    Tendsto.const_mul_atBot (inv_pos.mpr hc) tendsto_id
  have hgh : ∀ t : ℝ, c * (c⁻¹ * t) = t := fun t ↦ by
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hhg : ∀ t : ℝ, c⁻¹ * (c * t) = t := fun t ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  refine ⟨hmax', ?_, ?_⟩
  · by_cases hI : Ici (0 : ℝ) ⊆ J
    · have hI' : Ici (0 : ℝ) ⊆ J' := hIci_iff.mpr hI
      rw [trajOmegaLimit_of_Ici_subset hI', trajOmegaLimit_of_Ici_subset hI]
      ext z
      simp only [mem_omegaLimit_singleton_iff_mapClusterPt]
      exact mapClusterPt_comp_of_tendsto_inv htend_top htend_top_inv hgh
    · have hI' : ¬ Ici (0 : ℝ) ⊆ J' := fun h ↦ hI (hIci_iff.mp h)
      rw [trajOmegaLimit_def, trajOmegaLimit_def]
      exact (ite_eq_right_iff.mpr (fun h ↦ False.elim (hI' h))).trans
        (ite_eq_right_iff.mpr (fun h ↦ False.elim (hI h))).symm
  · by_cases hI : Iic (0 : ℝ) ⊆ J
    · have hI' : Iic (0 : ℝ) ⊆ J' := hIic_iff.mpr hI
      rw [trajAlphaLimit_of_Iic_subset hI', trajAlphaLimit_of_Iic_subset hI]
      ext z
      simp only [mem_omegaLimit_singleton_iff_mapClusterPt]
      exact mapClusterPt_comp_of_tendsto_inv htend_bot htend_bot_inv hgh
    · have hI' : ¬ Iic (0 : ℝ) ⊆ J' := fun h ↦ hI (hIic_iff.mp h)
      rw [trajAlphaLimit_def, trajAlphaLimit_def]
      exact (ite_eq_right_iff.mpr (fun h ↦ False.elim (hI' h))).trans
        (ite_eq_right_iff.mpr (fun h ↦ False.elim (hI h))).symm

/-- Scalar-multiple transfer of `IsFlowInvariant` (`c > 0`). -/
theorem isFlowInvariant_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {S : Set E} {c : ℝ} (hc : 0 < c) :
    IsFlowInvariant (fun x ↦ c • f x) S ↔ IsFlowInvariant f S := by
  constructor
  · intro h J γ hγ h0 t ht
    have hsm := isMaximalIntegralCurve_smul hγ hc
    have hmem : c⁻¹ * t ∈ (fun u ↦ c * u) ⁻¹' J := by
      change c * (c⁻¹ * t) ∈ J
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    have h0' : γ (c * 0) ∈ S := by simpa using h0
    have hres := h _ _ hsm h0' (c⁻¹ * t) hmem
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hres
  · intro h J γ hγ h0 t ht
    have hun : IsMaximalIntegralCurve f ((fun u ↦ c⁻¹ * u) ⁻¹' J) (fun u ↦ γ (c⁻¹ * u)) := by
      refine ⟨isIntegralCurve_unscale hγ.1 hc, fun J' δ hδ hδ0 u hu ↦ ?_⟩
      have hsc := isIntegralCurve_smul hδ hc
      have hsub := hγ.2 _ _ hsc (by simpa using hδ0)
      have hmem : c⁻¹ * u ∈ (fun v ↦ c * v) ⁻¹' J' := by
        change c * (c⁻¹ * u) ∈ J'
        rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      exact hsub hmem
    have hmem : c * t ∈ (fun u ↦ c⁻¹ * u) ⁻¹' J := by
      change c⁻¹ * (c * t) ∈ J
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    have h0' : γ (c⁻¹ * 0) ∈ S := by simpa using h0
    have hres := h _ _ hun h0' (c * t) hmem
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hres

/-- Superstructure projection as a continuous linear map
`HierSpace N n →L[ℝ] EuclideanSpace ℝ (Fin N)`. -/
private noncomputable def superProjCLM (N : ℕ) (n : Fin N → ℕ) :
    HierSpace N n →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := superProj
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun r x ↦ by ext j; simp }

/-- The `j`-th substructure projection as a continuous linear map. -/
private noncomputable def subProjCLM {N : ℕ} (n : Fin N → ℕ) (j : Fin N) :
    HierSpace N n →L[ℝ] EuclideanSpace ℝ (Fin (n j)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ subProj x j
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun r x ↦ by ext i; simp }

/-- Linear part of `sliceEmbed j`: embedding `y : EuclideanSpace ℝ (Fin (n j))` into the `j`-th
substructure block with zero superstructure coordinates. -/
private noncomputable def sliceLinearCLM {N : ℕ} (n : Fin N → ℕ) (j : Fin N) :
    EuclideanSpace ℝ (Fin (n j)) →L[ℝ] HierSpace N n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl _ => 0
        | Sum.inr ⟨l, i⟩ => if h : l = j then y (h ▸ i) else 0
      map_add' := fun y₁ y₂ ↦ by
        ext idx
        rcases idx with _ | ⟨l, i⟩
        · simp
        · by_cases hlj : l = j
          · subst hlj; simp
          · simp [hlj]
      map_smul' := fun r y ↦ by
        ext idx
        rcases idx with _ | ⟨l, i⟩
        · simp
        · by_cases hlj : l = j
          · subst hlj; simp
          · simp [hlj] }

/-- The superstructure projection `t ↦ superProj (γ t)` of any integral curve `γ` of
`simplexSimplexAdaptedVF a α ε Φ Ψ Ω` is an integral curve of `fun X ↦ Φ • simplexVF a X`. -/
theorem superProj_isIntegralCurve {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} {α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ}
    {ε Φ Ψ Ω : ℝ} {J : Set ℝ} {γ : ℝ → HierSpace N n}
    (hγ : IsIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ) :
    IsIntegralCurve (fun X ↦ Φ • simplexVF a X) J (fun t ↦ superProj (γ t)) := by
  refine ⟨hγ.1, hγ.2.1, hγ.2.2.1, fun t ht ↦ ?_⟩
  let L := superProjCLM N n
  have hf : L (simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t)) =
      Φ • simplexVF a (superProj (γ t)) := by
    ext j
    change superProj (simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t)) j =
      Φ * simplexVF a (superProj (γ t)) j
    simp [simplexSimplexAdaptedVF_inl]
  exact ((L.hasFDerivAt.comp_hasDerivAt t (hγ.2.2.2 t ht)).congr_deriv hf)

/-- Embedded trajectories inside the `j`-th affine slice: `t ↦ sliceEmbed j (η t)` is an integral
curve of `simplexSimplexAdaptedVF a α ε Φ Ψ Ω` (`a l l = 0`) if and only if `η` is an integral
curve of `fun y ↦ Ψ • simplexVF (α j) y`. -/
theorem isIntegralCurve_sliceEmbed_iff {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (hdiag : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε Φ Ψ Ω : ℝ) (j : Fin N) {J : Set ℝ} {η : ℝ → EuclideanSpace ℝ (Fin (n j))} :
    IsIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J (fun t ↦ sliceEmbed j (η t)) ↔
      IsIntegralCurve (fun y ↦ Ψ • simplexVF (α j) y) J η := by
  let T := sliceLinearCLM n j
  let P := subProjCLM n j
  let c₀ : HierSpace N n := sliceEmbed j 0
  have hT_eq : ∀ y : EuclideanSpace ℝ (Fin (n j)), sliceEmbed j y = c₀ + T y := by
    intro y
    ext idx
    rcases idx with l | ⟨l, i⟩
    · simp [c₀, T, sliceLinearCLM]
    · by_cases hlj : l = j
      · subst hlj
        simp [c₀, T, sliceLinearCLM]
      · simp [c₀, T, sliceLinearCLM, hlj]
  have hT_vf : ∀ y : EuclideanSpace ℝ (Fin (n j)),
      T (Ψ • simplexVF (α j) y) =
        simplexSimplexAdaptedVF a α ε Φ Ψ Ω (sliceEmbed j y) := by
    intro y
    rw [simplexSimplexAdaptedVF_sliceEmbed hdiag]
    ext idx
    rcases idx with l | ⟨l, i⟩
    · simp [T, sliceLinearCLM]
    · by_cases hlj : l = j
      · subst hlj
        simp [T, sliceLinearCLM]
      · simp [T, sliceLinearCLM, hlj]
  constructor
  · intro hγ
    refine ⟨hγ.1, hγ.2.1, hγ.2.2.1, fun t ht ↦ ?_⟩
    have hP_eq : ∀ r : ℝ, P (sliceEmbed j (η r)) = η r := by
      intro r; ext i; simp [P, subProjCLM]
    have hP_vf : P (simplexSimplexAdaptedVF a α ε Φ Ψ Ω (sliceEmbed j (η t))) =
        Ψ • simplexVF (α j) (η t) := by
      ext i
      change subProj (simplexSimplexAdaptedVF a α ε Φ Ψ Ω (sliceEmbed j (η t))) j i =
        (Ψ • simplexVF (α j) (η t)) i
      rw [simplexSimplexAdaptedVF_sliceEmbed hdiag]
      simp
    have hcomp := P.hasFDerivAt.comp_hasDerivAt t (hγ.2.2.2 t ht)
    exact (hcomp.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ (hP_eq r).symm)).congr_deriv hP_vf
  · intro hη
    refine ⟨hη.1, hη.2.1, hη.2.2.1, fun t ht ↦ ?_⟩
    have hcomp := (T.hasFDerivAt.comp_hasDerivAt t (hη.2.2.2 t ht)).const_add c₀
    exact (hcomp.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ hT_eq (η r))).congr_deriv (hT_vf (η t))

/-- Every integral curve of `simplexSimplexAdaptedVF a α ε Φ Ψ Ω` (`ε > 0`, `a l l = 0`) starting
in `affineSlice N n j` remains in `affineSlice N n j` for all `t ∈ J`, and equals
`sliceEmbed j (subProj (γ t) j)`. -/
theorem simplexSimplexAdaptedVF_mem_affineSlice {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (hdiag : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    {ε : ℝ} (hε : 0 < ε) (Φ Ψ Ω : ℝ) (j : Fin N)
    {J : Set ℝ} {γ : ℝ → HierSpace N n}
    (hγ : IsIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ)
    (h0 : γ 0 ∈ affineSlice N n j) :
    ∀ t ∈ J, γ t = sliceEmbed j (subProj (γ t) j) ∧ γ t ∈ affineSlice N n j := by
  rcases h0 with ⟨y₀, hy₀⟩
  have hsuper_eq : ∀ t ∈ J, superProj (γ t) = basisVec j := by
    have hsuper_ic := superProj_isIntegralCurve hγ
    have hconst : IsIntegralCurve (fun X ↦ Φ • simplexVF a X) univ (fun _ ↦ basisVec j) := by
      refine ⟨isOpen_univ, ordConnected_univ, mem_univ _, fun t _ ↦ ?_⟩
      simpa [simplexVF_basisVec hdiag j] using hasDerivAt_const t (basisVec j)
    have h0_eq : superProj (γ 0) = basisVec j := by
      rw [← hy₀, superProj_sliceEmbed]
    have hcont : ContDiff ℝ 1 (fun X : EuclideanSpace ℝ (Fin N) ↦ Φ • simplexVF a X) :=
      ContDiff.smul (contDiff_const (c := Φ)) (simplexVF_contDiff a)
    have heq := eqOn_inter_of_isIntegralCurve_of_contDiff hcont hsuper_ic hconst h0_eq
    intro t ht
    exact heq ⟨ht, mem_univ _⟩
  have hsub_zero : ∀ l ≠ j, ∀ i : Fin (n l), ∀ t ∈ J, γ t (Sum.inr ⟨l, i⟩) = 0 := by
    intro l hlj i t ht
    refine simplexSimplexAdaptedVF_sub_coord_zero hε Φ Ψ Ω hγ ?_ t ht
    rw [← hy₀, sliceEmbed_inr_of_ne hlj]
  intro t ht
  have heq : γ t = sliceEmbed j (subProj (γ t) j) := by
    ext idx
    rcases idx with l | ⟨l, i⟩
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v l) (hsuper_eq t ht)
      simpa [superProj_apply, basisVec_apply] using h1
    · by_cases hlj : l = j
      · subst hlj
        simp
      · rw [sliceEmbed_inr_of_ne hlj, hsub_zero l hlj i t ht]
  exact ⟨heq, subProj (γ t) j, heq.symm⟩

/-- For any `y₀ : EuclideanSpace ℝ (Fin (n j))`, maximal integral curves of
`simplexSimplexAdaptedVF a α ε Φ Ψ Ω` (`ε > 0`, `a l l = 0`) starting at `sliceEmbed j y₀`
equal `fun t ↦ sliceEmbed j (η t)` for the maximal integral curve `(J, η)` of
`fun y ↦ Ψ • simplexVF (α j) y` starting at `y₀`. -/
theorem sliceEmbed_isMaximalIntegralCurve_iff {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (hdiag : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    {ε : ℝ} (hε : 0 < ε) (Φ Ψ Ω : ℝ) (j : Fin N)
    {J : Set ℝ} {η : ℝ → EuclideanSpace ℝ (Fin (n j))} :
    IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J (fun t ↦ sliceEmbed j (η t)) ↔
      IsMaximalIntegralCurve (fun y ↦ Ψ • simplexVF (α j) y) J η := by
  constructor
  · intro hmax
    refine ⟨(isIntegralCurve_sliceEmbed_iff hdiag α ε Φ Ψ Ω j).mp hmax.1, fun J' η' hη' h0 ↦ ?_⟩
    have hγ' := (isIntegralCurve_sliceEmbed_iff hdiag α ε Φ Ψ Ω j).mpr hη'
    exact hmax.2 J' (fun t ↦ sliceEmbed j (η' t)) hγ' (by simp [h0])
  · intro hmax
    refine ⟨(isIntegralCurve_sliceEmbed_iff hdiag α ε Φ Ψ Ω j).mpr hmax.1, fun J' δ hδ h0 ↦ ?_⟩
    have hδ0_mem : δ 0 ∈ affineSlice N n j := ⟨η 0, h0.symm⟩
    have hslice := simplexSimplexAdaptedVF_mem_affineSlice hdiag α hε Φ Ψ Ω j hδ hδ0_mem
    have hδ_eq : ∀ t ∈ J', sliceEmbed j (subProj (δ t) j) = δ t := fun t ht ↦ (hslice t ht).1.symm
    have hsub_ic : IsIntegralCurve (fun y ↦ Ψ • simplexVF (α j) y) J'
        (fun t ↦ subProj (δ t) j) := by
      rw [← isIntegralCurve_sliceEmbed_iff hdiag α ε Φ Ψ Ω j]
      refine ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun t ht ↦ ?_⟩
      have hev : (fun r ↦ sliceEmbed j (subProj (δ r) j)) =ᶠ[𝓝 t] δ := by
        filter_upwards [hδ.1.mem_nhds ht] with r hr
        exact hδ_eq r hr
      have hd_eq : (fun r ↦ sliceEmbed j (subProj (δ r) j)) t = δ t := hδ_eq t ht
      have hdt := (hδ.2.2.2 t ht).congr_of_eventuallyEq hev
      rwa [← hd_eq] at hdt
    have hsub0 : subProj (δ 0) j = η 0 := by
      have := congrArg (fun x ↦ subProj x j) h0
      simpa using this
    exact hmax.2 J' (fun t ↦ subProj (δ t) j) hsub_ic hsub0

/-- Flow invariance of the affine slice `affineSlice N n j` (`\mathbb{A}^j`) under
`simplexSimplexAdaptedVF`. -/
theorem simplexSimplexAdaptedVF_affineSlice_invariant {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (hdiag : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    {ε : ℝ} (hε : 0 < ε) (Φ Ψ Ω : ℝ) (j : Fin N) :
    IsFlowInvariant (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) (affineSlice N n j) :=
  fun _ _ hmax h0 t ht ↦
    (simplexSimplexAdaptedVF_mem_affineSlice hdiag α hε Φ Ψ Ω j hmax.1 h0 t ht).2

end TimeRescalingAndProjection

section LowerLevelSubnetworks

/-- The `i`-th embedded equilibrium singleton `{sliceEmbed j (basisVec i)}` (`{ξ^j_i}`) in
`HierSpace N n`. -/
noncomputable def subEqSet {N : ℕ} {n : Fin N → ℕ} (j : Fin N) (i : Fin (n j)) :
    Set (HierSpace N n) :=
  {sliceEmbed j (basisVec i)}

/-- Definitional unfolding of `subEqSet`. -/
lemma subEqSet_def {N : ℕ} {n : Fin N → ℕ} (j : Fin N) (i : Fin (n j)) :
    subEqSet j i = ({sliceEmbed j (basisVec i)} : Set (HierSpace N n)) :=
  rfl

/-- Embedding `sliceEmbed j` is an isometry from `EuclideanSpace ℝ (Fin (n j))` into
`HierSpace N n`, preserving distances. -/
theorem dist_sliceEmbed {N : ℕ} {n : Fin N → ℕ} (j : Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (n j))) :
    dist (sliceEmbed j y₁) (sliceEmbed j y₂) = dist y₁ y₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖sliceEmbed j y₁ - sliceEmbed j y₂‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsplit : (∑ idx : HierIdx N n, ‖(sliceEmbed j y₁ - sliceEmbed j y₂) idx‖ ^ 2) =
        (∑ l : Fin N, ‖(sliceEmbed j y₁ - sliceEmbed j y₂) (Sum.inl l)‖ ^ 2) +
          ∑ p : Σ l : Fin N, Fin (n l), ‖(sliceEmbed j y₁ - sliceEmbed j y₂) (Sum.inr p)‖ ^ 2 :=
      Fintype.sum_sum_type _
    have hleft : (∑ l : Fin N, ‖(sliceEmbed j y₁ - sliceEmbed j y₂) (Sum.inl l)‖ ^ 2) = 0 := by
      simp
    have hright : (∑ p : Σ l : Fin N, Fin (n l),
        ‖(sliceEmbed j y₁ - sliceEmbed j y₂) (Sum.inr p)‖ ^ 2) =
        ∑ i : Fin (n j), ‖(y₁ - y₂) i‖ ^ 2 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [hlj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hsplit, hleft, zero_add, hright]
  have h1 : 0 ≤ ‖sliceEmbed j y₁ - sliceEmbed j y₂‖ := norm_nonneg _
  have h2 : 0 ≤ ‖y₁ - y₂‖ := norm_nonneg _
  rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2, hsq]

/-- Embedding `sliceEmbed j` maps trajectories into `affineSlice N n j` while preserving
`trajOmegaLimit` and `trajAlphaLimit` via `sliceEmbed j ''`. -/
theorem sliceEmbed_trajLimits {N : ℕ} {n : Fin N → ℕ} (j : Fin N) (J : Set ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin (n j))) :
    trajOmegaLimit J (fun t ↦ sliceEmbed j (η t)) = sliceEmbed j '' trajOmegaLimit J η ∧
      trajAlphaLimit J (fun t ↦ sliceEmbed j (η t)) = sliceEmbed j '' trajAlphaLimit J η := by
  classical
  have hIso : Isometry (sliceEmbed (N := N) (n := n) j) :=
    isometry_iff_dist_eq.mpr (dist_sliceEmbed j)
  have hClose : IsClosedEmbedding (sliceEmbed (N := N) (n := n) j) :=
    hIso.isClosedEmbedding
  have hLim : ∀ (F : Filter ℝ),
      omegaLimit F (fun t (_ : Unit) ↦ sliceEmbed j (η t)) {()} =
        sliceEmbed j '' omegaLimit F (fun t (_ : Unit) ↦ η t) {()} := by
    intro F
    ext z
    simp only [mem_omegaLimit_singleton_iff_mapClusterPt, mem_image]
    constructor
    · intro hz
      have hfreq : ∀ U ∈ 𝓝 z, ∃ᶠ t in F, sliceEmbed j (η t) ∈ U :=
        mapClusterPt_iff_frequently.mp hz
      have hz_range : z ∈ range (sliceEmbed (N := N) (n := n) j) := by
        by_contra hnot
        have hopen : IsOpen (range (sliceEmbed (N := N) (n := n) j))ᶜ :=
          hClose.isClosed_range.isOpen_compl
        obtain ⟨t, ht⟩ := (hfreq _ (hopen.mem_nhds hnot)).exists
        exact ht ⟨η t, rfl⟩
      rcases hz_range with ⟨y, rfl⟩
      refine ⟨y, ?_, rfl⟩
      rw [mapClusterPt_iff_frequently]
      intro V hV
      rw [Metric.mem_nhds_iff] at hV
      rcases hV with ⟨r, hr, hball⟩
      have hfreq' := hfreq (Metric.ball (sliceEmbed j y) r) (Metric.ball_mem_nhds _ hr)
      refine hfreq'.mono fun t ht ↦ hball ?_
      simpa [Metric.mem_ball, dist_sliceEmbed] using ht
    · rintro ⟨y, hy, rfl⟩
      rw [mapClusterPt_iff_frequently] at hy ⊢
      intro U hU
      have hV : sliceEmbed j ⁻¹' U ∈ 𝓝 y := hClose.continuous.continuousAt.preimage_mem_nhds hU
      exact hy (sliceEmbed j ⁻¹' U) hV
  constructor
  · by_cases hI : Ici (0 : ℝ) ⊆ J
    · rw [trajOmegaLimit_of_Ici_subset hI, trajOmegaLimit_of_Ici_subset hI]
      exact hLim atTop
    · rw [trajOmegaLimit_def, trajOmegaLimit_def]
      simp [hI]
  · by_cases hI : Iic (0 : ℝ) ⊆ J
    · rw [trajAlphaLimit_of_Iic_subset hI, trajAlphaLimit_of_Iic_subset hI]
      exact hLim atBot
    · rw [trajAlphaLimit_def, trajAlphaLimit_def]
      simp [hI]

/-- Every embedded equilibrium singleton `subEqSet j i` is flow-invariant under
`simplexSimplexAdaptedVF a α ε Φ Ψ Ω` whenever `a l l = 0` and `α j i i = 0`. -/
theorem simplexSimplexAdaptedVF_subEqSet_invariant {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {ε : ℝ} (hε : 0 < ε) (Φ Ψ Ω : ℝ) (j : Fin N) (i : Fin (n j)) (hα : α j i i = 0) :
    IsFlowInvariant (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) (subEqSet j i) := by
  intro J γ hmax h0 t ht
  rw [subEqSet_def, mem_singleton_iff] at h0 ⊢
  have heq_eq : IsEquilibrium (simplexSimplexAdaptedVF a α ε Φ Ψ Ω)
      (sliceEmbed j (basisVec i)) := by
    rw [isEquilibrium_iff, simplexSimplexAdaptedVF_sliceEmbed ha]
    ext idx
    rcases idx with l | ⟨l, k⟩
    · simp
    · by_cases hlj : l = j
      · subst hlj
        have hv : simplexVF (α l) (basisVec i) k = 0 := by
          rw [simplexVF_apply, norm_sq_basisVec, sub_self, zero_add]
          by_cases hki : k = i
          · subst hki
            have hsum : ∑ m : Fin (n l), α l m k * (basisVec k m) ^ 2 = 0 := by
              rw [Finset.sum_eq_single k]
              · simp [hα]
              · intro m _ hm; simp [hm]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            rw [hsum, mul_zero]
          · simp [hki]
        simp only [PiLp.zero_apply, dite_true, hv, mul_zero]
      · simp [hlj]
  have hconst := isMaximalIntegralCurve_const heq_eq
  have hcont := simplexSimplexAdaptedVF_contDiff a α hε Φ Ψ Ω (m := 1)
  exact eqOn_inter_of_isIntegralCurve_of_contDiff hcont hmax.1 hconst.1 (by simpa using h0)
    ⟨ht, mem_univ _⟩

/-- Embedded 2D heteroclinic connecting trajectory inside `affineSlice N n j` from
`sliceEmbed j (basisVec i)` to `sliceEmbed j (basisVec k)` under `simplexSimplexAdaptedVF`
(`Ψ > 0`, `0 < α j i k`, `α j k i < 0`). -/
theorem simplexSimplexAdaptedVF_sub_conn {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {ε Φ Ψ Ω : ℝ} (hε : 0 < ε) (hΨ : 0 < Ψ) (j : Fin N) {i k : Fin (n j)}
    (hik : i ≠ k) (hii : α j i i = 0) (hkk : α j k k = 0)
    (hpos : 0 < α j i k) (hneg : α j k i < 0) :
    HasHeteroclinicConn (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) (subEqSet j i) (subEqSet j k) ∧
      ∀ {δ : ℝ}, 0 < δ →
        HasExcitableConn (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) δ (subEqSet j i) (subEqSet j k) := by
  obtain ⟨η, hη_max, hη_bot, hη_top, _⟩ := simplexVF_twoDim_exists hik hii hkk hpos hneg
  let γ_sub : ℝ → EuclideanSpace ℝ (Fin (n j)) := fun t ↦ η (Ψ * t)
  have hsc := isMaximalIntegralCurve_smul_limits hη_max hΨ
  have hη_max' : IsMaximalIntegralCurve (fun y ↦ Ψ • simplexVF (α j) y) univ γ_sub := by
    simpa [γ_sub] using hsc.1
  have hγ_max : IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) univ
      (fun t ↦ sliceEmbed j (γ_sub t)) :=
    (sliceEmbed_isMaximalIntegralCurve_iff ha α hε Φ Ψ Ω j).mpr hη_max'
  have hbot : Tendsto (fun t ↦ η (Ψ * t)) atBot (𝓝 (basisVec i)) :=
    hη_bot.comp (Tendsto.const_mul_atBot hΨ tendsto_id)
  have htop : Tendsto (fun t ↦ η (Ψ * t)) atTop (𝓝 (basisVec k)) :=
    hη_top.comp (Tendsto.const_mul_atTop hΨ tendsto_id)
  have hcont_emb : Continuous (sliceEmbed (N := N) (n := n) j) :=
    (isometry_iff_dist_eq.mpr (dist_sliceEmbed j)).continuous
  have hγ_bot : Tendsto (fun t ↦ sliceEmbed j (γ_sub t)) atBot (𝓝 (sliceEmbed j (basisVec i))) :=
    hcont_emb.continuousAt.tendsto.comp hbot
  have hγ_top : Tendsto (fun t ↦ sliceEmbed j (γ_sub t)) atTop (𝓝 (sliceEmbed j (basisVec k))) :=
    hcont_emb.continuousAt.tendsto.comp htop
  constructor
  · refine ⟨univ, fun t ↦ sliceEmbed j (γ_sub t), hγ_max, ⟨sliceEmbed j (basisVec i), ?_⟩, ?_,
      ⟨sliceEmbed j (basisVec k), ?_⟩, ?_⟩
    · rw [trajAlphaLimit_of_Iic_subset (subset_univ _), mem_omegaLimit_singleton_iff_mapClusterPt]
      exact hγ_bot.mapClusterPt
    · rw [trajAlphaLimit_of_Iic_subset (subset_univ _)]
      intro z hz
      rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hz
      rw [subEqSet_def, mem_singleton_iff]
      by_contra hne
      obtain ⟨U, V, hUo, hVo, hzU, heV, hdisj⟩ := t2_separation hne
      have hfreq := (mapClusterPt_iff_frequently.mp hz) U (hUo.mem_nhds hzU)
      have hev := hγ_bot.eventually (hVo.mem_nhds heV)
      obtain ⟨t, htV, htU⟩ := (hev.and_frequently hfreq).exists
      exact hdisj.notMem_of_mem_left htU htV
    · rw [trajOmegaLimit_of_Ici_subset (subset_univ _), mem_omegaLimit_singleton_iff_mapClusterPt]
      exact hγ_top.mapClusterPt
    · rw [trajOmegaLimit_of_Ici_subset (subset_univ _)]
      intro z hz
      rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hz
      rw [subEqSet_def, mem_singleton_iff]
      by_contra hne
      obtain ⟨U, V, hUo, hVo, hzU, heV, hdisj⟩ := t2_separation hne
      have hfreq := (mapClusterPt_iff_frequently.mp hz) U (hUo.mem_nhds hzU)
      have hev := hγ_top.eventually (hVo.mem_nhds heV)
      obtain ⟨t, htV, htU⟩ := (hev.and_frequently hfreq).exists
      exact hdisj.notMem_of_mem_left htU htV
  · intro δ hδ
    have hev := Metric.tendsto_nhds.mp hγ_bot δ hδ
    rw [eventually_atBot] at hev
    obtain ⟨s, hs⟩ := hev
    have hvf_cont : ContDiff ℝ 1 (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) :=
      simplexSimplexAdaptedVF_contDiff a α hε Φ Ψ Ω
    have hmax' := isMaximalIntegralCurve_shift hvf_cont hγ_max (mem_univ s)
    have hshift : Tendsto (fun t ↦ s + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop s tendsto_id
    refine ⟨(fun t ↦ s + t) ⁻¹' univ, fun t ↦ sliceEmbed j (γ_sub (s + t)), hmax', ?_,
      ⟨sliceEmbed j (basisVec k), ?_⟩, ?_⟩
    · rw [subEqSet_def]
      simpa [Metric.mem_thickening_iff, dist_comm] using hs s le_rfl
    · rw [trajOmegaLimit_of_Ici_subset (by simp), mem_omegaLimit_singleton_iff_mapClusterPt]
      exact (hγ_top.comp hshift).mapClusterPt
    · rw [trajOmegaLimit_of_Ici_subset (by simp)]
      intro z hz
      rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hz
      rw [subEqSet_def, mem_singleton_iff]
      by_contra hne
      obtain ⟨U, V, hUo, hVo, hzU, heV, hdisj⟩ := t2_separation hne
      have hfreq := (mapClusterPt_iff_frequently.mp hz) U (hUo.mem_nhds hzU)
      have hev' := (hγ_top.comp hshift).eventually (hVo.mem_nhds heV)
      obtain ⟨t, htV, htU⟩ := (hev'.and_frequently hfreq).exists
      exact hdisj.notMem_of_mem_left htU htV

/-- Non-connection obstruction inside `affineSlice N n j` and the coordinate 2-plane
`{x^j_l = 0 | l ≠ i, k}`: if `α j i i = 0` and `α j i k < 0` (`Ψ > 0`), no forward trajectory of
`simplexSimplexAdaptedVF` starting in `affineSlice N n j` within `{x^j_l = 0 | l ≠ i, k}`
sufficiently near `ξ^j_i` can have `ω`-limit inside `{ξ^j_k}`. -/
theorem simplexSimplexAdaptedVF_no_sub_slice_conn_of_neg {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {ε Φ Ψ Ω : ℝ} (hε : 0 < ε) (hΨ : 0 < Ψ) (j : Fin N) {i k : Fin (n j)}
    (hik : i ≠ k) (hii : α j i i = 0) (hik_neg : α j i k < 0) :
    ∃ δ > 0, ∀ J γ, IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ →
      γ 0 ∈ affineSlice N n j →
      (∀ l, l ≠ i → l ≠ k → subProj (γ 0) j l = 0) →
      dist (γ 0) (sliceEmbed j (basisVec i)) < δ →
      ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ subEqSet j k) := by
  obtain ⟨δ, hδ, hno⟩ := simplexVF_no_twoDim_conn_of_neg (a := α j) hik hii hik_neg
  refine ⟨δ, hδ, fun J γ hmax hslice hplane hdist ⟨hne, hsub⟩ ↦ ?_⟩
  have hmem := simplexSimplexAdaptedVF_mem_affineSlice ha α hε Φ Ψ Ω j hmax.1 hslice
  let η : ℝ → EuclideanSpace ℝ (Fin (n j)) := fun t ↦ subProj (γ t) j
  have hγ_eq : ∀ t ∈ J, γ t = sliceEmbed j (η t) := fun t ht ↦ (hmem t ht).1
  have hη_ic : IsIntegralCurve (fun y ↦ Ψ • simplexVF (α j) y) J η := by
    rw [← isIntegralCurve_sliceEmbed_iff ha α ε Φ Ψ Ω j]
    refine ⟨hmax.1.1, hmax.1.2.1, hmax.1.2.2.1, fun t ht ↦ ?_⟩
    have hev : (fun r ↦ sliceEmbed j (η r)) =ᶠ[𝓝 t] γ := by
      filter_upwards [hmax.1.1.mem_nhds ht] with r hr
      exact (hγ_eq r hr).symm
    have hd_eq : (fun r ↦ sliceEmbed j (η r)) t = γ t := (hγ_eq t ht).symm
    have hdt := (hmax.1.2.2.2 t ht).congr_of_eventuallyEq hev
    rwa [← hd_eq] at hdt
  have hη_max : IsMaximalIntegralCurve (fun y ↦ Ψ • simplexVF (α j) y) J η := by
    refine ⟨hη_ic, fun J' η' hη' h0 t ht ↦ ?_⟩
    have hγ' := (isIntegralCurve_sliceEmbed_iff ha α ε Φ Ψ Ω j).mpr hη'
    have h0' : sliceEmbed j (η' 0) = γ 0 := by
      rw [h0, hγ_eq 0 hmax.1.2.2.1]
    exact hmax.2 J' (fun r ↦ sliceEmbed j (η' r)) hγ' h0' ht
  let J₀ : Set ℝ := (fun t ↦ Ψ⁻¹ * t) ⁻¹' J
  let η₀ : ℝ → EuclideanSpace ℝ (Fin (n j)) := fun t ↦ η (Ψ⁻¹ * t)
  have hη₀_max : IsMaximalIntegralCurve (simplexVF (α j)) J₀ η₀ := by
    refine ⟨isIntegralCurve_unscale hη_ic hΨ, fun J' δ' hδ' h0' t ht ↦ ?_⟩
    have hsc := isIntegralCurve_smul hδ' hΨ
    have hsub' := hη_max.2 _ _ hsc (by simpa [η₀] using h0')
    have hmem' : Ψ⁻¹ * t ∈ (fun u ↦ Ψ * u) ⁻¹' J' := by
      change Ψ * (Ψ⁻¹ * t) ∈ J'
      rwa [← mul_assoc, mul_inv_cancel₀ hΨ.ne', one_mul]
    exact hsub' hmem'
  have hdist_η : dist (η₀ 0) (basisVec i) < δ := by
    have h0 : η₀ 0 = subProj (γ 0) j := by simp [η₀, η]
    rw [h0, ← dist_sliceEmbed j, ← hγ_eq 0 hmax.1.2.2.1]
    exact hdist
  have hlim_eq : trajOmegaLimit J γ = sliceEmbed j '' trajOmegaLimit J₀ η₀ := by
    have hlim_γ : trajOmegaLimit J γ = trajOmegaLimit J (fun t ↦ sliceEmbed j (η t)) := by
      classical
      by_cases hI : Ici (0 : ℝ) ⊆ J
      · rw [trajOmegaLimit_of_Ici_subset hI, trajOmegaLimit_of_Ici_subset hI]
        ext z
        simp only [mem_omegaLimit_singleton_iff_mapClusterPt]
        have hev : ∀ᶠ t in atTop, sliceEmbed j (η t) = γ t := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact (hγ_eq t (hI ht)).symm
        exact ⟨fun hz ↦ mapClusterPt_congr_eq (Filter.EventuallyEq.symm hev) hz,
          fun hz ↦ mapClusterPt_congr_eq hev hz⟩
      · rw [trajOmegaLimit_def, trajOmegaLimit_def]; simp [hI]
    have hsc := isMaximalIntegralCurve_smul_limits hη₀_max hΨ
    have hη_eq : η = fun t ↦ η₀ (Ψ * t) := by
      ext t m
      simp only [η₀]
      rw [← mul_assoc, inv_mul_cancel₀ hΨ.ne', one_mul]
    have hJ_eq : J = (fun t ↦ Ψ * t) ⁻¹' J₀ := by
      ext t
      simp only [J₀, mem_preimage]
      rw [← mul_assoc, inv_mul_cancel₀ hΨ.ne', one_mul]
    rw [hlim_γ, (sliceEmbed_trajLimits j J η).1]
    have hlim₀ : trajOmegaLimit J η = trajOmegaLimit J₀ η₀ := by
      conv_lhs => rw [hJ_eq, hη_eq]
      exact hsc.2.1
    rw [hlim₀]
  have hη₀_ne : (trajOmegaLimit J₀ η₀).Nonempty := by
    rcases hne with ⟨z, hz⟩
    rw [hlim_eq] at hz
    rcases hz with ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  have hη₀_sub : trajOmegaLimit J₀ η₀ ⊆ {basisVec k} := by
    intro y hy
    have hz : sliceEmbed j y ∈ trajOmegaLimit J γ := by
      rw [hlim_eq]
      exact ⟨y, hy, rfl⟩
    have hmemk := hsub hz
    rw [subEqSet_def, mem_singleton_iff] at hmemk
    rw [mem_singleton_iff]
    exact isometry_iff_dist_eq.mpr (dist_sliceEmbed j) |>.injective hmemk
  exact hno J₀ η₀ hη₀_max (by simpa [η₀, η] using hplane) hdist_η ⟨hη₀_ne, hη₀_sub⟩

/-- The `j`-th heteroclinic subnetwork `subNetwork a α ε Φ Ψ Ω j ⊂ affineSlice N n j`, defined
as the union of the embedded equilibria `subEqSet j i` and all points in `affineSlice N n j`
lying on maximal trajectories whose `α`- and `ω`-limit sets lie in `{ξ^j_i | i : Fin (n j)}`. -/
noncomputable def subNetwork {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε Φ Ψ Ω : ℝ) (j : Fin N) : Set (HierSpace N n) :=
  {x ∈ affineSlice N n j |
    (∃ i : Fin (n j), x = sliceEmbed j (basisVec i)) ∨
    (∃ (J : Set ℝ) (γ : ℝ → HierSpace N n) (i k : Fin (n j)),
      IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ ∧
      γ 0 = x ∧
      (trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ subEqSet j i ∧
      (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ subEqSet j k)}

/-- Definitional unfolding of `subNetwork`. -/
lemma subNetwork_def {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε Φ Ψ Ω : ℝ) (j : Fin N) :
    subNetwork a α ε Φ Ψ Ω j =
      {x ∈ affineSlice N n j |
        (∃ i : Fin (n j), x = sliceEmbed j (basisVec i)) ∨
        (∃ (J : Set ℝ) (γ : ℝ → HierSpace N n) (i k : Fin (n j)),
          IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ ∧
          γ 0 = x ∧
          (trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ subEqSet j i ∧
          (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ subEqSet j k)} :=
  rfl

/-- Membership characterization for `subNetwork`. -/
@[simp]
theorem mem_subNetwork_iff {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {ε Φ Ψ Ω : ℝ} {j : Fin N} {x : HierSpace N n} :
    x ∈ subNetwork a α ε Φ Ψ Ω j ↔
      x ∈ affineSlice N n j ∧
        ((∃ i : Fin (n j), x = sliceEmbed j (basisVec i)) ∨
        (∃ (J : Set ℝ) (γ : ℝ → HierSpace N n) (i k : Fin (n j)),
          IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ ∧
          γ 0 = x ∧
          (trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ subEqSet j i ∧
          (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ subEqSet j k)) :=
  .rfl

/-- Every embedded equilibrium `sliceEmbed j (basisVec i)` belongs to `subNetwork`. -/
theorem sliceEmbed_basisVec_mem_subNetwork {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε Φ Ψ Ω : ℝ) (j : Fin N) (i : Fin (n j)) :
    sliceEmbed j (basisVec i) ∈ subNetwork a α ε Φ Ψ Ω j :=
  mem_subNetwork_iff.mpr ⟨⟨basisVec i, rfl⟩, Or.inl ⟨i, rfl⟩⟩

/-- Every `subEqSet j i` is a subset of `subNetwork a α ε Φ Ψ Ω j`. -/
theorem subEqSet_subset_subNetwork {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε Φ Ψ Ω : ℝ) (j : Fin N) (i : Fin (n j)) :
    subEqSet j i ⊆ subNetwork a α ε Φ Ψ Ω j := by
  intro x hx
  rw [subEqSet_def, mem_singleton_iff] at hx
  subst hx
  exact sliceEmbed_basisVec_mem_subNetwork a α ε Φ Ψ Ω j i

/-- Every `subNetwork a α ε Φ Ψ Ω j` is contained in the affine slice `affineSlice N n j`. -/
theorem subNetwork_subset_affineSlice {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε Φ Ψ Ω : ℝ) (j : Fin N) :
    subNetwork a α ε Φ Ψ Ω j ⊆ affineSlice N n j :=
  fun _ hx ↦ (mem_subNetwork_iff.mp hx).1

/-- `subNetwork a α ε Φ Ψ Ω j` is non-empty whenever `0 < n j`. -/
theorem subNetwork_nonempty {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε Φ Ψ Ω : ℝ) (j : Fin N) (hn : 0 < n j) :
    (subNetwork a α ε Φ Ψ Ω j).Nonempty :=
  ⟨sliceEmbed j (basisVec ⟨0, hn⟩), sliceEmbed_basisVec_mem_subNetwork a α ε Φ Ψ Ω j ⟨0, hn⟩⟩

/-- For distinct `j ≠ k`, the subnetworks `subNetwork ... j` and `subNetwork ... k` are
disjoint because `affineSlice N n j` and `affineSlice N n k` have disjoint superstructure
coordinates. -/
theorem subNetwork_pairwise_disjoint {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε Φ Ψ Ω : ℝ) :
    Pairwise (fun j k ↦ Disjoint (subNetwork a α ε Φ Ψ Ω j) (subNetwork a α ε Φ Ψ Ω k)) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro x hxj hxk
  rcases subNetwork_subset_affineSlice a α ε Φ Ψ Ω j hxj with ⟨yj, rfl⟩
  rcases subNetwork_subset_affineSlice a α ε Φ Ψ Ω k hxk with ⟨yk, heq⟩
  have hcomp := congrArg (fun v : HierSpace N n ↦ v (Sum.inl j)) heq
  simp [hjk] at hcomp

/-- Flow-invariance of `subNetwork a α ε Φ Ψ Ω j` under `simplexSimplexAdaptedVF` (`ε > 0`,
`a l l = 0`, `α j i i = 0`): equilibria remain constant, and shifting a maximal connecting curve
`γ(s + ·)` preserves its non-empty `α`- and `ω`-limit sets inside `subEqSet`. -/
theorem subNetwork_flowInvariant {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {ε : ℝ} (hε : 0 < ε) (Φ Ψ Ω : ℝ) (j : Fin N) (hα : ∀ i, α j i i = 0) :
    IsFlowInvariant (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) (subNetwork a α ε Φ Ψ Ω j) := by
  intro J γ hmax h0 s hs
  have hcont := simplexSimplexAdaptedVF_contDiff a α hε Φ Ψ Ω (m := 1)
  have h0' := mem_subNetwork_iff.mp h0
  have hslice : γ s ∈ affineSlice N n j :=
    simplexSimplexAdaptedVF_affineSlice_invariant ha α hε Φ Ψ Ω j J γ hmax h0'.1 s hs
  refine mem_subNetwork_iff.mpr ⟨hslice, ?_⟩
  rcases h0'.2 with ⟨i, hi⟩ | ⟨J₀, γ₀, i, k, hmax₀, h0₀, ha_ne, ha_sub, ho_ne, ho_sub⟩
  · left
    refine ⟨i, ?_⟩
    have hinv := simplexSimplexAdaptedVF_subEqSet_invariant ha hε Φ Ψ Ω j i (hα i) J γ hmax
      (by simp [subEqSet_def, hi]) s hs
    simpa [subEqSet_def] using hinv
  · right
    have huniq := maximalIntegralCurve_unique_of_contDiff hcont hmax hmax₀ h0₀.symm
    have hs₀ : s ∈ J₀ := huniq.1 ▸ hs
    let J' : Set ℝ := (fun t ↦ s + t) ⁻¹' J₀
    let γ' : ℝ → HierSpace N n := fun t ↦ γ₀ (s + t)
    have hmax' : IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J' γ' :=
      isMaximalIntegralCurve_shift hcont hmax₀ hs₀
    have h0' : γ' 0 = γ s := by
      simpa [γ'] using (huniq.2 hs).symm
    have hshift_top : Tendsto (fun t : ℝ ↦ s + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop s tendsto_id
    have hshift_top_inv : Tendsto (fun t : ℝ ↦ t - s) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) tendsto_id
    have hshift_bot : Tendsto (fun t : ℝ ↦ s + t) atBot atBot :=
      tendsto_atBot_add_const_left atBot s tendsto_id
    have hshift_bot_inv : Tendsto (fun t : ℝ ↦ t - s) atBot atBot := by
      simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-s) tendsto_id
    have hIci_sub : Ici (0 : ℝ) ⊆ J₀ := by
      by_contra hnot
      rw [trajOmegaLimit_def] at ho_ne
      classical
      simp [hnot] at ho_ne
    have hIic_sub : Iic (0 : ℝ) ⊆ J₀ := by
      by_contra hnot
      rw [trajAlphaLimit_def] at ha_ne
      classical
      simp [hnot] at ha_ne
    have hJ₀_eq : J₀ = univ := by
      ext t
      refine ⟨fun _ ↦ mem_univ t, fun _ ↦ ?_⟩
      rcases le_total 0 t with ht | ht
      · exact hIci_sub ht
      · exact hIic_sub ht
    have hIci' : Ici (0 : ℝ) ⊆ J' := by intro t _; simp [J', hJ₀_eq]
    have hIic' : Iic (0 : ℝ) ⊆ J' := by intro t _; simp [J', hJ₀_eq]
    have hom_eq : trajOmegaLimit J' γ' = trajOmegaLimit J₀ γ₀ := by
      rw [trajOmegaLimit_of_Ici_subset hIci', trajOmegaLimit_of_Ici_subset hIci_sub]
      ext z
      simp only [mem_omegaLimit_singleton_iff_mapClusterPt, γ']
      exact mapClusterPt_comp_of_tendsto_inv hshift_top hshift_top_inv (fun t ↦ by ring)
    have hal_eq : trajAlphaLimit J' γ' = trajAlphaLimit J₀ γ₀ := by
      rw [trajAlphaLimit_of_Iic_subset hIic', trajAlphaLimit_of_Iic_subset hIic_sub]
      ext z
      simp only [mem_omegaLimit_singleton_iff_mapClusterPt, γ']
      exact mapClusterPt_comp_of_tendsto_inv hshift_bot hshift_bot_inv (fun t ↦ by ring)
    refine ⟨J', γ', i, k, hmax', h0', ?_, ?_, ?_, ?_⟩
    · rwa [hal_eq]
    · rwa [hal_eq]
    · rwa [hom_eq]
    · rwa [hom_eq]

end LowerLevelSubnetworks

end Papers.arxiv_2603_06157
