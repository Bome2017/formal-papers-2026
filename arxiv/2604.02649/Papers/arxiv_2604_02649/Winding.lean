module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergi Burniol Clotet, Françoise Dal'Bo,
   Sergio Herrero Vila, "Bellis strong stable sets on infinite hyperbolic surfaces",
   arXiv:2604.02649, https://arxiv.org/abs/2604.02649. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02649.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement

import Papers.arxiv_2604_02649.NestedSequence

/-!
# Winding Around a Closed Geodesic and Winding-Time Bound

Formalizes Section 3 (`Winding around a closed geodesic`) of Burniol Clotet, Dal'Bo, and
Herrero Vila (`arXiv:2604.02649`) through Proposition 8; Proposition 9 is formalized in
`WindingBound`:

* The wound unit tangent vector $\mathrm{Wind}_\gamma(\tilde u) \in T^1\mathbb{H}^2$ (`wind`)
  and its left equivariance (`mul_wind`).
* The winding time $\tau_{\gamma, \tilde u} = B_{\tilde u(+\infty)}(\gamma^{-1}\tilde u(0),
  \tilde u(0))$ (`windingTime`), its conjugation invariance (`windingTime_conj`), and the
  horocyclic alignment $g_{\tau_{\gamma, \tilde u}}(\mathrm{Wind}_\gamma(\tilde u)) \in
  h_{\mathbb{R}}(\gamma \tilde u)$ (`geodesicFlow_windingTime_wind_mem_horocycleFlow`).
* Reflection across the imaginary axis (`conjJ`, `reflBoundary`) and conjugation reductions.
* The winding-time bound $|\tau_{\gamma, \tilde u}| \le \ell(\gamma)$
  (`abs_windingTime_le_translationLength`).

## Main declarations

* `Papers.arxiv_2604_02649.wind`, `Papers.arxiv_2604_02649.mul_wind`
* `Papers.arxiv_2604_02649.windingTime`, `Papers.arxiv_2604_02649.windingTime_conj`
* `Papers.arxiv_2604_02649.geodesicFlow_windingTime_wind_mem_horocycleFlow`
* `Papers.arxiv_2604_02649.abs_windingTime_le_translationLength`

## Source correspondence

* `STRONG_STABLE_SETS.tex` (`arXiv:2604.02649`, Section 3):
  - Winding vector (`STRONG_STABLE_SETS.tex:383-393`): `wind`, `basepoint_wind`,
    `forwardEndpoint_wind`, `mul_wind`.
  - Winding time (`STRONG_STABLE_SETS.tex:412-421`, ): `windingTime`,
    `windingTime_conj`, `geodesicFlow_windingTime_wind_mem_horocycleFlow`.
  - Bound on the winding time (`STRONG_STABLE_SETS.tex:423-456`, ):
    `abs_windingTime_le_translationLength`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_02649

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real
open Matrix.ProjectiveSpecialLinearGroup (mk_smul_infty_eq_coe_iff mk_smul_infty_eq_infty_iff
  mk_smul_zero_eq_coe_iff mk_smul_zero_eq_infty_iff upperRightHom upperRightHom_smul_coe
  upperRightHom_smul_infty)
open Matrix.SpecialLinearGroup (coe_dilation dilation dilation_add dilation_inv dilation_zero)
open TauCeti.UpperHalfPlane (IsHyperbolic attractingFixedPoint attractingFixedPoint_conj
  attractingFixedPoint_ne_repellingFixedPoint dilation_smul_coe dilation_smul_infty
  dist_smul_eq_translationLength_of_mem_axis eq_conj_dilation_translationLength
  exists_eq_dilation_of_smul_zero_of_smul_infty exists_eq_upperRightHom_mul_dilation
  geodesicLine geodesicLine_def geodesicLine_mul_dilation geodesicLine_one_apply
  geodesicLine_one_eq_dilation_smul_I geodesicLine_zero hyperbolicAxis hyperbolicAxis_smul_infty
  hyperbolicAxis_smul_zero isHyperbolic_conj mem_range_geodesicLine_iff
  mem_range_geodesicLine_iff_sideForm_eq_zero range_geodesicLine_hyperbolicAxis_conj
  repellingFixedPoint repellingFixedPoint_conj sideForm_eq_of_smul_infty_eq_infty
  sideForm_eq_of_smul_zero_eq_infty smul_geodesicLine smul_geodesicLine_hyperbolicAxis
  strictMono_re_geodesicLine translationLength translationLength_pos upperRightHom_smul)

/-! ### 1. Wound Tangent Vectors and Winding Time -/

/-- The wound unit tangent vector $\mathrm{Wind}_\gamma(\tilde u) \in T^1\mathbb{H}^2$, having
basepoint $\tilde u(0)$ and forward ideal endpoint $\gamma \bullet \tilde u(+\infty)$. -/
@[expose] def wind (γ u : PSL(2, ℝ)) : PSL(2, ℝ) :=
  unitTangentOf (basepoint u) (γ • forwardEndpoint u)

/-- Definitional unfolding of `wind`. -/
theorem wind_def (γ u : PSL(2, ℝ)) :
    wind γ u = unitTangentOf (basepoint u) (γ • forwardEndpoint u) := rfl

@[simp]
theorem basepoint_wind (γ u : PSL(2, ℝ)) : basepoint (wind γ u) = basepoint u :=
  basepoint_unitTangentOf (basepoint u) (γ • forwardEndpoint u)

@[simp]
theorem forwardEndpoint_wind (γ u : PSL(2, ℝ)) :
    forwardEndpoint (wind γ u) = γ • forwardEndpoint u :=
  forwardEndpoint_unitTangentOf (basepoint u) (γ • forwardEndpoint u)

/-- Left equivariance of `wind` under conjugation:
$g \cdot \mathrm{Wind}_\gamma(\tilde u) = \mathrm{Wind}_{g \gamma g^{-1}}(g \tilde u)$. -/
theorem mul_wind (g γ u : PSL(2, ℝ)) :
    g * wind γ u = wind (g * γ * g⁻¹) (g * u) := by
  rw [wind_def, mul_unitTangentOf, wind_def, basepoint_mul, forwardEndpoint_mul,
    mul_smul, mul_smul, inv_smul_smul]

/-- The winding time $\tau_{\gamma, \tilde u} := B_{\tilde u(+\infty)}(\gamma^{-1} \bullet
\tilde u(0), \tilde u(0)) \in \mathbb{R}$ associated to $\mathrm{Wind}_\gamma(\tilde u)$. -/
@[expose] def windingTime (γ u : PSL(2, ℝ)) : ℝ :=
  busemann (forwardEndpoint u) (γ⁻¹ • basepoint u) (basepoint u)

/-- Definitional unfolding of `windingTime`. -/
theorem windingTime_def (γ u : PSL(2, ℝ)) :
    windingTime γ u = busemann (forwardEndpoint u) (γ⁻¹ • basepoint u) (basepoint u) := rfl

/-- Invariance of `windingTime` under simultaneous left translation and conjugation:
$\tau_{g \gamma g^{-1}, g \tilde u} = \tau_{\gamma, \tilde u}$. -/
theorem windingTime_conj (g γ u : PSL(2, ℝ)) :
    windingTime (g * γ * g⁻¹) (g * u) = windingTime γ u := by
  rw [windingTime_def, windingTime_def, forwardEndpoint_mul, basepoint_mul]
  have hinv : (g * γ * g⁻¹)⁻¹ • (g • basepoint u) = g • (γ⁻¹ • basepoint u) := by
    simp only [mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
  rw [hinv, busemann_smul]

/-- Flowing $\mathrm{Wind}_\gamma(\tilde u)$ by the winding time $\tau_{\gamma, \tilde u}$ lands
on the horocyclic orbit of $\gamma \tilde u$:
$g_{\tau_{\gamma, \tilde u}}(\mathrm{Wind}_\gamma(\tilde u)) \in
h_{\mathbb{R}}(\gamma \tilde u)$. -/
theorem geodesicFlow_windingTime_wind_mem_horocycleFlow (γ u : PSL(2, ℝ)) :
    ∃ s : ℝ, geodesicFlow (windingTime γ u) (wind γ u) = horocycleFlow s (γ * u) := by
  set v := wind γ u
  set τ := windingTime γ u
  set w := (γ * u)⁻¹ * geodesicFlow τ v
  have hw_infty : w • (∞ : OnePoint ℝ) = ∞ := by
    dsimp [w]
    rw [mul_smul, ← forwardEndpoint_def, forwardEndpoint_geodesicFlow, forwardEndpoint_wind,
      mul_inv_rev, mul_smul, inv_smul_smul, forwardEndpoint_def, inv_smul_smul]
  obtain ⟨s, r, hsr⟩ := exists_eq_upperRightHom_mul_dilation hw_infty
  have hbuse : busemann (∞ : OnePoint ℝ) UpperHalfPlane.I (w • UpperHalfPlane.I) = 0 := by
    have h1 : (γ * u) • (∞ : OnePoint ℝ) = forwardEndpoint v := by
      rw [← forwardEndpoint_def, forwardEndpoint_mul, forwardEndpoint_wind]
    have h2 : (γ * u) • UpperHalfPlane.I = γ • basepoint u := by
      rw [← basepoint_eq_smul_I, basepoint_mul]
    have h3 : (γ * u) • (w • UpperHalfPlane.I) = geodesicLine v τ := by
      dsimp [w]
      rw [← mul_smul, mul_inv_cancel_left, ← basepoint_eq_smul_I, basepoint_geodesicFlow]
    rw [← busemann_smul (γ * u), h1, h2, h3,
      busemann_add (forwardEndpoint v) (γ • basepoint u) (geodesicLine v 0) (geodesicLine v τ),
      busemann_geodesicLine, sub_zero, geodesicLine_zero, ← basepoint_eq_smul_I, basepoint_wind,
      forwardEndpoint_wind]
    have h4 : busemann (γ • forwardEndpoint u) (γ • basepoint u) (basepoint u) = -τ := by
      conv_lhs => arg 3; rw [← smul_inv_smul γ (basepoint u)]
      rw [busemann_smul, busemann_swap]
      rfl
    linarith
  have hr : r = 0 := by
    rw [busemann_infty, UpperHalfPlane.I_im, Real.log_one, sub_zero] at hbuse
    have him : (w • UpperHalfPlane.I).im = Real.exp r := by
      rw [hsr, mul_smul, upperRightHom_smul, UpperHalfPlane.vadd_im,
        UpperHalfPlane.pslMk_smul, ← geodesicLine_one_eq_dilation_smul_I,
        geodesicLine_one_apply, UpperHalfPlane.mk_im]
    rw [him, Real.log_exp] at hbuse
    exact hbuse
  refine ⟨s, ?_⟩
  have hw_eq : w = upperRightHom s := by
    rw [hsr, hr, dilation_zero, QuotientGroup.mk_one, mul_one]
  calc
    geodesicFlow τ v = (γ * u) * w := by dsimp [w]; rw [mul_inv_cancel_left]
    _ = horocycleFlow s (γ * u) := by rw [hw_eq, horocycleFlow_def]

/-! ### 2. Conjugation, Reflection, and Vertical-Axis Reductions -/

/-- Translation length is invariant under conjugation in `PSL(2, ℝ)`. -/
theorem translationLength_conj (h : PSL(2, ℝ)) {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    translationLength (isHyperbolic_conj h hg) = translationLength hg := by
  set z := geodesicLine (hyperbolicAxis hg) 0
  have hz : z ∈ Set.range (geodesicLine (hyperbolicAxis hg)) := ⟨0, rfl⟩
  have hhz : h • z ∈ Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_conj h hg))) := by
    rw [range_geodesicLine_hyperbolicAxis_conj h hg]
    exact ⟨z, hz, rfl⟩
  calc
    translationLength (isHyperbolic_conj h hg)
        = dist ((h * g * h⁻¹) • (h • z)) (h • z) :=
          (dist_smul_eq_translationLength_of_mem_axis _ hhz).symm
    _ = dist (h • (g • z)) (h • z) := by rw [mul_smul, mul_smul, inv_smul_smul]
    _ = dist (g • z) z := (isometry_smul ℍ h).dist_eq _ _
    _ = translationLength hg := dist_smul_eq_translationLength_of_mem_axis hg hz

/-- Conjugating a hyperbolic element whose axis meets `u(ℝ≥0)` by `u⁻¹` gives a hyperbolic
element whose axis meets `tildeU0(ℝ≥0)`. -/
theorem exists_geodesicLine_tildeU0_mem_axis_conj {γ u : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    (hcross : ∃ t ≥ 0, geodesicLine u t ∈ Set.range (geodesicLine (hyperbolicAxis hγ))) :
    ∃ t ≥ 0, geodesicLine tildeU0 t ∈
      Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_conj u⁻¹ hγ))) := by
  obtain ⟨t, ht, hmem⟩ := hcross
  refine ⟨t, ht, ?_⟩
  rw [range_geodesicLine_hyperbolicAxis_conj u⁻¹ hγ, Set.mem_smul_set_iff_inv_smul_mem, inv_inv,
    smul_geodesicLine, tildeU0_def, mul_one]
  exact hmem

/-- When the axis of `γ` intersects `tildeU0(ℝ≥0)` and has an endpoint at `∞`, the axis is the
imaginary axis and `γ` is a dilation. -/
theorem exists_eq_dilation_of_endpoint_eq_infty {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    (hcross : ∃ t ≥ 0, geodesicLine tildeU0 t ∈ Set.range (geodesicLine (hyperbolicAxis hγ)))
    (hinf : repellingFixedPoint hγ = ∞ ∨ attractingFixedPoint hγ = ∞) :
    ∃ s : ℝ, γ = ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) ∧ translationLength hγ = |s| := by
  obtain ⟨t₀, _, hp⟩ := hcross
  have hfix0 : γ • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    rcases hinf with hr | ha
    · obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 fun h ↦
        attractingFixedPoint_ne_repellingFixedPoint hγ (h.trans hr.symm)
      have h0 : hyperbolicAxis hγ • ((0 : ℝ) : OnePoint ℝ) = ∞ :=
        (hyperbolicAxis_smul_zero hγ).trans hr
      have h1 : hyperbolicAxis hγ • (∞ : OnePoint ℝ) = (c : OnePoint ℝ) :=
        (hyperbolicAxis_smul_infty hγ).trans hc.symm
      have hp0 := (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp hp
      rw [sideForm_eq_of_smul_zero_eq_infty h0 h1, tildeU0_def, geodesicLine_one_apply,
        UpperHalfPlane.coe_mk, sub_eq_zero] at hp0
      subst hp0
      rw [hc]
      exact TauCeti.UpperHalfPlane.smul_attractingFixedPoint hγ
    · obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 fun h ↦
        attractingFixedPoint_ne_repellingFixedPoint hγ (ha.trans h.symm)
      have h0 : hyperbolicAxis hγ • ((0 : ℝ) : OnePoint ℝ) = (c : OnePoint ℝ) :=
        (hyperbolicAxis_smul_zero hγ).trans hc.symm
      have h1 : hyperbolicAxis hγ • (∞ : OnePoint ℝ) = ∞ :=
        (hyperbolicAxis_smul_infty hγ).trans ha
      have hp0 := (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp hp
      rw [sideForm_eq_of_smul_infty_eq_infty h0 h1, tildeU0_def, geodesicLine_one_apply,
        UpperHalfPlane.coe_mk, sub_eq_zero] at hp0
      subst hp0
      rw [hc]
      exact TauCeti.UpperHalfPlane.smul_repellingFixedPoint hγ
  have hfixi : γ • (∞ : OnePoint ℝ) = ∞ := by
    rcases hinf with hr | ha
    · rw [← hr]; exact TauCeti.UpperHalfPlane.smul_repellingFixedPoint hγ
    · rw [← ha]; exact TauCeti.UpperHalfPlane.smul_attractingFixedPoint hγ
  obtain ⟨s, hs⟩ := exists_eq_dilation_of_smul_zero_of_smul_infty hfix0 hfixi
  have hI_mem : UpperHalfPlane.I ∈ Set.range (geodesicLine (hyperbolicAxis hγ)) := by
    rw [mem_range_geodesicLine_iff_sideForm_eq_zero]
    have hp0 := (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp hp
    rcases hinf with hr | ha
    · obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 fun h ↦
        attractingFixedPoint_ne_repellingFixedPoint hγ (h.trans hr.symm)
      have h0 : hyperbolicAxis hγ • ((0 : ℝ) : OnePoint ℝ) = ∞ :=
        (hyperbolicAxis_smul_zero hγ).trans hr
      have h1 : hyperbolicAxis hγ • (∞ : OnePoint ℝ) = (c : OnePoint ℝ) :=
        (hyperbolicAxis_smul_infty hγ).trans hc.symm
      rw [sideForm_eq_of_smul_zero_eq_infty h0 h1] at hp0 ⊢
      rw [tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.coe_mk] at hp0
      simpa [UpperHalfPlane.coe_I] using hp0
    · obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 fun h ↦
        attractingFixedPoint_ne_repellingFixedPoint hγ (ha.trans h.symm)
      have h0 : hyperbolicAxis hγ • ((0 : ℝ) : OnePoint ℝ) = (c : OnePoint ℝ) :=
        (hyperbolicAxis_smul_zero hγ).trans hc.symm
      have h1 : hyperbolicAxis hγ • (∞ : OnePoint ℝ) = ∞ :=
        (hyperbolicAxis_smul_infty hγ).trans ha
      rw [sideForm_eq_of_smul_infty_eq_infty h0 h1] at hp0 ⊢
      rw [tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.coe_mk] at hp0
      simpa [UpperHalfPlane.coe_I] using hp0
  refine ⟨s, hs, ?_⟩
  rw [← dist_smul_eq_translationLength_of_mem_axis hγ hI_mem, hs, UpperHalfPlane.pslMk_smul,
    Matrix.SpecialLinearGroup.dist_dilation_smul_I]

private theorem abs_windingTime_le_of_eq_dilation {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    {s : ℝ} (hs : γ = ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))
    (hlen : translationLength hγ = |s|) :
    |windingTime γ tildeU0| ≤ translationLength hγ := by
  have hinv : γ⁻¹ = ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [hs, ← QuotientGroup.mk_inv, dilation_inv]
  have hw : windingTime γ tildeU0 = s := by
    rw [windingTime_def, forwardEndpoint_tildeU0, basepoint_tildeU0, hinv, busemann_infty,
      UpperHalfPlane.pslMk_smul, ← geodesicLine_one_eq_dilation_smul_I,
      geodesicLine_one_apply, UpperHalfPlane.I_im, UpperHalfPlane.mk_im,
      Real.log_one, Real.log_exp, zero_sub, neg_neg]
  rw [hw, hlen]

/-- Outer automorphism of `SL(2, ℝ)` given by conjugation by `diag(-1, 1)` (negating off-diagonal
entries). -/
private def conjJSL (A : SL(2, ℝ)) : SL(2, ℝ) :=
  ⟨Matrix.of ![![A 0 0, -A 0 1], ![-A 1 0, A 1 1]], by
    have h := A.det_coe
    rw [Matrix.det_fin_two] at h ⊢
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination h⟩

@[simp]
private theorem coe_conjJSL (A : SL(2, ℝ)) :
    (conjJSL A : Matrix (Fin 2) (Fin 2) ℝ) = !![A 0 0, -A 0 1; -A 1 0, A 1 1] :=
  rfl

private theorem conjJSL_apply_00 (A : SL(2, ℝ)) : (conjJSL A) 0 0 = A 0 0 := rfl
private theorem conjJSL_apply_01 (A : SL(2, ℝ)) : (conjJSL A) 0 1 = -A 0 1 := rfl
private theorem conjJSL_apply_10 (A : SL(2, ℝ)) : (conjJSL A) 1 0 = -A 1 0 := rfl
private theorem conjJSL_apply_11 (A : SL(2, ℝ)) : (conjJSL A) 1 1 = A 1 1 := rfl

private def conjJHomSL : SL(2, ℝ) →* SL(2, ℝ) where
  toFun := conjJSL
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring

/-- Automorphism of `PSL(2, ℝ)` induced by reflection $z \mapsto -\bar z$ across the imaginary
axis. -/
def conjJ : PSL(2, ℝ) →* PSL(2, ℝ) :=
  QuotientGroup.map (Subgroup.center SL(2, ℝ)) (Subgroup.center SL(2, ℝ)) conjJHomSL (by
    intro Z hZ
    rw [Subgroup.mem_comap]
    rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hZ ⊢
    rcases hZ with rfl | rfl
    · exact Or.inl (map_one conjJHomSL)
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [conjJHomSL])

private theorem conjJ_mk (A : SL(2, ℝ)) : conjJ (A : PSL(2, ℝ)) = (conjJSL A : PSL(2, ℝ)) := rfl

/-- Reflection `conjJ` is an involution on `PSL(2, ℝ)`. -/
theorem conjJ_conjJ (g : PSL(2, ℝ)) : conjJ (conjJ g) = g := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [conjJ_mk, conjJ_mk]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Reflection `conjJ` fixes every diagonal dilation matrix. -/
theorem conjJ_dilation (s : ℝ) :
    conjJ ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) = ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
  rw [conjJ_mk]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Reflection $z \mapsto -\bar z$ across the imaginary axis in `ℍ`. -/
private def reflH (z : ℍ) : ℍ :=
  UpperHalfPlane.mk ⟨-z.re, z.im⟩ z.im_pos

@[simp]
private theorem reflH_re (z : ℍ) : (reflH z).re = -z.re := rfl

@[simp]
private theorem reflH_im (z : ℍ) : (reflH z).im = z.im := rfl

@[simp]
private theorem reflH_I : reflH UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext_re_im <;> simp

private theorem dist_reflH (z w : ℍ) : dist (reflH z) (reflH w) = dist z w := by
  have hcosh : Real.cosh (dist (reflH z) (reflH w)) = Real.cosh (dist z w) := by
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
    simp only [reflH_re, reflH_im]
    ring_nf
  have h := Real.cosh_le_cosh.mp hcosh.le
  have h' := Real.cosh_le_cosh.mp hcosh.symm.le
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h h'
  exact le_antisymm h h'

private theorem conjJ_smul_reflH (g : PSL(2, ℝ)) (z : ℍ) :
    conjJ g • reflH z = reflH (g • z) := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [conjJ_mk, UpperHalfPlane.pslMk_smul, UpperHalfPlane.pslMk_smul]
  apply UpperHalfPlane.ext_re_im
  · rw [reflH_re, UpperHalfPlane.re, UpperHalfPlane.re,
      UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [conjJSL_apply_00, conjJSL_apply_01, conjJSL_apply_10, conjJSL_apply_11,
      reflH, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      Algebra.algebraMap_self, RingHom.id_apply, Complex.div_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.normSq_apply, Complex.add_im,
      Complex.mul_im, add_zero]
    ring
  · rw [reflH_im, UpperHalfPlane.im, UpperHalfPlane.im,
      UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [conjJSL_apply_00, conjJSL_apply_01, conjJSL_apply_10, conjJSL_apply_11,
      reflH, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      Algebra.algebraMap_self, RingHom.id_apply, Complex.div_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.normSq_apply,
      Complex.add_re, Complex.mul_re]
    ring

/-- Boundary reflection $\xi \mapsto -\xi$ on $\partial\mathbb{H}^2 = \mathbb{R} \cup \{\infty\}$.
-/
@[expose] def reflBoundary : OnePoint ℝ → OnePoint ℝ
  | ∞ => ∞
  | (x : ℝ) => ((-x : ℝ) : OnePoint ℝ)

/-- Boundary reflection fixes `∞`. -/
@[simp]
theorem reflBoundary_infty : reflBoundary ∞ = ∞ := rfl

/-- Boundary reflection negates finite real points. -/
@[simp]
theorem reflBoundary_coe (x : ℝ) :
    reflBoundary (x : OnePoint ℝ) = ((-x : ℝ) : OnePoint ℝ) :=
  rfl

private theorem conjJ_smul_reflBoundary (g : PSL(2, ℝ)) (ξ : OnePoint ℝ) :
    conjJ g • reflBoundary ξ = reflBoundary (g • ξ) := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [conjJ_mk]
  induction ξ using OnePoint.rec with
  | infty =>
    rw [reflBoundary_infty, OnePoint.pslMk_smul, OnePoint.pslMk_smul,
      OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, conjJSL_apply_00, conjJSL_apply_10]
    by_cases h0 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
    · simp [h0, reflBoundary_infty]
    · have h0' : -(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0 := neg_ne_zero.mpr h0
      simp [h0, h0', reflBoundary_coe, div_neg]
  | coe x =>
    rw [reflBoundary_coe, OnePoint.pslMk_smul, OnePoint.pslMk_smul,
      OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, conjJSL_apply_00, conjJSL_apply_01,
      conjJSL_apply_10, conjJSL_apply_11]
    by_cases h0 :
        (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0
    · have h0' :
          -(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * -x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by
        linear_combination h0
      simp [h0, reflBoundary_infty]
    · have h0' :
          -(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * -x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
        intro h
        apply h0
        linear_combination h
      simp only [h0, ↓reduceIte, h0', reflBoundary_coe, OnePoint.coe_eq_coe]
      field_simp
      ring

private theorem reflH_geodesicLine (g : PSL(2, ℝ)) (t : ℝ) :
    reflH (geodesicLine g t) = geodesicLine (conjJ g) t := by
  rw [geodesicLine_def, geodesicLine_def, ← conjJ_smul_reflH]
  congr 1
  apply UpperHalfPlane.ext_re_im <;> simp [reflH]

/-- `distOne` is invariant under the imaginary-axis reflection `conjJ`. -/
theorem distOne_conjJ (v w : PSL(2, ℝ)) : distOne (conjJ v) (conjJ w) = distOne v w := by
  rw [distOne_def, distOne_def, ← reflH_geodesicLine, ← reflH_geodesicLine,
    ← reflH_geodesicLine, ← reflH_geodesicLine, dist_reflH, dist_reflH]

/-- Compatibility of `wind · tildeU0` with `conjJ`. -/
theorem conjJ_wind_tildeU0 (γ : PSL(2, ℝ)) :
    conjJ (wind γ tildeU0) = wind (conjJ γ) tildeU0 := by
  apply TauCeti.UpperHalfPlane.eq_of_geodesicLine_zero_eq_of_smul_infty_eq
  · rw [geodesicLine_zero, ← reflH_I, conjJ_smul_reflH, ← basepoint_eq_smul_I, basepoint_wind,
      basepoint_tildeU0, reflH_I, ← basepoint_def, basepoint_wind, basepoint_tildeU0]
  · conv_lhs =>
      rw [← reflBoundary_infty, conjJ_smul_reflBoundary, ← forwardEndpoint_def,
        forwardEndpoint_wind, forwardEndpoint_tildeU0]
    conv_rhs =>
      rw [← forwardEndpoint_def, forwardEndpoint_wind, forwardEndpoint_tildeU0,
        ← reflBoundary_infty, conjJ_smul_reflBoundary]

/-- Invariance of `windingTime · tildeU0` under `conjJ`. -/
theorem windingTime_conjJ_tildeU0 (γ : PSL(2, ℝ)) :
    windingTime (conjJ γ) tildeU0 = windingTime γ tildeU0 := by
  rw [windingTime_def, windingTime_def, forwardEndpoint_tildeU0, basepoint_tildeU0,
    busemann_infty, busemann_infty, UpperHalfPlane.I_im, Real.log_one]
  congr 2
  have h1 : (conjJ γ)⁻¹ • UpperHalfPlane.I = reflH (γ⁻¹ • UpperHalfPlane.I) := by
    conv_lhs => rw [← reflH_I]
    rw [← map_inv, conjJ_smul_reflH]
  rw [h1, reflH_im]

private theorem conjJ_eq_conj_dilation {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ) :
    conjJ γ = conjJ (hyperbolicAxis hγ) *
      ((dilation (translationLength hγ) : SL(2, ℝ)) : PSL(2, ℝ)) *
      (conjJ (hyperbolicAxis hγ))⁻¹ := by
  rw [← conjJ_dilation, ← map_inv, ← map_mul, ← map_mul, ← eq_conj_dilation_translationLength hγ]

/-- `conjJ` preserves hyperbolicity. -/
theorem isHyperbolic_conjJ {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ) :
    IsHyperbolic (conjJ γ) := by
  rw [TauCeti.UpperHalfPlane.isHyperbolic_def]
  exact ⟨conjJ (hyperbolicAxis hγ), translationLength hγ, translationLength_pos hγ,
    conjJ_eq_conj_dilation hγ⟩

private theorem translationLength_conjJ_le {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ) :
    translationLength (isHyperbolic_conjJ hγ) ≤ translationLength hγ := by
  have h := TauCeti.UpperHalfPlane.translationLength_le_dist_smul (isHyperbolic_conjJ hγ)
    (conjJ (hyperbolicAxis hγ) • UpperHalfPlane.I)
  conv_rhs at h => arg 1; arg 1; rw [conjJ_eq_conj_dilation hγ]
  rw [Matrix.SpecialLinearGroup.dist_conj_dilation_smul_smul_I,
    abs_of_pos (translationLength_pos hγ)] at h
  exact h

/-- `conjJ` preserves translation length. -/
theorem translationLength_conjJ {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ) :
    translationLength (isHyperbolic_conjJ hγ) = translationLength hγ := by
  refine le_antisymm (translationLength_conjJ_le hγ) ?_
  have h := translationLength_conjJ_le (isHyperbolic_conjJ hγ)
  convert h using 1
  simp_rw [conjJ_conjJ]

/-- The repelling fixed point of `conjJ γ` is `reflBoundary (repellingFixedPoint hγ)`. -/
theorem repellingFixedPoint_conjJ {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ) :
    repellingFixedPoint (isHyperbolic_conjJ hγ) = reflBoundary (repellingFixedPoint hγ) := by
  have hzero : reflBoundary ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    simp [reflBoundary_coe]
  rw [TauCeti.UpperHalfPlane.repellingFixedPoint_eq_of_conj_dilation (translationLength_pos hγ)
    (conjJ_eq_conj_dilation hγ), ← hyperbolicAxis_smul_zero hγ]
  conv_lhs => rhs; rw [← hzero]
  rw [conjJ_smul_reflBoundary]

/-- The attracting fixed point of `conjJ γ` is `reflBoundary (attractingFixedPoint hγ)`. -/
theorem attractingFixedPoint_conjJ {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ) :
    attractingFixedPoint (isHyperbolic_conjJ hγ) = reflBoundary (attractingFixedPoint hγ) := by
  rw [TauCeti.UpperHalfPlane.attractingFixedPoint_eq_of_conj_dilation
    (translationLength_pos hγ) (conjJ_eq_conj_dilation hγ), ← hyperbolicAxis_smul_infty hγ]
  conv_lhs => rhs; rw [← reflBoundary_infty]
  rw [conjJ_smul_reflBoundary]

/-- If `tildeU0 t₀` lies on the axis of `γ`, then it also lies on the axis of `conjJ γ`. -/
theorem mem_range_axis_conjJ_tildeU0 {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ) {t₀ : ℝ}
    (hp : geodesicLine tildeU0 t₀ ∈ Set.range (geodesicLine (hyperbolicAxis hγ))) :
    geodesicLine tildeU0 t₀ ∈
      Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_conjJ hγ))) := by
  obtain ⟨s₀, hs₀⟩ := hp
  have hrefl : reflH (geodesicLine tildeU0 t₀) = geodesicLine tildeU0 t₀ := by
    apply UpperHalfPlane.ext_re_im <;> simp [tildeU0_def, geodesicLine_one_apply]
  have hzero : reflBoundary ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    simp [reflBoundary_coe]
  set g₁ := conjJ (hyperbolicAxis hγ)
  set g₂ := hyperbolicAxis (isHyperbolic_conjJ hγ)
  have h0 : (g₁⁻¹ * g₂) • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    rw [mul_smul, inv_smul_eq_iff, hyperbolicAxis_smul_zero (isHyperbolic_conjJ hγ),
      repellingFixedPoint_conjJ hγ, ← hyperbolicAxis_smul_zero hγ]
    dsimp [g₁]
    conv_rhs => rhs; rw [← hzero]
    rw [conjJ_smul_reflBoundary]
  have hi : (g₁⁻¹ * g₂) • (∞ : OnePoint ℝ) = ∞ := by
    rw [mul_smul, inv_smul_eq_iff, hyperbolicAxis_smul_infty (isHyperbolic_conjJ hγ),
      attractingFixedPoint_conjJ hγ, ← hyperbolicAxis_smul_infty hγ]
    dsimp [g₁]
    conv_rhs => rhs; rw [← reflBoundary_infty]
    rw [conjJ_smul_reflBoundary]
  obtain ⟨d, hd⟩ := exists_eq_dilation_of_smul_zero_of_smul_infty h0 hi
  have hg₂ : g₂ = g₁ * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [← hd, mul_inv_cancel_left]
  refine ⟨s₀ - d, ?_⟩
  rw [hg₂, geodesicLine_mul_dilation, add_sub_cancel, ← reflH_geodesicLine, hs₀, hrefl]

/-! ### 3. Coordinate Geometry of $\gamma^{-1}(i)$ and Proposition 8 (`bound_wind`) -/

/-- Explicit coordinates and semicircle location bounds for $\gamma^{-1}(i)$ when $\gamma^- = a < 0
< b = \gamma^+$ and $1 \le -ab$. -/
theorem inv_smul_I_bounds {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    {a b : ℝ} (ha_neg : a < 0) (hb_pos : 0 < b) (hab_ge : 1 ≤ -a * b)
    (ha : repellingFixedPoint hγ = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hγ = (b : OnePoint ℝ)) :
    let q := γ⁻¹ • UpperHalfPlane.I
    a < q.re ∧ q.re < 0 ∧ q.re < b ∧ q.im ^ 2 ≤ (q.re - a) * (b - q.re) := by
  intro q
  have hab : a < b := ha_neg.trans hb_pos
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  obtain ⟨ℓ, hℓ_eq⟩ : ∃ ℓ, ℓ = translationLength hγ := ⟨_, rfl⟩
  have hℓ : 0 < ℓ := hℓ_eq ▸ translationLength_pos hγ
  obtain ⟨r, hr_eq⟩ : ∃ r, r = Real.exp (-ℓ) := ⟨_, rfl⟩
  have hr_pos : 0 < r := hr_eq ▸ Real.exp_pos (-ℓ)
  have hr_lt_one : r < 1 := hr_eq ▸ Real.exp_lt_one_iff.mpr (neg_neg_of_pos hℓ)
  have hconj := eq_axisMatrix_conj_dilation hγ hab ha hb
  dsimp only at hconj
  set σ₀ : PSL(2, ℝ) := ((axisMatrix hab : SL(2, ℝ)) : PSL(2, ℝ))
  have hinv : γ⁻¹ = σ₀ * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * σ₀⁻¹ := by
    rw [hconj, ← hℓ_eq]
    simp only [mul_inv_rev, inv_inv, ← QuotientGroup.mk_inv, dilation_inv, mul_assoc]
  obtain ⟨s, hs_eq⟩ : ∃ s, s = Real.sqrt (b - a) := ⟨_, rfl⟩
  have hs_pos : 0 < s := hs_eq ▸ Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hs0 : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = b - a := hs_eq ▸ Real.sq_sqrt (sub_pos.mpr hab).le
  set M_inv : SL(2, ℝ) :=
    ⟨Matrix.of ![![1 / s, -a / s], ![-1 / s, b / s]], by
      simp only [Matrix.det_fin_two_of]
      field_simp [hs0]
      linarith⟩
  have hM_inv : (M_inv : Matrix (Fin 2) (Fin 2) ℝ) = !![1 / s, -a / s; -1 / s, b / s] := rfl
  have hσ_inv : σ₀⁻¹ = (M_inv : PSL(2, ℝ)) := by
    rw [inv_eq_iff_mul_eq_one]
    dsimp [σ₀]
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_one]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, coe_axisMatrix, hM_inv, Matrix.mul_apply,
        Fin.sum_univ_two, ← hs_eq] <;>
      field_simp [hs0] <;>
      first | linear_combination -hs_sq | ring
  set M_prod : SL(2, ℝ) := axisMatrix hab * dilation (-ℓ) * M_inv
  have hq_eq : q = M_prod • UpperHalfPlane.I := by
    dsimp [q, M_prod]
    rw [hinv, hσ_inv, mul_assoc, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_assoc,
      UpperHalfPlane.pslMk_smul]
  have h00 : M_prod 0 0 = (b * Real.exp (-(ℓ / 2)) - a * Real.exp (ℓ / 2)) / (b - a) := by
    simp [M_prod, Matrix.SpecialLinearGroup.coe_mul, coe_dilation, coe_axisMatrix, hM_inv,
      Matrix.mul_apply, Fin.sum_univ_two, ← hs_eq]
    field_simp [hs0, hba]
    rw [hs_sq]
    ring
  have h01 : M_prod 0 1 = a * b * (Real.exp (ℓ / 2) - Real.exp (-(ℓ / 2))) / (b - a) := by
    simp [M_prod, Matrix.SpecialLinearGroup.coe_mul, coe_dilation, coe_axisMatrix, hM_inv,
      Matrix.mul_apply, Fin.sum_univ_two, ← hs_eq]
    field_simp [hs0, hba]
    rw [hs_sq]
    ring
  have h10 : M_prod 1 0 = (Real.exp (-(ℓ / 2)) - Real.exp (ℓ / 2)) / (b - a) := by
    simp [M_prod, Matrix.SpecialLinearGroup.coe_mul, coe_dilation, coe_axisMatrix, hM_inv,
      Matrix.mul_apply, Fin.sum_univ_two, ← hs_eq]
    field_simp [hs0, hba]
    rw [hs_sq]
    ring
  have h11 : M_prod 1 1 = (b * Real.exp (ℓ / 2) - a * Real.exp (-(ℓ / 2))) / (b - a) := by
    simp [M_prod, Matrix.SpecialLinearGroup.coe_mul, coe_dilation, coe_axisMatrix, hM_inv,
      Matrix.mul_apply, Fin.sum_univ_two, ← hs_eq]
    field_simp [hs0, hba]
    rw [hs_sq]
    ring
  have he_prod : Real.exp (ℓ / 2) * Real.exp (-(ℓ / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he_sq : Real.exp (-(ℓ / 2)) ^ 2 = r := by
    rw [hr_eq, sq, ← Real.exp_add]
    ring_nf
  have hE2r : Real.exp (ℓ / 2) ^ 2 * r = 1 := by
    linear_combination (Real.exp (ℓ / 2) * Real.exp (-(ℓ / 2)) + 1) * he_prod -
      Real.exp (ℓ / 2) ^ 2 * he_sq
  obtain ⟨D, hD_eq⟩ : ∃ D, D = (b - a * r) ^ 2 + (1 - r) ^ 2 := ⟨_, rfl⟩
  have hD_pos : 0 < D := by
    rw [hD_eq]
    have : 0 < b - a * r := by nlinarith
    positivity
  have hden_eq :
      ((Real.exp (-(ℓ / 2)) - Real.exp (ℓ / 2)) / (b - a)) ^ 2 +
      ((b * Real.exp (ℓ / 2) - a * Real.exp (-(ℓ / 2))) / (b - a)) ^ 2 =
      Real.exp (ℓ / 2) ^ 2 * D / (b - a) ^ 2 := by
    rw [hD_eq]
    field_simp [hba]
    linear_combination (1 + a ^ 2) * he_sq +
      (2 * a * b + 2 - (1 + a ^ 2) * r) * hE2r - 2 * (a * b + 1) * he_prod
  have hden_rw :
      ((b * Real.exp (ℓ / 2) - a * Real.exp (-(ℓ / 2))) / (b - a)) *
        ((b * Real.exp (ℓ / 2) - a * Real.exp (-(ℓ / 2))) / (b - a)) +
      ((Real.exp (-(ℓ / 2)) - Real.exp (ℓ / 2)) / (b - a)) *
        ((Real.exp (-(ℓ / 2)) - Real.exp (ℓ / 2)) / (b - a)) =
      Real.exp (ℓ / 2) ^ 2 * D / (b - a) ^ 2 := by
    rw [← sq, ← sq, add_comm, hden_eq]
  have hq_re : q.re = (1 - r) * (a * (1 + b ^ 2) - b * r * (1 + a ^ 2)) / D := by
    rw [hq_eq, UpperHalfPlane.re, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [UpperHalfPlane.coe_I, mul_one, Algebra.algebraMap_self, RingHom.id_apply,
      Complex.div_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_self, zero_add, Complex.normSq_apply,
      Complex.add_im, Complex.mul_im, add_zero]
    rw [← add_div, h00, h01, h10, h11]
    have hnum_eq :
        (b * Real.exp (-(ℓ / 2)) - a * Real.exp (ℓ / 2)) / (b - a) *
          ((Real.exp (-(ℓ / 2)) - Real.exp (ℓ / 2)) / (b - a)) +
        a * b * (Real.exp (ℓ / 2) - Real.exp (-(ℓ / 2))) / (b - a) *
          ((b * Real.exp (ℓ / 2) - a * Real.exp (-(ℓ / 2))) / (b - a)) =
        Real.exp (ℓ / 2) ^ 2 * ((1 - r) * (a * (1 + b ^ 2) - b * r * (1 + a ^ 2))) /
          (b - a) ^ 2 := by
      field_simp [hba]
      linear_combination b * (1 + a ^ 2) * he_sq +
        ((a + b) * (1 + a * b) - b * (1 + a ^ 2) * r) * hE2r -
        (a + b) * (1 + a * b) * he_prod
    conv_lhs => arg 1; rw [add_comm]
    rw [hnum_eq, hden_rw, div_div_div_cancel_right₀ (pow_ne_zero 2 hba),
      mul_div_mul_left _ _ (pow_ne_zero 2 (Real.exp_ne_zero _))]
  have hq_im : q.im = r * (b - a) ^ 2 / D := by
    rw [hq_eq, UpperHalfPlane.im, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [UpperHalfPlane.coe_I, mul_one, Algebra.algebraMap_self, RingHom.id_apply,
      Complex.div_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.normSq_apply,
      Complex.add_re, Complex.mul_re, sub_self, zero_add]
    rw [← sub_div, h00, h01, h10, h11]
    have hnum_eq :
        (b * Real.exp (-(ℓ / 2)) - a * Real.exp (ℓ / 2)) / (b - a) *
          ((b * Real.exp (ℓ / 2) - a * Real.exp (-(ℓ / 2))) / (b - a)) -
        a * b * (Real.exp (ℓ / 2) - Real.exp (-(ℓ / 2))) / (b - a) *
          ((Real.exp (-(ℓ / 2)) - Real.exp (ℓ / 2)) / (b - a)) =
        Real.exp (ℓ / 2) ^ 2 * (r * (b - a) ^ 2) / (b - a) ^ 2 := by
      field_simp [hba]
      linear_combination (b - a) ^ 2 * he_prod - (b - a) ^ 2 * hE2r
    rw [hnum_eq, hden_rw, div_div_div_cancel_right₀ (pow_ne_zero 2 hba),
      mul_div_mul_left _ _ (pow_ne_zero 2 (Real.exp_ne_zero _))]
  have hsub_a : q.re - a = r * (b - a) * ((-a * b - 1) + r * (1 + a ^ 2)) / D := by
    rw [hq_re, hD_eq]; field_simp [hD_eq ▸ hD_pos.ne']; ring
  have hsub_b : b - q.re = (b - a) * ((1 + b ^ 2) + r * (-a * b - 1)) / D := by
    rw [hq_re, hD_eq]; field_simp [hD_eq ▸ hD_pos.ne']; ring
  have hδ : 0 ≤ -a * b - 1 := sub_nonneg.mpr hab_ge
  have ha_lt : a < q.re := by
    rw [← sub_pos, hsub_a]
    exact div_pos (mul_pos (mul_pos hr_pos (sub_pos.mpr hab)) (by positivity)) hD_pos
  have hlt_zero : q.re < 0 := by
    rw [hq_re]
    refine div_neg_of_neg_of_pos ?_ hD_pos
    have h1 : 0 < 1 - r := sub_pos.mpr hr_lt_one
    have h2 : a * (1 + b ^ 2) < 0 := mul_neg_of_neg_of_pos ha_neg (by positivity)
    have h3 : 0 < b * r * (1 + a ^ 2) := by positivity
    nlinarith
  refine ⟨ha_lt, hlt_zero, hlt_zero.trans hb_pos, ?_⟩
  rw [← sub_nonneg, hsub_a, hsub_b, hq_im]
  have hdiff :
      (r * (b - a) * ((-a * b - 1) + r * (1 + a ^ 2)) / D) *
        ((b - a) * ((1 + b ^ 2) + r * (-a * b - 1)) / D) -
      (r * (b - a) ^ 2 / D) ^ 2 =
      r * (b - a) ^ 2 *
        ((-a * b - 1) * ((1 + b ^ 2) + r ^ 2 * (1 + a ^ 2)) + 2 * r * (-a * b - 1) ^ 2) /
        D ^ 2 := by
    field_simp [hD_pos.ne']; ring
  rw [hdiff]
  exact div_nonneg (by positivity) (sq_nonneg D)

/-- Lower bound $-\ell(\gamma) \le \tau_{\gamma, \tilde u}$ when $\gamma^- < 0 < \gamma^+$. -/
private theorem neg_translationLength_le_windingTime_tildeU0_of_neg_lt_pos
    {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    {a b : ℝ} (ha_neg : a < 0) (hb_pos : 0 < b) (hab_ge : 1 ≤ -a * b)
    (ha : repellingFixedPoint hγ = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hγ = (b : OnePoint ℝ)) :
    -translationLength hγ ≤ windingTime γ tildeU0 := by
  have hab : a < b := ha_neg.trans hb_pos
  set q := γ⁻¹ • UpperHalfPlane.I
  obtain ⟨ha_lt, _, hlt_b, hq_le⟩ := inv_smul_I_bounds hγ ha_neg hb_pos hab_ge ha hb
  have hy0_sq_pos : 0 < (q.re - a) * (b - q.re) :=
    mul_pos (sub_pos.mpr ha_lt) (sub_pos.mpr hlt_b)
  set y₀ := Real.sqrt ((q.re - a) * (b - q.re))
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr hy0_sq_pos
  have hy₀_sq : y₀ ^ 2 = (q.re - a) * (b - q.re) := Real.sq_sqrt hy0_sq_pos.le
  let p₀ : ℍ := UpperHalfPlane.mk ⟨q.re, y₀⟩ hy₀_pos
  have hp₀_mem : p₀ ∈ Set.range (geodesicLine (hyperbolicAxis hγ)) :=
    (mem_range_axis_iff_im_sq_eq hγ hab ha hb p₀).mpr hy₀_sq
  have hq_im_le : q.im ≤ p₀.im := by
    have hsq : q.im ^ 2 ≤ p₀.im ^ 2 := by simpa [p₀, hy₀_sq] using hq_le
    nlinarith [q.im_pos, p₀.im_pos]
  have hbuse1 : busemann (∞ : OnePoint ℝ) q p₀ = dist q p₀ := by
    have hq_vert : q = geodesicLine (upperRightHom q.re) (Real.log q.im) := by
      apply UpperHalfPlane.ext_re_im
      · simp [geodesicLine_def, upperRightHom_smul]
      · simp [geodesicLine_def, upperRightHom_smul, Real.exp_log q.im_pos]
    have hp₀_vert : p₀ = geodesicLine (upperRightHom q.re) (Real.log p₀.im) := by
      apply UpperHalfPlane.ext_re_im
      · simp [geodesicLine_def, upperRightHom_smul, p₀]
      · simp [geodesicLine_def, upperRightHom_smul, p₀, Real.exp_log hy₀_pos]
    rw [busemann_infty, hq_vert, hp₀_vert, TauCeti.UpperHalfPlane.dist_geodesicLine,
      ← hq_vert, ← hp₀_vert, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log q.im_pos hq_im_le)),
      neg_sub]
  have hbuse2 : -translationLength hγ ≤ busemann (∞ : OnePoint ℝ) p₀ (γ • p₀) := by
    have h := (abs_le.mp (abs_busemann_le_dist (∞ : OnePoint ℝ) p₀ (γ • p₀))).1
    rw [dist_comm, dist_smul_eq_translationLength_of_mem_axis hγ hp₀_mem] at h
    exact h
  have hbuse3 : -dist q p₀ ≤ busemann (∞ : OnePoint ℝ) (γ • p₀) UpperHalfPlane.I := by
    have h := (abs_le.mp (abs_busemann_le_dist (∞ : OnePoint ℝ) (γ • p₀) UpperHalfPlane.I)).1
    have hd : dist (γ • p₀) UpperHalfPlane.I = dist q p₀ := by
      rw [← (isometry_smul ℍ γ⁻¹).dist_eq, inv_smul_smul, dist_comm]
    rwa [hd] at h
  rw [windingTime_def, forwardEndpoint_tildeU0, basepoint_tildeU0,
    busemann_add (∞ : OnePoint ℝ) q p₀ UpperHalfPlane.I,
    busemann_add (∞ : OnePoint ℝ) p₀ (γ • p₀) UpperHalfPlane.I]
  linarith

/-- Upper bound $\tau_{\gamma, \tilde u} \le \ell(\gamma)$ (first half of Proposition 8). -/
private theorem windingTime_le_translationLength {γ u : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    (hcross : ∃ t ≥ 0, geodesicLine u t ∈ Set.range (geodesicLine (hyperbolicAxis hγ))) :
    windingTime γ u ≤ translationLength hγ := by
  obtain ⟨t₀, ht₀, hp⟩ := hcross
  set p := geodesicLine u t₀
  have h1 : busemann (forwardEndpoint u) (γ⁻¹ • basepoint u) (γ⁻¹ • p) ≤ t₀ := by
    refine ((le_abs_self _).trans (abs_busemann_le_dist _ _ _)).trans_eq ?_
    rw [(isometry_smul ℍ γ⁻¹).dist_eq, basepoint_def,
      TauCeti.UpperHalfPlane.dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg ht₀]
  have h2 : busemann (forwardEndpoint u) (γ⁻¹ • p) p ≤ translationLength hγ := by
    refine ((le_abs_self _).trans (abs_busemann_le_dist _ _ _)).trans_eq ?_
    rw [← (isometry_smul ℍ γ).dist_eq, smul_inv_smul, dist_comm,
      dist_smul_eq_translationLength_of_mem_axis hγ hp]
  have h3 : busemann (forwardEndpoint u) p (basepoint u) = -t₀ := by
    rw [basepoint_def, busemann_geodesicLine, zero_sub]
  rw [windingTime_def,
    busemann_add (forwardEndpoint u) (γ⁻¹ • basepoint u) (γ⁻¹ • p) (basepoint u),
    busemann_add (forwardEndpoint u) (γ⁻¹ • p) p (basepoint u)]
  linarith

/-- **Bound on the winding time** (`arXiv:2604.02649`, Proposition 8 ):
if $\gamma$ is hyperbolic and $\tilde u(\mathbb{R}^+)$ meets $(\gamma^-, \gamma^+)$, then
$|\tau_{\gamma, \tilde u}| \le \ell(\gamma)$. -/
theorem abs_windingTime_le_translationLength {γ u : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    (hcross : ∃ t ≥ 0, geodesicLine u t ∈ Set.range (geodesicLine (hyperbolicAxis hγ))) :
    |windingTime γ u| ≤ translationLength hγ := by
  rw [abs_le]
  refine ⟨?_, windingTime_le_translationLength hγ hcross⟩
  -- Reduce to `u = tildeU0` via conjugation by `u⁻¹`
  have hconj_wt : windingTime γ u = windingTime (u⁻¹ * γ * u⁻¹⁻¹) tildeU0 := by
    rw [← windingTime_conj u⁻¹ γ u, inv_mul_cancel, tildeU0_def]
  set γ' := u⁻¹ * γ * u⁻¹⁻¹
  have hγ' : IsHyperbolic γ' := isHyperbolic_conj u⁻¹ hγ
  have hlen' : translationLength hγ' = translationLength hγ := translationLength_conj u⁻¹ hγ
  have hcross' : ∃ t ≥ 0, geodesicLine tildeU0 t ∈
      Set.range (geodesicLine (hyperbolicAxis hγ')) :=
    exists_geodesicLine_tildeU0_mem_axis_conj hγ hcross
  rw [hconj_wt, ← hlen']
  by_cases hinf : repellingFixedPoint hγ' = ∞ ∨ attractingFixedPoint hγ' = ∞
  · obtain ⟨s, hs, hlen_s⟩ := exists_eq_dilation_of_endpoint_eq_infty hγ' hcross' hinf
    exact (abs_le.mp (abs_windingTime_le_of_eq_dilation hγ' hs hlen_s)).1
  · push Not at hinf
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hinf.1
    obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 hinf.2
    obtain ⟨t₀, ht₀, hp⟩ := hcross'
    have hne : a ≠ b := fun hab_eq ↦ attractingFixedPoint_ne_repellingFixedPoint hγ'
      (hb.symm.trans (hab_eq ▸ ha))
    rcases lt_or_gt_of_ne hne with hab | hba
    · have him_sq :=
        (mem_range_axis_iff_im_sq_eq hγ' hab ha.symm hb.symm (geodesicLine tildeU0 t₀)).mp hp
      rw [tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
        zero_sub] at him_sq
      have hexp_ge : 1 ≤ Real.exp t₀ ^ 2 := one_le_pow₀ (Real.one_le_exp ht₀)
      have hab_ge : 1 ≤ -a * b := by linarith
      have ha_neg : a < 0 := by nlinarith
      have hb_pos : 0 < b := by nlinarith
      exact neg_translationLength_le_windingTime_tildeU0_of_neg_lt_pos hγ' ha_neg hb_pos hab_ge
        ha.symm hb.symm
    · -- Reflection `conjJ` swaps `b < 0 < a` to `-a < 0 < -b`
      set γ'' := conjJ γ'
      have hγ'' : IsHyperbolic γ'' := isHyperbolic_conjJ hγ'
      have ha'' : repellingFixedPoint hγ'' = ((-a : ℝ) : OnePoint ℝ) := by
        rw [repellingFixedPoint_conjJ hγ', ← ha, reflBoundary_coe]
      have hb'' : attractingFixedPoint hγ'' = ((-b : ℝ) : OnePoint ℝ) := by
        rw [attractingFixedPoint_conjJ hγ', ← hb, reflBoundary_coe]
      have hp'' : geodesicLine tildeU0 t₀ ∈ Set.range (geodesicLine (hyperbolicAxis hγ'')) :=
        mem_range_axis_conjJ_tildeU0 hγ' hp
      have him_sq :=
        (mem_range_axis_iff_im_sq_eq hγ'' (by linarith) ha'' hb''
          (geodesicLine tildeU0 t₀)).mp hp''
      rw [tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
        zero_sub] at him_sq
      have hexp_ge : 1 ≤ Real.exp t₀ ^ 2 := one_le_pow₀ (Real.one_le_exp ht₀)
      have hab_ge : 1 ≤ -(-a) * (-b) := by linarith
      have ha''_neg : -a < 0 := by nlinarith
      have hb''_pos : 0 < -b := by nlinarith
      rw [← translationLength_conjJ hγ', ← windingTime_conjJ_tildeU0 γ']
      exact neg_translationLength_le_windingTime_tildeU0_of_neg_lt_pos hγ'' ha''_neg hb''_pos
        hab_ge ha'' hb''

end Papers.arxiv_2604_02649
