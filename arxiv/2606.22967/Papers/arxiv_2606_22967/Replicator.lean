module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Elena Magnanini, "Spatial
   Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation",
   arXiv:2606.22967v1, https://arxiv.org/abs/2606.22967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22967.Defs
public import PaperLib.Analysis.Coagulation.Riccati
public import PaperLib.Analysis.Coagulation.Replicator

/-!
# Mercer Spatial Kernels, Replicator Dynamics, and Sharp Gelation Bounds

This module formalizes the second half of Section 3 (`main.tex` lines 532--677) and the proof of
Theorem 3.8 (`main.tex` lines 1205--1279) of Ivan Kryven and Elena Magnanini, *Spatial Coagulation
Systems with Mercer Kernels: Replicator Dynamics and Gelation* (`arXiv:2606.22967v1`), stated
directly on classical spatial Smoluchowski trajectories `PreGelationSystem S`:

1. **Trajectory bridge**: connects sitewise and global second moments $m_2(x, t)$ and $M_2(t)$ of
   any `PreGelationSystem S` on $[0, t_{\mathrm{gel}})$ (`Coagulation.preGelInterval`) to the local
   second-moment ODE, Riccati ODE, simplex membership of $p_t$, and blow-up at $t_{\mathrm{gel}}$.
2. **Definition 3.6 & Geometric Remark 3.7**:
   equivalences between `Coagulation.IsMercerKernel`, Hilbert feature-map factorizations
   $G(x, y) = \langle \Phi(x), \Phi(y) \rangle_{\mathcal{H}}$, positive semidefiniteness, the
   Aronszajn feature map, $\alpha(t) = \lVert \mu_t \rVert_{\mathcal{H}}^2$, and
   $\alpha_{\max} = \sup_x \lVert \Phi(x) \rVert_{\mathcal{H}}^2 = \sup_x G(x, x) < \infty$.
3. **Theorem 3.8**: rescaled-time bijection
   $\tau(t) = \int_0^t M_2(s)\,ds : [0, t_{\mathrm{gel}}) \to [0, \infty)$ with $\tau(t) \to \infty$
   as $t \uparrow t_{\mathrm{gel}}$, physical- and rescaled-time replicator ODEs, variance
   dissipation $\frac{d}{d\tau}\alpha(\tau) = 2\mathrm{Var}_{p_\tau}(G p_\tau) \ge 0$, monotonicity
   of $\alpha$, linear bounds on $M_2(t)^{-1}$, sharp Mercer bounds,
   and comparison with $(\sup G \cdot M_2(0))^{-1}$ and $(\inf G \cdot M_2(0))^{-1}$.
4. **Corollary 3.9**: stationary profile characterization
   $p_0(x)((G p_0)(x) - \alpha(0)) = 0 \iff p_t \equiv p_0$, exact gelation time
   $t_{\mathrm{gel}} = (\alpha(0) M_2(0))^{-1}$ for $\alpha(0) > 0$, non-gelation for
   $\alpha(0) = 0$, and constant-row-sum characterization for uniform $p_0$ on finite $\mathcal{S}$.

## Main declarations

* `Papers.arxiv_2606_22967.PreGelationSystem.m2Fun`,
  `Papers.arxiv_2606_22967.PreGelationSystem.M2Fun`,
  `Papers.arxiv_2606_22967.PreGelationSystem.tauTime`,
  `Papers.arxiv_2606_22967.PreGelationSystem.invTauTime`,
  `Papers.arxiv_2606_22967.PreGelationSystem.rescaledProfile`,
  `Papers.arxiv_2606_22967.PreGelationSystem.rescaledRate`.
* `Papers.arxiv_2606_22967.PreGelationSystem.isMercerKernel_iff_exists_feature`,
  `Papers.arxiv_2606_22967.mercerKernel_kolmogorov_aronszajn`,
  `Papers.arxiv_2606_22967.PreGelationSystem.effectiveRate_eq_norm_barycenter_sq`,
  `Papers.arxiv_2606_22967.mercerAlphaMax_barycenter_identities`.
* `Papers.arxiv_2606_22967.PreGelationSystem.tauTime_bijOn_and_tendsto`,
  `Papers.arxiv_2606_22967.PreGelationSystem.hasDerivWithinAt_normSecondMoment`,
  `Papers.arxiv_2606_22967.PreGelationSystem.hasDerivWithinAt_rescaledProfile`,
  `Papers.arxiv_2606_22967.PreGelationSystem.hasDerivWithinAt_rescaledRate_variance`,
  `Papers.arxiv_2606_22967.PreGelationSystem.replicator_mercer_gelation`,
  `Papers.arxiv_2606_22967.PreGelationSystem.mercer_bounds_improve_general_bounds`.
* `Papers.arxiv_2606_22967.PreGelationSystem.isStationaryProfile_iff_const`,
  `Papers.arxiv_2606_22967.PreGelationSystem.fixed_point_gelation`,
  `Papers.arxiv_2606_22967.PreGelationSystem.no_gelation_of_effectiveRate_zero`,
  `Papers.arxiv_2606_22967.PreGelationSystem.uniform_fixed_point_iff_constant_row_sum`,
  `Papers.arxiv_2606_22967.uniform_stationary_rescaled_stochastic`.

## Source correspondence

* `\label{def:mercer}`, `\label{eq:mercer}` (`main.tex:544-557`):
  `PreGelationSystem.isMercerKernel_iff_exists_feature`, `mercerKernel_kolmogorov_aronszajn`.
* Geometric barycenter Remark 3.7 (`main.tex:558-571`, `622-640`, `681-693`):
  `PreGelationSystem.effectiveRate_eq_norm_barycenter_sq`, `mercerAlphaMax_barycenter_identities`.
* `\label{eq:tau-def}`, `\label{eq:alpha-max}` (`main.tex:573-621`, `673-676`, `1205-1279`):
  `PreGelationSystem.tauTime`, `PreGelationSystem.invTauTime`, `PreGelationSystem.rescaledProfile`,
  `PreGelationSystem.rescaledRate`, `PreGelationSystem.tauTime_bijOn_and_tendsto`,
  `PreGelationSystem.hasDerivWithinAt_normSecondMoment`,
  `PreGelationSystem.hasDerivWithinAt_rescaledProfile`,
  `replicator_variance_eq_second_moment_sub_sq`,
  `PreGelationSystem.hasDerivWithinAt_rescaledRate_variance`,
  `PreGelationSystem.effectiveRate_monotoneOn`, `PreGelationSystem.inv_globalMoment_two_bounds`,
  `PreGelationSystem.replicator_mercer_gelation`,
  `PreGelationSystem.mercer_bounds_improve_general_bounds`.
* `\label{cor:fixed-point-gelation}` (`main.tex:652-664`, `1278`):
  `PreGelationSystem.isStationaryProfile_iff_const`,
  `PreGelationSystem.no_gelation_of_effectiveRate_zero`,
  `PreGelationSystem.fixed_point_gelation`,
  `PreGelationSystem.uniform_fixed_point_iff_constant_row_sum`,
  `uniform_stationary_rescaled_stochastic`.

## Formalization Notes

* Corollary 3.9 (`\label{cor:fixed-point-gelation}`, `main.tex:660-663`): the displayed constant
  row-sum condition $\sum_y G(x, y) = \sum_y G(x', y)$ is exact for stationarity of uniform $p_0$,
  while row-stochasticity ($\sum_y G(x, y) = 1$) holds after rescaling by $c^{-1}$ (`Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2606_22967

open Coagulation Filter Function MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Section 3.1: Pre-Gelation Trajectory Bridge to the Replicator System -/

section PreGelationBridge

variable {S : Type*}

/-- Sitewise second-moment trajectory $m_2(x, t)$ of a `PreGelationSystem`, ordered as $(t, x)$. -/
noncomputable def PreGelationSystem.m2Fun (sys : PreGelationSystem S) : ℝ → S → ℝ :=
  fun t x ↦ localMoment sys.lam 2 x t

/-- Unfolding lemma for `PreGelationSystem.m2Fun`. -/
theorem PreGelationSystem.m2Fun_def (sys : PreGelationSystem S) :
    sys.m2Fun = fun t x ↦ localMoment sys.lam 2 x t := rfl

@[simp]
theorem PreGelationSystem.m2Fun_apply (sys : PreGelationSystem S) (t : ℝ) (x : S) :
    sys.m2Fun t x = localMoment sys.lam 2 x t := rfl

/-- Global second-moment trajectory $M_2(t)$ of a `PreGelationSystem`. -/
noncomputable def PreGelationSystem.M2Fun (sys : PreGelationSystem S) : ℝ → ℝ :=
  globalMoment sys.lam 2

/-- Unfolding lemma for `PreGelationSystem.M2Fun`. -/
theorem PreGelationSystem.M2Fun_def (sys : PreGelationSystem S) :
    sys.M2Fun = globalMoment sys.lam 2 := rfl

@[simp]
theorem PreGelationSystem.M2Fun_apply (sys : PreGelationSystem S) (t : ℝ) :
    sys.M2Fun t = globalMoment sys.lam 2 t := rfl

@[simp]
theorem PreGelationSystem.normProfile_eq_normSecondMoment (sys : PreGelationSystem S) (t : ℝ) :
    normProfile sys.m2Fun sys.M2Fun t = normSecondMoment sys.lam t := rfl

@[simp]
theorem PreGelationSystem.alphaPayoff_eq_effectiveRate (sys : PreGelationSystem S) (t : ℝ) :
    alphaPayoff sys.G sys.m2Fun sys.M2Fun t = effectiveRate sys.G sys.lam t := rfl

/-- Unapplied equality between `alphaPayoff` on `sys` and `effectiveRate`. -/
theorem PreGelationSystem.alphaPayoff_eq_effectiveRate_fun (sys : PreGelationSystem S) :
    alphaPayoff sys.G sys.m2Fun sys.M2Fun = effectiveRate sys.G sys.lam := rfl

private lemma PreGelationSystem.exists_Ico_of_mem_preGelInterval (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ t ∈ Ico 0 T₁ ∧ ENNReal.ofReal T₁ < gelationTime sys.lam := by
  have ht0 : 0 ≤ t := ht.1
  obtain ⟨T₀, htT₀, hfin⟩ := (lt_gelationTime_iff ht0).1 ht.2
  have hT₀_pos : 0 < T₀ := ht0.trans_lt htT₀
  refine ⟨(t + T₀) / 2, by linarith, ⟨ht0, by linarith⟩, ?_⟩
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT₀_pos).2 (by linarith))
    (ofReal_le_gelationTime hT₀_pos hfin)

/-- Cluster densities $\lambda_t(i, x)$ are nonnegative throughout $[0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.lam_nonneg_of_mem_preGelInterval (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) (i : ℕ+) (x : S) :
    0 ≤ sys.lam t i x := by
  obtain ⟨T₁, hT₁_pos, htIco, hT₁_lt⟩ := sys.exists_Ico_of_mem_preGelInterval ht
  exact (sys.hsol T₁ hT₁_pos hT₁_lt).1 t htIco i x

/-- The extended global second moment $M_2(t)$ is finite at every $t \in [0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.globalMomentENN_two_lt_top (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    globalMomentENN sys.lam 2 t < ⊤ := by
  obtain ⟨T₁, hT₁_pos, htIco, hT₁_lt⟩ := sys.exists_Ico_of_mem_preGelInterval ht
  exact (sys.hA2 T₁ hT₁_pos hT₁_lt).1.1 t htIco

/-- Sitewise second moments $m_2(x, t)$ are nonnegative throughout $[0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.m2Fun_nonneg (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) (x : S) :
    0 ≤ sys.m2Fun t x :=
  localMoment_nonneg fun i ↦ sys.lam_nonneg_of_mem_preGelInterval ht i x

/-- Sitewise second moments sum to the global second moment $M_2(t)$ on $[0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.M2Fun_hasSum (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    HasSum (sys.m2Fun t) (sys.M2Fun t) := by
  have hsum := ((globalMomentENN_lt_top_iff (sys.lam_nonneg_of_mem_preGelInterval ht)).1
    (sys.globalMomentENN_two_lt_top ht)).2
  simpa [PreGelationSystem.m2Fun_def, PreGelationSystem.M2Fun_def, globalMoment_def] using
    hsum.hasSum

/-- Local second-moment ODE $\frac{d}{dt} m_2(x, t) = m_2(x, t) (G m_2(\cdot, t))(x)$ on
$[0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.m2Fun_hasDerivWithinAt (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) (x : S) :
    HasDerivWithinAt (fun s ↦ sys.m2Fun s x)
      (sys.m2Fun t x * kernelMulVec sys.G (sys.m2Fun t) x)
      (preGelInterval (gelationTime sys.lam)) t :=
  hasDerivWithinAt_preGelInterval_of_Ico ht fun T₁ htT₁ hT₁ ↦ by
    have hT₁_pos : 0 < T₁ := ht.1.trans_lt htT₁
    exact hasDerivWithinAt_localMoment_two (sys.hsol T₁ hT₁_pos hT₁) sys.hG sys.hM1_init_fin
      (sys.hA1 T₁ hT₁_pos hT₁) (sys.hA2 T₁ hT₁_pos hT₁).1 (sys.hA2 T₁ hT₁_pos hT₁).2 x
      ⟨ht.1, htT₁⟩

/-- Global second-moment Riccati ODE $\frac{d}{dt} M_2(t) = \alpha(t) M_2(t)^2$ on
$[0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.M2Fun_hasDerivWithinAt (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    HasDerivWithinAt sys.M2Fun (alphaPayoff sys.G sys.m2Fun sys.M2Fun t * sys.M2Fun t ^ 2)
      (preGelInterval (gelationTime sys.lam)) t :=
  hasDerivWithinAt_preGelInterval_of_Ico ht fun T₁ htT₁ hT₁ ↦ by
    have hT₁_pos : 0 < T₁ := ht.1.trans_lt htT₁
    rw [PreGelationSystem.alphaPayoff_eq_effectiveRate, PreGelationSystem.M2Fun_def]
    exact hasDerivWithinAt_globalMoment_two_eq_effectiveRate (sys.hsol T₁ hT₁_pos hT₁) sys.hG
      sys.hM1_init_fin (sys.hA1 T₁ hT₁_pos hT₁) (sys.hA2 T₁ hT₁_pos hT₁).1
      (sys.hA2 T₁ hT₁_pos hT₁).2 sys.hM2_init_pos ⟨ht.1, htT₁⟩

/-- Continuity of $M_2(t)$ on $[0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.M2Fun_continuousOn (sys : PreGelationSystem S) :
    ContinuousOn sys.M2Fun (preGelInterval (gelationTime sys.lam)) :=
  continuousOn_of_hasDerivWithinAt fun _ ht ↦ sys.M2Fun_hasDerivWithinAt ht

/-- Monotonicity of $M_2(t)$ on $[0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.M2Fun_monotoneOn (sys : PreGelationSystem S) :
    MonotoneOn sys.M2Fun (preGelInterval (gelationTime sys.lam)) :=
  monotoneOn_of_hasDerivWithinAt_preGel (fun _ ht ↦ sys.M2Fun_hasDerivWithinAt ht) fun _ ht ↦
    mul_nonneg (alphaPayoff_nonneg (M2 := sys.M2Fun) sys.hG.1 (sys.m2Fun_nonneg ht)) (sq_nonneg _)

/-- Strict positivity $M_2(t) > 0$ at every pre-gelation time $t \in [0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.M2Fun_pos (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) : 0 < sys.M2Fun t :=
  sys.hM2_init_pos.trans_le (sys.M2Fun_monotoneOn (zero_mem_preGelInterval sys.hgel_pos) ht ht.1)

/-- Normalized second moment $p_t(x) = m_2(x, t) / M_2(t)$ is a probability profile on
$\mathcal{S}$ at every $t \in [0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.isProbProfile_normSecondMoment (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    IsProbProfile (normSecondMoment sys.lam t) :=
  isProbProfile_normProfile (sys.m2Fun_nonneg ht) (sys.M2Fun_hasSum ht) (sys.M2Fun_pos ht)

end PreGelationBridge

/-! ### Section 3.2: Definition 3.6 (Mercer Kernels) and Geometric Barycenter Remark 3.7 -/

section MercerAndBarycenter

universe u

/-- For any `PreGelationSystem S`, `IsMercerKernel sys.G` holds iff there exist a real Hilbert
space $\mathcal{H}$ and a feature map $\Phi : S \to \mathcal{H}$ (with norm bound automatic from
$G \le B$) such that $G(x, y) = \langle \Phi(x), \Phi(y) \rangle_{\mathcal{H}}$ for all
$x, y \in S$. -/
theorem PreGelationSystem.isMercerKernel_iff_exists_feature {S : Type u}
    (sys : PreGelationSystem S) :
    IsMercerKernel sys.G ↔
      (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (Φ : S → H), ∀ x y, sys.G x y = ⟪Φ x, Φ y⟫_ℝ) := by
  refine ⟨fun ⟨H, hN, hI, hC, Φ, _, _, hrep⟩ ↦ ⟨H, hN, hI, hC, Φ, hrep⟩, ?_⟩
  rintro ⟨H, _, _, _, Φ, hrep⟩
  refine IsMercerKernel.of_hilbert Φ (Real.sqrt sys.B) (fun x ↦ Real.le_sqrt_of_sq_le ?_) hrep
  rw [← real_inner_self_eq_norm_sq, ← hrep x x]
  exact sys.hG.le x x

/-- Kolmogorov--Aronszajn characterization and reproducing-kernel feature map: `IsMercerKernel G`
is equivalent to symmetry, uniform boundedness, and positive semidefiniteness, with canonical
Aronszajn feature map $\Phi(x) = G(\cdot, x)$ satisfying $\lVert \Phi(x) \rVert^2 = G(x, x)$. -/
theorem mercerKernel_kolmogorov_aronszajn {S : Type u} (G : S → S → ℝ) :
    (IsMercerKernel G ↔
      (∀ x y, G x y = G y x) ∧ (∃ M : ℝ, ∀ x y, |G x y| ≤ M) ∧ IsPosSemidefKernel G) ∧
    (IsMercerKernel G ↔
      (∀ x y, G x y = G y x) ∧ (∃ M : ℝ, ∀ x y, |G x y| ≤ M) ∧
        ∀ (n : ℕ), 1 ≤ n → ∀ (x : Fin n → S) (c : Fin n → ℝ),
          0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * G (x i) (x j)) ∧
    (∀ hG : Matrix.PosSemidef G,
      (∀ x y : S, aronszajnFeature hG x y = G x y) ∧
      (∀ x y : S, ⟪aronszajnFeature hG x, aronszajnFeature hG y⟫_ℝ = G y x) ∧
      (∀ x : S, ‖aronszajnFeature hG x‖ ^ 2 = G x x)) :=
  ⟨isMercerKernel_iff_symm_bdd_posSemidef G, isMercerKernel_iff_finite_sum G,
    fun hG ↦ ⟨aronszajnFeature_apply hG,
      fun x y ↦ by rw [inner_aronszajnFeature_fun, aronszajnFeature_apply],
      norm_sq_aronszajnFeature hG⟩⟩

/-- Geometric barycenter representation of $\alpha(t)$: for any Hilbert feature map
$G(x, y) = \langle \Phi(x), \Phi(y) \rangle_{\mathcal{H}}$ and $t \in [0, t_{\mathrm{gel}})$,
$\mu_t = \sum_x p_t(x) \Phi(x)$ is summable, $(G p_t)(x) = \langle \Phi(x), \mu_t \rangle$, and
$\alpha(t) = \lVert \mu_t \rVert_{\mathcal{H}}^2$. -/
theorem PreGelationSystem.effectiveRate_eq_norm_barycenter_sq {S : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (sys : PreGelationSystem S) {Φ : S → H} (hrep : ∀ x y, sys.G x y = ⟪Φ x, Φ y⟫_ℝ)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    Summable (fun x : S ↦ normSecondMoment sys.lam t x • Φ x) ∧
      (∀ x : S, kernelMulVec sys.G (normSecondMoment sys.lam t) x =
        ⟪Φ x, barycenter Φ (normSecondMoment sys.lam t)⟫_ℝ) ∧
      effectiveRate sys.G sys.lam t = ‖barycenter Φ (normSecondMoment sys.lam t)‖ ^ 2 := by
  have hΦ : ∀ x, ‖Φ x‖ ≤ Real.sqrt sys.B := fun x ↦ Real.le_sqrt_of_sq_le <| by
    rw [← real_inner_self_eq_norm_sq, ← hrep x x]; exact sys.hG.le x x
  have hp := sys.isProbProfile_normSecondMoment ht
  exact ⟨barycenter_summable hΦ hp.summable_abs,
    kernelMulVec_eq_inner_barycenter hΦ hrep hp.summable_abs,
    kernelQuadForm_eq_norm_barycenter_sq hΦ hrep hp.summable_abs⟩

/-- Geometric barycenter and diagonal characterization of $\alpha_{\max}$:
$\alpha_{\max} = (\sup_{q \in \Delta(\mathcal{S})} \lVert \mu(q) \rVert_{\mathcal{H}})^2 =
\sup_x \lVert \Phi(x) \rVert_{\mathcal{H}}^2 = \sup_x G(x, x)$. -/
theorem mercerAlphaMax_barycenter_identities {S : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : S → S → ℝ} {Φ : S → H} {C : ℝ}
    (hΦ : ∀ x, ‖Φ x‖ ≤ C) (hrep : ∀ x y, G x y = ⟪Φ x, Φ y⟫_ℝ) :
    mercerAlphaMax G =
        (sSup {r : ℝ | ∃ q : S → ℝ, IsProbProfile q ∧ r = ‖barycenter Φ q‖}) ^ 2 ∧
      mercerAlphaMax G = ⨆ x : S, ‖Φ x‖ ^ 2 ∧
      mercerAlphaMax G = ⨆ x : S, G x x := by
  have hGm : IsMercerKernel G := IsMercerKernel.of_hilbert Φ C hΦ hrep
  have hnorm_sq := mercerAlphaMax_eq_iSup_norm_sq hΦ hrep
  refine ⟨?_, hnorm_sq, mercerAlphaMax_eq_iSup_diag hGm⟩
  set A : Set ℝ := {r : ℝ | ∃ q : S → ℝ, IsProbProfile q ∧ r = ‖barycenter Φ q‖}
  by_cases hE : IsEmpty S
  · have hA : A = ∅ := by
      ext r
      simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun _ hq _ ↦ absurd hq.nonempty (not_nonempty_iff.2 hE)
    rw [hnorm_sq, Real.iSup_of_isEmpty, hA, Real.sSup_empty, sq, zero_mul]
  · have : Nonempty S := not_isEmpty_iff.1 hE
    obtain ⟨x₀⟩ := ‹Nonempty S›
    have hA_ne : A.Nonempty := by
      classical
      exact ⟨‖barycenter Φ (Pi.single x₀ 1)‖, Pi.single x₀ 1, isProbProfile_single x₀, rfl⟩
    have hA_bdd : BddAbove A := ⟨max C 0, fun _ ⟨q, hq, hr⟩ ↦ hr ▸ norm_barycenter_le hΦ hq⟩
    have hA_nn : 0 ≤ sSup A := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
    refine le_antisymm ?_ ?_
    · rw [mercerAlphaMax_def]
      refine Real.sSup_le (fun _ ⟨q, hq, hr⟩ ↦ ?_) (sq_nonneg _)
      rw [hr, kernelQuadForm_eq_norm_barycenter_sq hΦ hrep hq.summable_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_csSup hA_bdd ⟨q, hq, rfl⟩) 2
    · have hle_sqrt : sSup A ≤ Real.sqrt (mercerAlphaMax G) := csSup_le hA_ne fun _ ⟨q, hq, hr⟩ ↦ by
        rw [hr]
        refine Real.le_sqrt_of_sq_le ?_
        rw [← kernelQuadForm_eq_norm_barycenter_sq hΦ hrep hq.summable_abs]
        refine le_csSup ⟨max C 0 ^ 2, fun _ ⟨q', hq', hr'⟩ ↦ ?_⟩ ⟨q, hq, rfl⟩
        rw [hr', kernelQuadForm_eq_norm_barycenter_sq hΦ hrep hq'.summable_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_barycenter_le hΦ hq') 2
      calc (sSup A) ^ 2 ≤ (Real.sqrt (mercerAlphaMax G)) ^ 2 :=
            pow_le_pow_left₀ hA_nn hle_sqrt 2
        _ = mercerAlphaMax G := Real.sq_sqrt (mercerAlphaMax_nonneg hGm)

end MercerAndBarycenter

/-! ### Section 3.3: Theorem 3.8 (Time Rescaling, Replicator Dynamics, and Mercer Bounds) -/

section ReplicatorMercerTheorem

variable {S : Type*}

/-- Rescaled time variable $\tau(t) = \int_0^t M_2(s)\,ds$. -/
noncomputable def PreGelationSystem.tauTime (sys : PreGelationSystem S) (t : ℝ) : ℝ :=
  tauRescale sys.M2Fun t

/-- Unfolding lemma for `PreGelationSystem.tauTime`. -/
theorem PreGelationSystem.tauTime_def (sys : PreGelationSystem S) (t : ℝ) :
    sys.tauTime t = ∫ s in (0 : ℝ)..t, globalMoment sys.lam 2 s := rfl

@[simp]
theorem PreGelationSystem.tauTime_zero (sys : PreGelationSystem S) : sys.tauTime 0 = 0 :=
  tauRescale_zero sys.M2Fun

/-- Inverse time-rescaling map $t(\tau)$ from $[0, \infty)$ onto $[0, t_{\mathrm{gel}})$. -/
noncomputable def PreGelationSystem.invTauTime (sys : PreGelationSystem S) (τ : ℝ) : ℝ :=
  invTauRescale sys.M2Fun (gelationTime sys.lam) τ

/-- Unfolding lemma for `PreGelationSystem.invTauTime`. -/
theorem PreGelationSystem.invTauTime_def (sys : PreGelationSystem S) (τ : ℝ) :
    sys.invTauTime τ = invTauRescale sys.M2Fun (gelationTime sys.lam) τ := rfl

/-- Rescaled normalized second-moment profile $p_\tau(x) = p_{t(\tau)}(x)$ for $\tau \ge 0$. -/
noncomputable def PreGelationSystem.rescaledProfile (sys : PreGelationSystem S)
    (τ : ℝ) (x : S) : ℝ :=
  normSecondMoment sys.lam (sys.invTauTime τ) x

/-- Unfolding lemma for `PreGelationSystem.rescaledProfile`. -/
theorem PreGelationSystem.rescaledProfile_def (sys : PreGelationSystem S) (τ : ℝ) :
    sys.rescaledProfile τ = normSecondMoment sys.lam (sys.invTauTime τ) := rfl

@[simp]
theorem PreGelationSystem.rescaledProfile_apply (sys : PreGelationSystem S) (τ : ℝ) (x : S) :
    sys.rescaledProfile τ x = normSecondMoment sys.lam (sys.invTauTime τ) x := rfl

/-- Rescaled effective interaction rate $\alpha(\tau) = \alpha(t(\tau))$ for $\tau \ge 0$. -/
noncomputable def PreGelationSystem.rescaledRate (sys : PreGelationSystem S) (τ : ℝ) : ℝ :=
  effectiveRate sys.G sys.lam (sys.invTauTime τ)

/-- Unfolding lemma for `PreGelationSystem.rescaledRate`. -/
theorem PreGelationSystem.rescaledRate_def (sys : PreGelationSystem S) :
    sys.rescaledRate = fun τ ↦ effectiveRate sys.G sys.lam (sys.invTauTime τ) := rfl

@[simp]
theorem PreGelationSystem.rescaledRate_apply (sys : PreGelationSystem S) (τ : ℝ) :
    sys.rescaledRate τ = effectiveRate sys.G sys.lam (sys.invTauTime τ) := rfl

private lemma PreGelationSystem.tauRescale_surjOn (sys : PreGelationSystem S) :
    SurjOn sys.tauTime (preGelInterval (gelationTime sys.lam)) (Ici 0) :=
  tauRescale_surjOn_system (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG sys.hgel_pos
    (fun _ ht ↦ sys.m2Fun_nonneg ht) (fun _ ht ↦ sys.M2Fun_hasSum ht) sys.hM2_init_pos
    (fun _ ht ↦ sys.M2Fun_hasDerivWithinAt ht) sys.hblowup

/-- Rescaled time bijection and divergence at gelation: $\tau(t) = \int_0^t M_2(s)\,ds$ maps
$[0, t_{\mathrm{gel}})$ strictly monotonically and bijectively onto $[0, \infty)$ with inverse
`sys.invTauTime`, and $\tau(t) \to +\infty$ as $t \uparrow t_{\mathrm{gel}}$. -/
theorem PreGelationSystem.tauTime_bijOn_and_tendsto (sys : PreGelationSystem S) :
    StrictMonoOn sys.tauTime (preGelInterval (gelationTime sys.lam)) ∧
      BijOn sys.tauTime (preGelInterval (gelationTime sys.lam)) (Ici 0) ∧
      (∀ t ∈ preGelInterval (gelationTime sys.lam),
        HasDerivWithinAt sys.tauTime (globalMoment sys.lam 2 t)
          (preGelInterval (gelationTime sys.lam)) t ∧
        sys.invTauTime (sys.tauTime t) = t) ∧
      (∀ τ ∈ Ici (0 : ℝ),
        sys.invTauTime τ ∈ preGelInterval (gelationTime sys.lam) ∧
        sys.tauTime (sys.invTauTime τ) = τ ∧
        HasDerivWithinAt sys.invTauTime (globalMoment sys.lam 2 (sys.invTauTime τ))⁻¹
          (Ici 0) τ) ∧
      (gelationTime sys.lam ≠ ⊤ →
        Tendsto sys.tauTime (𝓝[<] (gelationTime sys.lam).toReal) atTop) ∧
      (gelationTime sys.lam = ⊤ → Tendsto sys.tauTime atTop atTop) := by
  have hcont := sys.M2Fun_continuousOn
  have hpos : ∀ t ∈ preGelInterval (gelationTime sys.lam), 0 < sys.M2Fun t :=
    fun _ ht ↦ sys.M2Fun_pos ht
  have hstrict := tauRescale_strictMonoOn hcont hpos
  have hsurj := sys.tauRescale_surjOn
  have hmaps : MapsTo sys.tauTime (preGelInterval (gelationTime sys.lam)) (Ici 0) :=
    fun t ht ↦ tauRescale_nonneg (fun u hu ↦ (hpos u hu).le) ht
  refine ⟨hstrict, ⟨hmaps, hstrict.injOn, hsurj⟩,
    fun t ht ↦ ⟨hasDerivWithinAt_tauRescale hcont ht, invTauRescale_tauRescale hcont hpos ht⟩,
    fun τ hτ ↦ ⟨invTauRescale_mem_preGelInterval hsurj hτ, tauRescale_invTauRescale hsurj hτ,
      hasDerivWithinAt_invTauRescale sys.hgel_pos hcont hpos hsurj hτ⟩,
    fun hne ↦ tendsto_atTop.2 fun b ↦ ?_,
    fun htop ↦ tendsto_atTop.2 fun b ↦ ?_⟩
  · obtain ⟨t₀, ht₀, hbt₀⟩ := hsurj (le_max_right b 0 : max b 0 ∈ Ici 0)
    rw [preGelInterval_of_ne_top hne] at ht₀
    refine eventually_nhdsWithin_iff.2
      (eventually_of_mem (Ioi_mem_nhds ht₀.2) fun t ht_gt ht_lt ↦ ?_)
    have ht_mem : t ∈ preGelInterval (gelationTime sys.lam) := by
      rw [preGelInterval_of_ne_top hne]; exact ⟨ht₀.1.trans ht_gt.le, ht_lt⟩
    have ht₀_mem : t₀ ∈ preGelInterval (gelationTime sys.lam) := by
      rw [preGelInterval_of_ne_top hne]; exact ht₀
    exact (le_max_left b 0).trans (hbt₀ ▸ (hstrict ht₀_mem ht_mem ht_gt).le)
  · obtain ⟨t₀, ht₀, hbt₀⟩ := hsurj (le_max_right b 0 : max b 0 ∈ Ici 0)
    refine eventually_atTop.2 ⟨t₀, fun t ht_ge ↦ ?_⟩
    have ht_mem : t ∈ preGelInterval (gelationTime sys.lam) := by
      rw [htop, preGelInterval_top]; exact ht₀.1.trans ht_ge
    exact (le_max_left b 0).trans (hbt₀ ▸ hstrict.monotoneOn ht₀ ht_mem ht_ge)

/-- Physical-time normalized second-moment ODE
$\frac{d}{dt} p_t(x) = M_2(t)\,p_t(x)\,\bigl((G p_t)(x) - \alpha(t)\bigr)$ on
$[0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.hasDerivWithinAt_normSecondMoment (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) (x : S) :
    HasDerivWithinAt (fun s ↦ normSecondMoment sys.lam s x)
      (globalMoment sys.lam 2 t * normSecondMoment sys.lam t x *
        (kernelMulVec sys.G (normSecondMoment sys.lam t) x - effectiveRate sys.G sys.lam t))
      (preGelInterval (gelationTime sys.lam)) t := by
  have hd := hasDerivWithinAt_normProfile (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG sys.hgel_pos
    (fun _ hs ↦ sys.m2Fun_nonneg hs) (fun _ hs ↦ sys.M2Fun_hasSum hs) sys.hM2_init_pos
    (fun _ hs ↦ sys.m2Fun_hasDerivWithinAt hs) (fun _ hs ↦ sys.M2Fun_hasDerivWithinAt hs) ht x
  simpa only [PreGelationSystem.normProfile_eq_normSecondMoment,
    PreGelationSystem.alphaPayoff_eq_effectiveRate, PreGelationSystem.M2Fun_apply] using hd

/-- Rescaled-time replicator equation
$\frac{d}{d\tau} p_\tau(x) = p_\tau(x)\,\bigl((G p_\tau)(x) - \alpha(\tau)\bigr)$ on $[0, \infty)$.
-/
theorem PreGelationSystem.hasDerivWithinAt_rescaledProfile (sys : PreGelationSystem S)
    {τ : ℝ} (hτ : τ ∈ Ici (0 : ℝ)) (x : S) :
    HasDerivWithinAt (fun s ↦ sys.rescaledProfile s x)
      (sys.rescaledProfile τ x *
        (kernelMulVec sys.G (sys.rescaledProfile τ) x - sys.rescaledRate τ))
      (Ici 0) τ := by
  have hd := hasDerivWithinAt_normProfile_rescaled (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG
    sys.hgel_pos (fun _ hs ↦ sys.m2Fun_nonneg hs) (fun _ hs ↦ sys.M2Fun_hasSum hs)
    sys.hM2_init_pos (fun _ hs ↦ sys.m2Fun_hasDerivWithinAt hs)
    (fun _ hs ↦ sys.M2Fun_hasDerivWithinAt hs) sys.hblowup hτ x
  rw [PreGelationSystem.rescaledProfile_def, PreGelationSystem.rescaledRate_apply,
    PreGelationSystem.invTauTime_def]
  simpa only [PreGelationSystem.rescaledProfile_apply, PreGelationSystem.invTauTime_def,
    PreGelationSystem.normProfile_eq_normSecondMoment,
    PreGelationSystem.alphaPayoff_eq_effectiveRate] using hd

/-- Payoff variance identity $\sum_x q(x)((G q)(x) - \alpha)^2 = \sum_x q(x)(G q)(x)^2 - \alpha^2$
for any bounded nonnegative kernel $G$ and probability profile $q$. -/
theorem replicator_variance_eq_second_moment_sub_sq {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {q : S → ℝ} (hq : IsProbProfile q) :
    (∑' x : S, q x * (kernelMulVec G q x - kernelQuadForm G q) ^ 2) =
      (∑' x : S, q x * (kernelMulVec G q x) ^ 2) - (kernelQuadForm G q) ^ 2 := by
  have hM : ∀ a b, |G a b| ≤ B := fun a b ↦ (abs_of_nonneg (hG.nonneg a b)).symm ▸ hG.le a b
  let α : ℝ := kernelQuadForm G q
  have ha1 : Summable fun x : S ↦ q x * kernelMulVec G q x :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq.nonneg x) (kernelMulVec_nonneg hG.1 hq.1 x))
      (fun x ↦ mul_le_mul_of_nonneg_left (kernelMulVec_le hG hq x) (hq.nonneg x))
      (hq.summable.mul_right B)
  have ha2 : Summable fun x : S ↦ q x * (kernelMulVec G q x) ^ 2 :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq.nonneg x) (sq_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (kernelMulVec_nonneg hG.1 hq.1 x) (kernelMulVec_le hG hq x) 2)
        (hq.nonneg x))
      (hq.summable.mul_right (B ^ 2))
  have hexp : (fun x : S ↦ q x * (kernelMulVec G q x - α) ^ 2) =
      fun x : S ↦ (q x * (kernelMulVec G q x) ^ 2 - (2 * α) * (q x * kernelMulVec G q x)) +
        α ^ 2 * q x := by ext x; ring
  change (∑' x : S, q x * (kernelMulVec G q x - α) ^ 2) =
    (∑' x : S, q x * (kernelMulVec G q x) ^ 2) - α ^ 2
  rw [hexp, (ha2.sub (ha1.mul_left (2 * α))).tsum_add (hq.summable.mul_left (α ^ 2)),
    ha2.tsum_sub (ha1.mul_left (2 * α)), ha1.tsum_mul_left, hq.summable.tsum_mul_left,
    ← kernelQuadForm_eq_tsum_mul_kernelMulVec hM hq.summable_abs, hq.tsum_eq_one]
  dsimp [α]; ring

/-- Variance dissipation and monotonicity of $\alpha$: when `sys.G` is Mercer,
$\frac{d}{d\tau}\alpha(\tau) = 2 \sum_x p_\tau(x)((G p_\tau)(x) - \alpha(\tau))^2 \ge 0$, so both
$\tau \mapsto \alpha(\tau)$ and $t \mapsto \alpha(t)$ are nondecreasing. -/
theorem PreGelationSystem.hasDerivWithinAt_rescaledRate_variance (sys : PreGelationSystem S)
    (hGm : IsMercerKernel sys.G) :
    (∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt sys.rescaledRate
        (2 * ∑' x : S, sys.rescaledProfile τ x *
          (kernelMulVec sys.G (sys.rescaledProfile τ) x - sys.rescaledRate τ) ^ 2)
        (Ici 0) τ) ∧
    MonotoneOn sys.rescaledRate (Ici 0) ∧
    MonotoneOn (effectiveRate sys.G sys.lam) (preGelInterval (gelationTime sys.lam)) := by
  refine ⟨fun τ hτ ↦ ?_, ?_, ?_⟩
  · have hd := hasDerivWithinAt_alphaPayoff_rescaled (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG hGm
      sys.hgel_pos (fun _ hs ↦ sys.m2Fun_nonneg hs) (fun _ hs ↦ sys.M2Fun_hasSum hs)
      sys.hM2_init_pos (fun _ hs ↦ sys.m2Fun_hasDerivWithinAt hs)
      (fun _ hs ↦ sys.M2Fun_hasDerivWithinAt hs) sys.hblowup hτ
    rw [PreGelationSystem.rescaledRate_def, PreGelationSystem.rescaledProfile_def,
      PreGelationSystem.invTauTime_def]
    simpa only [PreGelationSystem.rescaledProfile_apply, PreGelationSystem.invTauTime_def,
      PreGelationSystem.normProfile_eq_normSecondMoment,
      PreGelationSystem.alphaPayoff_eq_effectiveRate] using hd
  · have hm := alphaPayoff_rescaled_monotoneOn (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG hGm
      sys.hgel_pos (fun _ hs ↦ sys.m2Fun_nonneg hs) (fun _ hs ↦ sys.M2Fun_hasSum hs)
      sys.hM2_init_pos (fun _ hs ↦ sys.m2Fun_hasDerivWithinAt hs)
      (fun _ hs ↦ sys.M2Fun_hasDerivWithinAt hs) sys.hblowup
    rw [PreGelationSystem.rescaledRate_def]
    simpa only [PreGelationSystem.invTauTime_def,
      PreGelationSystem.alphaPayoff_eq_effectiveRate] using hm
  · rw [← PreGelationSystem.alphaPayoff_eq_effectiveRate_fun]
    exact alphaPayoff_monotoneOn (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG hGm sys.hgel_pos
      (fun _ hs ↦ sys.m2Fun_nonneg hs) (fun _ hs ↦ sys.M2Fun_hasSum hs) sys.hM2_init_pos
      (fun _ hs ↦ sys.m2Fun_hasDerivWithinAt hs) (fun _ hs ↦ sys.M2Fun_hasDerivWithinAt hs)
      sys.hblowup

/-- Monotonicity of $t \mapsto \alpha(t)$ on $[0, t_{\mathrm{gel}})$ for Mercer spatial kernels. -/
theorem PreGelationSystem.effectiveRate_monotoneOn (sys : PreGelationSystem S)
    (hGm : IsMercerKernel sys.G) :
    MonotoneOn (effectiveRate sys.G sys.lam) (preGelInterval (gelationTime sys.lam)) :=
  (sys.hasDerivWithinAt_rescaledRate_variance hGm).2.2

/-- Reciprocal second-moment linear sandwich
$M_2(0)^{-1} - \alpha_{\max} t \le M_2(t)^{-1} \le M_2(0)^{-1} - \alpha(0) t$ on
$[0, t_{\mathrm{gel}})$ for Mercer spatial kernels. -/
theorem PreGelationSystem.inv_globalMoment_two_bounds (sys : PreGelationSystem S)
    (hGm : IsMercerKernel sys.G) {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    (globalMoment sys.lam 2 0)⁻¹ - mercerAlphaMax sys.G * t ≤ (globalMoment sys.lam 2 t)⁻¹ ∧
      (globalMoment sys.lam 2 t)⁻¹ ≤
        (globalMoment sys.lam 2 0)⁻¹ - effectiveRate sys.G sys.lam 0 * t := by
  have hb := inv_M2_bounds (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG hGm sys.hgel_pos
    (fun _ hs ↦ sys.m2Fun_nonneg hs) (fun _ hs ↦ sys.M2Fun_hasSum hs) sys.hM2_init_pos
    (fun _ hs ↦ sys.m2Fun_hasDerivWithinAt hs) (fun _ hs ↦ sys.M2Fun_hasDerivWithinAt hs)
    sys.hblowup ht
  simpa only [PreGelationSystem.alphaPayoff_eq_effectiveRate, PreGelationSystem.M2Fun_apply] using
    hb

/-- Replicator dynamics and sharp gelation bounds for Mercer spatial kernels: replicator ODE for
$p_\tau$ on $[0, \infty)$, monotonicity of $\alpha(\tau)$, finiteness of $\alpha_{\max}$, and
$(\alpha_{\max} M_2(0))^{-1} \le t_{\mathrm{gel}} \le (\alpha(0) M_2(0))^{-1}$. -/
theorem PreGelationSystem.replicator_mercer_gelation (sys : PreGelationSystem S)
    (hGm : IsMercerKernel sys.G) :
    (∀ τ ∈ Ici (0 : ℝ), ∀ x : S,
      HasDerivWithinAt (fun s ↦ sys.rescaledProfile s x)
        (sys.rescaledProfile τ x *
          (kernelMulVec sys.G (sys.rescaledProfile τ) x - sys.rescaledRate τ))
        (Ici 0) τ) ∧
    MonotoneOn sys.rescaledRate (Ici 0) ∧
    (0 ≤ mercerAlphaMax sys.G ∧ mercerAlphaMax sys.G ≤ sys.B) ∧
    (ENNReal.ofReal (mercerAlphaMax sys.G) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤
      gelationTime sys.lam ∧
    gelationTime sys.lam ≤
      (ENNReal.ofReal (effectiveRate sys.G sys.lam 0) *
        ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ := by
  have : Nonempty S := sys.nonempty
  have hlb := mercer_gelationTime_lower_bound (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG hGm
    sys.hgel_pos (fun _ hs ↦ sys.m2Fun_nonneg hs) (fun _ hs ↦ sys.M2Fun_hasSum hs) sys.hM2_init_pos
    (fun _ hs ↦ sys.m2Fun_hasDerivWithinAt hs) (fun _ hs ↦ sys.M2Fun_hasDerivWithinAt hs)
    sys.hblowup
  have hub := mercer_gelationTime_upper_bound (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG hGm
    sys.hgel_pos (fun _ hs ↦ sys.m2Fun_nonneg hs) (fun _ hs ↦ sys.M2Fun_hasSum hs) sys.hM2_init_pos
    (fun _ hs ↦ sys.m2Fun_hasDerivWithinAt hs) (fun _ hs ↦ sys.M2Fun_hasDerivWithinAt hs)
    sys.hblowup
  simp only [PreGelationSystem.alphaPayoff_eq_effectiveRate, PreGelationSystem.M2Fun_apply]
    at hlb hub
  exact ⟨fun _ hτ x ↦ sys.hasDerivWithinAt_rescaledProfile hτ x,
    (sys.hasDerivWithinAt_rescaledRate_variance hGm).2.1,
    ⟨mercerAlphaMax_nonneg hGm, mercerAlphaMax_le_bound sys.hG sys.hG.nonneg_bound⟩,
    hlb, hub⟩

/-- Improvement of Mercer gelation bounds over general kernel bounds:
$\inf G \le \alpha(0) \le \alpha_{\max} \le \sup G$, and therefore
$(\sup G \cdot M_2(0))^{-1} \le (\alpha_{\max} M_2(0))^{-1} \le t_{\mathrm{gel}} \le
(\alpha(0) M_2(0))^{-1} \le (\inf G \cdot M_2(0))^{-1}$. -/
theorem PreGelationSystem.mercer_bounds_improve_general_bounds (sys : PreGelationSystem S)
    (hGm : IsMercerKernel sys.G) :
    (kernelInf sys.G ≤ effectiveRate sys.G sys.lam 0 ∧
      effectiveRate sys.G sys.lam 0 ≤ mercerAlphaMax sys.G ∧
      mercerAlphaMax sys.G ≤ kernelSup sys.G) ∧
    (ENNReal.ofReal (kernelSup sys.G) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤
      (ENNReal.ofReal (mercerAlphaMax sys.G) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ∧
    (ENNReal.ofReal (mercerAlphaMax sys.G) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤
      gelationTime sys.lam ∧
    gelationTime sys.lam ≤
      (ENNReal.ofReal (effectiveRate sys.G sys.lam 0) *
        ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ∧
    (ENNReal.ofReal (effectiveRate sys.G sys.lam 0) *
        ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤
      (ENNReal.ofReal (kernelInf sys.G) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ := by
  have : Nonempty S := sys.nonempty
  have hp0 := sys.isProbProfile_normSecondMoment (zero_mem_preGelInterval sys.hgel_pos)
  have hchain := mercer_gelationTime_bounds_compare_kernelInf_kernelSup
    (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG hGm sys.hgel_pos
    (fun _ hs ↦ sys.m2Fun_nonneg hs) (fun _ hs ↦ sys.M2Fun_hasSum hs) sys.hM2_init_pos
    (fun _ hs ↦ sys.m2Fun_hasDerivWithinAt hs) (fun _ hs ↦ sys.M2Fun_hasDerivWithinAt hs)
    sys.hblowup
  simp only [PreGelationSystem.alphaPayoff_eq_effectiveRate, PreGelationSystem.M2Fun_apply]
    at hchain
  have heff_quad :
      effectiveRate sys.G sys.lam 0 = kernelQuadForm sys.G (normSecondMoment sys.lam 0) := rfl
  refine ⟨⟨?_, ?_, mercerAlphaMax_le_kernelSup sys.hG⟩,
    hchain.1, hchain.2.1, hchain.2.2.1, hchain.2.2.2⟩
  · rw [heff_quad]; exact kernelInf_le_kernelQuadForm sys.hG hp0
  · rw [heff_quad]; exact kernelQuadForm_le_mercerAlphaMax sys.hG hp0

end ReplicatorMercerTheorem

/-! ### Section 3.4: Stationary Profiles, Exact Gelation Time, and Constant Row Sums -/

section StationaryFixedPoints

variable {S : Type*}

/-- Stationary profile characterization: $p_0(x)((G p_0)(x) - \alpha(0)) = 0$ for all
$x \in \mathcal{S}$ iff $p_t(x) = p_0(x)$ for all $t \in [0, t_{\mathrm{gel}})$ and
$x \in \mathcal{S}$. -/
theorem PreGelationSystem.isStationaryProfile_iff_const (sys : PreGelationSystem S)
    (hGm : IsMercerKernel sys.G) :
    IsStationaryProfile sys.G (normSecondMoment sys.lam 0) ↔
      ∀ t ∈ preGelInterval (gelationTime sys.lam), ∀ x : S,
        normSecondMoment sys.lam t x = normSecondMoment sys.lam 0 x := by
  have hiff := isStationaryProfile_iff_normProfile_eq (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG hGm
    sys.hgel_pos (fun _ hs ↦ sys.m2Fun_nonneg hs) (fun _ hs ↦ sys.M2Fun_hasSum hs) sys.hM2_init_pos
    (fun _ hs ↦ sys.m2Fun_hasDerivWithinAt hs) (fun _ hs ↦ sys.M2Fun_hasDerivWithinAt hs)
    sys.hblowup
  simpa only [PreGelationSystem.normProfile_eq_normSecondMoment] using hiff

/-- Global non-gelation when $\alpha(0) = 0$: if $\alpha(0) = 0$, then $(G p_0)(x) = 0$,
$t_{\mathrm{gel}} = \infty$, and $p_t = p_0$ with $M_2(t) = M_2(0) < \infty$ for all $t \ge 0$. -/
theorem PreGelationSystem.no_gelation_of_effectiveRate_zero (sys : PreGelationSystem S)
    (hGm : IsMercerKernel sys.G) (hα0 : effectiveRate sys.G sys.lam 0 = 0) :
    (∀ x : S, kernelMulVec sys.G (normSecondMoment sys.lam 0) x = 0) ∧
      gelationTime sys.lam = ⊤ ∧
      ∀ t : ℝ, 0 ≤ t →
        (∀ x : S, normSecondMoment sys.lam t x = normSecondMoment sys.lam 0 x) ∧
          globalMoment sys.lam 2 t = globalMoment sys.lam 2 0 ∧
          globalMomentENN sys.lam 2 t < ⊤ := by
  have hα0' : alphaPayoff sys.G sys.m2Fun sys.M2Fun 0 = 0 := by
    rwa [PreGelationSystem.alphaPayoff_eq_effectiveRate]
  obtain ⟨hG0, hp_eq, hM2_eq, htop⟩ :=
    nonGelation_of_alphaPayoff_zero (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG hGm sys.hgel_pos
      (fun _ hs ↦ sys.m2Fun_nonneg hs) (fun _ hs ↦ sys.M2Fun_hasSum hs) sys.hM2_init_pos
      (fun _ hs ↦ sys.m2Fun_hasDerivWithinAt hs) (fun _ hs ↦ sys.M2Fun_hasDerivWithinAt hs)
      sys.hblowup hα0'
  simp only [PreGelationSystem.normProfile_eq_normSecondMoment, PreGelationSystem.M2Fun_apply]
    at hG0 hp_eq hM2_eq
  refine ⟨hG0, htop, fun t ht ↦ ?_⟩
  have hmem : t ∈ preGelInterval (gelationTime sys.lam) := by
    rw [htop, preGelInterval_top]; exact ht
  exact ⟨hp_eq t hmem, hM2_eq t hmem, sys.globalMomentENN_two_lt_top hmem⟩

/-- Exact gelation time at stationary profiles: when $p_0$ is stationary, $p_t \equiv p_0$ and
$\alpha(t) \equiv \alpha(0)$, with $t_{\mathrm{gel}} = (\alpha(0) M_2(0))^{-1}$ if $\alpha(0) > 0$
and no gelation ($t_{\mathrm{gel}} = \infty$, $M_2(t) = M_2(0) < \infty$) if $\alpha(0) = 0$. -/
theorem PreGelationSystem.fixed_point_gelation (sys : PreGelationSystem S)
    (hGm : IsMercerKernel sys.G)
    (hstat : IsStationaryProfile sys.G (normSecondMoment sys.lam 0)) :
    (∀ t ∈ preGelInterval (gelationTime sys.lam), ∀ x : S,
      normSecondMoment sys.lam t x = normSecondMoment sys.lam 0 x) ∧
    (∀ t ∈ preGelInterval (gelationTime sys.lam),
      effectiveRate sys.G sys.lam t = effectiveRate sys.G sys.lam 0) ∧
    gelationTime sys.lam =
      (ENNReal.ofReal (effectiveRate sys.G sys.lam 0) *
        ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ∧
    (0 < effectiveRate sys.G sys.lam 0 →
      gelationTime sys.lam =
        ENNReal.ofReal ((effectiveRate sys.G sys.lam 0 * globalMoment sys.lam 2 0)⁻¹)) ∧
    (effectiveRate sys.G sys.lam 0 = 0 →
      gelationTime sys.lam = ⊤ ∧
        ∀ t : ℝ, 0 ≤ t →
          globalMoment sys.lam 2 t = globalMoment sys.lam 2 0 ∧
            globalMomentENN sys.lam 2 t < ⊤) := by
  have hp_const := (sys.isStationaryProfile_iff_const hGm).1 hstat
  have hstat' : IsStationaryProfile sys.G (normProfile sys.m2Fun sys.M2Fun 0) := by
    simpa only [PreGelationSystem.normProfile_eq_normSecondMoment] using hstat
  obtain ⟨hα_const, hT_eq⟩ := gelationTime_eq_of_isStationaryProfile
    (m2 := sys.m2Fun) (M2 := sys.M2Fun) sys.hG hGm sys.hgel_pos
    (fun _ hs ↦ sys.m2Fun_nonneg hs) (fun _ hs ↦ sys.M2Fun_hasSum hs) sys.hM2_init_pos
    (fun _ hs ↦ sys.m2Fun_hasDerivWithinAt hs) (fun _ hs ↦ sys.M2Fun_hasDerivWithinAt hs)
    sys.hblowup hstat'
  simp only [PreGelationSystem.alphaPayoff_eq_effectiveRate, PreGelationSystem.M2Fun_apply]
    at hα_const hT_eq
  refine ⟨hp_const, hα_const, hT_eq, fun hα_pos ↦ ?_, fun hα0 ↦ ?_⟩
  · rw [hT_eq, ← ENNReal.ofReal_mul hα_pos.le,
      ENNReal.ofReal_inv_of_pos (mul_pos hα_pos sys.hM2_init_pos)]
  · obtain ⟨_, htop, hall⟩ := sys.no_gelation_of_effectiveRate_zero hGm hα0
    exact ⟨htop, fun t ht ↦ ⟨(hall t ht).2.1, (hall t ht).2.2⟩⟩

/-- On finite $\mathcal{S}$, the uniform initial profile $p_0(x) = |\mathcal{S}|^{-1}$ stays
constant on $[0, t_{\mathrm{gel}})$ iff all row sums of $G$ coincide. -/
theorem PreGelationSystem.uniform_fixed_point_iff_constant_row_sum [Fintype S]
    (sys : PreGelationSystem S) (hGm : IsMercerKernel sys.G)
    (hp0 : ∀ x : S, normSecondMoment sys.lam 0 x = (Fintype.card S : ℝ)⁻¹) :
    (∀ t ∈ preGelInterval (gelationTime sys.lam), ∀ x : S,
      normSecondMoment sys.lam t x = (Fintype.card S : ℝ)⁻¹) ↔
      ∀ x x' : S, ∑ y : S, sys.G x y = ∑ y : S, sys.G x' y := by
  have : Nonempty S := sys.nonempty
  have hp0_fun : normSecondMoment sys.lam 0 = fun _ : S ↦ (Fintype.card S : ℝ)⁻¹ := funext hp0
  calc (∀ t ∈ preGelInterval (gelationTime sys.lam), ∀ x : S,
          normSecondMoment sys.lam t x = (Fintype.card S : ℝ)⁻¹)
      ↔ ∀ t ∈ preGelInterval (gelationTime sys.lam), ∀ x : S,
          normSecondMoment sys.lam t x = normSecondMoment sys.lam 0 x := by simp only [hp0]
    _ ↔ IsStationaryProfile sys.G (normSecondMoment sys.lam 0) :=
        (sys.isStationaryProfile_iff_const hGm).symm
    _ ↔ IsStationaryProfile sys.G (fun _ : S ↦ (Fintype.card S : ℝ)⁻¹) := by rw [hp0_fun]
    _ ↔ ∀ x x' : S, ∑ y : S, sys.G x y = ∑ y : S, sys.G x' y :=
        isStationaryProfile_uniform_iff_constant_row_sum sys.G

/-- On a finite nonempty site space $\mathcal{S}$, the uniform profile is stationary iff $G$ has
constant row sums, and when the common row sum $c > 0$, $c^{-1} G$ is row-stochastic. -/
theorem uniform_stationary_rescaled_stochastic [Fintype S] [Nonempty S]
    (G : S → S → ℝ) (hG_nn : ∀ x y, 0 ≤ G x y) :
    (IsStationaryProfile G (fun _ : S ↦ (Fintype.card S : ℝ)⁻¹) ↔
      ∀ x x' : S, ∑ y : S, G x y = ∑ y : S, G x' y) ∧
    ∀ {c : ℝ}, 0 < c → (∀ x : S, ∑ y : S, G x y = c) →
      ProbabilityTheory.IsStochasticMatrix (Matrix.of fun x y ↦ c⁻¹ * G x y) :=
  ⟨isStationaryProfile_uniform_iff_constant_row_sum G,
    fun hc hrow ↦ isStochasticMatrix_inv_mul_of_constant_row_sum G hG_nn hc hrow⟩

/-- Non-stationary mass-gain and mass-loss signs (`main.tex` lines 666--669): at any rescaled
time $\tau \ge 0$ and site $x \in \mathcal{S}$,
$\frac{d}{d\tau} p_\tau(x) = p_\tau(x)((G p_\tau)(x) - \alpha(\tau))$, so when $p_\tau(x) > 0$,
sites with $(G p_\tau)(x) > \alpha(\tau)$ gain mass ($\frac{d}{d\tau} p_\tau(x) > 0$) while sites
with $(G p_\tau)(x) < \alpha(\tau)$ lose mass ($\frac{d}{d\tau} p_\tau(x) < 0$). -/
theorem PreGelationSystem.rescaledProfile_deriv_sign (sys : PreGelationSystem S)
    {τ : ℝ} (hτ : τ ∈ Ici (0 : ℝ)) (x : S) :
    derivWithin (fun s ↦ sys.rescaledProfile s x) (Ici 0) τ =
        sys.rescaledProfile τ x *
          (kernelMulVec sys.G (sys.rescaledProfile τ) x - sys.rescaledRate τ) ∧
      (0 < sys.rescaledProfile τ x →
        sys.rescaledRate τ < kernelMulVec sys.G (sys.rescaledProfile τ) x →
          0 < derivWithin (fun s ↦ sys.rescaledProfile s x) (Ici 0) τ) ∧
      (0 < sys.rescaledProfile τ x →
        kernelMulVec sys.G (sys.rescaledProfile τ) x < sys.rescaledRate τ →
          derivWithin (fun s ↦ sys.rescaledProfile s x) (Ici 0) τ < 0) := by
  have hd : derivWithin (fun s ↦ sys.rescaledProfile s x) (Ici 0) τ =
      sys.rescaledProfile τ x *
        (kernelMulVec sys.G (sys.rescaledProfile τ) x - sys.rescaledRate τ) :=
    (sys.hasDerivWithinAt_rescaledProfile hτ x).derivWithin (uniqueDiffOn_Ici 0 τ hτ)
  refine ⟨hd, fun hp hgt ↦ ?_, fun hp hlt ↦ ?_⟩
  · rw [hd]; exact mul_pos hp (sub_pos.2 hgt)
  · rw [hd]; exact mul_neg_of_pos_of_neg hp (sub_neg.2 hlt)

end StationaryFixedPoints

end Papers.arxiv_2606_22967
