module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhang Liu, "Almost Positive Sectional
   Curvature with Bounded Geometry on $S^2\times S^2$", arXiv:2608.20888,
   https://arxiv.org/abs/2608.20888. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20888.Basic
public import Papers.arxiv_2608_20888.Construction
public import Papers.arxiv_2608_20888.RadialCompression

/-!
# Main Theorem: Almost Positive Sectional Curvature with Bounded Geometry on $S^2 \times S^2$

This module formalizes the final pullback construction (`eq:final-def`) in Section 6 and proves
Theorem 1.1 (`thm:main`) of Yuhang Liu, *Almost Positive Sectional Curvature with Bounded Geometry
on $S^2 \times S^2$* (`arXiv:2608.20888`).

All proofs use standard Lean axioms only.

## Main definitions

* `Papers.«arxiv-2608.20888».compressionMap`: radial compression diffeomorphism
  $F_\tau : M \simeq^\infty M$ mapping the fixed smooth open 4-ball `fixedOpenBall` into
  $B_{g_0}(q, \rho/2)$ (`eq:compress-U`).
* `Papers.«arxiv-2608.20888».gFinal`, `sFinal`: the pulled-back metric $g_\varepsilon =
  F_\tau^* \widehat{g}_\tau$ and closed exceptional set $S_\varepsilon =
  F_\tau^{-1}(\widehat{S}_\tau)$ (`eq:final-def`).
* `Papers.«arxiv-2608.20888».vMinus`, `vPlus`, `dMinus`, `dPlus`, `iZero`: uniform volume,
  diameter, and injectivity-radius bounds independent of $\varepsilon$.

## Main results

* `isClosed_sFinal`: closedness of $S_\varepsilon$.
* `sectionalCurvature_gFinal_pos_of_notMem_sFinal`: $\sec_{g_\varepsilon} > 0$ on
  $M \setminus S_\varepsilon$.
* `relativeVol_gFinal_sFinal_lt`: $\mathrm{Vol}(S_\varepsilon, g_\varepsilon) /
  \mathrm{Vol}(M, g_\varepsilon) < \varepsilon$.
* `disjoint_fixedOpenBall_sFinal`,
  `sectionalCurvature_gFinal_gt_one_of_mem_fixedOpenBall`: $U \cap S_\varepsilon = \varnothing$
  and $\sec_{g_\varepsilon} > 1$ on $U$.
* `sectionalCurvature_gFinal_bounds`: $-\varepsilon < \sec_{g_\varepsilon} \le \Lambda$ on $M$.
* `riemannianTotalVol_gFinal_bounds`, `riemannianDiam_gFinal_bounds`,
  `injRadius_gFinal_ge`: uniform bounds on volume, diameter, and injectivity radius.
* `thm_main`: **Theorem 1.1 (`thm:main`)**.
-/

public section

noncomputable section

open Bundle Manifold Metric Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2608_20888

/-! ### 1. Final pullback metric $g_\varepsilon$, exceptional set $S_\varepsilon$, and uniform
bounds (`eq:final-def`) -/

/-- The radial compression diffeomorphism $F_\tau : M \simeq^\infty M$ compressing `fixedOpenBall`
into $B_{g_0}(q, \rho / 2)$ (`eq:compress-U`). -/
def compressionMap (ε : ℝ) (hε : 0 < ε) : M ≃ₘ^∞⟮I_M, I_M⟯ M :=
  (exists_radialCompression (rhoHat_pos hε)).choose

/-- Compression property (`eq:compress-U`): $F_\tau(U) \subset B_{g_0}(q, \rho / 2)$. -/
theorem compressionMap_mem_ball_half {ε : ℝ} (hε : 0 < ε) {x : M}
    (hx : x ∈ (fixedOpenBall : Set M)) :
    compressionMap ε hε x ∈ riemannianBall g0 qBase (rhoHat ε hε / 2) := by
  rw [mem_riemannianBall, riemannianDist_def]
  exact (exists_radialCompression (rhoHat_pos hε)).choose_spec x hx

/-- Core containment $F_\tau(U) \subset B_{g_0}(q, \rho)$ following from `eq:compress-U`. -/
theorem compressionMap_mem_ball {ε : ℝ} (hε : 0 < ε) {x : M}
    (hx : x ∈ (fixedOpenBall : Set M)) :
    compressionMap ε hε x ∈ riemannianBall g0 qBase (rhoHat ε hε) := by
  have hhalf := compressionMap_mem_ball_half hε hx
  rw [mem_riemannianBall] at hhalf ⊢
  linarith [rhoHat_pos hε]

/-- The final pulled-back metric $g_\varepsilon = F_\tau^* \widehat{g}_\tau$ (`eq:final-def`). -/
def gFinal (ε : ℝ) (hε : 0 < ε) :
    Bundle.ContMDiffRiemannianMetric I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x) :=
  pullbackMetric (gHat ε hε) (compressionMap ε hε)

/-- Definitional unfolding of `gFinal`. -/
theorem gFinal_def (ε : ℝ) (hε : 0 < ε) :
    gFinal ε hε = pullbackMetric (gHat ε hε) (compressionMap ε hε) := by
  rw [gFinal]

/-- The final exceptional set $S_\varepsilon = F_\tau^{-1}(\widehat{S}_\tau)$ (`eq:final-def`).
-/
def sFinal (ε : ℝ) (hε : 0 < ε) : Set M :=
  compressionMap ε hε ⁻¹' sHat ε hε

/-- Definitional unfolding of `sFinal`. -/
theorem sFinal_def (ε : ℝ) (hε : 0 < ε) :
    sFinal ε hε = compressionMap ε hε ⁻¹' sHat ε hε := by
  rw [sFinal]

/-- Uniform volume lower bound $v_- = \mathrm{Vol}(M, g_0) > 0$. -/
def vMinus : ℝ := riemannianTotalVol g0

/-- Definitional unfolding of `vMinus`. -/
theorem vMinus_def : vMinus = riemannianTotalVol g0 := by rw [vMinus]

/-- Uniform volume upper bound $v_+ = e^{2/5} \mathrm{Vol}(M, g_0)$. -/
def vPlus : ℝ := Real.exp (2 / 5) * riemannianTotalVol g0

/-- Definitional unfolding of `vPlus`. -/
theorem vPlus_def : vPlus = Real.exp (2 / 5) * riemannianTotalVol g0 := by rw [vPlus]

/-- Positivity and ordering `0 < vMinus ∧ vMinus ≤ vPlus`. -/
theorem vMinus_vPlus_bounds : 0 < vMinus ∧ vMinus ≤ vPlus := by
  rw [vMinus_def, vPlus_def]
  have hpos := riemannianTotalVol_pos g0
  have hexp : 1 ≤ Real.exp (2 / 5) := Real.one_le_exp (by norm_num)
  exact ⟨hpos, by nlinarith⟩

/-- Uniform diameter lower bound $d_- = \mathrm{diam}(M, g_0) > 0$. -/
def dMinus : ℝ := riemannianDiam g0

/-- Definitional unfolding of `dMinus`. -/
theorem dMinus_def : dMinus = riemannianDiam g0 := by rw [dMinus]

/-- Uniform diameter upper bound $d_+ = e^{1/10} \mathrm{diam}(M, g_0)$. -/
def dPlus : ℝ := Real.exp (1 / 10) * riemannianDiam g0

/-- Definitional unfolding of `dPlus`. -/
theorem dPlus_def : dPlus = Real.exp (1 / 10) * riemannianDiam g0 := by rw [dPlus]

/-- Positivity and ordering `0 < dMinus ∧ dMinus ≤ dPlus`. -/
theorem dMinus_dPlus_bounds : 0 < dMinus ∧ dMinus ≤ dPlus := by
  rw [dMinus_def, dPlus_def]
  have hpos := riemannianDiam_pos g0
  have hexp : 1 ≤ Real.exp (1 / 10) := Real.one_le_exp (by norm_num)
  exact ⟨hpos, by nlinarith⟩

/-- Uniform injectivity-radius lower bound $i_0 > 0$ (`eq:inj-hat`). -/
def iZero : ℝ := exists_injRadius_lower_bound_gHat.choose

/-- Positivity `0 < iZero`. -/
theorem iZero_pos : 0 < iZero := exists_injRadius_lower_bound_gHat.choose_spec.1

/-! ### 2. Properties (1)–(6) for `gFinal` and `sFinal`, and Theorem 1.1 (`thm:main`) -/

/-- `sFinal ε hε` is closed in $M$. -/
theorem isClosed_sFinal {ε : ℝ} (hε : 0 < ε) : IsClosed (sFinal ε hε) := by
  rw [sFinal_def]
  exact (isClosed_sHat hε).preimage (compressionMap ε hε).continuous

/-- Item (1) of Theorem 1.1: $\sec_{g_\varepsilon} > 0$ on $M \setminus S_\varepsilon$. -/
theorem sectionalCurvature_gFinal_pos_of_notMem_sFinal {ε : ℝ} (hε : 0 < ε) {x : M}
    (hx : x ∉ sFinal ε hε) {u v : TangentSpace I_M x} (huv : LinearIndependent ℝ ![u, v]) :
    0 < (gFinal ε hε).sectionalCurvature x u v := by
  rw [gFinal_def, sectionalCurvature_pullbackMetric]
  have hx' : compressionMap ε hε x ∉ sHat ε hε := by
    simpa [sFinal_def] using hx
  exact sectionalCurvature_gHat_pos_of_notMem_sHat hε hx'
    (linearIndependent_mfderiv_diffeomorph (compressionMap ε hε) x huv)

/-- Item (2) of Theorem 1.1:
$\mathrm{Vol}(S_\varepsilon, g_\varepsilon) / \mathrm{Vol}(M, g_\varepsilon) < \varepsilon$. -/
theorem relativeVol_gFinal_sFinal_lt {ε : ℝ} (hε : 0 < ε) :
    riemannianSetVol (gFinal ε hε) (sFinal ε hε) / riemannianTotalVol (gFinal ε hε) < ε := by
  rw [gFinal_def, sFinal_def, riemannianSetVol_pullbackMetric, riemannianTotalVol_pullbackMetric]
  exact (relativeVol_gHat_sHat_lt hε).trans_le (tauParam_le_eps ε)

/-- First part of Item (3) of Theorem 1.1: $U \cap S_\varepsilon = \varnothing$. -/
theorem disjoint_fixedOpenBall_sFinal {ε : ℝ} (hε : 0 < ε) :
    Disjoint (fixedOpenBall : Set M) (sFinal ε hε) := by
  refine Set.disjoint_left.mpr fun x hx_U hx_S ↦ ?_
  rw [sFinal_def, Set.mem_preimage] at hx_S
  exact Set.disjoint_left.mp (disjoint_riemannianBall_rhoHat_sHat hε)
    (compressionMap_mem_ball hε hx_U) hx_S

/-- Second part of Item (3) of Theorem 1.1: every two-plane based at a point of `fixedOpenBall`
has sectional curvature strictly greater than $1$ for `gFinal ε hε`. -/
theorem sectionalCurvature_gFinal_gt_one_of_mem_fixedOpenBall {ε : ℝ} (hε : 0 < ε) {x : M}
    (hx : x ∈ (fixedOpenBall : Set M)) {u v : TangentSpace I_M x}
    (huv : LinearIndependent ℝ ![u, v]) :
    1 < (gFinal ε hε).sectionalCurvature x u v := by
  rw [gFinal_def, sectionalCurvature_pullbackMetric]
  exact (prop_curvature_hat hε).2.1 (compressionMap ε hε x) (compressionMap_mem_ball hε hx)
    _ _ (linearIndependent_mfderiv_diffeomorph (compressionMap ε hε) x huv)

/-- Item (4) of Theorem 1.1: $-\varepsilon < \sec_{g_\varepsilon} \le \Lambda$ everywhere on $M$.
-/
theorem sectionalCurvature_gFinal_bounds {ε : ℝ} (hε : 0 < ε) (x : M)
    {u v : TangentSpace I_M x} (huv : LinearIndependent ℝ ![u, v]) :
    -ε < (gFinal ε hε).sectionalCurvature x u v ∧
      (gFinal ε hε).sectionalCurvature x u v ≤ lambdaBound := by
  rw [gFinal_def, sectionalCurvature_pullbackMetric]
  have h := (prop_curvature_hat hε).1 (compressionMap ε hε x) _ _
    (linearIndependent_mfderiv_diffeomorph (compressionMap ε hε) x huv)
  exact ⟨lt_of_le_of_lt (neg_le_neg (tauParam_le_eps ε)) h.1, h.2⟩

/-- First part of Item (5) of Theorem 1.1:
$v_- \le \mathrm{Vol}(M, g_\varepsilon) \le v_+$. -/
theorem riemannianTotalVol_gFinal_bounds {ε : ℝ} (hε : 0 < ε) :
    vMinus ≤ riemannianTotalVol (gFinal ε hε) ∧
      riemannianTotalVol (gFinal ε hε) ≤ vPlus := by
  rw [gFinal_def, riemannianTotalVol_pullbackMetric, vMinus_def, vPlus_def]
  exact riemannianTotalVol_gHat_bounds hε

/-- Second part of Item (5) of Theorem 1.1:
$d_- \le \mathrm{diam}(M, g_\varepsilon) \le d_+$. -/
theorem riemannianDiam_gFinal_bounds {ε : ℝ} (hε : 0 < ε) :
    dMinus ≤ riemannianDiam (gFinal ε hε) ∧
      riemannianDiam (gFinal ε hε) ≤ dPlus := by
  rw [gFinal_def, riemannianDiam_pullbackMetric, dMinus_def, dPlus_def]
  exact riemannianDiam_gHat_bounds hε

/-- Item (6) of Theorem 1.1: $\mathrm{inj}(M, g_\varepsilon) \ge i_0$. -/
theorem injRadius_gFinal_ge {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal iZero ≤ riemannianInjRadius (gFinal ε hε) := by
  rw [gFinal_def, riemannianInjRadius_pullbackMetric]
  exact exists_injRadius_lower_bound_gHat.choose_spec.2 hε

/-- **Theorem 1.1 (`thm:main`)**: There exist a smooth open $4$-ball $U \subset M = S^2 \times S^2$
and finite positive constants $0 < v_- \le v_+$, $0 < d_- \le d_+$, $i_0 > 0$, and $\Lambda$
such that, for every $\varepsilon > 0$, there exist a smooth Riemannian metric $g_\varepsilon$ on
$M$ and a closed subset $S_\varepsilon \subset M$ satisfying:
(1) $\sec_{g_\varepsilon} > 0$ on $M \setminus S_\varepsilon$;
(2) $\mathrm{Vol}(S_\varepsilon, g_\varepsilon) / \mathrm{Vol}(M, g_\varepsilon) < \varepsilon$;
(3) $U \cap S_\varepsilon = \varnothing$, and every two-plane based at a point of $U$ has sectional
    curvature greater than $1$;
(4) $-\varepsilon < \sec_{g_\varepsilon} \le \Lambda$ on $M$;
(5) $v_- \le \mathrm{Vol}(M, g_\varepsilon) \le v_+$ and
    $d_- \le \mathrm{diam}(M, g_\varepsilon) \le d_+$;
(6) $\mathrm{inj}(M, g_\varepsilon) \ge i_0$. -/
theorem thm_main :
    ∃ (U : TopologicalSpace.Opens M)
      (v_minus v_plus d_minus d_plus i₀ Λ : ℝ),
      Nonempty (U ≃ₘ^∞⟮I_M, 𝓡 4⟯
        (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1, Metric.isOpen_ball⟩ :
          TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)))) ∧
      0 < v_minus ∧ v_minus ≤ v_plus ∧
      0 < d_minus ∧ d_minus ≤ d_plus ∧
      0 < i₀ ∧
      ∀ (ε : ℝ), 0 < ε →
        ∃ (gε : Bundle.ContMDiffRiemannianMetric I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x))
          (Sε : Set M),
          IsClosed Sε ∧
          (∀ x ∉ Sε, ∀ (u v : TangentSpace I_M x), LinearIndependent ℝ ![u, v] →
            0 < gε.sectionalCurvature x u v) ∧
          riemannianSetVol gε Sε / riemannianTotalVol gε < ε ∧
          (Disjoint (U : Set M) Sε ∧
            ∀ x ∈ (U : Set M), ∀ (u v : TangentSpace I_M x), LinearIndependent ℝ ![u, v] →
              1 < gε.sectionalCurvature x u v) ∧
          (∀ (x : M) (u v : TangentSpace I_M x), LinearIndependent ℝ ![u, v] →
            -ε < gε.sectionalCurvature x u v ∧ gε.sectionalCurvature x u v ≤ Λ) ∧
          ((v_minus ≤ riemannianTotalVol gε ∧ riemannianTotalVol gε ≤ v_plus) ∧
            (d_minus ≤ riemannianDiam gε ∧ riemannianDiam gε ≤ d_plus)) ∧
          ENNReal.ofReal i₀ ≤ riemannianInjRadius gε := by
  refine ⟨fixedOpenBall, vMinus, vPlus, dMinus, dPlus, iZero, lambdaBound,
    fixedOpenBall_isSmoothFourBall, vMinus_vPlus_bounds.1, vMinus_vPlus_bounds.2,
    dMinus_dPlus_bounds.1, dMinus_dPlus_bounds.2, iZero_pos, fun ε hε ↦ ?_⟩
  refine ⟨gFinal ε hε, sFinal ε hε, isClosed_sFinal hε,
    fun x hx u v huv ↦ sectionalCurvature_gFinal_pos_of_notMem_sFinal hε hx huv,
    relativeVol_gFinal_sFinal_lt hε,
    ⟨disjoint_fixedOpenBall_sFinal hε,
      fun x hx u v huv ↦ sectionalCurvature_gFinal_gt_one_of_mem_fixedOpenBall hε hx huv⟩,
    fun x u v huv ↦ sectionalCurvature_gFinal_bounds hε x huv,
    ⟨riemannianTotalVol_gFinal_bounds hε, riemannianDiam_gFinal_bounds hε⟩,
    injRadius_gFinal_ge hε⟩

end Papers.arxiv_2608_20888
