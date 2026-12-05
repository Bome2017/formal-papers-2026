module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Cacchiò, "Local Bifurcations from
   Single-Mode Traveling Waves in the Filamentation Equation", arXiv:2609.23145 (v1),
   https://arxiv.org/abs/2609.23145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23145.LocalBifurcation

/-!
# Tail Bifurcations, Accumulation Point, and Explicit Vertical Branches

This module formalizes Section 6 of *"Local Bifurcations from
Single-Mode Traveling Waves in the Filamentation Equation"* (`arXiv:2609.23145`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Proposition  (`tail_bifurcation_branch`): tail thresholds
  $\lambda_r^{\mathrm{tail}}$ ($r \ge 2k$) have sharp spectral gap $|\omega| / (r(r + 1))$ on
  $j \neq r$, non-singular $2 \times 2$ blocks $M^{(q)}(\lambda_r^{\mathrm{tail}})$, Fredholm
  index-zero linearization with kernel $\mathrm{span}_{\mathbb{R}}\{e^{irx}\}$,
  Crandall–Rabinowitz transversality, and a unique local real-analytic bifurcating branch with
  $\lambda'(0) = 0$;
- Corollary  (`linOp_k1_sigma0_classification`): complete classification for
  $k = 1$, $\sigma = 0$, where no $2 \times 2$ blocks exist, $\ker L(\lambda) \neq \{0\}$ iff
  $\lambda = \lambda_r^{\mathrm{tail}} = -\omega(r - 1)/r$ ($r \ge 2$), and the sequence
  accumulates at $\lambda_\infty = -\omega$ (trivial kernel, non-closed range, non-Fredholm);
- Remark  (`isBifurcationPointAlong_lambdaInf`): topological bifurcation
  at the tail accumulation point $(\lambda_\infty, \Phi_0(\lambda_\infty))$;
- Remark  (`sphericalTwoModeFamily`,
  `travelingWaveMap_sphericalTwoModeFamily`, `isNonresonantCritical_lambdaMinus_one_one`,
  `isNonresonantCritical_lambdaPlus_one_one`, `spherical_n1_vertical_branch_eq`,
  `spherical_n1_k2_classification`): diagonal block $M^{(1)}$, explicit two-mode vertical branch
  at $\lambda_+^{(1)} = -\omega / k$, direct non-resonance check for $k \ge 3$ despite
  $Q(k, 1, 1) = (k - 1)^2$, identification of the local Crandall–Rabinowitz branch with the
  vertical family, and the exceptional case $k = 2$ where $\lambda_+^{(1)} = \lambda_\infty$ is
  non-Fredholm while $\lambda_-^{(1)} = -\omega / 6$ remains non-resonant;
- Section 1.4, `ker_linOp_lambdaInf_eq_bot` &
  `ker_linOp_lambdaInf_classification`: full kernel dichotomy $\ker L(\lambda_\infty) =
  \mathrm{span}_{\mathbb{R}}\{e^{ix}\}$ for $(k, \sigma) = (2, 1)$ and $\{0\}$ otherwise,
  together with non-closed range and non-Fredholmness.

## Formalization Notes

None.
-/

public section

open Filter Set Topology TauCeti

namespace Papers.arxiv_2609_23145

noncomputable section

/-! ### 1. Tail Bifurcations (`prop:tail-bif`) -/

private lemma realL2InnerXs_modeXs_right_tail {s : ℝ} (hs0 : 0 ≤ s) (u : Xs s) {m : ℤ}
    (hm : 1 ≤ m) :
    realL2InnerXs hs0 u (modeXs s m hm) = ((u : CircleSobolev s ℂ).coeff m).re := by
  simp only [realL2InnerXs_apply]
  rw [realL2Inner_eq_tsum_Xs hs0 u.2 (modeXs s m hm).2, tsum_eq_single m]
  · simp
  · intro n hn
    simp [hn]

/-- Derivative (`HasDerivAt`) of the tail symbol $\lambda \mapsto \mathcal{D}_r(\lambda)$. -/
theorem hasDerivAt_tailSymbol (ω σ : ℝ) (k : ℕ) (r : ℤ) (lam : ℝ) :
    HasDerivAt (tailSymbol ω σ k r) (-((k : ℝ) - σ)) lam := by
  have heq : tailSymbol ω σ k r = fun t ↦ OmegaSymbol ω k r - t * ((k : ℝ) - σ) :=
    funext (tailSymbol_def ω σ k r)
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ OmegaSymbol ω k r - t * ((k : ℝ) - σ))
      (0 - 1 * ((k : ℝ) - σ)) lam :=
    (hasDerivAt_const lam (OmegaSymbol ω k r)).sub
      ((hasDerivAt_id lam).mul_const ((k : ℝ) - σ))
  rwa [zero_sub, one_mul] at hd

/-- Explicit $\lambda$-derivative $\partial_\lambda \mathcal{D}_r(\lambda) = -(k - \sigma)$. -/
theorem deriv_tailSymbol (ω σ : ℝ) (k : ℕ) (r : ℤ) (lam : ℝ) :
    _root_.deriv (tailSymbol ω σ k r) lam = -((k : ℝ) - σ) :=
  (hasDerivAt_tailSymbol ω σ k r lam).deriv

theorem deriv_tailSymbol_ne_zero {ω σ : ℝ} {k : ℕ} (hkσ : σ < (k : ℝ)) (r : ℤ) (lam : ℝ) :
    _root_.deriv (tailSymbol ω σ k r) lam ≠ 0 := by
  rw [deriv_tailSymbol]
  linarith

/-- Evaluation $\mathcal{D}_j(\lambda_r^{\mathrm{tail}}) = \omega(\tfrac{1}{j} - \tfrac{1}{r})$
for $j \neq 0$, $k \ge 1$, $r \ge 1$, and $k \neq \sigma$. -/
theorem tailSymbol_lambdaTail_eq {ω σ : ℝ} {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hkσ : (k : ℝ) ≠ σ) {j : ℤ} (hj : j ≠ 0) :
    tailSymbol ω σ k j (lambdaTail ω σ k r) = ω * ((j : ℝ)⁻¹ - (r : ℝ)⁻¹) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hks0 : (k : ℝ) - σ ≠ 0 := sub_ne_zero.mpr hkσ
  rw [tailSymbol_def, OmegaSymbol_apply hj, lambdaTail_def]
  field_simp
  ring

/-- Sharp lower bound on the complement of mode $r \ge 2k$:
$|\mathcal{D}_j(\lambda_r^{\mathrm{tail}})| \ge \frac{|\omega|}{r(r + 1)}$ for all $j \ge 2k$
with $j \neq r$. -/
theorem abs_tailSymbol_lambdaTail_ge {ω σ : ℝ} {k r : ℕ} (hk : 1 ≤ k) (hkσ : (k : ℝ) ≠ σ)
    (hr : 2 * k ≤ r) {j : ℤ} (hj : (2 * k : ℤ) ≤ j) (hjr : j ≠ (r : ℤ)) :
    |ω| / ((r : ℝ) * ((r : ℝ) + 1)) ≤ |tailSymbol ω σ k j (lambdaTail ω σ k r)| := by
  have hr1 : 1 ≤ r := by omega
  have hj0 : j ≠ 0 := by omega
  rw [tailSymbol_lambdaTail_eq hk hr1 hkσ hj0, abs_mul]
  have hrr : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
  have hjr' : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : (2 : ℤ) ≤ j)
  have hj_pos : (0 : ℝ) < j := by linarith
  have hr_pos : (0 : ℝ) < r := by linarith
  have hgap : 1 / ((r : ℝ) * ((r : ℝ) + 1)) ≤ |(j : ℝ)⁻¹ - (r : ℝ)⁻¹| := by
    rcases lt_or_gt_of_ne hjr with hlt | hgt
    · have hle : (j : ℝ) ≤ (r : ℝ) - 1 := by exact_mod_cast (by omega : j ≤ (r : ℤ) - 1)
      have hdiff : 0 < (j : ℝ)⁻¹ - (r : ℝ)⁻¹ :=
        sub_pos.mpr (inv_strictAnti₀ hj_pos (by exact_mod_cast hlt))
      rw [abs_of_pos hdiff, inv_sub_inv hj_pos.ne' hr_pos.ne',
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * ((j : ℝ) * r) = (j : ℝ) * r := by ring
        _ ≤ ((r : ℝ) + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
        _ ≤ (((r : ℝ) - j) * ((r : ℝ) + 1)) * r :=
            mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_left (by linarith) (by linarith)) hr_pos.le
        _ = ((r : ℝ) - j) * ((r : ℝ) * ((r : ℝ) + 1)) := by ring
    · have hle : (r : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : (r : ℤ) + 1 ≤ j)
      have hdiff : (j : ℝ)⁻¹ - (r : ℝ)⁻¹ < 0 :=
        sub_neg.mpr (inv_strictAnti₀ hr_pos (by exact_mod_cast hgt))
      rw [abs_of_neg hdiff, neg_sub, inv_sub_inv hr_pos.ne' hj_pos.ne',
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (j : ℝ) ≤ ((j : ℝ) - r) * ((r : ℝ) + 1) := by nlinarith
      calc 1 * ((r : ℝ) * j) = (j : ℝ) * r := by ring
        _ ≤ (((j : ℝ) - r) * ((r : ℝ) + 1)) * r := mul_le_mul_of_nonneg_right h1 hr_pos.le
        _ = ((j : ℝ) - r) * ((r : ℝ) * ((r : ℝ) + 1)) := by ring
  calc |ω| / ((r : ℝ) * ((r : ℝ) + 1))
      = |ω| * (1 / ((r : ℝ) * ((r : ℝ) + 1))) := by ring
    _ ≤ |ω| * |(j : ℝ)⁻¹ - (r : ℝ)⁻¹| := mul_le_mul_of_nonneg_left hgap (abs_nonneg ω)

/-- Exact infimum formula $\inf_{j \ge 2k,\, j \neq r} |\mathcal{D}_j(\lambda_r^{\mathrm{tail}})|
= \frac{|\omega|}{r(r + 1)}$ (`prop:tail-bif`). -/
theorem iInf_abs_tailSymbol_lambdaTail {ω σ : ℝ} {k r : ℕ} (hk : 1 ≤ k) (hkσ : (k : ℝ) ≠ σ)
    (hr : 2 * k ≤ r) :
    (⨅ j : {j : ℤ // (2 * k : ℤ) ≤ j ∧ j ≠ (r : ℤ)},
      |tailSymbol ω σ k j.1 (lambdaTail ω σ k r)|) = |ω| / ((r : ℝ) * ((r : ℝ) + 1)) := by
  have hr1 : 1 ≤ r := by omega
  let j₀ : {j : ℤ // (2 * k : ℤ) ≤ j ∧ j ≠ (r : ℤ)} := ⟨(r : ℤ) + 1, by omega, by omega⟩
  have hj₀_val :
      |tailSymbol ω σ k j₀.1 (lambdaTail ω σ k r)| = |ω| / ((r : ℝ) * ((r : ℝ) + 1)) := by
    rw [tailSymbol_lambdaTail_eq hk hr1 hkσ (by omega : j₀.1 ≠ 0), abs_mul]
    have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hj₀r : (j₀.1 : ℝ) = (r : ℝ) + 1 := by simp [j₀]
    rw [hj₀r, abs_of_neg (sub_neg.mpr (inv_strictAnti₀ (by linarith) (by linarith))), neg_sub,
      inv_sub_inv (by linarith) (by linarith)]
    field_simp
    ring
  have : Nonempty {j : ℤ // (2 * k : ℤ) ≤ j ∧ j ≠ (r : ℤ)} := ⟨j₀⟩
  refine le_antisymm ?_ (le_ciInf fun j ↦ abs_tailSymbol_lambdaTail_ge hk hkσ hr j.2.1 j.2.2)
  have hbdd : BddBelow (Set.range fun j : {j : ℤ // (2 * k : ℤ) ≤ j ∧ j ≠ (r : ℤ)} ↦
      |tailSymbol ω σ k j.1 (lambdaTail ω σ k r)|) :=
    ⟨0, fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _⟩
  exact (ciInf_le hbdd j₀).trans_eq hj₀_val

/-- Every $2 \times 2$ block $M^{(q)}(\lambda_r^{\mathrm{tail}})$ ($1 \le q < k$) is non-singular
for $\omega < 0$, $\sigma \in \{0, 1\}$, $k > \sigma$, and $r \ge 2k$. -/
theorem det_blockMatrix_lambdaTail_ne_zero {ω σ : ℝ} {k r : ℕ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hkσ : σ < (k : ℝ)) (hr : 2 * k ≤ r)
    {q : ℕ} (hq : 1 ≤ q) (hqk : q < k) :
    (blockMatrix ω σ k q (lambdaTail ω σ k r)).det ≠ 0 := by
  have hord := lambdaMinus_lt_lambdaTail_le_lt_lambdaInf_le_lambdaPlus hω hσ hq hqk hkσ hr
  have hP_neg : quadPn ω σ k q (lambdaTail ω σ k r) < 0 :=
    (quadPn_lt_zero_iff hω hσ hq hqk _).mpr ⟨lt_of_lt_of_le hord.1 hord.2.1,
      lt_of_lt_of_le hord.2.2.1 hord.2.2.2⟩
  rw [det_blockMatrix_eq_neg_sq_mul_quadPn hq hqk]
  have hkq : (q : ℝ) < k := by exact_mod_cast hqk
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr hkq.ne'))) hP_neg.ne

/-- Fredholm index-zero and Lyapunov–Schmidt invertibility of $L(\lambda_r^{\mathrm{tail}})$
with one-dimensional kernel $\mathrm{span}_{\mathbb{R}}\{e^{irx}\}$ (`prop:tail-bif`). -/
theorem fredholm_linOp_lambdaTail {s : ℝ} (hs : 3 / 2 < s) {ω σ : ℝ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) {k r : ℕ} (hk : 1 ≤ k) (hkσ : σ < (k : ℝ)) (hr : 2 * k ≤ r) :
    let Lr := linOp hs ω σ k hk (lambdaTail ω σ k r)
    let vStar : Xs s := modeXs s (r : ℤ) (by exact_mod_cast (by omega : 1 ≤ r))
    let Yr := realL2OrthXs (by linarith) (LinearMap.ker (Lr : Xs s →ₗ[ℝ] Xs s))
    vStar ≠ 0 ∧ LinearMap.ker (Lr : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {vStar} ∧
      Module.finrank ℝ (LinearMap.ker (Lr : Xs s →ₗ[ℝ] Xs s)) = 1 ∧
      LinearMap.range (Lr : Xs s →ₗ[ℝ] Xs s) = Yr ∧
      Yr = LinearMap.ker (realL2DualXs (by linarith) vStar : Xs s →ₗ[ℝ] ℝ) ∧
      IsClosed (LinearMap.range (Lr : Xs s →ₗ[ℝ] Xs s) : Set (Xs s)) ∧
      Module.rank ℝ (Xs s ⧸ LinearMap.range (Lr : Xs s →ₗ[ℝ] Xs s)) = 1 ∧
      Lr.IsFredholm ∧ Lr.index = 0 ∧
      ∃ hMap : Set.MapsTo Lr Yr Yr, (Lr.restrict hMap).IsInvertible := by
  have hlam : 0 < lambdaTail ω σ k r := lambdaTail_pos hω hk hkσ (by omega)
  have htail0 : tailSymbol ω σ k (r : ℤ) (lambdaTail ω σ k r) = 0 :=
    tailSymbol_lambdaTail (by omega) (by omega) hkσ.ne'
  have hγ : 0 < |ω| / ((r : ℝ) * ((r : ℝ) + 1)) := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    exact div_pos (abs_pos.mpr hω.ne) (by positivity)
  have hgap : ∃ γ > 0, ∀ j : ℤ, (2 * k : ℤ) ≤ j → j ≠ (r : ℤ) →
      γ ≤ |tailSymbol ω σ k j (lambdaTail ω σ k r)| :=
    ⟨|ω| / ((r : ℝ) * ((r : ℝ) + 1)), hγ,
      fun j hj hjr ↦ abs_tailSymbol_lambdaTail_ge hk hkσ.ne' hr hj hjr⟩
  exact fredholm_of_tailSingular hs ω σ hk hlam hkσ.ne' hr htail0
    (fun q hq hqk ↦ det_blockMatrix_lambdaTail_ne_zero hω hσ hkσ hr hq hqk) hgap

/-- Verification of `Bifurcation.IsCrandallRabinowitzAt` at $(\lambda_r^{\mathrm{tail}}, 0)$ along
$v^* = e^{irx}$ (`prop:tail-bif`). -/
theorem isCrandallRabinowitzAt_lambdaTail {s : ℝ} (hs : 3 / 2 < s) {ω σ : ℝ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) {k r : ℕ} (hk : 1 ≤ k) (hkσ : σ < (k : ℝ)) (hr : 2 * k ≤ r) :
    let vStar : Xs s := modeXs s (r : ℤ) (by exact_mod_cast (by omega : 1 ≤ r))
    Bifurcation.IsCrandallRabinowitzAt
      (fun q : ℝ × Xs s ↦ twMapBif hs ω σ k (q.1, trivialWave s k hk q.1 + q.2))
      (lambdaTail ω σ k r) vStar := by
  intro vStar
  have hlam : 0 < lambdaTail ω σ k r := lambdaTail_pos hω hk hkσ (by omega)
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨hvStar_ne, hker, -, hrange_Yr, hYr_eq, -⟩ :=
    fredholm_linOp_lambdaTail hs hω hσ hk hkσ hr
  obtain ⟨hF_an, hsp, hdsp⟩ := deriv_spatialFDeriv_shifted_twMap hs ω σ hk hlam
  have htriv : ∀ᶠ lam in 𝓝 (lambdaTail ω σ k r),
      twMapBif hs ω σ k (lam, trivialWave s k hk lam + 0) = 0 := by
    filter_upwards [Ioi_mem_nhds hlam] with lam hlam'
    rw [add_zero, twMapBif_apply]
    exact travelingWaveMap_trivialWave hs ω σ hk hlam'
  refine Bifurcation.IsCrandallRabinowitzAt.of_continuousLinear_dual
    (hF_an.contDiffAt.of_le le_top) htriv hvStar_ne (by rw [hsp]; exact hker)
    (ℓ := realL2DualXs hs0 vStar) (by rw [hsp, hrange_Yr, hYr_eq]) ?_
  rw [hdsp, realL2DualXs_apply, linOpDeriv_modeXs_tail hs σ hk (by exact_mod_cast hr), map_smul,
    smul_apply, smul_eq_mul, realL2InnerXs_modeXs_right_tail hs0]
  simp only [coe_modeXs, coeff_modeVec, ↓reduceIte, Complex.one_re, mul_one]
  linarith

/-- Vanishing of the quadratic-form pairing
$\langle D_\Phi^2 \mathcal{C}_\sigma(\Phi_0(\lambda_r^{\mathrm{tail}}))[e^{irx}, e^{irx}],
e^{irx} \rangle_{\mathbb{R}} = 0$ for $r \ge 2k$ (`prop:tail-bif`). -/
theorem realL2InnerXs_fderiv_fderiv_cubic_modeXs_eq_zero {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 2 * k ≤ r) {lam : ℝ} (hlam : 0 < lam) :
    let vStar : Xs s := modeXs s (r : ℤ) (by exact_mod_cast (by omega : 1 ≤ r))
    let Fshift : ℝ × Xs s → Xs s := fun q ↦ twMapBif hs ω σ k (q.1, trivialWave s k hk q.1 + q.2)
    realL2InnerXs (by linarith)
      (fderiv ℝ (fderiv ℝ Fshift) (lam, 0) (0, vStar) (0, vStar)) vStar = 0 := by
  intro vStar Fshift
  have hs0 : 0 ≤ s := by linarith
  have hr1 : 1 ≤ (r : ℤ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hk1 : 1 ≤ (k : ℤ) := by exact_mod_cast hk
  rw [fderiv_fderiv_shifted_twMap hs ω σ hk hlam vStar, map_smul, smul_apply, smul_eq_mul,
    realL2InnerXs_modeXs_right_tail hs0 _ hr1]
  let ek : Xs s := modeXs s (k : ℤ) hk1
  have hv_mem : (vStar : CircleSobolev s ℂ) ∈ HPlus s := mem_HPlus_of_mem_Xs vStar.2
  have hek_mem : (ek : CircleSobolev s ℂ) ∈ HPlus s := mem_HPlus_of_mem_Xs ek.2
  have h1 : (cubicTrilinearOp hs σ vStar.1 vStar.1 ek.1).coeff (r : ℤ) = 0 := by
    refine coeff_cubicTrilinearOp_eq_zero_of_forall_ne hs σ hv_mem hv_mem hek_mem hr1
      fun i j l _ _ _ hm ↦ ?_
    by_contra hne
    push Not at hne
    have hi : i = (r : ℤ) := by by_contra h'; apply hne.1; simp [vStar, h']
    have hj : j = (r : ℤ) := by by_contra h'; apply hne.2.1; simp [vStar, h']
    have hl : l = (k : ℤ) := by by_contra h'; apply hne.2.2; simp [ek, h']
    omega
  have h2 : (cubicTrilinearOp hs σ vStar.1 ek.1 vStar.1).coeff (r : ℤ) = 0 := by
    refine coeff_cubicTrilinearOp_eq_zero_of_forall_ne hs σ hv_mem hek_mem hv_mem hr1
      fun i j l _ _ _ hm ↦ ?_
    by_contra hne
    push Not at hne
    have hi : i = (r : ℤ) := by by_contra h'; apply hne.1; simp [vStar, h']
    have hj : j = (k : ℤ) := by by_contra h'; apply hne.2.1; simp [ek, h']
    have hl : l = (r : ℤ) := by by_contra h'; apply hne.2.2; simp [vStar, h']
    omega
  have h3 : (cubicTrilinearOp hs σ ek.1 vStar.1 vStar.1).coeff (r : ℤ) = 0 := by
    refine coeff_cubicTrilinearOp_eq_zero_of_forall_ne hs σ hek_mem hv_mem hv_mem hr1
      fun i j l _ _ _ hm ↦ ?_
    by_contra hne
    push Not at hne
    have hi : i = (k : ℤ) := by by_contra h'; apply hne.1; simp [ek, h']
    have hj : j = (r : ℤ) := by by_contra h'; apply hne.2.1; simp [vStar, h']
    have hl : l = (r : ℤ) := by by_contra h'; apply hne.2.2; simp [vStar, h']
    omega
  simp only [Submodule.coe_add, CircleSobolev.coeff_add, Pi.add_apply, coe_cubicTrilinearXs]
  rw [h1, h2, h3]
  simp

/-- **Tail bifurcations (`prop:tail-bif`)**: for $s > 3/2$, $\omega < 0$, $\sigma \in \{0, 1\}$,
$k \ge 1$ with $k > \sigma$, and any $r \ge 2k$, $\lambda_r^{\mathrm{tail}}$ is a simple Fredholm
bifurcation value with kernel $\mathrm{span}_{\mathbb{R}}\{e^{irx}\}$ and a unique local
real-analytic bifurcating branch in $(0, \infty) \times X^s$ with $\lambda'(0) = 0$ and
$w(\alpha) = O_{X^s}(\alpha^2)$. -/
theorem tail_bifurcation_branch {s : ℝ} (hs : 3 / 2 < s) {ω σ : ℝ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) {k r : ℕ} (hk : 1 ≤ k) (hkσ : σ < (k : ℝ)) (hr : 2 * k ≤ r) :
    let lam_r := lambdaTail ω σ k r
    let Lr := linOp hs ω σ k hk lam_r
    let vStar : Xs s := modeXs s (r : ℤ) (by exact_mod_cast (by omega : 1 ≤ r))
    tailSymbol ω σ k (r : ℤ) lam_r = 0 ∧
      _root_.deriv (tailSymbol ω σ k (r : ℤ)) lam_r = -((k : ℝ) - σ) ∧
      _root_.deriv (tailSymbol ω σ k (r : ℤ)) lam_r ≠ 0 ∧
      realL2InnerXs (by linarith) vStar vStar = 1 ∧
      LinearMap.ker (Lr : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {vStar} ∧
      Lr.IsFredholm ∧ Lr.index = 0 ∧
      Bifurcation.IsCrandallRabinowitzAt
        (fun q : ℝ × Xs s ↦ twMapBif hs ω σ k (q.1, trivialWave s k hk q.1 + q.2))
        lam_r vStar ∧
      Bifurcation.IsBifurcationPointAlong (twMapBif hs ω σ k) (trivialWave s k hk) lam_r ∧
      ∃ α₀ > (0 : ℝ), ∃ W : Set (ℝ × Xs s), IsOpen W ∧
        (lam_r, trivialWave s k hk lam_r) ∈ W ∧ (∀ q ∈ W, 0 < q.1) ∧
        ∃ (lamCurve : ℝ → ℝ) (wCurve : ℝ → Xs s),
          AnalyticOnNhd ℝ lamCurve (Ioo (-α₀) α₀) ∧
          AnalyticOnNhd ℝ wCurve (Ioo (-α₀) α₀) ∧
          (∀ α ∈ Ioo (-α₀) α₀, 0 < lamCurve α) ∧
          lamCurve 0 = lam_r ∧ wCurve 0 = 0 ∧ _root_.deriv lamCurve 0 = 0 ∧
          (∀ α ∈ Ioo (-α₀) α₀, realL2InnerXs (by linarith) (wCurve α) vStar = 0) ∧
          (∃ C ≥ (0 : ℝ), ∀ α ∈ Ioo (-α₀) α₀, ‖wCurve α‖ ≤ C * α ^ 2) ∧
          (∀ α ∈ Ioo (-α₀) α₀, α ≠ 0 →
            trivialWave s k hk (lamCurve α) + α • vStar + wCurve α ≠
              trivialWave s k hk (lamCurve α)) ∧
          (∀ α ∈ Ioo (-α₀) α₀,
            (lamCurve α, trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) ∈ W ∧
            travelingWaveMap hs ω σ k
              (trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) (lamCurve α) = 0) ∧
          (∀ α ∈ Ioo (-α₀) α₀,
            waveSpeed ω σ k (lamCurve α) = ω / (k : ℝ) - lamCurve α * ((k : ℝ) - σ)) ∧
          {q ∈ W | travelingWaveMap hs ω σ k q.2 q.1 = 0} =
            {q ∈ W | q.2 = trivialWave s k hk q.1} ∪
              (fun α : ℝ ↦ (lamCurve α,
                trivialWave s k hk (lamCurve α) + α • vStar + wCurve α)) '' Ioo (-α₀) α₀ := by
  intro lam_r Lr vStar
  have hs0 : 0 ≤ s := by linarith
  have hlam : 0 < lam_r := lambdaTail_pos hω hk hkσ (by omega)
  have hr1 : 1 ≤ (r : ℤ) := by exact_mod_cast (by omega : 1 ≤ r)
  have htail0 : tailSymbol ω σ k (r : ℤ) lam_r = 0 :=
    tailSymbol_lambdaTail (by omega) (by omega) hkσ.ne'
  have hv_norm1 : realL2InnerXs hs0 vStar vStar = 1 := by
    rw [realL2InnerXs_modeXs_right_tail hs0 _ hr1]
    simp [vStar]
  have hvStar_ne : vStar ≠ 0 := modeXs_ne_zero s (r : ℤ) hr1
  obtain ⟨-, hker, -, hrange_Yr, hYr_eq, -, -, hfred, hidx, -⟩ :=
    fredholm_linOp_lambdaTail hs hω hσ hk hkσ hr
  have hCR := isCrandallRabinowitzAt_lambdaTail hs hω hσ hk hkσ hr
  let Z : Submodule ℝ (Xs s) := LinearMap.ker (realL2DualXs hs0 vStar : Xs s →ₗ[ℝ] ℝ)
  have hZ_cl : IsClosed (Z : Set (Xs s)) := isClosed_ker_realL2DualXs hs0 vStar
  have hZ_compl : IsCompl (Submodule.span ℝ {vStar}) Z :=
    isCompl_span_ker_realL2DualXs hs0 hvStar_ne
  have hF_an : AnalyticAt ℝ (twMapBif hs ω σ k) (lam_r, trivialWave s k hk lam_r) :=
    analyticAt_twMapBif hs ω σ k _
  have hγ_an : AnalyticAt ℝ (trivialWave s k hk) lam_r := analyticAt_trivialWave s k hk hlam
  have hγ_sol : ∀ᶠ lam in 𝓝 lam_r, twMapBif hs ω σ k (lam, trivialWave s k hk lam) = 0 := by
    filter_upwards [Ioi_mem_nhds hlam] with lam hlam'
    rw [twMapBif_apply]
    exact travelingWaveMap_trivialWave hs ω σ hk hlam'
  obtain ⟨α₁, hα₁, W₁, hW₁_open, hmemW₁, lamCurve, zCurve, hlam_an, -, hw_an, hlam0, -,
      ⟨C, hC, hquad⟩, hne_dir, hbr₁, hbif, hset₁, hderiv_formula⟩ :=
    Bifurcation.exists_analyticOnNhd_crandallRabinowitz_along hF_an hγ_an hγ_sol hCR
      hZ_cl hZ_compl
  let wCurve : ℝ → Xs s := fun α ↦ α • (zCurve α : Xs s)
  have hsp := (deriv_spatialFDeriv_shifted_twMap hs ω σ hk hlam).2.1
  have hd_lam0 : _root_.deriv lamCurve 0 = 0 := by
    have hker_dual : LinearMap.ker (realL2DualXs hs0 vStar : Xs s →ₗ[ℝ] ℝ) =
        (spatialFDeriv (𝕜 := ℝ)
          (fun q : ℝ × Xs s ↦ twMapBif hs ω σ k (q.1, trivialWave s k hk q.1 + q.2))
          0 lam_r).range := by
      rw [hsp, hrange_Yr, hYr_eq]
    rw [hderiv_formula (realL2DualXs hs0 vStar) hker_dual, realL2DualXs_apply,
      realL2InnerXs_fderiv_fderiv_cubic_modeXs_eq_zero hs ω σ hk hr hlam, neg_zero, zero_div]
  have hw_orth : ∀ α, realL2InnerXs hs0 (wCurve α) vStar = 0 := fun α ↦ by
    have hzZ : realL2DualXs hs0 vStar (zCurve α : Xs s) = 0 := (zCurve α).2
    rw [realL2DualXs_apply] at hzZ
    simp only [wCurve, map_smul, smul_apply, smul_eq_mul, hzZ, mul_zero]
  have hlam_pos_nhds : ∀ᶠ α in 𝓝 (0 : ℝ), 0 < lamCurve α :=
    ((hlam_an.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hα₁, hα₁⟩)).eventually (lt_mem_nhds
        (by rw [hlam0]; exact hlam)))
  obtain ⟨α₀, hα₀, hα₀_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hα₁, hα₁⟩) hlam_pos_nhds)
  have hIoo_sub : Ioo (-α₀) α₀ ⊆ Ioo (-α₁) α₁ := fun α hα ↦
    (hα₀_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])).1
  have hlam_pos : ∀ α ∈ Ioo (-α₀) α₀, 0 < lamCurve α := fun α hα ↦
    (hα₀_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])).2
  let φ : ℝ × Xs s → ℝ := fun q ↦ realL2DualXs hs0 vStar (q.2 - trivialWave s k hk q.1)
  have hW_pos_open : IsOpen (W₁ ∩ {q : ℝ × Xs s | 0 < q.1}) :=
    hW₁_open.inter (isOpen_Ioi.preimage continuous_fst)
  have hcont_φ : ContinuousOn φ (W₁ ∩ {q : ℝ × Xs s | 0 < q.1}) := by
    have h1 : ContinuousOn (fun q : ℝ × Xs s ↦ q.2 - trivialWave s k hk q.1)
        (W₁ ∩ {q : ℝ × Xs s | 0 < q.1}) := by
      refine continuousOn_snd.sub ?_
      refine ContinuousOn.comp (t := Ioi (0 : ℝ)) ?_ continuousOn_fst (fun _ hq ↦ hq.2)
      intro lam hlam'
      exact (analyticAt_trivialWave s k hk hlam').continuousAt.continuousWithinAt
    exact (realL2DualXs hs0 vStar).continuous.continuousOn.comp h1 (fun _ _ ↦ Set.mem_univ _)
  let W : Set (ℝ × Xs s) := (W₁ ∩ {q : ℝ × Xs s | 0 < q.1}) ∩ {q | φ q ∈ Ioo (-α₀) α₀}
  have hW_open : IsOpen W := hcont_φ.isOpen_inter_preimage hW_pos_open isOpen_Ioo
  have hmemW : (lam_r, trivialWave s k hk lam_r) ∈ W := by
    refine ⟨⟨hmemW₁, hlam⟩, ?_⟩
    change φ (lam_r, trivialWave s k hk lam_r) ∈ Ioo (-α₀) α₀
    simp only [φ, sub_self, map_zero]
    exact ⟨neg_neg_of_pos hα₀, hα₀⟩
  have hφ_curve (α : ℝ) : φ (lamCurve α,
      trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) = α := by
    have hdiff : trivialWave s k hk (lamCurve α) + α • vStar + wCurve α -
        trivialWave s k hk (lamCurve α) = α • vStar + wCurve α := by abel
    change realL2DualXs hs0 vStar (trivialWave s k hk (lamCurve α) + α • vStar + wCurve α -
        trivialWave s k hk (lamCurve α)) = α
    rw [hdiff, map_add, map_smul, smul_eq_mul, realL2DualXs_apply, realL2DualXs_apply,
      hv_norm1, hw_orth α, mul_one, add_zero]
  have hbr : ∀ α ∈ Ioo (-α₀) α₀,
      (lamCurve α, trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) ∈ W ∧
      travelingWaveMap hs ω σ k
        (trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) (lamCurve α) = 0 := by
    intro α hα
    have h1 := hbr₁ α (hIoo_sub hα)
    refine ⟨⟨⟨h1.1, hlam_pos α hα⟩, ?_⟩, by simpa [twMapBif_apply] using h1.2⟩
    change φ _ ∈ Ioo (-α₀) α₀
    rw [hφ_curve α]
    exact hα
  refine ⟨htail0, deriv_tailSymbol ω σ k (r : ℤ) lam_r,
    deriv_tailSymbol_ne_zero hkσ (r : ℤ) lam_r,
    hv_norm1, hker, hfred, hidx, hCR, hbif, α₀, hα₀, W, hW_open, hmemW, fun q hq ↦ hq.1.2,
    lamCurve, wCurve, hlam_an.mono hIoo_sub, hw_an.mono hIoo_sub, hlam_pos, hlam0,
    by simp [wCurve], hd_lam0, fun α _ ↦ hw_orth α,
    ⟨C, hC, fun α hα ↦ hquad α (hIoo_sub hα)⟩, ?_, hbr,
    fun α _ ↦ waveSpeed_def ω σ k (lamCurve α), ?_⟩
  · intro α hα hne0 heq
    have h0 : α • vStar + wCurve α = 0 := by
      have h' := congrArg (fun u : Xs s ↦ u - trivialWave s k hk (lamCurve α)) heq
      simpa [add_assoc] using h'
    exact hne_dir α (hIoo_sub hα) hne0 h0
  · ext ⟨a, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hqW, hF0⟩
      have hmem₁ : (a, y) ∈ {q ∈ W₁ | twMapBif hs ω σ k q = 0} :=
        ⟨hqW.1.1, by simpa [twMapBif_apply] using hF0⟩
      rw [hset₁] at hmem₁
      rcases hmem₁ with ⟨_, hy⟩ | ⟨α, -, hpair⟩
      · exact Or.inl ⟨hqW, hy⟩
      · have hα_in : α ∈ Ioo (-α₀) α₀ := by
          have hφ_eq := congrArg φ hpair
          rw [hφ_curve α] at hφ_eq
          exact hφ_eq ▸ hqW.2
        exact Or.inr ⟨α, hα_in, hpair⟩
    · rintro (⟨hqW, hy⟩ | ⟨α, hα, hpair⟩)
      · exact ⟨hqW, hy ▸ travelingWaveMap_trivialWave hs ω σ hk hqW.1.2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact hbr α hα

/-! ### 2. The Case $k = 1$, $\sigma = 0$ (`cor:k1`) -/

/-- Explicit evaluation $\lambda_r^{\mathrm{tail}} = -\omega \frac{r - 1}{r}$ for $k = 1$,
$\sigma = 0$. -/
theorem lambdaTail_zero_one (ω : ℝ) (r : ℕ) :
    lambdaTail ω 0 1 r = -ω * (((r : ℝ) - 1) / (r : ℝ)) := by
  rw [lambdaTail_def]
  push_cast
  ring

/-- Explicit evaluation $\lambda_\infty = -\omega$ for $k = 1$, $\sigma = 0$. -/
theorem lambdaInf_zero_one (ω : ℝ) : lambdaInf ω 0 1 = -ω := by
  rw [lambdaInf_def]
  norm_num

/-- Convergence $\lambda_r^{\mathrm{tail}} \to -\omega$ as $r \to \infty$ for $k = 1$,
$\sigma = 0$. -/
theorem tendsto_lambdaTail_zero_one (ω : ℝ) :
    Tendsto (lambdaTail ω 0 1) atTop (𝓝 (-ω)) := by
  simpa [lambdaInf_zero_one ω] using tendsto_lambdaTail_lambdaInf ω 0 1

/-- Kernel characterization for $k = 1$, $\sigma = 0$, and $\lambda > 0$:
$\ker L(\lambda) \neq \{0\}$ iff $\lambda = \lambda_r^{\mathrm{tail}}$ for some $r \ge 2$
(`cor:k1`). -/
theorem ker_linOp_k1_sigma0_ne_bot_iff {s : ℝ} (hs : 3 / 2 < s) (ω : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (linOp hs ω 0 1 le_rfl lam : Xs s →ₗ[ℝ] Xs s).ker ≠ ⊥ ↔
      ∃ r : ℕ, 2 ≤ r ∧ lam = lambdaTail ω 0 1 r := by
  constructor
  · intro hker
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hu_eq : linOp hs ω 0 1 le_rfl lam u = 0 := hu_mem
    have hex_m : ∃ m : ℤ, (u : CircleSobolev s ℂ).coeff m ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu_ne (Subtype.ext (CircleSobolev.ext (funext hall)))
    obtain ⟨m, hm_ne⟩ := hex_m
    have hm1 : 1 ≤ m := by
      by_contra hm0
      exact hm_ne (u.2.1 m (by omega))
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt
    · exfalso
      have hre : (((linOp hs ω 0 1 le_rfl lam u : Xs s) : CircleSobolev s ℂ).coeff 1).re = 0 := by
        rw [hu_eq]
        simp
      have hre' := re_coeff_linOp_carrier hs ω 0 le_rfl lam u
      change (((linOp hs ω 0 1 le_rfl lam u : Xs s) : CircleSobolev s ℂ).coeff 1).re =
          (-2 * lam * (((1 : ℕ) : ℝ) - 0)) * ((u : CircleSobolev s ℂ).coeff 1).re at hre'
      rw [hre'] at hre
      have hre0 : ((u : CircleSobolev s ℂ).coeff 1).re = 0 :=
        (mul_eq_zero.mp hre).resolve_left (by norm_num; exact hlam.ne')
      apply hm_ne
      rw [coeff_eq_ofReal_re_of_mem_Xs u.2 1, hre0, Complex.ofReal_zero]
    · have hm2 : (2 * 1 : ℤ) ≤ m := by omega
      have hre : (((linOp hs ω 0 1 le_rfl lam u : Xs s) : CircleSobolev s ℂ).coeff m).re = 0 := by
        rw [hu_eq]
        simp
      rw [re_coeff_linOp_tail hs ω 0 le_rfl lam u hm2] at hre
      have hsym0 : tailSymbol ω 0 1 m lam = 0 := by
        refine (mul_eq_zero.mp hre).resolve_right fun hu_re ↦ hm_ne ?_
        rw [coeff_eq_ofReal_re_of_mem_Xs u.2 m, hu_re, Complex.ofReal_zero]
      refine ⟨m.toNat, by omega, ?_⟩
      rw [← show ((m.toNat : ℕ) : ℤ) = m by omega] at hsym0
      exact (tailSymbol_eq_zero_iff (k := 1) (r := m.toNat) one_ne_zero (by omega)
        (by norm_num) lam).mp hsym0
  · rintro ⟨r, hr, rfl⟩
    intro hbot
    have hr1 : 1 ≤ (r : ℤ) := by omega
    have hmem : modeXs s (r : ℤ) hr1 ∈ (linOp hs ω 0 1 le_rfl (lambdaTail ω 0 1 r) :
        Xs s →ₗ[ℝ] Xs s).ker := by
      change linOp hs ω 0 1 le_rfl (lambdaTail ω 0 1 r) (modeXs s (r : ℤ) hr1) = 0
      rw [linOp_modeXs_tail hs ω 0 le_rfl (lambdaTail ω 0 1 r) (by exact_mod_cast (by omega :
        2 * 1 ≤ r)), tailSymbol_lambdaTail one_ne_zero (by omega) (by norm_num), zero_smul]
    rw [hbot, Submodule.mem_bot] at hmem
    exact modeXs_ne_zero s (r : ℤ) hr1 hmem

/-- Spectral and Fredholm failure at $\lambda_\infty = -\omega$ for $k = 1$, $\sigma = 0$
(`cor:k1`). -/
theorem ker_linOp_k1_sigma0_neg_omega {s : ℝ} (hs : 3 / 2 < s) {ω : ℝ} (hω : ω < 0) :
    (linOp hs ω 0 1 le_rfl (-ω) : Xs s →ₗ[ℝ] Xs s).ker = ⊥ ∧
      (∀ r : ℤ, (2 * 1 : ℤ) ≤ r →
        tailSymbol ω 0 1 r (-ω) = ω / (r : ℝ) ∧ tailSymbol ω 0 1 r (-ω) ≠ 0) ∧
      ¬ IsClosed (LinearMap.range (linOp hs ω 0 1 le_rfl (-ω) : Xs s →ₗ[ℝ] Xs s) : Set (Xs s)) ∧
      ¬ (linOp hs ω 0 1 le_rfl (-ω)).IsFredholm := by
  have hlim : tailLimitSymbol ω 0 1 (-ω) = 0 := by
    rw [← lambdaInf_zero_one ω]
    exact tailLimitSymbol_lambdaInf (by norm_num)
  obtain ⟨htail, -, -, hnot_cl, hnot_fred⟩ :=
    not_isClosed_range_of_tailLimitSymbol_eq_zero hs ω 0 le_rfl hω.ne (-ω) hlim
  refine ⟨?_, htail, hnot_cl, hnot_fred⟩
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hu_eq : linOp hs ω 0 1 le_rfl (-ω) u = 0 := hu
  apply Subtype.ext
  apply CircleSobolev.ext
  funext r
  rw [ZeroMemClass.coe_zero, CircleSobolev.coeff_zero]
  by_cases hr1 : 1 ≤ r
  · rw [coeff_eq_ofReal_re_of_mem_Xs u.2 r]
    rcases eq_or_lt_of_le hr1 with rfl | hr_gt
    · have hre :
          (((linOp hs ω 0 1 le_rfl (-ω) u : Xs s) : CircleSobolev s ℂ).coeff 1).re = 0 := by
        rw [hu_eq]
        simp
      have hre' := re_coeff_linOp_carrier hs ω 0 le_rfl (-ω) u
      change (((linOp hs ω 0 1 le_rfl (-ω) u : Xs s) : CircleSobolev s ℂ).coeff 1).re =
          (-2 * (-ω) * (((1 : ℕ) : ℝ) - 0)) * ((u : CircleSobolev s ℂ).coeff 1).re at hre'
      rw [hre'] at hre
      have hu1 : ((u : CircleSobolev s ℂ).coeff 1).re = 0 :=
        (mul_eq_zero.mp hre).resolve_left (by norm_num; exact hω.ne)
      simp [hu1]
    · have htail_r : (2 * 1 : ℤ) ≤ r := by omega
      have hre :
          (((linOp hs ω 0 1 le_rfl (-ω) u : Xs s) : CircleSobolev s ℂ).coeff r).re = 0 := by
        rw [hu_eq]
        simp
      rw [re_coeff_linOp_tail hs ω 0 le_rfl (-ω) u htail_r] at hre
      have hur : ((u : CircleSobolev s ℂ).coeff r).re = 0 :=
        (mul_eq_zero.mp hre).resolve_left (htail r htail_r).2
      simp [hur]
  · exact u.2.1 r (by omega)

/-- **Full classification for $k = 1$, $\sigma = 0$ (`cor:k1`)**: there are no $2 \times 2$
blocks, the carrier coefficient is $-2\lambda \neq 0$, $\ker L(\lambda) \neq \{0\}$ iff
$\lambda = \lambda_r^{\mathrm{tail}} = -\omega(r - 1)/r$ ($r \ge 2$), every
$\lambda_r^{\mathrm{tail}}$ is a bifurcation value accumulating at $\lambda_\infty = -\omega$,
and at $\lambda_\infty = -\omega$ the operator $L(-\omega)$ has trivial kernel yet non-closed
range and is not Fredholm. -/
theorem linOp_k1_sigma0_classification {s : ℝ} (hs : 3 / 2 < s) {ω : ℝ} (hω : ω < 0) :
    (Finset.Ico 1 1 = ∅ ∧ ∀ q : ℕ, 1 ≤ q → q < 1 → False) ∧
      (∀ lam : ℝ, 0 < lam → -2 * lam * ((1 : ℝ) - 0) = -2 * lam ∧ -2 * lam ≠ 0) ∧
      (∀ lam : ℝ, 0 < lam →
        ((linOp hs ω 0 1 le_rfl lam : Xs s →ₗ[ℝ] Xs s).ker ≠ ⊥ ↔
          ∃ r : ℕ, 2 ≤ r ∧ lam = lambdaTail ω 0 1 r)) ∧
      (∀ r : ℕ, 2 ≤ r →
        lambdaTail ω 0 1 r = -ω * (((r : ℝ) - 1) / (r : ℝ)) ∧
        Bifurcation.IsBifurcationPointAlong (twMapBif hs ω 0 1) (trivialWave s 1 le_rfl)
          (lambdaTail ω 0 1 r)) ∧
      Tendsto (lambdaTail ω 0 1) atTop (𝓝 (-ω)) ∧
      (linOp hs ω 0 1 le_rfl (-ω) : Xs s →ₗ[ℝ] Xs s).ker = ⊥ ∧
      ¬ IsClosed (LinearMap.range (linOp hs ω 0 1 le_rfl (-ω) : Xs s →ₗ[ℝ] Xs s) : Set (Xs s)) ∧
      ¬ (linOp hs ω 0 1 le_rfl (-ω)).IsFredholm := by
  have hk0 : (0 : ℝ) < ((1 : ℕ) : ℝ) := by norm_num
  refine ⟨⟨rfl, fun q hq hq1 ↦ by omega⟩, fun lam hlam ↦ ⟨by ring, by linarith⟩,
    fun _ hlam ↦ ker_linOp_k1_sigma0_ne_bot_iff hs ω hlam, fun r hr ↦ ?_,
    tendsto_lambdaTail_zero_one ω, (ker_linOp_k1_sigma0_neg_omega hs hω).1,
    (ker_linOp_k1_sigma0_neg_omega hs hω).2.2.1, (ker_linOp_k1_sigma0_neg_omega hs hω).2.2.2⟩
  have hbr := tail_bifurcation_branch hs hω (by simp) le_rfl hk0 (by omega : 2 * 1 ≤ r)
  exact ⟨lambdaTail_zero_one ω r, hbr.2.2.2.2.2.2.2.2.1⟩

/-! ### 3. Topological Bifurcation at the Accumulation Point (`rmk:accumulation`) -/

/-- **Topological bifurcation at $\lambda_\infty$ (`rmk:accumulation`)**: for $s > 3/2$,
$\omega < 0$, $\sigma \in \{0, 1\}$, and $k \ge 1$ with $k > \sigma$, the accumulation point
$(\lambda_\infty, \Phi_0(\lambda_\infty))$ of the tail bifurcation values
$\lambda_r^{\mathrm{tail}}$ is a bifurcation point along the trivial branch in $\mathbb{R} \times
X^s$. -/
theorem isBifurcationPointAlong_lambdaInf {s : ℝ} (hs : 3 / 2 < s) {ω σ : ℝ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) {k : ℕ} (hk : 1 ≤ k) (hkσ : σ < (k : ℝ)) :
    Bifurcation.IsBifurcationPointAlong (twMapBif hs ω σ k) (trivialWave s k hk)
      (lambdaInf ω σ k) := by
  rw [Bifurcation.isBifurcationPointAlong_iff_forall_ball]
  have hinf_pos : 0 < lambdaInf ω σ k := lambdaInf_pos hω hk hkσ
  refine ⟨by rw [twMapBif_apply]; exact travelingWaveMap_trivialWave hs ω σ hk hinf_pos,
    fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  have htend_lam : Tendsto (lambdaTail ω σ k) atTop (𝓝 (lambdaInf ω σ k)) :=
    tendsto_lambdaTail_lambdaInf ω σ k
  have htend_triv :
      Tendsto (fun r ↦ trivialWave s k hk (lambdaTail ω σ k r)) atTop
        (𝓝 (trivialWave s k hk (lambdaInf ω σ k))) :=
    (analyticAt_trivialWave s k hk hinf_pos).continuousAt.tendsto.comp htend_lam
  have hev_lam : ∀ᶠ r in atTop, lambdaTail ω σ k r ∈ Metric.ball (lambdaInf ω σ k) (ε / 2) :=
    htend_lam.eventually (Metric.ball_mem_nhds _ hε2)
  have hev_triv : ∀ᶠ r in atTop,
      trivialWave s k hk (lambdaTail ω σ k r) ∈
        Metric.ball (trivialWave s k hk (lambdaInf ω σ k)) (ε / 2) :=
    htend_triv.eventually (Metric.ball_mem_nhds _ hε2)
  obtain ⟨r, hr, hlam_r, htriv_r⟩ :=
    ((eventually_ge_atTop (2 * k)).and (hev_lam.and hev_triv)).exists
  have hbif_r : Bifurcation.IsBifurcationPointAlong (twMapBif hs ω σ k) (trivialWave s k hk)
      (lambdaTail ω σ k r) :=
    (tail_bifurcation_branch hs hω hσ hk hkσ hr).2.2.2.2.2.2.2.2.1
  obtain ⟨-, hball⟩ := Bifurcation.isBifurcationPointAlong_iff_forall_ball.mp hbif_r
  obtain ⟨lam, hlam_ball, Φ, hΦ_ball, hsol, hne⟩ := hball (ε / 2) hε2
  refine ⟨lam, ?_, Φ, ?_, hsol, hne⟩
  · rw [Metric.mem_ball] at hlam_ball hlam_r ⊢
    linarith [dist_triangle lam (lambdaTail ω σ k r) (lambdaInf ω σ k)]
  · rw [Metric.mem_ball] at hΦ_ball htriv_r ⊢
    linarith [dist_triangle Φ (trivialWave s k hk (lambdaTail ω σ k r))
      (trivialWave s k hk (lambdaInf ω σ k))]

/-! ### 4. The Case $\sigma = 1$, $n = 1$: Explicit Vertical Branch (`rmk:spherical-n1`) -/

/-- Diagonal form of the first $2 \times 2$ block $M^{(1)}(\lambda)$ when $\sigma = 1$ and
$k \ge 2$. -/
theorem blockMatrix_one_one (ω : ℝ) {k : ℕ} (hk : 2 ≤ k) (lam : ℝ) :
    blockMatrix ω 1 k 1 lam =
      Matrix.diagonal
        ![((k : ℝ) - 1) * (ω / (k : ℝ) + lam),
          ((k : ℝ) - 1) * (-ω / ((k : ℝ) * (2 * k - 1)) - lam)] := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2k1 : (2 * (k : ℝ) - 1) ≠ 0 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hcast : (((2 * k - 1 : ℕ) : ℤ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Int.cast_natCast, Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · change blockMatrix ω 1 k 1 lam 0 0 = ((k : ℝ) - 1) * (ω / (k : ℝ) + lam)
    rw [blockMatrix_00, OmegaSymbol_apply (by norm_num : ((1 : ℕ) : ℤ) ≠ 0)]
    push_cast
    field
  · change blockMatrix ω 1 k 1 lam 0 1 = 0
    rw [blockMatrix_01]
    simp
  · change blockMatrix ω 1 k 1 lam 1 0 = 0
    rw [blockMatrix_10]
    simp
  · change blockMatrix ω 1 k 1 lam 1 1 =
      ((k : ℝ) - 1) * (-ω / ((k : ℝ) * (2 * k - 1)) - lam)
    rw [blockMatrix_11, OmegaSymbol_apply (by omega : ((2 * k - 1 : ℕ) : ℤ) ≠ 0), hcast]
    field

/-- Integer discriminant identity $Q(k, 1, 1) = (k - 1)^2$. -/
theorem polyDetQInt_one_one (k : ℤ) : polyDetQInt k 1 1 = (k - 1) ^ 2 := by
  rw [polyDetQInt_one]
  ring

/-- Real discriminant identity $Q(k, 1, 1) = (k - 1)^2$. -/
theorem polyDetQ_one_one (k : ℕ) : polyDetQ k 1 1 = ((k : ℝ) - 1) ^ 2 := by
  rw [polyDetQ_one]
  ring

/-- Explicit lower root $\lambda_-^{(1)} = -\frac{\omega}{k(2k - 1)}$ for $\sigma = 1$ and
$k \ge 1$. -/
theorem lambdaMinus_one_one (ω : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    lambdaMinus ω 1 k 1 = -ω / ((k : ℝ) * (2 * k - 1)) := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [lambdaMinus_def, polyDetQ_one_one, Real.sqrt_sq hk1]
  push_cast
  ring

/-- Explicit upper root $\lambda_+^{(1)} = -\frac{\omega}{k}$ for $\sigma = 1$ and $k \ge 1$. -/
theorem lambdaPlus_one_one (ω : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    lambdaPlus ω 1 k 1 = -ω / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h2k1 : (k : ℝ) * 2 - 1 ≠ 0 := by linarith
  rw [lambdaPlus_def, polyDetQ_one_one, Real.sqrt_sq hk1]
  push_cast
  field_simp
  ring

theorem mulVec_blockMatrix_one_one_lambdaMinus (ω : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (blockMatrix ω 1 k 1 (lambdaMinus ω 1 k 1)).mulVec ![0, 1] = 0 := by
  rw [blockMatrix_one_one ω hk, lambdaMinus_one_one ω (by omega)]
  ext i
  fin_cases i <;> simp [Matrix.mulVec_diagonal]

theorem mulVec_blockMatrix_one_one_lambdaPlus (ω : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (blockMatrix ω 1 k 1 (lambdaPlus ω 1 k 1)).mulVec ![1, 0] = 0 := by
  rw [blockMatrix_one_one ω hk, lambdaPlus_one_one ω (by omega), funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
  exact ⟨by ring, by ring⟩

/-- Explicit two-mode vertical family
$\Phi_a(x) = a\,e^{ix} + \sqrt{-\omega / k}\,e^{ikx} \in X^s$ for $\sigma = 1$, $k \ge 1$. -/
def sphericalTwoModeFamily (s : ℝ) (k : ℕ) (hk : 1 ≤ k) (ω a : ℝ) : Xs s :=
  a • modeXs s 1 le_rfl + Real.sqrt (-ω / (k : ℝ)) • modeXs s k (by exact_mod_cast hk)

theorem sphericalTwoModeFamily_def (s : ℝ) (k : ℕ) (hk : 1 ≤ k) (ω a : ℝ) :
    sphericalTwoModeFamily s k hk ω a =
      a • modeXs s 1 le_rfl + Real.sqrt (-ω / (k : ℝ)) • modeXs s k (by exact_mod_cast hk) :=
  (rfl)

@[simp]
theorem coeff_sphericalTwoModeFamily (s : ℝ) {k : ℕ} (hk : 1 ≤ k) (ω a : ℝ) (m : ℤ) :
    ((sphericalTwoModeFamily s k hk ω a : Xs s) : CircleSobolev s ℂ).coeff m =
      (if m = 1 then (a : ℂ) else 0) +
        (if m = (k : ℤ) then (Real.sqrt (-ω / (k : ℝ)) : ℂ) else 0) := by
  rw [sphericalTwoModeFamily_def, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
    CircleSobolev.coeff_add, CircleSobolev.coeff_real_smul, CircleSobolev.coeff_real_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, Complex.real_smul,
    coe_modeXs, coe_modeXs, coeff_modeVec, coeff_modeVec]
  simp only [mul_ite, mul_one, mul_zero]

theorem sphericalTwoModeFamily_zero (s : ℝ) {k : ℕ} (hk : 1 ≤ k) (ω : ℝ) :
    sphericalTwoModeFamily s k hk ω 0 = trivialWave s k hk (-ω / (k : ℝ)) := by
  rw [sphericalTwoModeFamily_def, trivialWave_def, zero_smul, zero_add]

theorem continuousAt_sphericalTwoModeFamily (s : ℝ) {k : ℕ} (hk : 1 ≤ k) (ω a₀ : ℝ) :
    ContinuousAt (sphericalTwoModeFamily s k hk ω) a₀ := by
  rw [funext (sphericalTwoModeFamily_def s k hk ω)]
  exact (continuousAt_id.smul continuousAt_const).add continuousAt_const

/-- Wave speed along the vertical family $\lambda = -\omega / k$ at $\sigma = 1$:
$c(-\omega / k) = \omega$. -/
theorem waveSpeed_sphericalTwoModeFamily (ω : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    waveSpeed ω 1 k (-ω / (k : ℝ)) = ω := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [waveSpeed_def]
  field_simp
  ring

/-- Cubic operator evaluation $\mathcal{C}_1[\Phi_a] = (k - 1)(\sqrt{-\omega / k})^3 e^{ikx}$
for every $k \ge 2$ and $a \in \mathbb{R}$. -/
theorem cubicOpXs_sphericalTwoModeFamily {s : ℝ} (hs : 3 / 2 < s) {k : ℕ} (hk : 1 ≤ k)
    (hk2 : 2 ≤ k) (ω a : ℝ) :
    cubicOpXs hs 1 (sphericalTwoModeFamily s k hk ω a) =
      (((k : ℝ) - 1) * Real.sqrt (-ω / (k : ℝ)) ^ 3) •
        modeXs s k (by exact_mod_cast hk) := by
  let Φ := sphericalTwoModeFamily s k hk ω a
  let B : ℝ := Real.sqrt (-ω / (k : ℝ))
  have hΦ_mem : (Φ : CircleSobolev s ℂ) ∈ HPlus s := mem_HPlus_of_mem_Xs Φ.2
  have hk' : 1 ≤ (k : ℤ) := by exact_mod_cast hk
  have h1k : (1 : ℤ) ≠ (k : ℤ) := by omega
  apply Subtype.ext
  ext m
  simp only [coe_cubicOpXs, cubicOp_def, Submodule.coe_smul, CircleSobolev.coeff_real_smul,
    Pi.smul_apply, Complex.real_smul, coe_modeXs, coeff_modeVec]
  by_cases hm1 : 1 ≤ m
  · rw [coeff_cubicTrilinearOp_apply hs 1 hΦ_mem hΦ_mem hΦ_mem hm1]
    have hcoeff_k : (Φ : CircleSobolev s ℂ).coeff (k : ℤ) = (B : ℂ) := by
      simp [Φ, B, h1k.symm]
    have hvanish : ∀ p : {i : ℤ // 1 ≤ i} × {j : ℤ // 1 ≤ j},
        p ≠ (⟨(k : ℤ), hk'⟩, ⟨(k : ℤ), hk'⟩) →
        (if 1 ≤ m - p.1.1 + p.2.1 then
          ((((nullSymbol p.1.1 p.2.1 (m - p.1.1 + p.2.1) m : ℤ) : ℝ) - 1 : ℝ) : ℂ) *
            (Φ : CircleSobolev s ℂ).coeff p.1.1 * star ((Φ : CircleSobolev s ℂ).coeff p.2.1) *
            (Φ : CircleSobolev s ℂ).coeff (m - p.1.1 + p.2.1)
        else 0) = 0 := by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hp
      split_ifs with hl
      · dsimp only at hl
        by_cases hi1 : i = 1
        · subst hi1
          have hnull : nullSymbol 1 j (m - 1 + j) m = 1 := by
            rw [nullSymbol_def]
            omega
          simp [hnull]
        · by_cases hj1 : j = 1
          · subst hj1
            have hnull : nullSymbol i 1 (m - i + 1) m = 1 := by
              rw [nullSymbol_def]
              omega
            simp [hnull]
          · by_cases hl1 : m - i + j = 1
            · have hnull : nullSymbol i j (m - i + j) m = 1 := by
                rw [nullSymbol_def]
                omega
              simp [hnull]
            · by_cases hik : i = (k : ℤ)
              · subst hik
                have hjk : j ≠ (k : ℤ) := fun h ↦
                  hp (Prod.ext (Subtype.ext rfl) (Subtype.ext h))
                simp [Φ, hj1, hjk]
              · simp [Φ, hi1, hik]
      · rfl
    by_cases hmk : m = (k : ℤ)
    · subst hmk
      rw [tsum_eq_single (⟨(k : ℤ), hk'⟩, ⟨(k : ℤ), hk'⟩) hvanish]
      simp only [sub_self, zero_add, hk', ↓reduceIte, nullSymbol_def, min_self, hcoeff_k,
        Complex.star_def, Complex.conj_ofReal, Int.cast_natCast, mul_one]
      push_cast
      ring
    · rw [(tsum_congr fun p ↦ ?_).trans tsum_zero]
      · simp [hmk]
      · by_cases hp : p = (⟨(k : ℤ), hk'⟩, ⟨(k : ℤ), hk'⟩)
        · subst hp
          rw [sub_add_cancel, ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h)]
          by_cases hm_one : m = 1
          · subst hm_one
            have hnull : nullSymbol (k : ℤ) (k : ℤ) 1 1 = 1 := by
              rw [nullSymbol_def]
              omega
            simp [hnull]
          · simp [Φ, hm_one, hmk]
        · exact hvanish p hp
  · rw [coeff_cubicTrilinearOp_nonpos hs 1 _ _ _ (by omega)]
    simp [show m ≠ (k : ℤ) by omega]

/-- For every $k \ge 2$, $\omega < 0$, and $a \in \mathbb{R}$, the two-mode family
$\Phi_a(x) = a\,e^{ix} + \sqrt{-\omega / k}\,e^{ikx}$ solves
$\mathcal{F}(\Phi_a, -\omega / k) = 0$ (`rmk:spherical-n1`). -/
theorem travelingWaveMap_sphericalTwoModeFamily {s : ℝ} (hs : 3 / 2 < s) {ω : ℝ} (hω : ω < 0)
    {k : ℕ} (hk : 1 ≤ k) (hk2 : 2 ≤ k) (a : ℝ) :
    travelingWaveMap hs ω 1 k (sphericalTwoModeFamily s k hk ω a) (-ω / (k : ℝ)) = 0 := by
  let e₁ : Xs s := modeXs s 1 le_rfl
  let ek : Xs s := modeXs s (k : ℤ) (by exact_mod_cast hk)
  let B : ℝ := Real.sqrt (-ω / (k : ℝ))
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB2 : B ^ 2 = -ω / (k : ℝ) :=
    Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hω.le) (by positivity))
  have hB3 : B ^ 3 = (-ω / (k : ℝ)) * B := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hB2]
  rw [travelingWaveMap_def, waveSpeed_sphericalTwoModeFamily ω hk,
    cubicOpXs_sphericalTwoModeFamily hs hk hk2 ω a]
  rw [sphericalTwoModeFamily_def]
  simp only [map_add, map_smul, lambdaInvXs_modeXs, Int.cast_one, inv_one, one_smul,
    Int.cast_natCast, smul_add, smul_smul]
  have he1 : (-ω * a + ω * a) • e₁ = 0 := by
    rw [show -ω * a + ω * a = 0 by ring, zero_smul]
  have hek : (-ω * B + ω * (B * (k : ℝ)⁻¹) - ((k : ℝ) - 1) * B ^ 3) • ek = 0 := by
    rw [hB3]
    have hcoeff : -ω * B + ω * (B * (k : ℝ)⁻¹) - ((k : ℝ) - 1) * ((-ω / (k : ℝ)) * B) = 0 := by
      field_simp
      ring
    rw [hcoeff, zero_smul]
  have hrearr :
      (-ω * a) • e₁ + (-ω * B) • ek + ((ω * a) • e₁ + (ω * (B * (k : ℝ)⁻¹)) • ek) -
        (((k : ℝ) - 1) * B ^ 3) • ek =
      (-ω * a + ω * a) • e₁ +
        (-ω * B + ω * (B * (k : ℝ)⁻¹) - ((k : ℝ) - 1) * B ^ 3) • ek := by
    module
  change (-ω * a) • e₁ + (-ω * B) • ek + ((ω * a) • e₁ + (ω * (B * (k : ℝ)⁻¹)) • ek) -
      (((k : ℝ) - 1) * B ^ 3) • ek = 0
  rw [hrearr, he1, hek, add_zero]

/-- Explicit rational factorization $\widetilde{P}_q(\frac{1}{k}) =
-\frac{(q - 1)(q - (2k - 3))}{k^2 q (2k - q)}$ for $1 \le q < k$ (`rmk:spherical-n1`). -/
theorem scaledQuadPn_one_div_k {k q : ℕ} (hq : 1 ≤ q) (hqk : q < k) :
    scaledQuadPn k q 1 (1 / (k : ℝ)) =
      -(((q : ℝ) - 1) * ((q : ℝ) - (2 * k - 3))) / ((k : ℝ) ^ 2 * q * (2 * k - q)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2kq : (k : ℝ) * 2 - q ≠ 0 := by
    have : (q : ℝ) < k := by exact_mod_cast hqk
    linarith
  rw [scaledQuadPn_def]
  field_simp
  ring

/-- Explicit rational factorization $\widetilde{P}_q(\frac{1}{k(2k - 1)}) =
-\frac{(q - 1)(q + 2k - 1)}{k^2 q (2k - q) (2k - 1)^2}$ for $1 \le q < k$
(`rmk:spherical-n1`). -/
theorem scaledQuadPn_one_div_mul {k q : ℕ} (hq : 1 ≤ q) (hqk : q < k) :
    scaledQuadPn k q 1 (1 / ((k : ℝ) * (2 * k - 1))) =
      -(((q : ℝ) - 1) * ((q : ℝ) + 2 * k - 1)) /
        ((k : ℝ) ^ 2 * q * (2 * k - q) * (2 * k - 1) ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqk' : (q : ℝ) < k := by exact_mod_cast hqk
  have h2kq : (k : ℝ) * 2 - q ≠ 0 := by linarith
  have h2k1 : (k : ℝ) * 2 - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [scaledQuadPn_def]
  field_simp
  ring

/-- Non-singularity of all $2 \times 2$ blocks $M^{(q)}(\lambda_+^{(1)})$ for $q \neq 1$ when
$\sigma = 1$, $\omega < 0$, and $k \ge 3$ (`rmk:spherical-n1`). -/
theorem det_blockMatrix_one_one_lambdaPlus_ne_zero {ω : ℝ} (hω : ω < 0) {k q : ℕ} (hk3 : 3 ≤ k)
    (hq : 1 ≤ q) (hqk : q < k) (hq1 : q ≠ 1) :
    (blockMatrix ω 1 k q (lambdaPlus ω 1 k 1)).det ≠ 0 := by
  have hk : 1 ≤ k := by omega
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
  have hqk' : (q : ℝ) < k := by exact_mod_cast hqk
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk0 : (0 : ℝ) < k := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have h2kq : (0 : ℝ) < 2 * (k : ℝ) - q := by linarith
  have hscaled_ne : scaledQuadPn k q 1 (1 / (k : ℝ)) ≠ 0 := by
    rw [scaledQuadPn_one_div_k hq hqk]
    have hnum : -(((q : ℝ) - 1) * ((q : ℝ) - (2 * k - 3))) ≠ 0 := by nlinarith
    have hden : (k : ℝ) ^ 2 * q * (2 * k - q) ≠ 0 := by positivity
    exact div_ne_zero hnum hden
  have hlam : lambdaPlus ω 1 k 1 = -ω * (1 / (k : ℝ)) := by
    rw [lambdaPlus_one_one ω hk]
    ring
  rw [det_blockMatrix_eq_neg_sq_mul_quadPn hq hqk, hlam, quadPn_neg_mul]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (by linarith)))
    (mul_ne_zero (pow_ne_zero 2 hω.ne) hscaled_ne)

/-- Non-singularity of all $2 \times 2$ blocks $M^{(q)}(\lambda_-^{(1)})$ for $q \neq 1$ when
$\sigma = 1$, $\omega < 0$, and $k \ge 2$ (`rmk:spherical-n1`). -/
theorem det_blockMatrix_one_one_lambdaMinus_ne_zero {ω : ℝ} (hω : ω < 0) {k q : ℕ} (hk2 : 2 ≤ k)
    (hq : 1 ≤ q) (hqk : q < k) (hq1 : q ≠ 1) :
    (blockMatrix ω 1 k q (lambdaMinus ω 1 k 1)).det ≠ 0 := by
  have hk : 1 ≤ k := by omega
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
  have hqk' : (q : ℝ) < k := by exact_mod_cast hqk
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) < k := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have h2kq : (0 : ℝ) < 2 * (k : ℝ) - q := by linarith
  have hscaled_ne : scaledQuadPn k q 1 (1 / ((k : ℝ) * (2 * k - 1))) ≠ 0 := by
    rw [scaledQuadPn_one_div_mul hq hqk]
    have hnum : -(((q : ℝ) - 1) * ((q : ℝ) + 2 * k - 1)) ≠ 0 := by nlinarith
    have h2k1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    have hden : (k : ℝ) ^ 2 * q * (2 * k - q) * (2 * k - 1) ^ 2 ≠ 0 := by positivity
    exact div_ne_zero hnum hden
  have hlam : lambdaMinus ω 1 k 1 = -ω * (1 / ((k : ℝ) * (2 * k - 1))) := by
    rw [lambdaMinus_one_one ω hk]
    ring
  rw [det_blockMatrix_eq_neg_sq_mul_quadPn hq hqk, hlam, quadPn_neg_mul]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (by linarith)))
    (mul_ne_zero (pow_ne_zero 2 hω.ne) hscaled_ne)

/-- Non-resonance of $\lambda_-^{(1)}$ for $\sigma = 1$, $\omega < 0$, and all $k \ge 2$
(`rmk:spherical-n1`). -/
theorem isNonresonantCritical_lambdaMinus_one_one {ω : ℝ} (hω : ω < 0) {k : ℕ} (hk2 : 2 ≤ k) :
    IsNonresonantCritical ω 1 k 1 (lambdaMinus ω 1 k 1) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hord := lambdaMinus_lt_lambdaTail_le_lt_lambdaInf_le_lambdaPlus hω (by simp) le_rfl
    (by omega : 1 < k) hk1 (le_refl (2 * k))
  rw [isNonresonantCritical_iff]
  refine ⟨hω, by simp, le_rfl, by omega, hk1, Or.inl rfl, ?_, by linarith⟩
  intro q hq hqk hqn
  exact det_blockMatrix_one_one_lambdaMinus_ne_zero hω hk2 hq hqk hqn

/-- Non-resonance of $\lambda_+^{(1)}$ for $\sigma = 1$, $\omega < 0$, and all $k \ge 3$
(`rmk:spherical-n1`). -/
theorem isNonresonantCritical_lambdaPlus_one_one {ω : ℝ} (hω : ω < 0) {k : ℕ} (hk3 : 3 ≤ k) :
    IsNonresonantCritical ω 1 k 1 (lambdaPlus ω 1 k 1) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlt := lambdaInf_lt_lambdaPlus hω (by simp) le_rfl (by omega : 1 < k) hk1
    (by intro ⟨hk2, _⟩; omega)
  rw [isNonresonantCritical_iff]
  refine ⟨hω, by simp, le_rfl, by omega, hk1, Or.inr rfl, ?_, hlt.ne'⟩
  intro q hq hqk hqn
  exact det_blockMatrix_one_one_lambdaPlus_ne_zero hω hk3 hq hqk hqn

/-- Local classification and identification of the vertical branch at $\lambda_+^{(1)} =
-\omega / k$ for $\sigma = 1$, $\omega < 0$, and $k \ge 3$ (`rmk:spherical-n1`):
the local Crandall–Rabinowitz curve from Theorem  coincides identically with
`sphericalTwoModeFamily` ($\lambda(\alpha) = -\omega / k$, $w(\alpha) = 0$), exhausting all
nearby nontrivial solutions in $X^s \times (0, \infty)$. -/
theorem spherical_n1_vertical_branch_eq {s : ℝ} (hs : 3 / 2 < s) {ω : ℝ} (hω : ω < 0)
    {k : ℕ} (hk3 : 3 ≤ k) :
    let hk : 1 ≤ k := by omega
    let lam_p : ℝ := lambdaPlus ω 1 k 1
    let e₁ : Xs s := modeXs s 1 le_rfl
    lam_p = -ω / (k : ℝ) ∧
      LinearMap.ker (linOp hs ω 1 k hk lam_p : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {e₁} ∧
      Bifurcation.IsBifurcationPointAlong (twMapBif hs ω 1 k) (trivialWave s k hk) lam_p ∧
      ∃ α₀ > (0 : ℝ), ∃ W : Set (ℝ × Xs s), IsOpen W ∧
        (lam_p, trivialWave s k hk lam_p) ∈ W ∧ (∀ q ∈ W, 0 < q.1) ∧
        ∃ (lamCurve : ℝ → ℝ) (wCurve : ℝ → Xs s),
          AnalyticOnNhd ℝ lamCurve (Ioo (-α₀) α₀) ∧
          AnalyticOnNhd ℝ wCurve (Ioo (-α₀) α₀) ∧
          (∀ α ∈ Ioo (-α₀) α₀,
            lamCurve α = -ω / (k : ℝ) ∧ wCurve α = 0 ∧
            trivialWave s k hk (lamCurve α) + α • e₁ + wCurve α =
              sphericalTwoModeFamily s k hk ω α ∧
            waveSpeed ω 1 k (lamCurve α) = ω ∧
            (lamCurve α, sphericalTwoModeFamily s k hk ω α) ∈ W ∧
            travelingWaveMap hs ω 1 k (sphericalTwoModeFamily s k hk ω α) (lamCurve α) = 0) ∧
          {q ∈ W | travelingWaveMap hs ω 1 k q.2 q.1 = 0} =
            {q ∈ W | q.2 = trivialWave s k hk q.1} ∪
              (fun α : ℝ ↦ (-ω / (k : ℝ), sphericalTwoModeFamily s k hk ω α)) ''
                Ioo (-α₀) α₀ ∧
          (∀ (lam₁ : ℝ → ℝ) (w₁ : ℝ → Xs s),
            ContinuousAt lam₁ 0 → ContinuousAt w₁ 0 →
            lam₁ 0 = -ω / (k : ℝ) → w₁ 0 = 0 →
            (∀ᶠ α in 𝓝 (0 : ℝ), realL2InnerXs (by linarith) (w₁ α) e₁ = 0 ∧
              travelingWaveMap hs ω 1 k
                (trivialWave s k hk (lam₁ α) + α • e₁ + w₁ α) (lam₁ α) = 0) →
            ∀ᶠ α in 𝓝 (0 : ℝ), lam₁ α = -ω / (k : ℝ) ∧ w₁ α = 0) := by
  intro hk lam_p e₁
  have hs0 : 0 ≤ s := by linarith
  have hnonres := isNonresonantCritical_lambdaPlus_one_one hω hk3
  have hv_unit : (![1, 0] : Fin 2 → ℝ) 0 ^ 2 + (![1, 0] : Fin 2 → ℝ) 1 ^ 2 = 1 := by norm_num
  have hv_ker := mulVec_blockMatrix_one_one_lambdaPlus ω (by omega : 2 ≤ k)
  obtain ⟨-, hker, hbif, α₀, hα₀, W, hW_open, hmemW, hW_pos, lamCurve, wCurve, hlam_an, hw_an,
      -, hlam0, hw0, -, hw_orth, -, -, hbr, -, hset⟩ :=
    local_bifurcation_branch_of_vec hs hnonres ![1, 0] hv_unit hv_ker
  have hvStar_eq :
      (![1, 0] : Fin 2 → ℝ) 0 • modeXs s ((1 : ℕ) : ℤ) (by exact_mod_cast hnonres.one_le_n) +
        (![1, 0] : Fin 2 → ℝ) 1 • modeXs s ((2 * k - 1 : ℕ) : ℤ)
          (by exact_mod_cast (by have := hnonres.one_le_n; have := hnonres.n_lt_k; omega :
            1 ≤ 2 * k - 1)) = e₁ := by
    simp [e₁]
  rw [hvStar_eq] at hker hw_orth hbr hset
  have hlam_p_eq : lam_p = -ω / (k : ℝ) := lambdaPlus_one_one ω hk
  have he₁_norm : realL2InnerXs hs0 e₁ e₁ = 1 := by
    rw [realL2InnerXs_modeXs_right_tail hs0 _ le_rfl]
    simp [e₁]
  have hfam_eq : ∀ α : ℝ,
      sphericalTwoModeFamily s k hk ω α = trivialWave s k hk (-ω / (k : ℝ)) + α • e₁ := by
    intro α
    rw [sphericalTwoModeFamily_def, trivialWave_def]
    abel
  have hev_W : ∀ᶠ a in 𝓝 (0 : ℝ),
      (-ω / (k : ℝ), sphericalTwoModeFamily s k hk ω a) ∈ W := by
    have hcont : ContinuousAt (fun a : ℝ ↦ (-ω / (k : ℝ), sphericalTwoModeFamily s k hk ω a)) 0 :=
      continuousAt_const.prodMk (continuousAt_sphericalTwoModeFamily s hk ω 0)
    refine hcont.preimage_mem_nhds ?_
    rw [sphericalTwoModeFamily_zero, ← hlam_p_eq]
    exact hW_open.mem_nhds hmemW
  have hev_curve : ∀ᶠ a in 𝓝 (0 : ℝ), lamCurve a = -ω / (k : ℝ) ∧ wCurve a = 0 := by
    filter_upwards [hev_W, isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hα₀, hα₀⟩] with
      a haW _
    by_cases ha0 : a = 0
    · subst ha0
      exact ⟨hlam0.trans hlam_p_eq, hw0⟩
    · have hmem_zero : (-ω / (k : ℝ), sphericalTwoModeFamily s k hk ω a) ∈
          {q ∈ W | travelingWaveMap hs ω 1 k q.2 q.1 = 0} :=
        ⟨haW, travelingWaveMap_sphericalTwoModeFamily hs hω hk (by omega) a⟩
      rw [hset] at hmem_zero
      rcases hmem_zero with ⟨_, htriv⟩ | ⟨α, hα_in, hpair⟩
      · exfalso
        have h0 : a • e₁ = 0 := by
          have h' := congrArg (fun u : Xs s ↦ u - trivialWave s k hk (-ω / (k : ℝ))) htriv
          simpa [hfam_eq a] using h'
        exact smul_ne_zero ha0 (modeXs_ne_zero s 1 le_rfl) h0
      · obtain ⟨hα_lam, hα_state⟩ := Prod.mk.inj hpair
        have hdiff : trivialWave s k hk (-ω / (k : ℝ)) + (α • e₁ + wCurve α) =
            trivialWave s k hk (-ω / (k : ℝ)) + a • e₁ := by
          simpa [hα_lam, hfam_eq a, add_assoc] using hα_state
        have hrem : α • e₁ + wCurve α = a • e₁ := add_left_cancel hdiff
        have hdot := congrArg (fun u : Xs s ↦ realL2InnerXs hs0 u e₁) hrem
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, he₁_norm,
          hw_orth α hα_in, mul_one, add_zero] at hdot
        rw [hdot] at hα_lam hrem
        have hw_eq : wCurve a = 0 := by
          have h' := congrArg (fun u : Xs s ↦ u - a • e₁) hrem
          simpa using h'
        exact ⟨hα_lam, hw_eq⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-α₀) α₀ := ⟨neg_neg_of_pos hα₀, hα₀⟩
  have hall_lam : ∀ α ∈ Ioo (-α₀) α₀, lamCurve α = -ω / (k : ℝ) :=
    hlam_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo h0_mem
      (hev_curve.mono fun _ h ↦ h.1)
  have hall_w : ∀ α ∈ Ioo (-α₀) α₀, wCurve α = 0 :=
    hw_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo h0_mem
      (hev_curve.mono fun _ h ↦ h.2)
  have huniq_gen : ∀ (lam₁ : ℝ → ℝ) (w₁ : ℝ → Xs s),
      ContinuousAt lam₁ 0 → ContinuousAt w₁ 0 → lam₁ 0 = -ω / (k : ℝ) → w₁ 0 = 0 →
      (∀ᶠ α in 𝓝 (0 : ℝ), realL2InnerXs hs0 (w₁ α) e₁ = 0 ∧
        travelingWaveMap hs ω 1 k
          (trivialWave s k hk (lam₁ α) + α • e₁ + w₁ α) (lam₁ α) = 0) →
      ∀ᶠ α in 𝓝 (0 : ℝ), lam₁ α = -ω / (k : ℝ) ∧ w₁ α = 0 := by
    intro lam₁ w₁ hlam₁_c hw₁_c hlam₁_0 hw₁_0 hprop
    have hγ_c : ContinuousAt
        (fun α : ℝ ↦ (lam₁ α, trivialWave s k hk (lam₁ α) + α • e₁ + w₁ α)) 0 := by
      refine hlam₁_c.prodMk ?_
      have htriv_c : ContinuousAt (fun α : ℝ ↦ trivialWave s k hk (lam₁ α)) 0 := by
        refine (analyticAt_trivialWave s k hk ?_).continuousAt.comp hlam₁_c
        rw [hlam₁_0, ← hlam_p_eq]
        exact hnonres.pos
      exact (htriv_c.add (continuousAt_id.smul continuousAt_const)).add hw₁_c
    have hγ_W : ∀ᶠ α in 𝓝 (0 : ℝ),
        (lam₁ α, trivialWave s k hk (lam₁ α) + α • e₁ + w₁ α) ∈ W := by
      refine hγ_c.preimage_mem_nhds ?_
      simpa [hlam₁_0, hw₁_0, ← hlam_p_eq] using hW_open.mem_nhds hmemW
    filter_upwards [hγ_W, hprop] with α hαW ⟨hα_orth, hα_sol⟩
    by_cases hα0 : α = 0
    · subst hα0
      exact ⟨hlam₁_0, hw₁_0⟩
    · have hmem_zero :
          (lam₁ α, trivialWave s k hk (lam₁ α) + α • e₁ + w₁ α) ∈
            {q ∈ W | travelingWaveMap hs ω 1 k q.2 q.1 = 0} := ⟨hαW, hα_sol⟩
      rw [hset] at hmem_zero
      rcases hmem_zero with ⟨_, htriv⟩ | ⟨β, hβ_in, hpair⟩
      · exfalso
        have h0 : α • e₁ + w₁ α = 0 := by
          have h' := congrArg (fun u : Xs s ↦ u - trivialWave s k hk (lam₁ α)) htriv
          simpa [add_assoc] using h'
        have hdot := congrArg (fun u : Xs s ↦ realL2InnerXs hs0 u e₁) h0
        simp only [map_add, map_smul, map_zero, add_apply, smul_apply, zero_apply, smul_eq_mul,
          he₁_norm, hα_orth, mul_one, add_zero] at hdot
        exact hα0 hdot
      · obtain ⟨hβ_lam, hβ_state⟩ := Prod.mk.inj hpair
        have hlam_eq : lam₁ α = -ω / (k : ℝ) := hβ_lam.symm.trans (hall_lam β hβ_in)
        have hdiff : trivialWave s k hk (-ω / (k : ℝ)) + (β • e₁ + 0) =
            trivialWave s k hk (-ω / (k : ℝ)) + (α • e₁ + w₁ α) := by
          have hst : trivialWave s k hk (lamCurve β) + β • e₁ + wCurve β =
              trivialWave s k hk (lam₁ α) + α • e₁ + w₁ α := hβ_state
          rw [hall_lam β hβ_in, hall_w β hβ_in, hlam_eq] at hst
          simpa [add_assoc] using hst
        have hrem : β • e₁ = α • e₁ + w₁ α := by simpa using add_left_cancel hdiff
        have hdot := congrArg (fun u : Xs s ↦ realL2InnerXs hs0 u e₁) hrem
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, he₁_norm, hα_orth,
          mul_one, add_zero] at hdot
        rw [hdot] at hrem
        have hw_eq : w₁ α = 0 := by
          have h' := congrArg (fun u : Xs s ↦ u - α • e₁) hrem
          simpa using h'.symm
        exact ⟨hlam_eq, hw_eq⟩
  refine ⟨hlam_p_eq, hker, hbif, α₀, hα₀, W, hW_open, hmemW, hW_pos, lamCurve, wCurve, hlam_an,
    hw_an, ?_, ?_, huniq_gen⟩
  · intro α hα
    have hlam_α := hall_lam α hα
    have hw_α := hall_w α hα
    have hst : trivialWave s k hk (lamCurve α) + α • e₁ + wCurve α =
        sphericalTwoModeFamily s k hk ω α := by
      rw [hlam_α, hw_α, add_zero, hfam_eq α]
    have hbr_α := hbr α hα
    rw [hst] at hbr_α
    refine ⟨hlam_α, hw_α, hst, ?_, hbr_α.1, hbr_α.2⟩
    rw [hlam_α]
    exact waveSpeed_sphericalTwoModeFamily ω hk
  · rw [hset]
    congr 1
    ext ⟨a, y⟩
    simp only [Set.mem_image]
    constructor
    · rintro ⟨α, hα, hpair⟩
      refine ⟨α, hα, ?_⟩
      simpa [hall_lam α hα, hall_w α hα, hfam_eq α] using hpair
    · rintro ⟨α, hα, hpair⟩
      refine ⟨α, hα, ?_⟩
      simpa [hall_lam α hα, hall_w α hα, hfam_eq α] using hpair

/-- Local Crandall–Rabinowitz bifurcation branch at the lower critical value
$\lambda_-^{(1)} = -\frac{\omega}{k(2k - 1)}$ for $\sigma = 1$, $\omega < 0$, and $k \ge 3$,
tangent to $e^{i(2k - 1)x}$ (`rmk:spherical-n1`). -/
theorem spherical_n1_lower_branch {s : ℝ} (hs : 3 / 2 < s) {ω : ℝ} (hω : ω < 0)
    {k : ℕ} (hk3 : 3 ≤ k) :
    let hk : 1 ≤ k := by omega
    let lam_m : ℝ := lambdaMinus ω 1 k 1
    let vStar : Xs s :=
      modeXs s ((2 * k - 1 : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - 1))
    lam_m = -ω / ((k : ℝ) * (2 * k - 1)) ∧
      LinearMap.ker (linOp hs ω 1 k hk lam_m : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {vStar} ∧
      Bifurcation.IsBifurcationPointAlong (twMapBif hs ω 1 k) (trivialWave s k hk) lam_m ∧
      ∃ α₀ > (0 : ℝ), ∃ W : Set (ℝ × Xs s), IsOpen W ∧
        (lam_m, trivialWave s k hk lam_m) ∈ W ∧ (∀ q ∈ W, 0 < q.1) ∧
        ∃ (lamCurve : ℝ → ℝ) (wCurve : ℝ → Xs s),
          AnalyticOnNhd ℝ lamCurve (Ioo (-α₀) α₀) ∧
          AnalyticOnNhd ℝ wCurve (Ioo (-α₀) α₀) ∧
          (∀ α ∈ Ioo (-α₀) α₀, 0 < lamCurve α) ∧
          lamCurve 0 = lam_m ∧ wCurve 0 = 0 ∧ _root_.deriv lamCurve 0 = 0 ∧
          (∀ α ∈ Ioo (-α₀) α₀, realL2InnerXs (by linarith) (wCurve α) vStar = 0) ∧
          (∃ C ≥ (0 : ℝ), ∀ α ∈ Ioo (-α₀) α₀, ‖wCurve α‖ ≤ C * α ^ 2) ∧
          (∀ α ∈ Ioo (-α₀) α₀, α ≠ 0 →
            trivialWave s k hk (lamCurve α) + α • vStar + wCurve α ≠
              trivialWave s k hk (lamCurve α)) ∧
          (∀ α ∈ Ioo (-α₀) α₀,
            (lamCurve α, trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) ∈ W ∧
            travelingWaveMap hs ω 1 k
              (trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) (lamCurve α) = 0) ∧
          {q ∈ W | travelingWaveMap hs ω 1 k q.2 q.1 = 0} =
            {q ∈ W | q.2 = trivialWave s k hk q.1} ∪
              (fun α : ℝ ↦ (lamCurve α,
                trivialWave s k hk (lamCurve α) + α • vStar + wCurve α)) '' Ioo (-α₀) α₀ := by
  intro hk lam_m vStar
  have hnonres := isNonresonantCritical_lambdaMinus_one_one hω (by omega : 2 ≤ k)
  have hv_unit : (![0, 1] : Fin 2 → ℝ) 0 ^ 2 + (![0, 1] : Fin 2 → ℝ) 1 ^ 2 = 1 := by norm_num
  have hv_ker := mulVec_blockMatrix_one_one_lambdaMinus ω (by omega : 2 ≤ k)
  obtain ⟨-, hker, hbif, α₀, hα₀, W, hW_open, hmemW, hW_pos, lamCurve, wCurve, hlam_an, hw_an,
      hlam_pos, hlam0, hw0, hd_lam0, hw_orth, hquad, hne, hbr, -, hset⟩ :=
    local_bifurcation_branch_of_vec hs hnonres ![0, 1] hv_unit hv_ker
  have hvStar_eq :
      (![0, 1] : Fin 2 → ℝ) 0 • modeXs s ((1 : ℕ) : ℤ) (by exact_mod_cast hnonres.one_le_n) +
        (![0, 1] : Fin 2 → ℝ) 1 • modeXs s ((2 * k - 1 : ℕ) : ℤ)
          (by exact_mod_cast (by have := hnonres.one_le_n; have := hnonres.n_lt_k; omega :
            1 ≤ 2 * k - 1)) = vStar := by
    simp [vStar]
  rw [hvStar_eq] at hker hw_orth hne hbr hset
  exact ⟨lambdaMinus_one_one ω hk, hker, hbif, α₀, hα₀, W, hW_open, hmemW, hW_pos, lamCurve,
    wCurve, hlam_an, hw_an, hlam_pos, hlam0, hw0, hd_lam0, hw_orth, hquad, hne, hbr, hset⟩

/-- Exceptional parameter evaluation $\lambda_+^{(1)} = -\omega / 2 = \lambda_\infty$ at
$\sigma = 1, k = 2, n = 1$. -/
theorem lambdaPlus_one_two_one (ω : ℝ) : lambdaPlus ω 1 2 1 = -ω / 2 := by
  simpa using lambdaPlus_one_one ω (by omega : 1 ≤ 2)

/-- Tail accumulation threshold $\lambda_\infty = -\omega / 2$ at $\sigma = 1, k = 2$. -/
theorem lambdaInf_one_two (ω : ℝ) : lambdaInf ω 1 2 = -ω / 2 := by
  rw [lambdaInf_def]
  norm_num

/-- Exceptional parameter evaluation $\lambda_-^{(1)} = -\omega / 6$ at
$\sigma = 1, k = 2, n = 1$. -/
theorem lambdaMinus_one_two_one (ω : ℝ) : lambdaMinus ω 1 2 1 = -ω / 6 := by
  rw [lambdaMinus_one_one ω (by omega : 1 ≤ 2)]
  norm_num

/-- **Exceptional case $k = 2$, $\sigma = 1$, $n = 1$ (`rmk:spherical-n1`)**:
- $\lambda_+^{(1)} = -\omega / 2 = \lambda_\infty$:
  $\mathcal{D}_r(-\omega / 2) = \omega / r \ne 0$
  for $r \ge 4$ with $\mathcal{D}_r \to 0$ and $\inf_{r \ge 4} |\mathcal{D}_r| = 0$; the range of
  $L(-\omega / 2)$ is not closed and $L(-\omega / 2)$ is not Fredholm, while
  $\ker L(-\omega / 2) = \mathrm{span}_{\mathbb{R}}\{e^{ix}\}$ and the explicit two-mode family
  $\Phi_a(x) = a e^{ix} + \sqrt{-\omega / 2}\,e^{2ix}$ satisfies
  $\mathcal{F}(\Phi_a, -\omega / 2) = 0$ for all $a \in \mathbb{R}$, giving a vertical bifurcation
  branch directly without Theorem ;
- $\lambda_-^{(1)} = -\omega / 6$: satisfies `IsNonresonantCritical` and yields a local
  real-analytic Crandall–Rabinowitz branch tangent to $e^{3ix}$. -/
theorem spherical_n1_k2_classification {s : ℝ} (hs : 3 / 2 < s) {ω : ℝ} (hω : ω < 0) :
    let hk : 1 ≤ 2 := by omega
    let Lplus := linOp hs ω 1 2 hk (-ω / 2)
    let e₁ : Xs s := modeXs s 1 le_rfl
    let e₃ : Xs s := modeXs s 3 (by omega)
    (lambdaPlus ω 1 2 1 = -ω / 2 ∧ -ω / 2 = lambdaInf ω 1 2 ∧
        lambdaMinus ω 1 2 1 = -ω / 6) ∧
      (∀ r : ℤ, (2 * 2 : ℤ) ≤ r →
        tailSymbol ω 1 2 r (-ω / 2) = ω / (r : ℝ) ∧ tailSymbol ω 1 2 r (-ω / 2) ≠ 0) ∧
      Tendsto (fun r : ℤ ↦ tailSymbol ω 1 2 r (-ω / 2)) atTop (𝓝 0) ∧
      (⨅ r : {r : ℤ // (2 * 2 : ℤ) ≤ r}, |tailSymbol ω 1 2 r.1 (-ω / 2)|) = 0 ∧
      ¬ IsClosed (LinearMap.range (Lplus : Xs s →ₗ[ℝ] Xs s) : Set (Xs s)) ∧
      ¬ Lplus.IsFredholm ∧
      LinearMap.ker (Lplus : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {e₁} ∧
      waveSpeed ω 1 2 (-ω / 2) = ω ∧
      (∀ a : ℝ, travelingWaveMap hs ω 1 2 (sphericalTwoModeFamily s 2 hk ω a) (-ω / 2) = 0) ∧
      Bifurcation.IsBifurcationPointAlong (twMapBif hs ω 1 2) (trivialWave s 2 hk) (-ω / 2) ∧
      IsNonresonantCritical ω 1 2 1 (-ω / 6) ∧
      LinearMap.ker (linOp hs ω 1 2 hk (-ω / 6) : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {e₃} ∧
      Bifurcation.IsBifurcationPointAlong (twMapBif hs ω 1 2) (trivialWave s 2 hk) (-ω / 6) ∧
      ∃ α₀ > (0 : ℝ), ∃ W : Set (ℝ × Xs s), IsOpen W ∧
        (-ω / 6, trivialWave s 2 hk (-ω / 6)) ∈ W ∧ (∀ q ∈ W, 0 < q.1) ∧
        ∃ (lamCurve : ℝ → ℝ) (wCurve : ℝ → Xs s),
          AnalyticOnNhd ℝ lamCurve (Ioo (-α₀) α₀) ∧
          AnalyticOnNhd ℝ wCurve (Ioo (-α₀) α₀) ∧
          (∀ α ∈ Ioo (-α₀) α₀, 0 < lamCurve α) ∧
          lamCurve 0 = -ω / 6 ∧ wCurve 0 = 0 ∧ _root_.deriv lamCurve 0 = 0 ∧
          (∀ α ∈ Ioo (-α₀) α₀, realL2InnerXs (by linarith) (wCurve α) e₃ = 0) ∧
          (∃ C ≥ (0 : ℝ), ∀ α ∈ Ioo (-α₀) α₀, ‖wCurve α‖ ≤ C * α ^ 2) ∧
          (∀ α ∈ Ioo (-α₀) α₀, α ≠ 0 →
            trivialWave s 2 hk (lamCurve α) + α • e₃ + wCurve α ≠
              trivialWave s 2 hk (lamCurve α)) ∧
          (∀ α ∈ Ioo (-α₀) α₀,
            (lamCurve α, trivialWave s 2 hk (lamCurve α) + α • e₃ + wCurve α) ∈ W ∧
            travelingWaveMap hs ω 1 2
              (trivialWave s 2 hk (lamCurve α) + α • e₃ + wCurve α) (lamCurve α) = 0) ∧
          {q ∈ W | travelingWaveMap hs ω 1 2 q.2 q.1 = 0} =
            {q ∈ W | q.2 = trivialWave s 2 hk q.1} ∪
              (fun α : ℝ ↦ (lamCurve α,
                trivialWave s 2 hk (lamCurve α) + α • e₃ + wCurve α)) '' Ioo (-α₀) α₀ := by
  intro hk Lplus e₁ e₃
  have hlim : tailLimitSymbol ω 1 2 (-ω / 2) = 0 := by
    rw [← lambdaInf_one_two ω]
    exact tailLimitSymbol_lambdaInf (by norm_num)
  obtain ⟨htail, htend, hiInf, hnot_cl, hnot_fred⟩ :=
    not_isClosed_range_of_tailLimitSymbol_eq_zero hs ω 1 hk hω.ne (-ω / 2) hlim
  have hker_plus : LinearMap.ker (Lplus : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {e₁} := by
    apply le_antisymm
    · intro u hu
      have hu_eq : Lplus u = 0 := hu
      refine Submodule.mem_span_singleton.mpr ⟨((u : CircleSobolev s ℂ).coeff 1).re, ?_⟩
      apply Subtype.ext
      apply CircleSobolev.ext
      funext r
      change ((((u : CircleSobolev s ℂ).coeff 1).re • e₁ : Xs s) : CircleSobolev s ℂ).coeff r =
        (u : CircleSobolev s ℂ).coeff r
      rw [Submodule.coe_smul, CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul,
        coe_modeXs, coeff_modeVec]
      by_cases hr1 : 1 ≤ r
      · by_cases hr_one : r = 1
        · subst hr_one
          simp [← coeff_eq_ofReal_re_of_mem_Xs u.2 1]
        · by_cases hr_two : r = 2
          · subst hr_two
            have hre : (((Lplus u : Xs s) : CircleSobolev s ℂ).coeff 2).re = 0 := by
              rw [hu_eq]
              simp
            have hre' := re_coeff_linOp_carrier hs ω 1 hk (-ω / 2) u
            change (((Lplus u : Xs s) : CircleSobolev s ℂ).coeff 2).re =
                (-2 * (-ω / 2) * (((2 : ℕ) : ℝ) - 1)) *
                  ((u : CircleSobolev s ℂ).coeff 2).re at hre'
            rw [hre'] at hre
            have hc2 : ((u : CircleSobolev s ℂ).coeff 2).re = 0 :=
              (mul_eq_zero.mp hre).resolve_left (by norm_num; linarith)
            rw [coeff_eq_ofReal_re_of_mem_Xs u.2 2, hc2]
            simp
          · by_cases hr_three : r = 3
            · subst hr_three
              have hre : (((Lplus u : Xs s) : CircleSobolev s ℂ).coeff 3).re = 0 := by
                rw [hu_eq]
                simp
              have hre' := re_coeff_linOp_block_high hs ω 1 hk (q := 1) le_rfl (by omega)
                (-ω / 2) u
              change (((Lplus u : Xs s) : CircleSobolev s ℂ).coeff 3).re =
                  blockMatrix ω 1 2 1 (-ω / 2) 1 0 * ((u : CircleSobolev s ℂ).coeff 1).re +
                    blockMatrix ω 1 2 1 (-ω / 2) 1 1 *
                      ((u : CircleSobolev s ℂ).coeff 3).re at hre'
              rw [hre', blockMatrix_one_one ω (by omega : 2 ≤ 2)] at hre
              simp only [Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_mul,
                zero_add, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
                Matrix.cons_val_fin_one] at hre
              have hc3 : ((u : CircleSobolev s ℂ).coeff 3).re = 0 :=
                (mul_eq_zero.mp hre).resolve_left (by norm_num; linarith)
              rw [coeff_eq_ofReal_re_of_mem_Xs u.2 3, hc3]
              simp
            · have htail_r : (2 * 2 : ℤ) ≤ r := by omega
              have hre : (((Lplus u : Xs s) : CircleSobolev s ℂ).coeff r).re = 0 := by
                rw [hu_eq]
                simp
              rw [re_coeff_linOp_tail hs ω 1 hk (-ω / 2) u htail_r] at hre
              have hcr : ((u : CircleSobolev s ℂ).coeff r).re = 0 :=
                (mul_eq_zero.mp hre).resolve_left (htail r htail_r).2
              rw [coeff_eq_ofReal_re_of_mem_Xs u.2 r, hcr]
              simp [hr_one]
      · simp [show r ≠ 1 by omega, u.2.1 r (by omega)]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      change Lplus e₁ = 0
      have hvec := linOp_blockVec hs ω 1 hk (q := 1) le_rfl (by omega : 1 < 2) (-ω / 2) ![1, 0]
      rw [← lambdaPlus_one_two_one ω, mulVec_blockMatrix_one_one_lambdaPlus ω (by omega : 2 ≤ 2),
        lambdaPlus_one_two_one ω] at hvec
      simpa [e₁, Lplus] using hvec
  have hbif_plus :
      Bifurcation.IsBifurcationPointAlong (twMapBif hs ω 1 2) (trivialWave s 2 hk) (-ω / 2) := by
    refine Bifurcation.IsBifurcationPointAlong.of_curve
      (by rw [twMapBif_apply]; exact travelingWaveMap_trivialWave hs ω 1 hk (by linarith))
      continuousAt_const (continuousAt_sphericalTwoModeFamily s hk ω 0) rfl
      (by simpa using sphericalTwoModeFamily_zero s hk ω) ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    refine ⟨?_, fun heq ↦ ?_⟩
    · rw [twMapBif_apply]
      simpa using travelingWaveMap_sphericalTwoModeFamily hs hω hk (by omega) a
    · have hdiff : sphericalTwoModeFamily s 2 hk ω a - trivialWave s 2 hk (-ω / 2) = 0 :=
        sub_eq_zero.mpr heq
      have he1 : a • e₁ = 0 := by
        simpa [sphericalTwoModeFamily_def, trivialWave_def, e₁] using hdiff
      exact smul_ne_zero ha (modeXs_ne_zero s 1 le_rfl) he1
  have hnonres_minus : IsNonresonantCritical ω 1 2 1 (-ω / 6) := by
    rw [← lambdaMinus_one_two_one ω]
    exact isNonresonantCritical_lambdaMinus_one_one hω (by omega : 2 ≤ 2)
  have hv_unit : (![0, 1] : Fin 2 → ℝ) 0 ^ 2 + (![0, 1] : Fin 2 → ℝ) 1 ^ 2 = 1 := by norm_num
  have hv_ker : (blockMatrix ω 1 2 1 (-ω / 6)).mulVec ![0, 1] = 0 := by
    rw [← lambdaMinus_one_two_one ω]
    exact mulVec_blockMatrix_one_one_lambdaMinus ω (by omega : 2 ≤ 2)
  obtain ⟨-, hker_minus, hbif_minus, α₀, hα₀, W, hW_open, hmemW, hW_pos, lamCurve, wCurve,
      hlam_an, hw_an, hlam_pos, hlam0, hw0, hd_lam0, hw_orth, hquad, hne, hbr, -, hset⟩ :=
    local_bifurcation_branch_of_vec hs hnonres_minus ![0, 1] hv_unit hv_ker
  have hvStar_eq :
      (![0, 1] : Fin 2 → ℝ) 0 • modeXs s ((1 : ℕ) : ℤ)
          (by exact_mod_cast hnonres_minus.one_le_n) +
        (![0, 1] : Fin 2 → ℝ) 1 • modeXs s ((2 * 2 - 1 : ℕ) : ℤ)
          (by exact_mod_cast (by omega : 1 ≤ 2 * 2 - 1)) = e₃ := by
    simp [e₃]
  rw [hvStar_eq] at hker_minus hw_orth hne hbr hset
  exact ⟨⟨lambdaPlus_one_two_one ω, (lambdaInf_one_two ω).symm, lambdaMinus_one_two_one ω⟩,
    htail, htend, hiInf, hnot_cl, hnot_fred, hker_plus, waveSpeed_sphericalTwoModeFamily ω hk,
    fun a ↦ travelingWaveMap_sphericalTwoModeFamily hs hω hk (by omega) a, hbif_plus,
    hnonres_minus, hker_minus, hbif_minus, α₀, hα₀, W, hW_open, hmemW, hW_pos, lamCurve, wCurve,
    hlam_an, hw_an, hlam_pos, hlam0, hw0, hd_lam0, hw_orth, hquad, hne, hbr, hset⟩

/-- Non-singularity of every $2 \times 2$ block $M^{(q)}(\lambda_\infty)$ ($1 \le q < k$) away
from $(k, \sigma) = (2, 1)$ when $\omega < 0$, $\sigma \in \{0, 1\}$, and $k > \sigma$. -/
theorem det_blockMatrix_lambdaInf_ne_zero {ω σ : ℝ} (hω : ω < 0) (hσ : σ ∈ ({0, 1} : Set ℝ))
    {k q : ℕ} (hkσ : σ < (k : ℝ)) (hq : 1 ≤ q) (hqk : q < k) (hnot : ¬ (k = 2 ∧ σ = 1)) :
    (blockMatrix ω σ k q (lambdaInf ω σ k)).det ≠ 0 := by
  have hnot3 : ¬ (k = 2 ∧ q = 1 ∧ σ = 1) := fun ⟨hk2, _, hσ1⟩ ↦ hnot ⟨hk2, hσ1⟩
  have hP := quadPn_lambdaInf_nonpos_and_eq_zero_iff hω.ne hσ hq hqk hkσ
  have hP_ne : quadPn ω σ k q (lambdaInf ω σ k) ≠ 0 := mt hP.2.mp hnot3
  have hkq : (q : ℝ) < k := by exact_mod_cast hqk
  rw [det_blockMatrix_eq_neg_sq_mul_quadPn hq hqk]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr hkq.ne'))) hP_ne

/-- Trivial kernel $\ker L(\lambda_\infty) = \{0\}$ whenever $(k, \sigma) \neq (2, 1)$
($\omega < 0$, $\sigma \in \{0, 1\}$, $k \ge 1$, $k > \sigma$). -/
theorem ker_linOp_lambdaInf_eq_bot {s : ℝ} (hs : 3 / 2 < s) {ω σ : ℝ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) {k : ℕ} (hk : 1 ≤ k) (hkσ : σ < (k : ℝ))
    (hnot : ¬ (k = 2 ∧ σ = 1)) :
    (linOp hs ω σ k hk (lambdaInf ω σ k) : Xs s →ₗ[ℝ] Xs s).ker = ⊥ := by
  let L_inf := linOp hs ω σ k hk (lambdaInf ω σ k)
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hu_eq : L_inf u = 0 := hu
  apply Subtype.ext
  apply CircleSobolev.ext
  funext r
  rw [ZeroMemClass.coe_zero, CircleSobolev.coeff_zero]
  by_cases hr1 : 1 ≤ r
  · rw [coeff_eq_ofReal_re_of_mem_Xs u.2 r]
    have hre_zero (m : ℤ) :
        (((L_inf u : Xs s) : CircleSobolev s ℂ).coeff m).re = 0 := by
      rw [hu_eq]
      simp
    have hblock_zero (q : ℕ) (hq : 1 ≤ q) (hqk : q < k) :
        ((u : CircleSobolev s ℂ).coeff (q : ℤ)).re = 0 ∧
          ((u : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re = 0 := by
      let v : Fin 2 → ℝ := ![((u : CircleSobolev s ℂ).coeff (q : ℤ)).re,
        ((u : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re]
      have hmul : (blockMatrix ω σ k q (lambdaInf ω σ k)).mulVec v = 0 := by
        ext i
        fin_cases i
        · have h1 := hre_zero (q : ℤ)
          rw [re_coeff_linOp_block_low hs ω σ hk hq hqk (lambdaInf ω σ k) u] at h1
          simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
        · have h2 := hre_zero ((2 * k - q : ℕ) : ℤ)
          rw [re_coeff_linOp_block_high hs ω σ hk hq hqk (lambdaInf ω σ k) u] at h2
          simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2
      have hdet := det_blockMatrix_lambdaInf_ne_zero hω hσ hkσ hq hqk hnot
      have hv0 : v = 0 := by
        have h := congr_arg ((blockMatrix ω σ k q (lambdaInf ω σ k))⁻¹.mulVec ·) hmul
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
          using h
      exact ⟨by simpa [v] using congr_fun hv0 0, by simpa [v] using congr_fun hv0 1⟩
    by_cases hr_lt : r < (k : ℤ)
    · have hq1 : 1 ≤ r.toNat := by omega
      have hqk : r.toNat < k := by omega
      have h0 := (hblock_zero r.toNat hq1 hqk).1
      rw [show (r.toNat : ℤ) = r by omega] at h0
      simp [h0]
    · by_cases hrk : r = (k : ℤ)
      · subst hrk
        have hk_re := hre_zero (k : ℤ)
        rw [re_coeff_linOp_carrier hs ω σ hk (lambdaInf ω σ k) u] at hk_re
        have hinf_pos : 0 < lambdaInf ω σ k := lambdaInf_pos hω hk hkσ
        have hfac : -2 * lambdaInf ω σ k * ((k : ℝ) - σ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hinf_pos.ne') (sub_ne_zero.mpr hkσ.ne')
        simp [(mul_eq_zero.mp hk_re).resolve_left hfac]
      · by_cases hr_tail : (2 * k : ℤ) ≤ r
        · have ht_re := hre_zero r
          rw [re_coeff_linOp_tail hs ω σ hk (lambdaInf ω σ k) u hr_tail,
            tailSymbol_lambdaInf (by omega : r ≠ 0) hkσ.ne'] at ht_re
          have hwr : ω / (r : ℝ) ≠ 0 := div_ne_zero hω.ne (Int.cast_ne_zero.mpr (by omega))
          simp [(mul_eq_zero.mp ht_re).resolve_left hwr]
        · have hq1 : 1 ≤ (2 * (k : ℤ) - r).toNat := by omega
          have hqk : (2 * (k : ℤ) - r).toNat < k := by omega
          have h0 := (hblock_zero (2 * (k : ℤ) - r).toNat hq1 hqk).2
          rw [show ((2 * k - (2 * (k : ℤ) - r).toNat : ℕ) : ℤ) = r by omega] at h0
          simp [h0]
  · exact u.2.1 r (by omega)

/-- **Full classification at the accumulation point $\lambda_\infty$**: for $s > 3/2$,
$\omega < 0$, $\sigma \in \{0, 1\}$, and $k \ge 1$ with $k > \sigma$, $L(\lambda_\infty)$ has
non-closed range and is not Fredholm, while
$\ker L(\lambda_\infty) = \mathrm{span}_{\mathbb{R}}\{e^{ix}\}$ if $(k, \sigma) = (2, 1)$ and
$\ker L(\lambda_\infty) = \{0\}$ otherwise. -/
theorem ker_linOp_lambdaInf_classification {s : ℝ} (hs : 3 / 2 < s) {ω σ : ℝ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) {k : ℕ} (hk : 1 ≤ k) (hkσ : σ < (k : ℝ)) :
    let L_inf := linOp hs ω σ k hk (lambdaInf ω σ k)
    ¬ IsClosed (LinearMap.range (L_inf : Xs s →ₗ[ℝ] Xs s) : Set (Xs s)) ∧
      ¬ L_inf.IsFredholm ∧
      (LinearMap.ker (L_inf : Xs s →ₗ[ℝ] Xs s) =
        if k = 2 ∧ σ = 1 then Submodule.span ℝ {modeXs s 1 le_rfl} else ⊥) := by
  intro L_inf
  have hlim : tailLimitSymbol ω σ k (lambdaInf ω σ k) = 0 :=
    tailLimitSymbol_lambdaInf hkσ.ne'
  obtain ⟨-, -, -, hnot_cl, hnot_fred⟩ :=
    not_isClosed_range_of_tailLimitSymbol_eq_zero hs ω σ hk hω.ne (lambdaInf ω σ k) hlim
  refine ⟨hnot_cl, hnot_fred, ?_⟩
  split_ifs with h21
  · rcases h21 with ⟨rfl, rfl⟩
    have hinf : lambdaInf ω 1 2 = -ω / 2 := lambdaInf_one_two ω
    simpa [L_inf, hinf] using (spherical_n1_k2_classification hs hω).2.2.2.2.2.2.1
  · exact ker_linOp_lambdaInf_eq_bot hs hω hσ hk hkσ h21

end

end Papers.arxiv_2609_23145
end
