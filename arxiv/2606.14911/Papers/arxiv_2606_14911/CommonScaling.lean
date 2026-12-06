module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangpu Guo, Xiang-Gen Xia, "Moving Target
   SAR Imaging Using Planar Arrays And Multidimensional Chinese Remainder Theorem (MD-CRT)--Part
   II: Two Subarray Designs", arXiv:2606.14911 (v1), https://arxiv.org/abs/2606.14911v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14911.Defs
public import Papers.arxiv_2606_14911.LatticeCRT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common-Scaling Two-Subarray Recovery Theorems

This module formalizes Section II-B and Section III of Guo and Xia (`arXiv:2606.14911v1`):
quantization and noisy remainder error bounds for the general two-subarray formulation,
noiseless common-scaling recovery, noisy common-scaling
recovery, unambiguous range preservation, and strict weakening of sufficient recovery conditions and
tightening of reconstruction error bounds relative to the general formulation.

## Main declarations

- `Papers.arxiv_2606_14911.targetParamVec_eq_scalingFactor_smul_freqVec`: fundamental relation
  $\mathbf{g} = \beta_j \mathbf{f}_j$.
- `Papers.arxiv_2606_14911.norm_quantError_le_half`,
  `Papers.arxiv_2606_14911.norm_combinedErrNoiseless_le`,
  `Papers.arxiv_2606_14911.norm_combinedErrNoisy_le`: $\ell_\infty$ quantization and noisy
  remainder bounds.
- `common_scaling_noiseless_recovery`: Theorem 1 establishing unique recovery of
  $\mathbf{f}^{\mathrm{int}}$ and the error bound $\|\hat{\mathbf{g}} - \mathbf{g}\|_\infty \le
  |\beta|/2$.
- `Papers.arxiv_2606_14911.common_scaling_noisy_bound_of_est`,
  `common_scaling_noisy_recovery`: Theorem 2 establishing robust noisy recovery of
  $\mathbf{f}^{\mathrm{int}}$ and the bound $\|\hat{\mathbf{g}} - \mathbf{g}\|_\infty \le
  |\beta|\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty + |\beta|/2$.
- `Papers.arxiv_2606_14911.isLcrm_smul_range_preserving`,
  `Papers.arxiv_2606_14911.common_scaling_noiseless_bound_lt_general`,
  `Papers.arxiv_2606_14911.common_scaling_noisy_bound_lt_general`,
  `Papers.arxiv_2606_14911.common_scaling_noisy_condition_weaker`: unambiguous range
  preservation and strict condition/bound comparisons.

## Source correspondence

- `part2.tex`: Section II (`part2.tex:190–410`, Eq. (6)–(28)) and Section III
  (`part2.tex:436–636`, Theorem 1 (`part2.tex:519–527`) and Theorem 2 (`part2.tex:616–625`)).

## Formalization Notes

- Theorem 2 (`part2.tex:616–625`) retains $\mathbf{f}^{\mathrm{int}} \in
  \mathcal{N}(\mathbf{R}_f)$ and adds the sharp non-wraparound guard ($\mathbf{f}^{\mathrm{int}}
  + \Delta\mathbf{r}_1 \in \mathcal{N}(\mathbf{R}_f)$) to prevent boundary wrap-around modulo
  $\mathbf{R}_f$; see `README.md#formalization-notes` and `ex5_boundary_wraparound_counterexample`.
-/

public section

namespace Papers.arxiv_2606_14911

open Matrix

section GeneralBounds

variable {n : ℕ}

private theorem abs_round_sub_self_le_half (x : ℝ) : |(round x : ℝ) - x| ≤ 1 / 2 := by
  rw [round_eq, abs_le]
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  constructor <;> linarith

/-- Componentwise nearest-integer rounding residual satisfies
$\|[\mathbf{v}] - \mathbf{v}\|_\infty \le \frac{1}{2}$ (`part2.tex:259–262`, Eq. (11)). -/
theorem norm_quantError_le_half (v : Fin n → ℝ) :
    ‖quantError v‖ ≤ 1 / 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [quantError_apply, Real.norm_eq_abs]
  exact abs_round_sub_self_le_half (v i)

/-- Rounding residual $\boldsymbol{\delta} = [k\mathbf{g}] - k\mathbf{g}$ satisfies
$\|\boldsymbol{\delta}\|_\infty \le \frac{1}{2}$ (`part2.tex:306–308`, Eq. (16)). -/
theorem norm_targetQuantErr_le_half (k : ℝ) (g : Fin 2 → ℝ) :
    ‖targetQuantErr k g‖ ≤ 1 / 2 := by
  rw [targetQuantErr_def]
  exact norm_quantError_le_half (k • g)

/-- Combined noiseless residual $\boldsymbol{\eta}_j = \boldsymbol{\delta} - k\beta_j\mathbf{e}_j$
satisfies $\|\boldsymbol{\eta}_j\|_\infty \le \frac{1}{2} + \frac{|k\beta_j|}{2}$ when
$\|\mathbf{e}_j\|_\infty \le \frac{1}{2}$ (`part2.tex:323–330`, Eq. (19)). -/
theorem norm_combinedErrNoiseless_le (k beta : ℝ) (g : Fin 2 → ℝ) {e : Fin 2 → ℝ}
    (he : ‖e‖ ≤ 1 / 2) :
    ‖combinedErrNoiseless k beta g e‖ ≤ 1 / 2 + |k * beta| / 2 := by
  rw [combinedErrNoiseless_def]
  have h1 := norm_sub_le (targetQuantErr k g) ((k * beta) • e)
  have h2 := norm_targetQuantErr_le_half k g
  have h3 : ‖(k * beta) • e‖ ≤ |k * beta| / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg (k * beta)]
  linarith

/-- Combined noisy residual $\tilde{\boldsymbol{\eta}}_j = \boldsymbol{\delta} -
k\beta_j\mathbf{e}_j - k\beta_j\Delta\mathbf{r}_j$ satisfies
$\|\tilde{\boldsymbol{\eta}}_j\|_\infty \le \frac{1}{2} + \frac{|k\beta_j|}{2} +
|k\beta_j|\|\Delta\mathbf{r}_j\|_\infty$ (`part2.tex:401–410`, Eq. (28)). -/
theorem norm_combinedErrNoisy_le (k beta : ℝ) (g : Fin 2 → ℝ) {e dr : Fin 2 → ℝ}
    (he : ‖e‖ ≤ 1 / 2) :
    ‖combinedErrNoisy k beta g e dr‖ ≤ 1 / 2 + |k * beta| / 2 + |k * beta| * ‖dr‖ := by
  rw [combinedErrNoisy_def]
  have h1 := norm_sub_le (targetQuantErr k g - (k * beta) • e) ((k * beta) • dr)
  have h2 : ‖targetQuantErr k g - (k * beta) • e‖ ≤ 1 / 2 + |k * beta| / 2 := by
    simpa [combinedErrNoiseless_def] using norm_combinedErrNoiseless_le k beta g he
  have h3 : ‖(k * beta) • dr‖ = |k * beta| * ‖dr‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  linarith

/-- Fundamental scaling identity $\mathbf{g} = \beta_j \mathbf{f}_j$ relating the parameter
vector $\mathbf{g}$ and normalized frequency vector $\mathbf{f}_j$
(`part2.tex:190–195`, Eq. (6)). -/
theorem targetParamVec_eq_scalingFactor_smul_freqVec {alpha R lam : ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (halpha : alpha * M.det ≠ 0) (hR : R * lam ≠ 0)
    (g : Fin 2 → ℝ) :
    g = scalingFactor alpha R lam M • freqVec alpha R lam M g := by
  rw [scalingFactor_def, freqVec_def, smul_smul]
  have hprod : (R * lam) / (alpha * M.det) * ((alpha * M.det) / (R * lam)) = 1 := by
    rw [div_mul_div_comm, mul_comm (R * lam), div_self (mul_ne_zero halpha hR)]
  rw [hprod, one_smul]

end GeneralBounds

section CommonScalingTheorems

/-- Under the common-scaling condition $\beta_1 = \beta_2$, the two
subarrays share the exact same normalized frequency vector $\mathbf{f}_1 = \mathbf{f}_2$
(`part2.tex:462–464`, Eq. (32)). -/
theorem common_scaling_freqVec_eq {alpha₁ alpha₂ R lam : ℝ}
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hcs : CommonScalingCondition alpha₁ alpha₂ R lam M₁ M₂)
    (g : Fin 2 → ℝ) :
    freqVec alpha₁ R lam M₁ g = freqVec alpha₂ R lam M₂ g := by
  rw [commonScalingCondition_def, scalingFactor_def, scalingFactor_def] at hcs
  rw [freqVec_def, freqVec_def]
  congr 1
  have hinv : ((R * lam) / (alpha₁ * M₁.det))⁻¹ = ((R * lam) / (alpha₂ * M₂.det))⁻¹ :=
    congr_arg Inv.inv hcs
  simpa [inv_div] using hinv

/-- Under common scaling, the noiseless estimate
$\hat{\mathbf{g}} = \beta \mathbf{f}^{\mathrm{int}}$ satisfies
$\hat{\mathbf{g}} - \mathbf{g} = \beta \mathbf{e}$ (`part2.tex:505–509`, Eq. (38)). -/
theorem common_scaling_g_sub_estimate {alpha R lam : ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (halpha : alpha * M.det ≠ 0) (hR : R * lam ≠ 0)
    (g : Fin 2 → ℝ) :
    let beta := scalingFactor alpha R lam M
    let f := freqVec alpha R lam M g
    beta • intVecToReal (vecRound f) - g = beta • quantError f := by
  dsimp only
  set beta := scalingFactor alpha R lam M
  set f := freqVec alpha R lam M g
  have hg : g = beta • f := targetParamVec_eq_scalingFactor_smul_freqVec halpha hR g
  conv_lhs => rhs; rw [hg]
  rw [← smul_sub, quantError_def]

/-- Noiseless reconstruction error bound $\|\hat{\mathbf{g}} - \mathbf{g}\|_\infty \le
\frac{|\beta|}{2}$ under common scaling (`part2.tex:511–515`, Eq. (39)). -/
theorem common_scaling_noiseless_error_bound {alpha R lam : ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (halpha : alpha * M.det ≠ 0) (hR : R * lam ≠ 0)
    (g : Fin 2 → ℝ) :
    let beta := scalingFactor alpha R lam M
    let f := freqVec alpha R lam M g
    ‖beta • intVecToReal (vecRound f) - g‖ ≤ |beta| / 2 := by
  dsimp only
  rw [common_scaling_g_sub_estimate halpha hR g, norm_smul, Real.norm_eq_abs]
  have he := norm_quantError_le_half (freqVec alpha R lam M g)
  nlinarith [abs_nonneg (scalingFactor alpha R lam M)]

/-- **Theorem 1 (Common-Scaling Noiseless Recovery)**:
Under $\beta_1 = \beta_2 = \beta$ and $\mathbf{R}_f =
\mathrm{lcrm}(\mathbf{N}_1, \mathbf{N}_2)$, if $\mathbf{f}^{\mathrm{int}} \in
\mathcal{N}(\mathbf{R}_f)$ satisfies $\mathbf{f}^{\mathrm{int}} \equiv \mathbf{r}_j
\pmod{\mathbf{N}_j}$ ($j = 1, 2$), then $\mathbf{f}^{\mathrm{int}}$ is uniquely recovered by
two-modulus MD-CRT and $\hat{\mathbf{g}} = \beta \mathbf{f}^{\mathrm{int}}$ satisfies
$\|\hat{\mathbf{g}} - \mathbf{g}\|_\infty \le \frac{|\beta|}{2}$. -/
theorem common_scaling_noiseless_recovery {alpha₁ alpha₂ R lam : ℝ}
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hcs : CommonScalingCondition alpha₁ alpha₂ R lam M₁ M₂)
    (halpha₁ : alpha₁ * M₁.det ≠ 0) (hR : R * lam ≠ 0)
    {N₁ N₂ Rf : Matrix (Fin 2) (Fin 2) ℤ} (hRf : IsLcrm N₁ N₂ Rf)
    (g : Fin 2 → ℝ) {r₁ r₂ : Fin 2 → ℤ}
    (hfInt : vecRound (freqVec alpha₁ R lam M₁ g) ∈ fpdIntSet Rf)
    (hcong₁ : MatrixCongruent N₁ (vecRound (freqVec alpha₁ R lam M₁ g)) r₁)
    (hcong₂ : MatrixCongruent N₂ (vecRound (freqVec alpha₂ R lam M₂ g)) r₂) :
    let beta := scalingFactor alpha₁ R lam M₁
    let fInt := vecRound (freqVec alpha₁ R lam M₁ g)
    exactMdcrtDecode N₁ N₂ Rf r₁ r₂ = fInt ∧
      (∀ f' : Fin 2 → ℤ, f' ∈ fpdIntSet Rf →
        MatrixCongruent N₁ f' r₁ → MatrixCongruent N₂ f' r₂ → f' = fInt) ∧
      ‖beta • intVecToReal fInt - g‖ ≤ |beta| / 2 := by
  let _ := hcs
  dsimp only
  have hfreq : freqVec alpha₁ R lam M₁ g = freqVec alpha₂ R lam M₂ g :=
    common_scaling_freqVec_eq hcs g
  have hcong₂' : MatrixCongruent N₂ (vecRound (freqVec alpha₁ R lam M₁ g)) r₂ := by
    rwa [hfreq]
  refine ⟨exactMdcrtDecode_eq hRf hfInt hcong₁ hcong₂', ?_, ?_⟩
  · intro f' hf' hc1 hc2
    exact exact_mdcrt_unique hRf hf' hfInt hc1 hc2 hcong₁ hcong₂'
  · exact common_scaling_noiseless_error_bound halpha₁ hR g

/-- Scaling invariance of the $\mathrm{lcrm}$ lattice:
when $\beta \ne 0$ and $\mathbf{R}_f = \mathrm{lcrm}(\mathbf{N}_1, \mathbf{N}_2)$, the scaled
lattice generated by $\beta\mathbf{R}_f$ equals the intersection of the scaled lattices
generated by $\beta\mathbf{N}_1$ and $\beta\mathbf{N}_2$. -/
theorem isLcrm_smul_range_preserving {n : ℕ} {beta : ℝ} (hbeta : beta ≠ 0)
    {N₁ N₂ Rf : Matrix (Fin n) (Fin n) ℤ} (hRf : IsLcrm N₁ N₂ Rf)
    (v : Fin n → ℝ) :
    (∃ m : Fin n → ℤ, v = (beta • Rf.map Int.cast) *ᵥ intVecToReal m) ↔
      (∃ m₁ : Fin n → ℤ, v = (beta • N₁.map Int.cast) *ᵥ intVecToReal m₁) ∧
      (∃ m₂ : Fin n → ℤ, v = (beta • N₂.map Int.cast) *ᵥ intVecToReal m₂) := by
  have hlat : intLatticeSet Rf = intLatticeSet N₁ ∩ intLatticeSet N₂ :=
    ((isLcrm_iff_intLatticeSet_eq N₁ N₂ Rf).mp hRf).2
  constructor
  · rintro ⟨m, rfl⟩
    have hm : Rf *ᵥ m ∈ intLatticeSet N₁ ∩ intLatticeSet N₂ :=
      hlat ▸ (mem_intLatticeSet_iff).mpr ⟨m, rfl⟩
    rcases (mem_intLatticeSet_iff).mp hm.1 with ⟨m₁, hm₁⟩
    rcases (mem_intLatticeSet_iff).mp hm.2 with ⟨m₂, hm₂⟩
    refine ⟨⟨m₁, ?_⟩, ⟨m₂, ?_⟩⟩
    · rw [smul_mulVec, ← intVecToReal_mulVec, hm₁, intVecToReal_mulVec, smul_mulVec]
    · rw [smul_mulVec, ← intVecToReal_mulVec, hm₂, intVecToReal_mulVec, smul_mulVec]
  · rintro ⟨⟨m₁, hv₁⟩, ⟨m₂, hv₂⟩⟩
    have heqR : beta • intVecToReal (N₁ *ᵥ m₁) = beta • intVecToReal (N₂ *ᵥ m₂) := by
      rw [intVecToReal_mulVec, ← smul_mulVec, ← hv₁, hv₂, smul_mulVec, intVecToReal_mulVec]
    have heqZ : N₁ *ᵥ m₁ = N₂ *ᵥ m₂ := by
      ext i
      have hi := congr_fun (smul_right_injective (Fin n → ℝ) hbeta heqR) i
      simp only [intVecToReal_apply] at hi
      exact Int.cast_injective hi
    have hmem : N₁ *ᵥ m₁ ∈ intLatticeSet Rf := by
      rw [hlat, Set.mem_inter_iff, mem_intLatticeSet_iff, mem_intLatticeSet_iff]
      exact ⟨⟨m₁, rfl⟩, ⟨m₂, heqZ⟩⟩
    rcases (mem_intLatticeSet_iff).mp hmem with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hv₁, smul_mulVec, ← intVecToReal_mulVec, hm, intVecToReal_mulVec, smul_mulVec]

/-- Strict noiseless error bound improvement (Eq. (39) vs Eq. (23), `part2.tex:511–515` and
`part2.tex:360–366`): for $k > 0$, $\frac{|\beta|}{2} < \frac{\beta_{\max}}{2} + \frac{1}{k}$
when $\beta_1 = \beta_2 = \beta$. -/
theorem common_scaling_noiseless_bound_lt_general {k : ℝ} (hk : 0 < k) (beta : ℝ) :
    |beta| / 2 < betaMax beta beta / 2 + 1 / k := by
  rw [betaMax_def, max_self]
  have hkpos : 0 < 1 / k := one_div_pos.mpr hk
  linarith

/-- Noisy reconstruction error bound for any
estimate $\hat{\mathbf{f}}^{\mathrm{int}}$ satisfying
$\|\hat{\mathbf{f}}^{\mathrm{int}} - \mathbf{f}^{\mathrm{int}}\|_\infty \le
\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty$. -/
theorem common_scaling_noisy_bound_of_est {alpha R lam : ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (halpha : alpha * M.det ≠ 0) (hR : R * lam ≠ 0)
    (g : Fin 2 → ℝ) {fHatInt : Fin 2 → ℤ} {dr₁ dr₂ : Fin 2 → ℝ}
    (hest : ‖intVecToReal fHatInt - intVecToReal (vecRound (freqVec alpha R lam M g))‖ ≤
      max ‖dr₁‖ ‖dr₂‖) :
    let beta := scalingFactor alpha R lam M
    ‖beta • intVecToReal fHatInt - g‖ ≤ |beta| * max ‖dr₁‖ ‖dr₂‖ + |beta| / 2 := by
  dsimp only
  set beta := scalingFactor alpha R lam M
  set f := freqVec alpha R lam M g
  set fInt := vecRound f
  have hsplit : beta • intVecToReal fHatInt - g =
      beta • (intVecToReal fHatInt - intVecToReal fInt) + (beta • intVecToReal fInt - g) := by
    rw [smul_sub]
    abel
  rw [hsplit]
  have htri := norm_add_le
    (beta • (intVecToReal fHatInt - intVecToReal fInt)) (beta • intVecToReal fInt - g)
  have h1 : ‖beta • (intVecToReal fHatInt - intVecToReal fInt)‖ ≤ |beta| * max ‖dr₁‖ ‖dr₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hest (abs_nonneg beta)
  have h2 : ‖beta • intVecToReal fInt - g‖ ≤ |beta| / 2 :=
    common_scaling_noiseless_error_bound halpha hR g
  linarith

/-- **Theorem 2 (Common-Scaling Noisy Recovery)** (`part2.tex:616–625`):
Under $\beta_1 = \beta_2 = \beta$, $\mathbf{R}_f =
\mathrm{lcrm}(\mathbf{N}_1, \mathbf{N}_2)$, and $\mathbf{G}_f =
\mathrm{gcld}(\mathbf{N}_1, \mathbf{N}_2)$, when $\mathbf{f}^{\mathrm{int}} \in
\mathcal{N}(\mathbf{R}_f)$, $\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty <
\frac{\Lambda_f}{4}$, and the non-wraparound guard $\mathbf{f}^{\mathrm{int}} +
\Delta\mathbf{r}_1 \in \mathcal{N}(\mathbf{R}_f)$ holds, the robust MD-CRT estimate
$\hat{\mathbf{f}}^{\mathrm{int}}$ recovers $\mathbf{f}^{\mathrm{int}}$ within
$\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty$ and $\hat{\mathbf{g}} =
\beta \hat{\mathbf{f}}^{\mathrm{int}}$ satisfies
$\|\hat{\mathbf{g}} - \mathbf{g}\|_\infty \le |\beta|\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty
+ \frac{|\beta|}{2}$. -/
theorem common_scaling_noisy_recovery {alpha₁ alpha₂ R lam : ℝ}
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hcs : CommonScalingCondition alpha₁ alpha₂ R lam M₁ M₂)
    (halpha₁ : alpha₁ * M₁.det ≠ 0) (hR : R * lam ≠ 0)
    {N₁ N₂ Rf Gf : Matrix (Fin 2) (Fin 2) ℤ}
    (hRf : IsLcrm N₁ N₂ Rf) (hGf : IsGcld N₁ N₂ Gf)
    (g : Fin 2 → ℝ) {r₁ r₂ dr₁ dr₂ : Fin 2 → ℤ}
    (hfInt : vecRound (freqVec alpha₁ R lam M₁ g) ∈ fpdIntSet Rf)
    (hcong₁ : MatrixCongruent N₁ (vecRound (freqVec alpha₁ R lam M₁ g)) r₁)
    (hcong₂ : MatrixCongruent N₂ (vecRound (freqVec alpha₂ R lam M₂ g)) r₂)
    (hnoise : max ‖intVecToReal dr₁‖ ‖intVecToReal dr₂‖ < minLatticeLinfDist Gf / 4)
    (hnowrap : vecRound (freqVec alpha₁ R lam M₁ g) + dr₁ ∈ fpdIntSet Rf) :
    let beta := scalingFactor alpha₁ R lam M₁
    let fInt := vecRound (freqVec alpha₁ R lam M₁ g)
    let fHatInt := robustMdcrtDecode N₁ N₂ Rf Gf (r₁ + dr₁) (r₂ + dr₂)
    ‖intVecToReal fHatInt - intVecToReal fInt‖ ≤
        max ‖intVecToReal dr₁‖ ‖intVecToReal dr₂‖ ∧
      ‖beta • intVecToReal fHatInt - g‖ ≤
        |beta| * max ‖intVecToReal dr₁‖ ‖intVecToReal dr₂‖ + |beta| / 2 := by
  let _ := hcs
  dsimp only
  have hfreq : freqVec alpha₁ R lam M₁ g = freqVec alpha₂ R lam M₂ g :=
    common_scaling_freqVec_eq hcs g
  have hcong₂' : MatrixCongruent N₂ (vecRound (freqVec alpha₁ R lam M₁ g)) r₂ := by
    rwa [hfreq]
  have hest := robust_mdcrt_recovery hRf hGf hfInt hcong₁ hcong₂' hnoise hnowrap
  exact ⟨hest, common_scaling_noisy_bound_of_est halpha₁ hR g hest⟩

/-- Strict noisy error bound improvement (Eq. (46) vs Eq. (30), `part2.tex:606–612` and
`part2.tex:426–434`): for $k > 0$, removing the intermediate rounding step eliminates the extra
$\frac{1}{k}$ term. -/
theorem common_scaling_noisy_bound_lt_general {k : ℝ} (hk : 0 < k) (beta : ℝ)
    (dr₁ dr₂ : Fin 2 → ℝ) :
    |beta| * max ‖dr₁‖ ‖dr₂‖ + |beta| / 2 <
      betaMax beta beta / 2 + max (|beta| * ‖dr₁‖) (|beta| * ‖dr₂‖) + 1 / k := by
  rw [betaMax_def, max_self, ← mul_max_of_nonneg _ _ (abs_nonneg beta)]
  have hkpos : 0 < 1 / k := one_div_pos.mpr hk
  linarith

/-- Strict weakening of the noisy robust recovery condition (Eq. (43) vs Eq. (29),
`part2.tex:582–584` and `part2.tex:415–423`): when $\Lambda = k|\beta|\Lambda_f$ with $k > 0$
and $\beta \ne 0$, the general condition $\frac{1}{2} + \frac{k\beta_{\max}}{2} +
k\max_{j=1,2}(|\beta_j|\|\Delta\mathbf{r}_j\|_\infty) < \frac{\Lambda}{4}$ strictly implies
$\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty < \frac{\Lambda_f}{4}$. -/
theorem common_scaling_noisy_condition_weaker {k beta Lambda_f : ℝ}
    (hk : 0 < k) (hbeta : beta ≠ 0) (dr₁ dr₂ : Fin 2 → ℝ)
    (hgen : 1 / 2 + k * betaMax beta beta / 2 +
      k * max (|beta| * ‖dr₁‖) (|beta| * ‖dr₂‖) < (k * |beta| * Lambda_f) / 4) :
    max ‖dr₁‖ ‖dr₂‖ < Lambda_f / 4 := by
  rw [betaMax_def, max_self, ← mul_max_of_nonneg _ _ (abs_nonneg beta)] at hgen
  have hkb : 0 < k * |beta| := mul_pos hk (abs_pos.mpr hbeta)
  have h1 : k * |beta| * max ‖dr₁‖ ‖dr₂‖ < (k * |beta| * Lambda_f) / 4 := by
    nlinarith [abs_nonneg beta]
  have h2 : k * |beta| * max ‖dr₁‖ ‖dr₂‖ < k * |beta| * (Lambda_f / 4) := by
    linarith [show (k * |beta| * Lambda_f) / 4 = k * |beta| * (Lambda_f / 4) by ring]
  exact lt_of_mul_lt_mul_left h2 hkb.le

end CommonScalingTheorems

end Papers.arxiv_2606_14911
