module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Bohr phenomenon for analytic and harmonic mappings on shifted disks",
   arXiv:2603.16834 (arXiv:2603.16834v1), https://arxiv.org/abs/2603.16834. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_16834.ImprovedHarmonic

/-!
# Full-Area Improved Harmonic Bohr Inequality on Shifted Disks: Counterexample and Repairs

Complete formalization of the counterexamples, universal repairs, and constant-dilatation repairs
for the full-area improved harmonic Bohr inequality (involving $S_\rho^\gamma(f)$) on the shifted
disks $\Omega_\gamma$ ($\gamma < 1$) from Vasudevarao Allu, Raju Biswas, and Rajib Mandal,
*Bohr phenomenon for analytic and harmonic mappings on shifted disks* (`arXiv:2603.16834v1` /
`arXiv:2603.16834`):

1. **Counterexample to the stated $(1 - k)^{-1}$-weighted inequality**: for every $\gamma < 1$, the
   univalent quasiconformal harmonic mapping $f(z) = \Psi_\gamma(z) + \overline{\frac{1}{10}
   \Psi_\gamma(z)}$ with $k = 99 / 100$ and $\rho = 1 / (2k + 3) = 50 / 249$ satisfies every
   standing and local hypothesis of the theorem, yet gives a sum exceeding $35 > 1$ for both
   `shiftedSubdiskArea` and `shiftedImageArea` (proved in both `shiftedTaylorCoeff` and explicit
   `HasSum` forms).
2. **Repaired universal inequality under $|g'(z)| \le k |h'(z)|$**: using
   $S_\rho^\gamma(h + \overline{g}) \le S_\rho^\gamma(h)$, the full-area inequality holds
   universally with `sharpHarmonicAreaConst k` (and hence with the proof-derived non-diverging
   constant $2(k+2)^2(k+1)/(2k+3)^2$) up to $\rho_0 = 1 / (2k + 3)$ for both `shiftedSubdiskArea`
   and `shiftedImageArea`.
3. **Repaired constant-dilatation inequality under $|g'(z)| = k |h'(z)|$**: for mappings
   satisfying $|g'(z)| = k |h'(z)|$ on $\Omega_\gamma$, $S_\rho^\gamma(h + \overline{g}) =
   (1 - k^2) S_\rho^\gamma(h)$, so both `sharpConstDilatationAreaConst k` and
   `paperFullHarmonicAreaConst k` hold up to $\rho_0 = 1 / (2k + 3)$, and both the radius
   $1 / (2k + 3)$ and the upgraded constant `sharpConstDilatationAreaConst k` are sharp on
   `shiftedHarmonicExtremal`.

## Main declarations

* `Papers.arxiv_2603_16834.counterexample_full_harmonic_area_bohr`,
  `Papers.arxiv_2603_16834.counterexample_full_harmonic_area_bohr_hasSum`.
* `Papers.arxiv_2603_16834.shiftedSubdiskArea_add_conj_le_holomorphic`,
  `shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_fullSubdiskArea_le_one`,
  `shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_fullImageArea_le_one`,
  `Papers.arxiv_2603_16834.repaired_full_harmonic_bohr_subdiskArea_hasSum`,
  `Papers.arxiv_2603_16834.repaired_full_harmonic_bohr_imageArea_hasSum`,
  `Papers.arxiv_2603_16834.shiftedMajorant_harmonic_add_proofConst_fullSubdiskArea_le_one`.
* `Papers.arxiv_2603_16834.shiftedSubdiskArea_add_conj_eq_one_sub_sq_mul_of_norm_deriv_eq`,
  `Papers.arxiv_2603_16834.shiftedMajorant_constDilatation_add_sharpConst_fullSubdiskArea_le_one`,
  `Papers.arxiv_2603_16834.shiftedMajorant_constDilatation_add_sharpConst_fullImageArea_le_one`,
  `Papers.arxiv_2603_16834.shiftedMajorant_constDilatation_add_paperConst_fullSubdiskArea_le_one`,
  `Papers.arxiv_2603_16834.shiftedMajorant_constDilatation_add_paperConst_fullImageArea_le_one`,
  `Papers.arxiv_2603_16834.sharp_constDilatation_full_harmonic_bohr_subdiskArea_hasSum`,
  `Papers.arxiv_2603_16834.constDilatation_full_harmonic_bohr_subdiskArea_hasSum`,
  `Papers.arxiv_2603_16834.exists_constDilatation_one_lt_of_radius_gt`,
  `Papers.arxiv_2603_16834.exists_constDilatation_one_lt_of_gt_sharpConstDilatationAreaConst`.

## Source correspondence

In `P1_Allu_Biswas_Mandal.tex`:

* `\label{th3}` (lines 230–234, proof lines 373–432): counterexamples, universal full-area
  repairs, and constant-dilatation repairs + sharpness.

## Formalization Notes

* **Full-area weight in `\label{th3}` (`v1`)**:
  In `\label{th3}` (lines 230–234), the stated area weight $2(k+2)^2(k+1)/((1-k)(2k+3)^2)$ diverges
  as $k \to 1^-$ and does not hold under the hypothesis $|g'(z)| \le k|h'(z)|$: for every
  $\gamma < 1$, the univalent quasiconformal harmonic mapping $h(z) = \Psi_\gamma(z)$,
  $g(z) = \frac{1}{10}\Psi_\gamma(z)$ with $k = 99/100$ and $\rho = 1/(2k+3) = 50/249$ gives a sum
  exceeding $1$ (`counterexample_full_harmonic_area_bohr`). Under $|g'(z)| \le k|h'(z)|$, the bound
  $S_\rho^\gamma(f) \le S_\rho^\gamma(h)$ yields the inequality with `sharpHarmonicAreaConst k`
  (and hence with the constant $2(k+2)^2(k+1)/(2k+3)^2$ derived at line 412 of the proof modulo
  extraneous $(1-\gamma)^{-2}$ Jacobian factors). Under constant dilatation $|g'(z)| = k|h'(z)|$
  (as satisfied by the extremal family $f_4$ in lines 414–432),
  $S_\rho^\gamma(f) = (1 - k^2) S_\rho^\gamma(h)$, so both `paperFullHarmonicAreaConst k` and the
  strictly larger sharp weight `sharpConstDilatationAreaConst k` hold up to $\rho_0 = 1/(2k+3)$.
-/

@[expose] public section

namespace Papers.arxiv_2603_16834

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

/-! ### 1. Counterexample to the Stated $(1 - k)^{-1}$-Weighted Full-Area Inequality -/

section Counterexample

private lemma one_div_two_mul_add_three_pos {k : ℝ} (hk : 0 ≤ k) :
    0 < 1 / (2 * k + 3) := by positivity

private lemma one_div_two_mul_add_three_lt_one {k : ℝ} (hk : 0 ≤ k) :
    1 / (2 * k + 3) < 1 :=
  (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith : (3 : ℝ) ≤ 2 * k + 3)).trans_lt
    (by norm_num)

private lemma shiftedTaylorCoeff_toUnitDisk_zero {γ : ℝ} (hγ : γ ≠ 1) :
    shiftedTaylorCoeff γ (toUnitDisk γ) 0 = 0 := by
  rw [shiftedTaylorCoeff_zero, toUnitDisk_shiftedCenter hγ]

private lemma shiftedTaylorCoeff_toUnitDisk_succ {γ : ℝ} (hγ : γ < 1) (n : ℕ) :
    shiftedTaylorCoeff γ (toUnitDisk γ) (n + 1) =
      if n = 0 then (1 : ℂ) - (γ : ℂ) else 0 := by
  have hdiff := (differentiable_toUnitDisk γ).differentiableOn (s := shiftedDisk γ)
  have hcomp : toUnitDisk γ ∘ fromUnitDisk γ = id := by
    ext ξ
    exact toUnitDisk_fromUnitDisk hγ.ne ξ
  have htc := taylorCoeffAtZero_comp_fromUnitDisk hγ hdiff (n + 1)
  rw [hcomp, Complex.taylorCoeffAtZero_id] at htc
  rcases n with _ | m
  · simp only [↓reduceIte] at htc
    have h1 : (1 : ℂ) - (γ : ℂ) ≠ 0 := by
      have hr : (1 : ℝ) - γ ≠ 0 := (sub_pos.mpr hγ).ne'
      exact_mod_cast hr
    have h' : ((1 : ℂ) - (γ : ℂ))⁻¹ * shiftedTaylorCoeff γ (toUnitDisk γ) 1 = 1 := by
      simpa [div_eq_inv_mul, mul_comm] using htc.symm
    have hres : shiftedTaylorCoeff γ (toUnitDisk γ) 1 = (1 : ℂ) - (γ : ℂ) := by
      calc
        shiftedTaylorCoeff γ (toUnitDisk γ) 1
            = ((1 : ℂ) - (γ : ℂ)) * (((1 : ℂ) - (γ : ℂ))⁻¹ *
                shiftedTaylorCoeff γ (toUnitDisk γ) 1) := by
              rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul]
        _ = (1 : ℂ) - (γ : ℂ) := by rw [h', mul_one]
    exact hres
  · rw [ite_eq_right_iff.mpr (by intro h; omega)] at htc
    have hpow : ((1 : ℂ) - (γ : ℂ)) ^ (m + 1 + 1) ≠ 0 := by
      have hr : (1 : ℝ) - γ ≠ 0 := (sub_pos.mpr hγ).ne'
      exact pow_ne_zero _ (by exact_mod_cast hr)
    have h0 : shiftedTaylorCoeff γ (toUnitDisk γ) (m + 1 + 1) = 0 :=
      (div_eq_zero_iff.mp htc.symm).resolve_right hpow
    rw [ite_eq_right_iff.mpr (by intro h; exact absurd h (Nat.succ_ne_zero m))]
    exact h0

private lemma hasSum_toUnitDisk_shiftedDisk {γ : ℝ} (hγ : γ < 1) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (if n = 1 then (1 : ℂ) - (γ : ℂ) else 0) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n)
      (toUnitDisk γ z) := by
  refine (hasSum_ite_eq 1 (((1 : ℂ) - (γ : ℂ)) * (z + (γ : ℂ) / (1 - (γ : ℂ))))).congr_fun
      ?_ |>.trans_eq ?_
  · intro n
    split_ifs with hn
    · subst hn; simp
    · simp
  · rw [toUnitDisk_apply]
    have h1 : (1 : ℂ) - (γ : ℂ) ≠ 0 := by
      have hr : (1 : ℝ) - γ ≠ 0 := (sub_pos.mpr hγ).ne'
      exact_mod_cast hr
    have hid : z + (γ : ℂ) / (1 - (γ : ℂ)) =
        (z * (1 - (γ : ℂ)) + (γ : ℂ)) / (1 - (γ : ℂ)) := by
      field_simp [h1]
    rw [hid, mul_div_cancel₀ _ h1]
    exact congrArg nhds (by ring)

private lemma hasSum_tenth_toUnitDisk_shiftedDisk {γ : ℝ} (hγ : γ < 1) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (if n = 0 then (((1 / 10 : ℂ) * ((1 : ℂ) - (γ : ℂ)))) else 0) *
          (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1))
      ((1 / 10 : ℂ) * toUnitDisk γ z) := by
  refine (hasSum_ite_eq 0 (((1 / 10 : ℂ) * ((1 : ℂ) - (γ : ℂ))) *
      (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ 1)).congr_fun ?_ |>.trans_eq ?_
  · intro n
    split_ifs with hn
    · subst hn; simp
    · simp
  · rw [pow_one, toUnitDisk_apply]
    have h1 : (1 : ℂ) - (γ : ℂ) ≠ 0 := by
      have hr : (1 : ℝ) - γ ≠ 0 := (sub_pos.mpr hγ).ne'
      exact_mod_cast hr
    have hid : z + (γ : ℂ) / (1 - (γ : ℂ)) =
        (z * (1 - (γ : ℂ)) + (γ : ℂ)) / (1 - (γ : ℂ)) := by
      field_simp [h1]
    rw [hid, mul_assoc, mul_div_cancel₀ _ h1]
    exact congrArg nhds (by ring)

/-- **Counterexample to the $(1 - k)^{-1}$-weighted full-area harmonic Bohr inequality
(`shiftedTaylorCoeff` form)**: for EVERY $\gamma < 1$, the univalent quasiconformal harmonic
mapping $f(z) = \Psi_\gamma(z) + \overline{\frac{1}{10}\Psi_\gamma(z)}$ with $k = 99 / 100$
and $\rho = 1 / (2k + 3) = 50 / 249$ satisfies every standing and local hypothesis of the theorem
(analyticity, $|h(z)| < 1$ on $\Omega_\gamma$, harmonicity, sense-preservingness, local
univalence, $K$-quasiregularity, global injectivity on $\Omega_\gamma$, $g(c_\gamma) = 0$, and
$|g'(z)| \le k |h'(z)|$), yet strictly violates the inequality for both `shiftedSubdiskArea` and
`shiftedImageArea`. -/
theorem counterexample_full_harmonic_area_bohr {γ : ℝ} (hγ : γ < 1) :
    let h : ℂ → ℂ := toUnitDisk γ
    let g : ℂ → ℂ := fun z ↦ (1 / 10 : ℂ) * toUnitDisk γ z
    let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
    let k : ℝ := 99 / 100
    let ρ : ℝ := 1 / (2 * k + 3)
    k ∈ Set.Ico (0 : ℝ) 1 ∧
      0 < ρ ∧
      ρ ≤ 1 / (2 * k + 3) ∧
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧
      (∀ z ∈ shiftedDisk γ, ‖h z‖ < 1) ∧
      DifferentiableOn ℂ g (shiftedDisk γ) ∧
      g (shiftedCenter γ) = 0 ∧
      InnerProductSpace.HarmonicOnNhd f (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn f (shiftedDisk γ) ∧
      IsLocallyUnivalentOn (shiftedDisk γ) f ∧
      Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k) f (shiftedDisk γ) ∧
      Set.InjOn f (shiftedDisk γ) ∧
      (∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖) ∧
      1 < shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperFullHarmonicAreaConst k * (shiftedSubdiskArea γ f ρ / Real.pi) ∧
      1 < shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperFullHarmonicAreaConst k * (shiftedImageArea γ f ρ / Real.pi) := by
  intro h g f k ρ
  have hk_ico : k ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num [k], by norm_num [k]⟩
  have hρ_val : ρ = 50 / 249 := by norm_num [ρ, k]
  have hρ0 : 0 < ρ := by norm_num [hρ_val]
  have hρ1 : ρ < 1 := by norm_num [hρ_val]
  have hh_bd : IsBoundedAnalyticOn (shiftedDisk γ) h := isBoundedAnalyticOn_toUnitDisk hγ
  have hh_lt : ∀ z ∈ shiftedDisk γ, ‖h z‖ < 1 := fun z hz ↦
    mem_ball_zero_iff.mp ((mem_shiftedDisk_iff_mem_unitDisk hγ).mp hz)
  have hg_diff : DifferentiableOn ℂ g (shiftedDisk γ) :=
    ((differentiable_toUnitDisk γ).const_mul (1 / 10 : ℂ)).differentiableOn
  have hg0 : g (shiftedCenter γ) = 0 := by
    simp only [g, toUnitDisk_shiftedCenter hγ.ne, mul_zero]
  have hh_nhd : AnalyticOnNhd ℂ h (shiftedDisk γ) :=
    hh_bd.differentiableOn.analyticOnNhd (isOpen_shiftedDisk γ)
  have hg_nhd : AnalyticOnNhd ℂ g (shiftedDisk γ) :=
    hg_diff.analyticOnNhd (isOpen_shiftedDisk γ)
  have hf_harm : InnerProductSpace.HarmonicOnNhd f (shiftedDisk γ) :=
    Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh_nhd hg_nhd
  have hderiv_h : ∀ z : ℂ, deriv h z = 1 - (γ : ℂ) := deriv_toUnitDisk γ
  have hderiv_g : ∀ z : ℂ, deriv g z = (1 / 10 : ℂ) * (1 - (γ : ℂ)) := fun z ↦ by
    dsimp only [g]
    rw [deriv_const_mul_field, deriv_toUnitDisk]
  have h1mg_pos : 0 < 1 - γ := sub_pos.mpr hγ
  have hnorm_h : ∀ z : ℂ, ‖deriv h z‖ = 1 - γ := fun z ↦ by
    rw [hderiv_h, show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg h1mg_pos.le]
  have hnorm_g : ∀ z : ℂ, ‖deriv g z‖ = (1 / 10 : ℝ) * (1 - γ) := fun z ↦ by
    rw [hderiv_g, norm_mul, show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by norm_num),
      show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg h1mg_pos.le]
  have hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖ := fun z _ ↦ by
    rw [hnorm_g, hnorm_h]
    have hk_ge : (1 / 10 : ℝ) ≤ k := by norm_num [k]
    exact mul_le_mul_of_nonneg_right hk_ge h1mg_pos.le
  have hdil_le : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ ‖deriv h z‖ := fun z hz ↦
    (hdil z hz).trans (mul_le_of_le_one_left (norm_nonneg _) hk_ico.2.le)
  have hf_sp : Complex.IsSensePreservingOn f (shiftedDisk γ) := by
    rw [Complex.isSensePreservingOn_add_conj_iff
      (fun z hz ↦ hh_bd.differentiableOn.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz))
      (fun z hz ↦ hg_diff.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz))]
    intro z _
    rw [hnorm_g, hnorm_h]
    nlinarith [h1mg_pos]
  have hf_loc : IsLocallyUnivalentOn (shiftedDisk γ) f :=
    ((isLocallyUnivalentOn_and_isSensePreservingOn_iff_complexJacobian_pos hf_harm).mpr
      (Complex.isSensePreservingOn_iff_complexJacobian_pos.mp hf_sp)).1
  have hf_qr : Complex.IsQuasiregularHarmonicOn
      (Complex.maximalDilatation k) f (shiftedDisk γ) := by
    rw [isQuasiregularHarmonicOn_add_conj_maximalDilatation_iff hk_ico hh_nhd hg_nhd]
    intro z _
    have hne : deriv h z ≠ 0 := by
      rw [hderiv_h]
      exact_mod_cast h1mg_pos.ne'
    refine ⟨hne, ?_⟩
    rw [norm_div, hnorm_g, hnorm_h, mul_div_assoc, div_self h1mg_pos.ne', mul_one]
    norm_num [k]
  have hf_inj : Set.InjOn f (shiftedDisk γ) := by
    intro z₁ _ z₂ _ heq
    have hconj10 : conj (1 / 10 : ℂ) = (1 / 10 : ℂ) := by
      rw [show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
    have heq' : h z₁ - h z₂ = conj (g z₂ - g z₁) := by
      dsimp only [f] at heq
      rw [map_sub]
      linear_combination heq
    have hshear : h z₁ - h z₂ = -((1 / 10 : ℂ) * conj (h z₁ - h z₂)) := by
      have hg_diff_eq : g z₂ - g z₁ = -((1 / 10 : ℂ) * (h z₁ - h z₂)) := by
        dsimp only [g, h]
        ring
      rw [hg_diff_eq, map_neg, map_mul, hconj10] at heq'
      exact heq'
    have hnorm : ‖h z₁ - h z₂‖ = (1 / 10 : ℝ) * ‖h z₁ - h z₂‖ := by
      calc
        ‖h z₁ - h z₂‖ = ‖-((1 / 10 : ℂ) * conj (h z₁ - h z₂))‖ := congrArg norm hshear
        _ = (1 / 10 : ℝ) * ‖h z₁ - h z₂‖ := by
          rw [norm_neg, norm_mul, Complex.norm_conj,
            show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_of_nonneg (by norm_num)]
    have hz_eq : h z₁ = h z₂ := sub_eq_zero.mp (norm_eq_zero.mp (by linarith))
    exact (shiftedAffineHomeomorph γ hγ.ne).symm.injective hz_eq
  have hmaj_h : shiftedMajorant γ h ρ = ρ := by
    rw [shiftedMajorant_eq_bohrMajorant_comp_fromUnitDisk hγ hh_bd.differentiableOn]
    have hcomp : h ∘ fromUnitDisk γ = id := by ext ξ; exact toUnitDisk_fromUnitDisk hγ.ne ξ
    rw [hcomp, Complex.bohrMajorant_def]
    refine (hasSum_ite_eq 1 ρ).tsum_eq.symm.trans (tsum_congr fun n ↦ ?_) |>.symm
    rcases n with _ | _ | m <;> simp
  have hmaj_g : (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) =
      (1 / 10 : ℝ) * ρ := by
    have hcomp : g ∘ fromUnitDisk γ = fun ξ ↦ (1 / 10 : ℂ) * ξ := by
      ext ξ
      simp only [Function.comp_apply, g, toUnitDisk_fromUnitDisk hγ.ne]
    have htc_g : ∀ n : ℕ, ‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1) =
        if n = 0 then (1 / 10 : ℝ) else 0 := fun n ↦ by
      rw [← norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hg_diff (n + 1), hcomp]
      have hderiv_comp : ∀ m : ℕ,
          Complex.taylorCoeffAtZero (fun ξ : ℂ ↦ (1 / 10 : ℂ) * ξ) m =
            if m = 1 then (1 / 10 : ℂ) else 0 := fun m ↦ by
        refine (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk
          (c := fun j ↦ if j = 1 then (1 / 10 : ℂ) else 0) (fun ξ _ ↦ ?_)).2 m
        refine (hasSum_ite_eq 1 ((1 / 10 : ℂ) * ξ)).congr_fun fun j ↦ ?_
        split_ifs with hj
        · subst hj; simp
        · simp
      rw [hderiv_comp]
      rcases n with _ | m
      · norm_num
      · simp
    simp_rw [htc_g]
    refine (tsum_congr fun n ↦ ?_).trans (hasSum_ite_eq 0 ((1 / 10 : ℝ) * ρ)).tsum_eq
    rcases n with _ | m <;> simp
  have hsub_area : shiftedSubdiskArea γ f ρ / Real.pi = (99 / 100 : ℝ) * ρ ^ 2 := by
    have hcomp_h : h ∘ fromUnitDisk γ = id := by ext ξ; exact toUnitDisk_fromUnitDisk hγ.ne ξ
    have hcomp_g : g ∘ fromUnitDisk γ = fun ξ ↦ (1 / 10 : ℂ) * ξ := by
      ext ξ
      simp only [Function.comp_apply, g, toUnitDisk_fromUnitDisk hγ.ne]
    have harea_h : Complex.discSubdiskArea id ρ / Real.pi = ρ ^ 2 := by
      rw [Complex.discSubdiskArea_div_pi_eq_tsum_succ differentiableOn_id hρ0.le hρ1]
      refine (tsum_congr fun n ↦ ?_).trans (hasSum_ite_eq 0 (ρ ^ 2)).tsum_eq
      rcases n with _ | m <;> simp
    have harea_g : Complex.discSubdiskArea (fun ξ : ℂ ↦ (1 / 10 : ℂ) * ξ) ρ / Real.pi =
        (1 / 100 : ℝ) * ρ ^ 2 := by
      have hderiv10 : ∀ ξ : ℂ, deriv (fun ξ : ℂ ↦ (1 / 10 : ℂ) * ξ) ξ = (1 / 10 : ℂ) :=
        fun ξ ↦ by simp
      have hnorm10 : ‖(1 / 10 : ℂ)‖ = (1 / 10 : ℝ) := by
        rw [show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg (by norm_num)]
      have hpt : (∫ ξ in Metric.ball (0 : ℂ) ρ,
            ‖deriv (fun ξ : ℂ ↦ (1 / 10 : ℂ) * ξ) ξ‖ ^ 2) =
          (1 / 100 : ℝ) * Complex.discSubdiskArea id ρ := by
        rw [Complex.discSubdiskArea_def, ← integral_const_mul]
        refine setIntegral_congr_fun isOpen_ball.measurableSet fun ξ _ ↦ ?_
        rw [hderiv10 ξ, hnorm10]
        change (1 / 10 : ℝ) ^ 2 = (1 / 100 : ℝ) * ‖deriv (fun z : ℂ ↦ z) ξ‖ ^ 2
        rw [deriv_id'', norm_one, one_pow, mul_one]
        norm_num
      rw [Complex.discSubdiskArea_def, hpt, mul_div_assoc, harea_h]
    rw [shiftedSubdiskArea_add_conj_eq_sub hγ hh_bd.differentiableOn hg_diff hρ1, sub_div,
      hcomp_h, hcomp_g, harea_h, harea_g]
    ring
  have himg_area : shiftedImageArea γ f ρ / Real.pi = (99 / 100 : ℝ) * ρ ^ 2 := by
    rw [shiftedImageArea_add_conj_eq_shiftedSubdiskArea_of_injOn hγ hh_bd.differentiableOn
        hg_diff hdil_le hρ1 (hf_inj.mono (shiftedSubdisk_subset_shiftedDisk hγ hρ1.le)),
      hsub_area]
  have hgt_num : 1 < ρ + (1 / 10 : ℝ) * ρ +
      paperFullHarmonicAreaConst k * ((99 / 100 : ℝ) * ρ ^ 2) := by
    rw [paperFullHarmonicAreaConst_def, hρ_val]
    norm_num [k]
  refine ⟨hk_ico, hρ0, le_rfl, hh_bd, hh_lt, hg_diff, hg0, hf_harm, hf_sp, hf_loc, hf_qr, hf_inj,
    hdil, ?_, ?_⟩
  · rw [hmaj_h, hmaj_g, hsub_area]
    exact hgt_num
  · rw [hmaj_h, hmaj_g, himg_area]
    exact hgt_num

/-- Explicit `HasSum` counterexample to the $(1 - k)^{-1}$-weighted full-area harmonic Bohr
inequality for every $\gamma < 1$. -/
theorem counterexample_full_harmonic_area_bohr_hasSum {γ : ℝ} (hγ : γ < 1) :
    let h : ℂ → ℂ := toUnitDisk γ
    let g : ℂ → ℂ := fun z ↦ (1 / 10 : ℂ) * toUnitDisk γ z
    let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
    let a : ℕ → ℂ := fun n ↦ if n = 1 then (1 : ℂ) - (γ : ℂ) else 0
    let b : ℕ → ℂ := fun n ↦ if n = 1 then (1 / 10 : ℂ) * ((1 : ℂ) - (γ : ℂ)) else 0
    let k : ℝ := 99 / 100
    let ρ : ℝ := 1 / (2 * k + 3)
    k ∈ Set.Ico (0 : ℝ) 1 ∧
      0 < ρ ∧
      ρ ≤ 1 / (2 * k + 3) ∧
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧
      (∀ z ∈ shiftedDisk γ,
        HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z)) ∧
      (∀ z ∈ shiftedDisk γ,
        HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z)) ∧
      InnerProductSpace.HarmonicOnNhd f (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn f (shiftedDisk γ) ∧
      Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k) f (shiftedDisk γ) ∧
      Set.InjOn f (shiftedDisk γ) ∧
      (∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖) ∧
      1 < (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperFullHarmonicAreaConst k * (shiftedSubdiskArea γ f ρ / Real.pi) ∧
      1 < (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperFullHarmonicAreaConst k * (shiftedImageArea γ f ρ / Real.pi) := by
  intro h g f a b k ρ
  obtain ⟨hk_ico, hρ0, hρk, hh_bd, _, _, _, hf_harm, hf_sp, _, hf_qr, hf_inj, hdil,
    hgt_sub, hgt_img⟩ := counterexample_full_harmonic_area_bohr hγ
  have ha_eq : ∀ n : ℕ, a n = shiftedTaylorCoeff γ h n := fun n ↦ by
    rcases n with _ | m
    · simp [a, h, shiftedTaylorCoeff_toUnitDisk_zero hγ.ne]
    · rw [shiftedTaylorCoeff_toUnitDisk_succ hγ m]
      rcases m with _ | j
      · simp [a]
      · simp [a]
  have hb_eq : ∀ n : ℕ, b (n + 1) = shiftedTaylorCoeff γ g (n + 1) := fun n ↦ by
    have hb_sum : ∀ z ∈ shiftedDisk γ,
        HasSum (fun m : ℕ ↦ b (m + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (m + 1)) (g z) :=
      fun z _ ↦ by
        refine (hasSum_tenth_toUnitDisk_shiftedDisk hγ z).congr_fun fun m ↦ ?_
        rcases m with _ | j <;> simp [b]
    exact ((differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hb_sum).2.2 n).symm
  have hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z) :=
    fun z _ ↦ hasSum_toUnitDisk_shiftedDisk hγ z
  have hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z) :=
    fun z _ ↦ by
      refine (hasSum_tenth_toUnitDisk_shiftedDisk hγ z).congr_fun fun m ↦ ?_
      rcases m with _ | j <;> simp [b]
  refine ⟨hk_ico, hρ0, hρk, hh_bd, hh_sum, hg_sum, hf_harm, hf_sp, hf_qr, hf_inj, hdil, ?_, ?_⟩
  · simpa only [ha_eq, hb_eq, ← shiftedMajorant_def] using hgt_sub
  · simpa only [ha_eq, hb_eq, ← shiftedMajorant_def] using hgt_img

end Counterexample

/-! ### 2. Repaired Universal Full-Area Harmonic Bohr Inequality under $|g'| \le k |h'|$ -/

section UniversalRepair

/-- Area monotonicity $S_\rho^\gamma(h + \overline{g}) \le S_\rho^\gamma(h)$ for $\gamma < 1$,
$\rho < 1$, and analytic components $h, g$ on `shiftedDisk γ`. -/
theorem shiftedSubdiskArea_add_conj_le_holomorphic {γ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    {ρ : ℝ} (hρ1 : ρ < 1) :
    shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ ≤ shiftedSubdiskArea γ h ρ := by
  rw [shiftedSubdiskArea_add_conj_eq_sub hγ hh hg hρ1,
    shiftedSubdiskArea_eq_discSubdiskArea_comp_fromUnitDisk hγ hh hρ1.le]
  exact sub_le_self _ (Complex.discSubdiskArea_nonneg _ _)

private lemma shiftedSubdiskArea_add_conj_nonneg_of_norm_deriv_le {γ : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h (shiftedDisk γ))
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ ‖deriv h z‖) {ρ : ℝ} (hρ1 : ρ < 1) :
    0 ≤ shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ := by
  rw [shiftedSubdiskArea_add_conj_eq_sub hγ hh hg hρ1, sub_nonneg, Complex.discSubdiskArea_def,
    Complex.discSubdiskArea_def]
  refine setIntegral_mono_on
    (Complex.integrableOn_norm_deriv_sq_ball
      (hg.comp (differentiable_fromUnitDisk γ).differentiableOn
        (mapsTo_fromUnitDisk_shiftedDisk hγ)) hρ1)
    (Complex.integrableOn_norm_deriv_sq_ball
      (hh.comp (differentiable_fromUnitDisk γ).differentiableOn
        (mapsTo_fromUnitDisk_shiftedDisk hγ)) hρ1)
    isOpen_ball.measurableSet fun ξ hξ ↦ ?_
  have hz : fromUnitDisk γ ξ ∈ shiftedDisk γ :=
    mapsTo_fromUnitDisk_shiftedDisk hγ (Metric.ball_subset_ball hρ1.le hξ)
  rw [deriv_comp ξ (hg.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz))
      (differentiable_fromUnitDisk γ ξ),
    deriv_comp ξ (hh.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz))
      (differentiable_fromUnitDisk γ ξ), norm_mul, norm_mul, sq_le_sq₀ (by positivity)
      (by positivity)]
  exact mul_le_mul_of_nonneg_right (hdil _ hz) (norm_nonneg _)

/-- **Repaired universal improved harmonic Bohr inequality with full area $S_\rho^\gamma(f)$**:
under the exact hypotheses of the full-area theorem (`‖deriv g z‖ ≤ k * ‖deriv h z‖` with
$k \ge 0$), the inequality holds with `sharpHarmonicAreaConst k` up to $\rho_0 = 1 / (2k + 3)$ for
`shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ`. -/
theorem shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_fullSubdiskArea_le_one {γ k ρ : ℝ}
    (hγ : γ < 1) (hk : 0 ≤ k) {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpHarmonicAreaConst k *
          (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have hρ1 : ρ < 1 := hρk.trans_lt (one_div_two_mul_add_three_lt_one hk)
  have harea := shiftedSubdiskArea_add_conj_le_holomorphic hγ hh.differentiableOn hg hρ1
  have hmul : sharpHarmonicAreaConst k *
        (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      sharpHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ / Real.pi) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right harea Real.pi_pos.le)
      (sharpHarmonicAreaConst_nonneg hk)
  exact (by linarith : _ ≤ shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      sharpHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ / Real.pi)).trans
    (shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_subdiskArea_le_one
      hγ hk hh hg hdil hρ0 hρk)

/-- Repaired universal improved harmonic Bohr inequality with full geometric Lebesgue image area
`shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ` and `sharpHarmonicAreaConst k` (for
$k \in [0, 1)$). -/
theorem shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_fullImageArea_le_one {γ k ρ : ℝ}
    (hγ : γ < 1) (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpHarmonicAreaConst k *
          (shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have hρ1 : ρ < 1 := hρk.trans_lt (one_div_two_mul_add_three_lt_one hk.1)
  have hdil1 : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ ‖deriv h z‖ := fun z hz ↦
    (hdil z hz).trans (mul_le_of_le_one_left (norm_nonneg _) hk.2.le)
  have himg := shiftedImageArea_add_conj_le_shiftedSubdiskArea hγ hh.differentiableOn hg hdil1 hρ1
  have hmul : sharpHarmonicAreaConst k *
        (shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      sharpHarmonicAreaConst k *
        (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right himg Real.pi_pos.le)
      (sharpHarmonicAreaConst_nonneg hk.1)
  exact (by linarith : _ ≤ shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      sharpHarmonicAreaConst k *
        (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi)).trans
    (shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_fullSubdiskArea_le_one
      hγ hk.1 hh hg hdil hρ0 hρk)

/-- Explicit `HasSum` universal full-area repair with `sharpHarmonicAreaConst k` and
`shiftedSubdiskArea`. -/
theorem repaired_full_harmonic_bohr_subdiskArea_hasSum {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpHarmonicAreaConst k *
          (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_fullSubdiskArea_le_one
    hγ hk.1 hh hg_diff hdil hρ0 hρk

/-- Explicit `HasSum` universal full-area repair with `sharpHarmonicAreaConst k` and
`shiftedImageArea`. -/
theorem repaired_full_harmonic_bohr_imageArea_hasSum {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpHarmonicAreaConst k *
          (shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_fullImageArea_le_one
    hγ hk hh hg_diff hdil hρ0 hρk

/-- Auxiliary repaired full-area inequality using the proof-derived non-diverging weight
$2(k+2)^2(k+1)/(2k+3)^2$ (for $k \in [0, 1)$), bounded above by `sharpHarmonicAreaConst k`. -/
theorem shiftedMajorant_harmonic_add_proofConst_fullSubdiskArea_le_one {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        (2 * (k + 2) ^ 2 * (k + 1) / (2 * k + 3) ^ 2) *
          (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have hρ1 : ρ < 1 := hρk.trans_lt (one_div_two_mul_add_three_lt_one hk.1)
  have h0 : 0 ≤ k := hk.1
  have hwt_le : 2 * (k + 2) ^ 2 * (k + 1) / (2 * k + 3) ^ 2 ≤ sharpHarmonicAreaConst k := by
    rw [sharpHarmonicAreaConst_def]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hk2 : 1 ≤ k + 2 := by linarith
    have hmul : 2 * (k + 2) ^ 2 * (k + 1) * 1 ≤ 2 * (k + 2) ^ 2 * (k + 1) * (k + 2) :=
      mul_le_mul_of_nonneg_left hk2 (by positivity)
    linarith
  have hdil1 : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ ‖deriv h z‖ := fun z hz ↦
    (hdil z hz).trans (mul_le_of_le_one_left (norm_nonneg _) hk.2.le)
  have harea_nn : 0 ≤ shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi :=
    div_nonneg
      (shiftedSubdiskArea_add_conj_nonneg_of_norm_deriv_le hγ hh.differentiableOn hg hdil1 hρ1)
      Real.pi_pos.le
  have hmul := mul_le_mul_of_nonneg_right hwt_le harea_nn
  exact (by linarith : _ ≤ shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      sharpHarmonicAreaConst k *
        (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi)).trans
    (shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_fullSubdiskArea_le_one
      hγ hk.1 hh hg hdil hρ0 hρk)

end UniversalRepair

/-! ### 3. Repaired Constant-Dilatation Full-Area Inequality under $|g'| = k |h'|$ -/

section ConstantDilatationRepair

/-- Under constant dilatation $|g'(z)| = k |h'(z)|$ on `shiftedDisk γ` ($\gamma < 1$,
$\rho < 1$), the full harmonic subdisk area satisfies
$S_\rho^\gamma(h + \overline{g}) = (1 - k^2) S_\rho^\gamma(h)$. -/
theorem shiftedSubdiskArea_add_conj_eq_one_sub_sq_mul_of_norm_deriv_eq {γ k ρ : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h (shiftedDisk γ))
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖) (hρ1 : ρ < 1) :
    shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ =
      (1 - k ^ 2) * shiftedSubdiskArea γ h ρ := by
  have hg_area : Complex.discSubdiskArea (g ∘ fromUnitDisk γ) ρ =
      k ^ 2 * Complex.discSubdiskArea (h ∘ fromUnitDisk γ) ρ := by
    rw [Complex.discSubdiskArea_def, Complex.discSubdiskArea_def, ← integral_const_mul]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun ξ hξ ↦ ?_
    have hz : fromUnitDisk γ ξ ∈ shiftedDisk γ :=
      mapsTo_fromUnitDisk_shiftedDisk hγ (Metric.ball_subset_ball hρ1.le hξ)
    rw [deriv_comp ξ (hg.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz))
        (differentiable_fromUnitDisk γ ξ),
      deriv_comp ξ (hh.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz))
        (differentiable_fromUnitDisk γ ξ),
      norm_mul, norm_mul, mul_pow, mul_pow, hdil _ hz, mul_pow]
    ring
  rw [shiftedSubdiskArea_add_conj_eq_sub hγ hh hg hρ1, hg_area,
    shiftedSubdiskArea_eq_discSubdiskArea_comp_fromUnitDisk hγ hh hρ1.le]
  ring

/-- **Sharp repaired constant-dilatation improved harmonic Bohr inequality (`shiftedSubdiskArea`
form)**: under $\gamma < 1$, $k \in [0, 1)$, $h \in \mathcal{B}(\Omega_\gamma)$, $g$ analytic on
$\Omega_\gamma$ with constant dilatation $|g'(z)| = k |h'(z)|$ on $\Omega_\gamma$, and
$0 \le \rho \le 1 / (2k + 3)$,
$$M_h^\gamma(\rho) + \sum_{n=1}^\infty \frac{|b_n|}{(1 - \gamma)^n} \rho^n +
  \frac{2(k+2)^3}{(1 - k)(2k+3)^2} \frac{S_\rho^\gamma(h + \overline{g})}{\pi} \le 1.$$ -/
theorem shiftedMajorant_constDilatation_add_sharpConst_fullSubdiskArea_le_one {γ k ρ : ℝ}
    (hγ : γ < 1) (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpConstDilatationAreaConst k *
          (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have hρ1 : ρ < 1 := hρk.trans_lt (one_div_two_mul_add_three_lt_one hk.1)
  have harea := shiftedSubdiskArea_add_conj_eq_one_sub_sq_mul_of_norm_deriv_eq hγ
    hh.differentiableOn hg hdil hρ1
  have hfac : sharpConstDilatationAreaConst k *
        (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) =
      sharpHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ / Real.pi) := by
    rw [harea, mul_div_assoc, ← mul_assoc,
      sharpConstDilatationAreaConst_mul_one_sub_sq hk.2.ne]
  rw [hfac]
  exact shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_subdiskArea_le_one
    hγ hk.1 hh hg (fun z hz ↦ (hdil z hz).le) hρ0 hρk

/-- **Sharp repaired constant-dilatation improved harmonic Bohr inequality (`shiftedImageArea`
form)**. -/
theorem shiftedMajorant_constDilatation_add_sharpConst_fullImageArea_le_one {γ k ρ : ℝ}
    (hγ : γ < 1) (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpConstDilatationAreaConst k *
          (shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have hρ1 : ρ < 1 := hρk.trans_lt (one_div_two_mul_add_three_lt_one hk.1)
  have hdil1 : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ ‖deriv h z‖ := fun z hz ↦ by
    rw [hdil z hz]
    exact mul_le_of_le_one_left (norm_nonneg _) hk.2.le
  have himg := shiftedImageArea_add_conj_le_shiftedSubdiskArea hγ hh.differentiableOn hg hdil1 hρ1
  have hmul : sharpConstDilatationAreaConst k *
        (shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      sharpConstDilatationAreaConst k *
        (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right himg Real.pi_pos.le)
      (sharpConstDilatationAreaConst_nonneg hk)
  exact (by linarith : _ ≤ shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      sharpConstDilatationAreaConst k *
        (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi)).trans
    (shiftedMajorant_constDilatation_add_sharpConst_fullSubdiskArea_le_one
      hγ hk hh hg hdil hρ0 hρk)

/-- Paper's constant-dilatation improved harmonic Bohr inequality with
`paperFullHarmonicAreaConst k` and `shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ`. -/
theorem shiftedMajorant_constDilatation_add_paperConst_fullSubdiskArea_le_one {γ k ρ : ℝ}
    (hγ : γ < 1) (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperFullHarmonicAreaConst k *
          (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have hρ1 : ρ < 1 := hρk.trans_lt (one_div_two_mul_add_three_lt_one hk.1)
  have hdil1 : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ ‖deriv h z‖ := fun z hz ↦ by
    rw [hdil z hz]
    exact mul_le_of_le_one_left (norm_nonneg _) hk.2.le
  have harea_nn : 0 ≤ shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi :=
    div_nonneg
      (shiftedSubdiskArea_add_conj_nonneg_of_norm_deriv_le hγ hh.differentiableOn hg hdil1 hρ1)
      Real.pi_pos.le
  have hwt := mul_le_mul_of_nonneg_right
    (paperFullHarmonicAreaConst_le_sharpConstDilatationAreaConst hk) harea_nn
  exact (by linarith : _ ≤ shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      sharpConstDilatationAreaConst k *
        (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi)).trans
    (shiftedMajorant_constDilatation_add_sharpConst_fullSubdiskArea_le_one
      hγ hk hh hg hdil hρ0 hρk)

/-- Paper's constant-dilatation improved harmonic Bohr inequality with
`paperFullHarmonicAreaConst k` and `shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ`. -/
theorem shiftedMajorant_constDilatation_add_paperConst_fullImageArea_le_one {γ k ρ : ℝ}
    (hγ : γ < 1) (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperFullHarmonicAreaConst k *
          (shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have harea_nn : 0 ≤ shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi :=
    div_nonneg (shiftedImageArea_nonneg _ _ _) Real.pi_pos.le
  have hwt := mul_le_mul_of_nonneg_right
    (paperFullHarmonicAreaConst_le_sharpConstDilatationAreaConst hk) harea_nn
  exact (by linarith : _ ≤ shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      sharpConstDilatationAreaConst k *
        (shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi)).trans
    (shiftedMajorant_constDilatation_add_sharpConst_fullImageArea_le_one
      hγ hk hh hg hdil hρ0 hρk)

/-- Explicit `HasSum` sharp constant-dilatation improved harmonic Bohr inequality
(`shiftedSubdiskArea` form). -/
theorem sharp_constDilatation_full_harmonic_bohr_subdiskArea_hasSum {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpConstDilatationAreaConst k *
          (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_constDilatation_add_sharpConst_fullSubdiskArea_le_one
    hγ hk hh hg_diff hdil hρ0 hρk

/-- Explicit `HasSum` sharp constant-dilatation improved harmonic Bohr inequality
(`shiftedImageArea` form). -/
theorem sharp_constDilatation_full_harmonic_bohr_imageArea_hasSum {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpConstDilatationAreaConst k *
          (shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_constDilatation_add_sharpConst_fullImageArea_le_one
    hγ hk hh hg_diff hdil hρ0 hρk

/-- Explicit `HasSum` paper constant-dilatation improved harmonic Bohr inequality with
`paperFullHarmonicAreaConst k` (`shiftedSubdiskArea` form). -/
theorem constDilatation_full_harmonic_bohr_subdiskArea_hasSum {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperFullHarmonicAreaConst k *
          (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_constDilatation_add_paperConst_fullSubdiskArea_le_one
    hγ hk hh hg_diff hdil hρ0 hρk

/-- Explicit `HasSum` paper constant-dilatation improved harmonic Bohr inequality with
`paperFullHarmonicAreaConst k` (`shiftedImageArea` form). -/
theorem constDilatation_full_harmonic_bohr_imageArea_hasSum {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperFullHarmonicAreaConst k *
          (shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_constDilatation_add_paperConst_fullImageArea_le_one
    hγ hk hh hg_diff hdil hρ0 hρk

/-- Sharpness of the radius `1 / (2 * k + 3)` for the constant-dilatation full-area improved
harmonic Bohr inequality (even with `paperFullHarmonicAreaConst k` and `shiftedImageArea`). -/
theorem exists_constDilatation_one_lt_of_radius_gt {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) (hρk : 1 / (2 * k + 3) < ρ) (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      let h := shiftedMoebiusExtremal γ a
      let g := shiftedHarmonicCoAnalytic γ a k
      let f := shiftedHarmonicExtremal γ a k
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧
      InnerProductSpace.HarmonicOnNhd f (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn f (shiftedDisk γ) ∧
      Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k) f (shiftedDisk γ) ∧
      Set.InjOn f (shiftedDisk γ) ∧
      (∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖) ∧
      1 < shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperFullHarmonicAreaConst k * (shiftedImageArea γ f ρ / Real.pi) := by
  obtain ⟨a, ha_mem, hh_bd, hf_harm, hf_sp, hf_qr, hf_inj, hconst, hgt⟩ :=
    exists_shiftedHarmonicExtremal_one_lt_improved_bohr_of_radius_gt hγ hk hρk hρ1
  have hρ0 : 0 < ρ := (one_div_two_mul_add_three_pos hk.1).trans hρk
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha_mem.1.le]; exact ha_mem.2
  refine ⟨a, ha_mem, hh_bd, hf_harm, hf_sp, hf_qr, hf_inj, hconst, ?_⟩
  have harea_h : shiftedImageArea γ (shiftedMoebiusExtremal γ a) ρ / Real.pi =
      ρ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * ρ ^ 2) ^ 2 :=
    shiftedImageArea_shiftedMoebiusExtremal_div_pi hγ ha_abs hρ0.le hρ1
  have harea_f : shiftedImageArea γ (shiftedHarmonicExtremal γ a k) ρ / Real.pi =
      (1 - k ^ 2) * ρ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * ρ ^ 2) ^ 2 :=
    shiftedImageArea_shiftedHarmonicExtremal_div_pi hγ ha_abs hk hρ0.le hρ1
  have heq : paperFullHarmonicAreaConst k *
        (shiftedImageArea γ (shiftedHarmonicExtremal γ a k) ρ / Real.pi) =
      paperHarmonicAreaConst k * (shiftedImageArea γ (shiftedMoebiusExtremal γ a) ρ / Real.pi) := by
    rw [harea_f, harea_h, ← paperFullHarmonicAreaConst_mul_one_sub_sq hk.2.ne]
    ring
  rwa [heq]

/-- **Sharpness of `sharpConstDilatationAreaConst k` at $\rho = 1 / (2k + 3)$**: for every
$\gamma < 1$, $k \in [0, 1)$, and $\lambda > \mathrm{sharpConstDilatationAreaConst}\; k$, there
exists $a \in (0, 1)$ such that the constant-dilatation univalent quasiregular harmonic mapping
`shiftedHarmonicExtremal γ a k` violates the full-area inequality with weight $\lambda$ at
$\rho = 1 / (2k + 3)$ (for both `shiftedSubdiskArea` and `shiftedImageArea`). -/
theorem exists_constDilatation_one_lt_of_gt_sharpConstDilatationAreaConst {γ k lam : ℝ}
    (hγ : γ < 1) (hk : k ∈ Set.Ico (0 : ℝ) 1) (hlam : sharpConstDilatationAreaConst k < lam) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      let h := shiftedMoebiusExtremal γ a
      let g := shiftedHarmonicCoAnalytic γ a k
      let f := shiftedHarmonicExtremal γ a k
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧
      InnerProductSpace.HarmonicOnNhd f (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn f (shiftedDisk γ) ∧
      Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k) f (shiftedDisk γ) ∧
      Set.InjOn f (shiftedDisk γ) ∧
      (∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖) ∧
      (1 < shiftedMajorant γ h (1 / (2 * k + 3)) +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) *
          (1 / (2 * k + 3)) ^ (n + 1)) +
        lam * (shiftedSubdiskArea γ f (1 / (2 * k + 3)) / Real.pi)) ∧
      (1 < shiftedMajorant γ h (1 / (2 * k + 3)) +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) *
          (1 / (2 * k + 3)) ^ (n + 1)) +
        lam * (shiftedImageArea γ f (1 / (2 * k + 3)) / Real.pi)) := by
  have h1mk2_pos : 0 < 1 - k ^ 2 := by nlinarith [hk.1, hk.2]
  have hlam' : sharpHarmonicAreaConst k < lam * (1 - k ^ 2) := by
    rw [← sharpConstDilatationAreaConst_mul_one_sub_sq hk.2.ne]
    exact mul_lt_mul_of_pos_right hlam h1mk2_pos
  obtain ⟨a, ha_mem, hh_bd, hf_harm, hf_sp, hf_qr, hf_inj, hconst, hgt_sub, _⟩ :=
    exists_shiftedHarmonicExtremal_one_lt_of_gt_sharpHarmonicAreaConst hγ hk hlam'
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha_mem.1.le]; exact ha_mem.2
  have hρ₀1 : 1 / (2 * k + 3) < 1 := one_div_two_mul_add_three_lt_one hk.1
  have hsub_f : shiftedSubdiskArea γ (shiftedHarmonicExtremal γ a k) (1 / (2 * k + 3)) =
      (1 - k ^ 2) * shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) (1 / (2 * k + 3)) :=
    shiftedSubdiskArea_add_conj_eq_one_sub_sq_mul_of_norm_deriv_eq hγ
      hh_bd.differentiableOn
      (analyticOnNhd_shiftedHarmonicCoAnalytic hγ ha_abs k).differentiableOn hconst hρ₀1
  have himg_f : shiftedImageArea γ (shiftedHarmonicExtremal γ a k) (1 / (2 * k + 3)) =
      shiftedSubdiskArea γ (shiftedHarmonicExtremal γ a k) (1 / (2 * k + 3)) := by
    have hdil1 : ∀ z ∈ shiftedDisk γ,
        ‖deriv (shiftedHarmonicCoAnalytic γ a k) z‖ ≤
          ‖deriv (shiftedMoebiusExtremal γ a) z‖ := fun z hz ↦ by
      rw [hconst z hz]
      exact mul_le_of_le_one_left (norm_nonneg _) hk.2.le
    rw [shiftedHarmonicExtremal_def]
    exact shiftedImageArea_add_conj_eq_shiftedSubdiskArea_of_injOn hγ hh_bd.differentiableOn
      (analyticOnNhd_shiftedHarmonicCoAnalytic hγ ha_abs k).differentiableOn hdil1 hρ₀1
      (hf_inj.mono (shiftedSubdisk_subset_shiftedDisk hγ hρ₀1.le))
  have hrew : lam * (shiftedSubdiskArea γ (shiftedHarmonicExtremal γ a k) (1 / (2 * k + 3)) /
        Real.pi) =
      (lam * (1 - k ^ 2)) *
        (shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) (1 / (2 * k + 3)) / Real.pi) := by
    rw [hsub_f]
    ring
  refine ⟨a, ha_mem, hh_bd, hf_harm, hf_sp, hf_qr, hf_inj, hconst, ?_, ?_⟩
  · rwa [hrew]
  · rwa [himg_f, hrew]

end ConstantDilatationRepair

end Papers.arxiv_2603_16834
