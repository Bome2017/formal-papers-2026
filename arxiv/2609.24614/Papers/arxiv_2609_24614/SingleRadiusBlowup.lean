module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Function.Lp.WeakStarExt
public import Papers.arxiv_2609_24614.Defs

import Papers.arxiv_2609_24614.HalfPlaneUniqueness

/-!
# Single-Radius Bergman Disk Blow-Up and Theorem 1.1 (v) ⇒ (ii) (Section 3.2)

Formalizes Lemma 3.6 (`\label{lem:single-blowup}`, `\label{eq:single-domains}`) and the implication
`(v) ⇒ (ii)` of Theorem 1.1 of Guangfu Cao, Li He, and Shuqing Zhang, *Compactness of Toeplitz
Operators on the Bergman Space* (`arXiv:2609.24614`):

1. **Single-radius affine blow-up symbols** (`singleBlowupCoord`, `singleBlowupFun`,
   `singleBlowupLp`): for $|\zeta| = 1$ and $h > 0$,
   $F(x, t) = \varphi(\zeta(1 - ht + ihx))$ when $|\zeta(1 - ht + ihx)| < 1$ and $0$ otherwise,
   defining an element of $L^\infty(\mathbb{H})$ with $\|F\|_{L^\infty(\mathbb{H})} \le
   \|\varphi\|_{L^\infty(\mathbb{D})}$.
2. **Preimage disks and $L^1(\mathbb{H})$ convergence (`\label{eq:single-domains}`)**: for fixed
   $\rho_0 \in (0, 1)$, $X \in \mathbb{R}$, $Y > 0$, $h_n \to 0^+$, and $|\zeta_n| = 1$, the
   preimages $\Omega_n(X, Y)$ of $E_{\rho_0}(\zeta_n(1 - h_n Y + i h_n X))$ in $\mathbb{H}$
   satisfy $\mathbf{1}_{\Omega_n(X, Y)} \to \mathbf{1}_{B((X, c_0 Y), d_0 Y)}$ in $L^1(\mathbb{H})$
   and $|\Omega_n(X, Y)|_{\mathrm{euc}} \to \pi (d_0 Y)^2$, where
   $c_0 = \frac{1 + \rho_0^2}{1 - \rho_0^2}$ and $d_0 = \frac{2\rho_0}{1 - \rho_0^2}$.
3. **Lemma 3.6 (`\label{lem:single-blowup}`) and Theorem 1.1 `(v) ⇒ (ii)`**: via Lemma 3.5
   (`ae_eq_zero_of_upperHalfPlaneDisk_integral_eq_zero`), vanishing of $M_{\rho_0}\varphi(a)$ as
   $|a| \to 1^-$ for a single radius $\rho_0 \in (0, 1)$ implies weak-$*$ convergence $F_n \to 0$
   and hence vanishing of $M_\rho\varphi(a)$ as $|a| \to 1^-$ for every $\rho \in (0, 1)$ (and
   likewise for every Bergman metric radius $r > 0$).

## Source correspondence

* `arXiv:2609.24614`:
  - Section 3.2, Lemma 3.6 (`\label{lem:single-blowup}`, `\label{eq:single-domains}`):
    `singleBlowupCoord`, `singleBlowupFun`, `singleBlowupLp`, `norm_singleBlowupLp_le`,
    `singlePreimageDisk`, `tendsto_integral_norm_indicator_singlePreimageDisk_sub`,
    `tendsto_upperHalfPlaneMeasure_real_singlePreimageDisk`,
    `exists_subseq_weakStarTendsto_singleBlowup`, `weakStarTendsto_zero_of_subseq_singleBlowup`,
    `singleBlowup_weakStarTendsto_zero`.
  - Section 3.2, Proof of Theorem 1.1 `(v) ⇒ (ii)`:
    `tendsto_bergmanDiskAvgFun_zero_of_exists_single_radius`,
    `tendsto_bergmanMetricAvgFun_zero_of_exists_single_radius`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2609_24614

/-! ### 1. Single-Radius Affine Blow-Up Symbols in $L^\infty(\mathbb{H})$ -/

section SingleBlowupSymbol

/-- Single-radius affine blow-up coordinate map
$(x, t) \mapsto \zeta(1 - h t + i h x)$ from $\mathbb{R}^2$ to $\mathbb{C}$. -/
@[expose] def singleBlowupCoord (ζ : ℂ) (h : ℝ) (p : ℝ × ℝ) : ℂ :=
  ζ * (((1 - h * p.2 : ℝ) : ℂ) + ((h * p.1 : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding of `singleBlowupCoord`. -/
theorem singleBlowupCoord_def (ζ : ℂ) (h : ℝ) (p : ℝ × ℝ) :
    singleBlowupCoord ζ h p =
      ζ * (((1 - h * p.2 : ℝ) : ℂ) + ((h * p.1 : ℝ) : ℂ) * Complex.I) := rfl

private lemma measurable_singleBlowupCoord (ζ : ℂ) (h : ℝ) :
    Measurable (singleBlowupCoord ζ h) := by
  rw [show singleBlowupCoord ζ h = fun p : ℝ × ℝ ↦
      ζ * (((1 - h * p.2 : ℝ) : ℂ) + ((h * p.1 : ℝ) : ℂ) * Complex.I) from
    funext (singleBlowupCoord_def ζ h)]
  fun_prop

private lemma mem_ball_singleBlowupCoord_aux {ζ : ℂ} (hζ : ‖ζ‖ = 1) (h : ℝ) (p : ℝ × ℝ) :
    ‖singleBlowupCoord ζ h p‖ ^ 2 = (1 - h * p.2) ^ 2 + (h * p.1) ^ 2 := by
  rw [singleBlowupCoord_def, norm_mul, hζ, one_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  ring

/-- Characterization of `singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1` for `‖ζ‖ = 1` and `0 < h`:
$|1 - h t + i h x| < 1 \iff h(x^2 + t^2) < 2t$. -/
theorem mem_ball_singleBlowupCoord_iff {ζ : ℂ} (hζ : ‖ζ‖ = 1) {h : ℝ} (hh : 0 < h) (p : ℝ × ℝ) :
    singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1 ↔ h * (p.1 ^ 2 + p.2 ^ 2) < 2 * p.2 := by
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    mem_ball_singleBlowupCoord_aux hζ]
  have hdiff : 1 - ((1 - h * p.2) ^ 2 + (h * p.1) ^ 2) =
      h * (2 * p.2 - h * (p.1 ^ 2 + p.2 ^ 2)) := by ring
  constructor <;> intro hlt
  · linarith [(mul_pos_iff_of_pos_left hh).mp (by linarith :
      0 < h * (2 * p.2 - h * (p.1 ^ 2 + p.2 ^ 2)))]
  · have hpos : 0 < h * (2 * p.2 - h * (p.1 ^ 2 + p.2 ^ 2)) := mul_pos hh (by linarith)
    linarith

private lemma pos_snd_of_singleBlowupCoord_mem_ball {ζ : ℂ} (hζ : ‖ζ‖ = 1) {h : ℝ} (hh : 0 < h)
    {p : ℝ × ℝ} (hp : singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1) : 0 < p.2 := by
  have hlt := (mem_ball_singleBlowupCoord_iff hζ hh p).mp hp
  linarith [mul_nonneg hh.le (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2))]

private def unitMulLIE (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := ζ * z
  invFun z := star ζ * z
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  left_inv z := by dsimp only; rw [← mul_assoc, Complex.star_def, Complex.conj_mul', hζ]; simp
  right_inv z := by dsimp only; rw [← mul_assoc, Complex.star_def, Complex.mul_conj', hζ]; simp
  norm_map' z := by change ‖ζ * z‖ = ‖z‖; rw [norm_mul, hζ, one_mul]

private def scaleMeasEquiv {h : ℝ} (hh : 0 < h) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (1 - h * p.2, h * p.1)
  invFun q := (q.2 / h, (1 - q.1) / h)
  left_inv p := by ext <;> simp [mul_div_cancel_left₀ _ hh.ne']
  right_inv q := by ext <;> simp [mul_div_cancel₀ _ hh.ne']
  measurable_toFun :=
    (measurable_const.sub (measurable_const.mul measurable_snd)).prodMk
      (measurable_const.mul measurable_fst)
  measurable_invFun :=
    (measurable_snd.div_const h).prodMk ((measurable_const.sub measurable_fst).div_const h)

private def singleBlowupMeasEquiv {ζ : ℂ} (hζ : ‖ζ‖ = 1) {h : ℝ} (hh : 0 < h) :
    (ℝ × ℝ) ≃ᵐ ℂ :=
  (scaleMeasEquiv hh).trans
    (Complex.measurableEquivRealProd.symm.trans (unitMulLIE ζ hζ).toHomeomorph.toMeasurableEquiv)

private lemma coe_singleBlowupMeasEquiv {ζ : ℂ} (hζ : ‖ζ‖ = 1) {h : ℝ} (hh : 0 < h) :
    ⇑(singleBlowupMeasEquiv hζ hh) = singleBlowupCoord ζ h := by
  ext p; apply Complex.ext <;>
    simp [singleBlowupMeasEquiv, unitMulLIE, scaleMeasEquiv, singleBlowupCoord_def,
      Complex.measurableEquivRealProd_symm_apply]

private lemma volume_Ioo_prod_lt_top (a b c d : ℝ) : volume (Ioo a b ×ˢ Ioo c d) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top

private lemma scale_mem_unitSquare {h x t : ℝ} (hh : 0 < h) :
    (1 - h * t, h * x) ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ↔
      x ∈ Ioo (-1 / h) (1 / h) ∧ t ∈ Ioo (0 : ℝ) (2 / h) := by
  simp only [mem_prod, mem_Ioo, div_lt_iff₀ hh, lt_div_iff₀ hh]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith [mul_comm x h], by linarith [mul_comm x h]⟩,
      ⟨by nlinarith, by linarith [mul_comm t h]⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith [mul_comm t h], by nlinarith⟩,
      ⟨by linarith [mul_comm x h], by linarith [mul_comm x h]⟩⟩⟩

private lemma singleBlowupCoord_preimage_subset_box {ζ : ℂ} (hζ : ‖ζ‖ = 1) {h : ℝ} (hh : 0 < h)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ {p : ℝ × ℝ | singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1}) :
    S ⊆ Ioo (-1 / h) (1 / h) ×ˢ Ioo (0 : ℝ) (2 / h) := fun p hp ↦ by
  have hsq : (1 - h * p.2) ^ 2 + (h * p.1) ^ 2 < 1 := by
    rw [← mem_ball_singleBlowupCoord_aux hζ, sq_lt_one_iff₀ (norm_nonneg _)]
    exact mem_ball_zero_iff.mp (hS hp)
  exact (scale_mem_unitSquare hh).mp
    ⟨abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp (by nlinarith [sq_nonneg (h * p.1)])),
      abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp (by nlinarith [sq_nonneg (1 - h * p.2)]))⟩

private lemma measurePreserving_scaleMeasEquiv {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (scaleMeasEquiv hh) volume
      (((ENNReal.ofReal (h ^ 2))⁻¹) • (volume : Measure (ℝ × ℝ))) := by
  have hs1 : MeasurePreserving (fun x : ℝ ↦ h * x) volume ((ENNReal.ofReal h)⁻¹ • volume) :=
    ⟨measurable_const_mul h, by rw [Real.map_volume_mul_left hh.ne', abs_of_pos (inv_pos.mpr hh),
      ENNReal.ofReal_inv_of_pos hh]⟩
  have h1 : MeasurePreserving (fun p : ℝ × ℝ ↦ (h * p.1, h * p.2)) volume
      (((ENNReal.ofReal (h ^ 2))⁻¹) • volume) := by
    have hp := hs1.prod hs1
    rw [← Measure.volume_eq_prod, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hh).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hh.le, ← sq] at hp
    exact hp
  have h2 : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.2, p.1)) volume volume :=
    (Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸ Measure.measurePreserving_swap
  have h3 : MeasurePreserving (fun p : ℝ × ℝ ↦ (-p.1, p.2)) volume volume :=
    (Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸
      (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have h4 : MeasurePreserving (fun p : ℝ × ℝ ↦ (1 + p.1, p.2)) volume volume :=
    (Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸
      (measurePreserving_add_left volume (1 : ℝ)).prod (MeasurePreserving.id volume)
  have h234 : MeasurePreserving (fun p : ℝ × ℝ ↦ (1 + -(h * p.2), h * p.1)) volume
      (((ENNReal.ofReal (h ^ 2))⁻¹) • volume) :=
    (((h4.smul_measure _).comp (h3.smul_measure _)).comp (h2.smul_measure _)).comp h1
  simpa [scaleMeasEquiv, sub_eq_add_neg] using h234

private lemma setIntegral_singleBlowupCoord {ζ : ℂ} (hζ : ‖ζ‖ = 1) {h : ℝ} (hh : 0 < h)
    {E : Set (ℝ × ℝ)} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ {p : ℝ × ℝ | singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1}) (g : ℂ → ℂ) :
    (((h ^ 2 / Real.pi : ℝ) : ℂ)) * ∫ p in E, g (singleBlowupCoord ζ h p) =
      ∫ z in singleBlowupCoord ζ h '' E, g z ∂Complex.diskAreaMeasure := by
  have he : MeasurePreserving (singleBlowupMeasEquiv hζ hh) volume
      (((ENNReal.ofReal (h ^ 2))⁻¹) • volume) :=
    (((unitMulLIE ζ hζ).measurePreserving.smul_measure _).comp
      (Complex.volume_preserving_equiv_real_prod.symm.smul_measure _)).comp
      (measurePreserving_scaleMeasEquiv hh)
  have him_meas : MeasurableSet (singleBlowupCoord ζ h '' E) := by
    rw [← coe_singleBlowupMeasEquiv hζ hh]
    exact (singleBlowupMeasEquiv hζ hh).measurableEmbedding.measurableSet_image.mpr hE_meas
  have him_sub : singleBlowupCoord ζ h '' E ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨p, hp, rfl⟩; exact hE_sub hp
  have hint := he.setIntegral_preimage_emb (singleBlowupMeasEquiv hζ hh).measurableEmbedding
    g (singleBlowupCoord ζ h '' E)
  rw [coe_singleBlowupMeasEquiv hζ hh] at hint
  have hpre : singleBlowupCoord ζ h ⁻¹' (singleBlowupCoord ζ h '' E) = E := by
    rw [← coe_singleBlowupMeasEquiv hζ hh,
      Set.preimage_image_eq _ (singleBlowupMeasEquiv hζ hh).injective]
  rw [hpre, Measure.restrict_smul, integral_smul_measure, Complex.real_smul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sq_nonneg h)] at hint
  rw [hint, Complex.diskAreaMeasure_def, Measure.restrict_smul, integral_smul_measure,
    Complex.real_smul, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    Measure.restrict_restrict him_meas, inter_eq_left.mpr him_sub,
    Complex.ofReal_inv, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_pow]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh1 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp [hpi, hh1]

private lemma ae_singleBlowupCoord_mem_and_norm_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {h : ℝ} (hh : 0 < h)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    ∀ᵐ p : ℝ × ℝ, singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1 →
      ‖(φ : ℂ → ℂ) (singleBlowupCoord ζ h p)‖ ≤ ‖φ‖ := by
  let N : Set ℂ := {z ∈ ball (0 : ℂ) 1 | ¬ ‖(φ : ℂ → ℂ) z‖ ≤ ‖φ‖}
  have hN_meas : MeasurableSet N := measurableSet_ball.inter
    (measurableSet_le (Lp.stronglyMeasurable φ).norm.measurable measurable_const).compl
  have hN_vol : Complex.diskAreaMeasure N = 0 := by
    have h2 := Lp.ae_norm_le_norm_top φ; rw [ae_iff] at h2
    exact measure_mono_null (fun _ hz ↦ (mem_sep_iff.mp hz).2) h2
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | singleBlowupCoord ζ h p ∈ N}
  have hE_meas : MeasurableSet E := (measurable_singleBlowupCoord ζ h) hN_meas
  have hE_sub : E ⊆ {p : ℝ × ℝ | singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1} :=
    fun _ hp ↦ (mem_sep_iff.mp hp).1
  have hsc := setIntegral_singleBlowupCoord hζ hh hE_meas hE_sub (fun _ ↦ (1 : ℂ))
  have hrhs0 : ∫ z in singleBlowupCoord ζ h '' E, (1 : ℂ) ∂Complex.diskAreaMeasure = 0 := by
    rw [setIntegral_const, Complex.real_smul, mul_one, Complex.ofReal_eq_zero, Measure.real,
      ENNReal.toReal_eq_zero_iff]
    exact Or.inl (measure_mono_null (by rintro _ ⟨p, hp, rfl⟩; exact hp) hN_vol)
  rw [hrhs0, setIntegral_const, Complex.real_smul, mul_one, ← Complex.ofReal_mul,
    Complex.ofReal_eq_zero, mul_eq_zero] at hsc
  have hvolE : volume E = 0 := by
    have hreal0 : volume.real E = 0 :=
      hsc.resolve_left (div_ne_zero (pow_ne_zero 2 hh.ne') Real.pi_ne_zero)
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right
      ((measure_mono (singleBlowupCoord_preimage_subset_box hζ hh hE_sub)).trans_lt
        (volume_Ioo_prod_lt_top _ _ _ _)).ne
  rw [ae_iff]; refine measure_mono_null (fun p hp ↦ ?_) hvolE
  simp only [mem_ofPred_eq, not_imp] at hp; exact hp

/-- Single-radius rescaled upper half-plane symbol
$F(x, t) = \varphi(\zeta(1 - ht + ihx))$ when $|\zeta(1 - ht + ihx)| < 1$ and $0$ otherwise. -/
@[expose] def singleBlowupFun (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (ζ : ℂ) (h : ℝ)
    (p : ℝ × ℝ) : ℂ :=
  @ite _ (singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1) (Classical.propDecidable _)
    ((φ : ℂ → ℂ) (singleBlowupCoord ζ h p)) 0

/-- Definitional unfolding of `singleBlowupFun`. -/
theorem singleBlowupFun_def (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (ζ : ℂ) (h : ℝ) (p : ℝ × ℝ) :
    singleBlowupFun φ ζ h p =
      @ite _ (singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1) (Classical.propDecidable _)
        ((φ : ℂ → ℂ) (singleBlowupCoord ζ h p)) 0 := rfl

/-- Evaluation of `singleBlowupFun` inside the valid coordinate region. -/
@[grind =]
theorem singleBlowupFun_apply_of_mem (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {ζ : ℂ} {h : ℝ}
    {p : ℝ × ℝ} (hp : singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1) :
    singleBlowupFun φ ζ h p = (φ : ℂ → ℂ) (singleBlowupCoord ζ h p) := by
  rw [singleBlowupFun_def]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hnot ↦ False.elim (hnot hp)

/-- Evaluation of `singleBlowupFun` outside the valid coordinate region. -/
@[grind =]
theorem singleBlowupFun_apply_of_notMem (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {ζ : ℂ} {h : ℝ}
    {p : ℝ × ℝ} (hp : singleBlowupCoord ζ h p ∉ ball (0 : ℂ) 1) :
    singleBlowupFun φ ζ h p = 0 := by
  rw [singleBlowupFun_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ False.elim (hp h')

/-- Strong measurability of `singleBlowupFun φ ζ h` on `ℝ × ℝ`. -/
theorem stronglyMeasurable_singleBlowupFun (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (ζ : ℂ) (h : ℝ) :
    StronglyMeasurable (singleBlowupFun φ ζ h) := by
  classical
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1}
  have heq : singleBlowupFun φ ζ h =
      S.indicator (fun p ↦ (φ : ℂ → ℂ) (singleBlowupCoord ζ h p)) := by
    ext p; by_cases hp : p ∈ S
    · rw [singleBlowupFun_apply_of_mem φ hp, indicator_of_mem hp]
    · rw [singleBlowupFun_apply_of_notMem φ hp, indicator_of_notMem hp]
  rw [heq]
  exact ((Lp.stronglyMeasurable φ).comp_measurable (measurable_singleBlowupCoord ζ h)).indicator
    ((measurable_singleBlowupCoord ζ h) measurableSet_ball)

/-- Membership of `singleBlowupFun φ ζ h` in $L^\infty(\mathbb{H})$ for `0 < h` and `‖ζ‖ = 1`. -/
theorem memLp_singleBlowupFun (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (ζ : ℂ) (h : ℝ)
    (hh : 0 < h) (hζ : ‖ζ‖ = 1) :
    MemLp (singleBlowupFun φ ζ h) ∞ upperHalfPlaneMeasure := by
  refine memLp_top_of_bound (stronglyMeasurable_singleBlowupFun φ ζ h).aestronglyMeasurable ‖φ‖ ?_
  refine ae_restrict_of_ae ((ae_singleBlowupCoord_mem_and_norm_le hζ hh φ).mono fun p hp ↦ ?_)
  by_cases hmem : singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1
  · rw [singleBlowupFun_apply_of_mem φ hmem]; exact hp hmem
  · rw [singleBlowupFun_apply_of_notMem φ hmem, norm_zero]; exact norm_nonneg φ

/-- Single-radius rescaled symbol `singleBlowupFun φ ζ h` as an element of
`Lp ℂ ∞ upperHalfPlaneMeasure`. -/
@[expose] def singleBlowupLp (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (ζ : ℂ) (h : ℝ)
    (hh : 0 < h) (hζ : ‖ζ‖ = 1) : Lp ℂ ∞ upperHalfPlaneMeasure :=
  (memLp_singleBlowupFun φ ζ h hh hζ).toLp (singleBlowupFun φ ζ h)

/-- Definitional unfolding of `singleBlowupLp`. -/
theorem singleBlowupLp_def (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (ζ : ℂ) (h : ℝ)
    (hh : 0 < h) (hζ : ‖ζ‖ = 1) :
    singleBlowupLp φ ζ h hh hζ =
      (memLp_singleBlowupFun φ ζ h hh hζ).toLp (singleBlowupFun φ ζ h) := rfl

/-- Almost-everywhere equality between `singleBlowupLp φ ζ h hh hζ` and `singleBlowupFun φ ζ h`. -/
theorem singleBlowupLp_coeFn_ae (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (ζ : ℂ) (h : ℝ)
    (hh : 0 < h) (hζ : ‖ζ‖ = 1) :
    (singleBlowupLp φ ζ h hh hζ : ℝ × ℝ → ℂ) =ᵐ[upperHalfPlaneMeasure]
      singleBlowupFun φ ζ h :=
  (memLp_singleBlowupFun φ ζ h hh hζ).coeFn_toLp

/-- Uniform $L^\infty(\mathbb{H})$ norm bound `‖singleBlowupLp φ ζ h hh hζ‖ ≤ ‖φ‖`. -/
theorem norm_singleBlowupLp_le (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (ζ : ℂ) (h : ℝ)
    (hh : 0 < h) (hζ : ‖ζ‖ = 1) :
    ‖singleBlowupLp φ ζ h hh hζ‖ ≤ ‖φ‖ := by
  refine Lp.norm_top_le_of_ae_bound (norm_nonneg φ) ?_
  filter_upwards [singleBlowupLp_coeFn_ae φ ζ h hh hζ,
    ae_restrict_of_ae (ae_singleBlowupCoord_mem_and_norm_le hζ hh φ)] with p hp_coe hp_bnd
  rw [hp_coe]
  by_cases hmem : singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1
  · rw [singleBlowupFun_apply_of_mem φ hmem]; exact hp_bnd hmem
  · rw [singleBlowupFun_apply_of_notMem φ hmem, norm_zero]; exact norm_nonneg φ

end SingleBlowupSymbol

/-! ### 2. Preimage Disks and $L^1(\mathbb{H})$ Convergence (`\label{eq:single-domains}`) -/

section SinglePreimageDomains

/-- Preimage in $\mathbb{H}$ of the pseudohyperbolic disk $E_{\rho_0}(b)$ centered at
$b = \zeta(1 - hY + ihX)$ under the single-radius affine coordinate map. -/
@[expose] def singlePreimageDisk (ζ : ℂ) (h X Y ρ₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧
    singleBlowupCoord ζ h p ∈ bergmanPseudoDisk (singleBlowupCoord ζ h (X, Y)) ρ₀}

/-- Definitional unfolding of `singlePreimageDisk`. -/
theorem singlePreimageDisk_def (ζ : ℂ) (h X Y ρ₀ : ℝ) :
    singlePreimageDisk ζ h X Y ρ₀ =
      {p : ℝ × ℝ | 0 < p.2 ∧
        singleBlowupCoord ζ h p ∈ bergmanPseudoDisk (singleBlowupCoord ζ h (X, Y)) ρ₀} := rfl

/-- Membership characterization for `singlePreimageDisk`. -/
@[simp, grind =]
theorem mem_singlePreimageDisk_iff {ζ : ℂ} {h X Y ρ₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ singlePreimageDisk ζ h X Y ρ₀ ↔
      0 < p.2 ∧ singleBlowupCoord ζ h p ∈ bergmanPseudoDisk (singleBlowupCoord ζ h (X, Y)) ρ₀ :=
  Iff.rfl

/-- Measurability of `singlePreimageDisk ζ h X Y ρ₀`. -/
theorem measurableSet_singlePreimageDisk (ζ : ℂ) (h X Y ρ₀ : ℝ) :
    MeasurableSet (singlePreimageDisk ζ h X Y ρ₀) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    ((measurable_singleBlowupCoord ζ h)
      (measurableSet_bergmanPseudoDisk (singleBlowupCoord ζ h (X, Y)) ρ₀))

private lemma singleBlowupCoord_base_norm_sq {ζ : ℂ} (hζ : ‖ζ‖ = 1) (h X Y : ℝ) :
    ‖singleBlowupCoord ζ h (X, Y)‖ ^ 2 = 1 - 2 * h * Y + h ^ 2 * (X ^ 2 + Y ^ 2) := by
  rw [mem_ball_singleBlowupCoord_aux hζ]; ring

private lemma tendsto_singleBlowupCoord_base_norm {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ = 1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0)) (X Y : ℝ) (hY : 0 < Y) :
    (∀ᶠ n in atTop, singleBlowupCoord (ζ n) (h n) (X, Y) ∈ ball (0 : ℂ) 1) ∧
      Tendsto (fun n ↦ ‖singleBlowupCoord (ζ n) (h n) (X, Y)‖) atTop (𝓝 1) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [(tendsto_order.mp (hh_lim.mul_const (X ^ 2 + Y ^ 2))).2 (2 * Y)
      (by simp [hY])] with n hlt
    rw [mem_ball_singleBlowupCoord_iff (hζ n) (hh0 n)]; simpa [mul_comm] using hlt
  · have hsq : Tendsto (fun n ↦ ‖singleBlowupCoord (ζ n) (h n) (X, Y)‖ ^ 2) atTop (𝓝 1) := by
      simp_rw [singleBlowupCoord_base_norm_sq (hζ _) _ X Y]
      simpa using ((tendsto_const_nhds.sub ((hh_lim.const_mul 2).mul_const Y)).add
        ((hh_lim.pow 2).mul_const (X ^ 2 + Y ^ 2)))
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private def singlePreCenterX (h X Y ρ₀ : ℝ) : ℝ :=
  (1 - ρ₀ ^ 2) / (1 - ρ₀ ^ 2 * ((1 - h * Y) ^ 2 + (h * X) ^ 2)) * X

private def singlePreCenterY (h X Y ρ₀ : ℝ) : ℝ :=
  ((1 + ρ₀ ^ 2) * Y - ρ₀ ^ 2 * h * (X ^ 2 + Y ^ 2)) /
    (1 - ρ₀ ^ 2 * ((1 - h * Y) ^ 2 + (h * X) ^ 2))

private def singlePreRadius (h X Y ρ₀ : ℝ) : ℝ :=
  ρ₀ * (2 * Y - h * (X ^ 2 + Y ^ 2)) / (1 - ρ₀ ^ 2 * ((1 - h * Y) ^ 2 + (h * X) ^ 2))

private lemma singlePreimageDisk_eq_upperHalfPlaneDisk {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {h X Y ρ₀ : ℝ} (hh : 0 < h) (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1)
    (hb : singleBlowupCoord ζ h (X, Y) ∈ ball (0 : ℂ) 1) :
    singlePreimageDisk ζ h X Y ρ₀ =
      upperHalfPlaneDisk (singlePreCenterX h X Y ρ₀) (singlePreCenterY h X Y ρ₀)
        (singlePreRadius h X Y ρ₀) := by
  let b := singleBlowupCoord ζ h (X, Y)
  let D := 1 - ρ₀ ^ 2 * ((1 - h * Y) ^ 2 + (h * X) ^ 2)
  have hb_norm_sq : ‖b‖ ^ 2 = (1 - h * Y) ^ 2 + (h * X) ^ 2 := by
    rw [singleBlowupCoord_base_norm_sq hζ]; ring
  have hden_pos : 0 < D := by
    dsimp only [D]; rw [← hb_norm_sq]
    have := pow_lt_one₀ hρ₀.1.le hρ₀.2 two_ne_zero
    have := pow_lt_one₀ (norm_nonneg b) (mem_ball_zero_iff.mp hb) two_ne_zero
    nlinarith [sq_nonneg ρ₀, sq_nonneg ‖b‖]
  ext p
  rw [mem_singlePreimageDisk_iff, bergmanPseudoDisk_eq_ball hb hρ₀.1 hρ₀.2, mem_ball_iff_norm,
    mem_upperHalfPlaneDisk_iff]
  have hnorm_eq : ‖singleBlowupCoord ζ h p - TauCeti.pseudoHyperbolicCenter b ρ₀‖ ^ 2 =
      h ^ 2 * ((p.1 - singlePreCenterX h X Y ρ₀) ^ 2 +
        (p.2 - singlePreCenterY h X Y ρ₀) ^ 2) := by
    have hdiff : singleBlowupCoord ζ h p - TauCeti.pseudoHyperbolicCenter b ρ₀ =
        ζ * (((h * (singlePreCenterY h X Y ρ₀ - p.2) : ℝ) : ℂ) +
          ((h * (p.1 - singlePreCenterX h X Y ρ₀) : ℝ) : ℂ) * Complex.I) := by
      rw [TauCeti.pseudoHyperbolicCenter_def, Complex.real_smul, hb_norm_sq]
      change _ - (((1 - ρ₀ ^ 2) / D : ℝ) : ℂ) *
        (ζ * (((1 - h * Y : ℝ) : ℂ) + ((h * X : ℝ) : ℂ) * Complex.I)) = _
      rw [mul_left_comm (((1 - ρ₀ ^ 2) / D : ℝ) : ℂ) ζ, singleBlowupCoord_def, ← mul_sub]
      congr 1; apply Complex.ext
      · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
          zero_mul]
        change (1 - h * p.2) - (1 - ρ₀ ^ 2) / D * (1 - h * Y) =
          h * (((1 + ρ₀ ^ 2) * Y - ρ₀ ^ 2 * h * (X ^ 2 + Y ^ 2)) / D - p.2)
        field_simp [hden_pos.ne']; dsimp only [D]; ring
      · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
          zero_mul]
        dsimp only [singlePreCenterX, D]; ring
    rw [hdiff, norm_mul, hζ, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    ring
  have hrad_eq : TauCeti.pseudoHyperbolicRadius b ρ₀ = h * singlePreRadius h X Y ρ₀ := by
    rw [TauCeti.pseudoHyperbolicRadius_def, singlePreRadius, hb_norm_sq]
    have hnum : ρ₀ * (1 - ((1 - h * Y) ^ 2 + (h * X) ^ 2)) =
        h * (ρ₀ * (2 * Y - h * (X ^ 2 + Y ^ 2))) := by ring
    rw [hnum, mul_div_assoc]
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hrad_pos : 0 < TauCeti.pseudoHyperbolicRadius b ρ₀ :=
    TauCeti.pseudoHyperbolicRadius_pos hb1
      (TauCeti.one_sub_sq_mul_sq_norm_pos hb1 (by linarith [hρ₀.1]) hρ₀.2.le) hρ₀.1
  have hrad_nn : 0 ≤ singlePreRadius h X Y ρ₀ :=
    (mul_pos_iff_of_pos_left hh).mp (hrad_eq ▸ hrad_pos) |>.le
  constructor
  · rintro ⟨_, hball⟩
    have hsq := pow_lt_pow_left₀ hball (norm_nonneg _) two_ne_zero
    rw [hnorm_eq, hrad_eq, mul_pow] at hsq
    exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos hh)).mp hsq
  · intro hdisk
    have hsq : ‖singleBlowupCoord ζ h p - TauCeti.pseudoHyperbolicCenter b ρ₀‖ ^ 2 <
        (h * singlePreRadius h X Y ρ₀) ^ 2 := by
      rw [hnorm_eq, mul_pow]; exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos hh)).mpr hdisk
    have hball : singleBlowupCoord ζ h p ∈
        ball (TauCeti.pseudoHyperbolicCenter b ρ₀) (TauCeti.pseudoHyperbolicRadius b ρ₀) :=
      mem_ball_iff_norm.mpr (by rw [hrad_eq]; exact (sq_lt_sq₀ (norm_nonneg _)
        (mul_nonneg hh.le hrad_nn)).mp hsq)
    exact ⟨pos_snd_of_singleBlowupCoord_mem_ball hζ hh
      (TauCeti.closedBall_pseudoHyperbolicCenter_subset_ball hb1 hρ₀.1.le hρ₀.2
        (ball_subset_closedBall hball)),
      mem_ball_iff_norm.mp hball⟩

private lemma tendsto_singlePreDen {X Y ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1)
    {h : ℕ → ℝ} (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ 1 - ρ₀ ^ 2 * ((1 - h n * Y) ^ 2 + (h n * X) ^ 2))
      atTop (𝓝 (1 - ρ₀ ^ 2)) ∧ 1 - ρ₀ ^ 2 ≠ 0 := by
  refine ⟨?_, by nlinarith [hρ₀.1, hρ₀.2]⟩
  have h1 : Tendsto (fun n ↦ 1 - ρ₀ ^ 2 * ((1 - h n * Y) ^ 2 + (h n * X) ^ 2)) atTop
      (𝓝 (1 - ρ₀ ^ 2 * ((1 - (0 : ℝ) * Y) ^ 2 + ((0 : ℝ) * X) ^ 2))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (((tendsto_const_nhds.sub (hh_lim.mul_const Y)).pow 2).add ((hh_lim.mul_const X).pow 2)))
  simpa using h1

private lemma tendsto_singlePreParams {X Y ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1)
    {h : ℕ → ℝ} (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ singlePreCenterX (h n) X Y ρ₀) atTop (𝓝 X) ∧
    Tendsto (fun n ↦ singlePreCenterY (h n) X Y ρ₀) atTop
      (𝓝 ((1 + ρ₀ ^ 2) / (1 - ρ₀ ^ 2) * Y)) ∧
    Tendsto (fun n ↦ singlePreRadius (h n) X Y ρ₀) atTop
      (𝓝 (2 * ρ₀ / (1 - ρ₀ ^ 2) * Y)) := by
  obtain ⟨hden, h1ρ⟩ := tendsto_singlePreDen (X := X) (Y := Y) hρ₀ hh_lim
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Tendsto (fun n ↦ (1 - ρ₀ ^ 2) /
        (1 - ρ₀ ^ 2 * ((1 - h n * Y) ^ 2 + (h n * X) ^ 2)) * X) atTop
        (𝓝 ((1 - ρ₀ ^ 2) / (1 - ρ₀ ^ 2) * X)) :=
      ((tendsto_const_nhds (x := 1 - ρ₀ ^ 2)).div hden h1ρ).mul_const X
    simpa [singlePreCenterX, div_self h1ρ] using h1
  · have hnum : Tendsto (fun n ↦ (1 + ρ₀ ^ 2) * Y - ρ₀ ^ 2 * h n * (X ^ 2 + Y ^ 2)) atTop
        (𝓝 ((1 + ρ₀ ^ 2) * Y - ρ₀ ^ 2 * (0 : ℝ) * (X ^ 2 + Y ^ 2))) :=
      tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := ρ₀ ^ 2).mul hh_lim).mul_const (X ^ 2 + Y ^ 2))
    have hdiv : Tendsto (fun n ↦ ((1 + ρ₀ ^ 2) * Y - ρ₀ ^ 2 * h n * (X ^ 2 + Y ^ 2)) /
        (1 - ρ₀ ^ 2 * ((1 - h n * Y) ^ 2 + (h n * X) ^ 2))) atTop
        (𝓝 (((1 + ρ₀ ^ 2) * Y - ρ₀ ^ 2 * (0 : ℝ) * (X ^ 2 + Y ^ 2)) / (1 - ρ₀ ^ 2))) :=
      hnum.div hden h1ρ
    simpa [singlePreCenterY, div_mul_eq_mul_div] using hdiv
  · have hnum : Tendsto (fun n ↦ ρ₀ * (2 * Y - h n * (X ^ 2 + Y ^ 2))) atTop
        (𝓝 (ρ₀ * (2 * Y - (0 : ℝ) * (X ^ 2 + Y ^ 2)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (hh_lim.mul_const (X ^ 2 + Y ^ 2)))
    have hdiv : Tendsto (fun n ↦ ρ₀ * (2 * Y - h n * (X ^ 2 + Y ^ 2)) /
        (1 - ρ₀ ^ 2 * ((1 - h n * Y) ^ 2 + (h n * X) ^ 2))) atTop
        (𝓝 (ρ₀ * (2 * Y - (0 : ℝ) * (X ^ 2 + Y ^ 2)) / (1 - ρ₀ ^ 2))) :=
      hnum.div hden h1ρ
    rwa [zero_mul, sub_zero,
      show ρ₀ * (2 * Y) / (1 - ρ₀ ^ 2) = 2 * ρ₀ / (1 - ρ₀ ^ 2) * Y by ring] at hdiv

private lemma mem_disk_bound_coords {x₀ t₀ r₀ x t : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : (x, t) ∈ upperHalfPlaneDisk x₀ t₀ r₀) :
    (-r₀ ≤ x - x₀ ∧ x - x₀ ≤ r₀) ∧ (-r₀ ≤ t - t₀ ∧ t - t₀ ≤ r₀) := by
  rw [mem_upperHalfPlaneDisk_iff] at hp
  exact ⟨abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hr₀).mp
      (by simpa [sq_abs] using (by nlinarith [sq_nonneg (t - t₀)] : (x - x₀) ^ 2 ≤ r₀ ^ 2))),
    abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hr₀).mp
      (by simpa [sq_abs] using (by nlinarith [sq_nonneg (x - x₀)] : (t - t₀) ^ 2 ≤ r₀ ^ 2)))⟩

private lemma norm_indicator_one_le (s : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    ‖s.indicator (fun _ : ℝ × ℝ ↦ (1 : ℂ)) p‖ ≤ 1 := by
  classical
  by_cases hm : p ∈ s <;> simp [hm]

/-- $L^1(\mathbb{H})$ convergence of preimage disk indicators (`\label{eq:single-domains}`):
$\mathbf{1}_{\Omega_n(X, Y)} \to \mathbf{1}_{B((X, c_0 Y), d_0 Y)}$ in $L^1(\mathbb{H})$. -/
theorem tendsto_integral_norm_indicator_singlePreimageDisk_sub
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1) {X Y : ℝ} (hY : 0 < Y)
    {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ = 1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0)) :
    let c₀ : ℝ := (1 + ρ₀ ^ 2) / (1 - ρ₀ ^ 2)
    let d₀ : ℝ := 2 * ρ₀ / (1 - ρ₀ ^ 2)
    Tendsto (fun n ↦ ∫ p,
      ‖(singlePreimageDisk (ζ n) (h n) X Y ρ₀).indicator (fun _ : ℝ × ℝ ↦ (1 : ℂ)) p -
        (upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)).indicator (fun _ : ℝ × ℝ ↦ (1 : ℂ)) p‖
      ∂upperHalfPlaneMeasure) atTop (𝓝 0) := by
  classical
  intro c₀ d₀
  have hc₀_pos : 0 < c₀ := div_pos (by nlinarith [sq_nonneg ρ₀]) (by nlinarith [hρ₀.1, hρ₀.2])
  have hd₀_pos : 0 < d₀ := div_pos (by linarith [hρ₀.1]) (by nlinarith [hρ₀.1, hρ₀.2])
  have hgap : 0 < (c₀ - d₀) * Y := mul_pos (by
    dsimp only [c₀, d₀]; rw [← sub_div, div_pos_iff_of_pos_right (by nlinarith [hρ₀.1, hρ₀.2])]
    nlinarith [hρ₀.1, hρ₀.2]) hY
  let T₀ : ℝ := (c₀ - d₀) * Y / 2
  let T₁ : ℝ := (c₀ + d₀) * Y + T₀ + 1
  let X₀ : ℝ := d₀ * Y + T₀ + 2
  let K : Set (ℝ × ℝ) := Icc (X - X₀) (X + X₀) ×ˢ Icc T₀ T₁
  have hK_fin : volume K < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hlim_sub : upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y) ⊆ K := fun ⟨x, t⟩ hp ↦ by
    obtain ⟨⟨hx1, hx2⟩, ⟨ht1, ht2⟩⟩ := mem_disk_bound_coords (mul_nonneg hd₀_pos.le hY.le) hp
    exact ⟨⟨by dsimp [X₀, T₀]; linarith, by dsimp [X₀, T₀]; linarith⟩,
      ⟨by dsimp [T₀]; linarith, by dsimp [T₁, T₀]; linarith⟩⟩
  obtain ⟨hcx, hcy, hrad⟩ := tendsto_singlePreParams (X := X) (Y := Y) hρ₀ hh_lim
  have hev_b := (tendsto_singleBlowupCoord_base_norm hζ hh0 hh_lim X Y hY).1
  have hev_K : ∀ᶠ n in atTop, singlePreimageDisk (ζ n) (h n) X Y ρ₀ ⊆ K := by
    filter_upwards [hev_b,
      (tendsto_order.mp hcx).1 (X - 1) (by linarith),
      (tendsto_order.mp hcx).2 (X + 1) (by linarith),
      (tendsto_order.mp hcy).1 (c₀ * Y - T₀ / 4) (by dsimp [T₀]; linarith),
      (tendsto_order.mp hcy).2 (c₀ * Y + 1 / 2) (by linarith),
      (tendsto_order.mp hrad).1 0 (mul_pos hd₀_pos hY),
      (tendsto_order.mp hrad).2 (d₀ * Y + T₀ / 4) (by dsimp [T₀]; linarith)]
      with n hb hcx1 hcx2 hcy1 hcy2 hr0 hr2 p hp
    rw [singlePreimageDisk_eq_upperHalfPlaneDisk (hζ n) (hh0 n) hρ₀ hb] at hp
    obtain ⟨⟨hx1, hx2⟩, ⟨ht1, ht2⟩⟩ := mem_disk_bound_coords hr0.le hp
    have hT₀ : 0 < T₀ := half_pos hgap
    exact ⟨⟨by dsimp [X₀]; linarith, by dsimp [X₀]; linarith⟩,
      ⟨by dsimp [T₀] at *; linarith, by dsimp [T₁]; linarith⟩⟩
  let C_circ : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | (p.1 - X) ^ 2 + (p.2 - c₀ * Y) ^ 2 = (d₀ * Y) ^ 2}
  have hC_null : volume C_circ = 0 := by
    let c : ℂ := Complex.measurableEquivRealProd.symm (X, c₀ * Y)
    have hpre :
        Complex.measurableEquivRealProd.symm ⁻¹' Metric.sphere c (d₀ * Y) = C_circ := by
      ext p; rw [mem_preimage, mem_sphere_iff_norm, mem_ofPred_eq]
      have hsq : ‖Complex.measurableEquivRealProd.symm p - c‖ ^ 2 =
          (p.1 - X) ^ 2 + (p.2 - c₀ * Y) ^ 2 := by
        simp only [c, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.measurableEquivRealProd_symm_apply]; ring
      exact ⟨fun h ↦ hsq ▸ (by rw [h]),
        fun h ↦ (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hd₀_pos.le hY.le)).mp (hsq.trans h)⟩
    rw [← hpre, Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
      isClosed_sphere.measurableSet.nullMeasurableSet, Measure.addHaar_sphere]
  let fseq : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    ‖(singlePreimageDisk (ζ n) (h n) X Y ρ₀).indicator (fun _ : ℝ × ℝ ↦ (1 : ℂ)) p -
      (upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)).indicator (fun _ : ℝ × ℝ ↦ (1 : ℂ)) p‖
  have hfseq_meas : ∀ n, Measurable (fseq n) := fun n ↦
    ((measurable_const.indicator (measurableSet_singlePreimageDisk (ζ n) (h n) X Y ρ₀)).sub
      (measurable_const.indicator
        (measurableSet_upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)))).norm
  have hpt : ∀ p ∉ C_circ, Tendsto (fun n ↦ fseq n p) atTop (𝓝 0) := fun p hpC ↦ by
    have hlim_val : Tendsto (fun n ↦
        (p.1 - singlePreCenterX (h n) X Y ρ₀) ^ 2 +
          (p.2 - singlePreCenterY (h n) X Y ρ₀) ^ 2 - singlePreRadius (h n) X Y ρ₀ ^ 2)
        atTop (𝓝 ((p.1 - X) ^ 2 + (p.2 - c₀ * Y) ^ 2 - (d₀ * Y) ^ 2)) :=
      (((tendsto_const_nhds.sub hcx).pow 2).add
        ((tendsto_const_nhds.sub hcy).pow 2)).sub (hrad.pow 2)
    by_cases hpD : p ∈ upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)
    · have hev_mem : ∀ᶠ n in atTop, p ∈ singlePreimageDisk (ζ n) (h n) X Y ρ₀ := by
        filter_upwards [hev_b,
          (tendsto_order.mp hlim_val).2 0 (sub_lt_zero.mpr hpD)] with n hb hlt
        rw [singlePreimageDisk_eq_upperHalfPlaneDisk (hζ n) (hh0 n) hρ₀ hb,
          mem_upperHalfPlaneDisk_iff]; linarith
      refine tendsto_const_nhds.congr' (hev_mem.mono fun n hn ↦ ?_); simp [fseq, hn, hpD]
    · have hp_gt : (d₀ * Y) ^ 2 < (p.1 - X) ^ 2 + (p.2 - c₀ * Y) ^ 2 :=
        lt_of_le_of_ne (not_lt.mp hpD) (Ne.symm hpC)
      have hev_nmem : ∀ᶠ n in atTop, p ∉ singlePreimageDisk (ζ n) (h n) X Y ρ₀ := by
        filter_upwards [hev_b,
          (tendsto_order.mp hlim_val).1 0 (sub_pos.mpr hp_gt)] with n hb hgt hmem
        rw [singlePreimageDisk_eq_upperHalfPlaneDisk (hζ n) (hh0 n) hρ₀ hb,
          mem_upperHalfPlaneDisk_iff] at hmem; linarith
      refine tendsto_const_nhds.congr' (hev_nmem.mono fun n hn ↦ ?_); simp [fseq, hn, hpD]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_K
  have hlim_shift : Tendsto (fun n ↦ ∫ p, fseq (n + N₀) p ∂upperHalfPlaneMeasure)
      atTop (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ) ∂upperHalfPlaneMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator (fun _ ↦ (2 : ℝ)))
      (fun n ↦ (hfseq_meas (n + N₀)).aestronglyMeasurable)
      (((integrableOn_const hK_fin.ne (C := (2 : ℝ))).integrable_indicator
        (isCompact_Icc.prod isCompact_Icc).measurableSet).mono_measure Measure.restrict_le_self)
      (fun n ↦ Eventually.of_forall fun p ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hpK : p ∈ K
      · rw [indicator_of_mem hpK]
        exact (norm_sub_le _ _).trans (by
          linarith [norm_indicator_one_le (singlePreimageDisk (ζ (n + N₀)) (h (n + N₀)) X Y ρ₀) p,
            norm_indicator_one_le (upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)) p])
      · rw [indicator_of_notMem hpK]
        have hp1 : p ∉ singlePreimageDisk (ζ (n + N₀)) (h (n + N₀)) X Y ρ₀ :=
          fun hm ↦ hpK (hN₀ (n + N₀) (Nat.le_add_left _ _) hm)
        have hp2 : p ∉ upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y) := fun hm ↦ hpK (hlim_sub hm)
        simp [hp1, hp2]
    · rw [upperHalfPlaneMeasure_def, ae_restrict_iff' measurableSet_upperHalfPlaneSet, ae_iff]
      refine measure_mono_null (fun p hp ↦ ?_) hC_null
      simp only [mem_ofPred_eq, not_imp] at hp
      by_contra hpC; exact hp.2 ((hpt p hpC).comp (tendsto_add_atTop_nat N₀))
  rw [integral_zero] at hlim_shift; exact (tendsto_add_atTop_iff_nat N₀).mp hlim_shift

/-- Convergence of the Euclidean area of $\Omega_n(X, Y)$ to $\pi (d_0 Y)^2$. -/
theorem tendsto_upperHalfPlaneMeasure_real_singlePreimageDisk
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1) {X Y : ℝ} (hY : 0 < Y)
    {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ = 1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0)) :
    let d₀ : ℝ := 2 * ρ₀ / (1 - ρ₀ ^ 2)
    Tendsto (fun n ↦ upperHalfPlaneMeasure.real (singlePreimageDisk (ζ n) (h n) X Y ρ₀))
      atTop (𝓝 (Real.pi * (d₀ * Y) ^ 2)) := by
  intro d₀
  let c₀ : ℝ := (1 + ρ₀ ^ 2) / (1 - ρ₀ ^ 2)
  have hd₀_pos : 0 < d₀ := div_pos (by linarith [hρ₀.1]) (by nlinarith [hρ₀.1, hρ₀.2])
  have hsub_pos : 0 < c₀ * Y - d₀ * Y := by
    have hdiff : 0 < c₀ - d₀ := by
      dsimp only [c₀, d₀]; rw [← sub_div, div_pos_iff_of_pos_right (by nlinarith [hρ₀.1, hρ₀.2])]
      nlinarith [hρ₀.1, hρ₀.2]
    nlinarith
  obtain ⟨_, hcy, hrad⟩ := tendsto_singlePreParams (X := X) (Y := Y) hρ₀ hh_lim
  have hev_b := (tendsto_singleBlowupCoord_base_norm hζ hh0 hh_lim X Y hY).1
  refine ((hrad.pow 2).const_mul Real.pi).congr' ?_
  filter_upwards [hev_b, (tendsto_order.mp hrad).1 0 (mul_pos hd₀_pos hY),
    (tendsto_order.mp (hcy.sub hrad)).1 0 hsub_pos] with n hb hr0 hcr
  rw [singlePreimageDisk_eq_upperHalfPlaneDisk (hζ n) (hh0 n) hρ₀ hb,
    upperHalfPlaneMeasure_real_disk (by linarith) hr0.le (by linarith)]

private lemma bergmanDiskAvgFun_eq_singleBlowup_avg
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {h X Y ρ₀ : ℝ} (hh : 0 < h) (_hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1)
    (hb : singleBlowupCoord ζ h (X, Y) ∈ ball (0 : ℂ) 1) :
    bergmanDiskAvgFun ρ₀ φ (singleBlowupCoord ζ h (X, Y)) =
      (((upperHalfPlaneMeasure.real (singlePreimageDisk ζ h X Y ρ₀))⁻¹ : ℝ) : ℂ) *
        ∫ p in singlePreimageDisk ζ h X Y ρ₀, singleBlowupFun φ ζ h p ∂upperHalfPlaneMeasure := by
  let b := singleBlowupCoord ζ h (X, Y)
  let Ω := singlePreimageDisk ζ h X Y ρ₀
  have hΩ_meas : MeasurableSet Ω := measurableSet_singlePreimageDisk ζ h X Y ρ₀
  have hΩ_sub_ball : Ω ⊆ {p : ℝ × ℝ | singleBlowupCoord ζ h p ∈ ball (0 : ℂ) 1} :=
    fun _ hp ↦ (bergmanPseudoDisk_subset_ball b ρ₀ hp.2)
  have hΩ_sub_uhp : Ω ⊆ upperHalfPlaneSet := fun _ hp ↦ mem_upperHalfPlaneSet_iff.mpr hp.1
  have him : singleBlowupCoord ζ h '' Ω = bergmanPseudoDisk b ρ₀ := by
    ext z; constructor
    · rintro ⟨p, hp, rfl⟩; exact hp.2
    · intro hz; obtain ⟨p, rfl⟩ := (singleBlowupMeasEquiv hζ hh).surjective z
      rw [coe_singleBlowupMeasEquiv hζ hh] at hz ⊢
      exact ⟨p, ⟨pos_snd_of_singleBlowupCoord_mem_ball hζ hh
        (bergmanPseudoDisk_subset_ball b ρ₀ hz), hz⟩, rfl⟩
  have hnum := setIntegral_singleBlowupCoord hζ hh hΩ_meas hΩ_sub_ball (φ : ℂ → ℂ)
  have hden := setIntegral_singleBlowupCoord hζ hh hΩ_meas hΩ_sub_ball (fun _ ↦ (1 : ℂ))
  rw [him] at hnum hden
  have hden_real : Complex.diskAreaMeasure.real (bergmanPseudoDisk b ρ₀) =
      (h ^ 2 / Real.pi) * upperHalfPlaneMeasure.real Ω := by
    apply Complex.ofReal_injective
    have h2 : (((upperHalfPlaneMeasure.real Ω : ℝ) : ℂ)) = ∫ _p in Ω, (1 : ℂ) := by
      rw [setIntegral_const, Complex.real_smul, mul_one, upperHalfPlaneMeasure_def, Measure.real,
        Measure.restrict_apply hΩ_meas, inter_eq_left.mpr hΩ_sub_uhp, Measure.real]
    rw [Complex.ofReal_mul, show (((Complex.diskAreaMeasure.real (bergmanPseudoDisk b ρ₀) : ℝ) :
        ℂ)) = ∫ _z in bergmanPseudoDisk b ρ₀, (1 : ℂ) ∂Complex.diskAreaMeasure by
      rw [setIntegral_const, Complex.real_smul, mul_one], h2, hden]
  have hnum_uhp : ∫ p in Ω, (φ : ℂ → ℂ) (singleBlowupCoord ζ h p) =
      ∫ p in Ω, singleBlowupFun φ ζ h p ∂upperHalfPlaneMeasure := by
    rw [upperHalfPlaneMeasure_def, Measure.restrict_restrict hΩ_meas,
      inter_eq_left.mpr hΩ_sub_uhp]
    exact setIntegral_congr_fun hΩ_meas fun p hp ↦
      (singleBlowupFun_apply_of_mem φ (hΩ_sub_ball hp)).symm
  rw [bergmanDiskAvgFun_apply_of_mem ρ₀ φ hb, hden_real, ← hnum, hnum_uhp,
    Complex.ofReal_mul, Complex.ofReal_inv, mul_inv, mul_assoc,
    mul_left_comm (((h ^ 2 / Real.pi : ℝ) : ℂ)⁻¹),
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (pow_ne_zero 2 hh.ne') Real.pi_ne_zero))]

private lemma integrable_indicator_limitDisk {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1)
    {X Y : ℝ} (hY : 0 < Y) :
    let c₀ : ℝ := (1 + ρ₀ ^ 2) / (1 - ρ₀ ^ 2)
    let d₀ : ℝ := 2 * ρ₀ / (1 - ρ₀ ^ 2)
    Integrable ((upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)).indicator (fun _ : ℝ × ℝ ↦ (1 : ℂ)))
      upperHalfPlaneMeasure := by
  intro c₀ d₀
  have hc₀_pos : 0 < c₀ := div_pos (by nlinarith [sq_nonneg ρ₀]) (by nlinarith [hρ₀.1, hρ₀.2])
  have hd₀_pos : 0 < d₀ := div_pos (by linarith [hρ₀.1]) (by nlinarith [hρ₀.1, hρ₀.2])
  have hcY_pos : 0 < c₀ * Y := mul_pos hc₀_pos hY
  have hdY_nn : 0 ≤ d₀ * Y := mul_nonneg hd₀_pos.le hY.le
  have hdY_le_cY : d₀ * Y ≤ c₀ * Y := mul_le_mul_of_nonneg_right
    ((div_le_div_iff_of_pos_right (by nlinarith [hρ₀.1, hρ₀.2])).mpr (by nlinarith [hρ₀.1, hρ₀.2]))
    hY.le
  let Ω₀ := upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)
  have hfin : volume Ω₀ < ⊤ := by
    have hreal : upperHalfPlaneMeasure.real Ω₀ = Real.pi * (d₀ * Y) ^ 2 :=
      upperHalfPlaneMeasure_real_disk hcY_pos hdY_nn hdY_le_cY
    rw [upperHalfPlaneMeasure_def, Measure.real,
      Measure.restrict_apply (measurableSet_upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)),
      inter_eq_left.mpr (upperHalfPlaneDisk_subset_upperHalfPlane hcY_pos hdY_nn hdY_le_cY)]
      at hreal
    by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.toReal_top] at hreal
    linarith [mul_pos Real.pi_pos (sq_pos_of_pos (mul_pos hd₀_pos hY))]
  exact upperHalfPlaneMeasure_def ▸
    ((integrableOn_const hfin.ne (C := (1 : ℂ))).integrable_indicator
      (measurableSet_upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y))).mono_measure
      Measure.restrict_le_self

private lemma setIntegral_eq_integral_mul_indicator {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (f : ℝ × ℝ → ℂ) :
    ∫ p in s, f p ∂upperHalfPlaneMeasure =
      ∫ p, f p * s.indicator (fun _ : ℝ × ℝ ↦ (1 : ℂ)) p ∂upperHalfPlaneMeasure := by
  classical
  rw [← integral_indicator hs]; congr 1; ext p; by_cases hp : p ∈ s
  · rw [indicator_of_mem hp, indicator_of_mem hp, mul_one]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp, mul_zero]

private lemma tendsto_setIntegral_singlePreimageDisk_sub
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1)
    {X Y : ℝ} (hY : 0 < Y) {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ = 1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0)) :
    let c₀ : ℝ := (1 + ρ₀ ^ 2) / (1 - ρ₀ ^ 2)
    let d₀ : ℝ := 2 * ρ₀ / (1 - ρ₀ ^ 2)
    Tendsto (fun n ↦
      (∫ p in singlePreimageDisk (ζ n) (h n) X Y ρ₀,
        (singleBlowupLp φ (ζ n) (h n) (hh0 n) (hζ n) : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure) -
      (∫ p in upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y),
        (singleBlowupLp φ (ζ n) (h n) (hh0 n) (hζ n) : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure))
      atTop (𝓝 0) := by
  intro c₀ d₀
  let Ω₀ : Set (ℝ × ℝ) := upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)
  let η₀ : ℝ × ℝ → ℂ := Ω₀.indicator (fun _ ↦ (1 : ℂ))
  have hη₀_int : Integrable η₀ upperHalfPlaneMeasure :=
    integrable_indicator_limitDisk (X := X) (Y := Y) hρ₀ hY
  have hΩ_L1 := tendsto_integral_norm_indicator_singlePreimageDisk_sub
    (X := X) (Y := Y) hρ₀ hY hζ hh0 hh_lim
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hΩ_L1.const_mul ‖φ‖))
  let Fn := singleBlowupLp φ (ζ n) (h n) (hh0 n) (hζ n)
  let Ωn := singlePreimageDisk (ζ n) (h n) X Y ρ₀
  let ηn : ℝ × ℝ → ℂ := Ωn.indicator (fun _ ↦ (1 : ℂ))
  have hFn_bnd : ∀ᵐ p : ℝ × ℝ ∂upperHalfPlaneMeasure, ‖(Fn : ℝ × ℝ → ℂ) p‖ ≤ ‖φ‖ :=
    (Lp.ae_norm_le_norm_top _).mono fun _ hp ↦ hp.trans (norm_singleBlowupLp_le _ _ _ _ _)
  have hΩn_fin : upperHalfPlaneMeasure Ωn < ⊤ := by
    rw [upperHalfPlaneMeasure_def,
      Measure.restrict_apply (measurableSet_singlePreimageDisk (ζ n) (h n) X Y ρ₀),
      inter_eq_left.mpr fun _ hp ↦ mem_upperHalfPlaneSet_iff.mpr
        (mem_singlePreimageDisk_iff.mp hp).1]
    exact (measure_mono (singleBlowupCoord_preimage_subset_box (hζ n) (hh0 n)
      fun _ hp ↦ bergmanPseudoDisk_subset_ball _ ρ₀
        (mem_singlePreimageDisk_iff.mp hp).2)).trans_lt (volume_Ioo_prod_lt_top _ _ _ _)
  have hηn_int : Integrable ηn upperHalfPlaneMeasure :=
    (integrableOn_const hΩn_fin.ne (C := (1 : ℂ))).integrable_indicator
      (measurableSet_singlePreimageDisk (ζ n) (h n) X Y ρ₀)
  have hdiff_int : Integrable (fun p ↦ (Fn : ℝ × ℝ → ℂ) p * (ηn p - η₀ p))
      upperHalfPlaneMeasure :=
    (hηn_int.sub hη₀_int).bdd_mul (Lp.memLp Fn).aestronglyMeasurable hFn_bnd
  have heq_sub : (∫ p in Ωn, (Fn : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure) -
      (∫ p in Ω₀, (Fn : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure) =
      ∫ p, (Fn : ℝ × ℝ → ℂ) p * (ηn p - η₀ p) ∂upperHalfPlaneMeasure := by
    rw [setIntegral_eq_integral_mul_indicator
        (measurableSet_singlePreimageDisk (ζ n) (h n) X Y ρ₀),
      setIntegral_eq_integral_mul_indicator
        (measurableSet_upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)),
      ← integral_sub (hηn_int.bdd_mul (Lp.memLp Fn).aestronglyMeasurable hFn_bnd)
        (hη₀_int.bdd_mul (Lp.memLp Fn).aestronglyMeasurable hFn_bnd)]
    congr 1; ext p; dsimp only [ηn, η₀]; ring
  rw [heq_sub]; refine (norm_integral_le_integral_norm _).trans ?_; rw [← integral_const_mul]
  refine integral_mono_ae hdiff_int.norm ((hηn_int.sub hη₀_int).norm.const_mul ‖φ‖) ?_
  filter_upwards [hFn_bnd] with p hp
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

private lemma tendsto_limitDisk_of_weakStarTendsto
    {Fn : ℕ → Lp ℂ ∞ upperHalfPlaneMeasure} {F : Lp ℂ ∞ upperHalfPlaneMeasure}
    (hF : MeasureTheory.Lp.WeakStarTendsto Fn atTop F)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1) {X Y : ℝ} (hY : 0 < Y) :
    let c₀ : ℝ := (1 + ρ₀ ^ 2) / (1 - ρ₀ ^ 2)
    let d₀ : ℝ := 2 * ρ₀ / (1 - ρ₀ ^ 2)
    Tendsto (fun n ↦
        ∫ p in upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y), (Fn n : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure)
      atTop (𝓝 (∫ p in upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y),
        (F : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure)) := by
  intro c₀ d₀
  let Ω₀ := upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)
  let η₀ : ℝ × ℝ → ℂ := Ω₀.indicator (fun _ ↦ (1 : ℂ))
  have hprod : ∀ u : Lp ℂ ∞ upperHalfPlaneMeasure,
      ∫ p, (u : ℝ × ℝ → ℂ) p * η₀ p ∂upperHalfPlaneMeasure =
        ∫ p in Ω₀, (u : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure := fun u ↦
    (setIntegral_eq_integral_mul_indicator
      (measurableSet_upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)) (u : ℝ × ℝ → ℂ)).symm
  have hpair := (MeasureTheory.Lp.weakStarTendsto_iff_integrable.mp hF) η₀
    (integrable_indicator_limitDisk (X := X) (Y := Y) hρ₀ hY)
  rw [hprod F] at hpair; exact hpair.congr fun n ↦ hprod (Fn n)

private lemma setIntegral_singleBlowupLp_eq_area_mul_avg
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {h X Y ρ₀ : ℝ} (hh : 0 < h) (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1)
    (hb : singleBlowupCoord ζ h (X, Y) ∈ ball (0 : ℂ) 1)
    (harea : 0 < upperHalfPlaneMeasure.real (singlePreimageDisk ζ h X Y ρ₀)) :
    ∫ p in singlePreimageDisk ζ h X Y ρ₀,
        (singleBlowupLp φ ζ h hh hζ : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure =
      ((upperHalfPlaneMeasure.real (singlePreimageDisk ζ h X Y ρ₀) : ℝ) : ℂ) *
        bergmanDiskAvgFun ρ₀ φ (singleBlowupCoord ζ h (X, Y)) := by
  have hcongr : ∫ p in singlePreimageDisk ζ h X Y ρ₀,
        (singleBlowupLp φ ζ h hh hζ : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure =
      ∫ p in singlePreimageDisk ζ h X Y ρ₀,
        singleBlowupFun φ ζ h p ∂upperHalfPlaneMeasure :=
    setIntegral_congr_ae (measurableSet_singlePreimageDisk ζ h X Y ρ₀)
      ((singleBlowupLp_coeFn_ae φ ζ h hh hζ).mono fun _ hp _ ↦ hp)
  rw [hcongr, bergmanDiskAvgFun_eq_singleBlowup_avg φ hζ hh hρ₀ hb, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ harea.ne', Complex.ofReal_one, one_mul]

end SinglePreimageDomains

/-! ### 3. Lemma 3.6 (`\label{lem:single-blowup}`) and Theorem 1.1 `(v) ⇒ (ii)` -/

section SingleRadiusMain

/-- **Lemma 3.6 (`\label{lem:single-blowup}`, part 1)**: every sequence of single-radius rescaled
upper half-plane symbols `singleBlowupLp φ (ζ n) (h n) (hh0 n) (hζ n)` admits a strictly monotone
subsequence converging weak-$*$ in `Lp ℂ ∞ upperHalfPlaneMeasure`. -/
theorem exists_subseq_weakStarTendsto_singleBlowup
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ = 1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) :
    ∃ F : Lp ℂ ∞ upperHalfPlaneMeasure, ‖F‖ ≤ ‖φ‖ ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        MeasureTheory.Lp.WeakStarTendsto
          (fun n ↦ singleBlowupLp φ (ζ (ψ n)) (h (ψ n)) (hh0 (ψ n)) (hζ (ψ n))) atTop F := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 1 upperHalfPlaneMeasure) :=
    separableSpace_lp_one_upperHalfPlane
  exact MeasureTheory.Lp.exists_subseq_weakStarTendsto
    (fun n ↦ norm_singleBlowupLp_le φ (ζ n) (h n) (hh0 n) (hζ n))

/-- **Lemma 3.6 (`\label{lem:single-blowup}`, part 2)**: if `bergmanDiskAvgFun ρ₀ φ a → 0` as
`|a| → 1^-` for a single fixed `ρ₀ ∈ Ioo (0 : ℝ) 1`, then every weak-$*$ convergent subsequence of
`singleBlowupLp φ (ζ n) (h n) (hh0 n) (hζ n)` has weak-$*$ limit `0`. -/
theorem weakStarTendsto_zero_of_subseq_singleBlowup
    {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1)
    (hsingle : Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ₀ φ a)
      diskUnitBoundaryFilter (𝓝 0))
    {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ = 1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {F : Lp ℂ ∞ upperHalfPlaneMeasure}
    (hF : MeasureTheory.Lp.WeakStarTendsto
      (fun n ↦ singleBlowupLp φ (ζ (ψ n)) (h (ψ n)) (hh0 (ψ n)) (hζ (ψ n))) atTop F) :
    F = 0 := by
  let c₀ : ℝ := (1 + ρ₀ ^ 2) / (1 - ρ₀ ^ 2)
  let d₀ : ℝ := 2 * ρ₀ / (1 - ρ₀ ^ 2)
  let q₀ : ℝ := d₀ / c₀
  have hc₀_pos : 0 < c₀ := div_pos (by nlinarith [sq_nonneg ρ₀]) (by nlinarith [hρ₀.1, hρ₀.2])
  have hd₀_pos : 0 < d₀ := div_pos (by linarith [hρ₀.1]) (by nlinarith [hρ₀.1, hρ₀.2])
  have hq₀0 : 0 < q₀ := div_pos hd₀_pos hc₀_pos
  have hq₀1 : q₀ < 1 := by
    rw [div_lt_one hc₀_pos]; dsimp only [c₀, d₀]
    rw [div_lt_div_iff_of_pos_right (by nlinarith [hρ₀.1, hρ₀.2])]; nlinarith [hρ₀.1, hρ₀.2]
  refine ae_eq_zero_of_upperHalfPlaneDisk_integral_eq_zero hq₀0 hq₀1 fun x t ht ↦ ?_
  let X : ℝ := x; let Y : ℝ := t / c₀
  have hY : 0 < Y := div_pos ht hc₀_pos
  let Ω₀ : Set (ℝ × ℝ) := upperHalfPlaneDisk X (c₀ * Y) (d₀ * Y)
  rw [show upperHalfPlaneDisk x t (q₀ * t) = Ω₀ by
    change upperHalfPlaneDisk x t (q₀ * t) = upperHalfPlaneDisk x (c₀ * Y) (d₀ * Y)
    rw [mul_div_cancel₀ t hc₀_pos.ne', show d₀ * Y = q₀ * t by dsimp only [q₀, Y]; ring]]
  let h' : ℕ → ℝ := fun n ↦ h (ψ n); let ζ' : ℕ → ℂ := fun n ↦ ζ (ψ n)
  have hh'0 : ∀ n, 0 < h' n := fun n ↦ hh0 (ψ n)
  have hζ' : ∀ n, ‖ζ' n‖ = 1 := fun n ↦ hζ (ψ n)
  have hh'_lim : Tendsto h' atTop (𝓝 0) := hh_lim.comp hψ.tendsto_atTop
  let Fn : ℕ → Lp ℂ ∞ upperHalfPlaneMeasure :=
    fun n ↦ singleBlowupLp φ (ζ' n) (h' n) (hh'0 n) (hζ' n)
  let b : ℕ → ℂ := fun n ↦ singleBlowupCoord (ζ' n) (h' n) (X, Y)
  let Ω : ℕ → Set (ℝ × ℝ) := fun n ↦ singlePreimageDisk (ζ' n) (h' n) X Y ρ₀
  obtain ⟨hev_b, hb_norm⟩ := tendsto_singleBlowupCoord_base_norm hζ' hh'0 hh'_lim X Y hY
  have hΩ_area := tendsto_upperHalfPlaneMeasure_real_singlePreimageDisk
    (X := X) (Y := Y) hρ₀ hY hζ' hh'0 hh'_lim
  have hdiff_lim := tendsto_setIntegral_singlePreimageDisk_sub
    (X := X) (Y := Y) φ hρ₀ hY hζ' hh'0 hh'_lim
  have havg_b_lim : Tendsto (fun n ↦ bergmanDiskAvgFun ρ₀ φ (b n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨R, hR_mem, hR⟩ := tendsto_diskUnitBoundaryFilter_iff.mp hsingle ε hε
    filter_upwards [hev_b, (tendsto_order.mp hb_norm).1 R hR_mem.2] with n hbn hRn
    exact hR ⟨b n, hbn⟩ hRn
  have hInt_Ωn_lim : Tendsto
      (fun n ↦ ∫ p in Ω n, (Fn n : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure) atTop (𝓝 0) := by
    have hprod_lim := ((Complex.continuous_ofReal.tendsto _).comp hΩ_area).mul havg_b_lim
    rw [mul_zero] at hprod_lim
    refine hprod_lim.congr' ?_
    filter_upwards [hev_b, (tendsto_order.mp hΩ_area).1 0
      (mul_pos Real.pi_pos (sq_pos_of_pos (mul_pos hd₀_pos hY)))] with n hbn harea_pos
    exact (setIntegral_singleBlowupLp_eq_area_mul_avg φ (hζ' n) (hh'0 n) hρ₀ hbn harea_pos).symm
  have hlim_zero2 : Tendsto
      (fun n ↦ ∫ p in Ω₀, (Fn n : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure) atTop (𝓝 0) := by
    have hsub := hInt_Ωn_lim.sub hdiff_lim; rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ sub_sub_cancel _ _
  exact tendsto_nhds_unique (tendsto_limitDisk_of_weakStarTendsto hF hρ₀ hY (X := X)) hlim_zero2

/-- Full-sequence weak-$*$ convergence in Lemma 3.6 (`\label{lem:single-blowup}`): if
`bergmanDiskAvgFun ρ₀ φ a → 0` as `|a| → 1^-` for a single `ρ₀ ∈ Ioo (0 : ℝ) 1`, then
`singleBlowupLp φ (ζ n) (h n) (hh0 n) (hζ n)` converges weak-$*$ to `0` as `h n → 0^+`. -/
theorem singleBlowup_weakStarTendsto_zero
    {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1)
    (hsingle : Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ₀ φ a)
      diskUnitBoundaryFilter (𝓝 0))
    {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ = 1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0)) :
    MeasureTheory.Lp.WeakStarTendsto
      (fun n ↦ singleBlowupLp φ (ζ n) (h n) (hh0 n) (hζ n)) atTop 0 := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 1 upperHalfPlaneMeasure) :=
    separableSpace_lp_one_upperHalfPlane
  exact MeasureTheory.Lp.weakStarTendsto_of_bdd_of_subseq_eq
    (fun n ↦ norm_singleBlowupLp_le φ (ζ n) (h n) (hh0 n) (hζ n))
    (fun _ hψ _ hlim ↦
      weakStarTendsto_zero_of_subseq_singleBlowup hρ₀ hsingle hζ hh0 hh_lim hψ hlim)

/-- **Theorem 1.1 `(v) ⇒ (ii)` (pseudohyperbolic disks)**: if there exists `ρ₀ ∈ Ioo (0 : ℝ) 1`
with `bergmanDiskAvgFun ρ₀ φ a → 0` as `|a| → 1^-`, then `bergmanDiskAvgFun ρ φ a → 0` as
`|a| → 1^-` for every `ρ ∈ Ioo (0 : ℝ) 1`. -/
theorem tendsto_bergmanDiskAvgFun_zero_of_exists_single_radius
    {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hex : ∃ ρ₀ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ₀ φ a)
        diskUnitBoundaryFilter (𝓝 0))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ φ a)
      diskUnitBoundaryFilter (𝓝 0) := by
  obtain ⟨ρ₀, hρ₀, hsingle⟩ := hex
  by_contra hnot; rw [tendsto_diskUnitBoundaryFilter_iff] at hnot; push Not at hnot
  obtain ⟨ε₀, hε₀, hseq⟩ := hnot
  choose a ha_gt ha_ge using fun n : ℕ ↦ hseq (max ρ (1 - 1 / ((n : ℝ) + 2)))
    ⟨lt_of_lt_of_le hρ.1 (le_max_left _ _), max_lt hρ.2 (sub_lt_self 1 (by positivity))⟩
  let h : ℕ → ℝ := fun n ↦ 1 - ‖(a n : ℂ)‖
  let ζ : ℕ → ℂ := fun n ↦ (a n : ℂ) / (‖(a n : ℂ)‖ : ℂ)
  have hh0 : ∀ n, 0 < h n := fun n ↦ sub_pos.mpr (mem_ball_zero_iff.mp (a n).2)
  have ha_norm_pos : ∀ n, 0 < ‖(a n : ℂ)‖ := fun n ↦
    hρ.1.trans ((le_max_left _ _).trans_lt (ha_gt n))
  have hζ : ∀ n, ‖ζ n‖ = 1 := fun n ↦ by
    dsimp only [ζ]; rw [norm_div, Complex.norm_of_nonneg (ha_norm_pos n).le,
      div_self (ha_norm_pos n).ne']
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hh0 n).le) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    have h1 := lt_of_le_of_lt (le_max_right ρ _) (ha_gt n)
    dsimp [h]; push_cast; linarith [show (1 : ℝ) / ((n : ℝ) + 1 + 1) = 1 / ((n : ℝ) + 2) by ring]
  have hcoord_eq : ∀ n, singleBlowupCoord (ζ n) (h n) (0, 1) = (a n : ℂ) := fun n ↦ by
    dsimp only [singleBlowupCoord, ζ, h]
    rw [show 1 - (1 - ‖(a n : ℂ)‖) * 1 = ‖(a n : ℂ)‖ by ring, mul_zero, Complex.ofReal_zero,
      zero_mul, add_zero, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ha_norm_pos n).ne')]
  have hF_zero := singleBlowup_weakStarTendsto_zero hρ₀ hsingle hζ hh0 hh_lim
  let Fn : ℕ → Lp ℂ ∞ upperHalfPlaneMeasure :=
    fun n ↦ singleBlowupLp φ (ζ n) (h n) (hh0 n) (hζ n)
  let Ω : ℕ → Set (ℝ × ℝ) := fun n ↦ singlePreimageDisk (ζ n) (h n) 0 1 ρ
  let cρ : ℝ := (1 + ρ ^ 2) / (1 - ρ ^ 2)
  let dρ : ℝ := 2 * ρ / (1 - ρ ^ 2)
  let Ω₀ : Set (ℝ × ℝ) := upperHalfPlaneDisk 0 (cρ * 1) (dρ * 1)
  have hdρ_pos : 0 < dρ := div_pos (by linarith [hρ.1]) (by nlinarith [hρ.1, hρ.2])
  have hΩ_area := tendsto_upperHalfPlaneMeasure_real_singlePreimageDisk
    (X := 0) (Y := 1) hρ zero_lt_one hζ hh0 hh_lim
  have hdiff_lim := tendsto_setIntegral_singlePreimageDisk_sub
    (X := 0) (Y := 1) φ hρ zero_lt_one hζ hh0 hh_lim
  have hΩ₀_lim : Tendsto
      (fun n ↦ ∫ p in Ω₀, (Fn n : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure) atTop (𝓝 0) := by
    have h0 : ∫ p in Ω₀, ((0 : Lp ℂ ∞ upperHalfPlaneMeasure) : ℝ × ℝ → ℂ) p
        ∂upperHalfPlaneMeasure = 0 :=
      setIntegral_eq_zero_of_ae_eq_zero
        ((Lp.coeFn_zero ℂ ∞ upperHalfPlaneMeasure).mono fun _ hp _ ↦ hp)
    exact h0 ▸ tendsto_limitDisk_of_weakStarTendsto hF_zero hρ zero_lt_one (X := 0)
  have hΩn_lim : Tendsto
      (fun n ↦ ∫ p in Ω n, (Fn n : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure) atTop (𝓝 0) := by
    have hadd := hdiff_lim.add hΩ₀_lim; rw [add_zero] at hadd
    exact hadd.congr fun n ↦ sub_add_cancel _ _
  have havg_lim : Tendsto (fun n ↦ bergmanDiskAvgFun ρ φ (a n)) atTop (𝓝 0) := by
    have hprod := ((Complex.continuous_ofReal.tendsto _).comp
      (hΩ_area.inv₀ (mul_pos Real.pi_pos (sq_pos_of_pos (mul_pos hdρ_pos zero_lt_one))).ne')).mul
      hΩn_lim
    rw [mul_zero] at hprod; refine hprod.congr' ?_
    filter_upwards [(tendsto_order.mp hΩ_area).1 0
      (mul_pos Real.pi_pos (sq_pos_of_pos (mul_pos hdρ_pos zero_lt_one)))] with n harea_pos
    dsimp only [Function.comp_def, Ω]
    rw [setIntegral_singleBlowupLp_eq_area_mul_avg φ (hζ n) (hh0 n) hρ
      (by rw [hcoord_eq]; exact (a n).2) harea_pos, hcoord_eq, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ harea_pos.ne', Complex.ofReal_one, one_mul]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp havg_lim) ε₀ hε₀
  have hN0 := hN N le_rfl; rw [dist_zero_right] at hN0
  have hge := ha_ge N; rw [dist_zero_right] at hge; linarith

/-- **Theorem 1.1 `(v) ⇒ (ii)` (Bergman metric disks)**: if there exists `r₀ > 0` with
`bergmanMetricAvgFun r₀ φ a → 0` as `|a| → 1^-`, then `bergmanMetricAvgFun r φ a → 0` as
`|a| → 1^-` for every `r > 0`. -/
theorem tendsto_bergmanMetricAvgFun_zero_of_exists_single_radius
    {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hex : ∃ r₀ : ℝ, 0 < r₀ ∧
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r₀ φ a)
        diskUnitBoundaryFilter (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
      diskUnitBoundaryFilter (𝓝 0) := by
  have tanh_mem_Ioo : ∀ {s : ℝ}, 0 < s → Real.tanh s ∈ Ioo (0 : ℝ) 1 := fun {s} hs ↦ by
    refine ⟨?_, Real.tanh_lt_one s⟩
    have hexp := Real.exp_lt_exp.mpr (neg_lt_self hs)
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]; exact div_pos (by linarith) (Real.cosh_pos s)
  obtain ⟨r₀, hr₀, hmetric⟩ := hex
  have hex_pseudo : ∃ ρ₀ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ₀ φ a)
        diskUnitBoundaryFilter (𝓝 0) :=
    ⟨Real.tanh r₀, tanh_mem_Ioo hr₀,
      hmetric.congr fun a ↦ bergmanMetricAvgFun_eq_bergmanDiskAvgFun r₀ φ a.2⟩
  exact (tendsto_bergmanDiskAvgFun_zero_of_exists_single_radius hex_pseudo
    (tanh_mem_Ioo hr)).congr fun a ↦ (bergmanMetricAvgFun_eq_bergmanDiskAvgFun r φ a.2).symm

end SingleRadiusMain

end Papers.arxiv_2609_24614

end
