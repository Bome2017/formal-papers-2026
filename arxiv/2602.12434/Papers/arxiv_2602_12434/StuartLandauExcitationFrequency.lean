module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Ahmed, Maria Cameron, Antonio
   Palacios, Hengyuan Qi, Samir Sahoo, "Effects of Heterogeneity in Two-Cell Feedforward
   Networks", arXiv:2602.12434 (v1), https://arxiv.org/abs/2602.12434. Original paper copyright
   (c) 2026 Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12434.StuartLandauFrequencyBifurcations
public import Papers.arxiv_2602_12434.StuartLandauCubic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Two-Cell Stuart-Landau Network with Excitation and Frequency Inhomogeneities

Formalization of Section 4.2, Proposition 2(1)--(3), and global asymptotic stability for
`μ + ε ≤ 0` of Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, and Samir Sahoo,
*Effects of Heterogeneity in Two-Cell Feedforward Networks* (`arXiv:2602.12434v1`, 2026-02-12)
under standard Lean axioms. Section 4.2.2 `μ`-paths and `ε`-paths continue in
`Papers.arxiv_2602_12434.StuartLandauExcitationPaths`.

## Main sections

* **Section 1 (`ExcitFreqPos`)**: Full vector field, co-rotating frame, and `μ + ε > 0` reduction
  (Proposition 2(1)).
* **Section 2 (`ExcitFreqNeg`)**: Case `μ + ε < 0` reduction, unique equilibrium, semi-axes, local
  and global asymptotic stability, and zero-detuning blow-up (Proposition 2(2)).
* **Section 3 (`ExcitFreqZero`)**: Case `μ + ε = 0` reduction, unique equilibrium, semi-axis
  switching, local and global asymptotic stability, and zero-detuning scaling (Proposition 2(3)).

## Source correspondence & errata

- `main.tex`: Section 4.2 (`\label{sec:system3}`, lines 686--830,
  `\eqref{eq:system3}`--`\eqref{eq:sys3_det_zero}`, Proposition 2 `\label{prop2}`). Section 4.2.2
  (`\label{sec:system3_paths}`, Figures 8--9) continues in
  `Papers.arxiv_2602_12434.StuartLandauExcitationPaths`.
- Note on `main.tex:796`: the minor semiaxis `(1 + |v|^2)^{-1} |v|^{-1}` of `\eqref{eq:v2_minus}`
  lies in the `μ̃`-direction (`r_μ̃ < r_σ̃` in `stuartLandauExcitNeg_unique_eq`).
- Note on `main.tex:828`: Proposition 2(3) states uniqueness "at any `μ̃` and `σ̃`", whereas
  `(μ̃, σ̃) = (0, 0)` has no equilibrium (`not_exists_eq_stuartLandauExcitZero_zero_zero`; under
  the standing hypotheses `μ > 0, lam > 0`, `μ̃ = μ / lam > 0`).
-/

@[expose] public section

open Filter Matrix Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### Shared Scaling, Planar Damping, and Global Stability Helpers -/

private lemma scale_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → E} {d : ℝ} (hd : 0 < d) (hgh : ∀ x, h x = d • g x) {y : ℝ → E} {S T : Set ℝ}
    (hmaps : MapsTo (fun r ↦ r / d) S T) (hy : ∀ t ∈ T, HasDerivWithinAt y (h (y t)) T t)
    {s : ℝ} (hs : s ∈ S) : HasDerivWithinAt (fun r ↦ y (r / d)) (g (y (s / d))) S s := by
  refine ((hy _ (hmaps hs)).scomp s (by simpa using (hasDerivWithinAt_id s S).div_const d)
    hmaps).congr_deriv ?_
  dsimp only; rw [hgh _, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]

private lemma scale_global_attr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → E} {d : ℝ} (hd : 0 < d) (hgh : ∀ x, h x = d • g x) {x₀ : E} {y : ℝ → E}
    (hy : IsGlobalForwardODESol h univ (y 0) y)
    (hattr : ∀ z : ℝ → E, IsGlobalForwardODESol g univ (z 0) z → z 0 = y 0 →
      Tendsto z atTop (𝓝 x₀)) : Tendsto y atTop (𝓝 x₀) := by
  let z : ℝ → E := fun s ↦ y (s / d)
  have hz : IsGlobalForwardODESol g univ (z 0) z := ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦
    scale_hasDerivWithinAt hd hgh (fun _ hr ↦ div_nonneg hr hd.le)
      (fun _ hr ↦ hy.hasDerivWithinAt hr) hs⟩
  exact ((hattr z hz (by simp [z])).comp (tendsto_id.const_mul_atTop hd)).congr
    fun t ↦ by simp [z, mul_div_cancel_left₀ t hd.ne']

private lemma isLyapunovStable_pos_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (f : E → E) (x₀ : E) :
    IsLyapunovStable (fun x ↦ c • f x) x₀ ↔ IsLyapunovStable f x₀ := by
  have hfwd : ∀ (d : ℝ), 0 < d → ∀ g h : E → E, (∀ x, h x = d • g x) →
      IsLyapunovStable g x₀ → IsLyapunovStable h x₀ := fun d hd g h hgh ⟨hg0, hstab⟩ ↦ by
    refine ⟨by simp [hgh, hg0], fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδs⟩ := hstab ε hε
    refine ⟨δ, hδ, fun T hT y hy h0 t ht ↦ ?_⟩
    let z : ℝ → E := fun s ↦ y (s / d)
    have hmaps : MapsTo (fun r : ℝ ↦ r / d) (Icc 0 (d * T)) (Icc 0 T) :=
      fun r hr ↦ ⟨div_nonneg hr.1 hd.le, (div_le_iff₀' hd).mpr hr.2⟩
    have hz : IsLocalForwardODESol g univ (z 0) (d * T) z := ⟨mul_nonneg hd.le hT, rfl,
      fun _ _ ↦ mem_univ _, fun s hs ↦
        scale_hasDerivWithinAt hd hgh hmaps (fun _ hr ↦ hy.hasDerivWithinAt hr) hs⟩
    simpa [z, mul_div_cancel_left₀ t hd.ne'] using hδs (d * T) (mul_nonneg hd.le hT) z hz
      (by simpa [z] using h0) (d * t)
      ⟨mul_nonneg hd.le ht.1, mul_le_mul_of_nonneg_left ht.2 hd.le⟩
  exact ⟨hfwd c⁻¹ (inv_pos.mpr hc) _ f (fun x ↦ by rw [inv_smul_smul₀ hc.ne']),
    hfwd c hc f _ (fun _ ↦ rfl)⟩

private lemma isLocallyAsymptoticallyStable_pos_smul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (f : E → E) (x₀ : E) :
    IsLocallyAsymptoticallyStable (fun x ↦ c • f x) x₀ ↔ IsLocallyAsymptoticallyStable f x₀ := by
  have hfwd : ∀ (d : ℝ), 0 < d → ∀ g h : E → E, (∀ x, h x = d • g x) →
      IsLocallyAsymptoticallyStable g x₀ → IsLocallyAsymptoticallyStable h x₀ :=
    fun d hd g h hgh ⟨hg_stab, δ, hδ, hattr⟩ ↦
      ⟨by rw [show h = fun x ↦ d • g x from funext hgh]
          exact (isLyapunovStable_pos_smul_iff hd g x₀).mpr hg_stab,
        δ, hδ, fun y hy h0 ↦ scale_global_attr hd hgh hy fun z hz hz0 ↦ hattr z hz (by rwa [hz0])⟩
  exact ⟨hfwd c⁻¹ (inv_pos.mpr hc) _ f (fun x ↦ by rw [inv_smul_smul₀ hc.ne']),
    hfwd c hc f _ (fun _ ↦ rfl)⟩

private noncomputable def excitScaleCLE {s : ℝ} (hs : 0 < s) : ℂ ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    { toFun := fun w ↦ (s⁻¹ * w.re, s⁻¹ * w.im), map_add' := fun _ _ ↦ by ext <;> simp <;> ring,
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring, cont := by fun_prop }
    { toFun := fun p ↦ (s : ℂ) * Complex.equivRealProdCLM.symm p,
      map_add' := fun _ _ ↦ by simp [mul_add],
      map_smul' := fun _ _ ↦ by simp [Complex.real_smul]; ring, cont := by fun_prop }
    (fun _ ↦ by apply Complex.ext <;> simp [hs.ne']) (fun _ ↦ by ext <;> simp [hs.ne'])

private lemma hasDerivAt_complex_rescaled_iff {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (F FC : ℂ → ℂ)
    (hscale : ∀ w : ℂ, F ((s : ℂ) * w) = ((s * c : ℝ) : ℂ) * FC w) {v : ℝ → ℂ} {t : ℝ} :
    HasDerivAt (fun r : ℝ ↦ (s : ℂ) * v (c * r)) (F ((s : ℂ) * v (c * t))) t ↔
      HasDerivAt v (FC (v (c * t))) (c * t) := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [hscale (v (c * t))]; constructor
  · intro h
    have hcomp := (h.scomp_of_eq (c * t) (by simpa using (hasDerivAt_id (c * t)).div_const c)
      (mul_div_cancel_left₀ t hc.ne').symm).const_mul ((s : ℂ)⁻¹)
    rw [show (fun τ ↦ (s : ℂ)⁻¹ * (((fun r ↦ (s : ℂ) * v (c * r)) ∘ (· / c)) τ)) = v by
      ext τ; simp only [Function.comp_def, mul_div_cancel₀ _ hc.ne']; field_simp [hs_ne]] at hcomp
    refine hcomp.congr_deriv ?_
    change (s : ℂ)⁻¹ * (c⁻¹ • (((s * c : ℝ) : ℂ) * FC (v (c * t)))) = _
    rw [Complex.real_smul, ← mul_assoc, ← mul_assoc, Complex.ofReal_inv, Complex.ofReal_mul]
    field_simp [hs_ne, Complex.ofReal_ne_zero.mpr hc.ne']
  · intro hv
    refine ((hv.const_mul (s : ℂ)).scomp t
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul c)).congr_deriv ?_
    change c • ((s : ℂ) * FC (v (c * t))) = ((s * c : ℝ) : ℂ) * FC (v (c * t))
    simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_comm c s]

private lemma coRot_conj_smul_eq {s d : ℝ} (hs : 0 < s) (F_co FC : ℂ → ℂ) (F : ℝ × ℝ → ℝ × ℝ)
    (hFC : ∀ v, Complex.equivRealProdCLM (FC v) = F (Complex.equivRealProdCLM v))
    (hscale : ∀ v, F_co ((s : ℂ) * v) = ((s * d : ℝ) : ℂ) * FC v) :
    (fun p : ℝ × ℝ ↦ excitScaleCLE hs (F_co ((excitScaleCLE hs).symm p))) =
      fun p : ℝ × ℝ ↦ d • F p := by
  ext p
  · have hre := congrArg Prod.fst (hFC (Complex.equivRealProdCLM.symm p))
    simp only [Complex.equivRealProdCLM_apply, ContinuousLinearEquiv.apply_symm_apply] at hre
    change s⁻¹ * (F_co ((s : ℂ) * Complex.equivRealProdCLM.symm p)).re = d * (F p).1
    rw [hscale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
    field_simp [hs.ne']
  · have him := congrArg Prod.snd (hFC (Complex.equivRealProdCLM.symm p))
    simp only [Complex.equivRealProdCLM_apply, ContinuousLinearEquiv.apply_symm_apply] at him
    change s⁻¹ * (F_co ((s : ℂ) * Complex.equivRealProdCLM.symm p)).im = d * (F p).2
    rw [hscale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him]
    field_simp [hs.ne']

private lemma coRot_isLocallyAsymptoticallyStable_iff {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (F_co FC : ℂ → ℂ) (F : ℝ × ℝ → ℝ × ℝ)
    (hFC : ∀ v, Complex.equivRealProdCLM (FC v) = F (Complex.equivRealProdCLM v))
    (hscale : ∀ v, F_co ((s : ℂ) * v) = ((s * d : ℝ) : ℂ) * FC v) (v : ℂ) :
    IsLocallyAsymptoticallyStable F_co ((s : ℂ) * v) ↔
      IsLocallyAsymptoticallyStable F (v.re, v.im) := by
  have h1 := isLocallyAsymptoticallyStable_conj_iff (excitScaleCLE hs) F_co ((s : ℂ) * v)
  have hm : excitScaleCLE hs ((s : ℂ) * v) = (v.re, v.im) := by
    change (s⁻¹ * ((s : ℂ) * v).re, s⁻¹ * ((s : ℂ) * v).im) = _; ext <;> simp [hs.ne']
  rw [coRot_conj_smul_eq hs F_co FC F hFC hscale, hm] at h1
  rw [← h1, isLocallyAsymptoticallyStable_pos_smul_iff hd]

private lemma coRot_isGloballyAsymptoticallyStableIn_unique {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (F_co FC : ℂ → ℂ) (F : ℝ × ℝ → ℝ × ℝ)
    (hFC : ∀ v, Complex.equivRealProdCLM (FC v) = F (Complex.equivRealProdCLM v))
    (hscale : ∀ v, F_co ((s : ℂ) * v) = ((s * d : ℝ) : ℂ) * FC v)
    (huniq : ∃! p₀ : ℝ × ℝ, F p₀ = 0)
    (hgas : ∀ p₀ : ℝ × ℝ, F p₀ = 0 → IsGloballyAsymptoticallyStableIn F univ p₀) :
    ∃! u_eq : ℂ, IsGloballyAsymptoticallyStableIn F_co univ u_eq := by
  obtain ⟨p₀, hp₀, hp₀_uniq⟩ := huniq
  have hconj := coRot_conj_smul_eq hs F_co FC F hFC hscale
  let v₀ : ℂ := ⟨p₀.1, p₀.2⟩
  have hsmul : IsGloballyAsymptoticallyStableIn (fun x ↦ d • F x) univ p₀ :=
    ⟨mem_univ _, (isLyapunovStable_pos_smul_iff hd F p₀).mpr (hgas p₀ hp₀).2.1,
      fun _ hy _ ↦ scale_global_attr hd (fun _ ↦ rfl) hy fun z hz _ ↦
        (hgas p₀ hp₀).2.2 z hz (mem_univ _)⟩
  have hconj_eq : F_co = fun y ↦ (excitScaleCLE hs).symm (d • F (excitScaleCLE hs y)) := by
    ext u; simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      congrArg (excitScaleCLE hs).symm (congrFun hconj (excitScaleCLE hs u))
  have hgas_co : IsGloballyAsymptoticallyStableIn F_co univ ((s : ℂ) * v₀) := by
    have hp0 : (s : ℂ) * v₀ = (excitScaleCLE hs).symm p₀ := rfl
    refine ⟨mem_univ _, by rw [hconj_eq, hp0]; exact
        (isLyapunovStable_conj_iff (excitScaleCLE hs).symm (fun x ↦ d • F x) p₀).mpr hsmul.2.1,
      fun y hy _ ↦ ?_⟩
    let x : ℝ → ℝ × ℝ := fun t ↦ excitScaleCLE hs (y t)
    have hx : IsGlobalForwardODESol (fun x ↦ d • F x) univ (x 0) x := ⟨rfl, fun _ _ ↦ mem_univ _,
      fun t ht ↦ by
        have hfun := congrFun hconj (x t)
        simp only [x, ContinuousLinearEquiv.symm_apply_apply] at hfun
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, hfun] using
          (excitScaleCLE hs).hasFDerivAt.comp_hasDerivWithinAt t (hy.hasDerivWithinAt ht)⟩
    rw [hp0]; simpa only [Function.comp_def, x, ContinuousLinearEquiv.symm_apply_apply] using
      ((excitScaleCLE hs).symm.continuous.tendsto p₀).comp (hsmul.2.2 x hx (mem_univ _))
  refine ⟨(s : ℂ) * v₀, hgas_co, fun u hu ↦ ?_⟩
  have hu_conj := congrArg (excitScaleCLE hs) hu.2.1.apply_eq_zero; rw [map_zero] at hu_conj
  have hu_smul : d • F (excitScaleCLE hs u) = 0 := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply, hu_conj] using
      (congrFun hconj (excitScaleCLE hs u)).symm
  have hinj := congrArg (excitScaleCLE hs).symm
    (hp₀_uniq _ ((smul_eq_zero_iff_right hd.ne').mp hu_smul))
  rw [ContinuousLinearEquiv.symm_apply_apply] at hinj; rw [hinj]; rfl

private def excitDampedPlanarField (c muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-muTilde * (c + (p.1 ^ 2 + p.2 ^ 2)) * p.1 - sigmaTilde * p.2 - 1,
   -muTilde * (c + (p.1 ^ 2 + p.2 ^ 2)) * p.2 + sigmaTilde * p.1)

private lemma excitDamped_conj_equivRealProd (c muTilde sigmaTilde : ℝ) (v : ℂ) :
    Complex.equivRealProdCLM (-(muTilde : ℂ) * ((c : ℂ) + ((‖v‖ ^ 2 : ℝ) : ℂ)) * v +
        Complex.I * (sigmaTilde : ℂ) * v - 1) =
      excitDampedPlanarField c muTilde sigmaTilde (Complex.equivRealProdCLM v) := by
  have hnorm : ((‖v‖ ^ 2 : ℝ) : ℂ) = ((v.re ^ 2 + v.im ^ 2 : ℝ) : ℂ) := by
    congr 1; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm]; ext <;> simp only [Complex.equivRealProdCLM_apply, excitDampedPlanarField,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im] <;> ring

private lemma contDiff_excitDampedPlanarField (c muTilde sigmaTilde : ℝ) :
    ContDiff ℝ ⊤ (excitDampedPlanarField c muTilde sigmaTilde) := by
  have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1) := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
  have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
  have hamp := (contDiff_const (c := -muTilde)).mul
    ((contDiff_const (c := c)).add ((h1.pow 2).add (h2.pow 2)))
  exact (((hamp.mul h1).sub (contDiff_const.mul h2)).sub contDiff_const).prodMk
    ((hamp.mul h2).add (contDiff_const.mul h1))

private lemma locallyLipschitzOn_excitDampedPlanarField (c muTilde sigmaTilde : ℝ) :
    LocallyLipschitzOn univ (excitDampedPlanarField c muTilde sigmaTilde) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := ((contDiff_excitDampedPlanarField c muTilde sigmaTilde).of_le
    le_top).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

private lemma existsUnique_globalForwardODESol_excitDamped {c muTilde R : ℝ} (hc : 0 ≤ c)
    (hmu : 0 < muTilde) (hR_inv : 1 / muTilde ≤ R) (hRc : 1 ≤ c ∨ 1 ≤ R) (sigmaTilde : ℝ)
    (p₀ : ℝ × ℝ) :
    ∃ p : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (excitDampedPlanarField c muTilde sigmaTilde) univ p₀ p ∧
      (∀ t ≥ 0, (p t).1 ^ 2 + (p t).2 ^ 2 ≤ max (R ^ 2) (p₀.1 ^ 2 + p₀.2 ^ 2)) ∧
      ∀ q : ℝ → ℝ × ℝ, IsGlobalForwardODESol (excitDampedPlanarField c muTilde sigmaTilde)
        univ p₀ q → EqOn q p (Ici 0) := by
  refine existsUnique_globalForwardODESol_of_planar_dot_nonpos
    (locallyLipschitzOn_excitDampedPlanarField c muTilde sigmaTilde)
    ((div_pos one_pos hmu).le.trans hR_inv) (fun p hp ↦ ?_) p₀
  have hdot : p.1 * (excitDampedPlanarField c muTilde sigmaTilde p).1 +
      p.2 * (excitDampedPlanarField c muTilde sigmaTilde p).2 =
      -muTilde * (c + (p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) - p.1 := by
    simp only [excitDampedPlanarField]; ring
  rw [hdot]; set r2 := p.1 ^ 2 + p.2 ^ 2
  have hr2_pos : 0 < r2 := lt_of_le_of_lt (sq_nonneg R) hp
  have h1_lt : 1 < muTilde ^ 2 * r2 := by
    have hinv : 1 / muTilde ^ 2 ≤ R ^ 2 := by
      simpa only [div_pow, one_pow] using pow_le_pow_left₀ (by positivity) hR_inv 2
    exact (div_lt_iff₀ (sq_pos_of_pos hmu)).mp (hinv.trans_lt hp) |> fun h ↦ by linarith
  have hcr : 1 ≤ c + r2 := hRc.elim (fun _ ↦ by linarith) (fun _ ↦ by nlinarith)
  have hsq : (-p.1) ^ 2 ≤ (muTilde * (c + r2) * r2) ^ 2 := by
    have hp1 : (-p.1) ^ 2 ≤ r2 := by rw [neg_sq]; linarith [sq_nonneg p.2]
    have h1 : r2 ≤ (muTilde * r2) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h1_lt.le hr2_pos.le]
    have h2 : muTilde * r2 ≤ muTilde * (c + r2) * r2 := by
      nlinarith [mul_le_mul_of_nonneg_right hcr (mul_nonneg hmu.le hr2_pos.le)]
    exact hp1.trans (h1.trans (pow_le_pow_left₀ (by positivity) h2 2))
  have hle : -p.1 ≤ muTilde * (c + r2) * r2 := by
    by_contra h; have := not_le.mp h; nlinarith [show 0 ≤ muTilde * (c + r2) * r2 by positivity]
  linarith

private lemma hasFDerivAt_excitDampedPlanarField (c muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (excitDampedPlanarField c muTilde sigmaTilde)
      (prodMatrixCLM (Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then -muTilde * (c + (p.1 ^ 2 + p.2 ^ 2)) - 2 * muTilde * p.1 ^ 2
          else -sigmaTilde - 2 * muTilde * p.2 * p.1)
        else (if j = 0 then sigmaTilde - 2 * muTilde * p.1 * p.2
          else -muTilde * (c + (p.1 ^ 2 + p.2 ^ 2)) - 2 * muTilde * p.2 ^ 2))) p := by
  have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hamp := ((((hf.pow 2).add (hs.pow 2)).const_add c).const_mul (-muTilde))
  refine (((((hamp.mul hf).sub (hs.const_mul sigmaTilde)).sub_const 1).prodMk
    ((hamp.mul hs).add (hf.const_mul sigmaTilde))).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ Prod.ext ?_ ?_)) <;> · simp [prodMatrixCLM_apply]; ring

private lemma excitDampedPlanarField_eq_zero_iff (c muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) :
    excitDampedPlanarField c muTilde sigmaTilde p = 0 ↔
      let x := p.1 ^ 2 + p.2 ^ 2
      x * (muTilde ^ 2 * (c + x) ^ 2 + sigmaTilde ^ 2) = 1 ∧
      p = (-muTilde * (c + x) / (muTilde ^ 2 * (c + x) ^ 2 + sigmaTilde ^ 2),
           -sigmaTilde / (muTilde ^ 2 * (c + x) ^ 2 + sigmaTilde ^ 2)) := by
  rcases p with ⟨vR, vI⟩; dsimp only
  set x := vR ^ 2 + vI ^ 2; set D := muTilde ^ 2 * (c + x) ^ 2 + sigmaTilde ^ 2
  rw [excitDampedPlanarField, Prod.mk_eq_zero]; constructor
  · rintro ⟨h1, h2⟩
    have hD_eq : x * D = 1 := by
      have hs1 := congrArg (· ^ 2) (by linarith : -muTilde * (c + x) * vR - sigmaTilde * vI = 1)
      have hs2 := congrArg (· ^ 2) (by linarith : -muTilde * (c + x) * vI + sigmaTilde * vR = 0)
      dsimp only [D, x] at *; linear_combination hs1 + hs2
    have hD_ne : D ≠ 0 := right_ne_zero_of_mul (by rw [hD_eq]; exact one_ne_zero)
    have hvR : D * vR = -muTilde * (c + x) := by
      dsimp only [D]; linear_combination -muTilde * (c + x) * h1 + sigmaTilde * h2
    have hvI : D * vI = -sigmaTilde := by
      dsimp only [D]; linear_combination -muTilde * (c + x) * h2 - sigmaTilde * h1
    exact ⟨hD_eq, Prod.ext (by rw [← hvR, mul_div_cancel_left₀ _ hD_ne])
      (by rw [← hvI, mul_div_cancel_left₀ _ hD_ne])⟩
  · rintro ⟨hD_eq, hp⟩
    have hD_ne : D ≠ 0 := right_ne_zero_of_mul (by rw [hD_eq]; exact one_ne_zero)
    have hsum_sq : (-muTilde * (c + x) / D) ^ 2 + (-sigmaTilde / D) ^ 2 = x := by
      rw [div_pow, div_pow, ← add_div, show (-muTilde * (c + x)) ^ 2 + (-sigmaTilde) ^ 2 = D by
        dsimp [D]; ring]; field_simp [hD_ne]; dsimp only [D] at hD_eq; linarith [hD_eq]
    rw [congrArg Prod.fst hp, congrArg Prod.snd hp]; dsimp only
    rw [show (-muTilde * (c + x) / D) ^ 2 + (-sigmaTilde / D) ^ 2 = x from hsum_sq]
    constructor <;> · field_simp [hD_ne]; dsimp [D]; ring

private lemma excitDampedEqParam_is_eq_of_ellipse {c muTilde sigmaTilde x : ℝ}
    (hx_eq : x * (muTilde ^ 2 * (c + x) ^ 2 + sigmaTilde ^ 2) = 1) :
    let q : ℝ × ℝ := (-muTilde * (c + x) / (muTilde ^ 2 * (c + x) ^ 2 + sigmaTilde ^ 2),
      -sigmaTilde / (muTilde ^ 2 * (c + x) ^ 2 + sigmaTilde ^ 2))
    excitDampedPlanarField c muTilde sigmaTilde q = 0 ∧ q.1 ^ 2 + q.2 ^ 2 = x := by
  intro q; have hD_ne : muTilde ^ 2 * (c + x) ^ 2 + sigmaTilde ^ 2 ≠ 0 :=
    right_ne_zero_of_mul (by rw [hx_eq]; exact one_ne_zero)
  have hnorm : q.1 ^ 2 + q.2 ^ 2 = x := by
    dsimp [q]; rw [div_pow, div_pow, ← add_div, show (-muTilde * (c + x)) ^ 2 + (-sigmaTilde) ^ 2 =
      muTilde ^ 2 * (c + x) ^ 2 + sigmaTilde ^ 2 by ring]; field_simp [hD_ne]; exact hx_eq.symm
  refine ⟨(excitDampedPlanarField_eq_zero_iff c muTilde sigmaTilde q).mpr ?_, hnorm⟩
  rw [hnorm]; exact ⟨hx_eq, rfl⟩

private lemma excitDamped_existsUnique_eq {c muTilde : ℝ} (hc : 0 ≤ c) (hmu : 0 < muTilde)
    (sigmaTilde : ℝ) : (∃! p : ℝ × ℝ, excitDampedPlanarField c muTilde sigmaTilde p = 0) ∧
    ∀ p : ℝ × ℝ, excitDampedPlanarField c muTilde sigmaTilde p = 0 → 0 < p.1 ^ 2 + p.2 ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ x * (muTilde ^ 2 * (c + x) ^ 2 + sigmaTilde ^ 2)
  have hf_mono : StrictMonoOn f (Ici 0) := fun a ha b _ hab ↦ by
    have ha0 : 0 ≤ a := mem_Ici.mp ha; have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
    have hsq : (c + a) ^ 2 < (c + b) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_pos_of_pos hmu]) ha0).trans_lt
      (mul_lt_mul_of_pos_right hab (by positivity))
  let X : ℝ := max 1 (1 / muTilde ^ 2)
  have hFX : 1 ≤ f X := by
    have h1 : 1 ≤ X := le_max_left _ _
    have hmuX : 1 ≤ muTilde ^ 2 * X := by
      calc (1 : ℝ) = muTilde ^ 2 * (1 / muTilde ^ 2) := by field_simp [hmu.ne']
        _ ≤ muTilde ^ 2 * X := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
    have hcx : X ^ 2 ≤ (c + X) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    dsimp [f]; nlinarith [sq_nonneg sigmaTilde, mul_le_mul_of_nonneg_left hcx (sq_nonneg muTilde)]
  obtain ⟨x₀, ⟨hx₀0, _⟩, hx₀_eq⟩ := intermediate_value_Icc (le_trans zero_le_one (le_max_left _ _))
    (show Continuous f by dsimp [f]; fun_prop).continuousOn ⟨by simp [f], hFX⟩
  refine ⟨⟨_, (excitDampedEqParam_is_eq_of_ellipse hx₀_eq).1, fun q hq ↦ ?_⟩, fun p hp ↦ ?_⟩
  · obtain ⟨hq_eq, hq_param⟩ := (excitDampedPlanarField_eq_zero_iff _ _ _ _).mp hq
    rwa [hf_mono.injOn (mem_Ici.mpr (by positivity)) hx₀0 (hq_eq.trans hx₀_eq.symm)] at hq_param
  · obtain ⟨hp_eq, _⟩ := (excitDampedPlanarField_eq_zero_iff _ _ _ _).mp hp
    by_contra hle; linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle)
      (by positivity : 0 ≤ muTilde ^ 2 * (c + (p.1 ^ 2 + p.2 ^ 2)) ^ 2 + sigmaTilde ^ 2)]

private lemma isGloballyAsymptoticallyStableIn_excitDamped {c muTilde rate : ℝ}
    (hmu : 0 < muTilde) (sigmaTilde : ℝ) {p_eq : ℝ × ℝ}
    (heq : excitDampedPlanarField c muTilde sigmaTilde p_eq = 0)
    (hstab : IsLyapunovStable (excitDampedPlanarField c muTilde sigmaTilde) p_eq) (hrate : 0 < rate)
    (hrate_le : rate / 2 ≤ muTilde * c + muTilde * (p_eq.1 ^ 2 + p_eq.2 ^ 2) / 2) :
    IsGloballyAsymptoticallyStableIn (excitDampedPlanarField c muTilde sigmaTilde) univ p_eq := by
  refine ⟨mem_univ _, hstab, fun x hx _ ↦ ?_⟩
  let f := excitDampedPlanarField c muTilde sigmaTilde
  let V : ℝ → ℝ := fun t ↦ ((x t).1 - p_eq.1) ^ 2 + ((x t).2 - p_eq.2) ^ 2
  let V' : ℝ → ℝ := fun t ↦
    2 * (((x t).1 - p_eq.1) * (f (x t)).1 + ((x t).2 - p_eq.2) * (f (x t)).2)
  have hV_cont : ContinuousOn V (Ici 0) :=
    (((continuous_fst.comp_continuousOn hx.continuousOn).sub continuousOn_const).pow 2).add
      (((continuous_snd.comp_continuousOn hx.continuousOn).sub continuousOn_const).pow 2)
  have hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici t) t := fun t ht ↦ by
    have hd := hx.hasDerivWithinAt_Ici ht
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd).sub_const
      p_eq.1
    have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd).sub_const
      p_eq.2
    refine ((h1.pow 2).add (h2.pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Function.comp_def, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', V']; ring
  have hV_le : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -rate * V t := fun t _ ↦ by
    set p := x t; set rp := p.1 ^ 2 + p.2 ^ 2; set rq := p_eq.1 ^ 2 + p_eq.2 ^ 2
    set d := (p.1 - p_eq.1) ^ 2 + (p.2 - p_eq.2) ^ 2
    have hid : (p.1 - p_eq.1) * ((f p).1 - (f p_eq).1) +
        (p.2 - p_eq.2) * ((f p).2 - (f p_eq).2) =
        -muTilde * c * d - muTilde * ((rp + rq) * d + (rp - rq) ^ 2) / 2 := by
      have hm : (p.1 - p_eq.1) * (rp * p.1 - rq * p_eq.1) +
          (p.2 - p_eq.2) * (rp * p.2 - rq * p_eq.2) = ((rp + rq) * d + (rp - rq) ^ 2) / 2 := by
        dsimp [rp, rq, d]; ring
      simp only [f, excitDampedPlanarField]; linear_combination -muTilde * hm
    rw [show f p_eq = 0 from heq] at hid; simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hid
    have h1 : (muTilde * c + muTilde * rq / 2) * d ≤
        muTilde * c * d + muTilde * ((rp + rq) * d + (rp - rq) ^ 2) / 2 := by
      nlinarith [show 0 ≤ muTilde * rp * d by positivity, show 0 ≤ muTilde * (rp - rq) ^ 2 by
        positivity]
    have h2 := mul_le_mul_of_nonneg_right hrate_le (by positivity : 0 ≤ d)
    dsimp only [V, V']; linarith
  have hexp : Tendsto (fun t : ℝ ↦ V 0 * Real.exp (-rate * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero, neg_mul] using tendsto_const_nhds.mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrate))
  have hnorm_sq : Tendsto (fun t : ℝ ↦ ‖x t - p_eq‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun _ ↦ sq_nonneg _) <| by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hdec := le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le ht
        simp only [sub_zero] at hdec
        have hbn : ‖x t - p_eq‖ ^ 2 ≤ V t := by
          change (max |(x t).1 - p_eq.1| |(x t).2 - p_eq.2|) ^ 2 ≤ _
          rcases max_cases |(x t).1 - p_eq.1| |(x t).2 - p_eq.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
            rw [hm, sq_abs] <;> dsimp [V] <;>
            nlinarith [sq_nonneg ((x t).1 - p_eq.1), sq_nonneg ((x t).2 - p_eq.2)]
        exact hbn.trans hdec
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hnorm_sq

/-! ### 1. Section 4.2 — System, Co-Rotating Frame, and `μ + ε > 0` Reduction (`Prop 2(1)`) -/

section ExcitFreqPos

/-- Full vector field of system `(eq:system3)` with inhomogeneities `ε` and `σ`. -/
noncomputable def stuartLandauExcitFreqFullField (μ ω σ ε lam : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((((μ : ℂ) + Complex.I * (ω : ℂ)) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
   (((μ + ε : ℝ) : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ) - ((‖z.2‖ ^ 2 : ℝ) : ℂ)) * z.2 -
     (lam : ℂ) * z.1)
theorem stuartLandauExcitFreqFullField_def (μ ω σ ε lam : ℝ) (z : ℂ × ℂ) :
    stuartLandauExcitFreqFullField μ ω σ ε lam z =
      ((((μ : ℂ) + Complex.I * (ω : ℂ)) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
       (((μ + ε : ℝ) : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ) - ((‖z.2‖ ^ 2 : ℝ) : ℂ)) * z.2 -
         (lam : ℂ) * z.1) := rfl
@[simp, grind =] theorem stuartLandauExcitFreqFullField_apply (μ ω σ ε lam : ℝ) (z₁ z₂ : ℂ) :
    stuartLandauExcitFreqFullField μ ω σ ε lam (z₁, z₂) =
      ((((μ : ℂ) + Complex.I * (ω : ℂ)) - ((‖z₁‖ ^ 2 : ℝ) : ℂ)) * z₁,
       (((μ + ε : ℝ) : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ) - ((‖z₂‖ ^ 2 : ℝ) : ℂ)) * z₂ -
         (lam : ℂ) * z₁) := rfl

theorem stuartLandauExcitFreqFullField_eq_cubic_zero (μ ω σ ε lam : ℝ) (z : ℂ × ℂ) :
    stuartLandauExcitFreqFullField μ ω σ ε lam z = stuartLandauCubicFullField μ ω σ ε lam 0 z := by
  rcases z with ⟨z₁, z₂⟩
  rw [stuartLandauExcitFreqFullField_apply, stuartLandauCubicFullField_apply]; ext <;> simp; ring

/-- `stuartLandauExcitFreqFullField μ ω σ ε lam` is `C^∞` on `ℂ × ℂ`. -/
theorem contDiff_stuartLandauExcitFreqFullField (μ ω σ ε lam : ℝ) :
    ContDiff ℝ ⊤ (stuartLandauExcitFreqFullField μ ω σ ε lam) := by
  rw [show stuartLandauExcitFreqFullField μ ω σ ε lam = stuartLandauCubicFullField μ ω σ ε lam 0
    from funext (stuartLandauExcitFreqFullField_eq_cubic_zero μ ω σ ε lam)]
  exact contDiff_stuartLandauCubicFullField μ ω σ ε lam 0

/-- Co-rotating complex ODE `\eqref{eq:syste3_u}`: `u ↦ ((μ + ε) + i σ - |u|^2) u - lam √μ`. -/
noncomputable def stuartLandauExcitFreqCoRotField (μ σ ε lam : ℝ) (u : ℂ) : ℂ :=
  (((μ + ε : ℝ) : ℂ) + Complex.I * (σ : ℂ) - ((‖u‖ ^ 2 : ℝ) : ℂ)) * u -
    ((lam * Real.sqrt μ : ℝ) : ℂ)
theorem stuartLandauExcitFreqCoRotField_def (μ σ ε lam : ℝ) (u : ℂ) :
    stuartLandauExcitFreqCoRotField μ σ ε lam u =
      (((μ + ε : ℝ) : ℂ) + Complex.I * (σ : ℂ) - ((‖u‖ ^ 2 : ℝ) : ℂ)) * u -
        ((lam * Real.sqrt μ : ℝ) : ℂ) := rfl
@[simp, grind =] theorem stuartLandauExcitFreqCoRotField_apply (μ σ ε lam : ℝ) (u : ℂ) :
    stuartLandauExcitFreqCoRotField μ σ ε lam u =
      (((μ + ε : ℝ) : ℂ) + Complex.I * (σ : ℂ) - ((‖u‖ ^ 2 : ℝ) : ℂ)) * u -
        ((lam * Real.sqrt μ : ℝ) : ℂ) := rfl

theorem stuartLandauExcitFreqCoRotField_eq_cubic_zero (μ σ ε lam : ℝ) (u : ℂ) :
    stuartLandauExcitFreqCoRotField μ σ ε lam u = stuartLandauCubicCoRotField μ σ ε lam 0 u := by
  rw [stuartLandauExcitFreqCoRotField_apply, stuartLandauCubicCoRotField_apply]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, one_mul]; ring

/-- `stuartLandauExcitFreqCoRotField μ σ ε lam` is `C^∞` on `ℂ`. -/
theorem contDiff_stuartLandauExcitFreqCoRotField (μ σ ε lam : ℝ) :
    ContDiff ℝ ⊤ (stuartLandauExcitFreqCoRotField μ σ ε lam) := by
  have hfun : stuartLandauExcitFreqCoRotField μ σ ε lam = fun u ↦ Complex.equivRealProdCLM.symm
      (stuartLandauCubicCoRotPlanarField μ σ ε lam 0 (Complex.equivRealProdCLM u)) := by
    ext u; rw [← stuartLandauCubicCoRotPlanarField_conj_equivRealProd,
      ContinuousLinearEquiv.symm_apply_apply, stuartLandauExcitFreqCoRotField_eq_cubic_zero]
  rw [hfun]; exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_stuartLandauCubicCoRotPlanarField μ σ ε lam 0).comp
      Complex.equivRealProdCLM.contDiff)

/-- Exact equivalence between the full system (`z₁ = √μ e^{iωt}`, `z₂ = u e^{iωt}`, `μ ≥ 0`)
and `\eqref{eq:syste3_u}`. -/
theorem hasDerivAt_stuartLandauExcitFreq_coRot_iff {μ : ℝ} (hμ : 0 ≤ μ) (ω σ ε lam : ℝ)
    {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ ((Real.sqrt μ : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
         u s * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))))
      (stuartLandauExcitFreqFullField μ ω σ ε lam
        ((Real.sqrt μ : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)),
         u t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))) t ∧
      u' = stuartLandauExcitFreqCoRotField μ σ ε lam (u t) ↔
      HasDerivAt u u' t ∧ u' = stuartLandauExcitFreqCoRotField μ σ ε lam (u t) := by
  rw [stuartLandauExcitFreqFullField_eq_cubic_zero, stuartLandauExcitFreqCoRotField_eq_cubic_zero]
  exact hasDerivAt_stuartLandauCubic_coRot_iff hμ ω σ ε lam 0

/-- **Proposition 2(1) ODE reduction (`μ + ε > 0`)**: rescaling `\eqref{eq:redef_mu_sigma1}`
reduces `\eqref{eq:syste3_u}` to `stuartLandauFreqReducedField`. -/
theorem stuartLandauExcitFreq_pos_reduction_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) (σ : ℝ) {v : ℝ → ℂ} {t : ℝ} :
    let c : ℝ := lam * Real.sqrt (μ / (μ + ε))
    HasDerivAt (fun s : ℝ ↦ (Real.sqrt (μ + ε) : ℂ) * v (c * s))
        (stuartLandauExcitFreqCoRotField μ σ ε lam ((Real.sqrt (μ + ε) : ℂ) * v (c * t))) t ↔
      HasDerivAt v (stuartLandauFreqReducedField
        (((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)) ((σ / lam) * Real.sqrt ((μ + ε) / μ))
        (v (c * t))) (c * t) := by
  intro c
  rw [stuartLandauExcitFreqCoRotField_eq_cubic_zero, ← stuartLandauCubicReducedField_zero_gamma]
  exact hasDerivAt_stuartLandauCubic_reduction_iff hμ hsum hlam σ 0

/-- **Proposition 2(1) stability equivalence (`μ + ε > 0`)**. -/
theorem isLocallyAsymptoticallyStable_stuartLandauExcitFreq_pos_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) (σ : ℝ) (v : ℂ) :
    IsLocallyAsymptoticallyStable (stuartLandauExcitFreqCoRotField μ σ ε lam)
        ((Real.sqrt (μ + ε) : ℂ) * v) ↔
      IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField
        (((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)) ((σ / lam) * Real.sqrt ((μ + ε) / μ)))
        (v.re, v.im) := by
  rw [show stuartLandauExcitFreqCoRotField μ σ ε lam = stuartLandauCubicCoRotField μ σ ε lam 0
      from funext (stuartLandauExcitFreqCoRotField_eq_cubic_zero μ σ ε lam),
    show stuartLandauFreqPlanarField _ _ = stuartLandauCubicPlanarField _ _ 0 from
      (funext (stuartLandauCubicPlanarField_zero_gamma _ _)).symm]
  exact isLocallyAsymptoticallyStable_stuartLandauCubicCoRot_iff hμ hsum hlam σ 0 v

/-- Equilibrium equivalence between `stuartLandauExcitFreqCoRotField` (`μ + ε > 0`) and
`stuartLandauFreqPlanarField μ̃ σ̃`. -/
theorem stuartLandauExcitFreqCoRotField_pos_eq_zero_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) (σ : ℝ) (u : ℂ) :
    stuartLandauExcitFreqCoRotField μ σ ε lam u = 0 ↔
      stuartLandauFreqPlanarField (((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ))
        ((σ / lam) * Real.sqrt ((μ + ε) / μ))
        (u.re / Real.sqrt (μ + ε), u.im / Real.sqrt (μ + ε)) = 0 := by
  let s : ℝ := Real.sqrt (μ + ε); have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum
  let v : ℂ := ((s⁻¹ : ℝ) : ℂ) * u
  have hu_eq : (s : ℂ) * v = u := by
    dsimp [v]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne',
      Complex.ofReal_one, one_mul]
  have hnorm : ‖(s : ℂ) * v‖ ^ 2 = (μ + ε) * ‖v‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, Real.sq_sqrt hsum.le]
  let c : ℝ := lam * Real.sqrt (μ / (μ + ε))
  have hc_pos : 0 < c := mul_pos hlam (Real.sqrt_pos.mpr (div_pos hμ hsum))
  have hrel : stuartLandauExcitFreqCoRotField μ σ ε lam u =
      ((s * c : ℝ) : ℂ) * stuartLandauFreqReducedField
        (((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)) ((σ / lam) * Real.sqrt ((μ + ε) / μ)) v := by
    rw [← hu_eq, stuartLandauExcitFreqCoRotField_apply, stuartLandauFreqReducedField_apply, hnorm]
    dsimp only [c, s]; rw [Real.sqrt_div hμ.le _, Real.sqrt_div hsum.le _]
    have hsq_s : (Real.sqrt (μ + ε) : ℂ) ^ 2 = ((μ + ε : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hsum.le]
    have hsq_mu : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hμ.le]
    have hsC : (Real.sqrt (μ + ε) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hmC : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne'
    have hlC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    push_cast; field_simp [hsC, hmC, hlC]; ring
  rw [hrel, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.mpr (mul_pos hs_pos hc_pos).ne')]
  have hconj := stuartLandauFreqPlanarField_conj_equivRealProd
    (((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)) ((σ / lam) * Real.sqrt ((μ + ε) / μ)) v
  have hv_pair : Complex.equivRealProdCLM v = (u.re / s, u.im / s) := by
    ext <;> simp only [v, Complex.equivRealProdCLM_apply, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, div_eq_inv_mul]
  rw [hv_pair] at hconj
  exact ⟨fun h ↦ by rw [← hconj, h, map_zero],
    fun h ↦ Complex.equivRealProdCLM.injective (by rw [hconj, h, map_zero])⟩

/-- **Proposition 2(1) large-amplitude attractor transfer**: for `μ > 0`, `μ + ε > 0`, `lam > 0`
and `|σ̃| ≤ 1`, there is a unique equilibrium `u` with `μ + ε ≤ ‖u‖^2`, which is locally
asymptotically stable. -/
theorem stuartLandauExcitFreq_pos_unique_large_eq_stable {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) {σ : ℝ}
    (hsigma : |(σ / lam) * Real.sqrt ((μ + ε) / μ)| ≤ 1) :
    (∃! u : ℂ, μ + ε ≤ ‖u‖ ^ 2 ∧ stuartLandauExcitFreqCoRotField μ σ ε lam u = 0) ∧
    ∀ u : ℂ, μ + ε ≤ ‖u‖ ^ 2 → stuartLandauExcitFreqCoRotField μ σ ε lam u = 0 →
      IsLocallyAsymptoticallyStable (stuartLandauExcitFreqCoRotField μ σ ε lam) u := by
  have hmu_pos : 0 < ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ) := by positivity
  obtain ⟨⟨p₀, ⟨hp₀_norm, hp₀_eq⟩, hp₀_uniq⟩, hp_all⟩ :=
    stuartLandauFreq_unique_large_eq_stable hmu_pos hsigma
  let s : ℝ := Real.sqrt (μ + ε); have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum
  have hge_iff : ∀ u : ℂ, μ + ε ≤ ‖u‖ ^ 2 ↔ 1 ≤ (u.re / s) ^ 2 + (u.im / s) ^ 2 := fun u ↦ by
    have hn : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [div_pow, div_pow, ← add_div, hn, Real.sq_sqrt hsum.le, le_div_iff₀ hsum, one_mul]
  refine ⟨⟨(s : ℂ) * ⟨p₀.1, p₀.2⟩, ⟨by rw [hge_iff]; simpa [hs_pos.ne'] using hp₀_norm,
    by rw [stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ]
       simpa [s, hs_pos.ne'] using hp₀_eq⟩, fun u ⟨hu_norm, hu_eq⟩ ↦ ?_⟩, fun u hu_norm hu_eq ↦ ?_⟩
  · have hu_p := hp₀_uniq (u.re / s, u.im / s)
      ⟨(hge_iff u).mp hu_norm, (stuartLandauExcitFreqCoRotField_pos_eq_zero_iff
        hμ hsum hlam σ u).mp hu_eq⟩
    apply Complex.ext <;> [simp [← congrArg Prod.fst hu_p, mul_div_cancel₀ _ hs_pos.ne'];
      simp [← congrArg Prod.snd hu_p, mul_div_cancel₀ _ hs_pos.ne']]
  · have hs_v : ((s : ℂ) * ⟨u.re / s, u.im / s⟩) = u := by
      apply Complex.ext <;> simp [mul_div_cancel₀ _ hs_pos.ne']
    rw [← hs_v, isLocallyAsymptoticallyStable_stuartLandauExcitFreq_pos_iff hμ hsum hlam σ]
    exact (hp_all (u.re / s, u.im / s) ((hge_iff u).mp hu_norm)
      ((stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ u).mp hu_eq)).2.2

/-- **Proposition 2(1) zero-detuning blow-up (`μ + ε > 0`)**: at `σ = 0` (`μ > 0, lam > 0`),
along any branch `s = μ + ε ↦ u s` of `s ≤ ‖u s‖^2` equilibria as `s → 0⁺`, `‖u s‖ / √s` scales
as `μ̃(s)^(-1/3)` and `‖u s‖ → lam^(1/3) * μ^(1/6)`. -/
theorem tendsto_stuartLandauExcitFreq_pos_zero_sigma_blowup {μ lam : ℝ} (hμ : 0 < μ)
    (hlam : 0 < lam) {u : ℝ → ℂ}
    (hu : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s ≤ ‖u s‖ ^ 2 ∧ stuartLandauExcitFreqCoRotField μ 0 (s - μ) lam (u s) = 0) :
    Tendsto (fun s : ℝ ↦ (‖u s‖ / Real.sqrt s) /
        (((s / lam) * Real.sqrt (s / μ)) ^ (-1 / 3 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun s : ℝ ↦ ‖u s‖ / (lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let sOf : ℝ → ℝ := fun m ↦ (m * lam * Real.sqrt μ) ^ (2 / 3 : ℝ)
  let p : ℝ → ℝ × ℝ := fun m ↦
    ((u (sOf m)).re / Real.sqrt (sOf m), (u (sOf m)).im / Real.sqrt (sOf m))
  have hs32 : ∀ {r : ℝ}, 0 < r → r * r ^ (1 / 2 : ℝ) = r ^ (3 / 2 : ℝ) := fun hr ↦ by
    rw [← Real.rpow_one_add' hr.le (by norm_num)]; norm_num
  have hmOf_sOf : ∀ {m : ℝ}, 0 < m → (sOf m / lam) * Real.sqrt (sOf m / μ) = m := fun {m} hm ↦ by
    have hs_pos : 0 < sOf m := Real.rpow_pos_of_pos (by positivity) _
    have hpow : (sOf m) ^ (3 / 2 : ℝ) = m * lam * Real.sqrt μ := by
      dsimp [sOf]; rw [← Real.rpow_mul (by positivity)]; norm_num
    rw [Real.sqrt_div hs_pos.le, Real.sqrt_eq_rpow (sOf m), div_mul_div_comm, hs32 hs_pos, hpow]
    field_simp [hlam.ne', (Real.sqrt_pos.mpr hμ).ne']
  have hsOf_tend : Tendsto sOf (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    have hc : Continuous sOf := ((continuous_id.mul_const lam).mul_const (Real.sqrt μ)).rpow_const
      fun _ ↦ Or.inr (by norm_num)
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [sOf] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with m hm
          exact mem_Ioi.mpr (Real.rpow_pos_of_pos (mul_pos (mul_pos (mem_Ioi.mp hm) hlam)
            (Real.sqrt_pos.mpr hμ)) _))
  have hp_ev : ∀ᶠ m in 𝓝[>] (0 : ℝ),
      1 ≤ (p m).1 ^ 2 + (p m).2 ^ 2 ∧ stuartLandauFreqPlanarField m 0 (p m) = 0 := by
    filter_upwards [self_mem_nhdsWithin, hsOf_tend.eventually hu] with m hm ⟨hnorm, heq⟩
    have hm0 : 0 < m := mem_Ioi.mp hm
    have hs_pos : 0 < sOf m := Real.rpow_pos_of_pos (by positivity) _
    have heq' := (stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ (by linarith) hlam 0
      (u (sOf m))).mp heq
    simp only [add_sub_cancel, zero_div, zero_mul] at heq'; rw [hmOf_sOf hm0] at heq'
    have hnu : (u (sOf m)).re ^ 2 + (u (sOf m)).im ^ 2 = ‖u (sOf m)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    exact ⟨by dsimp [p]; rw [div_pow, div_pow, ← add_div, hnu, Real.sq_sqrt hs_pos.le,
      le_div_iff₀ hs_pos, one_mul]; exact hnorm, heq'⟩
  have hm_tend : Tendsto (fun s : ℝ ↦ (s / lam) * Real.sqrt (s / μ))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using
        ((by fun_prop : Continuous (fun s : ℝ ↦ (s / lam) * Real.sqrt (s / μ))).tendsto
          0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with s hs
          exact mem_Ioi.mpr (mul_pos (div_pos (mem_Ioi.mp hs) hlam)
            (Real.sqrt_pos.mpr (div_pos (mem_Ioi.mp hs) hμ))))
  have hcomp : Tendsto (fun s : ℝ ↦ (‖u s‖ / Real.sqrt s) /
      (((s / lam) * Real.sqrt (s / μ)) ^ (-1 / 3 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine ((tendsto_stuartLandauFreq_zero_sigma_blowup hp_ev).comp hm_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs_mem
    have hs : 0 < s := mem_Ioi.mp hs_mem
    have hs_eq : sOf ((s / lam) * Real.sqrt (s / μ)) = s := by
      have hid : ((s / lam) * Real.sqrt (s / μ)) * lam * Real.sqrt μ = s ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_div hs.le, Real.sqrt_eq_rpow s, ← hs32 hs]
        field_simp [hlam.ne', (Real.sqrt_pos.mpr hμ).ne']
      dsimp [sOf]; rw [hid, ← Real.rpow_mul hs.le]; norm_num
    have hnu : (u s).re ^ 2 + (u s).im ^ 2 = ‖u s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq : (p ((s / lam) * Real.sqrt (s / μ))).1 ^ 2 +
        (p ((s / lam) * Real.sqrt (s / μ))).2 ^ 2 = (‖u s‖ / Real.sqrt s) ^ 2 := by
      dsimp [p]; rw [hs_eq, div_pow, div_pow, ← add_div, hnu, div_pow, Real.sq_sqrt hs.le]
    dsimp only [Function.comp_def]; rw [hsq, Real.sqrt_sq (by positivity)]
  refine ⟨hcomp, hcomp.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs_mem
  have hs : 0 < s := mem_Ioi.mp hs_mem
  have hm_pos : 0 < (s / lam) * Real.sqrt (s / μ) :=
    mul_pos (div_pos hs hlam) (Real.sqrt_pos.mpr (div_pos hs hμ))
  have hm_rpow : (((s / lam) * Real.sqrt (s / μ)) ^ (-1 / 3 : ℝ)) ^ (6 : ℕ) =
      ((s / lam) * Real.sqrt (s / μ)) ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_natCast (((s / lam) * Real.sqrt (s / μ)) ^ (-1 / 3 : ℝ)) 6,
      ← Real.rpow_mul hm_pos.le]; norm_num
  have hlam_rpow : (lam ^ (1 / 3 : ℝ)) ^ (6 : ℕ) = lam ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast (lam ^ (1 / 3 : ℝ)) 6, ← Real.rpow_mul hlam.le]; norm_num
  have hmu_rpow : (μ ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = μ := by
    rw [← Real.rpow_natCast (μ ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hμ.le]; norm_num
  have hden : Real.sqrt s * ((s / lam) * Real.sqrt (s / μ)) ^ (-1 / 3 : ℝ) =
      lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, mul_pow, show (Real.sqrt s) ^ (6 : ℕ) = s ^ 3 by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hs.le],
      hm_rpow, Real.rpow_neg hm_pos.le, Real.rpow_two, mul_pow, div_pow,
      Real.sq_sqrt (div_nonneg hs.le hμ.le), hlam_rpow, hmu_rpow]
    field_simp [hs.ne', hlam.ne', hμ.ne']
  rw [div_div, hden]

end ExcitFreqPos

/-! ### 2. Case `μ + ε < 0` (`Prop 2(2)` & Global Asymptotic Stability) -/

section ExcitFreqNeg

/-- Reduced complex ODE `\eqref{eq:system3_v2}` (`μ + ε < 0`). -/
noncomputable def stuartLandauExcitNegReducedField (muTilde sigmaTilde : ℝ) (v : ℂ) : ℂ :=
  -(muTilde : ℂ) * (1 + ((‖v‖ ^ 2 : ℝ) : ℂ)) * v + Complex.I * (sigmaTilde : ℂ) * v - 1
theorem stuartLandauExcitNegReducedField_def (m s : ℝ) (v : ℂ) :
    stuartLandauExcitNegReducedField m s v =
      -(m : ℂ) * (1 + ((‖v‖ ^ 2 : ℝ) : ℂ)) * v + Complex.I * (s : ℂ) * v - 1 := rfl
@[simp, grind =] theorem stuartLandauExcitNegReducedField_apply (m s : ℝ) (v : ℂ) :
    stuartLandauExcitNegReducedField m s v =
      -(m : ℂ) * (1 + ((‖v‖ ^ 2 : ℝ) : ℂ)) * v + Complex.I * (s : ℂ) * v - 1 := rfl

/-- Reduced planar real ODE vector field `\eqref{eq:vrvi_minus}` for `μ + ε < 0`. -/
def stuartLandauExcitNegPlanarField (muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-muTilde * (1 + (p.1 ^ 2 + p.2 ^ 2)) * p.1 - sigmaTilde * p.2 - 1,
   -muTilde * (1 + (p.1 ^ 2 + p.2 ^ 2)) * p.2 + sigmaTilde * p.1)
theorem stuartLandauExcitNegPlanarField_def (m s : ℝ) (p : ℝ × ℝ) :
    stuartLandauExcitNegPlanarField m s p = (-m * (1 + (p.1 ^ 2 + p.2 ^ 2)) * p.1 - s * p.2 - 1,
      -m * (1 + (p.1 ^ 2 + p.2 ^ 2)) * p.2 + s * p.1) := rfl
@[simp, grind =] theorem stuartLandauExcitNegPlanarField_apply (m s vR vI : ℝ) :
    stuartLandauExcitNegPlanarField m s (vR, vI) = (-m * (1 + (vR ^ 2 + vI ^ 2)) * vR - s * vI - 1,
      -m * (1 + (vR ^ 2 + vI ^ 2)) * vI + s * vR) := rfl

/-- Equilibrium coordinates for `\eqref{eq:vrvi_minus}` as a function of `x = |v|^2`. -/
noncomputable def stuartLandauExcitNegEqParam (muTilde sigmaTilde x : ℝ) : ℝ × ℝ :=
  (-muTilde * (1 + x) / (muTilde ^ 2 * (1 + x) ^ 2 + sigmaTilde ^ 2),
   -sigmaTilde / (muTilde ^ 2 * (1 + x) ^ 2 + sigmaTilde ^ 2))
theorem stuartLandauExcitNegEqParam_def (m s x : ℝ) : stuartLandauExcitNegEqParam m s x =
    (-m * (1 + x) / (m ^ 2 * (1 + x) ^ 2 + s ^ 2), -s / (m ^ 2 * (1 + x) ^ 2 + s ^ 2)) := rfl
@[simp, grind =] theorem stuartLandauExcitNegEqParam_fst (m s x : ℝ) :
    (stuartLandauExcitNegEqParam m s x).1 = -m * (1 + x) / (m ^ 2 * (1 + x) ^ 2 + s ^ 2) := rfl
@[simp, grind =] theorem stuartLandauExcitNegEqParam_snd (m s x : ℝ) :
    (stuartLandauExcitNegEqParam m s x).2 = -s / (m ^ 2 * (1 + x) ^ 2 + s ^ 2) := rfl

/-- Jacobian matrix of `stuartLandauExcitNegPlanarField μ̃ σ̃` at `(vR, vI)`. -/
def stuartLandauExcitNegJacobian (muTilde sigmaTilde vR vI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -muTilde * (1 + (vR ^ 2 + vI ^ 2)) - 2 * muTilde * vR ^ 2
      else -sigmaTilde - 2 * muTilde * vI * vR)
    else (if j = 0 then sigmaTilde - 2 * muTilde * vR * vI
      else -muTilde * (1 + (vR ^ 2 + vI ^ 2)) - 2 * muTilde * vI ^ 2)
theorem stuartLandauExcitNegJacobian_def (m s vR vI : ℝ) :
    stuartLandauExcitNegJacobian m s vR vI = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -m * (1 + (vR ^ 2 + vI ^ 2)) - 2 * m * vR ^ 2
        else -s - 2 * m * vI * vR)
      else (if j = 0 then s - 2 * m * vR * vI
        else -m * (1 + (vR ^ 2 + vI ^ 2)) - 2 * m * vI ^ 2) := rfl
@[simp, grind =] theorem stuartLandauExcitNegJacobian_apply_00 (m s vR vI : ℝ) :
    stuartLandauExcitNegJacobian m s vR vI 0 0 = -m * (1 + (vR ^ 2 + vI ^ 2)) - 2 * m * vR ^ 2 :=
  rfl
@[simp, grind =] theorem stuartLandauExcitNegJacobian_apply_01 (m s vR vI : ℝ) :
    stuartLandauExcitNegJacobian m s vR vI 0 1 = -s - 2 * m * vI * vR := rfl
@[simp, grind =] theorem stuartLandauExcitNegJacobian_apply_10 (m s vR vI : ℝ) :
    stuartLandauExcitNegJacobian m s vR vI 1 0 = s - 2 * m * vR * vI := rfl
@[simp, grind =] theorem stuartLandauExcitNegJacobian_apply_11 (m s vR vI : ℝ) :
    stuartLandauExcitNegJacobian m s vR vI 1 1 = -m * (1 + (vR ^ 2 + vI ^ 2)) - 2 * m * vI ^ 2 :=
  rfl

/-- Determinant `\eqref{eq:sys3_det_minus}`: `det J = μ̃^2 (1 + |v|^2)(1 + 3 |v|^2) + σ̃^2`. -/
@[simp, grind =] theorem stuartLandauExcitNegJacobian_det (muTilde sigmaTilde vR vI : ℝ) :
    (stuartLandauExcitNegJacobian muTilde sigmaTilde vR vI).det =
      muTilde ^ 2 * (1 + (vR ^ 2 + vI ^ 2)) * (1 + 3 * (vR ^ 2 + vI ^ 2)) + sigmaTilde ^ 2 := by
  simp only [Matrix.det_fin_two, stuartLandauExcitNegJacobian_apply_00,
    stuartLandauExcitNegJacobian_apply_01, stuartLandauExcitNegJacobian_apply_10,
    stuartLandauExcitNegJacobian_apply_11]; ring

/-- Trace `\eqref{eq:sys3_det_minus}`: `tr J = -2 μ̃ (1 + 2 |v|^2)`. -/
@[simp, grind =] theorem stuartLandauExcitNegJacobian_trace (muTilde sigmaTilde vR vI : ℝ) :
    (stuartLandauExcitNegJacobian muTilde sigmaTilde vR vI).trace =
      -2 * muTilde * (1 + 2 * (vR ^ 2 + vI ^ 2)) := by
  simp only [Matrix.trace_fin_two, stuartLandauExcitNegJacobian_apply_00,
    stuartLandauExcitNegJacobian_apply_11]; ring

private lemma negPlanar_eq_damped (m s : ℝ) :
    stuartLandauExcitNegPlanarField m s = excitDampedPlanarField 1 m s := by
  ext p <;> simp [stuartLandauExcitNegPlanarField, excitDampedPlanarField]

/-- Identification of `stuartLandauExcitNegReducedField` with `stuartLandauExcitNegPlanarField`.
-/
theorem stuartLandauExcitNegPlanarField_conj_equivRealProd (muTilde sigmaTilde : ℝ) (v : ℂ) :
    Complex.equivRealProdCLM (stuartLandauExcitNegReducedField muTilde sigmaTilde v) =
      stuartLandauExcitNegPlanarField muTilde sigmaTilde (Complex.equivRealProdCLM v) := by
  rw [negPlanar_eq_damped]
  simpa only [stuartLandauExcitNegReducedField_apply, Complex.ofReal_one] using
    excitDamped_conj_equivRealProd 1 muTilde sigmaTilde v

/-- `stuartLandauExcitNegPlanarField muTilde sigmaTilde` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_stuartLandauExcitNegPlanarField (muTilde sigmaTilde : ℝ) :
    ContDiff ℝ ⊤ (stuartLandauExcitNegPlanarField muTilde sigmaTilde) := by
  rw [negPlanar_eq_damped]; exact contDiff_excitDampedPlanarField 1 muTilde sigmaTilde

/-- `stuartLandauExcitNegPlanarField muTilde sigmaTilde` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_stuartLandauExcitNegPlanarField (muTilde sigmaTilde : ℝ) :
    LocallyLipschitzOn univ (stuartLandauExcitNegPlanarField muTilde sigmaTilde) := by
  rw [negPlanar_eq_damped]; exact locallyLipschitzOn_excitDampedPlanarField 1 muTilde sigmaTilde

/-- Global forward ODE existence, uniqueness, and disk trapping (`R = 1 / μ̃`) for `μ + ε < 0`. -/
theorem existsUnique_globalForwardODESol_stuartLandauExcitNegPlanarField {muTilde : ℝ}
    (hmu : 0 < muTilde) (sigmaTilde : ℝ) (p₀ : ℝ × ℝ) :
    let R : ℝ := 1 / muTilde
    ∃ p : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (stuartLandauExcitNegPlanarField muTilde sigmaTilde) univ p₀ p ∧
      (∀ t ≥ 0, (p t).1 ^ 2 + (p t).2 ^ 2 ≤ max (R ^ 2) (p₀.1 ^ 2 + p₀.2 ^ 2)) ∧
      ∀ q : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (stuartLandauExcitNegPlanarField muTilde sigmaTilde) univ p₀ q →
        EqOn q p (Ici 0) := by
  rw [negPlanar_eq_damped]
  exact existsUnique_globalForwardODESol_excitDamped zero_le_one hmu le_rfl (Or.inl le_rfl)
    sigmaTilde p₀

private lemma negCoRotField_rescaled_eq {μ ε lam : ℝ} (hμ : 0 < μ) (hsum : μ + ε < 0)
    (hlam : 0 < lam) (σ : ℝ) (v : ℂ) : let a : ℝ := |μ + ε|
    stuartLandauExcitFreqCoRotField μ σ ε lam ((Real.sqrt a : ℂ) * v) =
      ((Real.sqrt a * (lam * Real.sqrt (μ / a)) : ℝ) : ℂ) * stuartLandauExcitNegReducedField
        ((a / lam) * Real.sqrt (a / μ)) ((σ / lam) * Real.sqrt (a / μ)) v := by
  intro a; have ha : a = -(μ + ε) := abs_of_neg hsum; have ha_pos : 0 < a := abs_pos.mpr hsum.ne
  have hnorm : ‖(Real.sqrt a : ℂ) * v‖ ^ 2 = a * ‖v‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt ha_pos.le]
  rw [stuartLandauExcitFreqCoRotField_apply, stuartLandauExcitNegReducedField_apply, hnorm,
    show μ + ε = -a by linarith, Real.sqrt_div hμ.le _, Real.sqrt_div ha_pos.le _]
  have hsq_a : (Real.sqrt a : ℂ) ^ 2 = (a : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha_pos.le]
  have hsq_mu : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hμ.le]
  have haC : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha_pos).ne'
  have hmC : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne'
  have hlC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  push_cast; field_simp [haC, hmC, hlC]; ring

/-- **Proposition 2(2) ODE reduction (`μ + ε < 0`)**. -/
theorem hasDerivAt_stuartLandauExcitFreq_neg_reduction_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : μ + ε < 0) (hlam : 0 < lam) (σ : ℝ) {v : ℝ → ℂ} {t : ℝ} :
    let a : ℝ := |μ + ε|; let c : ℝ := lam * Real.sqrt (μ / a)
    HasDerivAt (fun s : ℝ ↦ (Real.sqrt a : ℂ) * v (c * s))
        (stuartLandauExcitFreqCoRotField μ σ ε lam ((Real.sqrt a : ℂ) * v (c * t))) t ↔
      HasDerivAt v (stuartLandauExcitNegReducedField ((a / lam) * Real.sqrt (a / μ))
        ((σ / lam) * Real.sqrt (a / μ)) (v (c * t))) (c * t) := by
  intro a c; have ha_pos : 0 < a := abs_pos.mpr hsum.ne
  exact hasDerivAt_complex_rescaled_iff (Real.sqrt_pos.mpr ha_pos)
    (mul_pos hlam (Real.sqrt_pos.mpr (div_pos hμ ha_pos))) _ _
    (negCoRotField_rescaled_eq hμ hsum hlam σ)

/-- **Proposition 2(2) stability equivalence (`μ + ε < 0`)**. -/
theorem isLocallyAsymptoticallyStable_stuartLandauExcitFreq_neg_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : μ + ε < 0) (hlam : 0 < lam) (σ : ℝ) (v : ℂ) : let a : ℝ := |μ + ε|
    IsLocallyAsymptoticallyStable (stuartLandauExcitFreqCoRotField μ σ ε lam)
        ((Real.sqrt a : ℂ) * v) ↔
      IsLocallyAsymptoticallyStable (stuartLandauExcitNegPlanarField
        ((a / lam) * Real.sqrt (a / μ)) ((σ / lam) * Real.sqrt (a / μ))) (v.re, v.im) := by
  intro a; have ha_pos : 0 < a := abs_pos.mpr hsum.ne
  exact coRot_isLocallyAsymptoticallyStable_iff (Real.sqrt_pos.mpr ha_pos)
    (mul_pos hlam (Real.sqrt_pos.mpr (div_pos hμ ha_pos))) _ _ _
    (stuartLandauExcitNegPlanarField_conj_equivRealProd _ _)
    (negCoRotField_rescaled_eq hμ hsum hlam σ) v

/-- Equilibrium characterization for `stuartLandauExcitNegPlanarField` via `\eqref{eq:v2_minus}`. -/
theorem stuartLandauExcitNegPlanarField_eq_zero_iff (muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) :
    stuartLandauExcitNegPlanarField muTilde sigmaTilde p = 0 ↔
      let x := p.1 ^ 2 + p.2 ^ 2
      x * (muTilde ^ 2 * (1 + x) ^ 2 + sigmaTilde ^ 2) = 1 ∧
      p = stuartLandauExcitNegEqParam muTilde sigmaTilde x := by
  rw [negPlanar_eq_damped]; exact excitDampedPlanarField_eq_zero_iff 1 muTilde sigmaTilde p

/-- Inverse correspondence from positive roots of `\eqref{eq:v2_minus}` to equilibria. -/
theorem stuartLandauExcitNegEqParam_is_eq_of_ellipse {muTilde sigmaTilde x : ℝ}
    (hx_eq : x * (muTilde ^ 2 * (1 + x) ^ 2 + sigmaTilde ^ 2) = 1) :
    stuartLandauExcitNegPlanarField muTilde sigmaTilde
        (stuartLandauExcitNegEqParam muTilde sigmaTilde x) = 0 ∧
      (stuartLandauExcitNegEqParam muTilde sigmaTilde x).1 ^ 2 +
        (stuartLandauExcitNegEqParam muTilde sigmaTilde x).2 ^ 2 = x := by
  rw [negPlanar_eq_damped]; exact excitDampedEqParam_is_eq_of_ellipse hx_eq

/-- **Proposition 2(2) unique equilibrium and semi-axes**: `r_μ̃ < r_σ̃` (fixing `main.tex:796`).
-/
theorem stuartLandauExcitNeg_unique_eq {muTilde : ℝ} (hmu : 0 < muTilde) (sigmaTilde : ℝ) :
    (∃! p : ℝ × ℝ, stuartLandauExcitNegPlanarField muTilde sigmaTilde p = 0) ∧
    ∀ p : ℝ × ℝ, stuartLandauExcitNegPlanarField muTilde sigmaTilde p = 0 →
      let x := p.1 ^ 2 + p.2 ^ 2; 0 < x ∧ 1 / ((1 + x) * Real.sqrt x) < 1 / Real.sqrt x := by
  obtain ⟨huniq, hpos⟩ := excitDamped_existsUnique_eq zero_le_one hmu sigmaTilde
  rw [← negPlanar_eq_damped] at huniq hpos; refine ⟨huniq, fun p hp ↦ ?_⟩
  have hs_pos : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.mpr (hpos p hp)
  exact ⟨hpos p hp, one_div_lt_one_div_of_lt hs_pos
    ((lt_mul_iff_one_lt_left hs_pos).mpr (by linarith [hpos p hp]))⟩

/-- Exact Fréchet derivative of `stuartLandauExcitNegPlanarField muTilde sigmaTilde`. -/
theorem hasFDerivAt_stuartLandauExcitNegPlanarField (muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (stuartLandauExcitNegPlanarField muTilde sigmaTilde)
      (prodMatrixCLM (stuartLandauExcitNegJacobian muTilde sigmaTilde p.1 p.2)) p := by
  rw [negPlanar_eq_damped, stuartLandauExcitNegJacobian_def]
  exact hasFDerivAt_excitDampedPlanarField 1 muTilde sigmaTilde p

/-- For `0 < μ̃` and `σ̃ : ℝ`, the unique equilibrium satisfies `det J > 0`, `tr J < 0`, and local
asymptotic stability. -/
theorem isLocallyAsymptoticallyStable_stuartLandauExcitNeg_unique {muTilde : ℝ} (hmu : 0 < muTilde)
    (sigmaTilde : ℝ) : ∀ p : ℝ × ℝ, stuartLandauExcitNegPlanarField muTilde sigmaTilde p = 0 →
      0 < (stuartLandauExcitNegJacobian muTilde sigmaTilde p.1 p.2).det ∧
      (stuartLandauExcitNegJacobian muTilde sigmaTilde p.1 p.2).trace < 0 ∧
      IsLocallyAsymptoticallyStable (stuartLandauExcitNegPlanarField muTilde sigmaTilde) p := by
  intro p hp
  have hdet : 0 < (stuartLandauExcitNegJacobian muTilde sigmaTilde p.1 p.2).det := by
    rw [stuartLandauExcitNegJacobian_det]; positivity
  have htr : (stuartLandauExcitNegJacobian muTilde sigmaTilde p.1 p.2).trace < 0 := by
    rw [stuartLandauExcitNegJacobian_trace]; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  exact ⟨hdet, htr, isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hp
    (hasFDerivAt_stuartLandauExcitNegPlanarField muTilde sigmaTilde p) htr hdet⟩

/-- **Global asymptotic stability (`μ + ε < 0`)** in `Set.univ`. -/
theorem isGloballyAsymptoticallyStableIn_stuartLandauExcitNeg {muTilde : ℝ} (hmu : 0 < muTilde)
    (sigmaTilde : ℝ) {p_eq : ℝ × ℝ}
    (heq : stuartLandauExcitNegPlanarField muTilde sigmaTilde p_eq = 0) :
    IsGloballyAsymptoticallyStableIn (stuartLandauExcitNegPlanarField muTilde sigmaTilde)
      univ p_eq := by
  have hstab := (isLocallyAsymptoticallyStable_stuartLandauExcitNeg_unique
    hmu sigmaTilde p_eq heq).2.2.1
  rw [negPlanar_eq_damped] at heq hstab ⊢
  exact isGloballyAsymptoticallyStableIn_excitDamped hmu sigmaTilde heq hstab
    (mul_pos two_pos hmu) (by nlinarith [sq_nonneg p_eq.1, sq_nonneg p_eq.2])

/-- **Global asymptotic stability in co-rotating coordinates (`μ + ε < 0`)**. -/
theorem isGloballyAsymptoticallyStableIn_stuartLandauExcitFreq_neg_coRot {μ ε lam : ℝ}
    (hμ : 0 < μ) (hsum : μ + ε < 0) (hlam : 0 < lam) (σ : ℝ) :
    ∃! u_eq : ℂ, IsGloballyAsymptoticallyStableIn
      (stuartLandauExcitFreqCoRotField μ σ ε lam) univ u_eq := by
  let a : ℝ := |μ + ε|; have ha_pos : 0 < a := abs_pos.mpr hsum.ne
  have hmu_pos : 0 < (a / lam) * Real.sqrt (a / μ) := by positivity
  exact coRot_isGloballyAsymptoticallyStableIn_unique (Real.sqrt_pos.mpr ha_pos)
    (mul_pos hlam (Real.sqrt_pos.mpr (div_pos hμ ha_pos))) _ _ _
    (stuartLandauExcitNegPlanarField_conj_equivRealProd _ _)
    (negCoRotField_rescaled_eq hμ hsum hlam σ) (stuartLandauExcitNeg_unique_eq hmu_pos _).1
    (fun _ hp ↦ isGloballyAsymptoticallyStableIn_stuartLandauExcitNeg hmu_pos _ hp)

/-- **Proposition 2(2) zero-detuning blow-up (`μ + ε < 0`)**: at `σ̃ = 0`, `|p μ̃| / μ̃^(-1/3) → 1`.
-/
theorem tendsto_stuartLandauExcitNeg_zero_sigma_blowup {p : ℝ → ℝ × ℝ}
    (hp : ∀ᶠ muTilde in 𝓝[>] (0 : ℝ),
      stuartLandauExcitNegPlanarField muTilde 0 (p muTilde) = 0) :
    Tendsto (fun muTilde : ℝ ↦
        Real.sqrt ((p muTilde).1 ^ 2 + (p muTilde).2 ^ 2) / muTilde ^ (-1 / 3 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let x : ℝ → ℝ := fun muTilde ↦ (p muTilde).1 ^ 2 + (p muTilde).2 ^ 2
  have hev : ∀ᶠ muTilde in 𝓝[>] (0 : ℝ),
      0 < muTilde ∧ 0 < x muTilde ∧ muTilde ^ 2 * x muTilde * (1 + x muTilde) ^ 2 = 1 := by
    filter_upwards [self_mem_nhdsWithin, hp] with muTilde hmu_mem hpeq
    have hmu : 0 < muTilde := mem_Ioi.mp hmu_mem
    obtain ⟨hx_eq, _⟩ := (stuartLandauExcitNegPlanarField_eq_zero_iff muTilde 0 (p muTilde)).mp hpeq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hx_eq
    exact ⟨hmu, (stuartLandauExcitNeg_unique_eq hmu 0).2 (p muTilde) hpeq |>.1,
      by linear_combination hx_eq⟩
  have hinv_zero : Tendsto (fun muTilde : ℝ ↦ 1 / x muTilde) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := 1 / ε; have hM_pos : 0 < M := one_div_pos.mpr hε
    have hmu2 : Tendsto (fun muTilde : ℝ ↦ muTilde ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((by fun_prop : ContinuousAt (fun r : ℝ ↦ r ^ 2) 0).tendsto.mono_left
        nhdsWithin_le_nhds)
    filter_upwards [hev, hmu2.eventually (Iio_mem_nhds (by positivity :
      0 < 1 / (M * (1 + M) ^ 2)))] with muTilde ⟨_, hx_pos, heq⟩ hm
    have hM_lt : M < x muTilde := by
      by_contra hle; push Not at hle
      have h1 : x muTilde * (1 + x muTilde) ^ 2 ≤ M * (1 + M) ^ 2 :=
        mul_le_mul hle (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) hM_pos.le
      have hlt1 : muTilde ^ 2 * M * (1 + M) ^ 2 < 1 := by
        rw [lt_div_iff₀ (by positivity)] at hm; linarith
      nlinarith [sq_nonneg muTilde]
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hx_pos)]
    exact (one_div_lt_one_div_of_lt hM_pos hM_lt).trans_eq (one_div_one_div ε)
  have hu3 : Tendsto (fun muTilde : ℝ ↦ (muTilde ^ (2 / 3 : ℝ) * x muTilde) ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlim : Tendsto (fun m : ℝ ↦ ((1 + 1 / x m) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hinv_zero).pow 2).inv₀ (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [hev] with muTilde ⟨hmu, hx_pos, heq⟩
    have hpow2 : (muTilde ^ (2 / 3 : ℝ)) ^ 3 = muTilde ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmu.le]; norm_num
    have hprod : muTilde ^ 2 * x muTilde ^ 3 * (1 + 1 / x muTilde) ^ 2 = 1 := by
      calc muTilde ^ 2 * x muTilde ^ 3 * (1 + 1 / x muTilde) ^ 2
          = muTilde ^ 2 * x muTilde * (x muTilde * (1 + 1 / x muTilde)) ^ 2 := by ring
        _ = muTilde ^ 2 * x muTilde * (1 + x muTilde) ^ 2 := by field_simp [hx_pos.ne']; ring
        _ = 1 := heq
    rw [mul_pow, hpow2, inv_eq_iff_eq_inv, inv_eq_one_div, eq_div_iff (by positivity), mul_comm]
    exact hprod
  have hsqrt6 : Tendsto (fun r : ℝ ↦ r ^ (1 / 6 : ℝ)) (𝓝 1) (𝓝 1) := by
    simpa only [Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (1 / 6) (Or.inl one_ne_zero)).tendsto
  refine (hsqrt6.comp hu3).congr' ?_
  filter_upwards [hev] with muTilde ⟨hmu, hx_pos, _⟩
  have h16 : ((muTilde ^ (2 / 3 : ℝ) * x muTilde) ^ 3) ^ (1 / 6 : ℝ) =
      (muTilde ^ (2 / 3 : ℝ) * x muTilde) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hmu.le _) hx_pos.le)]
    norm_num
  have hsqrt_eq : (muTilde ^ (2 / 3 : ℝ) * x muTilde) ^ (1 / 2 : ℝ) =
      Real.sqrt (x muTilde) / muTilde ^ (-1 / 3 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (Real.rpow_nonneg hmu.le _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hmu.le, show (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 by norm_num,
      show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.rpow_neg hmu.le, div_inv_eq_mul, mul_comm]
  dsimp only [Function.comp_def]; rw [h16, hsqrt_eq]

end ExcitFreqNeg

/-! ### 3. Case `μ + ε = 0` (`Prop 2(3)` & Global Asymptotic Stability) -/

section ExcitFreqZero

/-- Reduced complex ODE `\eqref{eq:system3_v0}` (`μ + ε = 0`): `v ↦ -μ̃ |v|^2 v + i σ̃ v - 1`. -/
noncomputable def stuartLandauExcitZeroReducedField (muTilde sigmaTilde : ℝ) (v : ℂ) : ℂ :=
  -(muTilde : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) * v + Complex.I * (sigmaTilde : ℂ) * v - 1
theorem stuartLandauExcitZeroReducedField_def (m s : ℝ) (v : ℂ) :
    stuartLandauExcitZeroReducedField m s v =
      -(m : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) * v + Complex.I * (s : ℂ) * v - 1 := rfl
@[simp, grind =] theorem stuartLandauExcitZeroReducedField_apply (m s : ℝ) (v : ℂ) :
    stuartLandauExcitZeroReducedField m s v =
      -(m : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) * v + Complex.I * (s : ℂ) * v - 1 := rfl

/-- Reduced planar real ODE vector field `\eqref{eq:vrvi_zero}` for `μ + ε = 0`. -/
def stuartLandauExcitZeroPlanarField (muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-muTilde * (p.1 ^ 2 + p.2 ^ 2) * p.1 - sigmaTilde * p.2 - 1,
   -muTilde * (p.1 ^ 2 + p.2 ^ 2) * p.2 + sigmaTilde * p.1)
theorem stuartLandauExcitZeroPlanarField_def (m s : ℝ) (p : ℝ × ℝ) :
    stuartLandauExcitZeroPlanarField m s p = (-m * (p.1 ^ 2 + p.2 ^ 2) * p.1 - s * p.2 - 1,
      -m * (p.1 ^ 2 + p.2 ^ 2) * p.2 + s * p.1) := rfl
@[simp, grind =] theorem stuartLandauExcitZeroPlanarField_apply (m s vR vI : ℝ) :
    stuartLandauExcitZeroPlanarField m s (vR, vI) = (-m * (vR ^ 2 + vI ^ 2) * vR - s * vI - 1,
      -m * (vR ^ 2 + vI ^ 2) * vI + s * vR) := rfl

/-- Equilibrium coordinates for `\eqref{eq:vrvi_zero}` as a function of `x = |v|^2`. -/
noncomputable def stuartLandauExcitZeroEqParam (muTilde sigmaTilde x : ℝ) : ℝ × ℝ :=
  (-muTilde * x / (muTilde ^ 2 * x ^ 2 + sigmaTilde ^ 2),
   -sigmaTilde / (muTilde ^ 2 * x ^ 2 + sigmaTilde ^ 2))
theorem stuartLandauExcitZeroEqParam_def (m s x : ℝ) : stuartLandauExcitZeroEqParam m s x =
    (-m * x / (m ^ 2 * x ^ 2 + s ^ 2), -s / (m ^ 2 * x ^ 2 + s ^ 2)) := rfl
@[simp, grind =] theorem stuartLandauExcitZeroEqParam_fst (m s x : ℝ) :
    (stuartLandauExcitZeroEqParam m s x).1 = -m * x / (m ^ 2 * x ^ 2 + s ^ 2) := rfl
@[simp, grind =] theorem stuartLandauExcitZeroEqParam_snd (m s x : ℝ) :
    (stuartLandauExcitZeroEqParam m s x).2 = -s / (m ^ 2 * x ^ 2 + s ^ 2) := rfl

/-- Jacobian matrix of `stuartLandauExcitZeroPlanarField μ̃ σ̃` at `(vR, vI)`. -/
def stuartLandauExcitZeroJacobian (muTilde sigmaTilde vR vI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -muTilde * (vR ^ 2 + vI ^ 2) - 2 * muTilde * vR ^ 2
      else -sigmaTilde - 2 * muTilde * vI * vR)
    else (if j = 0 then sigmaTilde - 2 * muTilde * vR * vI
      else -muTilde * (vR ^ 2 + vI ^ 2) - 2 * muTilde * vI ^ 2)
theorem stuartLandauExcitZeroJacobian_def (m s vR vI : ℝ) :
    stuartLandauExcitZeroJacobian m s vR vI = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -m * (vR ^ 2 + vI ^ 2) - 2 * m * vR ^ 2
        else -s - 2 * m * vI * vR)
      else (if j = 0 then s - 2 * m * vR * vI
        else -m * (vR ^ 2 + vI ^ 2) - 2 * m * vI ^ 2) := rfl
@[simp, grind =] theorem stuartLandauExcitZeroJacobian_apply_00 (m s vR vI : ℝ) :
    stuartLandauExcitZeroJacobian m s vR vI 0 0 = -m * (vR ^ 2 + vI ^ 2) - 2 * m * vR ^ 2 := rfl
@[simp, grind =] theorem stuartLandauExcitZeroJacobian_apply_01 (m s vR vI : ℝ) :
    stuartLandauExcitZeroJacobian m s vR vI 0 1 = -s - 2 * m * vI * vR := rfl
@[simp, grind =] theorem stuartLandauExcitZeroJacobian_apply_10 (m s vR vI : ℝ) :
    stuartLandauExcitZeroJacobian m s vR vI 1 0 = s - 2 * m * vR * vI := rfl
@[simp, grind =] theorem stuartLandauExcitZeroJacobian_apply_11 (m s vR vI : ℝ) :
    stuartLandauExcitZeroJacobian m s vR vI 1 1 = -m * (vR ^ 2 + vI ^ 2) - 2 * m * vI ^ 2 := rfl

/-- Determinant `\eqref{eq:sys3_det_zero}`: `det J = 3 μ̃^2 |v|^4 + σ̃^2`. -/
@[simp, grind =] theorem stuartLandauExcitZeroJacobian_det (muTilde sigmaTilde vR vI : ℝ) :
    (stuartLandauExcitZeroJacobian muTilde sigmaTilde vR vI).det =
      3 * muTilde ^ 2 * (vR ^ 2 + vI ^ 2) ^ 2 + sigmaTilde ^ 2 := by
  simp only [Matrix.det_fin_two, stuartLandauExcitZeroJacobian_apply_00,
    stuartLandauExcitZeroJacobian_apply_01, stuartLandauExcitZeroJacobian_apply_10,
    stuartLandauExcitZeroJacobian_apply_11]; ring

/-- Trace `\eqref{eq:sys3_det_zero}`: `tr J = -4 μ̃ |v|^2`. -/
@[simp, grind =] theorem stuartLandauExcitZeroJacobian_trace (muTilde sigmaTilde vR vI : ℝ) :
    (stuartLandauExcitZeroJacobian muTilde sigmaTilde vR vI).trace =
      -4 * muTilde * (vR ^ 2 + vI ^ 2) := by
  simp only [Matrix.trace_fin_two, stuartLandauExcitZeroJacobian_apply_00,
    stuartLandauExcitZeroJacobian_apply_11]; ring

private lemma zeroPlanar_eq_damped (m s : ℝ) :
    stuartLandauExcitZeroPlanarField m s = excitDampedPlanarField 0 m s := by
  ext p <;> simp [stuartLandauExcitZeroPlanarField, excitDampedPlanarField]

/-- Identification of `stuartLandauExcitZeroReducedField` with `stuartLandauExcitZeroPlanarField`.
-/
theorem stuartLandauExcitZeroPlanarField_conj_equivRealProd (muTilde sigmaTilde : ℝ) (v : ℂ) :
    Complex.equivRealProdCLM (stuartLandauExcitZeroReducedField muTilde sigmaTilde v) =
      stuartLandauExcitZeroPlanarField muTilde sigmaTilde (Complex.equivRealProdCLM v) := by
  simpa only [stuartLandauExcitZeroReducedField_apply, Complex.ofReal_zero, zero_add,
    zeroPlanar_eq_damped] using excitDamped_conj_equivRealProd 0 muTilde sigmaTilde v

/-- `stuartLandauExcitZeroPlanarField muTilde sigmaTilde` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_stuartLandauExcitZeroPlanarField (muTilde sigmaTilde : ℝ) :
    ContDiff ℝ ⊤ (stuartLandauExcitZeroPlanarField muTilde sigmaTilde) := by
  rw [zeroPlanar_eq_damped]; exact contDiff_excitDampedPlanarField 0 muTilde sigmaTilde

/-- `stuartLandauExcitZeroPlanarField muTilde sigmaTilde` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_stuartLandauExcitZeroPlanarField (muTilde sigmaTilde : ℝ) :
    LocallyLipschitzOn univ (stuartLandauExcitZeroPlanarField muTilde sigmaTilde) := by
  rw [zeroPlanar_eq_damped]; exact locallyLipschitzOn_excitDampedPlanarField 0 muTilde sigmaTilde

/-- Global forward ODE existence, uniqueness, and disk trapping (`R = 1 + 1 / μ̃`) for
`μ + ε = 0`. -/
theorem existsUnique_globalForwardODESol_stuartLandauExcitZeroPlanarField {muTilde : ℝ}
    (hmu : 0 < muTilde) (sigmaTilde : ℝ) (p₀ : ℝ × ℝ) :
    let R : ℝ := 1 + 1 / muTilde
    ∃ p : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (stuartLandauExcitZeroPlanarField muTilde sigmaTilde) univ p₀ p ∧
      (∀ t ≥ 0, (p t).1 ^ 2 + (p t).2 ^ 2 ≤ max (R ^ 2) (p₀.1 ^ 2 + p₀.2 ^ 2)) ∧
      ∀ q : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (stuartLandauExcitZeroPlanarField muTilde sigmaTilde) univ p₀ q →
        EqOn q p (Ici 0) := by
  intro R; rw [zeroPlanar_eq_damped]
  exact existsUnique_globalForwardODESol_excitDamped le_rfl hmu (by dsimp [R]; linarith)
    (Or.inr (by dsimp [R]; linarith [div_pos one_pos hmu])) sigmaTilde p₀

private lemma zeroCoRotField_rescaled_eq {μ ε lam : ℝ} (hμ : 0 < μ) (hsum : μ + ε = 0)
    (hlam : 0 < lam) (σ : ℝ) (v : ℂ) :
    stuartLandauExcitFreqCoRotField μ σ ε lam ((Real.sqrt μ : ℂ) * v) =
      ((Real.sqrt μ * lam : ℝ) : ℂ) * stuartLandauExcitZeroReducedField (μ / lam) (σ / lam) v := by
  have hnorm : ‖(Real.sqrt μ : ℂ) * v‖ ^ 2 = μ * ‖v‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hμ.le]
  rw [stuartLandauExcitFreqCoRotField_apply, stuartLandauExcitZeroReducedField_apply, hsum, hnorm]
  have hsq : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hμ.le]
  have hmC : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne'
  have hlC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  push_cast; field_simp [hmC, hlC]; ring

/-- **Proposition 2(3) ODE reduction (`μ + ε = 0`)**. -/
theorem hasDerivAt_stuartLandauExcitFreq_zero_reduction_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : μ + ε = 0) (hlam : 0 < lam) (σ : ℝ) {v : ℝ → ℂ} {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (Real.sqrt μ : ℂ) * v (lam * s))
        (stuartLandauExcitFreqCoRotField μ σ ε lam ((Real.sqrt μ : ℂ) * v (lam * t))) t ↔
      HasDerivAt v (stuartLandauExcitZeroReducedField (μ / lam) (σ / lam) (v (lam * t)))
        (lam * t) :=
  hasDerivAt_complex_rescaled_iff (Real.sqrt_pos.mpr hμ) hlam _ _
    (zeroCoRotField_rescaled_eq hμ hsum hlam σ)

/-- **Proposition 2(3) stability equivalence (`μ + ε = 0`)**. -/
theorem isLocallyAsymptoticallyStable_stuartLandauExcitFreq_zero_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : μ + ε = 0) (hlam : 0 < lam) (σ : ℝ) (v : ℂ) :
    IsLocallyAsymptoticallyStable (stuartLandauExcitFreqCoRotField μ σ ε lam)
        ((Real.sqrt μ : ℂ) * v) ↔
      IsLocallyAsymptoticallyStable (stuartLandauExcitZeroPlanarField (μ / lam) (σ / lam))
        (v.re, v.im) :=
  coRot_isLocallyAsymptoticallyStable_iff (Real.sqrt_pos.mpr hμ) hlam _ _ _
    (stuartLandauExcitZeroPlanarField_conj_equivRealProd _ _)
    (zeroCoRotField_rescaled_eq hμ hsum hlam σ) v

/-- Equilibrium characterization for `stuartLandauExcitZeroPlanarField` via `\eqref{eq:v2_zero}`. -/
theorem stuartLandauExcitZeroPlanarField_eq_zero_iff (muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) :
    stuartLandauExcitZeroPlanarField muTilde sigmaTilde p = 0 ↔
      let x := p.1 ^ 2 + p.2 ^ 2
      x * (muTilde ^ 2 * x ^ 2 + sigmaTilde ^ 2) = 1 ∧
      p = stuartLandauExcitZeroEqParam muTilde sigmaTilde x := by
  rw [zeroPlanar_eq_damped, excitDampedPlanarField_eq_zero_iff]
  simp only [zero_add, stuartLandauExcitZeroEqParam]

/-- Inverse correspondence from positive roots of `\eqref{eq:v2_zero}` to equilibria. -/
theorem stuartLandauExcitZeroEqParam_is_eq_of_ellipse {muTilde sigmaTilde x : ℝ}
    (hx_eq : x * (muTilde ^ 2 * x ^ 2 + sigmaTilde ^ 2) = 1) :
    stuartLandauExcitZeroPlanarField muTilde sigmaTilde
        (stuartLandauExcitZeroEqParam muTilde sigmaTilde x) = 0 ∧
      (stuartLandauExcitZeroEqParam muTilde sigmaTilde x).1 ^ 2 +
        (stuartLandauExcitZeroEqParam muTilde sigmaTilde x).2 ^ 2 = x := by
  simpa only [zeroPlanar_eq_damped, zero_add, stuartLandauExcitZeroEqParam] using
    excitDampedEqParam_is_eq_of_ellipse (c := 0) (by simpa only [zero_add] using hx_eq)

/-- At `(μ̃, σ̃) = (0, 0)`, `stuartLandauExcitZeroPlanarField` has no equilibrium (`v̇ = -1`). -/
theorem not_exists_eq_stuartLandauExcitZero_zero_zero :
    ¬ ∃ p : ℝ × ℝ, stuartLandauExcitZeroPlanarField 0 0 p = 0 := by
  rintro ⟨p, hp⟩; simp [stuartLandauExcitZeroPlanarField_def] at hp

/-- **Proposition 2(3) unique equilibrium and semi-axis switching**: `r_μ̃ < r_σ̃ ↔ 1 < |p|^2`. -/
theorem stuartLandauExcitZero_unique_eq {muTilde : ℝ} (hmu : 0 < muTilde) (sigmaTilde : ℝ) :
    (∃! p : ℝ × ℝ, stuartLandauExcitZeroPlanarField muTilde sigmaTilde p = 0) ∧
    ∀ p : ℝ × ℝ, stuartLandauExcitZeroPlanarField muTilde sigmaTilde p = 0 →
      let x := p.1 ^ 2 + p.2 ^ 2
      let rSigma := 1 / Real.sqrt x
      let rMu := 1 / (x * Real.sqrt x)
      0 < x ∧ (rMu < rSigma ↔ 1 < x) ∧ (rSigma < rMu ↔ x < 1) := by
  obtain ⟨huniq, hpos⟩ := excitDamped_existsUnique_eq le_rfl hmu sigmaTilde
  rw [← zeroPlanar_eq_damped] at huniq hpos; refine ⟨huniq, fun p hp ↦ ?_⟩
  have hs_pos : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.mpr (hpos p hp)
  have hden_pos : 0 < (p.1 ^ 2 + p.2 ^ 2) * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) :=
    mul_pos (hpos p hp) hs_pos
  exact ⟨hpos p hp, by rw [one_div_lt_one_div hden_pos hs_pos, lt_mul_iff_one_lt_left hs_pos],
    by rw [one_div_lt_one_div hs_pos hden_pos, mul_lt_iff_lt_one_left hs_pos]⟩

/-- Exact Fréchet derivative of `stuartLandauExcitZeroPlanarField muTilde sigmaTilde`. -/
theorem hasFDerivAt_stuartLandauExcitZeroPlanarField (muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (stuartLandauExcitZeroPlanarField muTilde sigmaTilde)
      (prodMatrixCLM (stuartLandauExcitZeroJacobian muTilde sigmaTilde p.1 p.2)) p := by
  rw [zeroPlanar_eq_damped]; simpa only [stuartLandauExcitZeroJacobian, zero_add] using
    hasFDerivAt_excitDampedPlanarField 0 muTilde sigmaTilde p

/-- For `0 < μ̃` and `σ̃ : ℝ`, the unique equilibrium satisfies `det J > 0`, `tr J < 0`, and local
asymptotic stability. -/
theorem isLocallyAsymptoticallyStable_stuartLandauExcitZero_unique {muTilde : ℝ} (hmu : 0 < muTilde)
    (sigmaTilde : ℝ) : ∀ p : ℝ × ℝ, stuartLandauExcitZeroPlanarField muTilde sigmaTilde p = 0 →
      0 < (stuartLandauExcitZeroJacobian muTilde sigmaTilde p.1 p.2).det ∧
      (stuartLandauExcitZeroJacobian muTilde sigmaTilde p.1 p.2).trace < 0 ∧
      IsLocallyAsymptoticallyStable (stuartLandauExcitZeroPlanarField muTilde sigmaTilde) p := by
  intro p hp
  have hx : 0 < p.1 ^ 2 + p.2 ^ 2 := (stuartLandauExcitZero_unique_eq hmu sigmaTilde).2 p hp |>.1
  have hdet : 0 < (stuartLandauExcitZeroJacobian muTilde sigmaTilde p.1 p.2).det := by
    rw [stuartLandauExcitZeroJacobian_det]; positivity
  have htr : (stuartLandauExcitZeroJacobian muTilde sigmaTilde p.1 p.2).trace < 0 := by
    rw [stuartLandauExcitZeroJacobian_trace]; nlinarith
  exact ⟨hdet, htr, isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hp
    (hasFDerivAt_stuartLandauExcitZeroPlanarField muTilde sigmaTilde p) htr hdet⟩

/-- **Global asymptotic stability (`μ + ε = 0`)** in `Set.univ` with decay rate `μ̃ * |p|^2`. -/
theorem isGloballyAsymptoticallyStableIn_stuartLandauExcitZero {muTilde : ℝ} (hmu : 0 < muTilde)
    (sigmaTilde : ℝ) {p_eq : ℝ × ℝ}
    (heq : stuartLandauExcitZeroPlanarField muTilde sigmaTilde p_eq = 0) :
    IsGloballyAsymptoticallyStableIn (stuartLandauExcitZeroPlanarField muTilde sigmaTilde)
      univ p_eq := by
  have hxp : 0 < p_eq.1 ^ 2 + p_eq.2 ^ 2 :=
    (stuartLandauExcitZero_unique_eq hmu sigmaTilde).2 p_eq heq |>.1
  have hstab := (isLocallyAsymptoticallyStable_stuartLandauExcitZero_unique
    hmu sigmaTilde p_eq heq).2.2.1
  rw [zeroPlanar_eq_damped] at heq hstab ⊢
  exact isGloballyAsymptoticallyStableIn_excitDamped hmu sigmaTilde heq hstab
    (mul_pos hmu hxp) (by linarith)

/-- **Global asymptotic stability in co-rotating coordinates (`μ + ε = 0`)**. -/
theorem isGloballyAsymptoticallyStableIn_stuartLandauExcitFreq_zero_coRot {μ ε lam : ℝ}
    (hμ : 0 < μ) (hsum : μ + ε = 0) (hlam : 0 < lam) (σ : ℝ) :
    ∃! u_eq : ℂ, IsGloballyAsymptoticallyStableIn
      (stuartLandauExcitFreqCoRotField μ σ ε lam) univ u_eq := by
  have hmu_pos : 0 < μ / lam := div_pos hμ hlam
  exact coRot_isGloballyAsymptoticallyStableIn_unique (Real.sqrt_pos.mpr hμ) hlam _ _ _
    (stuartLandauExcitZeroPlanarField_conj_equivRealProd _ _)
    (zeroCoRotField_rescaled_eq hμ hsum hlam σ) (stuartLandauExcitZero_unique_eq hmu_pos _).1
    (fun _ hp ↦ isGloballyAsymptoticallyStableIn_stuartLandauExcitZero hmu_pos _ hp)

/-- **Proposition 2(3) exact zero-detuning scaling (`μ + ε = 0`, `σ̃ = 0`)**: at `σ̃ = 0`,
`p.2 = 0`, `p.1 < 0`, and `√(p.1^2 + p.2^2) = μ̃ ^ (-1/3 : ℝ)`. -/
theorem stuartLandauExcitZero_zero_sigma_norm_eq {muTilde : ℝ} (hmu : 0 < muTilde) {p : ℝ × ℝ}
    (hp : stuartLandauExcitZeroPlanarField muTilde 0 p = 0) :
    p.2 = 0 ∧ p.1 < 0 ∧ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) = muTilde ^ (-1 / 3 : ℝ) ∧
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / muTilde ^ (-1 / 3 : ℝ) = 1 := by
  obtain ⟨hx_eq, hp_param⟩ := (stuartLandauExcitZeroPlanarField_eq_zero_iff muTilde 0 p).mp hp
  have hp2 : p.2 = 0 := by simpa [stuartLandauExcitZeroEqParam_snd] using congrArg Prod.snd hp_param
  have hx_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := (stuartLandauExcitZero_unique_eq hmu 0).2 p hp |>.1
  have hp1_neg : p.1 < 0 := by
    have h1 := congrArg Prod.fst hp_param; rw [stuartLandauExcitZeroEqParam_fst] at h1; rw [h1]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hmu) hx_pos) (by positivity)
  have hx3 : (p.1 ^ 2 + p.2 ^ 2) ^ 3 * muTilde ^ 2 = 1 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hx_eq
    linear_combination hx_eq
  have hnorm_eq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) = muTilde ^ (-1 / 3 : ℝ) := by
    have hL : (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 6 = (p.1 ^ 2 + p.2 ^ 2) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    have hR : (muTilde ^ (-1 / 3 : ℝ)) ^ 6 = (muTilde ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmu.le,
        show (-1 / 3 : ℝ) * ↑(6 : ℕ) = -(2 : ℝ) by norm_num, Real.rpow_neg hmu.le, Real.rpow_two]
    have hinv : (p.1 ^ 2 + p.2 ^ 2) ^ 3 = (muTilde ^ 2)⁻¹ := by field_simp [hmu.ne']; linarith [hx3]
    exact (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.rpow_nonneg hmu.le _)
      (by norm_num : (6 : ℕ) ≠ 0)).mp (by rw [hL, hR, hinv])
  exact ⟨hp2, hp1_neg, hnorm_eq, by rw [hnorm_eq, div_self (Real.rpow_pos_of_pos hmu _).ne']⟩

end ExcitFreqZero

end Papers.arxiv_2602_12434

end

