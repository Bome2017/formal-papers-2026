module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anier Soria-Lorente, Junior Michel,
   "Mehler--Heine asymptotics for finite differences of mass-modified Charlier and Meixner
   polynomials", arXiv:2608.27495, https://arxiv.org/abs/2608.27495. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_27495.EndpointUvarov
public import Papers.arxiv_2608_27495.HigherOrderMehlerHeine

/-!
# Mehler--Heine Formulas for Finite Differences of Mass-Modified Polynomials

This module formalizes Section 4 of `arXiv:2608.27495`: the finite-difference
Mehler--Heine formulas for endpoint Uvarov-modified Charlier polynomials `C_n^{μ,A}` and Meixner
polynomials `M_n^{γ,μ,A}` of arbitrary fixed order `k : ℕ` (`A ≥ 0`), for both forward differences
`Δ^k` (Theorem 4.1) and backward differences `∇^k` (Theorem 4.2), together with the scale-separation
estimates, `R_{n,k}` Gamma-ratio convergence, `k = 0, 1` specializations, and unified
`DiscreteFamily` formulations.

## Main declarations

* `Papers.arxiv_2608_27495.fwdDiff_iter_eval_uvarovCharlierC`,
  `Papers.arxiv_2608_27495.fwdDiff_iter_eval_uvarovMeixnerC`: forward-difference perturbation
  splitting `\label{eq:diffperturbC}`.
* `Papers.arxiv_2608_27495.gammaPerturbationRatio`,
  `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_gammaPerturbationRatio`: locally uniform
  convergence `R_{n,k}(z) → 1` on `ℂ`.
* `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_bwd_fwd_monicCharlier`,
  `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_bwd_fwd_monicMeixner`:
  locally uniform limits of `(θ_n(z) / n) ∇ Δ^k P_n(z)`.
* `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_uvarovCharlier`,
  `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_uvarovMeixner`:
  Theorem 4.1.
* `Papers.arxiv_2608_27495.backwardDiff_iter_eval_uvarovCharlierC`,
  `Papers.arxiv_2608_27495.backwardDiff_iter_eval_uvarovMeixnerC`: backward-difference
  splitting `\label{eq:nablak-split}`.
* Backward Mehler--Heine formulas: falling-factorial and explicit reciprocal-Gamma forms for
  `uvarovCharlier` and `uvarovMeixner` (`tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_*`).
* `Papers.arxiv_2608_27495.uvarovDiscretePolyC`,
  `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_unifiedFwd_uvarov`,
  `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_unifiedBwd_descFactorial_uvarov`:
  unified `DiscreteFamily` formulations and `k = 0, 1` specializations.

## Source correspondence

* `MHMP_full.tex` (Section 4):
  - `\label{eq:diffperturbC}`: `fwdDiff_iter_eval_uvarovCharlierC`,
    `fwdDiff_iter_eval_uvarovMeixnerC`.
  - `\label{thm:mh-diff}`:
    `tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_uvarovCharlier`,
    `tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_uvarovMeixner`.
  - `\label{eq:nablak-split}`: `backwardDiff_iter_eval_uvarovCharlierC`,
    `backwardDiff_iter_eval_uvarovMeixnerC`.
  - `\label{thm:mh-nablak}`:
    `tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovCharlier`,
    `tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovMeixner`,
    `tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovCharlier_explicit`,
    `tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovMeixner_explicit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27495

open Filter Polynomial Set Topology
open PaperLib.Polynomial (monicCharlier)
open scoped Nat

/-! ### Private Helpers -/

private lemma fwdDiffPoly_iter_add {R : Type*} [CommRing R] (P Q : R[X]) (k : ℕ) :
    fwdDiffPoly^[k] (P + Q) = fwdDiffPoly^[k] P + fwdDiffPoly^[k] Q := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      fwdDiffPoly_add, ih]

private lemma bwdDiffPoly_iter_add {R : Type*} [CommRing R] (P Q : R[X]) (k : ℕ) :
    bwdDiffPoly^[k] (P + Q) = bwdDiffPoly^[k] P + bwdDiffPoly^[k] Q := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      bwdDiffPoly_add, ih]

private lemma fwdDiffPoly_iter_bwdDiffPoly_comm {R : Type*} [CommRing R] (P : R[X]) (k : ℕ) :
    fwdDiffPoly^[k] (bwdDiffPoly P) = bwdDiffPoly (fwdDiffPoly^[k] P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fwdDiffPoly_bwdDiffPoly_comm, ih]

private lemma tendstoLocallyUniformlyOn_add_univ {F G : ℕ → ℂ → ℂ} {f g : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop univ)
    (hG : TendstoLocallyUniformlyOn G g atTop univ) :
    TendstoLocallyUniformlyOn (fun n z ↦ F n z + G n z) (fun z ↦ f z + g z) atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at hF hG ⊢
  intro K hK_sub hK
  have hFK := Metric.tendstoUniformlyOn_iff.mp (hF K hK_sub hK)
  have hGK := Metric.tendstoUniformlyOn_iff.mp (hG K hK_sub hK)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hFK (ε / 2) (half_pos hε), hGK (ε / 2) (half_pos hε)] with n hFn hGn z hz
  have h1 : ‖f z - F n z‖ < ε / 2 := by simpa [dist_eq_norm] using hFn z hz
  have h2 : ‖g z - G n z‖ < ε / 2 := by simpa [dist_eq_norm] using hGn z hz
  rw [dist_eq_norm, show f z + g z - (F n z + G n z) = (f z - F n z) + (g z - G n z) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma tendstoUniformlyOn_mul_const_one {f g : ℕ → ℂ → ℂ} {K : Set ℂ}
    (hf : TendstoUniformlyOn f (fun _ ↦ (1 : ℂ)) atTop K)
    (hg : TendstoUniformlyOn g (fun _ ↦ (1 : ℂ)) atTop K) :
    TendstoUniformlyOn (fun n z ↦ f n z * g n z) (fun _ ↦ (1 : ℂ)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  intro ε hε
  set δ : ℝ := min 1 (ε / 3)
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  filter_upwards [hf δ hδ_pos, hg δ hδ_pos] with n hfn hgn z hz
  have h1 : ‖f n z - 1‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hfn z hz
  have h2 : ‖g n z - 1‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hgn z hz
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ3 : δ ≤ ε / 3 := min_le_right _ _
  rw [dist_eq_norm, norm_sub_rev,
    show f n z * g n z - 1 = (f n z - 1) * (g n z - 1) + (f n z - 1) + (g n z - 1) by ring]
  have htri : ‖(f n z - 1) * (g n z - 1) + (f n z - 1) + (g n z - 1)‖ ≤
      ‖f n z - 1‖ * ‖g n z - 1‖ + ‖f n z - 1‖ + ‖g n z - 1‖ := by
    have hA := norm_add_le ((f n z - 1) * (g n z - 1) + (f n z - 1)) (g n z - 1)
    have hB := norm_add_le ((f n z - 1) * (g n z - 1)) (f n z - 1)
    rw [norm_mul] at hB
    linarith
  have hmul : ‖f n z - 1‖ * ‖g n z - 1‖ < δ * δ :=
    mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
  nlinarith

private lemma tendstoLocallyUniformlyOn_comp_sub_nat_shift {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop univ) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun n ↦ F (n - m)) f atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at hF ⊢
  intro K hK_sub hK
  exact (hF K hK_sub hK).seq_tendstoUniformlyOn (· - m) (Filter.tendsto_sub_atTop_nat m)

private lemma tendstoLocallyUniformlyOn_of_eventually_eqOn_compact {F G : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop univ)
    (hFG : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, Set.EqOn (F n) (G n) K) :
    TendstoLocallyUniformlyOn G f atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at hF ⊢
  intro K hK_sub hK
  exact (hF K hK_sub hK).congr (hFG K hK)

private lemma tendstoLocallyUniformlyOn_const_mul_left {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (c : ℂ)
    (hF : TendstoLocallyUniformlyOn F f atTop univ) (hf : Continuous f) :
    TendstoLocallyUniformlyOn (fun n z ↦ c * F n z) (fun z ↦ c * f z) atTop univ :=
  ((tendsto_const_nhds (x := c)).tendstoUniformlyOn_const univ).tendstoLocallyUniformlyOn.mul₀
    hF continuousOn_const hf.continuousOn

private lemma tendstoLocallyUniformlyOn_scalar_mul_zero {c : ℕ → ℝ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hc : Tendsto c atTop (𝓝 0)) (hF : TendstoLocallyUniformlyOn F f atTop univ)
    (hf : Continuous f) :
    TendstoLocallyUniformlyOn (fun n z ↦ (c n : ℂ) * F n z) (fun _ ↦ (0 : ℂ)) atTop univ := by
  have hcC : Tendsto (fun n ↦ (c n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]; exact Complex.continuous_ofReal.continuousAt.tendsto.comp hc
  have hmul := ((hcC.tendstoUniformlyOn_const univ).tendstoLocallyUniformlyOn).mul₀
    hF continuousOn_const hf.continuousOn
  exact hmul.congr_right fun z _ ↦ zero_mul (f z)

private lemma tendsto_sub_natCast_mul_charlierCoeff (μ : ℝ) {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℝ) * charlierUvarovCoeff μ A n) atTop (𝓝 0) := by
  have hn := tendsto_natCast_mul_charlierUvarovCoeff μ hA
  have h0 : Tendsto (fun n : ℕ ↦ charlierUvarovCoeff μ A n) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_charlierUvarovCoeff μ hA 0
  have hlim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * charlierUvarovCoeff μ A n - (k : ℝ) * charlierUvarovCoeff μ A n) atTop (𝓝 0) := by
    simpa using hn.sub (h0.const_mul (k : ℝ))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hkn
  rw [Nat.cast_sub hkn]; ring

private lemma tendsto_sub_natCast_mul_meixnerCoeff {γ μ A : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hA : 0 ≤ A) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℝ) * meixnerUvarovCoeff γ μ A n) atTop (𝓝 0) := by
  have hn := tendsto_natCast_mul_meixnerUvarovCoeff hγ hμ0 hμ1 hA
  have h0 : Tendsto (fun n : ℕ ↦ meixnerUvarovCoeff γ μ A n) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_meixnerUvarovCoeff hγ hμ0 hμ1 hA 0
  have hlim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * meixnerUvarovCoeff γ μ A n - (k : ℝ) * meixnerUvarovCoeff γ μ A n)
      atTop (𝓝 0) := by
    simpa using hn.sub (h0.const_mul (k : ℝ))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hkn
  rw [Nat.cast_sub hkn]; ring

private lemma tendsto_rpow_or_div_inv_zero {C M : ℝ} :
    Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ 2 + M / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ ↦ M / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using h1.add h2

private lemma div_descFactorial_mul_eq_sub_natCast_mul_div_succ {k n : ℕ} (hkn : k + 1 ≤ n)
    (θ d : ℂ) :
    (θ / (n.descFactorial k : ℂ)) * d =
      ((n - k : ℕ) : ℂ) * ((θ / (n.descFactorial (k + 1) : ℂ)) * d) := by
  have hnd : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (Nat.le_of_succ_le hkn)).ne'
  have hnd1 : (n.descFactorial (k + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'
  have hnk : ((n - k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (n.descFactorial (k + 1) : ℂ) =
      (n.descFactorial k : ℂ) * ((n - k : ℕ) : ℂ) := by
    rw [Nat.descFactorial_succ, mul_comm, Nat.cast_mul]
  rw [hfac]
  field_simp [hnd, hnd1, hnk]

/-! ### Forward-Difference Perturbation Splitting and Ratio Asymptotics -/

section ForwardPerturbation

/-- Polynomial-level forward-difference splitting for endpoint Uvarov-modified Charlier
polynomials: `Δ^k C_n^{μ,A} = Δ^k C_n^μ + D_n ∇(Δ^k C_n^μ)`. -/
theorem fwdDiffPoly_iter_uvarovCharlierC (μ A : ℝ) (k n : ℕ) :
    fwdDiffPoly^[k] (uvarovCharlierC μ A n) =
      fwdDiffPoly^[k] (monicCharlier (μ : ℂ) n) +
        C (charlierUvarovCoeff μ A n : ℂ) *
          bwdDiffPoly (fwdDiffPoly^[k] (monicCharlier (μ : ℂ) n)) := by
  rw [uvarovCharlierC_eq_add_bwdDiff, fwdDiffPoly_iter_add, fwdDiffPoly_iter_C_mul,
    fwdDiffPoly_iter_bwdDiffPoly_comm]

/-- Polynomial-level forward-difference splitting for endpoint Uvarov-modified Meixner
polynomials: `Δ^k M_n^{γ,μ,A} = Δ^k M_n^{γ,μ} + B_n ∇(Δ^k M_n^{γ,μ})`. -/
theorem fwdDiffPoly_iter_uvarovMeixnerC (γ μ A : ℝ) (k n : ℕ) :
    fwdDiffPoly^[k] (uvarovMeixnerC γ μ A n) =
      fwdDiffPoly^[k] (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n) +
        C (meixnerUvarovCoeff γ μ A n : ℂ) *
          bwdDiffPoly (fwdDiffPoly^[k] (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n)) := by
  rw [uvarovMeixnerC_eq_add_bwdDiff, fwdDiffPoly_iter_add, fwdDiffPoly_iter_C_mul,
    fwdDiffPoly_iter_bwdDiffPoly_comm]

/-- Pointwise forward-difference splitting `\label{eq:diffperturbC}` for `C_n^{μ,A}`:
`Δ^k C_n^{μ,A}(z) = Δ^k C_n^μ(z) + D_n ∇ Δ^k C_n^μ(z)`. -/
theorem fwdDiff_iter_eval_uvarovCharlierC (μ A : ℝ) (k n : ℕ) (z : ℂ) :
    (fwdDiff (1 : ℂ))^[k] (fun w ↦ (uvarovCharlierC μ A n).eval w) z =
      (fwdDiff (1 : ℂ))^[k] (fun w ↦ (monicCharlier (μ : ℂ) n).eval w) z +
        (charlierUvarovCoeff μ A n : ℂ) *
          backwardDiff (1 : ℂ)
            (fun w ↦ (fwdDiff (1 : ℂ))^[k] (fun t ↦ (monicCharlier (μ : ℂ) n).eval t) w) z := by
  have h := congrArg (eval z) (fwdDiffPoly_iter_uvarovCharlierC μ A k n)
  rw [eval_fwdDiffPoly_iter, eval_add, eval_mul, eval_C, eval_fwdDiffPoly_iter,
    eval_bwdDiffPoly] at h
  refine h.trans ?_
  have hfn : (fun t : ℂ ↦ (fwdDiffPoly^[k] (monicCharlier (μ : ℂ) n)).eval t) =
      fun w ↦ (fwdDiff (1 : ℂ))^[k] (fun t ↦ (monicCharlier (μ : ℂ) n).eval t) w := by
    ext t; exact eval_fwdDiffPoly_iter _ k t
  rw [hfn]

/-- Pointwise forward-difference splitting `\label{eq:diffperturbC}` for `M_n^{γ,μ,A}`:
`Δ^k M_n^{γ,μ,A}(z) = Δ^k M_n^{γ,μ}(z) + B_n ∇ Δ^k M_n^{γ,μ}(z)`. -/
theorem fwdDiff_iter_eval_uvarovMeixnerC (γ μ A : ℝ) (k n : ℕ) (z : ℂ) :
    (fwdDiff (1 : ℂ))^[k] (fun w ↦ (uvarovMeixnerC γ μ A n).eval w) z =
      (fwdDiff (1 : ℂ))^[k] (fun w ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval w) z +
        (meixnerUvarovCoeff γ μ A n : ℂ) *
          backwardDiff (1 : ℂ)
            (fun w ↦ (fwdDiff (1 : ℂ))^[k]
              (fun t ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval t) w) z := by
  have h := congrArg (eval z) (fwdDiffPoly_iter_uvarovMeixnerC γ μ A k n)
  rw [eval_fwdDiffPoly_iter, eval_add, eval_mul, eval_C, eval_fwdDiffPoly_iter,
    eval_bwdDiffPoly] at h
  refine h.trans ?_
  have hfn : (fun t : ℂ ↦ (fwdDiffPoly^[k] (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n)).eval t) =
      fun w ↦ (fwdDiff (1 : ℂ))^[k]
        (fun t ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval t) w := by
    ext t; exact eval_fwdDiffPoly_iter _ k t
  rw [hfn]

/-- Mixed difference shift identity for monic Charlier polynomials:
`∇ Δ^k C_n^μ(z) = [n]_{k + 1} C_{n - k - 1}^μ(z - 1)`. -/
theorem backwardDiff_fwdDiff_iter_eval_monicCharlier (μ : ℝ) (k n : ℕ) (z : ℂ) :
    backwardDiff (1 : ℂ)
        (fun w ↦ (fwdDiff (1 : ℂ))^[k] (fun t ↦ (monicCharlier (μ : ℂ) n).eval t) w) z =
      (n.descFactorial (k + 1) : ℂ) *
        (monicCharlier (μ : ℂ) (n - (k + 1))).eval (z - 1) := by
  have hfun : (fun w ↦ (fwdDiff (1 : ℂ))^[k] (fun t ↦ (monicCharlier (μ : ℂ) n).eval t) w) =
      fun w ↦ (n.descFactorial k : ℂ) * (monicCharlier (μ : ℂ) (n - k)).eval w := by
    ext w; exact fwdDiff_iter_eval_monicCharlier (μ : ℂ) k n w
  have hb := backwardDiff_iter_eval_monicCharlier (μ : ℂ) 1 (n - k) z
  simp only [Function.iterate_one, Nat.descFactorial_one, Nat.cast_one] at hb
  rw [backwardDiff_apply] at hb
  rw [hfun, backwardDiff_apply]
  have heq : (n.descFactorial k : ℂ) * (monicCharlier (μ : ℂ) (n - k)).eval z -
      (n.descFactorial k : ℂ) * (monicCharlier (μ : ℂ) (n - k)).eval (z - 1) =
      (n.descFactorial k : ℂ) *
        ((monicCharlier (μ : ℂ) (n - k)).eval z -
          (monicCharlier (μ : ℂ) (n - k)).eval (z - 1)) := by ring
  rw [heq, hb, ← mul_assoc, ← Nat.cast_mul, mul_comm (n.descFactorial k), ← Nat.descFactorial_succ,
    Nat.sub_sub]

/-- Mixed difference shift identity for monic Meixner polynomials:
`∇ Δ^k M_n^{γ,μ}(z) = [n]_{k + 1} M_{n - k - 1}^{γ + k + 1, μ}(z - 1)`. -/
theorem backwardDiff_fwdDiff_iter_eval_monicMeixner (γ μ : ℝ) (k n : ℕ) (z : ℂ) :
    backwardDiff (1 : ℂ)
        (fun w ↦ (fwdDiff (1 : ℂ))^[k] (fun t ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval t) w) z =
      (n.descFactorial (k + 1) : ℂ) *
        (monicMeixner ℂ ((γ + ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) (μ : ℂ) (n - (k + 1))).eval
          (z - 1) := by
  have hfun : (fun w ↦
        (fwdDiff (1 : ℂ))^[k] (fun t ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval t) w) =
      fun w ↦ (n.descFactorial k : ℂ) *
        (monicMeixner ℂ ((γ : ℂ) + (k : ℂ)) (μ : ℂ) (n - k)).eval w := by
    ext w; exact fwdDiff_iter_eval_monicMeixner (γ : ℂ) (μ : ℂ) k n w
  have hb := backwardDiff_iter_eval_monicMeixner ((γ : ℂ) + (k : ℂ)) (μ : ℂ) 1 (n - k) z
  simp only [Function.iterate_one, Nat.descFactorial_one, Nat.cast_one] at hb
  rw [backwardDiff_apply] at hb
  rw [hfun, backwardDiff_apply]
  have heq : (n.descFactorial k : ℂ) *
        (monicMeixner ℂ ((γ : ℂ) + (k : ℂ)) (μ : ℂ) (n - k)).eval z -
      (n.descFactorial k : ℂ) *
        (monicMeixner ℂ ((γ : ℂ) + (k : ℂ)) (μ : ℂ) (n - k)).eval (z - 1) =
      (n.descFactorial k : ℂ) *
        ((monicMeixner ℂ ((γ : ℂ) + (k : ℂ)) (μ : ℂ) (n - k)).eval z -
          (monicMeixner ℂ ((γ : ℂ) + (k : ℂ)) (μ : ℂ) (n - k)).eval (z - 1)) := by ring
  have hcast : (γ : ℂ) + (k : ℂ) + 1 = ((γ + ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [heq, hb, ← mul_assoc, ← Nat.cast_mul, mul_comm (n.descFactorial k), ← Nat.descFactorial_succ,
    Nat.sub_sub, hcast]

/-- The Gamma perturbation ratio `R_{n,k}(z) = ([n]_{k + 1} / n) * (Γ(n - k - z) / Γ(n - z))`
from the proof of Theorem 4.1. -/
noncomputable def gammaPerturbationRatio (k n : ℕ) (z : ℂ) : ℂ :=
  ((n.descFactorial (k + 1) : ℂ) / (n : ℂ)) *
    (Complex.Gamma ((n : ℂ) - (k : ℂ) - z) / Complex.Gamma ((n : ℂ) - z))

/-- Definitional unfolding of `gammaPerturbationRatio`. -/
theorem gammaPerturbationRatio_def (k n : ℕ) (z : ℂ) :
    gammaPerturbationRatio k n z =
      ((n.descFactorial (k + 1) : ℂ) / (n : ℂ)) *
        (Complex.Gamma ((n : ℂ) - (k : ℂ) - z) / Complex.Gamma ((n : ℂ) - z)) := by rfl

/-- Exact scaling factorization relating `θ_n(z) / n` to `R_{n,k}(z)` and
`θ_{n - k - 1}(z - 1)` when `k + 1 ≤ n` and `Γ(n - k - z) ≠ 0`. -/
theorem mehlerHeineTheta_div_mul_descFactorial_eq (κ : ℂ) {k n : ℕ} (hkn : k + 1 ≤ n)
    {z : ℂ} (hG : Complex.Gamma ((n : ℂ) - (k : ℂ) - z) ≠ 0) :
    (mehlerHeineTheta κ n z / (n : ℂ)) * (n.descFactorial (k + 1) : ℂ) =
      κ ^ (k + 1) * gammaPerturbationRatio k n z *
        mehlerHeineTheta κ (n - (k + 1)) (z - 1) := by
  rw [mehlerHeineTheta_def, mehlerHeineTheta_def, gammaPerturbationRatio_def]
  have hpow : κ ^ n = κ ^ (k + 1) * κ ^ (n - (k + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have harg : ((n - (k + 1) : ℕ) : ℂ) - (z - 1) = (n : ℂ) - (k : ℂ) - z := by
    rw [Nat.cast_sub hkn]; push_cast; ring
  rw [hpow, harg]
  field_simp [hG]

/-- Locally uniform convergence `R_{n,k}(z) → 1` on `ℂ` as `n → ∞`, proved from the uniform
Gamma-ratio expansion `\label{lem:gammaratio}`. -/
theorem tendstoLocallyUniformlyOn_gammaPerturbationRatio (k : ℕ) :
    TendstoLocallyUniformlyOn (gammaPerturbationRatio k) (fun _ ↦ (1 : ℂ)) atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set M₀ : ℝ := max R 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hKM : ∀ z ∈ K, ‖z‖ ≤ M₀ := fun z hz ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz : ‖z‖ ≤ R).trans
      (le_max_left _ _)
  let K_a : Set ℂ := (fun z : ℂ ↦ -(k : ℂ) - z) '' K
  let K_b : Set ℂ := (fun z : ℂ ↦ -z) '' K
  have hKa : IsCompact K_a := hK.image (continuous_const.sub continuous_id)
  have hKb : IsCompact K_b := hK.image continuous_neg
  obtain ⟨N₀, C, hC, hgam⟩ := exists_norm_Gamma_div_Gamma_div_cpow_sub_second_order_le hKa hKb
  set M_u : ℝ := (k : ℝ) * ((k : ℝ) + 2 * M₀ + 1) / 2
  have hMu : 0 ≤ M_u := by positivity
  have hGamma_unif : TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (n : ℂ) ^ k * (Complex.Gamma ((n : ℂ) - (k : ℂ) - z) / Complex.Gamma ((n : ℂ) - z)))
      (fun _ ↦ (1 : ℂ)) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hbound_ev : ∀ᶠ n : ℕ in atTop, C / (n : ℝ) ^ 2 + M_u / (n : ℝ) < ε :=
      (tendsto_rpow_or_div_inv_zero (C := C) (M := M_u)).eventually (gt_mem_nhds hε)
    filter_upwards [hbound_ev, eventually_ge_atTop (max N₀ 1)] with n hbd hn z hz
    have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set a : ℂ := -(k : ℂ) - z
    set b : ℂ := -z
    have ha_mem : a ∈ K_a := ⟨z, hz, rfl⟩
    have hb_mem : b ∈ K_b := ⟨z, hz, rfl⟩
    have hmain := hgam n hn₀ a ha_mem b hb_mem
    have hab_sub : a - b = -(k : ℂ) := by simp only [a, b]; ring
    have hab_add : a + b - 1 = -(k : ℂ) - 2 * z - 1 := by simp only [a, b]; ring
    have hcpow : (n : ℂ) ^ (a - b) = ((n : ℂ) ^ k)⁻¹ := by
      rw [hab_sub, Complex.cpow_neg, Complex.cpow_natCast]
    have harg1 : (n : ℂ) + a = (n : ℂ) - (k : ℂ) - z := by simp only [a]; ring
    have harg2 : (n : ℂ) + b = (n : ℂ) - z := by simp only [b]; ring
    rw [harg1, harg2, hcpow, div_inv_eq_mul, mul_comm _ ((n : ℂ) ^ k)] at hmain
    set u : ℂ := (a - b) * (a + b - 1) / (2 * (n : ℂ))
    have hu_bound : ‖u‖ ≤ M_u / (n : ℝ) := by
      have hnorm_sum : ‖-(k : ℂ) - 2 * z - 1‖ ≤ (k : ℝ) + 2 * M₀ + 1 := by
        have h1 := norm_sub_le (-(k : ℂ) - 2 * z) 1
        have h2 := norm_sub_le (-(k : ℂ)) (2 * z)
        rw [norm_one] at h1
        rw [norm_neg, Complex.norm_natCast, norm_mul, Complex.norm_ofNat] at h2
        linarith [hKM z hz]
      rw [norm_div, norm_mul, hab_sub, hab_add, norm_neg, Complex.norm_natCast, norm_mul,
        Complex.norm_ofNat, Complex.norm_natCast]
      calc (k : ℝ) * ‖-(k : ℂ) - 2 * z - 1‖ / (2 * (n : ℝ))
          ≤ (k : ℝ) * ((k : ℝ) + 2 * M₀ + 1) / (2 * (n : ℝ)) := by gcongr
        _ = M_u / (n : ℝ) := by simp only [M_u]; ring
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖(n : ℂ) ^ k * (Complex.Gamma ((n : ℂ) - (k : ℂ) - z) / Complex.Gamma ((n : ℂ) - z)) -
            1‖
        = ‖((n : ℂ) ^ k * (Complex.Gamma ((n : ℂ) - (k : ℂ) - z) / Complex.Gamma ((n : ℂ) - z)) -
            (1 + u)) + u‖ := by ring_nf
      _ ≤ ‖(n : ℂ) ^ k * (Complex.Gamma ((n : ℂ) - (k : ℂ) - z) / Complex.Gamma ((n : ℂ) - z)) -
            (1 + u)‖ + ‖u‖ := norm_add_le _ _
      _ ≤ C / (n : ℝ) ^ 2 + M_u / (n : ℝ) := add_le_add hmain hu_bound
      _ < ε := hbd
  have hDesc_unif : TendstoUniformlyOn
      (fun (n : ℕ) (_ : ℂ) ↦ (n.descFactorial (k + 1) : ℂ) / (n : ℂ) ^ (k + 1))
      (fun _ ↦ (1 : ℂ)) atTop K :=
    (tendsto_descFactorial_div_pow (k + 1)).tendstoUniformlyOn_const K
  have hprod := tendstoUniformlyOn_mul_const_one hDesc_unif hGamma_unif
  refine hprod.congr ?_
  filter_upwards [eventually_ge_atTop 1] with n hn z _
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only
  simp only [gammaPerturbationRatio_def, pow_succ]
  field_simp [hn_ne]

/-- Locally uniform Mehler--Heine limit for the scaled mixed difference
`(θ_n(z) / n) ∇ Δ^k C_n^μ(z)`: it converges locally uniformly on `ℂ` to
`(-1)^{k + 1} φ_C(z - 1)`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwd_fwd_monicCharlier (μ : ℝ) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta (-1 : ℂ) n z / (n : ℂ)) *
          backwardDiff (1 : ℂ)
            (fun w ↦ (fwdDiff (1 : ℂ))^[k] (fun t ↦ (monicCharlier (μ : ℂ) n).eval t) w) z)
      (fun z ↦ (-1 : ℂ) ^ (k + 1) * charlierPhi μ (z - 1)) atTop univ := by
  have hshift := tendstoLocallyUniformlyOn_comp_sub_nat_shift
    (tendstoLocallyUniformlyOn_mehlerHeine_monicCharlier μ) (k + 1)
  have hcomp : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta (-1 : ℂ) (n - (k + 1)) (z - 1) *
          (monicCharlier (μ : ℂ) (n - (k + 1))).eval (z - 1))
      (fun z ↦ charlierPhi μ (z - 1)) atTop univ :=
    hshift.comp (fun z : ℂ ↦ z - 1) (mapsTo_univ _ _)
      (continuous_id.sub continuous_const).continuousOn
  have hcont_phi : Continuous (fun z : ℂ ↦ charlierPhi μ (z - 1)) :=
    (differentiable_charlierPhi μ).continuous.comp (continuous_id.sub continuous_const)
  have hscaled := tendstoLocallyUniformlyOn_const_mul_left ((-1 : ℂ) ^ (k + 1)) hcomp hcont_phi
  have hprod := (hscaled.mul₀ (tendstoLocallyUniformlyOn_gammaPerturbationRatio k)
    (continuous_const.mul hcont_phi).continuousOn continuousOn_const).congr_right
      fun z _ ↦ mul_one _
  refine tendstoLocallyUniformlyOn_of_eventually_eqOn_compact hprod fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨N, hN⟩ := exists_nat_gt (R + (k : ℝ) + 1)
  filter_upwards [eventually_ge_atTop (max N (k + 1))] with n hn z hz
  have hn_N : N ≤ n := le_trans (le_max_left _ _) hn
  have hkn : k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  have hre_pos : 0 < ((n : ℂ) - (k : ℂ) - z).re := by
    have hz_re : z.re ≤ R := (Complex.re_le_norm z).trans hzR
    have hn_gt : R + (k : ℝ) + 1 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn_N)
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have hG : Complex.Gamma ((n : ℂ) - (k : ℂ) - z) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congr_arg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  simp only [Pi.mul_apply]
  rw [backwardDiff_fwdDiff_iter_eval_monicCharlier,
    ← mul_assoc (mehlerHeineTheta (-1 : ℂ) n z / (n : ℂ)) (n.descFactorial (k + 1) : ℂ),
    mehlerHeineTheta_div_mul_descFactorial_eq (-1 : ℂ) hkn hG]
  ring

/-- Locally uniform Mehler--Heine limit for the scaled mixed difference
`(θ_n(z) / n) ∇ Δ^k M_n^{γ,μ}(z)`: it converges locally uniformly on `ℂ` to
`(-1)^{k + 1} φ_M(z - 1)`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwd_fwd_monicMeixner (γ : ℝ) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z / (n : ℂ)) *
          backwardDiff (1 : ℂ)
            (fun w ↦ (fwdDiff (1 : ℂ))^[k] (fun t ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval t) w)
            z)
      (fun z ↦ (-1 : ℂ) ^ (k + 1) * meixnerPhi γ μ (z - 1)) atTop univ := by
  have hshift := tendstoLocallyUniformlyOn_comp_sub_nat_shift
    (tendstoLocallyUniformlyOn_mehlerHeine_monicMeixner (γ + ((k + 1 : ℕ) : ℝ)) hμ0 hμ1) (k + 1)
  have hcomp : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) (n - (k + 1)) (z - 1) *
          (monicMeixner ℂ ((γ + ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) (μ : ℂ) (n - (k + 1))).eval
            (z - 1))
      (fun z ↦ meixnerPhi (γ + ((k + 1 : ℕ) : ℝ)) μ (z - 1)) atTop univ :=
    hshift.comp (fun z : ℂ ↦ z - 1) (mapsTo_univ _ _)
      (continuous_id.sub continuous_const).continuousOn
  have hcont_shift :
      Continuous (fun z : ℂ ↦ meixnerPhi (γ + ((k + 1 : ℕ) : ℝ)) μ (z - 1)) :=
    (differentiable_meixnerPhi hμ1 _).continuous.comp (continuous_id.sub continuous_const)
  have hcont_lim : Continuous (fun z : ℂ ↦ (-1 : ℂ) ^ (k + 1) * meixnerPhi γ μ (z - 1)) :=
    continuous_const.mul ((differentiable_meixnerPhi hμ1 γ).continuous.comp
      (continuous_id.sub continuous_const))
  have hscaled := (tendstoLocallyUniformlyOn_const_mul_left (((μ - 1 : ℝ) : ℂ) ^ (k + 1))
    hcomp hcont_shift).congr_right fun z _ ↦ mul_meixnerPhi_add_natCast hμ1 γ (k + 1) (z - 1)
  have hprod := (hscaled.mul₀ (tendstoLocallyUniformlyOn_gammaPerturbationRatio k)
    hcont_lim.continuousOn continuousOn_const).congr_right fun z _ ↦ mul_one _
  refine tendstoLocallyUniformlyOn_of_eventually_eqOn_compact hprod fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨N, hN⟩ := exists_nat_gt (R + (k : ℝ) + 1)
  filter_upwards [eventually_ge_atTop (max N (k + 1))] with n hn z hz
  have hn_N : N ≤ n := le_trans (le_max_left _ _) hn
  have hkn : k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  have hre_pos : 0 < ((n : ℂ) - (k : ℂ) - z).re := by
    have hz_re : z.re ≤ R := (Complex.re_le_norm z).trans hzR
    have hn_gt : R + (k : ℝ) + 1 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn_N)
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have hG : Complex.Gamma ((n : ℂ) - (k : ℂ) - z) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congr_arg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  simp only [Pi.mul_apply]
  rw [backwardDiff_fwdDiff_iter_eval_monicMeixner,
    ← mul_assoc (mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z / (n : ℂ))
      (n.descFactorial (k + 1) : ℂ),
    mehlerHeineTheta_div_mul_descFactorial_eq ((μ - 1 : ℝ) : ℂ) hkn hG]
  ring

end ForwardPerturbation

/-! ### Main Forward-Difference Theorem (`thm:mh-diff`) -/

section MassModifiedForward

/-- **Theorem 4.1 (Forward Mehler--Heine formula for mass-modified Charlier polynomials)**: for
fixed `k : ℕ`, `A ≥ 0`, and `μ : ℝ`, locally uniformly in `z ∈ ℂ`,
`θ_n(z) Δ^k C_n^{μ,A}(z) → (-1)^k φ_C(z)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_uvarovCharlier (μ : ℝ)
    {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta (-1 : ℂ) n z *
          (fwdDiff (1 : ℂ))^[k] (fun w ↦ (uvarovCharlierC μ A n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * charlierPhi μ z) atTop univ := by
  have hclass := tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_monicCharlier μ k
  have hcont : Continuous (fun z : ℂ ↦ (-1 : ℂ) ^ (k + 1) * charlierPhi μ (z - 1)) :=
    continuous_const.mul ((differentiable_charlierPhi μ).continuous.comp
      (continuous_id.sub continuous_const))
  have hpert := tendstoLocallyUniformlyOn_scalar_mul_zero
    (tendsto_natCast_mul_charlierUvarovCoeff μ hA)
    (tendstoLocallyUniformlyOn_mehlerHeine_bwd_fwd_monicCharlier μ k) hcont
  have hsum := (tendstoLocallyUniformlyOn_add_univ hclass hpert).congr_right
    fun z _ ↦ add_zero _
  refine tendstoLocallyUniformlyOn_of_eventually_eqOn_compact hsum fun K _ ↦ ?_
  filter_upwards [eventually_ge_atTop 1] with n hn z _
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only
  rw [fwdDiff_iter_eval_uvarovCharlierC, mul_add]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp [hn_ne]

/-- **Theorem 4.1 (Forward Mehler--Heine formula for mass-modified Meixner polynomials)**: for
fixed `k : ℕ`, `A ≥ 0`, `γ > 0`, and `0 < μ < 1`, locally uniformly in
`z ∈ ℂ`, `θ_n(z) Δ^k M_n^{γ,μ,A}(z) → (-1)^k φ_M(z)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_uvarovMeixner (γ : ℝ) (hγ : 0 < γ)
    {μ A : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hA : 0 ≤ A) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z *
          (fwdDiff (1 : ℂ))^[k] (fun w ↦ (uvarovMeixnerC γ μ A n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * meixnerPhi γ μ z) atTop univ := by
  have hclass := tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_monicMeixner γ hμ0 hμ1 k
  have hcont : Continuous (fun z : ℂ ↦ (-1 : ℂ) ^ (k + 1) * meixnerPhi γ μ (z - 1)) :=
    continuous_const.mul ((differentiable_meixnerPhi hμ1 γ).continuous.comp
      (continuous_id.sub continuous_const))
  have hpert := tendstoLocallyUniformlyOn_scalar_mul_zero
    (tendsto_natCast_mul_meixnerUvarovCoeff hγ hμ0 hμ1 hA)
    (tendstoLocallyUniformlyOn_mehlerHeine_bwd_fwd_monicMeixner γ hμ0 hμ1 k) hcont
  have hsum := (tendstoLocallyUniformlyOn_add_univ hclass hpert).congr_right
    fun z _ ↦ add_zero _
  refine tendstoLocallyUniformlyOn_of_eventually_eqOn_compact hsum fun K _ ↦ ?_
  filter_upwards [eventually_ge_atTop 1] with n hn z _
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only
  rw [fwdDiff_iter_eval_uvarovMeixnerC, mul_add]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp [hn_ne]

/-- Specialization `k = 0` of Theorem 4.1 for mass-modified Charlier polynomials:
`θ_n(z) C_n^{μ,A}(z) → φ_C(z)` locally uniformly on `ℂ`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_uvarovCharlier (μ : ℝ)
    {A : ℝ} (hA : 0 ≤ A) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta (-1 : ℂ) n z * (uvarovCharlierC μ A n).eval z)
      (charlierPhi μ) atTop univ := by
  simpa only [Function.iterate_zero, id_eq, pow_zero, one_mul] using
    tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_uvarovCharlier μ hA 0

/-- Specialization `k = 0` of Theorem 4.1 for mass-modified Meixner polynomials:
`θ_n(z) M_n^{γ,μ,A}(z) → φ_M(z)` locally uniformly on `ℂ`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_uvarovMeixner (γ : ℝ) (hγ : 0 < γ)
    {μ A : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hA : 0 ≤ A) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z * (uvarovMeixnerC γ μ A n).eval z)
      (meixnerPhi γ μ) atTop univ := by
  simpa only [Function.iterate_zero, id_eq, pow_zero, one_mul] using
    tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_uvarovMeixner γ hγ hμ0 hμ1 hA 0

/-- Specialization `k = 1` of Theorem 4.1 for mass-modified Charlier polynomials:
`θ_n(z) Δ C_n^{μ,A}(z) → -φ_C(z)` locally uniformly on `ℂ`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_one_uvarovCharlier (μ : ℝ)
    {A : ℝ} (hA : 0 ≤ A) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta (-1 : ℂ) n z *
          fwdDiff (1 : ℂ) (fun w ↦ (uvarovCharlierC μ A n).eval w) z)
      (fun z ↦ -charlierPhi μ z) atTop univ := by
  simpa only [Function.iterate_one, pow_one, neg_one_mul] using
    tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_uvarovCharlier μ hA 1

/-- Specialization `k = 1` of Theorem 4.1 for mass-modified Meixner polynomials:
`θ_n(z) Δ M_n^{γ,μ,A}(z) → -φ_M(z)` locally uniformly on `ℂ`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_one_uvarovMeixner (γ : ℝ) (hγ : 0 < γ)
    {μ A : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hA : 0 ≤ A) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z *
          fwdDiff (1 : ℂ) (fun w ↦ (uvarovMeixnerC γ μ A n).eval w) z)
      (fun z ↦ -meixnerPhi γ μ z) atTop univ := by
  simpa only [Function.iterate_one, pow_one, neg_one_mul] using
    tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_uvarovMeixner γ hγ hμ0 hμ1 hA 1

end MassModifiedForward

/-! ### Backward-Difference Splitting and Main Backward Theorem (`thm:mh-nablak`) -/

section MassModifiedBackward

/-- Polynomial-level backward-difference splitting for endpoint Uvarov-modified Charlier
polynomials: `∇^k C_n^{μ,A} = ∇^k C_n^μ + D_n ∇^{k + 1} C_n^μ`. -/
theorem bwdDiffPoly_iter_uvarovCharlierC (μ A : ℝ) (k n : ℕ) :
    bwdDiffPoly^[k] (uvarovCharlierC μ A n) =
      bwdDiffPoly^[k] (monicCharlier (μ : ℂ) n) +
        C (charlierUvarovCoeff μ A n : ℂ) *
          bwdDiffPoly^[k + 1] (monicCharlier (μ : ℂ) n) := by
  rw [uvarovCharlierC_eq_add_bwdDiff, bwdDiffPoly_iter_add, bwdDiffPoly_iter_C_mul,
    Function.iterate_succ_apply]

/-- Polynomial-level backward-difference splitting for endpoint Uvarov-modified Meixner
polynomials: `∇^k M_n^{γ,μ,A} = ∇^k M_n^{γ,μ} + B_n ∇^{k + 1} M_n^{γ,μ}`. -/
theorem bwdDiffPoly_iter_uvarovMeixnerC (γ μ A : ℝ) (k n : ℕ) :
    bwdDiffPoly^[k] (uvarovMeixnerC γ μ A n) =
      bwdDiffPoly^[k] (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n) +
        C (meixnerUvarovCoeff γ μ A n : ℂ) *
          bwdDiffPoly^[k + 1] (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n) := by
  rw [uvarovMeixnerC_eq_add_bwdDiff, bwdDiffPoly_iter_add, bwdDiffPoly_iter_C_mul,
    Function.iterate_succ_apply]

/-- Pointwise backward-difference splitting `\label{eq:nablak-split}` for `C_n^{μ,A}`:
`∇^k C_n^{μ,A}(z) = ∇^k C_n^μ(z) + D_n ∇^{k + 1} C_n^μ(z)`. -/
theorem backwardDiff_iter_eval_uvarovCharlierC (μ A : ℝ) (k n : ℕ) (z : ℂ) :
    (backwardDiff (1 : ℂ))^[k] (fun w ↦ (uvarovCharlierC μ A n).eval w) z =
      (backwardDiff (1 : ℂ))^[k] (fun w ↦ (monicCharlier (μ : ℂ) n).eval w) z +
        (charlierUvarovCoeff μ A n : ℂ) *
          (backwardDiff (1 : ℂ))^[k + 1] (fun w ↦ (monicCharlier (μ : ℂ) n).eval w) z := by
  have h := congrArg (eval z) (bwdDiffPoly_iter_uvarovCharlierC μ A k n)
  simpa only [eval_bwdDiffPoly_iter, eval_add, eval_mul, eval_C] using h

/-- Pointwise backward-difference splitting `\label{eq:nablak-split}` for `M_n^{γ,μ,A}`:
`∇^k M_n^{γ,μ,A}(z) = ∇^k M_n^{γ,μ}(z) + B_n ∇^{k + 1} M_n^{γ,μ}(z)`. -/
theorem backwardDiff_iter_eval_uvarovMeixnerC (γ μ A : ℝ) (k n : ℕ) (z : ℂ) :
    (backwardDiff (1 : ℂ))^[k] (fun w ↦ (uvarovMeixnerC γ μ A n).eval w) z =
      (backwardDiff (1 : ℂ))^[k] (fun w ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval w) z +
        (meixnerUvarovCoeff γ μ A n : ℂ) *
          (backwardDiff (1 : ℂ))^[k + 1] (fun w ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval w) z := by
  have h := congrArg (eval z) (bwdDiffPoly_iter_uvarovMeixnerC γ μ A k n)
  simpa only [eval_bwdDiffPoly_iter, eval_add, eval_mul, eval_C] using h

/-- Explicit reciprocal-Gamma identity for the Charlier backward Mehler--Heine limit profile:
`(-1)^k φ_C(z - k) = (-1)^k e^μ / Γ(k - z)`. -/
theorem charlierBackwardLimit_eq_exp_div_Gamma (μ : ℝ) (k : ℕ) (z : ℂ) :
    (-1 : ℂ) ^ k * charlierPhi μ (z - (k : ℂ)) =
      (-1 : ℂ) ^ k * (((Real.exp μ : ℝ) : ℂ) / Complex.Gamma ((k : ℂ) - z)) := by
  rw [charlierPhi_def, show -(z - (k : ℂ)) = (k : ℂ) - z by ring]

/-- Explicit reciprocal-Gamma identity for the Meixner backward Mehler--Heine limit profile:
`(-1)^k φ_M(z - k) = (-1)^k / ((1 - μ)^{γ + z - k} Γ(k - z))`. -/
theorem meixnerBackwardLimit_eq_div_Gamma (γ μ : ℝ) (k : ℕ) (z : ℂ) :
    (-1 : ℂ) ^ k * meixnerPhi γ μ (z - (k : ℂ)) =
      (-1 : ℂ) ^ k *
        ((((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + z - (k : ℂ)) * Complex.Gamma ((k : ℂ) - z))⁻¹) := by
  rw [meixnerPhi_def, show (γ : ℂ) + (z - (k : ℂ)) = (γ : ℂ) + z - (k : ℂ) by ring,
    show -(z - (k : ℂ)) = (k : ℂ) - z by ring]

/-- Exact backward perturbation cancellation identity for Charlier (`k + 1 ≤ n`):
`(D_n θ_n(z) / [n]_k) ∇^{k + 1} C_n^μ(z) =
  (n - k) D_n (-1)^{k + 1} θ_{n - k - 1}(z - k - 1) C_{n - k - 1}^μ(z - k - 1)`. -/
theorem charlierUvarovCoeff_mul_theta_div_descFactorial_bwdDiff_succ (μ A : ℝ) {k n : ℕ}
    (hkn : k + 1 ≤ n) (z : ℂ) :
    (charlierUvarovCoeff μ A n : ℂ) *
        ((mehlerHeineTheta (-1 : ℂ) n z / (n.descFactorial k : ℂ)) *
          (backwardDiff (1 : ℂ))^[k + 1] (fun w ↦ (monicCharlier (μ : ℂ) n).eval w) z) =
      (((n - k : ℕ) : ℝ) * charlierUvarovCoeff μ A n : ℂ) *
        ((-1 : ℂ) ^ (k + 1) *
          (mehlerHeineTheta (-1 : ℂ) (n - (k + 1)) (z - ((k + 1 : ℕ) : ℂ)) *
            (monicCharlier (μ : ℂ) (n - (k + 1))).eval (z - ((k + 1 : ℕ) : ℂ)))) := by
  rw [div_descFactorial_mul_eq_sub_natCast_mul_div_succ hkn,
    mehlerHeineTheta_div_descFactorial_mul_bwdDiff_monicCharlier μ hkn z]
  simp only [Complex.ofReal_natCast]
  ring

/-- Exact backward perturbation cancellation identity for Meixner (`k + 1 ≤ n`):
`(B_n θ_n(z) / [n]_k) ∇^{k + 1} M_n^{γ,μ}(z) =
  (n - k) B_n (μ - 1)^{k + 1} θ_{n - k - 1}(z - k - 1) M_{n - k - 1}^{γ + k + 1, μ}(z - k - 1)`. -/
theorem meixnerUvarovCoeff_mul_theta_div_descFactorial_bwdDiff_succ (γ μ A : ℝ) {k n : ℕ}
    (hkn : k + 1 ≤ n) (z : ℂ) :
    (meixnerUvarovCoeff γ μ A n : ℂ) *
        ((mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z / (n.descFactorial k : ℂ)) *
          (backwardDiff (1 : ℂ))^[k + 1]
            (fun w ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval w) z) =
      (((n - k : ℕ) : ℝ) * meixnerUvarovCoeff γ μ A n : ℂ) *
        (((μ - 1 : ℝ) : ℂ) ^ (k + 1) *
          (mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) (n - (k + 1)) (z - ((k + 1 : ℕ) : ℂ)) *
            (monicMeixner ℂ ((γ + ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) (μ : ℂ) (n - (k + 1))).eval
              (z - ((k + 1 : ℕ) : ℂ)))) := by
  rw [div_descFactorial_mul_eq_sub_natCast_mul_div_succ hkn,
    mehlerHeineTheta_div_descFactorial_mul_bwdDiff_monicMeixner γ μ hkn z]
  simp only [Complex.ofReal_natCast]
  ring

/-- **Theorem 4.2 (Backward Mehler--Heine formula for mass-modified Charlier polynomials)**: for
fixed `k : ℕ`, `A ≥ 0`, and `μ : ℝ`, locally uniformly in `z ∈ ℂ`,
`(θ_n(z) / [n]_k) ∇^k C_n^{μ,A}(z) → (-1)^k φ_C(z - k)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovCharlier (μ : ℝ)
    {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta (-1 : ℂ) n z / (n.descFactorial k : ℂ)) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (uvarovCharlierC μ A n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * charlierPhi μ (z - (k : ℂ))) atTop univ := by
  have hclass := tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_monicCharlier μ k
  have hsucc := tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_monicCharlier μ (k + 1)
  have hcont :
      Continuous (fun z : ℂ ↦ (-1 : ℂ) ^ (k + 1) * charlierPhi μ (z - ((k + 1 : ℕ) : ℂ))) :=
    continuous_const.mul ((differentiable_charlierPhi μ).continuous.comp
      (continuous_id.sub continuous_const))
  have hpert := tendstoLocallyUniformlyOn_scalar_mul_zero
    (tendsto_sub_natCast_mul_charlierCoeff μ hA k) hsucc hcont
  have hsum := (tendstoLocallyUniformlyOn_add_univ hclass hpert).congr_right
    fun z _ ↦ add_zero _
  refine tendstoLocallyUniformlyOn_of_eventually_eqOn_compact hsum fun K _ ↦ ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hkn z _
  dsimp only
  rw [backwardDiff_iter_eval_uvarovCharlierC, mul_add]
  congr 1
  rw [mul_left_comm, div_descFactorial_mul_eq_sub_natCast_mul_div_succ hkn]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

/-- **Theorem 4.2 (Backward Mehler--Heine formula for mass-modified Meixner polynomials)**: for
fixed `k : ℕ`, `A ≥ 0`, `γ > 0`, and `0 < μ < 1`, locally uniformly
in `z ∈ ℂ`, `(θ_n(z) / [n]_k) ∇^k M_n^{γ,μ,A}(z) → (-1)^k φ_M(z - k)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovMeixner (γ : ℝ)
    (hγ : 0 < γ) {μ A : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hA : 0 ≤ A) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z / (n.descFactorial k : ℂ)) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (uvarovMeixnerC γ μ A n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * meixnerPhi γ μ (z - (k : ℂ))) atTop univ := by
  have hclass :=
    tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_monicMeixner γ hμ0 hμ1 k
  have hsucc :=
    tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_monicMeixner γ hμ0 hμ1 (k + 1)
  have hcont :
      Continuous (fun z : ℂ ↦ (-1 : ℂ) ^ (k + 1) * meixnerPhi γ μ (z - ((k + 1 : ℕ) : ℂ))) :=
    continuous_const.mul ((differentiable_meixnerPhi hμ1 γ).continuous.comp
      (continuous_id.sub continuous_const))
  have hpert := tendstoLocallyUniformlyOn_scalar_mul_zero
    (tendsto_sub_natCast_mul_meixnerCoeff hγ hμ0 hμ1 hA k) hsucc hcont
  have hsum := (tendstoLocallyUniformlyOn_add_univ hclass hpert).congr_right
    fun z _ ↦ add_zero _
  refine tendstoLocallyUniformlyOn_of_eventually_eqOn_compact hsum fun K _ ↦ ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hkn z _
  dsimp only
  rw [backwardDiff_iter_eval_uvarovMeixnerC, mul_add]
  congr 1
  rw [mul_left_comm, div_descFactorial_mul_eq_sub_natCast_mul_div_succ hkn]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

/-- Explicit reciprocal-Gamma form of Theorem 4.2 for mass-modified Charlier polynomials:
`(θ_n(z) / [n]_k) ∇^k C_n^{μ,A}(z) → (-1)^k e^μ / Γ(k - z)`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovCharlier_explicit
    (μ : ℝ) {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta (-1 : ℂ) n z / (n.descFactorial k : ℂ)) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (uvarovCharlierC μ A n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * (((Real.exp μ : ℝ) : ℂ) / Complex.Gamma ((k : ℂ) - z)))
      atTop univ :=
  (tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovCharlier μ hA k).congr_right
    fun z _ ↦ charlierBackwardLimit_eq_exp_div_Gamma μ k z

/-- Explicit reciprocal-Gamma form of Theorem 4.2 for mass-modified Meixner polynomials:
`(θ_n(z) / [n]_k) ∇^k M_n^{γ,μ,A}(z) → (-1)^k / ((1 - μ)^{γ + z - k} Γ(k - z))`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovMeixner_explicit
    (γ : ℝ) (hγ : 0 < γ) {μ A : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hA : 0 ≤ A) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z / (n.descFactorial k : ℂ)) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (uvarovMeixnerC γ μ A n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k *
        ((((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + z - (k : ℂ)) * Complex.Gamma ((k : ℂ) - z))⁻¹))
      atTop univ :=
  (tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovMeixner γ hγ hμ0 hμ1 hA k
    ).congr_right fun z _ ↦ meixnerBackwardLimit_eq_div_Gamma γ μ k z

/-- Power-normalised backward Mehler--Heine formula for mass-modified Charlier polynomials:
`(θ_n(z) / n^k) ∇^k C_n^{μ,A}(z) → (-1)^k φ_C(z - k)` locally uniformly on `ℂ`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_uvarovCharlier (μ : ℝ)
    {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta (-1 : ℂ) n z / (n : ℂ) ^ k) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (uvarovCharlierC μ A n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * charlierPhi μ (z - (k : ℂ))) atTop univ := by
  have hdesc := tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovCharlier μ hA k
  have hrat : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (_ : ℂ) ↦ (n.descFactorial k : ℂ) / (n : ℂ) ^ k)
      (fun _ ↦ (1 : ℂ)) atTop univ :=
    ((tendsto_descFactorial_div_pow k).tendstoUniformlyOn_const univ).tendstoLocallyUniformlyOn
  have hcont : Continuous (fun z : ℂ ↦ (-1 : ℂ) ^ k * charlierPhi μ (z - (k : ℂ))) :=
    continuous_const.mul ((differentiable_charlierPhi μ).continuous.comp
      (continuous_id.sub continuous_const))
  have hmul := (hrat.mul₀ hdesc continuousOn_const hcont.continuousOn).congr_right
    fun z _ ↦ one_mul _
  refine tendstoLocallyUniformlyOn_of_eventually_eqOn_compact hmul fun K _ ↦ ?_
  filter_upwards [eventually_ge_atTop k] with n hkn z _
  have hnd : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'
  simp only [Pi.mul_apply]
  field_simp [hnd]

/-- Power-normalised backward Mehler--Heine formula for mass-modified Meixner polynomials:
`(θ_n(z) / n^k) ∇^k M_n^{γ,μ,A}(z) → (-1)^k φ_M(z - k)` locally uniformly on `ℂ`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_uvarovMeixner (γ : ℝ) (hγ : 0 < γ)
    {μ A : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hA : 0 ≤ A) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z / (n : ℂ) ^ k) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (uvarovMeixnerC γ μ A n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * meixnerPhi γ μ (z - (k : ℂ))) atTop univ := by
  have hdesc :=
    tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovMeixner γ hγ hμ0 hμ1 hA k
  have hrat : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (_ : ℂ) ↦ (n.descFactorial k : ℂ) / (n : ℂ) ^ k)
      (fun _ ↦ (1 : ℂ)) atTop univ :=
    ((tendsto_descFactorial_div_pow k).tendstoUniformlyOn_const univ).tendstoLocallyUniformlyOn
  have hcont : Continuous (fun z : ℂ ↦ (-1 : ℂ) ^ k * meixnerPhi γ μ (z - (k : ℂ))) :=
    continuous_const.mul ((differentiable_meixnerPhi hμ1 γ).continuous.comp
      (continuous_id.sub continuous_const))
  have hmul := (hrat.mul₀ hdesc continuousOn_const hcont.continuousOn).congr_right
    fun z _ ↦ one_mul _
  refine tendstoLocallyUniformlyOn_of_eventually_eqOn_compact hmul fun K _ ↦ ?_
  filter_upwards [eventually_ge_atTop k] with n hkn z _
  have hnd : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'
  simp only [Pi.mul_apply]
  field_simp [hnd]

/-- First-order (`k = 1`) backward Mehler--Heine formula for mass-modified Charlier polynomials:
`(θ_n(z) / n) ∇ C_n^{μ,A}(z) → -φ_C(z - 1)` locally uniformly on `ℂ`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_one_uvarovCharlier (μ : ℝ)
    {A : ℝ} (hA : 0 ≤ A) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta (-1 : ℂ) n z / (n : ℂ)) *
          backwardDiff (1 : ℂ) (fun w ↦ (uvarovCharlierC μ A n).eval w) z)
      (fun z ↦ -charlierPhi μ (z - 1)) atTop univ := by
  simpa only [Function.iterate_one, pow_one, neg_one_mul, Nat.cast_one, Nat.descFactorial_one] using
    tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovCharlier μ hA 1

/-- First-order (`k = 1`) backward Mehler--Heine formula for mass-modified Meixner polynomials:
`(θ_n(z) / n) ∇ M_n^{γ,μ,A}(z) → -φ_M(z - 1)` locally uniformly on `ℂ`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_one_uvarovMeixner (γ : ℝ) (hγ : 0 < γ)
    {μ A : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hA : 0 ≤ A) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z / (n : ℂ)) *
          backwardDiff (1 : ℂ) (fun w ↦ (uvarovMeixnerC γ μ A n).eval w) z)
      (fun z ↦ -meixnerPhi γ μ (z - 1)) atTop univ := by
  simpa only [Function.iterate_one, pow_one, neg_one_mul, Nat.cast_one, Nat.descFactorial_one] using
    tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovMeixner γ hγ hμ0 hμ1 hA 1

end MassModifiedBackward

/-! ### Unified `DiscreteFamily` Formulations -/

section UnifiedMassModified

/-- Complex-coefficient endpoint Uvarov-modified polynomial `P_n^A ∈ ℂ[X]` for a
`DiscreteFamily`. -/
noncomputable def uvarovDiscretePolyC (fam : DiscreteFamily) (γ μ A : ℝ) (n : ℕ) : ℂ[X] :=
  match fam with
  | .charlier => uvarovCharlierC μ A n
  | .meixner => uvarovMeixnerC γ μ A n

@[simp, grind =]
theorem uvarovDiscretePolyC_charlier (γ μ A : ℝ) (n : ℕ) :
    uvarovDiscretePolyC .charlier γ μ A n = uvarovCharlierC μ A n := by rfl

@[simp, grind =]
theorem uvarovDiscretePolyC_meixner (γ μ A : ℝ) (n : ℕ) :
    uvarovDiscretePolyC .meixner γ μ A n = uvarovMeixnerC γ μ A n := by rfl

/-- **Unified Theorem 4.1**: for either Uvarov-modified family `fam : DiscreteFamily`,
`A ≥ 0`, `k : ℕ`, and (`fam = .meixner → γ > 0 ∧ 0 < μ < 1`), locally uniformly in `z ∈ ℂ`,
`θ_n(z) Δ^k P_n^A(z) → (-1)^k φ(z)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_unifiedFwd_uvarov (fam : DiscreteFamily)
    (γ : ℝ) (hγ : fam = .meixner → 0 < γ) {μ A : ℝ} (hμ0 : fam = .meixner → 0 < μ)
    (hμ1 : fam = .meixner → μ < 1) (hA : 0 ≤ A) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta (discreteFamilyKappa fam μ) n z *
          (fwdDiff (1 : ℂ))^[k] (fun w ↦ (uvarovDiscretePolyC fam γ μ A n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * discreteFamilyPhi fam γ μ z) atTop univ := by
  cases fam
  · simpa only [discreteFamilyKappa_charlier, uvarovDiscretePolyC_charlier,
      discreteFamilyPhi_charlier] using
      tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_uvarovCharlier μ hA k
  · simpa only [discreteFamilyKappa_meixner, uvarovDiscretePolyC_meixner,
      discreteFamilyPhi_meixner] using
      tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_uvarovMeixner γ (hγ rfl) (hμ0 rfl)
        (hμ1 rfl) hA k

/-- **Unified Theorem 4.2 (falling-factorial normalisation)**: for either Uvarov-modified family
`fam : DiscreteFamily`, `A ≥ 0`, `k : ℕ`, and (`fam = .meixner → γ > 0 ∧ 0 < μ < 1`), locally
uniformly in `z ∈ ℂ`, `(θ_n(z) / [n]_k) ∇^k P_n^A(z) → (-1)^k φ(z - k)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_unifiedBwd_descFactorial_uvarov
    (fam : DiscreteFamily) (γ : ℝ) (hγ : fam = .meixner → 0 < γ) {μ A : ℝ}
    (hμ0 : fam = .meixner → 0 < μ) (hμ1 : fam = .meixner → μ < 1) (hA : 0 ≤ A) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta (discreteFamilyKappa fam μ) n z / (n.descFactorial k : ℂ)) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (uvarovDiscretePolyC fam γ μ A n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * discreteFamilyPhi fam γ μ (z - (k : ℂ))) atTop univ := by
  cases fam
  · simpa only [discreteFamilyKappa_charlier, uvarovDiscretePolyC_charlier,
      discreteFamilyPhi_charlier] using
      tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovCharlier μ hA k
  · simpa only [discreteFamilyKappa_meixner, uvarovDiscretePolyC_meixner,
      discreteFamilyPhi_meixner] using
      tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_uvarovMeixner γ (hγ rfl)
        (hμ0 rfl) (hμ1 rfl) hA k

/-- **Unified Theorem 4.2 (power normalisation)**: for either Uvarov-modified family
`fam : DiscreteFamily`, `A ≥ 0`, `k : ℕ`, and (`fam = .meixner → γ > 0 ∧ 0 < μ < 1`), locally
uniformly in `z ∈ ℂ`, `(θ_n(z) / n^k) ∇^k P_n^A(z) → (-1)^k φ(z - k)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_unifiedBwd_uvarov (fam : DiscreteFamily)
    (γ : ℝ) (hγ : fam = .meixner → 0 < γ) {μ A : ℝ} (hμ0 : fam = .meixner → 0 < μ)
    (hμ1 : fam = .meixner → μ < 1) (hA : 0 ≤ A) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta (discreteFamilyKappa fam μ) n z / (n : ℂ) ^ k) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (uvarovDiscretePolyC fam γ μ A n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * discreteFamilyPhi fam γ μ (z - (k : ℂ))) atTop univ := by
  cases fam
  · simpa only [discreteFamilyKappa_charlier, uvarovDiscretePolyC_charlier,
      discreteFamilyPhi_charlier] using
      tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_uvarovCharlier μ hA k
  · simpa only [discreteFamilyKappa_meixner, uvarovDiscretePolyC_meixner,
      discreteFamilyPhi_meixner] using
      tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_uvarovMeixner γ (hγ rfl) (hμ0 rfl)
        (hμ1 rfl) hA k

end UnifiedMassModified

end Papers.arxiv_2608_27495
