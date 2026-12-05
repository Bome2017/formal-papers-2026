module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05366.ZeroFreeOrigin

/-!
# Conditional Dyadic Martingale Bounds and Almost-Sure Asymptotics of $\mathrm{h}_n$

This module formalizes Lemma 3.9, repaired Lemma 3.11, and the periodic-weight specialization of
Remark 1.2 in Emmanuel Kammerer (`arXiv:2607.05366v1`), proved under standard Lean axioms:

1. **Lemma 3.9 (`\label{lemme variante controle increments martingale}`)**: almost-sure and $L^q$
   uniform bounds on the rescaled conditional dyadic $L^p$ martingale increment
   $Z_n^{\varepsilon, p}(z) = \mathbb{E}[|M_{2n}(z) - M_n(z)|^p \mid \mathcal{F}_n]
   \exp(-\Delta(z)\mathrm{h}_n)$ over compact subsets $K \subseteq \mathcal{E}$.
2. **Repaired Lemma 3.11 (`\label{lemme equivalent ps h n}`) & Remark 1.2**: almost-sure
   equivalence $\mathrm{h}_n / \log n \to 1$, sharp error bound
   $|\mathrm{h}_n - \log n| \le C(\omega) + \max_{0 \le k \le d(\mathcal{T}_n)} |S_k|$ (giving
   $\mathrm{h}_n = \log n + O(1 + \max_{0 \le k \le d(\mathcal{T}_n)} |S_k|)$ a.s.), and the
   periodic-weight corollary $\mathrm{h}_n = \log n + O(1)$ a.s.

## Main declarations

* `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.measureReal_preimage_tree_pos`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.forall_le_of_ae_le_filtration`:
  finite-atom upgrade on `treeFiltration T n`.
* `Papers.«arxiv-2607.05366».dyadicScaledCondIncrement`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.bdd_dyadicScaledCondIncrement`:
  Lemma 3.9.
* `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.ae_tendsto_invWeightSum_div_log`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.ae_abs_invWeightSum_sub_log_le`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.ae_abs_invWeightSum_sub_log_le_of_periodic`:
  repaired Lemma 3.11 and Remark 1.2.

## Source correspondence

* Section 3.3, Lemma 3.9 (`depth_weighted_trees.tex`,
  `\label{lemme variante controle increments martingale}`, lines 640–691):
  `dyadicScaledCondIncrement`, `bdd_dyadicScaledCondIncrement`.
* Section 3.3, Lemma 3.11 & Section 1, Remark 1.2 (`depth_weighted_trees.tex`,
  `\label{lemme equivalent ps h n}`, lines 240–241 and 757–772):
  `ae_tendsto_invWeightSum_div_log`, `ae_abs_invWeightSum_sub_log_le`,
  `ae_abs_invWeightSum_sub_log_le_of_periodic`.

## Formalization notes

* **Lemma 3.11 & Remark 1.2**: the source states $\mathrm{h}_n = \log n +
  O(\max_{0 \le k \le d(\mathcal{T}_n)} |S_k|)$ a.s., omitting the additive $+ O(1)$ term coming
  from $-\log M_\infty(0)$ and the Euler--Mascheroni / base-step offset (when $f \equiv 1$,
  $\max_k |S_k| = 0$ identically while $\mathrm{h}_n - \log n < -2$ for all $n \ge 8$). Repaired
  sharply to $|\mathrm{h}_n - \log n| \le C(\omega) + \max_{0 \le k \le d(\mathcal{T}_n)} |S_k|$
  (hence $O(1 + \max_{0 \le k \le d(\mathcal{T}_n)} |S_k|)$ a.s.); see
  `README.md#formalization-notes` Item 2.
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Finite-atom upgrade for `treeFiltration T n` -/

namespace IsDepthWeightedTreeProcess

section FiniteAtoms

variable {f : ℕ → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : (k : ℕ) → Ω → RecursiveTree k}

/-- Under positive weights `f > 0`, every finite tree `t : RecursiveTree n` has strictly positive
probability `0 < P.real (T n ⁻¹' {t})`. -/
theorem measureReal_preimage_tree_pos (hT : IsDepthWeightedTreeProcess f P T)
    (hf : ∀ k, 0 < f k) : ∀ (n : ℕ) (t : RecursiveTree n), 0 < P.real (T n ⁻¹' {t})
  | 0, t => by
    rw [show T 0 ⁻¹' {t} = Set.univ from
      Set.eq_univ_of_forall fun ω ↦ Set.mem_preimage.mpr
        (Set.mem_singleton_iff.mpr ((T 0 ω).eq_root.trans t.eq_root.symm)),
      probReal_univ]
    exact zero_lt_one
  | m + 1, t' => by
    rw [← t'.attach_init_attachedParent, hT.measureReal_preimage_attach]
    exact mul_pos (hT.measureReal_preimage_tree_pos hf m t'.init)
      (div_pos (hf _) (t'.init.totalWeight_pos hf))

omit [IsProbabilityMeasure P] in
private lemma eq_of_tree_eq_of_measurable_filtration (hT : IsDepthWeightedTreeProcess f P T)
    {n : ℕ} {g : Ω → ℝ} (hg : Measurable[treeFiltration T n] g) {ω₁ ω₂ : Ω}
    (ht : T n ω₁ = T n ω₂) : g ω₁ = g ω₂ := by
  rw [hT.treeFiltration_eq_comap n] at hg
  obtain ⟨s, _, hs⟩ := hg (measurableSet_singleton (g ω₁))
  have h1 : ω₁ ∈ T n ⁻¹' s := hs.symm ▸ Set.mem_preimage.mpr (Set.mem_singleton (g ω₁))
  have h2 : ω₂ ∈ T n ⁻¹' s := by simpa [Set.mem_preimage, ← ht] using h1
  exact (Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hs ▸ h2))).symm

/-- Because `treeFiltration T n = comap (T n) ⊤` is generated by the finite type `RecursiveTree n`
whose atoms all have strictly positive probability under `f > 0`, any `≤ᵐ[P]` inequality between
`treeFiltration T n`-measurable real functions holds everywhere on `Ω`. -/
theorem forall_le_of_ae_le_filtration (hT : IsDepthWeightedTreeProcess f P T)
    (hf : ∀ k, 0 < f k) {n : ℕ} {g₁ g₂ : Ω → ℝ}
    (hg₁ : Measurable[treeFiltration T n] g₁) (hg₂ : Measurable[treeFiltration T n] g₂)
    (hle : g₁ ≤ᵐ[P] g₂) : ∀ ω : Ω, g₁ ω ≤ g₂ ω := fun ω ↦ by
  by_contra hnot
  let t := T n ω
  have hsub : T n ⁻¹' {t} ⊆ {ω' | ¬g₁ ω' ≤ g₂ ω'} := fun ω' hω' hle' ↦ by
    have ht : T n ω' = T n ω := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hω')
    rw [hT.eq_of_tree_eq_of_measurable_filtration hg₁ ht,
      hT.eq_of_tree_eq_of_measurable_filtration hg₂ ht] at hle'
    exact hnot hle'
  have hP0 : P (T n ⁻¹' {t}) = 0 := measure_mono_null hsub (ae_iff.mp hle)
  have hpos := hT.measureReal_preimage_tree_pos hf n t
  rw [measureReal_def, hP0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

end FiniteAtoms

end IsDepthWeightedTreeProcess

/-! ### Lemma 3.9: Conditional dyadic $L^p$ increment control -/

/-- Rescaled conditional dyadic $L^p$ martingale increment
$Z_n^{\varepsilon, p}(z) = \mathbb{E}[|M_{2n}(z) - M_n(z)|^p \mid \mathcal{F}_n]
\exp(-\Delta(z)\mathrm{h}_n)$ from Section 3.3. -/
noncomputable def dyadicScaledCondIncrement (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (T : (k : ℕ) → Ω → RecursiveTree k)
    (p ε : ℝ) (n : ℕ) (ω : Ω) (z : ℂ) : ℝ :=
  P[fun ω' ↦ ‖profileMartingale f c T (2 * n) ω' z - profileMartingale f c T n ω' z‖ ^ p |
      treeFiltration T n] ω *
    Real.exp (-martingaleDelta p ε z * invWeightSum f c T n ω)

theorem dyadicScaledCondIncrement_def (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (T : (k : ℕ) → Ω → RecursiveTree k)
    (p ε : ℝ) (n : ℕ) (ω : Ω) (z : ℂ) :
    dyadicScaledCondIncrement f c P T p ε n ω z =
      P[fun ω' ↦ ‖profileMartingale f c T (2 * n) ω' z - profileMartingale f c T n ω' z‖ ^ p |
          treeFiltration T n] ω *
        Real.exp (-martingaleDelta p ε z * invWeightSum f c T n ω) := by
  rfl

namespace IsDepthWeightedTreeProcess

section Lemma39AndLemma311

variable {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : (k : ℕ) → Ω → RecursiveTree k}

omit [IsProbabilityMeasure P] in
/-- Measurability of `dyadicScaledCondIncrement` with respect to `treeFiltration T n`. -/
theorem measurable_dyadicScaledCondIncrement_filtration
    (hT : IsDepthWeightedTreeProcess f P T) (c p ε : ℝ) (n : ℕ) (z : ℂ) :
    Measurable[treeFiltration T n] (fun ω ↦ dyadicScaledCondIncrement f c P T p ε n ω z) := by
  have heq : (fun ω ↦ dyadicScaledCondIncrement f c P T p ε n ω z) =
      fun ω ↦ P[fun ω' ↦ ‖profileMartingale f c T (2 * n) ω' z -
          profileMartingale f c T n ω' z‖ ^ p | treeFiltration T n] ω *
        Real.exp (-martingaleDelta p ε z * invWeightSum f c T n ω) :=
    funext fun ω ↦ dyadicScaledCondIncrement_def f c P T p ε n ω z
  rw [heq]
  exact stronglyMeasurable_condExp.measurable.mul
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hT.measurable_invWeightSum_filtration c n)))

/-- Pointwise comparison dominating `dyadicScaledCondIncrement` by the real-axis martingale
$M_n(p \mathrm{Re}(z) + (p - 1)\varepsilon)$ uniformly on compact $K \subseteq \mathcal{E}$. -/
theorem dyadicScaledCondIncrement_bounds_of_compact
    (hT : IsDepthWeightedTreeProcess f P T) (hf : IsBoundedWeight f c)
    (h_erg : HasErgodicLogWeight f 0) {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ halfPlaneE) :
    ∃ p₀ ∈ Set.Ioo (1 : ℝ) 2, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (2 - p₀),
      ∃ β ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ {p : ℝ}, p ∈ Set.Ioo (1 : ℝ) p₀ →
      ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (2 - p) ∩ Set.Ioo (0 : ℝ) ε₀ →
        ((fun z : ℂ ↦ ((p * z.re + (p - 1) * ε : ℝ) : ℂ)) '' K ⊆ stripE β) ∧
        ∃ C ≥ (0 : ℝ), ∀ {n : ℕ}, baseStep c ≤ n → ∀ z ∈ K, ∀ ω : Ω,
          0 ≤ dyadicScaledCondIncrement f c P T p ε n ω z ∧
            dyadicScaledCondIncrement f c P T p ε n ω z ≤
              C * (profileMartingale f c T n ω ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re := by
  have hc : 0 < c := (isBoundedWeight_iff.mp hf).1
  obtain ⟨M_re, hM_lt1, hM_nn, hM_ub⟩ :
      ∃ M_re : ℝ, M_re < 1 ∧ 0 ≤ M_re ∧ ∀ z ∈ K, z.re ≤ M_re := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, zero_lt_one, le_rfl, fun _ hz ↦ (Set.notMem_empty _ hz).elim⟩
    · obtain ⟨z_m, hz_m, hmax⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      have hlt : z_m.re < 1 := mem_halfPlaneE.mp (hK_sub hz_m)
      refine ⟨max z_m.re 0, max_lt hlt zero_lt_one, le_max_right _ _, fun z hz ↦ ?_⟩
      exact (isMaxOn_iff.mp hmax z hz).trans (le_max_left _ _)
  let δ₀ : ℝ := (1 - M_re) / 4
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  have hδ₀_le : δ₀ ≤ 1 / 4 := by dsimp only [δ₀]; linarith
  let p₀ : ℝ := 1 + δ₀
  let ε₀ : ℝ := δ₀
  let β : ℝ := (1 - M_re) / 8
  refine ⟨p₀, ⟨by dsimp only [p₀]; linarith, by dsimp only [p₀]; linarith⟩,
    ε₀, ⟨hδ₀_pos, by dsimp only [p₀, ε₀]; linarith⟩,
    β, ⟨by dsimp only [β]; linarith, by dsimp only [β]; linarith⟩,
    fun {p} hp {ε} hε ↦ ?_⟩
  have hp_Ioo : p ∈ Set.Ioo (1 : ℝ) 2 := ⟨hp.1, hp.2.trans (by dsimp only [p₀]; linarith)⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp.1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp.1
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) (2 - p) := hε.1
  have hε_lt_ε₀ : ε < ε₀ := hε.2.2
  have himg_sub : (fun z : ℂ ↦ ((p * z.re + (p - 1) * ε : ℝ) : ℂ)) '' K ⊆ stripE β := by
    rintro _ ⟨z, hzK, rfl⟩
    rw [mem_stripE]
    simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    have hz_le : z.re ≤ M_re := hM_ub z hzK
    refine ⟨?_, by dsimp only [β]; linarith⟩
    have h1 : p * z.re ≤ p₀ * M_re := by
      rcases le_or_gt z.re 0 with hz0 | hz0
      · exact (mul_nonpos_of_nonneg_of_nonpos hp_pos.le hz0).trans (by positivity)
      · exact (mul_le_mul_of_nonneg_left hz_le hp_pos.le).trans
          (mul_le_mul_of_nonneg_right hp.2.le hM_nn)
    have h2 : (p - 1) * ε ≤ δ₀ ^ 2 := by
      have hp1_le : p - 1 ≤ δ₀ := by dsimp only [p₀] at hp; linarith [hp.2]
      calc (p - 1) * ε ≤ δ₀ * ε₀ :=
            mul_le_mul hp1_le hε_lt_ε₀.le hε_Ioo.1.le hδ₀_pos.le
        _ = δ₀ ^ 2 := by dsimp only [ε₀]; ring
    dsimp only [p₀, δ₀, β] at h1 h2 ⊢
    nlinarith [hδ₀_pos, hδ₀_le]
  refine ⟨himg_sub, ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, le_rfl, fun _ z hz _ ↦ (Set.notMem_empty z hz).elim⟩
  obtain ⟨C₁, hC₁_pos, hstep1⟩ :=
    hT.condExp_profileMartingale_succ_sub_rpow_le_profileLaplace hf h_erg hp_Ioo hε_Ioo
  have hε_prod : (p - 1) * ε ∈ Set.Ico (0 : ℝ) (2 - p) :=
    ⟨mul_nonneg hp1_pos.le hε_Ioo.1.le, by nlinarith [hp_Ioo.1, hp_Ioo.2, hε_Ioo.1, hε_Ioo.2]⟩
  obtain ⟨B_rat, hBrat_nn, hrat⟩ := normProd_ratio_asymptotic hf hK hK_sub hp_Ioo hε_prod
  obtain ⟨Δ_raw, hΔ_raw⟩ := hK.exists_bound_of_continuousOn
    (continuous_martingaleDelta p ε).continuousOn
  let Δ_sup : ℝ := max Δ_raw 0
  have hΔ_nn : 0 ≤ Δ_sup := le_max_right _ _
  let C_step : ℝ := C₁ * Real.exp (B_rat + Δ_sup / c)
  let C_tot : ℝ := (2 : ℝ) ^ p * C_step
  refine ⟨C_tot, by dsimp only [C_tot, C_step]; positivity, fun {n} hn z hzK ω ↦ ?_⟩
  have hzE : z ∈ halfPlaneE := hK_sub hzK
  have hzE' : z ∈ halfPlaneEPrime := halfPlaneE_subset_halfPlaneEPrime hzE
  let w_z : ℝ := p * z.re + (p - 1) * ε
  have hw_strip : (w_z : ℂ) ∈ stripE β := himg_sub ⟨z, hzK, rfl⟩
  have hw_lt2 : w_z < 2 := by
    have h := (mem_stripE.mp hw_strip).1
    rw [Complex.ofReal_re] at h
    linarith [show 0 < β by dsimp only [β]; linarith]
  have hw_E' : (w_z : ℂ) ∈ halfPlaneEPrime := by
    rw [mem_halfPlaneEPrime, Complex.ofReal_re]; linarith
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hf.eight_le_baseStep.trans hn))
  have hnn_ce : 0 ≤ᵐ[P] P[fun ω' ↦ ‖profileMartingale f c T (2 * n) ω' z -
      profileMartingale f c T n ω' z‖ ^ p | treeFiltration T n] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω' ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hnn_pt : 0 ≤ P[fun ω' ↦ ‖profileMartingale f c T (2 * n) ω' z -
      profileMartingale f c T n ω' z‖ ^ p | treeFiltration T n] ω :=
    hT.forall_le_of_ae_le_filtration hf.pos measurable_const
      stronglyMeasurable_condExp.measurable hnn_ce ω
  have h0_le : 0 ≤ dyadicScaledCondIncrement f c P T p ε n ω z := by
    rw [dyadicScaledCondIncrement_def]
    exact mul_nonneg hnn_pt (Real.exp_pos _).le
  refine ⟨h0_le, ?_⟩
  have hk_cond : ∀ k ∈ Finset.range n,
      P[fun ω' ↦ ‖profileMartingale f c T (n + k + 1) ω' z -
          profileMartingale f c T (n + k) ω' z‖ ^ p | treeFiltration T n] ≤ᵐ[P]
        fun ω' ↦ (C_step / (n : ℝ)) *
          Real.exp (martingaleDelta p ε z * invWeightSum f c T n ω') *
            (profileMartingale f c T n ω' (w_z : ℂ)).re := fun k hk ↦ by
    have hkn : k ≤ n := (Finset.mem_range.mp hk).le
    have hnk_ge : baseStep c ≤ n + k := hn.trans (Nat.le_add_right n k)
    have h1 := hstep1 hnk_ge hzE
    have hpt_nk : P[fun ω' ↦ ‖profileMartingale f c T (n + k + 1) ω' z -
          profileMartingale f c T (n + k) ω' z‖ ^ p | treeFiltration T (n + k)] ≤ᵐ[P]
        fun ω' ↦ ((C_step / (n : ℝ)) *
            Real.exp (martingaleDelta p ε z * invWeightSum f c T n ω')) *
          (profileMartingale f c T (n + k) ω' (w_z : ℂ)).re := by
      filter_upwards [h1] with ω' hω'
      obtain ⟨r_rat, hr_rat, hrat_eq⟩ := hrat T ω' hnk_ge z hzK
      have hL_eq : ((T (n + k) ω').profileLaplace f (w_z : ℂ)).re =
          (normProd f c T (n + k) ω' (w_z : ℂ)).re *
            (profileMartingale f c T (n + k) ω' (w_z : ℂ)).re := by
        rw [profileMartingale_ofReal_re,
          mul_div_cancel₀ _ (normProd_real_pos hf.pos c T (n + k) ω' w_z).ne']
      have hdiv_eq : ((T (n + k) ω').profileLaplace f (w_z : ℂ)).re /
          ‖normProd f c T (n + k) ω' z‖ ^ p =
          Real.exp (martingaleDelta p ε z * invWeightSum f c T (n + k) ω' + r_rat) *
            (profileMartingale f c T (n + k) ω' (w_z : ℂ)).re := by
        rw [hL_eq, mul_div_right_comm]
        dsimp only [w_z] at hrat_eq ⊢
        rw [hrat_eq, martingaleDelta_def]
      have hh_diff := (invWeightSum_add_sub_le hf T hn hkn ω').2
      have hh_nn := (invWeightSum_add_sub_le hf T hn hkn ω').1
      have hΔ_le : |martingaleDelta p ε z| ≤ Δ_sup :=
        (hΔ_raw z hzK).trans (le_max_left _ _)
      have hexp_le : martingaleDelta p ε z * invWeightSum f c T (n + k) ω' + r_rat ≤
          martingaleDelta p ε z * invWeightSum f c T n ω' + (B_rat + Δ_sup / c) := by
        have hprod : martingaleDelta p ε z *
            (invWeightSum f c T (n + k) ω' - invWeightSum f c T n ω') ≤ Δ_sup * (1 / c) := by
          calc martingaleDelta p ε z *
                  (invWeightSum f c T (n + k) ω' - invWeightSum f c T n ω')
              ≤ |martingaleDelta p ε z| *
                  |invWeightSum f c T (n + k) ω' - invWeightSum f c T n ω'| := by
                rw [← abs_mul]; exact le_abs_self _
            _ ≤ Δ_sup * (1 / c) := by
                rw [abs_of_nonneg hh_nn]
                exact mul_le_mul hΔ_le hh_diff hh_nn hΔ_nn
        have hr_ub : r_rat ≤ B_rat := (abs_le.mp hr_rat).2
        linarith [show Δ_sup * (1 / c) = Δ_sup / c by ring]
      have hinv_le : C₁ / ((n + k : ℕ) : ℝ) ≤ C₁ / (n : ℝ) :=
        div_le_div_of_nonneg_left hC₁_pos.le hn_pos (by exact_mod_cast Nat.le_add_right n k)
      rw [hdiv_eq] at hω'
      refine hω'.trans ?_
      calc (C₁ / ((n + k : ℕ) : ℝ)) *
              (Real.exp (martingaleDelta p ε z * invWeightSum f c T (n + k) ω' + r_rat) *
                (profileMartingale f c T (n + k) ω' (w_z : ℂ)).re)
          ≤ (C₁ / (n : ℝ)) *
              (Real.exp (martingaleDelta p ε z * invWeightSum f c T n ω' + (B_rat + Δ_sup / c)) *
                (profileMartingale f c T (n + k) ω' (w_z : ℂ)).re) :=
            mul_le_mul hinv_le
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le)
                (profileMartingale_real_pos hf.pos c T (n + k) ω' w_z).le)
              (mul_nonneg (Real.exp_pos _).le
                (profileMartingale_real_pos hf.pos c T (n + k) ω' w_z).le)
              (by positivity)
        _ = ((C_step / (n : ℝ)) *
              Real.exp (martingaleDelta p ε z * invWeightSum f c T n ω')) *
                (profileMartingale f c T (n + k) ω' (w_z : ℂ)).re := by
            dsimp only [C_step]
            rw [Real.exp_add]; ring
    let g_fac : Ω → ℝ := fun ω' ↦
      (C_step / (n : ℝ)) * Real.exp (martingaleDelta p ε z * invWeightSum f c T n ω')
    have hg_meas : Measurable[treeFiltration T n] g_fac :=
      measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hT.measurable_invWeightSum_filtration c n)))
    have hg_bdd : ∃ G_max ≥ (0 : ℝ), ∀ ω' : Ω, |g_fac ω'| ≤ G_max := by
      obtain ⟨B_h, _, hB_h⟩ := hf.invWeightSum_log_bounds
      let G_max : ℝ := (C_step / (n : ℝ)) * Real.exp (Δ_sup * ((1 / c) * Real.log (n : ℝ) + B_h))
      refine ⟨G_max, by dsimp only [G_max, C_step]; positivity, fun ω' ↦ ?_⟩
      dsimp only [g_fac, G_max]
      rw [abs_of_nonneg (by dsimp only [C_step]; positivity)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by dsimp only [C_step]; positivity)
      have hh_nn := invWeightSum_nonneg hf.pos c T n ω'
      have hh_ub := (hB_h T hn ω').2
      have hΔ_le : |martingaleDelta p ε z| ≤ Δ_sup :=
        (hΔ_raw z hzK).trans (le_max_left _ _)
      calc martingaleDelta p ε z * invWeightSum f c T n ω'
          ≤ |martingaleDelta p ε z| * invWeightSum f c T n ω' :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hh_nn
        _ ≤ Δ_sup * ((1 / c) * Real.log (n : ℝ) + B_h) :=
            mul_le_mul hΔ_le hh_ub hh_nn hΔ_nn
    have hint_M_nk : Integrable (fun ω' ↦ (profileMartingale f c T (n + k) ω' (w_z : ℂ)).re) P :=
      Complex.reCLM.integrable_comp (hT.integrable_profileMartingale hf (n + k) hw_E')
    have hint_prod : Integrable
        (fun ω' ↦ g_fac ω' * (profileMartingale f c T (n + k) ω' (w_z : ℂ)).re) P := by
      obtain ⟨G_max, _, hG⟩ := hg_bdd
      let M_sup : ℝ := Finset.univ.sup' Finset.univ_nonempty
        fun t : RecursiveTree (n + k) ↦ ‖t.profileLaplace f (w_z : ℂ)‖
      let C_inf : ℝ := (1 - Real.exp (w_z - 2)) ^ (n + k - baseStep c)
      have hm_g := (hg_meas.mono ((treeFiltration T).le n) le_rfl).stronglyMeasurable
      refine (MemLp.of_bound
        (hm_g.aestronglyMeasurable.mul hint_M_nk.aestronglyMeasurable)
        (G_max * (M_sup / C_inf)) (Filter.Eventually.of_forall fun ω' ↦ ?_)).integrable le_rfl
      obtain ⟨hCp, hCle, _⟩ := normProd_norm_bounds hf T (n + k) ω' hw_E'
      rw [Complex.ofReal_re] at hCp hCle
      simp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hG ω') ?_ (abs_nonneg _) (by linarith [abs_nonneg (g_fac ω'), hG ω'])
      rw [abs_of_pos (profileMartingale_real_pos hf.pos c T (n + k) ω' w_z),
        ← norm_profileMartingale_ofReal hf.pos, profileMartingale_def, norm_div]
      have hM_sup_nn : 0 ≤ M_sup := (norm_nonneg _).trans
        (Finset.le_sup' (fun t : RecursiveTree (n + k) ↦ ‖t.profileLaplace f (w_z : ℂ)‖)
          (Finset.mem_univ (T (n + k) ω')))
      exact div_le_div₀ hM_sup_nn
        (Finset.le_sup' (fun t : RecursiveTree (n + k) ↦ ‖t.profileLaplace f (w_z : ℂ)‖)
          (Finset.mem_univ (T (n + k) ω')))
        hCp hCle
    have htower := condExp_condExp_of_le ((treeFiltration T).mono (Nat.le_add_right n k))
      ((treeFiltration T).le (n + k))
      (f := fun ω' ↦ ‖profileMartingale f c T (n + k + 1) ω' z -
        profileMartingale f c T (n + k) ω' z‖ ^ p) (μ := P)
    have hmono_ce := condExp_mono (m := treeFiltration T n) integrable_condExp hint_prod hpt_nk
    have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℝ)
      hg_meas.stronglyMeasurable hint_prod hint_M_nk
    simp only [ContinuousLinearMap.mul_apply'] at hpull
    have hmart_re : P[fun ω' ↦ (profileMartingale f c T (n + k) ω' (w_z : ℂ)).re |
        treeFiltration T n] =ᵐ[P]
        fun ω' ↦ (profileMartingale f c T n ω' (w_z : ℂ)).re := by
      have hm := (hT.martingale_profileMartingale_re_max hf hw_lt2).condExp_ae_eq
        (Nat.le_add_right n k)
      simpa only [filtrationClamp_apply, max_eq_left hn, max_eq_left hnk_ge] using hm
    filter_upwards [htower.symm, hmono_ce, hpull, hmart_re] with ω' ht hm hp hmr
    exact ht.trans_le (hm.trans_eq (hp.trans (by rw [hmr])))
  have h2n : 2 * n = n + n := Nat.two_mul n
  have hbig := hT.condExp_profileMartingale_add_sub_rpow_le hf hp_Ioo.1 hp_Ioo.2.le hzE' hn n
  have hae_2n : P[fun ω' ↦ ‖profileMartingale f c T (2 * n) ω' z -
      profileMartingale f c T n ω' z‖ ^ p | treeFiltration T n] ≤ᵐ[P]
      fun ω' ↦ C_tot * Real.exp (martingaleDelta p ε z * invWeightSum f c T n ω') *
        (profileMartingale f c T n ω' (w_z : ℂ)).re := by
    rw [h2n]
    have hall : ∀ᵐ ω' ∂P, ∀ k ∈ Finset.range n,
        P[fun ω'' ↦ ‖profileMartingale f c T (n + k + 1) ω'' z -
            profileMartingale f c T (n + k) ω'' z‖ ^ p | treeFiltration T n] ω' ≤
          (C_step / (n : ℝ)) *
            Real.exp (martingaleDelta p ε z * invWeightSum f c T n ω') *
              (profileMartingale f c T n ω' (w_z : ℂ)).re :=
      (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr hk_cond
    filter_upwards [hbig, hall] with ω' hb hk_all
    calc P[fun ω'' ↦ ‖profileMartingale f c T (n + n) ω'' z -
            profileMartingale f c T n ω'' z‖ ^ p | treeFiltration T n] ω'
        ≤ (2 : ℝ) ^ p * ∑ _k ∈ Finset.range n,
            (C_step / (n : ℝ)) *
              Real.exp (martingaleDelta p ε z * invWeightSum f c T n ω') *
                (profileMartingale f c T n ω' (w_z : ℂ)).re :=
          hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk_all) (by positivity))
      _ = C_tot * Real.exp (martingaleDelta p ε z * invWeightSum f c T n ω') *
            (profileMartingale f c T n ω' (w_z : ℂ)).re := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [C_tot]
          field_simp [hn_pos.ne']
  have hpt_2n := hT.forall_le_of_ae_le_filtration hf.pos
    stronglyMeasurable_condExp.measurable
    ((measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hT.measurable_invWeightSum_filtration c n)))).mul
        (Complex.continuous_re.measurable.comp (hT.measurable_profileMartingale_filtration c n _)))
    hae_2n ω
  rw [dyadicScaledCondIncrement_def]
  calc P[fun ω' ↦ ‖profileMartingale f c T (2 * n) ω' z -
          profileMartingale f c T n ω' z‖ ^ p | treeFiltration T n] ω *
        Real.exp (-martingaleDelta p ε z * invWeightSum f c T n ω)
      ≤ (C_tot * Real.exp (martingaleDelta p ε z * invWeightSum f c T n ω) *
          (profileMartingale f c T n ω (w_z : ℂ)).re) *
        Real.exp (-martingaleDelta p ε z * invWeightSum f c T n ω) :=
        mul_le_mul_of_nonneg_right hpt_2n (Real.exp_pos _).le
    _ = C_tot * (profileMartingale f c T n ω (w_z : ℂ)).re *
          Real.exp (martingaleDelta p ε z * invWeightSum f c T n ω +
            (-martingaleDelta p ε z * invWeightSum f c T n ω)) := by
        rw [Real.exp_add]; ring
    _ = C_tot * (profileMartingale f c T n ω (w_z : ℂ)).re := by simp

/-- Lemma 3.9 (`\label{lemme variante controle increments martingale}`): for every compact
$K \subseteq \mathcal{E}$, there exist $p_0 \in (1, 2)$ and $\varepsilon_0 \in (0, 2 - p_0)$ such
that for all $p \in (1, p_0)$ and $\varepsilon \in (0, 2 - p) \cap (0, \varepsilon_0)$,
$Z_n^{\varepsilon, p}(z)$ is uniformly bounded almost surely over $n \ge n_0, z \in K$, and
uniformly bounded in $L^q(P)$ for $q > 1$ sufficiently close to $1$. -/
theorem bdd_dyadicScaledCondIncrement (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ halfPlaneE) :
    ∃ p₀ ∈ Set.Ioo (1 : ℝ) 2, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (2 - p₀),
      ∀ p ∈ Set.Ioo (1 : ℝ) p₀,
      ∀ ε ∈ Set.Ioo (0 : ℝ) (2 - p) ∩ Set.Ioo (0 : ℝ) ε₀,
        (∀ᵐ ω ∂P, ∃ B ≥ (0 : ℝ), ∀ n ≥ baseStep c, ∀ z ∈ K,
          dyadicScaledCondIncrement f c P T p ε n ω z ≤ B) ∧
        (∃ q₀ > (1 : ℝ), ∀ q ∈ Set.Ioc (1 : ℝ) q₀, ∃ B ≥ (0 : ℝ),
          ∀ n ≥ baseStep c, ∀ z ∈ K,
            Integrable (fun ω ↦ |dyadicScaledCondIncrement f c P T p ε n ω z| ^ q) P ∧
              ∫ ω, |dyadicScaledCondIncrement f c P T p ε n ω z| ^ q ∂P ≤ B) := by
  obtain ⟨p₀, hp₀, ε₀, hε₀, β, hβ, hmain⟩ :=
    hT.dyadicScaledCondIncrement_bounds_of_compact hf h_erg hK hK_sub
  refine ⟨p₀, hp₀, ε₀, hε₀, fun p hp ε hε ↦ ?_⟩
  obtain ⟨himg_sub, C, hC_nn, hpt⟩ := hmain hp hε
  let shiftMap : ℂ → ℂ := fun z ↦ ((p * z.re + (p - 1) * ε : ℝ) : ℂ)
  have hshift_cont : Continuous shiftMap := by dsimp only [shiftMap]; fun_prop
  let K_w : Set ℂ := shiftMap '' K
  have hKw_c : IsCompact K_w := hK.image hshift_cont
  constructor
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Filter.Eventually.of_forall fun _ ↦
        ⟨0, le_rfl, fun _ _ z hz ↦ (Set.notMem_empty z hz).elim⟩
    filter_upwards [hT.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain hf h_erg]
      with ω ⟨hdiff, hunif⟩
    have hKw_dom : K_w ⊆ martingaleDomain := himg_sub.trans (stripE_subset_martingaleDomain hβ)
    have htu := Metric.tendstoUniformlyOn_iff.mp (hunif K_w hKw_dom hKw_c) 1 zero_lt_one
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htu
    obtain ⟨M_lim, hM_lim⟩ := hKw_c.exists_bound_of_continuousOn
      (hdiff.continuousOn.mono hKw_dom)
    have hfin_bdd : ∀ m : ℕ, ∃ B_m ≥ (0 : ℝ), ∀ w ∈ K_w, ‖profileMartingale f c T m ω w‖ ≤ B_m :=
      fun m ↦ by
        obtain ⟨B_m, hBm⟩ := hKw_c.exists_bound_of_continuousOn
          ((continuousOn_profileMartingale hf T m ω).mono
            (hKw_dom.trans (martingaleDomain_subset_halfPlaneE.trans
              halfPlaneE_subset_halfPlaneEPrime)))
        exact ⟨max B_m 0, le_max_right _ _, fun w hw ↦ (hBm w hw).trans (le_max_left _ _)⟩
    choose B_m _ hBm using hfin_bdd
    let B_init : ℝ := (Finset.range (max N 1)).sup' ⟨0, by simp⟩ B_m
    let B_all : ℝ := C * max B_init (max M_lim 0 + 1)
    refine ⟨B_all, by positivity, fun n hn z hzK ↦ ?_⟩
    have hw_mem : shiftMap z ∈ K_w := ⟨z, hzK, rfl⟩
    have hre_le : (profileMartingale f c T n ω (shiftMap z)).re ≤
        max B_init (max M_lim 0 + 1) := by
      refine (Complex.re_le_norm _).trans ?_
      by_cases hnN : n < max N 1
      · exact (hBm n (shiftMap z) hw_mem).trans
          ((Finset.le_sup' B_m (Finset.mem_range.mpr hnN)).trans (le_max_left _ _))
      · push Not at hnN
        have hd := hN n ((le_max_left N 1).trans hnN) (shiftMap z) hw_mem
        rw [dist_comm, dist_eq_norm] at hd
        have htri := norm_sub_norm_le (profileMartingale f c T n ω (shiftMap z))
          (profileMartingaleLimit f c T ω (shiftMap z))
        have hlim_le : ‖profileMartingaleLimit f c T ω (shiftMap z)‖ ≤ max M_lim 0 :=
          (hM_lim (shiftMap z) hw_mem).trans (le_max_left _ _)
        exact (by linarith : ‖profileMartingale f c T n ω (shiftMap z)‖ ≤ max M_lim 0 + 1).trans
          (le_max_right _ _)
    exact (hpt hn z hzK ω).2.trans (mul_le_mul_of_nonneg_left hre_le hC_nn)
  · refine ⟨1 + β / 2, by linarith [hβ.1], fun q hq ↦ ?_⟩
    have hq_pos : 0 < q := zero_lt_one.trans hq.1
    obtain ⟨B_q, _, hBq⟩ :=
      hT.bdd_lp_profileMartingale_on_stripE hf h_erg hβ hKw_c himg_sub q hq
    refine ⟨C ^ q * B_q, by positivity, fun n hn z hzK ↦ ?_⟩
    have hw_mem : shiftMap z ∈ K_w := ⟨z, hzK, rfl⟩
    have hw_E' : shiftMap z ∈ halfPlaneEPrime :=
      halfPlaneE_subset_halfPlaneEPrime (stripE_subset_halfPlaneE hβ.1 (himg_sub hw_mem))
    have hZ_meas : Measurable (fun ω ↦ |dyadicScaledCondIncrement f c P T p ε n ω z| ^ q) :=
      (continuous_abs.measurable.comp
        ((hT.measurable_dyadicScaledCondIncrement_filtration c p ε n z).mono
          ((treeFiltration T).le n) le_rfl)).pow_const q
    have hM_int : Integrable (fun ω ↦ ‖profileMartingale f c T n ω (shiftMap z)‖ ^ q) P := by
      have hlp := hT.memLp_profileMartingale hf n hw_E' (ENNReal.ofReal q)
      refine ⟨(hlp.aestronglyMeasurable.norm.aemeasurable.pow_const q).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top hlp.aestronglyMeasurable).mp
        hlp.eLpNorm_lt_top
      rw [ENNReal.toReal_ofReal hq_pos.le] at hlt
      refine hlt.trans_eq' (lintegral_congr fun ω ↦ ?_)
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]
    have hdom_pt : ∀ ω : Ω, |dyadicScaledCondIncrement f c P T p ε n ω z| ^ q ≤
        C ^ q * ‖profileMartingale f c T n ω (shiftMap z)‖ ^ q := fun ω ↦ by
      obtain ⟨h0, hub⟩ := hpt hn z hzK ω
      rw [abs_of_nonneg h0]
      have hub' : dyadicScaledCondIncrement f c P T p ε n ω z ≤
          C * ‖profileMartingale f c T n ω (shiftMap z)‖ :=
        hub.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hC_nn)
      exact (Real.rpow_le_rpow h0 hub' hq_pos.le).trans_eq
        (Real.mul_rpow hC_nn (norm_nonneg _))
    have hZ_int : Integrable (fun ω ↦ |dyadicScaledCondIncrement f c P T p ε n ω z| ^ q) P :=
      (hM_int.const_mul (C ^ q)).mono' hZ_meas.stronglyMeasurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact hdom_pt ω)
    refine ⟨hZ_int, ?_⟩
    calc ∫ ω, |dyadicScaledCondIncrement f c P T p ε n ω z| ^ q ∂P
        ≤ ∫ ω, C ^ q * ‖profileMartingale f c T n ω (shiftMap z)‖ ^ q ∂P :=
          integral_mono hZ_int (hM_int.const_mul _) hdom_pt
      _ = C ^ q * ∫ ω, ‖profileMartingale f c T n ω (shiftMap z)‖ ^ q ∂P := integral_const_mul _ _
      _ ≤ C ^ q * B_q := mul_le_mul_of_nonneg_left (hBq n hn (shiftMap z) hw_mem) (by positivity)

/-! ### Repaired Lemma 3.11 & Remark 1.2: Almost-sure asymptotics of $\mathrm{h}_n$ -/

/-- Deterministic sandwich $(n + 1) e^{-\max_{k \le d(\mathcal{T}_n)} |S_k|} \le \mathcal{L}_n(0)
\le (n + 1) e^{\max_{k \le d(\mathcal{T}_n)} |S_k|}$ (Eq. (3.13) in the proof of Lemma 3.11). -/
theorem profileLaplace_zero_max_logWeightSum_bounds {n : ℕ} (t : RecursiveTree n) (f : ℕ → ℝ) :
    let M_S : ℝ := (Finset.range (t.treeDepth + 1)).sup' ⟨0, by simp⟩ fun k ↦ |logWeightSum f k|
    ((n : ℝ) + 1) * Real.exp (-M_S) ≤ (t.profileLaplace f 0).re ∧
      (t.profileLaplace f 0).re ≤ ((n : ℝ) + 1) * Real.exp M_S := by
  intro M_S
  have hv_bd : ∀ v : Fin (n + 1), |logWeightSum f (t.depth v)| ≤ M_S := fun v ↦
    Finset.le_sup' (fun k ↦ |logWeightSum f k|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (t.depth_le_treeDepth v)))
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, RecursiveTree.profileLaplace_ofReal_re]
  constructor
  · calc ((n : ℝ) + 1) * Real.exp (-M_S)
        = ∑ _v : Fin (n + 1), Real.exp (-M_S) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
      _ ≤ ∑ v : Fin (n + 1), Real.exp (0 * (t.depth v : ℝ) - logWeightSum f (t.depth v)) := by
            refine Finset.sum_le_sum fun v _ ↦ Real.exp_le_exp.mpr ?_
            linarith [(abs_le.mp (hv_bd v)).2]
  · calc ∑ v : Fin (n + 1), Real.exp (0 * (t.depth v : ℝ) - logWeightSum f (t.depth v))
        ≤ ∑ _v : Fin (n + 1), Real.exp M_S := by
            refine Finset.sum_le_sum fun v _ ↦ Real.exp_le_exp.mpr ?_
            linarith [(abs_le.mp (hv_bd v)).1]
      _ = ((n : ℝ) + 1) * Real.exp M_S := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring

/-- Lemma 3.11 (`\label{lemme equivalent ps h n}`), first part: almost surely,
$\mathrm{h}_n / \log n \to 1$ as $n \to \infty$. -/
theorem ae_tendsto_invWeightSum_div_log (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ invWeightSum f c T n ω / Real.log (n : ℝ))
      Filter.atTop (nhds 1) := by
  obtain ⟨B₀, _, hC₀⟩ := normProd_ofReal_asymptotic_O1 hf 0
  have hae_M0 := hT.ae_tendsto_profileMartingaleLimit_ofReal hf (x := 0) (by norm_num)
  filter_upwards [hT.ae_tendsto_log_profileLaplace_zero hf h_erg,
    hT.ae_pos_profileMartingaleLimit_zero hf h_erg, hae_M0] with ω hL_tend hM_pos hM_tend
  have ht_re : Filter.Tendsto (fun n ↦ (profileMartingale f c T n ω 0).re)
      Filter.atTop (nhds (profileMartingaleLimit f c T ω 0).re) :=
    (Complex.continuous_re.tendsto _).comp hM_tend
  have ht_logM : Filter.Tendsto (fun n ↦ Real.log (profileMartingale f c T n ω 0).re)
      Filter.atTop (nhds (Real.log (profileMartingaleLimit f c T ω 0).re)) :=
    (Real.continuousAt_log hM_pos.ne').tendsto.comp ht_re
  have ht_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_M_div : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (profileMartingale f c T n ω 0).re / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := ht_logM.div_atTop ht_log
  have ht_B_div : Filter.Tendsto (fun n : ℕ ↦ B₀ / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht_log
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (max (baseStep c) 2),
    Metric.tendsto_nhds.mp hL_tend (ε / 3) (by positivity),
    Metric.tendsto_nhds.mp ht_M_div (ε / 3) (by positivity),
    (tendsto_order.mp ht_B_div).2 (ε / 3) (by positivity)] with n hn hL_n hM_n hB_n
  have hn_bs : baseStep c ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  obtain ⟨r, hr_lb, hr_ub, hC_eq⟩ := hC₀ T ω hn_bs 0 le_rfl
  rw [Real.exp_zero, one_mul, Complex.ofReal_zero] at hC_eq
  have hlogC : Real.log (normProd f c T n ω 0).re = invWeightSum f c T n ω + r := by
    rw [hC_eq, Real.log_exp]
  have hL_pos : 0 < ((T n ω).profileLaplace f 0).re := by
    simpa using (T n ω).profileLaplace_real_pos f 0
  have hC_pos : 0 < (normProd f c T n ω 0).re := by
    simpa using normProd_real_pos hf.pos c T n ω 0
  have hlogM_eq : Real.log (profileMartingale f c T n ω 0).re =
      Real.log ((T n ω).profileLaplace f 0).re - Real.log (normProd f c T n ω 0).re := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re, Complex.ofReal_zero,
      Real.log_div hL_pos.ne' hC_pos.ne']
  have hh_eq : invWeightSum f c T n ω / Real.log (n : ℝ) =
      Real.log ((T n ω).profileLaplace f 0).re / Real.log (n : ℝ) -
        Real.log (profileMartingale f c T n ω 0).re / Real.log (n : ℝ) -
        r / Real.log (n : ℝ) := by
    have hlin : invWeightSum f c T n ω =
        Real.log ((T n ω).profileLaplace f 0).re -
          Real.log (profileMartingale f c T n ω 0).re - r := by linarith
    rw [hlin]; field_simp [hlog_pos.ne']
  have hr_div : |r / Real.log (n : ℝ)| ≤ B₀ / Real.log (n : ℝ) := by
    rw [abs_div, abs_of_pos hlog_pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hr_lb, by linarith⟩) hlog_pos.le
  rw [Real.dist_eq, sub_zero] at hM_n
  rw [Real.dist_eq] at hL_n ⊢
  rw [hh_eq]
  obtain ⟨hL1, hL2⟩ := abs_lt.mp hL_n
  obtain ⟨hM1, hM2⟩ := abs_lt.mp hM_n
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr_div
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Repaired Lemma 3.11 (`\label{lemme equivalent ps h n}`), quantitative error bound: almost
surely, there exists a finite random variable $C(\omega) \ge 0$ such that for all $n \ge 1$,
$|\mathrm{h}_n - \log n| \le C(\omega) + \max_{0 \le k \le d(\mathcal{T}_n)} |S_k|$, and in
particular $|\mathrm{h}_n - \log n| \le \max(C(\omega), 1)
(1 + \max_{0 \le k \le d(\mathcal{T}_n)} |S_k|)$. -/
theorem ae_abs_invWeightSum_sub_log_le (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ n ≥ 1,
      |invWeightSum f c T n ω - Real.log (n : ℝ)| ≤
        C + ((Finset.range ((T n ω).treeDepth + 1)).sup' ⟨0, by simp⟩
          fun k ↦ |logWeightSum f k|) ∧
      |invWeightSum f c T n ω - Real.log (n : ℝ)| ≤
        max C 1 * (1 + (Finset.range ((T n ω).treeDepth + 1)).sup' ⟨0, by simp⟩
          fun k ↦ |logWeightSum f k|) := by
  obtain ⟨B₀, _, hC₀⟩ := normProd_ofReal_asymptotic_O1 hf 0
  have hae_M0 := hT.ae_tendsto_profileMartingaleLimit_ofReal hf (x := 0) (by norm_num)
  filter_upwards [hT.ae_pos_profileMartingaleLimit_zero hf h_erg, hae_M0] with ω hM_pos hM_tend
  have ht_re : Filter.Tendsto (fun n ↦ (profileMartingale f c T n ω 0).re)
      Filter.atTop (nhds (profileMartingaleLimit f c T ω 0).re) :=
    (Complex.continuous_re.tendsto _).comp hM_tend
  have ht_logM : Filter.Tendsto (fun n ↦ Real.log (profileMartingale f c T n ω 0).re)
      Filter.atTop (nhds (Real.log (profileMartingaleLimit f c T ω 0).re)) :=
    (Real.continuousAt_log hM_pos.ne').tendsto.comp ht_re
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht_logM 1 zero_lt_one
  let M_pref : ℝ := (Finset.range (max N 1)).sup' ⟨0, by simp⟩
    fun k ↦ |Real.log (profileMartingale f c T k ω 0).re|
  let M_log_bd : ℝ := max M_pref (|Real.log (profileMartingaleLimit f c T ω 0).re| + 1)
  have hM_log_all : ∀ n : ℕ, |Real.log (profileMartingale f c T n ω 0).re| ≤ M_log_bd := fun n ↦ by
    by_cases hnN : n < max N 1
    · exact (Finset.le_sup' (fun k ↦ |Real.log (profileMartingale f c T k ω 0).re|)
        (Finset.mem_range.mpr hnN)).trans (le_max_left _ _)
    · push Not at hnN
      have hd := hN n ((le_max_left N 1).trans hnN)
      rw [Real.dist_eq] at hd
      have htri := abs_sub_abs_le_abs_sub (Real.log (profileMartingale f c T n ω 0).re)
        (Real.log (profileMartingaleLimit f c T ω 0).re)
      exact (by linarith : |Real.log (profileMartingale f c T n ω 0).re| ≤
        |Real.log (profileMartingaleLimit f c T ω 0).re| + 1).trans (le_max_right _ _)
  let init_bd : ℝ := (Finset.range (baseStep c + 1)).sup' ⟨0, by simp⟩
    fun k ↦ |invWeightSum f c T k ω - Real.log (k : ℝ)|
  let C_ω : ℝ := max init_bd (B₀ + Real.log 2 + M_log_bd)
  have hCω_nn : 0 ≤ C_ω := (abs_nonneg _).trans
    ((Finset.le_sup' (fun k : ℕ ↦ |invWeightSum f c T k ω - Real.log (k : ℝ)|)
      (by simp : 0 ∈ Finset.range (baseStep c + 1))).trans (le_max_left _ _))
  refine ⟨C_ω, hCω_nn, fun n hn1 ↦ ?_⟩
  let M_S : ℝ := (Finset.range ((T n ω).treeDepth + 1)).sup' ⟨0, by simp⟩
    fun k ↦ |logWeightSum f k|
  have hMS_nn : 0 ≤ M_S := (abs_nonneg _).trans
    (Finset.le_sup' (fun k : ℕ ↦ |logWeightSum f k|)
      (by simp : 0 ∈ Finset.range ((T n ω).treeDepth + 1)))
  have hmain_le : |invWeightSum f c T n ω - Real.log (n : ℝ)| ≤ C_ω + M_S := by
    by_cases hn_bs : n < baseStep c
    · have hmem : n ∈ Finset.range (baseStep c + 1) := Finset.mem_range.mpr (by omega)
      have h1 : |invWeightSum f c T n ω - Real.log (n : ℝ)| ≤ C_ω :=
        (Finset.le_sup' (fun k : ℕ ↦ |invWeightSum f c T k ω - Real.log (k : ℝ)|) hmem).trans
          (le_max_left _ _)
      linarith
    · push Not at hn_bs
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      obtain ⟨r, hr_lb, hr_ub, hC_eq⟩ := hC₀ T ω hn_bs 0 le_rfl
      rw [Real.exp_zero, one_mul, Complex.ofReal_zero] at hC_eq
      have hL_pos : 0 < ((T n ω).profileLaplace f 0).re := by
        simpa using (T n ω).profileLaplace_real_pos f 0
      have hC_pos : 0 < (normProd f c T n ω 0).re := by
        simpa using normProd_real_pos hf.pos c T n ω 0
      have hlogM_eq : Real.log (profileMartingale f c T n ω 0).re =
          Real.log ((T n ω).profileLaplace f 0).re - (invWeightSum f c T n ω + r) := by
        rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re,
          Complex.ofReal_zero, Real.log_div hL_pos.ne' hC_pos.ne', hC_eq, Real.log_exp]
      obtain ⟨hL_lb, hL_ub⟩ := profileLaplace_zero_max_logWeightSum_bounds (T n ω) f
      have hlogL_lb : Real.log ((n : ℝ) + 1) - M_S ≤ Real.log ((T n ω).profileLaplace f 0).re := by
        have h := Real.log_le_log (by positivity) hL_lb
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
        linarith
      have hlogL_ub : Real.log ((T n ω).profileLaplace f 0).re ≤ Real.log ((n : ℝ) + 1) + M_S := by
        have h := Real.log_le_log hL_pos hL_ub
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
        linarith
      have hlog_n1_lb : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log hn_pos (by linarith)
      have hlog_n1_ub : Real.log ((n : ℝ) + 1) ≤ Real.log (n : ℝ) + Real.log 2 := by
        have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          linarith
        exact (Real.log_le_log (by positivity) h1).trans_eq (by
          rw [Real.log_mul two_ne_zero hn_pos.ne']; ring)
      have hM_abs := abs_le.mp (hM_log_all n)
      have hC_ge : B₀ + Real.log 2 + M_log_bd ≤ C_ω := le_max_right _ _
      have h2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      exact abs_le.mpr ⟨by linarith [hM_abs.1, hM_abs.2], by linarith [hM_abs.1, hM_abs.2]⟩
  refine ⟨hmain_le, hmain_le.trans ?_⟩
  have h1 : C_ω ≤ max C_ω 1 := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max C_ω 1 := le_max_right _ _
  nlinarith

/-- Remark 1.2 (`depth_weighted_trees.tex`, lines 240–241): when `f` is periodic with period
`p ≥ 1` and satisfies `HasErgodicLogWeight f 0`, $\mathrm{h}_n = \log n + O(1)$ almost surely. -/
theorem ae_abs_invWeightSum_sub_log_le_of_periodic (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {p : ℕ} (hp : 1 ≤ p) (hper : Function.Periodic f p) :
    ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ n ≥ 1, |invWeightSum f c T n ω - Real.log (n : ℝ)| ≤ C := by
  have hSp_zero : logWeightSum f p = 0 := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hmul : ∀ m : ℕ, logWeightSum f (m * p) = (m : ℝ) * logWeightSum f p := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hshift : ∑ k ∈ Finset.range p, Real.log (f (m * p + k)) = logWeightSum f p := by
          rw [logWeightSum_def]
          refine Finset.sum_congr rfl fun k _ ↦ congrArg Real.log ?_
          simpa [Nat.add_comm] using hper.nat_mul m k
        rw [Nat.succ_mul, logWeightSum_def, Finset.sum_range_add, ← logWeightSum_def, ih, hshift,
          Nat.cast_add, Nat.cast_one]
        ring
    have hsubseq : Filter.Tendsto
        (fun m : ℕ ↦ logWeightSum f ((m + 1) * p) / (((m + 1) * p : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      (hasErgodicLogWeight_iff.mp h_erg).comp
        (Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun m hm ↦ by nlinarith⟩)
    have hconst : ∀ m : ℕ, logWeightSum f ((m + 1) * p) / (((m + 1) * p : ℕ) : ℝ) =
        logWeightSum f p / (p : ℝ) := fun m ↦ by
      rw [hmul (m + 1), Nat.cast_mul]
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm1_ne, hp_pos.ne']
    simp_rw [hconst] at hsubseq
    have hdiv0 : logWeightSum f p / (p : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hsubseq
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hp_pos.ne'
  let M_per : ℝ := (Finset.range p).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun r ↦ |logWeightSum f r|
  have hS_bdd : ∀ k : ℕ, |logWeightSum f k| ≤ M_per := fun k ↦ by
    have hmod : logWeightSum f k = logWeightSum f (k % p) := by
      conv_lhs => rw [← Nat.div_add_mod k p]
      have hdiv_zero : ∀ q r : ℕ, logWeightSum f (p * q + r) = logWeightSum f r := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          intro r
          have hshift : ∑ j ∈ Finset.range p, Real.log (f (p * q + j)) = logWeightSum f p := by
            rw [logWeightSum_def]
            refine Finset.sum_congr rfl fun j _ ↦ congrArg Real.log ?_
            rw [Nat.mul_comm p q]
            simpa [Nat.add_comm] using hper.nat_mul q j
          have hshift2 : ∑ x ∈ Finset.range r, Real.log (f ((p * q + p) + x)) =
              ∑ x ∈ Finset.range r, Real.log (f (p * q + x)) :=
            Finset.sum_congr rfl fun x _ ↦ congrArg Real.log
              (by rw [show (p * q + p) + x = (p * q + x) + p by ring, hper (p * q + x)])
          have hsplit : p * (q + 1) + r = (p * q + p) + r := by ring
          rw [hsplit, logWeightSum_def, Finset.sum_range_add, Finset.sum_range_add, hshift,
            hSp_zero, add_zero, hshift2, ← Finset.sum_range_add, ← logWeightSum_def, ih r]
      exact hdiv_zero (k / p) (k % p)
    rw [hmod]
    exact Finset.le_sup' (fun r ↦ |logWeightSum f r|)
      (Finset.mem_range.mpr (Nat.mod_lt k (by omega)))
  filter_upwards [hT.ae_abs_invWeightSum_sub_log_le hf h_erg] with ω ⟨C, hC_nn, hC⟩
  have hMp_nn : 0 ≤ M_per := (abs_nonneg _).trans
    (Finset.le_sup' (fun r ↦ |logWeightSum f r|) (Finset.mem_range.mpr (by omega : 0 < p)))
  refine ⟨C + M_per, add_nonneg hC_nn hMp_nn, fun n hn1 ↦ (hC n hn1).1.trans (add_le_add le_rfl ?_)⟩
  exact Finset.sup'_le _ _ fun k _ ↦ hS_bdd k

end Lemma39AndLemma311

end IsDepthWeightedTreeProcess

end Papers.arxiv_2607_05366
