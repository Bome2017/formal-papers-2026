module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaimin Shah, Martina Cardone, Alex Dytso,
   "Functional Properties of the Focal-Entropy", arXiv:2603.02533 (v1),
   https://arxiv.org/abs/2603.02533v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2603_02533.OptimizerAsymptotics
public import Papers.arxiv_2603_02533.RelativeEntropy
public import Papers.arxiv_2603_02533.ThreeBins

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Data.List.SignVariations

/-!
# Boundary-Case Witnesses and Joint Non-Vacuity (`arXiv:2603.02533`)

Boundary-case witnesses for `README.md#formalization-notes` together with a concrete
intended-domain joint non-vacuity check for Jaimin Shah, Martina Cardone, and Alex Dytso,
*Functional Properties of the Focal-Entropy* (`arXiv:2603.02533v1`), proved in Lean under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All probability-distribution witnesses are constructed on canonical `PMF` carriers (`PMF Bool`,
`PMF (Fin 3)`, `PMF (Fin 4)`, `PMF (Fin 5)`, `PMF (Fin 6)`) satisfying the paper's standing
finite-entropy assumption `InformationTheory.pmfShannonEntropy P < ⊤`.

## Main declarations

* **Boundary $\gamma = 0$ witnesses**: `focalLossDeriv_zero_range_counterexample`,
  `phiFocal_zero_boundary_witness`, `nonuniform_fin6_zero_boundsAlpha_eq`.
* **Point-mass $|\mathcal{S}| = 1$ boundary witnesses on `PMF Bool`**:
  `pure_bool_no_focalAlphaStar`, `pure_bool_focalOptim_and_supportHarmonicMean`,
  `pure_bool_focalLogPartition_const_and_focalRho_zero`.
* **Non-uniform fixed-point witness on `PMF (Fin 4)`**:
  `exists_nonuniform_fin4_focalOptim_eq_self`.
* **Uniform-distribution boundary witnesses**: `uniform_fin6_boundsAlpha_eq`,
  `uniform_fin5_roots_coalesce`, `uniform_bool_binary_and_gammaZero_witness`.
* **Intended-domain joint non-vacuity check**: `intendedTernaryPMF`, `intendedTernaryPMF_def`,
  `intendedTernaryPMF_apply`, `intendedTernaryPMF_joint_nonvacuity`.

## Source correspondence

* `AISTATS_arXiv_v2.tex` (`arXiv:2603.02533v1`): Section 2
  (`prop:AnalyticalPropFocalLossInverse`, Eq. (13); `prop:properties_of_phi_gamma`), Section 3.3
  (`thm:MinimizationFocalEntropy`, `cor:ConseqTheorem1`), Section 3.4 (`prop:BoundsAlpha`),
  Section 4.1 (`eq:PGmmaStar0Inft`, Eq. (35)), Section 4.2 (`lem:minimum_num_sign_change`,
  `lemma:Roots`, `cor:NumberOfSignChanges`), Sections 4.3–4.4 (`prop:binary_regime`,
  `thm:SuffCondGammaMajor`, `prop:SuffCond1Positive`), and Section 4.6 (`lemma:Prophgamma`,
  `prop:RelatEntropyRelation`).

## Formalization Notes

Compiling boundary-case witnesses for `README.md#formalization-notes`: (1) at $\gamma = 0$,
$\mathsf{L}_0'(p) = -1/p$ has range $(-\infty, -1)$, $-1/t \to +\infty$ as $t \to 0^-$,
$\phi_0(p) = 1$ on $(0, 1)$, and even for a non-uniform law on `Fin 6` with $p_{\max} = 1/5 <
\mathrm{w}$ ($\kappa(p_{\max}) > 0$) Eq. (29) collapses to equality
(`nonuniform_fin6_zero_boundsAlpha_eq`); (2) on `PMF.pure true` ($|\mathcal{S}| = 1$),
$F(\alpha) < 1$ for $\alpha, \gamma > 0$, both terms of Eq. (35) vanish for $\gamma > 1$,
$h_\gamma = 0$ on $[0, \infty)$, and $\rho_\gamma = 0$ for $\gamma > 0$; (3) on `Fin 4`
($\gamma = 1$), a non-uniform full-support $P_X$ satisfies $P_1^\star = P_X$ with $0$ sign
variations; (4) uniform laws yield equality in Eq. (29) (`Fin 6`), root coalescence
$p_{\gamma,a} = p_{\gamma,b} = p_\gamma^+$ (`Fin 5`), and $d = 0$ with $p_{\gamma,b} = p_{\max}$
on `Bool` at $\gamma = 2$. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped BigOperators ENNReal NNReal Topology
namespace Papers.arxiv_2603_02533
/-! ### Private Helpers -/
private lemma pmfShannonEntropy_lt_top_of_finite {X : Type*} [Finite X] (P : PMF X) :
    InformationTheory.pmfShannonEntropy P < ⊤ := by
  cases nonempty_fintype X
  rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  exact ENNReal.ofReal_lt_top
private lemma signVariations_replicate_zero :
    ∀ n : ℕ, (List.replicate n (0 : ℝ)).signVariations = 0
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, List.signVariations_cons, signVariations_replicate_zero n]; simp
private lemma signVariations_ofFn_zero_vec (n : ℕ) :
    (List.ofFn (0 : Fin n → ℝ)).signVariations = 0 := by
  have hrep : List.ofFn (0 : Fin n → ℝ) = List.replicate n (0 : ℝ) := List.ofFn_const n (0 : ℝ)
  rw [hrep]; exact signVariations_replicate_zero n
private lemma uniformFintype_probs_and_alphaStar {X : Type*} [Fintype X] [Nonempty X]
    (hcard : 1 < Fintype.card X) {γ : ℝ} (hγ : 0 ≤ γ) :
    let P := PMF.uniformFintype X
    let hS : P.support.Finite := Set.toFinite P.support
    P.support.Nontrivial ∧ hS.toFinset.card = Fintype.card X ∧
      supportMinProb P hS = 1 / (Fintype.card X : ℝ) ∧
      supportMaxProb P hS = 1 / (Fintype.card X : ℝ) ∧
      focalAlphaStar γ P = phiFocal γ (1 / (Fintype.card X : ℝ)) := by
  set P := PMF.uniformFintype X
  set hS : P.support.Finite := Set.toFinite P.support
  have hnt_type : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  have hN : P.support.Nontrivial := ⟨x₁, by simp [P], x₂, by simp [P], hne⟩
  have hfin : hS.toFinset = Finset.univ := by ext x; simp [P]
  have hcard_eq : hS.toFinset.card = Fintype.card X := by rw [hfin, Finset.card_univ]
  have hval : ∀ x : X, (P x).toReal = 1 / (Fintype.card X : ℝ) := fun x ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have hmin : supportMinProb P hS = 1 / (Fintype.card X : ℝ) := by
    rw [supportMinProb_def]; simp_rw [hval]; exact Finset.inf'_const _ _
  have hmax : supportMaxProb P hS = 1 / (Fintype.card X : ℝ) := by
    rw [supportMaxProb_def]; simp_rw [hval]; exact Finset.sup'_const _ _
  have hlo := supportMinProb_mul_le_focalAlphaStar hγ hS hN
  have hhi := focalAlphaStar_le_supportMaxProb_mul hγ hS hN
  rw [hmin, hcard_eq] at hlo; rw [hmax, hcard_eq] at hhi
  refine ⟨hN, hcard_eq, hmin, hmax, ?_⟩
  rw [phiFocal_def]
  linarith [show (1 / (Fintype.card X : ℝ)) * (-focalLossDeriv γ (1 / (Fintype.card X : ℝ))) =
    -(1 / (Fintype.card X : ℝ)) * focalLossDeriv γ (1 / (Fintype.card X : ℝ)) by ring]

/-! ### Boundary $\gamma = 0$ Analytical Witnesses -/

/-- At $\gamma = 0$, the derivative $\mathsf{L}_0'(p) = -1/p$ omits $-1/2 \in (-\infty, 0)$ on
$(0, 1)$, and the closed-form expression $-1/t$ diverges to $+\infty$ as $t \to 0^-$. -/
theorem focalLossDeriv_zero_range_counterexample :
    (¬ ∃ p ∈ Ioo (0 : ℝ) 1, focalLossDeriv 0 p = -1 / 2) ∧
      Tendsto (fun t : ℝ ↦ -1 / t) (𝓝[<] 0) atTop := by
  constructor
  · rintro ⟨p, hp, heq⟩
    have hlt : focalLossDeriv 0 p < -1 := by
      simpa [focalDerivUpper_zero] using mapsTo_focalLossDeriv (le_rfl : (0 : ℝ) ≤ 0) hp
    linarith
  · rw [tendsto_atTop]; intro B
    have hpos : 0 < max B 0 + 1 := by linarith [le_max_right B 0]
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (inv_pos.mpr hpos))] with t ht
    have hgt : max B 0 + 1 < (-t)⁻¹ :=
      (lt_inv_comm₀ (neg_pos.mpr ht.2) hpos).mp (by linarith [ht.1])
    have hdiv : -1 / t = (-t)⁻¹ := by field_simp [ht.2.ne]
    linarith [le_max_left B 0]

/-- At $\gamma = 0$, the auxiliary function $\phi_0(p)$ equals $1$ throughout $(0, 1)$, tends to
$1$ as $p \to 1^-$, fails strict antitonicity on $\{p \in (0, 1) \mid \kappa(p) < 0\}$, and has no
unique maximizer on $(0, 1)$. -/
theorem phiFocal_zero_boundary_witness :
    (∀ p ∈ Ioo (0 : ℝ) 1, phiFocal 0 p = 1) ∧
      Tendsto (phiFocal 0) (𝓝[<] 1) (𝓝 1) ∧
      kappaFocal (1 / 2) < 0 ∧
      ¬ StrictAntiOn (phiFocal 0) {p ∈ Ioo 0 1 | kappaFocal p < 0} ∧
      ¬ ∃! p : ℝ, p ∈ Ioo 0 1 ∧ IsMaxOn (phiFocal 0) (Ioo 0 1) p := by
  have hconst : ∀ p ∈ Ioo (0 : ℝ) 1, phiFocal 0 p = 1 := fun p hp ↦
    phiFocal_zero_eq hp.1.ne' hp.2.ne
  have hw_oo : wConst ∈ Ioo 0 1 := ⟨wConst_mem_Ioo.1, wConst_mem_Ioo.2.trans (by norm_num)⟩
  have hκ_half : kappaFocal (1 / 2) < 0 :=
    kappaFocal_wConst ▸ kappaFocal_strictAntiOn hw_oo ⟨by norm_num, by norm_num⟩ wConst_mem_Ioo.2
  have hκ_34 : kappaFocal (3 / 4) < 0 := kappaFocal_wConst ▸ kappaFocal_strictAntiOn hw_oo
    ⟨by norm_num, by norm_num⟩ (wConst_mem_Ioo.2.trans (by norm_num))
  refine ⟨hconst, tendsto_const_nhds.congr' ?_, hκ_half, fun hanti ↦ ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp; exact (hconst p hp).symm
  · have hlt := hanti ⟨⟨by norm_num, by norm_num⟩, hκ_half⟩
      ⟨⟨by norm_num, by norm_num⟩, hκ_34⟩ (by norm_num : (1 / 2 : ℝ) < 3 / 4)
    rw [hconst (1 / 2) ⟨by norm_num, by norm_num⟩,
      hconst (3 / 4) ⟨by norm_num, by norm_num⟩] at hlt
    exact lt_irrefl 1 hlt
  · rintro ⟨p, _, hp_uniq⟩
    have hmax : ∀ q ∈ Ioo (0 : ℝ) 1, IsMaxOn (phiFocal 0) (Ioo 0 1) q := fun q hq r hr ↦ by
      change phiFocal 0 r ≤ phiFocal 0 q; rw [hconst q hq, hconst r hr]
    have h1 := hp_uniq (1 / 3) ⟨⟨by norm_num, by norm_num⟩, hmax (1 / 3) ⟨by norm_num, by norm_num⟩⟩
    have h2 := hp_uniq (2 / 3) ⟨⟨by norm_num, by norm_num⟩, hmax (2 / 3) ⟨by norm_num, by norm_num⟩⟩
    linarith

/-- On a non-uniform full-support distribution over `Fin 6` with weights
$(1/5, 1/5, 1/5, 1/5, 3/20, 1/20)$ ($p_{\min} = 1/20 < 1/5 = p_{\max} < \mathrm{w}$),
$\kappa(p_{\max}) > 0$ holds, yet at $\gamma = 0$ we have
$\phi_0(p_{\min}) = \alpha_0^\star = \phi_0(p_{\max}) = 1$. -/
theorem nonuniform_fin6_zero_boundsAlpha_eq :
    ∃ P : PMF (Fin 6),
      P.support = Set.univ ∧
        InformationTheory.pmfShannonEntropy P < ⊤ ∧
        supportMinProb P (Set.toFinite _) < supportMaxProb P (Set.toFinite _) ∧
        (0 : ℝ) < kappaFocal (supportMaxProb P (Set.toFinite _)) ∧
        phiFocal 0 (supportMinProb P (Set.toFinite _)) = focalAlphaStar 0 P ∧
        focalAlphaStar 0 P = phiFocal 0 (supportMaxProb P (Set.toFinite _)) := by
  let w : Fin 6 → ℝ≥0∞ := ![1 / 5, 1 / 5, 1 / 5, 1 / 5, 3 / 20, 1 / 20]
  have hw_ne_top : ∀ i : Fin 6, w i ≠ ⊤ := fun i ↦ by fin_cases i <;> simp [w, ENNReal.div_ne_top]
  have hw_sum : ∑ i : Fin 6, w i = 1 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr fun i _ ↦ hw_ne_top i)
      ENNReal.one_ne_top, ENNReal.toReal_sum (fun i _ ↦ hw_ne_top i)]
    simp [Fin.sum_univ_six, w, ENNReal.toReal_div]
    norm_num
  let P : PMF (Fin 6) := PMF.ofFintype w hw_sum
  have hsupp : P.support = Set.univ := by
    ext i
    simp only [mem_univ, iff_true, PMF.mem_support_iff, P, PMF.ofFintype_apply]
    fin_cases i <;> simp [w, ENNReal.div_eq_zero_iff]
  have h0S : (0 : Fin 6) ∈ P.support := by simp [hsupp]
  have h5S : (5 : Fin 6) ∈ P.support := by simp [hsupp]
  have hN : P.support.Nontrivial := ⟨0, h0S, 5, h5S, by decide⟩
  have hP0 : (P 0).toReal = 1 / 5 := by simp [P, w]
  have hP5 : (P 5).toReal = 1 / 20 := by simp [P, w]
  have hP_bounds : ∀ i : Fin 6, 1 / 20 ≤ (P i).toReal ∧ (P i).toReal ≤ 1 / 5 := fun i ↦ by
    fin_cases i <;> (simp [P, w, ENNReal.toReal_div]; norm_num)
  have hmin : supportMinProb P (Set.toFinite _) = 1 / 20 :=
    le_antisymm ((supportMinProb_le_toReal P (Set.toFinite _) h5S).trans_eq hP5)
      (by rw [supportMinProb_def]; exact Finset.le_inf' _ _ fun i _ ↦ (hP_bounds i).1)
  have hmax : supportMaxProb P (Set.toFinite _) = 1 / 5 :=
    le_antisymm (by rw [supportMaxProb_def]; exact Finset.sup'_le _ _ fun i _ ↦ (hP_bounds i).2)
      (hP0.symm.trans_le (toReal_le_supportMaxProb P (Set.toFinite _) h0S))
  have hκ_pos : 0 < kappaFocal (supportMaxProb P (Set.toFinite _)) := by
    rw [hmax]; exact kappaFocal_pos_of_lt_wConst (by norm_num) wConst_mem_Ioo_fifth_fourth.1
  have hα : focalAlphaStar 0 P = 1 := focalAlphaStar_zero hN
  have hphi_min : phiFocal 0 (supportMinProb P (Set.toFinite _)) = 1 := by
    rw [hmin]; exact phiFocal_zero_eq (by norm_num) (by norm_num)
  have hphi_max : phiFocal 0 (supportMaxProb P (Set.toFinite _)) = 1 := by
    rw [hmax]; exact phiFocal_zero_eq (by norm_num) (by norm_num)
  exact ⟨P, hsupp, pmfShannonEntropy_lt_top_of_finite P, by rw [hmin, hmax]; norm_num, hκ_pos,
    by rw [hphi_min, hα], by rw [hα, hphi_max]⟩

/-! ### Point-Mass $|\mathcal{S}| = 1$ Boundary Witnesses on `PMF Bool` -/

/-- On the Dirac point mass `PMF.pure true` over `Bool` ($|\mathcal{S}| = 1$), Shannon entropy is
finite, yet for every $\gamma > 0$ and $\alpha > 0$ the normalization sum satisfies
$F(\alpha) < 1$, so no finite positive multiplier solves $F(\alpha) = 1$. -/
theorem pure_bool_no_focalAlphaStar {γ : ℝ} (hγ : 0 < γ) :
    (PMF.pure true).support.encard = 1 ∧
      InformationTheory.pmfShannonEntropy (PMF.pure true) < ⊤ ∧
      ∀ α > 0, focalNormFunc γ (PMF.pure true) α < 1 := by
  refine ⟨by rw [PMF.support_pure, Set.encard_singleton],
    pmfShannonEntropy_lt_top_of_finite (PMF.pure true), fun α hα ↦ ?_⟩
  rw [focalNormFunc_def]
  classical
  have htsum : (∑' x : Bool, if x ∈ (PMF.pure true).support then
        focalLossDerivInvExt γ (-α / (PMF.pure true x).toReal) else (0 : ℝ)) =
      focalLossDerivInvExt γ (-α / (PMF.pure true true).toReal) := by
    rw [tsum_eq_single true]; · simp
    · intro b hb; simp [hb]
  have ht : -α < focalDerivUpper γ := by rw [focalDerivUpper_of_pos hγ]; linarith
  rw [htsum, PMF.pure_apply_self, ENNReal.toReal_one, div_one, focalLossDerivInvExt_of_lt ht]
  exact focalLossDerivInv_lt_one hγ.le ht

/-- On the point mass `PMF.pure true` over `Bool` ($|\mathcal{S}| = 1$), $P_\gamma^\star$ equals
`PMF.pure true` and the support harmonic mean equals $1$, while for $\gamma > 1$ both
$-\mathsf{L}_\gamma'(1/|\mathcal{S}|) \mathsf{HM}(P_X)$ and $\gamma (1 - 1/|\mathcal{S}|)^\gamma$
vanish identically. -/
theorem pure_bool_focalOptim_and_supportHarmonicMean {γ : ℝ} (hγ : 1 < γ) :
    InformationTheory.pmfShannonEntropy (PMF.pure true) < ⊤ ∧
      focalOptim γ (PMF.pure true) = PMF.pure true ∧
      supportHarmonicMean (PMF.pure true) (Set.toFinite _) = 1 ∧
      -focalLossDeriv γ (1 / ((Set.toFinite (PMF.pure true).support).toFinset.card : ℝ)) *
          supportHarmonicMean (PMF.pure true) (Set.toFinite _) = 0 ∧
      γ * (1 - 1 / ((Set.toFinite (PMF.pure true).support).toFinset.card : ℝ)) ^ γ = 0 := by
  have hsub : (PMF.pure true).support.Subsingleton :=
    PMF.support_pure true ▸ Set.subsingleton_singleton
  have hfin : (Set.toFinite (PMF.pure true).support).toFinset = {true} := by ext b; simp
  have hcard : ((Set.toFinite (PMF.pure true).support).toFinset.card : ℝ) = 1 := by
    rw [hfin]; simp
  have hhm : supportHarmonicMean (PMF.pure true) (Set.toFinite _) = 1 := by
    rw [supportHarmonicMean_def, hfin]; simp
  refine ⟨pmfShannonEntropy_lt_top_of_finite (PMF.pure true),
    focalOptim_of_subsingleton γ hsub, hhm, ?_, ?_⟩
  · rw [hcard, div_one, hhm, mul_one, focalLossDeriv_def, sub_self,
      Real.zero_rpow (by linarith : γ - 1 ≠ 0)]; ring
  · rw [hcard, div_one, sub_self, Real.zero_rpow (by linarith : γ ≠ 0), mul_zero]

/-- On the point mass `PMF.pure true` over `Bool`, the log-partition function $h_\gamma(P_X)$ is
identically zero on $[0, \infty)$ (hence not strictly increasing), and the modulating weight
$\rho_\gamma(P_X, P_X)$ vanishes for every $\gamma > 0$. -/
theorem pure_bool_focalLogPartition_const_and_focalRho_zero :
    (∀ γ ≥ 0, focalLogPartition γ (PMF.pure true) = 0) ∧
      ¬ StrictMonoOn (fun γ ↦ focalLogPartition γ (PMF.pure true)) (Ici 0) ∧
      ∀ γ > 0, focalRho γ (PMF.pure true) (PMF.pure true) = 0 := by
  refine ⟨fun γ _ ↦ focalLogPartition_pure γ true, fun hmono ↦ ?_, fun γ hγ ↦ ?_⟩
  · have hlt := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
    simp only [focalLogPartition_pure] at hlt; exact lt_irrefl 0 hlt
  · refine le_antisymm ?_ (focalRho_nonneg γ (PMF.pure true) (PMF.pure true))
    by_contra! hpos
    rcases (focalRho_pos_iff hγ.le (PMF.pure true) (PMF.pure true)).mp hpos with rfl | ⟨x, hx, hlt⟩
    · exact lt_irrefl 0 hγ
    · rw [PMF.support_pure, mem_singleton_iff] at hx; subst hx; simp at hlt

/-! ### Non-Uniform Fixed Point on `PMF (Fin 4)` -/

private lemma continuousOn_phiFocal_one_Ioo : ContinuousOn (phiFocal 1) (Ioo 0 1) :=
  ((continuousOn_phiFocalExt zero_le_one).mono Ioo_subset_Icc_self).congr
    fun _ hp ↦ (phiFocalExt_of_mem_Ioo hp).symm

private lemma exists_fin4_fixedPoint_param :
    ∃ b ∈ Ioo (1 / 4 : ℝ) (1 / 3), phiFocal 1 (1 - 3 * b) = phiFocal 1 b := by
  let f : ℝ → ℝ := fun b ↦ phiFocal 1 (1 - 3 * b) - phiFocal 1 b
  set D₁ : ℝ := 1 * (1 - (1 / 4 : ℝ)) ^ ((1 : ℝ) - 2) * (1 / 4) *
    Real.log (1 / (1 / 4)) * (kappaFocal (1 / 4) - 1)
  have hD₁_neg : D₁ < 0 := by
    have hκ : kappaFocal (1 / 4) ≤ 0 :=
      kappaFocal_nonpos_of_ge_wConst wConst_mem_Ioo_fifth_fourth.2.le (by norm_num)
    have hpos : 0 < 1 * (1 - (1 / 4 : ℝ)) ^ ((1 : ℝ) - 2) * (1 / 4) * Real.log (1 / (1 / 4)) :=
      mul_pos (mul_pos (mul_pos zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num))
        (Real.log_pos (by norm_num))
    exact mul_neg_of_pos_of_neg hpos (by linarith)
  have hf_quarter : f (1 / 4) = 0 := by
    dsimp only [f]; rw [show (1 : ℝ) - 3 * (1 / 4) = 1 / 4 by ring, sub_self]
  have hf_deriv : HasDerivAt f (-4 * D₁) (1 / 4) := by
    have hlin : HasDerivAt (fun b : ℝ ↦ 1 - 3 * b) (-3) (1 / 4) := by
      simpa using (hasDerivAt_const (1 / 4 : ℝ) (1 : ℝ)).fun_sub
        ((hasDerivAt_id (1 / 4 : ℝ)).const_mul (3 : ℝ))
    have hphi := hasDerivAt_phiFocal 1 (p := (1 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩
    have hphi_comp : HasDerivAt (phiFocal 1) D₁ ((fun b : ℝ ↦ 1 - 3 * b) (1 / 4)) := by
      dsimp only; rw [show (1 : ℝ) - 3 * (1 / 4) = 1 / 4 by ring]; exact hphi
    have hcomp : HasDerivAt (fun b : ℝ ↦ phiFocal 1 (1 - 3 * b)) (D₁ * (-3)) (1 / 4) :=
      (HasDerivAt.comp (h₂ := phiFocal 1) (h := fun b : ℝ ↦ 1 - 3 * b) (1 / 4) hphi_comp
        hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact (hcomp.fun_sub hphi).congr_deriv (by ring)
  have hsub_ne : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx ↦ (mem_Ioi.mp hx).ne'
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (1 / 4 + t) - f (1 / 4)))
      (𝓝[>] 0) (𝓝 (-4 * D₁)) := by
    simpa only [smul_eq_mul] using hf_deriv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub_ne)
  obtain ⟨t, ht_gt, ht_mem⟩ :=
    ((hslope.eventually (Ioi_mem_nhds (by linarith : 0 < -4 * D₁))).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 12))).exists
  set b₁ : ℝ := 1 / 4 + t with hb₁_def
  have hb₁_mem : b₁ ∈ Ioo (1 / 4) (1 / 3) :=
    ⟨by linarith [hb₁_def, ht_mem.1], by linarith [hb₁_def, ht_mem.2]⟩
  have hfb₁_pos : 0 < f b₁ := by
    rw [hf_quarter, sub_zero] at ht_gt
    exact pos_of_mul_pos_right ht_gt (inv_nonneg.mpr ht_mem.1.le)
  have hlim_left : Tendsto (fun b : ℝ ↦ phiFocal 1 (1 - 3 * b)) (𝓝[<] (1 / 3)) (𝓝 1) := by
    have hmap : Tendsto (fun b : ℝ ↦ 1 - 3 * b) (𝓝[<] (1 / 3)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun b : ℝ ↦ 1 - 3 * b) (1 / 3) :=
          (continuous_const.fun_sub (continuous_const.fun_mul continuous_id)).continuousAt
        have h0 : (1 : ℝ) - 3 * (1 / 3) = 0 := by ring
        exact h0 ▸ hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 / 3)))
      · filter_upwards [self_mem_nhdsWithin] with b hb; rw [mem_Ioi]; linarith [mem_Iio.mp hb]
    exact (tendsto_phiFocal_nhdsGT_zero 1).comp hmap
  have hlim_right : Tendsto (phiFocal 1) (𝓝[<] (1 / 3)) (𝓝 (phiFocal 1 (1 / 3))) :=
    (continuousOn_phiFocal_one_Ioo.continuousAt
      (Ioo_mem_nhds (by norm_num) (by norm_num))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 / 3)))
  have hphi_third_gt : 1 < phiFocal 1 (1 / 3) := by
    have hlog3 : 1 < Real.log 3 := by
      simpa using Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
    rw [phiFocal_eq (by norm_num : (1 / 3 : ℝ) ≠ 0), sub_self, Real.rpow_zero, one_mul,
      show (1 : ℝ) / (1 / 3) = 3 by norm_num]; linarith
  obtain ⟨b₂, hfb₂_lt, hb₂_mem⟩ :=
    (((hlim_left.sub hlim_right).eventually
      (Iio_mem_nhds (by linarith : 1 - phiFocal 1 (1 / 3) < 0))).and
      (Ioo_mem_nhdsLT hb₁_mem.2)).exists
  have hf_cont : ContinuousOn f (Icc b₁ b₂) :=
    (continuousOn_phiFocal_one_Ioo.comp
      (continuous_const.fun_sub (continuous_const.fun_mul continuous_id)).continuousOn
      fun b hb ↦ ⟨by dsimp only [id_eq]; linarith [hb.2, hb₂_mem.2],
        by dsimp only [id_eq]; linarith [hb.1, hb₁_mem.1]⟩).sub
      (continuousOn_phiFocal_one_Ioo.mono
        fun b hb ↦ ⟨by linarith [hb.1, hb₁_mem.1], by linarith [hb.2, hb₂_mem.2]⟩)
  obtain ⟨b, hb_cc, hfb_zero⟩ := intermediate_value_Icc' hb₂_mem.1.le hf_cont
    ⟨hfb₂_lt.le, hfb₁_pos.le⟩
  exact ⟨b, ⟨hb₁_mem.1.trans_le hb_cc.1, hb_cc.2.trans_lt hb₂_mem.2⟩, sub_eq_zero.mp hfb_zero⟩

/-- There exists a full-support non-uniform distribution $P_X$ on `Fin 4` ($|\mathcal{S}| = 4$)
with finite Shannon entropy such that at $\gamma = 1$, $P_1^\star = P_X$ and the sorted
difference vector $d$ vanishes identically with zero sign variations. -/
theorem exists_nonuniform_fin4_focalOptim_eq_self :
    ∃ P : PMF (Fin 4),
      P.support = Set.univ ∧
        InformationTheory.pmfShannonEntropy P < ⊤ ∧
        (∃ i j : Fin 4, P i ≠ P j) ∧
        focalOptim 1 P = P ∧
        supportDiffVec 1 P (Set.toFinite _) = 0 ∧
        List.signVariations (List.ofFn (supportDiffVec 1 P (Set.toFinite _))) = 0 := by
  obtain ⟨b, hb_mem, hphi_eq⟩ := exists_fin4_fixedPoint_param
  set a : ℝ := 1 - 3 * b
  have ha_pos : 0 < a := by dsimp only [a]; linarith [hb_mem.2]
  have hb_pos : 0 < b := by linarith [hb_mem.1]
  have hab_ne : a ≠ b := by dsimp only [a]; linarith [hb_mem.1]
  let w : Fin 4 → ℝ≥0∞ :=
    ![ENNReal.ofReal b, ENNReal.ofReal b, ENNReal.ofReal b, ENNReal.ofReal a]
  have hw_sum : ∑ i : Fin 4, w i = 1 := by
    rw [Fin.sum_univ_four, show w 0 = ENNReal.ofReal b from rfl,
      show w 1 = ENNReal.ofReal b from rfl, show w 2 = ENNReal.ofReal b from rfl,
      show w 3 = ENNReal.ofReal a from rfl,
      ← ENNReal.ofReal_add hb_pos.le hb_pos.le,
      ← ENNReal.ofReal_add (add_nonneg hb_pos.le hb_pos.le) hb_pos.le,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hb_pos.le hb_pos.le) hb_pos.le) ha_pos.le,
      show b + b + b + a = 1 by dsimp only [a]; ring, ENNReal.ofReal_one]
  let P : PMF (Fin 4) := PMF.ofFintype w hw_sum
  have hP_toReal : ∀ i : Fin 4, (P i).toReal = b ∨ (P i).toReal = a := fun i ↦ by
    fin_cases i
    · exact Or.inl (by simp [P, w, hb_pos.le])
    · exact Or.inl (by simp [P, w, hb_pos.le])
    · exact Or.inl (by simp [P, w, hb_pos.le])
    · exact Or.inr (by simp [P, w, ha_pos.le])
  have hsupp : P.support = Set.univ := by
    ext i; simp only [mem_univ, iff_true, PMF.mem_support_iff, P, PMF.ofFintype_apply]
    fin_cases i <;> simp [w, hb_pos, ha_pos]
  have hne03 : P 0 ≠ P 3 := fun heq ↦ by
    have h0 : (P 0).toReal = b := by simp [P, w, hb_pos.le]
    have h3 : (P 3).toReal = a := by simp [P, w, ha_pos.le]
    rw [heq, h3] at h0; exact hab_ne h0
  have hopt : focalOptim 1 P = P := by
    rw [focalOptim_eq_self_iff zero_le_one P]; refine Or.inr fun x₁ _ x₂ _ ↦ ?_
    rcases hP_toReal x₁ with h₁ | h₁ <;> rcases hP_toReal x₂ with h₂ | h₂ <;>
      simp [h₁, h₂, hphi_eq]
  have hdiff : supportDiffVec 1 P (Set.toFinite _) = 0 :=
    (supportDiffVec_eq_zero_iff zero_le_one P (Set.toFinite _)).mpr hopt
  refine ⟨P, hsupp, pmfShannonEntropy_lt_top_of_finite P, ⟨0, 3, hne03⟩, hopt, hdiff, ?_⟩
  rw [hdiff]; exact signVariations_ofFn_zero_vec _

/-! ### Uniform-Distribution Boundary Witnesses -/

/-- On the uniform distribution over `Fin 6` ($p_{\min} = p_{\max} = 1/6$), choosing
$\gamma = \kappa(1/6)/2$ satisfies $0 < \gamma < \kappa(p_{\max})$, while
$\phi_\gamma(p_{\min}) = \alpha_\gamma^\star = \phi_\gamma(p_{\max})$. -/
theorem uniform_fin6_boundsAlpha_eq :
    0 < kappaFocal (1 / 6) / 2 ∧
      kappaFocal (1 / 6) / 2 <
        kappaFocal (supportMaxProb (PMF.uniformFintype (Fin 6)) (Set.toFinite _)) ∧
      InformationTheory.pmfShannonEntropy (PMF.uniformFintype (Fin 6)) < ⊤ ∧
      phiFocal (kappaFocal (1 / 6) / 2)
          (supportMinProb (PMF.uniformFintype (Fin 6)) (Set.toFinite _)) =
        focalAlphaStar (kappaFocal (1 / 6) / 2) (PMF.uniformFintype (Fin 6)) ∧
      focalAlphaStar (kappaFocal (1 / 6) / 2) (PMF.uniformFintype (Fin 6)) =
        phiFocal (kappaFocal (1 / 6) / 2)
          (supportMaxProb (PMF.uniformFintype (Fin 6)) (Set.toFinite _)) := by
  have hκ_pos : 0 < kappaFocal (1 / 6) :=
    kappaFocal_pos_of_lt_wConst (by norm_num)
      ((by norm_num : (1 / 6 : ℝ) < 1 / 5).trans wConst_mem_Ioo_fifth_fourth.1)
  obtain ⟨_, _, hmin, hmax, hα⟩ :=
    uniformFintype_probs_and_alphaStar (X := Fin 6) (by decide) (half_pos hκ_pos).le
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hmin hmax hα
  exact ⟨half_pos hκ_pos, by rw [hmax]; exact half_lt_self hκ_pos,
    pmfShannonEntropy_lt_top_of_finite _, by rw [hmin, hα], by rw [hmax, hα]⟩

/-- On the uniform distribution over `Fin 5` at $\gamma = \kappa(1/5) > 0$, the peak location is
$p_\gamma^+ = 1/5$, the multiplier attains $\alpha_\gamma^\star = \phi_\gamma(p_\gamma^+)$, and
both roots $p_{\gamma,a}$ and $p_{\gamma,b}$ coalesce at $p_\gamma^+$ so that the interior root set
is the singleton $\{p_\gamma^+\}$. -/
theorem uniform_fin5_roots_coalesce :
    0 < kappaFocal (1 / 5) ∧
      InformationTheory.pmfShannonEntropy (PMF.uniformFintype (Fin 5)) < ⊤ ∧
      phiFocalPeak (kappaFocal (1 / 5)) = 1 / 5 ∧
      focalAlphaStar (kappaFocal (1 / 5)) (PMF.uniformFintype (Fin 5)) =
        phiFocal (kappaFocal (1 / 5)) (phiFocalPeak (kappaFocal (1 / 5))) ∧
      focalLowerRoot (kappaFocal (1 / 5)) (PMF.uniformFintype (Fin 5)) =
        phiFocalPeak (kappaFocal (1 / 5)) ∧
      focalUpperRoot (kappaFocal (1 / 5)) (PMF.uniformFintype (Fin 5)) =
        phiFocalPeak (kappaFocal (1 / 5)) ∧
      {p ∈ Ioo 0 1 | phiFocal (kappaFocal (1 / 5)) p =
        focalAlphaStar (kappaFocal (1 / 5)) (PMF.uniformFintype (Fin 5))} =
        {phiFocalPeak (kappaFocal (1 / 5))} := by
  set P := PMF.uniformFintype (Fin 5)
  set γ : ℝ := kappaFocal (1 / 5)
  have hγ_pos : 0 < γ := kappaFocal_pos_of_lt_wConst (by norm_num) wConst_mem_Ioo_fifth_fourth.1
  have hpeak : phiFocalPeak γ = 1 / 5 :=
    kappaFocal_strictAntiOn.injOn (phiFocalPeak_mem_Ioo hγ_pos) ⟨by norm_num, by norm_num⟩
      (kappaFocal_phiFocalPeak hγ_pos)
  obtain ⟨hN, _, _, _, hα⟩ :=
    uniformFintype_probs_and_alphaStar (X := Fin 5) (by decide) hγ_pos.le
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hα
  have hα_peak : focalAlphaStar γ P = phiFocal γ (phiFocalPeak γ) := by rw [hα, hpeak]
  have h1_lt : 1 < focalAlphaStar γ P := hα_peak ▸ one_lt_phiFocal_phiFocalPeak hγ_pos
  have hlow : focalLowerRoot γ P = phiFocalPeak γ := by
    by_contra hne
    have hmem : focalLowerRoot γ P ∈ Ioo 0 1 :=
      ⟨(focalLowerRoot_pos_iff hγ_pos hN).mpr h1_lt,
        (focalLowerRoot_le_phiFocalPeak hγ_pos hN).trans_lt (phiFocalPeak_mem_Ioo hγ_pos).2⟩
    have hlt := phiFocal_lt_phiFocalPeak_of_ne hγ_pos hmem hne
    rw [phiFocal_focalLowerRoot hγ_pos hN h1_lt, hα_peak] at hlt; exact lt_irrefl _ hlt
  have hhigh : focalUpperRoot γ P = phiFocalPeak γ := by
    by_contra hne
    have hmem : focalUpperRoot γ P ∈ Ioo 0 1 :=
      ⟨focalUpperRoot_pos hγ_pos hN, focalUpperRoot_lt_one hγ_pos hN⟩
    have hlt := phiFocal_lt_phiFocalPeak_of_ne hγ_pos hmem hne
    rw [phiFocal_focalUpperRoot hγ_pos hN, hα_peak] at hlt; exact lt_irrefl _ hlt
  have hroots : {p ∈ Ioo 0 1 | phiFocal γ p = focalAlphaStar γ P} = {phiFocalPeak γ} := by
    rw [roots_phiFocal_sub_focalAlphaStar_eq hγ_pos hN,
      ite_eq_left_iff.mpr fun h ↦ absurd h1_lt h, hlow, hhigh, Set.pair_eq_singleton]
  exact ⟨hγ_pos, pmfShannonEntropy_lt_top_of_finite P, hpeak, hα_peak, hlow, hhigh, hroots⟩

/-- On the uniform binary distribution `PMF.uniformFintype Bool` ($|\mathcal{S}| = 2$,
$p_{\max} = 1/2$) at $\gamma = 2 > 1$, the optimizer fixes $P_X$, the upper root equals
$p_{\max} = 1/2$, and every entry of the difference vector $d$ vanishes. -/
theorem uniform_bool_binary_and_gammaZero_witness :
    InformationTheory.pmfShannonEntropy (PMF.uniformFintype Bool) < ⊤ ∧
      (Set.toFinite (PMF.uniformFintype Bool).support).toFinset.card = 2 ∧
      focalOptim 2 (PMF.uniformFintype Bool) = PMF.uniformFintype Bool ∧
      focalUpperRoot 2 (PMF.uniformFintype Bool) =
        supportMaxProb (PMF.uniformFintype Bool) (Set.toFinite _) ∧
      ¬ (focalUpperRoot 2 (PMF.uniformFintype Bool) <
        supportMaxProb (PMF.uniformFintype Bool) (Set.toFinite _)) ∧
      supportDiffVec 2 (PMF.uniformFintype Bool) (Set.toFinite _) = 0 ∧
      (∀ i, ¬ (supportDiffVec 2 (PMF.uniformFintype Bool) (Set.toFinite _) i < 0) ∧
        ¬ (0 < supportDiffVec 2 (PMF.uniformFintype Bool) (Set.toFinite _) i)) := by
  set P := PMF.uniformFintype Bool
  have hγ_pos : (0 : ℝ) < 2 := by norm_num
  obtain ⟨hN, hcard, _, hmax, hα⟩ :=
    uniformFintype_probs_and_alphaStar (X := Bool) (by decide) hγ_pos.le
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hcard hmax hα
  have hopt : focalOptim 2 P = P :=
    (focalOptim_eq_self_iff hγ_pos.le P).mpr (Or.inr fun _ _ _ _ ↦ by simp [P])
  have hα_lt_one : focalAlphaStar 2 P < 1 := hα ▸ phiFocal_half_lt_one hγ_pos
  have hupper : focalUpperRoot 2 P = 1 / 2 := by
    rcases (phiFocal_eq_focalAlphaStar_iff hγ_pos hN
        (p := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩).mp hα.symm with ⟨hgt, _⟩ | heq
    · linarith
    · exact heq.symm
  have hupper_max : focalUpperRoot 2 P = supportMaxProb P (Set.toFinite _) := by rw [hupper, hmax]
  have hdiff : supportDiffVec 2 P (Set.toFinite _) = 0 :=
    (supportDiffVec_eq_zero_iff hγ_pos.le P (Set.toFinite _)).mpr hopt
  refine ⟨pmfShannonEntropy_lt_top_of_finite P, hcard, hopt, hupper_max, ?_, hdiff, fun i ↦ ?_⟩
  · rw [hupper_max]; exact lt_irrefl _
  · rw [hdiff]; simp

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

/-- Concrete non-uniform full-support ternary distribution $(1/2, 1/3, 1/6)$ on `Fin 3` witnessing
joint satisfiability of the non-degenerate hypotheses in the finite-support regime. -/
def intendedTernaryPMF : PMF (Fin 3) :=
  PMF.ofFintype ![1 / 2, 1 / 3, 1 / 6] (by
    have hne : ∀ i : Fin 3, (![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℝ≥0∞) i ≠ ⊤ := fun i ↦ by
      fin_cases i <;> simp
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr fun i _ ↦ hne i)
      ENNReal.one_ne_top, ENNReal.toReal_sum (fun i _ ↦ hne i)]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, ENNReal.toReal_one]; norm_num [ENNReal.toReal_div])

/-- Pointwise evaluation of `intendedTernaryPMF` on `Fin 3`. -/
@[simp]
theorem intendedTernaryPMF_apply (i : Fin 3) :
    intendedTernaryPMF i = (![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℝ≥0∞) i :=
  PMF.ofFintype_apply _ i

/-- Definitional unfolding of `intendedTernaryPMF` as a mass function on `Fin 3`. -/
theorem intendedTernaryPMF_def :
    (intendedTernaryPMF : Fin 3 → ℝ≥0∞) = ![1 / 2, 1 / 3, 1 / 6] :=
  funext intendedTernaryPMF_apply

private lemma kappaFocal_one_sixth_lt_two : kappaFocal (1 / 6) < 2 := by
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he5 : 36 < Real.exp 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_trans (by norm_num : (36 : ℝ) < (2.7 : ℝ) ^ 5) (by gcongr)
  have h6_lt_exp : 6 < Real.exp (5 / 2) := by
    by_contra! hle
    have hpow : (Real.exp (5 / 2)) ^ 2 ≤ (6 : ℝ) ^ 2 := by gcongr
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
  have hlog6_lt : Real.log 6 < 5 / 2 := by
    simpa using Real.log_lt_log (by norm_num : (0 : ℝ) < 6) h6_lt_exp
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  rw [kappaFocal_def, show (1 : ℝ) / (1 / 6) = 6 by norm_num,
    show 2 * (1 - (1 / 6 : ℝ)) / ((1 / 6) * Real.log 6) = 10 / Real.log 6 by
      field_simp [hlog6_pos.ne']; ring]
  linarith [(lt_div_iff₀ hlog6_pos).mpr (by linarith : 4 * Real.log 6 < 10)]

/-- Joint non-vacuity check on `intendedTernaryPMF` at $\gamma = 2$: full support on `Fin 3`,
strict probability spread $p_{\min} = 1/6 < 1/2 = p_{\max}$, $\kappa(p_{\min}) < 2$, absence of
over-suppression $p_{2,a} < p_{\min}$, $P_2^\star \ne P_X$, exactly one sign variation in $d$,
and finite Shannon entropy. -/
theorem intendedTernaryPMF_joint_nonvacuity :
    intendedTernaryPMF.support = Set.univ ∧
      supportMinProb intendedTernaryPMF (Set.toFinite _) = 1 / 6 ∧
      supportMaxProb intendedTernaryPMF (Set.toFinite _) = 1 / 2 ∧
      supportMinProb intendedTernaryPMF (Set.toFinite _) <
        supportMaxProb intendedTernaryPMF (Set.toFinite _) ∧
      kappaFocal (supportMinProb intendedTernaryPMF (Set.toFinite _)) < 2 ∧
      focalLowerRoot 2 intendedTernaryPMF <
        supportMinProb intendedTernaryPMF (Set.toFinite _) ∧
      focalOptim 2 intendedTernaryPMF ≠ intendedTernaryPMF ∧
      List.signVariations
          (List.ofFn (supportDiffVec 2 intendedTernaryPMF (Set.toFinite _))) = 1 ∧
      InformationTheory.pmfShannonEntropy intendedTernaryPMF < ⊤ := by
  set P := intendedTernaryPMF
  have hsupp : P.support = Set.univ := by
    ext i; simp only [mem_univ, iff_true, PMF.mem_support_iff, P, intendedTernaryPMF_apply]
    fin_cases i <;> simp
  have h0S : (0 : Fin 3) ∈ P.support := by simp [hsupp]
  have h2S : (2 : Fin 3) ∈ P.support := by simp [hsupp]
  have hN : P.support.Nontrivial := ⟨0, h0S, 2, h2S, by decide⟩
  have hP0 : (P 0).toReal = 1 / 2 := by simp [P]
  have hP2 : (P 2).toReal = 1 / 6 := by simp [P]
  have hP_bounds : ∀ i : Fin 3, 1 / 6 ≤ (P i).toReal ∧ (P i).toReal ≤ 1 / 2 := fun i ↦ by
    fin_cases i <;> (simp [P]; norm_num)
  have hmin : supportMinProb P (Set.toFinite _) = 1 / 6 :=
    le_antisymm ((supportMinProb_le_toReal P (Set.toFinite _) h2S).trans_eq hP2)
      (by rw [supportMinProb_def]; exact Finset.le_inf' _ _ fun i _ ↦ (hP_bounds i).1)
  have hmax : supportMaxProb P (Set.toFinite _) = 1 / 2 :=
    le_antisymm (by rw [supportMaxProb_def]; exact Finset.sup'_le _ _ fun i _ ↦ (hP_bounds i).2)
      (hP0.symm.trans_le (toReal_le_supportMaxProb P (Set.toFinite _) h0S))
  have hγ_pos : (0 : ℝ) < 2 := by norm_num
  have hpeak_lt : phiFocalPeak 2 < 1 / 6 := by
    by_contra! hge
    have hanti := kappaFocal_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩
      (phiFocalPeak_mem_Ioo hγ_pos) hge
    rw [kappaFocal_phiFocalPeak hγ_pos] at hanti; linarith [kappaFocal_one_sixth_lt_two]
  have hlow_lt : focalLowerRoot 2 P < supportMinProb P (Set.toFinite _) :=
    hmin ▸ (focalLowerRoot_le_phiFocalPeak hγ_pos hN).trans_lt hpeak_lt
  have hne : focalOptim 2 P ≠ P := fun heq ↦ by
    have hcard : P.support.encard ≤ 3 := by rw [hsupp]; simp
    rcases (focalOptim_eq_self_iff_uniform_of_encard_le_three hγ_pos.le hcard).mp heq with
      h0 | hunif
    · norm_num at h0
    · linarith [congrArg ENNReal.toReal (hunif 0 h0S 2 h2S), hP0, hP2]
  exact ⟨hsupp, hmin, hmax, by rw [hmin, hmax]; norm_num, hmin ▸ kappaFocal_one_sixth_lt_two,
    hlow_lt, hne, signVariations_supportDiffVec_eq_one_of_lowerRoot_lt_min hγ_pos (Set.toFinite _)
      hne hlow_lt, pmfShannonEntropy_lt_top_of_finite P⟩
end Papers.arxiv_2603_02533
end
end
