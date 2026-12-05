module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, William Kyle Barker, "The
   traveling wave solutions of the 1D hyperbolic Keller-Segel equations", arXiv:2608.12226,
   https://arxiv.org/abs/2608.12226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12226.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Non-Vacuum Far-Field Traveling Waves: Continuity and Monotonicity Dichotomy

Continuity and sign-trichotomy analysis for traveling-wave profiles $(\sigma, S)$ of the 1D
hyperbolic Keller–Segel system with non-vacuum, non-saturated left far-field equilibrium
$\sigma_\infty \in (0, 1)$ and nonzero wave speed $c \ne 0$, following Section 5.3 of Liu and
Barker (`arXiv:2608.12226`). All results are proved under standard Lean axioms.

## Main declarations

- `lm_no_trivial_point`, `lm_no_trivial_point_mem_Ioo`, `lm_no_trivial_point_limits`,
  `lm_no_trivial_point_limits_mem_Ioo` (`lm:no-trivial-point`): $\sigma(\xi), \sigma(\xi^\pm) \in
  (0, 1)$.
- `deriv_S_eq_zero_iff_sigma_eq`, `lm_cnt_trivial_point`, `lm_cnt_trivial_point_of_eq`
  (`lm:cnt-ttrivial-point`): continuity and $\partial_\xi S(\xi_0) = 0$ whenever
  $\sigma(\xi_0^\pm) = \sigma_\infty$.
- `lm_no_trivial_eq_point` (`lm:no-ttrivial-point`): Grönwall uniqueness from an equilibrium point.
- `lm_no_crossing_asymptotics` (`lm:no-crossing-asymptotics`): maximum-principle exclusion of
  crossings $\sigma(\xi_0) = \sigma_\infty$ for non-trivial profiles.
- `lm_no_jump_tw_nv` (`lm:no-jump-tw-nv`), `prop_tw_nv_cnt` (`prop:tw-nv-cnt`), and
  `hasDerivAt_deriv_S_of_nonVacuum`: global continuity of $\sigma$, strict sign trichotomy, and
  everywhere classical validity of $\partial_{\xi\xi} S = S - \sigma$.

## Formalization Notes

None for the statements formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2608_12226

open Filter Set Topology

/-! ### Lemma `lm:no-trivial-point`: exclusion of vacuum and saturation values -/

/-- Any root $x$ of $-c x + g(x) T = -c \sigma_\infty$ with $\sigma_\infty \in (0, 1)$ and
$c \ne 0$ satisfies $x \ne 0$ and $x \ne 1$. -/
private lemma ne_zero_and_ne_one_of_flux_eq {c σ_inf x T : ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (hflux : -c * x + logisticFlux x * T = -c * σ_inf) :
    x ≠ 0 ∧ x ≠ 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [h0, logisticFlux_zero] at hflux
    exact mul_ne_zero hc hσ_inf.1.ne' (by linarith)
  · rw [h1, logisticFlux_one] at hflux
    exact mul_ne_zero hc (sub_pos.mpr hσ_inf.2).ne' (by linarith)

/-- Lemma `lm:no-trivial-point` (pointwise form): for $\sigma_\infty \in (0, 1)$ and $c \ne 0$,
no traveling-wave profile can attain $\sigma(\xi) = 0$ or $\sigma(\xi) = 1$. -/
theorem lm_no_trivial_point {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) (ξ : ℝ) :
    σ ξ ≠ 0 ∧ σ ξ ≠ 1 :=
  ne_zero_and_ne_one_of_flux_eq hσ_inf hc (htw.flux_eq_const hJ hff ξ)

/-- Corollary of Lemma `lm:no-trivial-point`: $\sigma(\xi) \in (0, 1)$ for all
$\xi \in \mathbb{R}$. -/
theorem lm_no_trivial_point_mem_Ioo {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) (ξ : ℝ) :
    σ ξ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := lm_no_trivial_point hσ_inf hc htw hJ hff ξ
  exact ⟨lt_of_le_of_ne (htw.1 ξ).1 h0.symm, lt_of_le_of_ne (htw.1 ξ).2 h1⟩

/-- Lemma `lm:no-trivial-point` (one-sided limit form): at every $\xi \in \mathbb{R}$ with
one-sided limits $\sigma(\xi^\pm)$, neither $\sigma(\xi^-)$ nor $\sigma(\xi^+)$ equals $0$ or
$1$. -/
theorem lm_no_trivial_point_limits {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) {ξ σMinus σPlus : ℝ}
    (hlim : HasOneSidedLimits σ ξ σMinus σPlus) :
    σMinus ≠ 0 ∧ σMinus ≠ 1 ∧ σPlus ≠ 0 ∧ σPlus ≠ 1 := by
  obtain ⟨hfluxM, hfluxP⟩ := htw.flux_eq_const_limits hJ hff hlim
  obtain ⟨hM0, hM1⟩ := ne_zero_and_ne_one_of_flux_eq hσ_inf hc hfluxM
  obtain ⟨hP0, hP1⟩ := ne_zero_and_ne_one_of_flux_eq hσ_inf hc hfluxP
  exact ⟨hM0, hM1, hP0, hP1⟩

/-- Corollary of Lemma `lm:no-trivial-point`: both one-sided limits $\sigma(\xi^\pm)$ lie in
the open interval $(0, 1)$. -/
theorem lm_no_trivial_point_limits_mem_Ioo {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) {ξ σMinus σPlus : ℝ}
    (hlim : HasOneSidedLimits σ ξ σMinus σPlus) :
    σMinus ∈ Ioo (0 : ℝ) 1 ∧ σPlus ∈ Ioo (0 : ℝ) 1 := by
  have hM_Icc := isClosed_Icc.mem_of_tendsto hlim.1 (Eventually.of_forall htw.1)
  have hP_Icc := isClosed_Icc.mem_of_tendsto hlim.2 (Eventually.of_forall htw.1)
  obtain ⟨hM0, hM1, hP0, hP1⟩ := lm_no_trivial_point_limits hσ_inf hc htw hJ hff hlim
  exact ⟨⟨lt_of_le_of_ne hM_Icc.1 hM0.symm, lt_of_le_of_ne hM_Icc.2 hM1⟩,
    ⟨lt_of_le_of_ne hP_Icc.1 hP0.symm, lt_of_le_of_ne hP_Icc.2 hP1⟩⟩

/-! ### Lemma `lm:cnt-ttrivial-point`: continuity at far-field density values -/

/-- Equivalence between critical points of the potential $S$ and crossings of the far-field
density: $\partial_\xi S(\xi_0) = 0 \iff \sigma(\xi_0) = \sigma_\infty$. -/
theorem deriv_S_eq_zero_iff_sigma_eq {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) (ξ₀ : ℝ) :
    deriv S ξ₀ = 0 ↔ σ ξ₀ = σ_inf := by
  have hflux := htw.flux_eq_const hJ hff ξ₀
  constructor
  · intro hS'
    rw [hS', mul_zero, add_zero] at hflux
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : c * (σ ξ₀ - σ_inf) = 0)).resolve_left hc)
  · intro hσ
    rw [hσ] at hflux
    exact (mul_eq_zero.mp (by linarith : logisticFlux σ_inf * deriv S ξ₀ = 0)).resolve_left
      (logisticFlux_pos hσ_inf.1 hσ_inf.2).ne'

/-- Lemma `lm:cnt-ttrivial-point`: if either one-sided limit $\sigma(\xi_0^\pm)$ equals
$\sigma_\infty$, then $\partial_\xi S(\xi_0) = 0$, both one-sided limits and $\sigma(\xi_0)$
equal $\sigma_\infty$, and both $\sigma$ and $S$ are continuous at $\xi_0$. -/
theorem lm_cnt_trivial_point {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) {ξ₀ σMinus σPlus : ℝ}
    (hlim : HasOneSidedLimits σ ξ₀ σMinus σPlus)
    (heq : σMinus = σ_inf ∨ σPlus = σ_inf) :
    deriv S ξ₀ = 0 ∧ σMinus = σ_inf ∧ σPlus = σ_inf ∧ σ ξ₀ = σ_inf ∧
      ContinuousAt σ ξ₀ ∧ ContinuousAt S ξ₀ := by
  obtain ⟨hfluxM, hfluxP⟩ := htw.flux_eq_const_limits hJ hff hlim
  have hg_pos : 0 < logisticFlux σ_inf := logisticFlux_pos hσ_inf.1 hσ_inf.2
  have hS'0 : deriv S ξ₀ = 0 := by
    have hmul : logisticFlux σ_inf * deriv S ξ₀ = 0 :=
      heq.elim (fun hM ↦ by rw [hM] at hfluxM; linarith) (fun hP ↦ by rw [hP] at hfluxP; linarith)
    exact (mul_eq_zero.mp hmul).resolve_left hg_pos.ne'
  have hroot : ∀ x, -c * x + logisticFlux x * deriv S ξ₀ = -c * σ_inf → x = σ_inf := fun x hx ↦ by
    rw [hS'0, mul_zero, add_zero] at hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : c * (x - σ_inf) = 0)).resolve_left hc)
  have hM_eq : σMinus = σ_inf := hroot σMinus hfluxM
  have hP_eq : σPlus = σ_inf := hroot σPlus hfluxP
  have hσ_eq : σ ξ₀ = σ_inf := (deriv_S_eq_zero_iff_sigma_eq hσ_inf hc htw hJ hff ξ₀).mp hS'0
  have hσ_cont : ContinuousAt σ ξ₀ := by
    refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
    · change Tendsto σ (𝓝[<] ξ₀) (𝓝 (σ ξ₀)); rw [hσ_eq, ← hM_eq]; exact hlim.1
    · change Tendsto σ (𝓝[>] ξ₀) (𝓝 (σ ξ₀)); rw [hσ_eq, ← hP_eq]; exact hlim.2
  exact ⟨hS'0, hM_eq, hP_eq, hσ_eq, hσ_cont, htw.2.1.continuous.continuousAt⟩

/-- Pointwise corollary of Lemma `lm:cnt-ttrivial-point`: if $\sigma(\xi_0) = \sigma_\infty$,
then $\partial_\xi S(\xi_0) = 0$ and both $\sigma$ and $S$ are continuous at $\xi_0$. -/
theorem lm_cnt_trivial_point_of_eq {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) {ξ₀ : ℝ} (heq : σ ξ₀ = σ_inf) :
    deriv S ξ₀ = 0 ∧ ContinuousAt σ ξ₀ ∧ ContinuousAt S ξ₀ := by
  obtain ⟨σMinus, σPlus, _, _, hlim, hval, _, _, _⟩ := htw.exists_limits_and_jumps ξ₀
  have hdisj : σMinus = σ_inf ∨ σPlus = σ_inf :=
    hval.elim (fun h1 ↦ Or.inl (h1.symm.trans heq)) (fun h2 ↦ Or.inr (h2.symm.trans heq))
  obtain ⟨hS'0, _, _, _, hσ_cont, hS_cont⟩ :=
    lm_cnt_trivial_point hσ_inf hc htw hJ hff hlim hdisj
  exact ⟨hS'0, hσ_cont, hS_cont⟩

/-! ### Lemma `lm:no-ttrivial-point`: Grönwall uniqueness from an equilibrium point -/

/-- Auxiliary monotonicity principle across a finite exceptional set $J$: a continuous function
$F : \mathbb{R} \to \mathbb{R}$ with nonnegative derivative off $J$ is globally monotone. -/
private lemma monotone_of_hasDerivAt_nonneg_off_finite {F : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.Finite) (hF_cont : Continuous F)
    (hderiv : ∀ ξ ∉ J, ∃ d, HasDerivAt F d ξ ∧ 0 ≤ d) :
    Monotone F := by
  have hbase : ∀ a b : ℝ, a ≤ b → J ∩ Ioo a b = ∅ → F a ≤ F b := fun a b hab hempty ↦ by
    have hnot : ∀ z ∈ Ioo a b, z ∉ J := fun z hz hm ↦ (hempty ▸ ⟨hm, hz⟩ : z ∈ (∅ : Set ℝ))
    exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hF_cont.continuousOn
      (fun z hz ↦ by
        rw [interior_Icc] at hz
        obtain ⟨_, hd, _⟩ := hderiv z (hnot z hz)
        exact hd.differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [interior_Icc] at hz
        obtain ⟨_, hd, hd0⟩ := hderiv z (hnot z hz)
        rw [hd.deriv]; exact hd0)
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  suffices hle : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b →
      (hJ.subset (inter_subset_left (s := J) (t := Ioo a b))).toFinset.card ≤ n → F a ≤ F b from
    fun a b hab ↦ hle _ a b hab le_rfl
  intro n
  induction n with
  | zero =>
    intro a b hab hcard
    refine hbase a b hab ?_
    rw [← Set.Finite.toFinset_eq_empty (h := hJ.subset inter_subset_left), ← Finset.card_eq_zero]
    exact Nat.eq_zero_of_le_zero hcard
  | succ k ih =>
    intro a b hab hcard
    by_cases hne : (J ∩ Ioo a b).Nonempty
    · obtain ⟨m, hmJ, hmIoo⟩ := hne
      have hlt : ∀ s : Set ℝ, s ⊆ Ioo a b → m ∉ s →
          (hJ.subset (inter_subset_left (s := J) (t := s))).toFinset.card ≤ k := fun s hs hms ↦ by
        have hss : (hJ.subset (inter_subset_left (s := J) (t := s))).toFinset ⊂
            (hJ.subset (inter_subset_left (s := J) (t := Ioo a b))).toFinset :=
          Finset.ssubset_iff_of_subset (fun z hz ↦ by
            simp only [Set.Finite.mem_toFinset, mem_inter_iff] at hz ⊢; exact ⟨hz.1, hs hz.2⟩)
            |>.mpr ⟨m, by simp [hmJ, hmIoo], by simp [hms]⟩
        exact Nat.lt_succ_iff.mp ((Finset.card_lt_card hss).trans_le hcard)
      exact (ih a m hmIoo.1.le (hlt (Ioo a m) (Ioo_subset_Ioo_right hmIoo.2.le) (·.2.ne rfl))).trans
        (ih m b hmIoo.2.le (hlt (Ioo m b) (Ioo_subset_Ioo_left hmIoo.1.le) (·.1.ne rfl)))
    · exact hbase a b hab (not_nonempty_iff_eq_empty.mp hne)

/-- Lemma `lm:no-ttrivial-point`: if there exists $\xi_0 \in \mathbb{R}$ with
$S(\xi_0) = \sigma(\xi_0) = \sigma_\infty$, then $(\sigma, S) \equiv (\sigma_\infty, \sigma_\infty)$
everywhere on $\mathbb{R}$. -/
theorem lm_no_trivial_eq_point {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S)
    (hpt : ∃ ξ₀, S ξ₀ = σ_inf ∧ σ ξ₀ = σ_inf) :
    ∀ ξ, σ ξ = σ_inf ∧ S ξ = σ_inf := by
  obtain ⟨ξ₀, hS₀, hσ₀⟩ := hpt
  have hS_diff : Differentiable ℝ S := (htw.2.1 : ContDiff ℝ 1 S).differentiable one_ne_zero
  have hS'_cont : Continuous (deriv S) := (htw.2.1 : ContDiff ℝ 1 S).continuous_deriv le_rfl
  let R : ℝ → ℝ := fun ξ ↦ S ξ - σ_inf
  let T : ℝ → ℝ := deriv S
  let E : ℝ → ℝ := fun ξ ↦ (R ξ) ^ 2 + (T ξ) ^ 2
  let d : ℝ → ℝ := fun ξ ↦ 4 * R ξ * T ξ - 2 * (logisticFlux (σ ξ) / c) * (T ξ) ^ 2
  let C : ℝ := 2 + 1 / (2 * |c|)
  have hT₀ : T ξ₀ = 0 := (deriv_S_eq_zero_iff_sigma_eq hσ_inf hc htw hJ hff ξ₀).mpr hσ₀
  have hE₀ : E ξ₀ = 0 := by simp [E, R, hS₀, hT₀]
  have hE_cont : Continuous E :=
    ((htw.2.1.continuous.sub continuous_const).pow 2).add (hS'_cont.pow 2)
  have hE_deriv : ∀ ξ ∉ J, HasDerivAt E (d ξ) ξ := fun ξ hξ ↦ by
    have hR : HasDerivAt R (T ξ) ξ := (hS_diff ξ).hasDerivAt.sub_const σ_inf
    have hT : HasDerivAt T (S ξ - σ ξ) ξ := (htw.2.2.1 ξ hξ).2.2
    have hflux := htw.flux_eq_const hJ hff ξ
    have hσ_diff : σ ξ - σ_inf = logisticFlux (σ ξ) / c * T ξ := by
      have hmul : c * (σ ξ - σ_inf) = logisticFlux (σ ξ) * T ξ := by dsimp only [T]; linarith
      field_simp [hc]; linarith
    have hS_sub_σ : S ξ - σ ξ = R ξ - logisticFlux (σ ξ) / c * T ξ := by dsimp only [R]; linarith
    refine ((hR.pow 2).add (hT.pow 2)).congr_deriv ?_
    dsimp only [d]; rw [hS_sub_σ]; ring
  have hE_bound : ∀ ξ, |d ξ| ≤ C * E ξ := fun ξ ↦ by
    have hg0 : 0 ≤ logisticFlux (σ ξ) := logisticFlux_nonneg (htw.1 ξ).1 (htw.1 ξ).2
    have hg1 : logisticFlux (σ ξ) ≤ 1 / 4 := logisticFlux_le_quarter (σ ξ)
    have h1 : |4 * R ξ * T ξ| ≤ 2 * E ξ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      dsimp only [E]
      nlinarith [sq_nonneg (|R ξ| - |T ξ|), sq_abs (R ξ), sq_abs (T ξ)]
    have h2 : |2 * (logisticFlux (σ ξ) / c) * (T ξ) ^ 2| ≤ 1 / (2 * |c|) * E ξ := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hg0, abs_of_nonneg (sq_nonneg (T ξ))]
      have hfrac : 2 * (logisticFlux (σ ξ) / |c|) ≤ 1 / (2 * |c|) := by
        rw [show 2 * (logisticFlux (σ ξ) / |c|) = (2 * logisticFlux (σ ξ)) / |c| by ring,
          show 1 / (2 * |c|) = (1 / 2) / |c| by ring]
        exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg c)
      exact (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by dsimp only [E]; linarith [sq_nonneg (R ξ)]) (by positivity))
    calc
      |d ξ| ≤ |4 * R ξ * T ξ| + |2 * (logisticFlux (σ ξ) / c) * (T ξ) ^ 2| := abs_sub _ _
      _ ≤ 2 * E ξ + 1 / (2 * |c|) * E ξ := add_le_add h1 h2
      _ = C * E ξ := by dsimp only [C]; ring
  have hexp_mono : ∀ (s a : ℝ), (∀ ξ ∉ J, 0 ≤ s * (d ξ + a * E ξ)) →
      Monotone (fun ξ ↦ s * (Real.exp (a * (ξ - ξ₀)) * E ξ)) := fun s a hsign ↦
    monotone_of_hasDerivAt_nonneg_off_finite hJ
      (continuous_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).mul hE_cont))
      fun ξ hξ ↦ by
        have hexp : HasDerivAt (fun x ↦ Real.exp (a * (x - ξ₀)))
            (Real.exp (a * (ξ - ξ₀)) * a) ξ :=
          (Real.hasDerivAt_exp _).comp ξ
            (by simpa using ((hasDerivAt_id ξ).sub_const ξ₀).const_mul a)
        refine ⟨Real.exp (a * (ξ - ξ₀)) * (s * (d ξ + a * E ξ)),
          ((hexp.mul (hE_deriv ξ hξ)).const_mul s).congr_deriv (by ring),
          mul_nonneg (Real.exp_pos _).le (hsign ξ hξ)⟩
  have hE_zero : ∀ ξ, E ξ = 0 := fun ξ ↦ by
    have hprod : ∀ a : ℝ, Real.exp (a * (ξ - ξ₀)) * E ξ ≤ 0 → E ξ = 0 := fun a hle0 ↦
      (mul_eq_zero.mp (le_antisymm hle0 (mul_nonneg (Real.exp_pos _).le
        (add_nonneg (sq_nonneg _) (sq_nonneg _))))).resolve_left (Real.exp_pos _).ne'
    rcases le_total ξ₀ ξ with hge | hle
    · have hm := hexp_mono (-1) (-C) fun z _ ↦ by linarith [(le_abs_self (d z)).trans (hE_bound z)]
      have h := hm hge; simp only [hE₀, mul_zero] at h
      exact hprod (-C) (by linarith)
    · have hm := hexp_mono 1 C fun z _ ↦ by linarith [(abs_le.mp (hE_bound z)).1]
      exact hprod C (by simpa [hE₀] using hm hle)
  intro ξ
  have hEξ : (R ξ) ^ 2 + (T ξ) ^ 2 = 0 := hE_zero ξ
  exact ⟨(deriv_S_eq_zero_iff_sigma_eq hσ_inf hc htw hJ hff ξ).mp
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (R ξ), sq_nonneg (T ξ)])),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (R ξ), sq_nonneg (T ξ)]))⟩

/-! ### Lemma `lm:no-crossing-asymptotics`: maximum-principle exclusion of crossings -/

/-- Any finite set $J \subseteq \mathbb{R}$ is disjoint from some punctured open ball around any
point $\xi \in \mathbb{R}$. -/
private lemma exists_ball_punctured_disjoint {J : Set ℝ} (hJ : J.Finite) (ξ : ℝ) :
    ∃ δ > 0, ∀ y, y ≠ ξ → |y - ξ| < δ → y ∉ J := by
  let s : Finset ℝ := (hJ.toFinset.erase ξ).image (fun z ↦ |z - ξ|)
  by_cases hs : s.Nonempty
  · let δ : ℝ := s.min' hs
    obtain ⟨z₀, hz₀, hz₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
    have hδ : 0 < δ := by
      dsimp only [δ]; rw [← hz₀_eq]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hz₀).1)
    refine ⟨δ, hδ, fun y hne hlt hyJ ↦ not_lt_of_ge (Finset.min'_le s _ ?_) hlt⟩
    exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hne, hJ.mem_toFinset.mpr hyJ⟩, rfl⟩
  · refine ⟨1, zero_lt_one, fun y hne _ hyJ ↦ hs ⟨|y - ξ|, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hne, hJ.mem_toFinset.mpr hyJ⟩, rfl⟩

/-- Local left-increase step for the elliptic maximum principle: at any point $\xi_1 > M$ with
$\sigma(\xi_1) = \sigma_\infty < S(\xi_1)$, there exists $\xi' \in (M, \xi_1)$ with
$S(\xi_1) < S(\xi')$. -/
private lemma exists_left_gt_of_sigma_eq_and_S_gt {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) {ξ₁ M : ℝ} (hM : M < ξ₁)
    (hσ₁ : σ ξ₁ = σ_inf) (hS₁ : σ_inf < S ξ₁) :
    ∃ ξ' ∈ Ioo M ξ₁, S ξ₁ < S ξ' := by
  obtain ⟨hS'1, hσ_cont, hS_cont⟩ := lm_cnt_trivial_point_of_eq hσ_inf hc htw hJ hff hσ₁
  have hev : ∀ᶠ y in 𝓝 ξ₁, 0 < S y - σ y :=
    (hS_cont.sub hσ_cont).eventually (lt_mem_nhds (show 0 < S ξ₁ - σ ξ₁ by linarith))
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨δ₂, hδ₂, hdisj⟩ := exists_ball_punctured_disjoint hJ ξ₁
  let δ : ℝ := min (min δ₁ δ₂) (ξ₁ - M)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hM)
  have hδ_le₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_leM : δ ≤ ξ₁ - M := min_le_right _ _
  let a : ℝ := ξ₁ - δ
  have hS'_mono : StrictMonoOn (deriv S) (Icc a ξ₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a ξ₁)
      ((htw.2.1 : ContDiff ℝ 1 S).continuous_deriv le_rfl).continuousOn fun z hz ↦ ?_
    rw [interior_Icc] at hz
    have habs : |z - ξ₁| < δ := by
      rw [abs_of_neg (sub_neg.mpr hz.2)]; dsimp only [a] at hz; linarith [hz.1]
    rw [(htw.2.2.1 z (hdisj z hz.2.ne (habs.trans_le hδ_le₂))).2.2.deriv]
    exact hball (by rw [Real.dist_eq]; exact habs.trans_le hδ_le₁)
  have hS_anti : StrictAntiOn S (Icc a ξ₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a ξ₁) htw.2.1.continuous.continuousOn
      fun z hz ↦ ?_
    rw [interior_Icc] at hz
    have hlt := hS'_mono ⟨hz.1.le, hz.2.le⟩ ⟨by dsimp only [a]; linarith, le_rfl⟩ hz.2
    linarith
  let ξ' : ℝ := ξ₁ - δ / 2
  refine ⟨ξ', ⟨by dsimp only [ξ']; linarith, by dsimp only [ξ']; linarith⟩, ?_⟩
  exact hS_anti ⟨by dsimp only [a, ξ']; linarith, by dsimp only [ξ']; linarith⟩
    ⟨by dsimp only [a]; linarith, le_rfl⟩ (by dsimp only [ξ']; linarith)

/-- Maximum-principle contradiction when $\sigma(\xi_0) = \sigma_\infty < S(\xi_0)$. -/
private lemma not_sigma_eq_and_S_gt {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) {ξ₀ : ℝ}
    (hσ₀ : σ ξ₀ = σ_inf) (hS₀ : σ_inf < S ξ₀) : False := by
  obtain ⟨ξ₁, hξ₁_mem, hS₁_gt⟩ :=
    exists_left_gt_of_sigma_eq_and_S_gt hσ_inf hc htw hJ hff (by linarith : ξ₀ - 1 < ξ₀) hσ₀ hS₀
  obtain ⟨M₀, hM₀⟩ := eventually_atBot.mp (hff.2.1.eventually (gt_mem_nhds hS₀))
  let M : ℝ := min M₀ (ξ₁ - 1)
  have hM_lt_ξ₁ : M < ξ₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hM_lt_ξ₀ : M < ξ₀ := hM_lt_ξ₁.trans hξ₁_mem.2
  obtain ⟨ξStar, hξStar_mem, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hM_lt_ξ₀.le) htw.2.1.continuous.continuousOn
  have hS_star_gt : S ξ₀ < S ξStar := hS₁_gt.trans_le (hmax ⟨hM_lt_ξ₁.le, hξ₁_mem.2.le⟩)
  have hSM_lt : S M < S ξ₀ := hM₀ M (min_le_left _ _)
  have hξStar_Ioo : ξStar ∈ Ioo M ξ₀ :=
    ⟨lt_of_le_of_ne hξStar_mem.1 (fun heq ↦ by rw [← heq] at hS_star_gt; linarith),
     lt_of_le_of_ne hξStar_mem.2 (fun heq ↦ by rw [heq] at hS_star_gt; linarith)⟩
  have hσ_star : σ ξStar = σ_inf :=
    (deriv_S_eq_zero_iff_sigma_eq hσ_inf hc htw hJ hff ξStar).mp
      (hmax.isLocalMax (Icc_mem_nhds hξStar_Ioo.1 hξStar_Ioo.2)).deriv_eq_zero
  obtain ⟨ξ', hξ'_mem, hS'_gt⟩ :=
    exists_left_gt_of_sigma_eq_and_S_gt hσ_inf hc htw hJ hff hξStar_Ioo.1 hσ_star
      (hS₀.trans hS_star_gt)
  exact not_lt_of_ge (hmax ⟨hξ'_mem.1.le, (hξ'_mem.2.trans hξStar_Ioo.2).le⟩) hS'_gt

/-- Lemma `lm:no-crossing-asymptotics`: if $\sigma(\xi_0) = \sigma_\infty$ at any point
$\xi_0 \in \mathbb{R}$, then $(\sigma, S)$ is the trivial constant solution
$(\sigma_\infty, \sigma_\infty)$. -/
theorem lm_no_crossing_asymptotics {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S)
    (hcross : ∃ ξ₀, σ ξ₀ = σ_inf) :
    ∀ ξ, σ ξ = σ_inf ∧ S ξ = σ_inf := by
  obtain ⟨ξ₀, hσ₀⟩ := hcross
  rcases lt_trichotomy (S ξ₀) σ_inf with hlt | heq | hgt
  · have hσ_inf' : 1 - σ_inf ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hσ_inf.2], by linarith [hσ_inf.1]⟩
    exact False.elim (not_sigma_eq_and_S_gt hσ_inf' hc htw.complement hJ
      (hff.complement htw.2.1) (ξ₀ := ξ₀) (by simp [hσ₀]) (by simp [hlt]))
  · exact lm_no_trivial_eq_point hσ_inf hc htw hJ hff ⟨ξ₀, heq, hσ₀⟩
  · exact False.elim (not_sigma_eq_and_S_gt hσ_inf hc htw hJ hff hσ₀ hgt)

/-! ### Lemma `lm:no-jump-tw-nv` and Proposition `prop:tw-nv-cnt` -/

/-- Lemma `lm:no-jump-tw-nv`: every traveling-wave solution with non-vacuum, non-saturated left
far-field $\sigma_\infty \in (0, 1)$ and speed $c \ne 0$ has continuous density $\sigma$. -/
theorem lm_no_jump_tw_nv {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) :
    Continuous σ := by
  by_cases hcross : ∃ ξ₀, σ ξ₀ = σ_inf
  · have htriv := lm_no_crossing_asymptotics hσ_inf hc htw hJ hff hcross
    rw [show σ = fun _ ↦ σ_inf from funext fun ξ ↦ (htriv ξ).1]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro ξ₀
    obtain ⟨σMinus, σPlus, _, _, hlim, hval, _, _, _⟩ := htw.exists_limits_and_jumps ξ₀
    let T : ℝ := deriv S ξ₀
    have hT_ne : T ≠ 0 := fun hT0 ↦
      hcross ⟨ξ₀, (deriv_S_eq_zero_iff_sigma_eq hσ_inf hc htw hJ hff ξ₀).mp hT0⟩
    obtain ⟨hM_Ioo, hP_Ioo⟩ := lm_no_trivial_point_limits_mem_Ioo hσ_inf hc htw hJ hff hlim
    obtain ⟨hfluxM, hfluxP⟩ := htw.flux_eq_const_limits hJ hff hlim
    have hEq : σMinus = σPlus := by
      by_contra hne
      have hpM : T * σMinus ^ 2 + (c - T) * σMinus - c * σ_inf = 0 := by
        simp only [logisticFlux_apply] at hfluxM; dsimp only [T]; linarith
      have hpP : T * σPlus ^ 2 + (c - T) * σPlus - c * σ_inf = 0 := by
        simp only [logisticFlux_apply] at hfluxP; dsimp only [T]; linarith
      have hvieta : T * (σMinus + σPlus) + c - T = 0 :=
        (mul_eq_zero.mp (by linear_combination hpM - hpP :
          (σMinus - σPlus) * (T * (σMinus + σPlus) + c - T) = 0)).resolve_left
            (sub_ne_zero.mpr hne)
      have hid1 : T * (σMinus - σ_inf) * (σPlus - σ_inf) = -T * logisticFlux σ_inf := by
        simp only [logisticFlux_apply]
        linear_combination -hpM + (σMinus - σ_inf) * hvieta
      have hT2 : 0 < T ^ 2 := sq_pos_of_ne_zero hT_ne
      have hprod_neg : (σMinus - σ_inf) * (σPlus - σ_inf) < 0 :=
        neg_of_mul_neg_right (by
          rw [show T ^ 2 * ((σMinus - σ_inf) * (σPlus - σ_inf)) =
              -(T ^ 2 * logisticFlux σ_inf) by linear_combination T * hid1]
          exact neg_lt_zero.mpr (mul_pos hT2 (logisticFlux_pos hσ_inf.1 hσ_inf.2))) hT2.le
      have hprod_pos : 0 < (σMinus - σ_inf) * (σPlus - σ_inf) := by
        have hM_mul : c * (σMinus - σ_inf) = logisticFlux σMinus * T := by dsimp only [T]; linarith
        have hP_mul : c * (σPlus - σ_inf) = logisticFlux σPlus * T := by dsimp only [T]; linarith
        refine pos_of_mul_pos_right ?_ (sq_nonneg c)
        rw [show c ^ 2 * ((σMinus - σ_inf) * (σPlus - σ_inf)) =
            logisticFlux σMinus * logisticFlux σPlus * T ^ 2 by
              linear_combination
                (c * (σPlus - σ_inf)) * hM_mul + (logisticFlux σMinus * T) * hP_mul]
        exact mul_pos (mul_pos (logisticFlux_pos hM_Ioo.1 hM_Ioo.2)
          (logisticFlux_pos hP_Ioo.1 hP_Ioo.2)) hT2
      linarith
    have hvalM : σ ξ₀ = σMinus := hval.elim id (fun h2 ↦ h2.trans hEq.symm)
    refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
    · change Tendsto σ (𝓝[<] ξ₀) (𝓝 (σ ξ₀)); rw [hvalM]; exact hlim.1
    · change Tendsto σ (𝓝[>] ξ₀) (𝓝 (σ ξ₀)); rw [hvalM, hEq]; exact hlim.2

/-- Proposition `prop:tw-nv-cnt`: every traveling-wave solution $(\sigma, S)$ with
$\sigma_\infty \in (0, 1)$ and $c \ne 0$ has globally continuous density $\sigma$ and satisfies
exact trichotomy:
1. $\sigma(\xi) > \sigma_\infty$ and $c\,\partial_\xi S(\xi) > 0$ for all $\xi \in \mathbb{R}$;
2. $\sigma(\xi) < \sigma_\infty$ and $c\,\partial_\xi S(\xi) < 0$ for all $\xi \in \mathbb{R}$;
3. $(\sigma(\xi), S(\xi)) = (\sigma_\infty, \sigma_\infty)$ for all $\xi \in \mathbb{R}$. -/
theorem prop_tw_nv_cnt {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) :
    Continuous σ ∧
      ((∀ ξ, σ_inf < σ ξ ∧ 0 < c * deriv S ξ) ∨
       (∀ ξ, σ ξ < σ_inf ∧ c * deriv S ξ < 0) ∨
       (∀ ξ, σ ξ = σ_inf ∧ S ξ = σ_inf)) := by
  have hcont : Continuous σ := lm_no_jump_tw_nv hσ_inf hc htw hJ hff
  refine ⟨hcont, ?_⟩
  by_cases hcross : ∃ ξ₀, σ ξ₀ = σ_inf
  · exact Or.inr (Or.inr (lm_no_crossing_asymptotics hσ_inf hc htw hJ hff hcross))
  · have hne : ∀ ξ, σ ξ ≠ σ_inf := fun ξ heq ↦ hcross ⟨ξ, heq⟩
    have hflux_sign : ∀ ξ,
        logisticFlux (σ ξ) * (c * deriv S ξ) = c ^ 2 * (σ ξ - σ_inf) := fun ξ ↦ by
      linear_combination c * htw.flux_eq_const hJ hff ξ
    have hg_pos : ∀ ξ, 0 < logisticFlux (σ ξ) := fun ξ ↦
      let h := lm_no_trivial_point_mem_Ioo hσ_inf hc htw hJ hff ξ
      logisticFlux_pos h.1 h.2
    rcases lt_or_gt_of_ne (hne 0) with h0_lt | h0_gt
    · refine Or.inr (Or.inl fun ξ ↦ ?_)
      have hlt : σ ξ < σ_inf := by
        by_contra hge; push Not at hge
        obtain ⟨ξ₀, _, hξ₀⟩ := intermediate_value_uIcc hcont.continuousOn
          (by rw [uIcc_of_le (h0_lt.le.trans hge)]; exact ⟨h0_lt.le, hge⟩)
        exact hne ξ₀ hξ₀
      exact ⟨hlt, neg_of_mul_neg_right
        (by rw [hflux_sign ξ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) (sub_neg.mpr hlt))
        (hg_pos ξ).le⟩
    · refine Or.inl fun ξ ↦ ?_
      have hgt : σ_inf < σ ξ := by
        by_contra hle; push Not at hle
        obtain ⟨ξ₀, _, hξ₀⟩ := intermediate_value_uIcc hcont.continuousOn
          (by rw [uIcc_of_le (hle.trans h0_gt.le)]; exact ⟨hle, h0_gt.le⟩)
        exact hne ξ₀ hξ₀
      exact ⟨hgt, pos_of_mul_pos_right
        (by rw [hflux_sign ξ]; exact mul_pos (sq_pos_of_ne_zero hc) (sub_pos.mpr hgt))
        (hg_pos ξ).le⟩

/-- Consequence of global continuity of $\sigma$: the elliptic ODE
$\partial_{\xi\xi} S = S - \sigma$ holds classically at every $\xi \in \mathbb{R}$, including
points of the nominal jump set $J$. -/
theorem hasDerivAt_deriv_S_of_nonVacuum {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) (ξ : ℝ) :
    HasDerivAt (deriv S) (S ξ - σ ξ) ξ := by
  by_cases hξ : ξ ∈ J
  · have hσ_cont : Continuous σ := lm_no_jump_tw_nv hσ_inf hc htw hJ hff
    have hS'_cont : Continuous (deriv S) := (htw.2.1 : ContDiff ℝ 1 S).continuous_deriv le_rfl
    obtain ⟨δ, hδ, hdisj⟩ := exists_ball_punctured_disjoint hJ ξ
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp
      ((htw.2.1.continuous.sub hσ_cont).continuousAt (x := ξ)) ε hε
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds ξ (lt_min hδ hη)),
      self_mem_nhdsWithin] with y hy_ball hy_ne
    have hy_dist : |y - ξ| < min δ η := by rw [← Real.dist_eq]; exact hy_ball
    have hmem_abs : ∀ z ∈ Ioo (min y ξ) (max y ξ), z ≠ ξ ∧ |z - ξ| < |y - ξ| := fun z hz ↦ by
      rcases lt_or_gt_of_ne (hy_ne : y ≠ ξ) with hlt | hgt
      · simp only [min_eq_left hlt.le, max_eq_right hlt.le] at hz
        exact ⟨hz.2.ne, by rw [abs_of_neg (sub_neg.mpr hz.2), abs_of_neg (sub_neg.mpr hlt)]
                           linarith [hz.1]⟩
      · simp only [min_eq_right hgt.le, max_eq_left hgt.le] at hz
        exact ⟨hz.1.ne', by rw [abs_of_pos (sub_pos.mpr hz.1), abs_of_pos (sub_pos.mpr hgt)]
                            linarith [hz.2]⟩
    obtain ⟨w, hw, hw_eq⟩ := exists_hasDerivAt_eq_slope (deriv S) (fun z ↦ S z - σ z)
      (min_lt_max.mpr hy_ne) hS'_cont.continuousOn fun z hz ↦ (htw.2.2.1 z (hdisj z
        (hmem_abs z hz).1 ((hmem_abs z hz).2.trans (hy_dist.trans_le (min_le_left _ _))))).2.2
    have hsl : slope (deriv S) ξ y = S w - σ w := by
      rw [slope_def_field, hw_eq]
      rcases lt_or_gt_of_ne (hy_ne : y ≠ ξ) with hlt | hgt
      · simp only [min_eq_left hlt.le, max_eq_right hlt.le]
        have h1 : y - ξ ≠ 0 := sub_ne_zero.mpr hlt.ne
        have h2 : ξ - y ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [h1, h2]; ring
      · simp only [min_eq_right hgt.le, max_eq_left hgt.le]
    rw [hsl]
    exact hη_ball (by rw [Real.dist_eq]
                      exact (hmem_abs w hw).2.trans (hy_dist.trans_le (min_le_right _ _)))
  · exact (htw.2.2.1 ξ hξ).2.2

end Papers.arxiv_2608_12226
