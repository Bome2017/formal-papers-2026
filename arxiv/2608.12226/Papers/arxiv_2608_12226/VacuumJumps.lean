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
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Vacuum Far-Field Jump Classification and Vacuum Potential ODE Profiles

Formalization of Section 4.1 (`subsec:no-jump-tw`) and reusable vacuum potential ODE
(`-∂_{ξξ} S + S = 0`) profile and growth lemmas for Liu and Barker (`arXiv:2608.12226`).

## Main declarations

- `vacuum_zero_flux`, `vacuum_zero_flux_limits`, `active_relation_of_zero_flux`,
  `vacuum_active_relation`: zero-flux identity (`eq:tw-03`) and active-region dichotomy.
- `no_typeB_jump_vacuum`, `prop_no_jump_tw`, `prop_no_jump_tw_of_pos`, `prop_no_jump_tw_of_neg`:
  exclusion of Type B jumps (`tw-jump-004`–`tw-jump-005`) and repaired Proposition `prop:no-jump-tw`
  under the distributional entropy inequality `(2.4)`.
- `lm_no_asymptotic_vacuum`: Lemma `lm:no-asymptotic-vaccum` (left vacuum half-line).
- `vacuum_ode_cosh_sinh_Icc`, `vacuum_ode_cosh_sinh_Icc_of_tw`, `vacuum_ode_general_Ioo`,
  `vacuum_ode_on_Ioi`, `left_vacuum_exp_profile`, `left_vacuum_exp_profile_of_tw`,
  `vacuum_ode_pos_on_Icc`, `vacuum_ode_pos_growth_on_Ioi`, `vacuum_ode_neg_on_Icc`,
  `vacuum_ode_neg_growth_on_Ioi`: explicit solutions and positive/negative growth bounds for
  $-S'' + S = 0$ (`cnt-tw-002`–`cnt-tw-003`, `jm-tw-003`–`jm-tw-004`).

## Source correspondence

`main.tex` (`arXiv:2608.12226`), Section 4 (`eq:tw-03`), Section 4.1 (`subsec:no-jump-tw`,
`prop:no-jump-tw`, `lm:no-asymptotic-vaccum`), Section 4.2.1 (`cnt-tw-002`–`cnt-tw-003`), and
Section 4.2.2 (`jm-tw-003`–`jm-tw-004`). All results are proved under standard Lean axioms.

## Formalization Notes

Under the distributional entropy inequality `(2.4)` (`eq:entropy_inequality`), the admissible jump
signs in Proposition 4.2 (`prop:no-jump-tw`) reverse relative to the sign-inverted `(2.10)` in
`main.tex`: a vacuum-to-active jump ($0 \to \sigma^+ \in (0, 1)$) forces $0 < c < S'(\xi_0)$,
while an active-to-vacuum jump ($\sigma^- \in (0, 1) \to 0$) forces $S'(\xi_0) < c < 0$.
-/

@[expose] public section

namespace Papers.arxiv_2608_12226

open Filter Set Topology

/-! ### Zero-flux relation and active-region dichotomy (`eq:tw-03`) -/

/-- Zero-flux identity for an entropy traveling wave with finite jump set and left vacuum far
field $(\sigma, S, \partial_\xi S) \to (0, 0, 0)$ as $\xi \to -\infty$. -/
theorem vacuum_zero_flux {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) :
    ∀ ξ, -c * σ ξ + logisticFlux (σ ξ) * deriv S ξ = 0 := fun ξ ↦ by
  simpa using htw.flux_eq_const hJ hff ξ

/-- Zero-flux identity passed to the one-sided limits $\sigma(\xi_0^\pm)$ at
$\xi_0 \in \mathbb{R}$. -/
theorem vacuum_zero_flux_limits {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ₀ σMinus σPlus : ℝ}
    (hlim : HasOneSidedLimits σ ξ₀ σMinus σPlus) :
    -c * σMinus + logisticFlux σMinus * deriv S ξ₀ = 0 ∧
      -c * σPlus + logisticFlux σPlus * deriv S ξ₀ = 0 := by
  simpa using htw.flux_eq_const_limits hJ hff hlim

/-- Auxiliary algebraic cancellation: if $u > 0$ satisfies $-c u + g(u) S_x = 0$, then
$-c + (1 - u) S_x = 0$. -/
private lemma active_eq_of_zero_flux {c u Sx : ℝ}
    (hpos : 0 < u) (hflux : -c * u + logisticFlux u * Sx = 0) :
    -c + (1 - u) * Sx = 0 := by
  have hfac : u * (-c + (1 - u) * Sx) = 0 := by
    simp only [logisticFlux_apply] at hflux; linear_combination hflux
  exact (mul_eq_zero.mp hfac).resolve_left hpos.ne'

/-- Algebraic active-region reduction of the zero-flux identity: if $0 < u \le 1$ satisfies
$-c u + u(1 - u) S_x = 0$, then $-c + (1 - u) S_x = 0$; when $c \ne 0$, also $u < 1$,
$S_x \ne 0$, and $u = 1 - c / S_x$. -/
theorem active_relation_of_zero_flux {c u Sx : ℝ}
    (hu_le : u ≤ 1) (hpos : 0 < u) (hflux : -c * u + logisticFlux u * Sx = 0) :
    -c + (1 - u) * Sx = 0 ∧ (c ≠ 0 → u < 1 ∧ Sx ≠ 0 ∧ u = 1 - c / Sx) := by
  have hrel := active_eq_of_zero_flux hpos hflux
  refine ⟨hrel, fun hc ↦ ?_⟩
  have hlt1 : u < 1 := lt_of_le_of_ne hu_le fun hu1 ↦ by rw [hu1] at hrel; exact hc (by linarith)
  have hSx_ne : Sx ≠ 0 := fun hSx0 ↦ by rw [hSx0] at hrel; exact hc (by linarith)
  exact ⟨hlt1, hSx_ne, by linarith [eq_div_of_mul_eq hSx_ne (show (1 - u) * Sx = c by linarith)]⟩

/-- Active-region dichotomy for a left vacuum far-field traveling wave: whenever $\sigma(\xi) > 0$,
$-c + (1 - \sigma(\xi))\partial_\xi S(\xi) = 0$, and if $c \ne 0$ then $\sigma(\xi) < 1$,
$\partial_\xi S(\xi) \ne 0$, and $\sigma(\xi) = 1 - c / \partial_\xi S(\xi)$. -/
theorem vacuum_active_relation {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ : ℝ} (hpos : 0 < σ ξ) :
    -c + (1 - σ ξ) * deriv S ξ = 0 ∧
      (c ≠ 0 → σ ξ < 1 ∧ deriv S ξ ≠ 0 ∧ σ ξ = 1 - c / deriv S ξ) :=
  active_relation_of_zero_flux (htw.1 ξ).2 hpos (vacuum_zero_flux htw hJ hff ξ)

/-! ### Exclusion of Type B jumps and jump-sign classification -/

/-- No Type B jumps: a non-stationary ($c \ne 0$) entropy traveling wave with left vacuum far field
cannot jump between two distinct strictly positive one-sided limits $\sigma(\xi_0^-) > 0$ and
$\sigma(\xi_0^+) > 0$. -/
theorem no_typeB_jump_vacuum {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hc : c ≠ 0) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ₀ σMinus σPlus : ℝ}
    (hlim : HasOneSidedLimits σ ξ₀ σMinus σPlus)
    (hMpos : 0 < σMinus) (hPpos : 0 < σPlus) (hne : σMinus ≠ σPlus) : False := by
  obtain ⟨hfluxM, hfluxP⟩ := vacuum_zero_flux_limits htw hJ hff hlim
  have hrelM := active_eq_of_zero_flux hMpos hfluxM
  have hrelP := active_eq_of_zero_flux hPpos hfluxP
  have hdiff : (σPlus - σMinus) * deriv S ξ₀ = 0 := by linear_combination hrelM - hrelP
  have hSx0 : deriv S ξ₀ = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne.symm)
  rw [hSx0] at hrelM
  exact hc (by linarith)

/-- Vacuum jump classification under the distributional entropy inequality: for any non-stationary
($c \ne 0$) entropy traveling wave with finite jump set and left vacuum far field, every genuine
discontinuity $\sigma(\xi_0^-) \ne \sigma(\xi_0^+)$ is of Type A and satisfies either:
- $\sigma(\xi_0^-) = 0$, $0 < \sigma(\xi_0^+) < 1$,
  $c = (1 - \sigma(\xi_0^+))\partial_\xi S(\xi_0)$, and $0 < c < \partial_\xi S(\xi_0)$; or
- $0 < \sigma(\xi_0^-) < 1$, $\sigma(\xi_0^+) = 0$,
  $c = (1 - \sigma(\xi_0^-))\partial_\xi S(\xi_0)$, and $\partial_\xi S(\xi_0) < c < 0$. -/
theorem prop_no_jump_tw {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hc : c ≠ 0) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ₀ σMinus σPlus : ℝ}
    (hlim : HasOneSidedLimits σ ξ₀ σMinus σPlus) (hne : σMinus ≠ σPlus) :
    (σMinus = 0 ∧ 0 < σPlus ∧ σPlus < 1 ∧
        c = (1 - σPlus) * deriv S ξ₀ ∧ 0 < c ∧ c < deriv S ξ₀) ∨
      (0 < σMinus ∧ σMinus < 1 ∧ σPlus = 0 ∧
        c = (1 - σMinus) * deriv S ξ₀ ∧ c < 0 ∧ deriv S ξ₀ < c) := by
  obtain ⟨σM', σP', hM', hP', hlim', _, hRH', hEnt', _⟩ := htw.exists_limits_and_jumps ξ₀
  have hEqM : σMinus = σM' := tendsto_nhds_unique hlim.1 hlim'.1
  have hEqP : σPlus = σP' := tendsto_nhds_unique hlim.2 hlim'.2
  subst hEqM; subst hEqP
  obtain ⟨_, _, _, hup, hdown⟩ := prop_jump_conditions hM' hP' hne.symm hRH' hEnt'
  obtain ⟨hfluxM, hfluxP⟩ := vacuum_zero_flux_limits htw hJ hff hlim
  rcases eq_or_lt_of_le hM'.1 with hM0 | hMpos
  · have hMzero : σMinus = 0 := hM0.symm
    have hPpos : 0 < σPlus := lt_of_le_of_ne hP'.1 fun h ↦ hne (hMzero.trans h)
    obtain ⟨hrelP, hactP⟩ := active_relation_of_zero_flux hP'.2 hPpos hfluxP
    obtain ⟨hPlt1, hSx_ne, _⟩ := hactP hc
    have hSx_pos : 0 < deriv S ξ₀ := lt_of_le_of_ne (hup (by linarith)) hSx_ne.symm
    have hc_eq : c = (1 - σPlus) * deriv S ξ₀ := by linarith
    have hc_pos : 0 < c := hc_eq ▸ mul_pos (sub_pos.mpr hPlt1) hSx_pos
    have hc_lt : c < deriv S ξ₀ := by nlinarith
    exact Or.inl ⟨hMzero, hPpos, hPlt1, hc_eq, hc_pos, hc_lt⟩
  · rcases eq_or_lt_of_le hP'.1 with hP0 | hPpos
    · have hPzero : σPlus = 0 := hP0.symm
      obtain ⟨hrelM, hactM⟩ := active_relation_of_zero_flux hM'.2 hMpos hfluxM
      obtain ⟨hMlt1, hSx_ne, _⟩ := hactM hc
      have hSx_neg : deriv S ξ₀ < 0 := lt_of_le_of_ne (hdown (by linarith)) hSx_ne
      have hc_eq : c = (1 - σMinus) * deriv S ξ₀ := by linarith
      have hc_neg : c < 0 := hc_eq ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hMlt1) hSx_neg
      have hSx_lt : deriv S ξ₀ < c := by nlinarith
      exact Or.inr ⟨hMpos, hMlt1, hPzero, hc_eq, hc_neg, hSx_lt⟩
    · exact False.elim (no_typeB_jump_vacuum hc htw hJ hff hlim hMpos hPpos hne)

/-- Right-going specialization ($c > 0$) of the vacuum jump classification: every genuine jump
rises from $\sigma(\xi_0^-) = 0$ to $0 < \sigma(\xi_0^+) < 1$ with
$c = (1 - \sigma(\xi_0^+))S'(\xi_0)$ and $c < S'(\xi_0)$. -/
theorem prop_no_jump_tw_of_pos {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hc : 0 < c) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ₀ σMinus σPlus : ℝ}
    (hlim : HasOneSidedLimits σ ξ₀ σMinus σPlus) (hne : σMinus ≠ σPlus) :
    σMinus = 0 ∧ 0 < σPlus ∧ σPlus < 1 ∧
      c = (1 - σPlus) * deriv S ξ₀ ∧ c < deriv S ξ₀ := by
  rcases prop_no_jump_tw hc.ne' htw hJ hff hlim hne with hL | hR
  · exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.2⟩
  · exact absurd hc (not_lt_of_gt hR.2.2.2.2.1)

/-- Left-going specialization ($c < 0$) of the vacuum jump classification: every genuine jump
drops from $0 < \sigma(\xi_0^-) < 1$ to $\sigma(\xi_0^+) = 0$ with
$c = (1 - \sigma(\xi_0^-))S'(\xi_0)$ and $S'(\xi_0) < c$. -/
theorem prop_no_jump_tw_of_neg {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hc : c < 0) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ₀ σMinus σPlus : ℝ}
    (hlim : HasOneSidedLimits σ ξ₀ σMinus σPlus) (hne : σMinus ≠ σPlus) :
    0 < σMinus ∧ σMinus < 1 ∧ σPlus = 0 ∧
      c = (1 - σMinus) * deriv S ξ₀ ∧ deriv S ξ₀ < c := by
  rcases prop_no_jump_tw hc.ne htw hJ hff hlim hne with hL | hR
  · exact absurd hc (not_lt_of_gt hL.2.2.2.2.1)
  · exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.2⟩

/-! ### Left vacuum half-line -/

/-- No asymptotic vacuum tail: for any non-stationary ($c \ne 0$) entropy traveling wave with
finite jump set and left vacuum far field, there exists $\xi_0 \in \mathbb{R}$ such that
$\sigma(\xi) = 0$ for all $\xi < \xi_0$. -/
theorem lm_no_asymptotic_vacuum {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hc : c ≠ 0) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) :
    ∃ ξ₀ : ℝ, ∀ ξ < ξ₀, σ ξ = 0 := by
  have hprod : Tendsto (fun ξ ↦ (1 - σ ξ) * deriv S ξ) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hff.1).mul hff.2.2
  have habs_pos : 0 < |c| := abs_pos.mpr hc
  have hev : ∀ᶠ ξ in atBot, (1 - σ ξ) * deriv S ξ ∈ Ioo (-|c|) |c| :=
    hprod.eventually (Ioo_mem_nhds (neg_lt_zero.mpr habs_pos) habs_pos)
  obtain ⟨ξ₀, hξ₀⟩ := Filter.eventually_atBot.mp hev
  refine ⟨ξ₀, fun ξ hξ ↦ ?_⟩
  by_contra hne
  have hpos : 0 < σ ξ := lt_of_le_of_ne (htw.1 ξ).1 (Ne.symm hne)
  have hrel := (vacuum_active_relation htw hJ hff hpos).1
  have hmem := hξ₀ ξ hξ.le
  rw [show (1 - σ ξ) * deriv S ξ = c by linarith] at hmem
  exact (abs_lt.mpr hmem).ne rfl

/-! ### Vacuum potential ODE (`-S'' + S = 0`) solutions and growth bounds -/

/-- Auxiliary lemma: a continuous function with zero derivative on `(a, b)` satisfies `F a = F b`
whenever `a ≤ b`. -/
private lemma eq_of_hasDerivAt_zero_Ioo {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF_cont : Continuous F) (hdiff : ∀ x ∈ Ioo a b, HasDerivAt F 0 x) : F a = F b := by
  have hdiff' : DifferentiableOn ℝ F (interior (Icc a b)) := fun z hz ↦ by
    rw [interior_Icc] at hz; exact (hdiff z hz).differentiableAt.differentiableWithinAt
  have hderiv' : ∀ z ∈ interior (Icc a b), deriv F z = 0 := fun z hz ↦ by
    rw [interior_Icc] at hz; exact (hdiff z hz).deriv
  have hmono1 := monotoneOn_of_deriv_nonneg (convex_Icc a b) hF_cont.continuousOn hdiff'
    (fun z hz ↦ (hderiv' z hz).ge)
  have hmono2 := antitoneOn_of_deriv_nonpos (convex_Icc a b) hF_cont.continuousOn hdiff'
    (fun z hz ↦ (hderiv' z hz).le)
  exact (le_antisymm (hmono2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
    (hmono1 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)).symm

/-- Auxiliary lemma: a continuous function with zero derivative on `(a, b) \ J` for a finite set
`J` is constant on `[a, b]`. -/
private lemma eq_of_hasDerivAt_zero_Ioo_off_finite {F : ℝ → ℝ} {J : Set ℝ} (hJ : J.Finite)
    (hF_cont : Continuous F) :
    ∀ {a b : ℝ}, a ≤ b → (∀ x ∈ Ioo a b, x ∉ J → HasDerivAt F 0 x) → F a = F b := by
  have haux : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b →
      (hJ.subset (inter_subset_left (s := J) (t := Ioo a b))).toFinset.card = n →
      (∀ x ∈ Ioo a b, x ∉ J → HasDerivAt F 0 x) → F a = F b := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hab hcard hdiff
      rcases (J ∩ Ioo a b).eq_empty_or_nonempty with hempty | ⟨m, hmJ, hmIoo⟩
      · exact eq_of_hasDerivAt_zero_Ioo hab hF_cont fun x hx ↦
          hdiff x hx fun hxJ ↦ Set.notMem_empty x (hempty ▸ ⟨hxJ, hx⟩)
      · have hlt : ∀ {u v : ℝ}, a ≤ u → v ≤ b → m ∉ Ioo u v →
            (hJ.subset (inter_subset_left (s := J) (t := Ioo u v))).toFinset.card < n := by
          intro u v hu hv hm_not
          rw [← hcard]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ ?_).mpr
            ⟨m, by simp [hmJ, hmIoo], by simp [hm_not]⟩)
          simp only [Set.Finite.mem_toFinset, mem_inter_iff, mem_Ioo] at hz ⊢
          exact ⟨hz.1, hu.trans_lt hz.2.1, hz.2.2.trans_le hv⟩
        exact (ih _ (hlt le_rfl hmIoo.2.le fun h ↦ lt_irrefl m h.2) a m hmIoo.1.le rfl
            fun x hx hxJ ↦ hdiff x ⟨hx.1, hx.2.trans hmIoo.2⟩ hxJ).trans
          (ih _ (hlt hmIoo.1.le le_rfl fun h ↦ lt_irrefl m h.1) m b hmIoo.2.le rfl
            fun x hx hxJ ↦ hdiff x ⟨hmIoo.1.trans hx.1, hx.2⟩ hxJ)
  exact fun {a b} hab hdiff ↦ haux _ a b hab rfl hdiff

/-- Auxiliary lemma: when $S \in C^1(\mathbb{R})$ solves $S'' = S$ on $(a, b) \setminus J$ for a
finite set $J$, both eigenmodes $e^{-\xi}(S(\xi) + S'(\xi))$ and $e^\xi(S(\xi) - S'(\xi))$ are
constant on $[a, b]$. -/
private lemma vacuum_ode_eigenmodes_const_Icc {S : ℝ → ℝ} {J : Set ℝ} {a b : ℝ}
    (hJ : J.Finite) (hS : ContDiff ℝ 1 S)
    (hode : ∀ ξ ∈ Ioo a b, ξ ∉ J → HasDerivAt (deriv S) (S ξ) ξ)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    Real.exp (-x) * (S x + deriv S x) = Real.exp (-y) * (S y + deriv S y) ∧
      Real.exp x * (S x - deriv S x) = Real.exp y * (S y - deriv S y) := by
  have hS_diff : Differentiable ℝ S := hS.differentiable one_ne_zero
  have hS_cont : Continuous S := hS.continuous
  have hS'_cont : Continuous (deriv S) := hS.continuous_deriv le_rfl
  have hconst : ∀ {F : ℝ → ℝ}, Continuous F →
      (∀ ξ ∈ Ioo a b, ξ ∉ J → HasDerivAt F 0 ξ) → F x = F y := fun hFc hFd ↦ by
    rcases le_total x y with hxy | hyx
    · exact eq_of_hasDerivAt_zero_Ioo_off_finite hJ hFc hxy fun z hz hzJ ↦
        hFd z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩ hzJ
    · exact (eq_of_hasDerivAt_zero_Ioo_off_finite hJ hFc hyx fun z hz hzJ ↦
        hFd z ⟨lt_of_le_of_lt hy.1 hz.1, lt_of_lt_of_le hz.2 hx.2⟩ hzJ).symm
  refine ⟨hconst ((Real.continuous_exp.comp continuous_neg).mul (hS_cont.add hS'_cont))
      fun ξ hξ hξJ ↦ ?_,
    hconst (Real.continuous_exp.mul (hS_cont.sub hS'_cont)) fun ξ hξ hξJ ↦ ?_⟩
  · have hexp : HasDerivAt (fun t ↦ Real.exp (-t)) (Real.exp (-ξ) * (-1)) ξ :=
      (Real.hasDerivAt_exp (-ξ)).comp ξ (hasDerivAt_neg ξ)
    exact (hexp.mul ((hS_diff ξ).hasDerivAt.add (hode ξ hξ hξJ))).congr_deriv
      (by dsimp only [Pi.add_apply]; ring)
  · exact ((Real.hasDerivAt_exp ξ).mul
      ((hS_diff ξ).hasDerivAt.sub (hode ξ hξ hξJ))).congr_deriv
      (by dsimp only [Pi.sub_apply]; ring)

/-- Auxiliary algebraic reconstruction of $(S(\xi), S'(\xi))$ in centered $\cosh$/$\sinh$ form from
constant vacuum eigenmodes. -/
private lemma vacuum_ode_cosh_sinh_of_eigenmodes {S : ℝ → ℝ} {x₀ ξ : ℝ}
    (h1 : Real.exp (-ξ) * (S ξ + deriv S ξ) = Real.exp (-x₀) * (S x₀ + deriv S x₀))
    (h2 : Real.exp ξ * (S ξ - deriv S ξ) = Real.exp x₀ * (S x₀ - deriv S x₀)) :
    S ξ = S x₀ * Real.cosh (ξ - x₀) + deriv S x₀ * Real.sinh (ξ - x₀) ∧
      deriv S ξ = S x₀ * Real.sinh (ξ - x₀) + deriv S x₀ * Real.cosh (ξ - x₀) := by
  have hsum := congrArg (fun t ↦ Real.exp ξ * t) h1
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
    ← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, mul_comm (Real.exp _)] at hsum
  have hsub := congrArg (fun t ↦ Real.exp (-ξ) * t) h2
  have hexp : Real.exp (-ξ) * Real.exp x₀ = Real.exp (-(ξ - x₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    ← mul_assoc, hexp, mul_comm (Real.exp _)] at hsub
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> linarith

/-- Centered hyperbolic solution of the vacuum potential ODE $-S'' + S = 0$ on $[a, b]$:
for $S \in C^1(\mathbb{R})$ solving $S'' = S$ on $(a, b)$ and $x_0 \in [a, b]$,
$S(\xi) = S(x_0)\cosh(\xi - x_0) + S'(x_0)\sinh(\xi - x_0)$ and
$S'(\xi) = S(x_0)\sinh(\xi - x_0) + S'(x_0)\cosh(\xi - x_0)$ on $[a, b]$. -/
theorem vacuum_ode_cosh_sinh_Icc {S : ℝ → ℝ} {a b x₀ : ℝ}
    (hS : ContDiff ℝ 1 S) (hode : ∀ ξ ∈ Ioo a b, HasDerivAt (deriv S) (S ξ) ξ)
    (hx₀ : x₀ ∈ Icc a b) :
    ∀ ξ ∈ Icc a b,
      S ξ = S x₀ * Real.cosh (ξ - x₀) + deriv S x₀ * Real.sinh (ξ - x₀) ∧
        deriv S ξ = S x₀ * Real.sinh (ξ - x₀) + deriv S x₀ * Real.cosh (ξ - x₀) := fun ξ hξ ↦ by
  obtain ⟨h1, h2⟩ := vacuum_ode_eigenmodes_const_Icc Set.finite_empty hS
    (fun z hz _ ↦ hode z hz) hξ hx₀
  exact vacuum_ode_cosh_sinh_of_eigenmodes h1 h2

/-- Centered hyperbolic solution of $-S'' + S = 0$ on $[a, b]$ where an entropy traveling wave
with finite jump set satisfies $\sigma = 0$ on $(a, b)$. -/
theorem vacuum_ode_cosh_sinh_Icc_of_tw {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite) {a b x₀ : ℝ}
    (hvac : ∀ ξ ∈ Ioo a b, σ ξ = 0) (hx₀ : x₀ ∈ Icc a b) :
    ∀ ξ ∈ Icc a b,
      S ξ = S x₀ * Real.cosh (ξ - x₀) + deriv S x₀ * Real.sinh (ξ - x₀) ∧
        deriv S ξ = S x₀ * Real.sinh (ξ - x₀) + deriv S x₀ * Real.cosh (ξ - x₀) := fun ξ hξ ↦ by
  have hode : ∀ z ∈ Ioo a b, z ∉ J → HasDerivAt (deriv S) (S z) z := fun z hz hzJ ↦ by
    have h := (htw.2.2.1 z hzJ).2.2; rwa [hvac z hz, sub_zero] at h
  obtain ⟨h1, h2⟩ := vacuum_ode_eigenmodes_const_Icc hJ htw.2.1 hode hξ hx₀
  exact vacuum_ode_cosh_sinh_of_eigenmodes h1 h2

/-- General exponential solution of the vacuum potential ODE $-S'' + S = 0$ on $[a, b]$:
for $a \le b$, $S(\xi) = A e^\xi + B e^{-\xi}$ and $S'(\xi) = A e^\xi - B e^{-\xi}$ on $[a, b]$. -/
theorem vacuum_ode_general_Ioo {S : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hS : ContDiff ℝ 1 S) (hode : ∀ ξ ∈ Ioo a b, HasDerivAt (deriv S) (S ξ) ξ) :
    ∃ A B : ℝ, ∀ ξ ∈ Icc a b,
      S ξ = A * Real.exp ξ + B * Real.exp (-ξ) ∧
        deriv S ξ = A * Real.exp ξ - B * Real.exp (-ξ) := by
  refine ⟨Real.exp (-a) * (S a + deriv S a) / 2, Real.exp a * (S a - deriv S a) / 2, fun ξ hξ ↦ ?_⟩
  obtain ⟨hSξ, hS'ξ⟩ := vacuum_ode_cosh_sinh_Icc hS hode (left_mem_Icc.mpr hab) ξ hξ
  have h1 : Real.exp (ξ - a) = Real.exp (-a) * Real.exp ξ := by
    rw [← Real.exp_add, neg_add_eq_sub]
  have h2 : Real.exp (-(ξ - a)) = Real.exp a * Real.exp (-ξ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hSξ, hS'ξ, Real.cosh_eq, Real.sinh_eq, h1, h2]
  constructor <;> ring

/-- Right half-line solution of $-S'' + S = 0$: if $S \in C^1(\mathbb{R})$ solves $S'' = S$ on
$(\xi_1, \infty)$, then $S(\xi) = S(\xi_1)\cosh(\xi - \xi_1) + S'(\xi_1)\sinh(\xi - \xi_1)$ and
$S'(\xi) = S(\xi_1)\sinh(\xi - \xi_1) + S'(\xi_1)\cosh(\xi - \xi_1)$ for all $\xi \ge \xi_1$. -/
theorem vacuum_ode_on_Ioi {S : ℝ → ℝ} {ξ₁ : ℝ}
    (hS : ContDiff ℝ 1 S) (hode : ∀ ξ > ξ₁, HasDerivAt (deriv S) (S ξ) ξ) :
    ∀ ξ ≥ ξ₁,
      S ξ = S ξ₁ * Real.cosh (ξ - ξ₁) + deriv S ξ₁ * Real.sinh (ξ - ξ₁) ∧
        deriv S ξ = S ξ₁ * Real.sinh (ξ - ξ₁) + deriv S ξ₁ * Real.cosh (ξ - ξ₁) := fun ξ hξ ↦
  vacuum_ode_cosh_sinh_Icc hS (fun z hz ↦ hode z hz.1)
    (left_mem_Icc.mpr hξ) ξ (right_mem_Icc.mpr hξ)

/-- Auxiliary lemma: left half-line exponential profile under $-S'' + S = 0$ off a finite set $J$
with $(S, S') \to (0, 0)$ as $\xi \to -\infty$. -/
private lemma left_vacuum_exp_profile_off_finite {S : ℝ → ℝ} {J : Set ℝ} {ξ₀ : ℝ}
    (hJ : J.Finite) (hS : ContDiff ℝ 1 S)
    (hode : ∀ ξ < ξ₀, ξ ∉ J → HasDerivAt (deriv S) (S ξ) ξ)
    (hS0 : Tendsto S atBot (𝓝 0)) (hS'0 : Tendsto (deriv S) atBot (𝓝 0)) :
    (∃ A : ℝ, ∀ ξ ≤ ξ₀, S ξ = A * Real.exp ξ ∧ deriv S ξ = A * Real.exp ξ) ∧
      S ξ₀ = deriv S ξ₀ := by
  have heigen : ∀ ξ ≤ ξ₀,
      Real.exp (-ξ) * (S ξ + deriv S ξ) = Real.exp (-ξ₀) * (S ξ₀ + deriv S ξ₀) ∧
        Real.exp ξ * (S ξ - deriv S ξ) = Real.exp ξ₀ * (S ξ₀ - deriv S ξ₀) := fun ξ hξ ↦
    vacuum_ode_eigenmodes_const_Icc hJ hS (fun z hz hzJ ↦ hode z hz.2 hzJ)
      (left_mem_Icc.mpr hξ) (right_mem_Icc.mpr hξ)
  have huM_lim0 : Tendsto (fun ξ ↦ Real.exp ξ * (S ξ - deriv S ξ)) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.mul (hS0.sub hS'0)
  have huM_limC : Tendsto (fun ξ ↦ Real.exp ξ * (S ξ - deriv S ξ)) atBot
      (𝓝 (Real.exp ξ₀ * (S ξ₀ - deriv S ξ₀))) :=
    tendsto_const_nhds.congr' <|
      (Filter.eventually_le_atBot ξ₀).mono fun ξ hξ ↦ (heigen ξ hξ).2.symm
  have hC0 : Real.exp ξ₀ * (S ξ₀ - deriv S ξ₀) = 0 := tendsto_nhds_unique huM_limC huM_lim0
  have hSξ₀ : S ξ₀ = deriv S ξ₀ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hC0).resolve_left (Real.exp_ne_zero ξ₀))
  refine ⟨⟨Real.exp (-ξ₀) * S ξ₀, fun ξ hξ ↦ ?_⟩, hSξ₀⟩
  obtain ⟨h1, h2⟩ := heigen ξ hξ
  rw [hC0] at h2
  have hEqξ : S ξ = deriv S ξ :=
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (Real.exp_ne_zero ξ))
  have hmul := congrArg (fun t ↦ Real.exp ξ * t) h1
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← hSξ₀, ← hEqξ] at hmul
  have hSξ : S ξ = (Real.exp (-ξ₀) * S ξ₀) * Real.exp ξ := by linarith
  exact ⟨hSξ, hEqξ ▸ hSξ⟩

/-- Left vacuum exponential profile: if $S \in C^1(\mathbb{R})$ solves $-S'' + S = 0$ on
$(-\infty, \xi_0)$ with $S(\xi), S'(\xi) \to 0$ as $\xi \to -\infty$, then
$S(\xi) = S'(\xi) = A e^\xi$ on $(-\infty, \xi_0]$ for some $A \in \mathbb{R}$, and
$S(\xi_0) = S'(\xi_0)$. -/
theorem left_vacuum_exp_profile {S : ℝ → ℝ} {ξ₀ : ℝ}
    (hS : ContDiff ℝ 1 S) (hode : ∀ ξ < ξ₀, HasDerivAt (deriv S) (S ξ) ξ)
    (hS0 : Tendsto S atBot (𝓝 0)) (hS'0 : Tendsto (deriv S) atBot (𝓝 0)) :
    (∃ A : ℝ, ∀ ξ ≤ ξ₀, S ξ = A * Real.exp ξ ∧ deriv S ξ = A * Real.exp ξ) ∧
      S ξ₀ = deriv S ξ₀ :=
  left_vacuum_exp_profile_off_finite Set.finite_empty hS (fun z hz _ ↦ hode z hz) hS0 hS'0

/-- Left vacuum exponential profile directly from an entropy traveling wave with finite jump set
and left vacuum far field whenever $\sigma(\xi) = 0$ for all $\xi < \xi_0$. -/
theorem left_vacuum_exp_profile_of_tw {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ₀ : ℝ} (hvac : ∀ ξ < ξ₀, σ ξ = 0) :
    (∃ A : ℝ, ∀ ξ ≤ ξ₀, S ξ = A * Real.exp ξ ∧ deriv S ξ = A * Real.exp ξ) ∧
      S ξ₀ = deriv S ξ₀ :=
  left_vacuum_exp_profile_off_finite hJ htw.2.1
    (fun z hz hzJ ↦ by have h := (htw.2.2.1 z hzJ).2.2; rwa [hvac z hz, sub_zero] at h)
    hff.2.1 hff.2.2

/-- Auxiliary inequality: $\cosh t \ge 1$ for all $t \in \mathbb{R}$. -/
private lemma one_le_cosh_aux (t : ℝ) : 1 ≤ Real.cosh t := by
  nlinarith [Real.cosh_sq t, sq_nonneg (Real.sinh t), Real.cosh_pos t]

/-- Auxiliary inequality: $\sinh t \ge 0$ for all $t \ge 0$. -/
private lemma sinh_nonneg_aux {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sinh t := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]

/-- Positive lower-bound preservation for $-S'' + S = 0$ on a finite interval: if
$S(\xi_1), S'(\xi_1) > c > 0$ and $S'' = S$ on $(\xi_1, \xi_2)$, then $S(\xi), S'(\xi) > c$
on $[\xi_1, \xi_2]$. -/
theorem vacuum_ode_pos_on_Icc {S : ℝ → ℝ} {c ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂)
    (hS : ContDiff ℝ 1 S) (hc : 0 < c) (hS1 : c < S ξ₁) (hS'1 : c < deriv S ξ₁)
    (hode : ∀ ξ ∈ Ioo ξ₁ ξ₂, HasDerivAt (deriv S) (S ξ) ξ) :
    ∀ ξ ∈ Icc ξ₁ ξ₂, c < S ξ ∧ c < deriv S ξ := fun ξ hmem ↦ by
  obtain ⟨hSξ, hS'ξ⟩ := vacuum_ode_cosh_sinh_Icc hS hode (left_mem_Icc.mpr hξ) ξ hmem
  rw [hSξ, hS'ξ]
  constructor <;> nlinarith [one_le_cosh_aux (ξ - ξ₁), sinh_nonneg_aux (sub_nonneg.mpr hmem.1)]

/-- Positive preservation and two-sided exponential growth for $-S'' + S = 0$ on $[\xi_1, \infty)$:
if $S \in C^1(\mathbb{R})$ satisfies $S(\xi_1), S'(\xi_1) > c > 0$ and $S'' = S$ for $\xi > \xi_1$,
then $S(\xi), S'(\xi) > c$ and $c_1 e^\xi \le S(\xi), S'(\xi) \le c_2 e^\xi$ for all
$\xi \ge \xi_1$ and some $c_1, c_2 > 0$. -/
theorem vacuum_ode_pos_growth_on_Ioi {S : ℝ → ℝ} {c ξ₁ : ℝ}
    (hS : ContDiff ℝ 1 S) (hc : 0 < c) (hS1 : c < S ξ₁) (hS'1 : c < deriv S ξ₁)
    (hode : ∀ ξ > ξ₁, HasDerivAt (deriv S) (S ξ) ξ) :
    (∀ ξ ≥ ξ₁, c < S ξ ∧ c < deriv S ξ) ∧
      (∃ c₁ > 0, ∀ ξ ≥ ξ₁, c₁ * Real.exp ξ ≤ S ξ ∧ c₁ * Real.exp ξ ≤ deriv S ξ) ∧
      (∃ c₂ > 0, ∀ ξ ≥ ξ₁, S ξ ≤ c₂ * Real.exp ξ ∧ deriv S ξ ≤ c₂ * Real.exp ξ) := by
  have hform := vacuum_ode_on_Ioi hS hode
  have hexp_split : ∀ k ξ : ℝ, k * Real.exp (-ξ₁) * Real.exp ξ =
      k * Real.cosh (ξ - ξ₁) + k * Real.sinh (ξ - ξ₁) := fun k ξ ↦ by
    rw [mul_assoc, ← Real.exp_add, neg_add_eq_sub, ← Real.cosh_add_sinh (ξ - ξ₁), mul_add]
  refine ⟨fun ξ hξ ↦ vacuum_ode_pos_on_Icc hξ hS hc hS1 hS'1 (fun z hz ↦ hode z hz.1)
      ξ (right_mem_Icc.mpr hξ),
    ⟨c * Real.exp (-ξ₁), mul_pos hc (Real.exp_pos (-ξ₁)), fun ξ hξ ↦ ?_⟩,
    ⟨(S ξ₁ + deriv S ξ₁) * Real.exp (-ξ₁),
      mul_pos (add_pos (hc.trans hS1) (hc.trans hS'1)) (Real.exp_pos (-ξ₁)), fun ξ hξ ↦ ?_⟩⟩
  · obtain ⟨hSξ, hS'ξ⟩ := hform ξ hξ
    rw [hexp_split c ξ, hSξ, hS'ξ]
    constructor <;> nlinarith [Real.cosh_pos (ξ - ξ₁), sinh_nonneg_aux (sub_nonneg.mpr hξ)]
  · obtain ⟨hSξ, hS'ξ⟩ := hform ξ hξ
    rw [hexp_split (S ξ₁ + deriv S ξ₁) ξ, hSξ, hS'ξ]
    constructor <;> nlinarith [Real.cosh_pos (ξ - ξ₁), sinh_nonneg_aux (sub_nonneg.mpr hξ)]

/-- Negative upper-bound preservation for $-S'' + S = 0$ on a finite interval: if
$S(\xi_1), S'(\xi_1) < c < 0$ and $S'' = S$ on $(\xi_1, \xi_2)$, then $S(\xi), S'(\xi) < c$
on $[\xi_1, \xi_2]$. -/
theorem vacuum_ode_neg_on_Icc {S : ℝ → ℝ} {c ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂)
    (hS : ContDiff ℝ 1 S) (hc : c < 0) (hS1 : S ξ₁ < c) (hS'1 : deriv S ξ₁ < c)
    (hode : ∀ ξ ∈ Ioo ξ₁ ξ₂, HasDerivAt (deriv S) (S ξ) ξ) :
    ∀ ξ ∈ Icc ξ₁ ξ₂, S ξ < c ∧ deriv S ξ < c := by
  have hd : deriv (fun ξ ↦ -S ξ) = fun ξ ↦ -deriv S ξ := funext fun ξ ↦ deriv.neg
  have hpos := vacuum_ode_pos_on_Icc (S := fun ξ ↦ -S ξ) (c := -c) hξ hS.neg
    (neg_pos.mpr hc) (neg_lt_neg hS1) (by rw [hd]; exact neg_lt_neg hS'1)
    (fun ξ hξm ↦ by rw [hd]; exact (hode ξ hξm).neg)
  intro ξ hmem
  obtain ⟨h1, h2⟩ := hpos ξ hmem
  rw [hd] at h2
  exact ⟨by linarith, by linarith⟩

/-- Negative preservation and two-sided negative exponential growth for $-S'' + S = 0$ on
$[\xi_1, \infty)$: if $S \in C^1(\mathbb{R})$ satisfies $S(\xi_1), S'(\xi_1) < c < 0$ and
$S'' = S$ for $\xi > \xi_1$, then $S(\xi), S'(\xi) < c$ and
$-c_2 e^\xi \le S(\xi), S'(\xi) \le -c_1 e^\xi$ for all $\xi \ge \xi_1$ and some
$c_1, c_2 > 0$. -/
theorem vacuum_ode_neg_growth_on_Ioi {S : ℝ → ℝ} {c ξ₁ : ℝ}
    (hS : ContDiff ℝ 1 S) (hc : c < 0) (hS1 : S ξ₁ < c) (hS'1 : deriv S ξ₁ < c)
    (hode : ∀ ξ > ξ₁, HasDerivAt (deriv S) (S ξ) ξ) :
    (∀ ξ ≥ ξ₁, S ξ < c ∧ deriv S ξ < c) ∧
      (∃ c₁ > 0, ∀ ξ ≥ ξ₁, S ξ ≤ -c₁ * Real.exp ξ ∧ deriv S ξ ≤ -c₁ * Real.exp ξ) ∧
      (∃ c₂ > 0, ∀ ξ ≥ ξ₁, -c₂ * Real.exp ξ ≤ S ξ ∧ -c₂ * Real.exp ξ ≤ deriv S ξ) := by
  have hd : deriv (fun ξ ↦ -S ξ) = fun ξ ↦ -deriv S ξ := funext fun ξ ↦ deriv.neg
  obtain ⟨hb, ⟨c₁, hc₁, hlo⟩, ⟨c₂, hc₂, hhi⟩⟩ :=
    vacuum_ode_pos_growth_on_Ioi (S := fun ξ ↦ -S ξ) (c := -c) hS.neg
      (neg_pos.mpr hc) (neg_lt_neg hS1) (by rw [hd]; exact neg_lt_neg hS'1)
      (fun ξ hξm ↦ by rw [hd]; exact (hode ξ hξm).neg)
  refine ⟨fun ξ hξ ↦ ?_, ⟨c₁, hc₁, fun ξ hξ ↦ ?_⟩, ⟨c₂, hc₂, fun ξ hξ ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hb ξ hξ; rw [hd] at h2; exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hlo ξ hξ; rw [hd] at h2; exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hhi ξ hξ; rw [hd] at h2; exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2608_12226
