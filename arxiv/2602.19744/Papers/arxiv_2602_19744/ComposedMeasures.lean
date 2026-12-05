module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Schweiger, "Invariant measures for
   piecewise fractional linear maps", arXiv:2602.19744 (v1), https://arxiv.org/abs/2602.19744.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19744.PartitionMeasures

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# New Invariant Measures Through Composition and Conjugation (Section 4)

Formalization of the core theory of Section 4 (*New measures through the back door*) of Fritz
Schweiger, *Invariant measures for piecewise fractional linear maps* (`arXiv:2602.19744`),
covering Theorem 4 on semiconjugate invariant measures $\nu(E) = \mu(\phi^{-1} E)$, the
Perron–Frobenius density pushforward formula for $U = T \circ S$ and $Z = S \circ T$, the remark
on common fixed points and singular duals, and the piecewise quadratic $f$-expansion remark.

## Main declarations

- `Papers.«arxiv-2602.19744».theorem_4_pullback`,
  `Papers.«arxiv-2602.19744».theorem_4_pushforward`,
  `Papers.«arxiv-2602.19744».theorem_4_comp_swap`,
  `Papers.«arxiv-2602.19744».thm4_semiconjugacy_counterexample`,
  `Papers.«arxiv-2602.19744».common_invariant_comp`,
  `Papers.«arxiv-2602.19744».measurePreserving_of_smul`,
  `Papers.«arxiv-2602.19744».theorem_4_pushforward_smul`: Theorem 4 on pushforward invariant
  measures under semiconjugacy, counterexample to the printed direction, specialization to
  $U = T \circ S$, $Z = S \circ T$, and scalar rescaling.
- `Papers.«arxiv-2602.19744».withDensity_map_twoBranch`,
  `Papers.«arxiv-2602.19744».measurePreserving_comp_swap_twoBranch`,
  `Papers.«arxiv-2602.19744».withDensity_map_twoBranch_witness`,
  `Papers.«arxiv-2602.19744».measurePreserving_comp_swap_twoBranch_witness`: pushforward density
  formula $g(x) = h(\zeta_0(x)) \lvert \zeta'_0(x) \rvert + h(\zeta_1(x)) \lvert \zeta'_1(x)
  \rvert$ for two-branch Möbius maps and non-vacuity witnesses on `doublingMap` and a
  non-degenerate two-branch Möbius pair $(S, T)$.
- `Papers.«arxiv-2602.19744».remark_common_fixed_point_adjoint`,
  `Papers.«arxiv-2602.19744».remark_common_fixed_point_adjoint_family`,
  `Papers.«arxiv-2602.19744».singularDualMeasure_pos_and_finite`,
  `Papers.«arxiv-2602.19744».remark_singularDual_pushforward`,
  `Papers.«arxiv-2602.19744».remark_singularDual_pushforward_measure`,
  `Papers.«arxiv-2602.19744».remark_singularDual_comp_swap`,
  `Papers.«arxiv-2602.19744».remark_singularDual_eta_counterexample`: common fixed points of
  adjoint branches, singular dual pushforward under two-branch compositions, and a concrete
  witness/counterexample demonstrating that the pushed-forward parameter $\eta$ is the common
  adjoint image $V_{M_j^T}(\xi)$ rather than $S(\xi)$.
- `Papers.«arxiv-2602.19744».doublingMap`, `Papers.«arxiv-2602.19744».quadFExpansionMap`,
  `Papers.«arxiv-2602.19744».remark_quadratic_f_expansion_branches`,
  `Papers.«arxiv-2602.19744».remark_quadratic_f_expansion_semiconjugacy`,
  `Papers.«arxiv-2602.19744».remark_quadratic_f_expansion_witness`,
  `Papers.«arxiv-2602.19744».remark_quadratic_f_expansion_interior_witness`: piecewise quadratic
  $f$-expansion branches, semiconjugacy pushforward, and concrete invariant-measure witnesses.

## Source correspondence

- `InvariantMeasures.tex` (Section 4, lines 157–171, 196, 201):
  Theorem 4 (lines 160–171), Remark on singular duals (line 196), and Remark on piecewise
  quadratic $f$-expansions (line 201).

## Formalization notes

- **Theorem 4** (`InvariantMeasures.tex`, line 162): the source writes
  $\phi \circ U = Z \circ \phi$ with $\mu$ $Z$-invariant and concludes that
  $\nu(E) = \mu(\phi^{-1} E)$ is $U$-invariant. In that direction the conclusion does not hold in
  general (witnessed by `thm4_semiconjugacy_counterexample`); both valid directions are proved in
  `theorem_4_pullback` ($U \circ \phi = \phi \circ Z$ with $\mu$ $Z$-invariant) and
  `theorem_4_pushforward` ($\phi \circ U = Z \circ \phi$ with $\mu$ $U$-invariant, matching the
  Section 4 application to $U = T \circ S$ and $Z = S \circ T$).
- **Remark after Example 5** (`InvariantMeasures.tex`, line 196): the source states that if all
  branches of $U = T \circ S$ share a common fixed point $\kappa$ and $\xi = -1 / \kappa$ is the
  common adjoint fixed point, then $Z = S \circ T$ has singular dual density
  $1 / (1 + \eta x)^2$ with $\eta = S \xi$. In general the pushed-forward parameter is the common
  adjoint image $\eta = V_{M_0^T}(\xi) = V_{M_1^T}(\xi)$ (`remark_singularDual_pushforward`,
  `remark_singularDual_comp_swap`), which need not agree with $S(\xi)$: in
  `remark_singularDual_eta_counterexample`, two-branch fractional linear maps $S, T$ on $[0, 1]$
  with $S([0, 1]) = T([0, 1]) = [0, 1]$ have common fixed point $\kappa = -2$, adjoint fixed point
  $\xi = 1/2 \in (0, 1)$, and $(T \circ S)$-invariant measure $\mu_\xi$, while
  $V_{M_0^T}(1/2) = V_{M_1^T}(1/2) = 1$ yields the $(S \circ T)$-invariant measure $\mu_1$ whereas
  $S(1/2) = 1/9 \neq 1$ and $\mu_{S(1/2)}$ is not $(S \circ T)$-invariant.
-/

public section

namespace Papers.arxiv_2602_19744

open MeasureTheory Set
open scoped Matrix ENNReal

section Theorem4

/-- **Theorem 4 (pullback semiconjugacy direction)**: If $U \circ \phi = \phi \circ Z$ for
measurable maps $U, Z, \phi$ and $\mu$ is a $Z$-invariant measure
(`MeasureTheory.MeasurePreserving Z μ μ`), then the pushforward measure $\nu(E) = \mu(\phi^{-1} E)$
(`MeasureTheory.Measure.map ϕ μ`) is $U$-invariant. -/
theorem theorem_4_pullback {α : Type*} [MeasurableSpace α]
    {U Z ϕ : α → α} {μ : Measure α}
    (hU : Measurable U) (hϕ : Measurable ϕ)
    (hcomm : U ∘ ϕ = ϕ ∘ Z)
    (hZ : MeasurePreserving Z μ μ) :
    MeasurePreserving U (Measure.map ϕ μ) (Measure.map ϕ μ) where
  measurable := hU
  map_eq := by
    rw [Measure.map_map hU hϕ, hcomm, ← Measure.map_map hϕ hZ.measurable, hZ.map_eq]

/-- **Theorem 4 (forward semiconjugacy direction, used in Section 4 for $\phi = S$)**: If
$\phi \circ U = Z \circ \phi$ and $\mu$ is a $U$-invariant measure, then $\nu(E) =
\mu(\phi^{-1} E)$ (`MeasureTheory.Measure.map ϕ μ`) is $Z$-invariant. -/
theorem theorem_4_pushforward {α : Type*} [MeasurableSpace α]
    {U Z ϕ : α → α} {μ : Measure α}
    (hZ : Measurable Z) (hϕ : Measurable ϕ)
    (hcomm : ϕ ∘ U = Z ∘ ϕ)
    (hU : MeasurePreserving U μ μ) :
    MeasurePreserving Z (Measure.map ϕ μ) (Measure.map ϕ μ) :=
  theorem_4_pullback hZ hϕ hcomm.symm hU

/-- Specialization of Theorem 4 to $U = T \circ S$, $Z = S \circ T$, and $\phi = S$: since
$S \circ (T \circ S) = (S \circ T) \circ S$, any $(T \circ S)$-invariant measure $\mu$ pushes
forward via $\nu(E) = \mu(S^{-1} E)$ to an $(S \circ T)$-invariant measure, while taking
$\phi = T$ pushes forward any $(S \circ T)$-invariant measure to a $(T \circ S)$-invariant
measure. -/
theorem theorem_4_comp_swap {α : Type*} [MeasurableSpace α]
    {S T : α → α} {μ : Measure α}
    (hS : Measurable S) (hT : Measurable T) :
    (MeasurePreserving (T ∘ S) μ μ →
      MeasurePreserving (S ∘ T) (Measure.map S μ) (Measure.map S μ)) ∧
    (MeasurePreserving (S ∘ T) μ μ →
      MeasurePreserving (T ∘ S) (Measure.map T μ) (Measure.map T μ)) :=
  ⟨fun hTS ↦ theorem_4_pushforward (hS.comp hT) hS rfl hTS,
   fun hST ↦ theorem_4_pullback (hT.comp hS) hT rfl hST⟩

/-- **Counterexample for Theorem 4**: writing $\phi \circ U = Z \circ \phi$ with $\mu$
$Z$-invariant does not in general make $\nu(E) = \mu(\phi^{-1} E)$ $U$-invariant. On $[0, 1]$
with $U(x) = 1 - x$, $Z(x) = x$, piecewise linear $\phi(x) = |2x - 1|$ (satisfying
$U([0, 1]) = Z([0, 1]) = \phi([0, 1]) = [0, 1]$ and $\phi \circ U = Z \circ \phi$), and
$Z$-invariant Dirac measure $\mu = \delta_1$ supported on $[0, 1]$, we have $\nu = \delta_1$ which
is not $U$-invariant ($\nu(U^{-1}\{1\}) = 0 \neq 1 = \nu(\{1\})$). -/
theorem thm4_semiconjugacy_counterexample :
    let U : ℝ → ℝ := fun x ↦ 1 - x
    let Z : ℝ → ℝ := id
    let ϕ : ℝ → ℝ := fun x ↦ |2 * x - 1|
    let μ : Measure ℝ := Measure.dirac 1
    U '' Icc 0 1 = Icc 0 1 ∧
    Z '' Icc 0 1 = Icc 0 1 ∧
    ϕ '' Icc 0 1 = Icc 0 1 ∧
    μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
    ϕ ∘ U = Z ∘ ϕ ∧
    MeasurePreserving Z μ μ ∧
    ¬ MeasurePreserving U (Measure.map ϕ μ) (Measure.map ϕ μ) := by
  intro U Z ϕ μ
  refine ⟨?_, image_id _, ?_, ?_, ?_, MeasurePreserving.id μ, ?_⟩
  · ext y
    simp only [U, mem_image, mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy0, hy1⟩
      exact ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩
  · ext y
    simp only [ϕ, mem_image, mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hy0, hy1⟩
      refine ⟨(y + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have : 2 * ((y + 1) / 2) - 1 = y := by ring
      rw [this, abs_of_nonneg hy0]
  · simp [μ, Measure.dirac_apply' _ measurableSet_Icc.compl]
  · ext x
    simp only [Function.comp_apply, U, Z, ϕ, id_eq]
    have hneg : 2 * (1 - x) - 1 = -(2 * x - 1) := by ring
    rw [hneg, abs_neg]
  · intro hmp
    have h1 : MeasurableSet ({(1 : ℝ)} : Set ℝ) := measurableSet_singleton 1
    have heq := hmp.measure_preimage h1.nullMeasurableSet
    have hϕmeas : Measurable ϕ :=
      continuous_abs.measurable.comp ((measurable_const.mul measurable_id).sub measurable_const)
    have hUmeas : Measurable U := measurable_const.sub measurable_id
    rw [Measure.map_apply hϕmeas (hUmeas h1), Measure.map_apply hϕmeas h1] at heq
    have hpre1 : ϕ ⁻¹' ({1} : Set ℝ) = {0, 1} := by
      ext x
      simp only [ϕ, mem_preimage, mem_singleton_iff, mem_insert_iff, abs_eq zero_le_one]
      constructor
      · rintro (h | h) <;> [right; left] <;> linarith
      · rintro (rfl | rfl) <;> [right; left] <;> norm_num
    have hpre0 : ϕ ⁻¹' (U ⁻¹' ({1} : Set ℝ)) = {1 / 2} := by
      ext x
      simp only [U, ϕ, mem_preimage, mem_singleton_iff]
      constructor
      · intro hx
        have habs : |2 * x - 1| = 0 := by linarith
        rw [abs_eq_zero] at habs
        linarith
      · rintro rfl
        norm_num
    rw [hpre0, hpre1] at heq
    simp [μ] at heq

/-- If $S$ and $T$ share a common invariant measure $\mu$, then $\mu$ is also invariant for both
compositions $U = T \circ S$ and $Z = S \circ T$. -/
theorem common_invariant_comp {α : Type*} [MeasurableSpace α]
    {S T : α → α} {μ : Measure α}
    (hS : MeasurePreserving S μ μ) (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (T ∘ S) μ μ ∧ MeasurePreserving (S ∘ T) μ μ :=
  ⟨hT.comp hS, hS.comp hT⟩

/-- Measure invariance is preserved under cancelling a nonzero finite scalar multiple $c \in
(0, \infty)$. -/
theorem measurePreserving_of_smul {α : Type*} [MeasurableSpace α]
    {Z : α → α} {μ : Measure α} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hcTop : c ≠ ⊤)
    (hZ : MeasurePreserving Z (c • μ) (c • μ)) :
    MeasurePreserving Z μ μ := by
  refine ⟨hZ.measurable, Measure.ext fun E hE ↦ ?_⟩
  have heq := congr_arg (fun m : Measure α ↦ m E) hZ.map_eq
  rw [Measure.map_apply hZ.measurable hE, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← Measure.map_apply hZ.measurable hE] at heq
  exact (ENNReal.mul_right_inj hc0 hcTop).mp heq

/-- Forward semiconjugacy up to a nonzero finite scalar multiple: if $\phi \circ U = Z \circ \phi$,
$\mu$ is $U$-invariant, and $\phi_* \mu = c \cdot \nu$ with $c \in (0, \infty)$, then $\nu$ is
$Z$-invariant. -/
theorem theorem_4_pushforward_smul {α : Type*} [MeasurableSpace α]
    {U Z ϕ : α → α} {μ ν : Measure α} {c : ℝ≥0∞}
    (hZ : Measurable Z) (hϕ : Measurable ϕ)
    (hcomm : ϕ ∘ U = Z ∘ ϕ) (hU : MeasurePreserving U μ μ)
    (hc0 : c ≠ 0) (hcTop : c ≠ ⊤) (hmap : Measure.map ϕ μ = c • ν) :
    MeasurePreserving Z ν ν := by
  refine measurePreserving_of_smul hc0 hcTop ?_
  rw [← hmap]
  exact theorem_4_pushforward hZ hϕ hcomm hU

private lemma lintegral_inter_Icc_eq_Ioo (E : Set ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in E ∩ Icc (0 : ℝ) 1, f x = ∫⁻ x in E ∩ Ioo 0 1, f x := by
  have hae : (E ∩ Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] E ∩ Ioo 0 1 :=
    Filter.eventuallyEqSet_iff.mpr
      ((Filter.eventuallyEqSet_iff.mp Ioo_ae_eq_Icc.symm).mono fun _ hx ↦ and_congr_right' hx)
  rw [Measure.restrict_congr_set hae]

private lemma lintegral_inter_Ioo_split {E : Set ℝ} (hE : MeasurableSet E)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in E ∩ Ioo a c, f x =
      (∫⁻ x in E ∩ Ioo a b, f x) + ∫⁻ x in E ∩ Ioo b c, f x := by
  have hae : (E ∩ Ioo a c : Set ℝ) =ᵐ[volume] (E ∩ Ioo a b) ∪ (E ∩ Ioo b c) := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) (measure_singleton b)
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_Ioo, mem_singleton_iff] at hy ⊢
    by_contra! hne
    apply hy
    constructor
    · rintro ⟨hyE, ha, hc⟩
      rcases lt_trichotomy y b with hlt | rfl | hgt
      · left; exact ⟨hyE, ha, hlt⟩
      · exact False.elim (hne rfl)
      · right; exact ⟨hyE, hgt, hc⟩
    · rintro (⟨hyE, ha, hb⟩ | ⟨hyE, hb, hc⟩)
      · exact ⟨hyE, ha, lt_trans hb hbc⟩
      · exact ⟨hyE, lt_trans hab hb, hc⟩
  have hdisj : Disjoint (E ∩ Ioo a b) (E ∩ Ioo b c) :=
    Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1)
  rw [Measure.restrict_congr_set hae, lintegral_union (hE.inter measurableSet_Ioo) hdisj]

private lemma lintegral_twoBranch_piece (ϕ : ℝ → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    {a b : ℝ} {E : Set ℝ} {h : ℝ → ℝ} (hE : MeasurableSet E)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hhnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hmap : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M x ∈ Ioo a b ∧ ϕ (mobiusEval M x) = x)
    (hsurj : ∀ y ∈ Ioo a b, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M x = y)
    (hden : ∀ x ∈ Ioo (0 : ℝ) 1, M 0 0 + M 0 1 * x ≠ 0) :
    ∫⁻ y in (ϕ ⁻¹' E) ∩ Ioo a b, ENNReal.ofReal (h y) =
      ∫⁻ x in E ∩ Ioo 0 1, ENNReal.ofReal (h (mobiusEval M x) * mobiusJacobian M x) := by
  have hinj : InjOn (mobiusEval M) (E ∩ Ioo 0 1) := by
    intro x hx y hy hxy
    rw [← (hmap x hx.2).2, ← (hmap y hy.2).2, hxy]
  have himg : mobiusEval M '' (E ∩ Ioo 0 1) = (ϕ ⁻¹' E) ∩ Ioo a b := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨x, ⟨hxE, hx01⟩, rfl⟩
      exact ⟨(hmap x hx01).2.symm ▸ hxE, (hmap x hx01).1⟩
    · rintro ⟨hyϕE, hyab⟩
      obtain ⟨x, hx01, rfl⟩ := hsurj y hyab
      exact ⟨x, ⟨(hmap x hx01).2 ▸ hyϕE, hx01⟩, rfl⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul (hE.inter measurableSet_Ioo)
    (fun x hx ↦ (hasDerivAt_mobiusEval M x (hden x hx.2)).hasDerivWithinAt) hinj]
  refine setLIntegral_congr_fun (hE.inter measurableSet_Ioo) fun x hx ↦ ?_
  have hV01 : mobiusEval M x ∈ Icc (0 : ℝ) 1 := by
    have hVab := (hmap x hx.2).1
    exact ⟨by linarith [hVab.1, ha0], by linarith [hVab.2, hb1]⟩
  have hden_sq : 0 ≤ (M 0 0 + M 0 1 * x) ^ 2 := sq_nonneg _
  have hderiv_abs : |M.det / (M 0 0 + M 0 1 * x) ^ 2| = mobiusJacobian M x := by
    rw [mobiusJacobian_def, abs_div, abs_of_nonneg hden_sq]
  rw [hderiv_abs, ENNReal.ofReal_mul (hhnonneg _ hV01), mul_comm]

/-- Pushforward density formula for a two-branch piecewise Möbius map $\phi : \mathbb{R} \to
\mathbb{R}$ on $[0, 1]$ with inverse branches $\zeta_0, \zeta_1$ partitioning $(0, 1)$ at
$0 < p < 1$: pushing forward $\mu = (\mathrm{volume.restrict}\ [0, 1])\mathrm{.withDensity}\
(\mathrm{ENNReal.ofReal} \circ h)$ via $\phi$ yields
$(\mathrm{volume.restrict}\ [0, 1])\mathrm{.withDensity}\ (\mathrm{ENNReal.ofReal} \circ g)$
where $g(x) = h(\zeta_0(x)) \omega_{\zeta_0}(x) + h(\zeta_1(x)) \omega_{\zeta_1}(x)$. -/
theorem withDensity_map_twoBranch
    (ϕ : ℝ → ℝ) (M₀ M₁ : Matrix (Fin 2) (Fin 2) ℝ) {p : ℝ} (h : ℝ → ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hϕmeas : Measurable ϕ) (hhmeas : Measurable h) (hhnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hbranch₀ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₀ x ∈ Ioo 0 p ∧ ϕ (mobiusEval M₀ x) = x)
    (hbranch₁ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x ∈ Ioo p 1 ∧ ϕ (mobiusEval M₁ x) = x)
    (hsurj₀ : ∀ y ∈ Ioo 0 p, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₀ x = y)
    (hsurj₁ : ∀ y ∈ Ioo p 1, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x = y)
    (hden₀ : ∀ x ∈ Ioo (0 : ℝ) 1, M₀ 0 0 + M₀ 0 1 * x ≠ 0)
    (hden₁ : ∀ x ∈ Ioo (0 : ℝ) 1, M₁ 0 0 + M₁ 0 1 * x ≠ 0) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h x))
    let g : ℝ → ℝ := fun x ↦
      h (mobiusEval M₀ x) * mobiusJacobian M₀ x + h (mobiusEval M₁ x) * mobiusJacobian M₁ x
    Measure.map ϕ μ =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  intro μ g
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hϕmeas hE]
  simp only [μ, withDensity_apply _ (hϕmeas hE), withDensity_apply _ hE,
    Measure.restrict_restrict (hϕmeas hE), Measure.restrict_restrict hE]
  rw [lintegral_inter_Icc_eq_Ioo (ϕ ⁻¹' E), lintegral_inter_Icc_eq_Ioo E,
    lintegral_inter_Ioo_split (hϕmeas hE) hp0 hp1,
    lintegral_twoBranch_piece ϕ M₀ hE le_rfl (by linarith) hhnonneg hbranch₀ hsurj₀ hden₀,
    lintegral_twoBranch_piece ϕ M₁ hE (by linarith) le_rfl hhnonneg hbranch₁ hsurj₁ hden₁]
  have hmeas_term :
      Measurable fun x ↦ ENNReal.ofReal (h (mobiusEval M₀ x) * mobiusJacobian M₀ x) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact hhmeas.comp ((measurable_const.add (measurable_const.mul measurable_id)).div
        (measurable_const.add (measurable_const.mul measurable_id)))
    · exact measurable_const.div
        ((measurable_const.add (measurable_const.mul measurable_id)).pow_const 2)
  rw [← lintegral_add_left hmeas_term]
  refine setLIntegral_congr_fun (hE.inter measurableSet_Ioo) fun x hx ↦ ?_
  have h0_nn : 0 ≤ h (mobiusEval M₀ x) * mobiusJacobian M₀ x :=
    mul_nonneg
      (hhnonneg _ ⟨by linarith [(hbranch₀ x hx.2).1.1], by linarith [(hbranch₀ x hx.2).1.2]⟩)
      (mobiusJacobian_nonneg M₀ x)
  have h1_nn : 0 ≤ h (mobiusEval M₁ x) * mobiusJacobian M₁ x :=
    mul_nonneg
      (hhnonneg _ ⟨by linarith [(hbranch₁ x hx.2).1.1], by linarith [(hbranch₁ x hx.2).1.2]⟩)
      (mobiusJacobian_nonneg M₁ x)
  rw [← ENNReal.ofReal_add h0_nn h1_nn]

/-- Combining Theorem 4 (`theorem_4_comp_swap`) with `withDensity_map_twoBranch`: if $S$ has
two Möbius inverse branches $M_0, M_1$ partitioning $(0, 1)$ at $0 < p < 1$, and $\mu_h$ is
$(T \circ S)$-invariant on $[0, 1]$, then the pushforward measure $\mu_g$ with density
$g(x) = h(V_{M_0}(x))\omega_{M_0}(x) + h(V_{M_1}(x))\omega_{M_1}(x)$ is $(S \circ T)$-invariant.
-/
theorem measurePreserving_comp_swap_twoBranch
    (S T : ℝ → ℝ) (M₀ M₁ : Matrix (Fin 2) (Fin 2) ℝ) {p : ℝ} (h : ℝ → ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hSmeas : Measurable S) (hTmeas : Measurable T)
    (hhmeas : Measurable h) (hhnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hbranch₀ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₀ x ∈ Ioo 0 p ∧ S (mobiusEval M₀ x) = x)
    (hbranch₁ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x ∈ Ioo p 1 ∧ S (mobiusEval M₁ x) = x)
    (hsurj₀ : ∀ y ∈ Ioo 0 p, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₀ x = y)
    (hsurj₁ : ∀ y ∈ Ioo p 1, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x = y)
    (hden₀ : ∀ x ∈ Ioo (0 : ℝ) 1, M₀ 0 0 + M₀ 0 1 * x ≠ 0)
    (hden₁ : ∀ x ∈ Ioo (0 : ℝ) 1, M₁ 0 0 + M₁ 0 1 * x ≠ 0)
    (hTS : MeasurePreserving (T ∘ S)
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h x)))
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h x)))) :
    let g : ℝ → ℝ := fun x ↦
      h (mobiusEval M₀ x) * mobiusJacobian M₀ x + h (mobiusEval M₁ x) * mobiusJacobian M₁ x
    let ν := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (g x))
    MeasurePreserving (S ∘ T) ν ν := by
  intro g ν
  have hpush := (theorem_4_comp_swap hSmeas hTmeas).1 hTS
  have hmap := withDensity_map_twoBranch S M₀ M₁ h hp0 hp1 hSmeas hhmeas hhnonneg
    hbranch₀ hbranch₁ hsurj₀ hsurj₁ hden₀ hden₁
  simpa only [hmap] using hpush

end Theorem4

section SingularDualRemark

/-- **Remark after Example 5 (part 1)**: If $\kappa \neq 0$ is a fixed point of a fractional
linear branch $V_M$ ($V_M(\kappa) = \kappa$), then $\xi = -1/\kappa$ is a fixed point of the
adjoint branch $V_{M^T}$ ($V_{M^T}(\xi) = \xi$). -/
theorem remark_common_fixed_point_adjoint {M : Matrix (Fin 2) (Fin 2) ℝ} {κ : ℝ}
    (hκ0 : κ ≠ 0) (hden : M 0 0 + M 0 1 * κ ≠ 0)
    (hden_adj : M 0 0 + M 1 0 * (-1 / κ) ≠ 0)
    (hfix : mobiusEval M κ = κ) :
    mobiusEval Mᵀ (-1 / κ) = -1 / κ := by
  simp only [mobiusEval_def, Matrix.transpose_apply] at hfix ⊢
  rw [div_eq_iff hden] at hfix
  rw [div_eq_iff hden_adj]
  field_simp at hfix ⊢
  linear_combination -hfix

/-- Family version of `remark_common_fixed_point_adjoint`: if all branches $V_{M_i}$ share a
common nonzero fixed point $\kappa$, then $\xi = -1/\kappa$ is a common fixed point of all
adjoint branches $V_{M_i^T}$. -/
theorem remark_common_fixed_point_adjoint_family {ι : Type*}
    (M : ι → Matrix (Fin 2) (Fin 2) ℝ) {κ : ℝ} (hκ0 : κ ≠ 0)
    (hden : ∀ i, M i 0 0 + M i 0 1 * κ ≠ 0)
    (hden_adj : ∀ i, M i 0 0 + M i 1 0 * (-1 / κ) ≠ 0)
    (hfix : ∀ i, mobiusEval (M i) κ = κ) :
    ∀ i, mobiusEval (M i)ᵀ (-1 / κ) = -1 / κ :=
  fun i ↦ remark_common_fixed_point_adjoint hκ0 (hden i) (hden_adj i) (hfix i)

/-- The singular dual density `singularDualDensity ξ x` equals the diagonal normalized dual
density `normDualDensity ξ ξ x`. -/
lemma singularDualDensity_eq_normDualDensity (ξ x : ℝ) :
    singularDualDensity ξ x = normDualDensity ξ ξ x := by
  rw [singularDualDensity_def, normDualDensity_def, sq]

/-- Measurability of `singularDualDensity ζ`. -/
lemma measurable_singularDualDensity (ζ : ℝ) : Measurable (singularDualDensity ζ) := by
  have heq : singularDualDensity ζ = fun x ↦ 1 / (1 + ζ * x) ^ 2 :=
    funext (singularDualDensity_def ζ)
  rw [heq]
  exact measurable_const.div
    ((measurable_const.add (measurable_const.mul measurable_id)).pow_const 2)

/-- For $\xi > -1$, the singular dual measure on $[0, 1]$ with density
`singularDualDensity ξ` is strictly positive and finite. -/
theorem singularDualMeasure_pos_and_finite {ξ : ℝ} (hξ : -1 < ξ) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity ξ x))
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ := by
  intro μ
  have hnorm : (fun x ↦ ENNReal.ofReal (singularDualDensity ξ x)) =
      fun x ↦ ENNReal.ofReal (normDualDensity ξ ξ x) := by
    ext x; rw [singularDualDensity_eq_normDualDensity]
  simpa only [μ, hnorm] using normDualMeasure_pos_and_finite hξ hξ

/-- **Remark after Example 5 (part 2)**: If $U$ has singular dual density
$h(x) = 1 / (1 + \xi x)^2$ and a two-branch map $S$ has inverse branches $M_0, M_1$ whose
adjoints map $\xi$ to $\eta = V_{M_0^T}(\xi) = V_{M_1^T}(\xi)$, then the pushed-forward
density $g(x) = h(V_{M_0}(x))\omega_{M_0}(x) + h(V_{M_1}(x))\omega_{M_1}(x)$ is a scalar
multiple of the singular dual density $1 / (1 + \eta x)^2$. -/
theorem remark_singularDual_pushforward (M₀ M₁ : Matrix (Fin 2) (Fin 2) ℝ) {ξ η x : ℝ}
    (hη₀ : mobiusEval M₀ᵀ ξ = η) (hη₁ : mobiusEval M₁ᵀ ξ = η)
    (hdM₀ : M₀ 0 0 + M₀ 0 1 * x ≠ 0) (hdM₁ : M₁ 0 0 + M₁ 0 1 * x ≠ 0)
    (hdξ₀ : M₀ 0 0 + M₀ 1 0 * ξ ≠ 0) (hdξ₁ : M₁ 0 0 + M₁ 1 0 * ξ ≠ 0) :
    singularDualDensity ξ (mobiusEval M₀ x) * mobiusJacobian M₀ x +
      singularDualDensity ξ (mobiusEval M₁ x) * mobiusJacobian M₁ x =
      (|M₀.det| / (M₀ 0 0 + M₀ 1 0 * ξ) ^ 2 + |M₁.det| / (M₁ 0 0 + M₁ 1 0 * ξ) ^ 2) *
        singularDualDensity η x := by
  rw [singularDualDensity_comp_mobiusEval M₀ hη₀ hdM₀ hdξ₀,
    singularDualDensity_comp_mobiusEval M₁ hη₁ hdM₁ hdξ₁, ← add_mul]

/-- Measure-level pushforward of a singular dual measure under a two-branch map $\phi$: if the
adjoints $M_0^T, M_1^T$ both map $\xi$ to $\eta$, then $\phi_* \mu_\xi = c \cdot \mu_\eta$ on
$[0, 1]$ with scalar factor
$c = \lvert \det M_0 \rvert / (a_0 + c_0 \xi)^2 + \lvert \det M_1 \rvert / (a_1 + c_1 \xi)^2$.
-/
theorem remark_singularDual_pushforward_measure
    (ϕ : ℝ → ℝ) (M₀ M₁ : Matrix (Fin 2) (Fin 2) ℝ) {p ξ η : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hϕmeas : Measurable ϕ)
    (hbranch₀ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₀ x ∈ Ioo 0 p ∧ ϕ (mobiusEval M₀ x) = x)
    (hbranch₁ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x ∈ Ioo p 1 ∧ ϕ (mobiusEval M₁ x) = x)
    (hsurj₀ : ∀ y ∈ Ioo 0 p, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₀ x = y)
    (hsurj₁ : ∀ y ∈ Ioo p 1, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x = y)
    (hden₀ : ∀ x ∈ Ioo (0 : ℝ) 1, M₀ 0 0 + M₀ 0 1 * x ≠ 0)
    (hden₁ : ∀ x ∈ Ioo (0 : ℝ) 1, M₁ 0 0 + M₁ 0 1 * x ≠ 0)
    (hη₀ : mobiusEval M₀ᵀ ξ = η) (hη₁ : mobiusEval M₁ᵀ ξ = η)
    (hdξ₀ : M₀ 0 0 + M₀ 1 0 * ξ ≠ 0) (hdξ₁ : M₁ 0 0 + M₁ 1 0 * ξ ≠ 0) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity ξ x))
    let ν := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity η x))
    let c : ℝ :=
      |M₀.det| / (M₀ 0 0 + M₀ 1 0 * ξ) ^ 2 + |M₁.det| / (M₁ 0 0 + M₁ 1 0 * ξ) ^ 2
    Measure.map ϕ μ = ENNReal.ofReal c • ν := by
  intro μ ν c
  have hnn_sd (ζ x : ℝ) : 0 ≤ singularDualDensity ζ x := by
    rw [singularDualDensity_def]
    exact div_nonneg zero_le_one (sq_nonneg _)
  have hc_nn : 0 ≤ c :=
    add_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))
      (div_nonneg (abs_nonneg _) (sq_nonneg _))
  have hwd := withDensity_map_twoBranch ϕ M₀ M₁ (singularDualDensity ξ) hp0 hp1 hϕmeas
    (measurable_singularDualDensity ξ) (fun x _ ↦ hnn_sd ξ x)
    hbranch₀ hbranch₁ hsurj₀ hsurj₁ hden₀ hden₁
  rw [hwd]
  refine Measure.ext fun E hE ↦ ?_
  simp only [ν, withDensity_apply _ hE, smul_apply, smul_eq_mul, Measure.restrict_restrict hE]
  rw [lintegral_inter_Icc_eq_Ioo E, lintegral_inter_Icc_eq_Ioo E,
    ← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (hE.inter measurableSet_Ioo) fun x hx ↦ ?_
  rw [remark_singularDual_pushforward M₀ M₁ hη₀ hη₁ (hden₀ x hx.2) (hden₁ x hx.2) hdξ₀ hdξ₁,
    ENNReal.ofReal_mul hc_nn]

/-- If $U = T \circ S$ preserves the singular dual measure $\mu_\xi$ and $S$ pushes $\xi$ to
$\eta$ via its two adjoint branches with nonzero determinant on at least one branch, then
$Z = S \circ T$ preserves the singular dual measure $\mu_\eta$. -/
theorem remark_singularDual_comp_swap
    (S T : ℝ → ℝ) (M₀ M₁ : Matrix (Fin 2) (Fin 2) ℝ) {p ξ η : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hSmeas : Measurable S) (hTmeas : Measurable T)
    (hbranch₀ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₀ x ∈ Ioo 0 p ∧ S (mobiusEval M₀ x) = x)
    (hbranch₁ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x ∈ Ioo p 1 ∧ S (mobiusEval M₁ x) = x)
    (hsurj₀ : ∀ y ∈ Ioo 0 p, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₀ x = y)
    (hsurj₁ : ∀ y ∈ Ioo p 1, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x = y)
    (hden₀ : ∀ x ∈ Ioo (0 : ℝ) 1, M₀ 0 0 + M₀ 0 1 * x ≠ 0)
    (hden₁ : ∀ x ∈ Ioo (0 : ℝ) 1, M₁ 0 0 + M₁ 0 1 * x ≠ 0)
    (hη₀ : mobiusEval M₀ᵀ ξ = η) (hη₁ : mobiusEval M₁ᵀ ξ = η)
    (hdξ₀ : M₀ 0 0 + M₀ 1 0 * ξ ≠ 0) (hdξ₁ : M₁ 0 0 + M₁ 1 0 * ξ ≠ 0)
    (hdet : M₀.det ≠ 0 ∨ M₁.det ≠ 0)
    (hTS : MeasurePreserving (T ∘ S)
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (singularDualDensity ξ x)))
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (singularDualDensity ξ x)))) :
    let ν := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity η x))
    MeasurePreserving (S ∘ T) ν ν := by
  intro ν
  set c : ℝ :=
    |M₀.det| / (M₀ 0 0 + M₀ 1 0 * ξ) ^ 2 + |M₁.det| / (M₁ 0 0 + M₁ 1 0 * ξ) ^ 2
  have hc_pos : 0 < c := by
    have h0 : 0 ≤ |M₀.det| / (M₀ 0 0 + M₀ 1 0 * ξ) ^ 2 :=
      div_nonneg (abs_nonneg _) (sq_nonneg _)
    have h1 : 0 ≤ |M₁.det| / (M₁ 0 0 + M₁ 1 0 * ξ) ^ 2 :=
      div_nonneg (abs_nonneg _) (sq_nonneg _)
    rcases hdet with hm₀ | hm₁
    · exact add_pos_of_pos_of_nonneg
        (div_pos (abs_pos.mpr hm₀) (sq_pos_of_ne_zero hdξ₀)) h1
    · exact add_pos_of_nonneg_of_pos h0
        (div_pos (abs_pos.mpr hm₁) (sq_pos_of_ne_zero hdξ₁))
  have hmap := remark_singularDual_pushforward_measure S M₀ M₁ hp0 hp1 hSmeas
    hbranch₀ hbranch₁ hsurj₀ hsurj₁ hden₀ hden₁ hη₀ hη₁ hdξ₀ hdξ₁
  exact theorem_4_pushforward_smul (hSmeas.comp hTmeas) hSmeas rfl hTS
    (ne_of_gt (ENNReal.ofReal_pos.mpr hc_pos)) ENNReal.ofReal_ne_top hmap

end SingularDualRemark

section SingularDualCounterexample

private noncomputable def exS (x : ℝ) : ℝ :=
  if x < 2 / 5 then 3 * x / (2 - 2 * x) else (5 * x - 2) / (6 - 3 * x)

private noncomputable def exT (x : ℝ) : ℝ :=
  if x < 1 / 2 then 2 * x else (8 * x - 4) / (5 - x)

private def exM₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 2

private def exM₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 5 | 0, 1 => 3 | 1, 0 => 2 | 1, 1 => 6

private def exN₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1

private def exN₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 8 | 0, 1 => 1 | 1, 0 => 4 | 1, 1 => 5

private def exA₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 6 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 2

private def exA₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 32 | 0, 1 => 13 | 1, 0 => 8 | 1, 1 => 10

private def exA₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 10 | 0, 1 => 3 | 1, 0 => 4 | 1, 1 => 6

private def exA₃ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 52 | 0, 1 => 20 | 1, 0 => 40 | 1, 1 => 32

private lemma exM₀_mul_exN₀ : exM₀ * exN₀ = exA₀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exM₀, exN₀, exA₀, Matrix.mul_apply, Fin.sum_univ_two]

private lemma exM₀_mul_exN₁ : exM₀ * exN₁ = exA₁ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exM₀, exN₁, exA₁, Matrix.mul_apply, Fin.sum_univ_two]

private lemma exM₁_mul_exN₀ : exM₁ * exN₀ = exA₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exM₁, exN₀, exA₂, Matrix.mul_apply, Fin.sum_univ_two]

private lemma exM₁_mul_exN₁ : exM₁ * exN₁ = exA₃ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exM₁, exN₁, exA₃, Matrix.mul_apply, Fin.sum_univ_two]

private lemma measurable_exS : Measurable exS := by
  unfold exS
  exact Measurable.ite measurableSet_Iio
    ((measurable_const.mul measurable_id).div
      (measurable_const.sub (measurable_const.mul measurable_id)))
    (((measurable_const.mul measurable_id).sub measurable_const).div
      (measurable_const.sub (measurable_const.mul measurable_id)))

private lemma measurable_exT : Measurable exT := by
  unfold exT
  exact Measurable.ite measurableSet_Iio
    (measurable_const.mul measurable_id)
    (((measurable_const.mul measurable_id).sub measurable_const).div
      (measurable_const.sub measurable_id))

private lemma exM₀_eval (x : ℝ) : mobiusEval exM₀ x = 2 * x / (3 + 2 * x) := by
  simp only [mobiusEval_def, exM₀, Matrix.of_apply]; ring

private lemma exM₁_eval (x : ℝ) : mobiusEval exM₁ x = (2 + 6 * x) / (5 + 3 * x) := by
  simp only [mobiusEval_def, exM₁, Matrix.of_apply]

private lemma exN₀_eval (x : ℝ) : mobiusEval exN₀ x = x / 2 := by
  simp only [mobiusEval_def, exN₀, Matrix.of_apply]; ring

private lemma exN₁_eval (x : ℝ) : mobiusEval exN₁ x = (4 + 5 * x) / (8 + x) := by
  simp only [mobiusEval_def, exN₁, Matrix.of_apply]; ring

private lemma exM₀_branch :
    ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval exM₀ x ∈ Ioo 0 (2 / 5) ∧ exS (mobiusEval exM₀ x) = x := by
  intro x hx; rw [exM₀_eval]
  have hd : 0 < 3 + 2 * x := by linarith [hx.1]
  have hy1 : 2 * x / (3 + 2 * x) < 2 / 5 :=
    (div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 5)).mpr (by linarith [hx.2])
  refine ⟨⟨div_pos (by linarith [hx.1]) hd, hy1⟩, ?_⟩
  rw [exS, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy1)), div_eq_iff (by linarith)]
  have hd' : 3 + 2 * x ≠ 0 := ne_of_gt hd
  field_simp; ring

private lemma exM₁_branch :
    ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval exM₁ x ∈ Ioo (2 / 5) 1 ∧ exS (mobiusEval exM₁ x) = x := by
  intro x hx; rw [exM₁_eval]
  have hd : 0 < 5 + 3 * x := by linarith [hx.1]
  have hy0 : 2 / 5 < (2 + 6 * x) / (5 + 3 * x) :=
    (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) hd).mpr (by linarith [hx.1])
  have hy1 : (2 + 6 * x) / (5 + 3 * x) < 1 := (div_lt_one hd).mpr (by linarith [hx.2])
  refine ⟨⟨hy0, hy1⟩, ?_⟩
  rw [exS, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_gt hy0 h))]
  have h1 : 5 * ((2 + 6 * x) / (5 + 3 * x)) - 2 = 24 * x / (5 + 3 * x) := by
    rw [eq_div_iff (ne_of_gt hd), sub_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hd)]; ring
  have h2 : 6 - 3 * ((2 + 6 * x) / (5 + 3 * x)) = 24 / (5 + 3 * x) := by
    rw [eq_div_iff (ne_of_gt hd), sub_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hd)]; ring
  rw [h1, h2, div_div_div_cancel_right₀ (ne_of_gt hd)]; ring

private lemma exM₀_surj :
    ∀ y ∈ Ioo (0 : ℝ) (2 / 5), ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval exM₀ x = y := by
  intro y hy
  have hd : 0 < 2 - 2 * y := by linarith [hy.2]
  have hx0 : 0 < 3 * y / (2 - 2 * y) := div_pos (by linarith [hy.1]) hd
  refine ⟨3 * y / (2 - 2 * y), ⟨hx0, (div_lt_one hd).mpr (by linarith [hy.2])⟩, ?_⟩
  rw [exM₀_eval]
  have h1 : 2 * (3 * y / (2 - 2 * y)) = 6 * y / (2 - 2 * y) := by ring
  have h2 : 3 + 2 * (3 * y / (2 - 2 * y)) = 6 / (2 - 2 * y) := by
    rw [eq_div_iff (ne_of_gt hd), add_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hd)]; ring
  rw [h2, h1, div_div_div_cancel_right₀ (ne_of_gt hd)]; ring

private lemma exM₁_surj :
    ∀ y ∈ Ioo (2 / 5 : ℝ) 1, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval exM₁ x = y := by
  intro y hy
  have hd : 0 < 6 - 3 * y := by linarith [hy.2]
  have hx0 : 0 < (5 * y - 2) / (6 - 3 * y) := div_pos (by linarith [hy.1]) hd
  refine ⟨(5 * y - 2) / (6 - 3 * y), ⟨hx0, (div_lt_one hd).mpr (by linarith [hy.2])⟩, ?_⟩
  rw [exM₁_eval]
  have h1 : 2 + 6 * ((5 * y - 2) / (6 - 3 * y)) = 24 * y / (6 - 3 * y) := by
    rw [eq_div_iff (ne_of_gt hd), add_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hd)]; ring
  have h2 : 5 + 3 * ((5 * y - 2) / (6 - 3 * y)) = 24 / (6 - 3 * y) := by
    rw [eq_div_iff (ne_of_gt hd), add_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hd)]; ring
  rw [h1, h2, div_div_div_cancel_right₀ (ne_of_gt hd)]; ring

private lemma exN₀_branch :
    ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval exN₀ x ∈ Ioo 0 (1 / 2) ∧ exT (mobiusEval exN₀ x) = x := by
  intro x hx; rw [exN₀_eval]
  have hy1 : x / 2 < 1 / 2 := by linarith [hx.2]
  exact ⟨⟨by linarith [hx.1], hy1⟩, by
    rw [exT, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy1))]; ring⟩

private lemma exN₁_branch :
    ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval exN₁ x ∈ Ioo (1 / 2) 1 ∧ exT (mobiusEval exN₁ x) = x := by
  intro x hx; rw [exN₁_eval]
  have hd : 0 < 8 + x := by linarith [hx.1]
  have hy0 : 1 / 2 < (4 + 5 * x) / (8 + x) :=
    (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd).mpr (by linarith [hx.1])
  have hy1 : (4 + 5 * x) / (8 + x) < 1 := (div_lt_one hd).mpr (by linarith [hx.2])
  refine ⟨⟨hy0, hy1⟩, ?_⟩
  rw [exT, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_gt hy0 h)), div_eq_iff (by linarith)]
  have hd' : 8 + x ≠ 0 := ne_of_gt hd
  field_simp; ring

private lemma exN₀_surj :
    ∀ y ∈ Ioo (0 : ℝ) (1 / 2), ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval exN₀ x = y := by
  intro y hy
  exact ⟨2 * y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by rw [exN₀_eval]; ring⟩

private lemma exN₁_surj :
    ∀ y ∈ Ioo (1 / 2 : ℝ) 1, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval exN₁ x = y := by
  intro y hy
  have hd : 0 < 5 - y := by linarith [hy.2]
  have hx0 : 0 < (8 * y - 4) / (5 - y) := div_pos (by linarith [hy.1]) hd
  refine ⟨(8 * y - 4) / (5 - y), ⟨hx0, (div_lt_one hd).mpr (by linarith [hy.2])⟩, ?_⟩
  rw [exN₁_eval, div_eq_iff (by linarith)]
  have hd' : 5 - y ≠ 0 := ne_of_gt hd
  field_simp; ring

private lemma exS_image_Icc : exS '' Icc 0 1 = Icc 0 1 := by
  ext y; simp only [mem_image, mem_Icc]; constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; rw [exS]; split_ifs with hlt
    · have hd : 0 < 2 - 2 * x := by linarith
      exact ⟨div_nonneg (by linarith) (le_of_lt hd), (div_le_one hd).mpr (by linarith)⟩
    · have hd : 0 < 6 - 3 * x := by linarith
      exact ⟨div_nonneg (by linarith) (le_of_lt hd), (div_le_one hd).mpr (by linarith)⟩
  · rintro ⟨hy0, hy1⟩
    have hd : 0 < 5 + 3 * y := by linarith
    have hle1 : (2 + 6 * y) / (5 + 3 * y) ≤ 1 := (div_le_one hd).mpr (by linarith)
    refine ⟨(2 + 6 * y) / (5 + 3 * y), ⟨div_nonneg (by linarith) (le_of_lt hd), hle1⟩, ?_⟩
    have hge : 2 / 5 ≤ (2 + 6 * y) / (5 + 3 * y) :=
      (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hd).mpr (by linarith)
    rw [exS, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_ge hge h)),
      div_eq_iff (by linarith)]
    have hd' : 5 + 3 * y ≠ 0 := ne_of_gt hd
    field_simp; ring

private lemma exT_image_Icc : exT '' Icc 0 1 = Icc 0 1 := by
  ext y; simp only [mem_image, mem_Icc]; constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; rw [exT]; split_ifs with hlt
    · exact ⟨by linarith, by linarith⟩
    · have hd : 0 < 5 - x := by linarith
      exact ⟨div_nonneg (by linarith) (le_of_lt hd), (div_le_one hd).mpr (by linarith)⟩
  · rintro ⟨hy0, hy1⟩
    have hd : 0 < 8 + y := by linarith
    have hle1 : (4 + 5 * y) / (8 + y) ≤ 1 := (div_le_one hd).mpr (by linarith)
    refine ⟨(4 + 5 * y) / (8 + y), ⟨div_nonneg (by linarith) (le_of_lt hd), hle1⟩, ?_⟩
    have hge : 1 / 2 ≤ (4 + 5 * y) / (8 + y) :=
      (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd).mpr (by linarith)
    rw [exT, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_ge hge h)),
      div_eq_iff (by linarith)]
    have hd' : 8 + y ≠ 0 := ne_of_gt hd
    field_simp; ring

private lemma comp_branch_of_strictMono
    {S T : ℝ → ℝ} {M N : Matrix (Fin 2) (Fin 2) ℝ} {p q a b c d : ℝ}
    (hMmono : StrictMonoOn (mobiusEval M) (Icc 0 1))
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hMa : mobiusEval M a = c) (hMb : mobiusEval M b = d)
    (hMbranch : ∀ z ∈ Ioo (0 : ℝ) 1, mobiusEval M z ∈ Ioo p q ∧ S (mobiusEval M z) = z)
    (hMsurj : ∀ y ∈ Ioo p q, ∃ z ∈ Ioo (0 : ℝ) 1, mobiusEval M z = y)
    (hMden : ∀ z ∈ Ioo (0 : ℝ) 1, M 0 0 + M 0 1 * z ≠ 0)
    (hNbranch : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval N x ∈ Ioo a b ∧ T (mobiusEval N x) = x)
    (hNsurj : ∀ z ∈ Ioo a b, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval N x = z)
    (hNden : ∀ x ∈ Ioo (0 : ℝ) 1, N 0 0 + N 0 1 * x ≠ 0)
    (hcd_sub : Ioo c d ⊆ Ioo p q) :
    (∀ x ∈ Ioo (0 : ℝ) 1,
      mobiusEval (M * N) x ∈ Ioo c d ∧ (T ∘ S) (mobiusEval (M * N) x) = x) ∧
    (∀ y ∈ Ioo c d, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (M * N) x = y) := by
  constructor
  · intro x hx
    have hNz := hNbranch x hx
    have hz01 : mobiusEval N x ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt ha.1 hNz.1.1, lt_of_lt_of_le hNz.1.2 hb.2⟩
    rw [mobiusEval_mul M N x (hNden x hx) (hMden _ hz01)]
    refine ⟨⟨?_, ?_⟩, by simp only [Function.comp_apply, (hMbranch _ hz01).2, hNz.2]⟩
    · rw [← hMa]; exact hMmono ha (Ioo_subset_Icc_self hz01) hNz.1.1
    · rw [← hMb]; exact hMmono (Ioo_subset_Icc_self hz01) hb hNz.1.2
  · intro y hy
    obtain ⟨z, hz01, hMz⟩ := hMsurj y (hcd_sub hy)
    have haz : a < z := by
      by_contra hza
      linarith [hMmono.monotoneOn (Ioo_subset_Icc_self hz01) ha (le_of_not_gt hza),
        hMa, hMz, hy.1]
    have hzb : z < b := by
      by_contra hbz
      linarith [hMmono.monotoneOn hb (Ioo_subset_Icc_self hz01) (le_of_not_gt hbz),
        hMb, hMz, hy.2]
    obtain ⟨x, hx01, hNx⟩ := hNsurj z ⟨haz, hzb⟩
    exact ⟨x, hx01, by
      rw [mobiusEval_mul M N x (hNden x hx01) (by rw [hNx]; exact hMden z hz01), hNx, hMz]⟩

private lemma exTS_fixed_and_adjoint :
    (mobiusEval (exM₀ * exN₀) (-2) = -2 ∧ mobiusEval (exM₀ * exN₁) (-2) = -2 ∧
     mobiusEval (exM₁ * exN₀) (-2) = -2 ∧ mobiusEval (exM₁ * exN₁) (-2) = -2) ∧
    (mobiusEval (exM₀ * exN₀)ᵀ (1 / 2) = 1 / 2 ∧ mobiusEval (exM₀ * exN₁)ᵀ (1 / 2) = 1 / 2 ∧
     mobiusEval (exM₁ * exN₀)ᵀ (1 / 2) = 1 / 2 ∧ mobiusEval (exM₁ * exN₁)ᵀ (1 / 2) = 1 / 2) := by
  have hf0 : mobiusEval (exM₀ * exN₀) (-2) = -2 := by
    rw [exM₀_mul_exN₀, mobiusEval_def]; simp only [exA₀, Matrix.of_apply]; norm_num
  have hf1 : mobiusEval (exM₀ * exN₁) (-2) = -2 := by
    rw [exM₀_mul_exN₁, mobiusEval_def]; simp only [exA₁, Matrix.of_apply]; norm_num
  have hf2 : mobiusEval (exM₁ * exN₀) (-2) = -2 := by
    rw [exM₁_mul_exN₀, mobiusEval_def]; simp only [exA₂, Matrix.of_apply]; norm_num
  have hf3 : mobiusEval (exM₁ * exN₁) (-2) = -2 := by
    rw [exM₁_mul_exN₁, mobiusEval_def]; simp only [exA₃, Matrix.of_apply]; norm_num
  have hadj (M : Matrix (Fin 2) (Fin 2) ℝ) (hd : M 0 0 + M 0 1 * (-2) ≠ 0)
      (hda : M 0 0 + M 1 0 * (-1 / (-2)) ≠ 0) (hf : mobiusEval M (-2) = -2) :
      mobiusEval Mᵀ (1 / 2) = 1 / 2 := by
    have hκ : (-1 : ℝ) / (-2) = 1 / 2 := by norm_num
    rw [← hκ]
    exact remark_common_fixed_point_adjoint (by norm_num) hd hda hf
  exact ⟨⟨hf0, hf1, hf2, hf3⟩,
    ⟨hadj _ (by rw [exM₀_mul_exN₀]; simp only [exA₀, Matrix.of_apply]; norm_num)
      (by rw [exM₀_mul_exN₀]; simp only [exA₀, Matrix.of_apply]; norm_num) hf0,
     hadj _ (by rw [exM₀_mul_exN₁]; simp only [exA₁, Matrix.of_apply]; norm_num)
      (by rw [exM₀_mul_exN₁]; simp only [exA₁, Matrix.of_apply]; norm_num) hf1,
     hadj _ (by rw [exM₁_mul_exN₀]; simp only [exA₂, Matrix.of_apply]; norm_num)
      (by rw [exM₁_mul_exN₀]; simp only [exA₂, Matrix.of_apply]; norm_num) hf2,
     hadj _ (by rw [exM₁_mul_exN₁]; simp only [exA₃, Matrix.of_apply]; norm_num)
      (by rw [exM₁_mul_exN₁]; simp only [exA₃, Matrix.of_apply]; norm_num) hf3⟩⟩

private lemma exTS_measurePreserving :
    let μξ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity (1 / 2) x))
    MeasurePreserving (exT ∘ exS) μξ μξ := by
  intro μξ
  have hM₀_mono : StrictMonoOn (mobiusEval exM₀) (Icc 0 1) :=
    strictMonoOn_mobiusEval_Icc exM₀
      (by simp only [Matrix.det_fin_two, exM₀, Matrix.of_apply]; norm_num)
      (by simp only [exM₀, Matrix.of_apply]; norm_num)
      (by simp only [exM₀, Matrix.of_apply]; norm_num)
  have hM₁_mono : StrictMonoOn (mobiusEval exM₁) (Icc 0 1) :=
    strictMonoOn_mobiusEval_Icc exM₁
      (by simp only [Matrix.det_fin_two, exM₁, Matrix.of_apply]; norm_num)
      (by simp only [exM₁, Matrix.of_apply]; norm_num)
      (by simp only [exM₁, Matrix.of_apply]; norm_num)
  have hM₀_den : ∀ z ∈ Ioo (0 : ℝ) 1, exM₀ 0 0 + exM₀ 0 1 * z ≠ 0 :=
    fun z hz ↦ by simp only [exM₀, Matrix.of_apply]; linarith [hz.1]
  have hM₁_den : ∀ z ∈ Ioo (0 : ℝ) 1, exM₁ 0 0 + exM₁ 0 1 * z ≠ 0 :=
    fun z hz ↦ by simp only [exM₁, Matrix.of_apply]; linarith [hz.1]
  have hN₀_den : ∀ x ∈ Ioo (0 : ℝ) 1, exN₀ 0 0 + exN₀ 0 1 * x ≠ 0 :=
    fun _ _ ↦ by simp only [exN₀, Matrix.of_apply]; norm_num
  have hN₁_den : ∀ x ∈ Ioo (0 : ℝ) 1, exN₁ 0 0 + exN₁ 0 1 * x ≠ 0 :=
    fun x hx ↦ by simp only [exN₁, Matrix.of_apply]; linarith [hx.1]
  have hb0 := comp_branch_of_strictMono (c := (0 : ℝ)) (d := (1 / 4 : ℝ)) hM₀_mono
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
    (by rw [exM₀_eval]; norm_num) (by rw [exM₀_eval]; norm_num)
    exM₀_branch exM₀_surj hM₀_den exN₀_branch exN₀_surj hN₀_den
    (Ioo_subset_Ioo_right (by norm_num))
  have hb1 := comp_branch_of_strictMono (c := (1 / 4 : ℝ)) (d := (2 / 5 : ℝ)) hM₀_mono
    ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
    (by rw [exM₀_eval]; norm_num) (by rw [exM₀_eval]; norm_num)
    exM₀_branch exM₀_surj hM₀_den exN₁_branch exN₁_surj hN₁_den
    (Ioo_subset_Ioo_left (by norm_num))
  have hb2 := comp_branch_of_strictMono (c := (2 / 5 : ℝ)) (d := (10 / 13 : ℝ)) hM₁_mono
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
    (by rw [exM₁_eval]; norm_num) (by rw [exM₁_eval]; norm_num)
    exM₁_branch exM₁_surj hM₁_den exN₀_branch exN₀_surj hN₀_den
    (Ioo_subset_Ioo_right (by norm_num))
  have hb3 := comp_branch_of_strictMono (c := (10 / 13 : ℝ)) (d := (1 : ℝ)) hM₁_mono
    ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
    (by rw [exM₁_eval]; norm_num) (by rw [exM₁_eval]; norm_num)
    exM₁_branch exM₁_surj hM₁_den exN₁_branch exN₁_surj hN₁_den
    (Ioo_subset_Ioo_left (by norm_num))
  have hadj := exTS_fixed_and_adjoint.2
  have hd0 : ∀ x ∈ Ioo (0 : ℝ) 1, (exM₀ * exN₀) 0 0 + (exM₀ * exN₀) 0 1 * x ≠ 0 :=
    fun x hx ↦ by rw [exM₀_mul_exN₀]; simp only [exA₀, Matrix.of_apply]; linarith [hx.1]
  have hd1 : ∀ x ∈ Ioo (0 : ℝ) 1, (exM₀ * exN₁) 0 0 + (exM₀ * exN₁) 0 1 * x ≠ 0 :=
    fun x hx ↦ by rw [exM₀_mul_exN₁]; simp only [exA₁, Matrix.of_apply]; linarith [hx.1]
  have hd2 : ∀ x ∈ Ioo (0 : ℝ) 1, (exM₁ * exN₀) 0 0 + (exM₁ * exN₀) 0 1 * x ≠ 0 :=
    fun x hx ↦ by rw [exM₁_mul_exN₀]; simp only [exA₂, Matrix.of_apply]; linarith [hx.1]
  have hd3 : ∀ x ∈ Ioo (0 : ℝ) 1, (exM₁ * exN₁) 0 0 + (exM₁ * exN₁) 0 1 * x ≠ 0 :=
    fun x hx ↦ by rw [exM₁_mul_exN₁]; simp only [exA₃, Matrix.of_apply]; linarith [hx.1]
  refine measurePreserving_of_kuzmin_fourBranch (exT ∘ exS)
    (exM₀ * exN₀) (exM₀ * exN₁) (exM₁ * exN₀) (exM₁ * exN₁)
    (p₁ := (1 / 4 : ℝ)) (p₂ := (2 / 5 : ℝ)) (p₃ := (10 / 13 : ℝ))
    (singularDualDensity (1 / 2))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (measurable_exT.comp measurable_exS) (measurable_singularDualDensity (1 / 2))
    (fun x _ ↦ by rw [singularDualDensity_def]; exact div_nonneg zero_le_one (sq_nonneg _))
    hb0.1 hb1.1 hb2.1 hb3.1 hb0.2 hb1.2 hb2.2 hb3.2 hd0 hd1 hd2 hd3 fun x hx ↦ ?_
  rw [singularDualDensity_comp_mobiusEval (exM₀ * exN₀) hadj.1 (hd0 x hx)
      (by rw [exM₀_mul_exN₀]; simp only [exA₀, Matrix.of_apply]; norm_num),
    singularDualDensity_comp_mobiusEval (exM₀ * exN₁) hadj.2.1 (hd1 x hx)
      (by rw [exM₀_mul_exN₁]; simp only [exA₁, Matrix.of_apply]; norm_num),
    singularDualDensity_comp_mobiusEval (exM₁ * exN₀) hadj.2.2.1 (hd2 x hx)
      (by rw [exM₁_mul_exN₀]; simp only [exA₂, Matrix.of_apply]; norm_num),
    singularDualDensity_comp_mobiusEval (exM₁ * exN₁) hadj.2.2.2 (hd3 x hx)
      (by rw [exM₁_mul_exN₁]; simp only [exA₃, Matrix.of_apply]; norm_num),
    ← add_mul, ← add_mul, ← add_mul]
  have hsum :
      |(exM₀ * exN₀).det| / ((exM₀ * exN₀) 0 0 + (exM₀ * exN₀) 1 0 * (1 / 2)) ^ 2 +
        |(exM₀ * exN₁).det| / ((exM₀ * exN₁) 0 0 + (exM₀ * exN₁) 1 0 * (1 / 2)) ^ 2 +
        |(exM₁ * exN₀).det| / ((exM₁ * exN₀) 0 0 + (exM₁ * exN₀) 1 0 * (1 / 2)) ^ 2 +
        |(exM₁ * exN₁).det| / ((exM₁ * exN₁) 0 0 + (exM₁ * exN₁) 1 0 * (1 / 2)) ^ 2 = 1 := by
    rw [exM₀_mul_exN₀, exM₀_mul_exN₁, exM₁_mul_exN₀, exM₁_mul_exN₁]
    simp only [Matrix.det_fin_two, exA₀, exA₁, exA₂, exA₃, Matrix.of_apply]
    norm_num
  rw [hsum, one_mul]

private lemma exS_adjoint_images :
    mobiusEval exM₀ᵀ (1 / 2) = 1 ∧ mobiusEval exM₁ᵀ (1 / 2) = 1 :=
  ⟨by simp only [mobiusEval_def, Matrix.transpose_apply, exM₀, Matrix.of_apply]; norm_num,
   by simp only [mobiusEval_def, Matrix.transpose_apply, exM₁, Matrix.of_apply]; norm_num⟩

private lemma exS_pushforward_measure :
    let μξ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity (1 / 2) x))
    let μη := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity 1 x))
    Measure.map exS μξ = ENNReal.ofReal (4 / 3) • μη := by
  intro μξ μη
  have hmap := remark_singularDual_pushforward_measure exS exM₀ exM₁
    (p := (2 / 5 : ℝ)) (ξ := (1 / 2 : ℝ)) (η := (1 : ℝ))
    (by norm_num) (by norm_num) measurable_exS
    exM₀_branch exM₁_branch exM₀_surj exM₁_surj
    (fun x hx ↦ by simp only [exM₀, Matrix.of_apply]; linarith [hx.1])
    (fun x hx ↦ by simp only [exM₁, Matrix.of_apply]; linarith [hx.1])
    exS_adjoint_images.1 exS_adjoint_images.2
    (by simp only [exM₀, Matrix.of_apply]; norm_num)
    (by simp only [exM₁, Matrix.of_apply]; norm_num)
  have hc :
      |exM₀.det| / (exM₀ 0 0 + exM₀ 1 0 * (1 / 2)) ^ 2 +
        |exM₁.det| / (exM₁ 0 0 + exM₁ 1 0 * (1 / 2)) ^ 2 = 4 / 3 := by
    simp only [Matrix.det_fin_two, exM₀, exM₁, Matrix.of_apply]; norm_num
  simpa only [hc] using hmap

private lemma exST_not_measurePreserving_Sxi :
    let μSξ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity (exS (1 / 2)) x))
    ¬ MeasurePreserving (exS ∘ exT) μSξ μSξ := by
  intro μSξ hmp
  have hS_half : exS (1 / 2) = 1 / 9 := by
    rw [exS, ite_eq_right_iff.mpr (fun h ↦ by linarith)]; norm_num
  let E : Set ℝ := Ioo (0 : ℝ) (1 / 10)
  have hE : MeasurableSet E := measurableSet_Ioo
  have hpre_eq : μSξ ((exS ∘ exT) ⁻¹' E) = μSξ E := hmp.measure_preimage hE.nullMeasurableSet
  have hupper : μSξ E ≤ ENNReal.ofReal (1 / 10) := by
    simp only [μSξ, hS_half, withDensity_apply _ hE, Measure.restrict_restrict hE]
    have hEsub : E ∩ Icc (0 : ℝ) 1 = E :=
      inter_eq_left.mpr fun x hx ↦ ⟨le_of_lt hx.1, by linarith [hx.2]⟩
    rw [hEsub]
    have hle1 : ∀ x ∈ E, ENNReal.ofReal (singularDualDensity (1 / 9) x) ≤ ENNReal.ofReal 1 := by
      intro x hx; refine ENNReal.ofReal_le_ofReal ?_; rw [singularDualDensity_def]
      have h1 : (1 : ℝ) ≤ 1 + 1 / 9 * x := by linarith [hx.1]
      exact (div_le_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith)
    calc ∫⁻ x in E, ENNReal.ofReal (singularDualDensity (1 / 9) x)
        ≤ ∫⁻ _ in E, ENNReal.ofReal 1 := setLIntegral_mono' hE hle1
      _ = ENNReal.ofReal 1 * volume E := setLIntegral_const E _
      _ = ENNReal.ofReal (1 / 10) := by
          rw [Real.volume_Ioo, ENNReal.ofReal_one, one_mul]; norm_num
  let J₁ : Set ℝ := Ioo (1 / 5 : ℝ) (13 / 53)
  let J₂ : Set ℝ := Ioo (1 / 2 : ℝ) (23 / 43)
  let J₃ : Set ℝ := Ioo (5 / 7 : ℝ) (19 / 25)
  have hJ₁_sub : J₁ ⊆ (exS ∘ exT) ⁻¹' E ∩ Icc (0 : ℝ) 1 := by
    intro y hy
    refine ⟨?_, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    simp only [mem_preimage, Function.comp_apply, E, mem_Ioo]
    rw [exT, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by linarith [hy.2]))),
      exS, ite_eq_right_iff.mpr (fun h ↦ by linarith [hy.1])]
    have hd : 0 < 6 - 3 * (2 * y) := by linarith [hy.2]
    exact ⟨div_pos (by linarith [hy.1]) hd,
      (div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 10)).mpr (by linarith [hy.2])⟩
  have hJ₂_sub : J₂ ⊆ (exS ∘ exT) ⁻¹' E ∩ Icc (0 : ℝ) 1 := by
    intro y hy
    refine ⟨?_, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    simp only [mem_preimage, Function.comp_apply, E, mem_Ioo]
    have hdT : 0 < 5 - y := by linarith [hy.2]
    have hTlt : (8 * y - 4) / (5 - y) < 2 / 5 :=
      (div_lt_div_iff₀ hdT (by norm_num : (0 : ℝ) < 5)).mpr (by linarith [hy.2])
    rw [exT, ite_eq_right_iff.mpr (fun h ↦ by linarith [hy.1]),
      exS, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hTlt))]
    have hdR : 0 < 3 - 3 * y := by linarith [hy.2]
    have heq : 3 * ((8 * y - 4) / (5 - y)) / (2 - 2 * ((8 * y - 4) / (5 - y))) =
        (4 * y - 2) / (3 - 3 * y) := by
      rw [div_eq_div_iff (by linarith) (ne_of_gt hdR)]
      have hdT' : 5 - y ≠ 0 := ne_of_gt hdT
      field_simp; ring
    rw [heq]
    exact ⟨div_pos (by linarith [hy.1]) hdR,
      (div_lt_div_iff₀ hdR (by norm_num : (0 : ℝ) < 10)).mpr (by linarith [hy.2])⟩
  have hJ₃_sub : J₃ ⊆ (exS ∘ exT) ⁻¹' E ∩ Icc (0 : ℝ) 1 := by
    intro y hy
    refine ⟨?_, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    simp only [mem_preimage, Function.comp_apply, E, mem_Ioo]
    have hdT : 0 < 5 - y := by linarith [hy.2]
    have hTge : 2 / 5 ≤ (8 * y - 4) / (5 - y) :=
      (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hdT).mpr (by linarith [hy.1])
    have hTlt1 : (8 * y - 4) / (5 - y) < 1 := (div_lt_one hdT).mpr (by linarith [hy.2])
    rw [exT, ite_eq_right_iff.mpr (fun h ↦ by linarith [hy.1]),
      exS, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_ge hTge h))]
    have hdR : 0 < 7 - 5 * y := by linarith [hy.2]
    have heq : (5 * ((8 * y - 4) / (5 - y)) - 2) / (6 - 3 * ((8 * y - 4) / (5 - y))) =
        (7 * y - 5) / (7 - 5 * y) := by
      rw [div_eq_div_iff (by linarith) (ne_of_gt hdR)]
      have hdT' : 5 - y ≠ 0 := ne_of_gt hdT
      field_simp; ring
    rw [heq]
    exact ⟨div_pos (by linarith [hy.1]) hdR,
      (div_lt_div_iff₀ hdR (by norm_num : (0 : ℝ) < 10)).mpr (by linarith [hy.2])⟩
  have hdisj12 : Disjoint J₁ J₂ := disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hdisj12_3 : Disjoint (J₁ ∪ J₂) J₃ := disjoint_left.mpr fun _ h12 h3 ↦ by
    rcases h12 with h1 | h2
    · linarith [h1.2, h3.1]
    · linarith [h2.2, h3.1]
  have hsub_union : J₁ ∪ J₂ ∪ J₃ ⊆ (exS ∘ exT) ⁻¹' E ∩ Icc (0 : ℝ) 1 :=
    union_subset (union_subset hJ₁_sub hJ₂_sub) hJ₃_sub
  have hge_lb : ∀ y ∈ J₁ ∪ J₂ ∪ J₃,
      ENNReal.ofReal (81 / 100) ≤ ENNReal.ofReal (singularDualDensity (1 / 9) y) := by
    intro y hy
    have hy01 : y ∈ Icc (0 : ℝ) 1 := (hsub_union hy).2
    refine ENNReal.ofReal_le_ofReal ?_; rw [singularDualDensity_def]
    have hpos : 0 < (1 + 1 / 9 * y) ^ 2 := sq_pos_of_pos (by linarith [hy01.1])
    have hle : (1 + 1 / 9 * y) ^ 2 ≤ 100 / 81 := by nlinarith [hy01.1, hy01.2]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) hpos]; linarith
  have hmeas_pre : MeasurableSet ((exS ∘ exT) ⁻¹' E) := (measurable_exS.comp measurable_exT) hE
  have hlower : ENNReal.ofReal (1 / 10) < μSξ ((exS ∘ exT) ⁻¹' E) := by
    have hμ_pre : μSξ ((exS ∘ exT) ⁻¹' E) =
        ∫⁻ y in (exS ∘ exT) ⁻¹' E ∩ Icc (0 : ℝ) 1,
          ENNReal.ofReal (singularDualDensity (1 / 9) y) := by
      simp only [μSξ, hS_half, withDensity_apply _ hmeas_pre, Measure.restrict_restrict hmeas_pre]
    rw [hμ_pre]
    have hstep1 :
        ∫⁻ _ in J₁ ∪ J₂ ∪ J₃, ENNReal.ofReal (81 / 100) ≤
          ∫⁻ y in (exS ∘ exT) ⁻¹' E ∩ Icc (0 : ℝ) 1,
            ENNReal.ofReal (singularDualDensity (1 / 9) y) :=
      le_trans (setLIntegral_mono'
        ((measurableSet_Ioo.union measurableSet_Ioo).union measurableSet_Ioo) hge_lb)
        (lintegral_mono_set hsub_union)
    have hstep2 :
        ∫⁻ _ in J₁ ∪ J₂ ∪ J₃, ENNReal.ofReal (81 / 100) =
          ENNReal.ofReal
            (81 / 100 * ((13 / 53 - 1 / 5) + (23 / 43 - 1 / 2) + (19 / 25 - 5 / 7))) := by
      rw [lintegral_union measurableSet_Ioo hdisj12_3, lintegral_union measurableSet_Ioo hdisj12,
        setLIntegral_const, setLIntegral_const, setLIntegral_const,
        Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo, ← mul_add, ← mul_add,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    have hnum :
        ENNReal.ofReal (1 / 10) < ENNReal.ofReal
          (81 / 100 * ((13 / 53 - 1 / 5) + (23 / 43 - 1 / 2) + (19 / 25 - 5 / 7))) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact lt_of_lt_of_le (hstep2 ▸ hnum) hstep1
  rw [hpre_eq] at hlower
  exact not_lt_of_ge hupper hlower

/-- **Non-vacuity witness for `measurePreserving_comp_swap_twoBranch`**: on the concrete
non-degenerate two-branch Möbius pair $(S, T)$ with inverse branches
$M_0 = \bigl(\begin{smallmatrix} 3 & 2 \\ 0 & 2 \end{smallmatrix}\bigr)$,
$M_1 = \bigl(\begin{smallmatrix} 5 & 3 \\ 2 & 6 \end{smallmatrix}\bigr)$ for $S$ (partitioning
$(0, 1)$ at $p = 2/5$) and
$N_0 = \bigl(\begin{smallmatrix} 2 & 0 \\ 0 & 1 \end{smallmatrix}\bigr)$,
$N_1 = \bigl(\begin{smallmatrix} 8 & 1 \\ 4 & 5 \end{smallmatrix}\bigr)$ for $T$ (partitioning
$(0, 1)$ at $1/2$), the composition $T \circ S$ preserves the strictly positive finite measure
$\mu$ with density $h(x) = 1 / (1 + x/2)^2$, and `measurePreserving_comp_swap_twoBranch` yields
the strictly positive finite $(S \circ T)$-invariant pushforward measure $\nu$ with density
$g(x) = h(V_{M_0}(x))\omega_{M_0}(x) + h(V_{M_1}(x))\omega_{M_1}(x) = \frac{4}{3}(1 + x)^{-2}$.
-/
theorem measurePreserving_comp_swap_twoBranch_witness :
    let S : ℝ → ℝ := fun x ↦
      if x < 2 / 5 then 3 * x / (2 - 2 * x) else (5 * x - 2) / (6 - 3 * x)
    let T : ℝ → ℝ := fun x ↦
      if x < 1 / 2 then 2 * x else (8 * x - 4) / (5 - x)
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 2
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 5 | 0, 1 => 3 | 1, 0 => 2 | 1, 1 => 6
    let h : ℝ → ℝ := singularDualDensity (1 / 2)
    let g : ℝ → ℝ := fun x ↦
      h (mobiusEval M₀ x) * mobiusJacobian M₀ x + h (mobiusEval M₁ x) * mobiusJacobian M₁ x
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h x))
    let ν := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (g x))
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
    0 < ν (Icc 0 1) ∧ ν (Icc 0 1) < ⊤ ∧
    MeasurePreserving (T ∘ S) μ μ ∧
    MeasurePreserving (S ∘ T) ν ν := by
  intro S T M₀ M₁ h g μ ν
  have hμ_pf : 0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ :=
    singularDualMeasure_pos_and_finite (by norm_num)
  have hTS : MeasurePreserving (T ∘ S) μ μ := exTS_measurePreserving
  have hden₀ : ∀ x ∈ Ioo (0 : ℝ) 1, M₀ 0 0 + M₀ 0 1 * x ≠ 0 :=
    fun x hx ↦ by simp only [M₀, Matrix.of_apply]; linarith [hx.1]
  have hden₁ : ∀ x ∈ Ioo (0 : ℝ) 1, M₁ 0 0 + M₁ 0 1 * x ≠ 0 :=
    fun x hx ↦ by simp only [M₁, Matrix.of_apply]; linarith [hx.1]
  have hhnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x := fun x _ ↦ by
    simp only [h, singularDualDensity_def]; exact div_nonneg zero_le_one (sq_nonneg _)
  have hST : MeasurePreserving (S ∘ T) ν ν :=
    measurePreserving_comp_swap_twoBranch S T M₀ M₁ h (p := (2 / 5 : ℝ))
      (by norm_num) (by norm_num) measurable_exS measurable_exT
      (measurable_singularDualDensity (1 / 2)) hhnn
      exM₀_branch exM₁_branch exM₀_surj exM₁_surj hden₀ hden₁ hTS
  have hν_eq : ν = ENNReal.ofReal (4 / 3) •
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (singularDualDensity 1 x)) :=
    (withDensity_map_twoBranch S M₀ M₁ h (p := (2 / 5 : ℝ))
      (by norm_num) (by norm_num) measurable_exS (measurable_singularDualDensity (1 / 2)) hhnn
      exM₀_branch exM₁_branch exM₀_surj exM₁_surj hden₀ hden₁).symm.trans exS_pushforward_measure
  have hμη_pf := singularDualMeasure_pos_and_finite (ξ := (1 : ℝ)) (by norm_num)
  have hν_pf : 0 < ν (Icc 0 1) ∧ ν (Icc 0 1) < ⊤ := by
    rw [hν_eq, smul_apply, smul_eq_mul]
    exact ⟨ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num)))
        (ne_of_gt hμη_pf.1),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμη_pf.2⟩
  exact ⟨hμ_pf.1, hμ_pf.2, hν_pf.1, hν_pf.2, hTS, hST⟩

/-- **Counterexample to $\eta = S \xi$ and witness for `remark_singularDual_comp_swap`**: for the
two-branch piecewise fractional linear maps $S$ (inverse branches
$M_0 = \bigl(\begin{smallmatrix} 3 & 2 \\ 0 & 2 \end{smallmatrix}\bigr)$ on $[0, 2/5)$ and
$M_1 = \bigl(\begin{smallmatrix} 5 & 3 \\ 2 & 6 \end{smallmatrix}\bigr)$ on $[2/5, 1]$) and $T$
(inverse branches
$N_0 = \bigl(\begin{smallmatrix} 2 & 0 \\ 0 & 1 \end{smallmatrix}\bigr)$ on $[0, 1/2)$ and
$N_1 = \bigl(\begin{smallmatrix} 8 & 1 \\ 4 & 5 \end{smallmatrix}\bigr)$ on $[1/2, 1]$), we have
$S([0, 1]) = T([0, 1]) = [0, 1]$, all four inverse branches $M_i N_j$ of $U = T \circ S$ fix
$\kappa = -2$, all four adjoint branches $(M_i N_j)^T$ fix $\xi = -1 / \kappa = 1/2 \in (0, 1)$,
and $U = T \circ S$ preserves the strictly positive finite singular dual measure $\mu_\xi$. Both
adjoint branches of $S$ send $\xi = 1/2$ to $\eta = 1$, pushing $\mu_\xi$ forward to
$\frac{4}{3} \mu_1$ so that $Z = S \circ T$ preserves $\mu_1$. By contrast, $S(\xi) = 1/9 \neq 1$,
and the singular dual measure $\mu_{S(\xi)}$ is not $(S \circ T)$-invariant. -/
theorem remark_singularDual_eta_counterexample :
    let S : ℝ → ℝ := fun x ↦
      if x < 2 / 5 then 3 * x / (2 - 2 * x) else (5 * x - 2) / (6 - 3 * x)
    let T : ℝ → ℝ := fun x ↦
      if x < 1 / 2 then 2 * x else (8 * x - 4) / (5 - x)
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 2
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 5 | 0, 1 => 3 | 1, 0 => 2 | 1, 1 => 6
    let N₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
    let N₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 8 | 0, 1 => 1 | 1, 0 => 4 | 1, 1 => 5
    let κ : ℝ := -2
    let ξ : ℝ := 1 / 2
    let η : ℝ := 1
    let μξ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity ξ x))
    let μη := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity η x))
    let μSξ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity (S ξ) x))
    S '' Icc 0 1 = Icc 0 1 ∧
    T '' Icc 0 1 = Icc 0 1 ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₀ x ∈ Ioo 0 (2 / 5) ∧ S (mobiusEval M₀ x) = x) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x ∈ Ioo (2 / 5) 1 ∧ S (mobiusEval M₁ x) = x) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval N₀ x ∈ Ioo 0 (1 / 2) ∧ T (mobiusEval N₀ x) = x) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval N₁ x ∈ Ioo (1 / 2) 1 ∧ T (mobiusEval N₁ x) = x) ∧
    ξ ∈ Ioo (0 : ℝ) 1 ∧
    (mobiusEval (M₀ * N₀) κ = κ ∧ mobiusEval (M₀ * N₁) κ = κ ∧
     mobiusEval (M₁ * N₀) κ = κ ∧ mobiusEval (M₁ * N₁) κ = κ) ∧
    (mobiusEval (M₀ * N₀)ᵀ ξ = ξ ∧ mobiusEval (M₀ * N₁)ᵀ ξ = ξ ∧
     mobiusEval (M₁ * N₀)ᵀ ξ = ξ ∧ mobiusEval (M₁ * N₁)ᵀ ξ = ξ) ∧
    (0 < μξ (Icc 0 1) ∧ μξ (Icc 0 1) < ⊤) ∧
    MeasurePreserving (T ∘ S) μξ μξ ∧
    (mobiusEval M₀ᵀ ξ = η ∧ mobiusEval M₁ᵀ ξ = η) ∧
    Measure.map S μξ = ENNReal.ofReal (4 / 3) • μη ∧
    (0 < μη (Icc 0 1) ∧ μη (Icc 0 1) < ⊤) ∧
    MeasurePreserving (S ∘ T) μη μη ∧
    S ξ = 1 / 9 ∧ S ξ ≠ η ∧
    ¬ MeasurePreserving (S ∘ T) μSξ μSξ := by
  intro S T M₀ M₁ N₀ N₁ κ ξ η μξ μη μSξ
  have hTS : MeasurePreserving (T ∘ S) μξ μξ := exTS_measurePreserving
  have hST : MeasurePreserving (S ∘ T) μη μη :=
    remark_singularDual_comp_swap S T M₀ M₁ (p := (2 / 5 : ℝ)) (ξ := ξ) (η := η)
      (by norm_num) (by norm_num) measurable_exS measurable_exT
      exM₀_branch exM₁_branch exM₀_surj exM₁_surj
      (fun x hx ↦ by simp only [M₀, Matrix.of_apply]; linarith [hx.1])
      (fun x hx ↦ by simp only [M₁, Matrix.of_apply]; linarith [hx.1])
      exS_adjoint_images.1 exS_adjoint_images.2
      (by simp only [M₀, Matrix.of_apply]; norm_num)
      (by simp only [M₁, Matrix.of_apply]; norm_num)
      (Or.inl (by simp only [Matrix.det_fin_two, M₀, Matrix.of_apply]; norm_num))
      hTS
  have hS_half : S ξ = 1 / 9 := by
    simp only [S, ξ]; rw [ite_eq_right_iff.mpr (fun h ↦ by linarith)]; norm_num
  exact ⟨exS_image_Icc, exT_image_Icc, exM₀_branch, exM₁_branch, exN₀_branch, exN₁_branch,
    ⟨by norm_num, by norm_num⟩, exTS_fixed_and_adjoint.1, exTS_fixed_and_adjoint.2,
    singularDualMeasure_pos_and_finite (by norm_num), hTS, exS_adjoint_images,
    exS_pushforward_measure, singularDualMeasure_pos_and_finite (by norm_num), hST,
    hS_half, by rw [hS_half]; norm_num, exST_not_measurePreserving_Sxi⟩

end SingularDualCounterexample

section DoublingAndQuadFExpansion

/-- Doubling map $\phi(x) = 2x \pmod 1$ on $[0, 1]$: $\phi(x) = 2x$ for $x < 1/2$ and
$\phi(x) = 2x - 1$ for $x \ge 1/2$. -/
noncomputable def doublingMap (x : ℝ) : ℝ :=
  if x < 1 / 2 then 2 * x else 2 * x - 1

theorem doublingMap_def (x : ℝ) :
    doublingMap x = if x < 1 / 2 then 2 * x else 2 * x - 1 := by
  rfl

/-- Measurability of `doublingMap`. -/
lemma measurable_doublingMap : Measurable doublingMap := by
  have heq : doublingMap = fun x : ℝ ↦ if x < 1 / 2 then 2 * x else 2 * x - 1 :=
    funext doublingMap_def
  rw [heq]
  exact Measurable.ite measurableSet_Iio (measurable_const.mul measurable_id)
    ((measurable_const.mul measurable_id).sub measurable_const)

/-- `doublingMap` maps $[0, 1]$ into $[0, 1]$. -/
lemma doublingMap_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : doublingMap x ∈ Icc (0 : ℝ) 1 := by
  rw [doublingMap_def]
  split_ifs with hlt <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Non-vacuity witness for `withDensity_map_twoBranch`: instantiating the two-branch pushforward
density formula on `doublingMap` with inverse branch matrices
$\bigl(\begin{smallmatrix} 2 & 0 \\ 0 & 1 \end{smallmatrix}\bigr)$ and
$\bigl(\begin{smallmatrix} 2 & 0 \\ 1 & 1 \end{smallmatrix}\bigr)$, partition point $p = 1/2$,
and constant density $h \equiv 1$ shows that `doublingMap` preserves Lebesgue measure restricted
to $[0, 1]$. -/
theorem withDensity_map_twoBranch_witness :
    Measure.map doublingMap (volume.restrict (Icc (0 : ℝ) 1)) =
      volume.restrict (Icc (0 : ℝ) 1) := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1
  have hM₀ (x : ℝ) : mobiusEval M₀ x = x / 2 := by
    simp only [mobiusEval_def, M₀, Matrix.of_apply]; ring
  have hM₁ (x : ℝ) : mobiusEval M₁ x = (1 + x) / 2 := by
    simp only [mobiusEval_def, M₁, Matrix.of_apply]; ring
  have hJ₀ (x : ℝ) : mobiusJacobian M₀ x = 1 / 2 := by
    simp only [mobiusJacobian_def, M₀, Matrix.det_fin_two, Matrix.of_apply]; norm_num
  have hJ₁ (x : ℝ) : mobiusJacobian M₁ x = 1 / 2 := by
    simp only [mobiusJacobian_def, M₁, Matrix.det_fin_two, Matrix.of_apply]; norm_num
  have hres := withDensity_map_twoBranch doublingMap M₀ M₁ (p := (1 / 2 : ℝ))
    (fun _ ↦ (1 : ℝ)) (by norm_num) (by norm_num) measurable_doublingMap measurable_const
    (fun _ _ ↦ zero_le_one)
    (fun x hx ↦ by
      rw [hM₀]
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      have hlt : x / 2 < 1 / 2 := by linarith [hx.2]
      rw [doublingMap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
      ring)
    (fun x hx ↦ by
      rw [hM₁]
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      have hge : ¬ (1 + x) / 2 < 1 / 2 := by linarith [hx.1]
      rw [doublingMap_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hge h))]
      ring)
    (fun y hy ↦ ⟨2 * y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by rw [hM₀]; ring⟩)
    (fun y hy ↦ ⟨2 * y - 1, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by rw [hM₁]; ring⟩)
    (fun _ _ ↦ by simp only [M₀, Matrix.of_apply]; norm_num)
    (fun _ _ ↦ by simp only [M₁, Matrix.of_apply]; norm_num)
  have hg : (fun x : ℝ ↦
      ENNReal.ofReal (1 * mobiusJacobian M₀ x + 1 * mobiusJacobian M₁ x)) = fun _ ↦ 1 := by
    ext x
    rw [hJ₀, hJ₁]
    norm_num
  have hwd : (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun _ ↦ 1) =
      volume.restrict (Icc (0 : ℝ) 1) := withDensity_one
  simpa only [ENNReal.ofReal_one, hg, hwd] using hres

/-- Piecewise quadratic $f$-expansion map $f^{-1}(x) = A x + (2 - A) x^2 \pmod 1$ from the
remark after Example 6. -/
noncomputable def quadFExpansionMap (A : ℝ) (x : ℝ) : ℝ :=
  let y := A * x + (2 - A) * x ^ 2
  if y < 1 then y else y - 1

theorem quadFExpansionMap_def (A : ℝ) (x : ℝ) :
    quadFExpansionMap A x =
      let y := A * x + (2 - A) * x ^ 2
      if y < 1 then y else y - 1 := by
  rfl

/-- Measurability of `quadFExpansionMap A`. -/
lemma measurable_quadFExpansionMap (A : ℝ) : Measurable (quadFExpansionMap A) := by
  have heq : quadFExpansionMap A = fun x : ℝ ↦
      let y := A * x + (2 - A) * x ^ 2
      if y < 1 then y else y - 1 := funext (quadFExpansionMap_def A)
  rw [heq]
  have hy : Measurable fun x : ℝ ↦ A * x + (2 - A) * x ^ 2 :=
    (measurable_const.mul measurable_id).add (measurable_const.mul (measurable_id.pow_const 2))
  exact Measurable.ite (hy measurableSet_Iio) hy (hy.sub measurable_const)

/-- **Remark after Example 6**: The two-branch piecewise quadratic map
$T_A(x) = A x + (4 - 2A) x^2$ on $[0, 1/2)$ and $1 - A + (-4 + 3A) x + (4 - 2A) x^2$ on
$[1/2, 1]$ satisfies $T_A(0) = 0$, $T_A(1/2) = 0$, $T_A(1) = 1$, and maps $[0, 1]$ into $[0, 1]$
for every $A \in (0, 2)$. -/
theorem remark_quadratic_f_expansion_branches {A : ℝ} (hA0 : 0 < A) (hA2 : A < 2) :
    let T : ℝ → ℝ := fun x ↦
      if x < 1 / 2 then A * x + (4 - 2 * A) * x ^ 2
      else 1 - A + (-4 + 3 * A) * x + (4 - 2 * A) * x ^ 2
    T 0 = 0 ∧ T (1 / 2) = 0 ∧ T 1 = 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, T x ∈ Icc 0 1 := by
  intro T
  refine ⟨by dsimp [T]; norm_num, by dsimp [T]; norm_num; ring,
    by dsimp [T]; norm_num; ring, fun x hx ↦ ?_⟩
  dsimp only [T]
  split_ifs with hlt
  · constructor
    · have h1 : 0 ≤ A * x := mul_nonneg (le_of_lt hA0) hx.1
      have h2 : 0 ≤ (4 - 2 * A) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
      linarith
    · have hx2 : x ^ 2 ≤ (1 / 2) * x := by nlinarith [hx.1]
      nlinarith [hx.1]
  · have hge : 1 / 2 ≤ x := le_of_not_gt hlt
    constructor
    · have hfac : 1 - A + (-4 + 3 * A) * x + (4 - 2 * A) * x ^ 2 =
          (2 * x - 1) * ((2 - A) * x + (A - 1)) := by ring
      rw [hfac]
      exact mul_nonneg (by linarith) (by nlinarith [hx.2])
    · have hfac : 1 - (1 - A + (-4 + 3 * A) * x + (4 - 2 * A) * x ^ 2) =
          (1 - x) * ((4 - 2 * A) * x + A) := by ring
      linarith [mul_nonneg (show 0 ≤ 1 - x by linarith [hx.2])
        (show 0 ≤ (4 - 2 * A) * x + A by nlinarith [hx.1])]

/-- **Remark after Example 6 (semiconjugacy and invariant measure pushforward)**: For every
$A \in (0, 2)$, the doubling map $\phi = \mathrm{doublingMap}$ semiconjugates the two-branch
piecewise quadratic map $T_A$ to the quadratic $f$-expansion map
$Z_A(x) = A x + (2 - A) x^2 \pmod 1$: $\phi(T_A(x)) = Z_A(\phi(x))$ for all $x \in [0, 1]$ (and
indeed on all of $\mathbb{R}$), both $T_A$ and $Z_A$ preserve $[0, 1]$, and by Theorem 4
(`theorem_4_pushforward`), any $T_A$-invariant measure $\mu$ on $\mathbb{R}$ pushes forward via
$\phi$ to a $Z_A$-invariant measure $\nu = \mu \circ \phi^{-1}$. -/
theorem remark_quadratic_f_expansion_semiconjugacy {A : ℝ} (hA : A ∈ Ioo (0 : ℝ) 2) :
    let T : ℝ → ℝ := fun x ↦
      if x < 1 / 2 then A * x + (4 - 2 * A) * x ^ 2
      else 1 - A + (-4 + 3 * A) * x + (4 - 2 * A) * x ^ 2
    (∀ x ∈ Icc (0 : ℝ) 1, quadFExpansionMap A x ∈ Icc 0 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, doublingMap (T x) = quadFExpansionMap A (doublingMap x)) ∧
    (∀ μ : Measure ℝ, MeasurePreserving T μ μ →
      MeasurePreserving (quadFExpansionMap A) (Measure.map doublingMap μ)
        (Measure.map doublingMap μ)) := by
  intro T
  have hcomm_all : ∀ x : ℝ, doublingMap (T x) = quadFExpansionMap A (doublingMap x) := by
    intro x
    simp only [doublingMap_def, quadFExpansionMap_def, T]
    by_cases hx : x < 1 / 2
    · simp only [hx, ↓reduceIte]
      have hy : A * (2 * x) + (2 - A) * (2 * x) ^ 2 =
          2 * (A * x + (4 - 2 * A) * x ^ 2) := by ring
      rw [hy]
      by_cases hT : A * x + (4 - 2 * A) * x ^ 2 < 1 / 2
      · have h2T : 2 * (A * x + (4 - 2 * A) * x ^ 2) < 1 := by linarith
        simp only [hT, h2T, ↓reduceIte]
      · have h2T : ¬ 2 * (A * x + (4 - 2 * A) * x ^ 2) < 1 := by linarith
        simp only [hT, h2T, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      have hy : A * (2 * x - 1) + (2 - A) * (2 * x - 1) ^ 2 =
          2 * (1 - A + (-4 + 3 * A) * x + (4 - 2 * A) * x ^ 2) := by ring
      rw [hy]
      by_cases hT : 1 - A + (-4 + 3 * A) * x + (4 - 2 * A) * x ^ 2 < 1 / 2
      · have h2T : 2 * (1 - A + (-4 + 3 * A) * x + (4 - 2 * A) * x ^ 2) < 1 := by linarith
        simp only [hT, h2T, ↓reduceIte]
      · have h2T : ¬ 2 * (1 - A + (-4 + 3 * A) * x + (4 - 2 * A) * x ^ 2) < 1 := by linarith
        simp only [hT, h2T, ↓reduceIte]
  refine ⟨fun x hx ↦ ?_, fun x _ ↦ hcomm_all x, fun μ hμ ↦ ?_⟩
  · rw [quadFExpansionMap_def]
    dsimp only
    have hy0 : 0 ≤ A * x + (2 - A) * x ^ 2 :=
      add_nonneg (mul_nonneg (le_of_lt hA.1) hx.1) (mul_nonneg (by linarith [hA.2]) (sq_nonneg x))
    have hy2 : A * x + (2 - A) * x ^ 2 ≤ 2 := by
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      nlinarith [hA.1, hA.2, hx.1, hx.2]
    split_ifs with hlt
    · exact ⟨hy0, le_of_lt hlt⟩
    · exact ⟨by linarith, by linarith⟩
  · exact theorem_4_pushforward (measurable_quadFExpansionMap A) measurable_doublingMap
      (funext hcomm_all) hμ

private lemma measurePreserving_dirac_of_fix {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : Measurable f) (hfix : f x₀ = x₀) :
    MeasurePreserving f (Measure.dirac x₀) (Measure.dirac x₀) := by
  refine ⟨hf, ?_⟩
  rw [Measure.map_dirac' hf, hfix]

/-- **Non-vacuity witness for `remark_quadratic_f_expansion_semiconjugacy`**: at $A = 1 \in
(0, 2)$, the Dirac measure $\mu = \delta_1$ is nonzero, supported on $[0, 1]$, and
$T_1$-invariant, and pushes forward via `doublingMap` to $\delta_1$, which is
`quadFExpansionMap 1`-invariant. -/
theorem remark_quadratic_f_expansion_witness :
    let A : ℝ := 1
    let T : ℝ → ℝ := fun x ↦
      if x < 1 / 2 then A * x + (4 - 2 * A) * x ^ 2
      else 1 - A + (-4 + 3 * A) * x + (4 - 2 * A) * x ^ 2
    let μ : Measure ℝ := Measure.dirac 1
    A ∈ Ioo (0 : ℝ) 2 ∧
    μ (Icc (0 : ℝ) 1) = 1 ∧
    μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
    MeasurePreserving T μ μ ∧
    Measure.map doublingMap μ = Measure.dirac 1 ∧
    MeasurePreserving (quadFExpansionMap A) (Measure.dirac 1) (Measure.dirac 1) := by
  intro A T μ
  have hA : A ∈ Ioo (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hTmeas : Measurable T :=
    Measurable.ite measurableSet_Iio
      ((measurable_const.mul measurable_id).add (measurable_const.mul (measurable_id.pow_const 2)))
      (((measurable_const.add (measurable_const.mul measurable_id)).add
        (measurable_const.mul (measurable_id.pow_const 2))))
  have hT1 : T 1 = 1 := (remark_quadratic_f_expansion_branches hA.1 hA.2).2.2.1
  have hTmp : MeasurePreserving T μ μ := measurePreserving_dirac_of_fix hTmeas hT1
  have hdouble1 : doublingMap 1 = 1 := by
    rw [doublingMap_def, ite_eq_right_iff.mpr (fun h ↦ by linarith)]
    norm_num
  have hmap : Measure.map doublingMap μ = Measure.dirac 1 := by
    rw [Measure.map_dirac' measurable_doublingMap, hdouble1]
  have hpush := (remark_quadratic_f_expansion_semiconjugacy hA).2.2 μ hTmp
  rw [hmap] at hpush
  refine ⟨hA, ?_, ?_, hTmp, hmap, hpush⟩
  · rw [Measure.dirac_apply' _ measurableSet_Icc]
    simp
  · rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp

/-- **Interior non-vacuity witness for `remark_quadratic_f_expansion_semiconjugacy`**: at
$A = 1/2 \in (0, 2)$, the interior Dirac measure $\mu = \delta_{1/6}$ supported on $(0, 1)$ is
$T_{1/2}$-invariant and pushes forward via `doublingMap` to $\delta_{1/3}$ on $(0, 1)$, which is
`quadFExpansionMap (1/2)`-invariant. -/
theorem remark_quadratic_f_expansion_interior_witness :
    let A : ℝ := 1 / 2
    let T : ℝ → ℝ := fun x ↦
      if x < 1 / 2 then A * x + (4 - 2 * A) * x ^ 2
      else 1 - A + (-4 + 3 * A) * x + (4 - 2 * A) * x ^ 2
    let μ : Measure ℝ := Measure.dirac (1 / 6)
    A ∈ Ioo (0 : ℝ) 2 ∧
    (1 / 6 : ℝ) ∈ Ioo 0 1 ∧
    (1 / 3 : ℝ) ∈ Ioo 0 1 ∧
    MeasurePreserving T μ μ ∧
    Measure.map doublingMap μ = Measure.dirac (1 / 3) ∧
    MeasurePreserving (quadFExpansionMap A) (Measure.dirac (1 / 3)) (Measure.dirac (1 / 3)) := by
  intro A T μ
  have hA : A ∈ Ioo (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hTmeas : Measurable T :=
    Measurable.ite measurableSet_Iio
      ((measurable_const.mul measurable_id).add (measurable_const.mul (measurable_id.pow_const 2)))
      (((measurable_const.add (measurable_const.mul measurable_id)).add
        (measurable_const.mul (measurable_id.pow_const 2))))
  have hTfix : T (1 / 6) = 1 / 6 := by
    dsimp [T, A]
    rw [ite_eq_left_iff.mpr (fun h ↦ by linarith)]
    norm_num
  have hTmp : MeasurePreserving T μ μ := measurePreserving_dirac_of_fix hTmeas hTfix
  have hdouble : doublingMap (1 / 6) = 1 / 3 := by
    rw [doublingMap_def, ite_eq_left_iff.mpr (fun h ↦ by linarith)]
    norm_num
  have hmap : Measure.map doublingMap μ = Measure.dirac (1 / 3) := by
    rw [Measure.map_dirac' measurable_doublingMap, hdouble]
  have hpush := (remark_quadratic_f_expansion_semiconjugacy hA).2.2 μ hTmp
  rw [hmap] at hpush
  exact ⟨hA, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hTmp, hmap, hpush⟩

end DoublingAndQuadFExpansion

end Papers.arxiv_2602_19744
