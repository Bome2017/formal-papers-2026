module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien V. Le and Kristof Cools,
   "Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE,
   Müller, and Multitrace Müller Integral Equations", arXiv:2608.08314 (v1),
   https://arxiv.org/abs/2608.08314. Original paper copyright (c) 2026 Chien V. Le and Kristof
   Cools, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Low-Frequency Helmholtz Scaling Regimes and PEC Excitation Classification

Formalization of the low-frequency Helmholtz component scaling conventions, the equal-order
far-field cancellation criterion, and the seven-excitation PEC scaling
classification in Section I of Chien V. Le and Kristof Cools,
*Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE, Müller,
and Multitrace Müller Integral Equations* (`arXiv:2608.08314v1`).

## Main declarations

* `Papers.arxiv_2608_08314.HasComponentOrder`,
  `Papers.arxiv_2608_08314.hasComponentOrder_zero`: the $0 = \mathcal{O}(\omega^\infty)$
  vanishing-component convention on `WithTop ℤ`.
* `Papers.arxiv_2608_08314.IsBalancedComponentScaling`,
  `Papers.arxiv_2608_08314.IsEqualOrderFarFieldRegime`,
  `Papers.arxiv_2608_08314.IsDominatedNonSolenoidalRegime`,
  `Papers.arxiv_2608_08314.IsEqualOrderFarFieldRegimeTop`.
* `Papers.arxiv_2608_08314.PECExcitation`,
  `Papers.arxiv_2608_08314.pecExcitationExponents`,
  `Papers.arxiv_2608_08314.pecExcitation_trichotomy`,
  `Papers.arxiv_2608_08314.isEqualOrderFarFieldRegime_pecExcitation_iff`,
  `Papers.arxiv_2608_08314.isEqualOrderFarFieldRegimeTop_pecExcitation_simplyConnected_iff`.

## Source correspondence

* `arXiv_qHP_MFIE_Mueller.tex`:
  * Section I, lines 53–58 ($0 = \mathcal{O}(\omega^\infty)$ convention): `HasComponentOrder`,
    `hasComponentOrder_zero`, `hasComponentOrder_of_eventuallyEq_zero`,
    `HasComponentOrder.of_le`, `HasComponentOrder.add`, `HasComponentOrder.l1Norm_add`.
  * Section I,  (lines 60–74, 108): `PECExcitation`, `pecAlpha`, `pecBeta`,
    `pecGamma`, `pecExcitationExponents`, `pecExcitation_trichotomy`,
    `isEqualOrderFarFieldRegime_pecExcitation_iff`,
    `isEqualOrderFarFieldRegimeTop_pecExcitation_simplyConnected_iff`.
  * Section I,  (lines 91–96): `IsBalancedComponentScaling`,
    `IsEqualOrderFarFieldRegime`, `IsDominatedNonSolenoidalRegime`,
    `IsEqualOrderFarFieldRegimeTop`, `min_eq_of_isEqualOrderFarFieldRegime`.
  * Section III.B, line 481: `isEqualOrderFarFieldRegime_dielectricPlaneWave`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08314

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### Private Low-Frequency Asymptotic Helpers -/

private lemma eventually_mem_Ioo_zero_one :
    ∀ᶠ ω : ℝ in nhdsWithin 0 (Set.Ioi 0), ω ∈ Set.Ioo 0 1 := by
  have h1 : ∀ᶠ ω : ℝ in nhdsWithin 0 (Set.Ioi 0), ω < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have h0 : ∀ᶠ ω : ℝ in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) < ω :=
    self_mem_nhdsWithin
  filter_upwards [h0, h1] with ω hω0 hω1
  exact ⟨hω0, hω1⟩

private lemma isBigO_zpow_of_le {p q : ℤ} (h : q ≤ p) :
    (fun ω : ℝ ↦ ω ^ p) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ω : ℝ ↦ ω ^ q) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_mem_Ioo_zero_one] with ω ⟨h0, h1⟩
  rw [one_mul, Real.norm_of_nonneg (zpow_nonneg h0.le p),
    Real.norm_of_nonneg (zpow_nonneg h0.le q)]
  exact zpow_le_zpow_right_of_le_one₀ h0 h1.le h

private lemma isBigO_zpow_add {f g : ℝ → ℝ} {a b : ℤ}
    (hf : f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ a)
    (hg : g =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ b) :
    (fun ω ↦ f ω + g ω) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ min a b :=
  (hf.trans (isBigO_zpow_of_le (min_le_left a b))).add
    (hg.trans (isBigO_zpow_of_le (min_le_right a b)))

/-! ### Vanishing-Component Convention $0 = \mathcal{O}(\omega^\infty)$ -/

section VanishingConvention

/-- Low-frequency component scaling order $f(\omega) = \mathcal{O}(\omega^p)$ as $\omega \to 0^+$
for $p \in \mathbb{Z} \cup \{\infty\}$ (`WithTop ℤ`), where $p = \infty$ (`⊤`) represents a
vanishing component satisfying $f(\omega) = \mathcal{O}(\omega^k)$ for every $k \in \mathbb{Z}$. -/
def HasComponentOrder (f : ℝ → ℝ) : WithTop ℤ → Prop
  | (k : ℤ) => f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ k
  | ⊤ => ∀ k : ℤ, f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ k

/-- Characterization of `HasComponentOrder` at a finite integer exponent $k \in \mathbb{Z}$. -/
@[simp, grind =]
lemma hasComponentOrder_coe (f : ℝ → ℝ) (k : ℤ) :
    HasComponentOrder f (k : WithTop ℤ) ↔
      f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ k :=
  Iff.rfl

/-- Characterization of `HasComponentOrder` at $\infty$ (`⊤ : WithTop ℤ`). -/
@[simp, grind =]
lemma hasComponentOrder_top (f : ℝ → ℝ) :
    HasComponentOrder f ⊤ ↔
      ∀ k : ℤ, f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ k :=
  Iff.rfl

/-- Vanishing-component convention $0 = \mathcal{O}(\omega^\infty)$: the identically zero function
has low-frequency order $\top$ ($\infty$). -/
theorem hasComponentOrder_zero : HasComponentOrder (fun _ : ℝ ↦ (0 : ℝ)) ⊤ :=
  fun k ↦ Asymptotics.isBigO_zero (fun ω : ℝ ↦ ω ^ k) (nhdsWithin 0 (Set.Ioi 0))

/-- Any function vanishing for all sufficiently small $\omega > 0$ satisfies the
$0 = \mathcal{O}(\omega^\infty)$ convention. -/
theorem hasComponentOrder_of_eventuallyEq_zero {f : ℝ → ℝ}
    (hf : ∀ᶠ ω : ℝ in nhdsWithin 0 (Set.Ioi 0), f ω = 0) :
    HasComponentOrder f ⊤ := by
  intro k
  refine (Asymptotics.isBigO_zero (fun ω : ℝ ↦ ω ^ k) (nhdsWithin 0 (Set.Ioi 0))).congr' ?_
    EventuallyEq.rfl
  exact hf.mono fun _ h ↦ h.symm

/-- Downward monotonicity of `HasComponentOrder` in `p : WithTop ℤ`. -/
theorem HasComponentOrder.of_le {f : ℝ → ℝ} {p q : WithTop ℤ} (hqp : q ≤ p)
    (hf : HasComponentOrder f p) : HasComponentOrder f q := by
  cases p with
  | top =>
    cases q with
    | top => exact hf
    | coe k => exact hf k
  | coe m =>
    cases q with
    | top => exact absurd hqp (not_le_of_gt (WithTop.coe_lt_top m))
    | coe k =>
      rw [hasComponentOrder_coe] at hf ⊢
      exact hf.trans (isBigO_zpow_of_le (WithTop.coe_le_coe.mp hqp))

/-- Addition closure of `HasComponentOrder` on `WithTop ℤ`:
if $f(\omega) = \mathcal{O}(\omega^p)$ and $g(\omega) = \mathcal{O}(\omega^q)$, then
$(f + g)(\omega) = \mathcal{O}(\omega^{\min(p, q)})$. -/
theorem HasComponentOrder.add {f g : ℝ → ℝ} {p q : WithTop ℤ}
    (hf : HasComponentOrder f p) (hg : HasComponentOrder g q) :
    HasComponentOrder (fun ω ↦ f ω + g ω) (min p q) := by
  cases p with
  | top =>
    rw [min_eq_right le_top]
    cases q with
    | top =>
      intro k
      exact (hf k).add (hg k)
    | coe b =>
      exact (hf b).add hg
  | coe a =>
    cases q with
    | top =>
      rw [min_eq_left le_top]
      exact Asymptotics.IsBigO.add hf (hg a)
    | coe b =>
      have hmin : min (a : WithTop ℤ) (b : WithTop ℤ) = ((min a b : ℤ) : WithTop ℤ) := by
        simp only [min_def, WithTop.coe_le_coe]
        split_ifs <;> rfl
      rw [hmin, hasComponentOrder_coe]
      exact isBigO_zpow_add hf hg

/-- $L^1(\sigma)$ triangle-inequality closure for `HasComponentOrder` on `WithTop ℤ`, covering
both non-vanishing components and vanishing harmonic currents ($\beta = \infty$) on simply
connected surfaces. -/
theorem HasComponentOrder.l1Norm_add (σ : Measure Euclid3)
    (jHarm jLoop : ℝ → Euclid3 → Vec3C) {β γ : WithTop ℤ}
    (hintHarm : ∀ ω, Integrable (fun y ↦ ‖jHarm ω y‖) σ)
    (hintLoop : ∀ ω, Integrable (fun y ↦ ‖jLoop ω y‖) σ)
    (hHarm : HasComponentOrder (fun ω ↦ ∫ y, ‖jHarm ω y‖ ∂σ) β)
    (hLoop : HasComponentOrder (fun ω ↦ ∫ y, ‖jLoop ω y‖ ∂σ) γ) :
    HasComponentOrder (fun ω ↦ ∫ y, ‖jHarm ω y + jLoop ω y‖ ∂σ) (min β γ) := by
  have hsum := hHarm.add hLoop
  have hle : ∀ ω, ‖∫ y, ‖jHarm ω y + jLoop ω y‖ ∂σ‖ ≤
      ‖(∫ y, ‖jHarm ω y‖ ∂σ) + ∫ y, ‖jLoop ω y‖ ∂σ‖ := by
    intro ω
    have h0 : 0 ≤ ∫ y, ‖jHarm ω y + jLoop ω y‖ ∂σ :=
      integral_nonneg fun y ↦ norm_nonneg _
    have htri : ∫ y, ‖jHarm ω y + jLoop ω y‖ ∂σ ≤
        (∫ y, ‖jHarm ω y‖ ∂σ) + ∫ y, ‖jLoop ω y‖ ∂σ := by
      calc
        ∫ y, ‖jHarm ω y + jLoop ω y‖ ∂σ
            ≤ ∫ y, (‖jHarm ω y‖ + ‖jLoop ω y‖) ∂σ :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                ((hintHarm ω).add (hintLoop ω))
                (Eventually.of_forall fun y ↦ norm_add_le _ _)
        _ = (∫ y, ‖jHarm ω y‖ ∂σ) + ∫ y, ‖jLoop ω y‖ ∂σ :=
              integral_add (hintHarm ω) (hintLoop ω)
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans htri)]
    exact htri
  have hbound : (fun ω ↦ ∫ y, ‖jHarm ω y + jLoop ω y‖ ∂σ)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ (∫ y, ‖jHarm ω y‖ ∂σ) + ∫ y, ‖jLoop ω y‖ ∂σ :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ω ↦ by simpa only [one_mul] using hle ω)
  cases hmin : min β γ with
  | top =>
    rw [hmin] at hsum
    exact fun k ↦ hbound.trans (hsum k)
  | coe m =>
    rw [hmin] at hsum
    exact hbound.trans hsum

end VanishingConvention

/-! ### Low-Frequency Scaling Regimes -/

section ScalingRegimes

/-- Balanced low-frequency scaling predicate $\alpha = \beta = \gamma$, in which all three
Helmholtz current components have identical asymptotic magnitude and no cancellation loss occurs. -/
def IsBalancedComponentScaling (α β γ : ℤ) : Prop :=
  α = β ∧ β = γ

/-- Definitional expansion of `IsBalancedComponentScaling`. -/
lemma isBalancedComponentScaling_def (α β γ : ℤ) :
    IsBalancedComponentScaling α β γ = (α = β ∧ β = γ) := by
  rfl

/-- Characterization of `IsBalancedComponentScaling`. -/
@[simp, grind =]
lemma isBalancedComponentScaling_iff (α β γ : ℤ) :
    IsBalancedComponentScaling α β γ ↔ α = β ∧ β = γ :=
  Iff.rfl

/-- Equal-order far-field cancellation regime $\alpha = \min(\beta, \gamma) + 1$, in which the
non-solenoidal component is asymptotically smaller than the dominant solenoidal component yet
contributes at the same order to the far field. -/
def IsEqualOrderFarFieldRegime (α β γ : ℤ) : Prop :=
  α = min β γ + 1

/-- Definitional expansion of `IsEqualOrderFarFieldRegime`. -/
lemma isEqualOrderFarFieldRegime_def (α β γ : ℤ) :
    IsEqualOrderFarFieldRegime α β γ = (α = min β γ + 1) := by
  rfl

/-- Characterization of `IsEqualOrderFarFieldRegime`. -/
@[simp, grind =]
lemma isEqualOrderFarFieldRegime_iff (α β γ : ℤ) :
    IsEqualOrderFarFieldRegime α β γ ↔ α = min β γ + 1 :=
  Iff.rfl

/-- Dominated non-solenoidal regime $\min(\beta, \gamma) + 1 < \alpha$, in which the
non-solenoidal component is susceptible to cancellation but contributes negligibly to the far
field compared with the solenoidal current. -/
def IsDominatedNonSolenoidalRegime (α β γ : ℤ) : Prop :=
  min β γ + 1 < α

/-- Definitional expansion of `IsDominatedNonSolenoidalRegime`. -/
lemma isDominatedNonSolenoidalRegime_def (α β γ : ℤ) :
    IsDominatedNonSolenoidalRegime α β γ = (min β γ + 1 < α) := by
  rfl

/-- Characterization of `IsDominatedNonSolenoidalRegime`. -/
@[simp, grind =]
lemma isDominatedNonSolenoidalRegime_iff (α β γ : ℤ) :
    IsDominatedNonSolenoidalRegime α β γ ↔ min β γ + 1 < α :=
  Iff.rfl

/-- Extended equal-order far-field cancellation regime $\alpha = \min(\beta, \gamma) + 1$ on
`WithTop ℤ`, accommodating vanishing components ($0 = \mathcal{O}(\omega^\infty)$, i.e., $\top$). -/
def IsEqualOrderFarFieldRegimeTop (α β γ : WithTop ℤ) : Prop :=
  α = min β γ + 1

/-- Characterization of `IsEqualOrderFarFieldRegimeTop`. -/
@[simp, grind =]
lemma isEqualOrderFarFieldRegimeTop_iff (α β γ : WithTop ℤ) :
    IsEqualOrderFarFieldRegimeTop α β γ ↔ α = min β γ + 1 :=
  Iff.rfl

/-- On finite integer exponents, `IsEqualOrderFarFieldRegimeTop` agrees with
`IsEqualOrderFarFieldRegime`. -/
theorem isEqualOrderFarFieldRegimeTop_coe (α β γ : ℤ) :
    IsEqualOrderFarFieldRegimeTop (α : WithTop ℤ) (β : WithTop ℤ) (γ : WithTop ℤ) ↔
      IsEqualOrderFarFieldRegime α β γ := by
  have hmin : min (β : WithTop ℤ) (γ : WithTop ℤ) = ((min β γ : ℤ) : WithTop ℤ) := by
    simp only [min_def, WithTop.coe_le_coe]
    split_ifs <;> rfl
  rw [isEqualOrderFarFieldRegimeTop_iff, isEqualOrderFarFieldRegime_iff, hmin,
    ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_eq_coe]

/-- When the harmonic component vanishes ($\beta = \infty$, e.g., on a simply connected surface),
the equal-order far-field regime reduces to $\alpha = \gamma + 1$. -/
theorem isEqualOrderFarFieldRegimeTop_top_mid (α γ : ℤ) :
    IsEqualOrderFarFieldRegimeTop (α : WithTop ℤ) ⊤ (γ : WithTop ℤ) ↔ α = γ + 1 := by
  rw [isEqualOrderFarFieldRegimeTop_iff, min_eq_right le_top,
    ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_eq_coe]

/-- Pairwise disjointness of `IsBalancedComponentScaling` and `IsEqualOrderFarFieldRegime`. -/
theorem not_isEqualOrderFarFieldRegime_of_isBalancedComponentScaling {α β γ : ℤ}
    (h : IsBalancedComponentScaling α β γ) : ¬ IsEqualOrderFarFieldRegime α β γ := by
  rw [isBalancedComponentScaling_iff] at h
  rw [isEqualOrderFarFieldRegime_iff]
  omega

/-- Pairwise disjointness of `IsBalancedComponentScaling` and `IsDominatedNonSolenoidalRegime`. -/
theorem not_isDominatedNonSolenoidalRegime_of_isBalancedComponentScaling {α β γ : ℤ}
    (h : IsBalancedComponentScaling α β γ) : ¬ IsDominatedNonSolenoidalRegime α β γ := by
  rw [isBalancedComponentScaling_iff] at h
  rw [isDominatedNonSolenoidalRegime_iff]
  omega

/-- Pairwise disjointness of `IsEqualOrderFarFieldRegime` and `IsDominatedNonSolenoidalRegime`. -/
theorem not_isDominatedNonSolenoidalRegime_of_isEqualOrderFarFieldRegime {α β γ : ℤ}
    (h : IsEqualOrderFarFieldRegime α β γ) : ¬ IsDominatedNonSolenoidalRegime α β γ := by
  rw [isEqualOrderFarFieldRegime_iff] at h
  rw [isDominatedNonSolenoidalRegime_iff]
  omega

/-- In the equal-order far-field regime $\alpha = \min(\beta, \gamma) + 1$, the combined
far-field scaling exponent $\min(\alpha, \min(\beta, \gamma) + 1)$ equals $\alpha$. -/
theorem min_eq_of_isEqualOrderFarFieldRegime {α β γ : ℤ}
    (h : IsEqualOrderFarFieldRegime α β γ) : min α (min β γ + 1) = α := by
  rw [isEqualOrderFarFieldRegime_iff] at h
  rw [← h, min_self]

end ScalingRegimes

/-! ### Table I: PEC Scattering Excitation Classification -/

section TableI

/-- The seven PEC scattering excitations classified in Table I of
Le and Cools (`arXiv:2608.08314v1`). -/
inductive PECExcitation
  | planeWave
  | hertzianDipole
  | electricRingCurrent
  | magneticDipole
  | magneticRingCurrent
  | inductiveGap
  | capacitiveGap
  deriving DecidableEq, Repr

/-- Low-frequency scaling exponent $\alpha$ of the non-solenoidal component $\mathbf{j}^\Sigma$
in Table I. -/
def pecAlpha : PECExcitation → ℤ
  | .planeWave => 1
  | .hertzianDipole => 0
  | .electricRingCurrent => 2
  | .magneticDipole => 1
  | .magneticRingCurrent => 1
  | .inductiveGap => 1
  | .capacitiveGap => 1

/-- Low-frequency scaling exponent $\beta$ of the harmonic component $\mathbf{j}^{\mathrm{H}}$
in Table I. -/
def pecBeta : PECExcitation → ℤ
  | .planeWave => 0
  | .hertzianDipole => 0
  | .electricRingCurrent => 0
  | .magneticDipole => -1
  | .magneticRingCurrent => 1
  | .inductiveGap => -1
  | .capacitiveGap => 1

/-- Low-frequency scaling exponent $\gamma$ of the local-loop component $\mathbf{j}^\Lambda$
in Table I. -/
def pecGamma : PECExcitation → ℤ
  | .planeWave => 0
  | .hertzianDipole => 0
  | .electricRingCurrent => 0
  | .magneticDipole => -1
  | .magneticRingCurrent => 1
  | .inductiveGap => -1
  | .capacitiveGap => 1

/-- The triple $(\alpha, \beta, \gamma)$ of low-frequency Helmholtz component exponents from
Table I for a given PEC excitation. -/
def pecExcitationExponents (e : PECExcitation) : ℤ × ℤ × ℤ :=
  (pecAlpha e, pecBeta e, pecGamma e)

/-- Definitional expansion of `pecExcitationExponents`. -/
lemma pecExcitationExponents_def (e : PECExcitation) :
    pecExcitationExponents e = (pecAlpha e, pecBeta e, pecGamma e) := by
  rfl

@[simp]
theorem pecExcitationExponents_planeWave :
    pecExcitationExponents .planeWave = (1, 0, 0) := by rfl

@[simp]
theorem pecExcitationExponents_hertzianDipole :
    pecExcitationExponents .hertzianDipole = (0, 0, 0) := by rfl

@[simp]
theorem pecExcitationExponents_electricRingCurrent :
    pecExcitationExponents .electricRingCurrent = (2, 0, 0) := by rfl

@[simp]
theorem pecExcitationExponents_magneticDipole :
    pecExcitationExponents .magneticDipole = (1, -1, -1) := by rfl

@[simp]
theorem pecExcitationExponents_magneticRingCurrent :
    pecExcitationExponents .magneticRingCurrent = (1, 1, 1) := by rfl

@[simp]
theorem pecExcitationExponents_inductiveGap :
    pecExcitationExponents .inductiveGap = (1, -1, -1) := by rfl

@[simp]
theorem pecExcitationExponents_capacitiveGap :
    pecExcitationExponents .capacitiveGap = (1, 1, 1) := by rfl

/-- Plane-wave PEC excitation `(1, 0, 0)` lies in the equal-order far-field cancellation regime. -/
theorem isEqualOrderFarFieldRegime_planeWave :
    IsEqualOrderFarFieldRegime (pecAlpha .planeWave)
      (pecBeta .planeWave) (pecGamma .planeWave) := by
  simp [pecAlpha, pecBeta, pecGamma]

/-- Dielectric plane-wave excitation `(1, 1, 0)` (Section III.B) also lies in the equal-order
far-field cancellation regime. -/
theorem isEqualOrderFarFieldRegime_dielectricPlaneWave : IsEqualOrderFarFieldRegime 1 1 0 := by
  simp

/-- Hertzian dipole PEC excitation `(0, 0, 0)` has balanced component scaling. -/
theorem isBalancedComponentScaling_hertzianDipole :
    IsBalancedComponentScaling (pecAlpha .hertzianDipole)
      (pecBeta .hertzianDipole) (pecGamma .hertzianDipole) := by
  simp [pecAlpha, pecBeta, pecGamma]

/-- Magnetic ring current PEC excitation `(1, 1, 1)` has balanced component scaling. -/
theorem isBalancedComponentScaling_magneticRingCurrent :
    IsBalancedComponentScaling (pecAlpha .magneticRingCurrent)
      (pecBeta .magneticRingCurrent) (pecGamma .magneticRingCurrent) := by
  simp [pecAlpha, pecBeta, pecGamma]

/-- Capacitive gap PEC excitation `(1, 1, 1)` has balanced component scaling. -/
theorem isBalancedComponentScaling_capacitiveGap :
    IsBalancedComponentScaling (pecAlpha .capacitiveGap)
      (pecBeta .capacitiveGap) (pecGamma .capacitiveGap) := by
  simp [pecAlpha, pecBeta, pecGamma]

/-- Electric ring current PEC excitation `(2, 0, 0)` lies in the dominated non-solenoidal
regime. -/
theorem isDominatedNonSolenoidalRegime_electricRingCurrent :
    IsDominatedNonSolenoidalRegime (pecAlpha .electricRingCurrent)
      (pecBeta .electricRingCurrent) (pecGamma .electricRingCurrent) := by
  simp [pecAlpha, pecBeta, pecGamma]

/-- Magnetic dipole PEC excitation `(1, -1, -1)` lies in the dominated non-solenoidal regime. -/
theorem isDominatedNonSolenoidalRegime_magneticDipole :
    IsDominatedNonSolenoidalRegime (pecAlpha .magneticDipole)
      (pecBeta .magneticDipole) (pecGamma .magneticDipole) := by
  simp [pecAlpha, pecBeta, pecGamma]

/-- Inductive gap PEC excitation `(1, -1, -1)` lies in the dominated non-solenoidal regime. -/
theorem isDominatedNonSolenoidalRegime_inductiveGap :
    IsDominatedNonSolenoidalRegime (pecAlpha .inductiveGap)
      (pecBeta .inductiveGap) (pecGamma .inductiveGap) := by
  simp [pecAlpha, pecBeta, pecGamma]

/-- Complete three-way regime classification across all seven PEC excitations in Table I. -/
theorem pecExcitation_trichotomy (e : PECExcitation) :
    IsEqualOrderFarFieldRegime (pecAlpha e) (pecBeta e) (pecGamma e) ∨
      IsBalancedComponentScaling (pecAlpha e) (pecBeta e) (pecGamma e) ∨
      IsDominatedNonSolenoidalRegime (pecAlpha e) (pecBeta e) (pecGamma e) := by
  cases e <;> simp [pecAlpha, pecBeta, pecGamma]

/-- Uniqueness of plane-wave excitation in Table I (Section I, line 108): among all seven
excitations in Table I, `PECExcitation.planeWave` is the unique excitation satisfying the
equal-order far-field cancellation condition $\alpha = \min(\beta, \gamma) + 1$. -/
theorem isEqualOrderFarFieldRegime_pecExcitation_iff (e : PECExcitation) :
    IsEqualOrderFarFieldRegime (pecAlpha e) (pecBeta e) (pecGamma e) ↔ e = .planeWave := by
  cases e <;> simp [pecAlpha, pecBeta, pecGamma]

/-- Uniqueness of plane-wave excitation on simply connected PEC scatterers ($\beta = \infty$,
where the harmonic component $\mathbf{j}^{\mathrm{H}}$ vanishes): `PECExcitation.planeWave`
remains the unique Table I excitation satisfying $\alpha = \min(\infty, \gamma) + 1$. -/
theorem isEqualOrderFarFieldRegimeTop_pecExcitation_simplyConnected_iff (e : PECExcitation) :
    IsEqualOrderFarFieldRegimeTop (pecAlpha e : WithTop ℤ) ⊤ (pecGamma e : WithTop ℤ) ↔
      e = .planeWave := by
  rw [isEqualOrderFarFieldRegimeTop_top_mid]
  cases e <;> simp [pecAlpha, pecGamma]

end TableI

end Papers.arxiv_2608_08314
