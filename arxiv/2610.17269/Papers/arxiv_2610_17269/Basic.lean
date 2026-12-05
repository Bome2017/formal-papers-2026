module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Schlesinger, Wolfgang Gatterbauer,
   Robin Walters, "Measuring Learned Equivariance: An Information Theoretic Approach",
   arXiv:2610.17269 (v1), https://arxiv.org/abs/2610.17269v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Normalized Mutual Information and Information-Theoretic Equivariance Testing

This module formalizes the information-theoretic definitions, equivariance definitions, and
discrete mutual-information equivariance criterion (`\mime`) from
Claire Schlesinger, Wolfgang Gatterbauer, and Robin Walters,
*Measuring Learned Equivariance: An Information Theoretic Approach* (`arXiv:2610.17269v1`).

## Main declarations

* `Papers.arxiv_2610_17269.normalizedMutualInfoRV` — normalized mutual information
  $\mathrm{NMI}_P(U, V) = \frac{2\, I_P(U; V)}{H_{P,\mathbb{R}}(U) + H_{P,\mathbb{R}}(V)}$ for
  finite discrete random variables.
* `Papers.arxiv_2610_17269.normalizedMutualInfoRV_eq_one_iff` — mutual determinism equivalence
  $\mathrm{NMI}_P(U, V) = 1 \iff H_{P,\mathbb{R}}(U \mid V) = H_{P,\mathbb{R}}(V \mid U) = 0$
  under non-degenerate joint entropy $0 < H_{P,\mathbb{R}}(U) + H_{P,\mathbb{R}}(V)$.
* `Papers.arxiv_2610_17269.IsEquivariantAt`, `Papers.arxiv_2610_17269.IsEquivariant`,
  `Papers.arxiv_2610_17269.IsInvariant`, `Papers.arxiv_2610_17269.equivarianceError` —
  pointwise and global $G$-equivariance, invariance, and squared equivariance error.
* `Papers.arxiv_2610_17269.mime_not_isEquivariantAt_of_lt_one` — necessity of maximal NMI for
  equivariance: if $\mathrm{NMI}_P(f(X), f(\rho_X(g) X)) < 1$, then $f$ is not $G$-equivariant
  at $g$.

## Source correspondence

* Section 3.1 (`iclr2027_conference.tex:289-306`, Equations 1–2): `normalizedMutualInfoRV`.
* Section 3.2 (`iclr2027_conference.tex:313-322`): `IsEquivariantAt`, `IsEquivariant`,
  `IsInvariant`, `equivarianceError`.
* Section 4.1 (`iclr2027_conference.tex:382-392`, Proposition 1):
  `mime_normalizedMutualInfoRV_eq_one_of_isEquivariantAt` and
  `mime_not_isEquivariantAt_of_lt_one`.
* Appendix A (`iclr2027_conference.tex:850-861`, Lemma 1 `lemma:mutual-determinism`):
  `condEntropyRVReal_eq_zero_of_normalizedMutualInfoRV_eq_one`,
  `normalizedMutualInfoRV_eq_one_of_condEntropyRVReal_eq_zero`, and
  `normalizedMutualInfoRV_eq_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory InformationTheory

namespace Papers.arxiv_2610_17269

section MutualInfoSymm

private lemma toReal_mutualInfoRV_comm {Ω X Y : Type*} [MeasurableSpace Ω]
    [Finite X] [Finite Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    (mutualInfoRV U V P).toReal = (mutualInfoRV V U P).toReal := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  rw [toReal_mutualInfoRV_eq_add_sub_joint hU hV, toReal_mutualInfoRV_eq_add_sub_joint hV hU]
  have hprod : shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVReal (fun ω ↦ (V ω, U ω)) P :=
    (shannonEntropyRVReal_comp_equiv (MeasurableEquiv.prodComm (α := X) (β := Y))
      (hU.prodMk hV)).symm
  linarith

end MutualInfoSymm

section NormalizedMutualInformation

variable {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSpace Y]

/-- Normalized mutual information
$\mathrm{NMI}_P(U, V) = \frac{2\, I_P(U; V)}{H_{P,\mathbb{R}}(U) + H_{P,\mathbb{R}}(V)}$
of two discrete random variables $U : \Omega \to X$ and $V : \Omega \to Y$ under a measure $P$. -/
noncomputable def normalizedMutualInfoRV (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  2 * (mutualInfoRV U V P).toReal /
    (shannonEntropyRVReal U P + shannonEntropyRVReal V P)

/-- Unfolding lemma for `normalizedMutualInfoRV`. -/
lemma normalizedMutualInfoRV_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    normalizedMutualInfoRV U V P =
      2 * (mutualInfoRV U V P).toReal /
        (shannonEntropyRVReal U P + shannonEntropyRVReal V P) := rfl

/-- Normalized mutual information is nonnegative on any probability space. -/
theorem normalizedMutualInfoRV_nonneg (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    0 ≤ normalizedMutualInfoRV U V P := by
  rw [normalizedMutualInfoRV_def]
  have hmi : 0 ≤ (mutualInfoRV U V P).toReal := ENNReal.toReal_nonneg
  have hU : 0 ≤ shannonEntropyRVReal U P := shannonEntropyReal_nonneg _
  have hV : 0 ≤ shannonEntropyRVReal V P := shannonEntropyReal_nonneg _
  positivity

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

/-- Twice the real-valued mutual information equals the sum of marginal entropies minus the sum
of both conditional entropies:
$2 I_P(U; V) = H_{P,\mathbb{R}}(U) + H_{P,\mathbb{R}}(V) -
(H_{P,\mathbb{R}}(U \mid V) + H_{P,\mathbb{R}}(V \mid U))$. -/
theorem two_mul_toReal_mutualInfoRV_eq_sub {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    2 * (mutualInfoRV U V P).toReal =
      shannonEntropyRVReal U P + shannonEntropyRVReal V P -
        (condEntropyRVReal U V P + condEntropyRVReal V U P) := by
  have h1 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV
  have h2 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV hU
  have hsymm := toReal_mutualInfoRV_comm hU hV
  linarith

/-- Normalized mutual information is symmetric in its two random variables. -/
theorem normalizedMutualInfoRV_symm {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    normalizedMutualInfoRV U V P = normalizedMutualInfoRV V U P := by
  simp only [normalizedMutualInfoRV_def, toReal_mutualInfoRV_comm hU hV,
    add_comm (shannonEntropyRVReal U P)]

/-- Normalized mutual information is bounded above by `1` on any probability space. -/
theorem normalizedMutualInfoRV_le_one {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    normalizedMutualInfoRV U V P ≤ 1 := by
  rw [normalizedMutualInfoRV_def, two_mul_toReal_mutualInfoRV_eq_sub hU hV]
  have hH : 0 ≤ shannonEntropyRVReal U P + shannonEntropyRVReal V P :=
    add_nonneg (shannonEntropyReal_nonneg _) (shannonEntropyReal_nonneg _)
  have hC : 0 ≤ condEntropyRVReal U V P + condEntropyRVReal V U P :=
    add_nonneg (condEntropyRVReal_nonneg U V P) (condEntropyRVReal_nonneg V U P)
  rcases eq_or_lt_of_le hH with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos]
    linarith

/-- If $\mathrm{NMI}_P(U, V) = 1$, then both conditional entropies $H_{P,\mathbb{R}}(U \mid V)$ and
$H_{P,\mathbb{R}}(V \mid U)$ vanish. -/
theorem condEntropyRVReal_eq_zero_of_normalizedMutualInfoRV_eq_one {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hnmi : normalizedMutualInfoRV U V P = 1) :
    condEntropyRVReal U V P = 0 ∧ condEntropyRVReal V U P = 0 := by
  rw [normalizedMutualInfoRV_def, two_mul_toReal_mutualInfoRV_eq_sub hU hV] at hnmi
  have hH : 0 ≤ shannonEntropyRVReal U P + shannonEntropyRVReal V P :=
    add_nonneg (shannonEntropyReal_nonneg _) (shannonEntropyReal_nonneg _)
  rcases eq_or_lt_of_le hH with hzero | hpos
  · rw [← hzero, div_zero] at hnmi
    norm_num at hnmi
  · rw [div_eq_one_iff_eq hpos.ne'] at hnmi
    have hsum : condEntropyRVReal U V P + condEntropyRVReal V U P = 0 := by linarith
    have hUV : 0 ≤ condEntropyRVReal U V P := condEntropyRVReal_nonneg U V P
    have hVU : 0 ≤ condEntropyRVReal V U P := condEntropyRVReal_nonneg V U P
    exact ⟨by linarith, by linarith⟩

/-- Conversely, if $H_{P,\mathbb{R}}(U) + H_{P,\mathbb{R}}(V) \neq 0$ and both conditional
entropies vanish, then $\mathrm{NMI}_P(U, V) = 1$. -/
theorem normalizedMutualInfoRV_eq_one_of_condEntropyRVReal_eq_zero {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hH : shannonEntropyRVReal U P + shannonEntropyRVReal V P ≠ 0)
    (hUV : condEntropyRVReal U V P = 0) (hVU : condEntropyRVReal V U P = 0) :
    normalizedMutualInfoRV U V P = 1 := by
  rw [normalizedMutualInfoRV_def, two_mul_toReal_mutualInfoRV_eq_sub hU hV, hUV, hVU,
    add_zero, sub_zero, div_self hH]

/-- **Mutual determinism characterization of maximal NMI** (Lemma 1): under non-degenerate
marginal entropy $0 < H_{P,\mathbb{R}}(U) + H_{P,\mathbb{R}}(V)$,
$\mathrm{NMI}_P(U, V) = 1 \iff H_{P,\mathbb{R}}(U \mid V) = 0 \land H_{P,\mathbb{R}}(V \mid U) = 0$.
-/
theorem normalizedMutualInfoRV_eq_one_iff {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hH : 0 < shannonEntropyRVReal U P + shannonEntropyRVReal V P) :
    normalizedMutualInfoRV U V P = 1 ↔
      condEntropyRVReal U V P = 0 ∧ condEntropyRVReal V U P = 0 :=
  ⟨condEntropyRVReal_eq_zero_of_normalizedMutualInfoRV_eq_one hU hV, fun ⟨hUV, hVU⟩ ↦
    normalizedMutualInfoRV_eq_one_of_condEntropyRVReal_eq_zero hU hV hH.ne' hUV hVU⟩

end NormalizedMutualInformation

section Equivariance

variable {G 𝒳 𝒴 : Type*}

/-- Pointwise equivariance of $f : \mathcal{X} \to \mathcal{Y}$ at $g \in G$ with respect to
actions $\rho_{\mathcal{X}}$ and $\rho_{\mathcal{Y}}$:
$f(\rho_{\mathcal{X}}(g)(x)) = \rho_{\mathcal{Y}}(g)(f(x))$ for all $x \in \mathcal{X}$. -/
def IsEquivariantAt (ρX : G → 𝒳 → 𝒳) (ρY : G → 𝒴 → 𝒴) (f : 𝒳 → 𝒴) (g : G) : Prop :=
  ∀ x : 𝒳, f (ρX g x) = ρY g (f x)

@[simp]
lemma isEquivariantAt_iff (ρX : G → 𝒳 → 𝒳) (ρY : G → 𝒴 → 𝒴) (f : 𝒳 → 𝒴) (g : G) :
    IsEquivariantAt ρX ρY f g ↔ ∀ x : 𝒳, f (ρX g x) = ρY g (f x) := Iff.rfl

/-- Global $G$-equivariance of $f : \mathcal{X} \to \mathcal{Y}$ with respect to
$\rho_{\mathcal{X}}$ and $\rho_{\mathcal{Y}}$: $f$ is equivariant at every $g \in G$. -/
def IsEquivariant (ρX : G → 𝒳 → 𝒳) (ρY : G → 𝒴 → 𝒴) (f : 𝒳 → 𝒴) : Prop :=
  ∀ g : G, IsEquivariantAt ρX ρY f g

@[simp]
lemma isEquivariant_iff (ρX : G → 𝒳 → 𝒳) (ρY : G → 𝒴 → 𝒴) (f : 𝒳 → 𝒴) :
    IsEquivariant ρX ρY f ↔ ∀ g : G, ∀ x : 𝒳, f (ρX g x) = ρY g (f x) := Iff.rfl

/-- $G$-invariance of $f : \mathcal{X} \to \mathcal{Y}$ as the special case of $G$-equivariance
with the trivial output action $\rho_{\mathcal{Y}}(g) = \mathrm{id}$. -/
def IsInvariant (ρX : G → 𝒳 → 𝒳) (f : 𝒳 → 𝒴) : Prop :=
  IsEquivariant ρX (fun _ y ↦ y) f

@[simp]
lemma isInvariant_iff (ρX : G → 𝒳 → 𝒳) (f : 𝒳 → 𝒴) :
    IsInvariant ρX f ↔ ∀ g : G, ∀ x : 𝒳, f (ρX g x) = f x := Iff.rfl

/-- Squared equivariance error $\|f(\rho_{\mathcal{X}}(g)(x)) - \rho_{\mathcal{Y}}(g)(f(x))\|^2$
at group element $g$ and input $x$. -/
noncomputable def equivarianceError [SeminormedAddCommGroup 𝒴]
    (ρX : G → 𝒳 → 𝒳) (ρY : G → 𝒴 → 𝒴) (f : 𝒳 → 𝒴) (g : G) (x : 𝒳) : ℝ :=
  ‖f (ρX g x) - ρY g (f x)‖ ^ 2

/-- Unfolding lemma for `equivarianceError`. -/
lemma equivarianceError_def [SeminormedAddCommGroup 𝒴]
    (ρX : G → 𝒳 → 𝒳) (ρY : G → 𝒴 → 𝒴) (f : 𝒳 → 𝒴) (g : G) (x : 𝒳) :
    equivarianceError ρX ρY f g x = ‖f (ρX g x) - ρY g (f x)‖ ^ 2 := rfl

/-- Squared equivariance error is always nonnegative. -/
theorem equivarianceError_nonneg [SeminormedAddCommGroup 𝒴]
    (ρX : G → 𝒳 → 𝒳) (ρY : G → 𝒴 → 𝒴) (f : 𝒳 → 𝒴) (g : G) (x : 𝒳) :
    0 ≤ equivarianceError ρX ρY f g x :=
  sq_nonneg _

/-- On a normed space, squared equivariance error vanishes at $(g, x)$ iff
$f(\rho_{\mathcal{X}}(g)(x)) = \rho_{\mathcal{Y}}(g)(f(x))$. -/
theorem equivarianceError_eq_zero_iff [NormedAddCommGroup 𝒴]
    (ρX : G → 𝒳 → 𝒳) (ρY : G → 𝒴 → 𝒴) (f : 𝒳 → 𝒴) (g : G) (x : 𝒳) :
    equivarianceError ρX ρY f g x = 0 ↔ f (ρX g x) = ρY g (f x) := by
  rw [equivarianceError_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- On a normed space, $f$ is equivariant at $g$ iff its squared equivariance error vanishes at
every $x \in \mathcal{X}$. -/
theorem isEquivariantAt_iff_equivarianceError_eq_zero [NormedAddCommGroup 𝒴]
    (ρX : G → 𝒳 → 𝒳) (ρY : G → 𝒴 → 𝒴) (f : 𝒳 → 𝒴) (g : G) :
    IsEquivariantAt ρX ρY f g ↔ ∀ x : 𝒳, equivarianceError ρX ρY f g x = 0 :=
  forall_congr' fun x ↦ (equivarianceError_eq_zero_iff ρX ρY f g x).symm

end Equivariance

section MIME

variable {Ω G 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [Group G]
  [MeasurableSpace 𝒳] [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

/-- If $f$ is $G$-equivariant at $g$ with respect to a group action on $\mathcal{Y}$ and $f(X)$
has positive Shannon entropy, then $\mathrm{NMI}_P(f(X), f(\rho_{\mathcal{X}}(g) X)) = 1$. -/
theorem mime_normalizedMutualInfoRV_eq_one_of_isEquivariantAt [MulAction G 𝒴]
    {ρX : G → 𝒳 → 𝒳} {f : 𝒳 → 𝒴} {g : G} {X : Ω → 𝒳} {P : Measure Ω}
    [IsProbabilityMeasure P] (hρX : Measurable (ρX g)) (hf : Measurable f)
    (hact : ∀ h : G, Measurable (fun y : 𝒴 ↦ h • y))
    (hX : AEMeasurable X P)
    (hH : 0 < shannonEntropyRVReal (f ∘ X) P)
    (heq : IsEquivariantAt ρX (fun h y ↦ h • y) f g) :
    normalizedMutualInfoRV (f ∘ X) (f ∘ ρX g ∘ X) P = 1 := by
  let Y : Ω → 𝒴 := f ∘ X
  let Y' : Ω → 𝒴 := f ∘ ρX g ∘ X
  have hY_meas : AEMeasurable Y P := hf.comp_aemeasurable hX
  have hY'_meas : AEMeasurable Y' P := hf.comp_aemeasurable (hρX.comp_aemeasurable hX)
  have hY'_eq : Y' = (fun y : 𝒴 ↦ g • y) ∘ Y := by
    ext ω
    exact heq (X ω)
  have hY_eq : Y = (fun y : 𝒴 ↦ g⁻¹ • y) ∘ Y' := by
    ext ω
    simp only [Function.comp_apply, Y, Y']
    rw [heq (X ω), inv_smul_smul]
  have hcond1 : condEntropyRVReal Y' Y P = 0 := by
    rw [hY'_eq]
    exact condEntropyRVReal_comp_self (hact g) hY_meas
  have hcond2 : condEntropyRVReal Y Y' P = 0 := by
    rw [hY_eq]
    exact condEntropyRVReal_comp_self (hact g⁻¹) hY'_meas
  have hsum_pos : 0 < shannonEntropyRVReal Y P + shannonEntropyRVReal Y' P :=
    add_pos_of_pos_of_nonneg hH (shannonEntropyReal_nonneg _)
  exact normalizedMutualInfoRV_eq_one_of_condEntropyRVReal_eq_zero
    hY_meas hY'_meas hsum_pos.ne' hcond2 hcond1

/-- **Necessity of maximal NMI for equivariance** (Proposition 1, `\mime`):
let $g \in G$ and suppose $f(X)$ has positive marginal entropy. If
$\mathrm{NMI}_P(f(X), f(\rho_{\mathcal{X}}(g) X)) < 1$, then $f$ is not $G$-equivariant at $g$. -/
theorem mime_not_isEquivariantAt_of_lt_one [MulAction G 𝒴]
    {ρX : G → 𝒳 → 𝒳} {f : 𝒳 → 𝒴} {g : G} {X : Ω → 𝒳} {P : Measure Ω}
    [IsProbabilityMeasure P] (hρX : Measurable (ρX g)) (hf : Measurable f)
    (hact : ∀ h : G, Measurable (fun y : 𝒴 ↦ h • y))
    (hX : AEMeasurable X P)
    (hH : 0 < shannonEntropyRVReal (f ∘ X) P)
    (hlt : normalizedMutualInfoRV (f ∘ X) (f ∘ ρX g ∘ X) P < 1) :
    ¬ IsEquivariantAt ρX (fun h y ↦ h • y) f g := by
  intro heq
  have h1 := mime_normalizedMutualInfoRV_eq_one_of_isEquivariantAt
    hρX hf hact hX hH heq
  linarith

end MIME

end Papers.arxiv_2610_17269
