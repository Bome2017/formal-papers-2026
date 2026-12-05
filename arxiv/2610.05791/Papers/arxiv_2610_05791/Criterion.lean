module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamdi Joudeh, Vincent Y. F. Tan, "On the
   Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity",
   arXiv:2610.05791 (v1), https://arxiv.org/abs/2610.05791. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05791.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section II: Inf-Convolution Criterion for $K_{\mathrm{DK}} = K_{\mathrm{O}}$ and Endpoint Line

Formalizes the foundational properties of the Dueck–Körner and Omura strong converse exponents from
Section I and the complete results and proofs of Section II of Hamdi Joudeh and Vincent Y. F. Tan,
*"On the Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity"*
(`arXiv:2610.05791v1`).

## Main results

- Section I (Basic properties of $K_{\mathrm{DK}}(R)$ and $K_{\mathrm{O}}(R)$):
  - `Papers.arxiv_2610_05791.channelMutualInfoNat_eq_pmfMutualInfo_channelJointPMF`:
    bridge between `channelMutualInfoNat P V` and `pmfMutualInfo (channelJointPMF P V)`.
  - `Papers.arxiv_2610_05791.coe_dueckKornerExponent`,
    `Papers.arxiv_2610_05791.dueckKornerExponent_nonneg`,
    `Papers.arxiv_2610_05791.omuraExponent_nonneg`,
    `Papers.arxiv_2610_05791.dueckKornerExponent_le_omuraExponent`:
    finiteness, nonnegativity, and the fundamental inequality
    $0 \le K_{\mathrm{DK}}(R) \le K_{\mathrm{O}}(R)$.
  - `Papers.arxiv_2610_05791.omuraExponent_mono`,
    `Papers.arxiv_2610_05791.dueckKornerExponent_mono`,
    `Papers.arxiv_2610_05791.dueckKornerExponent_sub_le`:
    monotonicity of $K_{\mathrm{O}}$ and $K_{\mathrm{DK}}$ and $1$-Lipschitz property of
    $K_{\mathrm{DK}}$.
- Section II (A Criterion for $K_{\mathrm{DK}} = K_{\mathrm{O}}$):
  - `Papers.arxiv_2610_05791.dueckKornerExponent_eq_iInf_omuraExponent`
    (Lemma 1):
    inf-convolution identity
    $K_{\mathrm{DK}}(R) = \min_{0 \le a \le R} \{ K_{\mathrm{O}}(a) + (R - a) \}$.
  - `Papers.arxiv_2610_05791.dueckKornerExponent_eq_omuraExponent_iff`
    (Proposition 1):
    $K_{\mathrm{DK}}(R) = K_{\mathrm{O}}(R) \iff
    \forall a \in [0, R],\; K_{\mathrm{O}}(R) \le K_{\mathrm{O}}(a) + R - a$.
  - `Papers.arxiv_2610_05791.forall_dueckKornerExponent_eq_omuraExponent_iff_lipschitz`:
    $K_{\mathrm{DK}}$ and $K_{\mathrm{O}}$ coincide on $[0, R]$ if and only if $K_{\mathrm{O}}$ is
    $1$-Lipschitz on $[0, R]$.
- Section II-B (Endpoint line and minimizer set $\mathcal{M}$):
  - `Papers.arxiv_2610_05791.mlMapInputPMF`, `Papers.arxiv_2610_05791.mlMapChannel`,
    `Papers.arxiv_2610_05791.mlMapPair_mem_mlMinimizerSet`,
    `Papers.arxiv_2610_05791.mlMinimizerSet_nonempty`:
    explicit construction of $(P_\phi, V_\phi) \in \mathcal{M}$ from any maximum-likelihood map
    $\phi : \mathcal{Y} \to \mathcal{X}$ with $I(P_\phi, V_\phi) = H(P_\phi)$, proving
    $\mathcal{M} \ne \emptyset$.
  - `Papers.arxiv_2610_05791.condKLDivReal_sub_channelMutualInfoNat`:
    $D(V \Vert W \mid P) - I(P, V) = -H(PV) - \sum_{x, y} P(x) V(y \mid x) \log W(y \mid x)$.
  - `Papers.arxiv_2610_05791.condKLDivReal_sub_channelMutualInfoNat_add_renyiCapacityInf`:
    exact KL-divergence decomposition
    $D(V \Vert W \mid P) - I(P, V) + C_\infty(W) = D(PV \Vert Q^\star) +
    \sum_{x, y} P(x) V(y \mid x) \log \frac{\max_{x'} W(y \mid x')}{W(y \mid x)}$.
  - `Papers.arxiv_2610_05791.neg_renyiCapacityInf_le_condKLDivReal_sub_channelMutualInfoNat`,
    `Papers.arxiv_2610_05791.condKLDivReal_sub_channelMutualInfoNat_eq_neg_renyiCapacityInf_iff`,
    `Papers.arxiv_2610_05791.endpoint_bound`,
    `Papers.arxiv_2610_05791.endpoint_bound_eq_iff_mem_mlMinimizerSet`
    (Lemma 2):
    $D(V \Vert W \mid P) - I(P, V) \ge -C_\infty(W)$ with equality if and only if
    $(P, V) \in \mathcal{M}$.
  - `channelMutualInfoNat_eq_condKLDivReal_add_renyiCapacityInf_of_mem_mlMinimizerSet`:
    $I(P, V) = D(V \Vert W \mid P) + C_\infty(W)$ for every $(P, V) \in \mathcal{M}$.
  - `Papers.arxiv_2610_05791.endpointLine_le_dueckKornerExponent`,
    `Papers.arxiv_2610_05791.coe_endpointLine_le_omuraExponent`:
    $K_\infty(R) \le K_{\mathrm{DK}}(R) \le K_{\mathrm{O}}(R)$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set
open PaperLib.InformationTheory (pmfMutualInfo pmfMutualInfo_def)

namespace Papers.arxiv_2610_05791

variable {X Y : Type*}

/-! ### Section I: Basic properties of $D(V \Vert W \mid P)$ and strong converse exponents -/

/-- Natural-base mutual information `channelMutualInfoNat P V` agrees with the joint-PMF mutual
information `pmfMutualInfo (channelJointPMF P V)`. -/
theorem channelMutualInfoNat_eq_pmfMutualInfo_channelJointPMF [Fintype X] [Fintype Y]
    (P : PMF X) (V : DiscreteChannel X Y) :
    channelMutualInfoNat P V = pmfMutualInfo (channelJointPMF P V) := by
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfMutualInfo_def,
    map_fst_channelJointPMF, map_snd_channelJointPMF, pmfShannonEntropyReal_channelJointPMF]
  ring

/-- Evaluated at $V = W$, the real Dueck–Körner objective equals $\max(0, R - I(P, W))$. -/
@[simp]
theorem dueckKornerObjReal_self [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) (P : PMF X) :
    dueckKornerObjReal W R P W = max 0 (R - channelMutualInfoNat P W) := by
  rw [dueckKornerObjReal_def, condKLDivReal_self, zero_add]

/-- Evaluated at $V = W$, the extended-real Dueck–Körner objective equals
$((\max(0, R - I(P, W)) : \mathbb{R}) : \mathrm{EReal})$. -/
@[simp]
theorem dueckKornerObj_self [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) (P : PMF X) :
    dueckKornerObj W R P W = ((max 0 (R - channelMutualInfoNat P W) : ℝ) : EReal) := by
  rw [dueckKornerObj_def, condKLDiv_self, zero_add]

/-- The real Dueck–Körner objective is nonnegative whenever `IsCondAbsCont P V W` holds. -/
theorem dueckKornerObjReal_nonneg [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} (R : ℝ) {P : PMF X} {V : DiscreteChannel X Y}
    (h : IsCondAbsCont P V W) :
    0 ≤ dueckKornerObjReal W R P V := by
  rw [dueckKornerObjReal_def]
  exact add_nonneg (condKLDivReal_nonneg h) (le_max_left 0 _)

/-- The extended-real Dueck–Körner objective is always nonnegative. -/
theorem dueckKornerObj_nonneg [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) (P : PMF X) (V : DiscreteChannel X Y) :
    0 ≤ dueckKornerObj W R P V := by
  rw [dueckKornerObj_def]
  exact add_nonneg (condKLDiv_nonneg P V W) (EReal.coe_nonneg.mpr (le_max_left 0 _))

/-- The infimum defining `dueckKornerExponent W R` is nonnegative in `EReal`. -/
theorem iInf_dueckKornerObj_nonneg [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    0 ≤ ⨅ PV : PMF X × DiscreteChannel X Y, dueckKornerObj W R PV.1 PV.2 :=
  le_iInf fun PV ↦ dueckKornerObj_nonneg W R PV.1 PV.2

/-- The infimum defining `dueckKornerExponent W R` is never `⊥`. -/
theorem iInf_dueckKornerObj_ne_bot [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    (⨅ PV : PMF X × DiscreteChannel X Y, dueckKornerObj W R PV.1 PV.2) ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (iInf_dueckKornerObj_nonneg W R)

/-- When `X` is nonempty, the infimum defining `dueckKornerExponent W R` is finite (`≠ ⊤`). -/
theorem iInf_dueckKornerObj_ne_top [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    (⨅ PV : PMF X × DiscreteChannel X Y, dueckKornerObj W R PV.1 PV.2) ≠ ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hle : (⨅ PV : PMF X × DiscreteChannel X Y, dueckKornerObj W R PV.1 PV.2) ≤
      dueckKornerObj W R (PMF.pure x₀) W :=
    iInf_le (fun PV : PMF X × DiscreteChannel X Y ↦ dueckKornerObj W R PV.1 PV.2)
      (PMF.pure x₀, W)
  rw [dueckKornerObj_self] at hle
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- Coercion of `dueckKornerExponent W R` to `EReal` equals the extended-real infimum over all
pairs $(P, V)$. -/
theorem coe_dueckKornerExponent [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    (dueckKornerExponent W R : EReal) =
      ⨅ PV : PMF X × DiscreteChannel X Y, dueckKornerObj W R PV.1 PV.2 := by
  rw [dueckKornerExponent_def,
    EReal.coe_toReal (iInf_dueckKornerObj_ne_top W R) (iInf_dueckKornerObj_ne_bot W R)]

/-- The Dueck–Körner strong converse exponent $K_{\mathrm{DK}}(R)$ is nonnegative. -/
theorem dueckKornerExponent_nonneg [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    0 ≤ dueckKornerExponent W R := by
  rw [dueckKornerExponent_def]
  exact EReal.toReal_nonneg (iInf_dueckKornerObj_nonneg W R)

/-- For every pair $(P, V)$, `(dueckKornerExponent W R : EReal) ≤ dueckKornerObj W R P V`. -/
theorem coe_dueckKornerExponent_le_dueckKornerObj [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) (P : PMF X) (V : DiscreteChannel X Y) :
    (dueckKornerExponent W R : EReal) ≤ dueckKornerObj W R P V := by
  rw [coe_dueckKornerExponent]
  exact iInf_le (fun PV : PMF X × DiscreteChannel X Y ↦ dueckKornerObj W R PV.1 PV.2) (P, V)

/-- When `IsCondAbsCont P V W` holds, `dueckKornerExponent W R ≤ dueckKornerObjReal W R P V`. -/
theorem dueckKornerExponent_le_dueckKornerObjReal [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} (R : ℝ) {P : PMF X} {V : DiscreteChannel X Y}
    (h : IsCondAbsCont P V W) :
    dueckKornerExponent W R ≤ dueckKornerObjReal W R P V := by
  have hle := coe_dueckKornerExponent_le_dueckKornerObj W R P V
  rw [dueckKornerObj_of_isCondAbsCont h] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- Omura's strong converse exponent $K_{\mathrm{O}}(R)$ is always nonnegative. -/
theorem omuraExponent_nonneg [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    0 ≤ omuraExponent W R := by
  rw [omuraExponent_def]
  exact le_iInf₂ fun PV _ ↦ condKLDiv_nonneg PV.1 PV.2 W

/-- Omura's strong converse exponent $K_{\mathrm{O}}(R)$ is never `⊥`. -/
theorem omuraExponent_ne_bot [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    omuraExponent W R ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (omuraExponent_nonneg W R)

/-- The real projection `omuraExponentReal W R` is nonnegative. -/
theorem omuraExponentReal_nonneg [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    0 ≤ omuraExponentReal W R := by
  rw [omuraExponentReal_def]
  exact EReal.toReal_nonneg (omuraExponent_nonneg W R)

/-- When `omuraExponent W R ≠ ⊤`, `(omuraExponentReal W R : EReal) = omuraExponent W R`. -/
theorem coe_omuraExponentReal [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} (h : omuraExponent W R ≠ ⊤) :
    (omuraExponentReal W R : EReal) = omuraExponent W R := by
  rw [omuraExponentReal_def, EReal.coe_toReal h (omuraExponent_ne_bot W R)]

/-- For any feasible pair $(P, V)$ with $R \le I(P, V)$, `omuraExponent W R ≤ condKLDiv P V W`. -/
theorem omuraExponent_le_condKLDiv [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {R : ℝ} {P : PMF X} {V : DiscreteChannel X Y}
    (hR : R ≤ channelMutualInfoNat P V) :
    omuraExponent W R ≤ condKLDiv P V W := by
  rw [omuraExponent_def]
  have hmem : (P, V) ∈ omuraFeasibleSet R := mem_omuraFeasibleSet_iff.mpr hR
  exact iInf₂_le (P, V) hmem

/-- For any feasible pair $(P, V)$ with $R \le I(P, V)$ and `IsCondAbsCont P V W`,
`omuraExponent W R ≤ (condKLDivReal P V W : EReal)`. -/
theorem omuraExponent_le_condKLDivReal [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {R : ℝ} {P : PMF X} {V : DiscreteChannel X Y}
    (hR : R ≤ channelMutualInfoNat P V) (h : IsCondAbsCont P V W) :
    omuraExponent W R ≤ (condKLDivReal P V W : EReal) := by
  rw [← condKLDiv_of_isCondAbsCont h]
  exact omuraExponent_le_condKLDiv W hR

/-- Fundamental comparison $K_{\mathrm{DK}}(R) \le K_{\mathrm{O}}(R)$ (Section I, line 142):
restricted to the feasible set $\{ (P, V) : I(P, V) \ge R \}$ of $K_{\mathrm{O}}(R)$, the rate
penalty $|R - I(P, V)|^+$ vanishes. -/
theorem dueckKornerExponent_le_omuraExponent [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    (dueckKornerExponent W R : EReal) ≤ omuraExponent W R := by
  rw [omuraExponent_def]
  refine le_iInf₂ fun PV hPV ↦ ?_
  have hR : R - channelMutualInfoNat PV.1 PV.2 ≤ 0 :=
    sub_nonpos.mpr (mem_omuraFeasibleSet_iff.mp hPV)
  have hmax : max 0 (R - channelMutualInfoNat PV.1 PV.2) = 0 := max_eq_left hR
  have hobj : dueckKornerObj W R PV.1 PV.2 = condKLDiv PV.1 PV.2 W := by
    rw [dueckKornerObj_def, hmax, EReal.coe_zero, add_zero]
  rw [← hobj]
  exact coe_dueckKornerExponent_le_dueckKornerObj W R PV.1 PV.2

/-- Omura's strong converse exponent $K_{\mathrm{O}}(R)$ is nondecreasing in the rate $R$. -/
theorem omuraExponent_mono [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    Monotone (omuraExponent W) := by
  intro R₁ R₂ hR
  rw [omuraExponent_def W R₂]
  refine le_iInf₂ fun PV hPV ↦ ?_
  exact omuraExponent_le_condKLDiv W (le_trans hR (mem_omuraFeasibleSet_iff.mp hPV))

/-- The Dueck–Körner strong converse exponent $K_{\mathrm{DK}}(R)$ is nondecreasing in the rate
$R$. -/
theorem dueckKornerExponent_mono [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    Monotone (dueckKornerExponent W) := by
  intro R₁ R₂ hR
  rw [← EReal.coe_le_coe_iff, coe_dueckKornerExponent, coe_dueckKornerExponent]
  refine le_iInf fun PV ↦ (iInf_le _ PV).trans ?_
  rw [dueckKornerObj_def, dueckKornerObj_def]
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (max_le_max_left 0 (sub_le_sub_right hR _)))

/-- The Dueck–Körner strong converse exponent $K_{\mathrm{DK}}$ has slope at most $1$: for
$R₁ \le R₂$, $K_{\mathrm{DK}}(R₂) \le K_{\mathrm{DK}}(R₁) + (R₂ - R₁)$. -/
theorem dueckKornerExponent_sub_le [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {R₁ R₂ : ℝ} (_h : R₁ ≤ R₂) :
    dueckKornerExponent W R₂ ≤ dueckKornerExponent W R₁ + (R₂ - R₁) := by
  suffices hle : ((dueckKornerExponent W R₂ - (R₂ - R₁) : ℝ) : EReal) ≤
      (dueckKornerExponent W R₁ : EReal) by
    linarith [EReal.coe_le_coe_iff.mp hle]
  rw [coe_dueckKornerExponent]
  refine le_iInf fun PV ↦ ?_
  by_cases hA : IsCondAbsCont PV.1 PV.2 W
  · rw [dueckKornerObj_of_isCondAbsCont hA, EReal.coe_le_coe_iff]
    have h₂ := dueckKornerExponent_le_dueckKornerObjReal R₂ hA
    rw [dueckKornerObjReal_def] at h₂ ⊢
    have hmax : max 0 (R₂ - channelMutualInfoNat PV.1 PV.2) ≤
        max 0 (R₁ - channelMutualInfoNat PV.1 PV.2) + (R₂ - R₁) := by
      refine max_le ?_ ?_
      · linarith [le_max_left 0 (R₁ - channelMutualInfoNat PV.1 PV.2)]
      · linarith [le_max_right 0 (R₁ - channelMutualInfoNat PV.1 PV.2)]
    linarith
  · rw [dueckKornerObj_of_not_isCondAbsCont hA]
    exact le_top

/-! ### Section II: Inf-convolution Lemma 1 and Proposition 1 -/

/-- **Lemma 1**:
For every $R \ge 0$, the Dueck–Körner strong converse exponent is the inf-convolution of Omura's
strong converse exponent with the unit-slope linear function:
$$K_{\mathrm{DK}}(R) = \min_{0 \le a \le R} \{ K_{\mathrm{O}}(a) + (R - a) \}.$$ -/
theorem dueckKornerExponent_eq_iInf_omuraExponent [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {R : ℝ} (hR : 0 ≤ R) :
    (dueckKornerExponent W R : EReal) =
      ⨅ a ∈ Set.Icc 0 R, (omuraExponent W a + ((R - a : ℝ) : EReal)) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun a ha ↦ ?_
    have hsub_le : ((dueckKornerExponent W R - (R - a) : ℝ) : EReal) ≤ omuraExponent W a := by
      rw [omuraExponent_def]
      refine le_iInf₂ fun PV hPV ↦ ?_
      by_cases hA : IsCondAbsCont PV.1 PV.2 W
      · rw [condKLDiv_of_isCondAbsCont hA, EReal.coe_le_coe_iff]
        have hDK := dueckKornerExponent_le_dueckKornerObjReal R hA
        rw [dueckKornerObjReal_def] at hDK
        have hI : a ≤ channelMutualInfoNat PV.1 PV.2 := mem_omuraFeasibleSet_iff.mp hPV
        have hmax : max 0 (R - channelMutualInfoNat PV.1 PV.2) ≤ R - a :=
          max_le (sub_nonneg.mpr ha.2) (sub_le_sub_left hI R)
        linarith
      · rw [condKLDiv_of_not_isCondAbsCont hA]
        exact le_top
    calc
      (dueckKornerExponent W R : EReal) =
          ((dueckKornerExponent W R - (R - a) : ℝ) : EReal) + ((R - a : ℝ) : EReal) := by
        rw [← EReal.coe_add, sub_add_cancel]
      _ ≤ omuraExponent W a + ((R - a : ℝ) : EReal) :=
        add_le_add hsub_le le_rfl
  · rw [coe_dueckKornerExponent]
    refine le_iInf fun PV ↦ ?_
    let a : ℝ := min (channelMutualInfoNat PV.1 PV.2) R
    have ha : a ∈ Set.Icc 0 R :=
      ⟨le_min (channelMutualInfoNat_nonneg PV.1 PV.2) hR, min_le_right _ R⟩
    have hmax : max 0 (R - channelMutualInfoNat PV.1 PV.2) = R - a := by
      dsimp only [a]
      rcases le_total (channelMutualInfoNat PV.1 PV.2) R with hle | hge
      · rw [min_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]
      · rw [min_eq_right hge, sub_self, max_eq_left (sub_nonpos.mpr hge)]
    calc
      (⨅ a' ∈ Set.Icc 0 R, (omuraExponent W a' + ((R - a' : ℝ) : EReal))) ≤
          omuraExponent W a + ((R - a : ℝ) : EReal) :=
        iInf₂_le a ha
      _ ≤ condKLDiv PV.1 PV.2 W + ((R - a : ℝ) : EReal) :=
        add_le_add (omuraExponent_le_condKLDiv W (min_le_left _ R)) le_rfl
      _ = dueckKornerObj W R PV.1 PV.2 := by
        rw [dueckKornerObj_def, hmax]

/-- **Proposition 1**:
For every $R \ge 0$, $K_{\mathrm{DK}}(R) = K_{\mathrm{O}}(R)$ if and only if
$K_{\mathrm{O}}(R) \le K_{\mathrm{O}}(a) + R - a$ for all $a \in [0, R]$. -/
theorem dueckKornerExponent_eq_omuraExponent_iff [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {R : ℝ} (hR : 0 ≤ R) :
    (dueckKornerExponent W R : EReal) = omuraExponent W R ↔
      ∀ a ∈ Set.Icc 0 R, omuraExponent W R ≤ omuraExponent W a + ((R - a : ℝ) : EReal) := by
  rw [dueckKornerExponent_eq_iInf_omuraExponent W hR]
  refine ⟨fun hEq a ha ↦ ?_, fun hle ↦ ?_⟩
  · rw [← hEq]
    exact iInf₂_le a ha
  · refine le_antisymm ?_ (le_iInf₂ hle)
    rw [← dueckKornerExponent_eq_iInf_omuraExponent W hR]
    exact dueckKornerExponent_le_omuraExponent W R

/-- **Interval $1$-Lipschitz characterization** (Section II, prose following Proposition 1,
line 241): for every $R$, $K_{\mathrm{DK}}$ and $K_{\mathrm{O}}$ coincide on the initial
interval $[0, R]$ if and only if $K_{\mathrm{O}}$ is $1$-Lipschitz on $[0, R]$. -/
theorem forall_dueckKornerExponent_eq_omuraExponent_iff_lipschitz
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    (∀ r ∈ Set.Icc 0 R, (dueckKornerExponent W r : EReal) = omuraExponent W r) ↔
      ∀ a b, 0 ≤ a → a ≤ b → b ≤ R →
        omuraExponent W b ≤ omuraExponent W a + ((b - a : ℝ) : EReal) := by
  refine ⟨fun h a b ha hab hbR ↦ ?_, fun hlip r hr ↦ ?_⟩
  · have hb0 : 0 ≤ b := le_trans ha hab
    have hEq := h b ⟨hb0, hbR⟩
    exact (dueckKornerExponent_eq_omuraExponent_iff W hb0).mp hEq a ⟨ha, hab⟩
  · rw [dueckKornerExponent_eq_omuraExponent_iff W hr.1]
    intro a ha
    exact hlip a r ha.1 ha.2 hr.2

/-! ### Section II-B: ML-map minimizer construction and $\mathcal{M} \ne \emptyset$ -/

/-- Input distribution $P_\phi := \phi_\# Q^\star$ induced by pushing the optimal output
distribution $Q^\star$ forward along a map $\phi : \mathcal{Y} \to \mathcal{X}$
(Section II-B, `main.tex:330`, and Section III-B, `main.tex:500-505`). -/
def mlMapInputPMF [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) (φ : Y → X) : PMF X :=
  (optimalOutputPMF W).map φ

/-- Definitional unfolding of `mlMapInputPMF`. -/
lemma mlMapInputPMF_def [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) (φ : Y → X) :
    mlMapInputPMF W φ = (optimalOutputPMF W).map φ := by rfl

/-- Reverse conditional channel $V_\phi(\cdot \mid x)$ associated with $\phi : \mathcal{Y} \to
\mathcal{X}$: when $P_\phi(x) \ne 0$, $V_\phi(\cdot \mid x)$ is the fiber conditional distribution
`((optimalOutputPMF W).fiberCond φ x hx)` supported on $\phi^{-1}(\{x\})$; when $P_\phi(x) = 0$, it
defaults to $Q^\star$ (Section II-B, `main.tex:330`). -/
def mlMapChannel [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (φ : Y → X) : DiscreteChannel X Y :=
  fun x ↦
    @dite (PMF Y) ((optimalOutputPMF W).map φ x ≠ 0) (Classical.propDecidable _)
      (fun hx ↦ (optimalOutputPMF W).fiberCond φ x hx)
      (fun _ ↦ optimalOutputPMF W)

/-- Definitional unfolding of `mlMapChannel`. -/
lemma mlMapChannel_def [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (φ : Y → X) :
    mlMapChannel W φ =
      fun x ↦
        @dite (PMF Y) ((optimalOutputPMF W).map φ x ≠ 0) (Classical.propDecidable _)
          (fun hx ↦ (optimalOutputPMF W).fiberCond φ x hx)
          (fun _ ↦ optimalOutputPMF W) := by rfl

/-- Joint probability identity $P_\phi(x) V_\phi(y \mid x) = Q^\star(y) \mathbf{1}\{\phi(y) = x\}$
in `ℝ≥0∞` (Section II-B, `main.tex:330`). -/
theorem mlMapInputPMF_mul_mlMapChannel_apply [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (φ : Y → X) (x : X) (y : Y) :
    mlMapInputPMF W φ x * mlMapChannel W φ x y =
      (φ ⁻¹' {x}).indicator (optimalOutputPMF W) y := by
  classical
  rw [mlMapInputPMF_def, mlMapChannel_def]
  dsimp only
  split_ifs with hx
  · rw [PMF.fiberCond_apply, mul_comm ((optimalOutputPMF W).map φ x), mul_assoc,
      ENNReal.inv_mul_cancel hx (((optimalOutputPMF W).map φ).apply_ne_top x), mul_one]
  · push Not at hx
    rw [hx, zero_mul, Eq.comm, Set.indicator_apply_eq_zero]
    intro hy
    have hmap := hx
    rw [PMF.map_apply, tsum_fintype] at hmap
    have hy' : x = φ y := (Set.mem_singleton_iff.mp hy).symm
    have hle : optimalOutputPMF W y ≤
        ∑ y' : Y, if x = φ y' then optimalOutputPMF W y' else 0 := by
      simpa [hy'] using
        Finset.single_le_sum
          (f := fun y' : Y ↦ if x = φ y' then optimalOutputPMF W y' else 0)
          (fun _ _ ↦ zero_le) (Finset.mem_univ y)
    exact le_antisymm (hle.trans_eq hmap) zero_le

/-- Real joint probability identity
$(P_\phi(x))_{\mathbb{R}} (V_\phi(y \mid x))_{\mathbb{R}} =
\mathbf{1}\{\phi(y) = x\} (Q^\star(y))_{\mathbb{R}}$. -/
theorem toReal_mlMapInputPMF_mul_toReal_mlMapChannel [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (φ : Y → X) (x : X) (y : Y) :
    (mlMapInputPMF W φ x).toReal * (mlMapChannel W φ x y).toReal =
      ({y' : Y | φ y' = x}.indicator (fun y' ↦ (optimalOutputPMF W y').toReal) y) := by
  rw [← ENNReal.toReal_mul, mlMapInputPMF_mul_mlMapChannel_apply]
  by_cases hy : φ y = x
  · simp [hy]
  · simp [hy]

/-- Real probability mass of `mlMapInputPMF W φ x` as a fiber sum of `optimalOutputPMF W`. -/
theorem toReal_mlMapInputPMF_apply [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (φ : Y → X) (x : X) :
    (mlMapInputPMF W φ x).toReal =
      ∑ y : Y, ({y' : Y | φ y' = x}.indicator (fun y' ↦ (optimalOutputPMF W y').toReal) y) := by
  have hmul : (mlMapInputPMF W φ x).toReal =
      (mlMapInputPMF W φ x).toReal * ∑ y : Y, (mlMapChannel W φ x y).toReal := by
    rw [PMF.sum_toReal_eq_one, mul_one]
  rw [hmul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ toReal_mlMapInputPMF_mul_toReal_mlMapChannel W φ x y

/-- Real probability mass of `mlMapInputPMF W φ x` in terms of `colMax W` (Section III-B,
`main.tex:500-505`). -/
theorem toReal_mlMapInputPMF_eq_exp_mul_sum [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (φ : Y → X) (x : X) :
    (mlMapInputPMF W φ x).toReal =
      Real.exp (-renyiCapacityInf W) *
        ∑ y : Y, ({y' : Y | φ y' = x}.indicator (colMax W) y) := by
  rw [toReal_mlMapInputPMF_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : φ y = x
  · have hmem : y ∈ {y' : Y | φ y' = x} := hy
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, toReal_optimalOutputPMF_apply]
  · have hmem : y ∉ {y' : Y | φ y' = x} := hy
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]

/-- The output distribution of `(mlMapInputPMF W φ, mlMapChannel W φ)` is `optimalOutputPMF W`. -/
@[simp]
theorem channelOutputPMF_mlMapInputPMF_mlMapChannel [Finite X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (φ : Y → X) :
    channelOutputPMF (mlMapInputPMF W φ) (mlMapChannel W φ) = optimalOutputPMF W := by
  cases nonempty_fintype X
  ext y
  rw [channelOutputPMF_apply_fintype]
  simp_rw [mlMapInputPMF_mul_mlMapChannel_apply]
  rw [Finset.sum_eq_single (φ y)]
  · simp
  · intro x _ hx
    exact Set.indicator_of_notMem (by simpa [eq_comm] using hx) _
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (φ y)))

/-- The mutual information of `(mlMapInputPMF W φ, mlMapChannel W φ)` equals the input Shannon
entropy `pmfShannonEntropyReal (mlMapInputPMF W φ)` (since $\phi(Y) = X$ under $(P_\phi, V_\phi)$,
so $H(X \mid Y) = 0$). -/
theorem channelMutualInfoNat_mlMapInputPMF_mlMapChannel [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (φ : Y → X) :
    channelMutualInfoNat (mlMapInputPMF W φ) (mlMapChannel W φ) =
      pmfShannonEntropyReal (mlMapInputPMF W φ) := by
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    channelOutputPMF_mlMapInputPMF_mlMapChannel,
    pmfShannonEntropyReal_grouping (optimalOutputPMF W) φ]
  have hsum : (∑ x : X, (mlMapInputPMF W φ x).toReal *
      pmfShannonEntropyReal (mlMapChannel W φ x)) =
      ∑ x : X, if hx : (optimalOutputPMF W).map φ x ≠ 0 then
        ((optimalOutputPMF W).map φ x).toReal *
          pmfShannonEntropyReal ((optimalOutputPMF W).fiberCond φ x hx)
      else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mlMapInputPMF_def, mlMapChannel_def]
    dsimp only
    split_ifs with hx
    · rfl
    · push Not at hx
      simp [hx]
  rw [hsum, mlMapInputPMF_def, add_sub_cancel_right]

/-- For any maximum-likelihood map $\phi : \mathcal{Y} \to \mathcal{X}$ (`IsMLMap W φ`), the
induced pair `(mlMapInputPMF W φ, mlMapChannel W φ)` belongs to `mlMinimizerSet W`
(Section II-B, `main.tex:330`). -/
theorem mlMapPair_mem_mlMinimizerSet [Finite X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {φ : Y → X} (hφ : IsMLMap W φ) :
    (mlMapInputPMF W φ, mlMapChannel W φ) ∈ mlMinimizerSet W := by
  rw [mem_mlMinimizerSet_iff]
  refine ⟨channelOutputPMF_mlMapInputPMF_mlMapChannel W φ, fun x y hpos ↦ ?_⟩
  rw [toReal_mlMapInputPMF_mul_toReal_mlMapChannel] at hpos
  have hy : φ y = x := by
    by_contra hne
    simp [hne] at hpos
  rw [← hy, mem_mlOutputs_iff]
  exact isMLMap_iff.mp hφ y

/-- The endpoint-line minimizer set $\mathcal{M}$ is nonempty on any finite nonempty input alphabet
`X` (Section II-B, `main.tex:330`). -/
theorem mlMinimizerSet_nonempty [Finite X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    (mlMinimizerSet W).Nonempty := by
  obtain ⟨φ, hφ⟩ := exists_isMLMap W
  exact ⟨(mlMapInputPMF W φ, mlMapChannel W φ), mlMapPair_mem_mlMinimizerSet hφ⟩

/-! ### Section II-B: KL decomposition and Lemma 2 -/

/-- Zero characterization of `discreteKLDiv` between real probability mass functions of two PMFs
`P` and `Q` on a finite type `Y` when `supp(P) ⊆ supp(Q)`. -/
theorem discreteKLDiv_toReal_eq_zero_iff [Fintype Y] {P Q : PMF Y}
    (hsupp : ∀ y : Y, (Q y).toReal = 0 → (P y).toReal = 0) :
    discreteKLDiv (fun y ↦ (P y).toReal) (fun y ↦ (Q y).toReal) = 0 ↔ P = Q := by
  refine ⟨fun hkl ↦ ?_, fun hEq ↦ by rw [hEq, discreteKLDiv_self]⟩
  classical
  let term : Y → ℝ := fun y ↦
    if (Q y).toReal = 0 then 0 else (Q y).toReal * klFun ((P y).toReal / (Q y).toReal)
  have hterm_eq : ∀ y : Y,
      term y = (P y).toReal * Real.log ((P y).toReal / (Q y).toReal) -
        (P y).toReal + (Q y).toReal := fun y ↦ by
    dsimp only [term]
    by_cases hqy : (Q y).toReal = 0
    · simp [hqy, hsupp y hqy]
    · simp only [hqy, ↓reduceIte, klFun_apply]
      field_simp [hqy]
      ring
  have hterm_nn : ∀ y ∈ (Finset.univ : Finset Y), 0 ≤ term y := fun y _ ↦ by
    dsimp only [term]
    split_ifs with hqy
    · exact le_rfl
    · exact mul_nonneg ENNReal.toReal_nonneg
        (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  have hsum_zero : ∑ y : Y, term y = 0 := by
    have hsum_eq : ∑ y : Y, term y =
        (∑ y : Y, (P y).toReal * Real.log ((P y).toReal / (Q y).toReal)) -
          (∑ y : Y, (P y).toReal) + ∑ y : Y, (Q y).toReal := by
      simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum_eq, ← discreteKLDiv_eq_sum, hkl, PMF.sum_toReal_eq_one P, PMF.sum_toReal_eq_one Q]
    ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
  ext y
  have htoReal : (P y).toReal = (Q y).toReal := by
    by_cases hqy : (Q y).toReal = 0
    · rw [hqy, hsupp y hqy]
    · have hy0 := hall y (Finset.mem_univ y)
      dsimp only [term] at hy0
      simp only [hqy, ↓reduceIte, mul_eq_zero, false_or] at hy0
      exact (div_eq_one_iff_eq hqy).mp
        ((klFun_eq_zero_iff (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mp hy0)
  rw [← ENNReal.ofReal_toReal (P.apply_ne_top y), ← ENNReal.ofReal_toReal (Q.apply_ne_top y),
    htoReal]

/-- Expansion of `condKLDivReal P V W` in terms of conditional Shannon entropy and cross-entropy
when `IsCondAbsCont P V W` holds. -/
theorem condKLDivReal_eq_neg_sum_entropy_sub [Fintype X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y} (h : IsCondAbsCont P V W) :
    condKLDivReal P V W =
      -(∑ x : X, (P x).toReal * pmfShannonEntropyReal (V x)) -
        ∑ x : X, ∑ y : Y, (P x).toReal * (V x y).toReal * Real.log (W x y).toReal := by
  rw [condKLDivReal_def]
  have hpoint : ∀ x : X,
      (P x).toReal * discreteKLDiv (fun y ↦ (V x y).toReal) (fun y ↦ (W x y).toReal) =
        -((P x).toReal * pmfShannonEntropyReal (V x)) -
          ∑ y : Y, (P x).toReal * (V x y).toReal * Real.log (W x y).toReal := fun x ↦ by
    rw [discreteKLDiv_eq_sum, pmfShannonEntropyReal_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hPx : P x = 0
    · simp [hPx]
    · by_cases hVy : V x y = 0
      · simp [hVy]
      · have hWy : W x y ≠ 0 := isCondAbsCont_iff.mp h x y hPx hVy
        have hVpos : (V x y).toReal ≠ 0 :=
          (ENNReal.toReal_pos hVy ((V x).apply_ne_top y)).ne'
        have hWpos : (W x y).toReal ≠ 0 :=
          (ENNReal.toReal_pos hWy ((W x).apply_ne_top y)).ne'
        rw [Real.log_div hVpos hWpos, Real.negMulLog]
        ring
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-- **Section II-B difference identity** (`\label{eq:g_expression}`, `main.tex:347`):
When `IsCondAbsCont P V W` holds,
$$D(V \Vert W \mid P) - I(P, V) = -H(PV) - \sum_{x, y} P(x) V(y \mid x) \log W(y \mid x).$$ -/
theorem condKLDivReal_sub_channelMutualInfoNat [Fintype X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y} (h : IsCondAbsCont P V W) :
    condKLDivReal P V W - channelMutualInfoNat P V =
      -pmfShannonEntropyReal (channelOutputPMF P V) -
        ∑ x : X, ∑ y : Y, (P x).toReal * (V x y).toReal * Real.log (W x y).toReal := by
  rw [condKLDivReal_eq_neg_sum_entropy_sub h, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
  ring

/-- When `IsCondAbsCont P V W` holds and `(P x).toReal * (V x y).toReal > 0`, both
`(W x y).toReal` and `colMax W y` are strictly positive. -/
theorem toReal_apply_pos_and_colMax_pos_of_isCondAbsCont
    {P : PMF X} {V W : DiscreteChannel X Y} (h : IsCondAbsCont P V W)
    {x : X} {y : Y} (hpos : 0 < (P x).toReal * (V x y).toReal) :
    0 < (W x y).toReal ∧ 0 < colMax W y := by
  have hPx : P x ≠ 0 := by
    intro h0
    simp [h0] at hpos
  have hVy : V x y ≠ 0 := by
    intro h0
    simp [h0] at hpos
  have hWpos : 0 < (W x y).toReal :=
    ENNReal.toReal_pos (isCondAbsCont_iff.mp h x y hPx hVy) ((W x).apply_ne_top y)
  exact ⟨hWpos, lt_of_lt_of_le hWpos (toReal_apply_le_colMax W x y)⟩

/-- When `IsCondAbsCont P V W` holds, the output distribution `channelOutputPMF P V` is absolutely
continuous with respect to `optimalOutputPMF W`. -/
theorem toReal_channelOutputPMF_eq_zero_of_toReal_optimalOutputPMF_eq_zero
    [Finite X] [Nonempty X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y} (h : IsCondAbsCont P V W)
    (y : Y) (hQ : (optimalOutputPMF W y).toReal = 0) :
    (channelOutputPMF P V y).toReal = 0 := by
  cases nonempty_fintype X
  rw [toReal_optimalOutputPMF_apply, mul_eq_zero,
    or_iff_right (Real.exp_pos (-renyiCapacityInf W)).ne'] at hQ
  rw [toReal_channelOutputPMF_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_contra hne
  have hpos : 0 < (P x).toReal * (V x y).toReal :=
    lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm hne)
  have hcol := (toReal_apply_pos_and_colMax_pos_of_isCondAbsCont h hpos).2
  linarith

/-- **Decomposed KL difference identity** (Section II-B, proof of Lemma 2):
when `IsCondAbsCont P V W` holds,
$$D(V \Vert W \mid P) - I(P, V) + C_\infty(W) =
D(PV \Vert Q^\star) +
\sum_{x, y} P(x) V(y \mid x) \log \frac{\max_{x'} W(y \mid x')}{W(y \mid x)}.$$ -/
theorem condKLDivReal_sub_channelMutualInfoNat_add_renyiCapacityInf
    [Fintype X] [Nonempty X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y} (h : IsCondAbsCont P V W) :
    condKLDivReal P V W - channelMutualInfoNat P V + renyiCapacityInf W =
      discreteKLDiv (fun y ↦ (channelOutputPMF P V y).toReal)
        (fun y ↦ (optimalOutputPMF W y).toReal) +
        ∑ x : X, ∑ y : Y,
          (P x).toReal * (V x y).toReal * Real.log (colMax W y / (W x y).toReal) := by
  have hKL : discreteKLDiv (fun y ↦ (channelOutputPMF P V y).toReal)
      (fun y ↦ (optimalOutputPMF W y).toReal) =
      -pmfShannonEntropyReal (channelOutputPMF P V) + renyiCapacityInf W -
        ∑ x : X, ∑ y : Y, (P x).toReal * (V x y).toReal * Real.log (colMax W y) := by
    have hpoint : ∀ y : Y,
        (channelOutputPMF P V y).toReal *
          Real.log ((channelOutputPMF P V y).toReal / (optimalOutputPMF W y).toReal) =
          -Real.negMulLog (channelOutputPMF P V y).toReal +
            (channelOutputPMF P V y).toReal * renyiCapacityInf W -
            (channelOutputPMF P V y).toReal * Real.log (colMax W y) := fun y ↦ by
      by_cases hQy : (channelOutputPMF P V y).toReal = 0
      · simp [hQy]
      · have hQstar : (optimalOutputPMF W y).toReal ≠ 0 :=
          mt (toReal_channelOutputPMF_eq_zero_of_toReal_optimalOutputPMF_eq_zero h y) hQy
        have hcol : colMax W y ≠ 0 := by
          rw [toReal_optimalOutputPMF_apply] at hQstar
          exact right_ne_zero_of_mul hQstar
        rw [Real.log_div hQy hQstar, toReal_optimalOutputPMF_apply,
          Real.log_mul (Real.exp_pos _).ne' hcol, Real.log_exp, Real.negMulLog]
        ring
    have hsum_comm : (∑ y : Y, (channelOutputPMF P V y).toReal * Real.log (colMax W y)) =
        ∑ x : X, ∑ y : Y, (P x).toReal * (V x y).toReal * Real.log (colMax W y) := by
      simp_rw [toReal_channelOutputPMF_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [discreteKLDiv_eq_sum]
    simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← pmfShannonEntropyReal_def, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one (channelOutputPMF P V), one_mul, hsum_comm]
  have hlog_div : (∑ x : X, ∑ y : Y,
      (P x).toReal * (V x y).toReal * Real.log (colMax W y / (W x y).toReal)) =
      (∑ x : X, ∑ y : Y, (P x).toReal * (V x y).toReal * Real.log (colMax W y)) -
        ∑ x : X, ∑ y : Y, (P x).toReal * (V x y).toReal * Real.log (W x y).toReal := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hPV0 : (P x).toReal * (V x y).toReal = 0
    · simp [hPV0]
    · have hpos : 0 < (P x).toReal * (V x y).toReal :=
        lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm hPV0)
      obtain ⟨hWpos, hcolPos⟩ := toReal_apply_pos_and_colMax_pos_of_isCondAbsCont h hpos
      rw [Real.log_div hcolPos.ne' hWpos.ne']
      ring
  rw [condKLDivReal_sub_channelMutualInfoNat h, hKL, hlog_div]
  ring

/-- **Lemma 2 (Real lower bound)**:
when `IsCondAbsCont P V W` holds, $D(V \Vert W \mid P) - I(P, V) \ge -C_\infty(W)$. -/
theorem neg_renyiCapacityInf_le_condKLDivReal_sub_channelMutualInfoNat
    [Fintype X] [Nonempty X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y} (h : IsCondAbsCont P V W) :
    -renyiCapacityInf W ≤ condKLDivReal P V W - channelMutualInfoNat P V := by
  suffices h0 : 0 ≤ condKLDivReal P V W - channelMutualInfoNat P V + renyiCapacityInf W by
    linarith
  rw [condKLDivReal_sub_channelMutualInfoNat_add_renyiCapacityInf h]
  refine add_nonneg ?_ ?_
  · exact discreteKLDiv_nonneg
      (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ ENNReal.toReal_nonneg)
      (PMF.sum_toReal_eq_one (channelOutputPMF P V))
      (PMF.sum_toReal_eq_one (optimalOutputPMF W))
      (toReal_channelOutputPMF_eq_zero_of_toReal_optimalOutputPMF_eq_zero h)
  · refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
    by_cases hPV0 : (P x).toReal * (V x y).toReal = 0
    · simp [hPV0]
    · have hpos : 0 < (P x).toReal * (V x y).toReal :=
        lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm hPV0)
      have hWpos := (toReal_apply_pos_and_colMax_pos_of_isCondAbsCont h hpos).1
      have hdiv : 1 ≤ colMax W y / (W x y).toReal :=
        (one_le_div hWpos).mpr (toReal_apply_le_colMax W x y)
      exact mul_nonneg hpos.le (Real.log_nonneg hdiv)

/-- **Lemma 2 (Real equality characterization)**: when `IsCondAbsCont P V W` holds,
$D(V \Vert W \mid P) - I(P, V) = -C_\infty(W)$ if and only if $(P, V) \in \mathcal{M}$. -/
theorem condKLDivReal_sub_channelMutualInfoNat_eq_neg_renyiCapacityInf_iff
    [Fintype X] [Nonempty X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y} (h : IsCondAbsCont P V W) :
    condKLDivReal P V W - channelMutualInfoNat P V = -renyiCapacityInf W ↔
      (P, V) ∈ mlMinimizerSet W := by
  have heq_zero :
      (condKLDivReal P V W - channelMutualInfoNat P V = -renyiCapacityInf W) ↔
        condKLDivReal P V W - channelMutualInfoNat P V + renyiCapacityInf W = 0 :=
    ⟨fun h1 ↦ by linarith, fun h2 ↦ by linarith⟩
  rw [heq_zero, condKLDivReal_sub_channelMutualInfoNat_add_renyiCapacityInf h]
  have hD1_nn : 0 ≤ discreteKLDiv (fun y ↦ (channelOutputPMF P V y).toReal)
      (fun y ↦ (optimalOutputPMF W y).toReal) :=
    discreteKLDiv_nonneg
      (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ ENNReal.toReal_nonneg)
      (PMF.sum_toReal_eq_one (channelOutputPMF P V))
      (PMF.sum_toReal_eq_one (optimalOutputPMF W))
      (toReal_channelOutputPMF_eq_zero_of_toReal_optimalOutputPMF_eq_zero h)
  have hterm_nn : ∀ x y,
      0 ≤ (P x).toReal * (V x y).toReal * Real.log (colMax W y / (W x y).toReal) := fun x y ↦ by
    by_cases hPV0 : (P x).toReal * (V x y).toReal = 0
    · simp [hPV0]
    · have hpos : 0 < (P x).toReal * (V x y).toReal :=
        lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm hPV0)
      have hWpos := (toReal_apply_pos_and_colMax_pos_of_isCondAbsCont h hpos).1
      exact mul_nonneg hpos.le
        (Real.log_nonneg ((one_le_div hWpos).mpr (toReal_apply_le_colMax W x y)))
  have hD2_nn : 0 ≤ ∑ x : X, ∑ y : Y,
      (P x).toReal * (V x y).toReal * Real.log (colMax W y / (W x y).toReal) :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hterm_nn x y
  have hadd_zero :
      (discreteKLDiv (fun y ↦ (channelOutputPMF P V y).toReal)
        (fun y ↦ (optimalOutputPMF W y).toReal) +
        ∑ x : X, ∑ y : Y,
          (P x).toReal * (V x y).toReal * Real.log (colMax W y / (W x y).toReal) = 0) ↔
      discreteKLDiv (fun y ↦ (channelOutputPMF P V y).toReal)
        (fun y ↦ (optimalOutputPMF W y).toReal) = 0 ∧
        (∑ x : X, ∑ y : Y,
          (P x).toReal * (V x y).toReal * Real.log (colMax W y / (W x y).toReal) = 0) :=
    ⟨fun hsum ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  rw [hadd_zero,
    discreteKLDiv_toReal_eq_zero_iff
      (toReal_channelOutputPMF_eq_zero_of_toReal_optimalOutputPMF_eq_zero h),
    mem_mlMinimizerSet_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hterm_nn x y)]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ hterm_nn _ y), Finset.mem_univ,
    true_implies]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [mem_mlOutputs_iff]
  refine ⟨fun h0 hpos ↦ ?_, fun hml ↦ ?_⟩
  · have hWpos := (toReal_apply_pos_and_colMax_pos_of_isCondAbsCont h hpos).1
    have hdiv : 1 ≤ colMax W y / (W x y).toReal :=
      (one_le_div hWpos).mpr (toReal_apply_le_colMax W x y)
    have hlog0 : Real.log (colMax W y / (W x y).toReal) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hpos.ne'
    rcases Real.log_eq_zero.mp hlog0 with h0' | h1 | hm1
    · linarith
    · exact ((div_eq_one_iff_eq hWpos.ne').mp h1).symm
    · linarith
  · by_cases hPV0 : (P x).toReal * (V x y).toReal = 0
    · simp [hPV0]
    · have hpos : 0 < (P x).toReal * (V x y).toReal :=
        lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm hPV0)
      rw [hml hpos, div_self, Real.log_one, mul_zero]
      have hcolPos := (toReal_apply_pos_and_colMax_pos_of_isCondAbsCont h hpos).2
      exact hcolPos.ne'

/-- **Lemma 2 (Extended-real lower bound)**: for every pair $(P, V)$,
$$D(V \Vert W \mid P) - I(P, V) \ge -C_\infty(W).$$ -/
theorem endpoint_bound [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (P : PMF X) (V : DiscreteChannel X Y) :
    ((-renyiCapacityInf W : ℝ) : EReal) ≤ condKLDiv P V W - (channelMutualInfoNat P V : EReal) := by
  by_cases h : IsCondAbsCont P V W
  · rw [condKLDiv_of_isCondAbsCont h, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact neg_renyiCapacityInf_le_condKLDivReal_sub_channelMutualInfoNat h
  · rw [condKLDiv_of_not_isCondAbsCont h]
    exact le_top

/-- **Lemma 2 (Extended-real equality characterization)**: for every pair $(P, V)$,
$D(V \Vert W \mid P) - I(P, V) = -C_\infty(W)$ in `EReal` if and only if
$(P, V) \in \mathcal{M}$. -/
theorem endpoint_bound_eq_iff_mem_mlMinimizerSet [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (P : PMF X) (V : DiscreteChannel X Y) :
    condKLDiv P V W - (channelMutualInfoNat P V : EReal) =
      ((-renyiCapacityInf W : ℝ) : EReal) ↔ (P, V) ∈ mlMinimizerSet W := by
  by_cases h : IsCondAbsCont P V W
  · rw [condKLDiv_of_isCondAbsCont h, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    exact condKLDivReal_sub_channelMutualInfoNat_eq_neg_renyiCapacityInf_iff h
  · rw [condKLDiv_of_not_isCondAbsCont h]
    have htop : (⊤ : EReal) - (channelMutualInfoNat P V : EReal) = ⊤ := by
      change (⊤ : EReal) + -(channelMutualInfoNat P V : EReal) = ⊤
      rw [← EReal.coe_neg, EReal.top_add_coe]
    rw [htop]
    exact ⟨fun hEq ↦ False.elim (EReal.coe_ne_top _ hEq.symm),
      fun hmem ↦ False.elim (h (isCondAbsCont_of_mem_mlMinimizerSet hmem))⟩

/-- **Minimizer identity on $\mathcal{M}$** (`\label{eq:I_on_M}`, `main.tex:366`):
Every minimizer pair $(P, V) \in \mathcal{M}$ satisfies
$I(P, V) = D(V \Vert W \mid P) + C_\infty(W)$. -/
theorem channelMutualInfoNat_eq_condKLDivReal_add_renyiCapacityInf_of_mem_mlMinimizerSet
    [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {P : PMF X} {V : DiscreteChannel X Y}
    (h : (P, V) ∈ mlMinimizerSet W) :
    channelMutualInfoNat P V = condKLDivReal P V W + renyiCapacityInf W := by
  have hA : IsCondAbsCont P V W := isCondAbsCont_of_mem_mlMinimizerSet h
  have hEq := (condKLDivReal_sub_channelMutualInfoNat_eq_neg_renyiCapacityInf_iff hA).mpr h
  linarith

/-- Equivalent rearrangement of `\label{eq:I_on_M}` (`main.tex:366`): for every
$(P, V) \in \mathcal{M}$, $D(V \Vert W \mid P) = I(P, V) - C_\infty(W)$. -/
theorem condKLDivReal_eq_channelMutualInfoNat_sub_renyiCapacityInf_of_mem_mlMinimizerSet
    [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {P : PMF X} {V : DiscreteChannel X Y}
    (h : (P, V) ∈ mlMinimizerSet W) :
    condKLDivReal P V W = channelMutualInfoNat P V - renyiCapacityInf W := by
  have hEq := channelMutualInfoNat_eq_condKLDivReal_add_renyiCapacityInf_of_mem_mlMinimizerSet h
  linarith

/-- For every pair $(P, V)$ with `IsCondAbsCont P V W`, the real Dueck–Körner objective at rate $R$
is bounded below by the endpoint line $K_\infty(R) = R - C_\infty(W)$. -/
theorem endpointLine_le_dueckKornerObjReal [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} (R : ℝ) {P : PMF X} {V : DiscreteChannel X Y}
    (h : IsCondAbsCont P V W) :
    endpointLine W R ≤ dueckKornerObjReal W R P V := by
  rw [endpointLine_def, dueckKornerObjReal_def]
  have hbound := neg_renyiCapacityInf_le_condKLDivReal_sub_channelMutualInfoNat h
  have hmax : R - channelMutualInfoNat P V ≤ max 0 (R - channelMutualInfoNat P V) :=
    le_max_right 0 _
  linarith

/-- For every pair $(P, V)$, the extended-real Dueck–Körner objective at rate $R$ is bounded below
by `(endpointLine W R : EReal)`. -/
theorem coe_endpointLine_le_dueckKornerObj [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) (P : PMF X) (V : DiscreteChannel X Y) :
    (endpointLine W R : EReal) ≤ dueckKornerObj W R P V := by
  by_cases h : IsCondAbsCont P V W
  · rw [dueckKornerObj_of_isCondAbsCont h, EReal.coe_le_coe_iff]
    exact endpointLine_le_dueckKornerObjReal R h
  · rw [dueckKornerObj_of_not_isCondAbsCont h]
    exact le_top

/-- **Endpoint line lower bound on $K_{\mathrm{DK}}(R)$** (Section II-B, line 301):
for every rate $R$, $K_\infty(R) \le K_{\mathrm{DK}}(R)$. -/
theorem endpointLine_le_dueckKornerExponent [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    endpointLine W R ≤ dueckKornerExponent W R := by
  rw [← EReal.coe_le_coe_iff, coe_dueckKornerExponent]
  exact le_iInf fun PV ↦ coe_endpointLine_le_dueckKornerObj W R PV.1 PV.2

/-- **Endpoint line lower bound on $K_{\mathrm{O}}(R)$** (Section II-B, line 301):
for every rate $R$, $K_\infty(R) \le K_{\mathrm{O}}(R)$. -/
theorem coe_endpointLine_le_omuraExponent [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    (endpointLine W R : EReal) ≤ omuraExponent W R :=
  (EReal.coe_le_coe_iff.mpr (endpointLine_le_dueckKornerExponent W R)).trans
    (dueckKornerExponent_le_omuraExponent W R)

end Papers.arxiv_2610_05791
