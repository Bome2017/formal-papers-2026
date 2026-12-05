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

public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.DistributedTesting.Exponents
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.RateDistortion.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Definitions and Core API for Strong Converse Exponents and Critical Rates Above Capacity

Formalizes the core definitions and foundational API from Section I, Section II, Section III, and
Section IV of Hamdi Joudeh and Vincent Y. F. Tan, *"On the Tightness of Omura's Strong Converse
Exponent and Critical Rates Above Capacity"* (`arXiv:2610.05791v1`), stated on canonical
`PaperLib.InformationTheory` carriers (`DiscreteChannel`, `PMF`, `channelJointPMF`,
`channelOutputPMF`, `channelMutualInfoNat`, `pmfShannonEntropyReal`, `discreteKLDiv`, and
`erasureChannel`).

## Main declarations

- Section I (Introduction):
  - `Papers.arxiv_2610_05791.channelCapacityNat`: natural-base channel capacity
    $C(W) = \max_P I(P, W)$.
  - `Papers.arxiv_2610_05791.optimalBlockError`,
    `Papers.arxiv_2610_05791.strongConverseExponent`:
    optimal average block error probability $p_{\mathrm{e}}^\star(n, R)$ and operational strong
    converse exponent $K_{\mathrm{sc}}(R)$.
  - `Papers.arxiv_2610_05791.gallagerE0`, `Papers.arxiv_2610_05791.arimotoExponent`:
    Gallager's function $E_0(\rho, P)$ and Arimoto's strong converse exponent $K_{\mathrm{A}}(R)$.
  - `Papers.arxiv_2610_05791.IsCondAbsCont`, `Papers.arxiv_2610_05791.condKLDivReal`,
    `Papers.arxiv_2610_05791.condKLDiv`: conditional support domination and conditional
    Kullback–Leibler divergence $D(V \Vert W \mid P)$ in `ℝ` and `EReal`.
  - `Papers.arxiv_2610_05791.omuraFeasibleSet`, `Papers.arxiv_2610_05791.omuraExponent`,
    `Papers.arxiv_2610_05791.omuraExponentReal`: Omura's strong converse exponent
    $K_{\mathrm{O}}(R)$.
  - `Papers.arxiv_2610_05791.dueckKornerObjReal`, `Papers.arxiv_2610_05791.dueckKornerObj`,
    `Papers.arxiv_2610_05791.dueckKornerExponent`: Dueck–Körner strong converse exponent
    $K_{\mathrm{DK}}(R)$.
- Section II (Endpoint line and rate thresholds):
  - `Papers.arxiv_2610_05791.colMax`, `Papers.arxiv_2610_05791.sumColMax`,
    `Papers.arxiv_2610_05791.renyiCapacityInf`, `Papers.arxiv_2610_05791.endpointLine`:
    order-infinity Rényi capacity $C_\infty(W) = \log \sum_y \max_x W(y \mid x)$ and endpoint
    line $K_\infty(R) = R - C_\infty(W)$.
  - `Papers.arxiv_2610_05791.optimalOutputPMF`, `Papers.arxiv_2610_05791.mlOutputs`,
    `Papers.arxiv_2610_05791.IsMLMap`, `Papers.arxiv_2610_05791.mlMinimizerSet`:
    optimal output distribution $Q^\star$, maximum-likelihood output sets $\mathcal{Y}_x$,
    maximum-likelihood maps $\phi : \mathcal{Y} \to \mathcal{X}$, and
    minimizer set $\mathcal{M}$.
  - `Papers.arxiv_2610_05791.lowerCriticalRate`, `Papers.arxiv_2610_05791.upperThresholdRate`:
    critical rate $R_\star$ and threshold rate $R^\star$.
- Section III & IV (Equal-mass condition and channel families):
  - `Papers.arxiv_2610_05791.IsEqualMassMLMap`, `Papers.arxiv_2610_05791.HasEqualMassMLMap`:
    equal-mass maximum-likelihood map condition.
  - `Papers.arxiv_2610_05791.moduloAdditiveChannel`, `Papers.arxiv_2610_05791.noiseMax`,
    `Papers.arxiv_2610_05791.noiseModeSet`, `Papers.arxiv_2610_05791.noiseModeCount`:
    modulo-additive channel $W(y \mid x) = N(y - x)$.
  - `Papers.arxiv_2610_05791.binaryErasureChannel`: binary erasure channel.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_05791

variable {X Y : Type*}

/-! ### Section I: Channel capacity, Gallager function, and strong converse exponents -/

/-- Natural-base channel capacity $C(W) := \max_P I(P, W)$ (in nats) of a discrete memoryless
channel `W : DiscreteChannel X Y`. -/
def channelCapacityNat [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) : ℝ :=
  sSup (Set.range fun P : PMF X ↦ channelMutualInfoNat P W)

/-- Definitional unfolding of `channelCapacityNat`. -/
lemma channelCapacityNat_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    channelCapacityNat W = sSup (Set.range fun P : PMF X ↦ channelMutualInfoNat P W) := by rfl

/-- Optimal average probability of error $p_{\mathrm{e}}^\star(n, R)$ of a block code of
blocklength `n` and natural-base rate at least `R` ($\log M \ge n R$). -/
def optimalBlockError [Fintype Y]
    (W : DiscreteChannel X Y) (n : ℕ) (R : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ (M : ℕ) (C : ChannelBlockCode X Y n M),
    1 ≤ M ∧ (n : ℝ) * R ≤ Real.log (M : ℝ) ∧ e = avgBlockError W C}

/-- Definitional unfolding of `optimalBlockError`. -/
lemma optimalBlockError_def [Fintype Y]
    (W : DiscreteChannel X Y) (n : ℕ) (R : ℝ) :
    optimalBlockError W n R =
      sInf {e : ℝ | ∃ (M : ℕ) (C : ChannelBlockCode X Y n M),
        1 ≤ M ∧ (n : ℝ) * R ≤ Real.log (M : ℝ) ∧ e = avgBlockError W C} := by rfl

/-- Operational strong converse exponent
$K_{\mathrm{sc}}(R) := \limsup_{n \to \infty} -\frac{1}{n} \log(1 - p_{\mathrm{e}}^\star(n, R))$
(Section I, `main.tex:111`). -/
def strongConverseExponent [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) : EReal :=
  Filter.limsup (fun n : ℕ ↦
    ((-(Real.log (1 - optimalBlockError W n R)) / (n : ℝ) : ℝ) : EReal)) Filter.atTop

/-- Definitional unfolding of `strongConverseExponent`. -/
lemma strongConverseExponent_def [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    strongConverseExponent W R =
      Filter.limsup (fun n : ℕ ↦
        ((-(Real.log (1 - optimalBlockError W n R)) / (n : ℝ) : ℝ) : EReal)) Filter.atTop := by rfl

/-- Gallager's function
$E_0(\rho, P) := -\log \sum_{y \in \mathcal{Y}} (\sum_{x \in \mathcal{X}} P(x)
W(y \mid x)^{1/(1+\rho)})^{1+\rho}$ for $\rho \in (-1, 0]$, extended to $\rho = -1$ by its limit
$-\log \sum_{y \in \mathcal{Y}} \max_{x : P(x) > 0} W(y \mid x)$ (Section I, `main.tex:101`, and
Section II-B, `main.tex:307`). -/
def gallagerE0 [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (ρ : ℝ) (P : PMF X) : ℝ :=
  if ρ = -1 then
    -Real.log (∑ y : Y, (⨆ x : {x : X // P x ≠ 0}, W x.1 y).toReal)
  else
    -Real.log (∑ y : Y,
      (∑ x : X, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ))

/-- Definitional unfolding of `gallagerE0`. -/
lemma gallagerE0_def [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (ρ : ℝ) (P : PMF X) :
    gallagerE0 W ρ P =
      if ρ = -1 then
        -Real.log (∑ y : Y, (⨆ x : {x : X // P x ≠ 0}, W x.1 y).toReal)
      else
        -Real.log (∑ y : Y,
          (∑ x : X, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ)) := by rfl

/-- Arimoto's strong converse exponent
$K_{\mathrm{A}}(R) := \max_{\rho \in [-1, 0]} \{ -\rho R + \min_P E_0(\rho, P) \}$ (Section I). -/
def arimotoExponent [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) : ℝ :=
  sSup ((fun ρ : ℝ ↦ -ρ * R + sInf (Set.range (gallagerE0 W ρ))) '' Set.Icc (-1) 0)

/-- Definitional unfolding of `arimotoExponent`. -/
lemma arimotoExponent_def [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    arimotoExponent W R =
      sSup ((fun ρ : ℝ ↦ -ρ * R + sInf (Set.range (gallagerE0 W ρ))) '' Set.Icc (-1) 0) := by rfl

/-! ### Conditional Kullback–Leibler divergence $D(V \Vert W \mid P)$ -/

/-- Conditional absolute continuity ($P \times V \ll P \times W$): for every input $x$ with
$P(x) > 0$, the support of $V(\cdot \mid x)$ is contained in the support of $W(\cdot \mid x)$. -/
def IsCondAbsCont (P : PMF X) (V W : DiscreteChannel X Y) : Prop :=
  ∀ x y, P x ≠ 0 → V x y ≠ 0 → W x y ≠ 0

/-- Definitional unfolding of `IsCondAbsCont`. -/
lemma isCondAbsCont_def (P : PMF X) (V W : DiscreteChannel X Y) :
    IsCondAbsCont P V W = (∀ x y, P x ≠ 0 → V x y ≠ 0 → W x y ≠ 0) := by rfl

/-- Characterizes `IsCondAbsCont P V W`. -/
@[simp, grind =]
theorem isCondAbsCont_iff {P : PMF X} {V W : DiscreteChannel X Y} :
    IsCondAbsCont P V W ↔ ∀ x y, P x ≠ 0 → V x y ≠ 0 → W x y ≠ 0 := by rfl

/-- Every channel `W` is conditionally absolutely continuous with respect to itself under any input
distribution `P`. -/
theorem isCondAbsCont_self (P : PMF X) (W : DiscreteChannel X Y) :
    IsCondAbsCont P W W :=
  fun _ _ _ hW ↦ hW

/-- Real-valued conditional Kullback–Leibler divergence
$D(V \Vert W \mid P) = \sum_{x \in \mathcal{X}} P(x) D(V(\cdot \mid x) \Vert W(\cdot \mid x))$. -/
def condKLDivReal [Fintype X] [Fintype Y]
    (P : PMF X) (V W : DiscreteChannel X Y) : ℝ :=
  ∑ x : X, (P x).toReal *
    discreteKLDiv (fun y ↦ (V x y).toReal) (fun y ↦ (W x y).toReal)

/-- Definitional unfolding of `condKLDivReal`. -/
lemma condKLDivReal_def [Fintype X] [Fintype Y]
    (P : PMF X) (V W : DiscreteChannel X Y) :
    condKLDivReal P V W =
      ∑ x : X, (P x).toReal *
        discreteKLDiv (fun y ↦ (V x y).toReal) (fun y ↦ (W x y).toReal) := by rfl

/-- Extended-real conditional Kullback–Leibler divergence $D(V \Vert W \mid P) \in [0, +\infty]$,
equal to `condKLDivReal P V W` when `IsCondAbsCont P V W` holds and `⊤` ($+\infty$) otherwise. -/
def condKLDiv [Fintype X] [Fintype Y]
    (P : PMF X) (V W : DiscreteChannel X Y) : EReal :=
  @ite EReal (IsCondAbsCont P V W) (Classical.propDecidable _)
    (condKLDivReal P V W : EReal) ⊤

/-- Definitional unfolding of `condKLDiv`. -/
lemma condKLDiv_def [Fintype X] [Fintype Y]
    (P : PMF X) (V W : DiscreteChannel X Y) :
    condKLDiv P V W =
      @ite EReal (IsCondAbsCont P V W) (Classical.propDecidable _)
        (condKLDivReal P V W : EReal) ⊤ := by rfl

/-- When `IsCondAbsCont P V W` holds, `condKLDiv P V W` is the coercion of `condKLDivReal P V W`. -/
theorem condKLDiv_of_isCondAbsCont [Fintype X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y} (h : IsCondAbsCont P V W) :
    condKLDiv P V W = (condKLDivReal P V W : EReal) := by
  rw [condKLDiv_def]
  split_ifs
  rfl

/-- When `¬ IsCondAbsCont P V W`, `condKLDiv P V W = ⊤`. -/
theorem condKLDiv_of_not_isCondAbsCont [Fintype X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y} (h : ¬ IsCondAbsCont P V W) :
    condKLDiv P V W = ⊤ := by
  rw [condKLDiv_def]
  split_ifs
  rfl

/-- `condKLDiv P V W` is finite (`≠ ⊤`) if and only if `IsCondAbsCont P V W`. -/
@[simp]
theorem condKLDiv_ne_top_iff [Fintype X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y} :
    condKLDiv P V W ≠ ⊤ ↔ IsCondAbsCont P V W := by
  by_cases h : IsCondAbsCont P V W
  · rw [condKLDiv_of_isCondAbsCont h]
    exact ⟨fun _ ↦ h, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [condKLDiv_of_not_isCondAbsCont h]
    exact ⟨fun htop ↦ False.elim (htop rfl), fun h' ↦ False.elim (h h')⟩

/-- `condKLDivReal P W W = 0`. -/
@[simp]
theorem condKLDivReal_self [Fintype X] [Fintype Y]
    (P : PMF X) (W : DiscreteChannel X Y) :
    condKLDivReal P W W = 0 := by
  simp [condKLDivReal_def, discreteKLDiv_self]

/-- `condKLDiv P W W = 0`. -/
@[simp]
theorem condKLDiv_self [Fintype X] [Fintype Y]
    (P : PMF X) (W : DiscreteChannel X Y) :
    condKLDiv P W W = 0 := by
  rw [condKLDiv_of_isCondAbsCont (isCondAbsCont_self P W), condKLDivReal_self, EReal.coe_zero]

/-- Conditional KL divergence is nonnegative when `IsCondAbsCont P V W` holds. -/
theorem condKLDivReal_nonneg [Fintype X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y} (h : IsCondAbsCont P V W) :
    0 ≤ condKLDivReal P V W := by
  rw [condKLDivReal_def]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  by_cases hPx : P x = 0
  · simp [hPx]
  · refine mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_nonneg ?_ ?_ ?_ ?_ ?_)
    · intro y; exact ENNReal.toReal_nonneg
    · intro y; exact ENNReal.toReal_nonneg
    · exact PMF.sum_toReal_eq_one (V x)
    · exact PMF.sum_toReal_eq_one (W x)
    · intro y hWy
      have hWy0 : W x y = 0 :=
        (ENNReal.toReal_eq_zero_iff (W x y)).mp hWy |>.resolve_right ((W x).apply_ne_top y)
      have hVy0 : V x y = 0 := by
        by_contra hVy
        exact h x y hPx hVy hWy0
      simp [hVy0]

/-- Extended-real conditional KL divergence `condKLDiv P V W` is always nonnegative. -/
theorem condKLDiv_nonneg [Fintype X] [Fintype Y]
    (P : PMF X) (V W : DiscreteChannel X Y) :
    0 ≤ condKLDiv P V W := by
  by_cases h : IsCondAbsCont P V W
  · rw [condKLDiv_of_isCondAbsCont h]
    exact EReal.coe_nonneg.mpr (condKLDivReal_nonneg h)
  · rw [condKLDiv_of_not_isCondAbsCont h]
    exact le_top

/-! ### Omura and Dueck–Körner strong converse exponents -/

/-- Feasible set of pairs $(P, V)$ for Omura's strong converse exponent at rate $R$:
$\{ (P, V) : I(P, V) \ge R \}$. -/
def omuraFeasibleSet [Fintype X] [Fintype Y]
    (R : ℝ) : Set (PMF X × DiscreteChannel X Y) :=
  {PV | R ≤ channelMutualInfoNat PV.1 PV.2}

/-- Definitional unfolding of `omuraFeasibleSet`. -/
lemma omuraFeasibleSet_def [Fintype X] [Fintype Y] (R : ℝ) :
    omuraFeasibleSet (X := X) (Y := Y) R =
      {PV | R ≤ channelMutualInfoNat PV.1 PV.2} := by rfl

/-- Membership in `omuraFeasibleSet R`. -/
@[simp, grind =]
theorem mem_omuraFeasibleSet_iff [Fintype X] [Fintype Y]
    {R : ℝ} {PV : PMF X × DiscreteChannel X Y} :
    PV ∈ omuraFeasibleSet R ↔ R ≤ channelMutualInfoNat PV.1 PV.2 := by rfl

/-- Omura's strong converse exponent
$K_{\mathrm{O}}(R) := \min_P \min_{V : I(P, V) \ge R} D(V \Vert W \mid P)$
(Section I, `main.tex:117`), taking values in `EReal` (with the standard
convention that the minimum over an empty feasible set is $\top = +\infty$). -/
def omuraExponent [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) : EReal :=
  ⨅ PV ∈ omuraFeasibleSet R, condKLDiv PV.1 PV.2 W

/-- Definitional unfolding of `omuraExponent`. -/
lemma omuraExponent_def [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    omuraExponent W R = ⨅ PV ∈ omuraFeasibleSet R, condKLDiv PV.1 PV.2 W := by rfl

/-- Real projection of Omura's strong converse exponent `(omuraExponent W R).toReal`. -/
def omuraExponentReal [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) : ℝ :=
  (omuraExponent W R).toReal

/-- Definitional unfolding of `omuraExponentReal`. -/
lemma omuraExponentReal_def [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    omuraExponentReal W R = (omuraExponent W R).toReal := by rfl

/-- Real objective $D(V \Vert W \mid P) + |R - I(P, V)|^+$ in Dueck and Körner's strong converse
exponent (Section I, `main.tex:136`). -/
def dueckKornerObjReal [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) (P : PMF X) (V : DiscreteChannel X Y) : ℝ :=
  condKLDivReal P V W + max 0 (R - channelMutualInfoNat P V)

/-- Definitional unfolding of `dueckKornerObjReal`. -/
lemma dueckKornerObjReal_def [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) (P : PMF X) (V : DiscreteChannel X Y) :
    dueckKornerObjReal W R P V =
      condKLDivReal P V W + max 0 (R - channelMutualInfoNat P V) := by rfl

/-- Extended-real objective $D(V \Vert W \mid P) + |R - I(P, V)|^+$ in Dueck and Körner's strong
converse exponent (Section I, `main.tex:136`). -/
def dueckKornerObj [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) (P : PMF X) (V : DiscreteChannel X Y) : EReal :=
  condKLDiv P V W + ((max 0 (R - channelMutualInfoNat P V) : ℝ) : EReal)

/-- Definitional unfolding of `dueckKornerObj`. -/
lemma dueckKornerObj_def [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) (P : PMF X) (V : DiscreteChannel X Y) :
    dueckKornerObj W R P V =
      condKLDiv P V W + ((max 0 (R - channelMutualInfoNat P V) : ℝ) : EReal) := by rfl

/-- When `IsCondAbsCont P V W` holds, `dueckKornerObj W R P V` is the coercion of
`dueckKornerObjReal W R P V`. -/
theorem dueckKornerObj_of_isCondAbsCont [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} {P : PMF X} {V : DiscreteChannel X Y}
    (h : IsCondAbsCont P V W) :
    dueckKornerObj W R P V = (dueckKornerObjReal W R P V : EReal) := by
  rw [dueckKornerObj_def, condKLDiv_of_isCondAbsCont h, dueckKornerObjReal_def, EReal.coe_add]

/-- When `¬ IsCondAbsCont P V W`, `dueckKornerObj W R P V = ⊤`. -/
theorem dueckKornerObj_of_not_isCondAbsCont [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} {P : PMF X} {V : DiscreteChannel X Y}
    (h : ¬ IsCondAbsCont P V W) :
    dueckKornerObj W R P V = ⊤ := by
  rw [dueckKornerObj_def, condKLDiv_of_not_isCondAbsCont h, EReal.top_add_coe]

/-- Dueck and Körner's strong converse exponent
$K_{\mathrm{DK}}(R) := \min_{P, V} \{ D(V \Vert W \mid P) + |R - I(P, V)|^+ \}$
(Section I, `main.tex:136`). -/
def dueckKornerExponent [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) : ℝ :=
  (⨅ PV : PMF X × DiscreteChannel X Y, dueckKornerObj W R PV.1 PV.2).toReal

/-- Definitional unfolding of `dueckKornerExponent`. -/
lemma dueckKornerExponent_def [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    dueckKornerExponent W R =
      (⨅ PV : PMF X × DiscreteChannel X Y, dueckKornerObj W R PV.1 PV.2).toReal := by rfl

/-! ### Section II-B: Order-infinity Rényi capacity, endpoint line, $Q^\star$, and $\mathcal{M}$ -/

/-- Column maximum $\max_{x \in \mathcal{X}} W(y \mid x)$ of the transition matrix `W` at output
`y`. -/
def colMax (W : DiscreteChannel X Y) (y : Y) : ℝ :=
  (⨆ x : X, W x y).toReal

/-- Definitional unfolding of `colMax`. -/
lemma colMax_def (W : DiscreteChannel X Y) (y : Y) :
    colMax W y = (⨆ x : X, W x y).toReal := by rfl

/-- For every input `x` and output `y`, `(W x y).toReal ≤ colMax W y`. -/
theorem toReal_apply_le_colMax (W : DiscreteChannel X Y) (x : X) (y : Y) :
    (W x y).toReal ≤ colMax W y := by
  rw [colMax_def]
  have htop : (⨆ x' : X, W x' y) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun x' ↦ PMF.coe_le_one (W x') y)
  exact ENNReal.toReal_mono htop (le_iSup (fun x' : X ↦ W x' y) x)

/-- `0 ≤ colMax W y`. -/
@[simp]
theorem colMax_nonneg (W : DiscreteChannel X Y) (y : Y) : 0 ≤ colMax W y :=
  ENNReal.toReal_nonneg

/-- On a finite nonempty input alphabet `X`, `colMax W y` is attained by some input `x : X`. -/
theorem exists_toReal_apply_eq_colMax [Finite X] [Nonempty X]
    (W : DiscreteChannel X Y) (y : Y) :
    ∃ x : X, (W x y).toReal = colMax W y := by
  cases nonempty_fintype X
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : X ↦ W x y)
  refine ⟨x, ?_⟩
  rw [colMax_def]
  congr 1
  rw [← hx, Finset.sup'_univ_eq_ciSup]

/-- Sum of column maxima $\sum_{y \in \mathcal{Y}} \max_{x \in \mathcal{X}} W(y \mid x)$. -/
def sumColMax [Fintype Y] (W : DiscreteChannel X Y) : ℝ :=
  ∑ y : Y, colMax W y

/-- Definitional unfolding of `sumColMax`. -/
lemma sumColMax_def [Fintype Y] (W : DiscreteChannel X Y) :
    sumColMax W = ∑ y : Y, colMax W y := by rfl

/-- When `X` is nonempty, `1 ≤ sumColMax W`. -/
theorem one_le_sumColMax [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    1 ≤ sumColMax W := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [sumColMax_def, ← PMF.sum_toReal_eq_one (W x₀)]
  exact Finset.sum_le_sum fun y _ ↦ toReal_apply_le_colMax W x₀ y

/-- When `X` is nonempty, `0 < sumColMax W`. -/
theorem sumColMax_pos [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    0 < sumColMax W :=
  lt_of_lt_of_le zero_lt_one (one_le_sumColMax W)

/-- Order-infinity Rényi capacity
$C_\infty(W) := \log \sum_{y \in \mathcal{Y}} \max_{x \in \mathcal{X}} W(y \mid x)$
(Section II-B, `main.tex:310`). -/
def renyiCapacityInf [Fintype Y] (W : DiscreteChannel X Y) : ℝ :=
  Real.log (sumColMax W)

/-- Definitional unfolding of `renyiCapacityInf`. -/
lemma renyiCapacityInf_def [Fintype Y] (W : DiscreteChannel X Y) :
    renyiCapacityInf W = Real.log (sumColMax W) := by rfl

/-- `0 ≤ renyiCapacityInf W` when `X` is nonempty. -/
theorem renyiCapacityInf_nonneg [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    0 ≤ renyiCapacityInf W :=
  Real.log_nonneg (one_le_sumColMax W)

/-- `Real.exp (renyiCapacityInf W) = sumColMax W`. -/
@[simp]
theorem exp_renyiCapacityInf [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    Real.exp (renyiCapacityInf W) = sumColMax W :=
  Real.exp_log (sumColMax_pos W)

/-- Endpoint line $K_\infty(R) := R - C_\infty(W)$ (Section II-A, `main.tex:286`). -/
def endpointLine [Fintype Y] (W : DiscreteChannel X Y) (R : ℝ) : ℝ :=
  R - renyiCapacityInf W

/-- Definitional unfolding of `endpointLine`. -/
lemma endpointLine_def [Fintype Y] (W : DiscreteChannel X Y) (R : ℝ) :
    endpointLine W R = R - renyiCapacityInf W := by rfl

/-- The normalized maximum-likelihood weights $\mathrm{e}^{-C_\infty(W)} \max_x W(y \mid x)$ sum to
$1$ over $y \in \mathcal{Y}$. -/
theorem sum_ofReal_exp_neg_renyiCapacityInf_mul_colMax [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    ∑ y : Y, ENNReal.ofReal (Real.exp (-renyiCapacityInf W) * colMax W y) = 1 := by
  have hnonneg : ∀ y ∈ (Finset.univ : Finset Y),
      0 ≤ Real.exp (-renyiCapacityInf W) * colMax W y :=
    fun y _ ↦ mul_nonneg (Real.exp_pos _).le (colMax_nonneg W y)
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ← Finset.mul_sum, ← sumColMax_def,
    Real.exp_neg, ← exp_renyiCapacityInf W, inv_mul_cancel₀ (Real.exp_pos _).ne',
    ENNReal.ofReal_one]

/-- Optimal output distribution $Q^\star \in \mathrm{PMF}(\mathcal{Y})$ defined by
$Q^\star(y) := \mathrm{e}^{-C_\infty(W)} \max_{x \in \mathcal{X}} W(y \mid x)$
(Section II-B, `main.tex:317`). -/
def optimalOutputPMF [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) : PMF Y :=
  PMF.ofFintype
    (fun y : Y ↦ ENNReal.ofReal (Real.exp (-renyiCapacityInf W) * colMax W y))
    (sum_ofReal_exp_neg_renyiCapacityInf_mul_colMax W)

/-- Definitional unfolding of `optimalOutputPMF`. -/
lemma optimalOutputPMF_def [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    optimalOutputPMF W =
      PMF.ofFintype
        (fun y : Y ↦ ENNReal.ofReal (Real.exp (-renyiCapacityInf W) * colMax W y))
        (sum_ofReal_exp_neg_renyiCapacityInf_mul_colMax W) := by rfl

/-- Evaluation of `optimalOutputPMF W y` in `ℝ≥0∞`. -/
@[simp]
theorem optimalOutputPMF_apply [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (y : Y) :
    optimalOutputPMF W y =
      ENNReal.ofReal (Real.exp (-renyiCapacityInf W) * colMax W y) := by rfl

/-- Real probability mass `(optimalOutputPMF W y).toReal = exp(-C_∞(W)) * colMax W y`. -/
@[grind =]
theorem toReal_optimalOutputPMF_apply [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (y : Y) :
    (optimalOutputPMF W y).toReal = Real.exp (-renyiCapacityInf W) * colMax W y := by
  rw [optimalOutputPMF_apply,
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (colMax_nonneg W y))]

/-- `optimalOutputPMF W y` as a ratio `colMax W y / sumColMax W`. -/
theorem toReal_optimalOutputPMF_eq_div [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (y : Y) :
    (optimalOutputPMF W y).toReal = colMax W y / sumColMax W := by
  rw [toReal_optimalOutputPMF_apply, Real.exp_neg, exp_renyiCapacityInf, inv_mul_eq_div]

/-- Set of outputs $\mathcal{Y}_x := \{ y \in \mathcal{Y} : W(y \mid x) = \max_{x'} W(y \mid x') \}$
for which `x` is a maximum-likelihood input (Section II-B,
`main.tex:322`). -/
def mlOutputs (W : DiscreteChannel X Y) (x : X) : Set Y :=
  {y : Y | (W x y).toReal = colMax W y}

/-- Definitional unfolding of `mlOutputs`. -/
lemma mlOutputs_def (W : DiscreteChannel X Y) (x : X) :
    mlOutputs W x = {y : Y | (W x y).toReal = colMax W y} := by rfl

/-- Membership in `mlOutputs W x`. -/
@[simp, grind =]
theorem mem_mlOutputs_iff {W : DiscreteChannel X Y} {x : X} {y : Y} :
    y ∈ mlOutputs W x ↔ (W x y).toReal = colMax W y := by rfl

/-- Predicate that $\phi : \mathcal{Y} \to \mathcal{X}$ is a maximum-likelihood map:
$W(y \mid \phi(y)) = \max_{x \in \mathcal{X}} W(y \mid x)$ for every $y \in \mathcal{Y}$
(Section II-B, `main.tex:330`, and Corollary 1). -/
def IsMLMap (W : DiscreteChannel X Y) (φ : Y → X) : Prop :=
  ∀ y : Y, y ∈ mlOutputs W (φ y)

/-- Definitional unfolding of `IsMLMap`. -/
lemma isMLMap_def (W : DiscreteChannel X Y) (φ : Y → X) :
    IsMLMap W φ = (∀ y : Y, y ∈ mlOutputs W (φ y)) := by rfl

/-- Characterizes `IsMLMap W φ`. -/
@[simp, grind =]
theorem isMLMap_iff {W : DiscreteChannel X Y} {φ : Y → X} :
    IsMLMap W φ ↔ ∀ y : Y, (W (φ y) y).toReal = colMax W y := by rfl

/-- On a finite nonempty input alphabet `X`, a maximum-likelihood map $\phi : \mathcal{Y} \to
\mathcal{X}$ always exists. -/
theorem exists_isMLMap [Finite X] [Nonempty X] (W : DiscreteChannel X Y) :
    ∃ φ : Y → X, IsMLMap W φ := by
  choose φ hφ using fun y : Y ↦ exists_toReal_apply_eq_colMax W y
  exact ⟨φ, hφ⟩

/-- Set of endpoint-line minimizer pairs
$\mathcal{M} := \{ (P, V) : PV = Q^\star \text{ and } (P(x)V(y \mid x) > 0 \Rightarrow
y \in \mathcal{Y}_x) \}$ (Section II-B, `main.tex:327`). -/
def mlMinimizerSet [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : Set (PMF X × DiscreteChannel X Y) :=
  {PV | channelOutputPMF PV.1 PV.2 = optimalOutputPMF W ∧
    ∀ x y, 0 < (PV.1 x).toReal * (PV.2 x y).toReal → y ∈ mlOutputs W x}

/-- Definitional unfolding of `mlMinimizerSet`. -/
lemma mlMinimizerSet_def [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y) :
    mlMinimizerSet W =
      {PV | channelOutputPMF PV.1 PV.2 = optimalOutputPMF W ∧
        ∀ x y, 0 < (PV.1 x).toReal * (PV.2 x y).toReal → y ∈ mlOutputs W x} := by rfl

/-- Membership in `mlMinimizerSet W`. -/
@[simp, grind =]
theorem mem_mlMinimizerSet_iff [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {PV : PMF X × DiscreteChannel X Y} :
    PV ∈ mlMinimizerSet W ↔
      channelOutputPMF PV.1 PV.2 = optimalOutputPMF W ∧
        ∀ x y, 0 < (PV.1 x).toReal * (PV.2 x y).toReal → y ∈ mlOutputs W x := by rfl

/-- Every pair `(P, V) ∈ mlMinimizerSet W` is conditionally absolutely continuous with respect to
`W`. -/
theorem isCondAbsCont_of_mem_mlMinimizerSet [Finite X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {P : PMF X} {V : DiscreteChannel X Y}
    (h : (P, V) ∈ mlMinimizerSet W) :
    IsCondAbsCont P V W := by
  cases nonempty_fintype X
  intro x y hPx hVy
  have hPpos : 0 < (P x).toReal :=
    ENNReal.toReal_pos hPx (P.apply_ne_top x)
  have hVpos : 0 < (V x y).toReal :=
    ENNReal.toReal_pos hVy ((V x).apply_ne_top y)
  have hy : (W x y).toReal = colMax W y :=
    mem_mlOutputs_iff.mp (h.2 x y (mul_pos hPpos hVpos))
  have hle : (P x).toReal * (V x y).toReal ≤ ∑ x' : X, (P x').toReal * (V x' y).toReal :=
    Finset.single_le_sum (f := fun x' : X ↦ (P x').toReal * (V x' y).toReal)
      (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Finset.mem_univ x)
  have hQpos : 0 < (channelOutputPMF P V y).toReal := by
    rw [toReal_channelOutputPMF_apply]
    exact lt_of_lt_of_le (mul_pos hPpos hVpos) hle
  rw [h.1, toReal_optimalOutputPMF_apply] at hQpos
  have hcol : 0 < colMax W y := pos_of_mul_pos_right hQpos (Real.exp_pos _).le
  rw [← hy] at hcol
  exact fun hW0 ↦ by simp [hW0] at hcol

/-- Lower threshold rate (critical rate above capacity)
$R_\star := \min_{(P, V) \in \mathcal{M}} I(P, V)$
(Section II-B, `main.tex:375`). -/
def lowerCriticalRate [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : ℝ :=
  sInf ((fun PV : PMF X × DiscreteChannel X Y ↦ channelMutualInfoNat PV.1 PV.2) '' mlMinimizerSet W)

/-- Definitional unfolding of `lowerCriticalRate`. -/
lemma lowerCriticalRate_def [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    lowerCriticalRate W =
      sInf ((fun PV : PMF X × DiscreteChannel X Y ↦
        channelMutualInfoNat PV.1 PV.2) '' mlMinimizerSet W) := by rfl

/-- Upper threshold rate
$R^\star := \max_{(P, V) \in \mathcal{M}} I(P, V)$
(Section II-B, `main.tex:375`). -/
def upperThresholdRate [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : ℝ :=
  sSup ((fun PV : PMF X × DiscreteChannel X Y ↦ channelMutualInfoNat PV.1 PV.2) '' mlMinimizerSet W)

/-- Definitional unfolding of `upperThresholdRate`. -/
lemma upperThresholdRate_def [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    upperThresholdRate W =
      sSup ((fun PV : PMF X × DiscreteChannel X Y ↦
        channelMutualInfoNat PV.1 PV.2) '' mlMinimizerSet W) := by rfl

/-! ### Section III-B & Section IV: Equal-mass ML condition and example channel families -/

/-- Equal-mass condition for a maximum-likelihood map $\phi : \mathcal{Y} \to \mathcal{X}$:
for every input $x \in \mathcal{X}$,
$\sum_{y : \phi(y) = x} \max_{x'} W(y \mid x') = \frac{\mathrm{e}^{C_\infty(W)}}{|\mathcal{X}|}$
(Section III-B, Corollary 1, `main.tex:492`). -/
def IsEqualMassMLMap [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (φ : Y → X) : Prop :=
  IsMLMap W φ ∧
    ∀ x : X,
      (∑ y : Y, ({y' : Y | φ y' = x}.indicator (colMax W) y)) =
        Real.exp (renyiCapacityInf W) / (Fintype.card X : ℝ)

/-- Definitional unfolding of `IsEqualMassMLMap`. -/
lemma isEqualMassMLMap_def [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (φ : Y → X) :
    IsEqualMassMLMap W φ =
      (IsMLMap W φ ∧
        ∀ x : X,
          (∑ y : Y, ({y' : Y | φ y' = x}.indicator (colMax W) y)) =
            Real.exp (renyiCapacityInf W) / (Fintype.card X : ℝ)) := by rfl

/-- Characterizes `IsEqualMassMLMap W φ`. -/
@[simp, grind =]
theorem isEqualMassMLMap_iff [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {φ : Y → X} :
    IsEqualMassMLMap W φ ↔
      IsMLMap W φ ∧
        ∀ x : X,
          (∑ y : Y, ({y' : Y | φ y' = x}.indicator (colMax W) y)) =
            Real.exp (renyiCapacityInf W) / (Fintype.card X : ℝ) := by rfl

/-- Existence of an equal-mass maximum-likelihood map (Corollary 1). -/
def HasEqualMassMLMap [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) : Prop :=
  ∃ φ : Y → X, IsEqualMassMLMap W φ

/-- Definitional unfolding of `HasEqualMassMLMap`. -/
lemma hasEqualMassMLMap_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    HasEqualMassMLMap W = (∃ φ : Y → X, IsEqualMassMLMap W φ) := by rfl

/-- Modulo-additive channel $W(y \mid x) = N(y - x)$ on an additive group `G` with noise PMF `N`
(Section IV-A). -/
def moduloAdditiveChannel {G : Type*} [AddGroup G] (N : PMF G) : DiscreteChannel G G :=
  fun x ↦ N.map (fun a ↦ a + x)

/-- Definitional unfolding of `moduloAdditiveChannel`. -/
lemma moduloAdditiveChannel_def {G : Type*} [AddGroup G] (N : PMF G) :
    moduloAdditiveChannel N = fun x ↦ N.map (fun a ↦ a + x) := by rfl

/-- Transition probability of `moduloAdditiveChannel N`: $W(y \mid x) = N(y - x)$. -/
@[simp, grind =]
theorem moduloAdditiveChannel_apply {G : Type*} [AddGroup G] (N : PMF G) (x y : G) :
    moduloAdditiveChannel N x y = N (y - x) := by
  rw [moduloAdditiveChannel_def, PMF.map_apply]
  rw [tsum_eq_single (y - x)]
  · simp [sub_add_cancel]
  · intro a ha
    have hne : y ≠ a + x := fun h ↦ ha (sub_eq_of_eq_add h).symm
    simp [hne]

/-- Maximum noise probability $N_{\max} := \max_{a \in G} N(a)$ of a noise distribution `N`
(Section IV-A). -/
def noiseMax {G : Type*} (N : PMF G) : ℝ :=
  (⨆ a : G, N a).toReal

/-- Definitional unfolding of `noiseMax`. -/
lemma noiseMax_def {G : Type*} (N : PMF G) :
    noiseMax N = (⨆ a : G, N a).toReal := by rfl

/-- Mode set $A := \{ a \in G : N(a) = N_{\max} \}$ of a noise distribution `N` on a finite group
`G` (Section IV-A). -/
def noiseModeSet {G : Type*} [Fintype G] (N : PMF G) : Finset G :=
  Finset.univ.filter (fun a : G ↦ (N a).toReal = noiseMax N)

/-- Definitional unfolding of `noiseModeSet`. -/
lemma noiseModeSet_def {G : Type*} [Fintype G] (N : PMF G) :
    noiseModeSet N = Finset.univ.filter (fun a : G ↦ (N a).toReal = noiseMax N) := by rfl

/-- Membership in `noiseModeSet N`. -/
@[simp, grind =]
theorem mem_noiseModeSet_iff {G : Type*} [Fintype G] {N : PMF G} {a : G} :
    a ∈ noiseModeSet N ↔ (N a).toReal = noiseMax N := by
  simp [noiseModeSet_def]

/-- Number of modes $m := |A|$ of a noise distribution `N` (Section IV-A). -/
def noiseModeCount {G : Type*} [Fintype G] (N : PMF G) : ℕ :=
  (noiseModeSet N).card

/-- Definitional unfolding of `noiseModeCount`. -/
lemma noiseModeCount_def {G : Type*} [Fintype G] (N : PMF G) :
    noiseModeCount N = (noiseModeSet N).card := by rfl

/-- The binary erasure channel (BEC) with input alphabet `Bool`, output alphabet `Option Bool`
(`some false`, `some true`, and erasure `none`), and erasure probability $\epsilon \in [0, 1]$
(Section IV-B), built from the canonical `InformationTheory.erasureChannel`
transform applied to the noiseless identity channel `PMF.pure`. -/
def binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    DiscreteChannel Bool (Option Bool) :=
  erasureChannel ε hε0 hε1 PMF.pure

/-- Definitional unfolding of `binaryErasureChannel`. -/
lemma binaryErasureChannel_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    binaryErasureChannel ε hε0 hε1 = erasureChannel ε hε0 hε1 PMF.pure := by rfl

/-- Erasure transition probability $W(e \mid x) = \epsilon$ in `ℝ≥0∞`. -/
@[simp, grind =]
theorem binaryErasureChannel_apply_none (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : Bool) :
    binaryErasureChannel ε hε0 hε1 x none = ENNReal.ofReal ε :=
  erasureChannel_apply_none ε hε0 hε1 PMF.pure x

/-- Non-erasure transition probability $W(\mathrm{some}\;y \mid x)$ in `ℝ≥0∞`. -/
@[simp, grind =]
theorem binaryErasureChannel_apply_some (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Bool) :
    binaryErasureChannel ε hε0 hε1 x (some y) =
      if y = x then ENNReal.ofReal (1 - ε) else 0 := by
  rw [binaryErasureChannel_def, erasureChannel_apply_some, PMF.pure_apply]
  split_ifs <;> simp

/-- Real erasure transition probability `(W x none).toReal = ε`. -/
@[grind =]
theorem toReal_binaryErasureChannel_apply_none (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : Bool) :
    (binaryErasureChannel ε hε0 hε1 x none).toReal = ε := by
  rw [binaryErasureChannel_apply_none, ENNReal.toReal_ofReal hε0]

/-- Real non-erasure transition probability `(W x (some y)).toReal`. -/
@[grind =]
theorem toReal_binaryErasureChannel_apply_some
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Bool) :
    (binaryErasureChannel ε hε0 hε1 x (some y)).toReal =
      if y = x then 1 - ε else 0 := by
  rw [binaryErasureChannel_apply_some]
  split_ifs <;> simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hε1)]

end Papers.arxiv_2610_05791
