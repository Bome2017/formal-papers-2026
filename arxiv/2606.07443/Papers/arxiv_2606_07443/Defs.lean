module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Ghazi, Jawad Nasser, Flavio Calmon,
   and Ibrahim Issa, "Sort, Partition, Randomize: Optimal Binary Hypothesis Testing under Local
   Differential Privacy", arXiv:2606.07443 (v1), https://arxiv.org/abs/2606.07443v1. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Optimal Binary Hypothesis Testing under Local Differential Privacy

This module establishes the foundational mathematical objects for binary hypothesis testing under
pure $\varepsilon$-local differential privacy ($\varepsilon$-LDP) on finite alphabets:

1. **$\varepsilon$-LDP channels, induced marginals, and fixed-output joint range**:
   `Papers.arxiv_2606_07443.IsLDPChannel`, `Papers.arxiv_2606_07443.ldpChannelSet`
   ($\mathcal{Q}_{\varepsilon,\ell}$), `Papers.arxiv_2606_07443.pushforwardDist` ($Q^\top p$),
   and `Papers.arxiv_2606_07443.jointRange` ($\mathcal{R}_\ell(p, q)$), bridged to
   `InformationTheory.IsDiscreteMarkovKernel` and `InformationTheory.IsPureDP`, together with
   compactness and convexity of $\mathcal{Q}_{\varepsilon,\ell}$ and $\mathcal{R}_\ell(p, q)$.
2. **Deterministic post-processing and relabeled/zero-padded channels**:
   `Papers.arxiv_2606_07443.postProcess` ($\tau \circ Q$),
   `Papers.arxiv_2606_07443.relabelPad`, and
   `Papers.arxiv_2606_07443.IsRelabeledZeroPadded`.
3. **Staircase mechanisms, LR-contiguous partitions, and SPR mechanisms**:
   `Papers.arxiv_2606_07443.IsActiveCol`, `Papers.arxiv_2606_07443.highSet`,
   `Papers.arxiv_2606_07443.colScale`, `Papers.arxiv_2606_07443.IsStaircase`,
   `Papers.arxiv_2606_07443.IsLRContiguous`, `Papers.arxiv_2606_07443.LRPartition`,
   `Papers.arxiv_2606_07443.sprChannel` ($Q^\pi$), `Papers.arxiv_2606_07443.IsSPRInduced`,
   finiteness of SPR-induced image points, and the $k = 6, s = 3$ SPR example
   `Papers.arxiv_2606_07443.exampleLLRPartition`.

## Main declarations

- `Papers.arxiv_2606_07443.IsLDPChannel`, `Papers.arxiv_2606_07443.ldpChannelSet`,
  `Papers.arxiv_2606_07443.pushforwardDist`, `Papers.arxiv_2606_07443.jointRange`:
  $\varepsilon$-LDP channels, feasible channel set $\mathcal{Q}_{\varepsilon,\ell}$, induced
  marginals $Q^\top p$, and fixed-output joint range $\mathcal{R}_\ell(p, q)$.
- `Papers.arxiv_2606_07443.postProcess`, `Papers.arxiv_2606_07443.relabelPad`,
  `Papers.arxiv_2606_07443.IsRelabeledZeroPadded`: deterministic post-processing and column
  relabeling with zero padding.
- `Papers.arxiv_2606_07443.IsActiveCol`, `Papers.arxiv_2606_07443.highSet`,
  `Papers.arxiv_2606_07443.colScale`, `Papers.arxiv_2606_07443.IsStaircase`: active columns,
  high sets $H_y$, column scales $\theta_y$, and staircase mechanisms.
- `Papers.arxiv_2606_07443.IsLRContiguous`, `Papers.arxiv_2606_07443.LRPartition`,
  `Papers.arxiv_2606_07443.sprChannel`, `Papers.arxiv_2606_07443.IsSPRInduced`:
  likelihood-ratio-contiguous intervals and partitions, and sort--partition--randomize (SPR)
  mechanisms $Q^\pi$.
- `Papers.arxiv_2606_07443.exampleLLRPartition`, `Papers.arxiv_2606_07443.exampleLLRChannel_eq`:
  illustrative $k = 6, s = 3$ SPR partition and transition entries.

## Source correspondence

From `arXiv:2606.07443v1` (`sections/01_introduction.tex` and
`sections/02_setup_and_spr.tex`), proved under standard Lean
axioms:
- Section 1 (`eq:core-formulation`, `eq:core-formulation-output`): `IsLDPChannel`,
  `ldpChannelSet`, `pushforwardDist`.
- Section 2, Output constraints and the joint range: `ldpChannelSet`, `jointRange`,
  `convex_jointRange`, `isCompact_jointRange`.
- Section 2, Definition `\label{def:staircase}`: `IsActiveCol`, `highSet`, `colScale`,
  `IsStaircase`, `IsStaircase.eq_colScale_highSet`, `isStaircase_of_staircase_form`.
- Section 2, Definition `\label{def:spr}`: `postProcess`, `IsLRContiguous`, `LRPartition`,
  `sprChannel`, `relabelPad`, `IsRelabeledZeroPadded`, `IsSPRInduced`.
- Section 2, Example: `exampleLLRPartition`,
  `exampleLLRChannel_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07443

open scoped BigOperators ENNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

section ChannelsAndJointRange

variable {X Y Z : Type*}

/-- A channel $Q : X \to Y \to \mathbb{R}$ satisfies $\varepsilon$-local differential privacy
($\varepsilon$-LDP) if $Q(x, y) \le e^\varepsilon Q(x', y)$ for all $x, x' \in X$ and $y \in Y$. -/
def IsLDPChannel (ε : ℝ) (Q : X → Y → ℝ) : Prop :=
  ∀ x x' : X, ∀ y : Y, Q x y ≤ Real.exp ε * Q x' y

/-- Unfolding formula for `Papers.arxiv_2606_07443.IsLDPChannel`. -/
lemma isLDPChannel_def (ε : ℝ) (Q : X → Y → ℝ) :
    IsLDPChannel ε Q = (∀ x x' : X, ∀ y : Y, Q x y ≤ Real.exp ε * Q x' y) := by rfl

/-- Characterization of `Papers.arxiv_2606_07443.IsLDPChannel`. -/
@[simp, grind =]
lemma isLDPChannel_iff {ε : ℝ} {Q : X → Y → ℝ} :
    IsLDPChannel ε Q ↔ ∀ x x' : X, ∀ y : Y, Q x y ≤ Real.exp ε * Q x' y := by rfl

/-- Bridge between `IsLDPChannel` and `InformationTheory.IsPureDP` under universal adjacency. -/
theorem isLDPChannel_iff_isPureDP (ε : ℝ) (Q : X → Y → ℝ) :
    IsLDPChannel ε Q ↔ InformationTheory.IsPureDP (fun _ _ : X ↦ True) Q ε := by
  rw [isLDPChannel_iff, InformationTheory.isPureDP_iff_pointwise]
  exact ⟨fun h x x' _ y ↦ h x x' y, fun h x x' y ↦ h trivial y⟩

/-- For $\varepsilon \ge 0$ and a nonnegative channel $Q$, `IsLDPChannel ε Q` coincides with
`InformationTheory.IsPureDP` under inequality adjacency $(x \ne x')$. -/
theorem isLDPChannel_iff_isPureDP_ne {ε : ℝ} (hε : 0 ≤ ε) {Q : X → Y → ℝ}
    (hQ : ∀ x y, 0 ≤ Q x y) :
    IsLDPChannel ε Q ↔ InformationTheory.IsPureDP (· ≠ ·) Q ε := by
  rw [isLDPChannel_iff, InformationTheory.isPureDP_iff_pointwise]
  refine ⟨fun h x x' _ y ↦ h x x' y, fun h x x' y ↦ ?_⟩
  rcases eq_or_ne x x' with rfl | hne
  · exact le_mul_of_one_le_left (hQ x y) (Real.one_le_exp hε)
  · exact h hne y

/-- Monotonicity of `IsLDPChannel` in $\varepsilon$ for nonnegative channels. -/
lemma IsLDPChannel.mono {ε₁ ε₂ : ℝ} {Q : X → Y → ℝ} (hQ : IsLDPChannel ε₁ Q)
    (hε : ε₁ ≤ ε₂) (hnonneg : ∀ x y, 0 ≤ Q x y) : IsLDPChannel ε₂ Q := by
  intro x x' y
  calc
    Q x y ≤ Real.exp ε₁ * Q x' y := hQ x x' y
    _ ≤ Real.exp ε₂ * Q x' y :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε) (hnonneg x' y)

/-- Post-composition with a nonnegative discrete Markov kernel preserves `IsLDPChannel`. -/
lemma IsLDPChannel.compKernel [Fintype Y] {ε : ℝ} {Q : X → Y → ℝ} {K : Y → Z → ℝ}
    (hQ : IsLDPChannel ε Q) (hK : ∀ y z, 0 ≤ K y z) :
    IsLDPChannel ε (InformationTheory.compKernel Q K) := by
  intro x x' z
  simp only [InformationTheory.compKernel_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  calc
    Q x y * K y z ≤ (Real.exp ε * Q x' y) * K y z :=
      mul_le_mul_of_nonneg_right (hQ x x' y) (hK y z)
    _ = Real.exp ε * (Q x' y * K y z) := by ring

/-- The set $\mathcal{Q}_{\varepsilon}(X, Y)$ of $\varepsilon$-LDP discrete Markov channels from
$X$ to $Y$. -/
def ldpChannelSet (X Y : Type*) [Fintype Y] (ε : ℝ) : Set (X → Y → ℝ) :=
  {Q | InformationTheory.IsDiscreteMarkovKernel Q ∧ IsLDPChannel ε Q}

/-- Unfolding formula for `Papers.arxiv_2606_07443.ldpChannelSet`. -/
lemma ldpChannelSet_def (X Y : Type*) [Fintype Y] (ε : ℝ) :
    ldpChannelSet X Y ε = {Q | InformationTheory.IsDiscreteMarkovKernel Q ∧ IsLDPChannel ε Q} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2606_07443.ldpChannelSet`. -/
@[simp, grind =]
lemma mem_ldpChannelSet_iff [Fintype Y] {ε : ℝ} {Q : X → Y → ℝ} :
    Q ∈ ldpChannelSet X Y ε ↔ InformationTheory.IsDiscreteMarkovKernel Q ∧ IsLDPChannel ε Q := by
  rfl

/-- Any channel in `ldpChannelSet X Y ε` is nonnegative entrywise. -/
lemma nonneg_of_mem_ldpChannelSet [Fintype Y] {ε : ℝ} {Q : X → Y → ℝ}
    (hQ : Q ∈ ldpChannelSet X Y ε) (x : X) (y : Y) : 0 ≤ Q x y :=
  hQ.1.nonneg x y

/-- Every row of a channel in `ldpChannelSet X Y ε` sums to $1$. -/
lemma sum_eq_one_of_mem_ldpChannelSet [Fintype Y] {ε : ℝ} {Q : X → Y → ℝ}
    (hQ : Q ∈ ldpChannelSet X Y ε) (x : X) : ∑ y : Y, Q x y = 1 :=
  hQ.1.sum_eq_one x

/-- When $\varepsilon = 0$, every channel in `ldpChannelSet X Y 0` is input-independent. -/
lemma eq_const_of_mem_ldpChannelSet_zero [Fintype Y] {Q : X → Y → ℝ}
    (hQ : Q ∈ ldpChannelSet X Y 0) (x x' : X) (y : Y) : Q x y = Q x' y := by
  have h1 := hQ.2 x x' y
  have h2 := hQ.2 x' x y
  rw [Real.exp_zero, one_mul] at h1 h2
  exact le_antisymm h1 h2

/-- The set `ldpChannelSet X Y ε` is convex. -/
theorem convex_ldpChannelSet [Fintype Y] (ε : ℝ) : Convex ℝ (ldpChannelSet X Y ε) := by
  rintro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  refine ⟨?_, ?_⟩
  · rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x y ↦ add_nonneg (mul_nonneg ha (hQ₁.1.nonneg x y))
      (mul_nonneg hb (hQ₂.1.nonneg x y)), fun x ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hQ₁.1.sum_eq_one x, hQ₂.1.sum_eq_one x]
    linarith
  · intro x x' y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hQ₁.2 x x' y) ha
    have h2 := mul_le_mul_of_nonneg_left (hQ₂.2 x x' y) hb
    linarith

/-- On finite input and output alphabets, `ldpChannelSet X Y ε` is compact. -/
theorem isCompact_ldpChannelSet [Finite X] [Fintype Y] (ε : ℝ) :
    IsCompact (ldpChannelSet X Y ε) := by
  have : Fintype X := Fintype.ofFinite X
  have hbox : IsCompact
      (Set.univ.pi fun _ : X ↦ (Set.univ.pi fun _ : Y ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : ldpChannelSet X Y ε ⊆
      (Set.univ.pi fun _ : X ↦ (Set.univ.pi fun _ : Y ↦ Set.Icc (0 : ℝ) 1)) := by
    intro Q hQ x _ y _
    exact ⟨hQ.1.nonneg x y, hQ.1.le_one x y⟩
  have hclosed : IsClosed (ldpChannelSet X Y ε) := by
    have heq : ldpChannelSet X Y ε =
        (⋂ (x : X) (y : Y), {Q : X → Y → ℝ | 0 ≤ Q x y}) ∩
        (⋂ x : X, {Q : X → Y → ℝ | ∑ y : Y, Q x y = 1}) ∩
        (⋂ (x : X) (x' : X) (y : Y), {Q : X → Y → ℝ | Q x y ≤ Real.exp ε * Q x' y}) := by
      ext Q
      simp only [mem_ldpChannelSet_iff,
        InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one,
        isLDPChannel_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, and_assoc]
    rw [heq]
    refine ((isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun x' ↦ isClosed_iInter fun y ↦
        isClosed_le (by fun_prop) (by fun_prop))
  exact hbox.of_isClosed_subset hclosed hsub

/-- For $\varepsilon \ge 0$ and nonempty finite $Y$, `ldpChannelSet X Y ε` is nonempty. -/
lemma nonempty_ldpChannelSet [Fintype Y] [Nonempty Y] {ε : ℝ} (hε : 0 ≤ ε) :
    (ldpChannelSet X Y ε).Nonempty := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine ⟨fun _ ↦ Pi.single y₀ 1, fun _ ↦ isProbDist_pi_single y₀, fun x x' y ↦ ?_⟩
  exact le_mul_of_one_le_left (by by_cases h : y = y₀ <;> simp [h]) (Real.one_le_exp hε)

/-- The output marginal distribution $(Q^\top p)(y) = \sum_{x \in X} p(x) Q(x, y)$ induced by an
input distribution $p$ and a channel $Q$. -/
def pushforwardDist [Fintype X] (Q : X → Y → ℝ) (p : X → ℝ) (y : Y) : ℝ :=
  ∑ x : X, p x * Q x y

/-- Unfolding formula for `Papers.arxiv_2606_07443.pushforwardDist`. -/
lemma pushforwardDist_def [Fintype X] (Q : X → Y → ℝ) (p : X → ℝ) :
    pushforwardDist Q p = fun y ↦ ∑ x : X, p x * Q x y := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.pushforwardDist`. -/
@[simp, grind =]
lemma pushforwardDist_apply [Fintype X] (Q : X → Y → ℝ) (p : X → ℝ) (y : Y) :
    pushforwardDist Q p y = ∑ x : X, p x * Q x y := by rfl

/-- Pushing a probability distribution through a discrete Markov kernel yields a probability
distribution. -/
lemma isProbDist_pushforwardDist [Fintype X] [Fintype Y] {p : X → ℝ} {Q : X → Y → ℝ}
    (hp : IsProbDist p) (hQ : InformationTheory.IsDiscreteMarkovKernel Q) :
    IsProbDist (pushforwardDist Q p) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (hQ.nonneg x y), ?_⟩
  simp only [pushforwardDist_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hQ.sum_eq_one, mul_one, hp.sum_eq_one]

/-- Linearity of `pushforwardDist` with respect to scalar multiplication of the channel. -/
lemma pushforwardDist_smul [Fintype X] (c : ℝ) (Q : X → Y → ℝ) (p : X → ℝ) :
    pushforwardDist (c • Q) p = c • pushforwardDist Q p := by
  ext y
  simp [pushforwardDist_apply, Finset.mul_sum, mul_left_comm]

/-- Linearity of `pushforwardDist` with respect to addition of channels. -/
lemma pushforwardDist_add [Fintype X] (Q₁ Q₂ : X → Y → ℝ) (p : X → ℝ) :
    pushforwardDist (Q₁ + Q₂) p = pushforwardDist Q₁ p + pushforwardDist Q₂ p := by
  ext y
  simp [pushforwardDist_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `pushforwardDist` with respect to subtraction of channels. -/
lemma pushforwardDist_sub [Fintype X] (Q₁ Q₂ : X → Y → ℝ) (p : X → ℝ) :
    pushforwardDist (Q₁ - Q₂) p = pushforwardDist Q₁ p - pushforwardDist Q₂ p := by
  ext y
  simp [pushforwardDist_apply, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `pushforwardDist` with respect to finite sums of channels. -/
lemma pushforwardDist_sum {ι : Type*} [Fintype X] (s : Finset ι) (Q : ι → X → Y → ℝ)
    (p : X → ℝ) :
    pushforwardDist (∑ i ∈ s, Q i) p = ∑ i ∈ s, pushforwardDist (Q i) p := by
  ext y
  simp only [pushforwardDist_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Bridge from `pushforwardDist` to monadic `PMF.bind` of discrete probability mass functions. -/
theorem toPMF_pushforwardDist [Fintype X] [Fintype Y] {p : X → ℝ} {Q : X → Y → ℝ}
    (hp : IsProbDist p) (hQ : InformationTheory.IsDiscreteMarkovKernel Q) :
    (hp.toPMF.bind fun x ↦ (hQ x).toPMF) = (isProbDist_pushforwardDist hp hQ).toPMF := by
  ext y
  rw [PMF.bind_apply, tsum_fintype, (isProbDist_pushforwardDist hp hQ).toPMF_apply,
    pushforwardDist_apply,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (hQ.nonneg x y)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hp.toPMF_apply, (hQ x).toPMF_apply, ENNReal.ofReal_mul (hp.nonneg x)]

/-- The joint range
$\mathcal{R}_Y(p, q) = \{(Q^\top p, Q^\top q) : Q \in \mathcal{Q}_\varepsilon(X, Y)\}$
of induced output distribution pairs. -/
def jointRange [Fintype X] (ε : ℝ) (p q : X → ℝ) (Y : Type*) [Fintype Y] :
    Set ((Y → ℝ) × (Y → ℝ)) :=
  (fun Q ↦ (pushforwardDist Q p, pushforwardDist Q q)) '' ldpChannelSet X Y ε

/-- Unfolding formula for `Papers.arxiv_2606_07443.jointRange`. -/
lemma jointRange_def [Fintype X] (ε : ℝ) (p q : X → ℝ) (Y : Type*) [Fintype Y] :
    jointRange ε p q Y =
      (fun Q ↦ (pushforwardDist Q p, pushforwardDist Q q)) '' ldpChannelSet X Y ε := by rfl

/-- Membership characterization for `Papers.arxiv_2606_07443.jointRange`. -/
@[simp, grind =]
lemma mem_jointRange_iff [Fintype X] [Fintype Y] {ε : ℝ} {p q : X → ℝ}
    {uv : (Y → ℝ) × (Y → ℝ)} :
    uv ∈ jointRange ε p q Y ↔
      ∃ Q ∈ ldpChannelSet X Y ε, pushforwardDist Q p = uv.1 ∧ pushforwardDist Q q = uv.2 := by
  simp [jointRange_def, Prod.ext_iff]

/-- Every point $(u, v)$ in `jointRange ε p q Y` consists of two probability distributions when
$p$ and $q$ are probability distributions. -/
lemma isProbDist_of_mem_jointRange [Fintype X] [Fintype Y] {ε : ℝ} {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {uv : (Y → ℝ) × (Y → ℝ)}
    (huv : uv ∈ jointRange ε p q Y) : IsProbDist uv.1 ∧ IsProbDist uv.2 := by
  rcases uv with ⟨u, v⟩
  obtain ⟨Q, hQ, rfl, rfl⟩ := mem_jointRange_iff.mp huv
  exact ⟨isProbDist_pushforwardDist hp hQ.1, isProbDist_pushforwardDist hq hQ.1⟩

/-- The joint range `jointRange ε p q Y` is convex. -/
theorem convex_jointRange [Fintype X] [Fintype Y] (ε : ℝ) (p q : X → ℝ) :
    Convex ℝ (jointRange ε p q Y) := by
  rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ a b ha hb hab
  refine ⟨a • Q₁ + b • Q₂, convex_ldpChannelSet ε hQ₁ hQ₂ ha hb hab, ?_⟩
  rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk]
  simp only [pushforwardDist_add, pushforwardDist_smul]

/-- The joint range `jointRange ε p q Y` is compact. -/
theorem isCompact_jointRange [Fintype X] [Fintype Y] (ε : ℝ) (p q : X → ℝ) :
    IsCompact (jointRange ε p q Y) := by
  have hcont : ∀ r : X → ℝ, Continuous (fun Q : X → Y → ℝ ↦ pushforwardDist Q r) := fun r ↦
    continuous_pi fun y ↦ by
      simp only [pushforwardDist_apply]
      fun_prop
  exact (isCompact_ldpChannelSet (X := X) (Y := Y) ε).image ((hcont p).prodMk (hcont q))

/-- For $\varepsilon \ge 0$ and nonempty finite $Y$, `jointRange ε p q Y` is nonempty. -/
lemma nonempty_jointRange [Fintype X] [Fintype Y] [Nonempty Y] {ε : ℝ} (hε : 0 ≤ ε)
    (p q : X → ℝ) : (jointRange ε p q Y).Nonempty := by
  obtain ⟨Q, hQ⟩ := nonempty_ldpChannelSet (X := X) (Y := Y) hε
  exact ⟨(pushforwardDist Q p, pushforwardDist Q q), Q, hQ, rfl⟩

/-- Deterministic post-processing $(\tau \circ Q)(x, z) = \sum_{y : \tau(y) = z} Q(x, y)$ of a
channel $Q : X \to Y \to \mathbb{R}$ by $\tau : Y \to Z$. -/
def postProcess [Fintype Y] [DecidableEq Z] (τ : Y → Z) (Q : X → Y → ℝ) (x : X) (z : Z) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y ↦ τ y = z), Q x y

/-- Unfolding formula for `Papers.arxiv_2606_07443.postProcess`. -/
lemma postProcess_def [Fintype Y] [DecidableEq Z] (τ : Y → Z) (Q : X → Y → ℝ) :
    postProcess τ Q = fun x z ↦ ∑ y ∈ Finset.univ.filter (fun y ↦ τ y = z), Q x y := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.postProcess`. -/
@[simp, grind =]
lemma postProcess_apply [Fintype Y] [DecidableEq Z] (τ : Y → Z) (Q : X → Y → ℝ) (x : X) (z : Z) :
    postProcess τ Q x z = ∑ y ∈ Finset.univ.filter (fun y ↦ τ y = z), Q x y := by rfl

/-- Deterministic post-processing coincides with `InformationTheory.compKernel` against the
deterministic indicator kernel. -/
theorem postProcess_eq_compKernel [Fintype Y] [DecidableEq Z] (τ : Y → Z) (Q : X → Y → ℝ) :
    postProcess τ Q = InformationTheory.compKernel Q (fun y z ↦ if τ y = z then 1 else 0) := by
  ext x z
  simp [postProcess_apply, InformationTheory.compKernel_apply, Finset.sum_filter]

/-- Deterministic post-processing preserves `InformationTheory.IsDiscreteMarkovKernel`. -/
lemma isDiscreteMarkovKernel_postProcess [Fintype Y] [Fintype Z] [DecidableEq Z] (τ : Y → Z)
    {Q : X → Y → ℝ} (hQ : InformationTheory.IsDiscreteMarkovKernel Q) :
    InformationTheory.IsDiscreteMarkovKernel (postProcess τ Q) := by
  rw [postProcess_eq_compKernel]
  refine hQ.compKernel ?_
  rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun y z ↦ by split_ifs <;> norm_num, fun y ↦ ?_⟩
  simp

/-- Deterministic post-processing preserves `IsLDPChannel`. -/
lemma isLDPChannel_postProcess [Fintype Y] [DecidableEq Z] (τ : Y → Z) {ε : ℝ}
    {Q : X → Y → ℝ} (hQ : IsLDPChannel ε Q) : IsLDPChannel ε (postProcess τ Q) := by
  rw [postProcess_eq_compKernel]
  exact hQ.compKernel fun y z ↦ by split_ifs <;> norm_num

/-- Deterministic post-processing maps `ldpChannelSet X Y ε` into `ldpChannelSet X Z ε`. -/
lemma postProcess_mem_ldpChannelSet [Fintype Y] [Fintype Z] [DecidableEq Z] (τ : Y → Z) {ε : ℝ}
    {Q : X → Y → ℝ} (hQ : Q ∈ ldpChannelSet X Y ε) :
    postProcess τ Q ∈ ldpChannelSet X Z ε :=
  ⟨isDiscreteMarkovKernel_postProcess τ hQ.1, isLDPChannel_postProcess τ hQ.2⟩

/-- Induced marginal under deterministic post-processing:
$((\tau \circ Q)^\top p)(z) = \sum_{y : \tau(y) = z} (Q^\top p)(y)$. -/
lemma pushforwardDist_postProcess [Fintype X] [Fintype Y] [DecidableEq Z] (τ : Y → Z)
    (Q : X → Y → ℝ) (p : X → ℝ) (z : Z) :
    pushforwardDist (postProcess τ Q) p z =
      ∑ y ∈ Finset.univ.filter (fun y ↦ τ y = z), pushforwardDist Q p y := by
  simp only [pushforwardDist_apply, postProcess_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Scalar linearity of `postProcess`. -/
lemma postProcess_smul [Fintype Y] [DecidableEq Z] (τ : Y → Z) (c : ℝ) (Q : X → Y → ℝ) :
    postProcess τ (c • Q) = c • postProcess τ Q := by
  ext x z
  simp [postProcess_apply, Finset.mul_sum]

/-- Additive linearity of `postProcess`. -/
lemma postProcess_add [Fintype Y] [DecidableEq Z] (τ : Y → Z) (Q₁ Q₂ : X → Y → ℝ) :
    postProcess τ (Q₁ + Q₂) = postProcess τ Q₁ + postProcess τ Q₂ := by
  ext x z
  simp [postProcess_apply, Finset.sum_add_distrib]

/-- Finite-sum linearity of `postProcess`. -/
lemma postProcess_sum {ι : Type*} [Fintype Y] [DecidableEq Z] (τ : Y → Z) (s : Finset ι)
    (Q : ι → X → Y → ℝ) :
    postProcess τ (∑ i ∈ s, Q i) = ∑ i ∈ s, postProcess τ (Q i) := by
  ext x z
  simp only [postProcess_apply, Finset.sum_apply]
  exact Finset.sum_comm

/-- Relabeling and zero-padding a channel $Q_0 : X \to S \to \mathbb{R}$ along an embedding
$f : S \hookrightarrow Y$. -/
def relabelPad {S : Type*} [Fintype S] [DecidableEq Y] (f : S ↪ Y) (Q₀ : X → S → ℝ)
    (x : X) (y : Y) : ℝ :=
  ∑ j : S, if f j = y then Q₀ x j else 0

/-- Unfolding formula for `Papers.arxiv_2606_07443.relabelPad`. -/
lemma relabelPad_def {S : Type*} [Fintype S] [DecidableEq Y] (f : S ↪ Y) (Q₀ : X → S → ℝ) :
    relabelPad f Q₀ = fun x y ↦ ∑ j : S, if f j = y then Q₀ x j else 0 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.relabelPad`. -/
@[simp, grind =]
lemma relabelPad_apply {S : Type*} [Fintype S] [DecidableEq Y] (f : S ↪ Y) (Q₀ : X → S → ℝ)
    (x : X) (y : Y) :
    relabelPad f Q₀ x y = ∑ j : S, if f j = y then Q₀ x j else 0 := by rfl

/-- Evaluating `relabelPad f Q₀` at an embedded output `f j` recovers `Q₀ x j`. -/
lemma relabelPad_apply_emb {S : Type*} [Fintype S] [DecidableEq Y] (f : S ↪ Y) (Q₀ : X → S → ℝ)
    (x : X) (j : S) : relabelPad f Q₀ x (f j) = Q₀ x j := by
  rw [relabelPad_apply]
  refine (Finset.sum_eq_single j ?_ ?_).trans (ite_eq_left rfl)
  · intro j' _ hne
    exact ite_eq_right fun h ↦ hne (f.injective h)
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Evaluating `relabelPad f Q₀` outside the range of `f` yields $0$. -/
lemma relabelPad_apply_of_notMem_range {S : Type*} [Fintype S] [DecidableEq Y] (f : S ↪ Y)
    (Q₀ : X → S → ℝ) (x : X) {y : Y} (hy : y ∉ Set.range f) : relabelPad f Q₀ x y = 0 := by
  rw [relabelPad_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact ite_eq_right fun hfj ↦ hy ⟨j, hfj⟩

/-- Relabeling and zero-padding preserves `ldpChannelSet`. -/
lemma relabelPad_mem_ldpChannelSet {S : Type*} [Fintype S] [Fintype Y] [DecidableEq Y]
    (f : S ↪ Y) {ε : ℝ} {Q₀ : X → S → ℝ} (hQ₀ : Q₀ ∈ ldpChannelSet X S ε) :
    relabelPad f Q₀ ∈ ldpChannelSet X Y ε := by
  refine ⟨?_, ?_⟩
  · rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x y ↦ Finset.sum_nonneg fun j _ ↦ ?_, fun x ↦ ?_⟩
    · split_ifs
      · exact hQ₀.1.nonneg x j
      · exact le_rfl
    · simp only [relabelPad_apply]
      rw [Finset.sum_comm]
      simp [hQ₀.1.sum_eq_one x]
  · intro x x' y
    simp only [relabelPad_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact hQ₀.2 x x' j
    · simp

/-- Induced marginal of `relabelPad f Q₀` at `f j` equals that of `Q₀` at `j`. -/
lemma pushforwardDist_relabelPad_emb [Fintype X] {S : Type*} [Fintype S] [DecidableEq Y]
    (f : S ↪ Y) (Q₀ : X → S → ℝ) (p : X → ℝ) (j : S) :
    pushforwardDist (relabelPad f Q₀) p (f j) = pushforwardDist Q₀ p j := by
  rw [pushforwardDist_apply, pushforwardDist_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [relabelPad_apply_emb]

/-- Induced marginal of `relabelPad f Q₀` outside `Set.range f` is $0$. -/
lemma pushforwardDist_relabelPad_of_notMem_range [Fintype X] {S : Type*} [Fintype S]
    [DecidableEq Y] (f : S ↪ Y) (Q₀ : X → S → ℝ) (p : X → ℝ) {y : Y} (hy : y ∉ Set.range f) :
    pushforwardDist (relabelPad f Q₀) p y = 0 := by
  rw [pushforwardDist_apply]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [relabelPad_apply_of_notMem_range f Q₀ x hy, mul_zero]

/-- Scalar linearity of `relabelPad`. -/
lemma relabelPad_smul {S : Type*} [Fintype S] [DecidableEq Y] (f : S ↪ Y) (c : ℝ)
    (Q₀ : X → S → ℝ) : relabelPad f (c • Q₀) = c • relabelPad f Q₀ := by
  ext x y
  simp only [relabelPad_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Additive linearity of `relabelPad`. -/
lemma relabelPad_add {S : Type*} [Fintype S] [DecidableEq Y] (f : S ↪ Y)
    (Q₁ Q₂ : X → S → ℝ) : relabelPad f (Q₁ + Q₂) = relabelPad f Q₁ + relabelPad f Q₂ := by
  ext x y
  simp only [relabelPad_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Finite-sum linearity of `relabelPad`. -/
lemma relabelPad_sum {ι S : Type*} [Fintype S] [DecidableEq Y] (f : S ↪ Y) (s : Finset ι)
    (Q : ι → X → S → ℝ) :
    relabelPad f (∑ i ∈ s, Q i) = ∑ i ∈ s, relabelPad f (Q i) := by
  ext x y
  simp only [relabelPad_apply, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Post-processing a relabeled/zero-padded channel `relabelPad f Q₀` by `τ : Y → Z` equals
post-processing `Q₀` by `τ ∘ f`. -/
lemma postProcess_relabelPad {S : Type*} [Fintype S] [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (τ : Y → Z) (f : S ↪ Y) (Q₀ : X → S → ℝ) :
    postProcess τ (relabelPad f Q₀) = postProcess (τ ∘ f) Q₀ := by
  ext x z
  simp only [postProcess_apply, relabelPad_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_filter, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : τ (f j) = z
  · rw [ite_eq_left h]
    refine (Finset.sum_eq_single (f j) ?_ ?_).trans (by simp [h])
    · intro y _ hy
      by_cases hτ : τ y = z
      · rw [ite_eq_left hτ]
        exact ite_eq_right fun heq ↦ hy heq.symm
      · exact ite_eq_right hτ
    · intro hmem
      exact absurd (Finset.mem_univ (f j)) hmem
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hτ : τ y = z
    · rw [ite_eq_left hτ]
      exact ite_eq_right fun heq ↦ h (by rw [heq]; exact hτ)
    · exact ite_eq_right hτ

/-- Predicate stating that $Q : X \to Y \to \mathbb{R}$ is obtained from
$Q_0 : X \to S \to \mathbb{R}$ by relabeling active outputs along $f : S \hookrightarrow Y$
and padding remaining columns with zeros. -/
def IsRelabeledZeroPadded {S : Type*} (Q₀ : X → S → ℝ) (Q : X → Y → ℝ) : Prop :=
  ∃ f : S ↪ Y, (∀ x : X, ∀ j : S, Q x (f j) = Q₀ x j) ∧
    (∀ x : X, ∀ y : Y, y ∉ Set.range f → Q x y = 0)

/-- Unfolding formula for `Papers.arxiv_2606_07443.IsRelabeledZeroPadded`. -/
lemma isRelabeledZeroPadded_def {S : Type*} (Q₀ : X → S → ℝ) (Q : X → Y → ℝ) :
    IsRelabeledZeroPadded Q₀ Q =
      (∃ f : S ↪ Y, (∀ x : X, ∀ j : S, Q x (f j) = Q₀ x j) ∧
        (∀ x : X, ∀ y : Y, y ∉ Set.range f → Q x y = 0)) := by rfl

/-- `relabelPad f Q₀` satisfies `IsRelabeledZeroPadded Q₀`. -/
lemma relabelPad_isRelabeledZeroPadded {S : Type*} [Fintype S] [DecidableEq Y] (f : S ↪ Y)
    (Q₀ : X → S → ℝ) : IsRelabeledZeroPadded Q₀ (relabelPad f Q₀) :=
  ⟨f, fun x j ↦ relabelPad_apply_emb f Q₀ x j,
    fun x _ hy ↦ relabelPad_apply_of_notMem_range f Q₀ x hy⟩

/-- Characterization of `IsRelabeledZeroPadded Q₀ Q` as equality `Q = relabelPad f Q₀` for some
embedding `f : S ↪ Y`. -/
lemma isRelabeledZeroPadded_iff_eq_relabelPad {S : Type*} [Fintype S] [DecidableEq Y]
    (Q₀ : X → S → ℝ) (Q : X → Y → ℝ) :
    IsRelabeledZeroPadded Q₀ Q ↔ ∃ f : S ↪ Y, Q = relabelPad f Q₀ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hemb, hzero⟩
    refine ⟨f, ?_⟩
    ext x y
    by_cases hy : y ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hy
      rw [hemb x j, relabelPad_apply_emb]
    · rw [hzero x y hy, relabelPad_apply_of_notMem_range f Q₀ x hy]
  · rintro ⟨f, rfl⟩
    exact relabelPad_isRelabeledZeroPadded f Q₀

/-- `IsRelabeledZeroPadded` preserves membership in `ldpChannelSet`. -/
lemma IsRelabeledZeroPadded.mem_ldpChannelSet {S : Type*} [Fintype S] [Fintype Y]
    {ε : ℝ} {Q₀ : X → S → ℝ} {Q : X → Y → ℝ}
    (h : IsRelabeledZeroPadded Q₀ Q) (hQ₀ : Q₀ ∈ ldpChannelSet X S ε) :
    Q ∈ ldpChannelSet X Y ε := by
  classical
  obtain ⟨f, rfl⟩ := (isRelabeledZeroPadded_iff_eq_relabelPad Q₀ Q).mp h
  exact relabelPad_mem_ldpChannelSet f hQ₀

end ChannelsAndJointRange

section StaircaseAndSPR

variable {X Y : Type*}

/-- An output $y \in Y$ is *active* for a channel $Q : X \to Y \to \mathbb{R}$ if $Q(\cdot, y)$
is not identically zero. -/
def IsActiveCol (Q : X → Y → ℝ) (y : Y) : Prop :=
  ∃ x : X, Q x y ≠ 0

/-- Unfolding formula for `Papers.arxiv_2606_07443.IsActiveCol`. -/
lemma isActiveCol_def (Q : X → Y → ℝ) (y : Y) :
    IsActiveCol Q y = (∃ x : X, Q x y ≠ 0) := by rfl

/-- Characterization of `Papers.arxiv_2606_07443.IsActiveCol`. -/
@[simp, grind =]
lemma isActiveCol_iff {Q : X → Y → ℝ} {y : Y} :
    IsActiveCol Q y ↔ ∃ x : X, Q x y ≠ 0 := by rfl

/-- Every entry in an active column of an $\varepsilon$-LDP Markov channel is strictly positive. -/
lemma IsActiveCol.pos_of_ldp [Fintype Y] {ε : ℝ} {Q : X → Y → ℝ}
    (hM : InformationTheory.IsDiscreteMarkovKernel Q) (hLDP : IsLDPChannel ε Q)
    {y : Y} (hy : IsActiveCol Q y) (x : X) : 0 < Q x y := by
  obtain ⟨x₀, hx₀⟩ := hy
  have hpos₀ : 0 < Q x₀ y := lt_of_le_of_ne (hM.nonneg x₀ y) hx₀.symm
  have hle : Q x₀ y ≤ Real.exp ε * Q x y := hLDP x₀ x y
  by_contra! hnonpos
  have hmul : Real.exp ε * Q x y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg ε) hnonpos
  linarith

/-- Every entry in an inactive column vanishes. -/
lemma eq_zero_of_not_isActiveCol {Q : X → Y → ℝ} {y : Y} (hy : ¬ IsActiveCol Q y) (x : X) :
    Q x y = 0 := by
  by_contra hx
  exact hy ⟨x, hx⟩

/-- Every discrete Markov kernel on a nonempty input alphabet has at least one active column. -/
lemma exists_isActiveCol [Nonempty X] [Fintype Y] {Q : X → Y → ℝ}
    (hM : InformationTheory.IsDiscreteMarkovKernel Q) : ∃ y : Y, IsActiveCol Q y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀, hy₀⟩ := (hM x₀).exists_pos
  exact ⟨y₀, x₀, hy₀.ne'⟩

/-- For any probability distribution $p$ and $\varepsilon$-LDP Markov channel $Q$, the induced
marginal $(Q^\top p)(y)$ is strictly positive at every active column $y$. -/
lemma pushforwardDist_pos_of_isActiveCol [Fintype X] [Fintype Y] {ε : ℝ} {p : X → ℝ}
    {Q : X → Y → ℝ} (hp : IsProbDist p) (hM : InformationTheory.IsDiscreteMarkovKernel Q)
    (hLDP : IsLDPChannel ε Q) {y : Y} (hy : IsActiveCol Q y) :
    0 < pushforwardDist Q p y := by
  obtain ⟨x₀, hx₀⟩ := hp.exists_pos
  have hq₀ : 0 < Q x₀ y := hy.pos_of_ldp hM hLDP x₀
  rw [pushforwardDist_apply]
  refine lt_of_lt_of_le (mul_pos hx₀ hq₀) ?_
  exact Finset.single_le_sum (fun x _ ↦ mul_nonneg (hp.nonneg x) (hM.nonneg x y))
    (Finset.mem_univ x₀)

/-- At an inactive column $y$, $(Q^\top p)(y) = 0$. -/
lemma pushforwardDist_eq_zero_of_not_isActiveCol [Fintype X] {p : X → ℝ} {Q : X → Y → ℝ}
    {y : Y} (hy : ¬ IsActiveCol Q y) : pushforwardDist Q p y = 0 := by
  rw [pushforwardDist_apply]
  exact Finset.sum_eq_zero fun x _ ↦ by simp [eq_zero_of_not_isActiveCol hy x]

/-- For any two probability distributions $p, q$ and $\varepsilon$-LDP Markov channel $Q$,
$(Q^\top p)(y) = 0 \iff (Q^\top q)(y) = 0$. -/
lemma pushforwardDist_eq_zero_iff [Fintype X] [Fintype Y] {ε : ℝ} {p q : X → ℝ}
    {Q : X → Y → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hM : InformationTheory.IsDiscreteMarkovKernel Q) (hLDP : IsLDPChannel ε Q) (y : Y) :
    pushforwardDist Q p y = 0 ↔ pushforwardDist Q q y = 0 := by
  by_cases hy : IsActiveCol Q y
  · exact iff_of_false (pushforwardDist_pos_of_isActiveCol hp hM hLDP hy).ne'
      (pushforwardDist_pos_of_isActiveCol hq hM hLDP hy).ne'
  · exact iff_of_true (pushforwardDist_eq_zero_of_not_isActiveCol hy)
      (pushforwardDist_eq_zero_of_not_isActiveCol hy)

/-- The high set $H_y = \{x \in X : Q(x, y) = \max_{x' \in X} Q(x', y)\}$ of column $y$. -/
noncomputable def highSet [Fintype X] [Nonempty X] (Q : X → Y → ℝ) (y : Y) : Set X :=
  {x : X | Q x y = Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ Q x' y)}

/-- Unfolding formula for `Papers.arxiv_2606_07443.highSet`. -/
lemma highSet_def [Fintype X] [Nonempty X] (Q : X → Y → ℝ) (y : Y) :
    highSet Q y = {x : X | Q x y = Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ Q x' y)} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2606_07443.highSet`. -/
@[simp, grind =]
lemma mem_highSet_iff [Fintype X] [Nonempty X] {Q : X → Y → ℝ} {y : Y} {x : X} :
    x ∈ highSet Q y ↔ Q x y = Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ Q x' y) := by
  rfl

/-- Every column on a nonempty finite input alphabet has a nonempty high set. -/
lemma highSet_nonempty [Fintype X] [Nonempty X] (Q : X → Y → ℝ) (y : Y) :
    (highSet Q y).Nonempty := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x' ↦ Q x' y)
  exact ⟨x, hx.symm⟩

/-- The canonical column scale $\theta_y = e^{-\varepsilon} \max_{x' \in X} Q(x', y)$
of column $y$. -/
noncomputable def colScale [Fintype X] [Nonempty X] (ε : ℝ) (Q : X → Y → ℝ) (y : Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ Q x' y) * Real.exp (-ε)

/-- Unfolding formula for `Papers.arxiv_2606_07443.colScale`. -/
lemma colScale_def [Fintype X] [Nonempty X] (ε : ℝ) (Q : X → Y → ℝ) (y : Y) :
    colScale ε Q y =
      Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ Q x' y) * Real.exp (-ε) := by rfl

/-- For an active column of an $\varepsilon$-LDP Markov channel, `colScale ε Q y` is strictly
positive. -/
lemma colScale_pos_of_isActiveCol [Fintype X] [Nonempty X] [Fintype Y] {ε : ℝ} {Q : X → Y → ℝ}
    (hM : InformationTheory.IsDiscreteMarkovKernel Q) (hLDP : IsLDPChannel ε Q)
    {y : Y} (hy : IsActiveCol Q y) : 0 < colScale ε Q y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hpos : 0 < Q x₀ y := hy.pos_of_ldp hM hLDP x₀
  have hle : Q x₀ y ≤ Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ Q x' y) :=
    Finset.le_sup' (fun x' ↦ Q x' y) (Finset.mem_univ x₀)
  exact mul_pos (lt_of_lt_of_le hpos hle) (Real.exp_pos (-ε))

/-- An $\varepsilon$-LDP channel $Q : X \to Y \to \mathbb{R}$ is a *staircase mechanism* if for
every active column $y$ and all $x, x' \in X$,
$Q(x, y) / Q(x', y) \in \{e^{-\varepsilon}, 1, e^\varepsilon\}$. -/
def IsStaircase (ε : ℝ) (Q : X → Y → ℝ) : Prop :=
  IsLDPChannel ε Q ∧ ∀ y : Y, IsActiveCol Q y → ∀ x x' : X,
    Q x y / Q x' y = Real.exp (-ε) ∨ Q x y / Q x' y = 1 ∨ Q x y / Q x' y = Real.exp ε

/-- Unfolding formula for `Papers.arxiv_2606_07443.IsStaircase`. -/
lemma isStaircase_def (ε : ℝ) (Q : X → Y → ℝ) :
    IsStaircase ε Q = (IsLDPChannel ε Q ∧ ∀ y : Y, IsActiveCol Q y → ∀ x x' : X,
      Q x y / Q x' y = Real.exp (-ε) ∨ Q x y / Q x' y = 1 ∨ Q x y / Q x' y = Real.exp ε) := by
  rfl

/-- Characterization of `Papers.arxiv_2606_07443.IsStaircase`. -/
@[simp, grind =]
lemma isStaircase_iff {ε : ℝ} {Q : X → Y → ℝ} :
    IsStaircase ε Q ↔ IsLDPChannel ε Q ∧ ∀ y : Y, IsActiveCol Q y → ∀ x x' : X,
      Q x y / Q x' y = Real.exp (-ε) ∨ Q x y / Q x' y = 1 ∨ Q x y / Q x' y = Real.exp ε := by
  rfl

/-- Parametric staircase representation of every active column using `colScale ε Q y` and
`highSet Q y` (including constant columns with `highSet Q y = Set.univ`). -/
theorem IsStaircase.eq_colScale_highSet [Fintype X] [Nonempty X] [Fintype Y] {ε : ℝ} (hε : 0 < ε)
    {Q : X → Y → ℝ} (hM : InformationTheory.IsDiscreteMarkovKernel Q) (hS : IsStaircase ε Q)
    {y : Y} (hy : IsActiveCol Q y) (x : X) :
    Q x y = colScale ε Q y * (1 + (Real.exp ε - 1) * (highSet Q y).indicator 1 x) := by
  classical
  have hpos : ∀ x' : X, 0 < Q x' y := hy.pos_of_ldp hM hS.1
  set M := Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ Q x' y)
  obtain ⟨x_max, _, hx_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x' ↦ Q x' y)
  have hM_pos : 0 < M := by
    dsimp [M]
    rw [hx_max]
    exact hpos x_max
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hexp_neg_lt : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)
  by_cases hxH : x ∈ highSet Q y
  · rw [mem_highSet_iff] at hxH
    rw [Set.indicator_of_mem (mem_highSet_iff.mpr hxH), Pi.one_apply, colScale_def, hxH]
    have hcancel : Real.exp (-ε) * (1 + (Real.exp ε - 1) * 1) = 1 := by
      rw [mul_one, add_sub_cancel, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      M = M * (Real.exp (-ε) * (1 + (Real.exp ε - 1) * 1)) := by rw [hcancel, mul_one]
      _ = M * Real.exp (-ε) * (1 + (Real.exp ε - 1) * 1) := by ring
  · rw [Set.indicator_of_notMem hxH, mul_zero, add_zero, colScale_def, mul_one]
    have hlt : Q x y < M :=
      lt_of_le_of_ne (Finset.le_sup' (fun x' ↦ Q x' y) (Finset.mem_univ x))
        (fun heq ↦ hxH (mem_highSet_iff.mpr heq))
    have hdiv_lt : Q x y / M < 1 := (div_lt_one hM_pos).mpr hlt
    have hcases := hS.2 y hy x x_max
    rw [← hx_max] at hcases
    rcases hcases with heq | heq | heq
    · rw [div_eq_iff hM_pos.ne'] at heq
      exact heq.trans (mul_comm _ _)
    · linarith
    · linarith

/-- Any channel whose columns are either identically zero or of staircase form
$\theta_y(1 + (e^\varepsilon - 1)\mathbf{1}\{x \in H_y\})$ with $\theta_y > 0$ and $\varepsilon > 0$
is a staircase channel. -/
theorem isStaircase_of_staircase_form {ε : ℝ} (hε : 0 < ε) {Q : X → Y → ℝ}
    (hform : ∀ y : Y, (∀ x : X, Q x y = 0) ∨
      ∃ (θ : ℝ) (H : Set X), 0 < θ ∧ ∀ x : X,
        Q x y = θ * (1 + (Real.exp ε - 1) * H.indicator 1 x)) :
    IsStaircase ε Q := by
  classical
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
  refine ⟨fun x x' y ↦ ?_, fun y hy x x' ↦ ?_⟩
  · rcases hform y with hzero | ⟨θ, H, hθ, hcol⟩
    · simp [hzero]
    · rw [hcol x, hcol x']
      by_cases hx : x ∈ H <;> by_cases hx' : x' ∈ H
      · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx', Pi.one_apply, mul_one,
          add_sub_cancel]
        exact le_mul_of_one_le_left (mul_nonneg hθ.le (Real.exp_nonneg ε)) hexp_ge
      · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem hx', Pi.one_apply, mul_one,
          add_sub_cancel, mul_zero, add_zero]
        exact le_of_eq (mul_comm θ (Real.exp ε))
      · simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem hx', mul_zero, add_zero,
          Pi.one_apply, mul_one, add_sub_cancel]
        have h1 : 1 ≤ Real.exp ε * Real.exp ε :=
          one_le_mul_of_one_le_of_one_le hexp_ge hexp_ge
        calc
          θ ≤ θ * (Real.exp ε * Real.exp ε) := le_mul_of_one_le_right hθ.le h1
          _ = Real.exp ε * (θ * Real.exp ε) := by ring
      · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', mul_zero, add_zero,
          mul_one]
        exact le_mul_of_one_le_left hθ.le hexp_ge
  · rcases hform y with hzero | ⟨θ, H, hθ, hcol⟩
    · exfalso; obtain ⟨x₀, hx₀⟩ := hy; exact hx₀ (hzero x₀)
    · rw [hcol x, hcol x']
      have hθ_ne : θ ≠ 0 := hθ.ne'
      have hexp_ne : Real.exp ε ≠ 0 := Real.exp_ne_zero ε
      by_cases hx : x ∈ H <;> by_cases hx' : x' ∈ H
      · right; left
        simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx', Pi.one_apply, mul_one,
          add_sub_cancel]
        exact div_self (mul_ne_zero hθ_ne hexp_ne)
      · right; right
        simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem hx', Pi.one_apply, mul_one,
          add_sub_cancel, mul_zero, add_zero]
        field_simp [hθ_ne]
      · left
        simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem hx', mul_zero, add_zero,
          Pi.one_apply, mul_one, add_sub_cancel]
        rw [Real.exp_neg]
        field_simp [hθ_ne, hexp_ne]
      · right; left
        simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', mul_zero, add_zero,
          mul_one]
        exact div_self hθ_ne

/-- When $\varepsilon > 0$, $\theta > 0$, and $H \subseteq X$ is nonempty, a column of the form
$Q(x, y) = \theta(1 + (e^\varepsilon - 1)\mathbf{1}\{x \in H\})$ is active with canonical high
set $H$ and column scale $\theta$. -/
lemma active_highSet_colScale_of_staircase_form [Fintype X] [Nonempty X] {ε θ : ℝ} (hε : 0 < ε)
    (hθ : 0 < θ) {H : Set X} (hH : H.Nonempty) {Q : X → Y → ℝ} {y : Y}
    (hcol : ∀ x : X, Q x y = θ * (1 + (Real.exp ε - 1) * H.indicator 1 x)) :
    IsActiveCol Q y ∧ highSet Q y = H ∧ colScale ε Q y = θ := by
  classical
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  obtain ⟨x_h, hx_h⟩ := hH
  have hval_in : ∀ x ∈ H, Q x y = θ * Real.exp ε := fun x hx ↦ by
    rw [hcol x, Set.indicator_of_mem hx, Pi.one_apply, mul_one, add_sub_cancel]
  have hval_out : ∀ x ∉ H, Q x y = θ := fun x hx ↦ by
    rw [hcol x, Set.indicator_of_notMem hx, mul_zero, add_zero, mul_one]
  have hact : IsActiveCol Q y := ⟨x_h, by rw [hval_in x_h hx_h]; positivity⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ Q x' y) = θ * Real.exp ε := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
      by_cases hx : x ∈ H
      · rw [hval_in x hx]
      · rw [hval_out x hx]; exact le_mul_of_one_le_right hθ.le hexp_gt.le
    · rw [← hval_in x_h hx_h]
      exact Finset.le_sup' (fun x' ↦ Q x' y) (Finset.mem_univ x_h)
  have hhigh : highSet Q y = H := by
    ext x
    rw [mem_highSet_iff, hsup]
    by_cases hx : x ∈ H
    · exact iff_of_true (hval_in x hx) hx
    · refine iff_of_false ?_ hx
      rw [hval_out x hx]
      nlinarith
  have hscale : colScale ε Q y = θ := by
    rw [colScale_def, hsup, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact ⟨hact, hhigh, hscale⟩

/-- A subset $H \subseteq X$ of a linearly ordered alphabet is *LR-contiguous* if it is
order-convex: $a \le b \le c$ with $a, c \in H$ implies $b \in H$. -/
def IsLRContiguous [LinearOrder X] (H : Set X) : Prop :=
  ∀ a ∈ H, ∀ b : X, ∀ c ∈ H, a ≤ b → b ≤ c → b ∈ H

/-- Unfolding formula for `Papers.arxiv_2606_07443.IsLRContiguous`. -/
lemma isLRContiguous_def [LinearOrder X] (H : Set X) :
    IsLRContiguous H = (∀ a ∈ H, ∀ b : X, ∀ c ∈ H, a ≤ b → b ≤ c → b ∈ H) := by rfl

/-- Characterization of `Papers.arxiv_2606_07443.IsLRContiguous`. -/
@[simp, grind =]
lemma isLRContiguous_iff [LinearOrder X] {H : Set X} :
    IsLRContiguous H ↔ ∀ a ∈ H, ∀ b : X, ∀ c ∈ H, a ≤ b → b ≤ c → b ∈ H := by rfl

/-- A subset $H \subseteq X$ is LR-contiguous if and only if no strictly increasing triple
$a < b < c$ has pattern $(1, 0, 1)$, i.e., $a \in H$, $b \notin H$, $c \in H$. -/
theorem isLRContiguous_iff_no_101 [LinearOrder X] {H : Set X} :
    IsLRContiguous H ↔ ∀ a b c : X, a < b → b < c → a ∈ H → c ∈ H → b ∈ H := by
  refine ⟨fun h a b c hab hbc ha hc ↦ h a ha b c hc hab.le hbc.le, fun h a ha b c hc hab hbc ↦ ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact ha
  rcases eq_or_lt_of_le hbc with rfl | hbc'
  · exact hc
  exact h a b c hab' hbc' ha hc

/-- On a finite linearly ordered type, a nonempty subset $H$ is LR-contiguous if and only if
$H = [a, b]$ for some $a \le b$. -/
theorem isLRContiguous_iff_exists_Icc [Finite X] [LinearOrder X] {H : Set X} (hH : H.Nonempty) :
    IsLRContiguous H ↔ ∃ a b : X, a ≤ b ∧ H = Set.Icc a b := by
  classical
  have : Fintype X := Fintype.ofFinite X
  refine ⟨fun hcontig ↦ ?_, ?_⟩
  · set S := H.toFinset
    have hS : S.Nonempty := Set.toFinset_nonempty.mpr hH
    refine ⟨S.min' hS, S.max' hS, Finset.min'_le _ _ (Finset.max'_mem S hS), ?_⟩
    ext x
    simp only [Set.mem_Icc]
    refine ⟨fun hx ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    · have hxS : x ∈ S := Set.mem_toFinset.mpr hx
      exact ⟨Finset.min'_le S x hxS, Finset.le_max' S x hxS⟩
    · exact hcontig (S.min' hS) (Set.mem_toFinset.mp (Finset.min'_mem S hS)) x
        (S.max' hS) (Set.mem_toFinset.mp (Finset.max'_mem S hS)) hlo hhi
  · rintro ⟨a, b, _, rfl⟩ x hx y z hz hxy hyz
    exact ⟨hx.1.trans hxy, hyz.trans hz.2⟩

/-- An LR-contiguous partition $\pi = (B_1, \dots, B_s)$ of $[k]$ into $s$ nonempty closed
intervals ordered strictly from left to right. -/
@[ext]
structure LRPartition (k s : ℕ) where
  /-- The $j$-th block $B_j \subseteq \mathrm{Fin}\,k$. -/
  block : Fin s → Finset (Fin k)
  /-- Every block $B_j$ is nonempty. -/
  nonempty : ∀ j : Fin s, (block j).Nonempty
  /-- Every block $B_j$ is a closed interval $[a_j, b_j]$. -/
  interval : ∀ j : Fin s, ∃ a b : Fin k, a ≤ b ∧ block j = Finset.Icc a b
  /-- Blocks are strictly ordered: for $j_1 < j_2$, every element of $B_{j_1}$ is strictly less
  than every element of $B_{j_2}$. -/
  ordered : ∀ j₁ j₂ : Fin s, j₁ < j₂ → ∀ x ∈ block j₁, ∀ y ∈ block j₂, x < y
  /-- The blocks cover $\mathrm{Fin}\,k$. -/
  cover : ∀ x : Fin k, ∃ j : Fin s, x ∈ block j

/-- Distinct blocks of an `LRPartition` are disjoint. -/
lemma LRPartition.disjoint {k s : ℕ} (π : LRPartition k s) {j₁ j₂ : Fin s} (hne : j₁ ≠ j₂) :
    Disjoint (π.block j₁) (π.block j₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (π.ordered j₁ j₂ hlt x hx₁ x hx₂).false
  · exact (π.ordered j₂ j₁ hgt x hx₂ x hx₁).false

/-- Every element $x \in \mathrm{Fin}\,k$ belongs to a unique block of `π : LRPartition k s`. -/
lemma LRPartition.existsUnique_block {k s : ℕ} (π : LRPartition k s) (x : Fin k) :
    ∃! j : Fin s, x ∈ π.block j := by
  obtain ⟨j, hj⟩ := π.cover x
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (π.disjoint hne) hj' hj

/-- The number of blocks $s$ of an `LRPartition k s` satisfies $s \le k$. -/
lemma LRPartition.card_le {k s : ℕ} (π : LRPartition k s) : s ≤ k := by
  let f : Fin s → Fin k := fun j ↦ (π.nonempty j).choose
  have hf : Function.Injective f := by
    intro j₁ j₂ heq
    by_contra hne
    have h₁ : f j₁ ∈ π.block j₁ := (π.nonempty j₁).choose_spec
    have h₂ : f j₂ ∈ π.block j₂ := (π.nonempty j₂).choose_spec
    rw [heq] at h₁
    exact Finset.disjoint_left.mp (π.disjoint hne) h₁ h₂
  simpa using Fintype.card_le_of_injective f hf

/-- If $k > 0$, any `LRPartition k s` has $s \ge 1$. -/
lemma LRPartition.one_le_of_pos {k s : ℕ} (hk : 0 < k) (π : LRPartition k s) : 1 ≤ s := by
  obtain ⟨j, _⟩ := π.cover ⟨0, hk⟩
  exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.2)

/-- The type `LRPartition k s` is finite. -/
instance instFiniteLRPartition (k s : ℕ) : Finite (LRPartition k s) :=
  Finite.of_injective LRPartition.block fun _ _ h ↦ LRPartition.ext h

/-- The trivial $1$-block partition of $\mathrm{Fin}\,k$ ($k > 0$). -/
def LRPartition.trivial {k : ℕ} (hk : 0 < k) : LRPartition k 1 where
  block _ := Finset.univ
  nonempty _ := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  interval _ := ⟨⟨0, hk⟩, ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩,
    Fin.mk_le_mk.mpr (Nat.zero_le _), by
      ext x
      simp only [Finset.mem_univ, Finset.mem_Icc, Fin.le_iff_val_le_val, true_iff]
      exact ⟨Nat.zero_le _, Nat.le_pred_of_lt x.2⟩⟩
  ordered j₁ j₂ hlt := absurd (Subsingleton.elim j₁ j₂) hlt.ne
  cover x := ⟨0, Finset.mem_univ x⟩

/-- The sort--partition--randomize (SPR) mechanism
$Q^\pi : \mathrm{Fin}\,k \to \mathrm{Fin}\,s \to \mathbb{R}$ associated with an LR-contiguous
partition $\pi = (B_1, \dots, B_s)$: $Q^\pi(x, j) = e^\varepsilon / (e^\varepsilon + s - 1)$
if $x \in B_j$ and $1 / (e^\varepsilon + s - 1)$ otherwise. -/
noncomputable def sprChannel {k s : ℕ} (ε : ℝ) (π : LRPartition k s)
    (x : Fin k) (j : Fin s) : ℝ :=
  (if x ∈ π.block j then Real.exp ε else 1) / (Real.exp ε + (s : ℝ) - 1)

/-- Unfolding formula for `Papers.arxiv_2606_07443.sprChannel`. -/
lemma sprChannel_def {k s : ℕ} (ε : ℝ) (π : LRPartition k s) :
    sprChannel ε π =
      fun x j ↦ (if x ∈ π.block j then Real.exp ε else 1) / (Real.exp ε + (s : ℝ) - 1) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.sprChannel`. -/
@[simp, grind =]
lemma sprChannel_apply {k s : ℕ} (ε : ℝ) (π : LRPartition k s) (x : Fin k) (j : Fin s) :
    sprChannel ε π x j =
      (if x ∈ π.block j then Real.exp ε else 1) / (Real.exp ε + (s : ℝ) - 1) := by rfl

/-- For $k > 0$ and $\varepsilon \ge 0$, every SPR mechanism `sprChannel ε π` belongs to
`ldpChannelSet (Fin k) (Fin s) ε`. -/
theorem sprChannel_mem_ldpChannelSet {k s : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε)
    (π : LRPartition k s) : sprChannel ε π ∈ ldpChannelSet (Fin k) (Fin s) ε := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast π.one_le_of_pos hk
  have hden : 0 < Real.exp ε + (s : ℝ) - 1 := by linarith [Real.exp_pos ε]
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  refine ⟨?_, ?_⟩
  · rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x j ↦ div_nonneg (by split_ifs; exacts [Real.exp_nonneg ε, zero_le_one]) hden.le,
      fun x ↦ ?_⟩
    obtain ⟨j₀, hj₀, huniq⟩ := π.existsUnique_block x
    simp only [sprChannel_apply, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hden.ne']
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun j : Fin s ↦ if x ∈ π.block j then Real.exp ε else (1 : ℝ)) (Finset.mem_univ j₀)).symm
    have herase : ∑ j ∈ Finset.univ.erase j₀,
        (if x ∈ π.block j then Real.exp ε else (1 : ℝ)) = ((s - 1 : ℕ) : ℝ) := by
      have hcongr : ∑ j ∈ Finset.univ.erase j₀,
          (if x ∈ π.block j then Real.exp ε else (1 : ℝ)) =
            ∑ _ ∈ Finset.univ.erase j₀, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        exact ite_eq_right fun hmem ↦ hne (huniq j hmem)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsplit, ite_eq_left hj₀, herase, Nat.cast_sub (π.one_le_of_pos hk), Nat.cast_one]
    ring
  · intro x x' j
    simp only [sprChannel_apply]
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hden.le
    by_cases hx : x ∈ π.block j <;> by_cases hx' : x' ∈ π.block j
    · simp only [hx, hx', ↓reduceIte]
      exact le_mul_of_one_le_left (Real.exp_nonneg ε) hexp_ge
    · simp [hx, hx']
    · simp only [hx, hx', ↓reduceIte]
      calc
        (1 : ℝ) ≤ Real.exp ε * 1 := by linarith
        _ ≤ Real.exp ε * Real.exp ε := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_nonneg ε)
    · simp only [hx, hx', ↓reduceIte]
      linarith

/-- For $k > 0$ and $\varepsilon > 0$, every column of `sprChannel ε π` is active, has high set
`π.block j`, and is a staircase channel with LR-contiguous high sets. -/
theorem isStaircase_sprChannel {k s : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (π : LRPartition k s) :
    IsStaircase ε (sprChannel ε π) ∧
      ∀ j : Fin s, IsActiveCol (sprChannel ε π) j ∧
        @highSet (Fin k) (Fin s) _ ⟨⟨0, hk⟩⟩ (sprChannel ε π) j = (π.block j : Set (Fin k)) ∧
        IsLRContiguous (@highSet (Fin k) (Fin s) _ ⟨⟨0, hk⟩⟩ (sprChannel ε π) j) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast π.one_le_of_pos hk
  have hden : 0 < Real.exp ε + (s : ℝ) - 1 := by linarith [Real.exp_pos ε]
  have hθ : 0 < 1 / (Real.exp ε + (s : ℝ) - 1) := one_div_pos.mpr hden
  have hform : ∀ j : Fin s, ∀ x : Fin k,
      sprChannel ε π x j =
        (1 / (Real.exp ε + (s : ℝ) - 1)) *
          (1 + (Real.exp ε - 1) * (π.block j : Set (Fin k)).indicator 1 x) := by
    intro j x
    rw [sprChannel_apply]
    by_cases hx : x ∈ π.block j
    · rw [ite_eq_left hx, Set.indicator_of_mem (Finset.mem_coe.mpr hx), Pi.one_apply]
      ring
    · rw [ite_eq_right hx, Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx)]
      ring
  have hst : IsStaircase ε (sprChannel ε π) :=
    isStaircase_of_staircase_form hε fun j ↦ Or.inr ⟨_, _, hθ, hform j⟩
  refine ⟨hst, fun j ↦ ?_⟩
  have hne : (π.block j : Set (Fin k)).Nonempty := Finset.coe_nonempty.mpr (π.nonempty j)
  obtain ⟨hact, hhigh, _⟩ := active_highSet_colScale_of_staircase_form hε hθ hne (hform j)
  refine ⟨hact, hhigh, ?_⟩
  rw [hhigh]
  obtain ⟨a, b, hab, heq⟩ := π.interval j
  rw [heq, Finset.coe_Icc]
  exact (isLRContiguous_iff_exists_Icc (by rw [heq, Finset.coe_Icc] at hne; exact hne)).mpr
    ⟨a, b, hab, rfl⟩

/-- A pair $(u, v) \in (Y \to \mathbb{R}) \times (Y \to \mathbb{R})$ is *SPR-induced* if there exist
$s \in \mathbb{N}$, an LR-contiguous partition $\pi$ of $[k]$ into $s$ blocks, and a channel
$Q : \mathrm{Fin}\,k \to Y \to \mathbb{R}$ obtained from $Q^\pi$ by relabeling and zero-padding
such that $(u, v) = (Q^\top p, Q^\top q)$. -/
def IsSPRInduced {k : ℕ} (ε : ℝ) (p q : Fin k → ℝ) (Y : Type*)
    (u v : Y → ℝ) : Prop :=
  ∃ (s : ℕ) (π : LRPartition k s) (Q : Fin k → Y → ℝ),
    IsRelabeledZeroPadded (sprChannel ε π) Q ∧
    u = pushforwardDist Q p ∧ v = pushforwardDist Q q

/-- Unfolding formula for `Papers.arxiv_2606_07443.IsSPRInduced`. -/
lemma isSPRInduced_def {k : ℕ} (ε : ℝ) (p q : Fin k → ℝ) (Y : Type*)
    (u v : Y → ℝ) :
    IsSPRInduced ε p q Y u v =
      (∃ (s : ℕ) (π : LRPartition k s) (Q : Fin k → Y → ℝ),
        IsRelabeledZeroPadded (sprChannel ε π) Q ∧
        u = pushforwardDist Q p ∧ v = pushforwardDist Q q) := by rfl

/-- Characterization of `Papers.arxiv_2606_07443.IsSPRInduced`. -/
@[simp, grind =]
lemma isSPRInduced_iff {k : ℕ} {ε : ℝ} {p q : Fin k → ℝ} {Y : Type*}
    {u v : Y → ℝ} :
    IsSPRInduced ε p q Y u v ↔
      ∃ (s : ℕ) (π : LRPartition k s) (Q : Fin k → Y → ℝ),
        IsRelabeledZeroPadded (sprChannel ε π) Q ∧
        u = pushforwardDist Q p ∧ v = pushforwardDist Q q := by rfl

/-- Every SPR-induced pair $(u, v)$ belongs to `jointRange ε p q Y` when $k > 0$
and $\varepsilon \ge 0$. -/
lemma isSPRInduced_subset_jointRange {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε)
    (p q : Fin k → ℝ) (Y : Type*) [Fintype Y] :
    {uv : (Y → ℝ) × (Y → ℝ) | IsSPRInduced ε p q Y uv.1 uv.2} ⊆ jointRange ε p q Y := by
  rintro ⟨u, v⟩ ⟨s, π, Q, hpad, rfl, rfl⟩
  exact mem_jointRange_iff.mpr ⟨Q, hpad.mem_ldpChannelSet (sprChannel_mem_ldpChannelSet hk hε π),
    rfl, rfl⟩

/-- The set of all SPR-induced pairs $(u, v) \in (Y \to \mathbb{R}) \times (Y \to \mathbb{R})$ is
finite. -/
theorem finite_isSPRInduced {k : ℕ} (ε : ℝ) (p q : Fin k → ℝ) (Y : Type*) [Finite Y] :
    Set.Finite {uv : (Y → ℝ) × (Y → ℝ) | IsSPRInduced ε p q Y uv.1 uv.2} := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  let Index := Σ (s : Fin (k + 1)), LRPartition k s.1 × (Fin s.1 ↪ Y)
  have : Finite Index := inferInstance
  let eval : Index → (Y → ℝ) × (Y → ℝ) := fun idx ↦
    let Q := relabelPad idx.2.2 (sprChannel ε idx.2.1)
    (pushforwardDist Q p, pushforwardDist Q q)
  refine (Set.finite_range eval).subset ?_
  rintro ⟨u, v⟩ ⟨s, π, Q, hpad, rfl, rfl⟩
  obtain ⟨f, rfl⟩ := (isRelabeledZeroPadded_iff_eq_relabelPad (sprChannel ε π) Q).mp hpad
  have hsk : s < k + 1 := Nat.lt_succ_of_le π.card_le
  exact ⟨⟨⟨s, hsk⟩, π, f⟩, rfl⟩

/-- Illustrative $k = 6, s = 3$ LR-contiguous partition $\pi = ([0:1], [2:4], [5:5])$
(corresponding to 1-indexed $B_1 = [1:2], B_2 = [3:5], B_3 = [6:6]$). -/
def exampleLLRPartition : LRPartition 6 3 where
  block j := match j with
    | ⟨0, _⟩ => Finset.Icc 0 1
    | ⟨1, _⟩ => Finset.Icc 2 4
    | ⟨2, _⟩ => Finset.Icc 5 5
  nonempty j := by
    fin_cases j <;> decide
  interval j := by
    fin_cases j
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨2, 4, by decide, rfl⟩
    · exact ⟨5, 5, by decide, rfl⟩
  ordered j₁ j₂ hlt x hx y hy := by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [Finset.mem_Icc] <;> omega
  cover x := by
    fin_cases x <;> decide

/-- Explicit transition entries of the $6 \times 3$ SPR channel
`sprChannel ε exampleLLRPartition`. -/
theorem exampleLLRChannel_eq (ε : ℝ) :
    (∀ x ∈ ({0, 1} : Finset (Fin 6)),
      sprChannel ε exampleLLRPartition x 0 = Real.exp ε / (Real.exp ε + 2) ∧
      sprChannel ε exampleLLRPartition x 1 = 1 / (Real.exp ε + 2) ∧
      sprChannel ε exampleLLRPartition x 2 = 1 / (Real.exp ε + 2)) ∧
    (∀ x ∈ ({2, 3, 4} : Finset (Fin 6)),
      sprChannel ε exampleLLRPartition x 0 = 1 / (Real.exp ε + 2) ∧
      sprChannel ε exampleLLRPartition x 1 = Real.exp ε / (Real.exp ε + 2) ∧
      sprChannel ε exampleLLRPartition x 2 = 1 / (Real.exp ε + 2)) ∧
    (sprChannel ε exampleLLRPartition 5 0 = 1 / (Real.exp ε + 2) ∧
     sprChannel ε exampleLLRPartition 5 1 = 1 / (Real.exp ε + 2) ∧
     sprChannel ε exampleLLRPartition 5 2 = Real.exp ε / (Real.exp ε + 2)) := by
  have hcast : Real.exp ε + 3 - 1 = Real.exp ε + 2 := by ring
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · fin_cases hx <;> simp [sprChannel_apply, exampleLLRPartition, hcast]
  · fin_cases hx <;> simp [sprChannel_apply, exampleLLRPartition, hcast]
  · simp [sprChannel_apply, exampleLLRPartition, hcast]

end StaircaseAndSPR

end Papers.arxiv_2606_07443
