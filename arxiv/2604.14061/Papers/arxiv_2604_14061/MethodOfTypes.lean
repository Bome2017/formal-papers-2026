module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Method of Types: Rational Distributions, Empirical Types, and Discrete Mutual Information

This module formalizes Section II-C (Definition 1 and discrete empirical/information foundations)
of Jingbo Liu, *Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral*
(`arXiv:2604.14061v1`, `CC0 1.0`):

* `IsIntMultiplePMF`, `IsRationalPMF`, and `commonIntMultiples` (Definition 1, `\label{def2}`,
  and eq. (357)).
* `empCount`, `empWeight`, `seqTypeClass`, and `condSeqTypeClass` (sequence types and type classes).
* `marginalFst`, `marginalSnd`, `discreteEntropy`, and `discreteMutualInfo`, together with the
  bridge `mutualInfo_finiteProbMeasure_eq_ofReal` to `InformationTheory.mutualInfo`.

## Main declarations

* `Papers.«arxiv-2604.14061».IsIntMultiplePMF`,
  `Papers.«arxiv-2604.14061».IsRationalPMF`,
  `Papers.«arxiv-2604.14061».commonIntMultiples`,
  `Papers.«arxiv-2604.14061».exists_ge_mem_commonIntMultiples`,
  `Papers.«arxiv-2604.14061».infinite_commonIntMultiples`
* `Papers.«arxiv-2604.14061».empCount`,
  `Papers.«arxiv-2604.14061».empWeight`,
  `Papers.«arxiv-2604.14061».seqTypeClass`,
  `Papers.«arxiv-2604.14061».condSeqTypeClass`,
  `Papers.«arxiv-2604.14061».seqTypeClass_nonempty_iff`
* `Papers.«arxiv-2604.14061».marginalFst`,
  `Papers.«arxiv-2604.14061».marginalSnd`,
  `Papers.«arxiv-2604.14061».discreteEntropy`,
  `Papers.«arxiv-2604.14061».discreteMutualInfo`,
  `Papers.«arxiv-2604.14061».mutualInfo_finiteProbMeasure_eq_ofReal`,
  `Papers.«arxiv-2604.14061».discreteMutualInfo_eq_toReal_mutualInfo`

## Source correspondence

* `ISIT2026.tex`:
  - Definition 1 (`\label{def2}`, lines 217–220): `IsIntMultiplePMF`, `IsRationalPMF`,
    `seqTypeClass`.
  - Lemma 1 setup (lines 224–233): `condSeqTypeClass`, `discreteMutualInfo`.
  - Lemma 2 setup (eq. (357)): `commonIntMultiples`, `infinite_commonIntMultiples`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_14061

section RationalDistributions

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A real weight vector `p : α → ℝ` is an **$N$-integer probability mass function** if `N > 0`,
`MeasureTheory.IsWeightVec p`, and every `p a` is an integer multiple `k / N` of `1 / N`. -/
def IsIntMultiplePMF (N : ℕ) (p : α → ℝ) : Prop :=
  0 < N ∧ MeasureTheory.IsWeightVec p ∧ ∀ a : α, ∃ k : ℕ, p a = (k : ℝ) / (N : ℝ)

/-- Definitional unfolding of `IsIntMultiplePMF`. -/
theorem isIntMultiplePMF_def (N : ℕ) (p : α → ℝ) : IsIntMultiplePMF N p =
    (0 < N ∧ MeasureTheory.IsWeightVec p ∧ ∀ a : α, ∃ k : ℕ, p a = (k : ℝ) / (N : ℝ)) := by
  rfl

/-- Characterization of `IsIntMultiplePMF`. -/
@[simp, grind =]
theorem isIntMultiplePMF_iff {N : ℕ} {p : α → ℝ} : IsIntMultiplePMF N p ↔
    0 < N ∧ MeasureTheory.IsWeightVec p ∧ ∀ a : α, ∃ k : ℕ, p a = (k : ℝ) / (N : ℝ) := by
  rfl

/-- If `IsIntMultiplePMF N p`, then `0 < N`. -/
theorem IsIntMultiplePMF.pos {N : ℕ} {p : α → ℝ} (hp : IsIntMultiplePMF N p) : 0 < N := hp.1

/-- If `IsIntMultiplePMF N p`, then `p` is a probability weight vector. -/
theorem IsIntMultiplePMF.isWeightVec {N : ℕ} {p : α → ℝ} (hp : IsIntMultiplePMF N p) :
    MeasureTheory.IsWeightVec p := hp.2.1

/-- If `IsIntMultiplePMF N p`, every entry `p a` has the form `(k : ℝ) / (N : ℝ)`. -/
theorem IsIntMultiplePMF.exists_nat_eq_div {N : ℕ} {p : α → ℝ} (hp : IsIntMultiplePMF N p)
    (a : α) : ∃ k : ℕ, p a = (k : ℝ) / (N : ℝ) := hp.2.2 a

/-- If `IsIntMultiplePMF N p`, there exists `k : α → ℕ` summing to `N` with `p a = k a / N`. -/
theorem IsIntMultiplePMF.exists_count_vec {N : ℕ} {p : α → ℝ} (hp : IsIntMultiplePMF N p) :
    ∃ k : α → ℕ, (∑ a : α, k a = N) ∧ ∀ a : α, p a = (k a : ℝ) / (N : ℝ) := by
  choose k hk using hp.2.2
  have hsum : (∑ a : α, (k a : ℝ)) / (N : ℝ) = 1 := by
    rw [Finset.sum_div, ← hp.isWeightVec.sum_eq_one]
    exact Finset.sum_congr rfl fun a _ ↦ (hk a).symm
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hp.pos.ne'), one_mul, ← Nat.cast_sum] at hsum
  exact ⟨k, Nat.cast_injective hsum, hk⟩

/-- Scaling an $N$-integer distribution by `m > 0` yields an `(m * N)`-integer distribution. -/
theorem IsIntMultiplePMF.mul_left {N m : ℕ} {p : α → ℝ} (hp : IsIntMultiplePMF N p)
    (hm : 0 < m) : IsIntMultiplePMF (m * N) p :=
  ⟨Nat.mul_pos hm hp.pos, hp.isWeightVec, fun a ↦
    let ⟨k, hk⟩ := hp.exists_nat_eq_div a
    ⟨m * k, by rw [hk, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm.ne')]⟩⟩

/-- A probability distribution `p : α → ℝ` is **rational** if `IsIntMultiplePMF N p` for some `N`.
-/
def IsRationalPMF (p : α → ℝ) : Prop := ∃ N : ℕ, IsIntMultiplePMF N p

/-- Definitional unfolding of `IsRationalPMF`. -/
theorem isRationalPMF_def (p : α → ℝ) : IsRationalPMF p = ∃ N : ℕ, IsIntMultiplePMF N p := by
  rfl

/-- Characterization of `IsRationalPMF`. -/
@[simp, grind =]
theorem isRationalPMF_iff {p : α → ℝ} : IsRationalPMF p ↔ ∃ N : ℕ, IsIntMultiplePMF N p := by
  rfl

/-- Every $N$-integer probability distribution is rational. -/
theorem IsIntMultiplePMF.isRationalPMF {N : ℕ} {p : α → ℝ} (hp : IsIntMultiplePMF N p) :
    IsRationalPMF p := ⟨N, hp⟩

/-- Every rational probability distribution is a valid probability weight vector. -/
theorem IsRationalPMF.isWeightVec {p : α → ℝ} (hp : IsRationalPMF p) :
    MeasureTheory.IsWeightVec p := let ⟨_, hN⟩ := hp; hN.isWeightVec

/-- The set $\mathcal{I}(\gamma, \mu) = \{N \in \mathbb{N} \mid N\gamma \text{ and } N\mu \text{ are
integer}\}$ of common integer-multiple denominators of two finite distributions `γ` and `μ`. -/
def commonIntMultiples (γ : α → ℝ) (μ : β → ℝ) : Set ℕ :=
  {N : ℕ | IsIntMultiplePMF N γ ∧ IsIntMultiplePMF N μ}

/-- Definitional unfolding of `commonIntMultiples`. -/
theorem commonIntMultiples_def (γ : α → ℝ) (μ : β → ℝ) :
    commonIntMultiples γ μ = {N : ℕ | IsIntMultiplePMF N γ ∧ IsIntMultiplePMF N μ} := by
  rfl

/-- Membership characterization of `commonIntMultiples`. -/
@[simp, grind =]
theorem mem_commonIntMultiples_iff {γ : α → ℝ} {μ : β → ℝ} {N : ℕ} :
    N ∈ commonIntMultiples γ μ ↔ IsIntMultiplePMF N γ ∧ IsIntMultiplePMF N μ := by
  rfl

/-- If `γ` and `μ` are rational distributions, `commonIntMultiples γ μ` is cofinal in `ℕ`. -/
theorem exists_ge_mem_commonIntMultiples {γ : α → ℝ} {μ : β → ℝ}
    (hγ : IsRationalPMF γ) (hμ : IsRationalPMF μ) (M : ℕ) :
    ∃ N ≥ M, N ∈ commonIntMultiples γ μ := by
  obtain ⟨N₁, hN₁⟩ := hγ; obtain ⟨N₂, hN₂⟩ := hμ
  refine ⟨(M + 1) * (N₁ * N₂), by have := Nat.mul_pos hN₁.pos hN₂.pos; nlinarith,
    by rw [show (M + 1) * (N₁ * N₂) = ((M + 1) * N₂) * N₁ by ring]
       exact hN₁.mul_left (Nat.mul_pos (Nat.succ_pos M) hN₂.pos),
    by rw [show (M + 1) * (N₁ * N₂) = ((M + 1) * N₁) * N₂ by ring]
       exact hN₂.mul_left (Nat.mul_pos (Nat.succ_pos M) hN₁.pos)⟩

/-- If `γ` and `μ` are rational probability distributions, `commonIntMultiples γ μ` is infinite. -/
theorem infinite_commonIntMultiples {γ : α → ℝ} {μ : β → ℝ}
    (hγ : IsRationalPMF γ) (hμ : IsRationalPMF μ) : (commonIntMultiples γ μ).Infinite :=
  Set.infinite_of_forall_exists_gt fun a ↦
    let ⟨N, hN_ge, hN_mem⟩ := exists_ge_mem_commonIntMultiples hγ hμ (a + 1); ⟨N, hN_mem, hN_ge⟩

end RationalDistributions

section EmpiricalTypeClasses

variable {α 𝒳 𝒴 : Type*}

/-- The empirical occurrence count of symbol `a : α` in an `N`-tuple `x : Fin N → α`. -/
def empCount [DecidableEq α] {N : ℕ} (x : Fin N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ x i = a).card

/-- Definitional unfolding of `empCount`. -/
theorem empCount_def [DecidableEq α] {N : ℕ} (x : Fin N → α) (a : α) :
    empCount x a = (Finset.univ.filter fun i : Fin N ↦ x i = a).card := by
  rfl

/-- Every empirical count of an `N`-tuple is at most `N`. -/
theorem empCount_le [DecidableEq α] {N : ℕ} (x : Fin N → α) (a : α) :
    empCount x a ≤ N := by
  rw [empCount_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The empirical counts of any `N`-tuple sum to `N`. -/
@[simp, grind =]
theorem sum_empCount [Fintype α] [DecidableEq α] {N : ℕ} (x : Fin N → α) :
    ∑ a : α, empCount x a = N := by
  simp only [empCount_def]
  rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun i hia hib ↦
    hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)),
    show (Finset.univ.biUnion fun a : α ↦ Finset.univ.filter fun i : Fin N ↦ x i = a) =
      Finset.univ by ext i; simp, Finset.card_univ, Fintype.card_fin]

/-- The empirical weight (relative frequency) of symbol `a : α` in an `N`-tuple `x : Fin N → α`. -/
def empWeight [DecidableEq α] {N : ℕ} (x : Fin N → α) (a : α) : ℝ := (empCount x a : ℝ) / (N : ℝ)

/-- Definitional unfolding of `empWeight`. -/
theorem empWeight_def [DecidableEq α] {N : ℕ} (x : Fin N → α) (a : α) :
    empWeight x a = (empCount x a : ℝ) / (N : ℝ) := by
  rfl

/-- Every empirical weight is nonnegative. -/
theorem empWeight_nonneg [DecidableEq α] {N : ℕ} (x : Fin N → α) (a : α) :
    0 ≤ empWeight x a := by rw [empWeight_def]; positivity

/-- For `N > 0`, the empirical weights of an `N`-tuple sum to `1`. -/
theorem sum_empWeight [Fintype α] [DecidableEq α] {N : ℕ} (hN : 0 < N) (x : Fin N → α) :
    ∑ a : α, empWeight x a = 1 := by
  simp only [empWeight_def, ← Finset.sum_div, ← Nat.cast_sum, sum_empCount]
  exact div_self (Nat.cast_ne_zero.mpr hN.ne')

/-- For `N > 0`, the empirical weight vector `empWeight x` is a probability weight vector. -/
theorem isWeightVec_empWeight [Fintype α] [DecidableEq α] {N : ℕ} (hN : 0 < N)
    (x : Fin N → α) : MeasureTheory.IsWeightVec (empWeight x) :=
  ⟨empWeight_nonneg x, sum_empWeight hN x⟩

/-- For `N > 0`, `empWeight x` is an $N$-integer probability mass function. -/
theorem isIntMultiplePMF_empWeight [Fintype α] [DecidableEq α] {N : ℕ} (hN : 0 < N)
    (x : Fin N → α) : IsIntMultiplePMF N (empWeight x) :=
  ⟨hN, isWeightVec_empWeight hN x, fun a ↦ ⟨empCount x a, rfl⟩⟩

/-- Empirical counts are invariant under coordinate permutations `σ : Equiv.Perm (Fin N)`. -/
@[simp]
theorem empCount_comp_perm [DecidableEq α] {N : ℕ} (x : Fin N → α) (σ : Equiv.Perm (Fin N))
    (a : α) : empCount (x ∘ σ) a = empCount x a := by
  simp only [empCount_def, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i : Fin N ↦ if x i = a then 1 else 0)

/-- Empirical weights are invariant under coordinate permutations `σ : Equiv.Perm (Fin N)`. -/
@[simp]
theorem empWeight_comp_perm [DecidableEq α] {N : ℕ} (x : Fin N → α) (σ : Equiv.Perm (Fin N))
    (a : α) : empWeight (x ∘ σ) a = empWeight x a := by
  simp [empWeight_def]

/-- The **type class** of `p : α → ℝ`, consisting of all `x : Fin N → α` with `empWeight x = p`. -/
def seqTypeClass [Fintype α] [DecidableEq α] (N : ℕ) (p : α → ℝ) : Finset (Fin N → α) :=
  Finset.univ.filter fun x : Fin N → α ↦ ∀ a : α, empWeight x a = p a

/-- Definitional unfolding of `seqTypeClass`. -/
theorem seqTypeClass_def [Fintype α] [DecidableEq α] (N : ℕ) (p : α → ℝ) :
    seqTypeClass N p = Finset.univ.filter fun x : Fin N → α ↦ ∀ a : α, empWeight x a = p a := by
  rfl

/-- Membership characterization of `seqTypeClass`. -/
@[simp, grind =]
theorem mem_seqTypeClass_iff [Fintype α] [DecidableEq α] {N : ℕ} {p : α → ℝ} {x : Fin N → α} :
    x ∈ seqTypeClass N p ↔ ∀ a : α, empWeight x a = p a := by simp [seqTypeClass_def]

/-- `seqTypeClass N p` is invariant under coordinate permutations. -/
theorem comp_perm_mem_seqTypeClass [Fintype α] [DecidableEq α] {N : ℕ} {p : α → ℝ}
    {x : Fin N → α} (hx : x ∈ seqTypeClass N p) (σ : Equiv.Perm (Fin N)) :
    (x ∘ σ) ∈ seqTypeClass N p := by
  rw [mem_seqTypeClass_iff] at hx ⊢
  intro a; rw [empWeight_comp_perm, hx a]

/-- The **conditional type class** $\mathcal{C}(x^N) = \{y^N \in \mathcal{Y}^N \mid (x^N, y^N)
\text{ has type } P_{XY}\}$. -/
def condSeqTypeClass [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    (N : ℕ) (P : 𝒳 × 𝒴 → ℝ) (x : Fin N → 𝒳) : Finset (Fin N → 𝒴) :=
  Finset.univ.filter fun y : Fin N → 𝒴 ↦ ∀ ab : 𝒳 × 𝒴, empWeight (fun i ↦ (x i, y i)) ab = P ab

/-- Definitional unfolding of `condSeqTypeClass`. -/
theorem condSeqTypeClass_def [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    (N : ℕ) (P : 𝒳 × 𝒴 → ℝ) (x : Fin N → 𝒳) :
    condSeqTypeClass N P x = Finset.univ.filter fun y : Fin N → 𝒴 ↦
      ∀ ab : 𝒳 × 𝒴, empWeight (fun i ↦ (x i, y i)) ab = P ab := by
  rfl

/-- Membership characterization of `condSeqTypeClass`. -/
@[simp, grind =]
theorem mem_condSeqTypeClass_iff [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    {N : ℕ} {P : 𝒳 × 𝒴 → ℝ} {x : Fin N → 𝒳} {y : Fin N → 𝒴} :
    y ∈ condSeqTypeClass N P x ↔ ∀ ab : 𝒳 × 𝒴, empWeight (fun i ↦ (x i, y i)) ab = P ab := by
  simp [condSeqTypeClass_def]

private lemma empCount_cons [DecidableEq α] {n : ℕ} (a₀ : α) (x : Fin n → α) (a : α) :
    empCount (Fin.cons a₀ x) a = (if a₀ = a then 1 else 0) + empCount x a := by
  simp only [empCount_def, Finset.card_filter]; rw [Fin.sum_univ_succ]; simp

private lemma exists_seq_with_empCount [Fintype α] [DecidableEq α] :
    ∀ {N : ℕ} (k : α → ℕ), (∑ a : α, k a = N) → ∃ x : Fin N → α, ∀ a : α, empCount x a = k a
  | 0, k, hk =>
    ⟨Fin.elim0, fun a ↦ by
      rw [empCount_def, Finset.sum_eq_zero_iff.mp hk a (Finset.mem_univ a)]; simp⟩
  | n + 1, k, hk => by
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ a : α, k a ≠ 0)
    let k' : α → ℕ := Function.update k a₀ (k a₀ - 1)
    have hk'_sum : ∑ a : α, k' a = n := by
      have hupd := Finset.sum_update_of_mem (Finset.mem_univ a₀) k (k a₀ - 1)
      rw [Finset.sdiff_singleton_eq_erase] at hupd; change ∑ a : α, k' a = _ at hupd
      have := Nat.pos_of_ne_zero ha₀
      have := Finset.sum_erase_add Finset.univ k (Finset.mem_univ a₀); omega
    obtain ⟨x', hx'⟩ := exists_seq_with_empCount k' hk'_sum
    refine ⟨Fin.cons a₀ x', fun a ↦ ?_⟩
    rw [empCount_cons, hx' a]
    have h1 := Nat.pos_of_ne_zero ha₀
    by_cases ha : a = a₀
    · subst ha; simp only [↓reduceIte, k', Function.update_self]; omega
    · simp [k', Function.update_of_ne ha, Ne.symm ha]

/-- For `N > 0`, `seqTypeClass N p` is nonempty iff `IsIntMultiplePMF N p`. -/
theorem seqTypeClass_nonempty_iff [Fintype α] [DecidableEq α] {N : ℕ} (hN : 0 < N) {p : α → ℝ} :
    (seqTypeClass N p).Nonempty ↔ IsIntMultiplePMF N p := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hp ↦ ?_⟩
  · rw [show p = empWeight x from funext fun a ↦ ((mem_seqTypeClass_iff.mp hx) a).symm]
    exact isIntMultiplePMF_empWeight hN x
  · obtain ⟨k, hk_sum, hk_eq⟩ := hp.exists_count_vec
    obtain ⟨x, hx⟩ := exists_seq_with_empCount k hk_sum
    exact ⟨x, mem_seqTypeClass_iff.mpr fun a ↦ by rw [empWeight_def, hx a, hk_eq a]⟩

end EmpiricalTypeClasses

section MarginalsAndEntropy

variable {α 𝒳 𝒴 : Type*}

/-- The first marginal $P_X(a) = \sum_{b \in \mathcal{Y}} P(a, b)$ of `P : 𝒳 × 𝒴 → ℝ`. -/
def marginalFst [Fintype 𝒴] (P : 𝒳 × 𝒴 → ℝ) (a : 𝒳) : ℝ := ∑ b : 𝒴, P (a, b)

/-- Definitional unfolding of `marginalFst`. -/
theorem marginalFst_def [Fintype 𝒴] (P : 𝒳 × 𝒴 → ℝ) (a : 𝒳) :
    marginalFst P a = ∑ b : 𝒴, P (a, b) := by
  rfl

/-- Pointwise evaluation of `marginalFst`. -/
@[simp, grind =]
theorem marginalFst_apply [Fintype 𝒴] (P : 𝒳 × 𝒴 → ℝ) (a : 𝒳) :
    marginalFst P a = ∑ b : 𝒴, P (a, b) := by
  rfl

/-- The second marginal $P_Y(b) = \sum_{a \in \mathcal{X}} P(a, b)$ of `P : 𝒳 × 𝒴 → ℝ`. -/
def marginalSnd [Fintype 𝒳] (P : 𝒳 × 𝒴 → ℝ) (b : 𝒴) : ℝ := ∑ a : 𝒳, P (a, b)

/-- Definitional unfolding of `marginalSnd`. -/
theorem marginalSnd_def [Fintype 𝒳] (P : 𝒳 × 𝒴 → ℝ) (b : 𝒴) :
    marginalSnd P b = ∑ a : 𝒳, P (a, b) := by
  rfl

/-- Pointwise evaluation of `marginalSnd`. -/
@[simp, grind =]
theorem marginalSnd_apply [Fintype 𝒳] (P : 𝒳 × 𝒴 → ℝ) (b : 𝒴) :
    marginalSnd P b = ∑ a : 𝒳, P (a, b) := by
  rfl

private lemma le_marginalFst [Fintype 𝒴] {P : 𝒳 × 𝒴 → ℝ} (hP : ∀ ab, 0 ≤ P ab) (a : 𝒳) (b : 𝒴) :
    P (a, b) ≤ marginalFst P a := Finset.single_le_sum (fun b' _ ↦ hP (a, b')) (Finset.mem_univ b)

private lemma le_marginalSnd [Fintype 𝒳] {P : 𝒳 × 𝒴 → ℝ} (hP : ∀ ab, 0 ≤ P ab) (a : 𝒳) (b : 𝒴) :
    P (a, b) ≤ marginalSnd P b := Finset.single_le_sum (fun a' _ ↦ hP (a', b)) (Finset.mem_univ a)

/-- The first marginal of a probability weight vector is a probability weight vector. -/
theorem IsWeightVec.marginalFst [Fintype 𝒳] [Fintype 𝒴] {P : 𝒳 × 𝒴 → ℝ}
    (hP : MeasureTheory.IsWeightVec P) : MeasureTheory.IsWeightVec (marginalFst P) :=
  ⟨fun a ↦ Finset.sum_nonneg fun b _ ↦ hP.nonneg (a, b), by
    simp only [marginalFst_apply, ← Fintype.sum_prod_type]; exact hP.sum_eq_one⟩

/-- The second marginal of a probability weight vector is a probability weight vector. -/
theorem IsWeightVec.marginalSnd [Fintype 𝒳] [Fintype 𝒴] {P : 𝒳 × 𝒴 → ℝ}
    (hP : MeasureTheory.IsWeightVec P) : MeasureTheory.IsWeightVec (marginalSnd P) :=
  ⟨fun b ↦ Finset.sum_nonneg fun a _ ↦ hP.nonneg (a, b), by
    simp only [marginalSnd_apply]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hP.sum_eq_one⟩

/-- The first marginal of an $N$-integer joint distribution is an $N$-integer distribution. -/
theorem IsIntMultiplePMF.marginalFst [Fintype 𝒳] [Fintype 𝒴] {N : ℕ} {P : 𝒳 × 𝒴 → ℝ}
    (hP : IsIntMultiplePMF N P) : IsIntMultiplePMF N (marginalFst P) :=
  ⟨hP.pos, IsWeightVec.marginalFst hP.isWeightVec, fun a ↦ by
    choose k hk using fun b : 𝒴 ↦ hP.exists_nat_eq_div (a, b)
    exact ⟨∑ b : 𝒴, k b, by
      rw [marginalFst_apply, Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ ↦ hk b⟩⟩

/-- The second marginal of an $N$-integer joint distribution is an $N$-integer distribution. -/
theorem IsIntMultiplePMF.marginalSnd [Fintype 𝒳] [Fintype 𝒴] {N : ℕ} {P : 𝒳 × 𝒴 → ℝ}
    (hP : IsIntMultiplePMF N P) : IsIntMultiplePMF N (marginalSnd P) :=
  ⟨hP.pos, IsWeightVec.marginalSnd hP.isWeightVec, fun b ↦ by
    choose k hk using fun a : 𝒳 ↦ hP.exists_nat_eq_div (a, b)
    exact ⟨∑ a : 𝒳, k a, by
      rw [marginalSnd_apply, Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ ↦ hk a⟩⟩

/-- Summing joint empirical counts over `b : 𝒴` gives `empCount x a`. -/
@[simp]
theorem sum_empCount_fst [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴] {N : ℕ}
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) (a : 𝒳) :
    ∑ b : 𝒴, empCount (fun i ↦ (x i, y i)) (a, b) = empCount x a := by
  simp only [empCount_def]
  rw [← Finset.card_biUnion (fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi1 hi2 ↦
    hne (Prod.ext_iff.mp ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)).2),
    show (Finset.univ.biUnion fun b : 𝒴 ↦ Finset.univ.filter fun i : Fin N ↦ (x i, y i) = (a, b)) =
      Finset.univ.filter fun i : Fin N ↦ x i = a by ext i; simp]

/-- Summing joint empirical counts over `a : 𝒳` gives `empCount y b`. -/
@[simp]
theorem sum_empCount_snd [Fintype 𝒳] [DecidableEq 𝒳] [DecidableEq 𝒴] {N : ℕ}
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) (b : 𝒴) :
    ∑ a : 𝒳, empCount (fun i ↦ (x i, y i)) (a, b) = empCount y b := by
  simp only [empCount_def]
  rw [← Finset.card_biUnion (fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi1 hi2 ↦
    hne (Prod.ext_iff.mp ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)).1),
    show (Finset.univ.biUnion fun a : 𝒳 ↦ Finset.univ.filter fun i : Fin N ↦ (x i, y i) = (a, b)) =
      Finset.univ.filter fun i : Fin N ↦ y i = b by ext i; simp]

/-- The first marginal of the joint empirical weight vector is `empWeight x`. -/
theorem marginalFst_empWeight [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴] {N : ℕ}
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) (a : 𝒳) :
    marginalFst (empWeight (fun i ↦ (x i, y i))) a = empWeight x a := by
  simp only [marginalFst_apply, empWeight_def, ← Finset.sum_div, ← Nat.cast_sum, sum_empCount_fst]

/-- The second marginal of the joint empirical weight vector is `empWeight y`. -/
theorem marginalSnd_empWeight [Fintype 𝒳] [DecidableEq 𝒳] [DecidableEq 𝒴] {N : ℕ}
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) (b : 𝒴) :
    marginalSnd (empWeight (fun i ↦ (x i, y i))) b = empWeight y b := by
  simp only [marginalSnd_apply, empWeight_def, ← Finset.sum_div, ← Nat.cast_sum, sum_empCount_snd]

/-- Every `y ∈ condSeqTypeClass N P x` belongs to `seqTypeClass N (marginalSnd P)`. -/
theorem mem_seqTypeClass_of_mem_condSeqTypeClass [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] {N : ℕ} {P : 𝒳 × 𝒴 → ℝ} {x : Fin N → 𝒳}
    {y : Fin N → 𝒴} (hy : y ∈ condSeqTypeClass N P x) :
    y ∈ seqTypeClass N (marginalSnd P) := by
  rw [mem_condSeqTypeClass_iff] at hy
  rw [mem_seqTypeClass_iff]
  intro b
  rw [← marginalSnd_empWeight x y b]
  simp [hy]

/-- The discrete Shannon entropy $H(p) = \sum_{a \in \alpha} -p(a) \log p(a)$ of `p : α → ℝ`. -/
def discreteEntropy [Fintype α] (p : α → ℝ) : ℝ := ∑ a : α, Real.negMulLog (p a)

/-- Definitional unfolding of `discreteEntropy`. -/
theorem discreteEntropy_def [Fintype α] (p : α → ℝ) :
    discreteEntropy p = ∑ a : α, Real.negMulLog (p a) := by
  rfl

/-- Continuity of `discreteEntropy` on `α → ℝ`. -/
theorem continuous_discreteEntropy [Fintype α] :
    Continuous (discreteEntropy : (α → ℝ) → ℝ) := by
  unfold discreteEntropy
  fun_prop

/-- Discrete Shannon entropy of any probability weight vector is nonnegative. -/
theorem discreteEntropy_nonneg [Fintype α] {p : α → ℝ} (hp : MeasureTheory.IsWeightVec p) :
    0 ≤ discreteEntropy p :=
  Finset.sum_nonneg fun a _ ↦ Real.negMulLog_nonneg (hp.nonneg a) (hp.le_one a)

/-- The discrete mutual information $I(X; Y) = H(P_X) + H(P_Y) - H(P_{XY})$ of `P : 𝒳 × 𝒴 → ℝ`. -/
def discreteMutualInfo [Fintype 𝒳] [Fintype 𝒴] (P : 𝒳 × 𝒴 → ℝ) : ℝ :=
  discreteEntropy (marginalFst P) + discreteEntropy (marginalSnd P) - discreteEntropy P

/-- Definitional unfolding of `discreteMutualInfo`. -/
theorem discreteMutualInfo_def [Fintype 𝒳] [Fintype 𝒴] (P : 𝒳 × 𝒴 → ℝ) : discreteMutualInfo P =
    discreteEntropy (marginalFst P) + discreteEntropy (marginalSnd P) - discreteEntropy P := by
  rfl

/-- Continuity of `discreteMutualInfo` on `(𝒳 × 𝒴) → ℝ`. -/
theorem continuous_discreteMutualInfo [Fintype 𝒳] [Fintype 𝒴] :
    Continuous (discreteMutualInfo : (𝒳 × 𝒴 → ℝ) → ℝ) := by
  have h1 : Continuous (marginalFst : (𝒳 × 𝒴 → ℝ) → 𝒳 → ℝ) := by
    unfold marginalFst; fun_prop
  have h2 : Continuous (marginalSnd : (𝒳 × 𝒴 → ℝ) → 𝒴 → ℝ) := by
    unfold marginalSnd; fun_prop
  exact ((continuous_discreteEntropy.comp h1).add (continuous_discreteEntropy.comp h2)).sub
    continuous_discreteEntropy

/-- Explicit log-ratio formula for discrete mutual information:
$I(X; Y) = \sum_{(a, b)} P(a, b) \log \frac{P(a, b)}{P_X(a) P_Y(b)}$. -/
theorem discreteMutualInfo_eq_sum_log [Fintype 𝒳] [Fintype 𝒴] {P : 𝒳 × 𝒴 → ℝ}
    (hP : MeasureTheory.IsWeightVec P) :
    discreteMutualInfo P =
      ∑ ab : 𝒳 × 𝒴,
        if P ab = 0 then 0
        else P ab * Real.log (P ab / (marginalFst P ab.1 * marginalSnd P ab.2)) := by
  have hterm : ∀ ab : 𝒳 × 𝒴,
      (if P ab = 0 then 0
        else P ab * Real.log (P ab / (marginalFst P ab.1 * marginalSnd P ab.2))) =
        (-P ab * Real.log (marginalFst P ab.1)) +
          (-P ab * Real.log (marginalSnd P ab.2)) - Real.negMulLog (P ab) := fun ⟨a, b⟩ ↦ by
    by_cases h0 : P (a, b) = 0
    · simp [h0, Real.negMulLog]
    · have hpos : 0 < P (a, b) := lt_of_le_of_ne (hP.nonneg (a, b)) (Ne.symm h0)
      have hX_pos : 0 < marginalFst P a := hpos.trans_le (le_marginalFst hP.nonneg a b)
      have hY_pos : 0 < marginalSnd P b := hpos.trans_le (le_marginalSnd hP.nonneg a b)
      simp only [h0, ↓reduceIte, Real.negMulLog]
      rw [Real.log_div h0 (mul_pos hX_pos hY_pos).ne', Real.log_mul hX_pos.ne' hY_pos.ne']; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsumX : (∑ ab : 𝒳 × 𝒴, -P ab * Real.log (marginalFst P ab.1)) =
      discreteEntropy (marginalFst P) := by
    rw [Fintype.sum_prod_type, discreteEntropy_def]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp [neg_mul, ← Finset.sum_mul, ← marginalFst_apply, Real.negMulLog]
  have hsumY : (∑ ab : 𝒳 × 𝒴, -P ab * Real.log (marginalSnd P ab.2)) =
      discreteEntropy (marginalSnd P) := by
    rw [Fintype.sum_prod_type_right, discreteEntropy_def]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp [neg_mul, ← Finset.sum_mul, ← marginalSnd_apply, Real.negMulLog]
  rw [hsumX, hsumY, discreteMutualInfo_def, discreteEntropy_def P]

private lemma finiteProbMeasure_id_singleton {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {w : γ → ℝ} (hw : ∀ c, 0 ≤ w c) (c : γ) :
    MeasureTheory.finiteProbMeasure id w {c} = ENNReal.ofReal (w c) ∧
      (MeasureTheory.finiteProbMeasure id w).real {c} = w c := by
  classical
  have h1 : MeasureTheory.finiteProbMeasure id w {c} = ENNReal.ofReal (w c) := by
    rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    rw [Finset.sum_eq_single c
      (fun x _ hxc ↦ by simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxc)])
      (fun hc ↦ False.elim (hc (Finset.mem_univ c)))]
    simp
  exact ⟨h1, by rw [measureReal_def, h1, ENNReal.toReal_ofReal (hw c)]⟩

private lemma mutualInfo_finiteProbMeasure_aux [Fintype 𝒳] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴]
    {P : 𝒳 × 𝒴 → ℝ} (hP : MeasureTheory.IsWeightVec P) :
    0 ≤ discreteMutualInfo P ∧
      InformationTheory.mutualInfo (MeasureTheory.finiteProbMeasure id P) =
        ENNReal.ofReal (discreteMutualInfo P) := by
  classical
  set ρ : Measure (𝒳 × 𝒴) := MeasureTheory.finiteProbMeasure id P
  have hIsCoup : TauCeti.IsCoupling ρ
      (MeasureTheory.finiteProbMeasure id (marginalFst P))
      (MeasureTheory.finiteProbMeasure id (marginalSnd P)) := by
    rw [show ρ = MeasureTheory.discreteCouplingMeasure (id : 𝒳 → 𝒳) (id : 𝒴 → 𝒴)
        (fun a b ↦ P (a, b)) by
      rw [MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure]; rfl]
    exact MeasureTheory.isCoupling_discreteCouplingMeasure id id
      ⟨fun a b ↦ hP.nonneg (a, b), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hρ_sing : ∀ ab : 𝒳 × 𝒴, ρ {ab} = ENNReal.ofReal (P ab) ∧ ρ.real {ab} = P ab :=
    finiteProbMeasure_id_singleton hP.nonneg
  have _ : IsProbabilityMeasure ρ := MeasureTheory.isProbabilityMeasure_finiteProbMeasure id hP
  have _ : IsProbabilityMeasure ρ.fst := hIsCoup.fst_eq ▸
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure id (IsWeightVec.marginalFst hP)
  have _ : IsProbabilityMeasure ρ.snd := hIsCoup.snd_eq ▸
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure id (IsWeightVec.marginalSnd hP)
  have hprod_sing : ∀ ab : 𝒳 × 𝒴,
      (ρ.fst.prod ρ.snd) {ab} = ENNReal.ofReal (marginalFst P ab.1 * marginalSnd P ab.2) ∧
        (ρ.fst.prod ρ.snd).real {ab} = marginalFst P ab.1 * marginalSnd P ab.2 := fun ⟨a, b⟩ ↦ by
    have hm : (ρ.fst.prod ρ.snd) {(a, b)} =
        ENNReal.ofReal (marginalFst P a * marginalSnd P b) := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, hIsCoup.fst_eq, hIsCoup.snd_eq,
        (finiteProbMeasure_id_singleton (IsWeightVec.marginalFst hP).nonneg a).1,
        (finiteProbMeasure_id_singleton (IsWeightVec.marginalSnd hP).nonneg b).1,
        ← ENNReal.ofReal_mul ((IsWeightVec.marginalFst hP).nonneg a)]
    exact ⟨hm, by rw [measureReal_def, hm, ENNReal.toReal_ofReal
      (mul_nonneg ((IsWeightVec.marginalFst hP).nonneg a) ((IsWeightVec.marginalSnd hP).nonneg b))]⟩
  have hac : ρ ≪ ρ.fst.prod ρ.snd := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hab_zero : (ρ.fst.prod ρ.snd) {ab} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hab)) hs
    rw [(hprod_sing ab).1, ENNReal.ofReal_eq_zero] at hab_zero
    have hmul0 : marginalFst P ab.1 * marginalSnd P ab.2 = 0 :=
      le_antisymm hab_zero (mul_nonneg ((IsWeightVec.marginalFst hP).nonneg ab.1)
        ((IsWeightVec.marginalSnd hP).nonneg ab.2))
    have hP0 : P ab = 0 := by
      rcases mul_eq_zero.mp hmul0 with hX0 | hY0
      · exact le_antisymm ((le_marginalFst hP.nonneg ab.1 ab.2).trans_eq hX0) (hP.nonneg ab)
      · exact le_antisymm ((le_marginalSnd hP.nonneg ab.1 ab.2).trans_eq hY0) (hP.nonneg ab)
    rw [(hρ_sing ab).1, hP0, ENNReal.ofReal_zero]
  have hint_eq : ∫ x, llr ρ (ρ.fst.prod ρ.snd) x ∂ρ +
      (ρ.fst.prod ρ.snd).real Set.univ - ρ.real Set.univ = discreteMutualInfo P := by
    rw [integral_fintype (f := llr ρ (ρ.fst.prod ρ.snd)) (μ := ρ) Integrable.of_finite]
    simp only [probReal_univ, add_sub_cancel_right, smul_eq_mul]
    rw [discreteMutualInfo_eq_sum_log hP]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    by_cases h0 : P ab = 0
    · simp [(hρ_sing ab).2, h0]
    · have hρ_ne : ρ {ab} ≠ 0 := by
        rw [(hρ_sing ab).1]
        exact (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hP.nonneg ab) (Ne.symm h0))).ne'
      simp only [h0, ↓reduceIte]
      rw [Measure.llr_eq_log_real_div_real_singleton _ _ ab (fun hp0 ↦ hρ_ne (hac hp0))
        (measure_ne_top _ _), (hρ_sing ab).2, (hprod_sing ab).2]
  exact ⟨hint_eq ▸ InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac
      Integrable.of_finite,
    by rw [InformationTheory.mutualInfo_def, klDiv_of_ac_of_integrable hac Integrable.of_finite,
      hint_eq]⟩

/-- Discrete mutual information of any probability weight vector is nonnegative. -/
theorem discreteMutualInfo_nonneg [Fintype 𝒳] [Fintype 𝒴]
    {P : 𝒳 × 𝒴 → ℝ} (hP : MeasureTheory.IsWeightVec P) :
    0 ≤ discreteMutualInfo P := by
  let _ : MeasurableSpace 𝒳 := ⊤
  let _ : MeasurableSpace 𝒴 := ⊤
  have _ : MeasurableSingletonClass 𝒳 := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass 𝒴 := ⟨fun _ ↦ trivial⟩
  exact (mutualInfo_finiteProbMeasure_aux hP).1

/-- For any probability weight vector `P : 𝒳 × 𝒴 → ℝ` on finite measurable singleton spaces,
`InformationTheory.mutualInfo (MeasureTheory.finiteProbMeasure id P) =
ENNReal.ofReal (discreteMutualInfo P)`. -/
theorem mutualInfo_finiteProbMeasure_eq_ofReal [Fintype 𝒳] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴]
    {P : 𝒳 × 𝒴 → ℝ} (hP : MeasureTheory.IsWeightVec P) :
    InformationTheory.mutualInfo (MeasureTheory.finiteProbMeasure id P) =
      ENNReal.ofReal (discreteMutualInfo P) := (mutualInfo_finiteProbMeasure_aux hP).2

/-- Discrete mutual information equals the `.toReal` evaluation of
`InformationTheory.mutualInfo (MeasureTheory.finiteProbMeasure id P)`. -/
theorem discreteMutualInfo_eq_toReal_mutualInfo [Fintype 𝒳] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴]
    {P : 𝒳 × 𝒴 → ℝ} (hP : MeasureTheory.IsWeightVec P) :
    discreteMutualInfo P =
      (InformationTheory.mutualInfo (MeasureTheory.finiteProbMeasure id P)).toReal := by
  obtain ⟨h0, h1⟩ := mutualInfo_finiteProbMeasure_aux hP; rw [h1, ENNReal.toReal_ofReal h0]

end MarginalsAndEntropy

end Papers.arxiv_2604_14061

end
