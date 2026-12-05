module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson, "Low-Rank Masking for Single-Server
Matrix Multiplication", arXiv:2609.18876 (v1), https://arxiv.org/abs/2609.18876v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Converse Bounds for Entry-Level Differential Privacy of Low-Rank Additive Masks

This module formalizes Definition 2 and Proposition 1 (Section 2.3 and Section 3) of
Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson, *Low-Rank Masking for Single-Server
Matrix Multiplication* (`arXiv:2609.18876v1`, `main.tex`).

Specifically, for an input-independent additive mask $K \in F^{n \times n}$ over a finite field
$F$ of cardinality $q = |F|$ with $\mathrm{rank}(K) \le r < n$ almost surely:
1. Every entry-level $(\varepsilon, \delta)$-differentially private additive mask mechanism
   $A \mapsto A + K$ satisfies
   $$\delta \ge 1 - \frac{(e^\varepsilon + q - 1) \log_2 q}{q - 1} \frac{r}{n}.$$
2. No such low-rank additive mask satisfies pure $\varepsilon$-differential privacy for any
   $\varepsilon \ge 0$.

## Main declarations

- `Papers.arxiv_2609_18876.EntryNeighbor`, `Papers.arxiv_2609_18876.additiveMaskKernel`,
  `Papers.arxiv_2609_18876.SatisfiesEntryApproxDP`,
  `Papers.arxiv_2609_18876.SatisfiesEntryPureDP`:
  entry-level adjacency, additive mask Markov kernel, and entry-level $(\varepsilon, \delta)$- and
  $\varepsilon$-differential privacy.
- `Papers.arxiv_2609_18876.two_mul_log_two_mul_one_sub_le_pmfShannonEntropyReal`:
  binary-entropy and logarithmic lower bound $2 \ln 2 \cdot (1 - p(x_0)) \le H_{\mathbb{R}}(p)$ at a
  mode $x_0$ of a finite probability mass function $p$.
- `Papers.arxiv_2609_18876.pmfShannonEntropyReal_le_two_mul_mul_log_of_rank_le`:
  factorization cardinality upper bound $H_{\mathbb{R}}(p_K) \le 2 n r \ln |F|$ for mask
  distributions supported on matrices of rank at most $r$.
-  `Papers.arxiv_2609_18876.dp_delta_lower_bound`,
  `Papers.arxiv_2609_18876.not_pureDP_of_rank_le`:
  converse lower bound on $\delta$ for entry-level $(\varepsilon, \delta)$-DP and impossibility of
  entry-level pure DP when $r < n$.
- `Papers.arxiv_2609_18876.rankBallFinset`, `Papers.arxiv_2609_18876.uniformRankBallPMF`,
  `Papers.arxiv_2609_18876.exists_rankBall_zmodTwo_witness`:
  uniform rank-ball distribution and concrete $(\mathbb{Z}/2\mathbb{Z})^{2 \times 2}$ witness.

## Source correspondence

Corresponds to Section 2.3 (`\label{sec:dp}`, Definition 2 `\label{def:dp}`, Proposition 1
`\label{prop:dp}`, lines 130–152) and Section 3 (`\label{sec:proofs}`, lines 229–233) of
`main.tex`:
- Definition 2: `Papers.arxiv_2609_18876.EntryNeighbor`,
  `Papers.arxiv_2609_18876.additiveMaskKernel`,
  `Papers.arxiv_2609_18876.SatisfiesEntryApproxDP`,
  `Papers.arxiv_2609_18876.satisfiesEntryApproxDP_iff_set`,
  `Papers.arxiv_2609_18876.SatisfiesEntryPureDP`.
- Proposition 1 (`\label{prop:dp}`, equation `\eqref{eq:dp}`):
  `Papers.arxiv_2609_18876.dp_delta_lower_bound`.
- Proposition 1 (`\label{prop:dp}`, pure DP impossibility):
  `Papers.arxiv_2609_18876.not_pureDP_of_rank_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_18876

@[expose] public section

open scoped BigOperators ENNReal

section EntryDPDefinitions

/-- Two $m \times n$ matrices $a, a'$ are entry-level neighbors if they differ in exactly one
entry $(i_0, j_0)$. -/
def EntryNeighbor {m n : ℕ} {F : Type*} (a a' : Matrix (Fin m) (Fin n) F) : Prop :=
  ∃ (i₀ : Fin m) (j₀ : Fin n), a i₀ j₀ ≠ a' i₀ j₀ ∧ ∀ i j, (i, j) ≠ (i₀, j₀) → a i j = a' i j

/-- Unfolding formula for `Papers.arxiv_2609_18876.EntryNeighbor`. -/
lemma entryNeighbor_def {m n : ℕ} {F : Type*} (a a' : Matrix (Fin m) (Fin n) F) :
    EntryNeighbor a a' =
      (∃ (i₀ : Fin m) (j₀ : Fin n),
        a i₀ j₀ ≠ a' i₀ j₀ ∧ ∀ i j, (i, j) ≠ (i₀, j₀) → a i j = a' i j) := rfl

/-- Characterization of `Papers.arxiv_2609_18876.EntryNeighbor`. -/
@[simp, grind =]
lemma entryNeighbor_iff {m n : ℕ} {F : Type*} {a a' : Matrix (Fin m) (Fin n) F} :
    EntryNeighbor a a' ↔
      ∃ (i₀ : Fin m) (j₀ : Fin n),
        a i₀ j₀ ≠ a' i₀ j₀ ∧ ∀ i j, (i, j) ≠ (i₀, j₀) → a i j = a' i j := Iff.rfl

/-- Entry-level neighbor relation is symmetric. -/
lemma EntryNeighbor.symm {m n : ℕ} {F : Type*} {a a' : Matrix (Fin m) (Fin n) F}
    (h : EntryNeighbor a a') : EntryNeighbor a' a := by
  obtain ⟨i₀, j₀, hne, heq⟩ := h
  exact ⟨i₀, j₀, hne.symm, fun i j hij ↦ (heq i j hij).symm⟩

/-- The zero matrix and a nonzero single-entry matrix `Matrix.single i₀ j₀ u` are
entry-level neighbors. -/
lemma entryNeighbor_zero_single {m n : ℕ} {F : Type*} [Zero F] (i₀ : Fin m) (j₀ : Fin n)
    {u : F} (hu : u ≠ 0) :
    EntryNeighbor (0 : Matrix (Fin m) (Fin n) F) (Matrix.single i₀ j₀ u) := by
  refine ⟨i₀, j₀, by simpa using hu.symm, fun i j hij ↦ ?_⟩
  have hne : ¬(i₀ = i ∧ j₀ = j) := fun ⟨hi, hj⟩ ↦ hij (Prod.ext hi.symm hj.symm)
  simp [Matrix.single_apply_of_ne i₀ j₀ u i j hne]

/-- Output probability kernel $a \mapsto \Pr[a + K = x]$ of the additive mask mechanism
$A \mapsto A + K$ with mask distribution `pK`. -/
noncomputable def additiveMaskKernel {m n : ℕ} {F : Type*} [Add F]
    (pK : PMF (Matrix (Fin m) (Fin n) F)) (a x : Matrix (Fin m) (Fin n) F) : ℝ :=
  (pK.map (a + ·)).toProbDist x

/-- Unfolding formula for `Papers.arxiv_2609_18876.additiveMaskKernel`. -/
lemma additiveMaskKernel_def {m n : ℕ} {F : Type*} [Add F]
    (pK : PMF (Matrix (Fin m) (Fin n) F)) :
    additiveMaskKernel pK = fun a x ↦ (pK.map (a + ·)).toProbDist x := rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_18876.additiveMaskKernel`. -/
@[simp, grind =]
lemma additiveMaskKernel_apply {m n : ℕ} {F : Type*} [Add F]
    (pK : PMF (Matrix (Fin m) (Fin n) F)) (a x : Matrix (Fin m) (Fin n) F) :
    additiveMaskKernel pK a x = (pK.map (a + ·)).toProbDist x := rfl

/-- Over an additive commutative group, `additiveMaskKernel pK a x` equals `(pK (x - a)).toReal`. -/
lemma additiveMaskKernel_eq_sub {m n : ℕ} {F : Type*} [AddCommGroup F]
    (pK : PMF (Matrix (Fin m) (Fin n) F)) (a x : Matrix (Fin m) (Fin n) F) :
    additiveMaskKernel pK a x = (pK (x - a)).toReal := by
  rw [additiveMaskKernel_apply, PMF.toProbDist_apply, PMF.map_apply, tsum_eq_single (x - a)]
  · simp [add_sub_cancel]
  · intro K hK
    have hne : x ≠ a + K := fun h ↦ hK (by rw [h, add_sub_cancel_left])
    simp [hne]

/-- The additive mask kernel `additiveMaskKernel pK` is a discrete Markov kernel. -/
lemma isDiscreteMarkovKernel_additiveMaskKernel {m n : ℕ} {F : Type*} [Fintype F] [Add F]
    (pK : PMF (Matrix (Fin m) (Fin n) F)) :
    InformationTheory.IsDiscreteMarkovKernel (additiveMaskKernel pK) :=
  fun a ↦ (pK.map (a + ·)).isProbDist_toProbDist

/-- Entry-level $(\varepsilon, \delta)$-differential privacy for the additive mask mechanism
$A \mapsto A + K$ with mask distribution `pK`. -/
def SatisfiesEntryApproxDP {m n : ℕ} {F : Type*} [Add F]
    (pK : PMF (Matrix (Fin m) (Fin n) F)) (ε δ : ℝ) : Prop :=
  0 ≤ ε ∧ δ ∈ Set.Icc 0 1 ∧
    InformationTheory.IsApproxDP EntryNeighbor (additiveMaskKernel pK) ε δ

/-- Unfolding formula for `Papers.arxiv_2609_18876.SatisfiesEntryApproxDP`. -/
lemma satisfiesEntryApproxDP_def {m n : ℕ} {F : Type*} [Add F]
    (pK : PMF (Matrix (Fin m) (Fin n) F)) (ε δ : ℝ) :
    SatisfiesEntryApproxDP pK ε δ =
      (0 ≤ ε ∧ δ ∈ Set.Icc 0 1 ∧
        InformationTheory.IsApproxDP EntryNeighbor (additiveMaskKernel pK) ε δ) := rfl

/-- Characterization of `Papers.arxiv_2609_18876.SatisfiesEntryApproxDP`. -/
@[simp, grind =]
lemma satisfiesEntryApproxDP_iff {m n : ℕ} {F : Type*} [Add F]
    {pK : PMF (Matrix (Fin m) (Fin n) F)} {ε δ : ℝ} :
    SatisfiesEntryApproxDP pK ε δ ↔
      0 ≤ ε ∧ δ ∈ Set.Icc 0 1 ∧
        InformationTheory.IsApproxDP EntryNeighbor (additiveMaskKernel pK) ε δ := Iff.rfl

/-- Equivalence between `SatisfiesEntryApproxDP` (quantified over `Finset` events) and the
indicator-sum formulation over arbitrary `Set` events. -/
lemma satisfiesEntryApproxDP_iff_set_indicator {m n : ℕ} {F : Type*} [Fintype F] [Add F]
    {pK : PMF (Matrix (Fin m) (Fin n) F)} {ε δ : ℝ} :
    SatisfiesEntryApproxDP pK ε δ ↔
      0 ≤ ε ∧ δ ∈ Set.Icc 0 1 ∧
        ∀ ⦃a a' : Matrix (Fin m) (Fin n) F⦄, EntryNeighbor a a' →
          ∀ E : Set (Matrix (Fin m) (Fin n) F),
            ∑ x, E.indicator (additiveMaskKernel pK a) x ≤
              Real.exp ε * (∑ x, E.indicator (additiveMaskKernel pK a') x) + δ := by
  classical
  rw [satisfiesEntryApproxDP_iff, InformationTheory.isApproxDP_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h a a' hadj E ↦ ?_,
    fun h a a' hadj S ↦ ?_⟩
  · let S : Finset (Matrix (Fin m) (Fin n) F) := Finset.univ.filter (· ∈ E)
    have hsum : ∀ b, (∑ x, E.indicator (additiveMaskKernel pK b) x) =
        ∑ x ∈ S, additiveMaskKernel pK b x := fun b ↦ by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ E <;> simp [hx]
    rw [hsum a, hsum a']
    exact h hadj S
  · have hsum : ∀ b, (∑ x ∈ S, additiveMaskKernel pK b x) =
        ∑ x, (S : Set (Matrix (Fin m) (Fin n) F)).indicator (additiveMaskKernel pK b) x := by
      intro b
      rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by simp [hx]]
      exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
    rw [hsum a, hsum a']
    exact h hadj (S : Set (Matrix (Fin m) (Fin n) F))

/-- Equivalence between `SatisfiesEntryApproxDP` and the `PMF.toMeasure.real` formulation over
arbitrary `Set` events $\mathcal{E} \subseteq F^{m \times n}$. -/
lemma satisfiesEntryApproxDP_iff_set {m n : ℕ} {F : Type*} [Finite F] [Add F]
    {pK : PMF (Matrix (Fin m) (Fin n) F)} {ε δ : ℝ} :
    SatisfiesEntryApproxDP pK ε δ ↔
      0 ≤ ε ∧ δ ∈ Set.Icc 0 1 ∧
        ∀ ⦃a a' : Matrix (Fin m) (Fin n) F⦄, EntryNeighbor a a' →
          ∀ E : Set (Matrix (Fin m) (Fin n) F),
            (@PMF.toMeasure _ ⊤ (pK.map (a + ·))).real E ≤
              Real.exp ε * (@PMF.toMeasure _ ⊤ (pK.map (a' + ·))).real E + δ := by
  let := Fintype.ofFinite F
  let : MeasurableSpace (Matrix (Fin m) (Fin n) F) := ⊤
  let : MeasurableSingletonClass (Matrix (Fin m) (Fin n) F) := ⟨fun _ ↦ trivial⟩
  rw [satisfiesEntryApproxDP_iff_set_indicator]
  have hmeas : ∀ (b : Matrix (Fin m) (Fin n) F) (E : Set (Matrix (Fin m) (Fin n) F)),
      (@PMF.toMeasure _ ⊤ (pK.map (b + ·))).real E =
        ∑ x, E.indicator (additiveMaskKernel pK b) x := by
    intro b E
    have hP := (pK.map (b + ·)).isProbDist_toProbDist
    have h1 := hP.measureReal_toMeasure_toPMF_eq_sum E
    exact (PMF.toPMF_toProbDist (pK.map (b + ·)) ▸ h1)
  simp_rw [hmeas]

/-- Every additive mask distribution satisfies entry-level $(\varepsilon, 1)$-differential privacy
for all $\varepsilon \ge 0$. -/
lemma satisfiesEntryApproxDP_one {m n : ℕ} {F : Type*} [Finite F] [Add F]
    (pK : PMF (Matrix (Fin m) (Fin n) F)) {ε : ℝ} (hε : 0 ≤ ε) :
    SatisfiesEntryApproxDP pK ε 1 := by
  let := Fintype.ofFinite F
  rw [satisfiesEntryApproxDP_iff, InformationTheory.isApproxDP_iff]
  refine ⟨hε, ⟨zero_le_one, le_rfl⟩, fun a a' _ S ↦ ?_⟩
  have hK := isDiscreteMarkovKernel_additiveMaskKernel pK
  have hle : ∑ x ∈ S, additiveMaskKernel pK a x ≤ 1 := hK.sum_finset_le_one a S
  have hnn : 0 ≤ Real.exp ε * ∑ x ∈ S, additiveMaskKernel pK a' x :=
    mul_nonneg (Real.exp_pos ε).le (hK.sum_finset_nonneg a' S)
  linarith

/-- Entry-level $\varepsilon$-pure differential privacy for the additive mask mechanism
$A \mapsto A + K$ with mask distribution `pK`. -/
def SatisfiesEntryPureDP {m n : ℕ} {F : Type*} [Add F]
    (pK : PMF (Matrix (Fin m) (Fin n) F)) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ InformationTheory.IsPureDP EntryNeighbor (additiveMaskKernel pK) ε

/-- Unfolding formula for `Papers.arxiv_2609_18876.SatisfiesEntryPureDP`. -/
lemma satisfiesEntryPureDP_def {m n : ℕ} {F : Type*} [Add F]
    (pK : PMF (Matrix (Fin m) (Fin n) F)) (ε : ℝ) :
    SatisfiesEntryPureDP pK ε =
      (0 ≤ ε ∧ InformationTheory.IsPureDP EntryNeighbor (additiveMaskKernel pK) ε) := rfl

/-- Characterization of `Papers.arxiv_2609_18876.SatisfiesEntryPureDP`. -/
@[simp, grind =]
lemma satisfiesEntryPureDP_iff {m n : ℕ} {F : Type*} [Add F]
    {pK : PMF (Matrix (Fin m) (Fin n) F)} {ε : ℝ} :
    SatisfiesEntryPureDP pK ε ↔
      0 ≤ ε ∧ InformationTheory.IsPureDP EntryNeighbor (additiveMaskKernel pK) ε := Iff.rfl

/-- Entry-level $\varepsilon$-pure differential privacy coincides with
$(\varepsilon, 0)$-approximate differential privacy. -/
lemma satisfiesEntryPureDP_iff_approxDP_zero {m n : ℕ} {F : Type*} [Add F]
    {pK : PMF (Matrix (Fin m) (Fin n) F)} {ε : ℝ} :
    SatisfiesEntryPureDP pK ε ↔ SatisfiesEntryApproxDP pK ε 0 := by
  simp [InformationTheory.isPureDP_iff]

end EntryDPDefinitions

section EntropyHelpers

private lemma two_mul_log_two_mul_one_sub_le_binEntropy
    {q : ℝ} (hq_half : 2⁻¹ ≤ q) (hq_one : q ≤ 1) :
    2 * Real.log 2 * (1 - q) ≤ Real.binEntropy q := by
  have hconc := Real.strictConcave_binEntropy.concaveOn
  have hmem_half : (2⁻¹ : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hmem_one : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have ha : 0 ≤ 2 * (1 - q) := by linarith
  have hb : 0 ≤ 2 * q - 1 := by linarith
  have hab : 2 * (1 - q) + (2 * q - 1) = 1 := by ring
  have hconv : (2 * (1 - q)) • (2⁻¹ : ℝ) + (2 * q - 1) • (1 : ℝ) = q := by
    simp only [smul_eq_mul]
    ring
  have hineq := hconc.2 hmem_half hmem_one ha hb hab
  rw [hconv, smul_eq_mul, smul_eq_mul, Real.binEntropy_two_inv, Real.binEntropy_one] at hineq
  linarith

private lemma two_mul_log_two_mul_one_sub_le_neg_log {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 2⁻¹) :
    2 * Real.log 2 * (1 - q) ≤ -Real.log q := by
  have h2q_pos : 0 < 2 * q := by positivity
  have hlog_le : Real.log (2 * q) ≤ 2 * q - 1 := Real.log_le_sub_one_of_pos h2q_pos
  have hlog_mul : Real.log (2 * q) = Real.log 2 + Real.log q :=
    Real.log_mul (by norm_num) hq_pos.ne'
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hprod_nn : 0 ≤ (1 - Real.log 2) * (1 - 2 * q) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- For a probability mass function `p` on a finite type `α` whose maximum mass is attained at
`x₀`, the real-valued Shannon entropy satisfies
$2 \ln 2 \cdot (1 - p(x_0)) \le H_{\mathbb{R}}(p)$. -/
theorem two_mul_log_two_mul_one_sub_le_pmfShannonEntropyReal
    {α : Type*} [Fintype α] (p : PMF α) {x₀ : α} (hmax : ∀ x : α, p x ≤ p x₀) :
    2 * Real.log 2 * (1 - (p x₀).toReal) ≤ InformationTheory.pmfShannonEntropyReal p := by
  classical
  set q₀ : ℝ := (p x₀).toReal
  have hq₀_nn : 0 ≤ q₀ := ENNReal.toReal_nonneg
  have hq₀_le : q₀ ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x₀)
  by_cases hhalf : 2⁻¹ ≤ q₀
  · let f : α → Bool := fun x ↦ decide (x ≠ x₀)
    have hmap_le : InformationTheory.pmfShannonEntropyReal (p.map f) ≤
        InformationTheory.pmfShannonEntropyReal p :=
      InformationTheory.pmfShannonEntropyReal_map_le p f
    have hfalse : p.map f false = p x₀ := by
      rw [PMF.map_apply, tsum_eq_single x₀]
      · simp [f]
      · intro x hx
        simp [f, hx]
    have htrue : (p.map f true).toReal = 1 - q₀ := by
      have hsum : (p.map f true).toReal + (p.map f false).toReal = 1 := by
        simpa [Fintype.sum_bool] using (p.map f).sum_toReal_eq_one
      rw [hfalse] at hsum
      linarith
    have hbin : InformationTheory.pmfShannonEntropyReal (p.map f) = Real.binEntropy q₀ := by
      rw [InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_bool, htrue, hfalse,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      change Real.negMulLog (1 - q₀) + Real.negMulLog q₀ =
        Real.negMulLog q₀ + Real.negMulLog (1 - q₀)
      ring
    exact (two_mul_log_two_mul_one_sub_le_binEntropy hhalf hq₀_le).trans
      (hbin ▸ hmap_le)
  · push Not at hhalf
    have hle_q₀ : ∀ x : α, (p x).toReal ≤ q₀ :=
      fun x ↦ ENNReal.toReal_mono (p.apply_ne_top x₀) (hmax x)
    have hq₀_pos : 0 < q₀ := by
      by_contra! hle0
      have hq₀_zero : q₀ = 0 := le_antisymm hle0 hq₀_nn
      have hzero : ∀ x : α, (p x).toReal = 0 :=
        fun x ↦ le_antisymm ((hle_q₀ x).trans_eq hq₀_zero) ENNReal.toReal_nonneg
      have hsum : ∑ x : α, (p x).toReal = 0 := Finset.sum_eq_zero fun x _ ↦ hzero x
      linarith [p.sum_toReal_eq_one]
    have hterm : ∀ x : α, (p x).toReal * (-Real.log q₀) ≤ Real.negMulLog (p x).toReal := by
      intro x
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hx0 | hx_pos
      · simp [← hx0]
      · have hlog : Real.log (p x).toReal ≤ Real.log q₀ := Real.log_le_log hx_pos (hle_q₀ x)
        have hmul : (p x).toReal * (-Real.log q₀) ≤ (p x).toReal * (-Real.log (p x).toReal) :=
          mul_le_mul_of_nonneg_left (neg_le_neg hlog) hx_pos.le
        simpa [Real.negMulLog] using hmul
    have hsum_le : -Real.log q₀ ≤ InformationTheory.pmfShannonEntropyReal p := by
      rw [InformationTheory.pmfShannonEntropyReal_def]
      calc -Real.log q₀ = (∑ x : α, (p x).toReal) * (-Real.log q₀) := by
            rw [p.sum_toReal_eq_one, one_mul]
        _ = ∑ x : α, (p x).toReal * (-Real.log q₀) := Finset.sum_mul _ _ _
        _ ≤ ∑ x : α, Real.negMulLog (p x).toReal := Finset.sum_le_sum fun x _ ↦ hterm x
    exact (two_mul_log_two_mul_one_sub_le_neg_log hq₀_pos hhalf).trans hsum_le

/-- Every probability mass function `p` on a finite type `α` admits a mode `x₀ : α`
maximizing `p` and satisfying $2 \ln 2 \cdot (1 - p(x_0)) \le H_{\mathbb{R}}(p)$. -/
lemma exists_two_mul_log_two_mul_one_sub_le_pmfShannonEntropyReal
    {α : Type*} [Fintype α] (p : PMF α) :
    ∃ x₀ : α, (∀ x : α, p x ≤ p x₀) ∧
      2 * Real.log 2 * (1 - (p x₀).toReal) ≤ InformationTheory.pmfShannonEntropyReal p := by
  have hne : Nonempty α := p.support_nonempty.nonempty
  obtain ⟨x₀, _, hx₀⟩ :=
    Finset.exists_max_image Finset.univ (fun x : α ↦ (p x).toReal) Finset.univ_nonempty
  have hmax : ∀ x : α, p x ≤ p x₀ := fun x ↦
    (ENNReal.toReal_le_toReal (p.apply_ne_top x) (p.apply_ne_top x₀)).1
      (hx₀ x (Finset.mem_univ x))
  exact ⟨x₀, hmax, two_mul_log_two_mul_one_sub_le_pmfShannonEntropyReal p hmax⟩

/-- If every matrix in the support of `pK : PMF (Matrix (Fin n) (Fin n) F)` has rank at most `r`,
then $H_{\mathbb{R}}(p_K) \le 2 n r \ln |F|$. -/
theorem pmfShannonEntropyReal_le_two_mul_mul_log_of_rank_le
    {F : Type*} [Field F] [Fintype F] (n r : ℕ)
    (pK : PMF (Matrix (Fin n) (Fin n) F))
    (hSupp : ∀ K ∈ pK.support, K.rank ≤ r) :
    InformationTheory.pmfShannonEntropyReal pK ≤
      2 * (n : ℝ) * (r : ℝ) * Real.log (Fintype.card F) := by
  classical
  let factor : Matrix (Fin n) (Fin n) F →
      Matrix (Fin n) (Fin r) F × Matrix (Fin r) (Fin n) F := fun K ↦
    if h : K.rank ≤ r then
      (Classical.choose (Matrix.exists_eq_mul_of_rank_le K h),
        Classical.choose (Classical.choose_spec (Matrix.exists_eq_mul_of_rank_le K h)))
    else (0, 0)
  have hMul : ∀ K ∈ pK.support, (factor K).1 * (factor K).2 = K := by
    intro K hK
    have hK_le : K.rank ≤ r := hSupp K hK
    dsimp only [factor]
    split_ifs
    exact (Classical.choose_spec
      (Classical.choose_spec (Matrix.exists_eq_mul_of_rank_le K ‹_›))).symm
  have hInj : Set.InjOn factor pK.support := by
    intro K₁ hK₁ K₂ hK₂ heq
    rw [← hMul K₁ hK₁, ← hMul K₂ hK₂, heq]
  have hent : InformationTheory.pmfShannonEntropyReal pK =
      InformationTheory.pmfShannonEntropyReal (pK.map factor) :=
    ((InformationTheory.pmfShannonEntropyReal_map_eq_iff pK factor).2 hInj).symm
  have hcard_mat : ∀ a b : ℕ,
      Fintype.card (Matrix (Fin a) (Fin b) F) = (Fintype.card F) ^ (a * b) := fun a b ↦ by
    rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  have hcard_eq : Fintype.card (Matrix (Fin n) (Fin r) F × Matrix (Fin r) (Fin n) F) =
      (Fintype.card F) ^ (2 * n * r) := by
    rw [Fintype.card_prod, hcard_mat n r, hcard_mat r n, ← pow_add,
      show n * r + r * n = 2 * n * r by ring]
  calc InformationTheory.pmfShannonEntropyReal pK
      = InformationTheory.pmfShannonEntropyReal (pK.map factor) := hent
    _ ≤ Real.log (Fintype.card (Matrix (Fin n) (Fin r) F × Matrix (Fin r) (Fin n) F)) :=
        InformationTheory.pmfShannonEntropyReal_le_log_card (pK.map factor)
    _ = Real.log ((Fintype.card F : ℝ) ^ (2 * n * r)) := by
        rw [hcard_eq]
        push_cast
        rfl
    _ = 2 * (n : ℝ) * (r : ℝ) * Real.log (Fintype.card F) := by
        rw [Real.log_pow]
        push_cast
        ring

end EntropyHelpers

section ConverseProofs

private abbrev OtherIdx (n : ℕ) (p₀ : Fin n × Fin n) : Type :=
  {p : Fin n × Fin n // p ≠ p₀}

private def otherEntries {n : ℕ} {F : Type*} (p₀ : Fin n × Fin n)
    (K : Matrix (Fin n) (Fin n) F) : OtherIdx n p₀ → F :=
  fun q ↦ K q.1.1 q.1.2

private def patchMatrix {n : ℕ} {F : Type*} (p₀ : Fin n × Fin n)
    (y : OtherIdx n p₀ → F) (v : F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ if h : (i, j) = p₀ then v else y ⟨(i, j), h⟩

@[simp]
private lemma patchMatrix_self {n : ℕ} {F : Type*} (p₀ : Fin n × Fin n)
    (y : OtherIdx n p₀ → F) (v : F) :
    patchMatrix p₀ y v p₀.1 p₀.2 = v := by
  simp [patchMatrix]

private lemma patchMatrix_of_ne {n : ℕ} {F : Type*} (p₀ : Fin n × Fin n)
    (y : OtherIdx n p₀ → F) (v : F) {i j : Fin n} (h : (i, j) ≠ p₀) :
    patchMatrix p₀ y v i j = y ⟨(i, j), h⟩ := by
  simp [patchMatrix, h]

@[simp]
private lemma otherEntries_patchMatrix {n : ℕ} {F : Type*} (p₀ : Fin n × Fin n)
    (y : OtherIdx n p₀ → F) (v : F) :
    otherEntries p₀ (patchMatrix p₀ y v) = y := by
  ext ⟨⟨i, j⟩, h⟩
  simp [otherEntries, patchMatrix_of_ne p₀ y v h]

private lemma patchMatrix_otherEntries {n : ℕ} {F : Type*} (p₀ : Fin n × Fin n)
    (K : Matrix (Fin n) (Fin n) F) :
    patchMatrix p₀ (otherEntries p₀ K) (K p₀.1 p₀.2) = K := by
  ext i j
  by_cases h : (i, j) = p₀
  · obtain ⟨rfl, rfl⟩ := h
    exact patchMatrix_self (i, j) (otherEntries (i, j) K) (K i j)
  · simp [patchMatrix_of_ne p₀ (otherEntries p₀ K) (K p₀.1 p₀.2) h, otherEntries]

private def matrixEquivProd {n : ℕ} {F : Type*} (p₀ : Fin n × Fin n) :
    Matrix (Fin n) (Fin n) F ≃ F × (OtherIdx n p₀ → F) where
  toFun K := (K p₀.1 p₀.2, otherEntries p₀ K)
  invFun z := patchMatrix p₀ z.2 z.1
  left_inv K := patchMatrix_otherEntries p₀ K
  right_inv z := Prod.ext (patchMatrix_self p₀ z.2 z.1) (otherEntries_patchMatrix p₀ z.2 z.1)

private lemma patchMatrix_sub_single_neg {n : ℕ} {F : Type*} [AddCommGroup F]
    (p₀ : Fin n × Fin n) (y : OtherIdx n p₀ → F) (v u : F) :
    patchMatrix p₀ y v - Matrix.single p₀.1 p₀.2 (-u) = patchMatrix p₀ y (v + u) := by
  ext i j
  by_cases h : (i, j) = p₀
  · obtain ⟨rfl, rfl⟩ := h
    rw [Matrix.sub_apply, Matrix.single_apply_same, patchMatrix_self, patchMatrix_self,
      sub_neg_eq_add]
  · have hne : ¬(p₀.1 = i ∧ p₀.2 = j) := fun ⟨hi, hj⟩ ↦ h (Prod.ext hi.symm hj.symm)
    simp [patchMatrix_of_ne p₀ y v h, patchMatrix_of_ne p₀ y (v + u) h,
      Matrix.single_apply_of_ne p₀.1 p₀.2 (-u) i j hne]

private lemma condEntropyRVReal_coord_lower_bound
    {F : Type*} [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {n : ℕ}
    [MeasurableSpace (Matrix (Fin n) (Fin n) F)]
    [MeasurableSingletonClass (Matrix (Fin n) (Fin n) F)]
    (pK : PMF (Matrix (Fin n) (Fin n) F)) (p₀ : Fin n × Fin n)
    [MeasurableSpace (OtherIdx n p₀ → F)]
    [MeasurableSingletonClass (OtherIdx n p₀ → F)]
    (h : (OtherIdx n p₀ → F) → F)
    (hmax : ∀ y (v : F), pK (patchMatrix p₀ y v) ≤ pK (patchMatrix p₀ y (h y))) :
    2 * Real.log 2 * (1 - ∑ y : OtherIdx n p₀ → F, (pK (patchMatrix p₀ y (h y))).toReal) ≤
      InformationTheory.condEntropyRVReal
        (fun K : Matrix (Fin n) (Fin n) F ↦ K p₀.1 p₀.2)
        (otherEntries p₀) pK.toMeasure := by
  classical
  let M := Matrix (Fin n) (Fin n) F
  let Y := OtherIdx n p₀ → F
  let e : M ≃ F × Y := matrixEquivProd p₀
  let ρ : MeasureTheory.Measure (F × Y) := pK.toMeasure.map e
  rw [InformationTheory.condEntropyRVReal_def]
  change _ ≤ InformationTheory.condEntropyReal ρ
  have he_meas : Measurable e := fun s _ ↦ (Set.toFinite (e ⁻¹' s)).measurableSet
  have hρ_sing : ∀ (v : F) (y : Y), ρ.real {(v, y)} = (pK (patchMatrix p₀ y v)).toReal := by
    intro v y
    have hpre : e ⁻¹' ({(v, y)} : Set (F × Y)) = {patchMatrix p₀ y v} := by
      ext K
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hK ↦ (e.symm_apply_eq.2 hK.symm).symm, fun hK ↦ e.eq_symm_apply.1 hK⟩
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.map_apply he_meas
      (measurableSet_singleton (v, y)), hpre,
      pK.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  have hρ_snd : ∀ y : Y,
      ρ.snd.real {y} = ∑ v : F, (pK (patchMatrix p₀ y v)).toReal := by
    intro y
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.snd_apply (measurableSet_singleton y),
      MeasureTheory.Measure.map_apply he_meas (measurable_snd (measurableSet_singleton y))]
    let emb : F ↪ M :=
      { toFun := fun v : F ↦ patchMatrix p₀ y v
        inj' := fun v₁ v₂ hv ↦ by
          have hv' := congrArg (fun K : M ↦ K p₀.1 p₀.2) hv
          simpa using hv' }
    have hpre : e ⁻¹' (Prod.snd ⁻¹' ({y} : Set Y)) =
        ((Finset.univ.map emb : Finset M) : Set M) := by
      ext K
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_map, Set.mem_image,
        Finset.mem_coe, Finset.mem_univ, true_and]
      refine ⟨fun hK ↦ ⟨K p₀.1 p₀.2, ?_⟩, fun ⟨v, hv⟩ ↦ ?_⟩
      · change otherEntries p₀ K = y at hK
        change patchMatrix p₀ y (K p₀.1 p₀.2) = K
        rw [← hK, patchMatrix_otherEntries]
      · change patchMatrix p₀ y v = K at hv
        subst hv
        simp [e, matrixEquivProd]
    rw [hpre, pK.toMeasure_apply_finset, Finset.sum_map,
      ENNReal.toReal_sum fun v _ ↦ pK.apply_ne_top _]
    rfl
  rw [InformationTheory.condEntropyReal_def]
  have hfiber : ∀ y : Y,
      2 * Real.log 2 *
          ((∑ v : F, (pK (patchMatrix p₀ y v)).toReal) - (pK (patchMatrix p₀ y (h y))).toReal) ≤
        ∑ v : F, ρ.real {(v, y)} * Real.log (ρ.snd.real {y} / ρ.real {(v, y)}) := by
    intro y
    set w : F → ℝ := fun v ↦ (pK (patchMatrix p₀ y v)).toReal
    set S : ℝ := ∑ v : F, w v
    have hw_nn : ∀ v : F, 0 ≤ w v := fun _ ↦ ENNReal.toReal_nonneg
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ ↦ hw_nn v
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · have hw0 : ∀ v : F, w v = 0 := fun v ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun v' _ ↦ hw_nn v').1 hS0.symm v (Finset.mem_univ v)
      simp_rw [hρ_sing, hρ_snd]
      simp [S, w, hw0]
    · have hsum_one : ∑ v : F, ENNReal.ofReal (w v / S) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ div_nonneg (hw_nn v) hS_pos.le,
          ← Finset.sum_div, div_self hS_pos.ne', ENNReal.ofReal_one]
      let py : PMF F := PMF.ofFintype (fun v ↦ ENNReal.ofReal (w v / S)) hsum_one
      have hpy_max : ∀ v : F, py v ≤ py (h y) := fun v ↦
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (ENNReal.toReal_mono (pK.apply_ne_top _) (hmax y v)) hS_pos.le)
      have hent := two_mul_log_two_mul_one_sub_le_pmfShannonEntropyReal py hpy_max
      have hpy_hy : (py (h y)).toReal = w (h y) / S :=
        ENNReal.toReal_ofReal (div_nonneg (hw_nn (h y)) hS_pos.le)
      have hmul_le := mul_le_mul_of_nonneg_left hent hS_pos.le
      have hlhs : S * (2 * Real.log 2 * (1 - (py (h y)).toReal)) =
          2 * Real.log 2 * (S - w (h y)) := by
        rw [hpy_hy]
        have hSne : S ≠ 0 := hS_pos.ne'
        field_simp
      have hrhs : S * InformationTheory.pmfShannonEntropyReal py =
          ∑ v : F, ρ.real {(v, y)} * Real.log (ρ.snd.real {y} / ρ.real {(v, y)}) := by
        rw [InformationTheory.pmfShannonEntropyReal_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hρ_sing v y, hρ_snd y]
        change S * Real.negMulLog (ENNReal.ofReal (w v / S)).toReal = w v * Real.log (S / w v)
        rw [ENNReal.toReal_ofReal (div_nonneg (hw_nn v) hS_pos.le)]
        rcases eq_or_ne (w v) 0 with hv0 | hv_ne
        · simp [hv0]
        · rw [Real.negMulLog, ← inv_div S (w v), Real.log_inv]
          have hSne : S ≠ 0 := hS_pos.ne'
          field_simp
      linarith
  have hsum_all : ∑ y : Y, ∑ v : F, (pK (patchMatrix p₀ y v)).toReal = 1 := by
    have h1 : (∑ y : Y, ∑ v : F, (pK (patchMatrix p₀ y v)).toReal) =
        ∑ z : F × Y, (pK (e.symm z)).toReal := by
      rw [Fintype.sum_prod_type_right]
      rfl
    rw [h1, e.symm.sum_comp fun K : M ↦ (pK K).toReal, pK.sum_toReal_eq_one]
  calc 2 * Real.log 2 * (1 - ∑ y : Y, (pK (patchMatrix p₀ y (h y))).toReal)
      = ∑ y : Y, 2 * Real.log 2 *
          ((∑ v : F, (pK (patchMatrix p₀ y v)).toReal) - (pK (patchMatrix p₀ y (h y))).toReal) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_all]
    _ ≤ ∑ y : Y, ∑ v : F, ρ.real {(v, y)} * Real.log (ρ.snd.real {y} / ρ.real {(v, y)}) :=
        Finset.sum_le_sum fun y _ ↦ hfiber y

private lemma coord_mode_prob_dp_bound
    {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (pK : PMF (Matrix (Fin n) (Fin n) F)) (p₀ : Fin n × Fin n)
    (h : (OtherIdx n p₀ → F) → F)
    {ε δ : ℝ} (hDP : SatisfiesEntryApproxDP pK ε δ) :
    let q : ℝ := Fintype.card F
    (q - 1) * (1 - δ) / (Real.exp ε + q - 1) ≤
      1 - ∑ y : OtherIdx n p₀ → F, (pK (patchMatrix p₀ y (h y))).toReal := by
  classical
  let M := Matrix (Fin n) (Fin n) F
  let Y := OtherIdx n p₀ → F
  let e : M ≃ F × Y := matrixEquivProd p₀
  set p_coord : ℝ := ∑ y : Y, (pK (patchMatrix p₀ y (h y))).toReal
  let S : Finset M := Finset.univ.filter fun x : M ↦ x p₀.1 p₀.2 = h (otherEntries p₀ x)
  have hS_sum : ∀ a : M, (∑ x ∈ S, additiveMaskKernel pK a x) =
      ∑ y : Y, (pK (patchMatrix p₀ y (h y) - a)).toReal := by
    intro a
    have h1 : (∑ x ∈ S, additiveMaskKernel pK a x) =
        ∑ x : M, if x p₀.1 p₀.2 = h (otherEntries p₀ x) then (pK (x - a)).toReal else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [additiveMaskKernel_eq_sub]
    rw [h1, ← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [e, matrixEquivProd, Equiv.coe_fn_symm_mk, patchMatrix_self,
      otherEntries_patchMatrix]
    rw [Finset.sum_ite_eq' Finset.univ (h y) fun v ↦ (pK (patchMatrix p₀ y v - a)).toReal]
    simp
  have hS_zero : ∑ x ∈ S, additiveMaskKernel pK 0 x = p_coord := by
    rw [hS_sum 0]
    simp_rw [sub_zero]
    rfl
  have hu_ineq : ∀ u ∈ Finset.univ.erase (0 : F),
      p_coord ≤ Real.exp ε * (∑ y : Y, (pK (patchMatrix p₀ y (h y + u))).toReal) + δ := by
    intro u hu
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    have hadj : EntryNeighbor (0 : M) (Matrix.single p₀.1 p₀.2 (-u)) :=
      entryNeighbor_zero_single p₀.1 p₀.2 (neg_ne_zero.mpr hu0)
    have hstep := (InformationTheory.isApproxDP_iff.1 hDP.2.2) hadj S
    rw [hS_zero, hS_sum] at hstep
    have hsub : ∀ y : Y,
        patchMatrix p₀ y (h y) - Matrix.single p₀.1 p₀.2 (-u) = patchMatrix p₀ y (h y + u) :=
      fun y ↦ patchMatrix_sub_single_neg p₀ y (h y) u
    simp_rw [hsub] at hstep
    exact hstep
  have hsum_erase : (∑ u ∈ Finset.univ.erase (0 : F),
      ∑ y : Y, (pK (patchMatrix p₀ y (h y + u))).toReal) = 1 - p_coord := by
    rw [Finset.sum_comm]
    have hinner : ∀ y : Y,
        (∑ u ∈ Finset.univ.erase (0 : F), (pK (patchMatrix p₀ y (h y + u))).toReal) =
          (∑ v : F, (pK (patchMatrix p₀ y v)).toReal) - (pK (patchMatrix p₀ y (h y))).toReal := by
      intro y
      have hbij : (∑ u ∈ Finset.univ.erase (0 : F), (pK (patchMatrix p₀ y (h y + u))).toReal) =
          ∑ v ∈ Finset.univ.erase (h y), (pK (patchMatrix p₀ y v)).toReal := by
        refine Finset.sum_bij (fun u _ ↦ h y + u) (fun u hu ↦ ?_)
          (fun u₁ _ u₂ _ h12 ↦ add_left_cancel h12) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
        · exact Finset.mem_erase.2 ⟨by simpa using Finset.ne_of_mem_erase hu, Finset.mem_univ _⟩
        · refine ⟨v - h y, Finset.mem_erase.2 ⟨sub_ne_zero.2 (Finset.ne_of_mem_erase hv),
            Finset.mem_univ _⟩, add_sub_cancel _ _⟩
      rw [hbij, ← Finset.add_sum_erase Finset.univ (fun v : F ↦ (pK (patchMatrix p₀ y v)).toReal)
        (Finset.mem_univ (h y))]
      ring
    simp_rw [hinner, Finset.sum_sub_distrib]
    have htot : ∑ y : Y, ∑ v : F, (pK (patchMatrix p₀ y v)).toReal = 1 := by
      have hprod : (∑ y : Y, ∑ v : F, (pK (patchMatrix p₀ y v)).toReal) =
          ∑ z : F × Y, (pK (e.symm z)).toReal :=
        (Fintype.sum_prod_type_right fun z : F × Y ↦ (pK (e.symm z)).toReal).symm
      rw [hprod]
      exact (e.symm.sum_comp fun K : M ↦ (pK K).toReal).trans pK.sum_toReal_eq_one
    rw [htot]
  have hsum_u := Finset.sum_le_sum hu_ineq
  have hcard_erase : ((Finset.univ.erase (0 : F)).card : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_erase,
    Finset.sum_const, nsmul_eq_mul, hcard_erase] at hsum_u
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2_nat : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2_nat
  change (2 : ℝ) ≤ q at hq2
  have hden_pos : 0 < Real.exp ε + q - 1 := by linarith [Real.exp_pos ε]
  rw [div_le_iff₀ hden_pos]
  linarith

/-- **Proposition 1 (Converse lower bound on $\delta$ for entry-level $(\varepsilon, \delta)$-DP)**:
if $p_K$ is supported on $n \times n$ matrices over a finite field $F$ of rank at most $r < n$
and $A \mapsto A + K$ is entry-level $(\varepsilon, \delta)$-differentially private, then
$$\delta \ge 1 - \frac{(e^\varepsilon + |F| - 1) \log_2 |F|}{|F| - 1} \frac{r}{n}.$$ -/
theorem dp_delta_lower_bound
    {F : Type*} [Field F] [Fintype F] (n r : ℕ) (hr : r < n)
    (pK : PMF (Matrix (Fin n) (Fin n) F))
    (hSupp : ∀ K ∈ pK.support, K.rank ≤ r)
    (ε δ : ℝ) (hDP : SatisfiesEntryApproxDP pK ε δ) :
    1 - ((Real.exp ε + (Fintype.card F : ℝ) - 1) * Real.logb 2 (Fintype.card F) /
      ((Fintype.card F : ℝ) - 1)) * ((r : ℝ) / (n : ℝ)) ≤ δ := by
  classical
  let M := Matrix (Fin n) (Fin n) F
  let mM : MeasurableSpace M := ⊤
  have hmM : MeasurableSingletonClass M := ⟨fun _ ↦ trivial⟩
  let mF : MeasurableSpace F := ⊤
  have hmF : MeasurableSingletonClass F := ⟨fun _ ↦ trivial⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2_nat : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2_nat
  change (2 : ℝ) ≤ q at hq2
  have hq1_pos : 0 < q - 1 := by linarith
  have hden_pos : 0 < Real.exp ε + q - 1 := by linarith [Real.exp_pos ε]
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hr
  set N : ℕ := n * n
  let coord : Fin N → Fin n × Fin n := finProdFinEquiv.symm
  let U : ∀ _ : Fin N, M → F := fun k K ↦ K (coord k).1 (coord k).2
  have hU_meas : ∀ k : Fin N, AEMeasurable (U k) pK.toMeasure :=
    fun _ ↦ Measurable.of_discrete.aemeasurable
  have hchain := InformationTheory.shannonEntropyRVReal_pi_fin hU_meas
  let eAll : M ≃ (∀ _ : Fin N, F) :=
    { toFun := fun K k ↦ U k K
      invFun := fun f ↦ Matrix.of fun i j ↦ f (finProdFinEquiv (i, j))
      left_inv := fun K ↦ by
        ext i j
        change K (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
          (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = K i j
        rw [finProdFinEquiv.symm_apply_apply]
      right_inv := fun f ↦ by
        funext k
        change f (finProdFinEquiv (finProdFinEquiv.symm k)) = f k
        rw [finProdFinEquiv.apply_symm_apply] }
  let eAllMeas : M ≃ᵐ (∀ _ : Fin N, F) :=
    { toEquiv := eAll
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := fun s _ ↦ (Set.toFinite (⇑eAll.symm ⁻¹' s)).measurableSet }
  have hent_eq : InformationTheory.shannonEntropyRVReal (fun K (k : Fin N) ↦ U k K) pK.toMeasure =
      InformationTheory.pmfShannonEntropyReal pK := by
    have hcomp := InformationTheory.shannonEntropyRVReal_comp_equiv eAllMeas.symm
      (U := fun K (k : Fin N) ↦ U k K) (Measurable.of_discrete.aemeasurable (μ := pK.toMeasure))
    have hid : (⇑eAllMeas.symm ∘ fun K (k : Fin N) ↦ U k K) = id := by
      ext K i j
      exact congrArg (fun M' : M ↦ M' i j) (eAll.left_inv K)
    rw [hid, InformationTheory.shannonEntropyRVReal_def, MeasureTheory.Measure.map_id,
      InformationTheory.shannonEntropyReal_toMeasure] at hcomp
    exact hcomp.symm
  have hcoord_bound : ∀ k : Fin N,
      2 * Real.log 2 * ((q - 1) * (1 - δ) / (Real.exp ε + q - 1)) ≤
        InformationTheory.condEntropyRVReal (U k)
          (fun K (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ K) pK.toMeasure := by
    intro k
    set p₀ := coord k
    let mY : MeasurableSpace (OtherIdx n p₀ → F) := ⊤
    have hmY : MeasurableSingletonClass (OtherIdx n p₀ → F) := ⟨fun _ ↦ trivial⟩
    have hex : ∃ h : (OtherIdx n p₀ → F) → F,
        ∀ y (v : F), pK (patchMatrix p₀ y v) ≤ pK (patchMatrix p₀ y (h y)) := by
      refine ⟨fun y ↦ Classical.choose
        (Finset.exists_max_image Finset.univ (fun v : F ↦ (pK (patchMatrix p₀ y v)).toReal)
          Finset.univ_nonempty), fun y v ↦ ?_⟩
      have hspec := (Classical.choose_spec (Finset.exists_max_image Finset.univ
        (fun v : F ↦ (pK (patchMatrix p₀ y v)).toReal) Finset.univ_nonempty)).2 v
        (Finset.mem_univ v)
      exact (ENNReal.toReal_le_toReal (pK.apply_ne_top _) (pK.apply_ne_top _)).1 hspec
    obtain ⟨h, hmax⟩ := hex
    have h1 := mul_le_mul_of_nonneg_left (coord_mode_prob_dp_bound pK p₀ h hDP)
      (by positivity : 0 ≤ 2 * Real.log 2)
    have h2 := condEntropyRVReal_coord_lower_bound pK p₀ h hmax
    let proj : (OtherIdx n p₀ → F) → (Fin k.val → F) := fun y j ↦
      y ⟨coord ⟨j.val, j.isLt.trans k.isLt⟩, fun hEq ↦ by
        have hkEq : (⟨j.val, j.isLt.trans k.isLt⟩ : Fin N) = k :=
          finProdFinEquiv.symm.injective hEq
        exact Nat.ne_of_lt j.isLt (congrArg Fin.val hkEq)⟩
    have hproj_meas : Measurable proj := fun s _ ↦ (Set.toFinite (proj ⁻¹' s)).measurableSet
    have hcomp_eq : (proj ∘ otherEntries p₀) =
        fun K (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ K := by
      funext K j
      rfl
    have h3 := InformationTheory.condEntropyRVReal_le_comp_right
      (hU_meas k) (V := otherEntries p₀)
      (Measurable.of_discrete.aemeasurable (μ := pK.toMeasure)) hproj_meas
    rw [hcomp_eq] at h3
    exact h1.trans (h2.trans h3)
  have hsum_coords : (N : ℝ) * (2 * Real.log 2 * ((q - 1) * (1 - δ) / (Real.exp ε + q - 1))) ≤
      InformationTheory.pmfShannonEntropyReal pK := by
    rw [← hent_eq, hchain]
    calc (N : ℝ) * (2 * Real.log 2 * ((q - 1) * (1 - δ) / (Real.exp ε + q - 1)))
        = ∑ _ : Fin N, 2 * Real.log 2 * ((q - 1) * (1 - δ) / (Real.exp ε + q - 1)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k : Fin N, InformationTheory.condEntropyRVReal (U k)
            (fun K (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ K) pK.toMeasure :=
          Finset.sum_le_sum fun k _ ↦ hcoord_bound k
  have hent_upper := pmfShannonEntropyReal_le_two_mul_mul_log_of_rank_le n r pK hSupp
  set A : ℝ := 2 * (n : ℝ) ^ 2 * Real.log 2 * ((q - 1) / (Real.exp ε + q - 1))
  set C : ℝ := ((Real.exp ε + q - 1) * Real.logb 2 q / (q - 1)) * ((r : ℝ) / (n : ℝ))
  have hA_pos : 0 < A := by positivity [Real.log_pos one_lt_two]
  have hlhs_eq : A * (1 - δ) =
      (N : ℝ) * (2 * Real.log 2 * ((q - 1) * (1 - δ) / (Real.exp ε + q - 1))) := by
    have hN_cast : (N : ℝ) = (n : ℝ) ^ 2 := by
      simp only [N]
      push_cast
      ring
    rw [hN_cast]
    dsimp only [A]
    ring
  have hAC_eq : A * C = 2 * (n : ℝ) * (r : ℝ) * Real.log q := by
    dsimp only [A, C]
    rw [Real.logb]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hq1_ne : q - 1 ≠ 0 := hq1_pos.ne'
    have hden_ne : Real.exp ε + q - 1 ≠ 0 := hden_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  have hAC_le : A * (1 - δ) ≤ A * C := by
    rw [hlhs_eq, hAC_eq]
    exact hsum_coords.trans hent_upper
  exact sub_le_comm.mp (le_of_mul_le_mul_left hAC_le hA_pos)

private lemma mem_support_of_entryNeighbor_pureDP
    {F : Type*} [AddCommGroup F] [Finite F] {n : ℕ}
    (pK : PMF (Matrix (Fin n) (Fin n) F)) {ε : ℝ} (hPure : SatisfiesEntryPureDP pK ε)
    {K K' : Matrix (Fin n) (Fin n) F} (hK : K ∈ pK.support) (hadj : EntryNeighbor K K') :
    K' ∈ pK.support := by
  let := Fintype.ofFinite F
  have hadj0 : EntryNeighbor (0 : Matrix (Fin n) (Fin n) F) (K - K') := by
    obtain ⟨i₀, j₀, hne, heq⟩ := hadj
    refine ⟨i₀, j₀, sub_ne_zero.mpr hne |>.symm, fun i j hij ↦ ?_⟩
    simp [heq i j hij]
  have hDP := (InformationTheory.isApproxDP_iff.1
    (satisfiesEntryPureDP_iff_approxDP_zero.1 hPure).2.2) hadj0 {K}
  simp only [Finset.sum_singleton, additiveMaskKernel_eq_sub, sub_zero, sub_sub_cancel,
    add_zero] at hDP
  have hK_pos : 0 < (pK K).toReal :=
    ENNReal.toReal_pos ((pK.mem_support_iff K).1 hK) (pK.apply_ne_top K)
  rw [pK.mem_support_iff]
  intro hK'0
  simp [hK'0] at hDP
  linarith

private def overrideMatrix {n : ℕ} {F : Type*}
    (K₀ K₁ : Matrix (Fin n) (Fin n) F) (s : Finset (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ if (i, j) ∈ s then K₁ i j else K₀ i j

/-- **Proposition 1 (Impossibility of entry-level pure DP for low-rank additive masks)**:
if $p_K$ is supported on $n \times n$ matrices over a field $F$ of rank at most $r < n$, then
$A \mapsto A + K$ does not satisfy entry-level $\varepsilon$-pure differential privacy for any
$\varepsilon \in \mathbb{R}$. -/
theorem not_pureDP_of_rank_le
    {F : Type*} [Field F] [Finite F] (n r : ℕ) (hr : r < n)
    (pK : PMF (Matrix (Fin n) (Fin n) F))
    (hSupp : ∀ K ∈ pK.support, K.rank ≤ r) (ε : ℝ) :
    ¬ SatisfiesEntryPureDP pK ε := by
  classical
  intro hPure
  obtain ⟨K₀, hK₀⟩ := pK.support_nonempty
  have hover : ∀ s : Finset (Fin n × Fin n),
      overrideMatrix K₀ (1 : Matrix (Fin n) (Fin n) F) s ∈ pK.support := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : overrideMatrix K₀ (1 : Matrix (Fin n) (Fin n) F) ∅ = K₀ := by
        ext i j
        simp [overrideMatrix]
      rwa [h0]
    | @insert p s hp ih =>
      rcases p with ⟨i₀, j₀⟩
      by_cases heq : K₀ i₀ j₀ = (1 : Matrix (Fin n) (Fin n) F) i₀ j₀
      · have hsame : overrideMatrix K₀ (1 : Matrix (Fin n) (Fin n) F) (insert (i₀, j₀) s) =
            overrideMatrix K₀ (1 : Matrix (Fin n) (Fin n) F) s := by
          ext i j
          by_cases hij : (i, j) = (i₀, j₀)
          · obtain ⟨rfl, rfl⟩ := hij
            simp [overrideMatrix, hp, heq]
          · have hmem : ((i, j) ∈ insert (i₀, j₀) s) ↔ ((i, j) ∈ s) := by simp [hij]
            simp only [overrideMatrix, Matrix.of_apply, hmem]
        rwa [hsame]
      · have hadj : EntryNeighbor (overrideMatrix K₀ (1 : Matrix (Fin n) (Fin n) F) s)
            (overrideMatrix K₀ (1 : Matrix (Fin n) (Fin n) F) (insert (i₀, j₀) s)) := by
          refine ⟨i₀, j₀, ?_, fun i j hij ↦ ?_⟩
          · simp [overrideMatrix, hp, heq]
          · have hmem : ((i, j) ∈ insert (i₀, j₀) s) ↔ ((i, j) ∈ s) := by simp [hij]
            simp only [overrideMatrix, Matrix.of_apply, hmem]
        exact mem_support_of_entryNeighbor_pureDP pK hPure ih hadj
  have hOne : (1 : Matrix (Fin n) (Fin n) F) ∈ pK.support := by
    have huniv : overrideMatrix K₀ (1 : Matrix (Fin n) (Fin n) F) Finset.univ = 1 := by
      ext i j
      simp [overrideMatrix]
    rw [← huniv]
    exact hover Finset.univ
  have hrank : (1 : Matrix (Fin n) (Fin n) F).rank ≤ r := hSupp 1 hOne
  rw [Matrix.rank_one, Fintype.card_fin] at hrank
  omega

end ConverseProofs

section Witnesses

/-- Finite set of $n \times n$ matrices over `F` of rank at most `r`. -/
noncomputable def rankBallFinset (n r : ℕ) (F : Type*) [Field F] [Fintype F] :
    Finset (Matrix (Fin n) (Fin n) F) :=
  @Finset.filter (Matrix (Fin n) (Fin n) F) (fun M ↦ M.rank ≤ r)
    (Classical.decPred _) Finset.univ

/-- Unfolding formula for `Papers.arxiv_2609_18876.rankBallFinset`. -/
lemma rankBallFinset_def (n r : ℕ) (F : Type*) [Field F] [Fintype F] :
    rankBallFinset n r F =
      @Finset.filter (Matrix (Fin n) (Fin n) F) (fun M ↦ M.rank ≤ r)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `Papers.arxiv_2609_18876.rankBallFinset`. -/
@[simp, grind =]
lemma mem_rankBallFinset_iff {n r : ℕ} {F : Type*} [Field F] [Fintype F]
    {M : Matrix (Fin n) (Fin n) F} :
    M ∈ rankBallFinset n r F ↔ M.rank ≤ r := by
  classical
  simp [rankBallFinset]

/-- Sum of uniform rank-ball weights over `rankBallFinset n r F` equals $1$. -/
lemma uniformRankBall_sum_one (n r : ℕ) (F : Type*) [Field F] [Fintype F] :
    ∑ M ∈ rankBallFinset n r F,
      (@ite ℝ≥0∞ (M ∈ rankBallFinset n r F) (Classical.propDecidable _)
        ((rankBallFinset n r F).card : ℝ≥0∞)⁻¹ 0) = 1 := by
  classical
  have hne : (rankBallFinset n r F).Nonempty := ⟨0, by simp⟩
  have hcongr : (∑ M ∈ rankBallFinset n r F,
      (@ite ℝ≥0∞ (M ∈ rankBallFinset n r F) (Classical.propDecidable _)
        ((rankBallFinset n r F).card : ℝ≥0∞)⁻¹ 0)) =
      ∑ _ ∈ rankBallFinset n r F, ((rankBallFinset n r F).card : ℝ≥0∞)⁻¹ :=
    Finset.sum_congr rfl fun M hM ↦ ite_eq_left hM
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- Uniform probability mass function on the rank ball
$\{M \in F^{n \times n} \mid \mathrm{rank}(M) \le r\}$. -/
noncomputable def uniformRankBallPMF (n r : ℕ) (F : Type*) [Field F] [Fintype F] :
    PMF (Matrix (Fin n) (Fin n) F) :=
  PMF.ofFinset
    (fun M ↦ @ite ℝ≥0∞ (M ∈ rankBallFinset n r F) (Classical.propDecidable _)
      ((rankBallFinset n r F).card : ℝ≥0∞)⁻¹ 0)
    (rankBallFinset n r F)
    (uniformRankBall_sum_one n r F)
    (fun _ hM ↦ ite_eq_right hM)

/-- Unfolding formula for `Papers.arxiv_2609_18876.uniformRankBallPMF`. -/
lemma uniformRankBallPMF_def (n r : ℕ) (F : Type*) [Field F] [Fintype F] :
    uniformRankBallPMF n r F =
      PMF.ofFinset
        (fun M ↦ @ite ℝ≥0∞ (M ∈ rankBallFinset n r F) (Classical.propDecidable _)
          ((rankBallFinset n r F).card : ℝ≥0∞)⁻¹ 0)
        (rankBallFinset n r F)
        (uniformRankBall_sum_one n r F)
        (fun _ hM ↦ ite_eq_right hM) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_18876.uniformRankBallPMF`. -/
@[simp, grind =]
lemma uniformRankBallPMF_apply (n r : ℕ) (F : Type*) [Field F] [Fintype F]
    [DecidablePred (· ∈ rankBallFinset n r F)] (M : Matrix (Fin n) (Fin n) F) :
    uniformRankBallPMF n r F M =
      if M ∈ rankBallFinset n r F then ((rankBallFinset n r F).card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  simp [uniformRankBallPMF]

/-- Support of `Papers.arxiv_2609_18876.uniformRankBallPMF` equals `rankBallFinset n r F`. -/
@[simp]
lemma support_uniformRankBallPMF (n r : ℕ) (F : Type*) [Field F] [Fintype F] :
    (uniformRankBallPMF n r F).support =
      (rankBallFinset n r F : Set (Matrix (Fin n) (Fin n) F)) := by
  classical
  ext M
  simp [ENNReal.natCast_ne_top]

/-- Every matrix in the support of `uniformRankBallPMF n r F` has rank at most `r`. -/
lemma rank_le_of_mem_support_uniformRankBallPMF (n r : ℕ) (F : Type*) [Field F] [Fintype F]
    {K : Matrix (Fin n) (Fin n) F} (hK : K ∈ (uniformRankBallPMF n r F).support) :
    K.rank ≤ r := by
  simpa using hK

/-- Concrete rank-ball witness over $\mathbb{Z}/2\mathbb{Z}$ for $n = 2$ and $r = 1$: the
uniform distribution on rank-$\le 1$ matrices fails $1$-pure entry-level differential privacy,
admits $(0, 1)$-approximate differential privacy, and satisfies the $\varepsilon = 0$
approximate differential privacy lower bound (which evaluates to $0 \le \delta$). -/
theorem exists_rankBall_zmodTwo_witness :
    let pK := uniformRankBallPMF 2 1 (ZMod 2)
    (∀ K ∈ pK.support, K.rank ≤ 1) ∧
      ¬ SatisfiesEntryPureDP pK 1 ∧
      SatisfiesEntryApproxDP pK 0 1 ∧
      ∀ δ : ℝ, SatisfiesEntryApproxDP pK 0 δ →
        1 - ((Real.exp 0 + (Fintype.card (ZMod 2) : ℝ) - 1) *
          Real.logb 2 (Fintype.card (ZMod 2)) / ((Fintype.card (ZMod 2) : ℝ) - 1)) *
          ((1 : ℝ) / (2 : ℝ)) ≤ δ := by
  intro pK
  have hSupp : ∀ K ∈ pK.support, K.rank ≤ 1 :=
    fun K hK ↦ rank_le_of_mem_support_uniformRankBallPMF 2 1 (ZMod 2) hK
  refine ⟨hSupp, not_pureDP_of_rank_le 2 1 (by decide) pK hSupp 1,
    satisfiesEntryApproxDP_one pK le_rfl, fun δ hDP ↦ ?_⟩
  simpa using dp_delta_lower_bound 2 1 (by decide) pK hSupp 0 δ hDP

/-- Concrete rank-ball witness over $\mathbb{Z}/2\mathbb{Z}$ for $n = 3$ and $r = 1$: any
$(0, \delta)$-differentially private additive mask requires $\delta \ge 1 / 3$. -/
theorem exists_rankBall_zmodTwo_three_witness :
    let pK := uniformRankBallPMF 3 1 (ZMod 2)
    ¬ SatisfiesEntryPureDP pK 1 ∧
      SatisfiesEntryApproxDP pK 0 1 ∧
      ∀ δ : ℝ, SatisfiesEntryApproxDP pK 0 δ → (1 / 3 : ℝ) ≤ δ := by
  intro pK
  have hSupp : ∀ K ∈ pK.support, K.rank ≤ 1 :=
    fun K hK ↦ rank_le_of_mem_support_uniformRankBallPMF 3 1 (ZMod 2) hK
  refine ⟨not_pureDP_of_rank_le 3 1 (by decide) pK hSupp 1,
    satisfiesEntryApproxDP_one pK le_rfl, fun δ hDP ↦ ?_⟩
  have hbound := dp_delta_lower_bound 3 1 (by decide) pK hSupp 0 δ hDP
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by simp
  rw [hcard, Real.exp_zero, Real.logb_self_eq_one one_lt_two] at hbound
  linarith

end Witnesses

end

end Papers.arxiv_2609_18876
