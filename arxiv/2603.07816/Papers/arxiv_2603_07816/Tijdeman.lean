module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2603_07816.Defs

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Papers.arxiv_2603_07816.MorseHedlund
import Papers.arxiv_2603_07816.RauzyFlowMatrix

/-!
# Tijdeman's Theorem, the Andrieu–Cassaigne Improvement, and Recurrence of Minimal Words

This module formalizes Chapter 2, Sections 5–7 and Chapter 3, Section 2 of Mélodie Andrieu's
lecture notes *Infinite Words with very Low Factor Complexity: an introduction to Combinatorics on
Words* (`arXiv:2603.07816`), proving the Andrieu–Cassaigne strengthened complexity bound
`p_w(n) ≥ (Δ_w - 1)(n - 1) + d`, Tijdeman's original bound `p_w(n) ≥ (δ_w - 1)(n - 1) + d`,
Tijdeman's complexity lower bound `(d - 1)n + 1` for words with rationally independent letter
frequencies, and recurrence of words achieving Tijdeman's minimal complexity, under standard Lean
axioms.

## Main declarations

* Compactness for factor subsequential limits: `exists_subseq_factorFreq_of_mem_subseqFreqLimitSet`.
* General kernel-dimension bound on irrationality degree (reusable for dendricity):
  `freqIrratDim_le_finrank_ker_map_rat_real`, `span_rat_letterFreq_le_factorFreq`,
  `freqIrratDim_letterFreq_le_factorFreq`, `freqIrratDim_le_finrank_ker_of_mulVec_eq_zero`.
* Kernel and rational-span bounds (`lemma:kerM`, `lemma:dimQ`):
  `finrank_ker_flowMatrix_le_of_jump`, `finrank_ker_flowMatrix_le_maxIrratDegree_sub_one`,
  `freqIrratDim_le_complexity_diff_add_one`, `freqIrratDim_le_of_complexity_diff_le`, `lemma_dimQ`.
* Jump formulation and complexity lower bounds (`th:Tij_ameliore`, `th:Tij_optimal`):
  `maxIrratDegree_le_complexity_diff_add_one`, `maxIrratDegree_le_of_complexity_diff_le`,
  `maxIrratDegree_le_sInf_complexity_diff_add_one`, `andrieu_cassaigne_complexity_lower_bound`,
  `tijdeman_original_complexity_lower_bound`.
* Shift invariance of frequencies, Tijdeman's lower bound (`th:Tijdeman`), and recurrence
  (`prop:tijdeman_recurrent`): `letterCountInPrefix_add_eq_add_shiftWord`,
  `hasLetterFreq_shiftWord_iff`, `hasLetterFreqs_shiftWord_iff`, `letterFreq_shiftWord`,
  `hasLetterFreq_zero_of_not_mem_usedLetters`, `letterFreq_eq_zero_of_not_mem_usedLetters`,
  `mem_usedLetters_of_letterFreq_ne_zero`, `usedLetters_shiftWord_eq_of_letterFreq_ne_zero`,
  `freqIrratDim_eq_card_of_rationallyIndependent`, `isDAry_of_rationallyIndependent_letterFreq`,
  `minIrratDegree_eq_card_of_rationallyIndependent`,
  `maxIrratDegree_eq_card_of_rationallyIndependent`,
  `freqIrratDim_letterFreq_eq_of_isDAry_rationallyIndependent`,
  `minIrratDegree_eq_of_isDAry_rationallyIndependent`,
  `maxIrratDegree_eq_of_isDAry_rationallyIndependent`, `tijdeman_complexity_lower_bound_of_isDAry`,
  `tijdeman_complexity_lower_bound`, `tijdeman_complexity_lower_bound_fin`,
  `isRecurrent_of_tijdeman_minimal_of_isDAry`, `isRecurrent_of_tijdeman_minimal`,
  `isRecurrent_of_tijdeman_minimal_fin`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` (`arXiv:2603.07816`):
* Ch. 2 §5, Theorem `th:Tijdeman` (lower bound, L1310–1312): `tijdeman_complexity_lower_bound`,
  `tijdeman_complexity_lower_bound_fin`, `tijdeman_complexity_lower_bound_of_isDAry`.
* Ch. 2 §6, Proposition `prop:tijdeman_recurrent` (L1326–1332):
  `isRecurrent_of_tijdeman_minimal`, `isRecurrent_of_tijdeman_minimal_fin`,
  `isRecurrent_of_tijdeman_minimal_of_isDAry`.
* Ch. 2 §7, Theorem `th:Tij_optimal` (L1400–1405): `tijdeman_original_complexity_lower_bound`.
* Ch. 2 §7, Theorem `th:Tij_ameliore` & Ch. 3 §1, Theorem `th:Tij_ameliore_chap3`
  (L1416–1421, L1477–1482): `andrieu_cassaigne_complexity_lower_bound`.
* Ch. 2 §7, Remarks (L1429–1431, L1438–1441): `minIrratDegree_eq_card_of_rationallyIndependent`,
  `maxIrratDegree_eq_card_of_rationallyIndependent`, `maxIrratDegree_le_complexity_diff_add_one`,
  `maxIrratDegree_le_of_complexity_diff_le`, `maxIrratDegree_le_sInf_complexity_diff_add_one`.
* Ch. 3 §2, compactness extraction (L1650–1651), Lemma `lemma:kerM` (L1665–1668), and
  Lemma `lemma:dimQ` (L1672–1675, L1755–1781): `exists_subseq_factorFreq_of_mem_subseqFreqLimitSet`,
  `freqIrratDim_le_finrank_ker_of_mulVec_eq_zero`, `finrank_ker_flowMatrix_le_of_jump`,
  `finrank_ker_flowMatrix_le_maxIrratDegree_sub_one`, `freqIrratDim_le_complexity_diff_add_one`,
  `lemma_dimQ`.

## Formalization Notes

None.
-/

public section

open Filter InfiniteWord Matrix Set Topology

namespace Papers.arxiv_2603_07816

/-! ### 1. Compactness for Factor Subsequential Limits (Ch. 3 §2.1, L1650–1651) -/

section FactorCompactness

variable {α : Type*}

/-- Up to extracting a further subsequence from any witness of `f ∈ subseqFreqLimitSet w`,
empirical frequencies of all length-`(m + 1)` factors converge simultaneously (L1650–1651). -/
theorem exists_subseq_factorFreq_of_mem_subseqFreqLimitSet [Finite α] (w : ℕ → α) (m : ℕ)
    {f : α → ℝ} (hf : f ∈ subseqFreqLimitSet w) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ a, Tendsto (fun l ↦ (letterCountInPrefix w a (φ l) : ℝ) / (φ l : ℝ))
        atTop (𝓝 (f a))) ∧
      ∃ f_fac : InfiniteWord.oneSidedLanguageOfLength w (m + 1) → ℝ,
        ∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
          atTop (𝓝 (f_fac v)) := by
  obtain ⟨φ₀, hφ₀, hlim₀⟩ := mem_subseqFreqLimitSet_iff.mp hf
  have hfin : Finite (InfiniteWord.oneSidedLanguageOfLength w (m + 1)) :=
    (InfiniteWord.oneSidedLanguageOfLength_finite w (m + 1)).to_subtype
  let x : ℕ → InfiniteWord.oneSidedLanguageOfLength w (m + 1) → ℝ :=
    fun l v ↦ (factorCountInPrefix w v.1 (φ₀ l) : ℝ) / (φ₀ l : ℝ)
  have hmem : ∀ l : ℕ,
      x l ∈ Set.univ.pi (fun _ : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦
        Set.Icc (0 : ℝ) 1) := by
    intro l v _
    refine ⟨by positivity, ?_⟩
    exact div_le_one_of_le₀ (by exact_mod_cast factorCountInPrefix_le w v.1 (φ₀ l))
      (Nat.cast_nonneg _)
  have hcomp : IsCompact (Set.univ.pi
      (fun _ : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨f_fac, -, ψ, hψ, hfac⟩ := hcomp.tendsto_subseq hmem
  refine ⟨φ₀ ∘ ψ, hφ₀.comp hψ, fun a ↦ (hlim₀ a).comp hψ.tendsto_atTop, f_fac, fun v ↦ ?_⟩
  exact (tendsto_pi_nhds.mp hfac) v

end FactorCompactness

/-! ### 2. General Kernel-Dimension Bound on Irrationality Degree (Ch. 3 §2.4, L1755–1780) -/

section KernelIrratDimBound

variable {α V E : Type*}

/-- Core linear-algebraic bound of Lemma `lemma:dimQ` (L1762–1769): if `x : E → ℝ` lies in the
real kernel of a rational matrix `M : Matrix V E ℚ`, then the `ℚ`-span of the coordinates of `x`
has dimension at most `dim ker_ℚ(M)`. -/
theorem freqIrratDim_le_finrank_ker_map_rat_real [Finite V] [Fintype E]
    (M : Matrix V E ℚ) {x : E → ℝ} (hx : (M.map (algebraMap ℚ ℝ)).mulVec x = 0) :
    freqIrratDim x ≤ Module.finrank ℚ (LinearMap.ker M.mulVecLin) := by
  let K : Submodule ℚ (E → ℚ) := LinearMap.ker M.mulVecLin
  let δ : ℕ := Module.finrank ℚ K
  let b₀ : Module.Basis (Fin δ) ℚ K := Module.finBasis ℚ K
  let b : Fin δ → E → ℚ := fun i ↦ (b₀ i : E → ℚ)
  have hli : LinearIndependent ℚ b :=
    b₀.linearIndependent.map' K.subtype (Submodule.ker_subtype K)
  have hspan : Submodule.span ℚ (Set.range b) = K := by
    have hcomp : Set.range b = K.subtype '' Set.range b₀ := by
      change Set.range (K.subtype ∘ b₀) = _
      exact Set.range_comp K.subtype b₀
    rw [hcomp, ← Submodule.map_span, b₀.span_eq, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨hliR, hspanR⟩ := ker_real_basis_of_rat_basis M b hli hspan
  have hxR : x ∈ Submodule.span ℝ (Set.range fun i j ↦ (b i j : ℝ)) := by
    rw [hspanR, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hx
  let bR := Module.Basis.span hliR
  let lam : Fin δ → ℝ := fun i ↦ bR.repr ⟨x, hxR⟩ i
  have hsum : ∑ i : Fin δ, lam i • (fun j ↦ (b i j : ℝ)) = x := by
    have h := congrArg Subtype.val (bR.sum_repr ⟨x, hxR⟩)
    simpa [bR, lam] using h
  have hsub : Submodule.span ℚ (Set.range x) ≤ Submodule.span ℚ (Set.range lam) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe]
    have hxj : x j = ∑ i : Fin δ, (b i j) • lam i := by
      have h := congrFun hsum j
      rw [← h]
      simp [Finset.sum_apply, Rat.smul_def, mul_comm]
    rw [hxj]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (b i j) (Submodule.subset_span ⟨i, rfl⟩)
  have hfd : FiniteDimensional ℚ (Submodule.span ℚ (Set.range lam)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range lam)
  calc freqIrratDim x
      = Module.finrank ℚ (Submodule.span ℚ (Set.range x)) := freqIrratDim_def x
    _ ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range lam)) := Submodule.finrank_mono hsub
    _ = freqIrratDim lam := (freqIrratDim_def lam).symm
    _ ≤ Fintype.card (Fin δ) := freqIrratDim_le_card lam
    _ = Module.finrank ℚ (LinearMap.ker M.mulVecLin) := Fintype.card_fin δ

/-- Letter-frequency `ℚ`-span is contained in the length-`(m + 1)` factor-frequency `ℚ`-span
(Ch. 3 §2.4, L1772–1777). -/
theorem span_rat_letterFreq_le_factorFreq (w : ℕ → α) (m : ℕ)
    [Finite (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f_fac : InfiniteWord.oneSidedLanguageOfLength w (m + 1) → ℝ}
    {f_let : α → ℝ}
    (hfac : ∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f_fac v)))
    (hlet : ∀ a, Tendsto (fun l ↦ (letterCountInPrefix w a (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f_let a))) :
    Submodule.span ℚ (Set.range f_let) ≤ Submodule.span ℚ (Set.range f_fac) := by
  cases nonempty_fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))
  classical
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  rw [SetLike.mem_coe, letterFreq_eq_sum_head_of_tendsto_factorFreq w m hφ hfac (hlet a)]
  exact Submodule.sum_mem _ fun v _ ↦ Submodule.subset_span ⟨v, rfl⟩

/-- The rational irrationality dimension of letter frequencies is bounded by that of
length-`(m + 1)` factor frequencies along any common convergent subsequence (Ch. 3 §2.4,
L1772–1779). -/
theorem freqIrratDim_letterFreq_le_factorFreq (w : ℕ → α) (m : ℕ)
    [Finite (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f_fac : InfiniteWord.oneSidedLanguageOfLength w (m + 1) → ℝ}
    {f_let : α → ℝ}
    (hfac : ∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f_fac v)))
    (hlet : ∀ a, Tendsto (fun l ↦ (letterCountInPrefix w a (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f_let a))) :
    freqIrratDim f_let ≤ freqIrratDim f_fac := by
  have hfd : FiniteDimensional ℚ (Submodule.span ℚ (Set.range f_fac)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range f_fac)
  rw [freqIrratDim_def, freqIrratDim_def]
  exact Submodule.finrank_mono (span_rat_letterFreq_le_factorFreq w m hφ hfac hlet)

/-- **General kernel-dimension-to-irrationality-degree bound** (Ch. 3 §2.4, L1762–1780; reusable
for both Rauzy flow matrices in `Tijdeman` and modified incidence matrices in `Dendric`):
if a subsequential limit `f_fac` of length-`(m + 1)` factor frequencies lies in `ker_ℝ(M)` for a
rational matrix `M`, then the `ℚ`-span of the accompanying letter-frequency limit `f_let` has
dimension at most `dim ker_ℚ(M)`. -/
theorem freqIrratDim_le_finrank_ker_of_mulVec_eq_zero [Finite V]
    (w : ℕ → α) (m : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    (M : Matrix V (InfiniteWord.oneSidedLanguageOfLength w (m + 1)) ℚ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f_fac : InfiniteWord.oneSidedLanguageOfLength w (m + 1) → ℝ}
    {f_let : α → ℝ}
    (hfac : ∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f_fac v)))
    (hlet : ∀ a, Tendsto (fun l ↦ (letterCountInPrefix w a (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f_let a)))
    (hker : (M.map (algebraMap ℚ ℝ)).mulVec f_fac = 0) :
    freqIrratDim f_let ≤ Module.finrank ℚ (LinearMap.ker M.mulVecLin) :=
  (freqIrratDim_letterFreq_le_factorFreq w m hφ hfac hlet).trans
    (freqIrratDim_le_finrank_ker_map_rat_real M hker)

end KernelIrratDimBound

/-! ### 3. Lemmas `lemma:kerM` and `lemma:dimQ` (Ch. 3 §2.1, §2.3–2.4, L1665–1675) -/

section KerMAndDimQ

variable {α : Type*}

/-- General complexity-jump form of Lemma `lemma:kerM`: if `k ≥ 1` and
`p_w(m + 1) - p_w(m) ≤ k - 1`, then `dim ker_ℚ(M) ≤ k` for the length-`m` flow matrix `M`. -/
theorem finrank_ker_flowMatrix_le_of_jump (w : ℕ → α) (m : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    {k : ℕ} (hk : 1 ≤ k)
    (hjump : InfiniteWord.oneSidedComplexity w (m + 1) -
      InfiniteWord.oneSidedComplexity w m ≤ k - 1) :
    Module.finrank ℚ (LinearMap.ker (flowMatrix ℚ w m).mulVecLin) ≤ k := by
  rw [finrank_ker_flowMatrix_eq ℚ w m]
  omega

/-- Lemma `lemma:kerM` (L1665–1668): under the contradiction-branch jump estimate
`p_w(m + 1) - p_w(m) ≤ Δ_w - 2` (with `2 ≤ Δ_w`), the length-`m` flow matrix satisfies
`dim ker_ℚ(M) ≤ Δ_w - 1`. -/
theorem finrank_ker_flowMatrix_le_maxIrratDegree_sub_one (w : ℕ → α) (m : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    (hΔ : 2 ≤ maxIrratDegree w)
    (hjump : InfiniteWord.oneSidedComplexity w (m + 1) -
      InfiniteWord.oneSidedComplexity w m ≤ maxIrratDegree w - 2) :
    Module.finrank ℚ (LinearMap.ker (flowMatrix ℚ w m).mulVecLin) ≤ maxIrratDegree w - 1 :=
  finrank_ker_flowMatrix_le_of_jump w m (k := maxIrratDegree w - 1) (by omega)
    (by simpa [Nat.sub_sub] using hjump)

/-- Unconditional form of Lemma `lemma:dimQ`: for every subsequential letter-frequency limit
`f ∈ F_w` and every length `m`, `dim Span_ℚ(f) ≤ p_w(m + 1) - p_w(m) + 1`. -/
theorem freqIrratDim_le_complexity_diff_add_one [Finite α] {w : ℕ → α} {f : α → ℝ}
    (hf : f ∈ subseqFreqLimitSet w) (m : ℕ) :
    freqIrratDim f ≤
      InfiniteWord.oneSidedComplexity w (m + 1) - InfiniteWord.oneSidedComplexity w m + 1 := by
  obtain ⟨φ, hφ, hlet, f_fac, hfac⟩ := exists_subseq_factorFreq_of_mem_subseqFreqLimitSet w m hf
  have hfin1 : Finite (InfiniteWord.oneSidedLanguageOfLength w (m + 1)) :=
    (InfiniteWord.oneSidedLanguageOfLength_finite w (m + 1)).to_subtype
  cases nonempty_fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))
  have hfin0 : Finite (InfiniteWord.oneSidedLanguageOfLength w m) :=
    (InfiniteWord.oneSidedLanguageOfLength_finite w m).to_subtype
  have hkerR : (flowMatrix ℝ w m).mulVec f_fac = 0 := by
    have hmem := mem_ker_flowMatrix_of_tendsto_factorFreq w m hφ hfac
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hmem
  have hkerQ : ((flowMatrix ℚ w m).map (algebraMap ℚ ℝ)).mulVec f_fac = 0 := by
    rwa [flowMatrix_map]
  have hdim :=
    freqIrratDim_le_finrank_ker_of_mulVec_eq_zero w m (flowMatrix ℚ w m) hφ hfac hlet hkerQ
  rwa [finrank_ker_flowMatrix_eq ℚ w m] at hdim

/-- Complexity-jump form of Lemma `lemma:dimQ`: if `k ≥ 1` and `p_w(m + 1) - p_w(m) ≤ k - 1`,
then `dim Span_ℚ(f) ≤ k` for every `f ∈ F_w`. -/
theorem freqIrratDim_le_of_complexity_diff_le [Finite α] {w : ℕ → α} {f : α → ℝ}
    (hf : f ∈ subseqFreqLimitSet w) {k m : ℕ} (hk : 1 ≤ k)
    (hjump : InfiniteWord.oneSidedComplexity w (m + 1) -
      InfiniteWord.oneSidedComplexity w m ≤ k - 1) :
    freqIrratDim f ≤ k := by
  have h := freqIrratDim_le_complexity_diff_add_one hf m
  omega

/-- Lemma `lemma:dimQ` (L1672–1675): under the contradiction-branch jump estimate
`p_w(m + 1) - p_w(m) ≤ Δ_w - 2` (with `2 ≤ Δ_w`), every `f ∈ F_w` satisfies
`dim Span_ℚ(f) ≤ Δ_w - 1`. -/
theorem lemma_dimQ [Finite α] {w : ℕ → α} {f : α → ℝ}
    (hf : f ∈ subseqFreqLimitSet w) {m : ℕ}
    (hΔ : 2 ≤ maxIrratDegree w)
    (hjump : InfiniteWord.oneSidedComplexity w (m + 1) -
      InfiniteWord.oneSidedComplexity w m ≤ maxIrratDegree w - 2) :
    freqIrratDim f ≤ maxIrratDegree w - 1 :=
  freqIrratDim_le_of_complexity_diff_le hf (k := maxIrratDegree w - 1) (by omega)
    (by simpa [Nat.sub_sub] using hjump)

end KerMAndDimQ

/-! ### 4. Strengthened & Original Tijdeman Bounds (Ch. 2 §7 & Ch. 3 §2) -/

section TijdemanBounds

variable {α : Type*}

/-- Remark L1438–1441 (local-jump form): for every `m : ℕ`,
`Δ_w ≤ p_w(m + 1) - p_w(m) + 1`. -/
theorem maxIrratDegree_le_complexity_diff_add_one [Finite α] (w : ℕ → α) (m : ℕ) :
    maxIrratDegree w ≤
      InfiniteWord.oneSidedComplexity w (m + 1) - InfiniteWord.oneSidedComplexity w m + 1 := by
  obtain ⟨f, hf, hEq⟩ := exists_mem_subseqFreqLimitSet_eq_maxIrratDegree w
  rw [← hEq]
  exact freqIrratDim_le_complexity_diff_add_one hf m

/-- Remark L1438–1441 (threshold form): if `k ≥ 1` and `p_w(m + 1) - p_w(m) ≤ k - 1` for some
length `m`, then `Δ_w ≤ k`. -/
theorem maxIrratDegree_le_of_complexity_diff_le [Finite α] {w : ℕ → α} {k m : ℕ}
    (hk : 1 ≤ k)
    (h : InfiniteWord.oneSidedComplexity w (m + 1) - InfiniteWord.oneSidedComplexity w m ≤ k - 1) :
    maxIrratDegree w ≤ k := by
  have hle := maxIrratDegree_le_complexity_diff_add_one w m
  omega

/-- Remark L1438–1441 (infimum form): `Δ_w ≤ min_{m ≥ 0} {p_w(m + 1) - p_w(m) + 1}`. -/
theorem maxIrratDegree_le_sInf_complexity_diff_add_one [Finite α] (w : ℕ → α) :
    maxIrratDegree w ≤
      sInf (Set.range fun m : ℕ ↦
        InfiniteWord.oneSidedComplexity w (m + 1) - InfiniteWord.oneSidedComplexity w m + 1) := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨m, rfl⟩
  exact maxIrratDegree_le_complexity_diff_add_one w m

private lemma exists_complexity_jump_of_lt [Finite α] {d k : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) {n : ℕ} (hn : 1 ≤ n)
    (hlt : InfiniteWord.oneSidedComplexity w n < (k - 1) * (n - 1) + d) :
    2 ≤ k ∧ ∃ m : ℕ, 1 ≤ m ∧
      InfiniteWord.oneSidedComplexity w (m + 1) - InfiniteWord.oneSidedComplexity w m ≤ k - 2 := by
  classical
  have hd : InfiniteWord.oneSidedComplexity w 1 = d := isDAry_iff.mp hw
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hzero : k - 1 = 0 := by omega
    have hge : d ≤ InfiniteWord.oneSidedComplexity w n :=
      hd ▸ oneSidedComplexity_mono w hn
    rw [hzero, zero_mul, zero_add] at hlt
    omega
  have hex : ∃ r : ℕ, 1 ≤ r ∧ InfiniteWord.oneSidedComplexity w r < (k - 1) * (r - 1) + d :=
    ⟨n, hn, hlt⟩
  let r₀ : ℕ := Nat.find hex
  have hr₀ : 1 ≤ r₀ ∧ InfiniteWord.oneSidedComplexity w r₀ < (k - 1) * (r₀ - 1) + d :=
    Nat.find_spec hex
  have hr₀_ge : 2 ≤ r₀ := by
    by_contra hrlt
    have hr1 : r₀ = 1 := by omega
    rw [hr1, hd] at hr₀
    omega
  let m : ℕ := r₀ - 1
  have hm1 : 1 ≤ m := by omega
  have hmsucc : m + 1 = r₀ := by omega
  have hmin : ¬ (1 ≤ m ∧ InfiniteWord.oneSidedComplexity w m < (k - 1) * (m - 1) + d) :=
    Nat.find_min hex (by omega)
  have hm_ge : (k - 1) * (m - 1) + d ≤ InfiniteWord.oneSidedComplexity w m := by
    have := not_and.mp hmin hm1
    omega
  have hm_lt : InfiniteWord.oneSidedComplexity w (m + 1) < (k - 1) * m + d := by
    have h := hr₀.2
    rw [← hmsucc, Nat.add_sub_cancel] at h
    exact h
  have hmul : (k - 1) * m = (k - 1) * (m - 1) + (k - 1) := by
    calc (k - 1) * m
        = (k - 1) * ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm1]
      _ = (k - 1) * (m - 1) + (k - 1) := by rw [Nat.mul_add, mul_one]
  exact ⟨hk2, m, hm1, by omega⟩

/-- **Theorem `th:Tij_ameliore` / `th:Tij_ameliore_chap3`** (Andrieu–Cassaigne, L1416–1421,
L1477–1482): for every `d`-ary infinite word `w` over a finite alphabet and every `n ≥ 1`,
`p_w(n) ≥ (Δ_w - 1)(n - 1) + d`, where `Δ_w = maxIrratDegree w`. -/
theorem andrieu_cassaigne_complexity_lower_bound [Finite α] {d : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) {n : ℕ} (hn : 1 ≤ n) :
    (maxIrratDegree w - 1) * (n - 1) + d ≤ InfiniteWord.oneSidedComplexity w n := by
  by_contra! hlt
  obtain ⟨hΔ, m, -, hjump⟩ := exists_complexity_jump_of_lt hw hn hlt
  obtain ⟨f, hf, hEq⟩ := exists_mem_subseqFreqLimitSet_eq_maxIrratDegree w
  have hdim := lemma_dimQ hf hΔ hjump
  omega

/-- **Theorem `th:Tij_optimal`** (Tijdeman 1999, original version, L1400–1405): for every `d`-ary
infinite word `w` over a finite alphabet and every `n ≥ 1`, `p_w(n) ≥ (δ_w - 1)(n - 1) + d`, where
`δ_w = minIrratDegree w`. -/
theorem tijdeman_original_complexity_lower_bound [Finite α] {d : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) {n : ℕ} (hn : 1 ≤ n) :
    (minIrratDegree w - 1) * (n - 1) + d ≤ InfiniteWord.oneSidedComplexity w n := by
  have hle : minIrratDegree w ≤ maxIrratDegree w := minIrratDegree_le_maxIrratDegree w
  have hmul : (minIrratDegree w - 1) * (n - 1) + d ≤ (maxIrratDegree w - 1) * (n - 1) + d :=
    Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) (Nat.sub_le_sub_right hle 1)) d
  exact hmul.trans (andrieu_cassaigne_complexity_lower_bound hw hn)

end TijdemanBounds

/-! ### 5. Shift Invariance, Theorem `th:Tijdeman` Lower Bound, and `prop:tijdeman_recurrent` -/

section TijdemanLowerBoundAndRecurrence

variable {α : Type*}

/-- Exact prefix letter-count identity under a `k`-step left shift:
`|pref_{k + n}(w)|_a = |pref_k(w)|_a + |pref_n(S^k w)|_a`. -/
theorem letterCountInPrefix_add_eq_add_shiftWord (k : ℕ) (w : ℕ → α) (a : α) (n : ℕ) :
    letterCountInPrefix w a (k + n) =
      letterCountInPrefix w a k + letterCountInPrefix (shiftWord k w) a n := by
  classical
  have hpref : prefixWord w (k + n) = prefixWord w k ++ prefixWord (shiftWord k w) n := by
    rw [prefixWord_def, prefixWord_def, prefixWord_def, InfiniteWord.infSlice_add,
      infSlice_shiftWord]
  rw [letterCountInPrefix_def, letterCountInPrefix_def, letterCountInPrefix_def, hpref,
    List.count_append]

private lemma tendsto_add_div_self_nat (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + (k : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [add_div, div_self hn0]

private lemma tendsto_self_div_add_nat (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + (k : ℝ))) atTop (𝓝 1) := by
  simpa only [inv_div, inv_one] using (tendsto_add_div_self_nat k).inv₀ one_ne_zero

/-- Shifting an infinite word by a finite prefix preserves asymptotic letter frequencies. -/
theorem hasLetterFreq_shiftWord_iff (k : ℕ) (w : ℕ → α) (a : α) (f : ℝ) :
    HasLetterFreq (shiftWord k w) a f ↔ HasLetterFreq w a f := by
  simp only [hasLetterFreq_iff]
  let c : ℕ := letterCountInPrefix w a k
  have hcount : ∀ n : ℕ,
      (letterCountInPrefix w a (n + k) : ℝ) =
        (c : ℝ) + (letterCountInPrefix (shiftWord k w) a n : ℝ) := fun n ↦ by
    rw [Nat.add_comm n k, letterCountInPrefix_add_eq_add_shiftWord, Nat.cast_add]
  constructor
  · intro h
    rw [← tendsto_add_atTop_iff_nat k]
    have hrem : Tendsto (fun n : ℕ ↦ (c : ℝ) / ((n + k : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).comp (tendsto_add_atTop_nat k)
    have hlim : Tendsto (fun n : ℕ ↦
        ((n : ℝ) / ((n : ℝ) + (k : ℝ))) *
          ((letterCountInPrefix (shiftWord k w) a n : ℝ) / (n : ℝ)) +
          (c : ℝ) / ((n + k : ℕ) : ℝ)) atTop (𝓝 f) := by
      simpa only [one_mul, add_zero] using ((tendsto_self_div_add_nat k).mul h).add hrem
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hcount n, Nat.cast_add, add_comm (c : ℝ), add_div, div_mul_div_cancel₀' hn0]
  · intro h
    have hshift : Tendsto (fun n : ℕ ↦
        (letterCountInPrefix w a (n + k) : ℝ) / ((n + k : ℕ) : ℝ)) atTop (𝓝 f) :=
      (tendsto_add_atTop_iff_nat k).mpr h
    have hrem : Tendsto (fun n : ℕ ↦ (c : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)
    have hlim : Tendsto (fun n : ℕ ↦
        (((n : ℝ) + (k : ℝ)) / (n : ℝ)) *
          ((letterCountInPrefix w a (n + k) : ℝ) / ((n + k : ℕ) : ℝ)) -
          (c : ℝ) / (n : ℝ)) atTop (𝓝 f) := by
      simpa only [one_mul, sub_zero] using ((tendsto_add_div_self_nat k).mul hshift).sub hrem
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnk0 : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
    rw [hcount n, Nat.cast_add, div_mul_div_cancel₀' hnk0, add_div, add_sub_cancel_left]

/-- Shifting an infinite word preserves existence of all letter frequencies. -/
theorem hasLetterFreqs_shiftWord_iff (k : ℕ) (w : ℕ → α) :
    HasLetterFreqs (shiftWord k w) ↔ HasLetterFreqs w := by
  simp only [hasLetterFreqs_iff, hasLetterFreq_shiftWord_iff]

/-- Shifting an infinite word preserves `letterFreq`. -/
theorem letterFreq_shiftWord (k : ℕ) (w : ℕ → α) (a : α) :
    letterFreq (shiftWord k w) a = letterFreq w a := by
  classical
  by_cases h : ∃ f : ℝ, HasLetterFreq w a f
  · exact ((hasLetterFreq_shiftWord_iff k w a _).mpr (hasLetterFreq_letterFreq h)).letterFreq_eq
  · have h' : ¬ ∃ f : ℝ, HasLetterFreq (shiftWord k w) a f := by
      simpa only [hasLetterFreq_shiftWord_iff] using h
    rw [letterFreq_def, letterFreq_def]
    simp only [h, h', ↓reduceDIte]

/-- A letter that never occurs in `w` has asymptotic frequency `0`. -/
theorem hasLetterFreq_zero_of_not_mem_usedLetters {w : ℕ → α} {a : α}
    (ha : a ∉ usedLetters w) : HasLetterFreq w a 0 := by
  classical
  have hcnt : ∀ n : ℕ, letterCountInPrefix w a n = 0 := fun n ↦ by
    rw [letterCountInPrefix_eq_card_filter]
    have hempty : (Finset.range n).filter (w · = a) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro _ hi
      exact ha (mem_usedLetters_iff.mpr ⟨i, hi⟩)
    simp [hempty]
  rw [hasLetterFreq_iff]
  simpa only [hcnt, Nat.cast_zero, zero_div] using tendsto_const_nhds (x := (0 : ℝ))

/-- A letter that never occurs in `w` satisfies `letterFreq w a = 0`. -/
theorem letterFreq_eq_zero_of_not_mem_usedLetters {w : ℕ → α} {a : α}
    (ha : a ∉ usedLetters w) : letterFreq w a = 0 :=
  (hasLetterFreq_zero_of_not_mem_usedLetters ha).letterFreq_eq

/-- Any letter with nonzero frequency occurs in `w`. -/
theorem mem_usedLetters_of_letterFreq_ne_zero {w : ℕ → α} {a : α}
    (h : letterFreq w a ≠ 0) : a ∈ usedLetters w := by
  by_contra ha
  exact h (letterFreq_eq_zero_of_not_mem_usedLetters ha)

/-- If every used letter of `w` has nonzero frequency, shifting `w` preserves its set of used
letters. -/
theorem usedLetters_shiftWord_eq_of_letterFreq_ne_zero {w : ℕ → α}
    (h : ∀ a ∈ usedLetters w, letterFreq w a ≠ 0) (k : ℕ) :
    usedLetters (shiftWord k w) = usedLetters w := by
  refine Set.Subset.antisymm (fun a ha ↦ ?_) fun a ha ↦ ?_
  · obtain ⟨i, hi⟩ := mem_usedLetters_iff.mp ha
    exact mem_usedLetters_iff.mpr ⟨i + k, by simpa [shiftWord_apply] using hi⟩
  · apply mem_usedLetters_of_letterFreq_ne_zero
    rw [letterFreq_shiftWord]
    exact h a ha

/-- A rationally independent family `f : α → ℝ` on a finite index type `α` spans a `ℚ`-vector
space of dimension `|α|`. -/
theorem freqIrratDim_eq_card_of_rationallyIndependent [Fintype α] {f : α → ℝ}
    (hf : AreRationallyIndependent f) : freqIrratDim f = Fintype.card α := by
  rw [freqIrratDim_def, finrank_span_eq_card (areRationallyIndependent_iff.mp hf)]

/-- If `w : ℕ → α` has rationally independent letter frequencies on `[Fintype α]`, then every
letter of `α` occurs in `w`, so `w` is `|α|`-ary (`p_w(1) = |α|`). -/
theorem isDAry_of_rationallyIndependent_letterFreq [Fintype α] {w : ℕ → α}
    (hfreq : HasLetterFreqs w) (hind : AreRationallyIndependent (letterFreq w)) :
    IsDAry (Fintype.card α) w := by
  have huniv : usedLetters w = Set.univ := by
    refine Set.eq_univ_of_forall fun a ↦ ?_
    by_contra ha
    have h0 : letterFreq w a = 0 :=
      tendsto_nhds_unique
        (hasLetterFreq_iff.mp (hasLetterFreq_letterFreq (hasLetterFreqs_iff.mp hfreq a)))
        (hasLetterFreq_iff.mp (hasLetterFreq_zero_of_not_mem_usedLetters ha))
    exact (areRationallyIndependent_iff.mp hind).ne_zero a h0
  rw [isDAry_iff, ← ncard_usedLetters_eq_complexity_one w, huniv, Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- Remark L1429–1431 (`δ_w = d` on `[Fintype α]`): when all letter frequencies exist and are
rationally independent, `minIrratDegree w = Fintype.card α`. -/
theorem minIrratDegree_eq_card_of_rationallyIndependent [Fintype α] {w : ℕ → α}
    (hfreq : HasLetterFreqs w) (hind : AreRationallyIndependent (letterFreq w)) :
    minIrratDegree w = Fintype.card α := by
  rw [minIrratDegree_eq_of_hasLetterFreqs hfreq,
    freqIrratDim_eq_card_of_rationallyIndependent hind]

/-- Remark L1429–1431 (`Δ_w = d` on `[Fintype α]`): when all letter frequencies exist and are
rationally independent, `maxIrratDegree w = Fintype.card α`. -/
theorem maxIrratDegree_eq_card_of_rationallyIndependent [Fintype α] {w : ℕ → α}
    (hfreq : HasLetterFreqs w) (hind : AreRationallyIndependent (letterFreq w)) :
    maxIrratDegree w = Fintype.card α := by
  rw [maxIrratDegree_eq_of_hasLetterFreqs hfreq,
    freqIrratDim_eq_card_of_rationallyIndependent hind]

/-- General `[Finite α]` version: if `w` is `d`-ary and its used-letter frequencies are rationally
independent, then `freqIrratDim (letterFreq w) = d`. -/
theorem freqIrratDim_letterFreq_eq_of_isDAry_rationallyIndependent [Finite α] {d : ℕ}
    {w : ℕ → α} (hw : IsDAry d w)
    (hind : AreRationallyIndependent (fun a : usedLetters w ↦ letterFreq w a.1)) :
    freqIrratDim (letterFreq w) = d := by
  cases nonempty_fintype (usedLetters w)
  have hspan : Submodule.span ℚ (Set.range (letterFreq w)) =
      Submodule.span ℚ (Set.range fun a : usedLetters w ↦ letterFreq w a.1) := by
    refine le_antisymm ?_ (Submodule.span_mono fun _ ⟨a, ha⟩ ↦ ⟨a.1, ha⟩)
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe]
    by_cases ha : a ∈ usedLetters w
    · exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
    · rw [letterFreq_eq_zero_of_not_mem_usedLetters ha]
      exact Submodule.zero_mem _
  calc freqIrratDim (letterFreq w)
      = Module.finrank ℚ (Submodule.span ℚ (Set.range (letterFreq w))) := freqIrratDim_def _
    _ = Module.finrank ℚ
          (Submodule.span ℚ (Set.range fun a : usedLetters w ↦ letterFreq w a.1)) := by
        rw [hspan]
    _ = Fintype.card (usedLetters w) :=
        finrank_span_eq_card (areRationallyIndependent_iff.mp hind)
    _ = (usedLetters w).ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    _ = InfiniteWord.oneSidedComplexity w 1 := ncard_usedLetters_eq_complexity_one w
    _ = d := isDAry_iff.mp hw

/-- General `[Finite α]` version of Remark L1429–1431 (`δ_w = d`). -/
theorem minIrratDegree_eq_of_isDAry_rationallyIndependent [Finite α] {d : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) (hfreq : HasLetterFreqs w)
    (hind : AreRationallyIndependent (fun a : usedLetters w ↦ letterFreq w a.1)) :
    minIrratDegree w = d := by
  rw [minIrratDegree_eq_of_hasLetterFreqs hfreq,
    freqIrratDim_letterFreq_eq_of_isDAry_rationallyIndependent hw hind]

/-- General `[Finite α]` version of Remark L1429–1431 (`Δ_w = d`). -/
theorem maxIrratDegree_eq_of_isDAry_rationallyIndependent [Finite α] {d : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) (hfreq : HasLetterFreqs w)
    (hind : AreRationallyIndependent (fun a : usedLetters w ↦ letterFreq w a.1)) :
    maxIrratDegree w = d := by
  rw [maxIrratDegree_eq_of_hasLetterFreqs hfreq,
    freqIrratDim_letterFreq_eq_of_isDAry_rationallyIndependent hw hind]

/-- **Theorem `th:Tijdeman` (lower bound, general `[Finite α]` form)** (Tijdeman 1999,
L1310–1312): if a `d`-ary word `w : ℕ → α` has letter frequencies that are rationally independent
on its used letters, then `p_w(n) ≥ (d - 1) * n + 1` for every `n : ℕ`. -/
theorem tijdeman_complexity_lower_bound_of_isDAry [Finite α] {d : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) (hfreq : HasLetterFreqs w)
    (hind : AreRationallyIndependent (fun a : usedLetters w ↦ letterFreq w a.1)) (n : ℕ) :
    (d - 1) * n + 1 ≤ InfiniteWord.oneSidedComplexity w n := by
  cases n with
  | zero =>
    rw [mul_zero, zero_add, oneSidedComplexity_zero]
  | succ m =>
    have hd : 1 ≤ d := by
      have hpos : 0 < (usedLetters w).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨w 0, mem_usedLetters_iff.mpr ⟨0, rfl⟩⟩
      rw [ncard_usedLetters_eq_complexity_one, isDAry_iff.mp hw] at hpos
      omega
    have hΔ : maxIrratDegree w = d :=
      maxIrratDegree_eq_of_isDAry_rationallyIndependent hw hfreq hind
    have hbd := andrieu_cassaigne_complexity_lower_bound hw (Nat.succ_pos m)
    rw [hΔ, Nat.succ_sub_one] at hbd
    have halg : (d - 1) * (m + 1) + 1 = (d - 1) * m + d := by
      rw [Nat.mul_add, mul_one]
      omega
    rwa [halg]

/-- **Theorem `th:Tijdeman` (lower bound, `[Fintype α]` form)** (Tijdeman 1999, L1310–1312):
if `w : ℕ → α` admits rationally independent letter frequencies, then
`p_w(n) ≥ (|α| - 1) * n + 1` for every `n : ℕ`. -/
theorem tijdeman_complexity_lower_bound [Fintype α] {w : ℕ → α}
    (hfreq : HasLetterFreqs w) (hind : AreRationallyIndependent (letterFreq w)) (n : ℕ) :
    (Fintype.card α - 1) * n + 1 ≤ InfiniteWord.oneSidedComplexity w n := by
  have hd : IsDAry (Fintype.card α) w := isDAry_of_rationallyIndependent_letterFreq hfreq hind
  have hindU : AreRationallyIndependent (fun a : usedLetters w ↦ letterFreq w a.1) :=
    areRationallyIndependent_iff.mpr
      ((areRationallyIndependent_iff.mp hind).comp Subtype.val Subtype.val_injective)
  exact tijdeman_complexity_lower_bound_of_isDAry hd hfreq hindU n

/-- **Theorem `th:Tijdeman` (lower bound, `Fin d` form)** (Tijdeman 1999, L1310–1312):
if `w : ℕ → Fin d` admits rationally independent letter frequencies, then
`p_w(n) ≥ (d - 1) * n + 1` for every `n : ℕ`. -/
theorem tijdeman_complexity_lower_bound_fin {d : ℕ} {w : ℕ → Fin d}
    (hfreq : HasLetterFreqs w) (hind : AreRationallyIndependent (letterFreq w)) (n : ℕ) :
    (d - 1) * n + 1 ≤ InfiniteWord.oneSidedComplexity w n := by
  simpa only [Fintype.card_fin] using tijdeman_complexity_lower_bound hfreq hind n

/-- **Proposition `prop:tijdeman_recurrent` (general `[Finite α]` form)** (L1326–1332):
every `d`-ary word with rationally independent used-letter frequencies and complexity
`p_w(n) = (d - 1) * n + 1` for all `n ≥ 1` is recurrent. -/
theorem isRecurrent_of_tijdeman_minimal_of_isDAry [Finite α] {d : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) (hfreq : HasLetterFreqs w)
    (hind : AreRationallyIndependent (fun a : usedLetters w ↦ letterFreq w a.1))
    (hcomp : ∀ n : ℕ, 1 ≤ n → InfiniteWord.oneSidedComplexity w n = (d - 1) * n + 1) :
    InfiniteWord.IsRecurrentOneSided w := by
  intro u hu N
  by_contra! hno
  have hlen_pos : 1 ≤ u.length := by
    by_contra h0
    have hnil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hno N le_rfl (by simp [hnil])
  let w' : ℕ → α := shiftWord N w
  have huL : u ∈ InfiniteWord.oneSidedLanguageOfLength w u.length :=
    mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨hu, rfl⟩
  have huNot : u ∉ InfiniteWord.oneSidedLanguageOfLength w' u.length := by
    rintro ⟨i, hi⟩
    rw [infSlice_shiftWord] at hi
    exact hno (i + N) (Nat.le_add_left N i) hi
  have hssub : InfiniteWord.oneSidedLanguageOfLength w' u.length ⊂
      InfiniteWord.oneSidedLanguageOfLength w u.length :=
    ⟨oneSidedLanguageOfLength_shiftWord_subset N w u.length, fun hsup ↦ huNot (hsup huL)⟩
  have hlt : InfiniteWord.oneSidedComplexity w' u.length <
      InfiniteWord.oneSidedComplexity w u.length :=
    Set.ncard_lt_ncard hssub (InfiniteWord.oneSidedLanguageOfLength_finite w u.length)
  have hU : usedLetters w' = usedLetters w :=
    usedLetters_shiftWord_eq_of_letterFreq_ne_zero
      (fun a ha ↦ (areRationallyIndependent_iff.mp hind).ne_zero ⟨a, ha⟩) N
  have hw' : IsDAry d w' := by
    rw [isDAry_iff, ← ncard_usedLetters_eq_complexity_one w', hU,
      ncard_usedLetters_eq_complexity_one w]
    exact isDAry_iff.mp hw
  have hfreq' : HasLetterFreqs w' := (hasLetterFreqs_shiftWord_iff N w).mpr hfreq
  have hind' : AreRationallyIndependent (fun a : usedLetters w' ↦ letterFreq w' a.1) := by
    let e : usedLetters w' ≃ usedLetters w :=
      ⟨fun a ↦ ⟨a.1, hU ▸ a.2⟩, fun a ↦ ⟨a.1, hU.symm ▸ a.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hfun : (fun a : usedLetters w' ↦ letterFreq w' a.1) =
        (fun a : usedLetters w ↦ letterFreq w a.1) ∘ e := by
      funext a
      dsimp only [w', e, Function.comp_apply]
      exact letterFreq_shiftWord N w a.1
    rw [areRationallyIndependent_iff, hfun]
    exact (areRationallyIndependent_iff.mp hind).comp e e.injective
  have hge : (d - 1) * u.length + 1 ≤ InfiniteWord.oneSidedComplexity w' u.length :=
    tijdeman_complexity_lower_bound_of_isDAry hw' hfreq' hind' u.length
  have heq : InfiniteWord.oneSidedComplexity w u.length = (d - 1) * u.length + 1 :=
    hcomp u.length hlen_pos
  omega

/-- **Proposition `prop:tijdeman_recurrent` (`[Fintype α]` form)** (L1326–1332):
every infinite word `w : ℕ → α` with rationally independent letter frequencies and complexity
`p_w(n) = (|α| - 1) * n + 1` for all `n ≥ 1` is recurrent. -/
theorem isRecurrent_of_tijdeman_minimal [Fintype α] {w : ℕ → α}
    (hfreq : HasLetterFreqs w) (hind : AreRationallyIndependent (letterFreq w))
    (hcomp : ∀ n : ℕ, 1 ≤ n →
      InfiniteWord.oneSidedComplexity w n = (Fintype.card α - 1) * n + 1) :
    InfiniteWord.IsRecurrentOneSided w := by
  have hd : IsDAry (Fintype.card α) w := isDAry_of_rationallyIndependent_letterFreq hfreq hind
  have hindU : AreRationallyIndependent (fun a : usedLetters w ↦ letterFreq w a.1) :=
    areRationallyIndependent_iff.mpr
      ((areRationallyIndependent_iff.mp hind).comp Subtype.val Subtype.val_injective)
  exact isRecurrent_of_tijdeman_minimal_of_isDAry hd hfreq hindU hcomp

/-- **Proposition `prop:tijdeman_recurrent` (`Fin d` form)** (L1326–1332):
every infinite word `w : ℕ → Fin d` with rationally independent letter frequencies and complexity
`p_w(n) = (d - 1) * n + 1` for all `n ≥ 1` is recurrent. -/
theorem isRecurrent_of_tijdeman_minimal_fin {d : ℕ} {w : ℕ → Fin d}
    (hfreq : HasLetterFreqs w) (hind : AreRationallyIndependent (letterFreq w))
    (hcomp : ∀ n : ℕ, 1 ≤ n → InfiniteWord.oneSidedComplexity w n = (d - 1) * n + 1) :
    InfiniteWord.IsRecurrentOneSided w :=
  isRecurrent_of_tijdeman_minimal hfreq hind (by simpa only [Fintype.card_fin] using hcomp)

end TijdemanLowerBoundAndRecurrence

end Papers.arxiv_2603_07816
