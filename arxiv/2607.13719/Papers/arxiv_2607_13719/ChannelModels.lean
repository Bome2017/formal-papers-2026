module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sisi Miao, Laurent Schmalen,
   "Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes",
   arXiv:2607.13719 (v1), https://arxiv.org/abs/2607.13719v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.Probability.GaussianTail.MillsRatio

/-!
# Notation, Channel Models, and Gaussian Quantization Laws

This module formalizes the ternary-word distance notation, binary phase-shift keying (BPSK) and
hard-decision operators (on scalars and matrices), binary-input additive white Gaussian noise
(BI-AWGN) channel quantization, and the exact Gaussian measure-theoretic derivations of the
Error-and-Erasure (EaE), Binary Symmetric Channel (BSC), and Dynamic Reliability Score (DRS)
threshold probabilities from Sections I, II-A, V-A1, and VII-B of Sisi Miao and Laurent Schmalen,
*Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes*
(`arXiv:2607.13719v1`), under standard Lean axioms:

1. **Ternary words, erasure count $\mathrm{E}(\bm{y}')$, and non-erased Hamming distance
   $\mathrm{d}_{\sim\mathrm{E}(\bm{y}')}(\bm{y}', \bm{c})$**: defined on `ι → Option (ZMod 2)`
   (`none` for erasure $\mathord{?}$ and `some b` for binary symbol $b \in \mathbb{F}_2$), together
   with the coordinate partition identity
   $\mathrm{E}(\bm{y}') + \mathrm{d}_{\sim\mathrm{E}(\bm{y}')}(\bm{y}', \bm{c}) +
   |\{i : y'_i = c_i\}| = |\iota|$, reduction to `hammingDist` on erasure-free words, and the
   non-erased triangle inequality $\mathrm{d}(\bm{c}_1, \bm{c}_2) \le \mathrm{E}(\bm{y}') +
   \mathrm{d}_{\sim\mathrm{E}(\bm{y}')}(\bm{y}', \bm{c}_1) +
   \mathrm{d}_{\sim\mathrm{E}(\bm{y}')}(\bm{y}', \bm{c}_2)$.
2. **BPSK modulation $\mu$, hard-decision maps $\psi$, and element-wise matrix extensions**:
   BPSK map $\mu(x) = 1 - 2x$, real hard-decision function $\psi(x) = (1 - \mathrm{sign}(x))/2$,
   binary hard decision `hardDecision`, and element-wise matrix maps `bpskModMatrix`,
   `hardDecisionRealMatrix`, and `hardDecisionMatrix` satisfying noiseless inversion
   `hardDecisionMatrix (bpskModMatrix X) = X`.
3. **BI-AWGN quantization and EaE / BSC parameter formulas**: ternary threshold quantizer
   `quantizeEaE` on $[-\mathsf{T}, \mathsf{T}]$, AWGN variance $\sigma^2 = (2 R \cdot E_b/N_0)^{-1}$
   (`awgnVariance` and `awgnStdVar`), and channel transition probabilities
   $\delta_{\mathrm{c}} = Q((\mathsf{T}+1)/\sigma)$ and
   $\epsilon_{\mathrm{c}} = 1 - Q((\mathsf{T}-1)/\sigma) - \delta_{\mathrm{c}}$ built on
   `ProbabilityTheory.gaussianQ`, with probability normalization,
   reduction to the BSC crossover probability $\delta = Q(1/\sigma)$ at $\mathsf{T} = 0$, and
   strict monotonicity in $\mathsf{T}$.
4. **Gaussian measure-theoretic derivations on `ProbabilityTheory.gaussianReal`**: for centered
   Gaussian noise $n \sim \mathcal{N}(0, \sigma^2)$ (`gaussianReal 0 (awgnStdVar σ)`, $\sigma > 0$)
   and arbitrary transmitted bit $x \in \mathbb{F}_2$, exact `Measure.real` derivations of Eq.
   (1), the BSC hard-decision crossover law
   $\Pr(\psi(\mu(x) + n) \neq x) = Q(1/\sigma)$ and almost-everywhere $\mathsf{T} = 0$ reduction,
   and the BI-AWGN output-magnitude interval law
   $\Pr(T_d \le |\mu(x) + n| < T_{d+1}) = Q((T_d - 1)/\sigma) - Q((T_{d+1} - 1)/\sigma) +
   Q((T_d + 1)/\sigma) - Q((T_{d+1} + 1)/\sigma)$.

## Main declarations

- `Papers.arxiv_2607_13719.erasurePositions`, `Papers.arxiv_2607_13719.erasureCount`,
  `Papers.arxiv_2607_13719.nonErasedErrorPositions`, `Papers.arxiv_2607_13719.nonErasedDist`,
  `Papers.arxiv_2607_13719.nonErasedMatchPositions`,
  `Papers.arxiv_2607_13719.nonErasedMatchCount`,
  `Papers.arxiv_2607_13719.erasureCount_add_nonErasedDist_add_nonErasedMatchCount`,
  `Papers.arxiv_2607_13719.hammingDist_le_erasureCount_add_nonErasedDist_add_nonErasedDist`.
- `Papers.arxiv_2607_13719.bpskMod`, `Papers.arxiv_2607_13719.bpskModMatrix`,
  `Papers.arxiv_2607_13719.hardDecisionReal`, `Papers.arxiv_2607_13719.hardDecisionRealMatrix`,
  `Papers.arxiv_2607_13719.hardDecision`, `Papers.arxiv_2607_13719.hardDecisionMatrix`,
  `Papers.arxiv_2607_13719.hardDecisionMatrix_bpskModMatrix`,
  `Papers.arxiv_2607_13719.quantizeEaE`, `Papers.arxiv_2607_13719.awgnVariance`,
  `Papers.arxiv_2607_13719.eaeErrorProb`, `Papers.arxiv_2607_13719.eaeErasureProb`,
  `Papers.arxiv_2607_13719.eaeCorrectProb`, `Papers.arxiv_2607_13719.bscCrossoverProb`.
- `Papers.arxiv_2607_13719.awgnStdVar`,
  `Papers.arxiv_2607_13719.measureReal_Ioi_gaussianReal_zero_eq_gaussianQ`,
  `Papers.arxiv_2607_13719.measureReal_Iio_gaussianReal_zero_eq_gaussianQ`,
  `Papers.arxiv_2607_13719.measureReal_quantizeEaE_error_eq_eaeErrorProb`,
  `Papers.arxiv_2607_13719.measureReal_quantizeEaE_none_eq_eaeErasureProb`,
  `Papers.arxiv_2607_13719.measureReal_quantizeEaE_correct_eq_eaeCorrectProb`,
  `Papers.arxiv_2607_13719.measureReal_hardDecision_ne_eq_bscCrossoverProb`,
  `Papers.arxiv_2607_13719.measureReal_abs_bpskMod_add_mem_Ico`,
  `Papers.arxiv_2607_13719.measureReal_le_abs_bpskMod_add`.

## Source correspondence

- `content.tex`:
  - Section I (Notation, lines 35–38)
  - Section II-A (`\label{sec:preliminary}`, lines 41–57)
  - Section V-A1 (`\label{sec:DRSini}`, BI-AWGN magnitude interval law, lines 350–367)
  - Section VII-B (conditioned hard-decision error event, line 1029)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13719

open Finset MeasureTheory ProbabilityTheory Set TauCeti

/-! ### Section I: Ternary Words, Erasure Count $\mathrm{E}$, and Non-Erased Distance -/

section TernaryWords

variable {ι : Type*} [Fintype ι]

/-- The set of erased coordinates $\{i \in \iota : y'_i = \mathord{?}\}$ of a ternary word
`y' : ι → Option (ZMod 2)`, where `none` represents an erasure $\mathord{?}$. -/
def erasurePositions (y' : ι → Option (ZMod 2)) : Finset ι :=
  Finset.univ.filter fun i ↦ y' i = none

/-- Defining equation for `erasurePositions`. -/
theorem erasurePositions_def (y' : ι → Option (ZMod 2)) :
    erasurePositions y' = Finset.univ.filter fun i ↦ y' i = none := rfl

@[simp, grind =]
theorem mem_erasurePositions_iff {y' : ι → Option (ZMod 2)} {i : ι} :
    i ∈ erasurePositions y' ↔ y' i = none := by
  simp [erasurePositions_def]

/-- The erasure-count operator $\mathrm{E}(\bm{y}') = |\{i : y'_i = \mathord{?}\}|$ for a ternary
received word `y' : ι → Option (ZMod 2)`. -/
def erasureCount (y' : ι → Option (ZMod 2)) : ℕ :=
  (erasurePositions y').card

/-- Defining equation for `erasureCount`. -/
theorem erasureCount_def (y' : ι → Option (ZMod 2)) :
    erasureCount y' = (erasurePositions y').card := rfl

/-- The set of non-erased error positions $\{i \in \iota : c_i \neq y'_i,\, y'_i \neq \mathord{?}\}$
between a ternary word `y' : ι → Option (ZMod 2)` and a binary word `c : ι → ZMod 2`. -/
def nonErasedErrorPositions (y' : ι → Option (ZMod 2)) (c : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter fun i ↦ y' i ≠ none ∧ y' i ≠ some (c i)

/-- Defining equation for `nonErasedErrorPositions`. -/
theorem nonErasedErrorPositions_def (y' : ι → Option (ZMod 2)) (c : ι → ZMod 2) :
    nonErasedErrorPositions y' c =
      Finset.univ.filter fun i ↦ y' i ≠ none ∧ y' i ≠ some (c i) := rfl

@[simp, grind =]
theorem mem_nonErasedErrorPositions_iff {y' : ι → Option (ZMod 2)} {c : ι → ZMod 2} {i : ι} :
    i ∈ nonErasedErrorPositions y' c ↔ y' i ≠ none ∧ y' i ≠ some (c i) := by
  simp [nonErasedErrorPositions_def]

/-- Over $\mathbb{F}_2$, a ternary symbol $y'_i$ is non-erased and distinct from $c_i$ if and only
if $y'_i = \mathrm{some}(c_i + 1)$. -/
theorem mem_nonErasedErrorPositions_iff_eq_some_add_one
    {y' : ι → Option (ZMod 2)} {c : ι → ZMod 2} {i : ι} :
    i ∈ nonErasedErrorPositions y' c ↔ y' i = some (c i + 1) := by
  rw [mem_nonErasedErrorPositions_iff]
  rcases hy : y' i with _ | b
  · simp
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, true_and]
    clear hy
    generalize c i = a
    revert a b
    decide

/-- The non-erased Hamming distance
$\mathrm{d}_{\sim\mathrm{E}(\bm{y}')}(\bm{y}', \bm{c}) :=
|\{i \in \iota : c_i \neq y'_i,\, y'_i \neq \mathord{?}\}|$
between a ternary word `y'` and a binary word `c`. -/
def nonErasedDist (y' : ι → Option (ZMod 2)) (c : ι → ZMod 2) : ℕ :=
  (nonErasedErrorPositions y' c).card

/-- Defining equation for `nonErasedDist`. -/
theorem nonErasedDist_def (y' : ι → Option (ZMod 2)) (c : ι → ZMod 2) :
    nonErasedDist y' c = (nonErasedErrorPositions y' c).card := rfl

/-- The set of coordinates where a ternary word `y'` agrees with a binary word `c`. -/
def nonErasedMatchPositions (y' : ι → Option (ZMod 2)) (c : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter fun i ↦ y' i = some (c i)

/-- Defining equation for `nonErasedMatchPositions`. -/
theorem nonErasedMatchPositions_def (y' : ι → Option (ZMod 2)) (c : ι → ZMod 2) :
    nonErasedMatchPositions y' c = Finset.univ.filter fun i ↦ y' i = some (c i) := rfl

@[simp, grind =]
theorem mem_nonErasedMatchPositions_iff {y' : ι → Option (ZMod 2)} {c : ι → ZMod 2} {i : ι} :
    i ∈ nonErasedMatchPositions y' c ↔ y' i = some (c i) := by
  simp [nonErasedMatchPositions_def]

/-- The number of coordinates where a ternary word `y'` agrees with a binary word `c`. -/
def nonErasedMatchCount (y' : ι → Option (ZMod 2)) (c : ι → ZMod 2) : ℕ :=
  (nonErasedMatchPositions y' c).card

/-- Defining equation for `nonErasedMatchCount`. -/
theorem nonErasedMatchCount_def (y' : ι → Option (ZMod 2)) (c : ι → ZMod 2) :
    nonErasedMatchCount y' c = (nonErasedMatchPositions y' c).card := rfl

/-- The erased positions, non-erased error positions, and matching positions partition the
coordinate set $\iota$:
$\mathrm{E}(\bm{y}') + \mathrm{d}_{\sim\mathrm{E}(\bm{y}')}(\bm{y}', \bm{c}) +
|\{i : y'_i = c_i\}| = |\iota|$. -/
theorem erasureCount_add_nonErasedDist_add_nonErasedMatchCount
    (y' : ι → Option (ZMod 2)) (c : ι → ZMod 2) :
    erasureCount y' + nonErasedDist y' c + nonErasedMatchCount y' c = Fintype.card ι := by
  classical
  have hdisj₁ : Disjoint (erasurePositions y') (nonErasedErrorPositions y' c) :=
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      (mem_nonErasedErrorPositions_iff.mp hi₂).1 (mem_erasurePositions_iff.mp hi₁)
  have hdisj₂ :
      Disjoint (erasurePositions y' ∪ nonErasedErrorPositions y' c)
        (nonErasedMatchPositions y' c) := by
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have hm := mem_nonErasedMatchPositions_iff.mp hi₂
    rcases Finset.mem_union.mp hi₁ with hE | hErr
    · have := mem_erasurePositions_iff.mp hE
      simp [this] at hm
    · exact (mem_nonErasedErrorPositions_iff.mp hErr).2 hm
  have hunion :
      (erasurePositions y' ∪ nonErasedErrorPositions y' c) ∪ nonErasedMatchPositions y' c =
        Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_erasurePositions_iff, mem_nonErasedErrorPositions_iff,
      mem_nonErasedMatchPositions_iff, Finset.mem_univ, iff_true]
    by_cases hE : y' i = none
    · exact Or.inl (Or.inl hE)
    · by_cases hM : y' i = some (c i)
      · exact Or.inr hM
      · exact Or.inl (Or.inr ⟨hE, hM⟩)
  rw [erasureCount_def, nonErasedDist_def, nonErasedMatchCount_def,
    ← Finset.card_union_of_disjoint hdisj₁, ← Finset.card_union_of_disjoint hdisj₂, hunion,
    Finset.card_univ]

/-- The sum of the erasure count and non-erased Hamming distance never exceeds the block length. -/
theorem erasureCount_add_nonErasedDist_le_card
    (y' : ι → Option (ZMod 2)) (c : ι → ZMod 2) :
    erasureCount y' + nonErasedDist y' c ≤ Fintype.card ι := by
  have h := erasureCount_add_nonErasedDist_add_nonErasedMatchCount y' c
  omega

/-- The erasure count of any ternary word is at most the block length. -/
theorem erasureCount_le_card (y' : ι → Option (ZMod 2)) :
    erasureCount y' ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- The non-erased Hamming distance is at most the block length. -/
theorem nonErasedDist_le_card (y' : ι → Option (ZMod 2)) (c : ι → ZMod 2) :
    nonErasedDist y' c ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- On an erasure-free word `fun i ↦ some (y i)`, the erasure count is zero. -/
theorem erasureCount_some (y : ι → ZMod 2) :
    erasureCount (fun i ↦ some (y i)) = 0 := by
  simp [erasureCount_def, erasurePositions_def]

/-- On an erasure-free word `fun i ↦ some (y i)`, the non-erased Hamming distance agrees with
`hammingDist y c`. -/
theorem nonErasedDist_some (y c : ι → ZMod 2) :
    nonErasedDist (fun i ↦ some (y i)) c = hammingDist y c := by
  simp [nonErasedDist_def, nonErasedErrorPositions_def, hammingDist]

/-- **Non-erased triangle inequality**: for any ternary received word `y'` and binary words
`c₁, c₂`, the Hamming distance $\mathrm{d}(\bm{c}_1, \bm{c}_2)$ is bounded above by
$\mathrm{E}(\bm{y}') + \mathrm{d}_{\sim\mathrm{E}(\bm{y}')}(\bm{y}', \bm{c}_1) +
\mathrm{d}_{\sim\mathrm{E}(\bm{y}')}(\bm{y}', \bm{c}_2)$. -/
theorem hammingDist_le_erasureCount_add_nonErasedDist_add_nonErasedDist
    (y' : ι → Option (ZMod 2)) (c₁ c₂ : ι → ZMod 2) :
    hammingDist c₁ c₂ ≤ erasureCount y' + nonErasedDist y' c₁ + nonErasedDist y' c₂ := by
  classical
  have hsub :
      (Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i) ⊆
        (erasurePositions y' ∪ nonErasedErrorPositions y' c₁) ∪
          nonErasedErrorPositions y' c₂ := by
    intro i hi
    have hne : c₁ i ≠ c₂ i := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_union, mem_erasurePositions_iff, mem_nonErasedErrorPositions_iff]
    by_cases hE : y' i = none
    · exact Or.inl (Or.inl hE)
    · by_cases h1 : y' i = some (c₁ i)
      · refine Or.inr ⟨hE, ?_⟩
        rw [h1, ne_eq, Option.some.injEq]
        exact hne
      · exact Or.inl (Or.inr ⟨hE, h1⟩)
  calc
    hammingDist c₁ c₂ = (Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i).card := rfl
    _ ≤ ((erasurePositions y' ∪ nonErasedErrorPositions y' c₁) ∪
          nonErasedErrorPositions y' c₂).card := Finset.card_le_card hsub
    _ ≤ (erasurePositions y' ∪ nonErasedErrorPositions y' c₁).card +
          (nonErasedErrorPositions y' c₂).card := Finset.card_union_le _ _
    _ ≤ (erasurePositions y').card + (nonErasedErrorPositions y' c₁).card +
          (nonErasedErrorPositions y' c₂).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = erasureCount y' + nonErasedDist y' c₁ + nonErasedDist y' c₂ := rfl

end TernaryWords

/-! ### Section I & Section II-A: Modulation, Hard Decisions, Matrices, and EaE Parameters

This section formalizes $\mu(x) = 1 - 2x$, $\psi(x) = (1 - \mathrm{sign}(x))/2$, their element-wise
matrix extensions (`content.tex` line 37), and the quantized BI-AWGN / EaE / BSC channel parameters
(`\label{sec:preliminary}`, Eq. (1) `\label{eq:EaEprob}`, lines 41–57). -/

section ChannelModels

/-- The BPSK modulation map $\mu(x) = 1 - 2x$ mapping $0 \mapsto 1$ and $1 \mapsto -1$. -/
def bpskMod (x : ZMod 2) : ℝ :=
  1 - 2 * (x.val : ℝ)

/-- Defining equation for `bpskMod`. -/
theorem bpskMod_def (x : ZMod 2) : bpskMod x = 1 - 2 * (x.val : ℝ) := rfl

@[simp, grind =]
theorem bpskMod_zero : bpskMod 0 = 1 := by
  simp [bpskMod_def]

@[simp, grind =]
theorem bpskMod_one : bpskMod 1 = -1 := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [bpskMod_def, h1]
  norm_num

private lemma eq_zero_or_eq_one_zmod2 (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- Flipping a bit in $\mathbb{F}_2$ negates its BPSK symbol: $\mu(x + 1) = -\mu(x)$. -/
theorem bpskMod_add_one (x : ZMod 2) : bpskMod (x + 1) = -bpskMod x := by
  rcases eq_zero_or_eq_one_zmod2 x with rfl | rfl
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11]

/-- Every BPSK-modulated symbol lies on $\{+1, -1\}$, so $\mu(x)^2 = 1$. -/
@[simp]
theorem bpskMod_sq (x : ZMod 2) : (bpskMod x) ^ 2 = 1 := by
  rcases eq_zero_or_eq_one_zmod2 x with rfl | rfl <;> simp

/-- Every BPSK-modulated symbol has unit magnitude $|\mu(x)| = 1$. -/
@[simp]
theorem abs_bpskMod (x : ZMod 2) : |bpskMod x| = 1 := by
  rcases eq_zero_or_eq_one_zmod2 x with rfl | rfl <;> simp

/-- Real sign function $\mathrm{sign}(x) \in \{-1, 0, 1\}$ on $\mathbb{R}$. -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Defining equation for `realSign`. -/
theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

@[simp]
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign_def, hx]

@[simp]
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  have hnot : ¬ 0 < x := not_lt.mpr hx.le
  simp [realSign_def, hnot, hx]

@[simp]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign_def]

/-- The real hard-decision map $\psi(x) = (1 - \mathrm{sign}(x)) / 2$. -/
noncomputable def hardDecisionReal (x : ℝ) : ℝ :=
  (1 - realSign x) / 2

/-- Defining equation for `hardDecisionReal`. -/
theorem hardDecisionReal_def (x : ℝ) : hardDecisionReal x = (1 - realSign x) / 2 := rfl

/-- For $x > 0$, $\psi(x) = 0$. -/
@[simp]
theorem hardDecisionReal_of_pos {x : ℝ} (hx : 0 < x) : hardDecisionReal x = 0 := by
  rw [hardDecisionReal_def, realSign_of_pos hx, sub_self, zero_div]

/-- For $x < 0$, $\psi(x) = 1$. -/
@[simp]
theorem hardDecisionReal_of_neg {x : ℝ} (hx : x < 0) : hardDecisionReal x = 1 := by
  rw [hardDecisionReal_def, realSign_of_neg hx]
  ring

/-- At $x = 0$, $\psi(0) = 1/2$. -/
@[simp]
theorem hardDecisionReal_zero : hardDecisionReal 0 = 1 / 2 := by
  rw [hardDecisionReal_def, realSign_zero, sub_zero]

/-- The binary hard-decision map $\psi : \mathbb{R} \to \mathbb{F}_2$ returning `0` on
$[0, \infty)$ and `1` on $(-\infty, 0)$. -/
noncomputable def hardDecision (x : ℝ) : ZMod 2 :=
  if 0 ≤ x then 0 else 1

/-- Defining equation for `hardDecision`. -/
theorem hardDecision_def (x : ℝ) : hardDecision x = if 0 ≤ x then 0 else 1 := rfl

theorem hardDecision_of_nonneg {x : ℝ} (hx : 0 ≤ x) : hardDecision x = 0 := by
  simp [hardDecision_def, hx]

theorem hardDecision_of_pos {x : ℝ} (hx : 0 < x) : hardDecision x = 0 :=
  hardDecision_of_nonneg hx.le

theorem hardDecision_of_neg {x : ℝ} (hx : x < 0) : hardDecision x = 1 := by
  simp [hardDecision_def, not_le.mpr hx]

/-- Noiseless BPSK modulation followed by binary hard decision recovers the transmitted bit. -/
@[simp]
theorem hardDecision_bpskMod (x : ZMod 2) : hardDecision (bpskMod x) = x := by
  rcases eq_zero_or_eq_one_zmod2 x with rfl | rfl <;> simp [hardDecision_def]

/-- Noiseless BPSK modulation followed by the real hard-decision map $\psi$ recovers the
$\{0, 1\}$-lift of the transmitted bit. -/
@[simp]
theorem hardDecisionReal_bpskMod (x : ZMod 2) : hardDecisionReal (bpskMod x) = (x.val : ℝ) := by
  rcases eq_zero_or_eq_one_zmod2 x with rfl | rfl
  · simp
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    rw [bpskMod_one, h1, Nat.cast_one]
    exact hardDecisionReal_of_neg (by norm_num)

/-- For any nonzero real channel output $y \neq 0$, the real hard-decision formula
$\psi(y) = (1 - \mathrm{sign}(y))/2$ coincides with the $\{0, 1\}$-lift of `hardDecision y`. -/
theorem hardDecisionReal_eq_val_hardDecision {y : ℝ} (hy : y ≠ 0) :
    hardDecisionReal y = ((hardDecision y).val : ℝ) := by
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · rw [hardDecisionReal_of_neg hneg, hardDecision_of_neg hneg]
    have h1 : (1 : ZMod 2).val = 1 := rfl
    simp [h1]
  · exact absurd rfl hy
  · rw [hardDecisionReal_of_pos hpos, hardDecision_of_pos hpos]
    simp

/-- Element-wise BPSK modulation $\mu(\bm{X})$ of a binary matrix `X : Matrix m n (ZMod 2)`. -/
def bpskModMatrix {m n : Type*} (X : Matrix m n (ZMod 2)) : Matrix m n ℝ :=
  X.map bpskMod

/-- Defining equation for `bpskModMatrix`. -/
theorem bpskModMatrix_def {m n : Type*} (X : Matrix m n (ZMod 2)) :
    bpskModMatrix X = X.map bpskMod := rfl

@[simp, grind =]
theorem bpskModMatrix_apply {m n : Type*} (X : Matrix m n (ZMod 2)) (i : m) (j : n) :
    bpskModMatrix X i j = bpskMod (X i j) := rfl

/-- Element-wise real hard-decision map $\psi(\bm{Y})$ on a real matrix `Y : Matrix m n ℝ`. -/
noncomputable def hardDecisionRealMatrix {m n : Type*} (Y : Matrix m n ℝ) : Matrix m n ℝ :=
  Y.map hardDecisionReal

/-- Defining equation for `hardDecisionRealMatrix`. -/
theorem hardDecisionRealMatrix_def {m n : Type*} (Y : Matrix m n ℝ) :
    hardDecisionRealMatrix Y = Y.map hardDecisionReal := rfl

@[simp, grind =]
theorem hardDecisionRealMatrix_apply {m n : Type*} (Y : Matrix m n ℝ) (i : m) (j : n) :
    hardDecisionRealMatrix Y i j = hardDecisionReal (Y i j) := rfl

/-- Element-wise binary hard-decision map $\psi(\bm{Y}) \in \mathbb{F}_2^{m \times n}$ on a real
matrix `Y : Matrix m n ℝ`. -/
noncomputable def hardDecisionMatrix {m n : Type*} (Y : Matrix m n ℝ) : Matrix m n (ZMod 2) :=
  Y.map hardDecision

/-- Defining equation for `hardDecisionMatrix`. -/
theorem hardDecisionMatrix_def {m n : Type*} (Y : Matrix m n ℝ) :
    hardDecisionMatrix Y = Y.map hardDecision := rfl

@[simp, grind =]
theorem hardDecisionMatrix_apply {m n : Type*} (Y : Matrix m n ℝ) (i : m) (j : n) :
    hardDecisionMatrix Y i j = hardDecision (Y i j) := rfl

/-- Element-wise binary hard decision inverts element-wise BPSK modulation on any binary matrix. -/
@[simp]
theorem hardDecisionMatrix_bpskModMatrix {m n : Type*} (X : Matrix m n (ZMod 2)) :
    hardDecisionMatrix (bpskModMatrix X) = X := by
  ext i j
  simp

/-- Element-wise real hard decision applied to `bpskModMatrix X` recovers the $\{0, 1\}$-lift of
each entry of `X`. -/
@[simp]
theorem hardDecisionRealMatrix_bpskModMatrix {m n : Type*} (X : Matrix m n (ZMod 2)) :
    hardDecisionRealMatrix (bpskModMatrix X) = X.map (fun b ↦ (b.val : ℝ)) := by
  ext i j
  simp

/-- Ternary BI-AWGN channel quantizer with erasure threshold $\mathsf{T} \ge 0$: declares erasure
`none` ($\mathord{?}$) when $|\tilde{y}| \le \mathsf{T}$ (i.e. $\tilde{y} \in [-\mathsf{T},
\mathsf{T}]$), `some 0` when $\tilde{y} > \mathsf{T}$, and `some 1` when
$\tilde{y} < -\mathsf{T}$. -/
noncomputable def quantizeEaE (T y : ℝ) : Option (ZMod 2) :=
  if |y| ≤ T then none else if T < y then some 0 else some 1

/-- Defining equation for `quantizeEaE`. -/
theorem quantizeEaE_def (T y : ℝ) :
    quantizeEaE T y = if |y| ≤ T then none else if T < y then some 0 else some 1 := rfl

@[simp, grind =]
theorem quantizeEaE_eq_none_iff {T y : ℝ} : quantizeEaE T y = none ↔ |y| ≤ T := by
  rw [quantizeEaE_def]
  split_ifs with h1 h2 <;> simp [h1]

theorem quantizeEaE_eq_some_zero_iff {T y : ℝ} :
    quantizeEaE T y = some 0 ↔ T < y := by
  rw [quantizeEaE_def]
  constructor
  · intro h
    split_ifs at h with h1 h2
    · exact h2
    · exfalso; revert h; decide
  · intro hy
    have habs : ¬ |y| ≤ T := not_le.mpr (hy.trans_le (le_abs_self y))
    simp [habs, hy]

theorem quantizeEaE_eq_some_one_iff {T y : ℝ} (hT : 0 ≤ T) :
    quantizeEaE T y = some 1 ↔ y < -T := by
  rw [quantizeEaE_def]
  constructor
  · intro h
    split_ifs at h with h1 h2
    · exfalso; revert h; decide
    · have hlt : T < |y| := not_le.mp h1
      rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · intro hy
    have habs : ¬ |y| ≤ T := by
      rw [not_le]
      rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hnot : ¬ T < y := by linarith
    simp [habs, hnot]

/-- Outside the erasure interval $[-\mathsf{T}, \mathsf{T}]$ (for $\mathsf{T} \ge 0$),
`quantizeEaE T y` coincides with `some (hardDecision y)`. -/
theorem quantizeEaE_of_gt_abs {T y : ℝ} (hT : 0 ≤ T) (hy : T < |y|) :
    quantizeEaE T y = some (hardDecision y) := by
  have hnot : ¬ |y| ≤ T := not_le.mpr hy
  rw [quantizeEaE_def]
  simp only [hnot, ↓reduceIte]
  by_cases hpos : T < y
  · simp only [hpos, ↓reduceIte]
    rw [hardDecision_of_pos (by linarith)]
  · simp only [hpos, ↓reduceIte]
    have hneg : y < 0 := by
      rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    rw [hardDecision_of_neg hneg]

/-- The BI-AWGN noise variance $\sigma^2 = (2 R \cdot E_b / N_0)^{-1}$ for a code of rate $R$ and
signal-to-noise ratio $E_b / N_0$. -/
noncomputable def awgnVariance (R ebN0 : ℝ) : ℝ :=
  (2 * R * ebN0)⁻¹

/-- Defining equation for `awgnVariance`. -/
theorem awgnVariance_def (R ebN0 : ℝ) : awgnVariance R ebN0 = (2 * R * ebN0)⁻¹ := rfl

theorem awgnVariance_pos {R ebN0 : ℝ} (hR : 0 < R) (hSNR : 0 < ebN0) :
    0 < awgnVariance R ebN0 := by
  rw [awgnVariance_def]
  positivity

/-- The Error-and-Erasure (EaE) channel crossover error probability
$\delta_{\mathrm{c}}(\mathsf{T}, \sigma) = Q\bigl(\frac{\mathsf{T} + 1}{\sigma}\bigr)$ obtained by
quantizing the BI-AWGN channel with erasure threshold $\mathsf{T}$. -/
noncomputable def eaeErrorProb (T σ : ℝ) : ℝ :=
  gaussianQ ((T + 1) / σ)

/-- Defining equation for `eaeErrorProb`. -/
theorem eaeErrorProb_def (T σ : ℝ) :
    eaeErrorProb T σ = gaussianQ ((T + 1) / σ) := rfl

/-- The Error-and-Erasure (EaE) channel erasure probability
$\epsilon_{\mathrm{c}}(\mathsf{T}, \sigma) =
1 - Q\bigl(\frac{\mathsf{T} - 1}{\sigma}\bigr) - \delta_{\mathrm{c}}(\mathsf{T}, \sigma)$
obtained by quantizing the BI-AWGN channel with erasure threshold $\mathsf{T}$. -/
noncomputable def eaeErasureProb (T σ : ℝ) : ℝ :=
  1 - gaussianQ ((T - 1) / σ) - eaeErrorProb T σ

/-- Defining equation for `eaeErasureProb`. -/
theorem eaeErasureProb_def (T σ : ℝ) :
    eaeErasureProb T σ = 1 - gaussianQ ((T - 1) / σ) - eaeErrorProb T σ := rfl

/-- The Error-and-Erasure (EaE) channel correct reception probability
$1 - \delta_{\mathrm{c}} - \epsilon_{\mathrm{c}}$. -/
noncomputable def eaeCorrectProb (T σ : ℝ) : ℝ :=
  1 - eaeErrorProb T σ - eaeErasureProb T σ

/-- Defining equation for `eaeCorrectProb`. -/
theorem eaeCorrectProb_def (T σ : ℝ) :
    eaeCorrectProb T σ = 1 - eaeErrorProb T σ - eaeErasureProb T σ := rfl

/-- The Binary Symmetric Channel (BSC) crossover probability $\delta(\sigma) = Q(1 / \sigma)$. -/
noncomputable def bscCrossoverProb (σ : ℝ) : ℝ :=
  gaussianQ (1 / σ)

/-- Defining equation for `bscCrossoverProb`. -/
theorem bscCrossoverProb_def (σ : ℝ) : bscCrossoverProb σ = gaussianQ (1 / σ) := rfl

/-- For $\sigma > 0$, the BSC crossover probability $\delta(\sigma) = Q(1/\sigma)$ lies strictly
between $0$ and $1/2$. -/
theorem bscCrossoverProb_pos (σ : ℝ) : 0 < bscCrossoverProb σ :=
  gaussianQ_pos _

theorem bscCrossoverProb_lt_half {σ : ℝ} (hσ : 0 < σ) : bscCrossoverProb σ < 1 / 2 := by
  rw [bscCrossoverProb_def, ← gaussianQ_zero]
  exact strictAnti_gaussianQ (div_pos one_pos hσ)

/-- The EaE channel correct reception probability simplifies to
$Q\bigl(\frac{\mathsf{T} - 1}{\sigma}\bigr)$. -/
theorem eaeCorrectProb_eq_gaussianQ (T σ : ℝ) :
    eaeCorrectProb T σ = gaussianQ ((T - 1) / σ) := by
  rw [eaeCorrectProb_def, eaeErasureProb_def]
  ring

/-- The three EaE channel transition probabilities sum to $1$:
$\delta_{\mathrm{c}} + \epsilon_{\mathrm{c}} + (1 - \delta_{\mathrm{c}} - \epsilon_{\mathrm{c}})
= 1$. -/
@[simp]
theorem eaeErrorProb_add_eaeErasureProb_add_eaeCorrectProb (T σ : ℝ) :
    eaeErrorProb T σ + eaeErasureProb T σ + eaeCorrectProb T σ = 1 := by
  rw [eaeCorrectProb_def]
  ring

/-- By Gaussian reflection $1 - Q((\mathsf{T}-1)/\sigma) = Q((1-\mathsf{T})/\sigma)$, the erasure
probability equals $Q((1-\mathsf{T})/\sigma) - Q((\mathsf{T}+1)/\sigma)$. -/
theorem eaeErasureProb_eq_gaussianQ_sub_gaussianQ (T σ : ℝ) :
    eaeErasureProb T σ = gaussianQ ((1 - T) / σ) - gaussianQ ((T + 1) / σ) := by
  have hneg : (1 - T) / σ = -((T - 1) / σ) := by ring
  rw [eaeErasureProb_def, eaeErrorProb_def, hneg, gaussianQ_neg]

/-- The EaE crossover error probability $\delta_{\mathrm{c}}(\mathsf{T}, \sigma)$ is strictly
positive for all $\mathsf{T}, \sigma \in \mathbb{R}$. -/
theorem eaeErrorProb_pos (T σ : ℝ) : 0 < eaeErrorProb T σ :=
  gaussianQ_pos _

theorem eaeErrorProb_nonneg (T σ : ℝ) : 0 ≤ eaeErrorProb T σ :=
  (eaeErrorProb_pos T σ).le

theorem eaeErrorProb_lt_one (T σ : ℝ) : eaeErrorProb T σ < 1 :=
  gaussianQ_lt_one _

/-- The EaE correct reception probability is strictly positive for all
$\mathsf{T}, \sigma \in \mathbb{R}$. -/
theorem eaeCorrectProb_pos (T σ : ℝ) : 0 < eaeCorrectProb T σ := by
  rw [eaeCorrectProb_eq_gaussianQ]
  exact gaussianQ_pos _

theorem eaeCorrectProb_nonneg (T σ : ℝ) : 0 ≤ eaeCorrectProb T σ :=
  (eaeCorrectProb_pos T σ).le

theorem eaeCorrectProb_lt_one (T σ : ℝ) : eaeCorrectProb T σ < 1 := by
  rw [eaeCorrectProb_eq_gaussianQ]
  exact gaussianQ_lt_one _

/-- For $\mathsf{T} \ge 0$ and $\sigma > 0$, the EaE erasure probability
$\epsilon_{\mathrm{c}}(\mathsf{T}, \sigma)$ is nonnegative. -/
theorem eaeErasureProb_nonneg {T σ : ℝ} (hT : 0 ≤ T) (hσ : 0 < σ) :
    0 ≤ eaeErasureProb T σ := by
  rw [eaeErasureProb_eq_gaussianQ_sub_gaussianQ, sub_nonneg]
  apply antitone_gaussianQ
  exact div_le_div_of_nonneg_right (by linarith) hσ.le

/-- For $\mathsf{T} > 0$ and $\sigma > 0$, the EaE erasure probability
$\epsilon_{\mathrm{c}}(\mathsf{T}, \sigma)$ is strictly positive. -/
theorem eaeErasureProb_pos {T σ : ℝ} (hT : 0 < T) (hσ : 0 < σ) :
    0 < eaeErasureProb T σ := by
  rw [eaeErasureProb_eq_gaussianQ_sub_gaussianQ, sub_pos]
  apply strictAnti_gaussianQ
  exact div_lt_div_of_pos_right (by linarith) hσ

theorem eaeErasureProb_lt_one (T σ : ℝ) : eaeErasureProb T σ < 1 := by
  have hsum := eaeErrorProb_add_eaeErasureProb_add_eaeCorrectProb T σ
  have herr := eaeErrorProb_pos T σ
  have hcor := eaeCorrectProb_pos T σ
  linarith

/-- At erasure threshold $\mathsf{T} = 0$, the EaE crossover error probability reduces to the BSC
crossover probability $\delta = Q(1 / \sigma)$. -/
@[simp, grind =]
theorem eaeErrorProb_zero (σ : ℝ) : eaeErrorProb 0 σ = bscCrossoverProb σ := by
  simp [eaeErrorProb_def, bscCrossoverProb_def]

/-- At erasure threshold $\mathsf{T} = 0$, the EaE erasure probability vanishes:
$\epsilon_{\mathrm{c}}(0, \sigma) = 0$. -/
@[simp, grind =]
theorem eaeErasureProb_zero (σ : ℝ) : eaeErasureProb 0 σ = 0 := by
  rw [eaeErasureProb_eq_gaussianQ_sub_gaussianQ]
  ring_nf

/-- At erasure threshold $\mathsf{T} = 0$, the EaE correct reception probability is
$1 - \delta(\sigma)$. -/
@[simp, grind =]
theorem eaeCorrectProb_zero (σ : ℝ) : eaeCorrectProb 0 σ = 1 - bscCrossoverProb σ := by
  rw [eaeCorrectProb_def, eaeErrorProb_zero, eaeErasureProb_zero, sub_zero]

/-- For fixed noise standard deviation $\sigma > 0$, the EaE error probability
$\delta_{\mathrm{c}}(\mathsf{T}, \sigma) = Q((\mathsf{T}+1)/\sigma)$ is strictly decreasing in the
erasure threshold $\mathsf{T}$. -/
theorem strictAnti_eaeErrorProb {σ : ℝ} (hσ : 0 < σ) :
    StrictAnti fun T ↦ eaeErrorProb T σ := by
  intro T₁ T₂ hlt
  dsimp only
  rw [eaeErrorProb_def, eaeErrorProb_def]
  exact strictAnti_gaussianQ (div_lt_div_of_pos_right (by linarith) hσ)

/-- For fixed noise standard deviation $\sigma > 0$, the EaE erasure probability
$\epsilon_{\mathrm{c}}(\mathsf{T}, \sigma)$ is strictly increasing in the erasure threshold
$\mathsf{T}$ on $\mathbb{R}$. -/
theorem strictMono_eaeErasureProb {σ : ℝ} (hσ : 0 < σ) :
    StrictMono fun T ↦ eaeErasureProb T σ := by
  intro T₁ T₂ hlt
  dsimp only
  rw [eaeErasureProb_eq_gaussianQ_sub_gaussianQ, eaeErasureProb_eq_gaussianQ_sub_gaussianQ]
  have h1 : gaussianQ ((1 - T₁) / σ) < gaussianQ ((1 - T₂) / σ) :=
    strictAnti_gaussianQ (div_lt_div_of_pos_right (by linarith) hσ)
  have h2 : gaussianQ ((T₂ + 1) / σ) < gaussianQ ((T₁ + 1) / σ) :=
    strictAnti_gaussianQ (div_lt_div_of_pos_right (by linarith) hσ)
  linarith

/-- Restriction of `strictMono_eaeErasureProb` to nonnegative erasure thresholds
$\mathsf{T} \ge 0$. -/
theorem strictMonoOn_eaeErasureProb {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (fun T ↦ eaeErasureProb T σ) (Set.Ici 0) :=
  (strictMono_eaeErasureProb hσ).strictMonoOn _

end ChannelModels

/-! ### Section II-A & Section V-A1: Gaussian Measure-Theoretic Derivations on `gaussianReal`

This section derives the EaE transition probabilities (`\label{eq:EaEprob}`, lines 52–56), the BSC
hard-decision crossover law (lines 56 and 1029), and the BI-AWGN output-magnitude interval law
(`\label{sec:DRSini}`, lines 350–367) directly on `ProbabilityTheory.gaussianReal 0 (awgnStdVar σ)`.
-/

section GaussianChannelLaws

/-- Nonnegative noise variance parameter $\sigma^2 \in \mathbb{R}_{\ge 0}$ associated with noise
standard deviation $\sigma \in \mathbb{R}$ for `ProbabilityTheory.gaussianReal 0 (awgnStdVar σ)`. -/
def awgnStdVar (σ : ℝ) : NNReal :=
  ⟨σ ^ 2, sq_nonneg σ⟩

/-- Defining equation for `awgnStdVar`. -/
theorem awgnStdVar_def (σ : ℝ) : awgnStdVar σ = ⟨σ ^ 2, sq_nonneg σ⟩ := rfl

@[simp, grind =]
theorem coe_awgnStdVar (σ : ℝ) : ((awgnStdVar σ : NNReal) : ℝ) = σ ^ 2 := rfl

theorem awgnStdVar_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : awgnStdVar σ ≠ 0 := by
  intro h
  apply pow_ne_zero 2 hσ
  simpa [coe_awgnStdVar] using congrArg NNReal.toReal h

theorem sqrt_coe_awgnStdVar {σ : ℝ} (hσ : 0 ≤ σ) :
    Real.sqrt (awgnStdVar σ : ℝ) = σ := by
  rw [coe_awgnStdVar, Real.sqrt_sq hσ]

/-- When $\sigma = \sqrt{(2 R \cdot E_b / N_0)^{-1}}$ with $R \ge 0$ and $E_b / N_0 \ge 0$, the
variance parameter `awgnStdVar σ` coerces to `awgnVariance R ebN0`. -/
theorem coe_awgnStdVar_sqrt_awgnVariance {R ebN0 : ℝ} (hR : 0 ≤ R) (hSNR : 0 ≤ ebN0) :
    ((awgnStdVar (Real.sqrt (awgnVariance R ebN0)) : NNReal) : ℝ) = awgnVariance R ebN0 := by
  rw [coe_awgnStdVar, Real.sq_sqrt (by rw [awgnVariance_def]; positivity)]

/-- For centered Gaussian noise $N \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$, the strict
upper tail probability $\Pr(N > a)$ equals $Q(a / \sigma)$. -/
theorem measureReal_Ioi_gaussianReal_zero_eq_gaussianQ {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (gaussianReal 0 (awgnStdVar σ)).real (Set.Ioi a) = gaussianQ (a / σ) := by
  have hv : awgnStdVar σ ≠ 0 := awgnStdVar_ne_zero hσ.ne'
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv a,
    sqrt_coe_awgnStdVar hσ.le, zero_sub, neg_div, ← gaussianQ_eq_cdf_neg]

/-- For centered Gaussian noise $N \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$, singletons have
zero measure so the closed upper tail $\Pr(N \ge a)$ also equals $Q(a / \sigma)$. -/
theorem measureReal_Ici_gaussianReal_zero_eq_gaussianQ {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (gaussianReal 0 (awgnStdVar σ)).real (Set.Ici a) = gaussianQ (a / σ) := by
  have hv : awgnStdVar σ ≠ 0 := awgnStdVar_ne_zero hσ.ne'
  have : NullSingletonClass (gaussianReal 0 (awgnStdVar σ)) := nullSingletonClass_gaussianReal hv
  have hunion : Set.Ici a = {a} ∪ Set.Ioi a := by
    ext x
    simp [le_iff_eq_or_lt]
  have hdisj : Disjoint ({a} : Set ℝ) (Set.Ioi a) :=
    Set.disjoint_singleton_left.mpr (lt_irrefl a)
  rw [hunion, measureReal_union hdisj measurableSet_Ioi,
    measureReal_Ioi_gaussianReal_zero_eq_gaussianQ hσ a]
  simp [Measure.real]

/-- For centered Gaussian noise $N \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$, the strict
lower tail probability $\Pr(N < a)$ equals $Q(-a / \sigma)$. -/
theorem measureReal_Iio_gaussianReal_zero_eq_gaussianQ {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (gaussianReal 0 (awgnStdVar σ)).real (Set.Iio a) = gaussianQ (-a / σ) := by
  have hcompl : (Set.Ici a)ᶜ = Set.Iio a := Set.compl_Ici
  rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Ici,
    measureReal_Ici_gaussianReal_zero_eq_gaussianQ hσ a, neg_div, gaussianQ_neg]

/-- For centered Gaussian noise $N \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$, the closed
lower tail probability $\Pr(N \le a)$ equals $Q(-a / \sigma)$. -/
theorem measureReal_Iic_gaussianReal_zero_eq_gaussianQ {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (gaussianReal 0 (awgnStdVar σ)).real (Set.Iic a) = gaussianQ (-a / σ) := by
  have hcompl : (Set.Ioi a)ᶜ = Set.Iic a := Set.compl_Ioi
  rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Ioi,
    measureReal_Ioi_gaussianReal_zero_eq_gaussianQ hσ a, neg_div, gaussianQ_neg]

/-- For centered Gaussian noise $N \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$ and finite
bounds $l \le r$, any set $s$ with $(l, r) \subseteq s \subseteq [l, r]$ has Gaussian probability
$Q(l / \sigma) - Q(r / \sigma)$. -/
theorem measureReal_interval_gaussianReal_zero_eq_gaussianQ_sub
    {σ l r : ℝ} {s : Set ℝ} (hσ : 0 < σ) (hlr : l ≤ r)
    (hs₁ : Set.Ioo l r ⊆ s) (hs₂ : s ⊆ Set.Icc l r) :
    (gaussianReal 0 (awgnStdVar σ)).real s = gaussianQ (l / σ) - gaussianQ (r / σ) := by
  have hv : awgnStdVar σ ≠ 0 := awgnStdVar_ne_zero hσ.ne'
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv hlr hs₁ hs₂,
    sqrt_coe_awgnStdVar hσ.le, sub_zero, sub_zero]
  have hr := gaussianQ_eq_one_sub_cdf (r / σ)
  have hl := gaussianQ_eq_one_sub_cdf (l / σ)
  linarith

theorem measureReal_Icc_gaussianReal_zero_eq_gaussianQ_sub
    {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    (gaussianReal 0 (awgnStdVar σ)).real (Set.Icc a b) =
      gaussianQ (a / σ) - gaussianQ (b / σ) :=
  measureReal_interval_gaussianReal_zero_eq_gaussianQ_sub hσ hab Set.Ioo_subset_Icc_self Subset.rfl

theorem measureReal_Ico_gaussianReal_zero_eq_gaussianQ_sub
    {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    (gaussianReal 0 (awgnStdVar σ)).real (Set.Ico a b) =
      gaussianQ (a / σ) - gaussianQ (b / σ) :=
  measureReal_interval_gaussianReal_zero_eq_gaussianQ_sub hσ hab
    Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self

theorem measureReal_Ioo_gaussianReal_zero_eq_gaussianQ_sub
    {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    (gaussianReal 0 (awgnStdVar σ)).real (Set.Ioo a b) =
      gaussianQ (a / σ) - gaussianQ (b / σ) :=
  measureReal_interval_gaussianReal_zero_eq_gaussianQ_sub hσ hab Subset.rfl Set.Ioo_subset_Icc_self

/-- **Quantized BI-AWGN crossover error probability**: for any transmitted bit $x \in \mathbb{F}_2$,
erasure threshold $\mathsf{T} \ge 0$, and noise standard deviation $\sigma > 0$, the Gaussian event
that `quantizeEaE T (bpskMod x + n)` outputs the flipped bit `some (x + 1)` has probability
`eaeErrorProb T σ` $= Q((\mathsf{T} + 1) / \sigma)$. -/
theorem measureReal_quantizeEaE_error_eq_eaeErrorProb
    {T σ : ℝ} (x : ZMod 2) (hT : 0 ≤ T) (hσ : 0 < σ) :
    (gaussianReal 0 (awgnStdVar σ)).real
      {n : ℝ | quantizeEaE T (bpskMod x + n) = some (x + 1)} =
      eaeErrorProb T σ := by
  rcases eq_zero_or_eq_one_zmod2 x with rfl | rfl
  · have hset :
        {n : ℝ | quantizeEaE T (bpskMod 0 + n) = some ((0 : ZMod 2) + 1)} =
          Set.Iio (-(T + 1)) := by
      ext n
      rw [zero_add, bpskMod_zero, Set.mem_ofPred_eq, quantizeEaE_eq_some_one_iff hT, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hset, measureReal_Iio_gaussianReal_zero_eq_gaussianQ hσ, neg_neg, eaeErrorProb_def]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hset :
        {n : ℝ | quantizeEaE T (bpskMod 1 + n) = some ((1 : ZMod 2) + 1)} =
          Set.Ioi (T + 1) := by
      ext n
      rw [h11, bpskMod_one, Set.mem_ofPred_eq, quantizeEaE_eq_some_zero_iff, Set.mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [hset, measureReal_Ioi_gaussianReal_zero_eq_gaussianQ hσ, eaeErrorProb_def]

/-- **Quantized BI-AWGN erasure probability**: for any transmitted bit $x \in \mathbb{F}_2$,
erasure threshold $\mathsf{T} \ge 0$, and noise standard deviation $\sigma > 0$, the Gaussian event
that `quantizeEaE T (bpskMod x + n)` outputs `none` ($\mathord{?}$) has probability
`eaeErasureProb T σ` $= 1 - Q((\mathsf{T} - 1) / \sigma) - \delta_{\mathrm{c}}$. -/
theorem measureReal_quantizeEaE_none_eq_eaeErasureProb
    {T σ : ℝ} (x : ZMod 2) (hT : 0 ≤ T) (hσ : 0 < σ) :
    (gaussianReal 0 (awgnStdVar σ)).real
      {n : ℝ | quantizeEaE T (bpskMod x + n) = none} =
      eaeErasureProb T σ := by
  rcases eq_zero_or_eq_one_zmod2 x with rfl | rfl
  · have hset :
        {n : ℝ | quantizeEaE T (bpskMod 0 + n) = none} =
          Set.Icc (-(T + 1)) (T - 1) := by
      ext n
      rw [bpskMod_zero, Set.mem_ofPred_eq, quantizeEaE_eq_none_iff, abs_le, Set.mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hset, measureReal_Icc_gaussianReal_zero_eq_gaussianQ_sub hσ (by linarith),
      neg_div, gaussianQ_neg, eaeErasureProb_def, eaeErrorProb_def]
    ring
  · have hset :
        {n : ℝ | quantizeEaE T (bpskMod 1 + n) = none} =
          Set.Icc (1 - T) (T + 1) := by
      ext n
      rw [bpskMod_one, Set.mem_ofPred_eq, quantizeEaE_eq_none_iff, abs_le, Set.mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hset, measureReal_Icc_gaussianReal_zero_eq_gaussianQ_sub hσ (by linarith),
      eaeErasureProb_eq_gaussianQ_sub_gaussianQ]

/-- **Quantized BI-AWGN correct reception probability**: for any transmitted bit
$x \in \mathbb{F}_2$, erasure threshold $\mathsf{T} \ge 0$, and noise standard deviation
$\sigma > 0$, the Gaussian event that `quantizeEaE T (bpskMod x + n)` outputs `some x` has
probability `eaeCorrectProb T σ` $= 1 - \delta_{\mathrm{c}} - \epsilon_{\mathrm{c}}$. -/
theorem measureReal_quantizeEaE_correct_eq_eaeCorrectProb
    {T σ : ℝ} (x : ZMod 2) (hT : 0 ≤ T) (hσ : 0 < σ) :
    (gaussianReal 0 (awgnStdVar σ)).real
      {n : ℝ | quantizeEaE T (bpskMod x + n) = some x} =
      eaeCorrectProb T σ := by
  rcases eq_zero_or_eq_one_zmod2 x with rfl | rfl
  · have hset :
        {n : ℝ | quantizeEaE T (bpskMod 0 + n) = some (0 : ZMod 2)} =
          Set.Ioi (T - 1) := by
      ext n
      rw [bpskMod_zero, Set.mem_ofPred_eq, quantizeEaE_eq_some_zero_iff, Set.mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [hset, measureReal_Ioi_gaussianReal_zero_eq_gaussianQ hσ, eaeCorrectProb_eq_gaussianQ]
  · have hset :
        {n : ℝ | quantizeEaE T (bpskMod 1 + n) = some (1 : ZMod 2)} =
          Set.Iio (1 - T) := by
      ext n
      rw [bpskMod_one, Set.mem_ofPred_eq, quantizeEaE_eq_some_one_iff hT, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    have hneg : -(1 - T) / σ = (T - 1) / σ := by ring
    rw [hset, measureReal_Iio_gaussianReal_zero_eq_gaussianQ hσ, hneg,
      eaeCorrectProb_eq_gaussianQ]

/-- At zero erasure threshold $\mathsf{T} = 0$ and $\sigma > 0$, the ternary quantizer
`quantizeEaE 0 (bpskMod x + n)` agrees almost everywhere under $\mathcal{N}(0, \sigma^2)$ with
`some (hardDecision (bpskMod x + n))`. -/
theorem ae_quantizeEaE_zero_eq_some_hardDecision {σ : ℝ} (x : ZMod 2) (hσ : 0 < σ) :
    ∀ᵐ n ∂gaussianReal 0 (awgnStdVar σ),
      quantizeEaE 0 (bpskMod x + n) = some (hardDecision (bpskMod x + n)) := by
  have hv : awgnStdVar σ ≠ 0 := awgnStdVar_ne_zero hσ.ne'
  have : NullSingletonClass (gaussianReal 0 (awgnStdVar σ)) := nullSingletonClass_gaussianReal hv
  have hae : ∀ᵐ n ∂gaussianReal 0 (awgnStdVar σ), n ≠ -bpskMod x :=
    compl_mem_ae_iff.mpr (measure_singleton (-bpskMod x))
  filter_upwards [hae] with n hn
  have hne : bpskMod x + n ≠ 0 := fun h ↦ hn (by linarith)
  exact quantizeEaE_of_gt_abs le_rfl (abs_pos.mpr hne)

private lemma setOf_hardDecision_bpskMod_zero_ne :
    {n : ℝ | hardDecision (bpskMod 0 + n) ≠ (0 : ZMod 2)} = Set.Iio (-1) := by
  ext n
  rw [bpskMod_zero, Set.mem_ofPred_eq, hardDecision_def, Set.mem_Iio]
  by_cases h : 0 ≤ 1 + n
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, false_iff, not_lt]
    linarith
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h, ↓reduceIte, ne_eq, h10, not_false_eq_true, true_iff]
    linarith

private lemma setOf_hardDecision_bpskMod_one_ne :
    {n : ℝ | hardDecision (bpskMod 1 + n) ≠ (1 : ZMod 2)} = Set.Ici 1 := by
  ext n
  rw [bpskMod_one, Set.mem_ofPred_eq, hardDecision_def, Set.mem_Ici]
  by_cases h : 0 ≤ -1 + n
  · have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp only [h, ↓reduceIte, ne_eq, h01, not_false_eq_true, true_iff]
    linarith
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, false_iff, not_le]
    linarith

/-- **Hard-decision BI-AWGN crossover probability**: for any transmitted bit $x \in \mathbb{F}_2$
and noise standard deviation $\sigma > 0$, the binary hard-decision error event
$\psi(\mu(x) + n) \neq x$ under $n \sim \mathcal{N}(0, \sigma^2)$ has probability
`bscCrossoverProb σ` $= Q(1 / \sigma)$. -/
theorem measureReal_hardDecision_ne_eq_bscCrossoverProb {σ : ℝ} (x : ZMod 2) (hσ : 0 < σ) :
    (gaussianReal 0 (awgnStdVar σ)).real {n : ℝ | hardDecision (bpskMod x + n) ≠ x} =
      bscCrossoverProb σ := by
  rcases eq_zero_or_eq_one_zmod2 x with rfl | rfl
  · rw [setOf_hardDecision_bpskMod_zero_ne,
      measureReal_Iio_gaussianReal_zero_eq_gaussianQ hσ, neg_neg, bscCrossoverProb_def]
  · rw [setOf_hardDecision_bpskMod_one_ne,
      measureReal_Ici_gaussianReal_zero_eq_gaussianQ hσ, bscCrossoverProb_def]

/-- Complementary hard-decision correct-reception probability
$\Pr(\psi(\mu(x) + n) = x) = 1 - Q(1 / \sigma)$ under $n \sim \mathcal{N}(0, \sigma^2)$. -/
theorem measureReal_hardDecision_eq_eq_one_sub_bscCrossoverProb
    {σ : ℝ} (x : ZMod 2) (hσ : 0 < σ) :
    (gaussianReal 0 (awgnStdVar σ)).real {n : ℝ | hardDecision (bpskMod x + n) = x} =
      1 - bscCrossoverProb σ := by
  have hmeas : MeasurableSet {n : ℝ | hardDecision (bpskMod x + n) ≠ x} := by
    rcases eq_zero_or_eq_one_zmod2 x with rfl | rfl
    · rw [setOf_hardDecision_bpskMod_zero_ne]; exact measurableSet_Iio
    · rw [setOf_hardDecision_bpskMod_one_ne]; exact measurableSet_Ici
  have hcompl :
      ({n : ℝ | hardDecision (bpskMod x + n) ≠ x})ᶜ =
        {n : ℝ | hardDecision (bpskMod x + n) = x} := by
    ext n
    simp
  rw [← hcompl, probReal_compl_eq_one_sub hmeas,
    measureReal_hardDecision_ne_eq_bscCrossoverProb x hσ]

/-- Real-valued hard-decision error probability: for any transmitted bit $x \in \mathbb{F}_2$ and
$\sigma > 0$, the event $\psi(\mu(x) + n) \neq x$ evaluated via `hardDecisionReal` also has Gaussian
probability `bscCrossoverProb σ`. -/
theorem measureReal_hardDecisionReal_ne_val_eq_bscCrossoverProb
    {σ : ℝ} (x : ZMod 2) (hσ : 0 < σ) :
    (gaussianReal 0 (awgnStdVar σ)).real
      {n : ℝ | hardDecisionReal (bpskMod x + n) ≠ (x.val : ℝ)} =
      bscCrossoverProb σ := by
  have hv : awgnStdVar σ ≠ 0 := awgnStdVar_ne_zero hσ.ne'
  have : NullSingletonClass (gaussianReal 0 (awgnStdVar σ)) := nullSingletonClass_gaussianReal hv
  have hae : ∀ᵐ n ∂gaussianReal 0 (awgnStdVar σ), n ≠ -bpskMod x :=
    compl_mem_ae_iff.mpr (measure_singleton (-bpskMod x))
  have hcongr :
      ({n : ℝ | hardDecisionReal (bpskMod x + n) ≠ (x.val : ℝ)} : Set ℝ) =ᵐ[gaussianReal 0
        (awgnStdVar σ)] {n : ℝ | hardDecision (bpskMod x + n) ≠ x} := by
    filter_upwards [hae] with n hn
    have hne : bpskMod x + n ≠ 0 := fun h ↦ hn (by linarith)
    simp only [hardDecisionReal_eq_val_hardDecision hne, ne_eq]
    constructor
    · intro h heq
      exact h (congrArg (fun b : ZMod 2 ↦ (b.val : ℝ)) heq)
    · intro h heq
      apply h
      have hval : (hardDecision (bpskMod x + n)).val = x.val := Nat.cast_injective heq
      exact Fin.ext hval
  rw [measureReal_congr hcongr, measureReal_hardDecision_ne_eq_bscCrossoverProb x hσ]

private lemma setOf_abs_bpskMod_add_lt (x : ZMod 2) (r : ℝ) :
    {n : ℝ | |bpskMod x + n| < r} = Set.Ioo (-r - bpskMod x) (r - bpskMod x) := by
  ext n
  rw [Set.mem_ofPred_eq, abs_lt, Set.mem_Ioo]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For any transmitted bit $x \in \mathbb{F}_2$, threshold $r \ge 0$, and $\sigma > 0$, the strict
magnitude event $|\mu(x) + n| < r$ under $n \sim \mathcal{N}(0, \sigma^2)$ has probability
$1 - Q((r - 1) / \sigma) - Q((r + 1) / \sigma) = \epsilon_{\mathrm{c}}(r, \sigma)$. -/
theorem measureReal_abs_bpskMod_add_lt_eq_eaeErasureProb
    {r σ : ℝ} (x : ZMod 2) (hr : 0 ≤ r) (hσ : 0 < σ) :
    (gaussianReal 0 (awgnStdVar σ)).real {n : ℝ | |bpskMod x + n| < r} = eaeErasureProb r σ := by
  rw [setOf_abs_bpskMod_add_lt, measureReal_Ioo_gaussianReal_zero_eq_gaussianQ_sub hσ (by linarith)]
  rcases eq_zero_or_eq_one_zmod2 x with rfl | rfl
  · rw [bpskMod_zero]
    have hneg : (-r - 1) / σ = -((r + 1) / σ) := by ring
    rw [hneg, gaussianQ_neg, eaeErasureProb_def, eaeErrorProb_def]
    ring
  · rw [bpskMod_one]
    have h1 : (-r - -1) / σ = (1 - r) / σ := by ring
    have h2 : (r - -1) / σ = (r + 1) / σ := by ring
    rw [h1, h2, eaeErasureProb_eq_gaussianQ_sub_gaussianQ]

/-- **BI-AWGN output-magnitude interval law**: for any transmitted bit $x \in \mathbb{F}_2$,
noise standard deviation $\sigma > 0$, and reliability thresholds $0 \le T_d \le T_{d+1}$, the
channel output magnitude $|\mu(x) + n|$ falls in $[T_d, T_{d+1})$ under
$n \sim \mathcal{N}(0, \sigma^2)$ with probability
$Q\bigl(\frac{T_d - 1}{\sigma}\bigr) - Q\bigl(\frac{T_{d+1} - 1}{\sigma}\bigr) +
Q\bigl(\frac{T_d + 1}{\sigma}\bigr) - Q\bigl(\frac{T_{d+1} + 1}{\sigma}\bigr)$. -/
theorem measureReal_abs_bpskMod_add_mem_Ico
    {σ Td Td1 : ℝ} (x : ZMod 2) (hσ : 0 < σ) (hTd0 : 0 ≤ Td) (hTd : Td ≤ Td1) :
    (gaussianReal 0 (awgnStdVar σ)).real
      {n : ℝ | Td ≤ |bpskMod x + n| ∧ |bpskMod x + n| < Td1} =
      gaussianQ ((Td - 1) / σ) - gaussianQ ((Td1 - 1) / σ) +
        gaussianQ ((Td + 1) / σ) - gaussianQ ((Td1 + 1) / σ) := by
  have hsdiff :
      {n : ℝ | Td ≤ |bpskMod x + n| ∧ |bpskMod x + n| < Td1} =
        {n : ℝ | |bpskMod x + n| < Td1} \ {n : ℝ | |bpskMod x + n| < Td} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
    exact and_comm
  have hsub : {n : ℝ | |bpskMod x + n| < Td} ⊆ {n : ℝ | |bpskMod x + n| < Td1} :=
    fun _ hn ↦ lt_of_lt_of_le hn hTd
  have hmeas : MeasurableSet {n : ℝ | |bpskMod x + n| < Td} := by
    rw [setOf_abs_bpskMod_add_lt]
    exact measurableSet_Ioo
  rw [hsdiff, measureReal_sdiff hsub hmeas,
    measureReal_abs_bpskMod_add_lt_eq_eaeErasureProb x (hTd0.trans hTd) hσ,
    measureReal_abs_bpskMod_add_lt_eq_eaeErasureProb x hTd0 hσ,
    eaeErasureProb_def, eaeErasureProb_def, eaeErrorProb_def, eaeErrorProb_def]
  ring

/-- **BI-AWGN upper-tail magnitude law** ($T_{D_{\max}+1} = \infty$ boundary class): for any
transmitted bit $x \in \mathbb{F}_2$, $\sigma > 0$, and threshold $T_d \ge 0$, the event
$T_d \le |\mu(x) + n|$ under $n \sim \mathcal{N}(0, \sigma^2)$ has probability
$Q\bigl(\frac{T_d - 1}{\sigma}\bigr) + Q\bigl(\frac{T_d + 1}{\sigma}\bigr)$. -/
theorem measureReal_le_abs_bpskMod_add
    {σ Td : ℝ} (x : ZMod 2) (hσ : 0 < σ) (hTd0 : 0 ≤ Td) :
    (gaussianReal 0 (awgnStdVar σ)).real {n : ℝ | Td ≤ |bpskMod x + n|} =
      gaussianQ ((Td - 1) / σ) + gaussianQ ((Td + 1) / σ) := by
  have hcompl : ({n : ℝ | |bpskMod x + n| < Td})ᶜ = {n : ℝ | Td ≤ |bpskMod x + n|} := by
    ext n
    simp
  have hmeas : MeasurableSet {n : ℝ | |bpskMod x + n| < Td} := by
    rw [setOf_abs_bpskMod_add_lt]
    exact measurableSet_Ioo
  rw [← hcompl, probReal_compl_eq_one_sub hmeas,
    measureReal_abs_bpskMod_add_lt_eq_eaeErasureProb x hTd0 hσ,
    eaeErasureProb_def, eaeErrorProb_def]
  ring

end GaussianChannelLaws

end Papers.arxiv_2607_13719

end
