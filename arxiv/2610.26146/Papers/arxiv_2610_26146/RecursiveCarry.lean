module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yi Lu, "Prescribed Beurling densities
   in spectral eigen-subspaces", arXiv:2610.26146, https://arxiv.org/abs/2610.26146. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.26146/README.md.
-/

public import Papers.arxiv_2610_26146.FourierSelection

/-!
# Recursive Carry Spectra on Partial Self-Similar Convolutions

Node-dependent recursive carry construction preserving partial-measure spectrality across all
Hadamard multipliers under standard Lean axioms:

1. **Word splitting and recursive carry frequencies**: `stageStep`, `combineSplitWord`,
   `recursiveCarryFreq`, and `recursiveCarryFreqSet` defining
   $\lambda_k(PJ) = \lambda_{k-1}(P) + q^{m_{k-1}} T_{n_k}(J) + q^{m_k} c_k(P, J)$ with
   $\lambda_0(\emptyset) = 0$.
2. **Nestedness and partial spectrality**: `recursiveCarryFreq_zeroSuffix`,
   `recursiveCarryFreqSet_subset_succ`, `zero_mem_recursiveCarryFreqSet`,
   `recursiveCarryFreq_injective`, and `isSpectrum_intScale_recursiveCarryFreqSet` proving that
   $0 \in \Lambda_0 \subseteq \Lambda_1 \subseteq \cdots$ and $t \Lambda_k$ is a spectrum of
   $\mu_{m_k}$ for every multiplier $t \in \mathcal{T}$ (Lemma 3.3).

## Main declarations

* `Papers.«arxiv-2610.26146».stageStep`,
  `Papers.«arxiv-2610.26146».combineSplitWord`,
  `Papers.«arxiv-2610.26146».recursiveCarryFreq`,
  `Papers.«arxiv-2610.26146».recursiveCarryFreqSet`,
  `Papers.«arxiv-2610.26146».recursiveCarryFreq_zeroSuffix`,
  `Papers.«arxiv-2610.26146».recursiveCarryFreqSet_subset_succ`,
  `Papers.«arxiv-2610.26146».zero_mem_recursiveCarryFreqSet`,
  `Papers.«arxiv-2610.26146».recursiveCarryFreq_injective`,
  `Papers.«arxiv-2610.26146».isSpectrum_intScale_recursiveCarryFreqSet`.

## Source correspondence

* `Beurling-density-260921.tex` (`arXiv:2610.26146`):
  * Section 3, Lemma 3.3 (`\label{thm3.3}`, lines 604–669): all declarations in this module.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2610_26146

/-! ### 1. Word Concatenation and Splitting Helpers -/

/-- Stage block increment $n_{k+1} = m_{k+1} - m_k$ for an increasing scale sequence $(m_k)$. -/
def stageStep (mseq : ℕ → ℕ) (k : ℕ) : ℕ :=
  mseq (k + 1) - mseq k

lemma stageStep_def (mseq : ℕ → ℕ) (k : ℕ) :
    stageStep mseq k = mseq (k + 1) - mseq k := rfl

/-- Concatenation of `P : DigitWord m a` and `J : DigitWord m (b - a)` into `DigitWord m b`
for `a ≤ b`. -/
def combineSplitWord {m a b : ℕ} (hab : a ≤ b)
    (P : DigitWord m a) (J : DigitWord m (b - a)) : DigitWord m b :=
  fun i ↦ appendWord P J (Fin.cast (by omega) i)

@[simp]
theorem prefixWord_combineSplitWord {m a b : ℕ} (hab₁ hab₂ : a ≤ b)
    (P : DigitWord m a) (J : DigitWord m (b - a)) :
    prefixWord hab₁ (combineSplitWord hab₂ P J) = P := by
  ext i
  change (appendWord P J (Fin.cast _ ⟨i.1, _⟩) : ℕ) = (P i : ℕ)
  rw [appendWord_apply]
  simp [i.2]

@[simp]
theorem suffixWord_combineSplitWord {m a b : ℕ} (hab₁ hab₂ : a ≤ b)
    (P : DigitWord m a) (J : DigitWord m (b - a)) :
    suffixWord hab₁ (combineSplitWord hab₂ P J) = J := by
  ext i
  have hnot : ¬ (a + i.1 < a) := by omega
  change (appendWord P J (Fin.cast _ ⟨a + i.1, _⟩) : ℕ) = (J i : ℕ)
  rw [appendWord_apply]
  simp only [Fin.val_cast, hnot, ↓reduceDIte]
  exact congrArg (fun x : Fin (b - a) ↦ (J x : ℕ)) (Fin.ext (by dsimp; omega))

@[simp]
theorem combineSplitWord_prefix_suffix {m a b : ℕ} (hab : a ≤ b) (W : DigitWord m b) :
    combineSplitWord hab (prefixWord hab W) (suffixWord hab W) = W := by
  ext i
  change (appendWord (prefixWord hab W) (suffixWord hab W) (Fin.cast _ i) : ℕ) = (W i : ℕ)
  rw [appendWord_apply]
  by_cases hi : i.1 < a
  · simp [hi]; rfl
  · simp only [Fin.val_cast, hi, ↓reduceDIte]
    exact congrArg (fun x : Fin b ↦ (W x : ℕ)) (Fin.ext (by dsimp; omega))

theorem wordEval_combineSplitWord (q : ℕ) {m a b : ℕ} (hab : a ≤ b) (l : Fin m → ℕ)
    (P : DigitWord m a) (J : DigitWord m (b - a)) :
    wordEval q l (combineSplitWord hab P J) = wordEval q l P + q ^ a * wordEval q l J := by
  conv_lhs => rw [wordEval_split q hab l (combineSplitWord hab P J)]
  rw [prefixWord_combineSplitWord, suffixWord_combineSplitWord]

private def splitWordEquiv (m a b : ℕ) (hab : a ≤ b) :
    (DigitWord m a × DigitWord m (b - a)) ≃ DigitWord m b where
  toFun p := combineSplitWord hab p.1 p.2
  invFun W := (prefixWord hab W, suffixWord hab W)
  left_inv p := Prod.ext (prefixWord_combineSplitWord hab hab p.1 p.2)
    (suffixWord_combineSplitWord hab hab p.1 p.2)
  right_inv W := combineSplitWord_prefix_suffix hab W

/-! ### 2. Recursive Carry Frequencies and Partial-Measure Spectrality (Lemma 3.3) -/

/-- Recursive carry-perturbed frequency map $\lambda_k : \Omega^{m_k} \to \mathbb{Z}$ defined by
$\lambda_0(\emptyset) = 0$ and
$\lambda_{k+1}(PJ) = \lambda_k(P) + q^{m_k} T_{n_{k+1}}(J) + q^{m_{k+1}} c_k(P, J)$. -/
def recursiveCarryFreq (q m : ℕ) (l : Fin m → ℕ) (mseq : ℕ → ℕ)
    (hm_strict : StrictMono mseq)
    (c : ∀ k : ℕ, DigitWord m (mseq k) → DigitWord m (stageStep mseq k) → ℤ) :
    ∀ k : ℕ, DigitWord m (mseq k) → ℤ
  | 0, _ => 0
  | k + 1, W =>
    let hle : mseq k ≤ mseq (k + 1) := hm_strict.monotone (Nat.le_succ k)
    let P : DigitWord m (mseq k) := prefixWord hle W
    let J : DigitWord m (stageStep mseq k) := suffixWord hle W
    recursiveCarryFreq q m l mseq hm_strict c k P +
      (q : ℤ) ^ mseq k * (wordEval q l J : ℤ) +
      (q : ℤ) ^ mseq (k + 1) * c k P J

lemma recursiveCarryFreq_zero (q m : ℕ) (l : Fin m → ℕ) (mseq : ℕ → ℕ)
    (hm_strict : StrictMono mseq)
    (c : ∀ k : ℕ, DigitWord m (mseq k) → DigitWord m (stageStep mseq k) → ℤ)
    (W : DigitWord m (mseq 0)) :
    recursiveCarryFreq q m l mseq hm_strict c 0 W = 0 := rfl

theorem recursiveCarryFreq_succ (q m : ℕ) (l : Fin m → ℕ) (mseq : ℕ → ℕ)
    (hm_strict : StrictMono mseq)
    (c : ∀ k : ℕ, DigitWord m (mseq k) → DigitWord m (stageStep mseq k) → ℤ)
    (k : ℕ) (W : DigitWord m (mseq (k + 1))) :
    let hle : mseq k ≤ mseq (k + 1) := hm_strict.monotone (Nat.le_succ k)
    recursiveCarryFreq q m l mseq hm_strict c (k + 1) W =
      recursiveCarryFreq q m l mseq hm_strict c k (prefixWord hle W) +
        (q : ℤ) ^ mseq k * (wordEval q l (suffixWord hle W) : ℤ) +
        (q : ℤ) ^ mseq (k + 1) * c k (prefixWord hle W) (suffixWord hle W) := rfl

/-- Stage-$k$ frequency set $\Lambda_k = \{\lambda_k(W) : W \in \Omega^{m_k}\} \subseteq \mathbb{R}$
for a recursive carry construction. -/
def recursiveCarryFreqSet (q m : ℕ) (l : Fin m → ℕ) (mseq : ℕ → ℕ)
    (hm_strict : StrictMono mseq)
    (c : ∀ k : ℕ, DigitWord m (mseq k) → DigitWord m (stageStep mseq k) → ℤ)
    (k : ℕ) : Set ℝ :=
  Set.range fun W : DigitWord m (mseq k) ↦
    ((recursiveCarryFreq q m l mseq hm_strict c k W : ℤ) : ℝ)

lemma recursiveCarryFreqSet_def (q m : ℕ) (l : Fin m → ℕ) (mseq : ℕ → ℕ)
    (hm_strict : StrictMono mseq)
    (c : ∀ k : ℕ, DigitWord m (mseq k) → DigitWord m (stageStep mseq k) → ℤ)
    (k : ℕ) :
    recursiveCarryFreqSet q m l mseq hm_strict c k =
      Set.range fun W : DigitWord m (mseq k) ↦
        ((recursiveCarryFreq q m l mseq hm_strict c k W : ℤ) : ℝ) := rfl

/-- Zero suffixes preserve recursive carry frequencies: $\lambda_{k+1}(P 0^{n_{k+1}}) =
\lambda_k(P)$ whenever $c_k(P, 0^{n_{k+1}}) = 0$ and $l_0 = 0$. -/
theorem recursiveCarryFreq_zeroSuffix {q m : ℕ} [NeZero m] {l : Fin m → ℕ} (hl0 : l 0 = 0)
    {mseq : ℕ → ℕ} (hm_strict : StrictMono mseq)
    {c : ∀ k : ℕ, DigitWord m (mseq k) → DigitWord m (stageStep mseq k) → ℤ}
    (hc0 : ∀ k P, c k P (zeroWord m (stageStep mseq k)) = 0)
    (k : ℕ) (P : DigitWord m (mseq k)) :
    let hle : mseq k ≤ mseq (k + 1) := hm_strict.monotone (Nat.le_succ k)
    recursiveCarryFreq q m l mseq hm_strict c (k + 1)
      (combineSplitWord hle P (zeroWord m (stageStep mseq k))) =
      recursiveCarryFreq q m l mseq hm_strict c k P := by
  intro hle
  have hzero : c k P (zeroWord m (stageStep mseq k)) = 0 := hc0 k P
  dsimp only [stageStep] at P hzero ⊢
  simp only [recursiveCarryFreq_succ, prefixWord_combineSplitWord, suffixWord_combineSplitWord,
    wordEval_zeroWord q m _ l hl0, hzero, Nat.cast_zero, mul_zero, add_zero]

/-- Nestedness $\Lambda_k \subseteq \Lambda_{k+1}$ of recursive carry frequency sets. -/
theorem recursiveCarryFreqSet_subset_succ {q m : ℕ} [NeZero m] {l : Fin m → ℕ} (hl0 : l 0 = 0)
    {mseq : ℕ → ℕ} (hm_strict : StrictMono mseq)
    {c : ∀ k : ℕ, DigitWord m (mseq k) → DigitWord m (stageStep mseq k) → ℤ}
    (hc0 : ∀ k P, c k P (zeroWord m (stageStep mseq k)) = 0) (k : ℕ) :
    recursiveCarryFreqSet q m l mseq hm_strict c k ⊆
      recursiveCarryFreqSet q m l mseq hm_strict c (k + 1) := by
  rintro _ ⟨P, rfl⟩
  let hle : mseq k ≤ mseq (k + 1) := hm_strict.monotone (Nat.le_succ k)
  refine ⟨combineSplitWord hle P (zeroWord m (stageStep mseq k)), ?_⟩
  have hfreq := recursiveCarryFreq_zeroSuffix (q := q) hl0 hm_strict hc0 k P
  dsimp only at hfreq ⊢
  rw [hfreq]

/-- Zero belongs to $\Lambda_k$ at every stage when $l_0 = 0$ and zero suffixes carry zero. -/
theorem zero_mem_recursiveCarryFreqSet {q m : ℕ} [NeZero m] {l : Fin m → ℕ} (hl0 : l 0 = 0)
    {mseq : ℕ → ℕ} (hm_strict : StrictMono mseq)
    {c : ∀ k : ℕ, DigitWord m (mseq k) → DigitWord m (stageStep mseq k) → ℤ}
    (hc0 : ∀ k P, c k P (zeroWord m (stageStep mseq k)) = 0) (k : ℕ) :
    (0 : ℝ) ∈ recursiveCarryFreqSet q m l mseq hm_strict c k := by
  induction k with
  | zero =>
    refine ⟨zeroWord m (mseq 0), ?_⟩
    dsimp only
    rw [recursiveCarryFreq_zero, Int.cast_zero]
  | succ k ih =>
    exact recursiveCarryFreqSet_subset_succ hl0 hm_strict hc0 k ih

private lemma sum_wordEval_norm_fourierTransform_partial_sq {q m : ℕ} {D : Finset ℤ}
    {l : Fin m → ℕ} (hl_inj : Function.Injective l)
    (hHad : IsHadamardTriple1D q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)))
    {t : ℤ} (ht : t ∈ hadamardMultipliers q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)))
    (ht0 : t ≠ 0) (n : ℕ) (ξ : ℝ) :
    ∑ J : DigitWord m n,
      ‖fourierTransform (selfSimilarPartialMeasure q D n)
        (ξ + ((t * (wordEval q l J : ℤ) : ℤ) : ℝ))‖ ^ 2 = 1 := by
  have hD : D.Nonempty := hHad.nonempty_left
  let L : Finset ℤ := Finset.univ.image fun i : Fin m ↦ (l i : ℤ)
  have hL_card : L.card = m := by
    have hinj_l : Function.Injective (fun i : Fin m ↦ (l i : ℤ)) :=
      fun _ _ heq ↦ hl_inj (Int.ofNat.inj heq)
    calc L.card = (Finset.univ : Finset (Fin m)).card := Finset.card_image_of_injective _ hinj_l
      _ = m := Finset.card_fin m
  have hinj_eval : Function.Injective (wordEval q l : DigitWord m n → ℕ) := by
    have hcard_img : (fullDigitFinset q l n).card = m ^ n := by
      have h1 := card_digitSumFinset hHad n
      rw [digitSumFinset_eq_image_fullDigitFinset] at h1
      have hcast_card : ((fullDigitFinset q l n).image ((↑) : ℕ → ℤ)).card =
          (fullDigitFinset q l n).card := Finset.card_image_of_injective _ Nat.cast_injective
      rw [hcast_card, hL_card] at h1
      exact h1
    rw [fullDigitFinset_def] at hcard_img
    have hcard_univ : (Finset.univ : Finset (Fin n → Fin m)).card = m ^ n := by simp
    have hfin := Finset.card_image_iff.mp (hcard_img.trans hcard_univ.symm)
    exact fun J₁ J₂ heq ↦ hfin (Finset.mem_univ J₁) (Finset.mem_univ J₂) heq
  have hspec := isSpectrum_selfSimilarPartialMeasure_intScale_digitSumFinset ht n
  have := isProbabilityMeasure_selfSimilarPartialMeasure q hD n
  rw [isSpectrum_iff_parsevalSum_eq_one] at hspec
  have h1 := hspec ξ
  rw [← Finset.coe_image, parsevalSum_eq_sum_of_finset,
    Finset.sum_image (fun _ _ _ _ heq ↦ Int.cast_injective heq),
    intScaleFinset_def,
    Finset.sum_image (fun _ _ _ _ heq ↦ mul_left_cancel₀ ht0 heq),
    digitSumFinset_eq_image_fullDigitFinset,
    Finset.sum_image (fun _ _ _ _ heq ↦ Nat.cast_injective heq),
    fullDigitFinset_def,
    Finset.sum_image (fun _ _ _ _ heq ↦ hinj_eval heq)] at h1
  simpa using h1

/-- Orthogonal Parseval sum identity for recursive carry frequencies at every stage $k$ and
nonzero multiplier $t \in \mathcal{T}$ (key step of Lemma 3.3). -/
theorem sum_norm_fourierTransform_recursiveCarryFreq_sq_eq_one {q m : ℕ} {D : Finset ℤ}
    {l : Fin m → ℕ} (hl_inj : Function.Injective l)
    (hHad : IsHadamardTriple1D q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)))
    {t : ℤ} (ht : t ∈ hadamardMultipliers q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)))
    (ht0 : t ≠ 0) {mseq : ℕ → ℕ} (hm0 : mseq 0 = 0) (hm_strict : StrictMono mseq)
    (c : ∀ k : ℕ, DigitWord m (mseq k) → DigitWord m (stageStep mseq k) → ℤ)
    (k : ℕ) (ξ : ℝ) :
    ∑ W : DigitWord m (mseq k),
      ‖fourierTransform (selfSimilarPartialMeasure q D (mseq k))
        (ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c k W : ℤ) : ℝ))‖ ^ 2 = 1 := by
  have hq0 : q ≠ 0 := by have := hHad.two_le; omega
  induction k generalizing ξ with
  | zero =>
    have hm0' : mseq 0 = 0 := hm0
    have : Unique (DigitWord m (mseq 0)) := by
      rw [hm0']; exact Unique.mk' _
    rw [Fintype.sum_unique]
    simp only [hm0', selfSimilarPartialMeasure_zero, recursiveCarryFreq_zero, mul_zero,
      Int.cast_zero, add_zero, fourierTransform_dirac, Complex.ofReal_zero,
      neg_zero, Complex.exp_zero, norm_one, one_pow]
  | succ k ih =>
    let hle : mseq k ≤ mseq (k + 1) := hm_strict.monotone (Nat.le_succ k)
    let e := splitWordEquiv m (mseq k) (mseq (k + 1)) hle
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hsplit_len : mseq (k + 1) = mseq k + stageStep mseq k := by
      dsimp [stageStep]; omega
    have hterm : ∀ P : DigitWord m (mseq k),
        (∑ J : DigitWord m (stageStep mseq k),
          ‖fourierTransform (selfSimilarPartialMeasure q D (mseq (k + 1)))
            (ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c (k + 1) (e (P, J)) : ℤ) : ℝ))‖
            ^ 2) =
        ‖fourierTransform (selfSimilarPartialMeasure q D (mseq k))
          (ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c k P : ℤ) : ℝ))‖ ^ 2 := by
      intro P
      have hfactor : ∀ J : DigitWord m (stageStep mseq k),
          ‖fourierTransform (selfSimilarPartialMeasure q D (mseq (k + 1)))
            (ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c (k + 1) (e (P, J)) : ℤ) : ℝ))‖
            ^ 2 =
          ‖fourierTransform (selfSimilarPartialMeasure q D (mseq k))
            (ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c k P : ℤ) : ℝ))‖ ^ 2 *
          ‖fourierTransform (selfSimilarPartialMeasure q D (stageStep mseq k))
            ((ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c k P : ℤ) : ℝ)) /
              (q : ℝ) ^ mseq k + ((t * (wordEval q l J : ℤ) : ℤ) : ℝ))‖ ^ 2 := by
        intro J
        have hfreq :
            recursiveCarryFreq q m l mseq hm_strict c (k + 1) (e (P, J)) =
              recursiveCarryFreq q m l mseq hm_strict c k P +
                (q : ℤ) ^ mseq k * (wordEval q l J : ℤ) +
                (q : ℤ) ^ mseq (k + 1) * c k P J := by
          dsimp only [e, splitWordEquiv, Equiv.coe_fn_mk, stageStep] at P J ⊢
          simp only [recursiveCarryFreq_succ, prefixWord_combineSplitWord,
            suffixWord_combineSplitWord]
        have hprod_split :
            fourierTransform (selfSimilarPartialMeasure q D (mseq (k + 1)))
              (ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c (k + 1)
                (e (P, J)) : ℤ) : ℝ)) =
            fourierTransform (selfSimilarPartialMeasure q D (mseq k))
              (ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c (k + 1)
                (e (P, J)) : ℤ) : ℝ)) *
            fourierTransform (selfSimilarPartialMeasure q D (stageStep mseq k))
              ((ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c (k + 1)
                (e (P, J)) : ℤ) : ℝ)) / (q : ℝ) ^ mseq k) := by
          rw [fourierTransform_selfSimilarPartialMeasure_range hq0 D (mseq (k + 1)),
            fourierTransform_selfSimilarPartialMeasure_range hq0 D (mseq k),
            fourierTransform_selfSimilarPartialMeasure_range hq0 D (stageStep mseq k)]
          have hrange_eq : Finset.range (mseq (k + 1)) =
              Finset.range (mseq k + stageStep mseq k) := by rw [hsplit_len]
          rw [hrange_eq, Finset.prod_range_add]
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
          congr 1; rw [div_div, ← pow_add, add_assoc]
        rw [hprod_split, norm_mul, mul_pow]
        congr 1
        · congr 2
          have harg1 :
              ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c (k + 1) (e (P, J)) : ℤ) : ℝ) =
              (ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c k P : ℤ) : ℝ)) +
                (q : ℝ) ^ mseq k *
                  (((t * (wordEval q l J : ℤ) +
                    (q : ℤ) ^ stageStep mseq k * (t * c k P J) : ℤ) : ℝ)) := by
            rw [hfreq, hsplit_len, pow_add]
            push_cast; ring
          rw [harg1, fourierTransform_selfSimilarPartialMeasure_periodic hq0]
        · congr 2
          have hqk_ne : (q : ℝ) ^ mseq k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq0)
          have harg2 :
              (ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c (k + 1) (e (P, J)) : ℤ) : ℝ)) /
                (q : ℝ) ^ mseq k =
              ((ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c k P : ℤ) : ℝ)) /
                (q : ℝ) ^ mseq k + ((t * (wordEval q l J : ℤ) : ℤ) : ℝ)) +
                (q : ℝ) ^ stageStep mseq k * (((t * c k P J : ℤ) : ℝ)) := by
            rw [hfreq, hsplit_len, pow_add]
            push_cast; field_simp [hqk_ne]; ring
          rw [harg2, fourierTransform_selfSimilarPartialMeasure_periodic hq0]
      simp_rw [hfactor]
      rw [← Finset.mul_sum,
        sum_wordEval_norm_fourierTransform_partial_sq hl_inj hHad ht ht0 (stageStep mseq k),
        mul_one]
    exact (Finset.sum_congr rfl fun P _ ↦ hterm P).trans (ih ξ)

/-- Distinct words at stage $k$ produce distinct recursive carry frequencies. -/
theorem recursiveCarryFreq_injective {q m : ℕ} {D : Finset ℤ}
    {l : Fin m → ℕ} (hl_inj : Function.Injective l)
    (hHad : IsHadamardTriple1D q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)))
    {mseq : ℕ → ℕ} (hm0 : mseq 0 = 0) (hm_strict : StrictMono mseq)
    (c : ∀ k : ℕ, DigitWord m (mseq k) → DigitWord m (stageStep mseq k) → ℤ)
    (k : ℕ) :
    Function.Injective (recursiveCarryFreq q m l mseq hm_strict c k) := by
  have := isProbabilityMeasure_selfSimilarPartialMeasure q hHad.nonempty_left (mseq k)
  intro W₁ W₂ heq
  by_contra hne
  have h1 : 1 ∈ hadamardMultipliers q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)) :=
    one_mem_hadamardMultipliers hHad
  have hsum := sum_norm_fourierTransform_recursiveCarryFreq_sq_eq_one hl_inj hHad h1 one_ne_zero
    hm0 hm_strict c k (-((recursiveCarryFreq q m l mseq hm_strict c k W₂ : ℤ) : ℝ))
  have hpair :
      ‖fourierTransform (selfSimilarPartialMeasure q D (mseq k))
        (-((recursiveCarryFreq q m l mseq hm_strict c k W₂ : ℤ) : ℝ) +
          (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict c k W₁ : ℤ) : ℝ))‖ ^ 2 +
      ‖fourierTransform (selfSimilarPartialMeasure q D (mseq k))
        (-((recursiveCarryFreq q m l mseq hm_strict c k W₂ : ℤ) : ℝ) +
          (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict c k W₂ : ℤ) : ℝ))‖ ^ 2 ≤
      ∑ W : DigitWord m (mseq k),
        ‖fourierTransform (selfSimilarPartialMeasure q D (mseq k))
          (-((recursiveCarryFreq q m l mseq hm_strict c k W₂ : ℤ) : ℝ) +
            (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict c k W : ℤ) : ℝ))‖ ^ 2 := by
    have hsub : ({W₁, W₂} : Finset (DigitWord m (mseq k))) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun W : DigitWord m (mseq k) ↦
        ‖fourierTransform (selfSimilarPartialMeasure q D (mseq k))
          (-((recursiveCarryFreq q m l mseq hm_strict c k W₂ : ℤ) : ℝ) +
            (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict c k W : ℤ) : ℝ))‖ ^ 2)
      hsub (fun _ _ _ ↦ sq_nonneg _)
    rwa [Finset.sum_pair hne] at hle
  rw [hsum] at hpair
  have harg_eq :
      -((recursiveCarryFreq q m l mseq hm_strict c k W₂ : ℤ) : ℝ) +
        (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict c k W₁ : ℤ) : ℝ) = 0 := by
    rw [heq]; push_cast; ring
  have harg_self :
      -((recursiveCarryFreq q m l mseq hm_strict c k W₂ : ℤ) : ℝ) +
        (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict c k W₂ : ℤ) : ℝ) = 0 := by
    push_cast; ring
  have hdiag1 :
      ‖fourierTransform (selfSimilarPartialMeasure q D (mseq k))
        (-((recursiveCarryFreq q m l mseq hm_strict c k W₂ : ℤ) : ℝ) +
          (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict c k W₁ : ℤ) : ℝ))‖ ^ 2 = 1 := by
    rw [harg_eq, fourierTransform_zero, norm_one, one_pow]
  have hdiag2 :
      ‖fourierTransform (selfSimilarPartialMeasure q D (mseq k))
        (-((recursiveCarryFreq q m l mseq hm_strict c k W₂ : ℤ) : ℝ) +
          (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict c k W₂ : ℤ) : ℝ))‖ ^ 2 = 1 := by
    rw [harg_self, fourierTransform_zero, norm_one, one_pow]
  linarith

/-- **Lemma 3.3**: for every nonzero multiplier $t \in \mathcal{T}$ and every stage
$k \in \mathbb{N}$, $t \Lambda_k$ is a spectrum of the partial self-similar measure
$\mu_{m_k}$. -/
theorem isSpectrum_intScale_recursiveCarryFreqSet {q m : ℕ} {D : Finset ℤ}
    {l : Fin m → ℕ} (hl_inj : Function.Injective l)
    (hHad : IsHadamardTriple1D q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)))
    {t : ℤ} (ht : t ∈ hadamardMultipliers q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)))
    (ht0 : t ≠ 0) {mseq : ℕ → ℕ} (hm0 : mseq 0 = 0) (hm_strict : StrictMono mseq)
    (c : ∀ k : ℕ, DigitWord m (mseq k) → DigitWord m (stageStep mseq k) → ℤ)
    (k : ℕ) :
    IsSpectrum (selfSimilarPartialMeasure q D (mseq k))
      ((fun x : ℝ ↦ (t : ℝ) * x) '' recursiveCarryFreqSet q m l mseq hm_strict c k) := by
  have := isProbabilityMeasure_selfSimilarPartialMeasure q hHad.nonempty_left (mseq k)
  rw [isSpectrum_iff_parsevalSum_eq_one]
  intro ξ
  let f : DigitWord m (mseq k) → ℝ :=
    fun W ↦ (t : ℝ) * ((recursiveCarryFreq q m l mseq hm_strict c k W : ℤ) : ℝ)
  have hfinj : Function.Injective f := fun W₁ W₂ heq ↦
    recursiveCarryFreq_injective hl_inj hHad hm0 hm_strict c k
      (Int.cast_injective (mul_left_cancel₀ (Int.cast_ne_zero.mpr ht0) heq))
  have hrange :
      ((fun x : ℝ ↦ (t : ℝ) * x) '' recursiveCarryFreqSet q m l mseq hm_strict c k) =
        Set.range f := by
    ext x
    simp only [recursiveCarryFreqSet, Set.mem_image, Set.mem_range, f]
    exact ⟨by rintro ⟨_, ⟨W, rfl⟩, rfl⟩; exact ⟨W, rfl⟩,
      by rintro ⟨W, rfl⟩; exact ⟨_, ⟨W, rfl⟩, rfl⟩⟩
  rw [hrange]
  let e : DigitWord m (mseq k) ≃ Set.range f := Equiv.ofInjective f hfinj
  rw [parsevalSum_def, ← e.tsum_eq, tsum_fintype]
  have hfun : (fun W : DigitWord m (mseq k) ↦
        ‖fourierTransform (selfSimilarPartialMeasure q D (mseq k)) (ξ + (e W).1)‖ ^ 2) =
      fun W : DigitWord m (mseq k) ↦
        ‖fourierTransform (selfSimilarPartialMeasure q D (mseq k))
          (ξ + ((t * recursiveCarryFreq q m l mseq hm_strict c k W : ℤ) : ℝ))‖ ^ 2 :=
    funext fun W ↦ by dsimp [e, f]; push_cast; rfl
  rw [hfun]
  exact sum_norm_fourierTransform_recursiveCarryFreq_sq_eq_one hl_inj hHad ht ht0 hm0 hm_strict
    c k ξ

end Papers.arxiv_2610_26146
