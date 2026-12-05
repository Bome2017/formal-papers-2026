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

public import Papers.arxiv_2610_26146.SelfSimilarMeasure

import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# One-Dimensional Hadamard Triples, Multiplier Sets, and Limiting Spectrality

One-dimensional Hadamard triples, multiplier sets, finite-stage partial-convolution spectra,
limiting spectrality for nested partial spectra, and concrete intended-domain benchmarks under
standard Lean axioms:

1. **Hadamard triples and multiplier sets**: exponential matrices (`hadamardMatrix1D`),
   Hadamard triples (`IsHadamardTriple1D`), integer dilations (`intScaleFinset`), Hadamard
   multiplier sets $\mathcal{T}$ (`hadamardMultipliers`), and the four-way equivalence
   (`isHadamardTriple1D_tfae`) relating unitarity, residue distinctness modulo $q$, partial
   measure spectrality, and the mask Parseval identity.
2. **Partial-convolution spectra and limiting spectrality**: base-$q$ frequency sumsets
   $L + qL + \dots + q^{n-1}L$ (`digitSumFinset`), finite-stage spectra
   (`isSpectrum_selfSimilarPartialMeasure_intScale_digitSumFinset`), finiteness of spectra for
   discrete partial convolutions (`finite_of_isSpectrum_selfSimilarPartialMeasure`), nested tail
   spectrality (`isSpectrum_selfSimilarMeasure_iUnion` and
   `isSpectrum_selfSimilarMeasure_iUnion_of_iInf_pos`), and concrete Hadamard triple witnesses
   $(4, \{0, 2\}, \{0, 1\})$ and $(2, \{0, 1\}, \{0, 1\})$.

## Main declarations

* `Papers.«arxiv-2610.26146».hadamardMatrix1D`, `Papers.«arxiv-2610.26146».IsHadamardTriple1D`,
  `Papers.«arxiv-2610.26146».intScaleFinset`, `Papers.«arxiv-2610.26146».hadamardMultipliers`,
  `Papers.«arxiv-2610.26146».isHadamardTriple1D_tfae`,
  `Papers.«arxiv-2610.26146».digitSumFinset`,
  `Papers.«arxiv-2610.26146».isSpectrum_selfSimilarPartialMeasure_intScale_digitSumFinset`,
  `Papers.«arxiv-2610.26146».isSpectrum_selfSimilarMeasure_iUnion`,
  `Papers.«arxiv-2610.26146».isSpectrum_selfSimilarMeasure_iUnion_of_iInf_pos`,
  `Papers.«arxiv-2610.26146».isHadamardTriple1D_quarterCantor`,
  `Papers.«arxiv-2610.26146».isHadamardTriple1D_binaryUnitInterval`.

## Source correspondence

* `Beurling-density-260921.tex` (`arXiv:2610.26146`):
  * Section 1, Definition 1.1 (`\label{de1.1}`, lines 184–191) and `\eqref{(1.2)}` (lines
    218–222): `hadamardMatrix1D`, `IsHadamardTriple1D`, `intScaleFinset`, `hadamardMultipliers`,
    `one_mem_hadamardMultipliers`, `zero_notMem_hadamardMultipliers`,
    `neg_mem_hadamardMultipliers_iff`, `hadamardMultipliers_neg`.
  * Section 1, lines 122–143 and 288–295: `isHadamardTriple1D_quarterCantor`,
    `isHadamardTriple1D_binaryUnitInterval`.
  * Section 2, Lemma 2.1 (`\label{thm2.1}`, lines 341–353): `isHadamardTriple1D_tfae`,
    `digitSumFinset`, `isSpectrum_selfSimilarPartialMeasure_intScale_digitSumFinset`.
  * Section 2, Theorem 2.3 (`\label{thm2.3}`, lines 371–380):
    `isSpectrum_selfSimilarMeasure_iUnion`, `isSpectrum_selfSimilarMeasure_iUnion_of_iInf_pos`.

## Formalization notes

None (in Definition 1.1 and Lemma 2.1, the standing nonemptiness hypothesis $D \neq \varnothing$
required for the normalized uniform measure $\delta_{q^{-1}D}$ and normalization factor
$(\#D)^{-1/2}$ is included explicitly so that empty matrices are excluded).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace ComplexConjugate
  Pointwise Matrix

namespace Papers.arxiv_2610_26146

/-! ### 1. One-Dimensional Hadamard Triples, Multiplier Sets, and Partial Spectra -/

/-- One-dimensional Hadamard exponential matrix
$H_{d, \ell} = (\#D)^{-1/2} e^{2\pi i d \ell / q}$. -/
def hadamardMatrix1D (q : ℕ) (D L : Finset ℤ) : Matrix D L ℂ :=
  fun d l ↦ (Real.sqrt D.card : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I * (d.1 : ℝ) * (l.1 : ℝ) / (q : ℝ))

lemma hadamardMatrix1D_def (q : ℕ) (D L : Finset ℤ) :
    hadamardMatrix1D q D L = fun d l ↦ (Real.sqrt D.card : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (d.1 : ℝ) * (l.1 : ℝ) / (q : ℝ)) := rfl

@[simp, grind =] lemma hadamardMatrix1D_apply (q : ℕ) (D L : Finset ℤ) (d : D) (l : L) :
    hadamardMatrix1D q D L d l = (Real.sqrt D.card : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (d.1 : ℝ) * (l.1 : ℝ) / (q : ℝ)) := rfl

/-- One-dimensional Hadamard triple $(q, D, L)$: $q \ge 2$, $D$ is nonempty, $\#D = \#L$, and the
exponential matrix `hadamardMatrix1D q D L` has unitary columns (is unitary when square). -/
def IsHadamardTriple1D (q : ℕ) (D L : Finset ℤ) : Prop :=
  2 ≤ q ∧ D.Nonempty ∧ D.card = L.card ∧
    (hadamardMatrix1D q D L)ᴴ * hadamardMatrix1D q D L = 1

lemma isHadamardTriple1D_def (q : ℕ) (D L : Finset ℤ) :
    IsHadamardTriple1D q D L =
      (2 ≤ q ∧ D.Nonempty ∧ D.card = L.card ∧
        (hadamardMatrix1D q D L)ᴴ * hadamardMatrix1D q D L = 1) := rfl

@[simp, grind =] lemma isHadamardTriple1D_iff (q : ℕ) (D L : Finset ℤ) :
    IsHadamardTriple1D q D L ↔
      2 ≤ q ∧ D.Nonempty ∧ D.card = L.card ∧
        (hadamardMatrix1D q D L)ᴴ * hadamardMatrix1D q D L = 1 := Iff.rfl

private lemma inv_sqrt_nat_mul_self (n : ℕ) :
    (Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

private lemma conjTranspose_mul_hadamardMatrix1D_apply (q : ℕ) (D L : Finset ℤ) (l₁ l₂ : L) :
    ((hadamardMatrix1D q D L)ᴴ * hadamardMatrix1D q D L) l₁ l₂ =
      digitMask D (((l₁.1 : ℝ) - (l₂.1 : ℝ)) / (q : ℝ)) := by
  rw [Matrix.mul_apply, digitMask_def]
  simp_rw [conjTranspose_apply, hadamardMatrix1D_apply, star_mul', mul_mul_mul_comm, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, inv_sqrt_nat_mul_self]
  rw [← Finset.mul_sum]; congr 1
  have hterm : ∀ d : D,
      (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (d.1 : ℝ) * (l₁.1 : ℝ) / (q : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * (d.1 : ℝ) * (l₂.1 : ℝ) / (q : ℝ)) =
      Complex.exp (-(2 * Real.pi * Complex.I * (d.1 : ℝ) *
        (((l₁.1 : ℝ) - (l₂.1 : ℝ)) / (q : ℝ)))) :=
    fun d ↦ by
      rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
  simp_rw [hterm]
  exact (Finset.sum_coe_sort D fun d : ℤ ↦
    Complex.exp (-(2 * Real.pi * Complex.I * (d : ℝ) *
      (((l₁.1 : ℝ) - (l₂.1 : ℝ)) / (q : ℝ))))).trans
    (Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl)

theorem isHadamardTriple1D_iff_mul_conjTranspose_eq_one (q : ℕ) (D L : Finset ℤ) :
    IsHadamardTriple1D q D L ↔
      2 ≤ q ∧ D.Nonempty ∧ D.card = L.card ∧
        hadamardMatrix1D q D L * (hadamardMatrix1D q D L)ᴴ = 1 :=
  ⟨fun ⟨hq, hD, hc, hU⟩ ↦ ⟨hq, hD, hc,
    (Matrix.mul_eq_one_comm_of_equiv
      (Fintype.equivOfCardEq (by simp [hc]))).mp hU⟩,
   fun ⟨hq, hD, hc, hU⟩ ↦ ⟨hq, hD, hc,
    (Matrix.mul_eq_one_comm_of_equiv
      (Fintype.equivOfCardEq (by simp [hc]))).mp hU⟩⟩

theorem isHadamardTriple1D_iff_digitMask_sub_eq_zero (q : ℕ) (D L : Finset ℤ) :
    IsHadamardTriple1D q D L ↔
      2 ≤ q ∧ D.Nonempty ∧ D.card = L.card ∧
        ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ →
          digitMask D (((l₁ : ℝ) - (l₂ : ℝ)) / (q : ℝ)) = 0 := by
  rw [isHadamardTriple1D_iff]
  refine ⟨fun ⟨hq, hD, hc, hU⟩ ↦ ⟨hq, hD, hc, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩,
    fun ⟨hq, hD, hc, hm⟩ ↦ ⟨hq, hD, hc, ?_⟩⟩
  · have h12 := congrFun (congrFun hU ⟨l₁, hl₁⟩) ⟨l₂, hl₂⟩
    rwa [conjTranspose_mul_hadamardMatrix1D_apply,
      Matrix.one_apply_ne (fun heq ↦ hne (congrArg Subtype.val heq))] at h12
  · ext l₁ l₂; rw [conjTranspose_mul_hadamardMatrix1D_apply]
    by_cases heq : l₁ = l₂
    · subst heq; simp [digitMask_zero hD]
    · rw [Matrix.one_apply_ne heq]
      exact hm l₁.1 l₁.2 l₂.1 l₂.2 (fun hv ↦ heq (Subtype.ext hv))

theorem IsHadamardTriple1D.two_le {q : ℕ} {D L : Finset ℤ} (h : IsHadamardTriple1D q D L) :
    2 ≤ q := h.1
theorem IsHadamardTriple1D.nonempty_left {q : ℕ} {D L : Finset ℤ} (h : IsHadamardTriple1D q D L) :
    D.Nonempty := h.2.1
theorem IsHadamardTriple1D.card_eq {q : ℕ} {D L : Finset ℤ} (h : IsHadamardTriple1D q D L) :
    D.card = L.card := h.2.2.1
theorem IsHadamardTriple1D.nonempty_right {q : ℕ} {D L : Finset ℤ} (h : IsHadamardTriple1D q D L) :
    L.Nonempty := Finset.card_pos.mp (h.card_eq ▸ h.nonempty_left.card_pos)

/-- Elements of $L$ in a Hadamard triple $(q, D, L)$ are pairwise incongruent modulo $q$. -/
theorem IsHadamardTriple1D.injOn_emod {q : ℕ} {D L : Finset ℤ} (h : IsHadamardTriple1D q D L) :
    (L : Set ℤ).InjOn (· % (q : ℤ)) := by
  intro l₁ hl₁ l₂ hl₂ hmod
  by_contra hne
  have hz := ((isHadamardTriple1D_iff_digitMask_sub_eq_zero q D L).mp h).2.2.2 l₁ hl₁ l₂ hl₂ hne
  have hdvd : (q : ℤ) ∣ (l₁ - l₂) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
  obtain ⟨k, hk⟩ := hdvd
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.two_le; omega)
  have hdiv : ((l₁ : ℝ) - (l₂ : ℝ)) / (q : ℝ) = (k : ℝ) := by
    have hkR : (l₁ : ℝ) - (l₂ : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
    rw [hkR, mul_div_cancel_left₀ _ hq_ne]
  rw [hdiv, digitMask_int h.nonempty_left] at hz
  exact one_ne_zero hz

/-- Transpose duality: if $(q, D, L)$ is a Hadamard triple, so is $(q, L, D)$. -/
theorem IsHadamardTriple1D.symm {q : ℕ} {D L : Finset ℤ} (h : IsHadamardTriple1D q D L) :
    IsHadamardTriple1D q L D := by
  obtain ⟨hq, hD, hc, hU⟩ := h
  have hmul : hadamardMatrix1D q D L * (hadamardMatrix1D q D L)ᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv
      (Fintype.equivOfCardEq (by simp [hc]))).mp hU
  refine ⟨hq, Finset.card_pos.mp (hc ▸ hD.card_pos), hc.symm, ?_⟩
  ext d₁ d₂
  have hd := congrFun (congrFun hmul d₂) d₁
  change ((hadamardMatrix1D q L D)ᴴ * hadamardMatrix1D q L D) d₁ d₂ = (1 : Matrix D D ℂ) d₁ d₂
  rw [Matrix.mul_apply]
  change (∑ l : L, hadamardMatrix1D q D L d₂ l * (hadamardMatrix1D q D L)ᴴ l d₁) =
      (1 : Matrix D D ℂ) d₂ d₁ at hd
  have hsum_eq : (∑ l : L, (hadamardMatrix1D q L D)ᴴ d₁ l * hadamardMatrix1D q L D l d₂) =
      ∑ l : L, hadamardMatrix1D q D L d₂ l * (hadamardMatrix1D q D L)ᴴ l d₁ := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [conjTranspose_apply, hadamardMatrix1D_apply, hc]
    ring_nf
  rw [hsum_eq, hd]
  by_cases heq : d₁ = d₂
  · subst heq; simp
  · rw [Matrix.one_apply_ne (Ne.symm heq), Matrix.one_apply_ne heq]

/-- Elements of $D$ in a Hadamard triple $(q, D, L)$ are pairwise incongruent modulo $q$. -/
theorem IsHadamardTriple1D.injOn_emod_left {q : ℕ} {D L : Finset ℤ}
    (h : IsHadamardTriple1D q D L) : (D : Set ℤ).InjOn (· % (q : ℤ)) :=
  h.symm.injOn_emod

/-- Integer dilation $t L = \{t \ell : \ell \in L\}$ of a finite integer set $L$. -/
def intScaleFinset (t : ℤ) (L : Finset ℤ) : Finset ℤ := L.image (t * ·)

lemma intScaleFinset_def (t : ℤ) (L : Finset ℤ) : intScaleFinset t L = L.image (t * ·) := rfl

@[simp] theorem intScaleFinset_one (L : Finset ℤ) : intScaleFinset 1 L = L := by
  ext x; simp [intScaleFinset_def]

theorem card_intScaleFinset_of_ne_zero {t : ℤ} (ht : t ≠ 0) (L : Finset ℤ) :
    (intScaleFinset t L).card = L.card :=
  Finset.card_image_of_injective L (mul_right_injective₀ ht)

/-- Multiplier set $\mathcal{T} = \{t \in \mathbb{Z} : (q, D, tL) \text{ is a Hadamard triple}\}$.
-/
def hadamardMultipliers (q : ℕ) (D L : Finset ℤ) : Set ℤ :=
  {t : ℤ | IsHadamardTriple1D q D (intScaleFinset t L)}

lemma hadamardMultipliers_def (q : ℕ) (D L : Finset ℤ) :
    hadamardMultipliers q D L = {t : ℤ | IsHadamardTriple1D q D (intScaleFinset t L)} := rfl

@[simp, grind =] lemma mem_hadamardMultipliers_iff {q : ℕ} {D L : Finset ℤ} {t : ℤ} :
    t ∈ hadamardMultipliers q D L ↔ IsHadamardTriple1D q D (intScaleFinset t L) := Iff.rfl

theorem one_mem_hadamardMultipliers {q : ℕ} {D L : Finset ℤ} (h : IsHadamardTriple1D q D L) :
    (1 : ℤ) ∈ hadamardMultipliers q D L := by
  simpa [mem_hadamardMultipliers_iff] using h

theorem zero_notMem_hadamardMultipliers {q : ℕ} {D L : Finset ℤ} (hcard : 2 ≤ D.card) :
    (0 : ℤ) ∉ hadamardMultipliers q D L := by
  intro h0
  have hc := h0.card_eq
  have hle : (intScaleFinset 0 L).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb
    simp
  omega

theorem neg_mem_hadamardMultipliers_iff (q : ℕ) (D L : Finset ℤ) (t : ℤ) :
    -t ∈ hadamardMultipliers q D L ↔ t ∈ hadamardMultipliers q D L := by
  have himp : ∀ s : ℤ, s ∈ hadamardMultipliers q D L → -s ∈ hadamardMultipliers q D L := by
    intro s hs
    rw [mem_hadamardMultipliers_iff, isHadamardTriple1D_iff_digitMask_sub_eq_zero] at hs ⊢
    obtain ⟨hq, hD, hc, hm⟩ := hs
    have himg : intScaleFinset (-s) L = (intScaleFinset s L).image Neg.neg := by
      ext x; simp [intScaleFinset_def, neg_mul]
    refine ⟨hq, hD, ?_, fun a ha b hb hne ↦ ?_⟩
    · rw [himg, Finset.card_image_of_injective _ neg_injective]; exact hc
    · rw [himg] at ha hb
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      have hne' : a' ≠ b' := fun heq ↦ hne (congrArg Neg.neg heq)
      have hz := hm b' hb' a' ha' hne'.symm
      convert hz using 2; push_cast; ring
  exact ⟨fun h ↦ neg_neg t ▸ himp (-t) h, himp t⟩

theorem hadamardMultipliers_neg (q : ℕ) (D L : Finset ℤ) :
    -hadamardMultipliers q D L = hadamardMultipliers q D L := by
  ext t; exact neg_mem_hadamardMultipliers_iff q D L t

/-- Pairwise equivalence `(i) ↔ (ii)` of Hadamard unitarity and reduction modulo $q$. -/
theorem isHadamardTriple1D_iff_injOn_emod_and_image_emod {q : ℕ} (hq : 2 ≤ q) {D L : Finset ℤ}
    (hD : D.Nonempty) (hcard : D.card = L.card) :
    IsHadamardTriple1D q D L ↔
      (L : Set ℤ).InjOn (· % (q : ℤ)) ∧ IsHadamardTriple1D q D (L.image (· % (q : ℤ))) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro h
    have hinj := h.injOn_emod
    refine ⟨hinj, (isHadamardTriple1D_iff_digitMask_sub_eq_zero q D _).mpr
      ⟨hq, hD, hcard.trans (Finset.card_image_of_injOn hinj).symm, fun a ha b hb hne ↦ ?_⟩⟩
    obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l₂, hl₂, rfl⟩ := Finset.mem_image.mp hb
    have hlne : l₁ ≠ l₂ := fun heq ↦ hne (congrArg (· % (q : ℤ)) heq)
    have hz := ((isHadamardTriple1D_iff_digitMask_sub_eq_zero q D L).mp h).2.2.2 l₁ hl₁ l₂ hl₂ hlne
    have hmod_diff : ((l₁ % (q : ℤ) : ℤ) - (l₂ % (q : ℤ) : ℤ)) =
        (l₁ - l₂) + (q : ℤ) * (-(l₁ / (q : ℤ)) + l₂ / (q : ℤ)) := by
      have h1 := Int.emod_add_mul_ediv l₁ (q : ℤ)
      have h2 := Int.emod_add_mul_ediv l₂ (q : ℤ)
      linarith
    have hreal : (((l₁ % (q : ℤ) : ℤ) : ℝ) - ((l₂ % (q : ℤ) : ℤ) : ℝ)) / (q : ℝ) =
        ((l₁ : ℝ) - (l₂ : ℝ)) / (q : ℝ) + ((-(l₁ / (q : ℤ)) + l₂ / (q : ℤ) : ℤ) : ℝ) := by
      have hcast : (((l₁ % (q : ℤ) : ℤ) : ℝ) - ((l₂ % (q : ℤ) : ℤ) : ℝ)) =
          ((l₁ : ℝ) - (l₂ : ℝ)) + (q : ℝ) * ((-(l₁ / (q : ℤ)) + l₂ / (q : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hmod_diff
      rw [hcast, add_div, mul_div_cancel_left₀ _ hq_ne]
    rw [hreal, digitMask_add_int]; exact hz
  · rintro ⟨hinj, hmod⟩
    refine (isHadamardTriple1D_iff_digitMask_sub_eq_zero q D L).mpr
      ⟨hq, hD, hcard, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
    have hne_mod : l₁ % (q : ℤ) ≠ l₂ % (q : ℤ) := fun heq ↦ hne (hinj hl₁ hl₂ heq)
    have hz := ((isHadamardTriple1D_iff_digitMask_sub_eq_zero q D _).mp hmod).2.2.2
      (l₁ % (q : ℤ)) (Finset.mem_image_of_mem _ hl₁)
      (l₂ % (q : ℤ)) (Finset.mem_image_of_mem _ hl₂) hne_mod
    have hmod_diff : (l₁ - l₂ : ℤ) =
        (l₁ % (q : ℤ) - l₂ % (q : ℤ)) + (q : ℤ) * (l₁ / (q : ℤ) - l₂ / (q : ℤ)) := by
      have h1 := Int.emod_add_mul_ediv l₁ (q : ℤ)
      have h2 := Int.emod_add_mul_ediv l₂ (q : ℤ)
      linarith
    have hreal : ((l₁ : ℝ) - (l₂ : ℝ)) / (q : ℝ) =
        (((l₁ % (q : ℤ) : ℤ) : ℝ) - ((l₂ % (q : ℤ) : ℤ) : ℝ)) / (q : ℝ) +
          ((l₁ / (q : ℤ) - l₂ / (q : ℤ) : ℤ) : ℝ) := by
      have hcast : ((l₁ : ℝ) - (l₂ : ℝ)) =
          (((l₁ % (q : ℤ) : ℤ) : ℝ) - ((l₂ % (q : ℤ) : ℤ) : ℝ)) +
            (q : ℝ) * ((l₁ / (q : ℤ) - l₂ / (q : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hmod_diff
      rw [hcast, add_div, mul_div_cancel_left₀ _ hq_ne]
    rw [hreal, digitMask_add_int]; exact hz

/-- Pairwise equivalence `(i) ↔ (iv)` between Hadamard unitarity and the mask Parseval identity
$\sum_{\ell \in L} |m_D((\xi + \ell)/q)|^2 = 1$. -/
theorem isHadamardTriple1D_iff_sum_norm_digitMask_sq_eq_one {q : ℕ} (hq : 2 ≤ q) {D L : Finset ℤ}
    (hD : D.Nonempty) (hcard : D.card = L.card) :
    IsHadamardTriple1D q D L ↔
      ∀ ξ : ℝ, ∑ l ∈ L, ‖digitMask D ((ξ + (l : ℝ)) / (q : ℝ))‖ ^ 2 = 1 := by
  constructor
  · intro h ξ
    let H := hadamardMatrix1D q D L
    have hHH : H * Hᴴ = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv
        (Fintype.equivOfCardEq (by simp [hcard]))).mp h.2.2.2
    let v : D → ℂ := fun d ↦ (Real.sqrt D.card : ℂ)⁻¹ *
      Complex.exp (-(2 * Real.pi * Complex.I * (d.1 : ℝ) * (ξ / (q : ℝ))))
    have hf (l : L) : digitMask D ((ξ + (l.1 : ℝ)) / (q : ℝ)) = ∑ d : D, v d * star (H d l) := by
      rw [digitMask_def, ← Finset.sum_coe_sort D, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [v, H, hadamardMatrix1D_apply, star_mul', star_inv₀, Complex.star_def,
        Complex.conj_ofReal, ← Complex.exp_conj]
      rw [mul_mul_mul_comm, inv_sqrt_nat_mul_self, ← Complex.exp_add]
      congr 2
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [← Finset.sum_coe_sort L]
    refine Complex.ofReal_injective ?_; push_cast
    have hsum : ∑ l : L, ((‖digitMask D ((ξ + (l.1 : ℝ)) / (q : ℝ))‖ : ℂ) ^ 2) =
        ∑ d₁ : D, ∑ d₂ : D, v d₁ * star (v d₂) * (H * Hᴴ) d₂ d₁ := by
      trans ∑ l : L, ∑ d₁ : D, ∑ d₂ : D, v d₁ * star (v d₂) * (H d₂ l * Hᴴ l d₁)
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
          ← Complex.star_def, hf l, star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
        simp only [conjTranspose_apply, star_mul', star_star]; ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
    rw [hsum, hHH]
    trans ∑ _d₁ : D, (D.card : ℂ)⁻¹
    · refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.sum_eq_single d₁ (fun _ _ hne ↦ by simp [Matrix.one_apply_ne hne])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simp only [Matrix.one_apply_eq, mul_one, v, star_mul', star_inv₀, Complex.star_def,
        Complex.conj_ofReal, ← Complex.exp_conj]
      rw [mul_mul_mul_comm, inv_sqrt_nat_mul_self, ← Complex.exp_add]
      have hexp0 : -(2 * (Real.pi : ℂ) * Complex.I * (d₁.1 : ℝ) * (ξ / (q : ℝ))) +
          starRingEnd ℂ (-(2 * Real.pi * Complex.I * (d₁.1 : ℝ) * (ξ / (q : ℝ)))) = 0 := by
        simp only [map_neg, map_mul, map_ofNat, map_div₀, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hexp0, Complex.exp_zero, mul_one]
    · simp [hD.card_pos.ne']
  · intro hsum
    refine (isHadamardTriple1D_iff_digitMask_sub_eq_zero q D L).mpr
      ⟨hq, hD, hcard, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
    have h1 := hsum (-(l₂ : ℝ))
    have hsub_pair : ({l₂, l₁} : Finset ℤ) ⊆ L := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub_pair (fun _ _ _ ↦ sq_nonneg _)
      (f := fun l : ℤ ↦ ‖digitMask D ((-((l₂ : ℝ)) + (l : ℝ)) / (q : ℝ))‖ ^ 2)
    rw [Finset.sum_pair hne.symm, h1] at hle
    have hl2 : ‖digitMask D ((-((l₂ : ℝ)) + (l₂ : ℝ)) / (q : ℝ))‖ ^ 2 = 1 := by
      simp [digitMask_zero hD]
    have hsq0 : ‖digitMask D ((-((l₂ : ℝ)) + (l₁ : ℝ)) / (q : ℝ))‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    rw [show -((l₂ : ℝ)) + (l₁ : ℝ) = (l₁ : ℝ) - (l₂ : ℝ) by ring] at hsq0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Pairwise equivalence `(iii) ↔ (iv)` between spectrality of $L$ for $\delta_{q^{-1} D}$ and
the mask Parseval identity. -/
theorem isSpectrum_scaledDigitFinset_one_iff_sum_norm_digitMask_sq_eq_one {q : ℕ} (hq : 2 ≤ q)
    {D L : Finset ℤ} (hD : D.Nonempty) :
    IsSpectrum (uniformFinsetMeasure (scaledDigitFinset q D 1)) (((↑) : ℤ → ℝ) '' (L : Set ℤ)) ↔
      ∀ ξ : ℝ, ∑ l ∈ L, ‖digitMask D ((ξ + (l : ℝ)) / (q : ℝ))‖ ^ 2 = 1 := by
  have := isProbabilityMeasure_uniformFinsetMeasure
    (nonempty_scaledDigitFinset_iff.mpr hD : (scaledDigitFinset q D 1).Nonempty)
  have hq0 : q ≠ 0 := by omega
  rw [isSpectrum_iff_parsevalSum_eq_one]
  refine forall_congr' fun ξ ↦ ?_
  rw [← Finset.coe_image, parsevalSum_eq_sum_of_finset,
    Finset.sum_image (fun _ _ _ _ h ↦ Int.cast_injective h)]
  have hsum : (∑ l ∈ L, ‖fourierTransform (uniformFinsetMeasure (scaledDigitFinset q D 1))
        (ξ + (l : ℝ))‖ ^ 2) =
      ∑ l ∈ L, ‖digitMask D ((ξ + (l : ℝ)) / (q : ℝ))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [fourierTransform_uniformFinsetMeasure_scaledDigitFinset hq0, pow_one]
  rw [hsum]

/-- Pairwise equivalence `(i) ↔ (iii)`: $(q, D, L)$ is a Hadamard triple if and only if $L$ is a
spectrum of $\delta_{q^{-1} D}$. -/
theorem isHadamardTriple1D_iff_isSpectrum_scaledDigitFinset_one {q : ℕ} (hq : 2 ≤ q)
    {D L : Finset ℤ} (hD : D.Nonempty) (hcard : D.card = L.card) :
    IsHadamardTriple1D q D L ↔
      IsSpectrum (uniformFinsetMeasure (scaledDigitFinset q D 1))
        (((↑) : ℤ → ℝ) '' (L : Set ℤ)) :=
  (isHadamardTriple1D_iff_sum_norm_digitMask_sq_eq_one hq hD hcard).trans
    (isSpectrum_scaledDigitFinset_one_iff_sum_norm_digitMask_sq_eq_one hq hD).symm

/-- **Four-way characterization of one-dimensional Hadamard triples**: for $q \ge 2$ and nonempty
$D, L \subseteq \mathbb{Z}$ with $\#D = \#L$, the following are equivalent:
1. $(q, D, L)$ is a Hadamard triple;
2. elements of $L$ are distinct modulo $q$, and $(q, D, L \bmod q)$ is a Hadamard triple;
3. $L$ is a spectrum of $\delta_{q^{-1} D}$;
4. $\sum_{\ell \in L} |m_D((\xi + \ell)/q)|^2 = 1$ for all $\xi \in \mathbb{R}$. -/
theorem isHadamardTriple1D_tfae {q : ℕ} (hq : 2 ≤ q) {D L : Finset ℤ}
    (hD : D.Nonempty) (hcard : D.card = L.card) :
    List.TFAE
      [IsHadamardTriple1D q D L,
       (L : Set ℤ).InjOn (· % (q : ℤ)) ∧ IsHadamardTriple1D q D (L.image (· % (q : ℤ))),
       IsSpectrum (uniformFinsetMeasure (scaledDigitFinset q D 1))
         (((↑) : ℤ → ℝ) '' (L : Set ℤ)),
       ∀ ξ : ℝ, ∑ l ∈ L, ‖digitMask D ((ξ + (l : ℝ)) / (q : ℝ))‖ ^ 2 = 1] := by
  tfae_have 1 ↔ 2 := isHadamardTriple1D_iff_injOn_emod_and_image_emod hq hD hcard
  tfae_have 1 ↔ 4 := isHadamardTriple1D_iff_sum_norm_digitMask_sq_eq_one hq hD hcard
  tfae_have 3 ↔ 4 := isSpectrum_scaledDigitFinset_one_iff_sum_norm_digitMask_sq_eq_one hq hD
  tfae_finish

/-! ### 2. Partial-Convolution Tower Spectra, Tail Spectrality, and Benchmarks -/

/-- Iterated base-$q$ frequency sumset $L + qL + \dots + q^{n-1}L$ (`{0}` at $n = 0$). -/
def digitSumFinset (q : ℕ) (L : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | n + 1 => L.biUnion fun l ↦ (digitSumFinset q L n).image fun s ↦ l + (q : ℤ) * s

@[simp] theorem digitSumFinset_zero (q : ℕ) (L : Finset ℤ) :
    digitSumFinset q L 0 = {0} := rfl

theorem digitSumFinset_succ (q : ℕ) (L : Finset ℤ) (n : ℕ) :
    digitSumFinset q L (n + 1) =
      L.biUnion fun l ↦ (digitSumFinset q L n).image fun s ↦ l + (q : ℤ) * s := rfl

@[simp] theorem digitSumFinset_one (q : ℕ) (L : Finset ℤ) : digitSumFinset q L 1 = L := by
  ext x; simp [digitSumFinset_succ]

private lemma injOn_add_mul_digitSumFinset {q : ℕ} (hq : q ≠ 0) {L : Finset ℤ}
    (hinj : (L : Set ℤ).InjOn (· % (q : ℤ))) (n : ℕ) :
    ∀ l₁ ∈ L, ∀ s₁ ∈ digitSumFinset q L n, ∀ l₂ ∈ L, ∀ s₂ ∈ digitSumFinset q L n,
      l₁ + (q : ℤ) * s₁ = l₂ + (q : ℤ) * s₂ → l₁ = l₂ ∧ s₁ = s₂ := by
  intro l₁ hl₁ s₁ _ l₂ hl₂ s₂ _ heq
  have hmod : l₁ % (q : ℤ) = l₂ % (q : ℤ) := by
    have h1 : (l₁ + (q : ℤ) * s₁) % (q : ℤ) = (l₂ + (q : ℤ) * s₂) % (q : ℤ) :=
      congrArg (· % (q : ℤ)) heq
    simpa [Int.add_mul_emod_self_left] using h1
  have hl : l₁ = l₂ := hinj hl₁ hl₂ hmod
  subst hl
  exact ⟨rfl, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq) (add_left_cancel heq)⟩

theorem card_digitSumFinset {q : ℕ} {D L : Finset ℤ} (h : IsHadamardTriple1D q D L) (n : ℕ) :
    (digitSumFinset q L n).card = L.card ^ n := by
  have hq0 : q ≠ 0 := by have := h.two_le; omega
  have hinj := h.injOn_emod
  induction n with
  | zero => simp
  | succ n ih =>
    rw [digitSumFinset_succ]
    have hdisj : (L : Set ℤ).PairwiseDisjoint
        (fun l ↦ (digitSumFinset q L n).image fun s ↦ l + (q : ℤ) * s) := by
      intro l₁ hl₁ l₂ hl₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨s₂, hs₂, heq⟩ := Finset.mem_image.mp hz2
      exact hne (injOn_add_mul_digitSumFinset hq0 hinj n l₁ hl₁ s₁ hs₁ l₂ hl₂ s₂ hs₂ heq.symm).1
    rw [Finset.card_biUnion hdisj]
    have hcard_each : ∀ l ∈ L,
        ((digitSumFinset q L n).image fun s ↦ l + (q : ℤ) * s).card = L.card ^ n := fun l _ ↦ by
      rw [Finset.card_image_of_injective _ fun s₁ s₂ hs ↦
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq0) (add_left_cancel hs), ih]
    rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul, pow_succ']

theorem intScaleFinset_digitSumFinset (q : ℕ) (t : ℤ) (L : Finset ℤ) (n : ℕ) :
    intScaleFinset t (digitSumFinset q L n) =
      match n with
      | 0 => {0}
      | _ => digitSumFinset q (intScaleFinset t L) n := by
  induction n with
  | zero => ext x; simp [intScaleFinset_def]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      change intScaleFinset t (digitSumFinset q L (m + 2)) =
        digitSumFinset q (intScaleFinset t L) (m + 2)
      have ihm : intScaleFinset t (digitSumFinset q L (m + 1)) =
          digitSumFinset q (intScaleFinset t L) (m + 1) := ih
      rw [digitSumFinset_succ q L (m + 1), digitSumFinset_succ q (intScaleFinset t L) (m + 1),
        ← ihm]
      ext x
      simp only [intScaleFinset_def, Finset.mem_image, Finset.mem_biUnion]
      constructor
      · rintro ⟨_, ⟨l, hl, s, hs, rfl⟩, rfl⟩
        exact ⟨t * l, ⟨l, hl, rfl⟩, t * s, ⟨s, hs, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨l, hl, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨l + (q : ℤ) * s, ⟨l, hl, s, hs, rfl⟩, by ring⟩

/-- Finite-stage Parseval identity for $L + qL + \dots + q^{n-1} L$ against $\mu_n$. -/
theorem sum_digitSumFinset_norm_fourierTransform_partial_sq {q : ℕ} {D L : Finset ℤ}
    (h : IsHadamardTriple1D q D L) (n : ℕ) (ξ : ℝ) :
    ∑ a ∈ digitSumFinset q L n,
      ‖fourierTransform (selfSimilarPartialMeasure q D n) (ξ + (a : ℝ))‖ ^ 2 = 1 := by
  have hq0 : q ≠ 0 := by have := h.two_le; omega
  have hmask := (isHadamardTriple1D_iff_sum_norm_digitMask_sq_eq_one
    h.two_le h.nonempty_left h.card_eq).mp h
  induction n generalizing ξ with
  | zero => simp
  | succ n ih =>
    have hdisj : (L : Set ℤ).PairwiseDisjoint
        (fun l ↦ (digitSumFinset q L n).image fun s ↦ l + (q : ℤ) * s) := by
      intro l₁ hl₁ l₂ hl₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨s₂, hs₂, heq⟩ := Finset.mem_image.mp hz2
      exact hne (injOn_add_mul_digitSumFinset hq0 h.injOn_emod n
        l₁ hl₁ s₁ hs₁ l₂ hl₂ s₂ hs₂ heq.symm).1
    rw [digitSumFinset_succ, Finset.sum_biUnion hdisj]
    have hterm : ∀ l ∈ L,
        (∑ a ∈ (digitSumFinset q L n).image (fun s ↦ l + (q : ℤ) * s),
          ‖fourierTransform (selfSimilarPartialMeasure q D (n + 1)) (ξ + (a : ℝ))‖ ^ 2) =
        ‖digitMask D ((ξ + (l : ℝ)) / (q : ℝ))‖ ^ 2 := fun l _ ↦ by
      rw [Finset.sum_image (fun s₁ _ s₂ _ hs ↦
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq0) (add_left_cancel hs))]
      have hfactor : ∀ s ∈ digitSumFinset q L n,
          ‖fourierTransform (selfSimilarPartialMeasure q D (n + 1))
              (ξ + ((l + (q : ℤ) * s : ℤ) : ℝ))‖ ^ 2 =
            ‖digitMask D ((ξ + (l : ℝ)) / (q : ℝ))‖ ^ 2 *
              ‖fourierTransform (selfSimilarPartialMeasure q D n)
                ((ξ + (l : ℝ)) / (q : ℝ) + (s : ℝ))‖ ^ 2 := fun s _ ↦ by
        rw [fourierTransform_selfSimilarPartialMeasure_range hq0 D (n + 1),
          Finset.prod_range_succ', Nat.zero_add, mul_comm _ (digitMask D _),
          norm_mul, mul_pow]
        congr 1
        · congr 2
          have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
          have hsplit : (ξ + ((l + (q : ℤ) * s : ℤ) : ℝ)) / (q : ℝ) ^ 1 =
              (ξ + (l : ℝ)) / (q : ℝ) + (s : ℝ) := by
            push_cast; rw [pow_one]; field_simp [hq_ne]; ring
          rw [hsplit, digitMask_add_int]
        · congr 2
          rw [fourierTransform_selfSimilarPartialMeasure_range hq0 D n]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          congr 1
          have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
          push_cast; rw [pow_succ', ← div_div]; congr 1; field_simp [hq_ne]; ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, ih ((ξ + (l : ℝ)) / (q : ℝ)), mul_one]
    rw [Finset.sum_congr rfl hterm, hmask ξ]

/-- If $(q, D, L)$ is a Hadamard triple, then $L + qL + \dots + q^{n-1}L$ is a spectrum of the
partial convolution $\mu_n$. -/
theorem isSpectrum_selfSimilarPartialMeasure_digitSumFinset {q : ℕ} {D L : Finset ℤ}
    (h : IsHadamardTriple1D q D L) (n : ℕ) :
    IsSpectrum (selfSimilarPartialMeasure q D n)
      (((↑) : ℤ → ℝ) '' (digitSumFinset q L n : Set ℤ)) := by
  have := isProbabilityMeasure_selfSimilarPartialMeasure q h.nonempty_left n
  rw [isSpectrum_iff_parsevalSum_eq_one]
  intro ξ
  rw [← Finset.coe_image, parsevalSum_eq_sum_of_finset,
    Finset.sum_image (fun _ _ _ _ heq ↦ Int.cast_injective heq)]
  exact sum_digitSumFinset_norm_fourierTransform_partial_sq h n ξ

/-- For every multiplier $t \in \mathcal{T}$ and every $n \in \mathbb{N}$,
$t(L + qL + \dots + q^{n-1} L)$ is a spectrum of $\mu_n$. -/
theorem isSpectrum_selfSimilarPartialMeasure_intScale_digitSumFinset {q : ℕ} {D L : Finset ℤ}
    {t : ℤ} (ht : t ∈ hadamardMultipliers q D L) (n : ℕ) :
    IsSpectrum (selfSimilarPartialMeasure q D n)
      (((↑) : ℤ → ℝ) '' (intScaleFinset t (digitSumFinset q L n) : Set ℤ)) := by
  cases n with
  | zero =>
    have h0 : intScaleFinset t (digitSumFinset q L 0) = digitSumFinset q (intScaleFinset t L) 0 :=
      intScaleFinset_digitSumFinset q t L 0
    rw [h0]
    exact isSpectrum_selfSimilarPartialMeasure_digitSumFinset ht 0
  | succ m =>
    have hm : intScaleFinset t (digitSumFinset q L (m + 1)) =
        digitSumFinset q (intScaleFinset t L) (m + 1) :=
      intScaleFinset_digitSumFinset q t L (m + 1)
    rw [hm]
    exact isSpectrum_selfSimilarPartialMeasure_digitSumFinset ht (m + 1)

private def partialSupportFinset (q : ℕ) (D : Finset ℤ) : ℕ → Finset ℝ
  | 0 => {0}
  | n + 1 => (partialSupportFinset q D n).biUnion fun x ↦
      (scaledDigitFinset q D (n + 1)).image fun y ↦ x + y

private lemma selfSimilarPartialMeasure_compl_partialSupportFinset (q : ℕ) {D : Finset ℤ}
    (hD : D.Nonempty) (n : ℕ) :
    selfSimilarPartialMeasure q D n ((partialSupportFinset q D n : Set ℝ)ᶜ) = 0 := by
  induction n with
  | zero =>
    rw [selfSimilarPartialMeasure_zero, partialSupportFinset, Finset.coe_singleton,
      Measure.dirac_apply' _ (MeasurableSet.compl (measurableSet_singleton 0))]
    simp
  | succ n ih =>
    have := isProbabilityMeasure_selfSimilarPartialMeasure q hD n
    have := isProbabilityMeasure_uniformFinsetMeasure
      (nonempty_scaledDigitFinset_iff.mpr hD : (scaledDigitFinset q D (n + 1)).Nonempty)
    rw [selfSimilarPartialMeasure_succ, Measure.conv,
      Measure.map_apply measurable_add (partialSupportFinset q D (n + 1)).measurableSet.compl]
    have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' ((partialSupportFinset q D (n + 1) : Set ℝ)ᶜ) ⊆
        (partialSupportFinset q D n : Set ℝ)ᶜ ×ˢ Set.univ ∪
          Set.univ ×ˢ (scaledDigitFinset q D (n + 1) : Set ℝ)ᶜ := by
      rintro ⟨x, y⟩ hxy
      rw [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe] at hxy
      by_cases hx : x ∈ partialSupportFinset q D n
      · right; refine ⟨Set.mem_univ _, fun hy ↦ hxy ?_⟩
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
      · left; exact ⟨hx, Set.mem_univ _⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, ih, zero_mul]
    · have h0 : uniformFinsetMeasure (scaledDigitFinset q D (n + 1))
          ((scaledDigitFinset q D (n + 1) : Set ℝ)ᶜ) = 0 := by
        rw [uniformFinsetMeasure_def, ProbabilityTheory.uniformOn,
          ProbabilityTheory.cond_apply (scaledDigitFinset q D (n + 1)).measurableSet]
        simp
      rw [Measure.prod_prod, h0, mul_zero]

/-- Every spectrum of the partial self-similar measure $\mu_n$ ($D \neq \varnothing$) is finite,
since $L^2(\mu_n)$ is spanned by the point indicators of `partialSupportFinset q D n`. -/
theorem finite_of_isSpectrum_selfSimilarPartialMeasure {q : ℕ} {D : Finset ℤ} (hD : D.Nonempty)
    {n : ℕ} {Λ : Set ℝ} (h : IsSpectrum (selfSimilarPartialMeasure q D n) Λ) : Λ.Finite := by
  classical
  have := isProbabilityMeasure_selfSimilarPartialMeasure q hD n
  let μn := selfSimilarPartialMeasure q D n
  let F := partialSupportFinset q D n
  let indLp : F → Lp ℂ 2 μn := fun x ↦
    indicatorConstLp 2 (measurableSet_singleton x.1) (measure_ne_top μn _) (1 : ℂ)
  have hcoeff : ∀ x : F, (indLp x : ℝ → ℂ) =ᵐ[μn] Set.indicator {x.1} (fun _ ↦ (1 : ℂ)) :=
    fun x ↦ indicatorConstLp_coeFn
  have hae_supp : ∀ᵐ t ∂μn, t ∈ (F : Set ℝ) := by
    rw [ae_iff]; exact selfSimilarPartialMeasure_compl_partialSupportFinset q hD n
  have hV_top : ∀ g : Lp ℂ 2 μn, g ∈ Submodule.span ℂ (Set.range indLp) := by
    intro g
    let gsum : Lp ℂ 2 μn := ∑ x ∈ F.attach, ((g : ℝ → ℂ) x.1) • indLp x
    have hsum_ae : ∀ s : Finset F,
        ((∑ x ∈ s, ((g : ℝ → ℂ) x.1) • indLp x : Lp ℂ 2 μn) : ℝ → ℂ) =ᵐ[μn]
          fun t ↦ ∑ x ∈ s, ((g : ℝ → ℂ) x.1) * Set.indicator {x.1} (fun _ ↦ (1 : ℂ)) t := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 μn
      | @insert a s ha ihs =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (((g : ℝ → ℂ) a.1) • indLp a)
          (∑ x ∈ s, ((g : ℝ → ℂ) x.1) • indLp x),
          Lp.coeFn_smul ((g : ℝ → ℂ) a.1) (indLp a), hcoeff a, ihs] with
          t hadd hsmul ha_ind hs_ind
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, ha_ind, hs_ind,
          Finset.sum_insert ha]
    have hg_eq : g = gsum := by
      refine Lp.ext ?_
      filter_upwards [hae_supp, hsum_ae F.attach] with t ht hsum_t
      rw [hsum_t]
      have htF : (⟨t, ht⟩ : F) ∈ F.attach := Finset.mem_attach _ _
      rw [Finset.sum_eq_single ⟨t, ht⟩ (fun x _ hne ↦ by
          have hxne : t ≠ x.1 := fun htx ↦ hne (Subtype.ext htx.symm)
          simp [Set.indicator_of_notMem (show t ∉ ({x.1} : Set ℝ) from hxne)])
        (fun hmem ↦ (hmem htF).elim)]
      simp
    rw [hg_eq]
    exact Submodule.sum_mem _ fun x _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  have hli : LinearIndependent ℂ (fun l : Λ ↦ posExpLp μn l.1) := h.orthonormal.linearIndependent
  have hle : Set.range (fun l : Λ ↦ posExpLp μn l.1) ≤
      Submodule.span ℂ (Set.range indLp) :=
    fun g _ ↦ hV_top g
  have : Finite Λ :=
    hli.finite_of_le_span_finite (fun l : Λ ↦ posExpLp μn l.1) (Set.range indLp) hle
  exact Set.toFinite Λ

private lemma tendsto_fourierTransform_partial_sq {q : ℕ} (hq : 2 ≤ q) {D : Finset ℤ}
    (hD : D.Nonempty) (b : ℕ → ℕ) (hb_strict : StrictMono b) (ξ lam : ℝ) :
    Tendsto (fun j : ℕ ↦ ‖fourierTransform (selfSimilarPartialMeasure q D (b j))
        (ξ + lam)‖ ^ 2)
      atTop (𝓝 (‖fourierTransform (selfSimilarMeasure q D) (ξ + lam)‖ ^ 2)) := by
  have := isProbabilityMeasure_selfSimilarMeasure hq hD
  have hprob_part : ∀ n, IsProbabilityMeasure (selfSimilarPartialMeasure q D n) :=
    isProbabilityMeasure_selfSimilarPartialMeasure q hD
  let η : ℕ → Measure ℝ := fun k ↦ uniformFinsetMeasure (scaledDigitFinset q D (k + 1))
  have hη : ∀ k, IsProbabilityMeasure (η k) :=
    fun k ↦ isProbabilityMeasure_uniformFinsetMeasure (nonempty_scaledDigitFinset_iff.mpr hD)
  have hweak := (hasInfiniteConv_iff_tendsto (η := η) (μ := selfSimilarMeasure q D)).mp
    (hasInfiniteConv_selfSimilarMeasure hq hD)
  have hf_all : Tendsto
      (fun n : ℕ ↦ fourierTransform (selfSimilarPartialMeasure q D n) (ξ + lam))
      atTop (𝓝 (fourierTransform (selfSimilarMeasure q D) (ξ + lam))) := by
    have hcf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hweak
      (BoundedContinuousFunction.innerProbChar (-(2 * Real.pi * (ξ + lam))))
    simp only [← charFun_eq_integral_innerProbChar, Measure.coe_toProbabilityMeasure,
      ← fourierTransform_eq_charFun] at hcf
    exact hcf
  exact (((continuous_pow 2).comp continuous_norm).tendsto _).comp
    (hf_all.comp hb_strict.tendsto_atTop)

/-- **Limiting spectrality theorem for nested partial-convolution spectra**: if $q \ge 2$,
$b : \mathbb{N} \to \mathbb{N}$ is strictly increasing with $1 \le b_j$, $\Lambda_j \subseteq
\Lambda_{j+1}$ with $\Lambda_j$ a spectrum of $\mu_{b_j}$, and
$|\widehat{\mu}(q^{-b_j}\lambda)|^2 \ge c > 0$ uniformly over $j$ and $\lambda \in \Lambda_j$,
then $\bigcup_j \Lambda_j$ is a spectrum of $\mu_{q,D}$. -/
theorem isSpectrum_selfSimilarMeasure_iUnion {q : ℕ} (hq : 2 ≤ q) (D : Finset ℤ)
    (b : ℕ → ℕ) (hb_pos : ∀ j : ℕ, 1 ≤ b j) (hb_strict : StrictMono b)
    (Λseq : ℕ → Set ℝ) (hmono : ∀ j : ℕ, Λseq j ⊆ Λseq (j + 1))
    (hspec : ∀ j : ℕ, IsSpectrum (selfSimilarPartialMeasure q D (b j)) (Λseq j))
    (htail : ∃ c > 0, ∀ j : ℕ, ∀ lam ∈ Λseq j,
      c ≤ ‖fourierTransform (selfSimilarMeasure q D) (lam / (q : ℝ) ^ (b j))‖ ^ 2) :
    IsSpectrum (selfSimilarMeasure q D) (⋃ j : ℕ, Λseq j) := by
  classical
  have hD : D.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
    have hb0 : 1 ≤ b 0 := hb_pos 0
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b 0 ≠ 0)
    have hprob0 := (hspec 0).isProbabilityMeasure
    have hzero : selfSimilarPartialMeasure q ∅ (b 0) = 0 := by
      rw [hm, selfSimilarPartialMeasure_succ, uniformFinsetMeasure_def, scaledDigitFinset_def]
      simp
    have h1 := hprob0.measure_univ
    rw [hzero] at h1; simp at h1
  have := isProbabilityMeasure_selfSimilarMeasure hq hD
  have hprob_part : ∀ n, IsProbabilityMeasure (selfSimilarPartialMeasure q D n) :=
    isProbabilityMeasure_selfSimilarPartialMeasure q hD
  let Λ : Set ℝ := ⋃ j : ℕ, Λseq j
  have hΛmono : Monotone Λseq := monotone_nat_of_le_succ hmono
  have horth : Orthonormal ℂ (fun l : Λ ↦ posExpLp (selfSimilarMeasure q D) l.1) := by
    rw [orthonormal_posExpLp_iff_sub_subset_zeroSet]
    rintro x ⟨⟨lam₁, hlam₁, lam₂, hlam₂, rfl⟩, hx0⟩
    rw [mem_zeroSet_iff]
    obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp hlam₁
    obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp hlam₂
    let j := max j₁ j₂
    have hj₁' : lam₁ ∈ Λseq j := hΛmono (le_max_left j₁ j₂) hj₁
    have hj₂' : lam₂ ∈ Λseq j := hΛmono (le_max_right j₁ j₂) hj₂
    have hpart_zero : fourierTransform (selfSimilarPartialMeasure q D (b j)) (lam₁ - lam₂) = 0 :=
      (orthonormal_posExpLp_iff_sub_subset_zeroSet _ _).mp (hspec j).orthonormal
        ⟨Set.sub_mem_sub hj₁' hj₂', hx0⟩
    rw [fourierTransform_selfSimilarMeasure_eq_mul hq hD (b j), hpart_zero, zero_mul]
  rw [isSpectrum_iff_parsevalSum_eq_one]
  intro ξ
  have hle1 : parsevalSum (selfSimilarMeasure q D) Λ ξ ≤ 1 :=
    parsevalSum_le_one_of_orthonormal horth ξ
  have hsumm : Summable fun l : Λ ↦ ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2 :=
    summable_norm_fourierTransform_sq_of_orthonormal horth ξ
  obtain ⟨c, hc_pos, hc_bd⟩ := htail
  have huc := uniformContinuous_fourierTransform_selfSimilarMeasure hq hD
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (Real.sqrt c / 2)
    (half_pos (Real.sqrt_pos.mpr hc_pos))
  have hfin_stage : ∀ k : ℕ, (Λseq k).Finite := fun k ↦
    finite_of_isSpectrum_selfSimilarPartialMeasure hD (hspec k)
  let stageFinset : ℕ → Finset Λ := fun k ↦
    (hfin_stage k).toFinset.subtype (· ∈ Λ)
  have hmem_stage {k : ℕ} {l : Λ} : l ∈ stageFinset k ↔ l.1 ∈ Λseq k := by
    simp [stageFinset, (hfin_stage k).mem_toFinset]
  have hstage_mono : Monotone stageFinset := fun k₁ k₂ hk l hl ↦
    hmem_stage.mpr (hΛmono hk (hmem_stage.mp hl))
  have hstage_cov : ∀ l : Λ, ∃ k : ℕ, l ∈ stageFinset k := fun l ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp l.2
    exact ⟨k, hmem_stage.mpr hk⟩
  have htend_stage : Tendsto
      (fun k : ℕ ↦ ∑ l ∈ stageFinset k,
        ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2)
      atTop (𝓝 (parsevalSum (selfSimilarMeasure q D) Λ ξ)) := by
    rw [parsevalSum_def, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hsumm.hasSum ε hε)
    choose g hg using hstage_cov
    refine Filter.eventually_atTop.mpr ⟨F₀.sup g, fun k hk ↦ hF₀ (stageFinset k) ?_⟩
    exact fun l hl ↦ hstage_mono ((Finset.le_sup hl).trans hk) (hg l)
  have hstage_sum_eq (k : ℕ) (f : ℝ → ℝ) :
      (∑ l ∈ stageFinset k, f l.1) = ∑ lam ∈ (hfin_stage k).toFinset, f lam := by
    refine Finset.sum_bij (fun l _ ↦ l.1)
      (fun l hl ↦ (hfin_stage k).mem_toFinset.mpr (hmem_stage.mp hl))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun lam hlam ↦ ⟨⟨lam, Set.mem_iUnion.mpr ⟨k, (hfin_stage k).mem_toFinset.mp hlam⟩⟩,
        hmem_stage.mpr ((hfin_stage k).mem_toFinset.mp hlam), rfl⟩)
      (fun _ _ ↦ rfl)
  let c₁ : ℝ := c / 4
  have hc₁_pos : 0 < c₁ := by positivity
  have hge_stage : ∀ k : ℕ,
      1 ≤ (∑ l ∈ stageFinset k, ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2) +
        c₁⁻¹ * (parsevalSum (selfSimilarMeasure q D) Λ ξ -
          ∑ l ∈ stageFinset k, ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2) := by
    intro k
    let Fk := (hfin_stage k).toFinset
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    have hq_pow_tend : Tendsto (fun j : ℕ ↦ |ξ| / (q : ℝ) ^ (b j)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ |ξ| * ((q : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le)
          (inv_lt_one_of_one_lt₀ hq_gt1)).const_mul |ξ|
      have hcomp : Tendsto (fun j : ℕ ↦ |ξ| * ((q : ℝ)⁻¹) ^ (b j)) atTop (𝓝 0) :=
        ht.comp hb_strict.tendsto_atTop
      simpa only [div_eq_mul_inv, inv_pow] using hcomp
    have hev_delta : ∀ᶠ j in atTop, j ≥ k ∧ |ξ| / (q : ℝ) ^ (b j) < δ :=
      (eventually_ge_atTop k).and (hq_pow_tend.eventually (gt_mem_nhds hδ_pos))
    let rhs : ℕ → ℝ := fun j ↦
      (∑ lam ∈ Fk, ‖fourierTransform (selfSimilarPartialMeasure q D (b j)) (ξ + lam)‖ ^ 2) +
        c₁⁻¹ * (parsevalSum (selfSimilarMeasure q D) Λ ξ -
          ∑ l ∈ stageFinset k, ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2)
    have hge_ev : ∀ᶠ j in atTop, 1 ≤ rhs j := by
      filter_upwards [hev_delta] with j ⟨hjk, hξj⟩
      have hparseval_j :
          ∑ lam ∈ (hfin_stage j).toFinset,
            ‖fourierTransform (selfSimilarPartialMeasure q D (b j)) (ξ + lam)‖ ^ 2 = 1 := by
        have hpj := (isSpectrum_iff_parsevalSum_eq_one _ _).mp (hspec j) ξ
        rw [← (hfin_stage j).coe_toFinset, parsevalSum_eq_sum_of_finset] at hpj
        exact hpj
      have hsub_kj : Fk ⊆ (hfin_stage j).toFinset := fun lam hlam ↦
        (hfin_stage j).mem_toFinset.mpr (hΛmono hjk ((hfin_stage k).mem_toFinset.mp hlam))
      have hsplit_j := Finset.sum_sdiff hsub_kj
        (f := fun lam : ℝ ↦
          ‖fourierTransform (selfSimilarPartialMeasure q D (b j)) (ξ + lam)‖ ^ 2)
      rw [hparseval_j] at hsplit_j
      have htail_bound : ∀ lam ∈ (hfin_stage j).toFinset \ Fk,
          c₁ ≤ ‖fourierTransform (selfSimilarMeasure q D) ((ξ + lam) / (q : ℝ) ^ (b j))‖ ^ 2 := by
        intro lam hlam
        have hlam_j : lam ∈ Λseq j := (hfin_stage j).mem_toFinset.mp (Finset.mem_sdiff.mp hlam).1
        have hc_lam := hc_bd j lam hlam_j
        have hsqrt_le : Real.sqrt c ≤
            ‖fourierTransform (selfSimilarMeasure q D) (lam / (q : ℝ) ^ (b j))‖ := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt hc_lam
        have hdist : dist ((ξ + lam) / (q : ℝ) ^ (b j)) (lam / (q : ℝ) ^ (b j)) < δ := by
          rw [Real.dist_eq, show (ξ + lam) / (q : ℝ) ^ (b j) - lam / (q : ℝ) ^ (b j) =
              ξ / (q : ℝ) ^ (b j) by ring,
            abs_div, abs_of_nonneg (pow_nonneg hq_pos.le _)]
          exact hξj
        have hdiff := hδ hdist
        rw [dist_eq_norm] at hdiff
        have htri : Real.sqrt c / 2 ≤
            ‖fourierTransform (selfSimilarMeasure q D) ((ξ + lam) / (q : ℝ) ^ (b j))‖ := by
          have := norm_sub_norm_le
            (fourierTransform (selfSimilarMeasure q D) (lam / (q : ℝ) ^ (b j)))
            (fourierTransform (selfSimilarMeasure q D) ((ξ + lam) / (q : ℝ) ^ (b j)))
          rw [norm_sub_rev] at hdiff
          linarith
        have hsq : (Real.sqrt c / 2) ^ 2 ≤
            ‖fourierTransform (selfSimilarMeasure q D) ((ξ + lam) / (q : ℝ) ^ (b j))‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) htri 2
        have hc1_eq : (Real.sqrt c / 2) ^ 2 = c₁ := by
          rw [div_pow, Real.sq_sqrt hc_pos.le]; norm_num [c₁]
        exact hc1_eq ▸ hsq
      have hsdiff_le :
          ∑ lam ∈ (hfin_stage j).toFinset \ Fk,
            ‖fourierTransform (selfSimilarPartialMeasure q D (b j)) (ξ + lam)‖ ^ 2 ≤
          c₁⁻¹ * ∑ lam ∈ (hfin_stage j).toFinset \ Fk,
            ‖fourierTransform (selfSimilarMeasure q D) (ξ + lam)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun lam hlam ↦ ?_
        rw [fourierTransform_selfSimilarMeasure_eq_mul hq hD (b j) (ξ + lam), norm_mul, mul_pow,
          mul_comm c₁⁻¹ _, le_mul_inv_iff₀ hc₁_pos]
        exact mul_le_mul_of_nonneg_left (htail_bound lam hlam) (sq_nonneg _)
      have heq_diff : (∑ lam ∈ (hfin_stage j).toFinset \ Fk,
            ‖fourierTransform (selfSimilarMeasure q D) (ξ + lam)‖ ^ 2) =
          ∑ l ∈ stageFinset j \ stageFinset k,
            ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2 := by
        have hsplit1 : (∑ lam ∈ (hfin_stage j).toFinset \ Fk,
              ‖fourierTransform (selfSimilarMeasure q D) (ξ + lam)‖ ^ 2) +
            (∑ lam ∈ Fk, ‖fourierTransform (selfSimilarMeasure q D) (ξ + lam)‖ ^ 2) =
            ∑ lam ∈ (hfin_stage j).toFinset,
              ‖fourierTransform (selfSimilarMeasure q D) (ξ + lam)‖ ^ 2 :=
          Finset.sum_sdiff hsub_kj
        have hsplit2 : (∑ l ∈ stageFinset j \ stageFinset k,
              ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2) +
            (∑ l ∈ stageFinset k, ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2) =
            ∑ l ∈ stageFinset j,
              ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2 :=
          Finset.sum_sdiff (hstage_mono hjk)
        rw [hstage_sum_eq k (fun lam ↦ ‖fourierTransform (selfSimilarMeasure q D) (ξ + lam)‖ ^ 2),
          hstage_sum_eq j (fun lam ↦ ‖fourierTransform (selfSimilarMeasure q D) (ξ + lam)‖ ^ 2)]
          at hsplit2
        linarith
      have hfin_le : (∑ l ∈ stageFinset j \ stageFinset k,
            ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2) ≤
          parsevalSum (selfSimilarMeasure q D) Λ ξ -
            ∑ l ∈ stageFinset k, ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2 := by
        have htot : (∑ l ∈ stageFinset j,
              ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2) ≤
            parsevalSum (selfSimilarMeasure q D) Λ ξ :=
          hsumm.sum_le_tsum (stageFinset j) fun _ _ ↦ sq_nonneg _
        have hsplit := Finset.sum_sdiff (hstage_mono hjk)
          (f := fun l : Λ ↦ ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2)
        linarith
      have hterm2 := hsdiff_le.trans
        (mul_le_mul_of_nonneg_left (heq_diff.trans_le hfin_le) (inv_nonneg.mpr hc₁_pos.le))
      dsimp only [rhs]
      linarith
    have htend_rhs : Tendsto rhs atTop (𝓝
        ((∑ l ∈ stageFinset k, ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2) +
          c₁⁻¹ * (parsevalSum (selfSimilarMeasure q D) Λ ξ -
            ∑ l ∈ stageFinset k, ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2))) := by
      have hsum_lim : Tendsto (fun j : ℕ ↦ ∑ lam ∈ Fk,
            ‖fourierTransform (selfSimilarPartialMeasure q D (b j)) (ξ + lam)‖ ^ 2)
          atTop (𝓝 (∑ lam ∈ Fk, ‖fourierTransform (selfSimilarMeasure q D) (ξ + lam)‖ ^ 2)) :=
        tendsto_finsetSum Fk fun lam _ ↦
          tendsto_fourierTransform_partial_sq hq hD b hb_strict ξ lam
      rw [← hstage_sum_eq k (fun lam ↦ ‖fourierTransform (selfSimilarMeasure q D) (ξ + lam)‖ ^ 2)]
        at hsum_lim
      exact hsum_lim.add tendsto_const_nhds
    exact ge_of_tendsto htend_rhs hge_ev
  have htend_rhs_k : Tendsto
      (fun k : ℕ ↦ (∑ l ∈ stageFinset k,
          ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2) +
        c₁⁻¹ * (parsevalSum (selfSimilarMeasure q D) Λ ξ -
          ∑ l ∈ stageFinset k, ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2))
      atTop (𝓝 (parsevalSum (selfSimilarMeasure q D) Λ ξ)) := by
    have hdiff : Tendsto (fun k : ℕ ↦
        c₁⁻¹ * (parsevalSum (selfSimilarMeasure q D) Λ ξ -
          ∑ l ∈ stageFinset k, ‖fourierTransform (selfSimilarMeasure q D) (ξ + l.1)‖ ^ 2))
        atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := parsevalSum (selfSimilarMeasure q D) Λ ξ)).sub
        htend_stage
      rw [sub_self] at hsub
      simpa [mul_zero] using hsub.const_mul c₁⁻¹
    simpa [add_zero] using htend_stage.add hdiff
  have hge1 : 1 ≤ parsevalSum (selfSimilarMeasure q D) Λ ξ :=
    ge_of_tendsto htend_rhs_k (.of_forall hge_stage)
  exact le_antisymm hle1 hge1

/-- `iInf`-formulation of the nested partial-convolution spectrality criterion matching
$\inf_j \inf_{\lambda \in \Lambda_{b_j}} |\widehat{\mu}(q^{-b_j}\lambda)|^2 > 0$. -/
theorem isSpectrum_selfSimilarMeasure_iUnion_of_iInf_pos {q : ℕ} (hq : 2 ≤ q) (D : Finset ℤ)
    (b : ℕ → ℕ) (hb_pos : ∀ j : ℕ, 1 ≤ b j) (hb_strict : StrictMono b)
    (Λseq : ℕ → Set ℝ) (h0 : ∀ j : ℕ, (0 : ℝ) ∈ Λseq j)
    (hmono : ∀ j : ℕ, Λseq j ⊆ Λseq (j + 1))
    (hspec : ∀ j : ℕ, IsSpectrum (selfSimilarPartialMeasure q D (b j)) (Λseq j))
    (hinf : 0 < ⨅ j : ℕ, ⨅ lam : Λseq j,
      ‖fourierTransform (selfSimilarMeasure q D) (lam.1 / (q : ℝ) ^ (b j))‖ ^ 2) :
    IsSpectrum (selfSimilarMeasure q D) (⋃ j : ℕ, Λseq j) := by
  refine isSpectrum_selfSimilarMeasure_iUnion hq D b hb_pos hb_strict Λseq hmono hspec ?_
  refine ⟨⨅ j : ℕ, ⨅ lam : Λseq j,
      ‖fourierTransform (selfSimilarMeasure q D) (lam.1 / (q : ℝ) ^ (b j))‖ ^ 2, hinf, ?_⟩
  intro j lam hlam
  have hj_bdd : BddBelow (Set.range fun j' : ℕ ↦ ⨅ lam' : Λseq j',
      ‖fourierTransform (selfSimilarMeasure q D) (lam'.1 / (q : ℝ) ^ (b j'))‖ ^ 2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j', rfl⟩
    have : Nonempty (Λseq j') := ⟨⟨0, h0 j'⟩⟩
    exact le_ciInf fun _ ↦ sq_nonneg _
  have hlam_bdd : BddBelow (Set.range fun lam' : Λseq j ↦
      ‖fourierTransform (selfSimilarMeasure q D) (lam'.1 / (q : ℝ) ^ (b j))‖ ^ 2) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact sq_nonneg _⟩
  exact (ciInf_le hj_bdd j).trans (ciInf_le hlam_bdd ⟨lam, hlam⟩)

/-- Concrete intended-domain Hadamard triple witness $(4, \{0, 2\}, \{0, 1\})$ with
$2 = \#D < 4 = q$ (Jorgensen–Pedersen quarter-Cantor measure). -/
theorem isHadamardTriple1D_quarterCantor : IsHadamardTriple1D 4 {0, 2} {0, 1} := by
  rw [isHadamardTriple1D_iff_digitMask_sub_eq_zero]
  refine ⟨by norm_num, ⟨0, by simp⟩, by decide, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
  have hhalf : digitMask {0, 2} (1 / 4 : ℝ) = 0 := by
    rw [digitMask_def, Finset.sum_pair (by decide : (0 : ℤ) ≠ 2)]
    have h1 : Complex.exp (-(2 * Real.pi * Complex.I * ((0 : ℤ) : ℝ) * (1 / 4 : ℝ))) = 1 := by
      simp
    have h2 : Complex.exp (-(2 * Real.pi * Complex.I * ((2 : ℤ) : ℝ) * (1 / 4 : ℝ))) = -1 := by
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * ((2 : ℤ) : ℝ) * ((1 / 4 : ℝ) : ℂ)) =
          -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [h1, h2]; simp
  rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl
  · exact (hne rfl).elim
  · rw [show (((0 : ℤ) : ℝ) - ((1 : ℤ) : ℝ)) / ((4 : ℕ) : ℝ) = -(1 / 4 : ℝ) by norm_num,
      digitMask_neg, hhalf, star_zero]
  · rw [show (((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) / ((4 : ℕ) : ℝ) = (1 / 4 : ℝ) by norm_num, hhalf]
  · exact (hne rfl).elim

/-- Concrete full-digit Hadamard triple witness $(2, \{0, 1\}, \{0, 1\})$ with $\#D = q = 2$
(Lebesgue measure on $[0, 1]$). -/
theorem isHadamardTriple1D_binaryUnitInterval : IsHadamardTriple1D 2 {0, 1} {0, 1} := by
  rw [isHadamardTriple1D_iff_digitMask_sub_eq_zero]
  refine ⟨by norm_num, ⟨0, by simp⟩, by decide, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
  have hhalf : digitMask {0, 1} (1 / 2 : ℝ) = 0 := by
    rw [digitMask_def, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    have h1 : Complex.exp (-(2 * Real.pi * Complex.I * ((0 : ℤ) : ℝ) * (1 / 2 : ℝ))) = 1 := by
      simp
    have h2 : Complex.exp (-(2 * Real.pi * Complex.I * ((1 : ℤ) : ℝ) * (1 / 2 : ℝ))) = -1 := by
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℝ) * ((1 / 2 : ℝ) : ℂ)) =
          -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [h1, h2]; simp
  rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl
  · exact (hne rfl).elim
  · rw [show (((0 : ℤ) : ℝ) - ((1 : ℤ) : ℝ)) / ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) by norm_num,
      digitMask_neg, hhalf, star_zero]
  · rw [show (((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num, hhalf]
  · exact (hne rfl).elim

end Papers.arxiv_2610_26146
