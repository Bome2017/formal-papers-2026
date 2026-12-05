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

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2610_26146.DensityRealization
public import Papers.arxiv_2610_26146.SpectralExtension

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Prescribed Beurling Densities in Spectral Eigen-Subspaces (Main Theorem)

Complete formalization of the main theorem of Zheng-Yi Lu, *"Prescribed Beurling densities in
spectral eigen-subspaces"* (`arXiv:2610.26146`), together with Remark 4.7, an intended-domain
quarter-Cantor instantiation, and the necessity witness for $m < q$:

1. **Spectral eigen-subspaces (`(1.3)`)**: `spectralEigenSubspace`, `spectralEigenSubspaceDim`,
   `spectralEigenSubspaceDensity`, and `intMultipliersReal` defining $V(\mu, \mathcal{A})$,
   $V^{(s)}(\mu, \mathcal{A})$, and $V^{(s)}_\zeta(\mu_{q,D}, \mathcal{T})$.
2. **Countability of individual spectra (Remark 4.7)**: `countable_of_mem_spectralEigenSubspace`
   and `countable_of_mem_spectralEigenSubspaceDensity`.
3. **Alternating stage coupling & continuum realization (Theorem 1.1)**:
   `exists_continuum_family_spectralEigenSubspaceDensity`,
   `card_spectralEigenSubspaceDensity_eq_continuum`, and
   `card_spectralEigenSubspaceDensity_nat_zero_eq_continuum` proving
   $\#V^{(s)}_\zeta(\mu_{q,D}, \mathcal{T}) = 2^{\aleph_0}$ for every one-dimensional Hadamard
   triple $(q, D, L)$ with $2 \le \#D = \#L < q$, every $0 < s < \log \#D / \log q$, and every
   $\zeta \in [0, +\infty]$, with spectra chosen in $\mathbb{Z}_{\ge 0}$ containing $0$.
4. **Non-vacuity and full-digit necessity**: `card_spectralEigenSubspaceDensity_quarterCantor` on
   $(4, \{0, 2\}, \{0, 1\})$ at $s = 1/4, \zeta = 1$, and
   `spectralEigenSubspaceDensity_binaryUnitInterval_eq_empty` showing $V^{(s)}_\zeta = \emptyset$
   for $(2, \{0, 1\}, \{0, 1\})$ when $0 < s < 1$.

## Main declarations

* `Papers.«arxiv-2610.26146».spectralEigenSubspace`,
  `Papers.«arxiv-2610.26146».spectralEigenSubspaceDim`,
  `Papers.«arxiv-2610.26146».spectralEigenSubspaceDensity`,
  `Papers.«arxiv-2610.26146».intMultipliersReal`,
* `Papers.«arxiv-2610.26146».countable_of_mem_spectralEigenSubspace`,
  `Papers.«arxiv-2610.26146».countable_of_mem_spectralEigenSubspaceDensity`,
* `Papers.«arxiv-2610.26146».exists_continuum_family_spectralEigenSubspaceDensity`,
  `Papers.«arxiv-2610.26146».card_spectralEigenSubspaceDensity_eq_continuum`,
  `Papers.«arxiv-2610.26146».card_spectralEigenSubspaceDensity_nat_zero_eq_continuum`,
* `Papers.«arxiv-2610.26146».card_spectralEigenSubspaceDensity_quarterCantor`,
  `Papers.«arxiv-2610.26146».spectralEigenSubspaceDensity_binaryUnitInterval_eq_empty`.

## Source correspondence

* `Beurling-density-260921.tex` (`arXiv:2610.26146`):
  * Section 1, equations `(1.2)`–`(1.3)` (lines 208–294):
    `spectralEigenSubspace`, `spectralEigenSubspaceDim`, `spectralEigenSubspaceDensity`,
    `intMultipliersReal`, `spectralEigenSubspaceDensity_binaryUnitInterval_eq_empty`.
  * Section 1 & Section 4.2, Theorem 1.1 (`\label{thm1.1}`, lines 276–286 and 1727–1828):
    `exists_continuum_family_spectralEigenSubspaceDensity`,
    `card_spectralEigenSubspaceDensity_eq_continuum`,
    `card_spectralEigenSubspaceDensity_nat_zero_eq_continuum`,
    `card_spectralEigenSubspaceDensity_quarterCantor`.
  * Section 4.2, Remark 4.7 (`\label{re4.7}`, lines 1832–1835):
    `countable_of_mem_spectralEigenSubspace`, `countable_of_mem_spectralEigenSubspaceDensity`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Cardinal
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2610_26146

/-! ### 1. Spectral Eigen-Subspaces (`(1.3)`) -/

/-- Spectral eigen-subspace
$V(\mu, \mathcal{A}) = \{\Lambda \subseteq \mathbb{R} : \forall a \in \mathcal{A},\,
a\Lambda \text{ is a spectrum of } \mu\}$. -/
def spectralEigenSubspace (μ : Measure ℝ) (A : Set ℝ) : Set (Set ℝ) :=
  {Λ : Set ℝ | ∀ a ∈ A, IsSpectrum μ ((fun x : ℝ ↦ a * x) '' Λ)}

/-- Dimension-stratified spectral eigen-subspace
$V^{(s)}(\mu, \mathcal{A}) = \{\Lambda \in V(\mu, \mathcal{A}) :
\dim_{\mathrm{Be}} \Lambda = s\}$. -/
def spectralEigenSubspaceDim (μ : Measure ℝ) (A : Set ℝ) (s : ℝ) : Set (Set ℝ) :=
  {Λ ∈ spectralEigenSubspace μ A | beurlingDim Λ = ENNReal.ofReal s}

/-- Prescribed-density spectral eigen-subspace (`(1.3)`):
$V^{(s)}_\zeta(\mu, \mathcal{A}) = \{\Lambda \in V(\mu, \mathcal{A}) :
\dim_{\mathrm{Be}} \Lambda = s \text{ and } D_s^+(\Lambda) = \zeta\}$. -/
def spectralEigenSubspaceDensity (μ : Measure ℝ) (A : Set ℝ) (s : ℝ) (ζ : ℝ≥0∞) : Set (Set ℝ) :=
  {Λ ∈ spectralEigenSubspace μ A |
    beurlingDim Λ = ENNReal.ofReal s ∧ upperBeurlingDensity s Λ = ζ}

/-- Real embedding of the integer Hadamard multiplier set
$\mathcal{T} = \{t \in \mathbb{Z} : (q, D, tL) \text{ is a Hadamard triple}\}$. -/
def intMultipliersReal (q : ℕ) (D L : Finset ℤ) : Set ℝ :=
  ((↑) : ℤ → ℝ) '' (hadamardMultipliers q D L : Set ℤ)

@[simp] lemma mem_spectralEigenSubspace_iff {μ : Measure ℝ} {A : Set ℝ} {Λ : Set ℝ} :
    Λ ∈ spectralEigenSubspace μ A ↔ ∀ a ∈ A, IsSpectrum μ ((fun x : ℝ ↦ a * x) '' Λ) := Iff.rfl

@[simp] lemma mem_spectralEigenSubspaceDim_iff {μ : Measure ℝ} {A : Set ℝ} {s : ℝ} {Λ : Set ℝ} :
    Λ ∈ spectralEigenSubspaceDim μ A s ↔
      Λ ∈ spectralEigenSubspace μ A ∧ beurlingDim Λ = ENNReal.ofReal s := Iff.rfl

@[simp] lemma mem_spectralEigenSubspaceDensity_iff {μ : Measure ℝ} {A : Set ℝ} {s : ℝ}
    {ζ : ℝ≥0∞} {Λ : Set ℝ} :
    Λ ∈ spectralEigenSubspaceDensity μ A s ζ ↔
      Λ ∈ spectralEigenSubspace μ A ∧
        beurlingDim Λ = ENNReal.ofReal s ∧ upperBeurlingDensity s Λ = ζ := Iff.rfl

@[simp] lemma mem_intMultipliersReal_iff {q : ℕ} {D L : Finset ℤ} {x : ℝ} :
    x ∈ intMultipliersReal q D L ↔ ∃ t ∈ hadamardMultipliers q D L, (t : ℝ) = x := Iff.rfl

lemma one_mem_intMultipliersReal {q : ℕ} {D L : Finset ℤ} (hHad : IsHadamardTriple1D q D L) :
    (1 : ℝ) ∈ intMultipliersReal q D L :=
  ⟨1, one_mem_hadamardMultipliers hHad, Int.cast_one⟩

/-! ### 2. Countability of Individual Spectra (Remark 4.7) -/

/-- **Remark 4.7 (general form)**: whenever $1 \in \mathcal{A}$, every frequency set
$\Lambda \in V(\mu, \mathcal{A})$ is countable. -/
theorem countable_of_mem_spectralEigenSubspace {μ : Measure ℝ} {A : Set ℝ} (h1A : (1 : ℝ) ∈ A)
    {Λ : Set ℝ} (hΛ : Λ ∈ spectralEigenSubspace μ A) :
    Λ.Countable := by
  have h1 : IsSpectrum μ ((fun x : ℝ ↦ (1 : ℝ) * x) '' Λ) := hΛ 1 h1A
  have hid : ((fun x : ℝ ↦ (1 : ℝ) * x) '' Λ) = Λ := by ext x; simp
  rw [hid] at h1
  exact h1.countable

/-- **Remark 4.7 (Hadamard multiplier form)**: for any one-dimensional Hadamard triple $(q, D, L)$,
every spectrum $\Lambda \in V^{(s)}_\zeta(\mu_{q,D}, \mathcal{T})$ is countable. -/
theorem countable_of_mem_spectralEigenSubspaceDensity {q : ℕ} {D L : Finset ℤ}
    (hHad : IsHadamardTriple1D q D L) {s : ℝ} {ζ : ℝ≥0∞} {Λ : Set ℝ}
    (hΛ : Λ ∈ spectralEigenSubspaceDensity (selfSimilarMeasure q D)
      (intMultipliersReal q D L) s ζ) :
    Λ.Countable :=
  countable_of_mem_spectralEigenSubspace (one_mem_intMultipliersReal hHad) hΛ.1

private lemma nonempty_of_mem_spectralEigenSubspace {μ : Measure ℝ} {A : Set ℝ}
    (h1A : (1 : ℝ) ∈ A) {Λ : Set ℝ} (hΛ : Λ ∈ spectralEigenSubspace μ A) :
    Λ.Nonempty := by
  have h1 : IsSpectrum μ ((fun x : ℝ ↦ (1 : ℝ) * x) '' Λ) := hΛ 1 h1A
  have hid : ((fun x : ℝ ↦ (1 : ℝ) * x) '' Λ) = Λ := by ext x; simp
  rw [hid] at h1
  have := h1.isProbabilityMeasure
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  subst hempty
  have hp := (isSpectrum_iff_parsevalSum_eq_one μ ∅).mp h1 0
  rw [parsevalSum_def] at hp
  simp at hp

/-! ### 3. Alternating Stage Coupling and Continuum Realization (Theorem 1.1) -/

private lemma cast_zeroWord (m : ℕ) [NeZero m] {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    (h ▸ zeroWord m n₁) = zeroWord m n₂ := by
  subst h; rfl

private lemma cast_symm_cast {α : ℕ → Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : α n₁) :
    (h.symm ▸ (h ▸ x)) = x := by
  subst h; rfl

private lemma wordEval_cast (q m : ℕ) (l : Fin m → ℕ) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (w : DigitWord m n₁) :
    wordEval q l (h ▸ w) = wordEval q l w := by
  subst h; rfl

private lemma prefixWord_cast_right {m len n₁ n₂ : ℕ} (hle₁ : len ≤ n₁) (hle₂ : len ≤ n₂)
    (h : n₁ = n₂) (w : DigitWord m n₁) :
    prefixWord hle₂ (h ▸ w) = prefixWord hle₁ w := by
  subst h; rfl

private lemma suffixWord_cast_right {m len n₁ n₂ : ℕ} (hle₁ : len ≤ n₁) (hle₂ : len ≤ n₂)
    (h : n₁ = n₂) (w : DigitWord m n₁) :
    (congrArg (· - len) h ▸ suffixWord hle₁ w) = suffixWord hle₂ (h ▸ w) := by
  subst h; rfl

private lemma exists_pow_shift_small {q : ℕ} (hq2 : 2 ≤ q) (t γ M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℕ, 1 ≤ v ∧
      (t : ℝ) * (q : ℝ) ^ (-(v : ℤ)) < δ / 4 ∧
      (t : ℝ) * (q : ℝ) ^ (-((γ + v : ℕ) : ℤ)) * (M : ℝ) < δ / 4 := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have htend1 : Tendsto (fun v : ℕ ↦ (t : ℝ) * ((q : ℝ)⁻¹) ^ v) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le)
      (inv_lt_one_of_one_lt₀ hq_gt1)).const_mul (t : ℝ)
  have htend2 : Tendsto (fun v : ℕ ↦ ((t : ℝ) * (M : ℝ)) * ((q : ℝ)⁻¹) ^ v) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le)
      (inv_lt_one_of_one_lt₀ hq_gt1)).const_mul ((t : ℝ) * (M : ℝ))
  obtain ⟨V₁, hV₁⟩ := Filter.eventually_atTop.mp
    (htend1.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 4 by positivity)))
  obtain ⟨V₂, hV₂⟩ := Filter.eventually_atTop.mp
    (htend2.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 4 by positivity)))
  let v : ℕ := max 1 (max V₁ V₂)
  refine ⟨v, le_max_left _ _, ?_, ?_⟩
  · have h1 := hV₁ v ((le_max_left _ _).trans (le_max_right _ _))
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  · have h2 := hV₂ v ((le_max_right _ _).trans (le_max_right _ _))
    have hpow_le : (q : ℝ) ^ v ≤ (q : ℝ) ^ (γ + v) :=
      pow_le_pow_right₀ hq_gt1.le (Nat.le_add_left v γ)
    have hq_pow_pos : 0 < (q : ℝ) ^ v := pow_pos hq_pos v
    have hrew : (t : ℝ) * (q : ℝ) ^ (-((γ + v : ℕ) : ℤ)) * (M : ℝ) =
        ((t : ℝ) * (M : ℝ)) / (q : ℝ) ^ (γ + v) := by
      rw [zpow_neg, zpow_natCast]; ring
    rw [hrew]
    refine (div_le_div_of_nonneg_left (by positivity) hq_pow_pos hpow_le).trans_lt ?_
    rwa [div_eq_mul_inv, ← inv_pow]

private structure CoupledBundle (q m : ℕ) (l : Fin m → ℕ) (k : ℕ) where
  st : SpectralStageData q m k
  g : ℕ
  F : Finset ℕ
  hg2 : 2 ≤ g
  hF_closed : IsDigitTruncClosed q l g F
  h0F : 0 ∈ F
  hJ_core : ∀ ι (P : DigitWord m st.len), wordEval q l P ∈ F → st.freq ι P = (wordEval q l P : ℤ)

private structure CoupledTransition (q m : ℕ) [NeZero m] (D : Finset ℤ) (l : Fin m → ℕ)
    (s : ℝ) (ζ : ℝ≥0∞) (a : ℕ → ℕ) (epsOf : ℕ → ℝ) (k : ℕ)
    (cb : CoupledBundle q m l k) where
  γ : ℕ
  α : ℕ
  β : ℕ
  S : Finset ℕ
  F_next : Finset ℕ
  v : ℕ
  next : CoupledBundle q m l (k + 1)
  c_next : BinWord (k + 1) → DigitWord m cb.st.len → DigitWord m ((γ + v) - cb.st.len) → ℤ
  extraOf : BinWord (k + 1) → Finset ℤ
  hnext_g : next.g = γ
  hnext_F : next.F = F_next
  hnext_len : next.st.len = γ + v
  hα_gt_g3 : cb.g + 3 < α
  hα_gt_min : max (cb.st.len + 3) ((k + 2) * cb.g) < α
  hα_lt_β : α < β
  hβ_lt_γ : β < γ
  hS_sub : S ⊆ fullDigitFinset q l β
  hF_def : F_next = (S ×ˢ fullDigitFinset q l (γ - β)).image (fun x ↦ x.1 + q ^ β * x.2)
  hF_sub : cb.F ⊆ F_next
  hF_closed : IsDigitTruncClosed q l γ F_next
  hF_mod : ∀ x ∈ F_next, x % q ^ α ∈ cb.F
  hF_card : (F_next.card : ℝ) ≤ prescribedTarget m ζ (k + 1) * (q : ℝ) ^ (s * (γ : ℝ))
  h_sup_lb : prescribedTarget m ζ (k + 1) - prescribedError m ζ (k + 1) ≤
    sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) '' (F_next : Set ℕ)) h / h ^ s) ''
      Set.Icc ((q : ℝ) ^ cb.g) ((q : ℝ) ^ γ))
  h_ub_Icc : ∀ h ∈ Set.Icc ((q : ℝ) ^ cb.g) ((q : ℝ) ^ γ),
    maxBallCountReal (((↑) : ℕ → ℝ) '' (F_next : Set ℕ)) h / h ^ s ≤
      max ((cb.F.card : ℝ) / ((q : ℝ) ^ cb.g) ^ s) (prescribedTarget m ζ (k + 1)) +
        prescribedError m ζ (k + 1)
  h_β_ge : ((similarityDim q m - s) / (2 * similarityDim q m)) * (γ : ℝ) ≤ (β : ℝ)
  h_log_lb : Real.logb (m : ℝ) (β : ℝ) / 2 ≤ (β - α : ℝ)
  h_log_ub : (β - α : ℝ) ≤ 2 * Real.logb (m : ℝ) (β : ℝ)
  hv1 : 1 ≤ v
  hextra_app : ∃ L_extra : List ℤ, next.st.extraList = cb.st.extraList ++ L_extra
  hc_zero : ∀ ι P, c_next ι P (zeroWord m ((γ + v) - cb.st.len)) = 0
  hc_core : ∀ ι (W : DigitWord m (γ + v)), wordEval q l W ∈ F_next →
    c_next ι (prefixWord (by omega : cb.st.len ≤ γ + v) W)
      (suffixWord (by omega : cb.st.len ≤ γ + v) W) = 0
  hfreq_step : ∀ ι (W : DigitWord m (γ + v)),
    next.st.freq ι (hnext_len.symm ▸ W) =
      cb.st.freq (binParent ι) (prefixWord (by omega : cb.st.len ≤ γ + v) W) +
        (q : ℤ) ^ cb.st.len *
          (wordEval q l (suffixWord (by omega : cb.st.len ≤ γ + v) W) : ℤ) +
        (q : ℤ) ^ (γ + v) *
          c_next ι (prefixWord (by omega : cb.st.len ≤ γ + v) W)
            (suffixWord (by omega : cb.st.len ≤ γ + v) W)
  htail_bd : ∀ ι (W : DigitWord m (γ + v)),
    (epsOf (a k)) ^ 4 ≤ ‖fourierTransform (selfSimilarMeasure q D)
      ((a k : ℝ) * (next.st.freq ι (hnext_len.symm ▸ W) : ℝ) / (q : ℝ) ^ (γ + v))‖ ^ 2
  hextra_sub : ∀ ι, (extraOf ι : Set ℤ) ⊆ {x : ℤ | x ∈ next.st.extraList}
  hextra_new : ∀ ι x, x ∈ extraOf ι → x ∉ cb.st.extraList
  hextra_ge_pow : ∀ ι x, x ∈ extraOf ι → (q : ℤ) ^ (γ + v) ≤ x
  hextra_decomp : ∀ ι, Set.range (fun W : DigitWord m (γ + v) ↦
      (next.st.freq ι (hnext_len.symm ▸ W) : ℝ)) =
    Set.range (fun P : DigitWord m cb.st.len ↦ (cb.st.freq (binParent ι) P : ℝ)) ∪
    (((↑) : ℕ → ℝ) '' (wordEval q l '' {W : DigitWord m (γ + v) | wordEval q l W ∈ F_next})) ∪
    (((↑) : ℤ → ℝ) '' (extraOf ι : Set ℤ))
  hextra_last : ∀ ι₁ ι₂, binLast ι₁ ≠ binLast ι₂ →
    ∃ lam : ℤ, lam ∈ extraOf ι₁ ∧ lam ∉ extraOf ι₂

/-- **Constructive continuum family in $V^{(s)}_\zeta(\mu_{q,D}, \mathcal{T})$**:
interleaves the finite-stage density calibration (Lemma 4.4 / Theorem 4.7) with the recursive
binary-tree spectral extension (Theorem 3.4) to obtain an injective map
$\Phi : \{0, 1\}^{\mathbb{N}} \to V^{(s)}_\zeta(\mu_{q,D}, \mathcal{T})$ whose image sets lie in
$\mathbb{Z}_{\ge 0}$ and contain $0$. -/
theorem exists_continuum_family_spectralEigenSubspaceDensity {q m : ℕ} {D L : Finset ℤ}
    (hHad : IsHadamardTriple1D q D L) (hm : 2 ≤ m) (hD_card : D.card = m) (hL_card : L.card = m)
    (hmq : m < q) {s : ℝ} (hs0 : 0 < s) (hs_lt : s < similarityDim q m) (ζ : ℝ≥0∞) :
    ∃ Φ : BinSeq → Set ℝ,
      Function.Injective Φ ∧
      ∀ I : BinSeq,
        Φ I ∈ spectralEigenSubspaceDensity (selfSimilarMeasure q D)
          (intMultipliersReal q D L) s ζ ∧
        (0 : ℝ) ∈ Φ I ∧
        ∀ x ∈ Φ I, ∃ n : ℕ, x = (n : ℝ) := by
  classical
  have hq2 : 2 ≤ q := hHad.two_le
  have hD : D.Nonempty := hHad.nonempty_left
  subst hD_card
  obtain ⟨l, hl, hHad', hmult_eq⟩ := exists_normalizedDigitMap_of_isHadamardTriple1D hHad hm hmq
  have : NeZero D.card := hl.neZero_m
  let L' : Finset ℤ := Finset.univ.image fun i : Fin D.card ↦ (l i : ℤ)
  obtain ⟨a, ha⟩ := exists_recurrentEnumeration_hadamardMultipliersPos hHad'
  have hsel_all : ∀ t ∈ hadamardMultipliersPos q D L',
      ∃ (ε δ : ℝ) (N : ℕ) (η : ℝ → Fin 2 → ℕ),
        0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 4 ∧ 1 ≤ N ∧ (t : ℝ) / (q : ℝ) ^ N < δ / 4 ∧
        (∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ),
          η x 0 < η x 1 ∧ η x 1 < q ^ N ∧
          (∀ (j : Fin 2) (y : ℝ), |y| < δ →
            ε ≤ ‖fourierTransform (selfSimilarMeasure q D) (x + (t : ℝ) * (η x j : ℝ) + y)‖) ∧
          (x ≤ δ → η x 0 = 0)) ∧
        (∀ v : ℝ, |v| < 2 * δ → (1 / 2 : ℝ) ≤ ‖fourierTransform (selfSimilarMeasure q D) v‖) ∧
        0 < η 0 1 :=
    fun t ht ↦ exists_perturbed_translation_selection hHad' hm hmq ht
  let epsOf : ℕ → ℝ := fun t ↦ if ht : t ∈ hadamardMultipliersPos q D L' then
    (hsel_all t ht).choose else 1
  let delOf : ℕ → ℝ := fun t ↦ if ht : t ∈ hadamardMultipliersPos q D L' then
    (hsel_all t ht).choose_spec.choose else 1
  let etaOf : ℕ → ℝ → Fin 2 → ℕ := fun t ↦ if ht : t ∈ hadamardMultipliersPos q D L' then
    (hsel_all t ht).choose_spec.choose_spec.choose_spec.choose else fun _ _ ↦ 0
  have hsel_props : ∀ t ∈ hadamardMultipliersPos q D L',
      0 < epsOf t ∧ epsOf t ≤ 1 ∧ 0 < delOf t ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ), ∀ (j : Fin 2) (y : ℝ), |y| < delOf t →
        epsOf t ≤ ‖fourierTransform (selfSimilarMeasure q D)
          (x + (t : ℝ) * (etaOf t x j : ℝ) + y)‖) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ), x ≤ delOf t → etaOf t x 0 = 0) ∧
      0 < etaOf t 0 1 := by
    intro t ht
    have hs := (hsel_all t ht).choose_spec.choose_spec.choose_spec.choose_spec
    simp only [epsOf, delOf, etaOf, dite_eq_left ht]
    exact ⟨hs.1, by linarith [hs.2.1], hs.2.2.1,
      fun x hx j y hy ↦ (hs.2.2.2.2.2.2.1 x hx).2.2.1 j y hy,
      fun x hx hxd ↦ (hs.2.2.2.2.2.2.1 x hx).2.2.2 hxd,
      hs.2.2.2.2.2.2.2.2⟩
  have hF0_closed : IsDigitTruncClosed q l 2 ({0} : Finset ℕ) := by
    rw [isDigitTruncClosed_iff_mod_pow hl]
    refine ⟨Finset.singleton_subset_iff.mpr (zero_mem_fullDigitFinset q l hl.l_zero 2), ?_⟩
    intro x hx _ _
    rcases Finset.mem_singleton.mp hx with rfl
    simp
  let cb0 : CoupledBundle q D.card l 0 :=
    { st := initSpectralStageData q D.card
      g := 2
      F := {0}
      hg2 := le_rfl
      hF_closed := hF0_closed
      h0F := Finset.mem_singleton_self 0
      hJ_core := fun ι P _ ↦ by
        change (0 : ℤ) = (wordEval q l P : ℤ)
        have hP0 : (P : DigitWord D.card 0) = zeroWord D.card 0 := funext fun i ↦ Fin.elim0 i
        exact_mod_cast (wordEval_zeroWord q D.card 0 l hl.l_zero).symm.trans
          (congrArg (wordEval q l) hP0.symm) }
  have hex_trans : ∀ (k : ℕ) (cb : CoupledBundle q D.card l k),
      Nonempty (CoupledTransition q D.card D l s ζ a epsOf k cb) := by
    intro k cb
    obtain ⟨γ, α, β, _, S, F_next, h1, h2, h3, h4, _, _, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, _, _⟩ :=
      exists_finite_stage_calibration hl hs0 hs_lt cb.hg2 cb.hF_closed cb.h0F
        (prescribedTarget_pos hm ζ (Nat.succ_pos k))
        (prescribedError_pos hm ζ (Nat.succ_pos k))
        (max (cb.st.len + 3) ((k + 2) * cb.g))
    obtain ⟨v, hv1, hv_gap, hv_prev⟩ :=
      exists_pow_shift_small hq2 (a k) γ cb.st.maxFreq (hsel_props (a k) (ha.1 k)).2.2.1
    let m_next : ℕ := γ + v
    have hm_lt_γ : cb.st.len < γ := by
      have := (max_lt_iff.mp h2).1; omega
    have hγ_lt_m : γ < m_next := by dsimp [m_next]; omega
    have hsmall_gap : (a k : ℝ) * (q : ℝ) ^ ((γ : ℤ) - (m_next : ℤ)) < delOf (a k) / 4 := by
      have heq_exp : (γ : ℤ) - (m_next : ℤ) = -(v : ℤ) := by dsimp [m_next]; ring
      rwa [heq_exp]
    let wordSetOf : ∀ len : ℕ, Finset ℕ → Set (DigitWord D.card len) :=
      fun len F ↦ {w : DigitWord D.card len | wordEval q l w ∈ F}
    have hJ_pref : ∀ W ∈ wordSetOf m_next F_next,
        prefixWord (by omega : cb.st.len ≤ m_next) W ∈ wordSetOf cb.st.len cb.F := by
      intro W hW
      change wordEval q l (prefixWord (by omega : cb.st.len ≤ m_next) W) ∈ cb.F
      have hW_mem : wordEval q l W ∈ F_next := hW
      have hmod_α := h11 (wordEval q l W) hW_mem
      have hle_α : cb.st.len ≤ α := by have := (max_lt_iff.mp h2).1; omega
      have hdiv_pow : q ^ cb.st.len ∣ q ^ α := Nat.pow_dvd_pow q hle_α
      have hmod_len : wordEval q l W % q ^ cb.st.len =
          (wordEval q l W % q ^ α) % q ^ cb.st.len :=
        (Nat.mod_mod_of_dvd _ hdiv_pow).symm
      rw [← wordEval_mod_pow (by omega : cb.st.len ≤ m_next) hq2 hl.2.2.2.2 W, hmod_len]
      have hcl := (isDigitTruncClosed_iff_mod_pow hl cb.F).mp cb.hF_closed
      by_cases hlen_g : cb.st.len ≤ cb.g
      · exact hcl.2 _ hmod_α cb.st.len hlen_g
      · have hlt_g : wordEval q l W % q ^ α < q ^ cb.g := by
          obtain ⟨u, hu⟩ := (mem_fullDigitFinset_iff q l cb.g _).mp (hcl.1 hmod_α)
          exact hu ▸ wordEval_lt_pow hq2 hl.2.2.2.2 u
        have hlt_len : wordEval q l W % q ^ α < q ^ cb.st.len :=
          hlt_g.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
        rwa [Nat.mod_eq_of_lt hlt_len]
    have hJ_pad : ∀ W : DigitWord D.card m_next,
        W ∈ wordSetOf m_next F_next ↔
          prefixWord hγ_lt_m.le W ∈ wordSetOf γ F_next ∧
            suffixWord hγ_lt_m.le W = zeroWord D.card (m_next - γ) := by
      intro W
      simp only [wordSetOf, Set.mem_ofPred_eq]
      constructor
      · intro hW
        have hlt_γ : wordEval q l W < q ^ γ := by
          obtain ⟨u, hu⟩ := (mem_fullDigitFinset_iff q l γ _).mp (h10.1 hW)
          exact hu ▸ wordEval_lt_pow hq2 hl.2.2.2.2 u
        have hmod_γ : wordEval q l (prefixWord hγ_lt_m.le W) = wordEval q l W := by
          rw [← wordEval_mod_pow hγ_lt_m.le hq2 hl.2.2.2.2 W, Nat.mod_eq_of_lt hlt_γ]
        have hdiv_γ : wordEval q l (suffixWord hγ_lt_m.le W) = 0 := by
          rw [← wordEval_div_pow hγ_lt_m.le hq2 hl.2.2.2.2 W, Nat.div_eq_of_lt hlt_γ]
        refine ⟨hmod_γ ▸ hW, ?_⟩
        exact wordEval_injective hq2 hl.2.2.1 hl.2.2.2.2
          (hdiv_γ.trans (wordEval_zeroWord q D.card (m_next - γ) l hl.l_zero).symm)
      · rintro ⟨hpre, hsuf⟩
        have hsplit : wordEval q l W = wordEval q l (prefixWord hγ_lt_m.le W) := by
          rw [wordEval_split q hγ_lt_m.le l W, hsuf,
            wordEval_zeroWord q D.card (m_next - γ) l hl.l_zero, mul_zero, add_zero]
        rwa [hsplit]
    obtain ⟨hε_pos, hε_le1, hδ_pos, hη, hη0, hb_pos⟩ := hsel_props (a k) (ha.1 k)
    obtain ⟨c_next, st_next, hlen_eq, hextra_app, hc_zero, hc_core, hfreq_step,
      htail_bd, extraOf, hextra_sub, hextra_new, hextra_ge_pow, hextra_decomp,
      _, hextra_last⟩ :=
      spectralStageStep hl hD hε_pos hε_le1 hδ_pos hη hη0 hb_pos k cb.st
        hm_lt_γ hγ_lt_m (wordSetOf cb.st.len cb.F) (wordSetOf γ F_next)
        (wordSetOf m_next F_next) cb.hJ_core hJ_pref hJ_pad hsmall_gap hv_prev
    have hcore_next : ∀ ι (W : DigitWord D.card st_next.len),
        wordEval q l W ∈ F_next → st_next.freq ι W = (wordEval q l W : ℤ) := by
      intro ι W hW
      let W' : DigitWord D.card m_next := hlen_eq ▸ W
      have hW'_mem : W' ∈ wordSetOf m_next F_next := by
        change wordEval q l (hlen_eq ▸ W) ∈ F_next
        rwa [wordEval_cast]
      have h1_eq := hfreq_step ι W'
      have hW_back : (hlen_eq.symm ▸ W') = W :=
        cast_symm_cast (α := DigitWord D.card) hlen_eq W
      rw [hW_back] at h1_eq
      rw [h1_eq, hc_core ι W' hW'_mem, cb.hJ_core (binParent ι) _ (hJ_pref W' hW'_mem),
        mul_zero, add_zero]
      have hsp := wordEval_split q (by omega : cb.st.len ≤ m_next) l W'
      have hev_W' : wordEval q l W' = wordEval q l W := wordEval_cast q D.card l hlen_eq W
      exact_mod_cast (hsp.symm.trans hev_W')
    let nextBundle : CoupledBundle q D.card l (k + 1) :=
      { st := st_next
        g := γ
        F := F_next
        hg2 := by omega
        hF_closed := h10
        h0F := h9 cb.h0F
        hJ_core := hcore_next }
    exact ⟨{
      γ := γ, α := α, β := β, S := S, F_next := F_next, v := v
      next := nextBundle, c_next := c_next, extraOf := extraOf
      hnext_g := rfl, hnext_F := rfl, hnext_len := hlen_eq
      hα_gt_g3 := h1, hα_gt_min := h2, hα_lt_β := h3, hβ_lt_γ := h4
      hS_sub := h7, hF_def := h8, hF_sub := h9, hF_closed := h10, hF_mod := h11
      hF_card := h12, h_sup_lb := h13, h_ub_Icc := h14, h_β_ge := h15
      h_log_lb := h16, h_log_ub := h17, hv1 := hv1
      hextra_app := hextra_app, hc_zero := hc_zero, hc_core := hc_core
      hfreq_step := hfreq_step, htail_bd := htail_bd
      hextra_sub := hextra_sub, hextra_new := hextra_new
      hextra_ge_pow := hextra_ge_pow, hextra_decomp := hextra_decomp
      hextra_last := hextra_last }⟩
  let cbSeq : ∀ k : ℕ, CoupledBundle q D.card l k :=
    Nat.rec cb0 (fun k cb ↦ (Classical.choice (hex_trans k cb)).next)
  let trSeq : ∀ k : ℕ, CoupledTransition q D.card D l s ζ a epsOf k (cbSeq k) :=
    fun k ↦ Classical.choice (hex_trans k (cbSeq k))
  let γ_seq : ℕ → ℕ := fun k ↦ (cbSeq k).g
  let α_seq : ℕ → ℕ := fun k ↦ (trSeq k).α
  let β_seq : ℕ → ℕ := fun k ↦ (trSeq k).β
  let S_seq : ℕ → Finset ℕ := fun k ↦ (trSeq k).S
  let F_seq : ℕ → Finset ℕ := fun k ↦ (cbSeq k).F
  have hγ_succ : ∀ k : ℕ, γ_seq (k + 1) = (trSeq k).γ :=
    fun k ↦ (trSeq k).hnext_g
  have hF_succ : ∀ k : ℕ, F_seq (k + 1) = (trSeq k).F_next :=
    fun k ↦ (trSeq k).hnext_F
  have hCal : IsCalibratedStageSeq q D.card l s ζ γ_seq α_seq β_seq S_seq F_seq := by
    refine ⟨le_rfl, Finset.mem_singleton_self 0, hF0_closed, fun k ↦ ?_⟩
    rw [hγ_succ k, hF_succ k]
    dsimp only [γ_seq, α_seq, β_seq, S_seq, F_seq]
    exact ⟨(trSeq k).hα_gt_g3, (trSeq k).hα_lt_β, (trSeq k).hβ_lt_γ, (trSeq k).hS_sub,
      (trSeq k).hF_def, (trSeq k).hF_sub, (trSeq k).hF_closed, (trSeq k).hF_mod,
      (trSeq k).hF_card, (trSeq k).h_sup_lb, (trSeq k).h_ub_Icc⟩
  let Jseq : ∀ n : ℕ, Set (DigitWord D.card n) := wordSeqFromStages q l γ_seq F_seq
  have hJ_inc : IsIncreasingWordSeq D.card Jseq := hCal.isIncreasingWordSeq hl
  have hJ_pref : IsPrefixClosedWordSeq D.card Jseq := hCal.isPrefixClosedWordSeq hl
  have hJ_char : ∀ (k len : ℕ), len ≤ γ_seq k →
      Jseq len = {w : DigitWord D.card len | wordEval q l w ∈ F_seq k} := by
    intro k len hle
    ext w
    exact hCal.mem_wordSeqFromStages_iff_of_le hl hle w
  let st : ∀ k : ℕ, SpectralStageData q D.card k := fun k ↦ (cbSeq k).st
  have hst0_len : (st 0).len = 0 := rfl
  have hst0_freq : ∀ ι W, (st 0).freq ι W = 0 := fun _ _ ↦ rfl
  have hm_strict : StrictMono fun k ↦ (st k).len := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    change (cbSeq k).st.len < (trSeq k).next.st.len
    rw [(trSeq k).hnext_len]
    have h1 := (max_lt_iff.mp (trSeq k).hα_gt_min).1
    have h2 := (trSeq k).hα_lt_β
    have h3 := (trSeq k).hβ_lt_γ
    have h4 := (trSeq k).hv1
    omega
  have hlen_step_eq : ∀ k : ℕ, (st (k + 1)).len = (trSeq k).γ + (trSeq k).v :=
    fun k ↦ (trSeq k).hnext_len
  let c : ∀ k : ℕ, BinWord (k + 1) → DigitWord D.card (st k).len →
      DigitWord D.card (stageStep (fun j ↦ (st j).len) k) → ℤ := fun k ι P J ↦
    let hstep_eq : stageStep (fun j ↦ (st j).len) k =
        ((trSeq k).γ + (trSeq k).v) - (cbSeq k).st.len := by
      change (st (k + 1)).len - (cbSeq k).st.len = ((trSeq k).γ + (trSeq k).v) - (cbSeq k).st.len
      rw [hlen_step_eq k]
    (trSeq k).c_next ι P (hstep_eq ▸ J)
  have hJ_core : ∀ k ι (W : DigitWord D.card (st k).len),
      W ∈ Jseq (st k).len → (st k).freq ι W = (wordEval q l W : ℤ) := by
    intro k ι W hW
    rcases k with _ | k
    · have hle0 : (st 0).len ≤ γ_seq 0 := by change 0 ≤ 2; omega
      rw [hJ_char 0 (st 0).len hle0] at hW
      exact (cbSeq 0).hJ_core ι W hW
    · have hle_α : (st (k + 1)).len ≤ (trSeq (k + 1)).α := by
        have h1 := (max_lt_iff.mp (trSeq (k + 1)).hα_gt_min).1
        change (st (k + 1)).len + 3 < (trSeq (k + 1)).α at h1
        omega
      have hle_γ2 : (st (k + 1)).len ≤ γ_seq (k + 2) := by
        have h2 := (trSeq (k + 1)).hα_lt_β
        have h3 := (trSeq (k + 1)).hβ_lt_γ
        rw [hγ_succ (k + 1)]
        omega
      rw [hJ_char (k + 2) (st (k + 1)).len hle_γ2, hF_succ (k + 1)] at hW
      change wordEval q l W ∈ (trSeq (k + 1)).F_next at hW
      have hmod := (trSeq (k + 1)).hF_mod (wordEval q l W) hW
      have hlt_pow : wordEval q l W < q ^ (trSeq (k + 1)).α :=
        (wordEval_lt_pow hq2 hl.2.2.2.2 W).trans_le (Nat.pow_le_pow_right (by omega) hle_α)
      rw [Nat.mod_eq_of_lt hlt_pow] at hmod
      exact (cbSeq (k + 1)).hJ_core ι W hmod
  obtain ⟨hspec_all, hdecomp_all, hinj_all, hnat_all⟩ :=
    recursive_spectral_extension hl hHad' ha hJ_inc hJ_pref st hst0_len hst0_freq hm_strict
      (fun k ↦ (trSeq k).hextra_app)
      c
      (fun k ι P ↦ by
        dsimp only [c]
        rw [cast_zeroWord D.card]
        exact (trSeq k).hc_zero ι P)
      (fun k ι W ↦ by
        have hlen_next := hlen_step_eq k
        let W' : DigitWord D.card ((trSeq k).γ + (trSeq k).v) := hlen_next ▸ W
        have hrec := (trSeq k).hfreq_step ι W'
        have hW_back : (hlen_next.symm ▸ W') = W :=
          cast_symm_cast (α := DigitWord D.card) hlen_next W
        rw [hW_back] at hrec
        have hle1 : (st k).len ≤ (st (k + 1)).len := hm_strict.monotone (Nat.le_succ k)
        have hle2 : (cbSeq k).st.len ≤ (trSeq k).γ + (trSeq k).v := by
          have := (max_lt_iff.mp (trSeq k).hα_gt_min).1
          have := (trSeq k).hα_lt_β
          have := (trSeq k).hβ_lt_γ
          omega
        have hpre_eq : prefixWord hle2 W' = prefixWord hle1 W :=
          prefixWord_cast_right hle1 hle2 hlen_next W
        have hsuf_eq : (congrArg (· - (cbSeq k).st.len) hlen_next ▸ suffixWord hle1 W) =
            suffixWord hle2 W' :=
          suffixWord_cast_right hle1 hle2 hlen_next W
        rw [hrec, hpre_eq]
        congr 1
        · congr 1
          rw [← hsuf_eq, wordEval_cast]
        · dsimp only [c]
          congr 1
          · rw [hlen_next]
          · congr 1
            exact hsuf_eq.symm)
      hJ_core epsOf (fun t ↦ by
        by_cases ht : t ∈ hadamardMultipliersPos q D L'
        · have h1 := (hsel_props t ht).1
          simp only [epsOf, dite_eq_left ht] at h1 ⊢
          exact h1
        · simp only [epsOf, dite_eq_right ht]
          exact zero_lt_one)
      (fun k ι W ↦ by
        have hlen_next := hlen_step_eq k
        let W' : DigitWord D.card ((trSeq k).γ + (trSeq k).v) := hlen_next ▸ W
        have hb := (trSeq k).htail_bd ι W'
        have hW_back : (hlen_next.symm ▸ W') = W :=
          cast_symm_cast (α := DigitWord D.card) hlen_next W
        rw [hW_back, ← hlen_next] at hb
        exact hb)
      (fun k ↦ (trSeq k).extraOf)
      (fun k ι ↦ (trSeq k).hextra_sub ι)
      (fun k ι x hx ↦ (trSeq k).hextra_new ι x hx)
      (fun k ι x hx ↦ by
        have h1 := (trSeq k).hextra_ge_pow ι x hx
        rwa [hlen_step_eq k])
      (fun k ι ↦ by
        have hlen_next := hlen_step_eq k
        have hdec := (trSeq k).hextra_decomp ι
        have hle_α1 : (trSeq k).γ + (trSeq k).v ≤ (trSeq (k + 1)).α := by
          have h1 := (max_lt_iff.mp (trSeq (k + 1)).hα_gt_min).1
          change (trSeq k).next.st.len + 3 < (trSeq (k + 1)).α at h1
          rw [(trSeq k).hnext_len] at h1
          omega
        have hle_γ2 : (trSeq k).γ + (trSeq k).v ≤ γ_seq (k + 2) := by
          have h2 := (trSeq (k + 1)).hα_lt_β
          have h3 := (trSeq (k + 1)).hβ_lt_γ
          rw [hγ_succ (k + 1)]
          omega
        have hJ_next :
            {W : DigitWord D.card ((trSeq k).γ + (trSeq k).v) |
              wordEval q l W ∈ (trSeq k).F_next} =
            Jseq ((trSeq k).γ + (trSeq k).v) := by
          rw [hJ_char (k + 2) _ hle_γ2, hF_succ (k + 1)]
          ext W
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hW
            rw [← hF_succ k] at hW
            exact (trSeq (k + 1)).hF_sub hW
          · intro hW
            have hmod := (trSeq (k + 1)).hF_mod (wordEval q l W) hW
            have hlt_pow : wordEval q l W < q ^ (trSeq (k + 1)).α :=
              (wordEval_lt_pow hq2 hl.2.2.2.2 W).trans_le (Nat.pow_le_pow_right (by omega) hle_α1)
            rw [Nat.mod_eq_of_lt hlt_pow] at hmod
            change wordEval q l W ∈ F_seq (k + 1) at hmod
            rw [hF_succ k] at hmod
            exact hmod
        rw [hJ_next] at hdec
        have hJ_cast :
            (wordEval q l '' Jseq ((trSeq k).γ + (trSeq k).v)) =
            (wordEval q l '' Jseq (st (k + 1)).len) := by
          ext y
          simp only [Set.mem_image]
          constructor
          · rintro ⟨W', hW', rfl⟩
            refine ⟨hlen_next.symm ▸ W', ?_, wordEval_cast q D.card l hlen_next.symm W'⟩
            generalize (st (k + 1)).len = L at hlen_next ⊢
            subst hlen_next; exact hW'
          · rintro ⟨W, hW, rfl⟩
            refine ⟨hlen_next ▸ W, ?_, wordEval_cast q D.card l hlen_next W⟩
            generalize (st (k + 1)).len = L at hlen_next W
            subst hlen_next; exact hW
        have hrange_lhs :
            Set.range (fun W : DigitWord D.card (st (k + 1)).len ↦ ((st (k + 1)).freq ι W : ℝ)) =
            Set.range (fun W' : DigitWord D.card ((trSeq k).γ + (trSeq k).v) ↦
              ((trSeq k).next.st.freq ι (hlen_next.symm ▸ W') : ℝ)) := by
          ext y
          simp only [Set.mem_range]
          constructor
          · rintro ⟨W, rfl⟩
            exact ⟨hlen_next ▸ W, by
              rw [cast_symm_cast (α := DigitWord D.card) hlen_next W]⟩
          · rintro ⟨W', rfl⟩
            exact ⟨hlen_next.symm ▸ W', rfl⟩
        rw [hrange_lhs, hdec, hJ_cast])
      (fun k ι₁ ι₂ hne ↦ (trSeq k).hextra_last ι₁ ι₂ hne)
  let Λ : BinSeq → Set ℝ := fun I ↦
    ⋃ k : ℕ, Set.range fun W : DigitWord D.card (st (k + 1)).len ↦
      ((st (k + 1)).freq (binPrefix (k + 1) I) W : ℝ)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  refine ⟨Λ, fun I I' heq ↦ by_contra fun hne ↦ hinj_all I I' hne heq, fun I ↦ ?_⟩
  obtain ⟨E_I, hΛ_eq, _, _, hE_lac⟩ := hdecomp_all I
  change Λ I = wordSpectrum q l Jseq ∪ E_I at hΛ_eq
  refine ⟨⟨?_, ?_, ?_⟩, hnat_all I⟩
  · intro a_r ha_r
    obtain ⟨t, ht_mem, rfl⟩ := ha_r
    rw [← hmult_eq] at ht_mem
    exact hspec_all I t ht_mem
  · rw [hΛ_eq, beurlingDim_union_eq_of_isLacunary hq_gt1 hE_lac]
    exact hCal.beurlingDim_eq hl hs0
  · rw [hΛ_eq, upperBeurlingDensity_union_eq_of_isLacunary hq_gt1 hE_lac hs0]
    exact hCal.upperBeurlingDensity_eq hl

/-- **Main Theorem (Theorem 1.1)**: for every one-dimensional Hadamard triple $(q, D, L)$ with
$2 \le \#D = \#L < q$, every $0 < s < \log \#D / \log q$, and every $\zeta \in [0, +\infty]$, the
prescribed-density spectral eigen-subspace $V^{(s)}_\zeta(\mu_{q,D}, \mathcal{T})$ has cardinality
$2^{\aleph_0}$. -/
theorem card_spectralEigenSubspaceDensity_eq_continuum {q m : ℕ} {D L : Finset ℤ}
    (hHad : IsHadamardTriple1D q D L) (hm : 2 ≤ m) (hD_card : D.card = m) (hL_card : L.card = m)
    (hmq : m < q) {s : ℝ} (hs0 : 0 < s) (hs_lt : s < similarityDim q m) (ζ : ℝ≥0∞) :
    #(spectralEigenSubspaceDensity (selfSimilarMeasure q D) (intMultipliersReal q D L) s ζ) =
      Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · let V := spectralEigenSubspaceDensity (selfSimilarMeasure q D) (intMultipliersReal q D L) s ζ
    have h1A := one_mem_intMultipliersReal hHad
    have h_surj : Function.Surjective
        (fun f : ℕ → ℝ ↦ (⟨Set.range f, Set.range_nonempty f, Set.countable_range f⟩ :
          {Λ : Set ℝ // Λ.Nonempty ∧ Λ.Countable})) := by
      rintro ⟨Λ, hne, hcnt⟩
      obtain ⟨f, rfl⟩ := hcnt.exists_eq_range hne
      exact ⟨f, Subtype.ext rfl⟩
    let injToCnt : V → {Λ : Set ℝ // Λ.Nonempty ∧ Λ.Countable} := fun x ↦
      ⟨x.1, nonempty_of_mem_spectralEigenSubspace h1A x.2.1,
        countable_of_mem_spectralEigenSubspaceDensity hHad x.2⟩
    have hinj : Function.Injective injToCnt :=
      fun _ _ hxy ↦ Subtype.ext
        (congrArg (Subtype.val : {Λ : Set ℝ // Λ.Nonempty ∧ Λ.Countable} → Set ℝ) hxy)
    have hcut_inj : Function.Injective (fun x : ℝ ↦ {r : ℚ | (r : ℝ) < x}) := by
      intro x y hxy
      dsimp only at hxy
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨r, hxr, hry⟩ := exists_rat_btwn hlt
        have hr : r ∈ {r : ℚ | (r : ℝ) < y} := hry
        rw [← hxy] at hr
        exact not_lt_of_gt hxr hr
      · obtain ⟨r, hyr, hrx⟩ := exists_rat_btwn hgt
        have hr : r ∈ {r : ℚ | (r : ℝ) < x} := hrx
        rw [hxy] at hr
        exact not_lt_of_gt hyr hr
    have hreal_le : #ℝ ≤ Cardinal.continuum := by
      calc
        #ℝ ≤ #(Set ℚ) := Cardinal.mk_le_of_injective hcut_inj
        _ = (2 : Cardinal) ^ (#ℚ) := Cardinal.mk_set
        _ = Cardinal.continuum := by simp [Cardinal.two_power_aleph0]
    calc
      #V ≤ #{Λ : Set ℝ // Λ.Nonempty ∧ Λ.Countable} := Cardinal.mk_le_of_injective hinj
      _ ≤ #(ℕ → ℝ) := Cardinal.mk_le_of_surjective h_surj
      _ = (#ℝ) ^ (#ℕ) := by simp only [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id]
      _ ≤ Cardinal.continuum ^ Cardinal.aleph0 := by
          rw [Cardinal.mk_nat]
          exact Cardinal.power_le_power_right hreal_le
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
  · obtain ⟨Φ, hΦ_inj, hΦ_mem⟩ :=
      exists_continuum_family_spectralEigenSubspaceDensity hHad hm hD_card hL_card hmq hs0 hs_lt ζ
    let toV : BinSeq →
        spectralEigenSubspaceDensity (selfSimilarMeasure q D) (intMultipliersReal q D L) s ζ :=
      fun I ↦ ⟨Φ I, (hΦ_mem I).1⟩
    have htoV_inj : Function.Injective toV :=
      fun _ _ h ↦ hΦ_inj (congrArg Subtype.val h)
    calc
      Cardinal.continuum = #BinSeq := by
          simp [Cardinal.mk_pi, Cardinal.two_power_aleph0]
      _ ≤ #(spectralEigenSubspaceDensity (selfSimilarMeasure q D)
            (intMultipliersReal q D L) s ζ) :=
          Cardinal.mk_le_of_injective htoV_inj

/-- **Theorem 1.1 (nonnegative-integer zero-minimum refinement)**: the subcollection of spectra in
$V^{(s)}_\zeta(\mu_{q,D}, \mathcal{T})$ contained in $\mathbb{Z}_{\ge 0}$ and containing $0$ also
has cardinality $2^{\aleph_0}$. -/
theorem card_spectralEigenSubspaceDensity_nat_zero_eq_continuum {q m : ℕ} {D L : Finset ℤ}
    (hHad : IsHadamardTriple1D q D L) (hm : 2 ≤ m) (hD_card : D.card = m) (hL_card : L.card = m)
    (hmq : m < q) {s : ℝ} (hs0 : 0 < s) (hs_lt : s < similarityDim q m) (ζ : ℝ≥0∞) :
    #({Λ ∈ spectralEigenSubspaceDensity (selfSimilarMeasure q D)
        (intMultipliersReal q D L) s ζ |
        (0 : ℝ) ∈ Λ ∧ Λ ⊆ Set.range ((↑) : ℕ → ℝ)} : Set (Set ℝ)) =
      Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · calc
      #({Λ ∈ spectralEigenSubspaceDensity (selfSimilarMeasure q D)
          (intMultipliersReal q D L) s ζ |
          (0 : ℝ) ∈ Λ ∧ Λ ⊆ Set.range ((↑) : ℕ → ℝ)} : Set (Set ℝ))
        ≤ #(spectralEigenSubspaceDensity (selfSimilarMeasure q D)
            (intMultipliersReal q D L) s ζ) :=
          Cardinal.mk_le_mk_of_subset fun _ h ↦ h.1
      _ = Cardinal.continuum :=
          card_spectralEigenSubspaceDensity_eq_continuum hHad hm hD_card hL_card hmq hs0 hs_lt ζ
  · obtain ⟨Φ, hΦ_inj, hΦ_mem⟩ :=
      exists_continuum_family_spectralEigenSubspaceDensity hHad hm hD_card hL_card hmq hs0 hs_lt ζ
    let SubV := {Λ ∈ spectralEigenSubspaceDensity (selfSimilarMeasure q D)
      (intMultipliersReal q D L) s ζ | (0 : ℝ) ∈ Λ ∧ Λ ⊆ Set.range ((↑) : ℕ → ℝ)}
    let toSubV : BinSeq → SubV := fun I ↦
      ⟨Φ I, (hΦ_mem I).1, (hΦ_mem I).2.1, fun x hx ↦ by
        obtain ⟨n, rfl⟩ := (hΦ_mem I).2.2 x hx
        exact ⟨n, rfl⟩⟩
    have htoSubV_inj : Function.Injective toSubV :=
      fun _ _ h ↦ hΦ_inj (congrArg Subtype.val h)
    calc
      Cardinal.continuum = #BinSeq := by
          simp [Cardinal.mk_pi, Cardinal.two_power_aleph0]
      _ ≤ #SubV := Cardinal.mk_le_of_injective htoSubV_inj

/-! ### 4. Intended-Domain Non-Vacuity and Full-Digit Necessity Witnesses -/

/-- **Intended-domain instantiation**: for the Jorgensen–Pedersen quarter-Cantor Hadamard triple
$(4, \{0, 2\}, \{0, 1\})$ ($r_0 = \log 2 / \log 4 = 1/2$), at $s = 1/4$ and $\zeta = 1$,
$\#V^{(1/4)}_1(\mu_{4, \{0, 2\}}, \mathcal{T}) = 2^{\aleph_0}$. -/
theorem card_spectralEigenSubspaceDensity_quarterCantor :
    #(spectralEigenSubspaceDensity (selfSimilarMeasure 4 {0, 2})
      (intMultipliersReal 4 {0, 2} {0, 1}) (1 / 4) 1) = Cardinal.continuum := by
  have hr0 : similarityDim 4 2 = 1 / 2 := by
    change Real.log ((2 : ℕ) : ℝ) / Real.log ((4 : ℕ) : ℝ) = 1 / 2
    have h4 : ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow, Nat.cast_ofNat]
    have hlog2 : Real.log ((2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]
  exact card_spectralEigenSubspaceDensity_eq_continuum
    isHadamardTriple1D_quarterCantor le_rfl (by decide) (by decide) (by norm_num)
    (by norm_num) (by rw [hr0]; norm_num) 1

private lemma digitMask_zero_one_eq_zero_iff (ξ : ℝ) :
    digitMask {0, 1} ξ = 0 ↔ ∃ m : ℤ, 2 * ξ = (2 * m + 1 : ℤ) := by
  rw [digitMask_def, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  simp only [Finset.card_insert_of_notMem (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
    Finset.card_singleton, Int.cast_zero, Int.cast_one]
  have h1_term : Complex.exp (-(2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (ξ : ℂ))) = 1 := by
    simp
  have h2_term : Complex.exp (-(2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ) * (ξ : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ))) := by
    congr 1; simp
  rw [h1_term, h2_term]
  constructor
  · intro h0
    have hsum0 : (1 : ℂ) + Complex.exp (-(2 * Real.pi * Complex.I * ξ)) = 0 := by
      have h2 : (((1 + 1 : ℕ) : ℝ) : ℂ)⁻¹ ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h0).resolve_left h2
    have hexp_neg1 : Complex.exp (-(2 * Real.pi * Complex.I * ξ)) =
        Complex.exp (Real.pi * Complex.I) := by
      rw [Complex.exp_pi_mul_I]
      exact eq_neg_of_add_eq_zero_right hsum0
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_neg1
    have hpi_ne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
    have hc : -(2 * (ξ : ℂ)) = (1 : ℂ) + 2 * (n : ℂ) := by
      apply mul_right_cancel₀ hpi_ne
      calc
        -(2 * (ξ : ℂ)) * (Real.pi * Complex.I)
            = -(2 * Real.pi * Complex.I * ξ) := by ring
        _ = Real.pi * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = ((1 : ℂ) + 2 * (n : ℂ)) * (Real.pi * Complex.I) := by ring
    have hz : -(2 * ξ) = (1 : ℝ) + 2 * (n : ℝ) := by exact_mod_cast hc
    refine ⟨-n - 1, ?_⟩
    push_cast
    linarith
  · rintro ⟨m, hm⟩
    have hc : -(2 * Real.pi * Complex.I * ξ) =
        Real.pi * Complex.I + ((-m - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hmc : 2 * (ξ : ℂ) = ((2 * m + 1 : ℤ) : ℂ) := by exact_mod_cast hm
      push_cast at hmc ⊢
      calc
        -(2 * (Real.pi : ℂ) * Complex.I * ξ)
            = -(Real.pi * Complex.I * (2 * ξ)) := by ring
        _ = -(Real.pi * Complex.I * (2 * (m : ℂ) + 1)) := by rw [hmc]
        _ = Real.pi * Complex.I + (-(m : ℂ) - 1) * (2 * Real.pi * Complex.I) := by ring
    rw [hc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_mul_I]
    norm_num

private lemma fourierTransform_binaryUnitInterval_eq_zero_iff (ξ : ℝ) :
    fourierTransform (selfSimilarMeasure 2 {0, 1}) ξ = 0 ↔
      ∃ n : ℤ, n ≠ 0 ∧ ξ = (n : ℝ) := by
  have hq : 2 ≤ (2 : ℕ) := le_rfl
  have hD : ({0, 1} : Finset ℤ).Nonempty := ⟨0, by simp⟩
  have := isProbabilityMeasure_selfSimilarMeasure hq hD
  have hprod_eq : ∀ K : ℕ, fourierTransform (selfSimilarMeasure 2 {0, 1}) ξ =
      (∏ k ∈ Finset.range K, digitMask {0, 1} (ξ / (2 : ℝ) ^ (k + 1))) *
        fourierTransform (selfSimilarMeasure 2 {0, 1}) (ξ / (2 : ℝ) ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [ih, fourierTransform_selfSimilarMeasure_eq_mul hq hD 1 (ξ / (2 : ℝ) ^ K),
        selfSimilarPartialMeasure_one,
        fourierTransform_uniformFinsetMeasure_scaledDigitFinset (by omega), pow_one,
        Nat.cast_ofNat, div_div, ← pow_succ, Finset.prod_range_succ, mul_assoc]
  constructor
  · intro h0
    have ht0 : Tendsto (fun K : ℕ ↦ ξ / (2 : ℝ) ^ K) atTop (𝓝 0) := by
      simp_rw [div_eq_mul_inv, ← inv_pow]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul ξ
    have ht_mu : Tendsto (fun K : ℕ ↦
        fourierTransform (selfSimilarMeasure 2 {0, 1}) (ξ / (2 : ℝ) ^ K)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, fourierTransform_zero] using
        ((continuous_fourierTransform (selfSimilarMeasure 2 {0, 1})).tendsto 0).comp ht0
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (ht_mu.eventually_ne (one_ne_zero : (1 : ℂ) ≠ 0))
    have hK_ne := hK K le_rfl
    have hp := hprod_eq K
    rw [h0] at hp
    have hfin_prod0 : ∏ k ∈ Finset.range K, digitMask {0, 1} (ξ / (2 : ℝ) ^ (k + 1)) = 0 :=
      (mul_eq_zero.mp hp.symm).resolve_right hK_ne
    obtain ⟨k, _, hk0⟩ := Finset.prod_eq_zero_iff.mp hfin_prod0
    obtain ⟨m, hm⟩ := (digitMask_zero_one_eq_zero_iff _).mp hk0
    have h2pow_ne : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hξ_eq : ξ = ((2 ^ k * (2 * m + 1) : ℤ) : ℝ) := by
      have hm2 : 2 * ξ = ((2 * m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (k + 1) := by
        rw [← hm]; field_simp [h2pow_ne]
      have hk_pow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
      rw [hk_pow] at hm2
      push_cast at hm2 ⊢
      linarith
    refine ⟨2 ^ k * (2 * m + 1), ?_, hξ_eq⟩
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega)
  · rintro ⟨n, hn, rfl⟩
    let K' : ℕ := n.natAbs
    have hK : n.natAbs < 2 ^ (K' + 1) :=
      (Nat.lt_pow_self (by norm_num : 1 < 2)).trans
        (Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self K'))
    rw [hprod_eq (K' + 1)]
    have hex_factor : ∃ k < K' + 1, ∃ m : ℤ,
        2 * ((n : ℝ) / (2 : ℝ) ^ (k + 1)) = (2 * m + 1 : ℤ) := by
      let v2 : ℕ := n.natAbs.factorization 2
      have hv2_le : v2 ≤ K' := by
        have hdvd : 2 ^ v2 ∣ n.natAbs := Nat.ordProj_dvd _ 2
        have hle : 2 ^ v2 ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdvd
        have hlt_pow : 2 ^ v2 < 2 ^ (K' + 1) := hle.trans_lt hK
        have hv2_lt := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt_pow
        omega
      refine ⟨v2, by omega, ?_⟩
      have hdvd_z : ((2 : ℤ) ^ v2) ∣ n := by
        exact_mod_cast (Int.ofNat_dvd_left.mpr (Nat.ordProj_dvd _ 2))
      have hndvd_z : ¬ ((2 : ℤ) ^ (v2 + 1)) ∣ n := by
        have hnd := Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr hn) Nat.prime_two
        exact_mod_cast (mt Int.ofNat_dvd_left.mp hnd)
      obtain ⟨q₀, hq₀⟩ := hdvd_z
      have hq₀_odd : q₀ % 2 ≠ 0 := by
        intro hev
        obtain ⟨r₀, hr₀⟩ := Int.dvd_of_emod_eq_zero hev
        apply hndvd_z
        refine ⟨r₀, ?_⟩
        rw [hq₀, hr₀, pow_succ]; ring
      have hmod1 : q₀ % 2 = 1 := by omega
      let m : ℤ := q₀ / 2
      have hq₀_eq : q₀ = 2 * m + 1 := by
        have := Int.emod_add_mul_ediv q₀ 2
        omega
      refine ⟨m, ?_⟩
      have hn_real : (n : ℝ) = (2 : ℝ) ^ v2 * ((2 * m + 1 : ℤ) : ℝ) := by
        have h1 : n = (2 : ℤ) ^ v2 * (2 * m + 1) := by rw [hq₀, hq₀_eq]
        exact_mod_cast h1
      have h2pow_ne : (2 : ℝ) ^ (v2 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hn_real, pow_succ']
      field_simp [h2pow_ne]
    obtain ⟨k, hk_lt, m, hm⟩ := hex_factor
    have hfac0 : digitMask {0, 1} ((n : ℝ) / (2 : ℝ) ^ (k + 1)) = 0 :=
      (digitMask_zero_one_eq_zero_iff _).mpr ⟨m, hm⟩
    have hprod0 : ∏ j ∈ Finset.range (K' + 1), digitMask {0, 1} ((n : ℝ) / (2 : ℝ) ^ (j + 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hk_lt) hfac0
    rw [hprod0, zero_mul]

/-- **Full-digit necessity witness**: for $(q, D, L) = (2, \{0, 1\}, \{0, 1\})$ where
$\#D = q = 2$, every spectrum of $\mu_{2, \{0, 1\}}$ is a translate of $\mathbb{Z}$ and thus
has Beurling dimension $1$, so $V^{(s)}_\zeta(\mu_{2, \{0, 1\}}, \mathcal{T}) = \emptyset$ for
every $0 < s < 1$ and $\zeta \in [0, +\infty]$. -/
theorem spectralEigenSubspaceDensity_binaryUnitInterval_eq_empty {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (ζ : ℝ≥0∞) :
    spectralEigenSubspaceDensity (selfSimilarMeasure 2 {0, 1})
      (intMultipliersReal 2 {0, 1} {0, 1}) s ζ = ∅ := by
  ext Λ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hΛ
  have h1A := one_mem_intMultipliersReal isHadamardTriple1D_binaryUnitInterval
  have hspec1 : IsSpectrum (selfSimilarMeasure 2 {0, 1}) ((fun x : ℝ ↦ (1 : ℝ) * x) '' Λ) :=
    hΛ.1 1 h1A
  have hid : ((fun x : ℝ ↦ (1 : ℝ) * x) '' Λ) = Λ := by ext x; simp
  rw [hid] at hspec1
  obtain ⟨lam₀, hlam₀⟩ := nonempty_of_mem_spectralEigenSubspace h1A hΛ.1
  let Λ₀ : Set ℝ := (· + (-lam₀)) '' Λ
  have h0Λ₀ : (0 : ℝ) ∈ Λ₀ := ⟨lam₀, hlam₀, add_neg_cancel lam₀⟩
  have hspec₀ : IsSpectrum (selfSimilarMeasure 2 {0, 1}) Λ₀ := hspec1.image_add_right (-lam₀)
  have hq : 2 ≤ (2 : ℕ) := le_rfl
  have hD : ({0, 1} : Finset ℤ).Nonempty := ⟨0, by simp⟩
  have := isProbabilityMeasure_selfSimilarMeasure hq hD
  have hsub_int : Λ₀ ⊆ Set.range ((↑) : ℤ → ℝ) := by
    intro lam hlam
    by_cases hlam0 : lam = 0
    · exact ⟨0, by simp [hlam0]⟩
    · have horth := hspec₀.2.2.1
      have hne_sub : (⟨lam, hlam⟩ : Λ₀) ≠ ⟨0, h0Λ₀⟩ := fun h ↦ hlam0 (congrArg Subtype.val h)
      have hinner := orthonormal_iff_ite.mp horth ⟨lam, hlam⟩ ⟨0, h0Λ₀⟩
      simp only [hne_sub, ↓reduceIte, inner_posExpLp, sub_zero] at hinner
      obtain ⟨n, _, hlam_eq⟩ := (fourierTransform_binaryUnitInterval_eq_zero_iff lam).mp hinner
      exact ⟨n, hlam_eq.symm⟩
  have hint_sub : Set.range ((↑) : ℤ → ℝ) ⊆ Λ₀ := by
    rintro _ ⟨k, rfl⟩
    by_contra hk_not
    have hp := (isSpectrum_iff_parsevalSum_eq_one (selfSimilarMeasure 2 {0, 1}) Λ₀).mp
      hspec₀ (-(k : ℝ))
    rw [parsevalSum_def] at hp
    have hzero_term : ∀ l : Λ₀,
        ‖fourierTransform (selfSimilarMeasure 2 {0, 1}) (-(k : ℝ) + l.1)‖ ^ 2 = 0 := by
      intro l
      obtain ⟨m, hm⟩ := hsub_int l.2
      have hne_mk : m - k ≠ 0 := by
        intro heq
        have hmk : m = k := sub_eq_zero.mp heq
        apply hk_not
        rw [← hmk, hm]
        exact l.2
      have harg : -(k : ℝ) + l.1 = ((m - k : ℤ) : ℝ) := by rw [← hm]; push_cast; ring
      rw [harg, (fourierTransform_binaryUnitInterval_eq_zero_iff _).mpr ⟨m - k, hne_mk, rfl⟩,
        norm_zero, sq, mul_zero]
    simp only [hzero_term, tsum_zero] at hp
    norm_num at hp
  have hΛ₀_eq_int : Λ₀ = Set.range ((↑) : ℤ → ℝ) := Set.Subset.antisymm hsub_int hint_sub
  have hball_eq : ∀ h : ℝ, maxBallCount Λ h = maxBallCount Λ₀ h := by
    intro h
    refine le_antisymm ?_ ?_
    · refine iSup_le fun x ↦ ?_
      have himg_sub : (· + (-lam₀)) '' (Λ ∩ openIntervalBall x h) ⊆
          Λ₀ ∩ openIntervalBall (x - lam₀) h := by
        rintro _ ⟨y, hy, rfl⟩
        have hyb := mem_openIntervalBall_iff.mp hy.2
        refine ⟨⟨y, hy.1, rfl⟩, mem_openIntervalBall_iff.mpr ⟨by linarith, by linarith⟩⟩
      have henc : ((Λ ∩ openIntervalBall x h).encard : ℝ≥0∞) ≤
          ((Λ₀ ∩ openIntervalBall (x - lam₀) h).encard : ℝ≥0∞) := by
        rw [← (add_left_injective (-lam₀)).encard_image]
        exact ENat.toENNReal_mono (Set.encard_mono himg_sub)
      exact henc.trans (encard_inter_openIntervalBall_le_maxBallCount Λ₀ (x - lam₀) h)
    · refine iSup_le fun x ↦ ?_
      have himg_sub : (· + lam₀) '' (Λ₀ ∩ openIntervalBall x h) ⊆
          Λ ∩ openIntervalBall (x + lam₀) h := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨w, hw, hwz⟩ := hz.1
        have hzb := mem_openIntervalBall_iff.mp hz.2
        have hw_eq : z + lam₀ = w := by linarith
        have hz_mem : (· + lam₀) z ∈ Λ := by
          change z + lam₀ ∈ Λ
          rwa [hw_eq]
        exact ⟨hz_mem, mem_openIntervalBall_iff.mpr ⟨by linarith, by linarith⟩⟩
      have henc : ((Λ₀ ∩ openIntervalBall x h).encard : ℝ≥0∞) ≤
          ((Λ ∩ openIntervalBall (x + lam₀) h).encard : ℝ≥0∞) := by
        rw [← (add_left_injective lam₀).encard_image]
        exact ENat.toENNReal_mono (Set.encard_mono himg_sub)
      exact henc.trans (encard_inter_openIntervalBall_le_maxBallCount Λ (x + lam₀) h)
  let u : ℝ := (s + 1) / 2
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hsu : s < u := by dsimp [u]; linarith
  have hdens_top : upperBeurlingDensity u Λ = ⊤ := by
    rw [upperBeurlingDensity_def]
    refine eq_top_iff.mpr (le_of_forall_lt fun M hM ↦ ?_)
    rcases eq_or_ne M ⊤ with rfl | hM_top
    · exact absurd hM (lt_irrefl ⊤)
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have htend_inf : Tendsto (fun h : ℝ ↦ (h - 1) / h ^ u) atTop atTop := by
      have hpow : Tendsto (fun h : ℝ ↦ h ^ (1 - u)) atTop atTop := tendsto_rpow_atTop h1u
      have hsub0 : Tendsto (fun h : ℝ ↦ h ^ (-u)) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop hu0
      have hdiff := (hpow.atTop_add hsub0).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      refine Filter.tendsto_atTop_mono' atTop ?_ hdiff
      filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with h hh3
      have hh0 : 0 < h := by linarith
      rw [Real.rpow_sub hh0, Real.rpow_one, Real.rpow_neg hh0.le, inv_eq_one_div, ← add_div,
        mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hh0.le u)
      linarith
    obtain ⟨H, hH⟩ := Filter.eventually_atTop.mp
      (htend_inf.eventually_gt_atTop (max (M.toReal + 1) 2))
    refine lt_of_lt_of_le (b := ENNReal.ofReal (max (M.toReal + 1) 2)) ?_
      (Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault))
    · conv_lhs => rw [← ENNReal.ofReal_toReal hM_top]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
        ((lt_add_one M.toReal).trans_le (le_max_left _ _))
    · refine (Filter.eventually_gt_atTop (max H 2)).frequently.mono fun h hh ↦ ?_
      have hh2 : 2 < h := (le_max_right H 2).trans_lt hh
      have hhH : H < h := (le_max_left H 2).trans_lt hh
      have hh0 : 0 < h := by linarith
      let N : ℕ := Nat.floor h
      have hN_gt : h - 1 < (N : ℝ) := Nat.sub_one_lt_floor h
      have hsub_ball : ((Finset.range N).image (fun k : ℕ ↦ ((k : ℤ) : ℝ)) : Set ℝ) ⊆
          Λ₀ ∩ openIntervalBall 0 h := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_image] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        rw [Finset.mem_range] at hk
        refine ⟨hΛ₀_eq_int ▸ ⟨(k : ℤ), rfl⟩, ?_⟩
        rw [mem_openIntervalBall_iff, Int.cast_natCast]
        have hk_r : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk
        exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith [Nat.floor_le hh0.le]⟩
      have hcard_ball : (N : ℝ≥0∞) ≤ maxBallCount Λ h := by
        rw [hball_eq h]
        have hfin_img : ((Finset.range N).image (fun k : ℕ ↦ ((k : ℤ) : ℝ)) : Set ℝ).Finite :=
          Finset.finite_toSet _
        have hinj_img : Function.Injective (fun k : ℕ ↦ ((k : ℤ) : ℝ)) :=
          fun a b hab ↦ Int.ofNat.inj (Int.cast_injective hab)
        have henc : (((Finset.range N).image (fun k : ℕ ↦ ((k : ℤ) : ℝ)) : Set ℝ).encard : ℝ≥0∞) =
            (N : ℝ≥0∞) := by
          rw [← hfin_img.cast_ncard_eq, ENat.toENNReal_coe, Set.ncard_coe_finset,
            Finset.card_image_of_injective _ hinj_img, Finset.card_range]
        exact henc ▸ (Set.encard_mono hsub_ball |> ENat.toENNReal_mono) |>.trans
          (encard_inter_openIntervalBall_le_maxBallCount Λ₀ 0 h)
      have hpowu_pos : 0 < h ^ u := Real.rpow_pos_of_pos hh0 u
      calc
        ENNReal.ofReal (max (M.toReal + 1) 2)
          ≤ ENNReal.ofReal ((h - 1) / h ^ u) := ENNReal.ofReal_le_ofReal (hH h hhH.le).le
        _ ≤ ENNReal.ofReal ((N : ℝ) / h ^ u) :=
            ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hN_gt.le hpowu_pos.le)
        _ = (N : ℝ≥0∞) / ENNReal.ofReal (h ^ u) := by
            rw [ENNReal.ofReal_div_of_pos hpowu_pos, ENNReal.ofReal_natCast]
        _ ≤ maxBallCount Λ h / ENNReal.ofReal (h ^ u) := by gcongr
  have hdim_ge : ENNReal.ofReal u ≤ beurlingDim Λ :=
    le_beurlingDim_of_upperBeurlingDensity_pos hu0 (by rw [hdens_top]; exact ENNReal.zero_lt_top)
  rw [hΛ.2.1] at hdim_ge
  have hsu_le : u ≤ s := (ENNReal.ofReal_le_ofReal_iff hs0.le).mp hdim_ge
  linarith

end Papers.arxiv_2610_26146
