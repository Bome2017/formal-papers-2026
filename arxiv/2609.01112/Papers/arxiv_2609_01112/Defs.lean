module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, "Generalized
   Tan-Arlery-Rabaste-Lehmann-Ovarlez Lower Bound on Ambiguity Function of a Set of Sequences
   With Mismatched Filters", arXiv:2609.01112 (v1), https://arxiv.org/abs/2609.01112. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Ambiguity Functions, Low-Ambiguity Zones, and Weighted Mismatched Filter Matrices

This module defines the periodic and aperiodic cross-ambiguity functions (CAF), auto-ambiguity
functions (AAF), zero-Doppler correlation functions, low-ambiguity zones (LAZ), maximum AAF/CAF
sidelobe magnitudes, Doppler-shifted sequences and mismatched filters, weight vectors, and the
weighted circulant-block matrices $\mathbf{X}$ and $\mathbf{Y}$ used in the generalized
Tan-Arlery-Rabaste-Lehmann-Ovarlez lower bound.

## Main declarations

* `Papers.«arxiv-2609.01112».periodicExtend`, `Papers.«arxiv-2609.01112».aperiodicExtend`:
  periodic and zero-padded aperiodic extensions of finite complex sequences.
* `Papers.«arxiv-2609.01112».periodicCAF`, `Papers.«arxiv-2609.01112».aperiodicCAF`:
  periodic and aperiodic cross-ambiguity functions on a sequence set.
* `Papers.«arxiv-2609.01112».maxAAFSq`, `Papers.«arxiv-2609.01112».maxCAFSq`,
  `Papers.«arxiv-2609.01112».maxAFSq`: maximum squared AAF, CAF, and AF sidelobes over an LAZ.
* `Papers.«arxiv-2609.01112».aperiodicMismatchedCAF`,
  `Papers.«arxiv-2609.01112».periodicMismatchedCAF`:
  mismatched-filter cross-ambiguity functions for filter length $L_y = L_x + 2 L_s$.
* `Papers.«arxiv-2609.01112».zeroDelayMaxAFSq`, `Papers.«arxiv-2609.01112».mismatchedMaxAFSq`:
  maximum squared zero-delay AF and maximum squared LAZ AF sidelobes for mismatched filters.
* `Papers.«arxiv-2609.01112».IsWeightVector`, `Papers.«arxiv-2609.01112».lazRankBound`:
  normalized nonnegative delay/Doppler weight vectors and the rank bound
  $\min(M Z_x Z_y, L_x + L_y - 1)$.
* `Papers.«arxiv-2609.01112».dopplerSeq`, `Papers.«arxiv-2609.01112».dopplerFilter`,
  `Papers.«arxiv-2609.01112».weightedSeqMatrix`, `Papers.«arxiv-2609.01112».weightedFilterMatrix`:
  Doppler-shifted sequences/filters and weighted circulant-block matrices $\mathbf{X}, \mathbf{Y}$.

## Source correspondence

* Section II (`\label{Sec:Preli}`): sequence extensions, eq. (1) (`periodicCAF`, `aperiodicCAF`),
  LAZ `\boldsymbol{\Pi}`, eqs. (2)–(3) (`maxAAFSq`, `maxCAFSq`, `maxAFSq`).
* Section III (`\label{Sec:Proposed:Lower:Bound}`): eq. (4) (`aperiodicMismatchedCAF`,
  `periodicMismatchedCAF`), `zeroDelayMaxAFSq`, eqs. (7)–(8) (`dopplerSeqHat`, `dopplerSeq`,
  `dopplerFilter`), eqs. (10)–(11) (`IsWeightVector`), and eq. (12) (`weightedSeqMatrix`,
  `weightedFilterMatrix`).
-/

public section

namespace Papers.arxiv_2609_01112

open scoped BigOperators Matrix

/-- A length-`L` complex sequence is unimodular (unit-energy normalized) if every entry has
modulus `1 / √L`. -/
def IsUnimodularSeq {L : ℕ} (x : Fin L → ℂ) : Prop :=
  ∀ l : Fin L, ‖x l‖ = 1 / Real.sqrt L

@[simp]
lemma isUnimodularSeq_iff {L : ℕ} (x : Fin L → ℂ) :
    IsUnimodularSeq x ↔ ∀ l : Fin L, ‖x l‖ = 1 / Real.sqrt L :=
  Iff.rfl

/-- Periodic extension of a length-`L` sequence `x` to integer indices `k : ℤ`, taking
`x (k mod L)` when `0 < L` and `0` when `L = 0`. -/
def periodicExtend {L : ℕ} (x : Fin L → ℂ) (k : ℤ) : ℂ :=
  if hL : 0 < L then
    x ⟨k.natMod L, Int.natMod_lt (Nat.ne_of_gt hL)⟩
  else 0

lemma periodicExtend_def {L : ℕ} (x : Fin L → ℂ) (k : ℤ) :
    periodicExtend x k =
      if hL : 0 < L then x ⟨k.natMod L, Int.natMod_lt (Nat.ne_of_gt hL)⟩ else 0 := by
  delta periodicExtend; rfl

@[simp]
lemma periodicExtend_zero_len (x : Fin 0 → ℂ) (k : ℤ) :
    periodicExtend x k = 0 := by
  simp [periodicExtend]

@[simp]
lemma periodicExtend_of_lt {L : ℕ} (x : Fin L → ℂ) (l : ℕ) (hl : l < L) :
    periodicExtend x (l : ℤ) = x ⟨l, hl⟩ := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le l) hl
  have hmod : (l : ℤ).natMod L = l := by
    change ((l : ℤ) % (L : ℤ)).toNat = l
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg l) (Int.ofNat_lt.mpr hl)]
    exact Int.toNat_natCast l
  simp only [periodicExtend, hL, ↓reduceDIte]
  congr 1
  exact Fin.ext hmod

/-- Aperiodic (zero-padded) extension of a length-`L` sequence `x` to integer indices `k : ℤ`,
returning `x k` for `0 ≤ k < L` and `0` otherwise. -/
def aperiodicExtend {L : ℕ} (x : Fin L → ℂ) (k : ℤ) : ℂ :=
  if hk : 0 ≤ k ∧ k < (L : ℤ) then
    x ⟨k.toNat, by omega⟩
  else 0

lemma aperiodicExtend_def {L : ℕ} (x : Fin L → ℂ) (k : ℤ) :
    aperiodicExtend x k =
      if hk : 0 ≤ k ∧ k < (L : ℤ) then x ⟨k.toNat, by omega⟩ else 0 := by
  delta aperiodicExtend; rfl

@[simp]
lemma aperiodicExtend_of_neg {L : ℕ} (x : Fin L → ℂ) {k : ℤ} (hk : k < 0) :
    aperiodicExtend x k = 0 := by
  simp [aperiodicExtend, not_le.mpr hk]

@[simp]
lemma aperiodicExtend_of_ge {L : ℕ} (x : Fin L → ℂ) {k : ℤ} (hk : (L : ℤ) ≤ k) :
    aperiodicExtend x k = 0 := by
  simp [aperiodicExtend, not_lt.mpr hk]

@[simp]
lemma aperiodicExtend_of_lt {L : ℕ} (x : Fin L → ℂ) (l : ℕ) (hl : l < L) :
    aperiodicExtend x (l : ℤ) = x ⟨l, hl⟩ := by
  have hk : 0 ≤ (l : ℤ) ∧ (l : ℤ) < (L : ℤ) := ⟨Int.natCast_nonneg l, Int.ofNat_lt.mpr hl⟩
  simp [aperiodicExtend, hk]

/-- Periodic cross-ambiguity function (CAF) between `x m` and `x n` at delay `τ` and Doppler `ν`. -/
noncomputable def periodicCAF {M L : ℕ} (x : Fin M → Fin L → ℂ) (m n : Fin M) (τ ν : ℤ) : ℂ :=
  ∑ l : Fin L, periodicExtend (x m) ((l : ℤ) - τ) * star (x n l) *
    Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (l : ℂ) / (L : ℂ))

lemma periodicCAF_def {M L : ℕ} (x : Fin M → Fin L → ℂ) (m n : Fin M) (τ ν : ℤ) :
    periodicCAF x m n τ ν =
      ∑ l : Fin L, periodicExtend (x m) ((l : ℤ) - τ) * star (x n l) *
        Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (l : ℂ) / (L : ℂ)) := by
  delta periodicCAF; rfl

/-- Aperiodic cross-ambiguity function (CAF) between `x m` and `x n` at delay `τ` and Doppler
`ν`. -/
noncomputable def aperiodicCAF {M L : ℕ} (x : Fin M → Fin L → ℂ) (m n : Fin M) (τ ν : ℤ) : ℂ :=
  ∑ l : Fin L, aperiodicExtend (x m) ((l : ℤ) - τ) * star (x n l) *
    Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (l : ℂ) / (L : ℂ))

lemma aperiodicCAF_def {M L : ℕ} (x : Fin M → Fin L → ℂ) (m n : Fin M) (τ ν : ℤ) :
    aperiodicCAF x m n τ ν =
      ∑ l : Fin L, aperiodicExtend (x m) ((l : ℤ) - τ) * star (x n l) *
        Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (l : ℂ) / (L : ℂ)) := by
  delta aperiodicCAF; rfl

/-- Periodic auto-ambiguity function (AAF) of sequence `x m`. -/
noncomputable def periodicAAF {M L : ℕ} (x : Fin M → Fin L → ℂ) (m : Fin M) (τ ν : ℤ) : ℂ :=
  periodicCAF x m m τ ν

/-- Aperiodic auto-ambiguity function (AAF) of sequence `x m`. -/
noncomputable def aperiodicAAF {M L : ℕ} (x : Fin M → Fin L → ℂ) (m : Fin M) (τ ν : ℤ) : ℂ :=
  aperiodicCAF x m m τ ν

/-- Zero-Doppler periodic cross-correlation between `x m` and `x n`. -/
noncomputable def periodicCorr {M L : ℕ} (x : Fin M → Fin L → ℂ) (m n : Fin M) (τ : ℤ) : ℂ :=
  periodicCAF x m n τ 0

/-- Zero-Doppler aperiodic cross-correlation between `x m` and `x n`. -/
noncomputable def aperiodicCorr {M L : ℕ} (x : Fin M → Fin L → ℂ) (m n : Fin M) (τ : ℤ) : ℂ :=
  aperiodicCAF x m n τ 0

/-- Low-ambiguity zone (LAZ) `Π = { (τ, ν) : -Zx < τ < Zx ∧ -Zy < ν < Zy }`. -/
def lazZone (Zx Zy : ℕ) : Set (ℤ × ℤ) :=
  {p | -(Zx : ℤ) < p.1 ∧ p.1 < (Zx : ℤ) ∧ -(Zy : ℤ) < p.2 ∧ p.2 < (Zy : ℤ)}

@[simp]
lemma mem_lazZone_iff {Zx Zy : ℕ} {p : ℤ × ℤ} :
    p ∈ lazZone Zx Zy ↔ -(Zx : ℤ) < p.1 ∧ p.1 < (Zx : ℤ) ∧ -(Zy : ℤ) < p.2 ∧ p.2 < (Zy : ℤ) :=
  Iff.rfl

/-- Finite grid of integer delay-Doppler pairs in `lazZone Zx Zy`. -/
def lazGrid (Zx Zy : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ioo (-(Zx : ℤ)) (Zx : ℤ) ×ˢ Finset.Ioo (-(Zy : ℤ)) (Zy : ℤ)

@[simp]
lemma mem_lazGrid_iff {Zx Zy : ℕ} {p : ℤ × ℤ} :
    p ∈ lazGrid Zx Zy ↔ p ∈ lazZone Zx Zy := by
  simp [lazGrid, lazZone, and_assoc]

/-- Maximum squared auto-ambiguity sidelobe magnitude over `(τ, ν) ∈ lazZone Zx Zy \ {(0, 0)}`. -/
noncomputable def maxAAFSq {M : ℕ} (φ : Fin M → Fin M → ℤ → ℤ → ℂ) (Zx Zy : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin M)) ×ˢ (lazGrid Zx Zy \ {(0, 0)})).sup fun q =>
    ‖φ q.1 q.1 q.2.1 q.2.2‖₊ ^ 2 : NNReal)

/-- Maximum squared cross-ambiguity magnitude over `(τ, ν) ∈ lazZone Zx Zy` and `m ≠ m'`. -/
noncomputable def maxCAFSq {M : ℕ} (φ : Fin M → Fin M → ℤ → ℤ → ℂ) (Zx Zy : ℕ) : ℝ :=
  (((Finset.univ.offDiag : Finset (Fin M × Fin M)) ×ˢ lazGrid Zx Zy).sup fun q =>
    ‖φ q.1.1 q.1.2 q.2.1 q.2.2‖₊ ^ 2 : NNReal)

/-- Maximum squared ambiguity sidelobe magnitude over the LAZ:
`φ_max^2 = max { (φ_max^AAF)^2, (φ_max^CAF)^2 }`. -/
noncomputable def maxAFSq {M : ℕ} (φ : Fin M → Fin M → ℤ → ℤ → ℂ) (Zx Zy : ℕ) : ℝ :=
  max (maxAAFSq φ Zx Zy) (maxCAFSq φ Zx Zy)

/-- Aperiodic cross-ambiguity function between length-`Lx` sequence `x m` and length-`Ly`
mismatched filter `y n` with offset `Ls`. -/
noncomputable def aperiodicMismatchedCAF {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (m n : Fin M) (τ ν : ℤ) : ℂ :=
  ∑ l : Fin Ly, aperiodicExtend (x m) ((l : ℤ) - τ - (Ls : ℤ)) * star (y n l) *
    Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (l : ℂ) / (Ly : ℂ))

lemma aperiodicMismatchedCAF_def {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (m n : Fin M) (τ ν : ℤ) :
    aperiodicMismatchedCAF Ls x y m n τ ν =
      ∑ l : Fin Ly, aperiodicExtend (x m) ((l : ℤ) - τ - (Ls : ℤ)) * star (y n l) *
        Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (l : ℂ) / (Ly : ℂ)) := by
  delta aperiodicMismatchedCAF; rfl

/-- Periodic cross-ambiguity function between length-`Lx` sequence `x m` and length-`Ly`
mismatched filter `y n` with offset `Ls`. -/
noncomputable def periodicMismatchedCAF {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (m n : Fin M) (τ ν : ℤ) : ℂ :=
  ∑ l : Fin Ly, periodicExtend (x m) ((l : ℤ) - τ - (Ls : ℤ)) * star (y n l) *
    Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (l : ℂ) / (Ly : ℂ))

lemma periodicMismatchedCAF_def {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (m n : Fin M) (τ ν : ℤ) :
    periodicMismatchedCAF Ls x y m n τ ν =
      ∑ l : Fin Ly, periodicExtend (x m) ((l : ℤ) - τ - (Ls : ℤ)) * star (y n l) *
        Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (l : ℂ) / (Ly : ℂ)) := by
  delta periodicMismatchedCAF; rfl

/-- Maximum squared zero-delay auto-ambiguity magnitude `|φ_{max_0}^{m,m}|^2` over `|ν| < Zy`. -/
noncomputable def zeroDelayMaxAFSq {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (Zy : ℕ) (m : Fin M) : ℝ :=
  ((Finset.Ioo (-(Zy : ℤ)) (Zy : ℤ)).sup fun ν =>
    ‖aperiodicMismatchedCAF Ls x y m m 0 ν‖₊ ^ 2 : NNReal)

/-- Maximum squared auto-ambiguity sidelobe magnitude for mismatched filters over the LAZ. -/
noncomputable def mismatchedMaxAAFSq {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (Zx Zy : ℕ) : ℝ :=
  maxAAFSq (aperiodicMismatchedCAF Ls x y) Zx Zy

/-- Maximum squared cross-ambiguity magnitude for mismatched filters over the LAZ. -/
noncomputable def mismatchedMaxCAFSq {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (Zx Zy : ℕ) : ℝ :=
  maxCAFSq (aperiodicMismatchedCAF Ls x y) Zx Zy

/-- Maximum squared ambiguity sidelobe magnitude `φ_max^2` for mismatched filters over the LAZ. -/
noncomputable def mismatchedMaxAFSq {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (Zx Zy : ℕ) : ℝ :=
  maxAFSq (aperiodicMismatchedCAF Ls x y) Zx Zy

lemma mismatchedMaxAFSq_nonneg {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (Zx Zy : ℕ) :
    0 ≤ mismatchedMaxAFSq Ls x y Zx Zy :=
  le_max_of_le_left (NNReal.coe_nonneg _)

lemma zeroDelayMaxAFSq_nonneg {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (Zy : ℕ) (m : Fin M) :
    0 ≤ zeroDelayMaxAFSq Ls x y Zy m :=
  NNReal.coe_nonneg _

lemma norm_sq_le_zeroDelayMaxAFSq {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) {Zy : ℕ} (m : Fin M)
    {ν : ℤ} (hν1 : -(Zy : ℤ) < ν) (hν2 : ν < (Zy : ℤ)) :
    ‖aperiodicMismatchedCAF Ls x y m m 0 ν‖ ^ 2 ≤ zeroDelayMaxAFSq Ls x y Zy m := by
  let g : ℤ → NNReal := fun μ => ‖aperiodicMismatchedCAF Ls x y m m 0 μ‖₊ ^ 2
  have hmem : ν ∈ Finset.Ioo (-(Zy : ℤ)) (Zy : ℤ) := Finset.mem_Ioo.mpr ⟨hν1, hν2⟩
  have hle : g ν ≤ (Finset.Ioo (-(Zy : ℤ)) (Zy : ℤ)).sup g := Finset.le_sup hmem
  exact_mod_cast hle

private lemma norm_sq_le_maxAFSq_of_ne_pair {M : ℕ} (φ : Fin M → Fin M → ℤ → ℤ → ℂ)
    {Zx Zy : ℕ} {m : Fin M} {τ ν : ℤ} (h : (τ, ν) ≠ (0, 0))
    (hτ1 : -(Zx : ℤ) < τ) (hτ2 : τ < (Zx : ℤ))
    (hν1 : -(Zy : ℤ) < ν) (hν2 : ν < (Zy : ℤ)) :
    ‖φ m m τ ν‖ ^ 2 ≤ maxAFSq φ Zx Zy := by
  let g : Fin M × (ℤ × ℤ) → NNReal := fun q => ‖φ q.1 q.1 q.2.1 q.2.2‖₊ ^ 2
  have hgrid : (τ, ν) ∈ lazGrid Zx Zy \ {(0, 0)} :=
    Finset.mem_sdiff.mpr ⟨mem_lazGrid_iff.mpr ⟨hτ1, hτ2, hν1, hν2⟩,
      Finset.notMem_singleton.mpr h⟩
  have hmem : (m, (τ, ν)) ∈ (Finset.univ : Finset (Fin M)) ×ˢ (lazGrid Zx Zy \ {(0, 0)}) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ m, hgrid⟩
  have hle : g (m, (τ, ν)) ≤
      ((Finset.univ : Finset (Fin M)) ×ˢ (lazGrid Zx Zy \ {(0, 0)})).sup g :=
    Finset.le_sup hmem
  exact le_trans (by exact_mod_cast hle) (le_max_left _ _)

private lemma norm_sq_le_maxAFSq_of_ne_idx {M : ℕ} (φ : Fin M → Fin M → ℤ → ℤ → ℂ)
    {Zx Zy : ℕ} {m n : Fin M} (hmn : m ≠ n) {τ ν : ℤ}
    (hτ1 : -(Zx : ℤ) < τ) (hτ2 : τ < (Zx : ℤ))
    (hν1 : -(Zy : ℤ) < ν) (hν2 : ν < (Zy : ℤ)) :
    ‖φ m n τ ν‖ ^ 2 ≤ maxAFSq φ Zx Zy := by
  let g : (Fin M × Fin M) × (ℤ × ℤ) → NNReal := fun q => ‖φ q.1.1 q.1.2 q.2.1 q.2.2‖₊ ^ 2
  have hmem : ((m, n), (τ, ν)) ∈ (Finset.univ.offDiag : Finset (Fin M × Fin M)) ×ˢ lazGrid Zx Zy :=
    Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ m, Finset.mem_univ n, hmn⟩,
      mem_lazGrid_iff.mpr ⟨hτ1, hτ2, hν1, hν2⟩⟩
  have hle : g ((m, n), (τ, ν)) ≤
      ((Finset.univ.offDiag : Finset (Fin M × Fin M)) ×ˢ lazGrid Zx Zy).sup g :=
    Finset.le_sup hmem
  exact le_trans (by exact_mod_cast hle) (le_max_right _ _)

lemma norm_sq_le_mismatchedMaxAFSq_of_ne_pair {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) {Zx Zy : ℕ}
    {m : Fin M} {τ ν : ℤ} (h : (τ, ν) ≠ (0, 0))
    (hτ1 : -(Zx : ℤ) < τ) (hτ2 : τ < (Zx : ℤ))
    (hν1 : -(Zy : ℤ) < ν) (hν2 : ν < (Zy : ℤ)) :
    ‖aperiodicMismatchedCAF Ls x y m m τ ν‖ ^ 2 ≤ mismatchedMaxAFSq Ls x y Zx Zy :=
  norm_sq_le_maxAFSq_of_ne_pair (aperiodicMismatchedCAF Ls x y) h hτ1 hτ2 hν1 hν2

lemma norm_sq_le_mismatchedMaxAFSq_of_ne_idx {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) {Zx Zy : ℕ}
    {m n : Fin M} (hmn : m ≠ n) {τ ν : ℤ}
    (hτ1 : -(Zx : ℤ) < τ) (hτ2 : τ < (Zx : ℤ))
    (hν1 : -(Zy : ℤ) < ν) (hν2 : ν < (Zy : ℤ)) :
    ‖aperiodicMismatchedCAF Ls x y m n τ ν‖ ^ 2 ≤ mismatchedMaxAFSq Ls x y Zx Zy :=
  norm_sq_le_maxAFSq_of_ne_idx (aperiodicMismatchedCAF Ls x y) hmn hτ1 hτ2 hν1 hν2

/-- A real vector `w : Fin Z → ℝ` is a valid weight vector if its entries are nonnegative and
sum to `1`. -/
def IsWeightVector {Z : ℕ} (w : Fin Z → ℝ) : Prop :=
  (∀ i : Fin Z, 0 ≤ w i) ∧ ∑ i : Fin Z, w i = 1

@[simp]
lemma isWeightVector_iff {Z : ℕ} (w : Fin Z → ℝ) :
    IsWeightVector w ↔ (∀ i : Fin Z, 0 ≤ w i) ∧ ∑ i : Fin Z, w i = 1 :=
  Iff.rfl

/-- Uniform weight vector `i ↦ 1 / Z` on `Fin Z`. -/
noncomputable def uniformWeight (Z : ℕ) : Fin Z → ℝ :=
  fun _ => 1 / (Z : ℝ)

lemma uniformWeight_apply (Z : ℕ) (i : Fin Z) :
    uniformWeight Z i = 1 / (Z : ℝ) := by
  delta uniformWeight; rfl

lemma isWeightVector_uniformWeight {Z : ℕ} (hZ : 0 < Z) :
    IsWeightVector (uniformWeight Z) := by
  refine ⟨fun _ => by rw [uniformWeight_apply]; positivity, ?_⟩
  have hZ0 : (Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hZ)
  simp [uniformWeight_apply, hZ0]

/-- Rank upper bound `l_{Z_x, Z_y}^{L_x, L_y} = min(M * Z_x * Z_y, L_x + L_y - 1)`. -/
def lazRankBound (M Zx Zy Lx Ly : ℕ) : ℕ :=
  min (M * Zx * Zy) (Lx + Ly - 1)

lemma lazRankBound_def (M Zx Zy Lx Ly : ℕ) :
    lazRankBound M Zx Zy Lx Ly = min (M * Zx * Zy) (Lx + Ly - 1) := by
  delta lazRankBound; rfl

lemma lazRankBound_pos {M Zx Zy Lx Ly : ℕ}
    (hM : 0 < M) (hZx : 0 < Zx) (hZy : 0 < Zy) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    0 < lazRankBound M Zx Zy Lx Ly := by
  unfold lazRankBound
  exact lt_min (Nat.mul_pos (Nat.mul_pos hM hZx) hZy) (by omega)

/-- Doppler-shifted length-`Lx` sequence `\hat{x}^{m,u}` at Doppler index `u`. -/
noncomputable def dopplerSeqHat {Lx : ℕ} (Ly : ℕ) (x : Fin Lx → ℂ) (u : ℕ) (k : Fin Lx) : ℂ :=
  x k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) / (Ly : ℂ))

/-- Zero-padded Doppler-shifted sequence `x^{m,u}` of length `Lx + Ly - 1`. -/
noncomputable def dopplerSeq {Lx : ℕ} (Ly Ls : ℕ) (x : Fin Lx → ℂ) (u : ℕ)
    (k : Fin (Lx + Ly - 1)) : ℂ :=
  if hk : (k : ℕ) < Lx then
    dopplerSeqHat Ly x u ⟨k, hk⟩ *
      Complex.exp (2 * Real.pi * Complex.I * (Ls : ℂ) * (u : ℂ) / (Ly : ℂ))
  else 0

lemma dopplerSeq_def {Lx : ℕ} (Ly Ls : ℕ) (x : Fin Lx → ℂ) (u : ℕ)
    (k : Fin (Lx + Ly - 1)) :
    dopplerSeq Ly Ls x u k =
      if hk : (k : ℕ) < Lx then
        dopplerSeqHat Ly x u ⟨k, hk⟩ *
          Complex.exp (2 * Real.pi * Complex.I * (Ls : ℂ) * (u : ℂ) / (Ly : ℂ))
      else 0 := by
  delta dopplerSeq; rfl

/-- Doppler-shifted mismatched filter `y^{n,v}` of length `Lx + Ly - 1` (with `Ls ≤ Ly`). -/
noncomputable def dopplerFilter (Lx : ℕ) {Ly : ℕ} (Ls : ℕ) (hLs : Ls ≤ Ly)
    (y : Fin Ly → ℂ) (v : ℕ) (k : Fin (Lx + Ly - 1)) : ℂ :=
  if hk1 : (k : ℕ) < Ly - Ls then
    have hl : Ls + (k : ℕ) < Ly := by omega
    y ⟨Ls + (k : ℕ), hl⟩ *
      Complex.exp (2 * Real.pi * Complex.I * ((Ls + (k : ℕ) : ℕ) : ℂ) * (v : ℂ) / (Ly : ℂ))
  else if hk2 : Lx + Ly - 1 - Ls ≤ (k : ℕ) then
    have hl : (k : ℕ) - (Lx + Ly - 1 - Ls) < Ly := by omega
    y ⟨(k : ℕ) - (Lx + Ly - 1 - Ls), hl⟩ *
      Complex.exp
        (2 * Real.pi * Complex.I * (((k : ℕ) - (Lx + Ly - 1 - Ls) : ℕ) : ℂ) *
          (v : ℂ) / (Ly : ℂ))
  else 0

lemma dopplerFilter_def (Lx : ℕ) {Ly : ℕ} (Ls : ℕ) (hLs : Ls ≤ Ly)
    (y : Fin Ly → ℂ) (v : ℕ) (k : Fin (Lx + Ly - 1)) :
    dopplerFilter Lx Ls hLs y v k =
      if hk1 : (k : ℕ) < Ly - Ls then
        have hl : Ls + (k : ℕ) < Ly := by omega
        y ⟨Ls + (k : ℕ), hl⟩ *
          Complex.exp (2 * Real.pi * Complex.I * ((Ls + (k : ℕ) : ℕ) : ℂ) * (v : ℂ) / (Ly : ℂ))
      else if hk2 : Lx + Ly - 1 - Ls ≤ (k : ℕ) then
        have hl : (k : ℕ) - (Lx + Ly - 1 - Ls) < Ly := by omega
        y ⟨(k : ℕ) - (Lx + Ly - 1 - Ls), hl⟩ *
          Complex.exp
            (2 * Real.pi * Complex.I * (((k : ℕ) - (Lx + Ly - 1 - Ls) : ℕ) : ℂ) *
              (v : ℂ) / (Ly : ℂ))
      else 0 := by
  delta dopplerFilter; rfl

/-- Right-shift circulant matrix whose `(p, q)` entry is `v (q - p)`, so row `0` is `v` and
row `p` is the right cyclic shift of `v` by `p`. -/
def rightCirculant {N : ℕ} (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.circulant v)ᵀ

@[simp]
lemma rightCirculant_apply {N : ℕ} (v : Fin N → ℂ) (p q : Fin N) :
    rightCirculant v p q = v (q - p) := by
  delta rightCirculant; rfl

/-- Weighted circulant-block sequence matrix `X` of size `(M * Zy * Zx) × (Lx + Ly - 1)`. -/
noncomputable def weightedSeqMatrix {M Lx Ly Zx Zy : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (α : Fin Zx → ℝ) (β : Fin Zy → ℝ) (hZx : Zx ≤ Lx + Ly - 1) :
    Matrix (Fin M × Fin Zy × Fin Zx) (Fin (Lx + Ly - 1)) ℂ :=
  Matrix.of fun r k =>
    ((Real.sqrt (α r.2.2) * Real.sqrt (β r.2.1) : ℝ) : ℂ) *
      rightCirculant (dopplerSeq Ly Ls (x r.1) r.2.1)
        ⟨r.2.2, lt_of_lt_of_le r.2.2.2 hZx⟩ k

@[simp]
lemma weightedSeqMatrix_apply {M Lx Ly Zx Zy : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (α : Fin Zx → ℝ) (β : Fin Zy → ℝ) (hZx : Zx ≤ Lx + Ly - 1)
    (r : Fin M × Fin Zy × Fin Zx) (k : Fin (Lx + Ly - 1)) :
    weightedSeqMatrix Ls x α β hZx r k =
      ((Real.sqrt (α r.2.2) * Real.sqrt (β r.2.1) : ℝ) : ℂ) *
        rightCirculant (dopplerSeq Ly Ls (x r.1) r.2.1)
          ⟨r.2.2, lt_of_lt_of_le r.2.2.2 hZx⟩ k := by
  delta weightedSeqMatrix; rfl

/-- Weighted circulant-block mismatched filter matrix `Y` of size
`(M * Zy * Zx) × (Lx + Ly - 1)`. -/
noncomputable def weightedFilterMatrix {M Lx Ly Zx Zy : ℕ} (Ls : ℕ) (hLs : Ls ≤ Ly)
    (y : Fin M → Fin Ly → ℂ) (α : Fin Zx → ℝ) (β : Fin Zy → ℝ) (hZx : Zx ≤ Lx + Ly - 1) :
    Matrix (Fin M × Fin Zy × Fin Zx) (Fin (Lx + Ly - 1)) ℂ :=
  Matrix.of fun r k =>
    ((Real.sqrt (α r.2.2) * Real.sqrt (β r.2.1) : ℝ) : ℂ) *
      rightCirculant (dopplerFilter Lx Ls hLs (y r.1) r.2.1)
        ⟨r.2.2, lt_of_lt_of_le r.2.2.2 hZx⟩ k

@[simp]
lemma weightedFilterMatrix_apply {M Lx Ly Zx Zy : ℕ} (Ls : ℕ) (hLs : Ls ≤ Ly)
    (y : Fin M → Fin Ly → ℂ) (α : Fin Zx → ℝ) (β : Fin Zy → ℝ) (hZx : Zx ≤ Lx + Ly - 1)
    (r : Fin M × Fin Zy × Fin Zx) (k : Fin (Lx + Ly - 1)) :
    weightedFilterMatrix Ls hLs y α β hZx r k =
      ((Real.sqrt (α r.2.2) * Real.sqrt (β r.2.1) : ℝ) : ℂ) *
        rightCirculant (dopplerFilter Lx Ls hLs (y r.1) r.2.1)
          ⟨r.2.2, lt_of_lt_of_le r.2.2.2 hZx⟩ k := by
  delta weightedFilterMatrix; rfl

end Papers.arxiv_2609_01112
