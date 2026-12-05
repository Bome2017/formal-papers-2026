module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Valentini, Marco Chiani, "Practical
   Low-Weight Codes for Energy-Efficient Bus Encoding", arXiv:2606.14203 (v1),
   https://arxiv.org/abs/2606.14203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14203.OptimalAndDBI
public import Papers.arxiv_2606_14203.RandomSchemes
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shift & Inversion (SI) Scheme and Encoding Complexity Analysis

Formalization of the codebook-free Shift & Inversion (SI) bus-encoding scheme, its saturation
theorem when $k = 2^m$ and $b > m + 1$, its closed-form Random & Inversion approximation
$D_{\mathrm{SI}}(k, b)$, and the elementary-operation encoding complexity model (Table I).

## Main declarations

- `siCandidatePos`, `siCandidateNeg`, `siEncode`, `siDecode`, `siDecode_siEncode`: Shift & Inversion
  positive and complemented circular-shift candidates, minimum-distance encoder, codebook-free
  decoder, and exact round-trip invertibility.
- `circShift_mod_eq`, `si_distinct_shifts_saturate_pow_two`: periodicity of circular shifts mod $k$
  and exact saturation of the SI shift family once $b \ge 1 + m$ for $k = 2^m$.
- `dSIApprox`, `dSIApprox_of_le`, `dSIApprox_of_gt`, `dSIApprox_pow_two`: analytical approximation
  $D_{\mathrm{SI}}(k, b)$ reducing to $D_{\mathrm{RI}}(k, b)$ for $2^{b-1} \le k$ and saturating at
  $D_{\mathrm{RI}}(k, 1 + \lceil \log_2 k \rceil)$ otherwise.
- `OpCostModel`, `complexityDBI`, `complexityPI`, `complexityPR`, `complexityRI`, `complexitySI`,
  `complexityOpt`: encoding complexity formulas from Section III-E and Table I.

## Source correspondence

- Shift & Inversion scheme in `submittedICC2026Final.tex`, Section III-D (`subsec:ShiftInv`,
  `eq:DSI`).
- Encoding complexity analysis in `submittedICC2026Final.tex`, Section III-E and
  `StableFigures/tabComplexity.tex` (`tab:complexity`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14203

/-! ### Shift & Inversion (SI) Encoder, Decoder & Exact Invertibility -/

/-- Uninverted ($i$-th) circular-shift candidate $(k + b)$-bit codeword
$\mathrm{shift}(\mathbf{u}, i) \,\|\, \mathbf{a}^{(i)}$ in the Shift & Inversion scheme. -/
def siCandidatePos {k b : ℕ} (hb : 1 ≤ b) (u : Word k) (i : Fin (2 ^ (b - 1))) : Word (k + b) :=
  appendWord (circShift u i.1) (riIndexWord hb i false)

theorem siCandidatePos_def {k b : ℕ} (hb : 1 ≤ b) (u : Word k) (i : Fin (2 ^ (b - 1))) :
    siCandidatePos hb u i = appendWord (circShift u i.1) (riIndexWord hb i false) := by
  unfold siCandidatePos
  rfl

/-- Complemented ($(i + L / 2)$-th) circular-shift candidate $(k + b)$-bit codeword
$\overline{\mathrm{shift}(\mathbf{u}, i)} \,\|\, \mathbf{a}^{(i + L / 2)}$ in the Shift & Inversion
scheme. -/
def siCandidateNeg {k b : ℕ} (hb : 1 ≤ b) (u : Word k) (i : Fin (2 ^ (b - 1))) : Word (k + b) :=
  appendWord (bitNot (circShift u i.1)) (riIndexWord hb i true)

theorem siCandidateNeg_def {k b : ℕ} (hb : 1 ≤ b) (u : Word k) (i : Fin (2 ^ (b - 1))) :
    siCandidateNeg hb u i = appendWord (bitNot (circShift u i.1)) (riIndexWord hb i true) := by
  unfold siCandidateNeg
  rfl

/-- Candidate $(k + b)$-bit codeword indexed by $(i, \mathrm{inv}) \in \mathrm{Fin}(2^{b-1}) \times
\mathrm{Bool}$ in the Shift & Inversion scheme. -/
def siCandidate {k b : ℕ} (hb : 1 ≤ b) (u : Word k) (p : Fin (2 ^ (b - 1)) × Bool) :
    Word (k + b) :=
  if p.2 then siCandidateNeg hb u p.1 else siCandidatePos hb u p.1

/-- Choice $(i, \mathrm{inv})$ achieving minimum Hamming distance to `xPrev` in the Shift &
Inversion scheme. -/
noncomputable def siBestChoice {k b : ℕ} (hb : 1 ≤ b) (xPrev : Word (k + b)) (u : Word k) :
    Fin (2 ^ (b - 1)) × Bool :=
  Classical.choose (Finset.univ.exists_min_image
    (fun p : Fin (2 ^ (b - 1)) × Bool ↦ hammingDist (siCandidate hb u p) xPrev)
    ⟨(⟨0, Nat.two_pow_pos (b - 1)⟩, false), Finset.mem_univ _⟩)

private lemma siBestChoice_spec {k b : ℕ} (hb : 1 ≤ b) (xPrev : Word (k + b)) (u : Word k)
    (p : Fin (2 ^ (b - 1)) × Bool) :
    hammingDist (siCandidate hb u (siBestChoice hb xPrev u)) xPrev ≤
      hammingDist (siCandidate hb u p) xPrev :=
  (Classical.choose_spec (Finset.univ.exists_min_image
    (fun q : Fin (2 ^ (b - 1)) × Bool ↦ hammingDist (siCandidate hb u q) xPrev)
    ⟨(⟨0, Nat.two_pow_pos (b - 1)⟩, false), Finset.mem_univ _⟩)).2 p (Finset.mem_univ p)

/-- Shift & Inversion (SI) encoder selecting the shifted/inverted candidate minimizing Hamming
distance to `xPrev`. -/
noncomputable def siEncode {k b : ℕ} (hb : 1 ≤ b) (xPrev : Word (k + b)) (u : Word k) :
    Word (k + b) :=
  siCandidate hb u (siBestChoice hb xPrev u)

theorem siEncode_def {k b : ℕ} (hb : 1 ≤ b) (xPrev : Word (k + b)) (u : Word k) :
    siEncode hb xPrev u = siCandidate hb u (siBestChoice hb xPrev u) := by
  unfold siEncode
  rfl

theorem exists_siEncode_eq_candidate {k b : ℕ} (hb : 1 ≤ b) (xPrev : Word (k + b)) (u : Word k) :
    ∃ i : Fin (2 ^ (b - 1)),
      siEncode hb xPrev u = siCandidatePos hb u i ∨
        siEncode hb xPrev u = siCandidateNeg hb u i := by
  rcases hp : siBestChoice hb xPrev u with ⟨i, inv⟩
  refine ⟨i, ?_⟩
  have henc : siEncode hb xPrev u = siCandidate hb u (i, inv) := by
    unfold siEncode
    rw [hp]
  cases inv
  · exact Or.inl henc
  · exact Or.inr henc

theorem siEncode_le_candidatePos {k b : ℕ} (hb : 1 ≤ b) (xPrev : Word (k + b)) (u : Word k)
    (i : Fin (2 ^ (b - 1))) :
    hammingDist (siEncode hb xPrev u) xPrev ≤ hammingDist (siCandidatePos hb u i) xPrev :=
  siBestChoice_spec hb xPrev u (i, false)

theorem siEncode_le_candidateNeg {k b : ℕ} (hb : 1 ≤ b) (xPrev : Word (k + b)) (u : Word k)
    (i : Fin (2 ^ (b - 1))) :
    hammingDist (siEncode hb xPrev u) xPrev ≤ hammingDist (siCandidateNeg hb u i) xPrev :=
  siBestChoice_spec hb xPrev u (i, true)

/-- Codebook-free Shift & Inversion (SI) decoder extracting the shift amount and inversion flag from
the $b$-bit suffix and reversing both operations. -/
def siDecode {k b : ℕ} (hb : 1 ≤ b) (x : Word (k + b)) : Word k :=
  let i := wordToNat (riExtractIdx hb (splitRight x))
  let payload := if riExtractInv hb (splitRight x) then bitNot (splitLeft x) else splitLeft x
  circUnshift payload i.1

theorem siDecode_def {k b : ℕ} (hb : 1 ≤ b) (x : Word (k + b)) :
    siDecode hb x =
      let i := wordToNat (riExtractIdx hb (splitRight x))
      let payload := if riExtractInv hb (splitRight x) then bitNot (splitLeft x) else splitLeft x
      circUnshift payload i.1 := by
  unfold siDecode
  rfl

/-- Exact round-trip invertibility of the codebook-free Shift & Inversion encoder and decoder. -/
theorem siDecode_siEncode {k b : ℕ} (hb : 1 ≤ b) (xPrev : Word (k + b)) (u : Word k) :
    siDecode hb (siEncode hb xPrev u) = u := by
  rcases exists_siEncode_eq_candidate hb xPrev u with ⟨i, hi | hi⟩
  · rw [hi, siDecode_def, siCandidatePos_def]
    simp
  · rw [hi, siDecode_def, siCandidateNeg_def]
    simp

/-! ### Shift Periodicity, Redundancy Saturation & Analytical Approximation -/

/-- Circular shifting a $k$-bit word by $s$ positions depends only on $s \bmod k$. -/
theorem circShift_mod_eq {k : ℕ} (u : Word k) (s : ℕ) :
    circShift u (s % k) = circShift u s := by
  ext i
  simp [Nat.add_mod]

/-- Circular shifting a $k$-bit word by any multiple of $k$ leaves it unchanged. -/
theorem circShift_mul_self {k : ℕ} (u : Word k) (q : ℕ) :
    circShift u (q * k) = u := by
  ext i
  simp only [circShift_apply, Nat.add_mul_mod_self_right]
  congr 1
  ext
  exact Nat.mod_eq_of_lt i.2

/-- When $k = 2^m$ and $b \ge 1 + m$, the distinct circular shifts realized across
$i \in \{0, \dots, 2^{b-1} - 1\}$ equal the $2^m$ shifts realized across $\{0, \dots, 2^m - 1\}$
(explaining why SI saturates at redundancy $1 + \lceil \log_2 k \rceil$). -/
theorem si_distinct_shifts_saturate_pow_two (m b : ℕ) (hb : 1 + m ≤ b) (u : Word (2 ^ m)) :
    Finset.univ.image (fun i : Fin (2 ^ (b - 1)) ↦ circShift u i.1) =
      Finset.univ.image (fun r : Fin (2 ^ m) ↦ circShift u r.1) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hm_le : m ≤ b - 1 := by omega
  have hpow_le : 2 ^ m ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) hm_le
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩, ?_⟩
    exact circShift_mod_eq u i.1
  · rintro ⟨r, rfl⟩
    exact ⟨⟨r.1, lt_of_lt_of_le r.2 hpow_le⟩, rfl⟩

/-- Analytical approximation $D_{\mathrm{SI}}(k, b)$ of the Shift & Inversion scheme:
$D_{\mathrm{RI}}(k, b)$ when $2^{b-1} \le k$, and $D_{\mathrm{RI}}(k, 1 + \lceil \log_2 k \rceil)$
otherwise. -/
noncomputable def dSIApprox (k b : ℕ) : ℝ :=
  if 2 ^ (b - 1) ≤ k then dRI k b else dRI k (1 + Nat.clog 2 k)

theorem dSIApprox_def (k b : ℕ) :
    dSIApprox k b = if 2 ^ (b - 1) ≤ k then dRI k b else dRI k (1 + Nat.clog 2 k) := by
  unfold dSIApprox
  rfl

/-- In the non-redundant shift regime $2^{b-1} \le k$,
$D_{\mathrm{SI}}(k, b) = D_{\mathrm{RI}}(k, b)$. -/
theorem dSIApprox_of_le {k b : ℕ} (h : 2 ^ (b - 1) ≤ k) :
    dSIApprox k b = dRI k b := by
  rw [dSIApprox_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- Beyond the shift-periodicity threshold $k < 2^{b-1}$, $D_{\mathrm{SI}}(k, b)$ saturates at
$D_{\mathrm{RI}}(k, 1 + \lceil \log_2 k \rceil)$. -/
theorem dSIApprox_of_gt {k b : ℕ} (h : k < 2 ^ (b - 1)) :
    dSIApprox k b = dRI k (1 + Nat.clog 2 k) := by
  rw [dSIApprox_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_le.mpr h))]

/-- For power-of-two bus widths $k = 2^m$, the saturation redundancy $1 + \lceil \log_2 k \rceil$
equals $1 + m$, so $D_{\mathrm{SI}}(2^m, b) = D_{\mathrm{RI}}(2^m, \min(b, 1 + m))$ for $b \ge 1$.
-/
theorem dSIApprox_pow_two (m b : ℕ) (hb : 1 ≤ b) :
    dSIApprox (2 ^ m) b = dRI (2 ^ m) (min b (1 + m)) := by
  rw [dSIApprox_def, Nat.clog_pow 2 m (by decide)]
  by_cases hle : b - 1 ≤ m
  · have hpow : 2 ^ (b - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hle
    have hmin : min b (1 + m) = b := min_eq_left (by omega)
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hpow hn), hmin]
  · have hgt : m < b - 1 := by omega
    have hpow : ¬ (2 ^ (b - 1) ≤ 2 ^ m) := by
      intro hp
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
      omega
    have hmin : min b (1 + m) = 1 + m := min_eq_right (by omega)
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hpow), hmin]

/-! ### Encoding Complexity Analysis (Section III-E & Table I) -/

/-- Elementary hardware operation cost model parameterized by sequence bit-length $n$:
- `costWeight n`: $\mathcal{C}_{\mathrm{w}}(n)$, cost of $n$-bit XOR plus Hamming weight;
- `costComp n`: $\mathcal{C}_{\mathrm{c}}(n)$, cost of comparing two $n$-bit integer values;
- `costAdd n`: $\mathcal{C}_{\mathrm{a}}(n)$, cost of adding/subtracting two $n$-bit integers,
  satisfying $\mathcal{C}_{\mathrm{a}}(n) = \mathcal{C}_{\mathrm{c}}(n)$. -/
structure OpCostModel where
  /-- Cost $\mathcal{C}_{\mathrm{w}}(n)$ of $n$-bit XOR followed by Hamming weight calculation. -/
  costWeight : ℕ → ℝ
  /-- Cost $\mathcal{C}_{\mathrm{c}}(n)$ of $n$-bit integer comparison. -/
  costComp : ℕ → ℝ
  /-- Cost $\mathcal{C}_{\mathrm{a}}(n)$ of $n$-bit integer addition/subtraction. -/
  costAdd : ℕ → ℝ
  /-- Comparisons can be implemented via subtractions:
  $\mathcal{C}_{\mathrm{a}}(n) = \mathcal{C}_{\mathrm{c}}(n)$. -/
  costAdd_eq_costComp : ∀ n, costAdd n = costComp n

/-- Concrete linear per-bit energy cost model instantiating `OpCostModel`. -/
def linearOpCostModel (cw cc : ℝ) : OpCostModel where
  costWeight n := cw * (n : ℝ)
  costComp n := cc * (n : ℝ)
  costAdd n := cc * (n : ℝ)
  costAdd_eq_costComp _ := rfl

/-- Encoding complexity $\mathcal{C}_{\mathrm{DBI}}(n) =
2 [\mathcal{C}_{\mathrm{w}}(n) + \mathcal{C}_{\mathrm{c}}(\lceil \log_2 n \rceil)]$ of Data Bus
Inversion ($n = k + 1$). -/
def complexityDBI (M : OpCostModel) (n : ℕ) : ℝ :=
  2 * (M.costWeight n + M.costComp (Nat.clog 2 n))

theorem complexityDBI_def (M : OpCostModel) (n : ℕ) :
    complexityDBI M n = 2 * (M.costWeight n + M.costComp (Nat.clog 2 n)) := by
  unfold complexityDBI
  rfl

/-- Encoding complexity $\mathcal{C}_{\mathrm{PI}}(k, b) =
2 b [\mathcal{C}_{\mathrm{w}}(k / b) + \mathcal{C}_{\mathrm{c}}(\lceil \log_2 (k / b) \rceil)]$ of
Partitioned Inversion when $b \mid k$. -/
def complexityPI (M : OpCostModel) (k b : ℕ) : ℝ :=
  2 * (b : ℝ) * (M.costWeight (k / b) + M.costComp (Nat.clog 2 (k / b)))

theorem complexityPI_def (M : OpCostModel) (k b : ℕ) :
    complexityPI M k b =
      2 * (b : ℝ) * (M.costWeight (k / b) + M.costComp (Nat.clog 2 (k / b))) := by
  unfold complexityPI
  rfl

/-- Encoding complexity $\mathcal{C}_{\mathrm{PR}}(n, b) =
2^b [\mathcal{C}_{\mathrm{w}}(n) + \mathcal{C}_{\mathrm{c}}(\lceil \log_2 n \rceil)]$ of the Pure
Random scheme ($n = k + b$). -/
def complexityPR (M : OpCostModel) (n b : ℕ) : ℝ :=
  ((2 ^ b : ℕ) : ℝ) * (M.costWeight n + M.costComp (Nat.clog 2 n))

theorem complexityPR_def (M : OpCostModel) (n b : ℕ) :
    complexityPR M n b = ((2 ^ b : ℕ) : ℝ) * (M.costWeight n + M.costComp (Nat.clog 2 n)) := by
  unfold complexityPR
  rfl

/-- Encoding complexity $\mathcal{C}_{\mathrm{RI}}(n, b) =
2^b [\mathcal{C}_{\mathrm{w}}(n) + \mathcal{C}_{\mathrm{c}}(\lceil \log_2 n \rceil)]$ of the Random
& Inversion scheme ($n = k + b$). -/
def complexityRI (M : OpCostModel) (n b : ℕ) : ℝ :=
  ((2 ^ b : ℕ) : ℝ) * (M.costWeight n + M.costComp (Nat.clog 2 n))

theorem complexityRI_def (M : OpCostModel) (n b : ℕ) :
    complexityRI M n b = ((2 ^ b : ℕ) : ℝ) * (M.costWeight n + M.costComp (Nat.clog 2 n)) := by
  unfold complexityRI
  rfl

/-- Encoding complexity $\mathcal{C}_{\mathrm{SI}}(k, n, b) =
\min\{k, 2^b\} [\mathcal{C}_{\mathrm{w}}(n) + \mathcal{C}_{\mathrm{c}}(\lceil \log_2 n \rceil)]$ of
the Shift & Inversion scheme ($n = k + b$). -/
def complexitySI (M : OpCostModel) (k n b : ℕ) : ℝ :=
  ((min k (2 ^ b) : ℕ) : ℝ) * (M.costWeight n + M.costComp (Nat.clog 2 n))

theorem complexitySI_def (M : OpCostModel) (k n b : ℕ) :
    complexitySI M k n b =
      ((min k (2 ^ b) : ℕ) : ℝ) * (M.costWeight n + M.costComp (Nat.clog 2 n)) := by
  unfold complexitySI
  rfl

/-- Average encoding complexity
$[(n + 2) D_{\mathrm{opt}}(k, b) + d_{\max}(k, b) + 1] \mathcal{C}_{\mathrm{c}}(n)$ of the general
optimal scheme ($n = k + b$). -/
noncomputable def complexityOpt (M : OpCostModel) (k b : ℕ) : ℝ :=
  (((k + b + 2 : ℕ) : ℝ) * dOpt k b + (dMax k b : ℝ) + 1) * M.costComp (k + b)

theorem complexityOpt_def (M : OpCostModel) (k b : ℕ) :
    complexityOpt M k b =
      (((k + b + 2 : ℕ) : ℝ) * dOpt k b + (dMax k b : ℝ) + 1) * M.costComp (k + b) := by
  unfold complexityOpt
  rfl

/-- Every strictly sub-maximal weight $w < n$ fits in $\lceil \log_2 n \rceil$ bits, and every
weight $w \le n$ fits in $\lceil \log_2 (n + 1) \rceil$ bits. -/
theorem weight_lt_two_pow_clog {n w : ℕ} (hw : w < n) :
    w < 2 ^ Nat.clog 2 n :=
  lt_of_lt_of_le hw (Nat.le_pow_clog (by decide : 1 < 2) n)

/-- Pure Random and Random & Inversion have identical encoding complexity. -/
theorem complexityRI_eq_complexityPR (M : OpCostModel) (n b : ℕ) :
    complexityRI M n b = complexityPR M n b := by
  rw [complexityRI_def, complexityPR_def]

/-- At $b = 1$, `complexityPR` equals `complexityDBI`. -/
theorem complexityPR_one_eq_complexityDBI (M : OpCostModel) (n : ℕ) :
    complexityPR M n 1 = complexityDBI M n := by
  simp [complexityPR_def, complexityDBI_def]

/-- Shift & Inversion encoding complexity never exceeds Pure Random / Random & Inversion encoding
complexity when elementary operation costs are non-negative. -/
theorem complexitySI_le_complexityPR (M : OpCostModel) (k n b : ℕ)
    (hw : 0 ≤ M.costWeight n) (hc : 0 ≤ M.costComp (Nat.clog 2 n)) :
    complexitySI M k n b ≤ complexityPR M n b := by
  rw [complexitySI_def, complexityPR_def]
  have hmin : ((min k (2 ^ b) : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
    exact_mod_cast min_le_right k (2 ^ b)
  exact mul_le_mul_of_nonneg_right hmin (add_nonneg hw hc)

/-- Equivalence between the prose expression $(n + 2) D_{\mathrm{opt}} \mathcal{C}_{\mathrm{c}}(n) +
(d_{\max} + 1) \mathcal{C}_{\mathrm{c}}(n)$ and the factored Table I expression
$[(n + 2) D_{\mathrm{opt}} + d_{\max} + 1] \mathcal{C}_{\mathrm{c}}(n)$. -/
theorem complexityOpt_eq_prose_sum (M : OpCostModel) (k b : ℕ) :
    complexityOpt M k b =
      ((k + b + 2 : ℕ) : ℝ) * dOpt k b * M.costComp (k + b) +
        ((dMax k b : ℝ) + 1) * M.costComp (k + b) := by
  rw [complexityOpt_def]
  ring

end Papers.arxiv_2606_14203
