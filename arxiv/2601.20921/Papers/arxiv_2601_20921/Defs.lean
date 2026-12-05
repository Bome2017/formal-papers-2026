module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Stochastic
   Indexing Primitives for Non-Deterministic Molecular Archives", arXiv:2601.20921,
   https://arxiv.org/abs/2601.20921. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Algebra.DFT
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Holographic Bloom Filter (HBF)

Formalizes the core definitions, discrete Fourier transform (DFT) identities, construction and
decoding algorithms, and the i.i.d. Rademacher random sign model from
Faruk Alpay and Levent Sarioglu, *"Stochastic Indexing Primitives for Non-Deterministic Molecular
Archives"* (`arXiv:2601.20921`).

## Main definitions

- `circConv`, `circCorr`, `circCorrRev`: circular convolution (`main.tex:156-160`, directly
  reusing `Cslib.cyclicConv` from `CslibFrontier.Foundations.Algebra.DFT`), literal circular
  correlation `(a ⊛ b)[t] = ∑ j, a[j] b[t + j]` (`main.tex:161-165`), and Plate's
  reversed-argument circular correlation `∑ j, a[t + j] b[j]`.
- `dftRoot`, `dftReal`, `idftComplex`: length-`d` complex DFT built directly on `Cslib.dft`
  with primitive root `ω_d = exp (-2πi / d)` (`main.tex:167-171`).
- `vecInner`, `hammingDist`: real Euclidean inner product and Hamming distance on `Fin d → ℝ`.
- `hbfInsert`, `hbfBuild`, `hbfBuildFFT`, `unnormalizedMemory`, `normalizedMemory`: HBF insertion
  and batch/superposition memory constructions (`main.tex:245-273`, `main.tex:326-336`).
- `queryCorr`, `queryCorrFFT`, `score`, `scoreRev`, `hbfDecodeScores`, `hbfDecode`: HBF query
  correlation, candidate score, and top-`K` margin decoder (`main.tex:285-303`, `main.tex:331-336`).
- `IsRademacher`, `IsRademacherVec`, `IsRandomSignModel`, `rademacherTableMeasure`: the i.i.d.
  Rademacher random sign model (`main.tex:173-175`) on `TauCeti.Probability.rademacherMeasure`
  and its canonical finite product-measure realization.

## Main results

- `dft_circConv`, `dft_circCorr`, `circConv_eq_invDFT`, `circCorr_eq_invDFT`: DFT convolution and
  correlation theorems (`main.tex:167-171`) proved via `Cslib.dft_cyclicConv` and
  `Cslib.dft_dft_neg`.
- `hbfBuildFFT_eq_hbfBuild`, `hbfBuild_one_eq_foldl_insert`, `queryCorrFFT_eq_queryCorr`:
  equivalence between the FFT-based and direct-sum HBF algorithms (`main.tex:245-303`).
- `vecInner_eq_sub_two_mul_hammingDist`: `⟨k_x, k_{x_q}⟩ = d - 2 H` for `±1`-valued vectors
  (`main.tex:447`).
- `hbfDecodeScores_eq_some_iff_of_pos`, `hbfDecodeScores_isSome_zero_iff`,
  `hbfDecodeScores_ne_some_of_lt`: exact decision-rule characterizations of the margin decoder.
- `isRandomSignModel_canonical`: joint inhabitation of `IsRandomSignModel` on
  `rademacherTableMeasure`.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2601_20921

/-! ### Definition 1 & Remark 1: Circular Convolution, Correlation, and DFT (`main.tex:156-171`) -/

section Algebra

variable {d : ℕ}

/-- Circular convolution `(a * b)[t] := ∑ j : Fin d, a j * b (t - j)` (`main.tex:156-160`),
reusing `Cslib.cyclicConv` from `CslibFrontier.Foundations.Algebra.DFT`. -/
abbrev circConv (a b : Fin d → ℝ) : Fin d → ℝ :=
  Cslib.cyclicConv a b

/-- Circular correlation `(a ⊛ b)[t] := ∑ j : Fin d, a j * b (t + j)` (`main.tex:161-165`). -/
def circCorr (a b : Fin d → ℝ) (t : Fin d) : ℝ :=
  ∑ j : Fin d, a j * b (t + j)

/-- Plate's reversed-argument circular correlation `∑ j : Fin d, a (t + j) * b j`, equal to
`circCorr b a`, used for comparative analysis of the correlation argument order. -/
def circCorrRev (a b : Fin d → ℝ) (t : Fin d) : ℝ :=
  ∑ j : Fin d, a (t + j) * b j

/-- Standard inner product `⟨a, b⟩ := ∑ j : Fin d, a j * b j` on `Fin d → ℝ`. -/
def vecInner (a b : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, a j * b j

/-- Hamming distance between two vectors in `Fin d → ℝ`: number of differing coordinates. -/
noncomputable def hammingDist (a b : Fin d → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin d ↦ a j ≠ b j).card

theorem circConv_apply (a b : Fin d → ℝ) (t : Fin d) :
    circConv a b t = ∑ j : Fin d, a j * b (t - j) := by
  rfl

theorem circCorr_apply (a b : Fin d → ℝ) (t : Fin d) :
    circCorr a b t = ∑ j : Fin d, a j * b (t + j) := by
  rfl

theorem circCorrRev_apply (a b : Fin d → ℝ) (t : Fin d) :
    circCorrRev a b t = ∑ j : Fin d, a (t + j) * b j := by
  rfl

theorem vecInner_apply (a b : Fin d → ℝ) :
    vecInner a b = ∑ j : Fin d, a j * b j := by
  rfl

@[fun_prop]
theorem measurable_vecInner :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ vecInner p.1 p.2) := by
  unfold vecInner
  fun_prop

theorem circCorrRev_eq_circCorr_swap (a b : Fin d → ℝ) :
    circCorrRev a b = circCorr b a := by
  ext t
  simp only [circCorrRev, circCorr, mul_comm]

theorem circConv_comm [NeZero d] (a b : Fin d → ℝ) : circConv a b = circConv b a := by
  ext t
  simp only [circConv, Cslib.cyclicConv]
  refine Fintype.sum_equiv (Equiv.subLeft t) _ _ fun j ↦ ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

theorem circConv_add_left (a₁ a₂ b : Fin d → ℝ) :
    circConv (a₁ + a₂) b = circConv a₁ b + circConv a₂ b := by
  ext t
  simp only [circConv, Cslib.cyclicConv, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem circConv_add_right [NeZero d] (a b₁ b₂ : Fin d → ℝ) :
    circConv a (b₁ + b₂) = circConv a b₁ + circConv a b₂ := by
  rw [circConv_comm, circConv_add_left, circConv_comm b₁ a, circConv_comm b₂ a]

theorem circConv_smul_left (c : ℝ) (a b : Fin d → ℝ) :
    circConv (c • a) b = c • circConv a b := by
  ext t
  simp only [circConv, Cslib.cyclicConv, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem circCorr_zero_left (b : Fin d → ℝ) : circCorr (0 : Fin d → ℝ) b = 0 := by
  ext t
  simp [circCorr]

theorem circCorr_add_left (a₁ a₂ b : Fin d → ℝ) :
    circCorr (a₁ + a₂) b = circCorr a₁ b + circCorr a₂ b := by
  ext t
  simp only [circCorr, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem circCorr_smul_left (c : ℝ) (a b : Fin d → ℝ) :
    circCorr (c • a) b = c • circCorr a b := by
  ext t
  simp only [circCorr, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem circCorr_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) (b : Fin d → ℝ) :
    circCorr (∑ i ∈ s, f i) b = ∑ i ∈ s, circCorr (f i) b := by
  ext t
  simp only [circCorr, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem circCorrRev_add_left (a₁ a₂ b : Fin d → ℝ) :
    circCorrRev (a₁ + a₂) b = circCorrRev a₁ b + circCorrRev a₂ b := by
  ext t
  simp only [circCorrRev, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem circCorrRev_smul_left (c : ℝ) (a b : Fin d → ℝ) :
    circCorrRev (c • a) b = c • circCorrRev a b := by
  ext t
  simp only [circCorrRev, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem circCorrRev_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) (b : Fin d → ℝ) :
    circCorrRev (∑ i ∈ s, f i) b = ∑ i ∈ s, circCorrRev (f i) b := by
  ext t
  simp only [circCorrRev, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem vecInner_comm (a b : Fin d → ℝ) : vecInner a b = vecInner b a := by
  simp only [vecInner, mul_comm]

theorem vecInner_add_left (a₁ a₂ b : Fin d → ℝ) :
    vecInner (a₁ + a₂) b = vecInner a₁ b + vecInner a₂ b := by
  simp only [vecInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem vecInner_sub_right (a b₁ b₂ : Fin d → ℝ) :
    vecInner a (b₁ - b₂) = vecInner a b₁ - vecInner a b₂ := by
  simp only [vecInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem vecInner_smul_left (c : ℝ) (a b : Fin d → ℝ) :
    vecInner (c • a) b = c * vecInner a b := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem vecInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) (b : Fin d → ℝ) :
    vecInner (∑ i ∈ s, f i) b = ∑ i ∈ s, vecInner (f i) b := by
  simp only [vecInner, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- For `±1`-valued vectors `a, b : Fin d → ℝ`, `⟨a, b⟩ = d - 2 * H` where `H` is the Hamming
distance between `a` and `b` (`main.tex:447`). -/
theorem vecInner_eq_sub_two_mul_hammingDist {a b : Fin d → ℝ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1) :
    vecInner a b = (d : ℝ) - 2 * (hammingDist a b : ℝ) := by
  classical
  have hterm : ∀ j : Fin d, a j * b j = 1 - 2 * if a j ≠ b j then (1 : ℝ) else 0 := by
    intro j
    rcases ha j with ha1 | ha1 <;> rcases hb j with hb1 | hb1 <;>
      simp [ha1, hb1] <;> norm_num
  simp only [vecInner, hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, hammingDist]

/-- Associativity identity `(a * b) ⊛_rev c = (a ⊛_rev c) * b` for Plate's reversed-argument
circular correlation `circCorrRev` (compare `main.tex:410`, where the unreversed `circCorr` fails
this identity in general for `d ≥ 3`). -/
theorem circCorrRev_circConv_eq_circConv_circCorrRev [NeZero d] (a b c : Fin d → ℝ) :
    circCorrRev (circConv a b) c = circConv (circCorrRev a c) b := by
  ext t
  simp only [circCorrRev, circConv, Cslib.cyclicConv, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.addRight j) _ _ fun u ↦ ?_
  simp only [Equiv.coe_addRight]
  have hsub : t + j - (u + j) = t - u := by abel
  rw [hsub]
  ring

/-- Counterexample showing that under Definition 1's literal `circCorr`, the associative identity
`(a * b) ⊛ c = (a ⊛ c) * b` stated at `main.tex:410` fails for `d = 3`. -/
theorem not_circCorr_circConv_eq_circConv_circCorr :
    ∃ a b c : Fin 3 → ℝ,
      circCorr (circConv a b) c ≠ circConv (circCorr a c) b := by
  let a : Fin 3 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let b : Fin 3 → ℝ := fun j ↦ if j = 1 then 1 else 0
  refine ⟨a, b, a, ?_⟩
  intro h
  have h1 := congr_fun h 1
  simp only [circCorr, circConv, Cslib.cyclicConv, a, b] at h1
  norm_num [Fin.sum_univ_three] at h1

/-- Standard complex `d`-th DFT root `ω_d = exp (-2πi / d)`. -/
noncomputable def dftRoot (d : ℕ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I / (d : ℂ)))

private lemma star_dftRoot : star (dftRoot d) = (dftRoot d)⁻¹ := by
  rw [dftRoot, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

section DFT

variable [NeZero d]

private lemma dftRoot_pow_d : dftRoot d ^ d = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [dftRoot, ← Complex.exp_nat_mul]
  have harg : (d : ℂ) * -(2 * Real.pi * Complex.I / (d : ℂ)) = -(2 * Real.pi * Complex.I) := by
    field_simp [hd]
  rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

private lemma isPrincipalRoot_dftRoot : IsPrincipalRoot (dftRoot d) d where
  pow_eq_one := dftRoot_pow_d
  geom_sum_eq_zero l hl hld := by
    have hne : dftRoot d ^ l ≠ 1 := by
      intro h1
      rw [dftRoot, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hmul : (l : ℂ) * -(2 * Real.pi * Complex.I / (d : ℂ)) =
          (-(l : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I) := by ring
      rw [hmul] at hm
      have hdiv : -(l : ℂ) / (d : ℂ) = (m : ℂ) := mul_right_cancel₀ hpi hm
      have hcz : -(l : ℂ) = (m : ℂ) * (d : ℂ) := by
        calc
          -(l : ℂ) = (-(l : ℂ) / (d : ℂ)) * (d : ℂ) := by field_simp [hd]
          _ = (m : ℂ) * (d : ℂ) := by rw [hdiv]
      have hz : -(l : ℤ) = m * (d : ℤ) := by
        exact_mod_cast hcz
      have hdm : (d : ℤ) ∣ (l : ℤ) := ⟨-m, by linarith⟩
      have hdnat : d ∣ l := Int.ofNat_dvd.mp hdm
      exact absurd (Nat.le_of_dvd hl hdnat) (not_le_of_gt hld)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm l d, pow_mul, dftRoot_pow_d, one_pow, sub_self,
      zero_div]

/-- Discrete Fourier transform of a real vector `a : Fin d → ℝ`, reusing `Cslib.dft` at
`ω_d = exp (-2πi / d)` (`main.tex:167-171`). -/
noncomputable def dftReal (a : Fin d → ℝ) : Fin d → ℂ :=
  Cslib.dft (dftRoot d) (fun j ↦ (a j : ℂ))

/-- Inverse discrete Fourier transform of a complex vector `y : Fin d → ℂ` via `Cslib.dft`. -/
noncomputable def idftComplex (y : Fin d → ℂ) (t : Fin d) : ℂ :=
  (d : ℂ)⁻¹ * Cslib.dft (dftRoot d) y (-t)

/-- DFT inversion on complex vectors (`Cslib.dft_dft_neg`). -/
theorem idftComplex_dftReal (a : Fin d → ℝ) (t : Fin d) :
    idftComplex (dftReal a) t = (a t : ℂ) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [idftComplex, dftReal, Cslib.dft_dft_neg isPrincipalRoot_dftRoot, inv_mul_cancel_left₀ hd]

/-- DFT convolution theorem (`main.tex:167-171`): `𝓕(a * b) = 𝓕(a) ⊙ 𝓕(b)`, proved directly
from `Cslib.dft_cyclicConv`. -/
theorem dft_circConv (a b : Fin d → ℝ) (k : Fin d) :
    dftReal (circConv a b) k = dftReal a k * dftReal b k := by
  have hcast : (fun j : Fin d ↦ ((circConv a b j : ℝ) : ℂ)) =
      Cslib.cyclicConv (fun j ↦ (a j : ℂ)) (fun j ↦ (b j : ℂ)) := by
    ext j
    simp [circConv, Cslib.cyclicConv]
  rw [dftReal, hcast]
  exact Cslib.dft_cyclicConv dftRoot_pow_d _ _ k

private lemma dftRoot_pow_fin_add (t j k : Fin d) :
    dftRoot d ^ (((t + j : Fin d) : ℕ) * k) =
      dftRoot d ^ ((t : ℕ) * k) * dftRoot d ^ ((j : ℕ) * k) := by
  rw [Fin.val_add, pow_eq_pow_mod _ dftRoot_pow_d, Nat.mod_mul_mod,
    ← pow_eq_pow_mod _ dftRoot_pow_d, add_mul, pow_add]

/-- DFT correlation theorem (`main.tex:167-171`): `𝓕(a ⊛ b) = conj(𝓕(a)) ⊙ 𝓕(b)`. -/
theorem dft_circCorr (a b : Fin d → ℝ) (k : Fin d) :
    dftReal (circCorr a b) k = star (dftReal a k) * dftReal b k := by
  have hne : dftRoot d ≠ 0 := Complex.exp_ne_zero _
  simp only [dftReal, Cslib.dft, circCorr, Complex.ofReal_sum, Complex.ofReal_mul,
    map_sum, map_mul, map_pow, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.addRight j) _ _ fun t ↦ ?_
  simp only [Equiv.coe_addRight]
  have hpow : dftRoot d ^ ((t : ℕ) * k) =
      (star (dftRoot d)) ^ ((j : ℕ) * k) * dftRoot d ^ (((t + j : Fin d) : ℕ) * k) := by
    rw [dftRoot_pow_fin_add, star_dftRoot, inv_pow, mul_left_comm,
      inv_mul_cancel₀ (pow_ne_zero _ hne), mul_one]
  rw [RCLike.star_def] at hpow
  rw [hpow]
  ring

/-- Inverse-DFT realization of circular convolution (`main.tex:254`). -/
theorem circConv_eq_invDFT (a b : Fin d → ℝ) (t : Fin d) :
    (circConv a b t : ℂ) =
      idftComplex (fun k ↦ dftReal a k * dftReal b k) t := by
  have hfun : (fun k ↦ dftReal a k * dftReal b k) = dftReal (circConv a b) :=
    funext fun k ↦ (dft_circConv a b k).symm
  rw [hfun, idftComplex_dftReal]

/-- Inverse-DFT realization of circular correlation (`main.tex:291`). -/
theorem circCorr_eq_invDFT (a b : Fin d → ℝ) (t : Fin d) :
    (circCorr a b t : ℂ) =
      idftComplex (fun k ↦ star (dftReal a k) * dftReal b k) t := by
  have hfun : (fun k ↦ star (dftReal a k) * dftReal b k) = dftReal (circCorr a b) :=
    funext fun k ↦ (dft_circCorr a b k).symm
  rw [hfun, idftComplex_dftReal]

end DFT

end Algebra

/-! ### Algorithms 1–3 & Normalized HBF Memory (`main.tex:245-303`, `main.tex:326-336`) -/

section Algorithms

variable {d : ℕ}

/-- Algorithm 2 (`HBF_Insert`, `main.tex:265-272`): superpose binding `k * v` into memory `M`. -/
def hbfInsert (M k v : Fin d → ℝ) : Fin d → ℝ :=
  M + circConv k v

/-- Algorithm 1 (`HBF_Build`, `main.tex:245-258`): batch memory construction with gain `ρ`. -/
def hbfBuild {X Y : Type*} (entries : List (X × Y))
    (keyVec : X → Fin d → ℝ) (valVec : Y → Fin d → ℝ) (ρ : ℝ) : Fin d → ℝ :=
  entries.foldl (fun M p ↦ M + ρ • circConv (keyVec p.1) (valVec p.2)) 0

/-- FFT-based implementation of Algorithm 1 (`HBF_Build`, `main.tex:254-255`). -/
noncomputable def hbfBuildFFT {X Y : Type*} (entries : List (X × Y))
    (keyVec : X → Fin d → ℝ) (valVec : Y → Fin d → ℝ) (ρ : ℝ) : Fin d → ℝ :=
  entries.foldl
    (fun M p ↦ M + ρ • fun t ↦
      (idftComplex (fun k ↦ dftReal (keyVec p.1) k * dftReal (valVec p.2) k) t).re)
    0

/-- Algorithm 1 with `ρ = 1` agrees with iterated Algorithm 2 (`HBF_Insert`). -/
theorem hbfBuild_one_eq_foldl_insert {X Y : Type*} (entries : List (X × Y))
    (keyVec : X → Fin d → ℝ) (valVec : Y → Fin d → ℝ) :
    hbfBuild entries keyVec valVec 1 =
      entries.foldl (fun M p ↦ hbfInsert M (keyVec p.1) (valVec p.2)) 0 := by
  simp only [hbfBuild, hbfInsert, one_smul]

/-- The FFT-based Algorithm 1 (`HBF_Build`) equals the direct circular-convolution builder. -/
theorem hbfBuildFFT_eq_hbfBuild [NeZero d] {X Y : Type*} (entries : List (X × Y))
    (keyVec : X → Fin d → ℝ) (valVec : Y → Fin d → ℝ) (ρ : ℝ) :
    hbfBuildFFT entries keyVec valVec ρ = hbfBuild entries keyVec valVec ρ := by
  simp only [hbfBuildFFT, hbfBuild]
  congr 1
  funext M p
  congr 2
  funext t
  rw [← circConv_eq_invDFT, Complex.ofReal_re]

/-- Unnormalized HBF memory `M = ∑ i, k_{x_i} * v_{y_i}` (`main.tex:203`, `main.tex:410`). -/
def unnormalizedMemory {n : ℕ} (k : Fin n → Fin d → ℝ) (v : Fin n → Fin d → ℝ) :
    Fin d → ℝ :=
  ∑ i : Fin n, circConv (k i) (v i)

/-- Normalized HBF memory `M = (ρ / √n) ∑ i, k_{x_i} * v_{y_i}` (`main.tex:328`). -/
noncomputable def normalizedMemory {n : ℕ} (ρ : ℝ)
    (k : Fin n → Fin d → ℝ) (v : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  (ρ / Real.sqrt n) • unnormalizedMemory k v

/-- Query correlation vector `z(x_q) := M ⊛ k_{x_q}` (`main.tex:332`). -/
def queryCorr (M kq : Fin d → ℝ) : Fin d → ℝ :=
  circCorr M kq

theorem queryCorr_apply (M kq : Fin d → ℝ) (t : Fin d) :
    queryCorr M kq t = circCorr M kq t := by
  rfl

/-- FFT-based query correlation (`main.tex:291`). -/
noncomputable def queryCorrFFT (M kq : Fin d → ℝ) (t : Fin d) : ℝ :=
  (idftComplex (fun k ↦ star (dftReal M k) * dftReal kq k) t).re

/-- The FFT-based query correlation equals `queryCorr M kq`. -/
theorem queryCorrFFT_eq_queryCorr [NeZero d] (M kq : Fin d → ℝ) :
    queryCorrFFT M kq = queryCorr M kq := by
  funext t
  simp only [queryCorrFFT, queryCorr, ← circCorr_eq_invDFT, Complex.ofReal_re]

/-- Decoder score `S_y(x_q) := ⟨M ⊛ k_{x_q}, v_y⟩` (`main.tex:335`). -/
def score (M kq vy : Fin d → ℝ) : ℝ :=
  vecInner (queryCorr M kq) vy

theorem score_apply (M kq vy : Fin d → ℝ) :
    score M kq vy = vecInner (circCorr M kq) vy := by
  rfl

/-- Decoder score using Plate's reversed correlation `⟨M ⊛_rev k_{x_q}, v_y⟩`. -/
def scoreRev (M kq vy : Fin d → ℝ) : ℝ :=
  vecInner (circCorrRev M kq) vy

theorem scoreRev_apply (M kq vy : Fin d → ℝ) :
    scoreRev M kq vy = vecInner (circCorrRev M kq) vy := by
  rfl

theorem score_unnormalizedMemory {n : ℕ} (k v : Fin n → Fin d → ℝ) (kq vy : Fin d → ℝ) :
    score (unnormalizedMemory k v) kq vy =
      ∑ i : Fin n, score (circConv (k i) (v i)) kq vy := by
  simp only [score, queryCorr, unnormalizedMemory, circCorr_sum_left, vecInner_sum_left]

theorem score_normalizedMemory {n : ℕ} (ρ : ℝ) (k v : Fin n → Fin d → ℝ) (kq vy : Fin d → ℝ) :
    score (normalizedMemory ρ k v) kq vy =
      (ρ / Real.sqrt n) * score (unnormalizedMemory k v) kq vy := by
  simp only [score, queryCorr, normalizedMemory, circCorr_smul_left, vecInner_smul_left]

theorem scoreRev_unnormalizedMemory {n : ℕ} (k v : Fin n → Fin d → ℝ) (kq vy : Fin d → ℝ) :
    scoreRev (unnormalizedMemory k v) kq vy =
      ∑ i : Fin n, scoreRev (circConv (k i) (v i)) kq vy := by
  simp only [scoreRev, unnormalizedMemory, circCorrRev_sum_left, vecInner_sum_left]

theorem scoreRev_normalizedMemory {n : ℕ} (ρ : ℝ) (k v : Fin n → Fin d → ℝ)
    (kq vy : Fin d → ℝ) :
    scoreRev (normalizedMemory ρ k v) kq vy =
      (ρ / Real.sqrt n) * scoreRev (unnormalizedMemory k v) kq vy := by
  simp only [scoreRev, normalizedMemory, circCorrRev_smul_left, vecInner_smul_left]

/-- For a single stored item (`n = 1`) and unit scaling (`ρ = 1`), normalized and unnormalized
HBF memories coincide. -/
theorem normalizedMemory_one_eq_unnormalizedMemory (k v : Fin 1 → Fin d → ℝ) :
    normalizedMemory 1 k v = unnormalizedMemory k v := by
  simp [normalizedMemory]

/-- Top-`K` margin decoder (`HBF_Decode`, `main.tex:285-303`) operating on candidate scores `s`.
Selects a top-scoring candidate `w₁` with score `s₁` and, when `|Y| ≥ 2`, runner-up score `s₂`,
returning `some w₁` if `s₁ ≥ τ` and `s₁ - s₂ ≥ Δ`, and `none` (`⊥`) otherwise. -/
noncomputable def hbfDecodeScores {Y : Type*} [Fintype Y]
    (s : Y → ℝ) (τ Δ : ℝ) : Option Y := by
  classical
  by_cases hne : (Finset.univ : Finset Y).Nonempty
  · let w₁ : Y := (Finset.exists_max_image Finset.univ s hne).choose
    by_cases h2 : (Finset.univ.erase w₁).Nonempty
    · let s₂ : ℝ := (Finset.univ.erase w₁).sup' h2 s
      exact if τ ≤ s w₁ ∧ Δ ≤ s w₁ - s₂ then some w₁ else none
    · exact if τ ≤ s w₁ then some w₁ else none
  · exact none

/-- End-to-end HBF decoder (`HBF_Decode`, `main.tex:285-303`) for memory `M`, query key vector
`kq`, value codebook `valVec`, absolute threshold `τ`, and margin `Δ`. -/
noncomputable def hbfDecode {Y : Type*} [Fintype Y]
    (M kq : Fin d → ℝ) (valVec : Y → Fin d → ℝ) (τ Δ : ℝ) : Option Y :=
  hbfDecodeScores (fun w ↦ score M kq (valVec w)) τ Δ

/-- If `hbfDecodeScores s τ Δ = some y`, then `τ ≤ s y` and `Δ ≤ s y - s w` for every `w ≠ y`. -/
theorem hbfDecodeScores_eq_some_imp {Y : Type*} [Fintype Y]
    {s : Y → ℝ} {τ Δ : ℝ} {y : Y} (h : hbfDecodeScores s τ Δ = some y) :
    τ ≤ s y ∧ ∀ w : Y, w ≠ y → Δ ≤ s y - s w := by
  classical
  simp only [hbfDecodeScores] at h
  split_ifs at h with hne h2 hcond hcond1
  · have hy : (Finset.exists_max_image Finset.univ s hne).choose = y := Option.some.inj h
    subst hy
    refine ⟨hcond.1, fun w hw ↦ ?_⟩
    have hw_mem : w ∈ Finset.univ.erase
        (Finset.exists_max_image Finset.univ s hne).choose :=
      Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
    have hle : s w ≤ (Finset.univ.erase _).sup' h2 s := Finset.le_sup' s hw_mem
    linarith [hcond.2]
  · have hy : (Finset.exists_max_image Finset.univ s hne).choose = y := Option.some.inj h
    subst hy
    refine ⟨hcond1, fun w hw ↦ ?_⟩
    exfalso
    exact h2 ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩

/-- If `y` strictly dominates every competitor by margin `Δ > 0` and clears threshold `τ`, then
`hbfDecodeScores s τ Δ = some y`. -/
theorem hbfDecodeScores_eq_some_of_margin {Y : Type*} [Fintype Y]
    {s : Y → ℝ} {τ Δ : ℝ} {y : Y} (hΔ : 0 < Δ)
    (hτ : τ ≤ s y) (hgap : ∀ w : Y, w ≠ y → Δ ≤ s y - s w) :
    hbfDecodeScores s τ Δ = some y := by
  classical
  have hne : (Finset.univ : Finset Y).Nonempty := ⟨y, Finset.mem_univ y⟩
  simp only [hbfDecodeScores, hne, ↓reduceDIte]
  set w₁ : Y := (Finset.exists_max_image Finset.univ s hne).choose
  have hw₁_max : ∀ w : Y, s w ≤ s w₁ := fun w ↦
    (Finset.exists_max_image Finset.univ s hne).choose_spec.2 w (Finset.mem_univ w)
  have hw₁_eq : w₁ = y := by
    by_contra hne_y
    have h1 := hgap w₁ hne_y
    have h2 := hw₁_max y
    linarith
  split_ifs with h2 hcond hcond1
  · rw [hw₁_eq]
  · exfalso
    apply hcond
    refine ⟨hw₁_eq ▸ hτ, ?_⟩
    have hsup : (Finset.univ.erase w₁).sup' h2 s ≤ s w₁ - Δ := by
      rw [Finset.sup'_le_iff]
      intro w hw
      have hne_w : w ≠ y := hw₁_eq ▸ (Finset.mem_erase.mp hw).1
      rw [hw₁_eq]
      linarith [hgap w hne_w]
    linarith
  · rw [hw₁_eq]
  · exfalso
    exact hcond1 (hw₁_eq ▸ hτ)

/-- Characterization of `hbfDecodeScores s τ Δ = some y` for strictly positive margin `Δ > 0`. -/
theorem hbfDecodeScores_eq_some_iff_of_pos {Y : Type*} [Fintype Y]
    {s : Y → ℝ} {τ Δ : ℝ} {y : Y} (hΔ : 0 < Δ) :
    hbfDecodeScores s τ Δ = some y ↔ τ ≤ s y ∧ ∀ w : Y, w ≠ y → Δ ≤ s y - s w :=
  ⟨hbfDecodeScores_eq_some_imp, fun ⟨hτ, hgap⟩ ↦ hbfDecodeScores_eq_some_of_margin hΔ hτ hgap⟩

/-- Whenever `hbfDecodeScores s τ Δ` returns a value (`isSome`), some candidate clears `τ`. -/
theorem exists_score_ge_of_isSome {Y : Type*} [Fintype Y]
    {s : Y → ℝ} {τ Δ : ℝ} (h : (hbfDecodeScores s τ Δ).isSome) :
    ∃ w : Y, τ ≤ s w := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  exact ⟨y, (hbfDecodeScores_eq_some_imp hy).1⟩

/-- For zero margin `Δ = 0` (threshold-only decoding), `hbfDecodeScores s τ 0` returns a value
iff some candidate has score at least `τ`. -/
theorem hbfDecodeScores_isSome_zero_iff {Y : Type*} [Fintype Y] {s : Y → ℝ} {τ : ℝ} :
    (hbfDecodeScores s τ 0).isSome ↔ ∃ w : Y, τ ≤ s w := by
  classical
  refine ⟨exists_score_ge_of_isSome, ?_⟩
  rintro ⟨w, hw⟩
  have hne : (Finset.univ : Finset Y).Nonempty := ⟨w, Finset.mem_univ w⟩
  simp only [hbfDecodeScores, hne, ↓reduceDIte]
  set w₁ : Y := (Finset.exists_max_image Finset.univ s hne).choose
  have hw₁_max : ∀ u : Y, s u ≤ s w₁ := fun u ↦
    (Finset.exists_max_image Finset.univ s hne).choose_spec.2 u (Finset.mem_univ u)
  have hτw₁ : τ ≤ s w₁ := le_trans hw (hw₁_max w)
  by_cases h2 : (Finset.univ.erase w₁).Nonempty
  · have hsup : (Finset.univ.erase w₁).sup' h2 s ≤ s w₁ := by
      rw [Finset.sup'_le_iff]
      intro u _
      exact hw₁_max u
    have hcond : τ ≤ s w₁ ∧ (0 : ℝ) ≤ s w₁ - (Finset.univ.erase w₁).sup' h2 s :=
      ⟨hτw₁, by linarith⟩
    simp only [h2, ↓reduceDIte, hcond, and_self, ↓reduceIte, Option.isSome_some]
  · simp only [h2, ↓reduceDIte, hτw₁, ↓reduceIte, Option.isSome_some]

/-- If some competitor strictly beats `y` (`s y < s w`), then `hbfDecodeScores s τ Δ` cannot
return `some y` for any threshold `τ` and any nonnegative margin `Δ ≥ 0`. -/
theorem hbfDecodeScores_ne_some_of_lt {Y : Type*} [Fintype Y]
    {s : Y → ℝ} {τ Δ : ℝ} {y w : Y} (hΔ : 0 ≤ Δ) (hlt : s y < s w) :
    hbfDecodeScores s τ Δ ≠ some y := by
  intro h
  have hne : w ≠ y := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
  have hgap := (hbfDecodeScores_eq_some_imp h).2 w hne
  linarith

/-- If `hbfDecode M kq valVec τ Δ = some y`, then `y` clears `τ` and beats every competitor by
at least `Δ`. -/
theorem hbfDecode_eq_some_imp {Y : Type*} [Fintype Y] {M kq : Fin d → ℝ}
    {valVec : Y → Fin d → ℝ} {τ Δ : ℝ} {y : Y}
    (h : hbfDecode M kq valVec τ Δ = some y) :
    τ ≤ score M kq (valVec y) ∧
      ∀ w : Y, w ≠ y → Δ ≤ score M kq (valVec y) - score M kq (valVec w) :=
  hbfDecodeScores_eq_some_imp h

/-- If `y` clears `τ` and strictly dominates every competitor by margin `Δ > 0`, then `hbfDecode`
returns `some y`. -/
theorem hbfDecode_eq_some_of_margin {Y : Type*} [Fintype Y] {M kq : Fin d → ℝ}
    {valVec : Y → Fin d → ℝ} {τ Δ : ℝ} {y : Y} (hΔ : 0 < Δ)
    (hτ : τ ≤ score M kq (valVec y))
    (hgap : ∀ w : Y, w ≠ y → Δ ≤ score M kq (valVec y) - score M kq (valVec w)) :
    hbfDecode M kq valVec τ Δ = some y :=
  hbfDecodeScores_eq_some_of_margin hΔ hτ hgap

/-- At zero margin `Δ = 0`, `hbfDecode` returns a value iff some candidate score clears `τ`. -/
theorem hbfDecode_isSome_zero_iff {Y : Type*} [Fintype Y] {M kq : Fin d → ℝ}
    {valVec : Y → Fin d → ℝ} {τ : ℝ} :
    (hbfDecode M kq valVec τ 0).isSome ↔ ∃ y : Y, τ ≤ score M kq (valVec y) :=
  hbfDecodeScores_isSome_zero_iff

/-- If a competitor strictly outscores `y`, then `hbfDecode` cannot return `some y` for any
threshold `τ` and any nonnegative margin `Δ ≥ 0`. -/
theorem hbfDecode_ne_some_of_lt {Y : Type*} [Fintype Y] {M kq : Fin d → ℝ}
    {valVec : Y → Fin d → ℝ} {τ Δ : ℝ} {y w : Y} (hΔ : 0 ≤ Δ)
    (hlt : score M kq (valVec y) < score M kq (valVec w)) :
    hbfDecode M kq valVec τ Δ ≠ some y :=
  hbfDecodeScores_ne_some_of_lt hΔ hlt

end Algorithms

/-! ### Definition 2: Random Sign Model (`main.tex:173-175`) -/

section RandomSignModel

/-- A real random variable `X` follows the Rademacher law on `{-1, 1}` (`main.tex:173-175`),
expressed directly via `ProbabilityTheory.HasLaw` and `TauCeti.Probability.rademacherMeasure`. -/
def IsRademacher {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  HasLaw X TauCeti.Probability.rademacherMeasure P

/-- A `d`-dimensional random vector `u : Ω → Fin d → ℝ` has i.i.d. Rademacher coordinates
(`main.tex:173-175`). -/
structure IsRademacherVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (u : Ω → Fin d → ℝ) (P : Measure Ω) : Prop where
  /-- Each coordinate follows the Rademacher law. -/
  coord : ∀ j : Fin d, IsRademacher (fun ω ↦ u ω j) P
  /-- Coordinates are mutually independent. -/
  indep : iIndepFun (fun j ω ↦ u ω j) P

/-- A family of `d`-dimensional random vectors `X : ι → Ω → Fin d → ℝ` obeys the i.i.d.
Rademacher random sign model (`main.tex:173-175`): all coordinates across all indices are mutually
independent Rademacher signs. -/
structure IsRandomSignModel {Ω ι : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : ι → Ω → Fin d → ℝ) (P : Measure Ω) : Prop where
  /-- Every coordinate of every vector follows the Rademacher law. -/
  coord : ∀ i : ι, ∀ j : Fin d, IsRademacher (fun ω ↦ X i ω j) P
  /-- All coordinates across all vectors are mutually independent. -/
  indep : iIndepFun (fun p : ι × Fin d ↦ fun ω ↦ X p.1 ω p.2) P

theorem IsRademacher.of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (h : HasLaw X TauCeti.Probability.rademacherMeasure P) :
    IsRademacher X P :=
  h

theorem IsRademacher.to_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (h : IsRademacher X P) :
    HasLaw X TauCeti.Probability.rademacherMeasure P :=
  h

theorem IsRademacher.aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (h : IsRademacher X P) :
    AEMeasurable X P :=
  HasLaw.aemeasurable h

theorem IsRademacher.map_eq {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (h : IsRademacher X P) :
    P.map X = TauCeti.Probability.rademacherMeasure :=
  HasLaw.map_eq h

theorem IsRademacher.ae_eq_one_or_neg_one {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (h : IsRademacher X P) :
    ∀ᵐ ω ∂P, X ω = 1 ∨ X ω = -1 :=
  TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure h.map_eq

theorem IsRademacher.ae_sq_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (h : IsRademacher X P) :
    ∀ᵐ ω ∂P, X ω ^ 2 = 1 := by
  filter_upwards [h.ae_eq_one_or_neg_one] with ω hω
  rcases hω with h1 | h1 <;> simp [h1]

theorem IsRademacher.ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (h : IsRademacher X P) :
    ∀ᵐ ω ∂P, X ω ∈ Set.Icc (-1 : ℝ) 1 := by
  filter_upwards [h.ae_eq_one_or_neg_one] with ω hω
  rcases hω with h1 | h1 <;> simp [h1]

theorem IsRademacher.integral_pow {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (h : IsRademacher X P) (k : ℕ) :
    ∫ ω, X ω ^ k ∂P = if Even k then 1 else 0 := by
  have hcomp := HasLaw.integral_comp h (f := fun x : ℝ ↦ x ^ k)
    (TauCeti.Probability.integrable_pow_rademacherMeasure k).aestronglyMeasurable
  simpa only [Function.comp_def, TauCeti.Probability.integral_pow_rademacherMeasure] using hcomp

theorem IsRademacher.integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (h : IsRademacher X P) :
    ∫ ω, X ω ∂P = 0 := by
  simpa using h.integral_pow 1

theorem IsRademacher.integral_sq_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (h : IsRademacher X P) :
    ∫ ω, X ω ^ 2 ∂P = 1 := by
  simpa using h.integral_pow 2

theorem IsRademacher.integrable {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (h : IsRademacher X P) :
    Integrable X P := by
  have h1 : Integrable (id ∘ X) P :=
    (integrable_map_measure (by fun_prop) h.aemeasurable).mp
      (h.map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure id)
  exact h1

/-- Canonical finite product probability measure of i.i.d. Rademacher coordinates on `ι → ℝ`. -/
noncomputable def rademacherTableMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure

instance instIsProbabilityMeasureRademacherTableMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (rademacherTableMeasure ι) := by
  unfold rademacherTableMeasure
  infer_instance

/-- Coordinate projections on `rademacherTableMeasure ι` follow the Rademacher law. -/
theorem isRademacher_eval_rademacherTableMeasure {ι : Type*} [Fintype ι] (i : ι) :
    IsRademacher (fun ω : ι → ℝ ↦ ω i) (rademacherTableMeasure ι) := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  simpa only [rademacherTableMeasure] using
    (MeasureTheory.measurePreserving_eval
      (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) i).map_eq

/-- Coordinate projections on `rademacherTableMeasure ι` are mutually independent. -/
theorem iIndepFun_eval_rademacherTableMeasure (ι : Type*) [Fintype ι] :
    iIndepFun (fun i (ω : ι → ℝ) ↦ ω i) (rademacherTableMeasure ι) := by
  simpa only [rademacherTableMeasure, id_eq] using
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ : ι ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)

/-- Canonical realization of `IsRandomSignModel` for any finite index set `ι` and dimension
`d`, establishing joint non-vacuity of the random sign model (`main.tex:173-175`). -/
theorem isRandomSignModel_canonical (ι : Type*) [Fintype ι] (d : ℕ) :
    IsRandomSignModel (fun (i : ι) (ω : ι × Fin d → ℝ) (j : Fin d) ↦ ω (i, j))
      (rademacherTableMeasure (ι × Fin d)) := by
  exact ⟨fun i j ↦ isRademacher_eval_rademacherTableMeasure (i, j),
    iIndepFun_eval_rademacherTableMeasure (ι × Fin d)⟩

/-- Every `±1`-valued configuration has probability `(1 / 2) ^ |ι|` under `rademacherTableMeasure`.
-/
theorem rademacherTableMeasure_singleton {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (hc : ∀ i, c i = 1 ∨ c i = -1) :
    rademacherTableMeasure ι {c} = (1 / 2 : ENNReal) ^ Fintype.card ι := by
  have hpi : ({c} : Set (ι → ℝ)) = Set.pi Set.univ fun i ↦ {c i} := by
    ext ω
    simp [funext_iff]
  rw [hpi, rademacherTableMeasure, Measure.pi_pi]
  have hterm : ∀ i : ι, TauCeti.Probability.rademacherMeasure {c i} = (1 / 2 : ENNReal) := by
    intro i
    rw [TauCeti.Probability.rademacherMeasure_singleton]
    rcases hc i with h1 | h1 <;> simp [h1]
  simp [hterm]

/-- Sign-flip invariance of `rademacherTableMeasure` on any decidable subset of coordinates. -/
theorem measurePreserving_flip_rademacherTableMeasure {ι : Type*} [Fintype ι]
    (q : ι → Prop) [DecidablePred q] :
    MeasurePreserving (fun (ω : ι → ℝ) (i : ι) ↦ if q i then -ω i else ω i)
      (rademacherTableMeasure ι) (rademacherTableMeasure ι) := by
  unfold rademacherTableMeasure
  refine MeasureTheory.measurePreserving_pi
    (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)
    (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)
    (f := fun i x ↦ if q i then -x else x) fun i ↦ ?_
  by_cases hq : q i
  · simp only [hq, ↓reduceIte]
    exact ⟨measurable_neg, TauCeti.Probability.rademacherMeasure_map_neg⟩
  · simp only [hq, ↓reduceIte]
    exact MeasurePreserving.id _

/-- Product-measure decomposition of `rademacherTableMeasure` along any decidable coordinate split.
-/
theorem measurePreserving_split_rademacherTableMeasure {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p)
      (rademacherTableMeasure ι)
      ((rademacherTableMeasure {i // p i}).prod (rademacherTableMeasure {i // ¬ p i})) := by
  unfold rademacherTableMeasure
  exact MeasureTheory.measurePreserving_piEquivPiSubtypeProd _ p

/-- Reindexing invariance of `rademacherTableMeasure` along any equivalence of index types. -/
theorem measurePreserving_piCongrLeft_rademacherTableMeasure {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] (e : ι ≃ ι') :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι' ↦ ℝ) e)
      (rademacherTableMeasure ι) (rademacherTableMeasure ι') := by
  unfold rademacherTableMeasure
  exact MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : ι' ↦ TauCeti.Probability.rademacherMeasure) e

/-- Every `d`-dimensional i.i.d. Rademacher vector has joint law `rademacherTableMeasure (Fin d)`.
-/
theorem IsRademacherVec.hasLaw_table {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {u : Ω → Fin d → ℝ} (hu : IsRademacherVec u P) :
    HasLaw u (rademacherTableMeasure (Fin d)) P := by
  simpa only [rademacherTableMeasure] using hu.indep.hasLaw_pi fun j ↦ (hu.coord j).to_hasLaw

/-- Conversely, a random vector with joint law `rademacherTableMeasure (Fin d)` is an i.i.d.
Rademacher vector. -/
theorem IsRademacherVec.of_hasLaw_table {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {u : Ω → Fin d → ℝ}
    (hu : HasLaw u (rademacherTableMeasure (Fin d)) P) :
    IsRademacherVec u P := by
  have hcoord : ∀ j : Fin d, IsRademacher (fun ω ↦ u ω j) P := fun j ↦ by
    refine IsRademacher.of_hasLaw ⟨(measurable_pi_apply j).comp_aemeasurable hu.aemeasurable, ?_⟩
    change Measure.map ((fun f : Fin d → ℝ ↦ f j) ∘ u) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable hu.aemeasurable,
      hu.map_eq]
    exact (isRademacher_eval_rademacherTableMeasure j).map_eq
  have hindep : iIndepFun (fun j ω ↦ u ω j) P :=
    (iIndepFun_iff_hasLaw_pi_pi (fun j ↦ (hcoord j).to_hasLaw)).mpr hu
  exact ⟨hcoord, hindep⟩

end RandomSignModel

end Papers.arxiv_2601_20921
