module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddie Illingworth, Raphael Steiner,
   "Disproof of the dominating Hadwiger conjecture", arXiv:2609.35361,
   https://arxiv.org/abs/2609.35361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import Papers.arxiv_2609_35361.SuzukiTitsQuadForm

import Mathlib.Tactic

/-!
# Strong Regularity, Spectrum, and Spectral Expansion of the Suzuki--Tits Graph

This module formalizes Remark 2.2 of Illingworth and Steiner (`arXiv:2609.35361`), deducing from
parts `(b)`, `(d)`, and `(e)` of `lem:suzukitits` the exact strongly-regular parameters, adjacency
eigenvalues, eigenvalue multiplicities, and `(n, d, λ)`-spectral-expansion property of the
Suzuki--Tits graph `suzukiTitsGraph h` on `𝔽_q^4` (`q = 2 ^ (2 * h + 1)`):

1. **Strongly regular graph parameters**: `isSRGWith_suzukiTitsGraph`, establishing that
   `suzukiTitsGraph h` is strongly regular (`SimpleGraph.IsSRGWith`) with parameters
   `n = q ^ 4`, `k = (q ^ 2 + 1) * (q - 1)`, `ℓ = q - 2`, and `μ = q * (q - 1)`.
2. **Exact adjacency eigenvalues and multiplicities**:
   - `hasThreeEigenvalues_suzukiTitsGraph`: the adjacency matrix of `suzukiTitsGraph h` has the
     three distinct real eigenvalues `(q ^ 2 + 1) * (q - 1)`, `q - 1`, and `-(q ^ 2 - q + 1)`.
   - `eigenvalueMultiplicity_suzukiTitsGraph_principal`: multiplicity `1` at
     `(q ^ 2 + 1) * (q - 1)`.
   - `eigenvalueMultiplicity_suzukiTitsGraph_pos`: multiplicity `q * (q - 1) * (q ^ 2 + 1)` at
     `q - 1`.
   - `eigenvalueMultiplicity_suzukiTitsGraph_neg`: multiplicity `(q - 1) * (q ^ 2 + 1)` at
     `-(q ^ 2 - q + 1)`.
3. **Spectral expansion (`(n, d, λ)`-graph property)**: `isSpectralExpander_suzukiTitsGraph`,
   proving `SimpleGraph.IsSpectralExpander` with degree `d = (q ^ 2 + 1) * (q - 1)` and nontrivial
   eigenvalue bound `λ = q ^ 2 - q + 1` on `n = q ^ 4` vertices.
4. **Concrete non-vacuity check at `h = 1` (`q = 8`, `srg(4096, 455, 6, 56)`)**:
   `nonvacuity_suzukiTitsSpectrum_h1`.

## Main declarations

- `Papers.arxiv_2609_35361.isSRGWith_suzukiTitsGraph`.
- `Papers.arxiv_2609_35361.hasThreeEigenvalues_suzukiTitsGraph`,
  `Papers.arxiv_2609_35361.eigenvalueMultiplicity_suzukiTitsGraph_principal`,
  `Papers.arxiv_2609_35361.eigenvalueMultiplicity_suzukiTitsGraph_pos`,
  `Papers.arxiv_2609_35361.eigenvalueMultiplicity_suzukiTitsGraph_neg`.
- `Papers.arxiv_2609_35361.isSpectralExpander_suzukiTitsGraph`,
  `Papers.arxiv_2609_35361.suzukiTitsGraph_srg_spectrum_and_expander`.
- `Papers.arxiv_2609_35361.nonvacuity_suzukiTitsSpectrum_h1`.

## Source correspondence

- `main.tex`, Section 2, Remark 2.2 (lines 287--290).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_35361

noncomputable section

private abbrev Fq (h : ℕ) := GaloisField 2 (2 * h + 1)
private abbrev Vec4 (h : ℕ) := Fin 4 → GaloisField 2 (2 * h + 1)

private lemma two_le_q (h : ℕ) : 2 ≤ 2 ^ (2 * h + 1) :=
  Nat.le_self_pow (Nat.succ_ne_zero (2 * h)) 2

private lemma srg_mu_pos (h : ℕ) : 0 < 2 ^ (2 * h + 1) * (2 ^ (2 * h + 1) - 1) := by
  have hq := two_le_q h
  exact Nat.mul_pos (by omega) (by omega)

private lemma srg_k_add_one_lt_n_aux {q : ℕ} (hq : 2 ≤ q) :
    (q ^ 2 + 1) * (q - 1) + 1 < q ^ 4 := by
  have hsub : 1 ≤ q := by omega
  zify [hsub]
  have hdiff : (q : ℤ) ^ 4 - (((q : ℤ) ^ 2 + 1) * ((q : ℤ) - 1) + 1) =
      (q : ℤ) * ((q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) + (2 * (q : ℤ) ^ 2 - (q : ℤ) - 1)) := by
    ring
  have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have h1 : 0 ≤ (q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 : 0 < 2 * (q : ℤ) ^ 2 - (q : ℤ) - 1 := by nlinarith
  have h3 : 0 < (q : ℤ) *
      ((q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) + (2 * (q : ℤ) ^ 2 - (q : ℤ) - 1)) :=
    mul_pos (by linarith) (by linarith)
  linarith

private lemma srg_k_add_one_lt_n (h : ℕ) :
    ((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1) + 1 < (2 ^ (2 * h + 1)) ^ 4 :=
  srg_k_add_one_lt_n_aux (two_le_q h)

private lemma srgDiscriminant_aux {q : ℕ} (hq : 2 ≤ q) :
    SimpleGraph.srgDiscriminant ((q ^ 2 + 1) * (q - 1)) (q - 2) (q * (q - 1)) = (q : ℝ) ^ 4 := by
  rw [SimpleGraph.srgDiscriminant_def]
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
    rw [Nat.cast_sub hq, Nat.cast_ofNat]
  push_cast
  rw [hq1, hq2]
  ring

private lemma srgDiscriminant_suzukiTits (h : ℕ) :
    SimpleGraph.srgDiscriminant
      (((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1))
      (2 ^ (2 * h + 1) - 2)
      (2 ^ (2 * h + 1) * (2 ^ (2 * h + 1) - 1)) =
      ((2 ^ (2 * h + 1) : ℕ) : ℝ) ^ 4 :=
  srgDiscriminant_aux (two_le_q h)

private lemma sqrt_srgDiscriminant_suzukiTits (h : ℕ) :
    Real.sqrt (SimpleGraph.srgDiscriminant
      (((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1))
      (2 ^ (2 * h + 1) - 2)
      (2 ^ (2 * h + 1) * (2 ^ (2 * h + 1) - 1))) =
      ((2 ^ (2 * h + 1) : ℕ) : ℝ) ^ 2 := by
  rw [srgDiscriminant_suzukiTits h]
  have hpow : (((2 ^ (2 * h + 1) : ℕ) : ℝ) ^ 2) ^ 2 = ((2 ^ (2 * h + 1) : ℕ) : ℝ) ^ 4 := by ring
  rw [← hpow, Real.sqrt_sq (sq_nonneg _)]

private lemma srgEigPos_suzukiTits (h : ℕ) :
    SimpleGraph.srgEigPos
      (((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1))
      (2 ^ (2 * h + 1) - 2)
      (2 ^ (2 * h + 1) * (2 ^ (2 * h + 1) - 1)) =
      ((2 ^ (2 * h + 1) : ℕ) : ℝ) - 1 := by
  set q : ℕ := 2 ^ (2 * h + 1)
  have hq : 2 ≤ q := two_le_q h
  rw [SimpleGraph.srgEigPos_def, sqrt_srgDiscriminant_suzukiTits h]
  change ((((q - 2 : ℕ) : ℝ) - ((q * (q - 1) : ℕ) : ℝ)) + (q : ℝ) ^ 2) / 2 = (q : ℝ) - 1
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
    rw [Nat.cast_sub hq, Nat.cast_ofNat]
  rw [Nat.cast_mul, hq1, hq2]
  ring

private lemma srgEigNeg_suzukiTits (h : ℕ) :
    SimpleGraph.srgEigNeg
      (((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1))
      (2 ^ (2 * h + 1) - 2)
      (2 ^ (2 * h + 1) * (2 ^ (2 * h + 1) - 1)) =
      -(((2 ^ (2 * h + 1) : ℕ) : ℝ) ^ 2 - ((2 ^ (2 * h + 1) : ℕ) : ℝ) + 1) := by
  set q : ℕ := 2 ^ (2 * h + 1)
  have hq : 2 ≤ q := two_le_q h
  rw [SimpleGraph.srgEigNeg_def, sqrt_srgDiscriminant_suzukiTits h]
  change ((((q - 2 : ℕ) : ℝ) - ((q * (q - 1) : ℕ) : ℝ)) - (q : ℝ) ^ 2) / 2 =
    -((q : ℝ) ^ 2 - (q : ℝ) + 1)
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
    rw [Nat.cast_sub hq, Nat.cast_ofNat]
  rw [Nat.cast_mul, hq1, hq2]
  ring

private lemma mult_pos_aux {q : ℕ} (hq : 2 ≤ q) :
    (((q ^ 4 : ℕ) : ℝ) - 1) * - -((q : ℝ) ^ 2 - (q : ℝ) + 1) -
      (((q ^ 2 + 1) * (q - 1) : ℕ) : ℝ) =
      ((q * (q - 1) * (q ^ 2 + 1) : ℕ) : ℝ) * ((q : ℝ) - 1 - -((q : ℝ) ^ 2 - (q : ℝ) + 1)) := by
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  push_cast
  rw [hq1]
  ring

/-! ### 1. Strong regularity of `suzukiTitsGraph h` -/

/-- **Strong regularity of the Suzuki--Tits graph (Remark 2.2).** For every `h : ℕ` with
`q = 2 ^ (2 * h + 1)`, `suzukiTitsGraph h` is a strongly regular graph with parameters
`n = q ^ 4`, `k = (q ^ 2 + 1) * (q - 1)`, `ℓ = q - 2`, and `μ = q * (q - 1)`. -/
theorem isSRGWith_suzukiTitsGraph (h : ℕ)
    [Fintype (Fin 4 → GaloisField 2 (2 * h + 1))]
    [DecidableRel (suzukiTitsGraph h).Adj] :
    (suzukiTitsGraph h).IsSRGWith
      ((2 ^ (2 * h + 1)) ^ 4)
      (((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1))
      (2 ^ (2 * h + 1) - 2)
      (2 ^ (2 * h + 1) * (2 ^ (2 * h + 1) - 1)) where
  card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin,
      GaloisField.card 2 (2 * h + 1) (by omega)]
  regular v := degree_suzukiTitsGraph h v
  of_adj v w hadj := by
    obtain ⟨e⟩ := nonempty_iso_top_commonNeighbors_of_adj h hadj
    simpa using Fintype.card_congr e.toEquiv
  of_not_adj v w hne hnadj := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_commonNeighbors_of_not_adj h hne hnadj

/-! ### 2. Adjacency eigenvalues and multiplicities of `suzukiTitsGraph h` -/

/-- **Adjacency eigenvalues of the Suzuki--Tits graph (Remark 2.2).** For every `h : ℕ` with
`q = 2 ^ (2 * h + 1)`, `suzukiTitsGraph h` is connected with three distinct real adjacency
eigenvalues `(q ^ 2 + 1) * (q - 1) > q - 1 > -(q ^ 2 - q + 1)`. -/
theorem hasThreeEigenvalues_suzukiTitsGraph (h : ℕ)
    [Fintype (Fin 4 → GaloisField 2 (2 * h + 1))]
    [DecidableEq (Fin 4 → GaloisField 2 (2 * h + 1))]
    [DecidableRel (suzukiTitsGraph h).Adj] :
    (suzukiTitsGraph h).HasThreeEigenvalues
      ((((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1) : ℕ) : ℝ)
      (((2 ^ (2 * h + 1) : ℕ) : ℝ) - 1)
      (-(((2 ^ (2 * h + 1) : ℕ) : ℝ) ^ 2 - ((2 ^ (2 * h + 1) : ℕ) : ℝ) + 1)) := by
  have hsrg := isSRGWith_suzukiTitsGraph h
  have h3 := hsrg.hasThreeEigenvalues (srg_mu_pos h) (srg_k_add_one_lt_n h)
  rwa [srgEigPos_suzukiTits h, srgEigNeg_suzukiTits h] at h3

/-- The principal adjacency eigenvalue `(q ^ 2 + 1) * (q - 1)` of `suzukiTitsGraph h` has
multiplicity `1` (Remark 2.2). -/
theorem eigenvalueMultiplicity_suzukiTitsGraph_principal (h : ℕ)
    [Fintype (Fin 4 → GaloisField 2 (2 * h + 1))]
    [DecidableEq (Fin 4 → GaloisField 2 (2 * h + 1))]
    [DecidableRel (suzukiTitsGraph h).Adj] :
    (suzukiTitsGraph h).eigenvalueMultiplicity
      ((((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1) : ℕ) : ℝ) = 1 :=
  (hasThreeEigenvalues_suzukiTitsGraph h).eigenvalueMultiplicity_θ₀

/-- The positive non-principal adjacency eigenvalue `q - 1` of `suzukiTitsGraph h` has
multiplicity `q * (q - 1) * (q ^ 2 + 1)` (Remark 2.2). -/
theorem eigenvalueMultiplicity_suzukiTitsGraph_pos (h : ℕ)
    [Fintype (Fin 4 → GaloisField 2 (2 * h + 1))]
    [DecidableEq (Fin 4 → GaloisField 2 (2 * h + 1))]
    [DecidableRel (suzukiTitsGraph h).Adj] :
    (suzukiTitsGraph h).eigenvalueMultiplicity (((2 ^ (2 * h + 1) : ℕ) : ℝ) - 1) =
      2 ^ (2 * h + 1) * (2 ^ (2 * h + 1) - 1) * ((2 ^ (2 * h + 1)) ^ 2 + 1) := by
  have hsrg := isSRGWith_suzukiTitsGraph h
  have hdiv := hsrg.eigenvalueMultiplicity_srgEigPos_eq_div (srg_mu_pos h) (srg_k_add_one_lt_n h)
  rw [srgEigPos_suzukiTits h, srgEigNeg_suzukiTits h] at hdiv
  set q : ℕ := 2 ^ (2 * h + 1)
  have hq : 2 ≤ q := two_le_q h
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : ((q : ℝ) - 1) - (-((q : ℝ) ^ 2 - (q : ℝ) + 1)) ≠ 0 := by nlinarith
  have hreal :
      ((suzukiTitsGraph h).eigenvalueMultiplicity ((q : ℝ) - 1) : ℝ) =
        ((q * (q - 1) * (q ^ 2 + 1) : ℕ) : ℝ) := by
    rw [hdiv, mult_pos_aux hq, mul_div_cancel_right₀ _ hden]
  exact_mod_cast hreal

/-- The negative adjacency eigenvalue `-(q ^ 2 - q + 1)` of `suzukiTitsGraph h` has multiplicity
`(q - 1) * (q ^ 2 + 1)` (Remark 2.2). -/
theorem eigenvalueMultiplicity_suzukiTitsGraph_neg (h : ℕ)
    [Fintype (Fin 4 → GaloisField 2 (2 * h + 1))]
    [DecidableEq (Fin 4 → GaloisField 2 (2 * h + 1))]
    [DecidableRel (suzukiTitsGraph h).Adj] :
    (suzukiTitsGraph h).eigenvalueMultiplicity
      (-(((2 ^ (2 * h + 1) : ℕ) : ℝ) ^ 2 - ((2 ^ (2 * h + 1) : ℕ) : ℝ) + 1)) =
      (2 ^ (2 * h + 1) - 1) * ((2 ^ (2 * h + 1)) ^ 2 + 1) := by
  have hsrg := isSRGWith_suzukiTitsGraph h
  have hsum := hsrg.sum_eigenvalueMultiplicity (srg_mu_pos h) (srg_k_add_one_lt_n h)
  rw [srgEigPos_suzukiTits h, srgEigNeg_suzukiTits h,
    eigenvalueMultiplicity_suzukiTitsGraph_pos h] at hsum
  set q : ℕ := 2 ^ (2 * h + 1)
  have hq : 1 ≤ q := le_trans (by decide : 1 ≤ 2) (two_le_q h)
  have hident : 1 + q * (q - 1) * (q ^ 2 + 1) + (q - 1) * (q ^ 2 + 1) = q ^ 4 := by
    zify [hq]
    ring
  omega

/-! ### 3. Spectral expansion (`(n, d, λ)`-graph property) -/

/-- **Spectral expansion of the Suzuki--Tits graph (Remark 2.2).** For every `h : ℕ` with
`q = 2 ^ (2 * h + 1)`, `suzukiTitsGraph h` is an `(n, d, λ)`-graph
(`SimpleGraph.IsSpectralExpander`) on `n = q ^ 4` vertices with degree `d = (q ^ 2 + 1) * (q - 1)`
and nontrivial eigenvalue bound `λ = q ^ 2 - q + 1`. -/
theorem isSpectralExpander_suzukiTitsGraph (h : ℕ)
    [Fintype (Fin 4 → GaloisField 2 (2 * h + 1))] :
    (suzukiTitsGraph h).IsSpectralExpander
      (((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1))
      (((2 ^ (2 * h + 1) : ℕ) : ℝ) ^ 2 - ((2 ^ (2 * h + 1) : ℕ) : ℝ) + 1) := by
  classical
  set q : ℕ := 2 ^ (2 * h + 1)
  set d : ℕ := (q ^ 2 + 1) * (q - 1)
  set lam : ℝ := (q : ℝ) ^ 2 - (q : ℝ) + 1
  have hq : 2 ≤ q := two_le_q h
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; nlinarith
  have hsrg := isSRGWith_suzukiTitsGraph h
  have h3 := hasThreeEigenvalues_suzukiTitsGraph h
  rw [SimpleGraph.isSpectralExpander_iff]
  refine ⟨hlam_nn, hsrg.regular, h3.connected, fun i hi ↦ ?_⟩
  have hmem : (suzukiTitsGraph h).adjEigenvalues i ∈ (suzukiTitsGraph h).spectrumMultiset := by
    rw [SimpleGraph.spectrumMultiset_eq_map_adjEigenvalues]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_def.mp (Finset.mem_univ i), rfl⟩
  rcases h3.mem_spectrum_imp _ hmem with hk | hr | hs
  · exfalso
    have hmult1 : (suzukiTitsGraph h).eigenvalueMultiplicity (d : ℝ) = 1 :=
      eigenvalueMultiplicity_suzukiTitsGraph_principal h
    rw [SimpleGraph.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues] at hmult1
    have hi0_lt : 0 < Fintype.card (Vec4 h) := by
      rw [hsrg.card]
      exact pow_pos (by omega) 4
    let i₀ : Fin (Fintype.card (Vec4 h)) := ⟨0, hi0_lt⟩
    have hi0_eq : (suzukiTitsGraph h).adjEigenvalues i₀ = (d : ℝ) := by
      have : Nonempty (Vec4 h) := Fintype.card_pos_iff.mp hi0_lt
      rw [← SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero, h3.adjSpectralRadius_eq]
    have hne : i₀ ≠ i := fun heq ↦ by
      have hval : (0 : ℕ) = (i : ℕ) := congrArg Fin.val heq
      omega
    have hsub : ({i₀, i} : Finset (Fin (Fintype.card (Vec4 h)))) ⊆
        Finset.univ.filter (fun j ↦ (suzukiTitsGraph h).adjEigenvalues j = (d : ℝ)) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0_eq⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    have hcard2 : 2 ≤ (Finset.univ.filter
        (fun j ↦ (suzukiTitsGraph h).adjEigenvalues j = (d : ℝ))).card := by
      calc 2 = ({i₀, i} : Finset _).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  · rw [hr, abs_of_nonneg (by linarith)]
    dsimp only [lam]
    nlinarith
  · rw [hs, abs_neg, abs_of_nonneg hlam_nn]

/-- **Bundled Remark 2.2 summary (`suzukiTitsGraph_srg_spectrum_and_expander`).** Without requiring
external `Fintype` or `Decidable` typeclass arguments, equips `Fin 4 → GaloisField 2 (2 * h + 1)`
with its canonical finiteness and decidability instances and establishes strong regularity, exact
three-eigenvalue spectrum, exact eigenvalue multiplicities, and `(n, d, λ)`-spectral expansion for
every `h : ℕ` (`q = 2 ^ (2 * h + 1)`). -/
theorem suzukiTitsGraph_srg_spectrum_and_expander (h : ℕ) :
    ∃ (_ : Fintype (Fin 4 → GaloisField 2 (2 * h + 1)))
      (_ : DecidableEq (Fin 4 → GaloisField 2 (2 * h + 1)))
      (_ : DecidableRel (suzukiTitsGraph h).Adj),
      let q := 2 ^ (2 * h + 1)
      (suzukiTitsGraph h).IsSRGWith (q ^ 4) ((q ^ 2 + 1) * (q - 1)) (q - 2) (q * (q - 1)) ∧
        (suzukiTitsGraph h).HasThreeEigenvalues
          ((((q ^ 2 + 1) * (q - 1) : ℕ) : ℝ))
          ((q : ℝ) - 1)
          (-((q : ℝ) ^ 2 - (q : ℝ) + 1)) ∧
        (suzukiTitsGraph h).eigenvalueMultiplicity ((((q ^ 2 + 1) * (q - 1) : ℕ) : ℝ)) = 1 ∧
        (suzukiTitsGraph h).eigenvalueMultiplicity ((q : ℝ) - 1) =
          q * (q - 1) * (q ^ 2 + 1) ∧
        (suzukiTitsGraph h).eigenvalueMultiplicity (-((q : ℝ) ^ 2 - (q : ℝ) + 1)) =
          (q - 1) * (q ^ 2 + 1) ∧
        (suzukiTitsGraph h).IsSpectralExpander
          ((q ^ 2 + 1) * (q - 1))
          ((q : ℝ) ^ 2 - (q : ℝ) + 1) := by
  classical
  let _ : Fintype (Fq h) := Fintype.ofFinite _
  refine ⟨inferInstance, inferInstance, inferInstance,
    isSRGWith_suzukiTitsGraph h,
    hasThreeEigenvalues_suzukiTitsGraph h,
    eigenvalueMultiplicity_suzukiTitsGraph_principal h,
    eigenvalueMultiplicity_suzukiTitsGraph_pos h,
    eigenvalueMultiplicity_suzukiTitsGraph_neg h,
    isSpectralExpander_suzukiTitsGraph h⟩

/-! ### 4. Concrete non-vacuity check at `h = 1` (`q = 8`, `srg(4096, 455, 6, 56)`) -/

/-- Non-vacuity check at `h = 1` (`q = 8`): `suzukiTitsGraph 1` is `srg(4096, 455, 6, 56)` with
adjacency eigenvalues `455`, `7`, and `-57` of multiplicities `1`, `3640`, and `455` (`1 + 3640 +
455 = 4096`), and is a `(455, 57)`-spectral expander on `4096` vertices. -/
theorem nonvacuity_suzukiTitsSpectrum_h1 :
    ∃ (_ : Fintype (Fin 4 → GaloisField 2 (2 * 1 + 1)))
      (_ : DecidableEq (Fin 4 → GaloisField 2 (2 * 1 + 1)))
      (_ : DecidableRel (suzukiTitsGraph 1).Adj),
      (suzukiTitsGraph 1).IsSRGWith 4096 455 6 56 ∧
        (suzukiTitsGraph 1).HasThreeEigenvalues 455 7 (-57) ∧
        (suzukiTitsGraph 1).eigenvalueMultiplicity 455 = 1 ∧
        (suzukiTitsGraph 1).eigenvalueMultiplicity 7 = 3640 ∧
        (suzukiTitsGraph 1).eigenvalueMultiplicity (-57) = 455 ∧
        (suzukiTitsGraph 1).IsSpectralExpander 455 57 := by
  obtain ⟨hF, hD, hR, hsrg, h3, hm0, hm1, hm2, hexp⟩ := suzukiTitsGraph_srg_spectrum_and_expander 1
  refine ⟨hF, hD, hR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hsrg
  · norm_num at h3; exact h3
  · norm_num at hm0; exact hm0
  · norm_num at hm1; exact hm1
  · norm_num at hm2; exact hm2
  · norm_num at hexp; exact hexp

end

end Papers.arxiv_2609_35361
