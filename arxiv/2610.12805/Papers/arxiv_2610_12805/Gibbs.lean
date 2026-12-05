module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Yu Lin, "A Sklar-Type Decomposition for
   Positive Binary Distributions and a Gibbs Interpretation", arXiv:2610.12805 (v1),
   https://arxiv.org/abs/2610.12805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12805.Sklar

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statistical-Mechanical Gibbs Interpretation of Positive Binary Sklar Decomposition

This module formalizes Section 5.1 (`subsec:gibbs-interpretation`) of `arXiv:2610.12805v1`,
identifying higher-order Walsh log-linear coordinates $J_S$ with inverse-temperature-scaled
many-body couplings $\beta K_S$, one-body parameters $h_i$ with scaled local external fields
$\beta B_i$, and marginal means $m_i$ with local magnetizations. It also formalizes the uniform
representative at zero magnetization, the counterexample $m = 0 \not\Rightarrow h = 0$, and the
distinction between the dependence nucleus and two-point correlations / covariances.

## Main declarations

* `Papers.«arxiv-2610.12805».twoSpinHamiltonian`, `Papers.«arxiv-2610.12805».twoSpinGibbs`,
  `Papers.«arxiv-2610.12805».twoSpinGibbs_eq_gibbsTable`, and
  `Papers.«arxiv-2610.12805».oddsRatio_twoSpinGibbs`: two-spin Ising Hamiltonian, Gibbs
  distribution, log-linear dictionary $J_{12} = \beta K$, $h_i = \beta B_i$, and odds ratio
  $\omega = \exp(4\beta K)$.
* `Papers.«arxiv-2610.12805».spinHamiltonian`, `Papers.«arxiv-2610.12805».spinGibbsTable`,
  `Papers.«arxiv-2610.12805».spinGibbsTable_eq_gibbsTable`,
  `Papers.«arxiv-2610.12805».walshCoeff_spinGibbsTable_higher`, and
  `Papers.«arxiv-2610.12805».walshCoeff_spinGibbsTable_singleton`: general $N$-spin Gibbs
  model and coupling/field dictionary $J_S = \beta K_S$, $h_i = \beta B_i$.
* `Papers.«arxiv-2610.12805».marginalMean_eq_localMagnetization` and
  `Papers.«arxiv-2610.12805».marginalPlusEquivMagnetization`: local magnetization identity and
  bijection $(0, 1) \simeq (-1, 1)$ between positive marginals and magnetizations.
* `Papers.«arxiv-2610.12805».existsUnique_gibbs_of_couplings_magnetization`,
  `Papers.«arxiv-2610.12805».existsUnique_spinGibbs_of_couplings_magnetization`,
  `Papers.«arxiv-2610.12805».existsUnique_externalFields_of_magnetization`, and
  `Papers.«arxiv-2610.12805».existsUnique_localFields_spinGibbs_of_magnetization`:
  statistical-mechanical readings of Theorem 4.1 and the $h \leftrightarrow m$ bijection.
* `Papers.«arxiv-2610.12805».existsUnique_zero_magnetization_fields`,
  `Papers.«arxiv-2610.12805».gibbsTable_zero_magnetization_eq_uniformMarginalRep`, and
  `Papers.«arxiv-2610.12805».exists_zero_magnetization_nonzero_field`: zero-magnetization
  external fields, connection to $\gamma_{\mathcal{N}}$, and a $3$-spin witness for
  $m = 0 \not\Rightarrow h = 0$.
* `Papers.«arxiv-2610.12805».twoPointCorr`,
  `Papers.«arxiv-2610.12805».covSpin_eq_twoPointCorr_sub_mul`, and
  `Papers.«arxiv-2610.12805».exists_same_nucleus_different_twoPointCorr_and_covSpin`: two-point
  spin correlation and an explicit $2$-spin example sharing a dependence nucleus while having
  distinct correlations and covariances.

## Source correspondence

* Section 5.1 (`subsec:gibbs-interpretation`, `eq:two-spin-Hamiltonian`, `eq:two-spin-Gibbs`,
  `eq:ising-dictionary`, `eq:general-spin-Hamiltonian`, `eq:general-spin-Gibbs`,
  `eq:gibbs-dictionary`, `eq:local-magnetization`): Gibbs interpretation, zero-magnetization
  fields, and correlation vs. dependence-nucleus distinction.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_12805

open scoped BigOperators

/-! ### Two-spin Ising model and dictionary -/

/-- Two-spin Ising Hamiltonian $H(s, t) = -K s t - B_1 s - B_2 t$ (`eq:two-spin-Hamiltonian`). -/
def twoSpinHamiltonian (K B₁ B₂ : ℝ) (s t : ℤˣ) : ℝ :=
  -K * (spinVal s * spinVal t) - B₁ * spinVal s - B₂ * spinVal t

theorem twoSpinHamiltonian_def (K B₁ B₂ : ℝ) (s t : ℤˣ) :
    twoSpinHamiltonian K B₁ B₂ s t =
      -K * (spinVal s * spinVal t) - B₁ * spinVal s - B₂ * spinVal t := rfl

/-- Partition function $Z = \sum_{s, t \in \{-1, +1\}} \exp(-\beta H(s, t))$ of the two-spin
Ising Gibbs distribution (`eq:two-spin-Gibbs`). -/
noncomputable def twoSpinGibbsPartition (β K B₁ B₂ : ℝ) : ℝ :=
  ∑ x : BinaryConfig 2, Real.exp (-β * twoSpinHamiltonian K B₁ B₂ (x 0) (x 1))

theorem twoSpinGibbsPartition_def (β K B₁ B₂ : ℝ) :
    twoSpinGibbsPartition β K B₁ B₂ =
      ∑ x : BinaryConfig 2, Real.exp (-β * twoSpinHamiltonian K B₁ B₂ (x 0) (x 1)) := rfl

theorem twoSpinGibbsPartition_pos (β K B₁ B₂ : ℝ) :
    0 < twoSpinGibbsPartition β K B₁ B₂ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Two-spin Ising Gibbs distribution
$p(s_1, s_2) = \frac{1}{Z} \exp[\beta K s_1 s_2 + \beta B_1 s_1 + \beta B_2 s_2]$
(`eq:two-spin-Gibbs`). -/
noncomputable def twoSpinGibbs (β K B₁ B₂ : ℝ) : PMF (BinaryConfig 2) :=
  mkPositiveTable
    (fun x => Real.exp (-β * twoSpinHamiltonian K B₁ B₂ (x 0) (x 1)) /
      twoSpinGibbsPartition β K B₁ B₂)
    (fun _ => div_pos (Real.exp_pos _) (twoSpinGibbsPartition_pos β K B₁ B₂))
    (by
      rw [← Finset.sum_div]
      exact div_self (twoSpinGibbsPartition_pos β K B₁ B₂).ne')

theorem twoSpinGibbs_def (β K B₁ B₂ : ℝ) :
    twoSpinGibbs β K B₁ B₂ =
      mkPositiveTable
        (fun x => Real.exp (-β * twoSpinHamiltonian K B₁ B₂ (x 0) (x 1)) /
          twoSpinGibbsPartition β K B₁ B₂)
        (fun _ => div_pos (Real.exp_pos _) (twoSpinGibbsPartition_pos β K B₁ B₂))
        (by
          rw [← Finset.sum_div]
          exact div_self (twoSpinGibbsPartition_pos β K B₁ B₂).ne') := rfl

@[simp]
theorem prob_twoSpinGibbs (β K B₁ B₂ : ℝ) (x : BinaryConfig 2) :
    prob (twoSpinGibbs β K B₁ B₂) x =
      Real.exp (-β * twoSpinHamiltonian K B₁ B₂ (x 0) (x 1)) /
        twoSpinGibbsPartition β K B₁ B₂ :=
  prob_mkPositiveTable _ _ _ x

theorem isPositiveTable_twoSpinGibbs (β K B₁ B₂ : ℝ) :
    IsPositiveTable (twoSpinGibbs β K B₁ B₂) :=
  isPositiveTable_mkPositiveTable _ _ _

private theorem higherOrderSet_two_eq_univ (S : HigherOrderSet 2) : S.1 = Finset.univ := by
  have hle : S.1.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ S.1
  have hcard : S.1.card = (Finset.univ : Finset (Fin 2)).card := by
    have hge := S.2
    simp only [Finset.card_univ, Fintype.card_fin] at hle hge ⊢
    omega
  exact Finset.eq_univ_of_card S.1 (by simpa using hcard)

private theorem higherOrderSet_two_univ :
    (Finset.univ : Finset (HigherOrderSet 2)) = {⟨Finset.univ, by decide⟩} := by
  ext S
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact Subtype.ext (higherOrderSet_two_eq_univ S)

private theorem twoSpin_exponent_eq (β K B₁ B₂ : ℝ) (x : BinaryConfig 2) :
    -β * twoSpinHamiltonian K B₁ B₂ (x 0) (x 1) =
      interactionPotential (fun _ : HigherOrderSet 2 => β * K) x +
        ∑ i : Fin 2, (if i = 0 then β * B₁ else β * B₂) * spinVal (x i) := by
  have hpot : interactionPotential (fun _ : HigherOrderSet 2 => β * K) x =
      β * K * (spinVal (x 0) * spinVal (x 1)) := by
    rw [interactionPotential_def, higherOrderSet_two_univ, Finset.sum_singleton]
    have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    change β * K * walshChar Finset.univ x = β * K * (spinVal (x 0) * spinVal (x 1))
    rw [walshChar_def, h01, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  have hfld : ∑ i : Fin 2, (if i = 0 then β * B₁ else β * B₂) * spinVal (x i) =
      β * B₁ * spinVal (x 0) + β * B₂ * spinVal (x 1) := by
    rw [Fin.sum_univ_two]
    simp
  rw [hpot, hfld, twoSpinHamiltonian_def]
  ring

/-- Identification of the two-spin Ising Gibbs distribution with `gibbsTable` under the dictionary
$J_{12} = \beta K$, $h_1 = \beta B_1$, $h_2 = \beta B_2$ (`eq:ising-dictionary`). -/
theorem twoSpinGibbs_eq_gibbsTable (β K B₁ B₂ : ℝ) :
    twoSpinGibbs β K B₁ B₂ =
      gibbsTable (interactionPotential fun _ : HigherOrderSet 2 => β * K)
        (fun i : Fin 2 => if i = 0 then β * B₁ else β * B₂) := by
  have hZ : twoSpinGibbsPartition β K B₁ B₂ =
      partitionFn (interactionPotential fun _ : HigherOrderSet 2 => β * K)
        (fun i : Fin 2 => if i = 0 then β * B₁ else β * B₂) := by
    rw [twoSpinGibbsPartition_def, partitionFn_def]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [twoSpin_exponent_eq]
  apply pmf_ext_prob
  intro x
  rw [prob_twoSpinGibbs, prob_gibbsTable, twoSpin_exponent_eq, hZ]

/-- Pairwise Walsh coefficient $J_{12} = \beta K$ of the two-spin Ising Gibbs distribution
(`eq:ising-dictionary`). -/
theorem walshCoeff_twoSpinGibbs_pair (β K B₁ B₂ : ℝ) :
    walshCoeff (twoSpinGibbs β K B₁ B₂) {0, 1} = β * K := by
  rw [twoSpinGibbs_eq_gibbsTable]
  exact walshCoeff_gibbsTable_higher _ _ ⟨{0, 1}, by decide⟩

/-- Pairwise Walsh coefficient at `Finset.univ` equals $\beta K$ (`eq:ising-dictionary`). -/
theorem walshCoeff_twoSpinGibbs_univ (β K B₁ B₂ : ℝ) :
    walshCoeff (twoSpinGibbs β K B₁ B₂) Finset.univ = β * K := by
  have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h01, walshCoeff_twoSpinGibbs_pair]

/-- Site-$0$ one-body Walsh coefficient $h_1 = \beta B_1$ of the two-spin Ising Gibbs distribution
(`eq:ising-dictionary`). -/
theorem walshCoeff_twoSpinGibbs_zero (β K B₁ B₂ : ℝ) :
    walshCoeff (twoSpinGibbs β K B₁ B₂) {0} = β * B₁ := by
  rw [twoSpinGibbs_eq_gibbsTable, walshCoeff_gibbsTable_singleton]
  simp

/-- Site-$1$ one-body Walsh coefficient $h_2 = \beta B_2$ of the two-spin Ising Gibbs distribution
(`eq:ising-dictionary`). -/
theorem walshCoeff_twoSpinGibbs_one (β K B₁ B₂ : ℝ) :
    walshCoeff (twoSpinGibbs β K B₁ B₂) {1} = β * B₂ := by
  rw [twoSpinGibbs_eq_gibbsTable, walshCoeff_gibbsTable_singleton]
  simp

/-- Cross-product odds ratio $\omega = \exp(4 \beta K)$ of the two-spin Ising Gibbs
distribution. -/
theorem oddsRatio_twoSpinGibbs (β K B₁ B₂ : ℝ) :
    oddsRatio (twoSpinGibbs β K B₁ B₂) = Real.exp (4 * β * K) := by
  have hp := isPositiveTable_twoSpinGibbs β K B₁ B₂
  have hlog : Real.log (oddsRatio (twoSpinGibbs β K B₁ B₂)) = 4 * β * K := by
    have h1 := walshCoeff_univ_two_eq hp
    rw [walshCoeff_twoSpinGibbs_univ] at h1
    linarith
  calc
    oddsRatio (twoSpinGibbs β K B₁ B₂)
        = Real.exp (Real.log (oddsRatio (twoSpinGibbs β K B₁ B₂))) :=
          (Real.exp_log (oddsRatio_pos hp)).symm
    _ = Real.exp (4 * β * K) := by rw [hlog]

/-! ### General $N$-spin Gibbs distribution and coupling/field dictionary -/

/-- General $N$-spin Hamiltonian
$H(x) = -\sum_{|S| \ge 2} K_S \prod_{i \in S} x_i - \sum_i B_i x_i$
(`eq:general-spin-Hamiltonian`). -/
def spinHamiltonian {N : ℕ} (K : HigherOrderSet N → ℝ) (B : Fin N → ℝ)
    (x : BinaryConfig N) : ℝ :=
  -interactionPotential K x - ∑ i : Fin N, B i * spinVal (x i)

theorem spinHamiltonian_def {N : ℕ} (K : HigherOrderSet N → ℝ) (B : Fin N → ℝ)
    (x : BinaryConfig N) :
    spinHamiltonian K B x = -interactionPotential K x - ∑ i : Fin N, B i * spinVal (x i) := rfl

/-- Product expansion of `spinHamiltonian`, displaying $\chi_S(x) = \prod_{i \in S} x_i$
explicitly (`eq:general-spin-Hamiltonian`). -/
theorem spinHamiltonian_eq_prod {N : ℕ} (K : HigherOrderSet N → ℝ) (B : Fin N → ℝ)
    (x : BinaryConfig N) :
    spinHamiltonian K B x =
      -(∑ S : HigherOrderSet N, K S * ∏ i ∈ S.1, spinVal (x i)) -
        ∑ i : Fin N, B i * spinVal (x i) := by
  simp [spinHamiltonian_def, interactionPotential_def, walshChar_def]

/-- Partition function $Z = \sum_{x \in \{-1, +1\}^N} \exp(-\beta H(x))$ of the general
$N$-spin Gibbs distribution (`eq:general-spin-Gibbs`). -/
noncomputable def spinGibbsPartition {N : ℕ} (β : ℝ) (K : HigherOrderSet N → ℝ)
    (B : Fin N → ℝ) : ℝ :=
  ∑ x : BinaryConfig N, Real.exp (-β * spinHamiltonian K B x)

theorem spinGibbsPartition_def {N : ℕ} (β : ℝ) (K : HigherOrderSet N → ℝ) (B : Fin N → ℝ) :
    spinGibbsPartition β K B = ∑ x : BinaryConfig N, Real.exp (-β * spinHamiltonian K B x) := rfl

theorem spinGibbsPartition_pos {N : ℕ} (β : ℝ) (K : HigherOrderSet N → ℝ) (B : Fin N → ℝ) :
    0 < spinGibbsPartition β K B :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- General $N$-spin Gibbs equilibrium distribution
$p(x) = \frac{1}{Z} \exp[-\beta H(x)]$ (`eq:general-spin-Gibbs`). -/
noncomputable def spinGibbsTable {N : ℕ} (β : ℝ) (K : HigherOrderSet N → ℝ)
    (B : Fin N → ℝ) : PMF (BinaryConfig N) :=
  mkPositiveTable
    (fun x => Real.exp (-β * spinHamiltonian K B x) / spinGibbsPartition β K B)
    (fun _ => div_pos (Real.exp_pos _) (spinGibbsPartition_pos β K B))
    (by
      rw [← Finset.sum_div]
      exact div_self (spinGibbsPartition_pos β K B).ne')

theorem spinGibbsTable_def {N : ℕ} (β : ℝ) (K : HigherOrderSet N → ℝ) (B : Fin N → ℝ) :
    spinGibbsTable β K B =
      mkPositiveTable
        (fun x => Real.exp (-β * spinHamiltonian K B x) / spinGibbsPartition β K B)
        (fun _ => div_pos (Real.exp_pos _) (spinGibbsPartition_pos β K B))
        (by
          rw [← Finset.sum_div]
          exact div_self (spinGibbsPartition_pos β K B).ne') := rfl

@[simp]
theorem prob_spinGibbsTable {N : ℕ} (β : ℝ) (K : HigherOrderSet N → ℝ) (B : Fin N → ℝ)
    (x : BinaryConfig N) :
    prob (spinGibbsTable β K B) x =
      Real.exp (-β * spinHamiltonian K B x) / spinGibbsPartition β K B :=
  prob_mkPositiveTable _ _ _ x

theorem isPositiveTable_spinGibbsTable {N : ℕ} (β : ℝ) (K : HigherOrderSet N → ℝ)
    (B : Fin N → ℝ) : IsPositiveTable (spinGibbsTable β K B) :=
  isPositiveTable_mkPositiveTable _ _ _

private theorem spin_exponent_eq {N : ℕ} (β : ℝ) (K : HigherOrderSet N → ℝ) (B : Fin N → ℝ)
    (x : BinaryConfig N) :
    -β * spinHamiltonian K B x =
      interactionPotential (fun S => β * K S) x + ∑ i : Fin N, (β * B i) * spinVal (x i) := by
  rw [spinHamiltonian_def, interactionPotential_def, interactionPotential_def]
  have h1 : β * ∑ S : HigherOrderSet N, K S * walshChar S.1 x =
      ∑ S : HigherOrderSet N, β * K S * walshChar S.1 x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  have h2 : β * ∑ i : Fin N, B i * spinVal (x i) =
      ∑ i : Fin N, (β * B i) * spinVal (x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  calc
    -β * (-∑ S : HigherOrderSet N, K S * walshChar S.1 x - ∑ i : Fin N, B i * spinVal (x i))
        = β * ∑ S : HigherOrderSet N, K S * walshChar S.1 x +
            β * ∑ i : Fin N, B i * spinVal (x i) := by ring
    _ = ∑ S : HigherOrderSet N, β * K S * walshChar S.1 x +
          ∑ i : Fin N, (β * B i) * spinVal (x i) := by rw [h1, h2]

/-- Identification of `spinGibbsTable` with `gibbsTable` under $J_S = \beta K_S$ and
$h_i = \beta B_i$ (`eq:gibbs-dictionary`). -/
theorem spinGibbsTable_eq_gibbsTable {N : ℕ} (β : ℝ) (K : HigherOrderSet N → ℝ)
    (B : Fin N → ℝ) :
    spinGibbsTable β K B =
      gibbsTable (interactionPotential fun S => β * K S) (fun i => β * B i) := by
  have hZ : spinGibbsPartition β K B =
      partitionFn (interactionPotential fun S => β * K S) (fun i => β * B i) := by
    rw [spinGibbsPartition_def, partitionFn_def]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [spin_exponent_eq]
  apply pmf_ext_prob
  intro x
  rw [prob_spinGibbsTable, prob_gibbsTable, spin_exponent_eq, hZ]

/-- Higher-order Walsh coefficients of `spinGibbsTable` satisfy $J_S = \beta K_S$
(`eq:gibbs-dictionary`). -/
theorem walshCoeff_spinGibbsTable_higher {N : ℕ} (β : ℝ) (K : HigherOrderSet N → ℝ)
    (B : Fin N → ℝ) (S : HigherOrderSet N) :
    walshCoeff (spinGibbsTable β K B) S.1 = β * K S := by
  rw [spinGibbsTable_eq_gibbsTable]
  exact walshCoeff_gibbsTable_higher (fun T => β * K T) (fun i => β * B i) S

/-- One-body Walsh coefficients of `spinGibbsTable` satisfy $h_i = \beta B_i$
(`eq:gibbs-dictionary`). -/
theorem walshCoeff_spinGibbsTable_singleton {N : ℕ} (β : ℝ) (K : HigherOrderSet N → ℝ)
    (B : Fin N → ℝ) (i : Fin N) :
    walshCoeff (spinGibbsTable β K B) {i} = β * B i := by
  rw [spinGibbsTable_eq_gibbsTable]
  exact walshCoeff_gibbsTable_singleton (fun T => β * K T) (fun j => β * B j) i

/-! ### Local magnetizations and statistical-mechanical readings of Sklar's theorem -/

/-- Local magnetization formula $m_i = \langle X_i \rangle = (+1) p_i(+1) + (-1) p_i(-1)$
(`eq:local-magnetization`). -/
theorem marginalMean_eq_localMagnetization {N : ℕ} (p : PMF (BinaryConfig N)) (i : Fin N) :
    marginalMean p i =
      1 * (p.map (· i) 1).toReal + (-1) * (p.map (· i) (-1)).toReal := by
  rw [marginalMean_eq_marginalProb_sub, marginalProb_def, marginalProb_def]
  ring

/-- Equivalence $(0, 1) \simeq (-1, 1)$ between strictly positive marginal probabilities $r_i$ and
local magnetizations $m_i = 2 r_i - 1$. -/
noncomputable def marginalPlusEquivMagnetization : Set.Ioo (0 : ℝ) 1 ≃ Set.Ioo (-1 : ℝ) 1 where
  toFun r := ⟨2 * (r : ℝ) - 1, by
    rcases r.2 with ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩⟩
  invFun m := ⟨(1 + (m : ℝ)) / 2, by
    rcases m.2 with ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩⟩
  left_inv r := by
    ext
    simp only
    ring
  right_inv m := by
    ext
    simp only
    ring

@[simp]
theorem marginalPlusEquivMagnetization_apply (r : Set.Ioo (0 : ℝ) 1) :
    (marginalPlusEquivMagnetization r : ℝ) = 2 * (r : ℝ) - 1 := rfl

@[simp]
theorem marginalPlusEquivMagnetization_symm_apply (m : Set.Ioo (-1 : ℝ) 1) :
    (marginalPlusEquivMagnetization.symm m : ℝ) = (1 + (m : ℝ)) / 2 := rfl

theorem marginal_map_eq_iff_marginalMean_eq {N : ℕ} (p q : PMF (BinaryConfig N)) (i : Fin N) :
    p.map (· i) = q.map (· i) ↔ marginalMean p i = marginalMean q i := by
  constructor
  · intro h
    rw [marginalMean_eq_localMagnetization, marginalMean_eq_localMagnetization, h]
  · intro hm
    have hr : marginalPlus p i = marginalPlus q i := by
      have hm' := hm
      rw [marginalMean_eq_two_mul_marginalPlus_sub_one,
        marginalMean_eq_two_mul_marginalPlus_sub_one] at hm'
      linarith
    ext s
    have h1 : marginalProb p i 1 = marginalProb q i 1 := hr
    have hneg1 : marginalProb p i (-1) = marginalProb q i (-1) := by
      rw [marginalProb_neg_one_eq_one_sub, marginalProb_neg_one_eq_one_sub, hr]
    rcases Int.units_eq_one_or s with rfl | rfl
    · have hof := congrArg ENNReal.ofReal h1
      rw [marginalProb_def, marginalProb_def,
        ENNReal.ofReal_toReal ((p.map (· i)).apply_ne_top 1),
        ENNReal.ofReal_toReal ((q.map (· i)).apply_ne_top 1)] at hof
      exact hof
    · have hof := congrArg ENNReal.ofReal hneg1
      rw [marginalProb_def, marginalProb_def,
        ENNReal.ofReal_toReal ((p.map (· i)).apply_ne_top (-1)),
        ENNReal.ofReal_toReal ((q.map (· i)).apply_ne_top (-1))] at hof
      exact hof

/-- Statistical-mechanical reading of Theorem 4.1: given any higher-order couplings
$J = \{J_S : |S| \ge 2\}$ and local magnetizations $m \in (-1, 1)^N$, there exists a unique
strictly positive Gibbs distribution realizing them. -/
theorem existsUnique_gibbs_of_couplings_magnetization {N : ℕ}
    (J : HigherOrderSet N → ℝ) (m : Fin N → Set.Ioo (-1 : ℝ) 1) :
    ∃! p : PMF (BinaryConfig N),
      IsPositiveTable p ∧
        (∀ i : Fin N, marginalMean p i = (m i : ℝ)) ∧
        (∀ S : HigherOrderSet N, walshCoeff p S.1 = J S) := by
  let r : Fin N → Set.Ioo (0 : ℝ) 1 := fun i => marginalPlusEquivMagnetization.symm (m i)
  obtain ⟨p, ⟨hp_pos, hp_r, hp_J⟩, hp_uniq⟩ := positive_binary_sklar_walsh J r
  have hm_iff : ∀ (q : PMF (BinaryConfig N)) (i : Fin N),
      marginalMean q i = (m i : ℝ) ↔ marginalPlus q i = (r i : ℝ) := by
    intro q i
    rw [marginalMean_eq_two_mul_marginalPlus_sub_one]
    dsimp [r]
    constructor <;> intro h <;> linarith
  refine ⟨p, ⟨hp_pos, fun i => (hm_iff p i).2 (hp_r i), hp_J⟩, ?_⟩
  rintro q ⟨hq_pos, hq_m, hq_J⟩
  exact hp_uniq q ⟨hq_pos, fun i => (hm_iff q i).1 (hq_m i), hq_J⟩

/-- Spin-Hamiltonian version of `existsUnique_gibbs_of_couplings_magnetization` at nonzero
inverse temperature $\beta \neq 0$: given couplings $K$ and magnetizations $m \in (-1, 1)^N$,
there exists a unique Gibbs equilibrium distribution `spinGibbsTable β K B` realizing $m$. -/
theorem existsUnique_spinGibbs_of_couplings_magnetization {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (K : HigherOrderSet N → ℝ) (m : Fin N → Set.Ioo (-1 : ℝ) 1) :
    ∃! p : PMF (BinaryConfig N),
      (∃ B : Fin N → ℝ, p = spinGibbsTable β K B) ∧
        ∀ i : Fin N, marginalMean p i = (m i : ℝ) := by
  let J : HigherOrderSet N → ℝ := fun S => β * K S
  obtain ⟨p, ⟨hp_pos, hp_m, hp_J⟩, hp_uniq⟩ :=
    existsUnique_gibbs_of_couplings_magnetization J m
  let B : Fin N → ℝ := fun i => walshCoeff p {i} / β
  have hp_eq : p = spinGibbsTable β K B := by
    have hp_gibbs : p = gibbsTable (interactionPotential J) (fun i => walshCoeff p {i}) :=
      eq_gibbsTable_of_higherOrder hp_pos J hp_J
    rw [spinGibbsTable_eq_gibbsTable]
    have hB : (fun i => β * B i) = fun i => walshCoeff p {i} := by
      ext i
      dsimp [B]
      exact mul_div_cancel₀ _ hβ
    rw [hB]
    exact hp_gibbs
  refine ⟨p, ⟨⟨B, hp_eq⟩, hp_m⟩, ?_⟩
  rintro q ⟨⟨B', rfl⟩, hq_m⟩
  exact hp_uniq _ ⟨isPositiveTable_spinGibbsTable β K B', hq_m,
    fun S => walshCoeff_spinGibbsTable_higher β K B' S⟩

/-- For any fixed higher-order potential $R$ and target local magnetizations $m \in (-1, 1)^N$,
there exists a unique collection of natural parameters (external fields) $h \in \mathbb{R}^N$ for
which `gibbsTable R h` realizes $m$. -/
theorem existsUnique_externalFields_of_magnetization {N : ℕ}
    (R : BinaryConfig N → ℝ) (m : Fin N → Set.Ioo (-1 : ℝ) 1) :
    ∃! h : Fin N → ℝ, ∀ i : Fin N, marginalMean (gibbsTable R h) i = (m i : ℝ) := by
  obtain ⟨hStar, hhStar⟩ := marginalMean_gibbsTable_surjective R fun i => (m i).2
  refine ⟨hStar, fun i => congrFun hhStar i, ?_⟩
  intro h hh
  have heq : marginalMean (gibbsTable R h) = marginalMean (gibbsTable R hStar) := by
    ext i
    rw [hh i, hhStar]
  exact marginalMean_gibbsTable_injective R heq

/-- Spin-Hamiltonian version of `existsUnique_externalFields_of_magnetization` at nonzero inverse
temperature $\beta \neq 0$: given couplings $K$ and magnetizations $m \in (-1, 1)^N$, there
exists a unique collection of local external fields $B \in \mathbb{R}^N$ for which
`spinGibbsTable β K B` realizes $m$. -/
theorem existsUnique_localFields_spinGibbs_of_magnetization {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (K : HigherOrderSet N → ℝ) (m : Fin N → Set.Ioo (-1 : ℝ) 1) :
    ∃! B : Fin N → ℝ, ∀ i : Fin N, marginalMean (spinGibbsTable β K B) i = (m i : ℝ) := by
  let R : BinaryConfig N → ℝ := interactionPotential fun S => β * K S
  obtain ⟨hStar, hhStar, huniq⟩ := existsUnique_externalFields_of_magnetization R m
  let BStar : Fin N → ℝ := fun i => hStar i / β
  have hBStar_mul : (fun i => β * BStar i) = hStar := by
    ext i
    dsimp [BStar]
    exact mul_div_cancel₀ _ hβ
  refine ⟨BStar, fun i => ?_, ?_⟩
  · rw [spinGibbsTable_eq_gibbsTable, hBStar_mul]
    exact hhStar i
  · intro B hB
    have hmul : (fun i => β * B i) = hStar := by
      refine huniq (fun i => β * B i) fun i => ?_
      rw [← spinGibbsTable_eq_gibbsTable]
      exact hB i
    ext i
    have hi := congrFun hmul i
    dsimp [BStar]
    field_simp [hβ]
    linarith

/-! ### Zero magnetization, uniform-margin representative, and $m = 0 \not\Rightarrow h = 0$ -/

/-- A binary spin has zero magnetization if and only if its one-body marginal is uniform
($r_i = \frac{1}{2}$). -/
theorem marginalMean_eq_zero_iff_marginalPlus_eq_half {N : ℕ}
    (p : PMF (BinaryConfig N)) (i : Fin N) :
    marginalMean p i = 0 ↔ marginalPlus p i = 1 / 2 := by
  rw [marginalMean_eq_two_mul_marginalPlus_sub_one]
  constructor <;> intro h <;> linarith

/-- For any fixed higher-order potential $R$, there exists a unique external-field vector
$h^\star \in \mathbb{R}^N$ for which all local magnetizations vanish simultaneously. -/
theorem existsUnique_zero_magnetization_fields {N : ℕ} (R : BinaryConfig N → ℝ) :
    ∃! hStar : Fin N → ℝ, ∀ i : Fin N, marginalMean (gibbsTable R hStar) i = 0 :=
  existsUnique_externalFields_of_magnetization R fun _ => ⟨0, by norm_num, by norm_num⟩

/-- When $R = \sum_{|S| \ge 2} J_S \chi_S$ and $h^\star$ produces zero local magnetizations,
`gibbsTable R hStar` coincides with the canonical uniform-margin representative
$\gamma_{\mathcal{N}}$ associated to $J$. -/
theorem gibbsTable_zero_magnetization_eq_uniformMarginalRep {N : ℕ}
    (J : HigherOrderSet N → ℝ) {hStar : Fin N → ℝ}
    (hh : ∀ i : Fin N, marginalMean (gibbsTable (interactionPotential J) hStar) i = 0) :
    gibbsTable (interactionPotential J) hStar =
      uniformMarginalRep ((dependenceNucleus_equiv_higherOrder N).symm J) := by
  let p : PMF (BinaryConfig N) := gibbsTable (interactionPotential J) hStar
  have hp : IsPositiveTable p := isPositiveTable_gibbsTable _ _
  let ν : DependenceNucleus N := (dependenceNucleus_equiv_higherOrder N).symm J
  have hnuc : nucleusOf p hp = ν := by
    apply (dependenceNucleus_equiv_higherOrder N).injective
    ext S
    rw [dependenceNucleus_equiv_higherOrder_apply]
    have h1 : dependenceNucleus_equiv_higherOrder N ν S = J S := by
      dsimp [ν]
      rw [(dependenceNucleus_equiv_higherOrder N).apply_symm_apply J]
    rw [h1]
    exact walshCoeff_gibbsTable_higher J hStar S
  have hunif : ∀ i : Fin N, marginalPlus p i = 1 / 2 := fun i =>
    (marginalMean_eq_zero_iff_marginalPlus_eq_half p i).1 (hh i)
  exact eq_uniformMarginalRep_of_uniform_margin ν hp hnuc hunif

private theorem config3_eq_iff (s₁ t₁ u₁ s₂ t₂ u₂ : ℤˣ) :
    config3 s₁ t₁ u₁ = config3 s₂ t₂ u₂ ↔ s₁ = s₂ ∧ t₁ = t₂ ∧ u₁ = u₂ := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private theorem config3_eta (x : BinaryConfig 3) : config3 (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

private theorem sum_binaryConfig3 (f : BinaryConfig 3 → ℝ) :
    ∑ x : BinaryConfig 3, f x =
      f (config3 1 1 1) + f (config3 (-1) (-1) 1) +
        f (config3 1 (-1) 1) + f (config3 (-1) 1 1) +
        f (config3 1 1 (-1)) + f (config3 1 (-1) (-1)) +
        f (config3 (-1) 1 (-1)) + f (config3 (-1) (-1) (-1)) := by
  have huniv : (Finset.univ : Finset (BinaryConfig 3)) =
      {config3 1 1 1, config3 (-1) (-1) 1, config3 1 (-1) 1, config3 (-1) 1 1,
        config3 1 1 (-1), config3 1 (-1) (-1), config3 (-1) 1 (-1), config3 (-1) (-1) (-1)} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rw [← config3_eta x]
    rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (x 2) with h2 | h2 <;>
      simp [h0, h1, h2]
  rw [huniv]
  repeat rw [Finset.sum_insert (by simp [config3_eq_iff])]
  rw [Finset.sum_singleton]
  ring

private noncomputable def zeroMagWitnessWeight (x : BinaryConfig 3) : ℝ :=
  if x 2 = 1 then (if x 0 = x 1 then 3 / 16 else 1 / 16) else 1 / 8

private theorem zeroMagWitnessWeight_pos (x : BinaryConfig 3) :
    0 < zeroMagWitnessWeight x := by
  dsimp [zeroMagWitnessWeight]
  split_ifs <;> norm_num

private theorem sum_zeroMagWitnessWeight : ∑ x : BinaryConfig 3, zeroMagWitnessWeight x = 1 := by
  rw [sum_binaryConfig3]
  simp only [zeroMagWitnessWeight, config3_zero, config3_one, config3_two]
  norm_num

private noncomputable def zeroMagWitness : PMF (BinaryConfig 3) :=
  mkPositiveTable zeroMagWitnessWeight zeroMagWitnessWeight_pos sum_zeroMagWitnessWeight

private theorem zeroMagWitness_marginalMean (i : Fin 3) :
    marginalMean zeroMagWitness i = 0 := by
  classical
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  have h2 : (-1 : ℤˣ) ≠ 1 := by decide
  rw [marginalMean_eq_zero_iff_marginalPlus_eq_half, marginalPlus_eq_sum, Finset.sum_filter,
    sum_binaryConfig3]
  fin_cases i <;>
    simp only [zeroMagWitness, prob_mkPositiveTable, zeroMagWitnessWeight,
      config3_zero, config3_one, config3_two, h1, h2, ↓reduceIte] <;>
    norm_num

private theorem zeroMagWitness_walshCoeff_two :
    walshCoeff zeroMagWitness {2} = (1 / 4) * Real.log (3 / 4) := by
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  have h2 : (-1 : ℤˣ) ≠ 1 := by decide
  rw [walshCoeff_def, sum_binaryConfig3]
  simp only [walshChar_singleton, zeroMagWitness, prob_mkPositiveTable, zeroMagWitnessWeight,
    config3_zero, config3_one, config3_two, spinVal_one, spinVal_neg_one, h1, h2, ↓reduceIte]
  have hlog : Real.log (3 / 16) + Real.log (1 / 16) - 2 * Real.log (1 / 8) =
      Real.log (3 / 4) := by
    rw [two_mul, ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num)]
    congr 1
    norm_num
  linarith

/-- Concrete $3$-spin counterexample proving $m = 0 \not\Rightarrow h = 0$: vanishing local
magnetizations at every site do not imply vanishing external fields. -/
theorem exists_zero_magnetization_nonzero_field :
    ∃ (J : HigherOrderSet 3 → ℝ) (h : Fin 3 → ℝ),
      (∀ i : Fin 3, marginalMean (gibbsTable (interactionPotential J) h) i = 0) ∧ h ≠ 0 := by
  let hp : IsPositiveTable zeroMagWitness :=
    isPositiveTable_mkPositiveTable zeroMagWitnessWeight zeroMagWitnessWeight_pos
      sum_zeroMagWitnessWeight
  let J : HigherOrderSet 3 → ℝ := fun S => walshCoeff zeroMagWitness S.1
  let h : Fin 3 → ℝ := fun i => walshCoeff zeroMagWitness {i}
  have heq : zeroMagWitness = gibbsTable (interactionPotential J) h :=
    eq_gibbsTable_of_higherOrder hp J fun _ => rfl
  refine ⟨J, h, fun i => ?_, ?_⟩
  · rw [← heq]
    exact zeroMagWitness_marginalMean i
  · intro h0
    have h2 : h 2 = 0 := congrFun h0 2
    dsimp [h] at h2
    rw [zeroMagWitness_walshCoeff_two] at h2
    have hlog_ne : Real.log (3 / 4) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    exact hlog_ne (by linarith)

/-! ### Two-point correlations, covariances, and dependence-nucleus distinction -/

/-- Two-point spin correlation function $\langle X_i X_j \rangle_p = \mathbb{E}_p[X_i X_j]$. -/
noncomputable def twoPointCorr {N : ℕ} (p : PMF (BinaryConfig N)) (i j : Fin N) : ℝ :=
  ∑ x : BinaryConfig N, spinVal (x i) * spinVal (x j) * prob p x

theorem twoPointCorr_def {N : ℕ} (p : PMF (BinaryConfig N)) (i j : Fin N) :
    twoPointCorr p i j = ∑ x : BinaryConfig N, spinVal (x i) * spinVal (x j) * prob p x := rfl

/-- Relation $\mathrm{Cov}_p(X_i, X_j) = \langle X_i X_j \rangle_p - m_i(p) m_j(p)$ between spin
covariance and two-point correlation. -/
theorem covSpin_eq_twoPointCorr_sub_mul {N : ℕ} (p : PMF (BinaryConfig N)) (i j : Fin N) :
    covSpin p i j = twoPointCorr p i j - marginalMean p i * marginalMean p j :=
  covSpin_eq_sum_mul_sub p i j

private noncomputable def skewedExampleTable2x2 : PMF (BinaryConfig 2) :=
  mkTable2x2 (4 / 7) (1 / 7) (1 / 7) (1 / 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem twoPointCorr_two (p : PMF (BinaryConfig 2)) :
    twoPointCorr p 0 1 = pPP p - pPM p - pMP p + pMM p := by
  rw [twoPointCorr_def, sum_binaryConfig2]
  simp only [config2_zero, config2_one, spinVal_one, spinVal_neg_one,
    pPP_def, pPM_def, pMP_def, pMM_def]
  ring

private theorem marginalMean_zero_two (p : PMF (BinaryConfig 2)) :
    marginalMean p 0 = pPP p + pPM p - pMP p - pMM p := by
  rw [marginalMean_eq_two_mul_marginalPlus_sub_one, marginalPlus_zero_eq]
  linarith [sum_four_cells p]

private theorem marginalMean_one_two (p : PMF (BinaryConfig 2)) :
    marginalMean p 1 = pPP p - pPM p + pMP p - pMM p := by
  rw [marginalMean_eq_two_mul_marginalPlus_sub_one, marginalPlus_one_eq]
  linarith [sum_four_cells p]

/-- Explicit $2$-spin counterexample demonstrating that two distributions with the same dependence
nucleus (same higher-order couplings $J_S$) can have distinct two-point correlations
$\langle X_0 X_1 \rangle$ and distinct covariances $\mathrm{Cov}(X_0, X_1)$. -/
theorem exists_same_nucleus_different_twoPointCorr_and_covSpin :
    ∃ (p q : PMF (BinaryConfig 2)) (hp : IsPositiveTable p) (hq : IsPositiveTable q),
      nucleusOf p hp = nucleusOf q hq ∧
        (∀ S : HigherOrderSet 2, walshCoeff p S.1 = walshCoeff q S.1) ∧
        twoPointCorr p 0 1 ≠ twoPointCorr q 0 1 ∧
        covSpin p 0 1 ≠ covSpin q 0 1 := by
  let p := skewedExampleTable2x2
  let q := exampleUniformRep2x2
  have hp : IsPositiveTable p := isPositiveTable_mkTable2x2 _ _ _ _ _ _ _ _ _
  have hq : IsPositiveTable q := exampleTable2x2_properties.2.2.2.2.1
  have hωp : oddsRatio p = 4 := by
    rw [oddsRatio_def]
    dsimp [p, skewedExampleTable2x2]
    simp only [pPP_mkTable2x2, pPM_mkTable2x2, pMP_mkTable2x2, pMM_mkTable2x2]
    norm_num
  have hωq : oddsRatio q = 4 := exampleTable2x2_properties.2.2.2.2.2.2.2.1
  have hrel : LocalReweightRel p q :=
    (localReweightRel_iff_oddsRatio_eq hp hq).2 (hωp.trans hωq.symm)
  have hnuc : nucleusOf p hp = nucleusOf q hq := (nucleusOf_eq_iff hp hq).2 hrel
  have hJ : ∀ S : HigherOrderSet 2, walshCoeff p S.1 = walshCoeff q S.1 := fun S =>
    (complete_loglinear_coordinates hp hq).1 hrel S.1 S.2
  have hcorr_p : twoPointCorr p 0 1 = 3 / 7 := by
    rw [twoPointCorr_two]
    dsimp [p, skewedExampleTable2x2]
    simp only [pPP_mkTable2x2, pPM_mkTable2x2, pMP_mkTable2x2, pMM_mkTable2x2]
    norm_num
  have hq_m0 : marginalPlus q 0 = 1 / 2 := exampleTable2x2_properties.2.2.2.2.2.1
  have hq_m1 : marginalPlus q 1 = 1 / 2 := exampleTable2x2_properties.2.2.2.2.2.2.1
  have hq_cells : pPP q = 1 / 3 ∧ pPM q = 1 / 6 ∧ pMP q = 1 / 6 ∧ pMM q = 1 / 3 := by
    have h0 : pPP q + pPM q = 1 / 2 := by rw [← marginalPlus_zero_eq, hq_m0]
    have h1 : pPP q + pMP q = 1 / 2 := by rw [← marginalPlus_one_eq, hq_m1]
    have hsum := sum_four_cells q
    have hPM_pos : 0 < pPM q := hq.prob_pos _
    have hMP_pos : 0 < pMP q := hq.prob_pos _
    have hωq' := hωq
    rw [oddsRatio_def] at hωq'
    have hcross : pPP q * pMM q = 4 * (pPM q * pMP q) := by
      have hden : pPM q * pMP q ≠ 0 := (mul_pos hPM_pos hMP_pos).ne'
      field_simp [hden] at hωq'
      linarith
    have hprod : (1 - 3 * pPP q) * (1 - pPP q) = 0 := by nlinarith
    have h1_sub : 1 - pPP q ≠ 0 := by linarith
    have hpPP : pPP q = 1 / 3 := by
      have hfac := (mul_eq_zero.1 hprod).resolve_right h1_sub
      linarith
    refine ⟨hpPP, by linarith, by linarith, by linarith⟩
  have hcorr_q : twoPointCorr q 0 1 = 1 / 3 := by
    rw [twoPointCorr_two, hq_cells.1, hq_cells.2.1, hq_cells.2.2.1, hq_cells.2.2.2]
    norm_num
  have hcov_p : covSpin p 0 1 = 12 / 49 := by
    rw [covSpin_eq_twoPointCorr_sub_mul, hcorr_p, marginalMean_zero_two, marginalMean_one_two]
    dsimp [p, skewedExampleTable2x2]
    simp only [pPP_mkTable2x2, pPM_mkTable2x2, pMP_mkTable2x2, pMM_mkTable2x2]
    norm_num
  have hcov_q : covSpin q 0 1 = 1 / 3 := by
    rw [covSpin_eq_twoPointCorr_sub_mul, hcorr_q,
      marginalMean_eq_two_mul_marginalPlus_sub_one, marginalMean_eq_two_mul_marginalPlus_sub_one,
      hq_m0, hq_m1]
    norm_num
  refine ⟨p, q, hp, hq, hnuc, hJ, ?_, ?_⟩
  · rw [hcorr_p, hcorr_q]; norm_num
  · rw [hcov_p, hcov_q]; norm_num

/-- Varying local external fields $h_1, h_2$ at fixed higher-order couplings $J$ changes the
two-point correlation $\langle X_0 X_1 \rangle$ and covariance $\mathrm{Cov}(X_0, X_1)$ in
general. -/
theorem exists_same_couplings_different_twoPointCorr_and_covSpin :
    ∃ (J : HigherOrderSet 2 → ℝ) (h₁ h₂ : Fin 2 → ℝ),
      twoPointCorr (gibbsTable (interactionPotential J) h₁) 0 1 ≠
          twoPointCorr (gibbsTable (interactionPotential J) h₂) 0 1 ∧
        covSpin (gibbsTable (interactionPotential J) h₁) 0 1 ≠
          covSpin (gibbsTable (interactionPotential J) h₂) 0 1 := by
  obtain ⟨p, q, hp, hq, _, hJ, hcorr, hcov⟩ :=
    exists_same_nucleus_different_twoPointCorr_and_covSpin
  let J : HigherOrderSet 2 → ℝ := fun S => walshCoeff p S.1
  let h₁ : Fin 2 → ℝ := fun i => walshCoeff p {i}
  let h₂ : Fin 2 → ℝ := fun i => walshCoeff q {i}
  have hp_eq : p = gibbsTable (interactionPotential J) h₁ :=
    eq_gibbsTable_of_higherOrder hp J fun _ => rfl
  have hq_eq : q = gibbsTable (interactionPotential J) h₂ :=
    eq_gibbsTable_of_higherOrder hq J fun S => (hJ S).symm
  refine ⟨J, h₁, h₂, ?_, ?_⟩
  · rwa [← hp_eq, ← hq_eq]
  · rwa [← hp_eq, ← hq_eq]

end Papers.arxiv_2610_12805
