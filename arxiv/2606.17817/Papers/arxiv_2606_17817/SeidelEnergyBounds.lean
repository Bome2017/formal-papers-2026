module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Shib Sankar Saha,
   "Characterizing uniform hypergraphs via Seidel matrix and Seidel energy", arXiv:2606.17817 (v1),
   https://arxiv.org/abs/2606.17817v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_17817/README.md.
-/

public import Papers.arxiv_2606_17817.FrobeniusNorm

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Lower and Upper Bounds for the Seidel Energy of Uniform Hypergraphs

This module formalizes Subsection 3.3 (`DM.tex` lines 362–507) of *Characterizing uniform
hypergraphs via Seidel matrix and Seidel energy* by Alexander Guterman and Shib Sankar Saha
(`arXiv:2606.17817v1`, `DM.tex`) under standard Lean axioms.

## Main declarations

- **Two-sided finite $\ell_p$ norm comparison**:
  `lp_norm_le`, `lp_norm_le_card_rpow_mul`, `lp_norm_le_and_le_card_rpow_mul`.
- **Spectral Parseval identity and Frobenius–Seidel energy sandwich**:
  `frobenius_norm_sq_hypergraphSeidelMatrix_eq_sum_sq_eigenvalues`,
  `frobenius_norm_sq_seidelMatrix_eq_sum_sq_seidelEigenvalues`,
  `frobenius_norm_hypergraphSeidelMatrix_le_energy`,
  `hypergraphSeidelEnergy_le_sqrt_card_mul_frobenius_norm`,
  `hypergraphSeidelEnergy_frobenius_sandwich`, `frobenius_norm_seidelMatrix_le_seidelEnergy`,
  `seidelEnergy_le_sqrt_card_mul_frobenius_norm`, `seidelEnergy_frobenius_sandwich`.
- **Upper, lower, and linear-hypergraph Seidel energy bounds**:
  `seidelEnergy_le_upper_bound`, `sqrt_card_mul_sub_one_le_seidelEnergy`,
  `isLinearUniform_of_seidelEnergy_eq_sqrt`, `seidelEnergy_bounds_of_isLinearUniform`,
  `seidelEnergy_min_and_linear_bounds`, `linear_seidelEnergy_upper_lt_general_upper`,
  `seidelEnergy_lt_general_upper_of_isLinearUniform`.

## Source correspondence

- Lemma 3.7 (`\label{200}`, `DM.tex` lines 368–374):
  `lp_norm_le`, `lp_norm_le_card_rpow_mul`, `lp_norm_le_and_le_card_rpow_mul`.
- Lemma 3.8 (`\label{lem:sand}`, `DM.tex` lines 377–400):
  `frobenius_norm_sq_hypergraphSeidelMatrix_eq_sum_sq_eigenvalues`,
  `frobenius_norm_sq_seidelMatrix_eq_sum_sq_seidelEigenvalues`,
  `frobenius_norm_hypergraphSeidelMatrix_le_energy`,
  `hypergraphSeidelEnergy_le_sqrt_card_mul_frobenius_norm`,
  `hypergraphSeidelEnergy_frobenius_sandwich`, `frobenius_norm_seidelMatrix_le_seidelEnergy`,
  `seidelEnergy_le_sqrt_card_mul_frobenius_norm`, `seidelEnergy_frobenius_sandwich`.
- Theorem 3.9 (`\label{thm:seidel_upper}`, `DM.tex` lines 404–428):
  `seidelEnergy_le_upper_bound`.
- Theorem 3.10 (`\label{thm:min-proper}`, `DM.tex` lines 432–502):
  `sqrt_card_mul_sub_one_le_seidelEnergy`, `isLinearUniform_of_seidelEnergy_eq_sqrt`,
  `seidelEnergy_bounds_of_isLinearUniform`, `seidelEnergy_min_and_linear_bounds`.
- Remark 3.11 (`DM.tex` lines 504–506):
  `linear_seidelEnergy_upper_lt_general_upper`,
  `seidelEnergy_lt_general_upper_of_isLinearUniform`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_17817

open Finset TauCeti
open scoped Matrix Polynomial ENNReal Matrix.Norms.Frobenius Hypergraph

/-! ### 1. Finite $\ell_p$ Norm Comparison -/

section LpComparison

private lemma sum_rpow_le_rpow_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ} {q : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hq : 1 ≤ q) :
    ∑ i ∈ s, f i ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Real.zero_rpow (by linarith)]
  | insert a t hat ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    calc f a ^ q + ∑ i ∈ t, f i ^ q
        ≤ f a ^ q + (∑ i ∈ t, f i) ^ q := add_le_add_right (ih hft) _
      _ ≤ (f a + ∑ i ∈ t, f i) ^ q := Real.add_rpow_le_rpow_add hfa (Finset.sum_nonneg hft) hq

/-- Monotonicity of finite $\ell_p$ norms: for $1 \le p_1 < p_2 < \infty$,
$\|x\|_{p_2} \le \|x\|_{p_1}$. -/
theorem lp_norm_le {E ι : Type*} [SeminormedAddCommGroup E] [Fintype ι] {p₁ p₂ : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ < p₂) (x : ι → E) :
    ‖WithLp.toLp (ENNReal.ofReal p₂) x‖ ≤ ‖WithLp.toLp (ENNReal.ofReal p₁) x‖ := by
  have hp₁_pos : 0 < p₁ := lt_of_lt_of_le zero_lt_one hp₁
  have hp₂_pos : 0 < p₂ := hp₁_pos.trans hp₁₂
  have hto₁ : (ENNReal.ofReal p₁).toReal = p₁ := ENNReal.toReal_ofReal hp₁_pos.le
  have hto₂ : (ENNReal.ofReal p₂).toReal = p₂ := ENNReal.toReal_ofReal hp₂_pos.le
  rw [PiLp.norm_eq_sum (by rw [hto₂]; exact hp₂_pos),
    PiLp.norm_eq_sum (by rw [hto₁]; exact hp₁_pos), hto₁, hto₂]
  have hq : 1 ≤ p₂ / p₁ := (one_le_div hp₁_pos).mpr hp₁₂.le
  have hrew : (∑ i : ι, ‖x i‖ ^ p₂) = ∑ i : ι, (‖x i‖ ^ p₁) ^ (p₂ / p₁) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (norm_nonneg (x i)), mul_div_cancel₀ _ hp₁_pos.ne']
  have hsum_le : ∑ i : ι, ‖x i‖ ^ p₂ ≤ (∑ i : ι, ‖x i‖ ^ p₁) ^ (p₂ / p₁) := by
    rw [hrew]
    exact sum_rpow_le_rpow_sum_of_nonneg Finset.univ
      (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p₁) hq
  calc (∑ i : ι, ‖x i‖ ^ p₂) ^ (1 / p₂)
      ≤ ((∑ i : ι, ‖x i‖ ^ p₁) ^ (p₂ / p₁)) ^ (1 / p₂) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p₂)
          hsum_le (by positivity)
    _ = (∑ i : ι, ‖x i‖ ^ p₁) ^ (1 / p₁) := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p₁)]
        congr 1; field_simp

/-- Reverse Hölder bound between finite $\ell_p$ norms: for $1 \le p_1 < p_2 < \infty$,
$\|x\|_{p_1} \le |\iota|^{1/p_1 - 1/p_2} \|x\|_{p_2}$. -/
theorem lp_norm_le_card_rpow_mul {E ι : Type*} [SeminormedAddCommGroup E] [Fintype ι] {p₁ p₂ : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ < p₂) (x : ι → E) :
    ‖WithLp.toLp (ENNReal.ofReal p₁) x‖ ≤
      (Fintype.card ι : ℝ) ^ (1 / p₁ - 1 / p₂) * ‖WithLp.toLp (ENNReal.ofReal p₂) x‖ := by
  have hp₁_pos : 0 < p₁ := lt_of_lt_of_le zero_lt_one hp₁
  have hp₂_pos : 0 < p₂ := hp₁_pos.trans hp₁₂
  have hto₁ : (ENNReal.ofReal p₁).toReal = p₁ := ENNReal.toReal_ofReal hp₁_pos.le
  have hto₂ : (ENNReal.ofReal p₂).toReal = p₂ := ENNReal.toReal_ofReal hp₂_pos.le
  rw [PiLp.norm_eq_sum (by rw [hto₁]; exact hp₁_pos),
    PiLp.norm_eq_sum (by rw [hto₂]; exact hp₂_pos), hto₁, hto₂]
  have hq : 1 ≤ p₂ / p₁ := (one_le_div hp₁_pos).mpr hp₁₂.le
  have hholder := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hq
    (f := fun i : ι ↦ ‖x i‖ ^ p₁) (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p₁)
  have hrew : (∑ i : ι, (‖x i‖ ^ p₁) ^ (p₂ / p₁)) = ∑ i : ι, ‖x i‖ ^ p₂ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (norm_nonneg (x i)), mul_div_cancel₀ _ hp₁_pos.ne']
  rw [Finset.card_univ, hrew] at hholder
  have hs₁ : 0 ≤ ∑ i : ι, ‖x i‖ ^ p₁ :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p₁
  have hs₂ : 0 ≤ ∑ i : ι, ‖x i‖ ^ p₂ :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p₂
  calc (∑ i : ι, ‖x i‖ ^ p₁) ^ (1 / p₁)
      = ((∑ i : ι, ‖x i‖ ^ p₁) ^ (p₂ / p₁)) ^ (1 / p₂) := by
        rw [← Real.rpow_mul hs₁]; congr 1; field_simp
    _ ≤ ((Fintype.card ι : ℝ) ^ (p₂ / p₁ - 1) * ∑ i : ι, ‖x i‖ ^ p₂) ^ (1 / p₂) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hs₁ _) hholder (by positivity)
    _ = (Fintype.card ι : ℝ) ^ (1 / p₁ - 1 / p₂) * (∑ i : ι, ‖x i‖ ^ p₂) ^ (1 / p₂) := by
        rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hs₂,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 2; field_simp

/-- **Two-sided finite $\ell_p$ norm comparison**: for $1 \le p_1 < p_2 < \infty$ and any vector
`x : ι → E` over a finite index type `ι`,
$\|x\|_{p_2} \le \|x\|_{p_1} \le |\iota|^{1/p_1 - 1/p_2} \|x\|_{p_2}$. -/
theorem lp_norm_le_and_le_card_rpow_mul {E ι : Type*} [SeminormedAddCommGroup E] [Fintype ι]
    {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ < p₂) (x : ι → E) :
    ‖WithLp.toLp (ENNReal.ofReal p₂) x‖ ≤ ‖WithLp.toLp (ENNReal.ofReal p₁) x‖ ∧
      ‖WithLp.toLp (ENNReal.ofReal p₁) x‖ ≤
        (Fintype.card ι : ℝ) ^ (1 / p₁ - 1 / p₂) * ‖WithLp.toLp (ENNReal.ofReal p₂) x‖ :=
  ⟨lp_norm_le hp₁ hp₁₂ x, lp_norm_le_card_rpow_mul hp₁ hp₁₂ x⟩

end LpComparison

/-! ### 2. Frobenius–Seidel Energy Sandwich -/

section FrobeniusEnergySandwich

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spectral Parseval identity for the Seidel matrix of a finite set-based hypergraph:
$\|\mathcal{S}(\mathcal{H})\|_F^2 = \sum_{i=1}^n \rho_i(\mathcal{H})^2$. -/
theorem frobenius_norm_sq_hypergraphSeidelMatrix_eq_sum_sq_eigenvalues (H : Hypergraph V) :
    ‖hypergraphSeidelMatrix H ℝ‖ ^ 2 =
      ∑ i : Fin (Fintype.card V), hypergraphSeidelEigenvalues H i ^ 2 := by
  let hS := isHermitian_hypergraphSeidelMatrix_real H
  have hspec : hypergraphSeidelMatrix H ℝ =
      (hS.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal hS.eigenvalues *
        star (hS.eigenvectorUnitary : Matrix V V ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hS.spectral_theorem
  have htr : (hypergraphSeidelMatrix H ℝ * hypergraphSeidelMatrix H ℝ).trace =
      ∑ v : V, hS.eigenvalues v ^ 2 := by
    conv_lhs => rw [hspec]
    have hmul :
        ((hS.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal hS.eigenvalues *
            star (hS.eigenvectorUnitary : Matrix V V ℝ)) *
          ((hS.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal hS.eigenvalues *
            star (hS.eigenvectorUnitary : Matrix V V ℝ)) =
        (hS.eigenvectorUnitary : Matrix V V ℝ) *
          (Matrix.diagonal hS.eigenvalues * Matrix.diagonal hS.eigenvalues) *
          star (hS.eigenvectorUnitary : Matrix V V ℝ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (hS.eigenvectorUnitary : Matrix V V ℝ))
        (hS.eigenvectorUnitary : Matrix V V ℝ), Unitary.coe_star_mul_self, Matrix.one_mul]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_transpose_mul,
    (isSymm_hypergraphSeidelMatrix H ℝ).eq, htr, hypergraphSeidelEigenvalues_def]
  refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
    fun i ↦ ?_).symm
  rw [hS.eigenvalues_apply_equivOfCardEq]

private lemma toLp_one_hypergraphSeidelEigenvalues (H : Hypergraph V) :
    ‖WithLp.toLp (ENNReal.ofReal 1) (hypergraphSeidelEigenvalues H)‖ =
      hypergraphSeidelEnergy H := by
  rw [ENNReal.ofReal_one, PiLp.norm_eq_of_L1, hypergraphSeidelEnergy_def]
  simp only [Real.norm_eq_abs]

private lemma toLp_two_hypergraphSeidelEigenvalues (H : Hypergraph V) :
    ‖WithLp.toLp (ENNReal.ofReal 2) (hypergraphSeidelEigenvalues H)‖ =
      ‖hypergraphSeidelMatrix H ℝ‖ := by
  have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  rw [h2, PiLp.norm_eq_of_L2]
  have hsum : (∑ i : Fin (Fintype.card V), ‖hypergraphSeidelEigenvalues H i‖ ^ 2) =
      ‖hypergraphSeidelMatrix H ℝ‖ ^ 2 := by
    rw [frobenius_norm_sq_hypergraphSeidelMatrix_eq_sum_sq_eigenvalues H]
    exact Finset.sum_congr rfl fun _ _ ↦ sq_abs _
  rw [hsum, Real.sqrt_sq (norm_nonneg _)]

/-- Lower bound comparing Seidel energy and Frobenius norm on any finite set-based hypergraph:
$\|\mathcal{S}(\mathcal{H})\|_F \le \mathcal{E}(\mathcal{S}(\mathcal{H}))$. -/
theorem frobenius_norm_hypergraphSeidelMatrix_le_energy (H : Hypergraph V) :
    ‖hypergraphSeidelMatrix H ℝ‖ ≤ hypergraphSeidelEnergy H := by
  rw [← toLp_two_hypergraphSeidelEigenvalues H, ← toLp_one_hypergraphSeidelEigenvalues H]
  exact lp_norm_le le_rfl one_lt_two (hypergraphSeidelEigenvalues H)

/-- Upper bound comparing Seidel energy and Frobenius norm on any finite set-based hypergraph:
$\mathcal{E}(\mathcal{S}(\mathcal{H})) \le \sqrt{n} \, \|\mathcal{S}(\mathcal{H})\|_F$. -/
theorem hypergraphSeidelEnergy_le_sqrt_card_mul_frobenius_norm (H : Hypergraph V) :
    hypergraphSeidelEnergy H ≤
      Real.sqrt (Fintype.card V : ℝ) * ‖hypergraphSeidelMatrix H ℝ‖ := by
  have h := lp_norm_le_card_rpow_mul (p₁ := 1) (p₂ := 2) le_rfl one_lt_two
    (hypergraphSeidelEigenvalues H)
  rw [toLp_one_hypergraphSeidelEigenvalues H, toLp_two_hypergraphSeidelEigenvalues H,
    Fintype.card_fin] at h
  have hexp : (1 : ℝ) / 1 - 1 / 2 = 1 / 2 := by norm_num
  rwa [hexp, ← Real.sqrt_eq_rpow] at h

/-- **Frobenius–Seidel energy sandwich** for finite set-based hypergraphs:
$\|\mathcal{S}(\mathcal{H})\|_F \le \mathcal{E}(\mathcal{S}(\mathcal{H})) \le
\sqrt{n} \, \|\mathcal{S}(\mathcal{H})\|_F$. -/
theorem hypergraphSeidelEnergy_frobenius_sandwich (H : Hypergraph V) :
    ‖hypergraphSeidelMatrix H ℝ‖ ≤ hypergraphSeidelEnergy H ∧
      hypergraphSeidelEnergy H ≤
        Real.sqrt (Fintype.card V : ℝ) * ‖hypergraphSeidelMatrix H ℝ‖ :=
  ⟨frobenius_norm_hypergraphSeidelMatrix_le_energy H,
    hypergraphSeidelEnergy_le_sqrt_card_mul_frobenius_norm H⟩

end FrobeniusEnergySandwich

/-! ### 3. Seidel Energy Bounds on Uniform Hypergraphs -/

section UniformSeidelEnergyBounds

variable {k : ℕ} {V : Type*}

/-- Spectral Parseval identity for the Seidel matrix of a finite `k`-uniform hypergraph:
$\|\mathcal{S}(\mathcal{H})\|_F^2 = \sum_{i=1}^n \rho_i(\mathcal{H})^2$. -/
theorem frobenius_norm_sq_seidelMatrix_eq_sum_sq_seidelEigenvalues [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) :
    ‖seidelMatrix H ℝ‖ ^ 2 = ∑ i : Fin (Fintype.card V), seidelEigenvalues H i ^ 2 := by
  rw [← hypergraphSeidelMatrix_toHypergraph, ← hypergraphSeidelEigenvalues_toHypergraph]
  exact frobenius_norm_sq_hypergraphSeidelMatrix_eq_sum_sq_eigenvalues H.toHypergraph

/-- Lower bound comparing Seidel energy and Frobenius norm on a finite `k`-uniform hypergraph:
$\|\mathcal{S}(\mathcal{H})\|_F \le \mathcal{E}(\mathcal{S}(\mathcal{H}))$. -/
theorem frobenius_norm_seidelMatrix_le_seidelEnergy [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) : ‖seidelMatrix H ℝ‖ ≤ seidelEnergy H := by
  rw [← hypergraphSeidelMatrix_toHypergraph, ← hypergraphSeidelEnergy_toHypergraph]
  exact frobenius_norm_hypergraphSeidelMatrix_le_energy H.toHypergraph

/-- Upper bound comparing Seidel energy and Frobenius norm on a finite `k`-uniform hypergraph:
$\mathcal{E}(\mathcal{S}(\mathcal{H})) \le \sqrt{n} \, \|\mathcal{S}(\mathcal{H})\|_F$. -/
theorem seidelEnergy_le_sqrt_card_mul_frobenius_norm [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) :
    seidelEnergy H ≤ Real.sqrt (Fintype.card V : ℝ) * ‖seidelMatrix H ℝ‖ := by
  rw [← hypergraphSeidelMatrix_toHypergraph, ← hypergraphSeidelEnergy_toHypergraph]
  exact hypergraphSeidelEnergy_le_sqrt_card_mul_frobenius_norm H.toHypergraph

/-- **Frobenius–Seidel energy sandwich** on a finite `k`-uniform hypergraph `H`:
$\|\mathcal{S}(\mathcal{H})\|_F \le \mathcal{E}(\mathcal{S}(\mathcal{H})) \le
\sqrt{n} \, \|\mathcal{S}(\mathcal{H})\|_F$. -/
theorem seidelEnergy_frobenius_sandwich [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) :
    ‖seidelMatrix H ℝ‖ ≤ seidelEnergy H ∧
      seidelEnergy H ≤ Real.sqrt (Fintype.card V : ℝ) * ‖seidelMatrix H ℝ‖ :=
  ⟨frobenius_norm_seidelMatrix_le_seidelEnergy H,
    seidelEnergy_le_sqrt_card_mul_frobenius_norm H⟩

/-- **General upper bound for the Seidel energy of a `k`-uniform hypergraph**: for `2 < |V|` and
`2 ≤ k ≤ |V|`,
$\mathcal{E}(\mathcal{S}(\mathcal{H})) \le n \sqrt{n - 1} (2\binom{n-2}{k-2} - 1)$. -/
theorem seidelEnergy_le_upper_bound [Fintype V] [DecidableEq V] (hn : 2 < Fintype.card V)
    (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V) (H : UniformHypergraph k V) :
    seidelEnergy H ≤
      (Fintype.card V : ℝ) * Real.sqrt ((Fintype.card V : ℝ) - 1) *
        (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) := by
  have hc_pos : 0 < (Fintype.card V - 2).choose (k - 2) := Nat.choose_pos (by omega)
  have hfactor_nonneg : 0 ≤ 2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((Fintype.card V - 2).choose (k - 2) : ℝ) := by exact_mod_cast hc_pos
    linarith
  have hn0 : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hn1 : 0 ≤ (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  calc seidelEnergy H
      ≤ Real.sqrt (Fintype.card V : ℝ) * ‖seidelMatrix H ℝ‖ :=
        seidelEnergy_le_sqrt_card_mul_frobenius_norm H
    _ ≤ Real.sqrt (Fintype.card V : ℝ) *
          Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
            (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_seidelMatrix_le_max_sqrt hn hk H)
          (Real.sqrt_nonneg _)
    _ = (Fintype.card V : ℝ) * Real.sqrt ((Fintype.card V : ℝ) - 1) *
          (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) := by
        rw [Real.sqrt_mul (mul_nonneg hn0 hn1), Real.sqrt_sq hfactor_nonneg, Real.sqrt_mul hn0,
          ← mul_assoc, ← mul_assoc, Real.mul_self_sqrt hn0]

/-- **Universal lower bound for the Seidel energy of a `k`-uniform hypergraph**: for every finite
`k`-uniform hypergraph `H`, $\sqrt{n(n - 1)} \le \mathcal{E}(\mathcal{S}(\mathcal{H}))$. -/
theorem sqrt_card_mul_sub_one_le_seidelEnergy [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) :
    Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤ seidelEnergy H :=
  (sqrt_card_mul_sub_one_le_frobenius_norm_seidelMatrix H).trans
    (frobenius_norm_seidelMatrix_le_seidelEnergy H)

/-- **Equality rigidity at the Seidel energy lower bound**: any finite `k`-uniform hypergraph `H`
satisfying $\mathcal{E}(\mathcal{S}(\mathcal{H})) = \sqrt{n(n - 1)}$ is linear. -/
theorem isLinearUniform_of_seidelEnergy_eq_sqrt [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V}
    (h : seidelEnergy H = Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) :
    IsLinearUniform H := by
  have hfrob : ‖seidelMatrix H ℝ‖ =
      Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
    le_antisymm (h ▸ frobenius_norm_seidelMatrix_le_seidelEnergy H)
      (sqrt_card_mul_sub_one_le_frobenius_norm_seidelMatrix H)
  exact (frobenius_norm_seidelMatrix_eq_sqrt_iff_isLinearUniform H).mp hfrob

/-- **Two-sided Seidel energy bounds for linear `k`-uniform hypergraphs**: on a nonempty finite
vertex type `V`, every linear `k`-uniform hypergraph `H` satisfies
$\sqrt{n(n - 1)} \le \mathcal{E}(\mathcal{S}(\mathcal{H})) \le n \sqrt{n - 1}$. -/
theorem seidelEnergy_bounds_of_isLinearUniform [Fintype V] [DecidableEq V] [Nonempty V]
    {H : UniformHypergraph k V} (hH : IsLinearUniform H) :
    Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤ seidelEnergy H ∧
      seidelEnergy H ≤ (Fintype.card V : ℝ) * Real.sqrt ((Fintype.card V : ℝ) - 1) := by
  have hn1 : 0 ≤ (Fintype.card V : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  refine ⟨sqrt_card_mul_sub_one_le_seidelEnergy H, ?_⟩
  calc seidelEnergy H
      ≤ Real.sqrt (Fintype.card V : ℝ) * ‖seidelMatrix H ℝ‖ :=
        seidelEnergy_le_sqrt_card_mul_frobenius_norm H
    _ = Real.sqrt (Fintype.card V : ℝ) *
          Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
        rw [(frobenius_norm_seidelMatrix_eq_sqrt_iff_isLinearUniform H).mpr hH]
    _ = (Fintype.card V : ℝ) * Real.sqrt ((Fintype.card V : ℝ) - 1) := by
        rw [Real.sqrt_mul' _ hn1, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- **Combined universal lower bound, equality rigidity, and linear-hypergraph Seidel energy
bounds** on a nonempty finite vertex type `V`:
(i) $\sqrt{n(n - 1)} \le \mathcal{E}(\mathcal{S}(\mathcal{H}))$,
(ii) equality $\mathcal{E}(\mathcal{S}(\mathcal{H})) = \sqrt{n(n - 1)}$ implies `H` is linear, and
(iii) if `H` is linear, $\sqrt{n(n - 1)} \le \mathcal{E}(\mathcal{S}(\mathcal{H})) \le
n \sqrt{n - 1}$. -/
theorem seidelEnergy_min_and_linear_bounds [Fintype V] [DecidableEq V] [Nonempty V]
    (H : UniformHypergraph k V) :
    Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤ seidelEnergy H ∧
      (seidelEnergy H = Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) →
        IsLinearUniform H) ∧
      (IsLinearUniform H →
        Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤ seidelEnergy H ∧
          seidelEnergy H ≤ (Fintype.card V : ℝ) * Real.sqrt ((Fintype.card V : ℝ) - 1)) :=
  ⟨sqrt_card_mul_sub_one_le_seidelEnergy H,
    isLinearUniform_of_seidelEnergy_eq_sqrt,
    seidelEnergy_bounds_of_isLinearUniform⟩

private lemma one_lt_choose_sub_two_aux {k n : ℕ} (hk : 2 < k) (hkn : k < n) :
    1 < (n - 2).choose (k - 2) := by
  have hn2 : n - 2 = (n - 3) + 1 := by omega
  have hk2 : k - 2 = (k - 3) + 1 := by omega
  have h1 : 0 < (n - 3).choose (k - 3) := Nat.choose_pos (by omega)
  have h2 : 0 < (n - 3).choose (k - 3).succ := Nat.choose_pos (by omega)
  rw [hn2, hk2, Nat.choose_succ_succ]
  omega

/-- When `2 < k` and `k < Fintype.card V`, the linear-hypergraph Seidel energy upper bound
$n \sqrt{n - 1}$ is strictly smaller than the general `k`-uniform upper bound
$n \sqrt{n - 1} (2\binom{n-2}{k-2} - 1)$. -/
theorem linear_seidelEnergy_upper_lt_general_upper [Fintype V] (hk : 2 < k)
    (hkn : k < Fintype.card V) :
    (Fintype.card V : ℝ) * Real.sqrt ((Fintype.card V : ℝ) - 1) <
      (Fintype.card V : ℝ) * Real.sqrt ((Fintype.card V : ℝ) - 1) *
        (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) := by
  have hn_pos : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have hn1_pos : 0 < Real.sqrt ((Fintype.card V : ℝ) - 1) := by
    refine Real.sqrt_pos.mpr ?_
    have : (1 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (show 1 < Fintype.card V by omega)
    linarith
  have hB : 1 < (Fintype.card V - 2).choose (k - 2) := one_lt_choose_sub_two_aux hk hkn
  have hfactor : 1 < 2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((Fintype.card V - 2).choose (k - 2) : ℝ) := by exact_mod_cast hB
    linarith
  exact lt_mul_of_one_lt_right (mul_pos hn_pos hn1_pos) hfactor

/-- For any linear `k`-uniform hypergraph `H` with `2 < k` and `k < Fintype.card V`, its Seidel
energy is strictly below the general `k`-uniform upper bound
$n \sqrt{n - 1} (2\binom{n-2}{k-2} - 1)$. -/
theorem seidelEnergy_lt_general_upper_of_isLinearUniform [Fintype V] [DecidableEq V]
    (hk : 2 < k) (hkn : k < Fintype.card V) {H : UniformHypergraph k V} (hH : IsLinearUniform H) :
    seidelEnergy H <
      (Fintype.card V : ℝ) * Real.sqrt ((Fintype.card V : ℝ) - 1) *
        (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact (seidelEnergy_bounds_of_isLinearUniform hH).2.trans_lt
    (linear_seidelEnergy_upper_lt_general_upper hk hkn)

end UniformSeidelEnergyBounds

end Papers.arxiv_2606_17817
