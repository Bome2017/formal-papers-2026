module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Richardson, "When Is a Graph a
   Covariance? Bayesian Residual Propagation under Covariance Uncertainty", arXiv:2610.04989,
   https://arxiv.org/abs/2610.04989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2610_04989.BayesPropagation
public import Papers.arxiv_2610_04989.LaplacianResolvent

/-!
# Candidate Graph Covariance Families and PSD-Floor Parameter Space

Formalizes Section 4.2 (`\label{eq:psd}`, `\label{eq:bma}`) of Robert Richardson, *When Is a Graph a
Covariance? Bayesian Residual Propagation under Covariance Uncertainty* (`arXiv:2610.04989v1`):

1. **Graph-distance indicator matrices (`graphDistIndicatorMatrix`)**: $H_h$ guarding
   `SimpleGraph.Reachable` against disconnected `dist = 0`.
2. **Four candidate covariance families**:
   - $M_0(a) = a I$ (`covFamilyNull`),
   - $M_\pm(a, b, \lambda) = a I + b(K^G(\lambda) - I)$ (`covFamilyLaplacian`, with $b > 0$ for
     $M_+$ and $b < 0$ for $M_-$),
   - $M_H(a, \theta, \rho) = a I + \theta \sum_{h \ge 1} \rho^{h-1} H_h$
     (`covFamilyDistProfile`),
   all sharing common marginal variance $a$ on the diagonal while capturing zero, positive,
   negative, and distance-alternating cross-node dependence.
3. **PSD-floor admissible parameter space (`HasPsdFloor`)**: $\Sigma \succeq \varepsilon I$
   defining $\Theta_m$, spectral admissibility intervals in terms of extreme eigenvalues,
   preservation under Bayesian model averaging, and a concrete $P_3$ non-vacuity witness.

## Main declarations

* `graphDistIndicatorMatrix` (`_apply`, `_apply_of_pos`, `_apply_of_dist`, `_apply_of_not`,
  `isSymm_graphDistIndicatorMatrix`, `_diag_of_pos`, `_eq_zero_of_card_le`).
* `covFamilyNull`, `covFamilyLaplacian`, `covFamilyDistProfile`: candidate covariance families
  with unit-diagonal preservation, zero propagation on $M_0$ (`optLinearPropMatrix_covFamilyNull`,
  `linearPropRegret_covFamilyNull_zero`), symmetry, `tsum` equivalence, and sign-alternation
  theorems (`covFamilyDistProfile_neg_of_neg_of_pos`, `covFamilyDistProfile_alt_sign`,
  `covFamilyDistProfile_not_isEntrywiseNonneg_of_neg`,
  `covFamilyDistProfile_not_isEntrywiseNonneg_of_rho_neg`).
* `HasPsdFloor` (`_def`, `_iff`, `.isSymm`, `.posSemidef`), `posDef_of_hasPsdFloor`,
  `hasPsdFloor_null_iff`, `hasPsdFloor_covFamilyLaplacian_of_pos_of_le`,
  `hasPsdFloor_finsetSum`, `hasPsdFloor_posteriorMeanMatrix`, `hasPsdFloor_smul_one_add_smul_iff`,
  `hasPsdFloor_smul_one_add_smul_iff_of_nonneg`, `hasPsdFloor_smul_one_add_smul_iff_of_nonpos`,
  `exists_neg_pos_eigenvalues_of_trace_eq_zero`, `hasPsdFloor_smul_one_add_smul_iff_interval`,
  `exists_bayes_propagation_p3_witness`.

## Source correspondence

* Section 4.2 (lines 369–462, `\label{eq:psd}`, `\label{eq:bma}`) of `arXiv:2610.04989v1`: all
  definitions and theorems in Sections 1–3.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_04989

open MeasureTheory Matrix ProbabilityTheory SimpleGraph
open scoped Matrix MatrixOrder ProbabilityTheory ENNReal

/-! ### 1. Graph-Distance Indicator Matrices -/

section GraphDistance

variable {V : Type*}

/-- Graph-distance indicator matrix $H_h$ guarding `G.Reachable` against disconnected `dist = 0`. -/
def graphDistIndicatorMatrix (G : SimpleGraph V) (h : ℕ) : Matrix V V ℝ :=
  let _ := Classical.propDecidable
  Matrix.of fun u v ↦ if G.Reachable u v ∧ G.dist u v = h then 1 else 0

/-- Entrywise evaluation of `graphDistIndicatorMatrix`. -/
theorem graphDistIndicatorMatrix_apply (G : SimpleGraph V) (h : ℕ) (u v : V)
    [Decidable (G.Reachable u v)] :
    graphDistIndicatorMatrix G h u v = if G.Reachable u v ∧ G.dist u v = h then 1 else 0 := by
  dsimp [graphDistIndicatorMatrix]; split_ifs <;> rfl

/-- For positive distance `0 < h`, `G.dist u v = h` automatically implies reachability. -/
theorem graphDistIndicatorMatrix_apply_of_pos (G : SimpleGraph V) {h : ℕ} (hh : 0 < h)
    (u v : V) :
    graphDistIndicatorMatrix G h u v = if G.dist u v = h then 1 else 0 := by
  classical
  rw [graphDistIndicatorMatrix_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1.2)
  · exact False.elim (h1 ⟨SimpleGraph.Reachable.of_dist_ne_zero (h2 ▸ hh.ne'), h2⟩)
  · rfl

/-- Evaluation of `graphDistIndicatorMatrix G h u v` when `u` and `v` are reachable at distance
`h`. -/
@[simp]
theorem graphDistIndicatorMatrix_apply_of_dist (G : SimpleGraph V) {h : ℕ} {u v : V}
    (hr : G.Reachable u v) (hd : G.dist u v = h) : graphDistIndicatorMatrix G h u v = 1 := by
  classical
  simp [graphDistIndicatorMatrix_apply, hr, hd]

/-- Evaluation of `graphDistIndicatorMatrix G h u v` outside distance `h`. -/
theorem graphDistIndicatorMatrix_apply_of_not (G : SimpleGraph V) {h : ℕ} {u v : V}
    (hnot : ¬(G.Reachable u v ∧ G.dist u v = h)) : graphDistIndicatorMatrix G h u v = 0 := by
  classical
  simp [graphDistIndicatorMatrix_apply, hnot]

/-- Every graph-distance indicator matrix $H_h$ is symmetric. -/
theorem isSymm_graphDistIndicatorMatrix (G : SimpleGraph V) (h : ℕ) :
    (graphDistIndicatorMatrix G h).IsSymm := by
  classical
  ext u v
  simp only [transpose_apply, graphDistIndicatorMatrix_apply, G.reachable_comm, G.dist_comm]

/-- For `0 < h`, the diagonal of `graphDistIndicatorMatrix G h` is identically zero. -/
@[simp]
theorem graphDistIndicatorMatrix_diag_of_pos (G : SimpleGraph V) {h : ℕ} (hh : 0 < h) (v : V) :
    graphDistIndicatorMatrix G h v v = 0 := by
  rw [graphDistIndicatorMatrix_apply_of_pos G hh, G.dist_self]
  split_ifs with h0
  · exact absurd h0 hh.ne
  · rfl

/-- On a finite graph with `|V| ≤ h`, no two vertices have graph distance `h`, so $H_h = 0$. -/
theorem graphDistIndicatorMatrix_eq_zero_of_card_le [Fintype V] (G : SimpleGraph V) {h : ℕ}
    (hh : Fintype.card V ≤ h) : graphDistIndicatorMatrix G h = 0 := by
  ext u v; apply graphDistIndicatorMatrix_apply_of_not G
  rintro ⟨hr, rfl⟩; obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  exact absurd (hlen ▸ hp.length_lt) (not_lt.mpr hh)

end GraphDistance

/-! ### 2. Four Candidate Covariance Families -/

section Families

variable {V : Type*}

/-- Null covariance family $M_0(a) = a I$. -/
def covFamilyNull [DecidableEq V] (a : ℝ) : Matrix V V ℝ := a • 1

/-- Definitional expansion of `covFamilyNull`. -/
theorem covFamilyNull_def [DecidableEq V] (a : ℝ) : covFamilyNull a = (a • 1 : Matrix V V ℝ) :=
  rfl

/-- Diagonal entry of `covFamilyNull a` equals `a`. -/
@[simp]
theorem covFamilyNull_apply_self [DecidableEq V] (a : ℝ) (v : V) :
    covFamilyNull a v v = a := by simp [covFamilyNull]

/-- `covFamilyNull a` is symmetric. -/
theorem isSymm_covFamilyNull [DecidableEq V] (a : ℝ) : (covFamilyNull a : Matrix V V ℝ).IsSymm :=
  isSymm_one.smul a

variable [Fintype V] [DecidableEq V]

/-- Under the null covariance family $M_0(a) = a I$, the optimal linear propagation matrix between
$S$ and $U = S^{\mathrm{c}}$ vanishes identically ($C^\star = 0$). -/
@[simp]
theorem optLinearPropMatrix_covFamilyNull (a : ℝ) (S : Finset V) (σ : ℝ) :
    optLinearPropMatrix (covFamilyNull a) S σ = 0 := by
  have hsub : (covFamilyNull a : Matrix V V ℝ).submatrix
      (Subtype.val : ↥(Sᶜ) → V) (Subtype.val : ↥S → V) = 0 := by
    ext i j
    have hij : (i : V) ≠ (j : V) := fun h ↦ Finset.mem_compl.mp i.2 (h ▸ j.2)
    simp [covFamilyNull, hij]
  rw [optLinearPropMatrix_def, hsub, Matrix.zero_mul]

/-- Under the null covariance family $M_0(a) = a I$, refusing to propagate ($C = 0$) incurs zero
regret ($\mathcal{R}(0) = 0$). -/
theorem linearPropRegret_covFamilyNull_zero (a : ℝ) (S : Finset V) (σ : ℝ) :
    linearPropRegret (covFamilyNull a) S σ 0 = 0 := by
  simp [linearPropRegret_def]

/-- Laplacian covariance family $M_\pm(a, b, \lambda) = a I + b (K^G(\lambda) - I)$. -/
def covFamilyLaplacian (L : Matrix V V ℝ) (a b lam : ℝ) : Matrix V V ℝ :=
  a • 1 + b • (corrLaplacianKernel L lam - 1)

/-- Definitional expansion of `covFamilyLaplacian`. -/
theorem covFamilyLaplacian_def (L : Matrix V V ℝ) (a b lam : ℝ) :
    covFamilyLaplacian L a b lam = a • 1 + b • (corrLaplacianKernel L lam - 1) := rfl

/-- Whenever `0 < graphLaplacianResolvent L lam v v`, the diagonal entry of
`covFamilyLaplacian L a b lam` at `v` equals `a`. -/
theorem covFamilyLaplacian_apply_self {L : Matrix V V ℝ} {lam : ℝ} (a b : ℝ) {v : V}
    (hR : 0 < graphLaplacianResolvent L lam v v) :
    covFamilyLaplacian L a b lam v v = a := by
  simp [covFamilyLaplacian, corrLaplacianKernel_apply_self_of_pos hR]

/-- If `L` is symmetric, then `covFamilyLaplacian L a b lam` is symmetric. -/
theorem isSymm_covFamilyLaplacian {L : Matrix V V ℝ} (hL : L.IsSymm) (a b lam : ℝ) :
    (covFamilyLaplacian L a b lam).IsSymm :=
  (isSymm_one.smul a).add (((isSymm_corrLaplacianKernel hL lam).sub isSymm_one).smul b)

/-- Geometric distance-profile family $M_H(a, \theta, \rho) = a I + \theta \sum_{h=1}^{|V|}
\rho^{h-1} H_h$. -/
def covFamilyDistProfile (G : SimpleGraph V) (a theta rho : ℝ) : Matrix V V ℝ :=
  a • 1 + theta • ∑ h ∈ Finset.Icc 1 (Fintype.card V), rho ^ (h - 1) • graphDistIndicatorMatrix G h

/-- Definitional expansion of `covFamilyDistProfile`. -/
theorem covFamilyDistProfile_def (G : SimpleGraph V) (a theta rho : ℝ) :
    covFamilyDistProfile G a theta rho =
      a • 1 + theta • ∑ h ∈ Finset.Icc 1 (Fintype.card V),
        rho ^ (h - 1) • graphDistIndicatorMatrix G h := rfl

/-- On a finite graph, `covFamilyDistProfile` equals
$a I + \theta \sum_{h \ge 1} \rho^{h-1} H_h$. -/
theorem covFamilyDistProfile_eq_tsum (G : SimpleGraph V) (a theta rho : ℝ) :
    covFamilyDistProfile G a theta rho =
      a • 1 + theta • ∑' h : ℕ,
        (if 1 ≤ h then rho ^ (h - 1) • graphDistIndicatorMatrix G h else 0) := by
  rw [covFamilyDistProfile_def]; congr 2; symm
  rw [tsum_eq_sum (s := Finset.Icc 1 (Fintype.card V))]
  · exact Finset.sum_congr rfl fun h hh ↦ by
      split_ifs with h1
      · rfl
      · exact absurd (Finset.mem_Icc.mp hh).1 h1
  · intro h hh; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hh
    rcases hh with h0 | hcard
    · split_ifs with h1
      · omega
      · rfl
    · rw [graphDistIndicatorMatrix_eq_zero_of_card_le G hcard.le, smul_zero, ite_self]

/-- Every diagonal entry of `covFamilyDistProfile` equals `a`. -/
@[simp]
theorem covFamilyDistProfile_apply_self (G : SimpleGraph V) (a theta rho : ℝ) (v : V) :
    covFamilyDistProfile G a theta rho v v = a := by
  simp only [covFamilyDistProfile_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Matrix.sum_apply]
  have hsum : (∑ h ∈ Finset.Icc 1 (Fintype.card V),
      rho ^ (h - 1) * graphDistIndicatorMatrix G h v v) = 0 :=
    Finset.sum_eq_zero fun h hh ↦ by
      rw [graphDistIndicatorMatrix_diag_of_pos G (Finset.mem_Icc.mp hh).1, mul_zero]
  rw [hsum, mul_zero, add_zero]

/-- `covFamilyDistProfile G a theta rho` is symmetric. -/
theorem isSymm_covFamilyDistProfile (G : SimpleGraph V) (a theta rho : ℝ) :
    (covFamilyDistProfile G a theta rho).IsSymm := by
  rw [covFamilyDistProfile_def]; refine (isSymm_one.smul a).add (IsSymm.smul ?_ theta)
  rw [IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [transpose_smul, (isSymm_graphDistIndicatorMatrix G h).eq]

/-- At positive graph distance `h ≥ 1`, `covFamilyDistProfile` equals $\theta \rho^{h-1}$. -/
theorem covFamilyDistProfile_apply_of_dist (G : SimpleGraph V) (a theta rho : ℝ) {u v : V} {h : ℕ}
    (hh : 1 ≤ h) (hr : G.Reachable u v) (hd : G.dist u v = h) :
    covFamilyDistProfile G a theta rho u v = theta * rho ^ (h - 1) := by
  have huv : u ≠ v := by rintro rfl; simp at hd; omega
  have hlt : h < Fintype.card V := by
    obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist; simpa [hd, hlen] using hp.length_lt
  simp only [covFamilyDistProfile_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv,
    smul_eq_mul, mul_zero, zero_add, Matrix.sum_apply]
  congr 1; rw [Finset.sum_eq_single h]
  · rw [graphDistIndicatorMatrix_apply_of_dist G hr hd, mul_one]
  · intro k hk hne; rw [graphDistIndicatorMatrix_apply_of_pos G (Finset.mem_Icc.mp hk).1]
    split_ifs with hkh
    · exact False.elim (hne (hd ▸ hkh.symm))
    · exact mul_zero _
  · intro habs; exact False.elim (habs (Finset.mem_Icc.mpr ⟨hh, hlt.le⟩))

/-- When $\theta < 0$ and $\rho > 0$, `covFamilyDistProfile` is negative at every finite positive
graph distance. -/
theorem covFamilyDistProfile_neg_of_neg_of_pos (G : SimpleGraph V) (a : ℝ) {theta rho : ℝ}
    (htheta : theta < 0) (hrho : 0 < rho) {u v : V} (hr : G.Reachable u v) (hne : u ≠ v) :
    covFamilyDistProfile G a theta rho u v < 0 := by
  rw [covFamilyDistProfile_apply_of_dist G a theta rho (hr.pos_dist_of_ne hne) hr rfl]
  exact mul_neg_of_neg_of_pos htheta (pow_pos hrho _)

/-- When $\theta \neq 0$ and $\rho < 0$, `covFamilyDistProfile` has opposite signs at odd and even
positive graph distances. -/
theorem covFamilyDistProfile_alt_sign (G : SimpleGraph V) (a : ℝ) {theta rho : ℝ}
    (htheta : theta ≠ 0) (hrho : rho < 0) {u₁ v₁ u₂ v₂ : V} {h₁ h₂ : ℕ} (hh₁ : 1 ≤ h₁)
    (hh₂ : 1 ≤ h₂) (hodd : Odd h₁) (heven : Even h₂) (hr₁ : G.Reachable u₁ v₁)
    (hd₁ : G.dist u₁ v₁ = h₁) (hr₂ : G.Reachable u₂ v₂) (hd₂ : G.dist u₂ v₂ = h₂) :
    covFamilyDistProfile G a theta rho u₁ v₁ * covFamilyDistProfile G a theta rho u₂ v₂ < 0 := by
  rw [covFamilyDistProfile_apply_of_dist G a theta rho hh₁ hr₁ hd₁,
    covFamilyDistProfile_apply_of_dist G a theta rho hh₂ hr₂ hd₂]
  have he1 : Even (h₁ - 1) := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
  have ho2 : Odd (h₂ - 1) := by obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
  rw [show (theta * rho ^ (h₁ - 1)) * (theta * rho ^ (h₂ - 1)) =
    (theta ^ 2 * rho ^ (h₁ - 1)) * rho ^ (h₂ - 1) by ring]
  exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_ne_zero htheta) (he1.pow_pos hrho.ne))
    (ho2.pow_neg hrho)

/-- On any graph with an edge, `covFamilyDistProfile` with $\theta < 0 < \rho$ cannot be represented
by an entrywise nonnegative covariance kernel. -/
theorem covFamilyDistProfile_not_isEntrywiseNonneg_of_neg (G : SimpleGraph V) (a : ℝ)
    {theta rho : ℝ} (htheta : theta < 0) (hrho : 0 < rho)
    (hex : ∃ u v : V, G.Reachable u v ∧ u ≠ v) :
    ¬ (covFamilyDistProfile G a theta rho).IsEntrywiseNonneg := by
  obtain ⟨u, v, hr, hne⟩ := hex
  exact fun hnn ↦ absurd (hnn.apply u v)
    (not_le.mpr (covFamilyDistProfile_neg_of_neg_of_pos G a htheta hrho hr hne))

/-- On any graph realising both odd and even positive distances, `covFamilyDistProfile` with
$\theta \neq 0$ and $\rho < 0$ cannot be represented by an entrywise nonnegative kernel. -/
theorem covFamilyDistProfile_not_isEntrywiseNonneg_of_rho_neg (G : SimpleGraph V) (a : ℝ)
    {theta rho : ℝ} (htheta : theta ≠ 0) (hrho : rho < 0)
    (hodd_ex : ∃ u₁ v₁ : V, G.Reachable u₁ v₁ ∧ 1 ≤ G.dist u₁ v₁ ∧ Odd (G.dist u₁ v₁))
    (heven_ex : ∃ u₂ v₂ : V, G.Reachable u₂ v₂ ∧ 1 ≤ G.dist u₂ v₂ ∧ Even (G.dist u₂ v₂)) :
    ¬ (covFamilyDistProfile G a theta rho).IsEntrywiseNonneg := by
  obtain ⟨u₁, v₁, hr₁, hh₁, hodd⟩ := hodd_ex; obtain ⟨u₂, v₂, hr₂, hh₂, heven⟩ := heven_ex
  exact fun hnn ↦ absurd (mul_nonneg (hnn.apply u₁ v₁) (hnn.apply u₂ v₂))
    (not_le.mpr (covFamilyDistProfile_alt_sign G a htheta hrho hh₁ hh₂ hodd heven hr₁ rfl hr₂ rfl))

end Families

/-! ### 3. PSD-Floor Admissible Parameter Space and Spectral Intervals -/

section AdmissibleSpace

variable {V : Type*}

/-- Admissible PSD-floor predicate $\Sigma \succeq \varepsilon I$ defining $\Theta_m$. -/
def HasPsdFloor [DecidableEq V] (eps : ℝ) (M : Matrix V V ℝ) : Prop :=
  (M - eps • 1).PosSemidef

/-- Definitional expansion of `HasPsdFloor`. -/
theorem hasPsdFloor_def [DecidableEq V] (eps : ℝ) (M : Matrix V V ℝ) :
    HasPsdFloor eps M ↔ (M - eps • 1).PosSemidef := Iff.rfl

/-- Equivalence characterization of `HasPsdFloor`. -/
@[simp, grind =]
theorem hasPsdFloor_iff [DecidableEq V] (eps : ℝ) (M : Matrix V V ℝ) :
    HasPsdFloor eps M ↔ (M - eps • 1).PosSemidef := Iff.rfl

/-- Any matrix satisfying `HasPsdFloor eps` is symmetric. -/
theorem HasPsdFloor.isSymm [DecidableEq V] {eps : ℝ} {M : Matrix V V ℝ}
    (h : HasPsdFloor eps M) : M.IsSymm := by
  rw [show M = (M - eps • 1) + eps • 1 by abel]; exact h.1.add (isSymm_one.smul eps)

/-- Any matrix satisfying `HasPsdFloor eps` for `0 ≤ eps` is positive semidefinite. -/
theorem HasPsdFloor.posSemidef [DecidableEq V] {eps : ℝ} {M : Matrix V V ℝ} (heps : 0 ≤ eps)
    (h : HasPsdFloor eps M) : M.PosSemidef := by
  rw [show M = (M - eps • 1) + eps • 1 by abel]; exact h.add (Matrix.PosSemidef.one.smul heps)

/-- Any matrix satisfying `HasPsdFloor eps` for `0 < eps` is strictly positive definite. -/
theorem posDef_of_hasPsdFloor [DecidableEq V] {eps : ℝ} {M : Matrix V V ℝ} (heps : 0 < eps)
    (h : HasPsdFloor eps M) : M.PosDef := by
  rw [show M = (M - eps • 1) + eps • 1 by abel]
  exact Matrix.PosDef.posSemidef_add h (Matrix.PosDef.one.smul heps)

/-- On nonempty vertex sets, `covFamilyNull a` satisfies `HasPsdFloor eps` iff `eps ≤ a`. -/
theorem hasPsdFloor_null_iff [DecidableEq V] [Nonempty V] (eps a : ℝ) :
    HasPsdFloor eps (covFamilyNull a : Matrix V V ℝ) ↔ eps ≤ a := by
  have hrew : (covFamilyNull a : Matrix V V ℝ) - eps • 1 = diagonal fun _ : V ↦ a - eps := by
    ext i j; by_cases hij : i = j <;> simp [covFamilyNull, hij]
  rw [hasPsdFloor_iff, hrew, posSemidef_diagonal_iff]; simp [sub_nonneg]

/-- Sufficient condition for `covFamilyLaplacian` with `0 ≤ b` to satisfy `HasPsdFloor eps`. -/
theorem hasPsdFloor_covFamilyLaplacian_of_pos_of_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b lam eps : ℝ} (hlam : 0 < lam) (hb : 0 ≤ b)
    (hab : eps ≤ a - b) :
    HasPsdFloor eps (covFamilyLaplacian (G.lapMatrix ℝ) a b lam) := by
  rw [hasPsdFloor_iff, covFamilyLaplacian_def, show a • 1 +
      b • (corrLaplacianKernel (G.lapMatrix ℝ) lam - 1) - eps • 1 =
      (a - b - eps) • 1 + b • corrLaplacianKernel (G.lapMatrix ℝ) lam by
        simp only [smul_sub, sub_smul]; abel]
  exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab)).add
    ((posDef_corrLaplacianKernel_lapMatrix G hlam).posSemidef.smul hb)

/-- **Finite BMA preservation**: convex combinations preserve `HasPsdFloor eps`. -/
theorem hasPsdFloor_finsetSum [DecidableEq V] {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ι → Matrix V V ℝ) {eps : ℝ} (hw : ∀ m ∈ s, 0 ≤ w m) (hsum : ∑ m ∈ s, w m = 1)
    (hpsd : ∀ m ∈ s, HasPsdFloor eps (M m)) :
    HasPsdFloor eps (∑ m ∈ s, w m • M m) := by
  classical
  rw [hasPsdFloor_iff]
  have hrew : (∑ m ∈ s, w m • M m) - eps • (1 : Matrix V V ℝ) =
      ∑ m ∈ s, w m • (M m - eps • 1) := by
    calc (∑ m ∈ s, w m • M m) - eps • (1 : Matrix V V ℝ)
        = (∑ m ∈ s, w m • M m) - ∑ m ∈ s, w m • (eps • 1) := by
            rw [← Finset.sum_smul, hsum, one_smul]
      _ = ∑ m ∈ s, w m • (M m - eps • 1) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ (smul_sub _ _ _).symm
  rw [hrew]
  exact Finset.sum_induction _ (fun A : Matrix V V ℝ ↦ A.PosSemidef)
    (fun _ _ h1 h2 ↦ h1.add h2) Matrix.PosSemidef.zero fun m hm ↦ (hpsd m hm).smul (hw m hm)

/-- **Integral BMA preservation**: posterior averaging preserves `HasPsdFloor eps`. -/
theorem hasPsdFloor_posteriorMeanMatrix [DecidableEq V] {Θ : Type*} {mΘ : MeasurableSpace Θ}
    {M : Θ → Matrix V V ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν] {eps : ℝ}
    (hpsd : ∀ θ, HasPsdFloor eps (M θ)) (hM_int : ∀ u v, Integrable (fun θ ↦ M θ u v) ν) :
    HasPsdFloor eps (posteriorMeanMatrix M ν) := by
  rw [hasPsdFloor_iff]
  have hrew : posteriorMeanMatrix M ν - eps • (1 : Matrix V V ℝ) =
      posteriorMeanMatrix (fun θ ↦ M θ - eps • 1) ν := by
    ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, posteriorMeanMatrix_apply]
    rw [integral_sub (hM_int u v) (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hrew]
  exact posSemidef_posteriorMeanMatrix hpsd fun u v ↦ (hM_int u v).sub (integrable_const _)

/-- **Spectral admissibility equivalence**: `a • 1 + s • B` satisfies `HasPsdFloor eps` iff
$\varepsilon \le a + s \lambda_i(B)$ for every eigenvalue $\lambda_i(B)$ of symmetric $B$. -/
theorem hasPsdFloor_smul_one_add_smul_iff [Fintype V] [DecidableEq V] {B : Matrix V V ℝ}
    (hB : B.IsSymm) (a s eps : ℝ) :
    HasPsdFloor eps (a • 1 + s • B) ↔
      ∀ i, eps ≤ a + s * (isHermitian_iff_isSymm.mpr hB).eigenvalues i := by
  let hBh := isHermitian_iff_isSymm.mpr hB
  let U := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hBh.eigenvectorUnitary
  have hBspec : B = U (diagonal hBh.eigenvalues) := by
    simpa [U, RCLike.ofReal_real_eq_id] using hBh.spectral_theorem
  have hdiag : (a - eps) • (1 : Matrix V V ℝ) + s • diagonal hBh.eigenvalues =
      diagonal fun i ↦ (a - eps) + s * hBh.eigenvalues i := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hrew : a • (1 : Matrix V V ℝ) + s • B - eps • 1 =
      U (diagonal fun i ↦ (a - eps) + s * hBh.eigenvalues i) := by
    calc a • (1 : Matrix V V ℝ) + s • B - eps • 1
        = (a - eps) • U 1 + s • U (diagonal hBh.eigenvalues) := by
            rw [map_one U, ← hBspec, sub_smul]; abel
      _ = U ((a - eps) • 1 + s • diagonal hBh.eigenvalues) := by rw [map_add, map_smul, map_smul]
      _ = U (diagonal fun i ↦ (a - eps) + s * hBh.eigenvalues i) := by rw [hdiag]
  rw [hasPsdFloor_iff, hrew]
  change (Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hBh.eigenvectorUnitary
    (diagonal fun i ↦ (a - eps) + s * hBh.eigenvalues i)).PosSemidef ↔ _
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
  exact ⟨fun h i ↦ by linarith [h i], fun h i ↦ by linarith [h i]⟩

/-- For `0 ≤ s` on a nonempty vertex set, `a • 1 + s • B` satisfies `HasPsdFloor eps` iff
$\varepsilon \le a + s \lambda_{\min}(B)$. -/
theorem hasPsdFloor_smul_one_add_smul_iff_of_nonneg [Fintype V] [DecidableEq V] [Nonempty V]
    {B : Matrix V V ℝ} (hB : B.IsSymm) {s : ℝ} (hs : 0 ≤ s) (a eps : ℝ) :
    HasPsdFloor eps (a • 1 + s • B) ↔
      eps ≤ a + s * Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_iff_isSymm.mpr hB).eigenvalues := by
  let hBh := isHermitian_iff_isSymm.mpr hB
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hBh.eigenvalues
  rw [hasPsdFloor_smul_one_add_smul_iff hB a s eps]
  refine ⟨fun h ↦ himin ▸ h imin, fun hbound i ↦ ?_⟩
  exact hbound.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) hs) a)

/-- For `s ≤ 0` on a nonempty vertex set, `a • 1 + s • B` satisfies `HasPsdFloor eps` iff
$\varepsilon \le a + s \lambda_{\max}(B)$. -/
theorem hasPsdFloor_smul_one_add_smul_iff_of_nonpos [Fintype V] [DecidableEq V] [Nonempty V]
    {B : Matrix V V ℝ} (hB : B.IsSymm) {s : ℝ} (hs : s ≤ 0) (a eps : ℝ) :
    HasPsdFloor eps (a • 1 + s • B) ↔
      eps ≤ a + s * Finset.univ.sup' Finset.univ_nonempty
        (isHermitian_iff_isSymm.mpr hB).eigenvalues := by
  let hBh := isHermitian_iff_isSymm.mpr hB
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hBh.eigenvalues
  rw [hasPsdFloor_smul_one_add_smul_iff hB a s eps]
  refine ⟨fun h ↦ himax ▸ h imax, fun hbound i ↦ ?_⟩
  exact hbound.trans (add_le_add_right
    (mul_le_mul_of_nonpos_left (Finset.le_sup' _ (Finset.mem_univ i)) hs) a)

/-- A nonzero symmetric matrix with trace `0` has both a negative and a positive eigenvalue. -/
theorem exists_neg_pos_eigenvalues_of_trace_eq_zero [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B.IsSymm) (hB_ne : B ≠ 0) (htrace : B.trace = 0) :
    (∃ i, (isHermitian_iff_isSymm.mpr hB).eigenvalues i < 0) ∧
      (∃ j, 0 < (isHermitian_iff_isSymm.mpr hB).eigenvalues j) := by
  let hBh := isHermitian_iff_isSymm.mpr hB
  have hsum : ∑ i, hBh.eigenvalues i = 0 := by
    simpa [htrace] using hBh.trace_eq_sum_eigenvalues.symm
  obtain ⟨k, hk⟩ := Function.ne_iff.mp fun h ↦ hB_ne (hBh.eigenvalues_eq_zero_iff.mp h)
  refine ⟨?_, ?_⟩
  · by_contra! hge
    exact hk ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hge i).mp hsum k (Finset.mem_univ k))
  · by_contra! hle
    have hsum_neg : ∑ i, (-hBh.eigenvalues i) = 0 := by simp [Finset.sum_neg_distrib, hsum]
    exact hk (neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ neg_nonneg.mpr (hle i)).mp
      hsum_neg k (Finset.mem_univ k)))

/-- **Exact spectral admissible interval**: when $\lambda_{\min} < 0 < \lambda_{\max}$,
$a I + s B \succeq \varepsilon I$ iff $-(a - \varepsilon)/\lambda_{\max} \le s \le
(a - \varepsilon)/(-\lambda_{\min})$. -/
theorem hasPsdFloor_smul_one_add_smul_iff_interval [Fintype V] [DecidableEq V] [Nonempty V]
    {B : Matrix V V ℝ} (hB : B.IsSymm) (a s eps : ℝ)
    (hl_neg : Finset.univ.inf' Finset.univ_nonempty
      (isHermitian_iff_isSymm.mpr hB).eigenvalues < 0)
    (hu_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_iff_isSymm.mpr hB).eigenvalues) :
    HasPsdFloor eps (a • 1 + s • B) ↔
      -(a - eps) / Finset.univ.sup' Finset.univ_nonempty
          (isHermitian_iff_isSymm.mpr hB).eigenvalues ≤ s ∧
        s ≤ (a - eps) / -(Finset.univ.inf' Finset.univ_nonempty
          (isHermitian_iff_isSymm.mpr hB).eigenvalues) := by
  let hBh := isHermitian_iff_isSymm.mpr hB
  let l := Finset.univ.inf' Finset.univ_nonempty hBh.eigenvalues
  let u := Finset.univ.sup' Finset.univ_nonempty hBh.eigenvalues
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hBh.eigenvalues
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hBh.eigenvalues
  change l < 0 at hl_neg; change 0 < u at hu_pos
  have hl : ∀ i, l ≤ hBh.eigenvalues i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  have hu : ∀ i, hBh.eigenvalues i ≤ u := fun i ↦ Finset.le_sup' _ (Finset.mem_univ i)
  rw [hasPsdFloor_smul_one_add_smul_iff hB a s eps]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hs_lo, hs_hi⟩ i ↦ ?_⟩
  · have := himax ▸ h imax; rw [div_le_iff₀ hu_pos]; linarith
  · have := himin ▸ h imin; rw [le_div_iff₀ (neg_pos.mpr hl_neg)]; linarith
  · rcases le_or_gt 0 s with hs | hs
    · have := (le_div_iff₀ (neg_pos.mpr hl_neg)).mp hs_hi
      linarith [mul_le_mul_of_nonneg_left (hl i) hs]
    · have := (div_le_iff₀ hu_pos).mp hs_lo
      linarith [mul_le_mul_of_nonpos_left (hu i) hs.le]

end AdmissibleSpace

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity check on $P_3$ showing `HasPsdFloor (1 / 1000)` for $M_+$ and $M_H$,
alternating distance signs on $M_H$, preservation under a 2-point BMA mixture, and strict Bayes
gain over zero propagation. -/
theorem exists_bayes_propagation_p3_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (M : Bool → Matrix (Fin 3) (Fin 3) ℝ)
      (ν : Measure Bool),
      IsProbabilityMeasure ν ∧ HasPsdFloor (1 / 1000) (M false) ∧
      HasPsdFloor (1 / 1000) (M true) ∧ HasPsdFloor (1 / 1000) (posteriorMeanMatrix M ν) ∧
      M true 0 1 < 0 ∧ 0 < M true 0 2 ∧ ¬ (M true).IsEntrywiseNonneg ∧
      (obsDispersionMatrix (posteriorMeanMatrix M ν) ({0} : Finset (Fin 3)) 1).PosDef ∧
      bayesOptLinearPropMatrix M ν ({0} : Finset (Fin 3)) 1 ≠ 0 ∧
      ∫ θ, quadraticPropGain (M θ) ({0} : Finset (Fin 3)) 1 0 ∂ν <
        ∫ θ, quadraticPropGain (M θ) ({0} : Finset (Fin 3)) 1
          (bayesOptLinearPropMatrix M ν ({0} : Finset (Fin 3)) 1) ∂ν := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun u v ↦ (u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  let dG : DecidableRel G.Adj := fun u v ↦ inferInstanceAs (Decidable ((u.1 + 1 = v.1) ∨ _))
  let M : Bool → Matrix (Fin 3) (Fin 3) ℝ := fun b ↦
    if b then covFamilyDistProfile G 1 (-1 / 4) (-1 / 2)
    else covFamilyLaplacian (G.lapMatrix ℝ) 1 (1 / 4) 1
  let ν : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac false +
    (1 / 2 : ENNReal) • Measure.dirac true
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, one_div]; exact ENNReal.inv_two_add_inv_two⟩
  have h01 : G.Adj 0 1 := Or.inl rfl
  have h12 : G.Adj 1 2 := Or.inl rfl
  have hr01 : G.Reachable 0 1 := h01.reachable
  have hd01 : G.dist 0 1 = 1 := dist_eq_one_iff_adj.mpr h01
  have hr02 : G.Reachable 0 2 := hr01.trans h12.reachable
  have hd02 : G.dist 0 2 = 2 := by
    have hle := dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle
    have hgt := hr02.one_lt_dist_of_ne_of_not_adj (by decide) (by simp [G]); omega
  have hM_true_alt : ∀ u v : Fin 3, (M true) u v =
      if u = v then 1 else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1 / 8 else -1 / 4 := by
    intro u v; change covFamilyDistProfile G 1 (-1 / 4) (-1 / 2) u v = _
    fin_cases u <;> fin_cases v <;> dsimp
    · simp
    · rw [covFamilyDistProfile_apply_of_dist G _ _ _ (h := 1) le_rfl hr01 hd01]; norm_num
    · rw [covFamilyDistProfile_apply_of_dist G _ _ _ (h := 2) (by decide) hr02 hd02]; norm_num
    · rw [covFamilyDistProfile_apply_of_dist G _ _ _ (h := 1) le_rfl hr01.symm
        (G.dist_comm.trans hd01)]; norm_num
    · simp
    · rw [covFamilyDistProfile_apply_of_dist G _ _ _ (h := 1) le_rfl h12.reachable
        (dist_eq_one_iff_adj.mpr h12)]; norm_num
    · rw [covFamilyDistProfile_apply_of_dist G _ _ _ (h := 2) (by decide) hr02.symm
        (G.dist_comm.trans hd02)]; norm_num
    · rw [covFamilyDistProfile_apply_of_dist G _ _ _ (h := 1) le_rfl h12.symm.reachable
        (dist_eq_one_iff_adj.mpr h12.symm)]; norm_num
    · simp
  have hM_true_symm : (M true).IsSymm := isSymm_covFamilyDistProfile G 1 (-1 / 4) (-1 / 2)
  have hM_true_psd : HasPsdFloor (1 / 1000) (M true) := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hM_true_symm.sub (isSymm_one.smul _))) fun x ↦ ?_
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hM_true_alt]; norm_num
    have hexp : x 0 * (999 / 1000 * x 0 + -(1 / 4 * x 1) + 1 / 8 * x 2) +
          x 1 * (-(1 / 4 * x 0) + 999 / 1000 * x 1 + -(1 / 4 * x 2)) +
          x 2 * (1 / 8 * x 0 + -(1 / 4 * x 1) + 999 / 1000 * x 2) =
        1 / 4 * (x 0 - x 1) ^ 2 + 1 / 4 * (x 1 - x 2) ^ 2 + 1 / 8 * (x 0 + x 2) ^ 2 +
          (624 / 1000 * x 0 ^ 2 + 499 / 1000 * x 1 ^ 2 + 624 / 1000 * x 2 ^ 2) := by ring
    rw [hexp]; positivity
  have hM_false_psd : HasPsdFloor (1 / 1000) (M false) :=
    hasPsdFloor_covFamilyLaplacian_of_pos_of_le G zero_lt_one (by norm_num) (by norm_num)
  have hM_symm : ∀ b, (M b).IsSymm := fun b ↦ by
    cases b <;> [exact isSymm_covFamilyLaplacian (G.isSymm_lapMatrix ℝ) 1 (1 / 4) 1;
      exact hM_true_symm]
  have hM_int : ∀ u v, Integrable (fun b ↦ M b u v) ν := fun _ _ ↦ Integrable.of_finite
  have hmean_psd : HasPsdFloor (1 / 1000) (posteriorMeanMatrix M ν) :=
    hasPsdFloor_posteriorMeanMatrix (fun b ↦ by cases b <;> assumption) hM_int
  have hVS : (obsDispersionMatrix (posteriorMeanMatrix M ν) ({0} : Finset (Fin 3)) 1).PosDef :=
    posDef_obsDispersionMatrix_of_ne_zero (hmean_psd.posSemidef (by norm_num)) _ one_ne_zero
  have hν_int : ∀ g : Bool → ℝ, ∫ b, g b ∂ν = (1 / 2 : ℝ) * (g false + g true) := fun g ↦ by
    dsimp only [ν]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num [smul_eq_mul]; ring
  have h01_lt : M true 0 1 < 0 := by rw [hM_true_alt]; norm_num
  have h02_gt : 0 < M true 0 2 := by rw [hM_true_alt]; norm_num
  have hmean02 : 0 < posteriorMeanMatrix M ν 2 0 := by
    rw [posteriorMeanMatrix_apply, hν_int]
    have hK := (isEntrywiseNonneg_corrLaplacianKernel_lapMatrix G zero_lt_one).apply 2 0
    have hfalse : 0 ≤ M false 2 0 := by
      change 0 ≤ covFamilyLaplacian (G.lapMatrix ℝ) 1 (1 / 4) 1 2 0
      rw [covFamilyLaplacian_def]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0), smul_eq_mul, mul_zero, zero_add,
        sub_zero]; linarith
    have htrue : 0 < M true 2 0 := by rw [hM_true_alt]; norm_num
    linarith
  have hopt_ne : bayesOptLinearPropMatrix M ν ({0} : Finset (Fin 3)) 1 ≠ 0 := by
    intro hzero
    have h20 : bayesOptLinearPropMatrix M ν ({0} : Finset (Fin 3)) 1 ⟨2, by decide⟩
        ⟨0, Finset.mem_singleton_self 0⟩ = 0 := by rw [hzero, Matrix.zero_apply]
    rw [bayesOptLinearPropMatrix_def, optLinearPropMatrix_singleton_apply] at h20
    have hV : 0 < posteriorMeanMatrix M ν 0 0 + (1 : ℝ) ^ 2 :=
      add_pos_of_nonneg_of_pos (hmean_psd.posSemidef (by norm_num)).diag_nonneg (by positivity)
    linarith [(optSingleRevealCoeff_eq_zero_iff hV).mp h20]
  refine ⟨G, dG, M, ν, hprob, hM_false_psd, hM_true_psd, hmean_psd, h01_lt, h02_gt,
    fun hnn ↦ not_le.mpr h01_lt (hnn.apply 0 1), hVS, hopt_ne, ?_⟩
  simp_rw [integral_quadraticPropGain_eq hM_int]
  exact quadraticPropGain_lt_opt_of_ne (isSymm_posteriorMeanMatrix hM_symm ν) hVS hopt_ne.symm

end NonVacuity

end Papers.arxiv_2610_04989
