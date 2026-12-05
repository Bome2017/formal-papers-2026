module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurkirat Wadhwa, "When Protection Hurts: A
   Cytokine Storm Theory of Supply Chain Overreaction", arXiv:2610.33750,
   https://arxiv.org/abs/2610.33750. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gurkirat Wadhwa,
"When Protection Hurts: A Cytokine Storm Theory of Supply Chain Overreaction",
arXiv:2610.33750 (v1), https://arxiv.org/abs/2610.33750.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2610_33750/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Papers.arxiv_2610_33750.Defs

import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import PaperLib.LinearAlgebra.Matrix.Substochastic

/-!
# Spectral Cascade Dichotomy and Network Cytokine Storm Amplification

This module establishes the spectral cascade dichotomy for behavioral response contagion across
interconnected supply networks:

1. **Finite-horizon expansion and order properties**: `SupplyChainStorm.networkDynamics_eq_sum`
   identifies the $t$-step iterative response $R^{(t)}$ with the partial Neumann sum
   $\sum_{k=0}^{t-1} (\beta^k A^k) b$, and `SupplyChainStorm.networkDynamics_nonneg` and
   `SupplyChainStorm.networkDynamics_mono` prove entrywise nonnegativity and monotonicity in time.
2. **Nonnegative scalar scaling of the Perron root**: `SupplyChainStorm.perronRoot_smul_of_nonneg`
   proves $(\beta A).\mathrm{perronRoot} = \beta \cdot A.\mathrm{perronRoot}$ for $\beta \ge 0$.
3. **Subcritical convergent regime ($\beta \rho(A) < 1$)**: invertibility of $I - \beta A$,
   convergence of the matrix Neumann series $\sum_{k=0}^\infty \beta^k A^k = (I - \beta A)^{-1}$
   and vector series $R^\star = \sum_{k=0}^\infty \beta^k A^k b$, uniqueness and entrywise
   nonnegativity (and strict positivity under irreducibility and $\beta > 0$) of the equilibrium
   $R^\star$, and convergence $R^{(t)} \to R^\star$ as $t \to \infty$, bundled in
   `SupplyChainStorm.network_cascade_subcritical`.
4. **Critical and supercritical cascade regime ($\beta \rho(A) \ge 1$)**: existence of a strictly
   positive left Perron eigenvector $w$ satisfying
   $w^\top R^{(t)} = (w^\top b) \sum_{k=0}^{t-1} (\beta \rho(A))^k$, divergence of the aggregate
   network response $\sum_i R_i^{(t)}$, supremum norm $\|R^{(t)}\|$, and every firm's individual
   response $R_i^{(t)}$ to $+\infty$ whenever $b \ge 0$ and $b \ne 0$, non-existence of any
   convergent limit, and divergence of `networkCSI` into `IsNetworkCytokineStorm` under baseline
   proportional responses $b_i = \alpha D_i$.
5. **Concrete three-firm network and localized-shock cascade**: explicit hollow complete-network
   adjacency matrix `SupplyChainStorm.threeFirmAdj` with Perron root $2$, subcritical convergence
   at $\beta = 2/5$ ($\beta \rho(A) = 4/5 < 1$), and supercritical cascade at $\beta = 3/5$
   ($\beta \rho(A) = 6/5 \ge 1$) from a unit shock `SupplyChainStorm.localizedShock` concentrated
   at a single firm whose initial response lies below the storm threshold.

## Main declarations

* Finite-horizon dynamics and Perron scaling:
  - `SupplyChainStorm.networkDynamics_eq_sum`
  - `SupplyChainStorm.networkDynamics_nonneg`
  - `SupplyChainStorm.networkDynamics_mono`
  - `SupplyChainStorm.perronRoot_smul_of_nonneg`
* Subcritical regime ($\beta \rho(A) < 1$):
  - `SupplyChainStorm.isUnit_one_sub_smul_of_mul_perronRoot_lt`
  - `SupplyChainStorm.hasSum_smul_pow_inv_one_sub_smul`
  - `SupplyChainStorm.hasSum_networkEquilibrium`
  - `SupplyChainStorm.networkEquilibrium_eq_tsum`
  - `SupplyChainStorm.isNetworkEquilibrium_iff_eq_networkEquilibrium`
  - `SupplyChainStorm.networkEquilibrium_nonneg`
  - `SupplyChainStorm.networkEquilibrium_pos_of_isIrreducible`
  - `SupplyChainStorm.tendsto_networkDynamics_networkEquilibrium`
  - `SupplyChainStorm.network_cascade_subcritical`
* Critical and supercritical cascade regime ($\beta \rho(A) \ge 1$):
  - `SupplyChainStorm.exists_pos_left_eigenvector_dotProduct_networkDynamics`
  - `SupplyChainStorm.tendsto_sum_networkDynamics_atTop`
  - `SupplyChainStorm.tendsto_norm_networkDynamics_atTop`
  - `SupplyChainStorm.tendsto_apply_networkDynamics_atTop`
  - `SupplyChainStorm.not_exists_tendsto_networkDynamics`
  - `SupplyChainStorm.tendsto_networkCSI_networkDynamics_atTop`
  - `SupplyChainStorm.eventually_isNetworkCytokineStorm_networkDynamics`
* Concrete three-firm network and localized-shock storm witness:
  - `SupplyChainStorm.threeFirmAdj`, `SupplyChainStorm.isIrreducible_threeFirmAdj`,
    `SupplyChainStorm.perronRoot_threeFirmAdj`
  - `SupplyChainStorm.threeFirm_subcritical_converges`
  - `SupplyChainStorm.localizedShock`, `SupplyChainStorm.threeFirm_localized_shock_storm`

## Source correspondence

Source file: `ValueTools_2026_Final_Submission-2.tex`
(`arXiv:2610.33750v1`):

* Section 5:
  -  and : `networkDynamics_eq_sum`,
    `perronRoot_smul_of_nonneg`, `isUnit_one_sub_smul_of_mul_perronRoot_lt`,
    `hasSum_smul_pow_inv_one_sub_smul`, `hasSum_networkEquilibrium`, `networkEquilibrium_eq_tsum`,
    `isNetworkEquilibrium_iff_eq_networkEquilibrium`, `networkEquilibrium_nonneg`,
    `tendsto_networkDynamics_networkEquilibrium`, `network_cascade_subcritical`.
  -  and :
    `exists_pos_left_eigenvector_dotProduct_networkDynamics`, `tendsto_sum_networkDynamics_atTop`,
    `tendsto_norm_networkDynamics_atTop`, `tendsto_apply_networkDynamics_atTop`,
    `not_exists_tendsto_networkDynamics`.
  - Network storm amplification discussion following :
    `tendsto_networkCSI_networkDynamics_atTop`, `eventually_isNetworkCytokineStorm_networkDynamics`.
* Section 6.3:
  `threeFirmAdj`, `threeFirm_subcritical_converges`, `localizedShock`,
  `threeFirm_localized_shock_storm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SupplyChainStorm

open Filter
open scoped Matrix Topology

/-! ### 1. Finite-horizon expansion, nonnegativity, and monotonicity of `networkDynamics` -/

section Dynamics

/-- At horizon $t$, the iterative contagion response $R^{(t)}$ equals the partial Neumann sum
$\sum_{k=0}^{t-1} (\beta^k A^k) b$. -/
theorem networkDynamics_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (β : ℝ) (b : ι → ℝ) (t : ℕ) :
    networkDynamics A β b t = ∑ k ∈ Finset.range t, (β ^ k • A ^ k) *ᵥ b := by
  induction t with
  | zero =>
    rw [networkDynamics_zero, Finset.range_zero, Finset.sum_empty]
  | succ t ih =>
    rw [networkDynamics_succ, ih, Finset.sum_range_succ']
    have hlin : A *ᵥ ∑ k ∈ Finset.range t, (β ^ k • A ^ k) *ᵥ b =
        ∑ k ∈ Finset.range t, A *ᵥ ((β ^ k • A ^ k) *ᵥ b) :=
      map_sum (Matrix.mulVecLin A) (fun k ↦ (β ^ k • A ^ k) *ᵥ b) (Finset.range t)
    have hstep (k : ℕ) :
        β • (A *ᵥ ((β ^ k • A ^ k) *ᵥ b)) = (β ^ (k + 1) • A ^ (k + 1)) *ᵥ b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_smul, ← pow_succ', ← Matrix.smul_mulVec, smul_smul,
        ← pow_succ']
    rw [hlin, Finset.smul_sum, pow_zero, pow_zero, one_smul, Matrix.one_mulVec, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ hstep k

/-- For an entrywise nonnegative interaction matrix $A \ge 0$, contagion strength $\beta \ge 0$,
and baseline response $b \ge 0$, every iterate $R^{(t)}$ of `networkDynamics` is entrywise
nonnegative. -/
theorem networkDynamics_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {β : ℝ} {b : ι → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hβ : 0 ≤ β) (hb : 0 ≤ b) (t : ℕ) :
    0 ≤ networkDynamics A β b t := by
  induction t with
  | zero =>
    rw [networkDynamics_zero]
  | succ t ih =>
    rw [networkDynamics_succ]
    intro i
    exact add_nonneg (hb i) (mul_nonneg hβ (Matrix.mulVec_nonneg hA ih i))

/-- For $A \ge 0$, $\beta \ge 0$, and $b \ge 0$, the iterative contagion sequence
$t \mapsto R^{(t)}$ is entrywise nondecreasing in $t$. -/
theorem networkDynamics_mono {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {β : ℝ} {b : ι → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hβ : 0 ≤ β) (hb : 0 ≤ b) :
    Monotone (networkDynamics A β b) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  induction t with
  | zero =>
    rw [networkDynamics_zero, networkDynamics_one]
    exact hb
  | succ t ih =>
    rw [networkDynamics_succ, networkDynamics_succ]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ)
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hA i j)

end Dynamics

/-! ### 2. Nonnegative scalar scaling of `Matrix.perronRoot` -/

section PerronScaling

/-- Scaling a real square matrix $A$ by a nonnegative scalar $\beta \ge 0$ scales its Perron root
by $\beta$: $(\beta A).\mathrm{perronRoot} = \beta \cdot A.\mathrm{perronRoot}$. -/
theorem perronRoot_smul_of_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {β : ℝ}
    (hβ : 0 ≤ β) : (β • A).perronRoot = β * A.perronRoot := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have hmap : (β • A).map Complex.ofReal = (β : ℂ) • A.map Complex.ofReal := by
    ext i j
    simp
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius, hmap,
    gelfandRadius_smul, Complex.norm_real, Real.norm_of_nonneg hβ]

end PerronScaling

/-! ### 3. Subcritical convergent regime ($\beta \rho(A) < 1$) -/

section Subcritical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the subcritical regime $\beta \ge 0$ and $\beta \cdot A.\mathrm{perronRoot} < 1$, the matrix
$I - \beta A$ is invertible. -/
theorem isUnit_one_sub_smul_of_mul_perronRoot_lt {A : Matrix ι ι ℝ} {β : ℝ}
    (hβ : 0 ≤ β) (hlt : β * A.perronRoot < 1) :
    IsUnit ((1 : Matrix ι ι ℝ) - β • A) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one ((perronRoot_smul_of_nonneg hβ).trans_lt hlt)

/-- In the subcritical regime $\beta \ge 0$ and $\beta \cdot A.\mathrm{perronRoot} < 1$, the matrix
Neumann series $\sum_{k=0}^\infty \beta^k A^k$ converges to $(I - \beta A)^{-1}$. -/
theorem hasSum_smul_pow_inv_one_sub_smul {A : Matrix ι ι ℝ} {β : ℝ}
    (hβ : 0 ≤ β) (hlt : β * A.perronRoot < 1) :
    HasSum (fun k : ℕ ↦ β ^ k • A ^ k) ((1 : Matrix ι ι ℝ) - β • A)⁻¹ := by
  simpa only [smul_pow] using
    Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
      ((perronRoot_smul_of_nonneg hβ).trans_lt hlt)

/-- In the subcritical regime $\beta \ge 0$ and $\beta \cdot A.\mathrm{perronRoot} < 1$, the vector
Neumann series $\sum_{k=0}^\infty (\beta^k A^k) b$ converges to `networkEquilibrium A β b`. -/
theorem hasSum_networkEquilibrium {A : Matrix ι ι ℝ} {β : ℝ}
    (hβ : 0 ≤ β) (hlt : β * A.perronRoot < 1) (b : ι → ℝ) :
    HasSum (fun k : ℕ ↦ (β ^ k • A ^ k) *ᵥ b) (networkEquilibrium A β b) := by
  have hmat := hasSum_smul_pow_inv_one_sub_smul hβ hlt
  rw [networkEquilibrium_def, Pi.hasSum]
  intro i
  exact hasSum_sum fun j _ ↦ (Pi.hasSum.mp (Pi.hasSum.mp hmat i) j).mul_right (b j)

/-- Explicit `tsum` expansion $R^\star = \sum_{k=0}^\infty (\beta^k A^k) b$ of the closed-form
network equilibrium in the subcritical regime $\beta \ge 0$,
$\beta \cdot A.\mathrm{perronRoot} < 1$. -/
theorem networkEquilibrium_eq_tsum {A : Matrix ι ι ℝ} {β : ℝ}
    (hβ : 0 ≤ β) (hlt : β * A.perronRoot < 1) (b : ι → ℝ) :
    networkEquilibrium A β b = ∑' k : ℕ, (β ^ k • A ^ k) *ᵥ b :=
  (hasSum_networkEquilibrium hβ hlt b).tsum_eq.symm

/-- In the subcritical regime $\beta \ge 0$ and $\beta \cdot A.\mathrm{perronRoot} < 1$, a response
vector $R$ satisfies the behavioral equilibrium fixed-point equation $R = b + \beta A R$ if and
only if $R = \mathrm{networkEquilibrium}\; A\; \beta\; b$. -/
theorem isNetworkEquilibrium_iff_eq_networkEquilibrium {A : Matrix ι ι ℝ} {β : ℝ}
    (hβ : 0 ≤ β) (hlt : β * A.perronRoot < 1) (b R : ι → ℝ) :
    IsNetworkEquilibrium A β b R ↔ R = networkEquilibrium A β b := by
  have hdet : IsUnit ((1 : Matrix ι ι ℝ) - β • A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_mul_perronRoot_lt hβ hlt)
  rw [isNetworkEquilibrium_iff_one_sub_mulVec, networkEquilibrium_def]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- For $A \ge 0$, $\beta \ge 0$, $b \ge 0$, and $\beta \cdot A.\mathrm{perronRoot} < 1$, the
network equilibrium $R^\star = (I - \beta A)^{-1} b$ is entrywise nonnegative. -/
theorem networkEquilibrium_nonneg {A : Matrix ι ι ℝ} {β : ℝ} {b : ι → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hβ : 0 ≤ β) (hb : 0 ≤ b) (hlt : β * A.perronRoot < 1) :
    0 ≤ networkEquilibrium A β b := by
  have hinv := Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
    (fun i j ↦ mul_nonneg hβ (hA i j)) ((perronRoot_smul_of_nonneg hβ).trans_lt hlt)
  rw [networkEquilibrium_def]
  intro i
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hinv i j) (hb j)

/-- For an irreducible matrix $A$, strictly positive contagion strength $\beta > 0$ with
$\beta \cdot A.\mathrm{perronRoot} < 1$, and any nonzero nonnegative baseline $b \ge 0$, $b \ne 0$,
every firm's equilibrium response `networkEquilibrium A β b i` is strictly positive. -/
theorem networkEquilibrium_pos_of_isIrreducible {A : Matrix ι ι ℝ} {β : ℝ} {b : ι → ℝ}
    (hA : A.IsIrreducible) (hβ : 0 < β) (hb0 : 0 ≤ b) (hb_ne : b ≠ 0)
    (hlt : β * A.perronRoot < 1) (i : ι) :
    0 < networkEquilibrium A β b i := by
  have hβA : (β • A).IsIrreducible := by
    have hnn : ∀ x y, 0 ≤ (β • A) x y := fun x y ↦ mul_nonneg hβ.le (hA.nonneg x y)
    rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
    intro x y
    obtain ⟨m, hm1, hm⟩ := hA.hasAccess x y
    exact ⟨m, hm1, by
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
      exact mul_pos (pow_pos hβ m) hm⟩
  have hinv := Matrix.inv_one_sub_pos_of_isIrreducible_of_perronRoot_lt_one hβA
    ((perronRoot_smul_of_nonneg hβ.le).trans_lt hlt)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb_ne
  have hj₀_pos : 0 < b j₀ := lt_of_le_of_ne (hb0 j₀) hj₀.symm
  rw [networkEquilibrium_def]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hinv i j).le (hb0 j))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (hinv i j₀) hj₀_pos⟩

/-- In the subcritical regime $\beta \ge 0$ and $\beta \cdot A.\mathrm{perronRoot} < 1$, the
discrete-time contagion dynamics $R^{(t)}$ converge to `networkEquilibrium A β b` as
$t \to \infty$. -/
theorem tendsto_networkDynamics_networkEquilibrium {A : Matrix ι ι ℝ} {β : ℝ}
    (hβ : 0 ≤ β) (hlt : β * A.perronRoot < 1) (b : ι → ℝ) :
    Filter.Tendsto (networkDynamics A β b) Filter.atTop (nhds (networkEquilibrium A β b)) := by
  rw [funext (networkDynamics_eq_sum A β b)]
  exact (hasSum_networkEquilibrium hβ hlt b).tendsto_sum_nat

/-- Subcritical network cascade theorem: for an irreducible matrix $A$, $\beta \ge 0$, $b \ge 0$,
and $\beta \cdot A.\mathrm{perronRoot} < 1$, the fixed-point equation $R = b + \beta A R$ admits a
unique nonnegative solution, namely
$R^\star = (I - \beta A)^{-1} b = \sum_{k=0}^\infty \beta^k A^k b$, and the iterative contagion
process $R^{(t)}$ converges to $R^\star$ as $t \to \infty$. -/
theorem network_cascade_subcritical {A : Matrix ι ι ℝ} {β : ℝ} {b : ι → ℝ}
    (hA : A.IsIrreducible) (hβ : 0 ≤ β) (hb : 0 ≤ b) (hlt : β * A.perronRoot < 1) :
    (∃! R : ι → ℝ, 0 ≤ R ∧ IsNetworkEquilibrium A β b R) ∧
      0 ≤ networkEquilibrium A β b ∧
      IsNetworkEquilibrium A β b (networkEquilibrium A β b) ∧
      HasSum (fun k : ℕ ↦ (β ^ k • A ^ k) *ᵥ b) (networkEquilibrium A β b) ∧
      Filter.Tendsto (networkDynamics A β b) Filter.atTop (nhds (networkEquilibrium A β b)) := by
  have hnn : 0 ≤ networkEquilibrium A β b :=
    networkEquilibrium_nonneg hA.nonneg hβ hb hlt
  have heq : IsNetworkEquilibrium A β b (networkEquilibrium A β b) :=
    (isNetworkEquilibrium_iff_eq_networkEquilibrium hβ hlt b _).mpr rfl
  refine ⟨⟨networkEquilibrium A β b, ⟨hnn, heq⟩, fun R ⟨_, hR⟩ ↦
    (isNetworkEquilibrium_iff_eq_networkEquilibrium hβ hlt b R).mp hR⟩,
    hnn, heq, hasSum_networkEquilibrium hβ hlt b,
    tendsto_networkDynamics_networkEquilibrium hβ hlt b⟩

end Subcritical

/-! ### 4. Critical and supercritical cascade regime ($\beta \rho(A) \ge 1$) -/

section Supercritical

variable {ι : Type*} [Fintype ι]

private lemma pos_of_one_le_mul_perronRoot {A : Matrix ι ι ℝ} {β : ℝ}
    (hge : 1 ≤ β * A.perronRoot) : 0 < β := by
  by_contra! hle
  linarith [mul_nonpos_of_nonpos_of_nonneg hle (Matrix.perronRoot_nonneg A)]

private lemma networkDynamics_add [DecidableEq ι] (A : Matrix ι ι ℝ) (β : ℝ) (b : ι → ℝ)
    (t m : ℕ) :
    networkDynamics A β b (t + m) =
      networkDynamics A β b m + (β ^ m • A ^ m) *ᵥ networkDynamics A β b t := by
  induction m with
  | zero =>
    rw [Nat.add_zero, networkDynamics_zero, zero_add, pow_zero, pow_zero, one_smul,
      Matrix.one_mulVec]
  | succ m ih =>
    rw [← Nat.add_assoc, networkDynamics_succ, ih, networkDynamics_succ, Matrix.mulVec_add,
      smul_add, add_assoc]
    congr 2
    rw [Matrix.mulVec_mulVec, Matrix.mul_smul, ← pow_succ', ← Matrix.smul_mulVec, smul_smul,
      ← pow_succ']

/-- For an irreducible matrix $A$, any scalar $\beta$, and any nonzero nonnegative vector $b \ge 0$,
$b \ne 0$, there exists a strictly positive left Perron eigenvector $w$ of $A$ such that
$w^\top b > 0$ and
$w^\top R^{(t)} = (w^\top b) \sum_{k=0}^{t-1} (\beta \cdot A.\mathrm{perronRoot})^k$ for every
$t \in \mathbb{N}$. -/
theorem exists_pos_left_eigenvector_dotProduct_networkDynamics {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (β : ℝ) {b : ι → ℝ} (hb0 : 0 ≤ b) (hb_ne : b ≠ 0) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* A = A.perronRoot • w ∧ 0 < w ⬝ᵥ b ∧
      ∀ t : ℕ, w ⬝ᵥ networkDynamics A β b t =
        (w ⬝ᵥ b) * ∑ k ∈ Finset.range t, (β * A.perronRoot) ^ k := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb_ne
  have _ : Nonempty ι := ⟨j₀⟩
  obtain ⟨r, _, hr_eq, _, w, _, hw, _, hAw, _⟩ := hA.exists_normalized_perron_eigenvectors
  have hwA : w ᵥ* A = A.perronRoot • w := by
    rwa [Matrix.mulVec_transpose, hr_eq] at hAw
  have hb_pos : 0 < b j₀ := lt_of_le_of_ne (hb0 j₀) hj₀.symm
  have hwb : 0 < w ⬝ᵥ b := Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i).le (hb0 i))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (hw j₀) hb_pos⟩
  refine ⟨w, hw, hwA, hwb, fun t ↦ ?_⟩
  induction t with
  | zero =>
    rw [networkDynamics_zero, dotProduct_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ t ih =>
    rw [networkDynamics_succ, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Matrix.dotProduct_mulVec, hwA, smul_dotProduct, smul_eq_mul, ih, Finset.sum_range_succ',
      pow_zero]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    ring

/-- When $A$ is irreducible, $1 \le \beta \cdot A.\mathrm{perronRoot}$, $b \ge 0$, and $b \ne 0$,
the aggregate network response $\sum_i R_i^{(t)}$ diverges to $+\infty$ as $t \to \infty$. -/
theorem tendsto_sum_networkDynamics_atTop {A : Matrix ι ι ℝ} {β : ℝ} {b : ι → ℝ}
    (hA : A.IsIrreducible) (hge : 1 ≤ β * A.perronRoot) (hb0 : 0 ≤ b) (hb_ne : b ≠ 0) :
    Filter.Tendsto (fun t ↦ ∑ i, networkDynamics A β b t i) Filter.atTop Filter.atTop := by
  obtain ⟨j₀, _⟩ := Function.ne_iff.mp hb_ne
  have _ : Nonempty ι := ⟨j₀⟩
  have hβ : 0 < β := pos_of_one_le_mul_perronRoot hge
  obtain ⟨w, hw, _, hwb, hdot⟩ :=
    exists_pos_left_eigenvector_dotProduct_networkDynamics hA β hb0 hb_ne
  let W : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hW_pos : 0 < W := lt_of_lt_of_le (hw j₀) (Finset.le_sup' w (Finset.mem_univ j₀))
  have hlin : Tendsto (fun t : ℕ ↦ (W⁻¹ * (w ⬝ᵥ b)) * (t : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos (inv_pos.mpr hW_pos) hwb) tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (fun t ↦ ?_) hlin
  have hR_nn : 0 ≤ networkDynamics A β b t := networkDynamics_nonneg hA.nonneg hβ.le hb0 t
  have h1 : (t : ℝ) ≤ ∑ k ∈ Finset.range t, (β * A.perronRoot) ^ k := by
    calc (t : ℝ) = ∑ _k ∈ Finset.range t, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range t, (β * A.perronRoot) ^ k :=
          Finset.sum_le_sum fun k _ ↦ one_le_pow₀ hge
  have h2 : w ⬝ᵥ networkDynamics A β b t ≤ W * ∑ i, networkDynamics A β b t i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.le_sup' w (Finset.mem_univ i)) (hR_nn i)
  have h3 : (w ⬝ᵥ b) * (t : ℝ) ≤ W * ∑ i, networkDynamics A β b t i :=
    (mul_le_mul_of_nonneg_left h1 hwb.le).trans ((hdot t).symm.trans_le h2)
  calc (W⁻¹ * (w ⬝ᵥ b)) * (t : ℝ)
      = W⁻¹ * ((w ⬝ᵥ b) * (t : ℝ)) := by ring
    _ ≤ W⁻¹ * (W * ∑ i, networkDynamics A β b t i) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hW_pos.le)
    _ = ∑ i, networkDynamics A β b t i := inv_mul_cancel_left₀ hW_pos.ne' _

/-- When $A$ is irreducible, $1 \le \beta \cdot A.\mathrm{perronRoot}$, $b \ge 0$, and $b \ne 0$,
the supremum norm $\|R^{(t)}\|$ of `networkDynamics` diverges to $+\infty$ as $t \to \infty$. -/
theorem tendsto_norm_networkDynamics_atTop {A : Matrix ι ι ℝ} {β : ℝ} {b : ι → ℝ}
    (hA : A.IsIrreducible) (hge : 1 ≤ β * A.perronRoot) (hb0 : 0 ≤ b) (hb_ne : b ≠ 0) :
    Filter.Tendsto (fun t ↦ ‖networkDynamics A β b t‖) Filter.atTop Filter.atTop := by
  obtain ⟨j₀, _⟩ := Function.ne_iff.mp hb_ne
  have _ : Nonempty ι := ⟨j₀⟩
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := Tendsto.const_mul_atTop (inv_pos.mpr hcard)
    (tendsto_sum_networkDynamics_atTop hA hge hb0 hb_ne)
  refine tendsto_atTop_mono (fun t ↦ ?_) hsum
  have hle : ∑ i, networkDynamics A β b t i ≤ (Fintype.card ι : ℝ) * ‖networkDynamics A β b t‖ := by
    calc ∑ i, networkDynamics A β b t i
        ≤ ∑ _i : ι, ‖networkDynamics A β b t‖ := Finset.sum_le_sum fun i _ ↦
          (le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_le_pi_norm (networkDynamics A β b t) i)
      _ = (Fintype.card ι : ℝ) * ‖networkDynamics A β b t‖ := by simp
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ i, networkDynamics A β b t i
      ≤ (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * ‖networkDynamics A β b t‖) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard.le)
    _ = ‖networkDynamics A β b t‖ := inv_mul_cancel_left₀ hcard.ne' _

/-- When $A$ is irreducible, $1 \le \beta \cdot A.\mathrm{perronRoot}$, $b \ge 0$, and $b \ne 0$,
every individual firm's response $R_i^{(t)}$ diverges to $+\infty$ as $t \to \infty$. -/
theorem tendsto_apply_networkDynamics_atTop {A : Matrix ι ι ℝ} {β : ℝ} {b : ι → ℝ}
    (hA : A.IsIrreducible) (hge : 1 ≤ β * A.perronRoot) (hb0 : 0 ≤ b) (hb_ne : b ≠ 0) (i : ι) :
    Filter.Tendsto (fun t ↦ networkDynamics A β b t i) Filter.atTop Filter.atTop := by
  classical
  have _ : Nonempty ι := ⟨i⟩
  have hβ : 0 < β := pos_of_one_le_mul_perronRoot hge
  have hmono := networkDynamics_mono hA.nonneg hβ.le hb0
  choose m hm1 hm_pos using fun j : ι ↦ hA.hasAccess i j
  let M : ℕ := Finset.univ.sup m
  let c : ι → ℝ := fun j ↦ β ^ m j * (A ^ m j) i j
  have hc_pos : ∀ j, 0 < c j := fun j ↦ mul_pos (pow_pos hβ (m j)) (hm_pos j)
  let C : ℝ := ∑ j, (c j)⁻¹
  have hC_pos : 0 < C := Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hc_pos j)) Finset.univ_nonempty
  have hstep (t : ℕ) (j : ι) :
      c j * networkDynamics A β b t j ≤ networkDynamics A β b (t + M) i := by
    have hRt_nn : ∀ l, 0 ≤ networkDynamics A β b t l :=
      fun l ↦ networkDynamics_nonneg hA.nonneg hβ.le hb0 t l
    have hRm_nn : 0 ≤ networkDynamics A β b (m j) i :=
      networkDynamics_nonneg hA.nonneg hβ.le hb0 (m j) i
    have hpow_nn : ∀ l, 0 ≤ (A ^ m j) i l := fun l ↦ Matrix.pow_apply_nonneg hA.nonneg (m j) i l
    have h1 : c j * networkDynamics A β b t j ≤
        ((β ^ m j • A ^ m j) *ᵥ networkDynamics A β b t) i := by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      calc c j * networkDynamics A β b t j
          = β ^ m j * ((A ^ m j) i j * networkDynamics A β b t j) := by ring
        _ ≤ ∑ l, β ^ m j * ((A ^ m j) i l * networkDynamics A β b t l) :=
            Finset.single_le_sum
              (fun l _ ↦ mul_nonneg (pow_nonneg hβ.le (m j)) (mul_nonneg (hpow_nn l) (hRt_nn l)))
              (Finset.mem_univ j)
    have h2 : networkDynamics A β b (t + m j) i ≤ networkDynamics A β b (t + M) i :=
      hmono (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ j)) t) i
    have h3 := congrFun (networkDynamics_add A β b t (m j)) i
    simp only [Pi.add_apply] at h3
    linarith
  have hsum_bound (t : ℕ) :
      C⁻¹ * ∑ j, networkDynamics A β b t j ≤ networkDynamics A β b (t + M) i := by
    have hsum_le : ∑ j, networkDynamics A β b t j ≤ C * networkDynamics A β b (t + M) i := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      calc networkDynamics A β b t j
          = (c j)⁻¹ * (c j * networkDynamics A β b t j) :=
            (inv_mul_cancel_left₀ (hc_pos j).ne' _).symm
        _ ≤ (c j)⁻¹ * networkDynamics A β b (t + M) i :=
            mul_le_mul_of_nonneg_left (hstep t j) (inv_nonneg.mpr (hc_pos j).le)
    calc C⁻¹ * ∑ j, networkDynamics A β b t j
        ≤ C⁻¹ * (C * networkDynamics A β b (t + M) i) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hC_pos.le)
      _ = networkDynamics A β b (t + M) i := inv_mul_cancel_left₀ hC_pos.ne' _
  have hshift : Tendsto (fun n : ℕ ↦ C⁻¹ * ∑ j, networkDynamics A β b (n - M) j) atTop atTop :=
    (Tendsto.const_mul_atTop (inv_pos.mpr hC_pos)
      (tendsto_sum_networkDynamics_atTop hA hge hb0 hb_ne)).comp (tendsto_sub_atTop_nat M)
  refine tendsto_atTop_mono' atTop ?_ hshift
  filter_upwards [eventually_ge_atTop M] with n hn
  simpa only [Nat.sub_add_cancel hn] using hsum_bound (n - M)

/-- In the critical and supercritical regime $1 \le \beta \cdot A.\mathrm{perronRoot}$ with $A$
irreducible, $b \ge 0$, and $b \ne 0$, the iterative contagion sequence `networkDynamics A β b`
admits no convergent limit in $\iota \to \mathbb{R}$. -/
theorem not_exists_tendsto_networkDynamics {A : Matrix ι ι ℝ} {β : ℝ} {b : ι → ℝ}
    (hA : A.IsIrreducible) (hge : 1 ≤ β * A.perronRoot) (hb0 : 0 ≤ b) (hb_ne : b ≠ 0) :
    ¬ ∃ R : ι → ℝ, Filter.Tendsto (networkDynamics A β b) Filter.atTop (nhds R) := by
  rintro ⟨R, hR⟩
  have hbdd : ∀ᶠ t in atTop, ‖networkDynamics A β b t‖ < ‖R‖ + 1 :=
    hR.norm.eventually (gt_mem_nhds (lt_add_one ‖R‖))
  have hdiv : ∀ᶠ t in atTop, ‖R‖ + 1 ≤ ‖networkDynamics A β b t‖ :=
    (tendsto_norm_networkDynamics_atTop hA hge hb0 hb_ne).eventually_ge_atTop (‖R‖ + 1)
  obtain ⟨t, ht1, ht2⟩ := (hbdd.and hdiv).exists
  linarith

/-- Under baseline proportional responses $b_i = \alpha D_i$ with $\alpha > 0$, $\theta > 0$,
$D \ge 0$, and $D \ne 0$, whenever $A$ is irreducible and $1 \le \beta \cdot A.\mathrm{perronRoot}$,
the network Cytokine Storm Index along `networkDynamics` diverges to $+\infty$. -/
theorem tendsto_networkCSI_networkDynamics_atTop {A : Matrix ι ι ℝ} {β α θ : ℝ} {D : ι → ℝ}
    (hA : A.IsIrreducible) (hge : 1 ≤ β * A.perronRoot) (hα : 0 < α) (hθ : 0 < θ)
    (hD0 : 0 ≤ D) (hD_ne : D ≠ 0) :
    Filter.Tendsto
      (fun t ↦ networkCSI D θ (networkDynamics A β (baselineResponse α D) t))
      Filter.atTop Filter.atTop := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hD_ne
  have hi₀_pos : 0 < D i₀ := lt_of_le_of_ne (hD0 i₀) hi₀.symm
  have hsumD : 0 < ∑ i, D i :=
    Finset.sum_pos' (fun i _ ↦ hD0 i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
  have hb0 : 0 ≤ baselineResponse α D := baselineResponse_nonneg hα.le hD0
  have hb_ne : baselineResponse α D ≠ 0 := baselineResponse_ne_zero hα.ne' hD_ne
  have hcoord := tendsto_apply_networkDynamics_atTop hA hge hb0 hb_ne i₀
  have hsq : Tendsto
      (fun t ↦ (θ / ∑ i, D i) * (networkDynamics A β (baselineResponse α D) t i₀) ^ 2)
      atTop atTop := by
    refine Tendsto.const_mul_atTop (div_pos hθ hsumD) ?_
    refine tendsto_atTop_mono' atTop ?_ hcoord
    filter_upwards [hcoord.eventually_ge_atTop 1] with t ht
    nlinarith
  refine tendsto_atTop_mono (fun t ↦ ?_) hsq
  rw [networkCSI_eq, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hsumD.le
  exact Finset.single_le_sum (fun i _ ↦ mul_nonneg hθ.le (sq_nonneg _)) (Finset.mem_univ i₀)

/-- Under baseline proportional responses $b_i = \alpha D_i$ with $\alpha > 0$, $\theta > 0$,
$D \ge 0$, and $D \ne 0$, whenever $A$ is irreducible and $1 \le \beta \cdot A.\mathrm{perronRoot}$,
the network response eventually enters `IsNetworkCytokineStorm` for all sufficiently large times
$t$ — even if the exogenous disruption is arbitrarily small or concentrated in a single firm. -/
theorem eventually_isNetworkCytokineStorm_networkDynamics {A : Matrix ι ι ℝ} {β α θ : ℝ}
    {D : ι → ℝ} (hA : A.IsIrreducible) (hge : 1 ≤ β * A.perronRoot) (hα : 0 < α) (hθ : 0 < θ)
    (hD0 : 0 ≤ D) (hD_ne : D ≠ 0) :
    ∀ᶠ t in Filter.atTop,
      IsNetworkCytokineStorm D θ (networkDynamics A β (baselineResponse α D) t) := by
  filter_upwards [(tendsto_networkCSI_networkDynamics_atTop hA hge hα hθ hD0
    hD_ne).eventually_gt_atTop 1] with t ht
  exact isNetworkCytokineStorm_iff.mpr ht

end Supercritical

/-! ### 5. Concrete three-firm network witness and localized-shock cascade -/

section ThreeFirmWitness

/-- Symmetric hollow adjacency matrix of the complete three-firm interaction network, with unit
off-diagonal influence weights and zero self-loops. -/
def threeFirmAdj : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem threeFirmAdj_def :
    threeFirmAdj = Matrix.of fun i j ↦ if i = j then 0 else 1 :=
  rfl

@[simp, grind =]
theorem threeFirmAdj_apply (i j : Fin 3) :
    threeFirmAdj i j = if i = j then 0 else 1 :=
  rfl

/-- The complete three-firm hollow adjacency matrix `threeFirmAdj` is irreducible. -/
theorem isIrreducible_threeFirmAdj : threeFirmAdj.IsIrreducible := by
  have hnn : ∀ i j : Fin 3, 0 ≤ threeFirmAdj i j := fun i j ↦ by
    rw [threeFirmAdj_apply]
    split_ifs <;> norm_num
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  intro i j
  by_cases hij : i = j
  · subst hij
    have hne : i ≠ i + 1 := by fin_cases i <;> decide
    have h1 : Matrix.HasAccess threeFirmAdj i (i + 1) :=
      Matrix.hasAccess_of_pos (by simp [hne])
    have h2 : Matrix.HasAccess threeFirmAdj (i + 1) i :=
      Matrix.hasAccess_of_pos (by simp [hne.symm])
    exact h1.trans hnn h2
  · exact Matrix.hasAccess_of_pos (by simp [hij])

/-- The complete three-firm hollow adjacency matrix `threeFirmAdj` has Perron root $2$. -/
theorem perronRoot_threeFirmAdj : threeFirmAdj.perronRoot = 2 := by
  refine Matrix.perronRoot_eq_of_isIrreducible_mulVec isIrreducible_threeFirmAdj
    (by norm_num) (u := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- Subcritical three-firm regime at $\beta = 2/5$ ($\beta \cdot \rho(A) = 4/5 < 1$): for every
nonnegative baseline vector $b \ge 0$, the behavioral fixed-point equation admits a unique
nonnegative equilibrium `networkEquilibrium threeFirmAdj (2 / 5) b`, and `networkDynamics`
converges to it as $t \to \infty$. -/
theorem threeFirm_subcritical_converges {b : Fin 3 → ℝ} (hb : 0 ≤ b) :
    (2 / 5 : ℝ) * threeFirmAdj.perronRoot = 4 / 5 ∧
      (∃! R : Fin 3 → ℝ, 0 ≤ R ∧ IsNetworkEquilibrium threeFirmAdj (2 / 5) b R) ∧
      0 ≤ networkEquilibrium threeFirmAdj (2 / 5) b ∧
      IsNetworkEquilibrium threeFirmAdj (2 / 5) b
        (networkEquilibrium threeFirmAdj (2 / 5) b) ∧
      Filter.Tendsto (networkDynamics threeFirmAdj (2 / 5) b) Filter.atTop
        (nhds (networkEquilibrium threeFirmAdj (2 / 5) b)) := by
  have hprod : (2 / 5 : ℝ) * threeFirmAdj.perronRoot = 4 / 5 := by
    rw [perronRoot_threeFirmAdj]
    norm_num
  obtain ⟨huniq, hnn, heq, _, htend⟩ :=
    network_cascade_subcritical (β := 2 / 5) isIrreducible_threeFirmAdj (by norm_num) hb
      (by linarith)
  exact ⟨hprod, huniq, hnn, heq, htend⟩

/-- Unit disruption shock concentrated at firm `0` of the three-firm network, with zero direct
shock at firms `1` and `2`. -/
def localizedShock : Fin 3 → ℝ :=
  Pi.single 0 1

theorem localizedShock_def : localizedShock = Pi.single 0 1 :=
  rfl

@[simp, grind =]
theorem localizedShock_apply (i : Fin 3) : localizedShock i = if i = 0 then 1 else 0 := by
  rw [localizedShock_def, Pi.single_apply]

/-- Supercritical localized-shock cascade on the three-firm network at $\beta = 3/5$
($\beta \cdot \rho(A) = 6/5 \ge 1$), $\alpha = 1$, and $\theta = 1/10$: although the initial
one-step response $R^{(1)} = b$ to `localizedShock` is well below the cytokine storm threshold
($\mathrm{CSI}(R^{(1)}) = 1/10 \le 1$), network contagion drives every firm's response to $+\infty$
(including the two unshocked firms) and eventually triggers `IsNetworkCytokineStorm`. -/
theorem threeFirm_localized_shock_storm :
    (3 / 5 : ℝ) * threeFirmAdj.perronRoot = 6 / 5 ∧
      ¬ IsNetworkCytokineStorm localizedShock (1 / 10)
        (networkDynamics threeFirmAdj (3 / 5) (baselineResponse 1 localizedShock) 1) ∧
      (∀ i : Fin 3, Filter.Tendsto
        (fun t ↦ networkDynamics threeFirmAdj (3 / 5) (baselineResponse 1 localizedShock) t i)
        Filter.atTop Filter.atTop) ∧
      Filter.Tendsto
        (fun t ↦ networkCSI localizedShock (1 / 10)
          (networkDynamics threeFirmAdj (3 / 5) (baselineResponse 1 localizedShock) t))
        Filter.atTop Filter.atTop ∧
      (∀ᶠ t in Filter.atTop, IsNetworkCytokineStorm localizedShock (1 / 10)
        (networkDynamics threeFirmAdj (3 / 5) (baselineResponse 1 localizedShock) t)) := by
  have hprod : (3 / 5 : ℝ) * threeFirmAdj.perronRoot = 6 / 5 := by
    rw [perronRoot_threeFirmAdj]
    norm_num
  have hge : 1 ≤ (3 / 5 : ℝ) * threeFirmAdj.perronRoot := by linarith
  have hD0 : 0 ≤ localizedShock := fun i ↦ by
    rw [localizedShock_apply]
    split_ifs <;> norm_num
  have hD_ne : localizedShock ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp at h0
  have hnot1 : ¬ IsNetworkCytokineStorm localizedShock (1 / 10)
      (networkDynamics threeFirmAdj (3 / 5) (baselineResponse 1 localizedShock) 1) := by
    rw [isNetworkCytokineStorm_iff, networkDynamics_one, networkCSI_eq]
    norm_num [Fin.sum_univ_three]
  exact ⟨hprod, hnot1,
    tendsto_apply_networkDynamics_atTop isIrreducible_threeFirmAdj hge
      (baselineResponse_nonneg zero_le_one hD0) (baselineResponse_ne_zero one_ne_zero hD_ne),
    tendsto_networkCSI_networkDynamics_atTop isIrreducible_threeFirmAdj hge zero_lt_one
      (by norm_num) hD0 hD_ne,
    eventually_isNetworkCytokineStorm_networkDynamics isIrreducible_threeFirmAdj hge zero_lt_one
      (by norm_num) hD0 hD_ne⟩

end ThreeFirmWitness

end SupplyChainStorm
