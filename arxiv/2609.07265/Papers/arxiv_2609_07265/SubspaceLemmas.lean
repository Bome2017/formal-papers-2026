module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07265.AlternativeEquations

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Shorthand Vectors, Subspaces, and Preliminary Lemma `\label{lemM1M2M3}`

Formalization of Section 5.1–5.2 shorthand vectors (`vHatOf`, `vOf`, `wOf`), subspaces
$\mathcal{A}, \mathcal{Y}, \mathcal{Z}, \mathcal{M}$, and Lemma `\label{lemM1M2M3}`(a)–(i) of
Murad Banaji, *"On the computation of fold and cusp bifurcations in mass action networks via dual
equations"* (`arXiv:2609.07265`), under standard Lean axioms inside
`namespace Papers.arxiv_2609_07265`.

## Main declarations
- `vHatOf`, `vOf`, `wOf`, `subspaceA`, `subspaceY`, `subspaceZ`, `subspaceM`: Section 5.1–5.2
  shorthand vectors and subspaces $\mathcal{A}, \mathcal{Y}, \mathcal{Z}, \mathcal{M}$.
- `disjoint_subspaceY_subspaceZ`–`finrank_subspaceM_eq`, `lemM1M2M3`: Lemma `\label{lemM1M2M3}`
  parts (a)–(i).

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 5.1–5.2 (lines
  802–890).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology
open scoped ContDiff Matrix

/-! ## Section 5.1–5.2 Shorthand Vectors and Subspaces -/

section ShorthandAndSubspaces

variable {n m p dα dQ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}

/-- Section 5.1 shorthand vector $\hat{v}_x = A (x / x_0) \in \mathbb{R}^m$. -/
@[expose] def vHatOf (M : MassActionNetwork (Fin n) κ (Fin m) R) (x₀ x : Fin n → ℝ) :
    Fin m → ℝ := exponentMatrixReal M *ᵥ (x / x₀)
theorem vHatOf_def (M : MassActionNetwork (Fin n) κ (Fin m) R) (x₀ x : Fin n → ℝ) :
    vHatOf M x₀ x = exponentMatrixReal M *ᵥ (x / x₀) := rfl
@[simp, grind =] theorem vHatOf_apply (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (x₀ x : Fin n → ℝ) (j : Fin m) : vHatOf M x₀ x j = (exponentMatrixReal M *ᵥ (x / x₀)) j := rfl
@[simp, grind =] theorem vHatOf_zero (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (x₀ : Fin n → ℝ) : vHatOf M x₀ 0 = 0 := by
  simp [vHatOf_def, show (0 : Fin n → ℝ) / x₀ = 0 from funext fun _ ↦ zero_div _]
@[grind =] theorem vHatOf_add (M : MassActionNetwork (Fin n) κ (Fin m) R) (x₀ x y : Fin n → ℝ) :
    vHatOf M x₀ (x + y) = vHatOf M x₀ x + vHatOf M x₀ y := by
  rw [vHatOf_def, vHatOf_def, vHatOf_def, ← mulVec_add]; congr 1; ext i; simp [add_div]
@[grind =] theorem vHatOf_sub (M : MassActionNetwork (Fin n) κ (Fin m) R) (x₀ x y : Fin n → ℝ) :
    vHatOf M x₀ (x - y) = vHatOf M x₀ x - vHatOf M x₀ y := by
  rw [vHatOf_def, vHatOf_def, vHatOf_def, ← mulVec_sub]; congr 1; ext i; simp [sub_div]
@[simp, grind =] theorem vHatOf_smul (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (x₀ : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) : vHatOf M x₀ (c • x) = c • vHatOf M x₀ x := by
  rw [vHatOf_def, vHatOf_def, smul_div_assoc, mulVec_smul]
@[simp, grind =] theorem vHatOf_neg (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (x₀ x : Fin n → ℝ) : vHatOf M x₀ (-x) = -vHatOf M x₀ x := by
  rw [vHatOf_def, vHatOf_def, ← mulVec_neg]; congr 1; ext i; simp [neg_div]

/-- Section 5.1 shorthand vector $v_y = D_{1/\hat{c}_0} H y_1 \in \mathbb{R}^m$. -/
@[expose] def vOf {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (CS : FluxCrossSection M P dα) (α₀ y₁ : Fin dα → ℝ) : Fin m → ℝ :=
  CS.linPart y₁ / CS.toFun α₀
theorem vOf_def (CS : FluxCrossSection M P dα) (α₀ y₁ : Fin dα → ℝ) :
    vOf CS α₀ y₁ = CS.linPart y₁ / CS.toFun α₀ := rfl
@[simp, grind =] theorem vOf_apply (CS : FluxCrossSection M P dα) (α₀ y₁ : Fin dα → ℝ)
    (j : Fin m) : vOf CS α₀ y₁ j = CS.linPart y₁ j / CS.toFun α₀ j := rfl
@[simp, grind =] theorem vOf_zero (CS : FluxCrossSection M P dα) (α₀ : Fin dα → ℝ) :
    vOf CS α₀ 0 = 0 := by ext j; simp
@[grind =] theorem vOf_add (CS : FluxCrossSection M P dα) (α₀ y₁ z₁ : Fin dα → ℝ) :
    vOf CS α₀ (y₁ + z₁) = vOf CS α₀ y₁ + vOf CS α₀ z₁ := by ext j; simp [vOf_def, add_div]
@[grind =] theorem vOf_sub (CS : FluxCrossSection M P dα) (α₀ y₁ z₁ : Fin dα → ℝ) :
    vOf CS α₀ (y₁ - z₁) = vOf CS α₀ y₁ - vOf CS α₀ z₁ := by ext j; simp [vOf_def, sub_div]
@[simp, grind =] theorem vOf_smul (CS : FluxCrossSection M P dα) (α₀ : Fin dα → ℝ)
    (c : ℝ) (y₁ : Fin dα → ℝ) : vOf CS α₀ (c • y₁) = c • vOf CS α₀ y₁ := by
  simp [vOf_def, smul_div_assoc]
@[simp, grind =] theorem vOf_neg (CS : FluxCrossSection M P dα) (α₀ y₁ : Fin dα → ℝ) :
    vOf CS α₀ (-y₁) = -vOf CS α₀ y₁ := by ext j; simp [vOf_def, neg_div]

/-- Section 5.1 shorthand vector $w_y = y_2 / \mu_0 \in \mathbb{R}^{d_Q}$. -/
@[expose] def wOf (μ₀ y₂ : Fin dQ → ℝ) : Fin dQ → ℝ := y₂ / μ₀
theorem wOf_def (μ₀ y₂ : Fin dQ → ℝ) : wOf μ₀ y₂ = y₂ / μ₀ := rfl
@[simp, grind =] theorem wOf_apply (μ₀ y₂ : Fin dQ → ℝ) (l : Fin dQ) :
    wOf μ₀ y₂ l = y₂ l / μ₀ l := rfl
@[simp, grind =] theorem wOf_zero (μ₀ : Fin dQ → ℝ) : wOf μ₀ 0 = 0 := by ext l; simp
@[grind =] theorem wOf_add (μ₀ y₂ z₂ : Fin dQ → ℝ) :
    wOf μ₀ (y₂ + z₂) = wOf μ₀ y₂ + wOf μ₀ z₂ := by ext l; simp [wOf_def, add_div]
@[grind =] theorem wOf_sub (μ₀ y₂ z₂ : Fin dQ → ℝ) :
    wOf μ₀ (y₂ - z₂) = wOf μ₀ y₂ - wOf μ₀ z₂ := by ext l; simp [wOf_def, sub_div]
@[simp, grind =] theorem wOf_smul (μ₀ : Fin dQ → ℝ) (c : ℝ) (y₂ : Fin dQ → ℝ) :
    wOf μ₀ (c • y₂) = c • wOf μ₀ y₂ := by simp [wOf_def, smul_div_assoc]
@[simp, grind =] theorem wOf_neg (μ₀ y₂ : Fin dQ → ℝ) : wOf μ₀ (-y₂) = -wOf μ₀ y₂ := by
  ext l; simp [wOf_def, neg_div]

/-- Subspace $\mathcal{A} = \mathrm{im}(A D_{1/x_0} \Gamma) \subseteq \mathbb{R}^m$. -/
@[expose] def subspaceA (M : MassActionNetwork (Fin n) κ (Fin m) R) (x₀ : Fin n → ℝ) :
    Submodule ℝ (Fin m → ℝ) :=
  LinearMap.range ((exponentMatrixReal M * diagonal x₀⁻¹ * M.stoichiometricMatrixRing ℝ).mulVecLin)
theorem subspaceA_def (M : MassActionNetwork (Fin n) κ (Fin m) R) (x₀ : Fin n → ℝ) :
    subspaceA M x₀ = LinearMap.range ((exponentMatrixReal M * diagonal x₀⁻¹ *
      M.stoichiometricMatrixRing ℝ).mulVecLin) := rfl
@[simp, grind =] theorem mem_subspaceA_iff (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (x₀ : Fin n → ℝ) (u : Fin m → ℝ) :
    u ∈ subspaceA M x₀ ↔ ∃ z ∈ M.stoichiometricSubspace ℝ, u = vHatOf M x₀ z := by
  rw [subspaceA_def, LinearMap.mem_range, M.stoichiometricSubspace_eq_range_mulVecLin]
  simp only [mulVecLin_apply, ← mulVec_mulVec, LinearMap.mem_range]
  have hd (z : Fin n → ℝ) : diagonal x₀⁻¹ *ᵥ z = z / x₀ := by
    ext i; simp [mulVec_diagonal, inv_mul_eq_div]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨_, ⟨s, rfl⟩, by rw [vHatOf_def, ← hd, ← hs]⟩,
    fun ⟨_, ⟨s, rfl⟩, hu⟩ ↦ ⟨s, by rw [hu, vHatOf_def, hd]⟩⟩
theorem vHatOf_mem_subspaceA {M : MassActionNetwork (Fin n) κ (Fin m) R} {x₀ z : Fin n → ℝ}
    (hz : z ∈ M.stoichiometricSubspace ℝ) : vHatOf M x₀ z ∈ subspaceA M x₀ :=
  (mem_subspaceA_iff M x₀ _).mpr ⟨z, hz, rfl⟩

/-- Subspace $\mathcal{Y} = \mathrm{im}(D_{1/\hat{c}_0} H) \subseteq \mathbb{R}^m$. -/
@[expose] def subspaceY {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (CS : FluxCrossSection M P dα) (α₀ : Fin dα → ℝ) : Submodule ℝ (Fin m → ℝ) :=
  LinearMap.range ((diagonal (CS.toFun α₀)⁻¹).mulVecLin.comp CS.linPart.toLinearMap)
theorem subspaceY_def (CS : FluxCrossSection M P dα) (α₀ : Fin dα → ℝ) : subspaceY CS α₀ =
    LinearMap.range ((diagonal (CS.toFun α₀)⁻¹).mulVecLin.comp CS.linPart.toLinearMap) := rfl
@[simp, grind =] theorem mem_subspaceY_iff (CS : FluxCrossSection M P dα) (α₀ : Fin dα → ℝ)
    (u : Fin m → ℝ) : u ∈ subspaceY CS α₀ ↔ ∃ y₁ : Fin dα → ℝ, u = vOf CS α₀ y₁ := by
  rw [subspaceY_def, LinearMap.mem_range]; refine exists_congr fun y₁ ↦ ?_
  simp only [LinearMap.comp_apply, mulVecLin_apply, ContinuousLinearMap.coe_coe, vOf_def]
  constructor <;> rintro rfl <;> ext j <;> simp [mulVec_diagonal, inv_mul_eq_div]
theorem vOf_mem_subspaceY (CS : FluxCrossSection M P dα) (α₀ y₁ : Fin dα → ℝ) :
    vOf CS α₀ y₁ ∈ subspaceY CS α₀ := (mem_subspaceY_iff CS α₀ _).mpr ⟨y₁, rfl⟩

/-- Subspace $\mathcal{Z} = \mathrm{im}(\mathbf{1}_{\mathcal{P}}) \subseteq \mathbb{R}^m$. -/
@[expose] def subspaceZ (P : ReactionPartition m p) : Submodule ℝ (Fin m → ℝ) :=
  LinearMap.range P.partMatrix.mulVecLin
theorem subspaceZ_def (P : ReactionPartition m p) :
    subspaceZ P = LinearMap.range P.partMatrix.mulVecLin := rfl
@[simp, grind =] theorem mem_subspaceZ_iff (P : ReactionPartition m p) (u : Fin m → ℝ) :
    u ∈ subspaceZ P ↔ ∃ t : Fin p → ℝ, u = P.partMatrix *ᵥ t := by
  rw [subspaceZ_def, LinearMap.mem_range]; exact exists_congr fun t ↦ eq_comm
theorem partMatrix_mulVec_mem_subspaceZ (P : ReactionPartition m p) (t : Fin p → ℝ) :
    P.partMatrix *ᵥ t ∈ subspaceZ P := (mem_subspaceZ_iff P _).mpr ⟨t, rfl⟩

/-- Total subspace $\mathcal{M} = \mathcal{A} + \mathcal{Y} + \mathcal{Z} \subseteq
\mathbb{R}^m$. -/
@[expose] def subspaceM (M : MassActionNetwork (Fin n) κ (Fin m) R) (P : ReactionPartition m p)
    (CS : FluxCrossSection M P dα) (x₀ : Fin n → ℝ) (α₀ : Fin dα → ℝ) :
    Submodule ℝ (Fin m → ℝ) := subspaceA M x₀ ⊔ subspaceY CS α₀ ⊔ subspaceZ P
theorem subspaceM_def (M : MassActionNetwork (Fin n) κ (Fin m) R) (P : ReactionPartition m p)
    (CS : FluxCrossSection M P dα) (x₀ : Fin n → ℝ) (α₀ : Fin dα → ℝ) :
    subspaceM M P CS x₀ α₀ = subspaceA M x₀ ⊔ subspaceY CS α₀ ⊔ subspaceZ P := rfl
theorem subspaceA_le_subspaceM (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (P : ReactionPartition m p) (CS : FluxCrossSection M P dα) (x₀ : Fin n → ℝ)
    (α₀ : Fin dα → ℝ) : subspaceA M x₀ ≤ subspaceM M P CS x₀ α₀ := le_sup_left.trans le_sup_left
theorem subspaceY_le_subspaceM (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (P : ReactionPartition m p) (CS : FluxCrossSection M P dα) (x₀ : Fin n → ℝ)
    (α₀ : Fin dα → ℝ) : subspaceY CS α₀ ≤ subspaceM M P CS x₀ α₀ := le_sup_right.trans le_sup_left
theorem subspaceZ_le_subspaceM (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (P : ReactionPartition m p) (CS : FluxCrossSection M P dα) (x₀ : Fin n → ℝ)
    (α₀ : Fin dα → ℝ) : subspaceZ P ≤ subspaceM M P CS x₀ α₀ := le_sup_right
theorem subspaceY_sup_subspaceZ_le_subspaceM (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (P : ReactionPartition m p) (CS : FluxCrossSection M P dα) (x₀ : Fin n → ℝ)
    (α₀ : Fin dα → ℝ) : subspaceY CS α₀ ⊔ subspaceZ P ≤ subspaceM M P CS x₀ α₀ :=
  sup_le (subspaceY_le_subspaceM M P CS x₀ α₀) (subspaceZ_le_subspaceM M P CS x₀ α₀)
theorem mem_subspaceM_iff (M : MassActionNetwork (Fin n) κ (Fin m) R) (P : ReactionPartition m p)
    (CS : FluxCrossSection M P dα) (x₀ : Fin n → ℝ) (α₀ : Fin dα → ℝ) (u : Fin m → ℝ) :
    u ∈ subspaceM M P CS x₀ α₀ ↔
      ∃ a ∈ subspaceA M x₀, ∃ y ∈ subspaceY CS α₀, ∃ z ∈ subspaceZ P, u = a + y + z := by
  rw [subspaceM_def, Submodule.mem_sup]
  constructor
  · rintro ⟨w, hw, z, hz, rfl⟩
    obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    exact ⟨a, ha, y, hy, z, hz, rfl⟩
  · rintro ⟨a, ha, y, hy, z, hz, rfl⟩
    exact ⟨a + y, Submodule.mem_sup.mpr ⟨a, ha, y, hy, rfl⟩, z, hz, rfl⟩

end ShorthandAndSubspaces

/-! ## Preliminary Lemma `\label{lemM1M2M3}` -/

section LemM1M2M3

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}

/-- Lemma `\label{lemM1M2M3}`(a): $\mathcal{Y} \cap \mathcal{Z} = \{0\}$. -/
theorem disjoint_subspaceY_subspaceZ (CS : FluxCrossSection M P dα) {α₀ : Fin dα → ℝ}
    (hα₀ : α₀ ∈ CS.domain) : Disjoint (subspaceY CS α₀) (subspaceZ P) := by
  rw [subspaceY_def, subspaceZ_def]; exact CS.disjoint_inv_diagonal_linPart_partMatrix hα₀

/-- Lemma `\label{lemM1M2M3}`(b): $\ker \Gamma = D_{\hat{c}_0}(\mathcal{Y} + \mathcal{Z})$. -/
theorem ker_stoich_eq_map_sup_subspaceY_subspaceZ (hfac : NetworkFactorsOver M P)
    (CS : FluxCrossSection M P dα) {α₀ : Fin dα → ℝ} (hα₀ : α₀ ∈ CS.domain) :
    LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin =
      (subspaceY CS α₀ ⊔ subspaceZ P).map (diagonal (CS.toFun α₀)).mulVecLin := by
  rw [← CS.sup_range_linPart_diagonal_partMatrix hfac hα₀, Submodule.map_sup, subspaceY_def,
    subspaceZ_def]
  congr 1
  · ext u; simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
      mulVecLin_apply, ContinuousLinearMap.coe_coe]
    have hinv (q : Fin dα → ℝ) :
        diagonal (CS.toFun α₀) *ᵥ (diagonal (CS.toFun α₀)⁻¹ *ᵥ CS.linPart q) = CS.linPart q := by
      ext j; simp only [mulVec_diagonal, Pi.inv_apply]
      exact mul_inv_cancel_left₀ (posOrthant_ne_zero (CS.toFun_mem_posOrthant hα₀) j) _
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨_, ⟨q, rfl⟩, (hinv q).trans hq⟩,
      fun ⟨_, ⟨q, rfl⟩, hq⟩ ↦ ⟨q, (hinv q).symm.trans hq⟩⟩
  · ext u; simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply, ← mulVec_mulVec]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨P.partMatrix *ᵥ t, ⟨t, rfl⟩, ht⟩, fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, ht⟩⟩

/-- Coordinatewise characterization of `lemM1M2M3`(b). -/
theorem toFun_mul_mem_ker_stoich_iff (hfac : NetworkFactorsOver M P)
    (CS : FluxCrossSection M P dα) {α₀ : Fin dα → ℝ} (hα₀ : α₀ ∈ CS.domain) (u : Fin m → ℝ) :
    CS.toFun α₀ * u ∈ LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin ↔
      u ∈ subspaceY CS α₀ ⊔ subspaceZ P := by
  rw [ker_stoich_eq_map_sup_subspaceY_subspaceZ hfac CS hα₀, Submodule.mem_map]
  refine ⟨fun ⟨v, hv, hvu⟩ ↦ ?_, fun hu ↦ ⟨u, hu, by ext j; simp [mulVec_diagonal]⟩⟩
  have heq : v = u := funext fun j ↦ by
    have hj := congrFun hvu j; rw [mulVecLin_apply, mulVec_diagonal, Pi.mul_apply] at hj
    exact mul_left_cancel₀ (posOrthant_ne_zero (CS.toFun_mem_posOrthant hα₀) j) hj
  exact heq ▸ hv

/-- Blockwise-rescaled characterization of `lemM1M2M3`(b). -/
theorem c₀_mul_eq_zero_iff_mem_sup (hfac : NetworkFactorsOver M P)
    (CS : FluxCrossSection M P dα) {α₀ : Fin dα → ℝ} (hα₀ : α₀ ∈ CS.domain)
    {c₀ : Fin m → ℝ} {lam₀ : Fin p → ℝ} (hlam₀ : lam₀ ∈ PosOrthant p)
    (hc₀ : c₀ = (P.partMatrix *ᵥ lam₀) * CS.toFun α₀) (u : Fin m → ℝ) :
    M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * u) = 0 ↔ u ∈ subspaceY CS α₀ ⊔ subspaceZ P := by
  rw [hc₀, mul_assoc, hfac.mulVec_partMatrix_mul_eq_zero_iff _ hlam₀]
  exact toFun_mul_mem_ker_stoich_iff hfac CS hα₀ u

/-- Lemma `\label{lemM1M2M3}`(c): power stability of $\mathcal{Z}$. -/
theorem pow_mem_subspaceZ {z : Fin m → ℝ} (hz : z ∈ subspaceZ P) (k : ℕ) :
    z ^ k ∈ subspaceZ P := by
  obtain ⟨t, rfl⟩ := (mem_subspaceZ_iff P z).mp hz
  exact (mem_subspaceZ_iff P _).mpr ⟨t ^ k, by ext j; simp⟩

theorem mul_mem_subspaceZ {z₁ z₂ : Fin m → ℝ} (hz₁ : z₁ ∈ subspaceZ P)
    (hz₂ : z₂ ∈ subspaceZ P) : z₁ * z₂ ∈ subspaceZ P := by
  obtain ⟨t₁, rfl⟩ := (mem_subspaceZ_iff P z₁).mp hz₁
  obtain ⟨t₂, rfl⟩ := (mem_subspaceZ_iff P z₂).mp hz₂
  exact (mem_subspaceZ_iff P _).mpr ⟨t₁ * t₂, P.partMatrix_mulVec_mul_partMatrix_mulVec t₁ t₂⟩

theorem one_mem_subspaceZ (P : ReactionPartition m p) : (1 : Fin m → ℝ) ∈ subspaceZ P :=
  (mem_subspaceZ_iff P _).mpr ⟨1, P.partMatrix_mulVec_one.symm⟩

/-- Lemma `\label{lemM1M2M3}`(c), product stability: $z \in \mathcal{Z},\, y \in \mathcal{Y}
\implies z \circ y \in \mathcal{Y}$. -/
theorem mul_mem_subspaceY_of_mem_subspaceZ (CS : FluxCrossSection M P dα) (α₀ : Fin dα → ℝ)
    {z y : Fin m → ℝ} (hz : z ∈ subspaceZ P) (hy : y ∈ subspaceY CS α₀) :
    z * y ∈ subspaceY CS α₀ := by
  obtain ⟨t, rfl⟩ := (mem_subspaceZ_iff P z).mp hz
  obtain ⟨s, rfl⟩ := (mem_subspaceY_iff CS α₀ y).mp hy
  obtain ⟨s', hs'⟩ := CS.factors_linPart.partMatrix_mulVec_mul_mem t ⟨s, rfl⟩
  refine (mem_subspaceY_iff CS α₀ _).mpr ⟨s', funext fun j ↦ ?_⟩
  have hj := congrFun hs' j
  simp only [ContinuousLinearMap.coe_coe, Pi.mul_apply, vOf_apply] at hj ⊢
  rw [← mul_div_assoc, ← hj]

theorem mul_mem_sup_of_mem_subspaceZ (CS : FluxCrossSection M P dα) (α₀ : Fin dα → ℝ)
    {z u : Fin m → ℝ} (hz : z ∈ subspaceZ P) (hu : u ∈ subspaceY CS α₀ ⊔ subspaceZ P) :
    z * u ∈ subspaceY CS α₀ ⊔ subspaceZ P := by
  obtain ⟨y, hy, z', hz', rfl⟩ := Submodule.mem_sup.mp hu; rw [mul_add]
  exact add_mem (Submodule.mem_sup_left (mul_mem_subspaceY_of_mem_subspaceZ CS α₀ hz hy))
    (Submodule.mem_sup_right (mul_mem_subspaceZ hz hz'))

/-- Existence of a positive flux scaling vector `lam₀` at a solvability zero. -/
theorem exists_flux_ray_at_zero (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} (hW : IsSolvabilityMatrix M P W)
    (hQ : IsSourceKernelMatrix M P Q) (hG : IsAugGenInverse M P G)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hsolv : vecMatPow (CS.toFun α₀) W = vecMatPow k₀ W) :
    ∃ lam₀ ∈ PosOrthant p,
      k₀ * vecMatPow (equilibriumParam CS G Q (α₀, μ₀) k₀) (exponentMatrixReal M) =
        (P.partMatrix *ᵥ lam₀) * CS.toFun α₀ := by
  set x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
  have hx₀ := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  have hc₀ := CS.toFun_mem_posOrthant hα₀
  have hlogp : ∀ {d k : ℕ} {z : Fin d → ℝ} (_ : z ∈ PosOrthant d) (A : Matrix (Fin k) (Fin d) ℝ),
      (fun r ↦ Real.log (vecMatPow z A r)) = A *ᵥ (fun j ↦ Real.log (z j)) := fun hz A ↦
    funext fun r ↦ by
      rw [vecMatPow_apply, powerLawMonomial_eq_exp_sum_log _ (mem_posOrthant_iff.mp hz),
        Real.log_exp]; rfl
  have hWu : W *ᵥ (fun j ↦ Real.log (CS.toFun α₀ j / k₀ j)) = 0 := by
    rw [show (fun j ↦ Real.log (CS.toFun α₀ j / k₀ j)) = (fun j ↦ Real.log (CS.toFun α₀ j)) -
        fun j ↦ Real.log (k₀ j) from funext fun j ↦
      Real.log_div (posOrthant_ne_zero hc₀ j) (posOrthant_ne_zero hk₀ j),
      mulVec_sub, sub_eq_zero, ← hlogp hc₀ W, ← hlogp hk₀ W, hsolv]
  have hGlog : topGenInverse G *ᵥ (fun j ↦ Real.log (CS.toFun α₀ j / k₀ j)) +
      topSourceKernel Q *ᵥ (fun l ↦ Real.log (μ₀ l)) = fun i ↦ Real.log (x₀ i) := by
    have hdiv := div_mem_posOrthant hc₀ hk₀
    change topGenInverse G *ᵥ (fun j ↦ Real.log ((CS.toFun α₀ / k₀) j)) + _ = _
    rw [← hlogp hdiv (topGenInverse G), ← hlogp hμ₀ (topSourceKernel Q)]; ext i; dsimp only [x₀]
    rw [Pi.add_apply, ← Real.log_mul (vecMatPow_ne_zero hdiv _ i) (vecMatPow_ne_zero hμ₀ _ i),
      equilibriumParam_apply]
  obtain ⟨t, ht⟩ := exists_part_eq_of_genInverse_add_kernel hQ hG
    ((hW.mulVec_eq_zero_iff _).mp hWu) hGlog
  refine ⟨fun i ↦ Real.exp (-t i), mem_posOrthant_iff.mpr fun _ ↦ Real.exp_pos _,
    funext fun j ↦ ?_⟩
  have hj := congrArg Real.exp (congrFun ht j)
  rw [Real.log_div (posOrthant_ne_zero hc₀ j) (posOrthant_ne_zero hk₀ j), Real.exp_sub,
    Real.exp_log (mem_posOrthant_iff.mp hc₀ j), Real.exp_log (mem_posOrthant_iff.mp hk₀ j),
    Pi.add_apply, Real.exp_add, ← hlogp hx₀ (exponentMatrixReal M),
    Real.exp_log (vecMatPow_pos hx₀ _ j)] at hj
  have hpt : (P.partMatrix *ᵥ fun i ↦ Real.exp (-t i)) j = (Real.exp ((P.partMatrix *ᵥ t) j))⁻¹ :=
    by simp [P.partMatrix_mulVec_apply, Real.exp_neg]
  simp only [Pi.mul_apply, hpt]
  have hmul : CS.toFun α₀ j = k₀ j * (vecMatPow x₀ (exponentMatrixReal M) j *
      Real.exp ((P.partMatrix *ᵥ t) j)) := by
    have := (div_eq_iff (posOrthant_ne_zero hk₀ j)).mp hj; linarith
  have het := (Real.exp_pos ((P.partMatrix *ᵥ t) j)).ne'; field_simp [het]; linarith

/-- Image of a kernel vector `q` under `J^{(F)}` lies in `ker J_g ⊓ im Γ` and stays nonzero. -/
theorem qHat_spec (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)} (hq_ker : q ∈ LinearMap.ker
      (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
    stateJac (massActionMap M) (x₀, k₀) qHat = 0 ∧
      qHat ∈ M.stoichiometricSubspace ℝ ∧ (q ≠ 0 → qHat ≠ 0) := by
  let φ := ker_stateJac_altEqBlockMap_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero
  have hmem := (φ ⟨q, hq_ker⟩).2; rw [coe_ker_stateJac_altEqBlockMap_equiv] at hmem
  refine ⟨hmem.1, hmem.2, fun hq_ne h0 ↦ hq_ne ?_⟩
  have hv : ((φ ⟨q, hq_ker⟩).1 : Fin n → ℝ) = 0 := by
    rw [coe_ker_stateJac_altEqBlockMap_equiv]; exact h0
  exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff φ).mp (Subtype.ext hv))

/-- Componentwise ratio formula `qHat / x₀ = Ĝ v + Q̂ w`. -/
theorem qHat_div_eq (CS : FluxCrossSection M P dα)
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (q : (Fin dα → ℝ) × (Fin dQ → ℝ)) :
    fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q /
        equilibriumParam CS G Q (α₀, μ₀) k₀ =
      topGenInverse G *ᵥ vOf CS α₀ q.1 + topSourceKernel Q *ᵥ wOf μ₀ q.2 := by
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  ext i; rw [Pi.div_apply, fderiv_equilibriumParam_fst CS G Q hα₀ hμ₀ hk₀ q, Pi.mul_apply,
    mul_div_cancel_left₀ _ (posOrthant_ne_zero hx₀_pos i)]; rfl

/-- Lemma `\label{lemM1M2M3}`(d): under B0, $\mathcal{A} \cap (\mathcal{Y} + \mathcal{Z}) =
\mathrm{span}\{\hat{v}\}$. -/
theorem subspaceA_inf_sup_eq_span (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ} (hα₀ : α₀ ∈ CS.domain)
    (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀))
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)} (hq_ker : q ∈ LinearMap.ker
      (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap) (hq_ne : q ≠ 0) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
    subspaceA M x₀ ⊓ (subspaceY CS α₀ ⊔ subspaceZ P) = Submodule.span ℝ {vHatOf M x₀ qHat} := by
  intro x₀ qHat
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := exists_flux_ray_at_zero CS hW hQ hG hα₀ hμ₀ hk₀
    ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  have hB0g := (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap hfac CS K hW hQ hG hZ
    hα₀ hμ₀ hk₀ hzero).mpr hB0
  obtain ⟨hqHat_ker, hqHat_im, hqHat_ne'⟩ :=
    qHat_spec hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker
  have hqHat_span : LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap ⊓
      M.stoichiometricSubspace ℝ = Submodule.span ℝ {qHat} := by
    have hs := hB0g.ker_eq_span_singleton ((mem_ker_stateJac_stoichRestrictedMap_iff M x₀ k₀
      ⟨qHat, hqHat_im⟩).mpr hqHat_ker) (fun h0 ↦ hqHat_ne' hq_ne (congrArg Subtype.val h0))
    rw [← map_ker_stateJac_stoichRestrictedMap M x₀ k₀, hs, Submodule.map_span,
      Set.image_singleton]; rfl
  have hvHat_mem : vHatOf M x₀ qHat ∈ subspaceA M x₀ ⊓ (subspaceY CS α₀ ⊔ subspaceZ P) := by
    refine ⟨vHatOf_mem_subspaceA hqHat_im,
      (c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ _).mp ?_⟩
    have h0 := hqHat_ker; rwa [stateJac_massActionMap M hx₀_pos k₀ qHat] at h0
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvHat_mem))
  intro w ⟨hwA, hwYZ⟩; obtain ⟨z, hz_im, rfl⟩ := (mem_subspaceA_iff M x₀ w).mp hwA
  have hz_mem : z ∈ LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap ⊓
      M.stoichiometricSubspace ℝ := ⟨by
    change stateJac (massActionMap M) (x₀, k₀) z = 0
    rw [stateJac_massActionMap M hx₀_pos k₀ z]
    exact (c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ _).mpr hwYZ, hz_im⟩
  rw [hqHat_span, Submodule.mem_span_singleton] at hz_mem
  obtain ⟨t, rfl⟩ := hz_mem; rw [vHatOf_smul]; exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩

/-- Lemma `\label{lemM1M2M3}`(e): for $q \in \ker J^{(f_K)}$, $\hat{v} - v \in \mathcal{Z}$. -/
theorem vHat_sub_v_mem_subspaceZ (CS : FluxCrossSection M P dα) {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ) (hW : IsSolvabilityMatrix M P W)
    (hQ : IsSourceKernelMatrix M P Q) (hG : IsAugGenInverse M P G)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ} (hα₀ : α₀ ∈ CS.domain)
    (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)} (hq_ker : q ∈ LinearMap.ker
      (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
    vHatOf M x₀ qHat - vOf CS α₀ q.1 ∈ subspaceZ P := by
  intro x₀ qHat; have hJq : stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q = 0 := hq_ker
  rw [stateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ q, Prod.mk_eq_zero] at hJq
  have hWv : W *ᵥ vOf CS α₀ q.1 = 0 := funext fun r ↦
    (mul_eq_zero.mp (congrFun hJq.1 r)).resolve_left
    (vecMatPow_ne_zero (CS.toFun_mem_posOrthant hα₀) W r)
  obtain ⟨t, ht⟩ := exists_part_eq_of_genInverse_add_kernel hQ hG
    ((hW.mulVec_eq_zero_iff _).mp hWv) (qHat_div_eq CS G Q hα₀ hμ₀ hk₀ q).symm
  refine (mem_subspaceZ_iff P _).mpr ⟨-t, ?_⟩; rw [vHatOf_def, ht, mulVec_neg]; abel

/-- Lemma `\label{lemM1M2M3}`(f): under B0, $\mathcal{Y} \cap (\mathcal{A} + \mathcal{Z}) =
\mathrm{span}\{v\}$. -/
theorem subspaceY_inf_sup_eq_span (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ} (hα₀ : α₀ ∈ CS.domain)
    (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀))
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)} (hq_ker : q ∈ LinearMap.ker
      (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap) (hq_ne : q ≠ 0) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    subspaceY CS α₀ ⊓ (subspaceA M x₀ ⊔ subspaceZ P) = Submodule.span ℝ {vOf CS α₀ q.1} := by
  intro x₀; set qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := exists_flux_ray_at_zero CS hW hQ hG hα₀ hμ₀ hk₀
    ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  set c₀ := k₀ * vecMatPow x₀ (exponentMatrixReal M)
  obtain ⟨hqHat_ker, hqHat_im, hqHat_ne'⟩ :=
    qHat_spec hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker
  have hsub := vHat_sub_v_mem_subspaceZ CS K hW hQ hG hα₀ hμ₀ hk₀ hq_ker; dsimp only at hsub
  have hv_mem : vOf CS α₀ q.1 ∈ subspaceY CS α₀ ⊓ (subspaceA M x₀ ⊔ subspaceZ P) := by
    refine ⟨vOf_mem_subspaceY CS α₀ q.1, ?_⟩
    rw [show vOf CS α₀ q.1 = vHatOf M x₀ qHat - (vHatOf M x₀ qHat - vOf CS α₀ q.1) from by abel]
    exact sub_mem (Submodule.mem_sup_left (vHatOf_mem_subspaceA hqHat_im))
      (Submodule.mem_sup_right hsub)
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
  intro y ⟨hyY, hyAZ⟩; obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hyAZ
  obtain ⟨u, hu_im, rfl⟩ := (mem_subspaceA_iff M x₀ a).mp ha
  have hJu : stateJac (massActionMap M) (x₀, k₀) u = 0 := by
    have h1 := (c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ _).mpr
      (Submodule.mem_sup_left hyY)
    have h2 := (c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ _).mpr
      (Submodule.mem_sup_right hz)
    rw [stateJac_massActionMap M hx₀_pos k₀ u, ← vHatOf_def]
    simpa [c₀, mul_add, mulVec_add] using congrArg₂ (· - ·) h1 h2
  have hB0g := (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap hfac CS K hW hQ hG hZ
    hα₀ hμ₀ hk₀ hzero).mpr hB0
  obtain ⟨t, ht⟩ := hB0g.exists_smul_eq_of_mem_ker
    ((mem_ker_stateJac_stoichRestrictedMap_iff M x₀ k₀ ⟨qHat, hqHat_im⟩).mpr hqHat_ker)
    (fun h0 ↦ hqHat_ne' hq_ne (congrArg Subtype.val h0))
    ((mem_ker_stateJac_stoichRestrictedMap_iff M x₀ k₀ ⟨u, hu_im⟩).mpr hJu)
  have hu_eq : u = t • qHat := (congrArg Subtype.val ht).symm
  subst hu_eq; rw [vHatOf_smul] at hyY ⊢
  have hz_diff : (t • vHatOf M x₀ qHat + z) - t • vOf CS α₀ q.1 ∈ subspaceZ P := by
    rw [show (t • vHatOf M x₀ qHat + z) - t • vOf CS α₀ q.1 =
      t • (vHatOf M x₀ qHat - vOf CS α₀ q.1) + z from by rw [smul_sub]; abel]
    exact add_mem (Submodule.smul_mem _ _ hsub) hz
  rw [sub_eq_zero.mp ((Submodule.disjoint_def.mp (disjoint_subspaceY_subspaceZ CS hα₀)) _
    (sub_mem hyY (Submodule.smul_mem _ _ (vOf_mem_subspaceY CS α₀ q.1))) hz_diff)]
  exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩

/-- Lemma `\label{lemM1M2M3}`(g): coupling property of $\mathcal{A}, \mathcal{Y}, \mathcal{Z}$.
-/
theorem coupling_subspaceY_subspaceA (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ} (hα₀ : α₀ ∈ CS.domain)
    (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀))
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)} (hq_ker : q ∈ LinearMap.ker
      (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap) (hq_ne : q ≠ 0)
    {v₁ v₂ v₃ : Fin m → ℝ} (hv₁Y : v₁ ∈ subspaceY CS α₀)
    (hv₁AZ : v₁ - v₃ ∈ subspaceA M (equilibriumParam CS G Q (α₀, μ₀) k₀) ⊔ subspaceZ P)
    (hv₂A : v₂ ∈ subspaceA M (equilibriumParam CS G Q (α₀, μ₀) k₀))
    (hv₂YZ : v₂ - v₃ ∈ subspaceY CS α₀ ⊔ subspaceZ P) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
    ∃ t : ℝ, ∃ z ∈ subspaceZ P, v₁ + v₂ = v₃ + t • vHatOf M x₀ qHat + z := by
  intro x₀ qHat
  obtain ⟨a, ha, z, hz, hv₁_eq⟩ := Submodule.mem_sup.mp hv₁AZ
  obtain ⟨y', hy', z', hz', hv₂_eq⟩ := Submodule.mem_sup.mp hv₂YZ
  have hsum_mem : v₂ + a ∈ subspaceA M x₀ ⊓ (subspaceY CS α₀ ⊔ subspaceZ P) := by
    refine ⟨add_mem hv₂A ha, ?_⟩
    have heq : v₂ + a = (v₁ + y') + (z' - z) := by
      ext j; have h1 := congrFun hv₁_eq j; have h2 := congrFun hv₂_eq j
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢; linarith
    rw [heq]; exact add_mem (Submodule.mem_sup_left (add_mem hv₁Y hy'))
      (Submodule.mem_sup_right (sub_mem hz' hz))
  rw [subspaceA_inf_sup_eq_span hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0 hq_ker hq_ne,
    Submodule.mem_span_singleton] at hsum_mem
  obtain ⟨t, ht⟩ := hsum_mem; refine ⟨t, z, hz, funext fun j ↦ ?_⟩
  have h1 := congrFun hv₁_eq j; have h2 := congrFun ht j
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢; linarith

/-- Lemma `\label{lemM1M2M3}`(h): $\hat{v}^2 - v^2 \in \mathcal{Y} + \mathcal{Z}$ and
$\hat{c}_0 \circ (\hat{v}^2 - v^2) \in \ker \Gamma$. -/
theorem vHat_sq_sub_v_sq_mem_sup (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ} (hα₀ : α₀ ∈ CS.domain)
    (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)} (hq_ker : q ∈ LinearMap.ker
      (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
    vHatOf M x₀ qHat ^ 2 - vOf CS α₀ q.1 ^ 2 ∈ subspaceY CS α₀ ⊔ subspaceZ P ∧
      CS.toFun α₀ * (vHatOf M x₀ qHat ^ 2 - vOf CS α₀ q.1 ^ 2) ∈
        LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin := by
  intro x₀ qHat; have hz := vHat_sub_v_mem_subspaceZ CS K hW hQ hG hα₀ hμ₀ hk₀ hq_ker
  have hmem : vHatOf M x₀ qHat ^ 2 - vOf CS α₀ q.1 ^ 2 ∈ subspaceY CS α₀ ⊔ subspaceZ P := by
    rw [show vHatOf M x₀ qHat ^ 2 - vOf CS α₀ q.1 ^ 2 =
        (2 : ℝ) • ((vHatOf M x₀ qHat - vOf CS α₀ q.1) * vOf CS α₀ q.1) +
          (vHatOf M x₀ qHat - vOf CS α₀ q.1) ^ 2 by ext j; simp; ring]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _
      (mul_mem_subspaceY_of_mem_subspaceZ CS α₀ hz (vOf_mem_subspaceY CS α₀ q.1))))
      (Submodule.mem_sup_right (pow_mem_subspaceZ hz 2))
  exact ⟨hmem, (toFun_mul_mem_ker_stoich_iff hfac CS hα₀ _).mpr hmem⟩

/-- Lemma `\label{lemM1M2M3}`(i): under Condition B0, $\dim \mathcal{M} = m - 1$. -/
theorem finrank_subspaceM_eq (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ} (hα₀ : α₀ ∈ CS.domain)
    (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)) :
    Module.finrank ℝ (subspaceM M P CS (equilibriumParam CS G Q (α₀, μ₀) k₀) α₀) = m - 1 := by
  set x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀; set cHat₀ := CS.toFun α₀
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  have hcHat₀_pos := CS.toFun_mem_posOrthant hα₀
  obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := exists_flux_ray_at_zero CS hW hQ hG hα₀ hμ₀ hk₀
    ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  let D : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := (diagonal cHat₀).mulVecLin
  have hD_inj : Function.Injective D := fun u v h ↦ funext fun j ↦ by
    have hj := congrFun h j; rw [mulVecLin_apply, mulVecLin_apply, mulVec_diagonal,
      mulVec_diagonal] at hj; exact mul_left_cancel₀ (posOrthant_ne_zero hcHat₀_pos j) hj
  set KΓ := LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin
  set DA := (subspaceA M x₀).map D
  have hfinM : Module.finrank ℝ ↥(subspaceM M P CS x₀ α₀) = Module.finrank ℝ ↥(DA ⊔ KΓ) := by
    rw [← show (subspaceM M P CS x₀ α₀).map D = DA ⊔ KΓ by
      rw [subspaceM_def, sup_assoc, Submodule.map_sup,
        ← ker_stoich_eq_map_sup_subspaceY_subspaceZ hfac CS hα₀]]
    exact (Submodule.equivMapOfInjective D hD_inj _).finrank_eq
  have hKΓ_rn : M.stoichiometricRank ℝ + Module.finrank ℝ ↥KΓ = m := by
    have hrn := (M.stoichiometricMatrixRing ℝ).mulVecLin.finrank_range_add_finrank_ker
    rwa [← M.stoichiometricSubspace_eq_range_mulVecLin,
      ← MassActionNetwork.stoichiometricRank_def, Module.finrank_fin_fun] at hrn
  have hB0g := (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap hfac CS K hW hQ hG hZ
    hα₀ hμ₀ hk₀ hzero).mpr hB0
  have hrank_JgΓ : Module.finrank ℝ ↥(LinearMap.range
      ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
        (M.stoichiometricMatrixRing ℝ).mulVecLin)) + 1 = M.stoichiometricRank ℝ := by
    have heq := congrArg (fun S : Submodule ℝ (Fin n → ℝ) ↦ Module.finrank ℝ ↥S)
      (map_range_stateJac_stoichRestrictedMap M x₀ k₀)
    have hinj := (Submodule.equivMapOfInjective (M.stoichiometricSubspace ℝ).subtype
      (M.stoichiometricSubspace ℝ).injective_subtype
      (LinearMap.range (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap)).finrank_eq
    have hrn :=
      (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap.finrank_range_add_finrank_ker
    rw [satisfiesB0_iff.mp hB0g] at hrn
    change _ + 1 = Module.finrank ℝ (M.stoichiometricSubspace ℝ) at hrn
    rw [← MassActionNetwork.stoichiometricRank_def] at hrn; rw [← heq, ← hinj]; exact hrn
  let L₁ : M.stoichiometricSubspace ℝ →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun u ↦ cHat₀ * vHatOf M x₀ u.1
      map_add' := fun u₁ u₂ ↦ by simp [vHatOf_add, mul_add]
      map_smul' := fun c u ↦ by ext j; simp [vHatOf_smul, Pi.mul_apply, mul_left_comm] }
  have hL₁_range : LinearMap.range L₁ = DA := by
    ext w; simp only [DA, Submodule.mem_map, LinearMap.mem_range, mem_subspaceA_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨vHatOf M x₀ u.1, ⟨u.1, u.2, rfl⟩,
        hu ▸ funext fun j ↦ by simp [D, mulVec_diagonal, L₁]⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, hw⟩ ↦ ⟨⟨u, hu⟩, hw ▸ funext fun j ↦ by simp [D, mulVec_diagonal, L₁]⟩⟩
  let L₂ : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w ↦ M.stoichiometricMatrixRing ℝ *ᵥ ((P.partMatrix *ᵥ lam₀) * w)
      map_add' := fun w₁ w₂ ↦ by rw [mul_add, mulVec_add]
      map_smul' := fun c w ↦ by rw [mul_smul_comm, mulVec_smul]; rfl }
  have hL₂_ker : LinearMap.ker L₂ = KΓ := by
    ext w; exact hfac.mulVec_partMatrix_mul_eq_zero_iff w hlam₀_pos
  have hl (u : M.stoichiometricSubspace ℝ) :
      stateJac (massActionMap M) (x₀, k₀) u.1 = L₂ (L₁ u) := by
    rw [stateJac_massActionMap M hx₀_pos k₀]; congr 1; ext j
    have hj := congrFun hlam₀ j
    simp only [L₁, LinearMap.coe_mk, AddHom.coe_mk, vHatOf_def, Pi.mul_apply, x₀, cHat₀] at hj ⊢
    rw [hj]; ring
  have hcomp_range : LinearMap.range (L₂.comp L₁) =
      LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
        (M.stoichiometricMatrixRing ℝ).mulVecLin) := by
    ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      mulVecLin_apply]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · obtain ⟨s, hs⟩ : ∃ s, M.stoichiometricMatrixRing ℝ *ᵥ s = u.1 :=
        (SetLike.ext_iff.mp (M.stoichiometricSubspace_eq_range_mulVecLin) u.1).mp u.2
      exact ⟨s, hs.symm ▸ (hl u).symm ▸ hu⟩
    · have hm : M.stoichiometricMatrixRing ℝ *ᵥ s ∈ M.stoichiometricSubspace ℝ := by
        rw [M.stoichiometricSubspace_eq_range_mulVecLin]; exact ⟨s, rfl⟩
      exact ⟨⟨_, hm⟩, (hl ⟨_, hm⟩).symm.trans hs⟩
  have hker_dim1 : Module.finrank ℝ ↥(LinearMap.ker (L₂.comp L₁)) = 1 := by
    have hrn := (L₂.comp L₁).finrank_range_add_finrank_ker
    rw [hcomp_range] at hrn; change _ + _ = Module.finrank ℝ (M.stoichiometricSubspace ℝ) at hrn
    rw [← MassActionNetwork.stoichiometricRank_def] at hrn; omega
  have hinf_eq : DA ⊓ KΓ = (LinearMap.ker (L₂.comp L₁)).map L₁ := by
    ext w; simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker,
      LinearMap.comp_apply, ← hL₁_range, ← hL₂_ker, LinearMap.mem_range]
    exact ⟨fun ⟨⟨u, hu⟩, hw⟩ ↦ ⟨u, hu ▸ hw, hu⟩, fun ⟨u, hu, hw⟩ ↦ ⟨⟨u, hw⟩, hw ▸ hu⟩⟩
  let L₃ : ↥(LinearMap.ker (L₂.comp L₁)) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun u ↦ L₁ u.1
      map_add' := fun a b ↦ L₁.map_add a.1 b.1
      map_smul' := fun c a ↦ L₁.map_smul c a.1 }
  have hmap_ker := L₃.finrank_range_add_finrank_ker
  have hrange_dom : LinearMap.range L₃ = DA ⊓ KΓ := by
    rw [hinf_eq]; ext w; exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, u.2, hu⟩, fun ⟨u, hu, hw⟩ ↦ ⟨⟨u, hu⟩, hw⟩⟩
  have hL₁_rn := L₁.finrank_range_add_finrank_ker
  rw [hL₁_range] at hL₁_rn; change _ + _ = Module.finrank ℝ (M.stoichiometricSubspace ℝ) at hL₁_rn
  rw [← MassActionNetwork.stoichiometricRank_def] at hL₁_rn
  have hker_eq : LinearMap.ker L₃ ≃ₗ[ℝ] LinearMap.ker L₁ :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ ⟨⟨u.1, by change L₂ (L₁ u.1) = 0; rw [show L₁ u.1 = 0 from u.2, map_zero]⟩,
        u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [hrange_dom, hker_eq.finrank_eq, hker_dim1] at hmap_ker
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq DA KΓ; rw [hfinM]; omega

/-- Combined statement of Lemma `\label{lemM1M2M3}`(a)–(i). -/
theorem lemM1M2M3 (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ} (hα₀ : α₀ ∈ CS.domain)
    (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀))
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)} (hq_ker : q ∈ LinearMap.ker
      (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap) (hq_ne : q ≠ 0) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
    Disjoint (subspaceY CS α₀) (subspaceZ P) ∧
      LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin =
        (subspaceY CS α₀ ⊔ subspaceZ P).map (diagonal (CS.toFun α₀)).mulVecLin ∧
      (∀ z ∈ subspaceZ P, ∀ k : ℕ, 1 ≤ k → z ^ k ∈ subspaceZ P) ∧
      (∀ z ∈ subspaceZ P, ∀ y ∈ subspaceY CS α₀, z * y ∈ subspaceY CS α₀) ∧
      subspaceA M x₀ ⊓ (subspaceY CS α₀ ⊔ subspaceZ P) =
        Submodule.span ℝ {vHatOf M x₀ qHat} ∧
      vHatOf M x₀ qHat - vOf CS α₀ q.1 ∈ subspaceZ P ∧
      subspaceY CS α₀ ⊓ (subspaceA M x₀ ⊔ subspaceZ P) = Submodule.span ℝ {vOf CS α₀ q.1} ∧
      (∀ v₁ v₂ v₃ : Fin m → ℝ, v₁ ∈ subspaceY CS α₀ → v₁ - v₃ ∈ subspaceA M x₀ ⊔ subspaceZ P →
        v₂ ∈ subspaceA M x₀ → v₂ - v₃ ∈ subspaceY CS α₀ ⊔ subspaceZ P →
        ∃ t : ℝ, ∃ z ∈ subspaceZ P, v₁ + v₂ = v₃ + t • vHatOf M x₀ qHat + z) ∧
      (vHatOf M x₀ qHat ^ 2 - vOf CS α₀ q.1 ^ 2 ∈ subspaceY CS α₀ ⊔ subspaceZ P ∧
        CS.toFun α₀ * (vHatOf M x₀ qHat ^ 2 - vOf CS α₀ q.1 ^ 2) ∈
          LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin) ∧
      Module.finrank ℝ (subspaceM M P CS x₀ α₀) = m - 1 :=
  ⟨disjoint_subspaceY_subspaceZ CS hα₀, ker_stoich_eq_map_sup_subspaceY_subspaceZ hfac CS hα₀,
   fun _ hz k _ ↦ pow_mem_subspaceZ hz k,
   fun _ hz _ hy ↦ mul_mem_subspaceY_of_mem_subspaceZ CS α₀ hz hy,
   subspaceA_inf_sup_eq_span hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0 hq_ker hq_ne,
   vHat_sub_v_mem_subspaceZ CS K hW hQ hG hα₀ hμ₀ hk₀ hq_ker,
   subspaceY_inf_sup_eq_span hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0 hq_ker hq_ne,
   fun _ _ _ hv₁ hv₁' hv₂ hv₂' ↦
     coupling_subspaceY_subspaceA hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0 hq_ker hq_ne
       hv₁ hv₁' hv₂ hv₂',
   vHat_sq_sub_v_sq_mem_sup hfac CS K hW hQ hG hα₀ hμ₀ hk₀ hq_ker,
   finrank_subspaceM_eq hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0⟩

end LemM1M2M3

end Papers.arxiv_2609_07265
