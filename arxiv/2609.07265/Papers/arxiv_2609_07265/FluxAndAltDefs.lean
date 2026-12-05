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

public import Papers.arxiv_2609_07265.PartitionsAndMatrices

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Positive Flux Cross-Sections and Alternative Equations Definitions

Formalization of the positive flux cone, flat cross-sections, equilibrium parametrization,
solvability system, and block/Euclidean alternative equations from Section 4.4 (*The alternative
equations*) of Murad Banaji, *"On the computation of fold and cusp bifurcations in mass action
networks via dual equations"* (`arXiv:2609.07265`), under standard Lean axioms inside
`namespace Papers.arxiv_2609_07265`.

## Main declarations
- `posFluxCone`, `equilibriumFlux_mem_posFluxCone`, `FluxCrossSection`, `exists_fluxCrossSection`:
  positive flux cone $\mathcal{C} = \ker \Gamma \cap \mathbb{R}^m_+$, flat cross-sections
  $h : Y \to \widehat{\mathcal{C}}$, direct-sum decompositions of $\ker \Gamma$, dimension formula
  $d_\alpha = m - r - p$, and canonical existence for every network factoring over $\mathcal{P}$
  with nonempty positive flux cone.
- `equilibriumParam`, `solvabilityMap`, `altEqBlockMap`, `prodFinEquivL`, `castFinEquivL`,
  `altEqMap`, `altEq_dim_eq`: equilibrium concentration parametrization $F(\alpha, \mu, \kappa)$,
  solvability map $h(\alpha)^W - \kappa^W$, block and square Euclidean alternative equations $f_K$,
  and dimension identity $d_W + d_Z = d_\alpha + d_Q$.
- `contDiffAt_equilibriumParam`, `contDiffAt_equilibriumParam_fst`, `contDiffAt_solvabilityMap`,
  `contDiffAt_altEqBlockMap`, `contDiffAt_altEqBlockMap_fst`, `contDiffAt_altEqMap`: local
  $C^\infty$ smoothness of $F$, the solvability map, and $f_K$.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 4.4 (lines 610–667):
  `\label{eq:h}`, and `\label{eqalt}`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology
open scoped ContDiff Matrix

/-! ## Positive Flux Cone and Flat Cross-Sections -/

section FluxCrossSection

private lemma eventually_add_smul_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsOpen s) {a : E} (ha : a ∈ s) (v : E) :
    ∀ᶠ t : ℝ in 𝓝 0, a + t • v ∈ s :=
  ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 a
    (by simp)).eventually (hs.mem_nhds ha)

/-- The positive flux cone $\mathcal{C} = \ker \Gamma \cap \mathbb{R}^m_+$ of a mass-action
network. -/
def posFluxCone {n m : ℕ} {κ R : Type*} (M : MassActionNetwork (Fin n) κ (Fin m) R) :
    Set (Fin m → ℝ) :=
  {c ∈ PosOrthant m | M.stoichiometricMatrixRing ℝ *ᵥ c = 0}

/-- Definitional unfolding of `posFluxCone`. -/
theorem posFluxCone_def {n m : ℕ} {κ R : Type*} (M : MassActionNetwork (Fin n) κ (Fin m) R) :
    posFluxCone M = {c ∈ PosOrthant m | M.stoichiometricMatrixRing ℝ *ᵥ c = 0} := by rfl

/-- Membership characterization for `posFluxCone`. -/
@[simp, grind =]
theorem mem_posFluxCone_iff {n m : ℕ} {κ R : Type*}
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {c : Fin m → ℝ} :
    c ∈ posFluxCone M ↔ c ∈ PosOrthant m ∧ M.stoichiometricMatrixRing ℝ *ᵥ c = 0 := by rfl

/-- At any positive equilibrium $(x_0, \kappa_0) \in \mathbb{R}^n_+ \times \mathbb{R}^m_+$, the
reaction flux vector $\kappa_0 \circ x_0^A$ belongs to `posFluxCone M`. -/
theorem equilibriumFlux_mem_posFluxCone {n m : ℕ} {κ R : Type*}
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {x₀ : Fin n → ℝ} {k₀ : Fin m → ℝ}
    (hx₀ : x₀ ∈ PosOrthant n) (hk₀ : k₀ ∈ PosOrthant m) (heq : massActionMap M (x₀, k₀) = 0) :
    k₀ * vecMatPow x₀ (exponentMatrixReal M) ∈ posFluxCone M :=
  ⟨mul_mem_posOrthant hk₀ (vecMatPow_mem_posOrthant hx₀ _),
    (massActionMap_eq_mulVec M x₀ k₀).symm.trans heq⟩

/-- Affine flat cross-section $h : Y \to \widehat{\mathcal{C}} \subseteq \mathcal{C}$ of the
positive flux cone of a mass-action network with respect to a reaction $p$-partition $\mathcal{P}$,
with nonempty open domain $Y \subseteq \mathbb{R}^{d_\alpha}$ and unique blockwise positive ray
factorization $\mathcal{C} = \{(\mathbf{1}_{\mathcal{P}} \lambda) \circ h(\alpha) \mid
\alpha \in Y,\, \lambda \in \mathbb{R}^p_+\}$. -/
@[ext]
structure FluxCrossSection {n m p : ℕ} {κ R : Type*}
    (M : MassActionNetwork (Fin n) κ (Fin m) R) (P : ReactionPartition m p) (dα : ℕ) where
  /-- Nonempty open parameter domain $Y \subseteq \mathbb{R}^{d_\alpha}$. -/
  domain : Set (Fin dα → ℝ)
  /-- Openness of the parameter domain $Y$. -/
  isOpen_domain : IsOpen domain
  /-- Nonemptiness of the parameter domain $Y$. -/
  domain_nonempty : domain.Nonempty
  /-- Affine base vector $h(0) \in \mathbb{R}^m$. -/
  basePoint : Fin m → ℝ
  /-- Constant linear derivative $H = h_\alpha : \mathbb{R}^{d_\alpha} \to_L \mathbb{R}^m$. -/
  linPart : (Fin dα → ℝ) →L[ℝ] (Fin m → ℝ)
  /-- The affine map $\alpha \mapsto h(0) + H \alpha$ sends $Y$ into `posFluxCone M`. -/
  mapsTo_posFluxCone : ∀ α ∈ domain, basePoint + linPart α ∈ posFluxCone M
  /-- Injectivity of the linear derivative $H$. -/
  linPart_injective : Function.Injective linPart
  /-- The image $\mathrm{im}\,H$ lies in $\ker \Gamma$. -/
  range_linPart_le_ker :
    LinearMap.range linPart.toLinearMap ≤
      LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin
  /-- The image $\mathrm{im}\,H$ factors over the partition $\mathcal{P}$. -/
  factors_linPart : SubspaceFactorsOver (LinearMap.range linPart.toLinearMap) P
  /-- Unique ray decomposition: every $c \in \mathcal{C}$ has a unique $(\alpha, \lambda) \in Y
  \times \mathbb{R}^p_+$ with $c = (\mathbf{1}_{\mathcal{P}} \lambda) \circ (h(0) + H \alpha)$. -/
  ray_decomp : ∀ c ∈ posFluxCone M,
    ∃! al : (Fin dα → ℝ) × (Fin p → ℝ),
      al.1 ∈ domain ∧ al.2 ∈ PosOrthant p ∧
        c = (P.partMatrix *ᵥ al.2) * (basePoint + linPart al.1)

namespace FluxCrossSection

variable {n m p dα : ℕ} {κ R : Type*} {M : MassActionNetwork (Fin n) κ (Fin m) R}
  {P : ReactionPartition m p} (CS : FluxCrossSection M P dα)

/-- The affine cross-section map $h(\alpha) = h(0) + H \alpha$. -/
def toFun (α : Fin dα → ℝ) : Fin m → ℝ := CS.basePoint + CS.linPart α

/-- Definitional unfolding of `FluxCrossSection.toFun`. -/
theorem toFun_def (α : Fin dα → ℝ) : CS.toFun α = CS.basePoint + CS.linPart α := by rfl

/-- Affine increment identity $h(\alpha + q) = h(\alpha) + H q$. -/
theorem toFun_add (α q : Fin dα → ℝ) : CS.toFun (α + q) = CS.toFun α + CS.linPart q := by
  rw [toFun_def, toFun_def, map_add, add_assoc]

/-- Affine difference identity $h(\alpha) - h(\beta) = H(\alpha - \beta)$. -/
theorem toFun_sub (α β : Fin dα → ℝ) : CS.toFun α - CS.toFun β = CS.linPart (α - β) := by
  rw [toFun_def, toFun_def, map_sub]; abel

/-- For $\alpha \in Y$, $h(\alpha)$ lies in `posFluxCone M`. -/
theorem toFun_mem_posFluxCone {α : Fin dα → ℝ} (hα : α ∈ CS.domain) :
    CS.toFun α ∈ posFluxCone M :=
  CS.mapsTo_posFluxCone α hα

/-- For $\alpha \in Y$, $h(\alpha)$ lies in the strictly positive orthant `PosOrthant m`. -/
theorem toFun_mem_posOrthant {α : Fin dα → ℝ} (hα : α ∈ CS.domain) :
    CS.toFun α ∈ PosOrthant m :=
  (mem_posFluxCone_iff.mp (CS.toFun_mem_posFluxCone hα)).1

/-- For $\alpha \in Y$, $\Gamma h(\alpha) = 0$. -/
theorem stoichiometricMatrix_mulVec_toFun {α : Fin dα → ℝ} (hα : α ∈ CS.domain) :
    M.stoichiometricMatrixRing ℝ *ᵥ CS.toFun α = 0 :=
  (mem_posFluxCone_iff.mp (CS.toFun_mem_posFluxCone hα)).2

/-- Every vector in the image of `CS.linPart` lies in $\ker \Gamma$. -/
theorem stoichiometricMatrix_mulVec_linPart (q : Fin dα → ℝ) :
    M.stoichiometricMatrixRing ℝ *ᵥ CS.linPart q = 0 :=
  CS.range_linPart_le_ker ⟨q, rfl⟩

include CS in
/-- Existence of a cross-section witnesses that `posFluxCone M` is nonempty. -/
theorem posFluxCone_nonempty : (posFluxCone M).Nonempty :=
  let ⟨α₀, hα₀⟩ := CS.domain_nonempty
  ⟨CS.toFun α₀, CS.toFun_mem_posFluxCone hα₀⟩

/-- Injectivity of the affine map `CS.toFun`. -/
theorem toFun_injective : Function.Injective CS.toFun := fun α β h ↦ by
  have hsub : CS.linPart (α - β) = 0 := by rw [← CS.toFun_sub, h, sub_self]
  exact sub_eq_zero.mp (CS.linPart_injective (hsub.trans (map_zero CS.linPart).symm))

/-- Global $C^\infty$ smoothness of `CS.toFun`. -/
theorem contDiff_toFun : ContDiff ℝ (⊤ : ℕ∞) CS.toFun :=
  contDiff_const.add CS.linPart.contDiff

/-- Exact Fréchet derivative `HasFDerivAt CS.toFun CS.linPart α`. -/
theorem hasFDerivAt_toFun (α : Fin dα → ℝ) : HasFDerivAt CS.toFun CS.linPart α := by
  simpa [toFun_def] using CS.linPart.hasFDerivAt.const_add CS.basePoint

/-- Fréchet derivative of `CS.toFun` equals `CS.linPart` everywhere. -/
theorem fderiv_toFun (α : Fin dα → ℝ) : fderiv ℝ CS.toFun α = CS.linPart :=
  (CS.hasFDerivAt_toFun α).fderiv

/-- Unique ray factorization restated directly in terms of `CS.toFun`. -/
theorem ray_decomp_toFun {c : Fin m → ℝ} (hc : c ∈ posFluxCone M) :
    ∃! al : (Fin dα → ℝ) × (Fin p → ℝ),
      al.1 ∈ CS.domain ∧ al.2 ∈ PosOrthant p ∧ c = (P.partMatrix *ᵥ al.2) * CS.toFun al.1 :=
  CS.ray_decomp c hc

/-- If $H q = h(\alpha_0) \circ (\mathbf{1}_{\mathcal{P}} t)$ at $\alpha_0 \in Y$, then $q = 0$
and $t = 0$. -/
theorem eq_zero_of_linPart_eq_mul_partMatrix {α₀ : Fin dα → ℝ} (hα₀ : α₀ ∈ CS.domain)
    {q : Fin dα → ℝ} {t : Fin p → ℝ}
    (h : CS.linPart q = CS.toFun α₀ * (P.partMatrix *ᵥ t)) : q = 0 ∧ t = 0 := by
  have h1 := eventually_add_smul_mem CS.isOpen_domain hα₀ q
  have h2 := eventually_add_smul_mem (isOpen_posOrthant p) (one_mem_posOrthant p) t
  have hne : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
      α₀ + ε • q ∈ CS.domain ∧ (1 : Fin p → ℝ) + ε • t ∈ PosOrthant p :=
    eventually_nhdsWithin_of_eventually_nhds (h1.and h2)
  obtain ⟨ε, ⟨hαε, htε⟩, hε_ne⟩ := (hne.and self_mem_nhdsWithin).exists
  obtain ⟨_, -, huniq⟩ := CS.ray_decomp_toFun (CS.toFun_mem_posFluxCone hαε)
  have hp : (α₀ + ε • q, (1 : Fin p → ℝ)) = (α₀, (1 : Fin p → ℝ) + ε • t) := by
    refine (huniq (α₀ + ε • q, 1) ⟨hαε, one_mem_posOrthant p, by simp⟩).trans
      (huniq (α₀, 1 + ε • t) ⟨hα₀, htε, ?_⟩).symm
    rw [CS.toFun_add, map_smul, h, Matrix.mulVec_add, P.partMatrix_mulVec_one, Matrix.mulVec_smul]
    ext j; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
  have hq0 : ε • q = 0 := by simpa using congrArg Prod.fst hp
  have ht0 : ε • t = 0 := by simpa using (congrArg Prod.snd hp).symm
  exact ⟨(smul_eq_zero.mp hq0).resolve_left hε_ne, (smul_eq_zero.mp ht0).resolve_left hε_ne⟩

/-- Direct-sum independence of $\mathrm{im}\,H$ and
$D_{h(\alpha_0)}(\mathrm{im}\,\mathbf{1}_{\mathcal{P}})$ for any $\alpha_0 \in Y$. -/
theorem disjoint_range_linPart_diagonal_partMatrix {α₀ : Fin dα → ℝ} (hα₀ : α₀ ∈ CS.domain) :
    Disjoint (LinearMap.range CS.linPart.toLinearMap)
      (LinearMap.range ((Matrix.diagonal (CS.toFun α₀) * P.partMatrix).mulVecLin)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨q, rfl⟩ ⟨t, ht⟩
  have heq : CS.linPart q = CS.toFun α₀ * (P.partMatrix *ᵥ t) := by
    ext j
    have hj := congrFun ht.symm j
    rwa [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hj
  rw [(CS.eq_zero_of_linPart_eq_mul_partMatrix hα₀ heq).1, map_zero]

/-- Disjointness $\mathrm{im}(D_{1/h(\alpha_0)} H) \cap \mathrm{im}\,\mathbf{1}_{\mathcal{P}} =
\{0\}$ for any $\alpha_0 \in Y$. -/
theorem disjoint_inv_diagonal_linPart_partMatrix {α₀ : Fin dα → ℝ} (hα₀ : α₀ ∈ CS.domain) :
    Disjoint
      (LinearMap.range
        ((Matrix.diagonal (CS.toFun α₀)⁻¹).mulVecLin.comp CS.linPart.toLinearMap))
      (LinearMap.range P.partMatrix.mulVecLin) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨q, rfl⟩ ⟨t, ht⟩
  have heq : CS.linPart q = CS.toFun α₀ * (P.partMatrix *ᵥ t) := by
    ext j
    have hj := congrFun ht.symm j
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, ContinuousLinearMap.coe_coe,
      Matrix.mulVec_diagonal, Pi.inv_apply] at hj
    have hne := posOrthant_ne_zero (CS.toFun_mem_posOrthant hα₀) j
    calc CS.linPart q j = CS.toFun α₀ j * ((CS.toFun α₀ j)⁻¹ * CS.linPart q j) := by field_simp
      _ = CS.toFun α₀ j * (P.partMatrix *ᵥ t) j := by rw [hj]
  rw [(CS.eq_zero_of_linPart_eq_mul_partMatrix hα₀ heq).1, map_zero]

/-- Decomposition $\ker \Gamma = \mathrm{im}\,H \sqcup
D_{h(\alpha_0)}(\mathrm{im}\,\mathbf{1}_{\mathcal{P}})$ when `M` factors over `P` and
$\alpha_0 \in Y$. -/
theorem sup_range_linPart_diagonal_partMatrix (hfac : NetworkFactorsOver M P)
    {α₀ : Fin dα → ℝ} (hα₀ : α₀ ∈ CS.domain) :
    LinearMap.range CS.linPart.toLinearMap ⊔
        LinearMap.range ((Matrix.diagonal (CS.toFun α₀) * P.partMatrix).mulVecLin) =
      LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin := by
  refine le_antisymm (sup_le CS.range_linPart_le_ker ?_) fun z hz ↦ ?_
  · rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    have hmul : Matrix.diagonal (CS.toFun α₀) *ᵥ (P.partMatrix *ᵥ t) =
        (P.partMatrix *ᵥ t) * CS.toFun α₀ := by
      ext j; rw [Matrix.mulVec_diagonal, Pi.mul_apply, mul_comm]
    rw [hmul]
    exact hfac.mulVec_partMatrix_mul_eq_zero t (CS.stoichiometricMatrix_mulVec_toFun hα₀)
  · have hpos := eventually_add_smul_mem (isOpen_posOrthant m) (CS.toFun_mem_posOrthant hα₀) z
    have hne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, CS.toFun α₀ + ε • z ∈ PosOrthant m :=
      eventually_nhdsWithin_of_eventually_nhds hpos
    obtain ⟨ε, hε_pos, hε_ne⟩ := (hne.and self_mem_nhdsWithin).exists
    have hcε : CS.toFun α₀ + ε • z ∈ posFluxCone M :=
      ⟨hε_pos, by
        rw [Matrix.mulVec_add, CS.stoichiometricMatrix_mulVec_toFun hα₀, zero_add,
          Matrix.mulVec_smul, show M.stoichiometricMatrixRing ℝ *ᵥ z = 0 from hz, smul_zero]⟩
    obtain ⟨⟨α₁, lam₁⟩, ⟨-, -, heq⟩, -⟩ := CS.ray_decomp_toFun hcε
    have hsplit : ε • z = (P.partMatrix *ᵥ lam₁) * CS.linPart (α₁ - α₀) +
        (Matrix.diagonal (CS.toFun α₀) * P.partMatrix) *ᵥ (lam₁ - 1) := by
      have hdiff : CS.toFun α₁ = CS.toFun α₀ + CS.linPart (α₁ - α₀) := by
        rw [← CS.toFun_sub, add_sub_cancel]
      ext j
      have hj := congrFun heq j
      rw [hdiff, mul_add] at hj
      have hd : ((Matrix.diagonal (CS.toFun α₀) * P.partMatrix) *ᵥ (lam₁ - 1)) j =
          CS.toFun α₀ j * ((P.partMatrix *ᵥ lam₁) j - 1) := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec_sub,
          P.partMatrix_mulVec_one, Pi.sub_apply, Pi.one_apply]
      rw [Pi.add_apply, hd]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hj ⊢; linarith
    have hmem : ε • z ∈ LinearMap.range CS.linPart.toLinearMap ⊔
        LinearMap.range ((Matrix.diagonal (CS.toFun α₀) * P.partMatrix).mulVecLin) :=
      hsplit ▸ add_mem
        (Submodule.mem_sup_left (CS.factors_linPart.partMatrix_mulVec_mul_mem lam₁ ⟨α₁ - α₀, rfl⟩))
        (Submodule.mem_sup_right ⟨lam₁ - 1, rfl⟩)
    simpa [smul_smul, inv_mul_cancel₀ hε_ne] using Submodule.smul_mem _ ε⁻¹ hmem

include CS in
/-- Dimension identity $r + d_\alpha + p = m$ when `M` factors over `P`. -/
theorem stoichiometricRank_add_card_eq (hfac : NetworkFactorsOver M P) :
    M.stoichiometricRank ℝ + dα + p = m := by
  obtain ⟨α₀, hα₀⟩ := CS.domain_nonempty
  have hP_inj : Function.Injective
      (Matrix.diagonal (CS.toFun α₀) * P.partMatrix).mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro t ht
    have hm : P.partMatrix *ᵥ t = 0 := by
      ext j
      have hj := congrFun ht j
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hj
      exact (mul_eq_zero.mp hj).resolve_left (posOrthant_ne_zero (CS.toFun_mem_posOrthant hα₀) j)
    exact P.partMatrix_mulVec_injective (hm.trans (Matrix.mulVec_zero _).symm)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range CS.linPart.toLinearMap)
    (LinearMap.range ((Matrix.diagonal (CS.toFun α₀) * P.partMatrix).mulVecLin))
  rw [(CS.disjoint_range_linPart_diagonal_partMatrix hα₀).eq_bot, finrank_bot, add_zero,
    CS.sup_range_linPart_diagonal_partMatrix hfac hα₀,
    (LinearEquiv.ofInjective CS.linPart.toLinearMap CS.linPart_injective).finrank_eq.symm,
    (LinearEquiv.ofInjective _ hP_inj).finrank_eq.symm,
    Module.finrank_fin_fun, Module.finrank_fin_fun] at hsum
  have hrn := (M.stoichiometricMatrixRing ℝ).mulVecLin.finrank_range_add_finrank_ker
  rw [← MassActionNetwork.stoichiometricSubspace_eq_range_mulVecLin,
    ← MassActionNetwork.stoichiometricRank_def, Module.finrank_fin_fun] at hrn
  omega

include CS in
/-- Inequality $r + p \le m$ whenever `M` factors over `P` and admits a `FluxCrossSection`. -/
theorem stoichiometricRank_add_le (hfac : NetworkFactorsOver M P) :
    M.stoichiometricRank ℝ + p ≤ m := by
  have := CS.stoichiometricRank_add_card_eq hfac; omega

include CS in
/-- Dimension of a flat cross-section domain equals $m - r - p$. -/
theorem card_eq (hfac : NetworkFactorsOver M P) : dα = m - M.stoichiometricRank ℝ - p := by
  have := CS.stoichiometricRank_add_card_eq hfac; omega

end FluxCrossSection

/-- Non-vacuity and existence of flat cross-sections: every mass-action network factoring over a
$p$-partition $\mathcal{P}$ with nonempty positive flux cone admits a
`FluxCrossSection M P (m - M.stoichiometricRank ℝ - p)` whose open domain contains `0`. -/
theorem exists_fluxCrossSection {n m p : ℕ} {κ R : Type*}
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (hfac : NetworkFactorsOver M P) (hne : (posFluxCone M).Nonempty) :
    ∃ CS : FluxCrossSection M P (m - M.stoichiometricRank ℝ - p),
      (0 : Fin (m - M.stoichiometricRank ℝ - p) → ℝ) ∈ CS.domain := by
  obtain ⟨c₀, hc₀_pos, hc₀_ker⟩ := hne
  let s : Fin p → ℝ := fun i ↦ ∑ j ∈ P.blocks i, c₀ j
  have hs_pos : ∀ i : Fin p, 0 < s i := fun i ↦
    Finset.sum_pos (fun j _ ↦ mem_posOrthant_iff.mp hc₀_pos j) (P.nonempty i)
  let Φ : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun z i ↦ (∑ j ∈ P.blocks i, z j) / s i
      map_add' := fun x y ↦ by ext i; simp [Finset.sum_add_distrib, add_div]
      map_smul' := fun c x ↦ by ext i; simp [← Finset.mul_sum, mul_div_assoc] }
  let Lray : (Fin p → ℝ) →ₗ[ℝ] (Fin m → ℝ) := (Matrix.diagonal c₀ * P.partMatrix).mulVecLin
  have hΦ_Lray : ∀ t : Fin p → ℝ, Φ (Lray t) = t := fun t ↦ by
    ext i
    have hsum : ∑ j ∈ P.blocks i, (Lray t) j = t i * s i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      change ((Matrix.diagonal c₀ * P.partMatrix) *ᵥ t) j = t i * c₀ j
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, P.partMatrix_mulVec_apply_mem t hj,
        mul_comm]
    change (∑ j ∈ P.blocks i, (Lray t) j) / s i = t i
    rw [hsum, mul_div_cancel_right₀ _ (hs_pos i).ne']
  let kerΓ : Submodule ℝ (Fin m → ℝ) := LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin
  have hLray_le : LinearMap.range Lray ≤ kerΓ := by
    rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hm : Lray t = (P.partMatrix *ᵥ t) * c₀ := by
      ext j; change ((Matrix.diagonal c₀ * P.partMatrix) *ᵥ t) j = _
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.mul_apply, mul_comm]
    rw [hm]; exact hfac.mulVec_partMatrix_mul_eq_zero t hc₀_ker
  let Hsub : Submodule ℝ (Fin m → ℝ) := kerΓ ⊓ LinearMap.ker Φ
  have hH_fac : SubspaceFactorsOver Hsub P := by
    rw [subspaceFactorsOver_iff]
    rintro z ⟨hz_ker, hz_Φ⟩ k
    refine ⟨subspaceFactorsOver_iff.mp ((networkFactorsOver_iff M P).mp hfac) z hz_ker k, ?_⟩
    change Φ (P.blockProj k z) = 0; ext i
    change (∑ j ∈ P.blocks i, P.blockProj k z j) / s i = 0
    by_cases hik : i = k
    · subst hik
      have hsum : ∑ j ∈ P.blocks i, P.blockProj i z j = ∑ j ∈ P.blocks i, z j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      rw [hsum]; exact congrFun hz_Φ i
    · have hsum : ∑ j ∈ P.blocks i, P.blockProj k z j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp [Finset.disjoint_left.mp (P.pairwise_disjoint hik) hj]
      rw [hsum, zero_div]
  have hdisj : Disjoint Hsub (LinearMap.range Lray) := by
    rw [Submodule.disjoint_def]; rintro _ ⟨_, hzΦ⟩ ⟨t, rfl⟩
    rw [(hΦ_Lray t).symm.trans hzΦ, map_zero]
  have hsup : Hsub ⊔ LinearMap.range Lray = kerΓ := by
    refine le_antisymm (sup_le inf_le_left hLray_le) fun z hz ↦ ?_
    have h1 : z - Lray (Φ z) ∈ Hsub :=
      ⟨sub_mem hz (hLray_le ⟨Φ z, rfl⟩),
        by change Φ (z - Lray (Φ z)) = 0; rw [map_sub, hΦ_Lray, sub_self]⟩
    have h2 : Lray (Φ z) ∈ LinearMap.range Lray := ⟨Φ z, rfl⟩
    simpa [sub_add_cancel] using add_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
  have hH_dim : Module.finrank ℝ Hsub = m - M.stoichiometricRank ℝ - p := by
    have hLray_inj : Function.Injective Lray := fun t₁ t₂ h ↦ by
      rw [← hΦ_Lray t₁, ← hΦ_Lray t₂, h]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Hsub (LinearMap.range Lray)
    rw [hdisj.eq_bot, finrank_bot, add_zero, hsup,
      (LinearEquiv.ofInjective Lray hLray_inj).finrank_eq.symm, Module.finrank_fin_fun] at hsum
    have hrn := (M.stoichiometricMatrixRing ℝ).mulVecLin.finrank_range_add_finrank_ker
    rw [← MassActionNetwork.stoichiometricSubspace_eq_range_mulVecLin,
      ← MassActionNetwork.stoichiometricRank_def, Module.finrank_fin_fun] at hrn
    change _ + Module.finrank ℝ kerΓ = m at hrn; omega
  let b := Module.finBasisOfFinrankEq ℝ Hsub hH_dim
  let Hlin : (Fin (m - M.stoichiometricRank ℝ - p) → ℝ) →L[ℝ] (Fin m → ℝ) :=
    (Hsub.subtype.comp b.equivFun.symm.toLinearMap).toContinuousLinearMap
  have hHlin_inj : Function.Injective Hlin := Hsub.injective_subtype.comp b.equivFun.symm.injective
  have hHlin_range : LinearMap.range Hlin.toLinearMap = Hsub := by
    change LinearMap.range (Hsub.subtype.comp b.equivFun.symm.toLinearMap) = Hsub
    rw [LinearMap.range_comp_of_range_eq_top _ b.equivFun.symm.range, Submodule.range_subtype]
  let dom : Set (Fin (m - M.stoichiometricRank ℝ - p) → ℝ) := {α | c₀ + Hlin α ∈ PosOrthant m}
  have h0_dom : (0 : Fin (m - M.stoichiometricRank ℝ - p) → ℝ) ∈ dom := by simpa [dom] using hc₀_pos
  refine ⟨{
    domain := dom
    isOpen_domain := (isOpen_posOrthant m).preimage (continuous_const.add Hlin.continuous)
    domain_nonempty := ⟨0, h0_dom⟩
    basePoint := c₀
    linPart := Hlin
    mapsTo_posFluxCone := fun α hα ↦ by
      refine ⟨hα, ?_⟩
      have hH : Hlin α ∈ Hsub := hHlin_range ▸ ⟨α, rfl⟩
      rw [Matrix.mulVec_add, hc₀_ker, zero_add]; exact hH.1
    linPart_injective := hHlin_inj
    range_linPart_le_ker := hHlin_range.le.trans inf_le_left
    factors_linPart := hHlin_range.symm ▸ hH_fac
    ray_decomp := fun c ⟨hc_pos, hc_ker⟩ ↦ ?_
  }, h0_dom⟩
  let lam : Fin p → ℝ := Φ c
  have hlam_pos : lam ∈ PosOrthant p := mem_posOrthant_iff.mpr fun i ↦
    div_pos (Finset.sum_pos (fun j _ ↦ mem_posOrthant_iff.mp hc_pos j) (P.nonempty i)) (hs_pos i)
  let cHat : Fin m → ℝ := (P.partMatrix *ᵥ lam⁻¹) * c
  have hcHat_pos : cHat ∈ PosOrthant m := mem_posOrthant_iff.mpr fun j ↦ by
    change 0 < (P.partMatrix *ᵥ lam⁻¹) j * c j
    rw [P.partMatrix_mulVec_apply, Pi.inv_apply]
    exact mul_pos (inv_pos.mpr (mem_posOrthant_iff.mp hlam_pos (P.blockOf j)))
      (mem_posOrthant_iff.mp hc_pos j)
  have hΦ_cHat : Φ cHat = 1 := by
    ext i
    have hsum : ∑ j ∈ P.blocks i, cHat j = (lam i)⁻¹ * ∑ j ∈ P.blocks i, c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      change (P.partMatrix *ᵥ lam⁻¹) j * c j = (lam i)⁻¹ * c j
      rw [P.partMatrix_mulVec_apply_mem lam⁻¹ hj, Pi.inv_apply]
    change (∑ j ∈ P.blocks i, cHat j) / s i = 1
    rw [hsum, mul_div_assoc]; exact inv_mul_cancel₀ (posOrthant_ne_zero hlam_pos i)
  have hΦ_c₀ : Φ c₀ = 1 := by
    have hc₀_eq : Lray 1 = c₀ := by
      ext j; change ((Matrix.diagonal c₀ * P.partMatrix) *ᵥ 1) j = c₀ j
      rw [← Matrix.mulVec_mulVec, P.partMatrix_mulVec_one, Matrix.mulVec_diagonal, Pi.one_apply,
        mul_one]
    rw [← hc₀_eq, hΦ_Lray]
  have hdiff_H : cHat - c₀ ∈ Hsub :=
    ⟨sub_mem (hfac.mulVec_partMatrix_mul_eq_zero lam⁻¹ hc_ker) hc₀_ker,
      by change Φ (cHat - c₀) = 0; rw [map_sub, hΦ_cHat, hΦ_c₀, sub_self]⟩
  obtain ⟨α, hα_eq⟩ := hHlin_range ▸ hdiff_H
  have hc₀_add : c₀ + Hlin α = cHat := by
    change c₀ + Hlin.toLinearMap α = cHat; rw [hα_eq, add_sub_cancel]
  have hc_recon : c = (P.partMatrix *ᵥ lam) * (c₀ + Hlin α) := by
    rw [hc₀_add]; ext j
    change c j = (P.partMatrix *ᵥ lam) j * ((P.partMatrix *ᵥ lam⁻¹) j * c j)
    rw [P.partMatrix_mulVec_apply, P.partMatrix_mulVec_apply, Pi.inv_apply, ← mul_assoc,
      mul_inv_cancel₀ (posOrthant_ne_zero hlam_pos (P.blockOf j)), one_mul]
  refine ⟨(α, lam), ⟨by change c₀ + Hlin α ∈ PosOrthant m; rwa [hc₀_add], hlam_pos, hc_recon⟩, ?_⟩
  rintro ⟨α', lam'⟩ ⟨_, -, hc'⟩
  have hlam'_eq : lam' = lam := by
    have hsplit : c = Lray lam' + (P.partMatrix *ᵥ lam') * Hlin α' := by
      rw [hc', mul_add]; congr 1; ext j
      change (P.partMatrix *ᵥ lam') j * c₀ j = ((Matrix.diagonal c₀ * P.partMatrix) *ᵥ lam') j
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, mul_comm]
    have hΦ0 : Φ ((P.partMatrix *ᵥ lam') * Hlin α') = 0 :=
      (hH_fac.partMatrix_mulVec_mul_mem lam' (hHlin_range ▸ ⟨α', rfl⟩)).2
    change lam' = Φ c; rw [hsplit, map_add, hΦ_Lray, hΦ0, add_zero]
  subst hlam'_eq
  refine Prod.ext (hHlin_inj (add_left_cancel (funext fun j ↦ mul_left_cancel₀ ?_
    (congrFun (hc'.symm.trans hc_recon) j)))) rfl
  rw [P.partMatrix_mulVec_apply]; exact posOrthant_ne_zero hlam_pos (P.blockOf j)

end FluxCrossSection

/-! ## Equilibrium Parametrization $F$, Solvability Map, and Alternative Equations $f_K$ -/

section AlternativeEquationsDefs

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
  (CS : FluxCrossSection M P dα) (W : Matrix (Fin dW) (Fin m) ℝ)
  (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
  (Z : Matrix (Fin dZ) (Fin n) ℝ) (K : Fin dZ → ℝ)

/-- Equilibrium concentration parametrization
$F(\alpha, \mu, \kappa) = (h(\alpha) / \kappa)^{\widehat{G}} \circ \mu^{\widehat{Q}}$. -/
def equilibriumParam (y : (Fin dα → ℝ) × (Fin dQ → ℝ)) (k : Fin m → ℝ) : Fin n → ℝ :=
  vecMatPow (CS.toFun y.1 / k) (topGenInverse G) * vecMatPow y.2 (topSourceKernel Q)

/-- Definitional unfolding of `equilibriumParam`. -/
theorem equilibriumParam_def (y : (Fin dα → ℝ) × (Fin dQ → ℝ)) (k : Fin m → ℝ) :
    equilibriumParam CS G Q y k =
      vecMatPow (CS.toFun y.1 / k) (topGenInverse G) * vecMatPow y.2 (topSourceKernel Q) := by rfl

/-- Coordinate evaluation of `equilibriumParam`. -/
@[simp, grind =] theorem equilibriumParam_apply (y : (Fin dα → ℝ) × (Fin dQ → ℝ)) (k : Fin m → ℝ)
    (i : Fin n) :
    equilibriumParam CS G Q y k i =
      vecMatPow (CS.toFun y.1 / k) (topGenInverse G) i *
        vecMatPow y.2 (topSourceKernel Q) i := by rfl

/-- `equilibriumParam` maps `(Y × ℝ^{dQ}_+) × ℝ^m_+` into `PosOrthant n`. -/
theorem equilibriumParam_mem_posOrthant {y : (Fin dα → ℝ) × (Fin dQ → ℝ)} {k : Fin m → ℝ}
    (hα : y.1 ∈ CS.domain) (hμ : y.2 ∈ PosOrthant dQ) (hk : k ∈ PosOrthant m) :
    equilibriumParam CS G Q y k ∈ PosOrthant n :=
  mul_mem_posOrthant
    (vecMatPow_mem_posOrthant (div_mem_posOrthant (CS.toFun_mem_posOrthant hα) hk) _)
    (vecMatPow_mem_posOrthant hμ _)

/-- The solvability map $(\alpha, \kappa) \mapsto h(\alpha)^W - \kappa^W$. -/
def solvabilityMap (p : (Fin dα → ℝ) × (Fin m → ℝ)) : Fin dW → ℝ :=
  vecMatPow (CS.toFun p.1) W - vecMatPow p.2 W

/-- Definitional unfolding of `solvabilityMap`. -/
theorem solvabilityMap_def (p : (Fin dα → ℝ) × (Fin m → ℝ)) :
    solvabilityMap CS W p = vecMatPow (CS.toFun p.1) W - vecMatPow p.2 W := by rfl

/-- Coordinate evaluation of `solvabilityMap`. -/
@[simp, grind =] theorem solvabilityMap_apply (p : (Fin dα → ℝ) × (Fin m → ℝ)) (r : Fin dW) :
    solvabilityMap CS W p r = vecMatPow (CS.toFun p.1) W r - vecMatPow p.2 W r := by rfl

/-- Zero characterization of `solvabilityMap`: $h(\alpha)^W - \kappa^W = 0 \iff h(\alpha)^W =
\kappa^W$. -/
theorem solvabilityMap_eq_zero_iff (α : Fin dα → ℝ) (k : Fin m → ℝ) :
    solvabilityMap CS W (α, k) = 0 ↔ vecMatPow (CS.toFun α) W = vecMatPow k W := sub_eq_zero

/-- Block-form alternative equations map
$f_K((\alpha, \mu), \kappa) = (h(\alpha)^W - \kappa^W,\, Z F(\alpha, \mu, \kappa) - K)$. -/
def altEqBlockMap (p : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ)) :
    (Fin dW → ℝ) × (Fin dZ → ℝ) :=
  (solvabilityMap CS W (p.1.1, p.2), Z *ᵥ equilibriumParam CS G Q p.1 p.2 - K)

/-- Definitional unfolding of `altEqBlockMap`. -/
theorem altEqBlockMap_def (p : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ)) :
    altEqBlockMap CS W G Q Z K p =
      (solvabilityMap CS W (p.1.1, p.2), Z *ᵥ equilibriumParam CS G Q p.1 p.2 - K) := by rfl

/-- First block projection of `altEqBlockMap`. -/
@[simp, grind =] theorem altEqBlockMap_fst (p : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ)) :
    (altEqBlockMap CS W G Q Z K p).1 = solvabilityMap CS W (p.1.1, p.2) := by rfl

/-- Second block projection of `altEqBlockMap`. -/
@[simp, grind =] theorem altEqBlockMap_snd (p : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ)) :
    (altEqBlockMap CS W G Q Z K p).2 = Z *ᵥ equilibriumParam CS G Q p.1 p.2 - K := by rfl

/-- Zero characterization of `altEqBlockMap`. -/
theorem altEqBlockMap_eq_zero_iff (y : (Fin dα → ℝ) × (Fin dQ → ℝ)) (k : Fin m → ℝ) :
    altEqBlockMap CS W G Q Z K (y, k) = 0 ↔
      vecMatPow (CS.toFun y.1) W = vecMatPow k W ∧ Z *ᵥ equilibriumParam CS G Q y k = K := by
  rw [altEqBlockMap_def, Prod.mk_eq_zero, solvabilityMap_eq_zero_iff, sub_eq_zero]

private def prodFinLinearEquiv (a b : ℕ) :
    ((Fin a → ℝ) × (Fin b → ℝ)) ≃ₗ[ℝ] (Fin (a + b) → ℝ) where
  toFun uv := Fin.addCases (motive := fun _ ↦ ℝ) uv.1 uv.2
  map_add' x y := funext fun k ↦ by refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  map_smul' c x := funext fun k ↦ by refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  invFun w := (fun i ↦ w (Fin.castAdd b i), fun j ↦ w (Fin.natAdd a j))
  left_inv uv := Prod.ext (funext fun i ↦ Fin.addCases_left (motive := fun _ ↦ ℝ) i)
    (funext fun j ↦ Fin.addCases_right (motive := fun _ ↦ ℝ) j)
  right_inv w := funext fun k ↦ Fin.addCases (fun i ↦ Fin.addCases_left (motive := fun _ ↦ ℝ) i)
    (fun j ↦ Fin.addCases_right (motive := fun _ ↦ ℝ) j) k

/-- Canonical continuous linear equivalence concatenating `(Fin a → ℝ) × (Fin b → ℝ)` into
`Fin (a + b) → ℝ` via `Fin.addCases`. -/
def prodFinEquivL (a b : ℕ) : ((Fin a → ℝ) × (Fin b → ℝ)) ≃L[ℝ] (Fin (a + b) → ℝ) :=
  (prodFinLinearEquiv a b).toContinuousLinearEquiv

/-- Left-block evaluation of `prodFinEquivL`. -/
@[simp] theorem prodFinEquivL_apply_castAdd (a b : ℕ) (uv : (Fin a → ℝ) × (Fin b → ℝ))
    (i : Fin a) : prodFinEquivL a b uv (Fin.castAdd b i) = uv.1 i :=
  Fin.addCases_left (motive := fun _ ↦ ℝ) i

/-- Right-block evaluation of `prodFinEquivL`. -/
@[simp] theorem prodFinEquivL_apply_natAdd (a b : ℕ) (uv : (Fin a → ℝ) × (Fin b → ℝ))
    (j : Fin b) : prodFinEquivL a b uv (Fin.natAdd a j) = uv.2 j :=
  Fin.addCases_right (motive := fun _ ↦ ℝ) j

/-- Inverse evaluation of `prodFinEquivL`. -/
@[simp] theorem prodFinEquivL_symm_apply (a b : ℕ) (w : Fin (a + b) → ℝ) :
    (prodFinEquivL a b).symm w = (fun i ↦ w (Fin.castAdd b i), fun j ↦ w (Fin.natAdd a j)) := by
  ext i <;> rfl

/-- Canonical index-cast continuous linear equivalence `(Fin a → ℝ) ≃L[ℝ] (Fin b → ℝ)` for
`h : a = b`. -/
def castFinEquivL {a b : ℕ} (h : a = b) : (Fin a → ℝ) ≃L[ℝ] (Fin b → ℝ) where
  toFun u := u ∘ Fin.cast h.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := v ∘ Fin.cast h
  left_inv _ := funext fun _ ↦ rfl
  right_inv _ := funext fun _ ↦ rfl
  continuous_toFun := continuous_pi fun j ↦ continuous_apply (Fin.cast h.symm j)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (Fin.cast h i)

/-- Forward evaluation of `castFinEquivL`. -/
@[simp] theorem castFinEquivL_apply {a b : ℕ} (h : a = b) (u : Fin a → ℝ) (j : Fin b) :
    castFinEquivL h u j = u (Fin.cast h.symm j) := by rfl

/-- Inverse evaluation of `castFinEquivL`. -/
@[simp] theorem castFinEquivL_symm_apply {a b : ℕ} (h : a = b) (v : Fin b → ℝ) (i : Fin a) :
    (castFinEquivL h).symm v i = v (Fin.cast h i) := by rfl

/-- Square Euclidean-space alternative equations map on `(Fin (dα + dQ) → ℝ) × (Fin m → ℝ) →
(Fin (dα + dQ) → ℝ)` when `hdim : dW + dZ = dα + dQ`. -/
def altEqMap (hdim : dW + dZ = dα + dQ) (p : (Fin (dα + dQ) → ℝ) × (Fin m → ℝ)) :
    Fin (dα + dQ) → ℝ :=
  castFinEquivL hdim
    (prodFinEquivL dW dZ (altEqBlockMap CS W G Q Z K ((prodFinEquivL dα dQ).symm p.1, p.2)))

/-- Definitional unfolding of `altEqMap`. -/
theorem altEqMap_def (hdim : dW + dZ = dα + dQ) (p : (Fin (dα + dQ) → ℝ) × (Fin m → ℝ)) :
    altEqMap CS W G Q Z K hdim p =
      castFinEquivL hdim
        (prodFinEquivL dW dZ
          (altEqBlockMap CS W G Q Z K ((prodFinEquivL dα dQ).symm p.1, p.2))) := by rfl

/-- Zero characterization of `altEqMap` via `altEqBlockMap`. -/
@[simp] theorem altEqMap_eq_zero_iff (hdim : dW + dZ = dα + dQ)
    (p : (Fin (dα + dQ) → ℝ) × (Fin m → ℝ)) :
    altEqMap CS W G Q Z K hdim p = 0 ↔
      altEqBlockMap CS W G Q Z K ((prodFinEquivL dα dQ).symm p.1, p.2) = 0 := by
  rw [altEqMap_def, ContinuousLinearEquiv.map_eq_zero_iff, ContinuousLinearEquiv.map_eq_zero_iff]

include CS in
/-- Dimension equality $d_W + d_Z = d_\alpha + d_Q$ for any network factoring over $\mathcal{P}$
with associated matrices $W, Q, Z$ and flat cross-section `CS`. -/
theorem altEq_dim_eq (hfac : NetworkFactorsOver M P) {W : Matrix (Fin dW) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ}
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hZ : IsConservationMatrix M Z) : dW + dZ = dα + dQ := by
  have hcW := hW.card_eq; have hcQ := hQ.card_eq; have hcZ := hZ.card_eq
  have hcα := CS.card_eq hfac; have h1 := CS.stoichiometricRank_add_le hfac
  have h2 := sourceRank_add_le_reactions M P; have h3 := sourceRank_le_species M P
  have h4 := stoichiometricRank_le_species M; omega

/-- Joint $C^\infty$ smoothness of `equilibriumParam` at `(y₀, k₀) ∈ (Y × ℝ^{dQ}_+) × ℝ^m_+`. -/
theorem contDiffAt_equilibriumParam {y₀ : (Fin dα → ℝ) × (Fin dQ → ℝ)} {k₀ : Fin m → ℝ}
    (hα₀ : y₀.1 ∈ CS.domain) (hμ₀ : y₀.2 ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ) ↦ equilibriumParam CS G Q p.1 p.2)
      (y₀, k₀) := by
  have hdiv : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ) ↦ CS.toFun p.1.1 / p.2) (y₀, k₀) := by
    rw [contDiffAt_pi]; intro j
    have hnum : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ) ↦ CS.toFun p.1.1 j) (y₀, k₀) :=
      ((contDiff_apply (n := (⊤ : ℕ∞)) ℝ (fun _ : Fin m ↦ ℝ) j).comp
        (CS.contDiff_toFun.comp (contDiff_fst.comp contDiff_fst))).contDiffAt
    have hden : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ) ↦ p.2 j) (y₀, k₀) :=
      ((contDiff_apply (n := (⊤ : ℕ∞)) ℝ (fun _ : Fin m ↦ ℝ) j).comp contDiff_snd).contDiffAt
    exact hnum.div hden (posOrthant_ne_zero hk₀ j)
  exact ((contDiffAt_vecMatPow (topGenInverse G)
    (div_mem_posOrthant (CS.toFun_mem_posOrthant hα₀) hk₀)).comp (y₀, k₀) hdiv).mul
    ((contDiffAt_vecMatPow (topSourceKernel Q) hμ₀).comp (y₀, k₀)
      ((contDiff_snd (n := (⊤ : ℕ∞))).comp contDiff_fst).contDiffAt)

/-- State-variable $C^\infty$ smoothness of `y ↦ equilibriumParam CS G Q y k₀`. -/
theorem contDiffAt_equilibriumParam_fst {y₀ : (Fin dα → ℝ) × (Fin dQ → ℝ)} {k₀ : Fin m → ℝ}
    (hα₀ : y₀.1 ∈ CS.domain) (hμ₀ : y₀.2 ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ equilibriumParam CS G Q y k₀) y₀ :=
  (contDiffAt_equilibriumParam CS G Q hα₀ hμ₀ hk₀).comp y₀
    ((contDiff_id (n := (⊤ : ℕ∞))).prodMk contDiff_const).contDiffAt

/-- Joint $C^\infty$ smoothness of `solvabilityMap` at `(α₀, k₀) ∈ Y × ℝ^m_+`. -/
theorem contDiffAt_solvabilityMap {α₀ : Fin dα → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hk₀ : k₀ ∈ PosOrthant m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (solvabilityMap CS W) (α₀, k₀) :=
  ((contDiffAt_vecMatPow W (CS.toFun_mem_posOrthant hα₀)).comp (α₀, k₀)
    (CS.contDiff_toFun.comp contDiff_fst).contDiffAt).sub
    ((contDiffAt_vecMatPow W hk₀).comp (α₀, k₀) (contDiff_snd (n := (⊤ : ℕ∞))).contDiffAt)

/-- Joint $C^\infty$ smoothness of `altEqBlockMap` at `(y₀, k₀) ∈ (Y × ℝ^{dQ}_+) × ℝ^m_+`. -/
theorem contDiffAt_altEqBlockMap {y₀ : (Fin dα → ℝ) × (Fin dQ → ℝ)} {k₀ : Fin m → ℝ}
    (hα₀ : y₀.1 ∈ CS.domain) (hμ₀ : y₀.2 ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (altEqBlockMap CS W G Q Z K) (y₀, k₀) := by
  have hsolv := (contDiffAt_solvabilityMap CS W hα₀ hk₀).comp (y₀, k₀)
    (((contDiff_fst (n := (⊤ : ℕ∞))).comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  let ZL : (Fin n → ℝ) →L[ℝ] (Fin dZ → ℝ) := Z.mulVecLin.toContinuousLinearMap
  have hcons : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ) ↦
        Z *ᵥ equilibriumParam CS G Q p.1 p.2 - K) (y₀, k₀) :=
    ((ZL.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp (y₀, k₀)
      (contDiffAt_equilibriumParam CS G Q hα₀ hμ₀ hk₀)).sub contDiffAt_const
  exact hsolv.prodMk hcons

/-- State-variable $C^\infty$ smoothness of `y ↦ altEqBlockMap CS W G Q Z K (y, k₀)`. -/
theorem contDiffAt_altEqBlockMap_fst {y₀ : (Fin dα → ℝ) × (Fin dQ → ℝ)} {k₀ : Fin m → ℝ}
    (hα₀ : y₀.1 ∈ CS.domain) (hμ₀ : y₀.2 ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ altEqBlockMap CS W G Q Z K (y, k₀)) y₀ :=
  (contDiffAt_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀).comp y₀
    ((contDiff_id (n := (⊤ : ℕ∞))).prodMk contDiff_const).contDiffAt

/-- Joint $C^\infty$ smoothness of `altEqMap` at `(z₀, k₀)`. -/
theorem contDiffAt_altEqMap (hdim : dW + dZ = dα + dQ) {z₀ : Fin (dα + dQ) → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : ((prodFinEquivL dα dQ).symm z₀).1 ∈ CS.domain)
    (hμ₀ : ((prodFinEquivL dα dQ).symm z₀).2 ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (altEqMap CS W G Q Z K hdim) (z₀, k₀) := by
  have hinner : ContDiffAt ℝ (⊤ : ℕ∞)
      (altEqBlockMap CS W G Q Z K ∘ fun p : (Fin (dα + dQ) → ℝ) × (Fin m → ℝ) ↦
        ((prodFinEquivL dα dQ).symm p.1, p.2)) (z₀, k₀) :=
    (contDiffAt_altEqBlockMap CS W G Q Z K (y₀ := (prodFinEquivL dα dQ).symm z₀)
      hα₀ hμ₀ hk₀).comp (z₀, k₀)
      ((((prodFinEquivL dα dQ).symm.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst).prodMk
        contDiff_snd).contDiffAt
  exact (((castFinEquivL hdim).contDiff (n := (⊤ : ℕ∞))).comp
    (prodFinEquivL dW dZ).contDiff).contDiffAt.comp (z₀, k₀) hinner

end AlternativeEquationsDefs

end Papers.arxiv_2609_07265
