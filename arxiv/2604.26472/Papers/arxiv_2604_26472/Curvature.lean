module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Pasechnyuk-Vilensky,
   "Order-Sensitive Sequential Interventions on Ideal Lattices", arXiv:2604.26472,
   https://arxiv.org/abs/2604.26472. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26472.StateSpace
public import Papers.arxiv_2604_26472.Diamonds
public import PaperLib.Order.MobiusInversion.Inversion
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Curvature, Endpoint Potentials, and Exact Decomposition

This module formalizes Section 4 (`\label{sec:curvature}`) and Appendix B (`\label{app:struct}`)
of Dmitry Pasechnyuk-Vilensky, *Order-Sensitive Sequential Interventions on Ideal Lattices*
(`arXiv:2604.26472`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2604.26472».diamondCurvature`: diamond curvature $\kappa_g(d)$ of an edge field
  $g$ across an elementary diamond $d = (I; u, v)$, together with its chain-pairing identity
  `diamondCurvature_eq_lift_boundaryChain`, boundary path-difference identity
  `diamondCurvature_eq_pathValuation_sub`, and linearity lemmas.
- `Papers.«arxiv-2604.26472».swap_sum_identity`: exact telescoping identity expressing
  $V_g(\gamma') - V_g(\gamma)$ along any diamond-swap sequence as the signed sum of diamond
  curvatures $\sum_m \varepsilon_m \kappa_g(d_m)$.
- `Papers.«arxiv-2604.26472».pathValuation_eq_sub_of_potential`,
  `Papers.«arxiv-2604.26472».potentialOfZeroCurvature`,
  `Papers.«arxiv-2604.26472».path_independence_tfae`: equivalence of path-independence, vanishing
  diamond curvature, and existence of an endpoint potential $\Phi$ with
  $g(I, a) = \Phi(I \cup \{a\}) - \Phi(I)$, plus telescoping $V_g(\gamma) = \Phi(J) - \Phi(I)$.
- `Papers.«arxiv-2604.26472».referenceScore`,
  `Papers.«arxiv-2604.26472».reference_decomposition`,
  `Papers.«arxiv-2604.26472».exists_reference_decomposition`: reference-path score
  $\Phi_g^\rho(I, J) := V_g(\rho_{I,J})$ and exact decomposition of $V_g(\gamma)$ into
  reference score plus signed diamond-curvature corrections.
- `Papers.«arxiv-2604.26472».mobius_parameterization`,
  `Papers.«arxiv-2604.26472».mobius_parameterization_of_zero_curvature`: unique M\"obius
  coordinates $\theta : J(P) \to \mathbb{R}$ in the integrable regime via
  `IncidenceAlgebra.moebius_inversion_bot_iff`, together with the edge formula
  $g(I, a) = \sum_{K \subseteq I \cup \{a\},\ a \in K} \theta(K)$.
- `Papers.«arxiv-2604.26472».boolProd_curvature_decomposition_witness`,
  `Papers.«arxiv-2604.26472».boolProd_flat_mobius_witness`: non-degenerate intended-domain
  witnesses on `Bool × Bool` for both nonzero curvature decomposition and flat M\"obius
  parameterization.

## Source correspondence

- `nipsreal.tex`:
  - Section `\label{sec:curvature}`:
    - Definition (Diamond curvature), `\label{eq:diamond-curvature}`: `diamondCurvature`,
      `diamondCurvature_eq_pathValuation_sub`, `diamondCurvature_eq_lift_boundaryChain`.
    - Theorem `\label{thm:path-independence-main}` (`\label{eq:path-independence-condition}`,
      `\label{eq:zero-curvature-condition}`, `\label{eq:endpoint-potential-gradient}`,
      `\label{eq:path-independence-telescoping}`): `path_independence_tfae`,
      `pathValuation_eq_sub_of_potential`, `potentialOfZeroCurvature`,
      `pathValuation_eq_potential_sub_of_zero_curvature`.
    - Definition (Reference-path scores), `\label{eq:reference-path-score}`: `referenceScore`.
    - Theorem `\label{thm:reference-decomposition-main}`, `\label{eq:reference-path-decomposition}`:
      `reference_decomposition`, `exists_reference_decomposition`.
    - Corollary `\label{cor:mobius-main}` (`\label{eq:mobius-forward}`,
      `\label{eq:mobius-inverse}`, `\label{eq:mobius-edge}`): `mobius_parameterization`,
      `mobius_parameterization_of_zero_curvature`.
  - Appendix `\label{app:struct}`:
    - Proof of `\label{thm:path-independence-main}`: `path_independence_tfae`.
    - Lemma `\label{lem:swap-sum-app}`, `\label{eq:swap-sum-identity}`: `swap_sum_identity`.
    - Proof of `\label{thm:reference-decomposition-main}`: `reference_decomposition`.
    - Proof of `\label{cor:mobius-main}`: `mobius_parameterization`.

-/

@[expose] public section

namespace Papers.arxiv_2604_26472

/-! ### Diamond Curvature -/

section DiamondCurvature

variable {S : Type*} [PartialOrder S] [Fintype S] {τ : LinearExt S}

/-- Curvature $\kappa_g(d) := g(I, v) + g(I \cup \{v\}, u) - g(I, u) - g(I \cup \{u\}, v)$
of an edge field `g` on an elementary diamond $d = (I; u, v)$ with $u <_\tau v$. -/
def diamondCurvature (g : EdgeField S) (d : Diamond τ) : ℝ :=
  g ⟨d.base, d.snd, d.snd_mem⟩ +
    g ⟨insertAdmissible d.base d.snd d.snd_mem, d.fst, d.fst_mem_insert⟩ -
    g ⟨d.base, d.fst, d.fst_mem⟩ -
    g ⟨insertAdmissible d.base d.fst d.fst_mem, d.snd, d.snd_mem_insert⟩

/-- Definitional unfolding of `diamondCurvature`. -/
lemma diamondCurvature_def (g : EdgeField S) (d : Diamond τ) :
    diamondCurvature g d =
      g ⟨d.base, d.snd, d.snd_mem⟩ +
        g ⟨insertAdmissible d.base d.snd d.snd_mem, d.fst, d.fst_mem_insert⟩ -
        g ⟨d.base, d.fst, d.fst_mem⟩ -
        g ⟨insertAdmissible d.base d.fst d.fst_mem, d.snd, d.snd_mem_insert⟩ :=
  rfl

/-- Evaluating `FreeAbelianGroup.lift g` on `d.boundaryChain` recovers `diamondCurvature g d`. -/
lemma diamondCurvature_eq_lift_boundaryChain (g : EdgeField S) (d : Diamond τ) :
    diamondCurvature g d = FreeAbelianGroup.lift g d.boundaryChain := by
  rw [diamondCurvature_def, d.lift_boundaryChain g]

/-- Diamond curvature equals the valuation difference between the upper and lower boundary paths
of the diamond. -/
lemma diamondCurvature_eq_pathValuation_sub (g : EdgeField S) (d : Diamond τ) :
    diamondCurvature g d = pathValuation g d.upperPath - pathValuation g d.lowerPath := by
  rw [diamondCurvature_eq_lift_boundaryChain, Diamond.boundaryChain_def, map_sub,
    lift_pathChain_eq_pathValuation, lift_pathChain_eq_pathValuation]

/-- Additivity of `diamondCurvature` in the edge field `g`. -/
lemma diamondCurvature_add (g₁ g₂ : EdgeField S) (d : Diamond τ) :
    diamondCurvature (g₁ + g₂) d = diamondCurvature g₁ d + diamondCurvature g₂ d := by
  simp only [diamondCurvature_def, Pi.add_apply]
  ring

/-- Subtractivity of `diamondCurvature` in the edge field `g`. -/
lemma diamondCurvature_sub (g₁ g₂ : EdgeField S) (d : Diamond τ) :
    diamondCurvature (g₁ - g₂) d = diamondCurvature g₁ d - diamondCurvature g₂ d := by
  simp only [diamondCurvature_def, Pi.sub_apply]
  ring

/-- Scalar homogeneity of `diamondCurvature` in the edge field `g`. -/
lemma diamondCurvature_smul (c : ℝ) (g : EdgeField S) (d : Diamond τ) :
    diamondCurvature (c • g) d = c * diamondCurvature g d := by
  simp only [diamondCurvature_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- Curvature of the zero edge field vanishes identically. -/
@[simp]
lemma diamondCurvature_zero (d : Diamond τ) :
    diamondCurvature (0 : EdgeField S) d = 0 := by
  simp only [diamondCurvature_def, Pi.zero_apply]
  ring

/-- Negating an edge field negates its diamond curvature. -/
@[simp]
lemma diamondCurvature_neg (g : EdgeField S) (d : Diamond τ) :
    diamondCurvature (-g) d = -diamondCurvature g d := by
  simp only [diamondCurvature_def, Pi.neg_apply]
  ring

end DiamondCurvature

/-! ### Swap-Sum Identity -/

section SwapSum

variable {S : Type*} [PartialOrder S] [Fintype S]

/-- A single elementary diamond swap changes path valuation by $\varepsilon \kappa_g(d)$. -/
theorem IsDiamondSwap.pathValuation_sub {τ : LinearExt S} (g : EdgeField S)
    {d : Diamond τ} {ε : ℤ} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (h : IsDiamondSwap τ d ε γ₁ γ₂) :
    pathValuation g γ₂ - pathValuation g γ₁ = (ε : ℝ) * diamondCurvature g d := by
  rw [← lift_pathChain_eq_pathValuation g γ₂, ← lift_pathChain_eq_pathValuation g γ₁,
    ← map_sub, h.pathChain_sub, map_zsmul, zsmul_eq_mul, diamondCurvature_eq_lift_boundaryChain]

/-- Swap-sum identity: along any diamond-swap sequence from $\gamma$ to $\gamma'$, the valuation
difference equals the signed sum of diamond curvatures. -/
theorem swap_sum_identity {τ : LinearExt S} (g : EdgeField S) {I J : LowerSet S}
    {γ γ' : AdmissiblePath I J} (s : DiamondSwapSeq τ γ γ') :
    pathValuation g γ' - pathValuation g γ =
      (s.swaps.map fun p ↦ (p.2 : ℝ) * diamondCurvature g p.1).sum := by
  rw [← lift_pathChain_eq_pathValuation g γ', ← lift_pathChain_eq_pathValuation g γ,
    ← map_sub, s.pathChain_sub, map_list_sum]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun p _ ↦ ?_
  dsimp [Function.comp_def]
  rw [map_zsmul, zsmul_eq_mul, diamondCurvature_eq_lift_boundaryChain]

end SwapSum

/-! ### Path-Independence Criterion and Endpoint Potentials -/

section PathIndependence

private lemma pathValuation_eq_sub_of_potential_aux {S : Type*} [PartialOrder S]
    {g : EdgeField S} {Φ : LowerSet S → ℝ}
    (hΦ : ∀ e : AdmissibleEdge S, g e = Φ e.target - Φ e.base) :
    ∀ (as : List S) {I J : LowerSet S} (γ : AdmissiblePath I J),
      γ.actions = as → pathValuation g γ = Φ J - Φ I
  | [], I, J, γ, hact => by
    have hIJ : I = J := by
      have hend := γ.end_eq
      rw [hact, walkIdeal_nil] at hend
      exact hend
    subst hIJ
    have hγ : γ = AdmissiblePath.nil I := by
      ext1
      simpa [AdmissiblePath.nil_actions] using hact
    rw [hγ, pathValuation_nil, sub_self]
  | a :: as, I, J, γ, hact => by
    have hadm := γ.admissible
    rw [hact, isAdmissibleFrom_cons] at hadm
    rcases hadm with ⟨ha, has⟩
    have hend := γ.end_eq
    rw [hact, walkIdeal_cons, stepIdeal_eq_insertAdmissible I a ha] at hend
    rw [stepIdeal_eq_insertAdmissible I a ha] at has
    let γ' : AdmissiblePath (insertAdmissible I a ha) J := ⟨as, has, hend⟩
    have hγ : γ = AdmissiblePath.cons a ha γ' := by
      ext1
      simpa [AdmissiblePath.cons_actions, γ'] using hact
    rw [hγ, pathValuation_cons]
    have ih := pathValuation_eq_sub_of_potential_aux hΦ as γ' rfl
    have he : g ⟨I, a, ha⟩ = Φ (insertAdmissible I a ha) - Φ I := by
      simpa [AdmissibleEdge.target_def] using hΦ ⟨I, a, ha⟩
    rw [he, ih]
    ring

/-- Telescoping property: whenever an edge field `g` is the discrete gradient of an endpoint
potential `Φ`, the valuation of any admissible path from `I` to `J` equals `Φ J - Φ I`. -/
theorem pathValuation_eq_sub_of_potential {S : Type*} [PartialOrder S]
    {g : EdgeField S} {Φ : LowerSet S → ℝ}
    (hΦ : ∀ e : AdmissibleEdge S, g e = Φ e.target - Φ e.base)
    {I J : LowerSet S} (γ : AdmissiblePath I J) :
    pathValuation g γ = Φ J - Φ I :=
  pathValuation_eq_sub_of_potential_aux hΦ γ.actions γ rfl

variable {S : Type*} [PartialOrder S] [Fintype S]

/-- Candidate endpoint potential defined on each ideal `I` as the valuation of the reference path
from `⊥` to `I`. -/
noncomputable def potentialOfZeroCurvature (τ : LinearExt S) (g : EdgeField S)
    (I : LowerSet S) : ℝ :=
  pathValuation g (referencePath τ ⊥ I bot_le)

/-- Definitional unfolding of `potentialOfZeroCurvature`. -/
lemma potentialOfZeroCurvature_def (τ : LinearExt S) (g : EdgeField S) (I : LowerSet S) :
    potentialOfZeroCurvature τ g I = pathValuation g (referencePath τ ⊥ I bot_le) :=
  rfl

/-- Normalization at the empty ideal: `potentialOfZeroCurvature τ g ⊥ = 0`. -/
@[simp]
lemma potentialOfZeroCurvature_bot (τ : LinearExt S) (g : EdgeField S) :
    potentialOfZeroCurvature τ g ⊥ = 0 := by
  rw [potentialOfZeroCurvature_def, referencePath_self, pathValuation_nil]

/-- Under vanishing diamond curvature, every admissible path from `⊥` to `I` has valuation equal to
`potentialOfZeroCurvature τ g I`. -/
theorem potentialOfZeroCurvature_eq_pathValuation (τ : LinearExt S) (g : EdgeField S)
    (hκ : ∀ d : Diamond τ, diamondCurvature g d = 0) {I : LowerSet S}
    (γ : AdmissiblePath ⊥ I) :
    pathValuation g γ = potentialOfZeroCurvature τ g I := by
  let s := diamondSwapSeqOfPaths τ (referencePath τ ⊥ I bot_le) γ
  have hswap := swap_sum_identity g s
  have hzero : (s.swaps.map fun p ↦ (p.2 : ℝ) * diamondCurvature g p.1).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
    rw [hκ p.1, mul_zero]
  rw [hzero, sub_eq_zero] at hswap
  exact hswap.trans (potentialOfZeroCurvature_def τ g I).symm

/-- Under vanishing diamond curvature, `g` equals the endpoint potential difference of
`potentialOfZeroCurvature τ g` on every admissible edge. -/
theorem eq_sub_potentialOfZeroCurvature (τ : LinearExt S) (g : EdgeField S)
    (hκ : ∀ d : Diamond τ, diamondCurvature g d = 0) (e : AdmissibleEdge S) :
    g e = potentialOfZeroCurvature τ g e.target - potentialOfZeroCurvature τ g e.base := by
  let ρ : AdmissiblePath (⊥ : LowerSet S) e.base := referencePath τ ⊥ e.base bot_le
  have hpath :=
    potentialOfZeroCurvature_eq_pathValuation τ g hκ (ρ.append (AdmissiblePath.single e))
  rw [pathValuation_append, pathValuation_single] at hpath
  have hbase : pathValuation g ρ = potentialOfZeroCurvature τ g e.base := rfl
  linarith

/-- Telescoping corollary under vanishing diamond curvature: every path valuation equals the
difference of `potentialOfZeroCurvature τ g` between its endpoints. -/
theorem pathValuation_eq_potential_sub_of_zero_curvature (τ : LinearExt S) (g : EdgeField S)
    (hκ : ∀ d : Diamond τ, diamondCurvature g d = 0) {I J : LowerSet S}
    (γ : AdmissiblePath I J) :
    pathValuation g γ = potentialOfZeroCurvature τ g J - potentialOfZeroCurvature τ g I :=
  pathValuation_eq_sub_of_potential (eq_sub_potentialOfZeroCurvature τ g hκ) γ

/-- Path-independence criterion: path-independence of valuations, vanishing of all diamond
curvatures, and existence of an endpoint potential whose discrete gradient is `g` are pairwise
equivalent. -/
theorem path_independence_tfae (τ : LinearExt S) (g : EdgeField S) :
    List.TFAE
      [ ∀ (I J : LowerSet S) (γ γ' : AdmissiblePath I J), pathValuation g γ = pathValuation g γ',
        ∀ d : Diamond τ, diamondCurvature g d = 0,
        ∃ Φ : LowerSet S → ℝ, ∀ e : AdmissibleEdge S, g e = Φ e.target - Φ e.base ] := by
  tfae_have 3 → 1 := by
    rintro ⟨Φ, hΦ⟩ I J γ γ'
    rw [pathValuation_eq_sub_of_potential hΦ γ, pathValuation_eq_sub_of_potential hΦ γ']
  tfae_have 1 → 2 := by
    intro h1 d
    rw [diamondCurvature_eq_pathValuation_sub, h1 d.base d.top d.upperPath d.lowerPath, sub_self]
  tfae_have 2 → 3 := fun hκ ↦
    ⟨potentialOfZeroCurvature τ g, eq_sub_potentialOfZeroCurvature τ g hκ⟩
  tfae_finish

end PathIndependence

/-! ### Reference-Path Scores and Exact Decomposition -/

section ReferenceDecomposition

variable {S : Type*} [PartialOrder S] [Fintype S]

/-- Reference-path score $\Phi_g^\rho(I, J) := V_g(\rho_{I,J})$ for $I \le J$. -/
noncomputable def referenceScore (τ : LinearExt S) (g : EdgeField S)
    (I J : LowerSet S) (hIJ : I ≤ J) : ℝ :=
  pathValuation g (referencePath τ I J hIJ)

/-- Definitional unfolding of `referenceScore`. -/
lemma referenceScore_def (τ : LinearExt S) (g : EdgeField S) (I J : LowerSet S) (hIJ : I ≤ J) :
    referenceScore τ g I J hIJ = pathValuation g (referencePath τ I J hIJ) :=
  rfl

/-- Reference-path score on a trivial interval `[I, I]` vanishes. -/
@[simp]
lemma referenceScore_self (τ : LinearExt S) (g : EdgeField S) (I : LowerSet S) :
    referenceScore τ g I I le_rfl = 0 := by
  rw [referenceScore_def, referencePath_self, pathValuation_nil]

/-- Reference-path score across a single admissible edge `e` equals `g e`. -/
@[simp]
lemma referenceScore_single (τ : LinearExt S) (g : EdgeField S) (e : AdmissibleEdge S) :
    referenceScore τ g e.base e.target e.base_lt_target.le = g e := by
  rw [referenceScore_def, referencePath_single, pathValuation_single]

/-- Additivity of `referenceScore` in the edge field `g`. -/
lemma referenceScore_add (τ : LinearExt S) (g₁ g₂ : EdgeField S)
    (I J : LowerSet S) (hIJ : I ≤ J) :
    referenceScore τ (g₁ + g₂) I J hIJ =
      referenceScore τ g₁ I J hIJ + referenceScore τ g₂ I J hIJ := by
  simp only [referenceScore_def, pathValuation_add]

/-- Subtractivity of `referenceScore` in the edge field `g`. -/
lemma referenceScore_sub (τ : LinearExt S) (g₁ g₂ : EdgeField S)
    (I J : LowerSet S) (hIJ : I ≤ J) :
    referenceScore τ (g₁ - g₂) I J hIJ =
      referenceScore τ g₁ I J hIJ - referenceScore τ g₂ I J hIJ := by
  simp only [referenceScore_def, pathValuation_sub]

/-- Scalar homogeneity of `referenceScore` in the edge field `g`. -/
lemma referenceScore_smul (τ : LinearExt S) (c : ℝ) (g : EdgeField S)
    (I J : LowerSet S) (hIJ : I ≤ J) :
    referenceScore τ (c • g) I J hIJ = c * referenceScore τ g I J hIJ := by
  simp only [referenceScore_def, pathValuation_smul]

/-- Exact reference-path decomposition: along any diamond-swap sequence from $\rho_{I,J}$ to
$\gamma$, the path valuation $V_g(\gamma)$ decomposes into the reference-path score
$\Phi_g^\rho(I, J)$ plus the signed sum of diamond curvatures. -/
theorem reference_decomposition {τ : LinearExt S} (g : EdgeField S) {I J : LowerSet S}
    {γ : AdmissiblePath I J} (s : DiamondSwapSeq τ (referencePath τ I J γ.le) γ) :
    pathValuation g γ =
      referenceScore τ g I J γ.le +
        (s.swaps.map fun p ↦ (p.2 : ℝ) * diamondCurvature g p.1).sum := by
  have h := swap_sum_identity g s
  rw [referenceScore_def]
  linarith

/-- Existential form of the exact reference-path decomposition, yielding a signed list of
diamond moves with orientation signs in `{1, -1}`. -/
theorem exists_reference_decomposition (τ : LinearExt S) (g : EdgeField S)
    {I J : LowerSet S} (γ : AdmissiblePath I J) :
    ∃ swaps : List (Diamond τ × ℤ),
      (∀ p ∈ swaps, p.2 = 1 ∨ p.2 = -1) ∧
      pathValuation g γ =
        referenceScore τ g I J γ.le +
          (swaps.map fun p ↦ (p.2 : ℝ) * diamondCurvature g p.1).sum := by
  let s := diamondSwapSeqOfPaths τ (referencePath τ I J γ.le) γ
  exact ⟨s.swaps, s.swaps_mem_sign, reference_decomposition g s⟩

end ReferenceDecomposition

/-! ### Möbius Parameterization of the Integrable Regime -/

section MobiusParameterization

/-- Classical decidable equality on `LowerSet S`, scoped to this paper's namespace. -/
noncomputable scoped instance instDecidableEqLowerSet {S : Type*} [PartialOrder S] :
    DecidableEq (LowerSet S) :=
  Classical.decEq _

/-- Locally finite order structure on `LowerSet S` when `S` is finite, scoped to this paper's
namespace. -/
noncomputable scoped instance instLocallyFiniteOrderLowerSet {S : Type*} [PartialOrder S]
    [Fintype S] : LocallyFiniteOrder (LowerSet S) :=
  @Fintype.toLocallyFiniteOrder (LowerSet S) _ _ (Classical.decRel _) (Classical.decRel _)

/-- Classical decidability of ideal membership `a ∈ K`, scoped to this paper's namespace. -/
noncomputable scoped instance instDecidableMemLowerSet {S : Type*} [PartialOrder S]
    (a : S) (K : LowerSet S) : Decidable (a ∈ K) :=
  Classical.propDecidable _

variable {S : Type*} [PartialOrder S] [Fintype S]

/-- M\"obius inversion coordinates $\theta(I) := \sum_{K \le I} \mu(K, I)\,\Phi(K)$ of a real
function `Φ` on the ideal lattice `LowerSet S`. -/
noncomputable def mobiusCoords (Φ : LowerSet S → ℝ) (I : LowerSet S) : ℝ :=
  ∑ K ∈ Finset.Iic I, (IncidenceAlgebra.mu ℤ K I : ℝ) * Φ K

/-- Definitional unfolding of `mobiusCoords`. -/
lemma mobiusCoords_def (Φ : LowerSet S → ℝ) (I : LowerSet S) :
    mobiusCoords Φ I = ∑ K ∈ Finset.Iic I, (IncidenceAlgebra.mu ℤ K I : ℝ) * Φ K :=
  rfl

/-- Expressing `mobiusCoords` in terms of the real-valued incidence-algebra M\"obius function
`IncidenceAlgebra.mu ℝ`. -/
lemma mobiusCoords_eq_mu_real (Φ : LowerSet S → ℝ) (I : LowerSet S) :
    mobiusCoords Φ I = ∑ K ∈ Finset.Iic I, IncidenceAlgebra.mu ℝ K I * Φ K := by
  rw [mobiusCoords_def]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [IncidenceAlgebra.intCast_mu]

private lemma filter_notMem_Iic_target (e : AdmissibleEdge S) :
    (Finset.Iic e.target).filter (fun K ↦ ¬ e.act ∈ K) = Finset.Iic e.base := by
  ext K
  simp only [Finset.mem_filter, Finset.mem_Iic]
  refine ⟨fun ⟨hKt, hna⟩ x hxK ↦ ?_, fun hKb ↦ ⟨hKb.trans e.base_lt_target.le, ?_⟩⟩
  · have hxt : x ∈ e.target := hKt hxK
    rw [e.mem_target_iff] at hxt
    rcases hxt with rfl | hxb
    · exact (hna hxK).elim
    · exact hxb
  · intro haK
    exact e.mem_admissible.1 (hKb haK)

/-- M\"obius parameterization in the integrable regime: any endpoint potential `Φ` for `g` admits
unique M\"obius coordinates `θ` satisfying forward zeta summation, M\"obius inversion, and the
filtered edge-sum formula over ideals containing the added element. -/
theorem mobius_parameterization (g : EdgeField S) (Φ : LowerSet S → ℝ)
    (hΦ : ∀ e : AdmissibleEdge S, g e = Φ e.target - Φ e.base) :
    ∃ θ : LowerSet S → ℝ,
      (∀ I : LowerSet S, Φ I = ∑ K ∈ Finset.Iic I, θ K) ∧
      (∀ I : LowerSet S, θ I = ∑ K ∈ Finset.Iic I, (IncidenceAlgebra.mu ℤ K I : ℝ) * Φ K) ∧
      (∀ θ' : LowerSet S → ℝ, (∀ I : LowerSet S, Φ I = ∑ K ∈ Finset.Iic I, θ' K) → θ' = θ) ∧
      (∀ e : AdmissibleEdge S, g e = ∑ K ∈ (Finset.Iic e.target).filter (e.act ∈ ·), θ K) := by
  let θ := mobiusCoords Φ
  have hinv :
      ∀ I : LowerSet S, θ I = ∑ K ∈ Finset.Iic I, (IncidenceAlgebra.mu ℤ K I : ℝ) * Φ K :=
    fun _ ↦ rfl
  have hinv_zsmul :
      ∀ I : LowerSet S, θ I = ∑ K ∈ Finset.Iic I, IncidenceAlgebra.mu ℤ K I • Φ K := by
    intro I
    simpa only [zsmul_eq_mul] using hinv I
  have hfwd : ∀ I : LowerSet S, Φ I = ∑ K ∈ Finset.Iic I, θ K :=
    (IncidenceAlgebra.moebius_inversion_bot_iff (α := LowerSet S) (M := ℝ)
      (f := θ) (g := Φ)).mpr hinv_zsmul
  have huniq : ∀ θ' : LowerSet S → ℝ,
      (∀ I : LowerSet S, Φ I = ∑ K ∈ Finset.Iic I, θ' K) → θ' = θ := by
    intro θ' hθ'
    ext I
    have hθ'_inv : θ' I = ∑ K ∈ Finset.Iic I, (IncidenceAlgebra.mu ℤ K I : ℝ) * Φ K := by
      simpa only [zsmul_eq_mul] using
        (IncidenceAlgebra.moebius_inversion_bot_iff (α := LowerSet S) (M := ℝ)
          (f := θ') (g := Φ)).mp hθ' I
    exact hθ'_inv.trans (hinv I).symm
  have hedge : ∀ e : AdmissibleEdge S,
      g e = ∑ K ∈ (Finset.Iic e.target).filter (e.act ∈ ·), θ K := by
    intro e
    rw [hΦ e, hfwd e.target, hfwd e.base]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Iic e.target) (fun K ↦ e.act ∈ K) θ
    rw [filter_notMem_Iic_target e] at hsplit
    linarith
  exact ⟨θ, hfwd, hinv, huniq, hedge⟩

/-- Combined integrable-regime M\"obius parameterization directly from vanishing diamond curvature,
instantiating the potential at `potentialOfZeroCurvature τ g`. -/
theorem mobius_parameterization_of_zero_curvature (τ : LinearExt S) (g : EdgeField S)
    (hκ : ∀ d : Diamond τ, diamondCurvature g d = 0) :
    let Φ := potentialOfZeroCurvature τ g
    (∀ e : AdmissibleEdge S, g e = Φ e.target - Φ e.base) ∧
    ∃ θ : LowerSet S → ℝ,
      (∀ I : LowerSet S, Φ I = ∑ K ∈ Finset.Iic I, θ K) ∧
      (∀ I : LowerSet S, θ I = ∑ K ∈ Finset.Iic I, (IncidenceAlgebra.mu ℤ K I : ℝ) * Φ K) ∧
      (∀ θ' : LowerSet S → ℝ, (∀ I : LowerSet S, Φ I = ∑ K ∈ Finset.Iic I, θ' K) → θ' = θ) ∧
      (∀ e : AdmissibleEdge S, g e = ∑ K ∈ (Finset.Iic e.target).filter (e.act ∈ ·), θ K) := by
  have hΦ := eq_sub_potentialOfZeroCurvature τ g hκ
  exact ⟨hΦ, mobius_parameterization g (potentialOfZeroCurvature τ g) hΦ⟩

/-- Combined integrable-regime M\"obius parameterization from global path independence via
`path_independence_tfae`. -/
theorem mobius_parameterization_of_path_independent (τ : LinearExt S) (g : EdgeField S)
    (hpi : ∀ (I J : LowerSet S) (γ γ' : AdmissiblePath I J),
      pathValuation g γ = pathValuation g γ') :
    ∃ (Φ θ : LowerSet S → ℝ),
      (∀ e : AdmissibleEdge S, g e = Φ e.target - Φ e.base) ∧
      (∀ I : LowerSet S, Φ I = ∑ K ∈ Finset.Iic I, θ K) ∧
      (∀ I : LowerSet S, θ I = ∑ K ∈ Finset.Iic I, (IncidenceAlgebra.mu ℤ K I : ℝ) * Φ K) ∧
      (∀ θ' : LowerSet S → ℝ, (∀ I : LowerSet S, Φ I = ∑ K ∈ Finset.Iic I, θ' K) → θ' = θ) ∧
      (∀ e : AdmissibleEdge S, g e = ∑ K ∈ (Finset.Iic e.target).filter (e.act ∈ ·), θ K) := by
  obtain ⟨Φ, hΦ⟩ := ((path_independence_tfae τ g).out 1 3).mp hpi
  obtain ⟨θ, hfwd, hinv, huniq, hedge⟩ := mobius_parameterization g Φ hΦ
  exact ⟨Φ, θ, hΦ, hfwd, hinv, huniq, hedge⟩

end MobiusParameterization

/-! ### Concrete Non-Degenerate Witnesses on `Bool × Bool` -/

section Witnesses

/-- Concrete edge field on `Bool × Bool` assigning `1` whenever `(false, true)` is inserted before
`(true, false)` is present, and `0` otherwise. -/
noncomputable def boolProdCurvatureField : EdgeField (Bool × Bool) :=
  fun e ↦ if e.act = (false, true) ∧ (true, false) ∉ e.base then 1 else 0

private lemma pathValuation_of_actions_nil {S : Type*} [PartialOrder S]
    (g : EdgeField S) {I J : LowerSet S} (γ : AdmissiblePath I J) (hact : γ.actions = []) :
    pathValuation g γ = 0 := by
  have hIJ : I = J := by
    have hend := γ.end_eq
    rw [hact, walkIdeal_nil] at hend
    exact hend
  subst hIJ
  have hγ : γ = AdmissiblePath.nil I := by
    ext1
    simpa [AdmissiblePath.nil_actions] using hact
  rw [hγ, pathValuation_nil]

private lemma pathValuation_of_actions_cons {S : Type*} [PartialOrder S]
    (g : EdgeField S) {I J : LowerSet S} (γ : AdmissiblePath I J)
    {a : S} {as : List S} (hact : γ.actions = a :: as) :
    ∃ (ha : a ∈ admissibleAdditions I)
      (γ' : AdmissiblePath (insertAdmissible I a ha) J),
      γ'.actions = as ∧ pathValuation g γ = g ⟨I, a, ha⟩ + pathValuation g γ' := by
  have hadm := γ.admissible
  rw [hact, isAdmissibleFrom_cons] at hadm
  rcases hadm with ⟨ha, has⟩
  have hend := γ.end_eq
  rw [hact, walkIdeal_cons, stepIdeal_eq_insertAdmissible I a ha] at hend
  rw [stepIdeal_eq_insertAdmissible I a ha] at has
  let γ' : AdmissiblePath (insertAdmissible I a ha) J := ⟨as, has, hend⟩
  have hγ : γ = AdmissiblePath.cons a ha γ' := by
    ext1
    simpa [AdmissiblePath.cons_actions, γ'] using hact
  refine ⟨ha, γ', rfl, ?_⟩
  rw [hγ, pathValuation_cons]

private lemma boolProd_top_adm :
    ((true, true) : Bool × Bool) ∈ admissibleAdditions boolProdDiamond.top := by
  have hfst : boolProdDiamond.fst = (true, false) := rfl
  have hsnd : boolProdDiamond.snd = (false, true) := rfl
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Diamond.mem_top_iff, hfst, hsnd, boolProdDiamond_base_eq]
    intro h
    rcases h with h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · change ((true, true) : Bool × Bool) ≤ (false, false) at h
      exact absurd h (by decide)
  · change x ∈ boolProdDiamond.top
    rw [Diamond.mem_top_iff, hfst, hsnd, boolProdDiamond_base_eq]
    rcases x with ⟨_ | _, _ | _⟩
    · right; right; exact (by decide : ((false, false) : Bool × Bool) ≤ (false, false))
    · left; rfl
    · right; left; rfl
    · simp at hx

private lemma boolProd_referencePath_bot_top :
    referencePath boolProdLinearExt (⊥ : LowerSet (Bool × Bool)) ⊤ bot_le = boolProdPath₁ := by
  ext1
  rw [boolProdPath₁_actions, referencePath_actions]
  let l : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]
  have hnd₁ : (referenceActions boolProdLinearExt (⊥ : LowerSet (Bool × Bool)) ⊤).Nodup :=
    referenceActions_nodup boolProdLinearExt ⊥ ⊤
  have hnd₂ : l.Nodup := by decide
  have hperm :
      List.Perm (referenceActions boolProdLinearExt (⊥ : LowerSet (Bool × Bool)) ⊤) l := by
    refine (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun x ↦ ?_
    rw [mem_referenceActions_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨trivial, LowerSet.notMem_bot⟩⟩
    rcases x with ⟨_ | _, _ | _⟩ <;> simp [l]
  have hpw₁ : (referenceActions boolProdLinearExt (⊥ : LowerSet (Bool × Bool)) ⊤).Pairwise
      boolProdLinearExt.le :=
    referenceActions_pairwise_le boolProdLinearExt ⊥ ⊤
  have hpw₂ : l.Pairwise boolProdLinearExt.le := by decide
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ antisymm h₁ h₂) hpw₁ hpw₂

private lemma boolProdCurvatureField_boolProdPath₁ :
    pathValuation boolProdCurvatureField boolProdPath₁ = 0 := by
  classical
  have h0 : boolProdPath₁.actions = [(false, false), (true, false), (false, true), (true, true)] :=
    boolProdPath₁_actions
  obtain ⟨ha0, γ1, h1, hv0⟩ := pathValuation_of_actions_cons boolProdCurvatureField boolProdPath₁ h0
  obtain ⟨ha1, γ2, h2, hv1⟩ := pathValuation_of_actions_cons boolProdCurvatureField γ1 h1
  obtain ⟨ha2, γ3, h3, hv2⟩ := pathValuation_of_actions_cons boolProdCurvatureField γ2 h2
  obtain ⟨ha3, γ4, h4, hv3⟩ := pathValuation_of_actions_cons boolProdCurvatureField γ3 h3
  have hv4 := pathValuation_of_actions_nil boolProdCurvatureField γ4 h4
  have hg0 : boolProdCurvatureField ⟨⊥, (false, false), ha0⟩ = 0 := by
    simp [boolProdCurvatureField]
  have hg1 : boolProdCurvatureField
      ⟨insertAdmissible ⊥ (false, false) ha0, (true, false), ha1⟩ = 0 := by
    simp [boolProdCurvatureField]
  have hg2 : boolProdCurvatureField
      ⟨insertAdmissible (insertAdmissible ⊥ (false, false) ha0) (true, false) ha1,
        (false, true), ha2⟩ = 0 := by
    have hmem : ((true, false) : Bool × Bool) ∈
        insertAdmissible (insertAdmissible (⊥ : LowerSet (Bool × Bool)) (false, false) ha0)
          (true, false) ha1 :=
      (mem_insertAdmissible_iff _ _ _ _).mpr (Or.inl rfl)
    simp [boolProdCurvatureField, hmem]
  have hg3 : boolProdCurvatureField
      ⟨insertAdmissible
          (insertAdmissible (insertAdmissible ⊥ (false, false) ha0) (true, false) ha1)
          (false, true) ha2,
        (true, true), ha3⟩ = 0 := by
    simp [boolProdCurvatureField]
  rw [hv0, hv1, hv2, hv3, hv4, hg0, hg1, hg2, hg3]
  norm_num

/-- Concrete nonzero-curvature and exact reference-path decomposition witness on `Bool × Bool`,
showing `diamondCurvature boolProdCurvatureField boolProdDiamond = 1 ≠ 0` and verifying
`reference_decomposition` on `boolProdPath₂`. -/
theorem boolProd_curvature_decomposition_witness :
    diamondCurvature boolProdCurvatureField boolProdDiamond = 1 ∧
    diamondCurvature boolProdCurvatureField boolProdDiamond ≠ 0 ∧
    referencePath boolProdLinearExt (⊥ : LowerSet (Bool × Bool)) ⊤ bot_le = boolProdPath₁ ∧
    referenceScore boolProdLinearExt boolProdCurvatureField ⊥ ⊤ bot_le = 0 ∧
    ∃ s : DiamondSwapSeq boolProdLinearExt
        (referencePath boolProdLinearExt (⊥ : LowerSet (Bool × Bool)) ⊤ bot_le) boolProdPath₂,
      s.swaps = [(boolProdDiamond, 1)] ∧
      pathValuation boolProdCurvatureField boolProdPath₂ =
        referenceScore boolProdLinearExt boolProdCurvatureField ⊥ ⊤ bot_le +
          (s.swaps.map fun p ↦ (p.2 : ℝ) * diamondCurvature boolProdCurvatureField p.1).sum ∧
      pathValuation boolProdCurvatureField boolProdPath₂ = 1 := by
  classical
  have hfst : boolProdDiamond.fst = (true, false) := rfl
  have hsnd : boolProdDiamond.snd = (false, true) := rfl
  have hκ : diamondCurvature boolProdCurvatureField boolProdDiamond = 1 := by
    rw [diamondCurvature_def]
    have hnotmem : ((true, false) : Bool × Bool) ∉ boolProdDiamond.base := by
      rw [boolProdDiamond_base_eq]
      intro h
      change ((true, false) : Bool × Bool) ≤ (false, false) at h
      exact absurd h (by decide)
    have hmem : ((true, false) : Bool × Bool) ∈
        insertAdmissible boolProdDiamond.base boolProdDiamond.fst boolProdDiamond.fst_mem := by
      rw [mem_insertAdmissible_iff, hfst]
      exact Or.inl rfl
    have he1 : boolProdCurvatureField ⟨boolProdDiamond.base, boolProdDiamond.snd,
        boolProdDiamond.snd_mem⟩ = 1 := by
      simp [boolProdCurvatureField, hsnd, hnotmem]
    have he2 : boolProdCurvatureField ⟨insertAdmissible boolProdDiamond.base boolProdDiamond.snd
        boolProdDiamond.snd_mem, boolProdDiamond.fst, boolProdDiamond.fst_mem_insert⟩ = 0 := by
      simp [boolProdCurvatureField, hfst]
    have he3 : boolProdCurvatureField ⟨boolProdDiamond.base, boolProdDiamond.fst,
        boolProdDiamond.fst_mem⟩ = 0 := by
      simp [boolProdCurvatureField, hfst]
    have he4 : boolProdCurvatureField ⟨insertAdmissible boolProdDiamond.base boolProdDiamond.fst
        boolProdDiamond.fst_mem, boolProdDiamond.snd, boolProdDiamond.snd_mem_insert⟩ = 0 := by
      simp [boolProdCurvatureField, hsnd, hmem]
    rw [he1, he2, he3, he4]
    norm_num
  have hκ_ne : diamondCurvature boolProdCurvatureField boolProdDiamond ≠ 0 := by
    rw [hκ]; norm_num
  have href := boolProd_referencePath_bot_top
  have hval₁ : pathValuation boolProdCurvatureField boolProdPath₁ = 0 :=
    boolProdCurvatureField_boolProdPath₁
  have hswap₁₂ : IsDiamondSwap boolProdLinearExt boolProdDiamond 1 boolProdPath₁ boolProdPath₂ :=
    boolProd_isDiamondSwap.2.1
  have hval₂ : pathValuation boolProdCurvatureField boolProdPath₂ = 1 := by
    have hsub := hswap₁₂.pathValuation_sub boolProdCurvatureField
    rw [hval₁, hκ] at hsub
    norm_num at hsub
    linarith
  have hscore : referenceScore boolProdLinearExt boolProdCurvatureField ⊥ ⊤ bot_le = 0 := by
    rw [referenceScore_def, href, hval₁]
  have hswap : IsDiamondSwap boolProdLinearExt boolProdDiamond 1
      (referencePath boolProdLinearExt (⊥ : LowerSet (Bool × Bool)) ⊤ bot_le) boolProdPath₂ := by
    rw [href]
    exact hswap₁₂
  let s : DiamondSwapSeq boolProdLinearExt
      (referencePath boolProdLinearExt (⊥ : LowerSet (Bool × Bool)) ⊤ bot_le) boolProdPath₂ :=
    DiamondSwapSeq.single boolProdDiamond 1 hswap
  refine ⟨hκ, hκ_ne, href, hscore, s, rfl, reference_decomposition boolProdCurvatureField s, hval₂⟩

/-- Explicit non-additive M\"obius coordinate function on `LowerSet (Bool × Bool)`, assigning `2` to
the principal ideal `Iic (true, false)` and `5` to the top ideal `⊤`. -/
noncomputable def boolProdFlatTheta (K : LowerSet (Bool × Bool)) : ℝ :=
  (if K = LowerSet.Iic (true, false) then 2 else 0) + (if K = ⊤ then 5 else 0)

/-- Non-constant endpoint potential on `LowerSet (Bool × Bool)` generated by summing
`boolProdFlatTheta` over lower ideals. -/
noncomputable def boolProdFlatPotential (I : LowerSet (Bool × Bool)) : ℝ :=
  ∑ K ∈ Finset.Iic I, boolProdFlatTheta K

/-- Flat (zero-curvature) edge field on `Bool × Bool` induced by `boolProdFlatPotential`. -/
noncomputable def boolProdFlatField : EdgeField (Bool × Bool) :=
  fun e ↦ boolProdFlatPotential e.target - boolProdFlatPotential e.base

private lemma boolProd_Iic_tf_ne_top :
    LowerSet.Iic ((true, false) : Bool × Bool) ≠ ⊤ := by
  intro h
  have hmem : ((true, true) : Bool × Bool) ∈ LowerSet.Iic ((true, false) : Bool × Bool) := by
    rw [h]; trivial
  have : ((true, true) : Bool × Bool) ≤ (true, false) := hmem
  revert this; decide

private lemma boolProd_Iic_tf_ne_bot :
    LowerSet.Iic ((true, false) : Bool × Bool) ≠ ⊥ := by
  intro h
  have hmem : ((true, false) : Bool × Bool) ∈ (⊥ : LowerSet (Bool × Bool)) := by
    rw [← h]
    exact (le_rfl : ((true, false) : Bool × Bool) ≤ (true, false))
  exact LowerSet.notMem_bot hmem

private lemma boolProd_bot_ne_top :
    (⊥ : LowerSet (Bool × Bool)) ≠ ⊤ := by
  intro h
  have hmem : ((false, false) : Bool × Bool) ∈ (⊥ : LowerSet (Bool × Bool)) := by
    rw [h]; trivial
  exact LowerSet.notMem_bot hmem

/-- Concrete flat-regime and M\"obius parameterization witness on `Bool × Bool`:
`boolProdFlatField` has non-constant potential (`0` at `⊥`, `7` at `⊤`), zero curvature on all
diamonds, path-independent valuation `7` on both `boolProdPath₁` and `boolProdPath₂`, and
`mobius_parameterization` recovers `boolProdFlatTheta` and the filtered edge-sum formula. -/
theorem boolProd_flat_mobius_witness :
    boolProdFlatPotential ⊥ = 0 ∧
    boolProdFlatPotential ⊤ = 7 ∧
    (∀ d : Diamond boolProdLinearExt, diamondCurvature boolProdFlatField d = 0) ∧
    pathValuation boolProdFlatField boolProdPath₁ = 7 ∧
    pathValuation boolProdFlatField boolProdPath₂ = 7 ∧
    (∀ I : LowerSet (Bool × Bool),
      ∑ K ∈ Finset.Iic I,
        (IncidenceAlgebra.mu ℤ K I : ℝ) * boolProdFlatPotential K = boolProdFlatTheta I) ∧
    ∃ e : AdmissibleEdge (Bool × Bool),
      e.base = boolProdDiamond.top ∧ e.act = (true, true) ∧
      boolProdFlatField e = 5 ∧
      boolProdFlatField e =
        ∑ K ∈ (Finset.Iic e.target).filter (e.act ∈ ·), boolProdFlatTheta K := by
  classical
  have hΦ : ∀ e : AdmissibleEdge (Bool × Bool),
      boolProdFlatField e = boolProdFlatPotential e.target - boolProdFlatPotential e.base :=
    fun _ ↦ rfl
  have hbot : boolProdFlatPotential ⊥ = 0 := by
    rw [boolProdFlatPotential, Finset.Iic_bot, Finset.sum_singleton, boolProdFlatTheta]
    have hne1 : (⊥ : LowerSet (Bool × Bool)) ≠ LowerSet.Iic (true, false) :=
      boolProd_Iic_tf_ne_bot.symm
    have hne2 : (⊥ : LowerSet (Bool × Bool)) ≠ ⊤ := boolProd_bot_ne_top
    simp [hne1, hne2]
  have htop : boolProdFlatPotential ⊤ = 7 := by
    rw [boolProdFlatPotential, Finset.Iic_top]
    simp only [boolProdFlatTheta, Finset.sum_add_distrib]
    have hsum1 :
        ∑ K ∈ (Finset.univ : Finset (LowerSet (Bool × Bool))),
          (if K = LowerSet.Iic (true, false) then (2 : ℝ) else 0) = 2 := by
      simp
    have hsum2 :
        ∑ K ∈ (Finset.univ : Finset (LowerSet (Bool × Bool))),
          (if K = (⊤ : LowerSet (Bool × Bool)) then (5 : ℝ) else 0) = 5 := by
      simp
    rw [hsum1, hsum2]
    norm_num
  have h3 : ∃ Φ : LowerSet (Bool × Bool) → ℝ,
      ∀ e : AdmissibleEdge (Bool × Bool), boolProdFlatField e = Φ e.target - Φ e.base :=
    ⟨boolProdFlatPotential, hΦ⟩
  have hκ : ∀ d : Diamond boolProdLinearExt, diamondCurvature boolProdFlatField d = 0 :=
    ((path_independence_tfae boolProdLinearExt boolProdFlatField).out 3 2).mp h3
  have hval₁ : pathValuation boolProdFlatField boolProdPath₁ = 7 := by
    rw [pathValuation_eq_sub_of_potential hΦ boolProdPath₁, htop, hbot, sub_zero]
  have hval₂ : pathValuation boolProdFlatField boolProdPath₂ = 7 := by
    rw [pathValuation_eq_sub_of_potential hΦ boolProdPath₂, htop, hbot, sub_zero]
  obtain ⟨θ, _, hinv, huniq, hedge⟩ :=
    mobius_parameterization boolProdFlatField boolProdFlatPotential hΦ
  have hθ : θ = boolProdFlatTheta := (huniq boolProdFlatTheta (fun _ ↦ rfl)).symm
  subst hθ
  let e₀ : AdmissibleEdge (Bool × Bool) := ⟨boolProdDiamond.top, (true, true), boolProd_top_adm⟩
  have he₀_target : e₀.target = ⊤ := by
    have hfst : boolProdDiamond.fst = (true, false) := rfl
    have hsnd : boolProdDiamond.snd = (false, true) := rfl
    ext ⟨a, b⟩
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    change (a, b) ∈ e₀.target
    rw [e₀.mem_target_iff, Diamond.mem_top_iff, hfst, hsnd, boolProdDiamond_base_eq]
    rcases a with _ | _ <;> rcases b with _ | _
    · right; right; right; exact (by decide : ((false, false) : Bool × Bool) ≤ (false, false))
    · right; left; rfl
    · right; right; left; rfl
    · left; rfl
  have he₀_val : boolProdFlatField e₀ = 5 := by
    have hedge0 := hedge e₀
    have hmem : ∀ K : LowerSet (Bool × Bool), ((true, true) ∈ K ↔ K = ⊤) := by
      intro K
      refine ⟨fun hK ↦ le_antisymm le_top fun x _ ↦ ?_, fun hK ↦ by rw [hK]; trivial⟩
      exact K.lower (by rcases x with ⟨_ | _, _ | _⟩ <;> decide) hK
    rw [he₀_target] at hedge0
    have hfilt :
        (Finset.Iic (⊤ : LowerSet (Bool × Bool))).filter ((true, true) ∈ ·) = {⊤} := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
      exact ⟨fun ⟨_, hmemK⟩ ↦ (hmem K).mp hmemK, fun hK ↦ ⟨le_top, by rw [hK]; trivial⟩⟩
    rw [hfilt, Finset.sum_singleton] at hedge0
    rw [hedge0, boolProdFlatTheta]
    simp [boolProd_Iic_tf_ne_top.symm]
  exact ⟨hbot, htop, hκ, hval₁, hval₂, fun I ↦ (hinv I).symm,
    ⟨e₀, rfl, rfl, he₀_val, hedge e₀⟩⟩

end Witnesses

end Papers.arxiv_2604_26472
