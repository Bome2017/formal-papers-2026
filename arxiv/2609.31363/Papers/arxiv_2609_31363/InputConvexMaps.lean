module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahpoorrostam, Ehsan
   Sharifian, Buse Şen, Marco Cuturi, Daniel Kuhn, "Brenier Meets Adversarial Training: Optimal
   Transport Geometry for Robust Learning", arXiv:2609.31363 (v1),
   https://arxiv.org/abs/2609.31363v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2609_31363.DroFoundations
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.Conjugate
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Rockafellar

/-!
# Explicit Adversarial Maps via Input Convex Neural Networks (ICNNs)

Formalization of Section 5 and Appendix F.3 of
*Brenier Meets Adversarial Training: Optimal Transport Geometry for Robust Learning*
(`arXiv:2609.31363v1`, CC BY 4.0), built on `Mathlib`, `TauCeti`, and `DroFoundations` under
standard Lean axioms.

## Main declarations and source correspondence

- `\label{eq:explicit_objective}`: `explicitParamObjective`,
  `adversarialError_eq_adversarialRisk_sub_explicitParamObjective`,
  `explicitParamObjective_le_adversarialRisk`.
- `\label{prop:convex-potential-representation}`: `convex_potential_representation`,
  `eq_gradient_of_forall_mem_subdifferential`.
- `\label{ICNN Architecture}`: `softplus`, `softplus_pos`, `softplus_strictMono`,
  `softplus_monotone`, `softplus_convexOn`, `softplus_contDiff`, `softplus_lipschitzWith`,
  `ICNNParams`, `icnnHidden`, `icnnHiddenReadout`, `icnnQuadPart`, `icnnAffinePart`,
  `icnnPotential`, `icnnMap`, `convexOn_icnnPotential`, `contDiff_icnnPotential`,
  `hasGradientAt_icnnPotential_softplus`, `isCyclicallyMonotoneMap_icnnMap`,
  `mongeGap_icnnMap_softplus_eq_zero`.
- Appendix F.3 readout rank (`main.tex` L2550–2564): `icnnReadoutQuadGrad`,
  `icnnMap_eq_of_deltaL_eq_zero`, `icnnMap_softplus_eq_of_deltaL_eq_zero`,
  `icnnReadoutQuadGrad_mem_span`, `finrank_span_A_L_le`.
- Non-vacuity witness: `inputConvexMaps_nonvacuity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_31363

/-! ### 1. Explicit Parametric DRO Objective and Rockafellar Representation -/

section ExplicitObjective

variable {P Ω E : Type*}

/-- Explicit parametric DRO objective `L(θ; p) = E_μ[droDualObjective (f θ) lam Z (Tω p Z)]`. -/
def explicitParamObjective [NormedAddCommGroup E] [MeasurableSpace E] (f : P → E → ℝ)
    (Tω : Ω → E → E) (μ : Measure E) (lam : ℝ) (θ : P) (p : Ω) : ℝ :=
  ∫ zhat, droDualObjective (f θ) lam zhat (Tω p zhat) ∂μ

/-- Definitional formula for `explicitParamObjective`. -/
theorem explicitParamObjective_def [NormedAddCommGroup E] [MeasurableSpace E] (f : P → E → ℝ)
    (Tω : Ω → E → E) (μ : Measure E) (lam : ℝ) (θ : P) (p : Ω) :
    explicitParamObjective f Tω μ lam θ p =
      ∫ zhat, droDualObjective (f θ) lam zhat (Tω p zhat) ∂μ :=
  rfl

/-- Adversarial error of `Tω p` equals `adversarialRisk (f θ) μ lam` minus
`explicitParamObjective f Tω μ lam θ p`. -/
theorem adversarialError_eq_adversarialRisk_sub_explicitParamObjective [NormedAddCommGroup E]
    [MeasurableSpace E] (f : P → E → ℝ) (Tω : Ω → E → E) (μ : Measure E) (lam : ℝ) (θ : P)
    (p : Ω) :
    adversarialError (f θ) μ lam (Tω p) =
      adversarialRisk (f θ) μ lam - explicitParamObjective f Tω μ lam θ p :=
  rfl

/-- Any finite-second-moment parametric map achieves objective at most `adversarialRisk`. -/
theorem explicitParamObjective_le_adversarialRisk [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : P → E → ℝ} {Tω : Ω → E → E}
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {lam : ℝ} (hlam : 0 < lam)
    {θ : P} {L_z : ℝ≥0} (hf : LipschitzWith L_z (f θ)) {p : Ω} (hT : MemLp (Tω p) 2 μ) :
    explicitParamObjective f Tω μ lam θ p ≤ adversarialRisk (f θ) μ lam := by
  have h := adversarialError_nonneg hf hμ hlam hT
  rw [adversarialError_eq_adversarialRisk_sub_explicitParamObjective] at h
  linarith

end ExplicitObjective

section ConvexPotentialRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isCyclicallyMonotoneMap_iff_pairingCost (T : E → E) :
    IsCyclicallyMonotoneMap T ↔
      TauCeti.IsCyclicallyMonotone (TauCeti.pairingCost (innerₗ E))
        {p : E × E | p.2 = T p.1} := by
  rw [isCyclicallyMonotoneMap_iff_inner, TauCeti.isCyclicallyMonotone_pairingCost_iff]
  have hdiff : ∀ (n : ℕ) (x : Fin n → E) (σ : Equiv.Perm (Fin n)),
      ∑ i : Fin n, innerₗ E (x i) (T (x (σ i))) - ∑ i : Fin n, innerₗ E (x i) (T (x i)) =
        ∑ i : Fin n, ⟪T (x (σ i)) - T (x i), x i⟫ := fun n x σ ↦ by
    simp only [innerₗ_apply_apply, inner_sub_left, Finset.sum_sub_distrib, real_inner_comm]
  refine ⟨fun h n x y hxy σ ↦ ?_, fun h k zhat σ ↦ ?_⟩
  · have hy : y = T ∘ x := funext hxy
    subst hy
    simp only [Function.comp_apply]
    linarith [h n x σ, hdiff n x σ]
  · have hpair := h k zhat (T ∘ zhat) (fun _ ↦ rfl) σ
    simp only [Function.comp_apply] at hpair
    linarith [hdiff k zhat σ]

/-- Theorem 5.1: a map `T : E → E` is globally
cyclically monotone iff it is a pointwise selection of the subdifferential of a proper convex
potential `ψ : E → EReal`. -/
theorem convex_potential_representation (T : E → E) :
    IsCyclicallyMonotoneMap T ↔
      ∃ ψ : E → EReal, (∀ z : E, ψ z ≠ ⊥) ∧
        Convex ℝ {p : E × ℝ | ψ p.1 ≤ (p.2 : EReal)} ∧
        ∀ z : E, T z ∈ TauCeti.subdifferential (innerₗ E) ψ z := by
  rw [isCyclicallyMonotoneMap_iff_pairingCost]
  constructor
  · intro hcm
    obtain ⟨g, hg⟩ := hcm.exists_fenchelConjugate_subset_subdifferential
    refine ⟨TauCeti.fenchelConjugate (innerₗ E).flip g, fun z ↦ ?_,
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ E).flip g,
      fun z ↦ hg (show (z, T z) ∈ {p : E × E | p.2 = T p.1} from rfl)⟩
    exact TauCeti.ne_bot_of_mem_subdifferential (innerₗ E)
      (hg (show (z, T z) ∈ {p : E × E | p.2 = T p.1} from rfl))
  · rintro ⟨ψ, _, _, hmem⟩
    exact (TauCeti.isCyclicallyMonotone_pairingCost_subdifferential (innerₗ E) ψ).mono
      fun p (hp : p.2 = T p.1) ↦ show p.2 ∈ TauCeti.subdifferential (innerₗ E) ψ p.1 from
        hp ▸ hmem p.1

/-- Differentiability consequence of `\label{prop:convex-potential-representation}`: if `T z`
lies in `∂ψ(z)` everywhere and `z ↦ (ψ z).toReal` is differentiable at `zhat`, then
`T zhat = ∇ (fun z' ↦ (ψ z').toReal) zhat`. -/
theorem eq_gradient_of_forall_mem_subdifferential [CompleteSpace E] {T : E → E} {ψ : E → EReal}
    (hsub : ∀ z : E, T z ∈ TauCeti.subdifferential (innerₗ E) ψ z) {zhat : E}
    (hd : DifferentiableAt ℝ (fun z' ↦ (ψ z').toReal) zhat) :
    T zhat = gradient (fun z' ↦ (ψ z').toReal) zhat :=
  (TauCeti.gradient_toReal_eq_of_mem_subdifferential (hsub zhat)
    (.of_forall fun z' ↦ TauCeti.ne_top_of_mem_subdifferential (innerₗ E) (hsub z')) hd).symm

end ConvexPotentialRepresentation

/-! ### 2. Softplus Activation Function -/

section Softplus

/-- Softplus activation `σ(x) = log (1 + exp x)`. -/
def softplus (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

/-- Definitional formula for `softplus`. -/
theorem softplus_def (x : ℝ) : softplus x = Real.log (1 + Real.exp x) := rfl

/-- Positivity of `softplus`. -/
theorem softplus_pos (x : ℝ) : 0 < softplus x := Real.log_pos (by linarith [Real.exp_pos x])

/-- The derivative of `softplus` at `x` is `Real.sigmoid x`. -/
theorem softplus_hasDerivAt (x : ℝ) : HasDerivAt softplus (Real.sigmoid x) x :=
  Real.hasDerivAt_log_one_add_exp x

/-- Global derivative identity `deriv softplus = Real.sigmoid`. -/
theorem softplus_deriv : deriv softplus = Real.sigmoid := Real.deriv_log_one_add_exp

/-- Strict monotonicity of `softplus`. -/
theorem softplus_strictMono : StrictMono softplus := fun _ _ h ↦
  Real.log_lt_log (by positivity) (by gcongr)

/-- Monotonicity of `softplus`. -/
theorem softplus_monotone : Monotone softplus := softplus_strictMono.monotone

/-- Convexity of `softplus` on `ℝ`. -/
theorem softplus_convexOn : ConvexOn ℝ Set.univ softplus :=
  (softplus_deriv ▸ Real.sigmoid_monotone).convexOn_univ_of_deriv fun x ↦
    (softplus_hasDerivAt x).differentiableAt

/-- Infinite differentiability (`C^∞`) of `softplus`. -/
theorem softplus_contDiff : ContDiff ℝ (⊤ : ℕ∞) softplus :=
  (contDiff_const.add Real.contDiff_exp).log fun x ↦ ne_of_gt (by positivity)

/-- `softplus` is globally `1`-Lipschitz. -/
theorem softplus_lipschitzWith : LipschitzWith 1 softplus := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (softplus_hasDerivAt x).differentiableAt) ?_
  intro x
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs, softplus_deriv,
    abs_of_nonneg (Real.sigmoid_nonneg x)]
  exact Real.sigmoid_le_one x

end Softplus

/-! ### 3. Input Convex Neural Network (ICNN) Architecture -/

section IcnnArchitecture

/-- Parameters `ω` of an `(ICNN)` architecture with `L + 1` hidden
layers of widths `q : Fin (L + 1) → ℕ`, input dimension `m`, and readout rank `r_out`. -/
structure ICNNParams (m L : ℕ) (q : Fin (L + 1) → ℕ) (r_out : ℕ) where
  /-- Input passthrough matrices `W^z_ℓ` for hidden layers `ℓ : Fin (L + 1)`. -/
  W_z : (ℓ : Fin (L + 1)) → Matrix (Fin (q ℓ)) (Fin m) ℝ
  /-- Log-positive hidden-to-hidden matrices `W^y_ℓ` (`ℓ : Fin L`). -/
  W_y : (ℓ : Fin L) → Matrix (Fin (q ℓ.succ)) (Fin (q ℓ.castSucc)) ℝ
  /-- Log-positive hidden readout weights `w^y_L`. -/
  w_L_y : Fin (q (Fin.last L)) → ℝ
  /-- Readout linear passthrough vector `w^z_L`. -/
  w_L_z : EuclideanSpace ℝ (Fin m)
  /-- Diagonal readout quadratic coefficients `δ_L`. -/
  deltaL : EuclideanSpace ℝ (Fin m)
  /-- Low-rank readout quadratic factors `A_L` (rows `a_1, ..., a_{r_out}`). -/
  A_L : Fin r_out → EuclideanSpace ℝ (Fin m)
  /-- Hidden-layer bias vectors `b_ℓ` for `ℓ : Fin (L + 1)`. -/
  b : (ℓ : Fin (L + 1)) → Fin (q ℓ) → ℝ
  /-- Scalar readout bias `b_L`. -/
  b_L : ℝ

section Layers

variable {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}

/-- Structural layer recursion helper for `icnnHidden`. -/
def icnnHiddenAux (params : ICNNParams m L q r_out) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : (k : ℕ) → (hk : k < L + 1) → (Fin (q ⟨k, hk⟩) → ℝ)
  | 0, hk => fun i ↦ σ ((∑ j : Fin m, params.W_z ⟨0, hk⟩ i j * z j) + params.b ⟨0, hk⟩ i)
  | k + 1, hk =>
      let prev := icnnHiddenAux params σ z k (Nat.lt_of_succ_lt hk)
      fun i ↦ σ ((∑ j : Fin (q ⟨k, Nat.lt_of_succ_lt hk⟩),
          Real.exp (params.W_y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i j) * prev j) +
        (∑ j : Fin m, params.W_z ⟨k + 1, hk⟩ i j * z j) + params.b ⟨k + 1, hk⟩ i)

/-- Hidden-layer activation vector `y_{ℓ+1}` at hidden layer `ℓ : Fin (L + 1)`. -/
def icnnHidden (params : ICNNParams m L q r_out) (σ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin m))
    (ℓ : Fin (L + 1)) : Fin (q ℓ) → ℝ :=
  icnnHiddenAux params σ z ℓ.1 ℓ.2

/-- Layer-0 recursion equation for `icnnHidden`. -/
theorem icnnHidden_zero (params : ICNNParams m L q r_out) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin (q 0)) :
    icnnHidden params σ z 0 i =
      σ ((∑ j : Fin m, params.W_z 0 i j * z j) + params.b 0 i) :=
  rfl

/-- Inductive recursion equation for `icnnHidden` at `ℓ.succ`. -/
theorem icnnHidden_succ (params : ICNNParams m L q r_out) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (ℓ : Fin L) (i : Fin (q ℓ.succ)) :
    icnnHidden params σ z ℓ.succ i =
      σ ((∑ j : Fin (q ℓ.castSucc),
          Real.exp (params.W_y ℓ i j) * icnnHidden params σ z ℓ.castSucc j) +
        (∑ j : Fin m, params.W_z ℓ.succ i j * z j) + params.b ℓ.succ i) :=
  rfl

/-- Hidden-layer readout term `ϕ_ω(z) = exp(w^y_L)^T y_L(z)`. -/
def icnnHiddenReadout (params : ICNNParams m L q r_out) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ j : Fin (q (Fin.last L)),
    Real.exp (params.w_L_y j) * icnnHidden params σ z (Fin.last L) j

/-- Readout quadratic form `(1/2) z^T (diag(δ_L^2) + A_L^T A_L) z`. -/
def icnnQuadPart (params : ICNNParams m L q r_out) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ j : Fin m, (params.deltaL j * z j) ^ 2) + ∑ k : Fin r_out, ⟪params.A_L k, z⟫ ^ 2)

/-- Readout affine skip term `⟪w^z_L, z⟫ + b_L`. -/
def icnnAffinePart (params : ICNNParams m L q r_out) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪params.w_L_z, z⟫ + params.b_L

/-- Full scalar ICNN potential `ψ_ω(z)`. -/
def icnnPotential (params : ICNNParams m L q r_out) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  icnnHiddenReadout params σ z + icnnQuadPart params z + icnnAffinePart params z

/-- Definitional formula for `icnnPotential`. -/
theorem icnnPotential_def (params : ICNNParams m L q r_out) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    icnnPotential params σ z =
      icnnHiddenReadout params σ z + icnnQuadPart params z + icnnAffinePart params z :=
  rfl

/-- Explicit ICNN transport map `T_ω(z) = ∇_z ψ_ω(z)`. -/
def icnnMap (params : ICNNParams m L q r_out) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  gradient (icnnPotential params σ) z

/-- Definitional formula for `icnnMap`. -/
theorem icnnMap_def (params : ICNNParams m L q r_out) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    icnnMap params σ z = gradient (icnnPotential params σ) z :=
  rfl

end Layers

private lemma convexOn_comp_monotone {E' : Type*} [AddCommMonoid E'] [SMul ℝ E']
    {u : E' → ℝ} {σ : ℝ → ℝ} (hu : ConvexOn ℝ Set.univ u) (hσ : ConvexOn ℝ Set.univ σ)
    (hmono : Monotone σ) : ConvexOn ℝ Set.univ (fun z ↦ σ (u z)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : σ (u (a • x + b • y)) ≤ σ (a * u x + b * u y) :=
    hmono (by simpa only [smul_eq_mul] using hu.2 (mem_univ x) (mem_univ y) ha hb hab)
  exact h1.trans (by simpa only [smul_eq_mul] using hσ.2 (mem_univ _) (mem_univ _) ha hb hab)

private lemma convexOn_finset_sum {E' : Type*} [AddCommMonoid E'] [SMul ℝ E'] {ι : Type*}
    (s : Finset ι) {f : ι → E' → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
      have hsum : (fun z ↦ ∑ i ∈ insert a s, f i z) =
          (f a) + (fun z ↦ ∑ i ∈ s, f i z) := by
        ext z; simp [Finset.sum_insert ha]
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convexOn_sq_univ : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := by
  refine Monotone.convexOn_univ_of_deriv (fun x ↦ (hasDerivAt_pow 2 x).differentiableAt) ?_
  have h : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := by ext t; simp
  rw [h]; exact monotone_id.const_mul zero_le_two

private lemma convexOn_affineMap_row {m : ℕ} (c : Fin m → ℝ) (d : ℝ) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin m) ↦ (∑ j : Fin m, c j * z j) + d) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, mul_left_comm,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hd : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
  linarith

private lemma convexOn_icnnHiddenAux {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) {σ : ℝ → ℝ} (hσ : ConvexOn ℝ Set.univ σ)
    (hmono : Monotone σ) :
    ∀ (k : ℕ) (hk : k < L + 1) (i : Fin (q ⟨k, hk⟩)),
      ConvexOn ℝ Set.univ (fun z ↦ icnnHiddenAux params σ z k hk i)
  | 0, hk, i =>
      convexOn_comp_monotone
        (convexOn_affineMap_row (params.W_z ⟨0, hk⟩ i) (params.b ⟨0, hk⟩ i)) hσ hmono
  | k + 1, hk, i => by
      have ih := convexOn_icnnHiddenAux params hσ hmono k (Nat.lt_of_succ_lt hk)
      have hsum_y : ConvexOn ℝ Set.univ (fun z ↦
          ∑ j : Fin (q ⟨k, Nat.lt_of_succ_lt hk⟩),
            Real.exp (params.W_y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i j) *
              icnnHiddenAux params σ z k (Nat.lt_of_succ_lt hk) j) :=
        convexOn_finset_sum Finset.univ fun j _ ↦ (ih j).smul (Real.exp_pos _).le
      have haff := convexOn_affineMap_row (params.W_z ⟨k + 1, hk⟩ i) (params.b ⟨k + 1, hk⟩ i)
      have hpre : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin m) ↦
          (∑ j : Fin (q ⟨k, Nat.lt_of_succ_lt hk⟩),
            Real.exp (params.W_y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i j) *
              icnnHiddenAux params σ z k (Nat.lt_of_succ_lt hk) j) +
          (∑ j : Fin m, params.W_z ⟨k + 1, hk⟩ i j * z j) + params.b ⟨k + 1, hk⟩ i) := by
        convert hsum_y.add haff using 1
        ext z
        simp only [Pi.add_apply, add_assoc]
      exact convexOn_comp_monotone hpre hσ hmono

section ConvexityAndSmoothness

variable {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}

/-- Convexity of each hidden-layer activation `z ↦ icnnHidden params σ z ℓ i`. -/
theorem convexOn_icnnHidden (params : ICNNParams m L q r_out) {σ : ℝ → ℝ}
    (hσ : ConvexOn ℝ Set.univ σ) (hmono : Monotone σ) (ℓ : Fin (L + 1)) (i : Fin (q ℓ)) :
    ConvexOn ℝ Set.univ (fun z ↦ icnnHidden params σ z ℓ i) := by
  simpa [icnnHidden] using convexOn_icnnHiddenAux params hσ hmono ℓ.1 ℓ.2 i

/-- Convexity of `icnnHiddenReadout params σ`. -/
theorem convexOn_icnnHiddenReadout (params : ICNNParams m L q r_out) {σ : ℝ → ℝ}
    (hσ : ConvexOn ℝ Set.univ σ) (hmono : Monotone σ) :
    ConvexOn ℝ Set.univ (icnnHiddenReadout params σ) :=
  convexOn_finset_sum Finset.univ fun j _ ↦
    (convexOn_icnnHidden params hσ hmono (Fin.last L) j).smul (Real.exp_pos _).le

/-- Convexity of `icnnQuadPart params`. -/
theorem convexOn_icnnQuadPart (params : ICNNParams m L q r_out) :
    ConvexOn ℝ Set.univ (icnnQuadPart params) := by
  have hsq_lin : ∀ (L : EuclideanSpace ℝ (Fin m) → ℝ),
      (∀ x y (a b : ℝ), L (a • x + b • y) = a * L x + b * L y) →
      ConvexOn ℝ Set.univ (fun z ↦ (L z) ^ 2) := fun L hL ↦
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      dsimp only
      rw [hL]
      simpa only [smul_eq_mul] using
        convexOn_sq_univ.2 (mem_univ (L x)) (mem_univ (L y)) ha hb hab⟩
  have h1 : ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, (params.deltaL j * z j) ^ 2) :=
    convexOn_finset_sum Finset.univ fun j _ ↦ hsq_lin (fun z ↦ params.deltaL j * z j)
      fun x y a b ↦ by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ k : Fin r_out, ⟪params.A_L k, z⟫ ^ 2) :=
    convexOn_finset_sum Finset.univ fun k _ ↦ hsq_lin (fun z ↦ ⟪params.A_L k, z⟫)
      fun x y a b ↦ by rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hsum := (h1.add h2).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ hsum.2 hx hy ha hb hab⟩

/-- Convexity of the ICNN potential `ψ_ω(z)`. -/
theorem convexOn_icnnPotential (params : ICNNParams m L q r_out) {σ : ℝ → ℝ}
    (hσ : ConvexOn ℝ Set.univ σ) (hmono : Monotone σ) :
    ConvexOn ℝ Set.univ (icnnPotential params σ) := by
  have haff : ConvexOn ℝ Set.univ (icnnAffinePart params) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [icnnAffinePart, smul_eq_mul, inner_add_right, inner_smul_right]
    have hb : a * params.b_L + b * params.b_L = params.b_L := by rw [← add_mul, hab, one_mul]
    linarith
  exact ((convexOn_icnnHiddenReadout params hσ hmono).add (convexOn_icnnQuadPart params)).add haff

/-- Convexity of `icnnPotential params softplus`. -/
theorem convexOn_icnnPotential_softplus (params : ICNNParams m L q r_out) :
    ConvexOn ℝ Set.univ (icnnPotential params softplus) :=
  convexOn_icnnPotential params softplus_convexOn softplus_monotone

end ConvexityAndSmoothness

private lemma contDiff_rowSum {m : ℕ} {n : WithTop ℕ∞} (c : Fin m → ℝ) :
    ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, c j * z j) :=
  ContDiff.sum fun j _ ↦
    contDiff_const.mul (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff

private lemma contDiff_icnnHiddenAux {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) {σ : ℝ → ℝ} {n : WithTop ℕ∞} (hσ : ContDiff ℝ n σ) :
    ∀ (k : ℕ) (hk : k < L + 1) (i : Fin (q ⟨k, hk⟩)),
      ContDiff ℝ n (fun z ↦ icnnHiddenAux params σ z k hk i)
  | 0, hk, i =>
      hσ.comp ((contDiff_rowSum (params.W_z ⟨0, hk⟩ i)).add contDiff_const)
  | k + 1, hk, i => by
      have ih := contDiff_icnnHiddenAux params hσ k (Nat.lt_of_succ_lt hk)
      exact hσ.comp (((ContDiff.sum fun j _ ↦ contDiff_const.mul (ih j)).add
        (contDiff_rowSum (params.W_z ⟨k + 1, hk⟩ i))).add contDiff_const)

/-- Smoothness (`ContDiff ℝ n`) of `icnnHiddenReadout params σ`. -/
theorem contDiff_icnnHiddenReadout {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) {σ : ℝ → ℝ} {n : WithTop ℕ∞} (hσ : ContDiff ℝ n σ) :
    ContDiff ℝ n (icnnHiddenReadout params σ) :=
  ContDiff.sum fun j _ ↦
    contDiff_const.mul (by
      simpa [icnnHidden] using contDiff_icnnHiddenAux params hσ (Fin.last L).1 (Fin.last L).2 j)

/-- Smoothness (`ContDiff ℝ n`) of `icnnQuadPart params`. -/
theorem contDiff_icnnQuadPart {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) {n : WithTop ℕ∞} :
    ContDiff ℝ n (icnnQuadPart params) := by
  have h1 : ContDiff ℝ n
      (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, (params.deltaL j * z j) ^ 2) :=
    ContDiff.sum fun j _ ↦
      (contDiff_const.mul (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff).pow
        2
  have h2 : ContDiff ℝ n
      (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ k : Fin r_out, ⟪params.A_L k, z⟫ ^ 2) :=
    ContDiff.sum fun k _ ↦ ((innerSL ℝ (params.A_L k)).contDiff).pow 2
  exact contDiff_const.mul (h1.add h2)

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of the ICNN potential `ψ_ω(z)` when `σ` is `C^∞`. -/
theorem contDiff_icnnPotential {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) :
    ContDiff ℝ (⊤ : ℕ∞) (icnnPotential params σ) :=
  ((contDiff_icnnHiddenReadout params hσ).add (contDiff_icnnQuadPart params)).add
    ((innerSL ℝ params.w_L_z).contDiff.add contDiff_const)

/-- `icnnMap params softplus z` is the genuine gradient of `icnnPotential params softplus`. -/
theorem hasGradientAt_icnnPotential_softplus {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) (z : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (icnnPotential params softplus) (icnnMap params softplus z) z :=
  ((contDiff_icnnPotential params softplus_contDiff).differentiable (by simp) z).hasGradientAt

/-- The gradient of any everywhere-differentiable convex potential on a real Hilbert space is
globally cyclically monotone. -/
theorem isCyclicallyMonotoneMap_gradient_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} (hu : ConvexOn ℝ Set.univ u)
    (hd : Differentiable ℝ u) :
    IsCyclicallyMonotoneMap (gradient u) := by
  rw [isCyclicallyMonotoneMap_iff_inner]
  intro k zhat σ
  have hperm : ∑ i : Fin k, ⟪gradient u (zhat i), zhat i⟫ =
      ∑ i : Fin k, ⟪gradient u (zhat (σ i)), zhat (σ i)⟫ :=
    (Equiv.sum_comp (σ : Fin k ≃ Fin k) fun j ↦ ⟪gradient u (zhat j), zhat j⟫).symm
  have hrewrite : ∑ i : Fin k, ⟪gradient u (zhat (σ i)) - gradient u (zhat i), zhat i⟫ =
      ∑ i : Fin k, ⟪gradient u (zhat (σ i)), zhat i - zhat (σ i)⟫ := by
    simp only [inner_sub_left, inner_sub_right, Finset.sum_sub_distrib, hperm]
  rw [hrewrite]
  calc ∑ i : Fin k, ⟪gradient u (zhat (σ i)), zhat i - zhat (σ i)⟫
      ≤ ∑ i : Fin k, (u (zhat i) - u (zhat (σ i))) :=
        Finset.sum_le_sum fun i _ ↦ hu.inner_gradient_sub_le (hd (zhat (σ i))) (zhat i)
    _ = 0 := by
        rw [Finset.sum_sub_distrib,
          Equiv.sum_comp (σ : Fin k ≃ Fin k) fun j ↦ u (zhat j), sub_self]

/-- Every ICNN map with convex, monotone, smooth activation `σ` is cyclically monotone. -/
theorem isCyclicallyMonotoneMap_icnnMap {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) {σ : ℝ → ℝ} (hσ_conv : ConvexOn ℝ Set.univ σ)
    (hσ_mono : Monotone σ) (hσ_diff : ContDiff ℝ (⊤ : ℕ∞) σ) :
    IsCyclicallyMonotoneMap (icnnMap params σ) :=
  isCyclicallyMonotoneMap_gradient_of_convexOn
    (convexOn_icnnPotential params hσ_conv hσ_mono)
    ((contDiff_icnnPotential params hσ_diff).differentiable (by simp))

/-- Every `softplus` ICNN map is cyclically monotone. -/
theorem isCyclicallyMonotoneMap_icnnMap_softplus {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) :
    IsCyclicallyMonotoneMap (icnnMap params softplus) :=
  isCyclicallyMonotoneMap_icnnMap params softplus_convexOn softplus_monotone softplus_contDiff

private lemma lipschitzWith_const_mul {E' : Type*} [PseudoMetricSpace E'] {c : ℝ} (hc : 0 ≤ c)
    {K : ℝ≥0} {f : E' → ℝ} (hf : LipschitzWith K f) :
    LipschitzWith (c.toNNReal * K) (fun x ↦ c * f x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc,
      Real.coe_toNNReal c hc, mul_assoc] using mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) hc

private lemma lipschitzWith_rowSum {m : ℕ} (c : Fin m → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, c j * z j) := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    ∑ j : Fin m, c j • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
  refine ⟨‖L‖₊, ?_⟩
  convert L.lipschitzWith using 1
  ext z
  simp [L, smul_eq_mul]

private lemma exists_lipschitzWith_finset_sum {E' : Type*} [PseudoMetricSpace E'] {ι : Type*}
    (s : Finset ι) {f : ι → E' → ℝ} (hf : ∀ i ∈ s, ∃ K : ℝ≥0, LipschitzWith K (f i)) :
    ∃ K : ℝ≥0, LipschitzWith K (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨Ka, hKa⟩ := hf a (Finset.mem_insert_self a s)
      obtain ⟨Ks, hKs⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact ⟨Ka + Ks, by simpa [Finset.sum_insert ha] using hKa.add hKs⟩

private lemma exists_lipschitzWith_icnnHiddenAux_softplus {m L : ℕ} {q : Fin (L + 1) → ℕ}
    {r_out : ℕ} (params : ICNNParams m L q r_out) :
    ∀ (k : ℕ) (hk : k < L + 1) (i : Fin (q ⟨k, hk⟩)),
      ∃ K : ℝ≥0, LipschitzWith K (fun z ↦ icnnHiddenAux params softplus z k hk i)
  | 0, hk, i => by
      obtain ⟨K, hK⟩ := lipschitzWith_rowSum (params.W_z ⟨0, hk⟩ i)
      exact ⟨1 * K, softplus_lipschitzWith.comp (by simpa using hK.add (LipschitzWith.const _))⟩
  | k + 1, hk, i => by
      have ih := exists_lipschitzWith_icnnHiddenAux_softplus params k (Nat.lt_of_succ_lt hk)
      obtain ⟨Ky, hKy⟩ := exists_lipschitzWith_finset_sum Finset.univ fun j _ ↦ by
        obtain ⟨Kj, hKj⟩ := ih j
        let c : ℝ := Real.exp (params.W_y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i j)
        exact ⟨c.toNNReal * Kj, lipschitzWith_const_mul (Real.exp_pos _).le hKj⟩
      obtain ⟨Kz, hKz⟩ := lipschitzWith_rowSum (params.W_z ⟨k + 1, hk⟩ i)
      refine ⟨1 * (Ky + Kz), softplus_lipschitzWith.comp ?_⟩
      simpa [add_assoc] using (hKy.add hKz).add (LipschitzWith.const (params.b ⟨k + 1, hk⟩ i))

/-- The hidden-layer readout `icnnHiddenReadout params softplus` is globally Lipschitz. -/
theorem exists_lipschitzWith_icnnHiddenReadout_softplus {m L : ℕ} {q : Fin (L + 1) → ℕ}
    {r_out : ℕ} (params : ICNNParams m L q r_out) :
    ∃ K : ℝ≥0, LipschitzWith K (icnnHiddenReadout params softplus) :=
  exists_lipschitzWith_finset_sum Finset.univ fun j _ ↦ by
    obtain ⟨Kj, hKj⟩ := exists_lipschitzWith_icnnHiddenAux_softplus params
      (Fin.last L).1 (Fin.last L).2 j
    refine ⟨(Real.exp (params.w_L_y j)).toNNReal * Kj,
      lipschitzWith_const_mul (Real.exp_pos (params.w_L_y j)).le ?_⟩
    simpa [icnnHidden] using hKj

/-- Continuity of `icnnMap params softplus`. -/
theorem continuous_icnnMap_softplus {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) :
    Continuous (icnnMap params softplus) := by
  have hc2 : ContDiff ℝ 2 (icnnPotential params softplus) :=
    (contDiff_icnnPotential params softplus_contDiff).of_le (by simp)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp
    (hc2.continuous_fderiv (by simp))

private lemma hasGradientAt_half_inner_sq {m : ℕ} (v z : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ⟪v, x⟫ ^ 2)
      (⟪v, z⟫ • v) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq := ((innerSL ℝ v).hasFDerivAt (x := z)).pow 2
  refine (hsq.const_smul (1 / 2 : ℝ)).congr_fderiv ?_
  ext w
  simp only [smul_eq_mul, smul_apply, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Exact gradient of the readout quadratic `icnnQuadPart params`. -/
theorem hasGradientAt_icnnQuadPart {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) (z : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (icnnQuadPart params)
      ((∑ j : Fin m, (params.deltaL j ^ 2 * z j) • EuclideanSpace.single j (1 : ℝ)) +
        ∑ k : Fin r_out, ⟪params.A_L k, z⟫ • params.A_L k) z := by
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun j ↦
    params.deltaL j • EuclideanSpace.single j (1 : ℝ)
  have hv : ∀ (j : Fin m) (x : EuclideanSpace ℝ (Fin m)), ⟪v j, x⟫ = params.deltaL j * x j :=
    fun j x ↦ by simp [v, inner_smul_left, EuclideanSpace.inner_single_left]
  have h1j : ∀ j : Fin m, HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * (params.deltaL j * x j) ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        ((params.deltaL j ^ 2 * z j) • EuclideanSpace.single j (1 : ℝ))) z := fun j ↦ by
    have hgrad := (hasGradientAt_half_inner_sq (v j) z).hasFDerivAt
    rw [show (fun x : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * (params.deltaL j * x j) ^ 2) =
        fun x ↦ (1 / 2 : ℝ) * ⟪v j, x⟫ ^ 2 by ext x; rw [hv],
      show (params.deltaL j ^ 2 * z j) • EuclideanSpace.single j (1 : ℝ) = ⟪v j, z⟫ • v j by
        rw [hv]; simp only [v, smul_smul, pow_two]; congr 1; ring]
    exact hgrad
  have h1 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, (1 / 2 : ℝ) * (params.deltaL j * x j) ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (∑ j : Fin m, (params.deltaL j ^ 2 * z j) • EuclideanSpace.single j (1 : ℝ))) z := by
    rw [map_sum]; exact HasFDerivAt.fun_sum fun j _ ↦ h1j j
  have h2 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ k : Fin r_out, (1 / 2 : ℝ) * ⟪params.A_L k, x⟫ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (∑ k : Fin r_out, ⟪params.A_L k, z⟫ • params.A_L k)) z := by
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun k _ ↦ (hasGradientAt_half_inner_sq (params.A_L k) z).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  refine (h1.add h2).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
  simp [icnnQuadPart, mul_add, Finset.mul_sum]

/-- Decomposition of `icnnMap params σ z` for any smooth activation `σ`. -/
theorem icnnMap_eq {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (⊤ : ℕ∞) σ)
    (z : EuclideanSpace ℝ (Fin m)) :
    icnnMap params σ z =
      gradient (icnnHiddenReadout params σ) z +
        ((∑ j : Fin m, (params.deltaL j ^ 2 * z j) • EuclideanSpace.single j (1 : ℝ)) +
          ∑ k : Fin r_out, ⟪params.A_L k, z⟫ • params.A_L k) +
        params.w_L_z := by
  have hd_h : DifferentiableAt ℝ (icnnHiddenReadout params σ) z :=
    ((contDiff_icnnHiddenReadout params hσ).differentiable (by simp)) z
  have hga : HasGradientAt (icnnAffinePart params) params.w_L_z z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((innerSL ℝ params.w_L_z).hasFDerivAt (x := z)).add_const params.b_L).congr_fderiv ?_
    ext w; simp
  have hsum : HasGradientAt (icnnPotential params σ)
      (gradient (icnnHiddenReadout params σ) z +
        ((∑ j : Fin m, (params.deltaL j ^ 2 * z j) • EuclideanSpace.single j (1 : ℝ)) +
          ∑ k : Fin r_out, ⟪params.A_L k, z⟫ • params.A_L k) +
        params.w_L_z) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add]
    have hfd := (hd_h.hasGradientAt.hasFDerivAt.add
      (hasGradientAt_icnnQuadPart params z).hasFDerivAt).add hga.hasFDerivAt
    exact hfd.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  rw [icnnMap_def]
  exact hsum.gradient

/-- `icnnMap params softplus` has at most linear growth, hence belongs to `L²(μ)` whenever
`MemLp id 2 μ` for a finite measure `μ`. -/
theorem memLp_icnnMap_softplus {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) {μ : Measure (EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    MemLp (icnnMap params softplus) 2 μ := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_icnnHiddenReadout_softplus params
  have hhid_bdd : ∀ z : EuclideanSpace ℝ (Fin m),
      ‖gradient (icnnHiddenReadout params softplus) z‖ ≤ K := fun z ↦ by
    change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
      (fderiv ℝ (icnnHiddenReadout params softplus) z)‖ ≤ K
    rw [LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hK
  let C₁ : ℝ := (∑ j : Fin m, params.deltaL j ^ 2) + ∑ k : Fin r_out, ‖params.A_L k‖ ^ 2
  let C₀ : ℝ := (K : ℝ) + ‖params.w_L_z‖
  have hbound : ∀ z : EuclideanSpace ℝ (Fin m), ‖icnnMap params softplus z‖ ≤ C₀ + C₁ * ‖z‖ := by
    intro z
    rw [icnnMap_eq params softplus_contDiff z]
    have hdelta : ‖∑ j : Fin m, (params.deltaL j ^ 2 * z j) • EuclideanSpace.single j (1 : ℝ)‖ ≤
        (∑ j : Fin m, params.deltaL j ^ 2) * ‖z‖ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm)
      rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin m)).1 j, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z j) (sq_nonneg _)
    have hA : ‖∑ k : Fin r_out, ⟪params.A_L k, z⟫ • params.A_L k‖ ≤
        (∑ k : Fin r_out, ‖params.A_L k‖ ^ 2) * ‖z‖ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm)
      rw [norm_smul, Real.norm_eq_abs, sq, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (params.A_L k) z)
        (norm_nonneg (params.A_L k))
    let d := ∑ j : Fin m, (params.deltaL j ^ 2 * z j) • EuclideanSpace.single j (1 : ℝ)
    let a := ∑ k : Fin r_out, ⟪params.A_L k, z⟫ • params.A_L k
    have h1 := norm_add_le (gradient (icnnHiddenReadout params softplus) z + (d + a)) params.w_L_z
    have h2 := norm_add_le (gradient (icnnHiddenReadout params softplus) z) (d + a)
    have h3 := norm_add_le d a
    linarith [h1, h2, h3, hhid_bdd z, hdelta, hA]
  have hg_lp : MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ C₀ + C₁ * ‖z‖) 2 μ :=
    (memLp_const C₀).add (hμ.norm.const_mul C₁)
  refine MemLp.mono' hg_lp (continuous_icnnMap_softplus params).aestronglyMeasurable ?_
  filter_upwards with z
  exact hbound z

/-- Every `softplus` ICNN map has zero Monge gap on any probability measure `μ` with finite
second moment. -/
theorem mongeGap_icnnMap_softplus_eq_zero {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    mongeGap μ (icnnMap params softplus) = 0 :=
  mongeGap_eq_zero_of_isCyclicallyMonotoneOn hμ (memLp_icnnMap_softplus params hμ)
    (.of_forall fun _ ↦ mem_univ _) (isCyclicallyMonotoneMap_icnnMap_softplus params)

end IcnnArchitecture

/-! ### 4. Appendix F.3 Readout Rank Characterization -/

section ReadoutRank

/-- Linear readout quadratic gradient `z ↦ ∑ k, ⟪A_L k, z⟫ • A_L k` (Appendix F.3). -/
def icnnReadoutQuadGrad {m r_out : ℕ} (A_L : Fin r_out → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∑ k : Fin r_out, ⟪A_L k, z⟫ • A_L k

/-- Expansion of `icnnMap params σ z` when `params.deltaL = 0` (`main.tex` L2559–2560). -/
theorem icnnMap_eq_of_deltaL_eq_zero {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (⊤ : ℕ∞) σ)
    (hdelta : params.deltaL = 0) (z : EuclideanSpace ℝ (Fin m)) :
    icnnMap params σ z =
      gradient (icnnHiddenReadout params σ) z + icnnReadoutQuadGrad params.A_L z +
        params.w_L_z := by
  rw [icnnMap_eq params hσ z, hdelta]
  simp [icnnReadoutQuadGrad]

/-- Expansion of `icnnMap params softplus z` when `params.deltaL = 0`. -/
theorem icnnMap_softplus_eq_of_deltaL_eq_zero {m L : ℕ} {q : Fin (L + 1) → ℕ} {r_out : ℕ}
    (params : ICNNParams m L q r_out) (hdelta : params.deltaL = 0)
    (z : EuclideanSpace ℝ (Fin m)) :
    icnnMap params softplus z =
      gradient (icnnHiddenReadout params softplus) z + icnnReadoutQuadGrad params.A_L z +
        params.w_L_z :=
  icnnMap_eq_of_deltaL_eq_zero params softplus_contDiff hdelta z

/-- The readout quadratic gradient always lies in `span {A_L 0, ..., A_L (r_out - 1)}`. -/
theorem icnnReadoutQuadGrad_mem_span {m r_out : ℕ} (A_L : Fin r_out → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) :
    icnnReadoutQuadGrad A_L z ∈ Submodule.span ℝ (Set.range A_L) :=
  Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- The readout span has dimension at most `r_out`. -/
theorem finrank_span_A_L_le {m r_out : ℕ} (A_L : Fin r_out → EuclideanSpace ℝ (Fin m)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range A_L)) ≤ r_out :=
  (finrank_range_le_card (R := ℝ) A_L).trans_eq (Fintype.card_fin r_out)

end ReadoutRank

/-! ### 5. Concrete Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness on `ℝ²` (`L + 1 = 2` hidden layers, `r_out = 1`, `δ_L = 0`):
the `softplus` ICNN potential is convex, its gradient map is cyclically monotone with zero Monge
gap on an empirical measure, and its readout quadratic gradient spans a `1`-dimensional
subspace. -/
theorem inputConvexMaps_nonvacuity_witness :
    let params : ICNNParams 2 1 (fun _ ↦ 2) 1 :=
      { W_z := fun _ ↦ Matrix.of ![![1, 0], ![0, 1]]
        W_y := fun _ ↦ Matrix.of ![![0, -1], ![-1, 0]]
        w_L_y := ![0, 0]
        w_L_z := WithLp.toLp 2 ![1, -1]
        deltaL := 0
        A_L := ![WithLp.toLp 2 ![1, 0]]
        b := fun _ ↦ ![0, 1]
        b_L := 0 }
    let zhat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure (EuclideanSpace ℝ (Fin 2)))
    ConvexOn ℝ Set.univ (icnnPotential params softplus) ∧
      IsCyclicallyMonotoneMap (icnnMap params softplus) ∧
      mongeGap μ (icnnMap params softplus) = 0 ∧
      (∀ z, icnnMap params softplus z -
          gradient (icnnHiddenReadout params softplus) z - params.w_L_z ∈
        Submodule.span ℝ (Set.range params.A_L)) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range params.A_L)) ≤ 1 := by
  intro params zhat μ
  let _ : IsProbabilityMeasure μ := inferInstance
  obtain ⟨_, hs⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype zhat
  have hμ : MemLp id 2 μ :=
    hasFiniteMoment_two_iff_memLp_id.1 (TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : _) hs)
  refine ⟨convexOn_icnnPotential_softplus params,
    isCyclicallyMonotoneMap_icnnMap_softplus params,
    mongeGap_icnnMap_softplus_eq_zero params μ hμ, fun z ↦ ?_,
    finrank_span_A_L_le params.A_L⟩
  have hdec := icnnMap_softplus_eq_of_deltaL_eq_zero params rfl z
  rw [show icnnMap params softplus z - gradient (icnnHiddenReadout params softplus) z -
      params.w_L_z = icnnReadoutQuadGrad params.A_L z by rw [hdec]; abel]
  exact icnnReadoutQuadGrad_mem_span params.A_L z

end NonVacuity

end Papers.arxiv_2609_31363

end
end
