module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Trede, Charlotte Ricarda Doll, Elias
   Weber, Daniel Durstewitz, "Topological Out-of-Domain Generalization in Dynamical Systems
   Reconstruction", arXiv:2606.22969 (v1), https://arxiv.org/abs/2606.22969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.MinimalSet
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Problem Setup, Topological Equivalence, and Hierarchical DSR Models

This module formalizes Section 3, Appendix A, and the single-layer feature derivative in
Appendix C of `arXiv:2606.22969v1`:

1. **Topological equivalence and conjugacy**:
   `IsTopologicallyEquivalent` and `IsTopologicallyConjugate` on continuous-time `Flow ℝ A` and
   `Flow ℝ B` carriers, bridges to `Flow.IsSemiconjugacy` and `Flow.IsFlowEquivalence`, and
   stationary-set invariance (`IsTopologicallyEquivalent.exists_homeomorph_image_stationarySet`),
   certifying that fixed-point bifurcations break topological equivalence.
2. **Affine-in-parameter target families**: `affineParamField`, `affineParamJacobian`, Fréchet
   derivative identification, multi-parameter slice reduction
   (`multiParamField_eq_affineParamField`), and non-bijective parameter reparameterization
   non-identifiability.
3. **Hierarchical DSR with affine feature maps**:
   `affineFeatureMap`, `scalarAffineMap`, coordinatewise nonlinearities `elemAct`, single-layer
   RNN/Neural-ODE networks `dsrLayer`, Fréchet Jacobians `dsrJacobian` and `affineDsrJacobian`,
   feature partial derivatives `dsrFeatureDeriv`, and the implicit fixed-point derivative formulas
   for both discrete-time RNNs (`hasDerivAt_rnn_fixedPoint`) and continuous-time Neural ODEs
   (`hasDerivAt_node_equilibrium`).

## Main declarations

* `Papers.arxiv_2606_22969.IsTopologicallyEquivalent`,
  `Papers.arxiv_2606_22969.IsTopologicallyConjugate`,
  `Papers.arxiv_2606_22969.IsTopologicallyEquivalent.exists_homeomorph_image_stationarySet`
* `Papers.arxiv_2606_22969.affineParamField`, `Papers.arxiv_2606_22969.affineParamJacobian`,
  `Papers.arxiv_2606_22969.multiParamField`, `Papers.arxiv_2606_22969.multiParamBaseline`
* `Papers.arxiv_2606_22969.affineFeatureMap`, `Papers.arxiv_2606_22969.scalarAffineMap`,
  `Papers.arxiv_2606_22969.elemAct`, `Papers.arxiv_2606_22969.dsrLayer`,
  `Papers.arxiv_2606_22969.dsrJacobian`, `Papers.arxiv_2606_22969.affineDsrJacobian`,
  `Papers.arxiv_2606_22969.dsrFeatureDeriv`
* `Papers.arxiv_2606_22969.hasDerivAt_rnn_fixedPoint`,
  `Papers.arxiv_2606_22969.hasDerivAt_node_equilibrium`

## Source correspondence

* `main.tex` (`arXiv:2606.22969v1`):
  * `\label{def:Def_topoequiv}` (lines 97–99): `IsTopologicallyEquivalent`,
    `IsTopologicallyConjugate`.
  * `\label{eq:true_system}` (lines 109–113): `affineParamField`, `affineParamJacobian`,
    `hasFDerivAt_affineParamField`.
  * `\label{eq:affine_map}` (lines 121–123): `affineFeatureMap`, `scalarAffineMap`.
  * `\label{eq:rnn}`, `\label{eq:J_RNN_NODE}` (lines 137–159): `elemAct`,
    `dsrLayer`, `dsrJacobian`, `hasFDerivAt_dsrLayer`, `affineDsrJacobian`,
    `hasDerivAt_affineDsrJacobian`.
  * `\label{eq:fp_RNN}`, `\label{eq:fp_NODE}` (lines 163–170) and
    `\label{appx:flow_map_dependence}` (lines 399–402): `dsrFeatureDeriv`,
    `hasDerivAt_rnn_fixedPoint`, `hasDerivAt_node_equilibrium`.
  * `\label{appx:multidim_parameters}` (lines 317–339): `multiParamField`, `multiParamBaseline`,
    `multiParamField_eq_affineParamField`, `reparamMultiField`,
    `exists_ne_reparamMultiField_eq_of_not_injective`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_22969

open Filter Function Matrix Set Topology WithLp
open scoped Matrix

/-! ### 1. Topological Equivalence and Conjugacy of Continuous-Time Dynamical Systems -/

section TopologicalEquivalence

variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- Two continuous-time dynamical systems `(ℝ, A, Φ)` and `(ℝ, B, Ψ)` are topologically equivalent
if there exist a homeomorphism `h : A ≃ₜ B` and a differentiable time reparametrization
`τ : ℝ → A → ℝ` with strictly positive time derivative everywhere such that
`h (Φ t x₀) = Ψ (τ t x₀) (h x₀)` for all `t ∈ ℝ` and `x₀ ∈ A`. -/
def IsTopologicallyEquivalent (Φ : Flow ℝ A) (Ψ : Flow ℝ B) : Prop :=
  ∃ (h : A ≃ₜ B) (τ : ℝ → A → ℝ),
    (∀ (t : ℝ) (x₀ : A), h (Φ t x₀) = Ψ (τ t x₀) (h x₀)) ∧
      ∀ (t : ℝ) (x₀ : A),
        DifferentiableAt ℝ (fun s ↦ τ s x₀) t ∧ 0 < deriv (fun s ↦ τ s x₀) t

theorem isTopologicallyEquivalent_def (Φ : Flow ℝ A) (Ψ : Flow ℝ B) :
    IsTopologicallyEquivalent Φ Ψ =
      ∃ (h : A ≃ₜ B) (τ : ℝ → A → ℝ),
        (∀ (t : ℝ) (x₀ : A), h (Φ t x₀) = Ψ (τ t x₀) (h x₀)) ∧
          ∀ (t : ℝ) (x₀ : A),
            DifferentiableAt ℝ (fun s ↦ τ s x₀) t ∧ 0 < deriv (fun s ↦ τ s x₀) t := by
  rfl

@[simp, grind =]
theorem isTopologicallyEquivalent_iff {Φ : Flow ℝ A} {Ψ : Flow ℝ B} :
    IsTopologicallyEquivalent Φ Ψ ↔
      ∃ (h : A ≃ₜ B) (τ : ℝ → A → ℝ),
        (∀ (t : ℝ) (x₀ : A), h (Φ t x₀) = Ψ (τ t x₀) (h x₀)) ∧
          ∀ (t : ℝ) (x₀ : A),
            DifferentiableAt ℝ (fun s ↦ τ s x₀) t ∧ 0 < deriv (fun s ↦ τ s x₀) t := by
  rfl

/-- Characterization of `IsTopologicallyEquivalent` via `HasDerivAt` witnesses with positive
instantaneous time-reparametrization rate. -/
theorem isTopologicallyEquivalent_iff_hasDerivAt {Φ : Flow ℝ A} {Ψ : Flow ℝ B} :
    IsTopologicallyEquivalent Φ Ψ ↔
      ∃ (h : A ≃ₜ B) (τ : ℝ → A → ℝ),
        (∀ (t : ℝ) (x₀ : A), h (Φ t x₀) = Ψ (τ t x₀) (h x₀)) ∧
          ∀ (t : ℝ) (x₀ : A), ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s ↦ τ s x₀) d t := by
  rw [isTopologicallyEquivalent_iff]
  refine exists_congr fun h ↦ exists_congr fun τ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun hd t x₀ ↦ ⟨deriv (fun s ↦ τ s x₀) t, (hd t x₀).2, (hd t x₀).1.hasDerivAt⟩,
    fun hd t x₀ ↦ ?_⟩
  obtain ⟨d, hd_pos, hd_at⟩ := hd t x₀
  exact ⟨hd_at.differentiableAt, hd_at.deriv.symm ▸ hd_pos⟩

/-- Two continuous-time dynamical systems `(ℝ, A, Φ)` and `(ℝ, B, Ψ)` are topologically conjugate
if there exists a homeomorphism `h : A ≃ₜ B` commuting with the flow at identical times `τ = t`. -/
def IsTopologicallyConjugate (Φ : Flow ℝ A) (Ψ : Flow ℝ B) : Prop :=
  ∃ h : A ≃ₜ B, ∀ (t : ℝ) (x₀ : A), h (Φ t x₀) = Ψ t (h x₀)

theorem isTopologicallyConjugate_def (Φ : Flow ℝ A) (Ψ : Flow ℝ B) :
    IsTopologicallyConjugate Φ Ψ =
      ∃ h : A ≃ₜ B, ∀ (t : ℝ) (x₀ : A), h (Φ t x₀) = Ψ t (h x₀) := by
  rfl

@[simp, grind =]
theorem isTopologicallyConjugate_iff {Φ : Flow ℝ A} {Ψ : Flow ℝ B} :
    IsTopologicallyConjugate Φ Ψ ↔
      ∃ h : A ≃ₜ B, ∀ (t : ℝ) (x₀ : A), h (Φ t x₀) = Ψ t (h x₀) := by
  rfl

/-- `IsTopologicallyConjugate` is equivalent to the existence of a homeomorphic
`Flow.IsSemiconjugacy`. -/
theorem isTopologicallyConjugate_iff_exists_isSemiconjugacy {Φ : Flow ℝ A} {Ψ : Flow ℝ B} :
    IsTopologicallyConjugate Φ Ψ ↔ ∃ h : A ≃ₜ B, Flow.IsSemiconjugacy h Φ Ψ :=
  exists_congr fun h ↦
    ⟨fun hcomm ↦ ⟨h.continuous, h.surjective, hcomm⟩, fun hsemi ↦ hsemi.semiconj⟩

/-- Every topologically conjugate pair of continuous-time flows is topologically equivalent via
the identity time parameterization `τ(t, x₀) = t`. -/
theorem IsTopologicallyConjugate.isTopologicallyEquivalent {Φ : Flow ℝ A} {Ψ : Flow ℝ B}
    (hconj : IsTopologicallyConjugate Φ Ψ) : IsTopologicallyEquivalent Φ Ψ := by
  obtain ⟨h, hcomm⟩ := hconj
  exact ⟨h, fun t _ ↦ t, hcomm, fun t _ ↦ ⟨differentiableAt_id, by simp⟩⟩

/-- Reflexivity of `IsTopologicallyConjugate`. -/
theorem IsTopologicallyConjugate.refl (Φ : Flow ℝ A) : IsTopologicallyConjugate Φ Φ :=
  ⟨Homeomorph.refl A, fun _ _ ↦ rfl⟩

/-- Symmetry of `IsTopologicallyConjugate`. -/
theorem IsTopologicallyConjugate.symm {Φ : Flow ℝ A} {Ψ : Flow ℝ B}
    (hconj : IsTopologicallyConjugate Φ Ψ) : IsTopologicallyConjugate Ψ Φ := by
  obtain ⟨h, hcomm⟩ := hconj
  refine ⟨h.symm, fun t y ↦ h.injective ?_⟩
  rw [h.apply_symm_apply, hcomm t (h.symm y), h.apply_symm_apply]

/-- Transitivity of `IsTopologicallyConjugate`. -/
theorem IsTopologicallyConjugate.trans {Φ : Flow ℝ A} {Ψ : Flow ℝ B} {Χ : Flow ℝ C}
    (h₁ : IsTopologicallyConjugate Φ Ψ) (h₂ : IsTopologicallyConjugate Ψ Χ) :
    IsTopologicallyConjugate Φ Χ := by
  obtain ⟨h, hh⟩ := h₁
  obtain ⟨k, hk⟩ := h₂
  exact ⟨h.trans k, fun t x₀ ↦ by simp [hh, hk]⟩

/-- Reflexivity of `IsTopologicallyEquivalent`. -/
theorem IsTopologicallyEquivalent.refl (Φ : Flow ℝ A) : IsTopologicallyEquivalent Φ Φ :=
  (IsTopologicallyConjugate.refl Φ).isTopologicallyEquivalent

/-- Transitivity of `IsTopologicallyEquivalent`. -/
theorem IsTopologicallyEquivalent.trans {Φ : Flow ℝ A} {Ψ : Flow ℝ B} {Χ : Flow ℝ C}
    (h₁ : IsTopologicallyEquivalent Φ Ψ) (h₂ : IsTopologicallyEquivalent Ψ Χ) :
    IsTopologicallyEquivalent Φ Χ := by
  obtain ⟨h, τ₁, hcomm₁, hd₁⟩ := h₁
  obtain ⟨k, τ₂, hcomm₂, hd₂⟩ := h₂
  refine ⟨h.trans k, fun t x₀ ↦ τ₂ (τ₁ t x₀) (h x₀), fun t x₀ ↦ ?_, fun t x₀ ↦ ?_⟩
  · simp [hcomm₁, hcomm₂]
  · have h_outer := (hd₂ (τ₁ t x₀) (h x₀)).1.hasDerivAt
    have h_inner := (hd₁ t x₀).1.hasDerivAt
    have h_comp := HasDerivAt.comp t h_outer h_inner
    exact ⟨h_comp.differentiableAt,
      h_comp.deriv.symm ▸ mul_pos (hd₂ (τ₁ t x₀) (h x₀)).2 (hd₁ t x₀).2⟩

/-- When the smooth positive-derivative reparametrization `τ` is surjective in time for each state,
it induces a `Flow.IsFlowEquivalence`. -/
theorem isFlowEquivalence_of_reparam {Φ : Flow ℝ A} {Ψ : Flow ℝ B} {h : A ≃ₜ B}
    {τ : ℝ → A → ℝ} (hcomm : ∀ (t : ℝ) (x₀ : A), h (Φ t x₀) = Ψ (τ t x₀) (h x₀))
    (hd : ∀ (t : ℝ) (x₀ : A),
      DifferentiableAt ℝ (fun s ↦ τ s x₀) t ∧ 0 < deriv (fun s ↦ τ s x₀) t)
    (hsurj : ∀ x₀ : A, Surjective fun t : ℝ ↦ τ t x₀) :
    Flow.IsFlowEquivalence h Φ Ψ :=
  ⟨τ, fun x₀ ↦ strictMono_of_deriv_pos (fun t ↦ (hd t x₀).2), hsurj, hcomm⟩

private lemma flow_stationary_of_interval {Ψ : Flow ℝ B} {y : B} {δ : ℝ} (hδ : 0 < δ)
    (hIcc : ∀ u ∈ Icc (0 : ℝ) δ, Ψ u y = y) : Ψ.IsStationaryPt y := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → Ψ s y = y := by
    intro s hs
    obtain ⟨n, hn⟩ := exists_nat_gt (s / δ)
    have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hs hδ.le) hn
    have hu_mem : s / n ∈ Icc (0 : ℝ) δ := by
      refine ⟨div_nonneg hs hn_pos.le, ?_⟩
      rw [div_le_iff₀ hn_pos]
      have h1 := (div_lt_iff₀ hδ).mp hn
      linarith
    have hstep : ∀ k : ℕ, Ψ ((k : ℝ) * (s / n)) y = y := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_one_mul, Ψ.map_add, hIcc (s / n) hu_mem, ih]
    have hns : (n : ℝ) * (s / n) = s := mul_div_cancel₀ s hn_pos.ne'
    simpa only [hns] using hstep n
  intro t
  rcases le_or_gt 0 t with ht | ht
  · exact hnonneg t ht
  · have hneg : Ψ (-t) y = y := hnonneg (-t) (neg_nonneg.mpr ht.le)
    calc
      Ψ t y = Ψ t (Ψ (-t) y) := by rw [hneg]
      _ = Ψ (t + -t) y := (Ψ.map_add t (-t) y).symm
      _ = y := by simp

/-- Any topological equivalence witness `(h, τ)` (even without assuming time-surjectivity of `τ`)
maps stationary points of `Φ` to stationary points of `Ψ` and vice versa. -/
theorem isStationaryPt_iff_of_topologicallyEquivalent_witness {Φ : Flow ℝ A} {Ψ : Flow ℝ B}
    {h : A ≃ₜ B} {τ : ℝ → A → ℝ}
    (hcomm : ∀ (t : ℝ) (x₀ : A), h (Φ t x₀) = Ψ (τ t x₀) (h x₀))
    (hd : ∀ (t : ℝ) (x₀ : A),
      DifferentiableAt ℝ (fun s ↦ τ s x₀) t ∧ 0 < deriv (fun s ↦ τ s x₀) t)
    (x₀ : A) :
    Φ.IsStationaryPt x₀ ↔ Ψ.IsStationaryPt (h x₀) := by
  refine ⟨fun hx ↦ ?_, fun hy t ↦ h.injective (by rw [hcomm t x₀, hy (τ t x₀)])⟩
  have hmono : StrictMono (fun s : ℝ ↦ τ s x₀) :=
    strictMono_of_deriv_pos fun s ↦ (hd s x₀).2
  have hcont : Continuous (fun s : ℝ ↦ τ s x₀ - τ 0 x₀) :=
    (Differentiable.continuous fun s ↦ (hd s x₀).1).sub continuous_const
  set δ : ℝ := τ 1 x₀ - τ 0 x₀
  have hδ : 0 < δ := sub_pos.mpr (hmono zero_lt_one)
  refine flow_stationary_of_interval hδ fun u hu ↦ ?_
  have hmem : u ∈ Icc (τ 0 x₀ - τ 0 x₀) (τ 1 x₀ - τ 0 x₀) := by simpa [δ] using hu
  obtain ⟨t, -, htu⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
  dsimp only at htu
  calc
    Ψ u (h x₀) = Ψ (τ t x₀ - τ 0 x₀) (h x₀) := by rw [← htu]
    _ = Ψ (-τ 0 x₀ + τ t x₀) (h x₀) := by ring_nf
    _ = Ψ (-τ 0 x₀) (Ψ (τ t x₀) (h x₀)) := Ψ.map_add (-τ 0 x₀) (τ t x₀) (h x₀)
    _ = Ψ (-τ 0 x₀) (h (Φ t x₀)) := by rw [← hcomm t x₀]
    _ = Ψ (-τ 0 x₀) (h x₀) := by rw [hx t]
    _ = Ψ (-τ 0 x₀) (h (Φ 0 x₀)) := by rw [Φ.map_zero_apply]
    _ = Ψ (-τ 0 x₀) (Ψ (τ 0 x₀) (h x₀)) := by rw [hcomm 0 x₀]
    _ = Ψ (-τ 0 x₀ + τ 0 x₀) (h x₀) := (Ψ.map_add (-τ 0 x₀) (τ 0 x₀) (h x₀)).symm
    _ = h x₀ := by simp

/-- If `Φ` and `Ψ` are topologically equivalent, there exists a homeomorphism mapping
`Φ.stationarySet` onto `Ψ.stationarySet`. Consequently, any bifurcation changing the stationary-set
cardinality breaks topological equivalence. -/
theorem IsTopologicallyEquivalent.exists_homeomorph_image_stationarySet {Φ : Flow ℝ A}
    {Ψ : Flow ℝ B} (heq : IsTopologicallyEquivalent Φ Ψ) :
    ∃ h : A ≃ₜ B, h '' Φ.stationarySet = Ψ.stationarySet := by
  obtain ⟨h, τ, hcomm, hd⟩ := heq
  refine ⟨h, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (isStationaryPt_iff_of_topologicallyEquivalent_witness hcomm hd x).mp hx
  · intro y hy
    refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
    rw [Flow.mem_stationarySet_iff,
      isStationaryPt_iff_of_topologicallyEquivalent_witness hcomm hd (h.symm y),
      h.apply_symm_apply]
    exact hy

end TopologicalEquivalence

/-! ### 2. Target Families with Affine and Multi-Parameter Control Dependence -/

section TargetFamilies

/-- Continuous-time vector field family `f₀(x) + p • f₁(x)` with affine dependence on a scalar
control parameter `p`. -/
def affineParamField {E : Type*} [AddCommGroup E] [Module ℝ E] (f₀ f₁ : E → E) (p : ℝ) (x : E) :
    E :=
  f₀ x + p • f₁ x

theorem affineParamField_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f₀ f₁ : E → E) (p : ℝ)
    (x : E) : affineParamField f₀ f₁ p x = f₀ x + p • f₁ x := by
  rfl

@[simp, grind =]
theorem affineParamField_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (f₀ f₁ : E → E) (p : ℝ)
    (x : E) : affineParamField f₀ f₁ p x = f₀ x + p • f₁ x := by
  rfl

/-- Continuous-time Jacobian family `J₀(x) + p • J₁(x)`. -/
def affineParamJacobian {X ι : Type*} (J₀ J₁ : X → Matrix ι ι ℝ) (p : ℝ) (x : X) : Matrix ι ι ℝ :=
  J₀ x + p • J₁ x

theorem affineParamJacobian_def {X ι : Type*} (J₀ J₁ : X → Matrix ι ι ℝ) (p : ℝ) (x : X) :
    affineParamJacobian J₀ J₁ p x = J₀ x + p • J₁ x := by
  rfl

@[simp, grind =]
theorem affineParamJacobian_apply {X ι : Type*} (J₀ J₁ : X → Matrix ι ι ℝ) (p : ℝ) (x : X) :
    affineParamJacobian J₀ J₁ p x = J₀ x + p • J₁ x := by
  rfl

/-- The spatial Fréchet derivative of `affineParamField f₀ f₁ p` at `x` is represented by
`affineParamJacobian J₀ J₁ p x`. -/
theorem hasFDerivAt_affineParamField {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f₀ f₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {J₀ J₁ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (p : ℝ) {x : EuclideanSpace ℝ ι}
    (hf₀ : HasFDerivAt f₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (J₀ x)) x)
    (hf₁ : HasFDerivAt f₁ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (J₁ x)) x) :
    HasFDerivAt (affineParamField f₀ f₁ p)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (affineParamJacobian J₀ J₁ p x)) x := by
  have hsum : HasFDerivAt (fun y ↦ f₀ y + p • f₁ y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (J₀ x) +
        p • Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (J₁ x)) x :=
    hf₀.add (hf₁.const_smul p)
  refine hsum.congr_fderiv ?_
  rw [affineParamJacobian_apply, map_add, map_smul]

/-- Multi-parameter vector field `f₀(x) + ∑ i, p_i • f_i(x)`. -/
def multiParamField {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (f₀ : E → E)
    (f : Fin n → E → E) (p : Fin n → ℝ) (x : E) : E :=
  f₀ x + ∑ i : Fin n, p i • f i x

theorem multiParamField_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (f₀ : E → E)
    (f : Fin n → E → E) (p : Fin n → ℝ) (x : E) :
    multiParamField f₀ f p x = f₀ x + ∑ i : Fin n, p i • f i x := by
  rfl

@[simp, grind =]
theorem multiParamField_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (f₀ : E → E)
    (f : Fin n → E → E) (p : Fin n → ℝ) (x : E) :
    multiParamField f₀ f p x = f₀ x + ∑ i : Fin n, p i • f i x := by
  rfl

/-- Modified baseline vector field `f̃_k(x, p_k^⊥) = f₀(x) + ∑_{i ≠ k} p_i • f_i(x)` holding all
parameters except `p_k` fixed. -/
def multiParamBaseline {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (f₀ : E → E)
    (f : Fin n → E → E) (p : Fin n → ℝ) (k : Fin n) (x : E) : E :=
  f₀ x + ∑ i ∈ Finset.univ.erase k, p i • f i x

theorem multiParamBaseline_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (f₀ : E → E)
    (f : Fin n → E → E) (p : Fin n → ℝ) (k : Fin n) (x : E) :
    multiParamBaseline f₀ f p k x = f₀ x + ∑ i ∈ Finset.univ.erase k, p i • f i x := by
  rfl

@[simp, grind =]
theorem multiParamBaseline_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (f₀ : E → E)
    (f : Fin n → E → E) (p : Fin n → ℝ) (k : Fin n) (x : E) :
    multiParamBaseline f₀ f p k x = f₀ x + ∑ i ∈ Finset.univ.erase k, p i • f i x := by
  rfl

/-- Coordinate slice reduction: fixing all parameters except
`p_k` reduces `multiParamField` to the scalar affine form `affineParamField` in `p_k`. -/
theorem multiParamField_eq_affineParamField {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (f₀ : E → E) (f : Fin n → E → E) (p : Fin n → ℝ) (k : Fin n) (x : E) :
    multiParamField f₀ f p x =
      affineParamField (multiParamBaseline f₀ f p k) (f k) (p k) x := by
  simp only [multiParamField_apply, affineParamField_apply, multiParamBaseline_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ p i • f i x) (Finset.mem_univ k)]
  abel

/-- Reparameterized vector field `f₀(x) + ∑ j, φ_j(p) • f_j(x)` reducing nonlinear parameter
dependencies to affine form in `q = φ(p)`. -/
def reparamMultiField {E P : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ} (f₀ : E → E)
    (f : Fin m → E → E) (φ : P → Fin m → ℝ) (p : P) (x : E) : E :=
  multiParamField f₀ f (φ p) x

theorem reparamMultiField_def {E P : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ} (f₀ : E → E)
    (f : Fin m → E → E) (φ : P → Fin m → ℝ) (p : P) (x : E) :
    reparamMultiField f₀ f φ p x = multiParamField f₀ f (φ p) x := by
  rfl

@[simp, grind =]
theorem reparamMultiField_apply {E P : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ} (f₀ : E → E)
    (f : Fin m → E → E) (φ : P → Fin m → ℝ) (p : P) (x : E) :
    reparamMultiField f₀ f φ p x = multiParamField f₀ f (φ p) x := by
  rfl

/-- Non-bijective reparameterization breaks unique parameter identifiability: if `¬ Injective
φ`, there exist distinct physical parameters
`p₁ ≠ p₂` generating identical vector fields, so no feature extractor factoring through the vector
field can be injective. -/
theorem exists_ne_reparamMultiField_eq_of_not_injective {E P : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (f₀ : E → E) (f : Fin m → E → E) {φ : P → Fin m → ℝ} (hφ : ¬ Injective φ) :
    ∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ reparamMultiField f₀ f φ p₁ = reparamMultiField f₀ f φ p₂ ∧
      ∀ {L : Type*} (enc : (E → E) → L),
        ¬ Injective (fun p ↦ enc (reparamMultiField f₀ f φ p)) := by
  rw [Injective] at hφ
  push Not at hφ
  obtain ⟨p₁, p₂, hφeq, hne⟩ := hφ
  have hfeq : reparamMultiField f₀ f φ p₁ = reparamMultiField f₀ f φ p₂ := by
    ext x
    simp [hφeq]
  exact ⟨p₁, p₂, hne, hfeq, fun enc henc ↦ hne (henc (congr_arg enc hfeq))⟩

end TargetFamilies

/-! ### 3. Hierarchical DSR with Affine Feature Maps, Jacobians, and Implicit FP Derivatives -/

section HierarchicalDSR

/-- Shared multi-feature affine parameter mapping `θ = θ_c + ∑_{i=1}^L l_i • θ_{v,i}`. -/
def affineFeatureMap {P : Type*} [AddCommGroup P] [Module ℝ P] {L : ℕ} (θc : P)
    (θv : Fin L → P) (l : Fin L → ℝ) : P :=
  θc + ∑ i : Fin L, l i • θv i

theorem affineFeatureMap_def {P : Type*} [AddCommGroup P] [Module ℝ P] {L : ℕ} (θc : P)
    (θv : Fin L → P) (l : Fin L → ℝ) :
    affineFeatureMap θc θv l = θc + ∑ i : Fin L, l i • θv i := by
  rfl

@[simp, grind =]
theorem affineFeatureMap_apply {P : Type*} [AddCommGroup P] [Module ℝ P] {L : ℕ} (θc : P)
    (θv : Fin L → P) (l : Fin L → ℝ) :
    affineFeatureMap θc θv l = θc + ∑ i : Fin L, l i • θv i := by
  rfl

/-- At zero feature vector `l = 0`, `affineFeatureMap` evaluates to the centered parameters `θc`. -/
theorem affineFeatureMap_zero {P : Type*} [AddCommGroup P] [Module ℝ P] {L : ℕ} (θc : P)
    (θv : Fin L → P) : affineFeatureMap θc θv 0 = θc := by
  simp

/-- Scalar-feature (`L = 1`) affine parameter mapping `θ(l) = θ_c + l • θ_v`. -/
def scalarAffineMap {P : Type*} [AddCommGroup P] [Module ℝ P] (θc θv : P) (l : ℝ) : P :=
  θc + l • θv

theorem scalarAffineMap_def {P : Type*} [AddCommGroup P] [Module ℝ P] (θc θv : P) (l : ℝ) :
    scalarAffineMap θc θv l = θc + l • θv := by
  rfl

@[simp, grind =]
theorem scalarAffineMap_apply {P : Type*} [AddCommGroup P] [Module ℝ P] (θc θv : P) (l : ℝ) :
    scalarAffineMap θc θv l = θc + l • θv := by
  rfl

/-- At `l = 0`, `scalarAffineMap` evaluates to the centered parameters `θc`. -/
theorem scalarAffineMap_zero {P : Type*} [AddCommGroup P] [Module ℝ P] (θc θv : P) :
    scalarAffineMap θc θv 0 = θc := by
  simp

/-- Agreement between `affineFeatureMap` at `L = 1` and `scalarAffineMap`. -/
theorem affineFeatureMap_fin_one {P : Type*} [AddCommGroup P] [Module ℝ P] (θc : P)
    (θv : Fin 1 → P) (l : Fin 1 → ℝ) :
    affineFeatureMap θc θv l = scalarAffineMap θc (θv 0) (l 0) := by
  simp

/-- Coordinatewise application of a scalar activation function `ψ : ℝ → ℝ` on
`EuclideanSpace ℝ ι`. -/
def elemAct {ι : Type*} (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  toLp 2 fun i ↦ ψ (z.ofLp i)

theorem elemAct_def {ι : Type*} (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    elemAct ψ z = toLp 2 fun i ↦ ψ (z.ofLp i) := by
  rfl

@[simp, grind =]
theorem ofLp_elemAct_apply {ι : Type*} (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) (i : ι) :
    (elemAct ψ z).ofLp i = ψ (z.ofLp i) := by
  rfl

/-- Uniform bound on `‖elemAct ψ z‖` when `|ψ(u)| ≤ B` globally. -/
theorem norm_elemAct_le_of_forall_abs_le {ι : Type*} [Fintype ι] {ψ : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hψ : ∀ u : ℝ, |ψ u| ≤ B) (z : EuclideanSpace ℝ ι) :
    ‖elemAct ψ z‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * B := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ i : ι, ‖(elemAct ψ z).ofLp i‖ ^ 2
        ≤ ∑ _i : ι, B ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [ofLp_elemAct_apply, Real.norm_eq_abs]
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hB] using hψ (z.ofLp i))
    _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp [nsmul_eq_mul]

/-- Fréchet derivative of the coordinatewise activation `elemAct ψ` at `z` is multiplication by
`diagonal (fun i ↦ deriv ψ (z i))`. -/
theorem hasFDerivAt_elemAct {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : ℝ → ℝ}
    {z : EuclideanSpace ℝ ι} (hψ : ∀ i : ι, DifferentiableAt ℝ ψ (z.ofLp i)) :
    HasFDerivAt (elemAct ψ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
        (Matrix.diagonal fun i ↦ deriv ψ (z.ofLp i))) z := by
  let projCLM : ι → EuclideanSpace ℝ ι →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hcoord := fun i : ι ↦
    HasFDerivAt.comp z (hψ i).hasDerivAt.hasFDerivAt (projCLM i).hasFDerivAt
  have hpi := hasFDerivAt_pi.mpr hcoord
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm.toContinuousLinearMap
  have hcomp := HasFDerivAt.comp z e.hasFDerivAt hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  simp [e, projCLM, Matrix.mulVec_diagonal, mul_comm]

/-- Single-layer DSR map `W ψ(z) + h` shared by the discrete-time RNN flow approximation and the
continuous-time Neural ODE vector field. -/
def dsrLayer {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (h : EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) W (elemAct ψ z) + h

theorem dsrLayer_def {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (h : EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    dsrLayer W h ψ z = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) W (elemAct ψ z) + h := by
  rfl

@[simp, grind =]
theorem dsrLayer_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (h : EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    dsrLayer W h ψ z = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) W (elemAct ψ z) + h := by
  rfl

/-- State-space Jacobian matrix `W * diagonal(ψ'(z))` of `dsrLayer`. -/
def dsrJacobian {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (ψ : ℝ → ℝ)
    (z : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  W * Matrix.diagonal fun i ↦ deriv ψ (z.ofLp i)

theorem dsrJacobian_def {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (ψ : ℝ → ℝ)
    (z : EuclideanSpace ℝ ι) :
    dsrJacobian W ψ z = W * Matrix.diagonal fun i ↦ deriv ψ (z.ofLp i) := by
  rfl

@[simp, grind =]
theorem dsrJacobian_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (ψ : ℝ → ℝ)
    (z : EuclideanSpace ℝ ι) :
    dsrJacobian W ψ z = W * Matrix.diagonal fun i ↦ deriv ψ (z.ofLp i) := by
  rfl

/-- Exact Fréchet derivative of `dsrLayer W h ψ` at `z`. -/
theorem hasFDerivAt_dsrLayer {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (h : EuclideanSpace ℝ ι) {ψ : ℝ → ℝ} {z : EuclideanSpace ℝ ι}
    (hψ : ∀ i : ι, DifferentiableAt ℝ ψ (z.ofLp i)) :
    HasFDerivAt (dsrLayer W h ψ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (dsrJacobian W ψ z)) z := by
  have hcomp := HasFDerivAt.comp z
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) W).hasFDerivAt (hasFDerivAt_elemAct hψ)
  have hadd : HasFDerivAt (dsrLayer W h ψ)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) W).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Matrix.diagonal fun i ↦ deriv ψ (z.ofLp i))))
      z := hcomp.add_const h
  refine hadd.congr_fderiv ?_
  ext v i
  simp [Matrix.mulVec_mulVec]

/-- Affine-in-`l` model Jacobian `J_θ(l, z) = (W_c + l • W_v) * diagonal(ψ'(z))`. -/
def affineDsrJacobian {ι : Type*} [Fintype ι] [DecidableEq ι] (Wc Wv : Matrix ι ι ℝ)
    (ψ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  dsrJacobian (scalarAffineMap Wc Wv l) ψ z

theorem affineDsrJacobian_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Wc Wv : Matrix ι ι ℝ)
    (ψ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι) :
    affineDsrJacobian Wc Wv ψ l z =
      (Wc + l • Wv) * Matrix.diagonal fun i ↦ deriv ψ (z.ofLp i) := by
  rfl

@[simp, grind =]
theorem affineDsrJacobian_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (Wc Wv : Matrix ι ι ℝ)
    (ψ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι) :
    affineDsrJacobian Wc Wv ψ l z =
      (Wc + l • Wv) * Matrix.diagonal fun i ↦ deriv ψ (z.ofLp i) := by
  rfl

/-- Expansion of `affineDsrJacobian` into baseline and feature-linear Jacobian terms
`Ĵ_0(z) + l • Ĵ_1(z)`. -/
theorem affineDsrJacobian_eq_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv : Matrix ι ι ℝ) (ψ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι) :
    affineDsrJacobian Wc Wv ψ l z = dsrJacobian Wc ψ z + l • dsrJacobian Wv ψ z := by
  simp [add_mul]

open scoped Matrix.Norms.Frobenius in
/-- Partial derivative `∂J_θ/∂l = W_v * diagonal(ψ'(z))`. -/
theorem hasDerivAt_affineDsrJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv : Matrix ι ι ℝ) (ψ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ affineDsrJacobian Wc Wv ψ s z) (dsrJacobian Wv ψ z) l := by
  have hd : HasDerivAt (fun s : ℝ ↦ dsrJacobian Wc ψ z + s • dsrJacobian Wv ψ z)
      (0 + (1 : ℝ) • dsrJacobian Wv ψ z) l :=
    HasDerivAt.add (hasDerivAt_const l (dsrJacobian Wc ψ z))
      ((hasDerivAt_id l).smul_const (dsrJacobian Wv ψ z))
  have heq : (fun s : ℝ ↦ affineDsrJacobian Wc Wv ψ s z) =
      fun s : ℝ ↦ dsrJacobian Wc ψ z + s • dsrJacobian Wv ψ z :=
    funext fun s ↦ affineDsrJacobian_eq_add_smul Wc Wv ψ s z
  rw [heq]
  exact hd.congr_deriv (by rw [zero_add, one_smul])

/-- Partial derivative `∂F_θ/∂l = ∂f_θ/∂l = W_v ψ(z) + h_v` with respect to the scalar feature `l`
(`\label{appx:flow_map_dependence}`, Eq. (26)). -/
def dsrFeatureDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] (Wv : Matrix ι ι ℝ)
    (hv : EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wv (elemAct ψ z) + hv

theorem dsrFeatureDeriv_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Wv : Matrix ι ι ℝ)
    (hv : EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    dsrFeatureDeriv Wv hv ψ z =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wv (elemAct ψ z) + hv := by
  rfl

@[simp, grind =]
theorem dsrFeatureDeriv_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (Wv : Matrix ι ι ℝ)
    (hv : EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    dsrFeatureDeriv Wv hv ψ z =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wv (elemAct ψ z) + hv := by
  rfl

/-- Expansion of `dsrLayer` with affine parameters `W(l) = W_c + l • W_v`, `h(l) = h_c + l • h_v`
into `dsrLayer W_c h_c ψ z + l • dsrFeatureDeriv W_v h_v ψ z`. -/
theorem dsrLayer_scalarAffineMap_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv : Matrix ι ι ℝ) (hc hv : EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) (l : ℝ)
    (z : EuclideanSpace ℝ ι) :
    dsrLayer (scalarAffineMap Wc Wv l) (scalarAffineMap hc hv l) ψ z =
      dsrLayer Wc hc ψ z + l • dsrFeatureDeriv Wv hv ψ z := by
  simp only [dsrLayer_apply, scalarAffineMap_apply, dsrFeatureDeriv_apply, map_add, map_smul,
    add_apply, smul_apply, smul_add]
  abel

/-- Partial derivative of `l ↦ dsrLayer (W(l)) (h(l)) ψ z` at fixed `z` equals
`dsrFeatureDeriv Wv hv ψ z` and is independent of `l`. -/
theorem hasDerivAt_dsrLayer_feature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv : Matrix ι ι ℝ) (hc hv : EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) (l : ℝ)
    (z : EuclideanSpace ℝ ι) :
    HasDerivAt
      (fun s ↦ dsrLayer (scalarAffineMap Wc Wv s) (scalarAffineMap hc hv s) ψ z)
      (dsrFeatureDeriv Wv hv ψ z) l := by
  simp_rw [dsrLayer_scalarAffineMap_eq]
  simpa using ((hasDerivAt_id l).smul_const (dsrFeatureDeriv Wv hv ψ z)).const_add
    (dsrLayer Wc hc ψ z)

private lemma hasDerivAt_dsrLayer_along_curve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv : Matrix ι ι ℝ) (hc hv : EuclideanSpace ℝ ι) {ψ : ℝ → ℝ}
    {zStar : ℝ → EuclideanSpace ℝ ι} {dz : EuclideanSpace ℝ ι} {l : ℝ}
    (hz : HasDerivAt zStar dz l) (hψ : ∀ i : ι, DifferentiableAt ℝ ψ ((zStar l).ofLp i)) :
    HasDerivAt
      (fun s ↦ dsrLayer (scalarAffineMap Wc Wv s) (scalarAffineMap hc hv s) ψ (zStar s))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (affineDsrJacobian Wc Wv ψ l (zStar l)) dz +
        dsrFeatureDeriv Wv hv ψ (zStar l)) l := by
  simp_rw [dsrLayer_scalarAffineMap_eq]
  have hbase : HasDerivAt (fun s ↦ dsrLayer Wc hc ψ (zStar s))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (dsrJacobian Wc ψ (zStar l)) dz) l :=
    HasFDerivAt.comp_hasDerivAt l (hasFDerivAt_dsrLayer Wc hc hψ) hz
  have hvar_z : HasDerivAt (fun s ↦ dsrFeatureDeriv Wv hv ψ (zStar s))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (dsrJacobian Wv ψ (zStar l)) dz) l :=
    HasFDerivAt.comp_hasDerivAt l (hasFDerivAt_dsrLayer Wv hv hψ) hz
  have hsmul : HasDerivAt (fun s ↦ s • dsrFeatureDeriv Wv hv ψ (zStar s))
      (l • Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (dsrJacobian Wv ψ (zStar l)) dz +
        (1 : ℝ) • dsrFeatureDeriv Wv hv ψ (zStar l)) l :=
    (hasDerivAt_id l).smul hvar_z
  refine (hbase.add hsmul).congr_deriv ?_
  rw [affineDsrJacobian_eq_add_smul, map_add, map_smul]
  simp only [add_apply, smul_apply, one_smul]
  abel

/-- **Discrete-time RNN fixed-point implicit derivative**: along any
differentiable fixed-point curve `z*(s) = F_θ(z*(s), s)` with `I - J(l)` invertible,
`dz*/dl = (I - J(l))⁻¹ (∂F_θ/∂l|_{z*(l)})`. -/
theorem hasDerivAt_rnn_fixedPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv : Matrix ι ι ℝ) (hc hv : EuclideanSpace ℝ ι) {ψ : ℝ → ℝ}
    {zStar : ℝ → EuclideanSpace ℝ ι} {dz : EuclideanSpace ℝ ι} {l : ℝ}
    (hfp : ∀ᶠ s in 𝓝 l,
      dsrLayer (scalarAffineMap Wc Wv s) (scalarAffineMap hc hv s) ψ (zStar s) = zStar s)
    (hz : HasDerivAt zStar dz l)
    (hψ : ∀ i : ι, DifferentiableAt ℝ ψ ((zStar l).ofLp i))
    (hinv : IsUnit (1 - affineDsrJacobian Wc Wv ψ l (zStar l))) :
    dz = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (1 - affineDsrJacobian Wc Wv ψ l (zStar l))⁻¹
      (dsrFeatureDeriv Wv hv ψ (zStar l)) := by
  set J := affineDsrJacobian Wc Wv ψ l (zStar l)
  have hfp_eq : zStar =ᶠ[𝓝 l]
      fun s ↦ dsrLayer (scalarAffineMap Wc Wv s) (scalarAffineMap hc hv s) ψ (zStar s) :=
    hfp.mono fun _ hs ↦ hs.symm
  have hlhs := (hasDerivAt_dsrLayer_along_curve Wc Wv hc hv hz hψ).congr_of_eventuallyEq hfp_eq
  have heq : dz =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J dz + dsrFeatureDeriv Wv hv ψ (zStar l) :=
    hz.unique hlhs
  have hsub :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (1 - J) dz =
        dsrFeatureDeriv Wv hv ψ (zStar l) := by
    rw [map_sub, map_one, sub_apply, one_apply_eq_self]
    exact sub_eq_of_eq_add' heq
  calc
    dz = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) ((1 - J)⁻¹ * (1 - J)) dz := by
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv), map_one,
        one_apply_eq_self]
    _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (1 - J)⁻¹
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (1 - J) dz) := by
      rw [map_mul, mul_apply_eq_comp]
    _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (1 - J)⁻¹
          (dsrFeatureDeriv Wv hv ψ (zStar l)) := by
      rw [hsub]

/-- **Continuous-time Neural ODE equilibrium implicit derivative**: along
any differentiable equilibrium curve `0 = f_θ(z*(s), s)` with `J(l)` invertible,
`dz*/dl = -J(l)⁻¹ (∂f_θ/∂l|_{z*(l)})`. -/
theorem hasDerivAt_node_equilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv : Matrix ι ι ℝ) (hc hv : EuclideanSpace ℝ ι) {ψ : ℝ → ℝ}
    {zStar : ℝ → EuclideanSpace ℝ ι} {dz : EuclideanSpace ℝ ι} {l : ℝ}
    (heq0 : ∀ᶠ s in 𝓝 l,
      dsrLayer (scalarAffineMap Wc Wv s) (scalarAffineMap hc hv s) ψ (zStar s) = 0)
    (hz : HasDerivAt zStar dz l)
    (hψ : ∀ i : ι, DifferentiableAt ℝ ψ ((zStar l).ofLp i))
    (hinv : IsUnit (affineDsrJacobian Wc Wv ψ l (zStar l))) :
    dz = -Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (affineDsrJacobian Wc Wv ψ l (zStar l))⁻¹
      (dsrFeatureDeriv Wv hv ψ (zStar l)) := by
  set J := affineDsrJacobian Wc Wv ψ l (zStar l)
  have heq0' : (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ ι)) =ᶠ[𝓝 l]
      fun s ↦ dsrLayer (scalarAffineMap Wc Wv s) (scalarAffineMap hc hv s) ψ (zStar s) :=
    heq0.mono fun _ hs ↦ hs.symm
  have hlhs := (hasDerivAt_dsrLayer_along_curve Wc Wv hc hv hz hψ).congr_of_eventuallyEq heq0'
  have hzero : 0 =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J dz + dsrFeatureDeriv Wv hv ψ (zStar l) :=
    (hasDerivAt_const l (0 : EuclideanSpace ℝ ι)).unique hlhs
  have hJdz : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J dz =
      -dsrFeatureDeriv Wv hv ψ (zStar l) :=
    eq_neg_of_add_eq_zero_left hzero.symm
  calc
    dz = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (J⁻¹ * J) dz := by
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv), map_one,
        one_apply_eq_self]
    _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J⁻¹
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J dz) := by
      rw [map_mul, mul_apply_eq_comp]
    _ = -Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J⁻¹
          (dsrFeatureDeriv Wv hv ψ (zStar l)) := by
      rw [hJdz, map_neg]

end HierarchicalDSR

end Papers.arxiv_2606_22969
