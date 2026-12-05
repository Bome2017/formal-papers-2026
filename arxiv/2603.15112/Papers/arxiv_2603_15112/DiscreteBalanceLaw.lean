module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Generalized Tadmor Conditions and Structure-Preserving
   Numerical Fluxes for the Compressible Flow of Real Gases", arXiv:2603.15112 (v1),
   https://arxiv.org/abs/2603.15112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15112.Defs
public import Papers.arxiv_2603_15112.DifferentialCompatibility

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Discrete Entropy Conservation and Generalized Tadmor Balance Laws

Semi-discrete two-point identities, classical Tadmor entropy conservation and its bridge to
`NumericalAnalysis.SummationByParts.IsEntropyConservativeFlux`, numerical work terms and weak
discrete null-consistency, the generalized Tadmor discrete balance law, and periodic finite-volume
total conservation under standard Lean axioms (`arXiv:2603.15112v1`).

## Main declarations

- `avg_eq_arithmeticMeanFlux`, `avg_comm`, `avg_self`, `jump_self`, `jump_symm`,
  `avg_sub_half_jump`, `avg_add_half_jump`, `half_jump_add_half_jump`, `jump_mul`, `jump_inner`.
- `satisfiesTadmorCondition_iff_isEntropyConservativeFlux`,
  `isConsistentFlux_numericalSecondaryFlux`, `isSymmetricFlux_numericalSecondaryFlux`,
  `generalizedTadmorSet`, `generalizedTadmorSet_nonempty_iff`,
  `forall_generalizedTadmorSet_nonempty_iff`, `tadmorHyperplane_nonempty`.
- `factoredWorkTerm`, `isAntiSymmetricFlux_factoredWorkTerm`,
  `isConsistentWorkTerm_factoredWorkTerm`, `tendsto_workTerm_finiteDiff`,
  `isAntiSymmetricFlux_of_generalized_dual`, `jump_eq_workTerm_of_jump_gradient_eq_zero`,
  `satisfiesGeneralizedTadmor_toSecondaryStructure_iff`.
- `discrete_balance_law_of_primal_compat`, `discrete_entropy_conservation_of_primal_compat`,
  `discrete_entropy_conservation_of_tadmor`, `discrete_balance_law`.
- `periodicGridIndex`, `IsPeriodicGrid`, `discreteTotalQuantity`, `periodic_flux_diff_sum_eq_zero`,
  `periodic_total_balance_law`, `periodic_total_entropy_conservation`,
  `periodic_total_secondary_conservation`.

## Source correspondence

- `shortened_sections/discrete.tex`: Sections 3.1-3.3.
- `shortened_sections/fluxes.tex`: discrete product rule `\label{eq:discprod}`.
- `shortened_appendix/dual_entropy_cons_proof.tex`: `\label{app:ddual}`.
- `shortened_sections/experiments.tex`: Section 5.2 periodic total entropy and kinetic energy
  conservation.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15112

open NumericalAnalysis.SummationByParts
open scoped InnerProductSpace Matrix Topology

section TwoPointIdentities

variable {α β : Type*}

/-- The two-point average `avg` coincides with upstream `arithmeticMeanFlux`. -/
theorem avg_eq_arithmeticMeanFlux [AddCommMonoid β] [Module ℝ β] (g : α → β) (u v : α) :
    avg g u v = arithmeticMeanFlux g u v := by
  rw [avg_apply, arithmeticMeanFlux_apply, add_comm]

/-- Symmetry of the two-point arithmetic average: `ḡ(u, v) = ḡ(v, u)`. -/
theorem avg_comm [AddCommMonoid β] [Module ℝ β] (g : α → β) (u v : α) :
    avg g u v = avg g v u := by rw [avg_apply, avg_apply, add_comm]

/-- Consistency of the two-point arithmetic average on the diagonal: `ḡ(u, u) = g(u)`. -/
theorem avg_self [AddCommMonoid β] [Module ℝ β] (g : α → β) (u : α) : avg g u u = g u := by
  rw [avg_apply, ← two_smul ℝ (g u), smul_smul]; norm_num

/-- The two-point jump vanishes on the diagonal: `Δg(u, u) = 0`. -/
theorem jump_self [AddGroup β] (g : α → β) (u : α) : jump g u u = 0 := by
  rw [jump_apply, sub_self]

/-- Anti-symmetry of the two-point jump operator: `Δg(v, u) = -Δg(u, v)`. -/
theorem jump_symm [AddGroup β] (g : α → β) (u v : α) : jump g v u = -jump g u v := by
  rw [jump_apply, jump_apply, neg_sub]

/-- Right-face identity `ḡ(u, v) - (1/2) Δg(u, v) = g(u)`. -/
theorem avg_sub_half_jump [AddCommGroup β] [Module ℝ β] (g : α → β) (u v : α) :
    avg g u v - (2⁻¹ : ℝ) • jump g u v = g u := by
  rw [avg_apply, jump_apply, ← smul_sub, show g v + g u - (g v - g u) = (2 : ℝ) • g u by
    rw [two_smul]; abel, smul_smul]; norm_num

/-- Left-face identity `ḡ(w, u) + (1/2) Δg(w, u) = g(u)`. -/
theorem avg_add_half_jump [AddCommGroup β] [Module ℝ β] (g : α → β) (w u : α) :
    avg g w u + (2⁻¹ : ℝ) • jump g w u = g u := by
  rw [avg_apply, jump_apply, ← smul_add, show g u + g w + (g u - g w) = (2 : ℝ) • g u by
    rw [two_smul]; abel, smul_smul]; norm_num

/-- Identity `(1/2) Δg(u, v) + (1/2) Δg(w, u) = ḡ(u, v) - ḡ(w, u)`. -/
theorem half_jump_add_half_jump [AddCommGroup β] [Module ℝ β] (g : α → β) (w u v : α) :
    (2⁻¹ : ℝ) • jump g u v + (2⁻¹ : ℝ) • jump g w u = avg g u v - avg g w u := by
  rw [avg_apply, avg_apply, jump_apply, jump_apply, ← smul_add, ← smul_sub]; congr 1; abel

/-- Discrete product rule `Δ(ab)(u, v) = b̄(u, v) Δa(u, v) + ā(u, v) Δb(u, v)`. -/
theorem jump_mul (a b : α → ℝ) (u v : α) :
    jump (fun x ↦ a x * b x) u v = avg b u v * jump a u v + avg a u v * jump b u v := by
  simp only [jump_apply, avg_apply, smul_eq_mul]; ring

/-- Discrete product rule `Δ⟨a, b⟩(u, v) = ⟨ā(u, v), Δb(u, v)⟩ + ⟨Δa(u, v), b̄(u, v)⟩`. -/
theorem jump_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : α → E) (u v : α) :
    jump (fun x ↦ ⟪a x, b x⟫_ℝ) u v =
      ⟪avg a u v, jump b u v⟫_ℝ + ⟪jump a u v, avg b u v⟫_ℝ := by
  simp only [jump_apply, avg_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, conj_trivial]; ring

end TwoPointIdentities

section ClassicalTadmorAndBalanceLaw

variable {d n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {fh1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {fh : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {q s psi cq Gq : EuclideanSpace ℝ (Fin n) → ℝ}
  {W1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {Fqh Fsh W : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {Δx : Fin d → ℝ} {tf t : ℝ}
  {uGrid : GridIndex d → ℝ → EuclideanSpace ℝ (Fin n)} {I : GridIndex d}

private theorem inner_eq_dot (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = EuclideanSpace.equiv (Fin n) ℝ x ⬝ᵥ EuclideanSpace.equiv (Fin n) ℝ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

/-- Exact equivalence between `SatisfiesTadmorCondition` on `EuclideanSpace ℝ (Fin n)` and
upstream `NumericalAnalysis.SummationByParts.IsEntropyConservativeFlux` via
`EuclideanSpace.equiv (Fin n) ℝ`. -/
theorem satisfiesTadmorCondition_iff_isEntropyConservativeFlux (E : EntropyPair U f) (j : Fin d)
    (fh1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    let e := EuclideanSpace.equiv (Fin n) ℝ
    SatisfiesTadmorCondition U f E j fh1 ↔
      IsEntropyConservativeFlux (e '' U) (fun x ↦ e (f j (e.symm x)))
        (fun x ↦ E.F j (e.symm x)) (fun x ↦ e (gradient E.s (e.symm x)))
        (fun x y ↦ e (fh1 (e.symm x) (e.symm y))) := by
  dsimp only; set e := EuclideanSpace.equiv (Fin n) ℝ
  rw [satisfiesTadmorCondition_iff, isEntropyConservativeFlux_iff, isConsistentFlux_iff,
    isConsistentFlux_iff, isSymmetricFlux_iff, isSymmetricFlux_iff]
  have hpot : ∀ u, fluxPotential (fun x ↦ e (f j (e.symm x))) (fun x ↦ E.F j (e.symm x))
      (fun x ↦ e (gradient E.s (e.symm x))) (e u) = entropyFluxPotential E.s f E.F j u :=
    fun u ↦ by
      rw [fluxPotential_apply, entropyFluxPotential_apply, e.symm_apply_apply, inner_eq_dot]
  have hdot : ∀ u v, (e (gradient E.s u) - e (gradient E.s v)) ⬝ᵥ e (fh1 u v) =
      -(e (fh1 u v) ⬝ᵥ (e (gradient E.s v) - e (gradient E.s u))) := fun _ _ ↦ by
    rw [dotProduct_comm, ← dotProduct_neg, neg_sub]
  refine ⟨fun ⟨hsym, hcons, htad⟩ ↦ ⟨by rintro _ ⟨u, hu, rfl⟩; simp [hcons u hu],
      by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; simp [hsym u hu v hv],
      by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
         have h := htad u hu v hv
         rw [jump_apply, jump_apply, inner_eq_dot, map_sub] at h
         rw [hpot u, hpot v, e.symm_apply_apply, e.symm_apply_apply, hdot u v, ← h, neg_sub]⟩,
    fun ⟨hcons, hsym, htad⟩ ↦
      ⟨fun u hu v hv ↦ e.injective (by simpa using hsym (e u) ⟨u, hu, rfl⟩ (e v) ⟨v, hv, rfl⟩),
       fun u hu ↦ e.injective (by simpa using hcons (e u) ⟨u, hu, rfl⟩), fun u hu v hv ↦ by
         have h := htad (e u) ⟨u, hu, rfl⟩ (e v) ⟨v, hv, rfl⟩
         rw [hpot u, hpot v, e.symm_apply_apply, e.symm_apply_apply, hdot u v] at h
         rw [jump_apply, jump_apply, inner_eq_dot, map_sub]; linarith⟩⟩

/-- Consistency of `numericalSecondaryFlux` with `Fq j` on `U` when `fh1` is consistent with
`f j`. -/
theorem isConsistentFlux_numericalSecondaryFlux (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Fq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin d) (hcons : IsConsistentFlux U (f j) fh1) :
    IsConsistentFlux U (Fq j) (numericalSecondaryFlux q (fluxResidual q f Fq j) fh1) :=
  fun u hu ↦ by
    rw [numericalSecondaryFlux_apply, avg_self, avg_self, hcons u hu, fluxResidual_apply]; ring

/-- Symmetry of `numericalSecondaryFlux` on `U` when `fh1` is symmetric on `U`. -/
theorem isSymmetricFlux_numericalSecondaryFlux (q psi : EuclideanSpace ℝ (Fin n) → ℝ)
    (hsym : IsSymmetricFlux U fh1) :
    IsSymmetricFlux U (numericalSecondaryFlux q psi fh1) := fun u hu v hv ↦ by
  rw [numericalSecondaryFlux_apply, numericalSecondaryFlux_apply, avg_comm (gradient q) u v,
    avg_comm psi u v, hsym u hu v hv]

/-- Solution set `P_q^j(u, v) = {w | Δψ(u, v) - ⟨w, Δ(∇q)(u, v)⟩ = W(u, v)}` of the discrete
generalized dual compatibility equation. -/
def generalizedTadmorSet (q psi : EuclideanSpace ℝ (Fin n) → ℝ)
    (W1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | jump psi u v - ⟪w, jump (gradient q) u v⟫_ℝ = W1 u v}

@[simp, grind =]
theorem mem_generalizedTadmorSet (q psi : EuclideanSpace ℝ (Fin n) → ℝ)
    (W1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    w ∈ generalizedTadmorSet q psi W1 u v ↔
      jump psi u v - ⟪w, jump (gradient q) u v⟫_ℝ = W1 u v := by rfl

/-- Pointwise non-emptiness characterization of `generalizedTadmorSet`. -/
theorem generalizedTadmorSet_nonempty_iff (q psi : EuclideanSpace ℝ (Fin n) → ℝ)
    (W1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (generalizedTadmorSet q psi W1 u v).Nonempty ↔
      (jump (gradient q) u v = 0 → jump psi u v = W1 u v) := by
  refine ⟨fun ⟨w, hw⟩ hz ↦ by rwa [mem_generalizedTadmorSet, hz, inner_zero_right, sub_zero] at hw,
    fun hnull ↦ ?_⟩
  by_cases hz : jump (gradient q) u v = 0
  · exact ⟨0, by rw [mem_generalizedTadmorSet, hz, inner_zero_right, sub_zero]; exact hnull hz⟩
  · set ξ := jump (gradient q) u v
    refine ⟨((jump psi u v - W1 u v) / ‖ξ‖ ^ 2) • ξ, ?_⟩
    rw [mem_generalizedTadmorSet, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]; ring

/-- Global non-emptiness of `P_q^j(u, v)` over `U × U` is equivalent to weak discrete
null-consistency `Δ(∇q)(u, v) = 0 → Δψ(u, v) = W(u, v)`. -/
theorem forall_generalizedTadmorSet_nonempty_iff (U : Set (EuclideanSpace ℝ (Fin n)))
    (q psi : EuclideanSpace ℝ (Fin n) → ℝ)
    (W1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    (∀ u ∈ U, ∀ v ∈ U, (generalizedTadmorSet q psi W1 u v).Nonempty) ↔
      (∀ u ∈ U, ∀ v ∈ U, jump (gradient q) u v = 0 → jump psi u v = W1 u v) := by
  simp only [generalizedTadmorSet_nonempty_iff]

/-- Non-emptiness of the classical Tadmor hyperplane when `∇s` is injective on `U`. -/
theorem tadmorHyperplane_nonempty (E : EntropyPair U f) (j : Fin d)
    (hinj : Set.InjOn (gradient E.s) U) {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ U) (hv : v ∈ U) :
    {w : EuclideanSpace ℝ (Fin n) |
      jump (entropyFluxPotential E.s f E.F j) u v -
        ⟪w, jump (gradient E.s) u v⟫_ℝ = 0}.Nonempty := by
  change (generalizedTadmorSet E.s (entropyFluxPotential E.s f E.F j) 0 u v).Nonempty
  rw [generalizedTadmorSet_nonempty_iff]; intro hξ
  have huv : v = u := hinj hv hu (sub_eq_zero.mp ((jump_apply ..).symm.trans hξ))
  subst huv; rw [jump_self]; rfl

private theorem partialTimeWithin_comp_eq_inner_gradient {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (htf : 0 < tf) (ht : t ∈ Set.Icc 0 tf)
    (hq : DifferentiableAt ℝ q (u t)) (hu : DifferentiableWithinAt ℝ u (Set.Icc 0 tf) t) :
    partialTimeWithin tf (fun τ ↦ q (u τ)) t = ⟪gradient q (u t), partialTimeWithin tf u t⟫_ℝ := by
  rw [partialTimeWithin_apply, partialTimeWithin_apply]
  change derivWithin (q ∘ u) (Set.Icc 0 tf) t = _
  rw [(HasFDerivAt.comp_hasDerivWithinAt t hq.hasGradientAt hu.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc htf t ht), InnerProductSpace.toDual_apply_apply]

private theorem discrete_generalized_primal_of_dual (w u v : EuclideanSpace ℝ (Fin n))
    (hpos : jump psi u v - ⟪fh1 u v, jump (gradient q) u v⟫_ℝ = W1 u v)
    (hneg : jump psi w u - ⟪fh1 w u, jump (gradient q) w u⟫_ℝ = W1 w u) :
    ⟪gradient q u, fh1 u v - fh1 w u⟫_ℝ =
      numericalSecondaryFlux q psi fh1 u v - numericalSecondaryFlux q psi fh1 w u +
        (1 / 2 : ℝ) * W1 u v + (1 / 2 : ℝ) * W1 w u := by
  have h1 : ⟪gradient q u, fh1 u v⟫_ℝ =
      ⟪avg (gradient q) u v, fh1 u v⟫_ℝ - (2⁻¹ : ℝ) * ⟪fh1 u v, jump (gradient q) u v⟫_ℝ := by
    conv_lhs => rw [← avg_sub_half_jump (gradient q) u v]
    rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_comm (jump (gradient q) u v)]
  have h2 : ⟪gradient q u, fh1 w u⟫_ℝ =
      ⟪avg (gradient q) w u, fh1 w u⟫_ℝ + (2⁻¹ : ℝ) * ⟪fh1 w u, jump (gradient q) w u⟫_ℝ := by
    conv_lhs => rw [← avg_add_half_jump (gradient q) w u]
    rw [inner_add_left, inner_smul_left, conj_trivial, real_inner_comm (jump (gradient q) w u)]
  have h3 : avg psi u v - avg psi w u = (2⁻¹ : ℝ) * jump psi u v + (2⁻¹ : ℝ) * jump psi w u := by
    simpa [smul_eq_mul] using (half_jump_add_half_jump psi w u v).symm
  rw [inner_sub_right, h1, h2, numericalSecondaryFlux_apply, numericalSecondaryFlux_apply]; linarith

/-- Any anti-symmetric two-point numerical work term vanishes on the diagonal of `V`. -/
theorem IsAntiSymmetricFlux.diag_zero {α β : Type*} [AddCommGroup β] [Module ℝ β]
    {V : Set α} {W : α → α → β} (hanti : IsAntiSymmetricFlux V W) {u : α} (hu : u ∈ V) :
    W u u = 0 :=
  (smul_eq_zero.mp (by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr ((isAntiSymmetricFlux_iff V W).mp hanti u hu u hu)
    : (2 : ℝ) • W u u = 0)).resolve_left two_ne_zero

/-- Factored two-point numerical work term `c_h(u, v) ΔG_q(u, v)`. -/
def factoredWorkTerm {α : Type*} (ch : α → α → ℝ) (Gq : α → ℝ) (u v : α) : ℝ :=
  ch u v * jump Gq u v

@[simp, grind =]
theorem factoredWorkTerm_apply {α : Type*} (ch : α → α → ℝ) (Gq : α → ℝ) (u v : α) :
    factoredWorkTerm ch Gq u v = ch u v * jump Gq u v := by rfl

/-- A factored work term `c_h(u, v) ΔG_q(u, v)` with symmetric `c_h` is anti-symmetric on `V`. -/
theorem isAntiSymmetricFlux_factoredWorkTerm {α : Type*} {V : Set α}
    {ch : α → α → ℝ} (Gq : α → ℝ) (hsym : IsSymmetricFlux V ch) :
    IsAntiSymmetricFlux V (factoredWorkTerm ch Gq) :=
  (isAntiSymmetricFlux_iff ..).mpr fun u hu v hv ↦ by
    rw [factoredWorkTerm_apply, factoredWorkTerm_apply, hsym u hu v hv, jump_symm, mul_neg]

/-- Consistency of the factored work term `c_h(u, v) ΔG_q(u, v)` on an open set `U`. -/
theorem isConsistentWorkTerm_factoredWorkTerm (hU : IsOpen U)
    {ch : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcons : IsConsistentFlux U cq ch) (hcont : ∀ u ∈ U, ContinuousAt (ch u) u)
    (hGq : DifferentiableOn ℝ Gq U) :
    IsConsistentWorkTerm U cq Gq (factoredWorkTerm ch Gq) := by
  rw [isConsistentWorkTerm_iff]; intro u hu
  have hGqu : HasFDerivAt Gq (fderiv ℝ Gq u) u :=
    (hGq.differentiableAt (hU.mem_nhds hu)).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO]
  have h1 : (fun v ↦ ch u v - ch u u) =o[𝓝 u] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]; simpa using (hcont u hu).sub_const (ch u u)
  have ht1 : (fun v ↦ (ch u v - ch u u) * (Gq v - Gq u)) =o[𝓝 u] (fun v ↦ v - u) :=
    (h1.smul_isBigO hGqu.isBigO_sub).congr' (Filter.Eventually.of_forall fun _ ↦ smul_eq_mul _ _)
      (Filter.Eventually.of_forall fun _ ↦ one_smul ℝ _)
  refine (ht1.add (hGqu.isLittleO.const_mul_left (cq u))).congr'
    (Filter.Eventually.of_forall fun v ↦ ?_) Filter.EventuallyEq.rfl
  simp only [factoredWorkTerm_apply, jump_apply, smul_apply, smul_eq_mul, sub_self, mul_zero,
    sub_zero, hcons u hu]; ring

/-- Spatial finite-difference consistency of an anti-symmetric consistent numerical work term. -/
theorem tendsto_workTerm_finiteDiff {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (hanti : IsAntiSymmetricFlux U W1) (hcons : IsConsistentWorkTerm U cq Gq W1)
    (hu : DifferentiableAt ℝ u x) (hGq : DifferentiableAt ℝ Gq (u x))
    (hmem : ∀ᶠ y in 𝓝 x, u y ∈ U) :
    Filter.Tendsto (fun h : ℝ ↦ (1 / 2 : ℝ) *
        (W1 (u x) (u (x + h • EuclideanSpace.single j 1)) / h +
          W1 (u (x - h • EuclideanSpace.single j 1)) (u x) / h))
      (𝓝[≠] (0 : ℝ)) (𝓝 (cq (u x) * partialSpace j (Gq ∘ u) x)) := by
  set ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  set L : ℝ := cq (u x) * partialSpace j (Gq ∘ u) x
  have hux : u x ∈ U := hmem.self_of_nhds
  have hchain : partialSpace j (Gq ∘ u) x = fderiv ℝ Gq (u x) (fderiv ℝ u x ej) := by
    rw [partialSpace_apply, (hGq.hasFDerivAt.comp x hu.hasFDerivAt).fderiv]; rfl
  have hpath : HasDerivAt (fun h : ℝ ↦ x + h • ej) ej 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add x
  have hg : HasDerivAt (fun h : ℝ ↦ W1 (u x) (u (x + h • ej))) L 0 := by
    have hu0 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • ej) := by simpa using hu.hasFDerivAt
    have hW : HasFDerivAt (W1 (u x)) (cq (u x) • fderiv ℝ Gq (u x)) (u (x + (0 : ℝ) • ej)) := by
      simpa using (isConsistentWorkTerm_iff U cq Gq W1).mp hcons (u x) hux
    have hc := hW.comp_hasDerivAt 0 (hu0.comp_hasDerivAt 0 hpath)
    change HasDerivAt (fun h : ℝ ↦ W1 (u x) (u (x + h • ej))) _ 0 at hc
    rwa [smul_apply, smul_eq_mul, ← hchain] at hc
  have ht1 : Filter.Tendsto (fun h : ℝ ↦ W1 (u x) (u (x + h • ej)) / h) (𝓝[≠] (0 : ℝ)) (𝓝 L) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hg).congr'
      (Filter.Eventually.of_forall fun h ↦ by simp [hanti.diag_zero hux, div_eq_inv_mul])
  have hneg : Filter.Tendsto (fun h : ℝ ↦ -h) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
       by filter_upwards [self_mem_nhdsWithin] with h hh; exact neg_ne_zero.mpr hh⟩
  have hback : Filter.Tendsto (fun h : ℝ ↦ x - h • ej) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    have hc : Continuous (fun h : ℝ ↦ x - h • ej) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have ht2 :
      Filter.Tendsto (fun h : ℝ ↦ W1 (u (x - h • ej)) (u x) / h) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
    refine (ht1.comp hneg).congr' ?_
    filter_upwards [hback.eventually hmem] with h hh
    simp only [Function.comp_apply,
      show x + (-h) • ej = x - h • ej by rw [neg_smul, sub_eq_add_neg],
      (isAntiSymmetricFlux_iff U W1).mp hanti _ hh _ hux, div_neg, neg_div]
  have hsum := (ht1.add ht2).const_mul (1 / 2 : ℝ)
  rwa [show (1 / 2 : ℝ) * (L + L) = L by ring] at hsum

/-- Necessity of anti-symmetry for any work term satisfying discrete generalized dual
compatibility with a symmetric flux `fh1`. -/
theorem isAntiSymmetricFlux_of_generalized_dual (hsym : IsSymmetricFlux U fh1)
    (hdual : ∀ u ∈ U, ∀ v ∈ U, jump psi u v - ⟪fh1 u v, jump (gradient q) u v⟫_ℝ = W1 u v) :
    IsAntiSymmetricFlux U W1 :=
  (isAntiSymmetricFlux_iff ..).mpr fun u hu v hv ↦ by
    rw [← hdual u hu v hv, ← hdual v hv u hu, jump_symm psi v u, jump_symm (gradient q) v u,
      hsym u hu v hv, inner_neg_right]; ring

/-- Necessity of weak discrete null-consistency `Δ(∇q)(u, v) = 0 → Δψ(u, v) = W(u, v)` from
discrete generalized dual compatibility. -/
theorem jump_eq_workTerm_of_jump_gradient_eq_zero
    (hdual : ∀ u ∈ U, ∀ v ∈ U, jump psi u v - ⟪fh1 u v, jump (gradient q) u v⟫_ℝ = W1 u v) :
    ∀ u ∈ U, ∀ v ∈ U, jump (gradient q) u v = 0 → jump psi u v = W1 u v := fun u hu v hv hξ ↦ by
  have h := hdual u hu v hv; rwa [hξ, inner_zero_right, sub_zero] at h

/-- Reduction of the generalized Tadmor condition with zero work term to the classical Tadmor
condition when the secondary structure is an entropy pair. -/
theorem satisfiesGeneralizedTadmor_toSecondaryStructure_iff (E : EntropyPair U f) (j : Fin d)
    (fh1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    SatisfiesGeneralizedTadmor U f E.toSecondaryStructure j fh1 0 ↔
      SatisfiesTadmorCondition U f E j fh1 := by
  rw [satisfiesGeneralizedTadmor_iff, satisfiesTadmorCondition_iff,
    satisfiesWeakDiscreteNullConsistency_iff, isAntiSymmetricFlux_iff, isConsistentWorkTerm_iff]
  refine ⟨fun ⟨hsym, hcons, _, hdual⟩ ↦ ⟨hsym, hcons, fun u hu v hv ↦
    by simpa [entropyFluxPotential_apply, fluxResidual_apply, sub_eq_zero] using hdual u hu v hv⟩,
    fun ⟨hsym, hcons, htad⟩ ↦ ⟨hsym, hcons, ⟨fun _ _ _ _ ↦ by simp, fun u _ ↦ ?_,
      fun u hu v hv hξ ↦ ?_⟩, fun u hu v hv ↦
      by simpa [entropyFluxPotential_apply, fluxResidual_apply, sub_eq_zero] using htad u hu v hv⟩⟩
  · simp only [E.toSecondaryStructure_cq, Pi.zero_apply, zero_smul]; exact hasFDerivAt_zero u
  · have h := htad u hu v hv
    rw [E.toSecondaryStructure_q] at hξ
    rw [hξ, inner_zero_right] at h
    simpa [entropyFluxPotential_apply, fluxResidual_apply] using h

/-- Discrete generalized primal compatibility implies the semi-discrete secondary balance law. -/
theorem discrete_balance_law_of_primal_compat (hq : DifferentiableAt ℝ q (uGrid I t))
    (htf : 0 < tf) (ht : t ∈ Set.Icc 0 tf)
    (huDiff : DifferentiableWithinAt ℝ (uGrid I) (Set.Icc 0 tf) t)
    (hscheme : SatisfiesSemiDiscreteSchemeAt Δx fh tf uGrid I t)
    (hprimal : ∀ j : Fin d, ⟪gradient q (uGrid I t),
        fh j (uGrid I t) (uGrid (I + gridUnit j) t) -
          fh j (uGrid (I - gridUnit j) t) (uGrid I t)⟫_ℝ =
      Fqh j (uGrid I t) (uGrid (I + gridUnit j) t) - Fqh j (uGrid (I - gridUnit j) t) (uGrid I t) +
        (1 / 2 : ℝ) * W j (uGrid I t) (uGrid (I + gridUnit j) t) +
        (1 / 2 : ℝ) * W j (uGrid (I - gridUnit j) t) (uGrid I t)) :
    SatisfiesDiscreteBalanceLawAt q Δx Fqh W tf uGrid I t := by
  rw [satisfiesDiscreteBalanceLawAt_iff, partialTimeWithin_comp_eq_inner_gradient htf ht hq huDiff]
  have h0 : ⟪gradient q (uGrid I t), partialTimeWithin tf (uGrid I) t +
      ∑ j : Fin d, (1 / Δx j) • (fh j (uGrid I t) (uGrid (I + gridUnit j) t) -
        fh j (uGrid (I - gridUnit j) t) (uGrid I t))⟫_ℝ = 0 := by
    rw [(satisfiesSemiDiscreteSchemeAt_iff ..).mp hscheme, inner_zero_right]
  rw [inner_add_right, inner_sum] at h0
  rw [show ∑ j : Fin d, ⟪gradient q (uGrid I t), (1 / Δx j) •
        (fh j (uGrid I t) (uGrid (I + gridUnit j) t) -
          fh j (uGrid (I - gridUnit j) t) (uGrid I t))⟫_ℝ =
      ∑ j : Fin d, (1 / Δx j) * (Fqh j (uGrid I t) (uGrid (I + gridUnit j) t) -
          Fqh j (uGrid (I - gridUnit j) t) (uGrid I t)) +
        ∑ j : Fin d, (1 / 2 : ℝ) * (W j (uGrid I t) (uGrid (I + gridUnit j) t) / Δx j +
          W j (uGrid (I - gridUnit j) t) (uGrid I t) / Δx j) by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_right, hprimal j]; ring, ← add_assoc] at h0
  exact h0

/-- Discrete primal entropy compatibility implies semi-discrete local entropy conservation. -/
theorem discrete_entropy_conservation_of_primal_compat (hU : IsOpen U) (E : EntropyPair U f)
    (htf : 0 < tf) (ht : t ∈ Set.Icc 0 tf)
    (huDiff : DifferentiableWithinAt ℝ (uGrid I) (Set.Icc 0 tf) t) (huMem : uGrid I t ∈ U)
    (hscheme : SatisfiesSemiDiscreteSchemeAt Δx fh tf uGrid I t)
    (hprimal : ∀ j : Fin d, ⟪gradient E.s (uGrid I t),
        fh j (uGrid I t) (uGrid (I + gridUnit j) t) -
          fh j (uGrid (I - gridUnit j) t) (uGrid I t)⟫_ℝ =
      Fsh j (uGrid I t) (uGrid (I + gridUnit j) t) -
        Fsh j (uGrid (I - gridUnit j) t) (uGrid I t)) :
    SatisfiesDiscreteEntropyConservationAt E.s Δx Fsh tf uGrid I t := by
  have hs := (E.contDiffOn_s.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds huMem)
  have h := discrete_balance_law_of_primal_compat (Fqh := Fsh) (W := 0) hs htf ht huDiff hscheme
    fun j ↦ by simpa using hprimal j
  rw [satisfiesDiscreteEntropyConservationAt_iff]
  simpa using (satisfiesDiscreteBalanceLawAt_iff ..).mp h

/-- A semi-discrete scheme whose numerical fluxes satisfy the classical Tadmor condition
satisfies the semi-discrete local entropy conservation law. -/
theorem discrete_entropy_conservation_of_tadmor (hU : IsOpen U) (E : EntropyPair U f)
    (htf : 0 < tf) (ht : t ∈ Set.Icc 0 tf)
    (htad : ∀ j : Fin d, SatisfiesTadmorCondition U f E j (fh j))
    (huDiff : DifferentiableWithinAt ℝ (uGrid I) (Set.Icc 0 tf) t) (huMem : uGrid I t ∈ U)
    (huNbr : ∀ j : Fin d, uGrid (I + gridUnit j) t ∈ U ∧ uGrid (I - gridUnit j) t ∈ U)
    (hscheme : SatisfiesSemiDiscreteSchemeAt Δx fh tf uGrid I t) :
    SatisfiesDiscreteEntropyConservationAt E.s Δx
      (fun j ↦ numericalSecondaryFlux E.s (entropyFluxPotential E.s f E.F j) (fh j))
      tf uGrid I t :=
  discrete_entropy_conservation_of_primal_compat hU E htf ht huDiff huMem hscheme fun j ↦ by
    have hdual := ((satisfiesTadmorCondition_iff U f E j (fh j)).mp (htad j)).2.2
    simpa using discrete_generalized_primal_of_dual (q := E.s)
      (psi := entropyFluxPotential E.s f E.F j) (fh1 := fh j) (W1 := 0)
      (uGrid (I - gridUnit j) t) (uGrid I t) (uGrid (I + gridUnit j) t)
      (sub_eq_zero.mpr (hdual _ huMem _ (huNbr j).1))
      (sub_eq_zero.mpr (hdual _ (huNbr j).2 _ huMem))

/-- Discrete balance law: if `fh j` satisfy the generalized Tadmor condition for `S` with work
terms `W j`, then the numerical secondary fluxes are consistent and symmetric on `U`, and every
semi-discrete solution satisfies the local discrete secondary balance law. -/
theorem discrete_balance_law (hU : IsOpen U) (S : SecondaryStructure U f)
    (hgt : ∀ j : Fin d, SatisfiesGeneralizedTadmor U f S j (fh j) (W j)) :
    let Fqh := fun j ↦ numericalSecondaryFlux S.q (fluxResidual S.q f S.Fq j) (fh j)
    (∀ j : Fin d, IsConsistentFlux U (S.Fq j) (Fqh j)) ∧
      (∀ j : Fin d, IsSymmetricFlux U (Fqh j)) ∧
      (∀ {Δx : Fin d → ℝ} {tf : ℝ} {uGrid : GridIndex d → ℝ → EuclideanSpace ℝ (Fin n)}
        {I : GridIndex d} {t : ℝ}, 0 < tf → t ∈ Set.Icc 0 tf →
        DifferentiableWithinAt ℝ (uGrid I) (Set.Icc 0 tf) t → uGrid I t ∈ U →
        (∀ j : Fin d, uGrid (I + gridUnit j) t ∈ U ∧ uGrid (I - gridUnit j) t ∈ U) →
        SatisfiesSemiDiscreteSchemeAt Δx fh tf uGrid I t →
        SatisfiesDiscreteBalanceLawAt S.q Δx Fqh W tf uGrid I t) :=
  ⟨fun j ↦ isConsistentFlux_numericalSecondaryFlux S.q S.Fq j
      ((satisfiesGeneralizedTadmor_iff ..).mp (hgt j)).2.1,
   fun j ↦ isSymmetricFlux_numericalSecondaryFlux S.q (fluxResidual S.q f S.Fq j)
      ((satisfiesGeneralizedTadmor_iff ..).mp (hgt j)).1,
   fun {Δx tf uGrid I t} htf ht huDiff huMem huNbr hscheme ↦
      discrete_balance_law_of_primal_compat
        ((S.contDiffOn_q.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds huMem))
        htf ht huDiff hscheme fun j ↦
        have hdual := ((satisfiesGeneralizedTadmor_iff ..).mp (hgt j)).2.2.2
        discrete_generalized_primal_of_dual (q := S.q) (psi := fluxResidual S.q f S.Fq j)
          (fh1 := fh j) (W1 := W j)
          (uGrid (I - gridUnit j) t) (uGrid I t) (uGrid (I + gridUnit j) t)
          (hdual _ huMem _ (huNbr j).1) (hdual _ (huNbr j).2 _ huMem)⟩

/-- Embedding of a finite periodic cell index `I : ∀ j : Fin d, Fin (N j)` into `GridIndex d`. -/
def periodicGridIndex {N : Fin d → ℕ} (I : ∀ j : Fin d, Fin (N j)) : GridIndex d :=
  fun j ↦ (I j : ℤ)

@[simp, grind =]
theorem periodicGridIndex_apply {N : Fin d → ℕ} (I : ∀ j : Fin d, Fin (N j)) (j : Fin d) :
    periodicGridIndex I j = (I j : ℤ) := by rfl

/-- Spatial periodicity of a grid field on a `d`-dimensional mesh of cell counts `N`. -/
def IsPeriodicGrid {α : Type*} (N : Fin d → ℕ) (u : GridIndex d → α) : Prop :=
  ∀ j : Fin d, ∀ I : GridIndex d, u (I + (N j : ℤ) • gridUnit j) = u I

@[simp, grind =]
theorem isPeriodicGrid_iff {α : Type*} (N : Fin d → ℕ) (u : GridIndex d → α) :
    IsPeriodicGrid N u ↔
      ∀ j : Fin d, ∀ I : GridIndex d, u (I + (N j : ℤ) • gridUnit j) = u I := by rfl

/-- Discrete total quantity `∑_I q(u_I(t)) ∏_j Δx_j` over a periodic finite-volume mesh. -/
def discreteTotalQuantity (q : EuclideanSpace ℝ (Fin n) → ℝ) (N : Fin d → ℕ) (Δx : Fin d → ℝ)
    (uGrid : GridIndex d → ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∑ I : (∀ k : Fin d, Fin (N k)), q (uGrid (periodicGridIndex I) t) * ∏ k : Fin d, Δx k

@[simp, grind =]
theorem discreteTotalQuantity_apply (q : EuclideanSpace ℝ (Fin n) → ℝ) (N : Fin d → ℕ)
    (Δx : Fin d → ℝ) (uGrid : GridIndex d → ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    discreteTotalQuantity q N Δx uGrid t =
      ∑ I : (∀ k : Fin d, Fin (N k)), q (uGrid (periodicGridIndex I) t) * ∏ k : Fin d, Δx k := by
  rfl

private theorem periodic_backward_sum_eq_forward_sum {α : Type*}
    (N : Fin d → ℕ) (hN : ∀ k, 0 < N k) (j : Fin d)
    (u : GridIndex d → α) (hper : IsPeriodicGrid N u) (F : α → α → ℝ) :
    ∑ I : (∀ k : Fin d, Fin (N k)), F (u (periodicGridIndex I - gridUnit j))
      (u (periodicGridIndex I)) =
    ∑ I : (∀ k : Fin d, Fin (N k)), F (u (periodicGridIndex I))
      (u (periodicGridIndex I + gridUnit j)) := by
  classical
  let e := Equiv.piSplitAt j (fun k : Fin d ↦ Fin (N k))
  rw [← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun rest _ ↦ ?_
  let idx (z : ℤ) : GridIndex d :=
    Function.update (fun k ↦ if h : k = j then 0 else (rest ⟨k, h⟩ : ℤ)) j z
  have hidx : ∀ m : Fin (N j), periodicGridIndex (e.symm (m, rest)) = idx (m : ℤ) := fun m ↦ by
    funext k; by_cases hk : k = j <;> [subst hk; skip] <;> simp [e, idx, periodicGridIndex_apply, *]
  have hshift : ∀ z : ℤ, idx z + gridUnit j = idx (z + 1) ∧ idx z - gridUnit j = idx (z - 1) :=
    fun z ↦
      ⟨by funext k; by_cases hk : k = j <;> [subst hk; skip] <;> simp [idx, gridUnit_apply, *],
       by funext k; by_cases hk : k = j <;> [subst hk; skip] <;> simp [idx, gridUnit_apply, *]⟩
  simp_rw [hidx, (hshift _).1, (hshift _).2]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ F (u (idx ((m : ℤ) - 1))) (u (idx (m : ℤ)))) (N j),
    Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ F (u (idx (m : ℤ))) (u (idx ((m : ℤ) + 1)))) (N j)]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hN j).ne'
  rw [hm, Finset.sum_range_succ', Finset.sum_range_succ, Nat.cast_zero]
  have hperz : ∀ z : ℤ, idx z + (N j : ℤ) • gridUnit j = idx (z + (m : ℤ) + 1) := fun z ↦ by
    funext k; by_cases hk : k = j; · subst hk; simp [idx, gridUnit_apply, hm]; ring
    simp [idx, gridUnit_apply, hk]
  have hterm : F (u (idx ((0 : ℤ) - 1))) (u (idx 0)) = F (u (idx m)) (u (idx ((m : ℤ) + 1))) := by
    rw [show (0 : ℤ) - 1 = -1 by ring, ← hper j (idx (-1)), ← hper j (idx 0), hperz, hperz]
    ring_nf
  rw [hterm, Finset.sum_congr rfl fun x _ ↦ show F (u (idx (((x + 1 : ℕ) : ℤ) - 1)))
      (u (idx ((x + 1 : ℕ) : ℤ))) = F (u (idx (x : ℤ))) (u (idx ((x : ℤ) + 1))) by
    push_cast; ring_nf, add_comm]

/-- Telescoping flux-difference identity on a periodic multi-dimensional finite-volume mesh. -/
theorem periodic_flux_diff_sum_eq_zero {α : Type*}
    (N : Fin d → ℕ) (hN : ∀ k, 0 < N k) (j : Fin d)
    (u : GridIndex d → α) (hper : IsPeriodicGrid N u) (F : α → α → ℝ) :
    ∑ I : (∀ k : Fin d, Fin (N k)),
      (F (u (periodicGridIndex I)) (u (periodicGridIndex I + gridUnit j)) -
        F (u (periodicGridIndex I - gridUnit j)) (u (periodicGridIndex I))) = 0 := by
  rw [Finset.sum_sub_distrib, periodic_backward_sum_eq_forward_sum N hN j u hper F, sub_self]

/-- Summing a local semi-discrete balance law over a periodic mesh cancels all conservative flux
differences and leaves only the integrated numerical work terms. -/
theorem periodic_total_balance_law (N : Fin d → ℕ) (hN : ∀ k, 0 < N k)
    (hΔx : ∀ j : Fin d, 0 < Δx j)
    (htf : 0 < tf) (ht : t ∈ Set.Icc 0 tf) (hper : IsPeriodicGrid N (fun K ↦ uGrid K t))
    (hqDiff : ∀ I : (∀ k : Fin d, Fin (N k)),
      DifferentiableWithinAt ℝ (fun τ ↦ q (uGrid (periodicGridIndex I) τ)) (Set.Icc 0 tf) t)
    (hbal : ∀ I : (∀ k : Fin d, Fin (N k)),
      SatisfiesDiscreteBalanceLawAt q Δx Fqh W tf uGrid (periodicGridIndex I) t) :
    partialTimeWithin tf (discreteTotalQuantity q N Δx uGrid) t +
      ∑ j : Fin d, (∏ k ∈ Finset.univ.erase j, Δx k) * ∑ I : (∀ k : Fin d, Fin (N k)),
        W j (uGrid (periodicGridIndex I) t) (uGrid (periodicGridIndex I + gridUnit j) t) = 0 := by
  set V : ℝ := ∏ k : Fin d, Δx k
  set u : GridIndex d → EuclideanSpace ℝ (Fin n) := fun K ↦ uGrid K t
  have hderiv : partialTimeWithin tf (discreteTotalQuantity q N Δx uGrid) t =
      (∑ I : (∀ k : Fin d, Fin (N k)),
        partialTimeWithin tf (fun τ ↦ q (uGrid (periodicGridIndex I) τ)) t) * V := by
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun I : (∀ k : Fin d, Fin (N k)) ↦ fun _ ↦ (hqDiff I).hasDerivWithinAt.mul_const V)
    rw [partialTimeWithin_apply, show discreteTotalQuantity q N Δx uGrid = fun τ ↦
      ∑ I : (∀ k : Fin d, Fin (N k)), q (uGrid (periodicGridIndex I) τ) * V from rfl,
      hsum.derivWithin (uniqueDiffOn_Icc htf t ht), Finset.sum_mul]
    exact Finset.sum_congr rfl fun I _ ↦ by rw [partialTimeWithin_apply]
  have hsum0 := Finset.sum_eq_zero (s := (Finset.univ : Finset (∀ k : Fin d, Fin (N k))))
    fun I _ ↦ (satisfiesDiscreteBalanceLawAt_iff ..).mp (hbal I)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, show ∑ I : (∀ k : Fin d, Fin (N k)),
      ∑ j : Fin d, (1 / Δx j) *
        (Fqh j (u (periodicGridIndex I)) (u (periodicGridIndex I + gridUnit j)) -
          Fqh j (u (periodicGridIndex I - gridUnit j)) (u (periodicGridIndex I))) = 0 by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [← Finset.mul_sum, periodic_flux_diff_sum_eq_zero N hN j u hper (Fqh j), mul_zero],
    add_zero, show ∑ I : (∀ k : Fin d, Fin (N k)), ∑ j : Fin d, (1 / 2 : ℝ) *
      (W j (u (periodicGridIndex I)) (u (periodicGridIndex I + gridUnit j)) / Δx j +
        W j (u (periodicGridIndex I - gridUnit j)) (u (periodicGridIndex I)) / Δx j) =
      ∑ j : Fin d, (1 / Δx j) * ∑ I : (∀ k : Fin d, Fin (N k)),
        W j (u (periodicGridIndex I)) (u (periodicGridIndex I + gridUnit j)) by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [show ∀ I : (∀ k : Fin d, Fin (N k)),
        (1 / 2 : ℝ) * (W j (u (periodicGridIndex I)) (u (periodicGridIndex I + gridUnit j)) / Δx j +
          W j (u (periodicGridIndex I - gridUnit j)) (u (periodicGridIndex I)) / Δx j) =
          (1 / (2 * Δx j)) * W j (u (periodicGridIndex I)) (u (periodicGridIndex I + gridUnit j)) +
            (1 / (2 * Δx j)) * W j (u (periodicGridIndex I - gridUnit j)) (u (periodicGridIndex I))
      from fun _ ↦ by ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      periodic_backward_sum_eq_forward_sum N hN j u hper (W j)]; ring] at hsum0
  have hvol : ∀ j : Fin d, (1 / Δx j) * V = ∏ k ∈ Finset.univ.erase j, Δx k := fun j ↦ by
    dsimp only [V]
    rw [← Finset.mul_prod_erase Finset.univ Δx (Finset.mem_univ j), one_div, ← mul_assoc,
      inv_mul_cancel₀ (hΔx j).ne', one_mul]
  have hmul := congrArg (· * V) hsum0
  rw [zero_mul, add_mul, ← hderiv, Finset.sum_mul] at hmul
  rw [← hmul]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hvol j]; ring

/-- Conservation of discrete total entropy over a periodic finite-volume mesh. -/
theorem periodic_total_entropy_conservation (N : Fin d → ℕ) (hN : ∀ k, 0 < N k)
    (hΔx : ∀ j : Fin d, 0 < Δx j)
    (htf : 0 < tf) (ht : t ∈ Set.Icc 0 tf) (hper : IsPeriodicGrid N (fun K ↦ uGrid K t))
    (hsDiff : ∀ I : (∀ k : Fin d, Fin (N k)),
      DifferentiableWithinAt ℝ (fun τ ↦ s (uGrid (periodicGridIndex I) τ)) (Set.Icc 0 tf) t)
    (hent : ∀ I : (∀ k : Fin d, Fin (N k)),
      SatisfiesDiscreteEntropyConservationAt s Δx Fsh tf uGrid (periodicGridIndex I) t) :
    partialTimeWithin tf (discreteTotalQuantity s N Δx uGrid) t = 0 := by
  have h := periodic_total_balance_law (q := s) (Fqh := Fsh) (W := 0) N hN hΔx htf ht hper
    hsDiff fun I ↦ by
      rw [satisfiesDiscreteBalanceLawAt_iff]
      simpa using (satisfiesDiscreteEntropyConservationAt_iff ..).mp (hent I)
  simpa using h

/-- Conservation of a discrete total secondary quantity over a periodic finite-volume mesh
whenever the numerical work terms vanish on all grid interfaces at time `t`. -/
theorem periodic_total_secondary_conservation (N : Fin d → ℕ) (hN : ∀ k, 0 < N k)
    (hΔx : ∀ j : Fin d, 0 < Δx j)
    (htf : 0 < tf) (ht : t ∈ Set.Icc 0 tf) (hper : IsPeriodicGrid N (fun K ↦ uGrid K t))
    (hqDiff : ∀ I : (∀ k : Fin d, Fin (N k)),
      DifferentiableWithinAt ℝ (fun τ ↦ q (uGrid (periodicGridIndex I) τ)) (Set.Icc 0 tf) t)
    (hbal : ∀ I : (∀ k : Fin d, Fin (N k)),
      SatisfiesDiscreteBalanceLawAt q Δx Fqh W tf uGrid (periodicGridIndex I) t)
    (hWzero : ∀ j : Fin d, ∀ I : (∀ k : Fin d, Fin (N k)),
      W j (uGrid (periodicGridIndex I) t) (uGrid (periodicGridIndex I + gridUnit j) t) = 0) :
    partialTimeWithin tf (discreteTotalQuantity q N Δx uGrid) t = 0 := by
  have h := periodic_total_balance_law N hN hΔx htf ht hper hqDiff hbal
  simp only [hWzero, Finset.sum_const_zero, mul_zero, add_zero] at h; exact h

end ClassicalTadmorAndBalanceLaw

end Papers.arxiv_2603_15112
