module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Jury Radkovski, Suriyah
   Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model", arXiv:2610.12653 (v1),
   https://arxiv.org/abs/2610.12653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.HeppBound
public import PaperLib.Combinatorics.Graph.HeppCycle
public import PaperLib.Combinatorics.Graph.HeppFactorization
public import PaperLib.Combinatorics.Graph.HeppTheta
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2610_12653.TropicalLoop

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Bare Sine-Gordon Tropical Loop Equation, Perturbation Theory, and Daisy Renormalization

Formalization of Sections 3.1--3.3 (bare sine-Gordon coupling specialization, Callan--Symanzik
operator reduction `\eqref{eq:PDsG}`, bare loop PDE `\eqref{eq:Tr_Loop_Eq_sG}`, `ħ → 0⁺`
boundary condition `\eqref{eq:Boundary_Cond}`, 16-term perturbative expansion
`\eqref{eq:expansion}`, Feynman diagram evaluations via Hepp bounds, and dimensional-regularization
daisy resummation `\eqref{eq:vertexren}`--`\eqref{eq:renormalpha}`) of Borinsky, Radkovski, and
Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model" (`arXiv:2610.12653v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Set Topology
open scoped Graph

namespace Papers.arxiv_2610_12653

/-! ### Section 1: Bare sine-Gordon couplings, Callan--Symanzik operator, and expansion -/

/-- Bare sine-Gordon `k`-valent vertex coupling `λ_{2m} = -α (-g^2)^{m-1}` for `k = 2m ≥ 2` and
`0` for odd or zero degrees. -/
def sgVertexCoupling (α g : ℝ) (k : ℕ) : ℝ :=
  if 2 ≤ k ∧ k % 2 = 0 then -α * (-g ^ 2) ^ (k / 2 - 1) else 0

/-- Unfolding equality for `sgVertexCoupling`. -/
theorem sgVertexCoupling_def (α g : ℝ) :
    sgVertexCoupling α g =
      fun k : ℕ ↦ if 2 ≤ k ∧ k % 2 = 0 then -α * (-g ^ 2) ^ (k / 2 - 1) else 0 := by
  unfold sgVertexCoupling; rfl

/-- Pointwise evaluation formula for `sgVertexCoupling`. -/
@[simp, grind =] theorem sgVertexCoupling_apply (α g : ℝ) (k : ℕ) :
    sgVertexCoupling α g k =
      if 2 ≤ k ∧ k % 2 = 0 then -α * (-g ^ 2) ^ (k / 2 - 1) else 0 := by
  unfold sgVertexCoupling; rfl

/-- Even-degree evaluation `sgVertexCoupling α g (2 * k) = -α * (-g ^ 2) ^ (k - 1)` for
`k ≥ 1`. -/
theorem sgVertexCoupling_two_mul (α g : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    sgVertexCoupling α g (2 * k) = -α * (-g ^ 2) ^ (k - 1) := by
  rw [sgVertexCoupling_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
  simp [Nat.mul_div_right k zero_lt_two]

/-- Odd-degree sine-Gordon couplings vanish identically. -/
theorem sgVertexCoupling_two_mul_succ (α g : ℝ) (k : ℕ) :
    sgVertexCoupling α g (2 * k + 1) = 0 := by
  rw [sgVertexCoupling_apply, ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Explicit low-order vertex couplings `\eqref{eq:vertices}`: `λ_2 = -α`, `λ_4 = α g^2`,
`λ_6 = -α g^4`, `λ_8 = α g^6`. -/
theorem sgVertexCoupling_low_orders (α g : ℝ) :
    sgVertexCoupling α g 2 = -α ∧ sgVertexCoupling α g 4 = α * g ^ 2 ∧
      sgVertexCoupling α g 6 = -α * g ^ 4 ∧ sgVertexCoupling α g 8 = α * g ^ 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sgVertexCoupling_two_mul α g (k := 1) (by omega)]; ring
  · rw [sgVertexCoupling_two_mul α g (k := 2) (by omega)]; ring
  · rw [sgVertexCoupling_two_mul α g (k := 3) (by omega)]; ring
  · have h8 := sgVertexCoupling_two_mul α g (k := 4) (by omega)
    rw [show (4 : ℕ) - 1 = 3 by rfl] at h8; rw [h8]; ring

/-- Bare sine-Gordon potential `V[φ] = -(α / g^2) * (1 - cos(g * φ))`. -/
noncomputable def sgPotential (α g φ : ℝ) : ℝ := -(α / g ^ 2) * (1 - Real.cos (g * φ))

/-- Unfolding equality for `sgPotential`. -/
theorem sgPotential_def (α g : ℝ) :
    sgPotential α g = fun φ : ℝ ↦ -(α / g ^ 2) * (1 - Real.cos (g * φ)) := by
  unfold sgPotential; rfl

/-- Pointwise evaluation formula for `sgPotential`. -/
@[simp, grind =] theorem sgPotential_apply (α g φ : ℝ) :
    sgPotential α g φ = -(α / g ^ 2) * (1 - Real.cos (g * φ)) := by
  unfold sgPotential; rfl

/-- Cosine series identity `(α / g^2) * (1 - cos(g * φ)) = -α ∑_{k ≥ 0} (-1)^{k+1} g^{2k}
φ^{2(k+1)} / (2(k+1))!` for `g ≠ 0`. -/
theorem hasSum_sgPotential_neg (α : ℝ) {g : ℝ} (hg : g ≠ 0) (φ : ℝ) :
    HasSum (fun k : ℕ ↦ -α * (-1 : ℝ) ^ (k + 1) * g ^ (2 * k) * φ ^ (2 * (k + 1)) /
        ((2 * (k + 1)).factorial : ℝ))
      ((α / g ^ 2) * (1 - Real.cos (g * φ))) := by
  have hcos := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cos (g * φ))
  simp only [Finset.sum_range_one, pow_zero] at hcos
  have h1m : HasSum (fun k : ℕ ↦ -((-1 : ℝ) ^ (k + 1) * (g * φ) ^ (2 * (k + 1)) /
      ((2 * (k + 1)).factorial : ℝ))) (1 - Real.cos (g * φ)) := by
    simpa [sub_eq_add_neg, add_comm] using hcos.neg
  refine (h1m.mul_left (α / g ^ 2)).congr_fun fun k ↦ ?_
  rw [mul_pow, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
  field_simp [hg]; ring

/-- Power-series expansion `sgPotential α g φ = ∑_{k ≥ 0} λ_{2(k+1)} φ^{2(k+1)} / (2(k+1))!`
for `g ≠ 0`. -/
theorem hasSum_sgPotential (α : ℝ) {g : ℝ} (hg : g ≠ 0) (φ : ℝ) :
    HasSum (fun k : ℕ ↦ sgVertexCoupling α g (2 * (k + 1)) * φ ^ (2 * (k + 1)) /
        ((2 * (k + 1)).factorial : ℝ))
      (sgPotential α g φ) := by
  rw [sgPotential_apply, show -(α / g ^ 2) * (1 - Real.cos (g * φ)) =
    -((α / g ^ 2) * (1 - Real.cos (g * φ))) by ring]
  refine (hasSum_sgPotential_neg α hg φ).neg.congr_fun fun k ↦ ?_
  rw [sgVertexCoupling_two_mul α g (by omega)]
  simp only [Nat.add_sub_cancel, neg_mul_eq_mul_neg, pow_succ]
  ring

/-- Linear differential form `dφ ∂_φ + dα ∂_α + dg ∂_g` on `ℝ × ℝ × ℝ`. -/
noncomputable def sgGradForm (dφ dα dg : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  dφ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    dα • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    dg • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Unfolding equality for `sgGradForm`. -/
theorem sgGradForm_def (dφ dα dg : ℝ) :
    sgGradForm dφ dα dg =
      dφ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        dα • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        dg • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := by
  unfold sgGradForm; rfl

/-- Pointwise evaluation formula for `sgGradForm`. -/
@[simp, grind =] theorem sgGradForm_apply (dφ dα dg : ℝ) (v : ℝ × ℝ × ℝ) :
    sgGradForm dφ dα dg v = dφ * v.1 + dα * v.2.1 + dg * v.2.2 := by
  rw [sgGradForm_def]; simp [smul_eq_mul]

/-- Smooth predicate for the bare sine-Gordon tropical loop equation `\eqref{eq:Tr_Loop_Eq_sG}`
on `U ⊆ ℝ × ℝ × ℝ` (coordinates `(φ, α, g)`). -/
def SolvesBareSGLoopEq (D : ℝ) (Γ Γ_φ Γ_φφ Γ_α Γ_g : ℝ × ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ p ∈ U,
    HasFDerivAt Γ (sgGradForm (Γ_φ p) (Γ_α p) (Γ_g p)) p ∧
      HasDerivAt (fun t ↦ Γ_φ (t, p.2.1, p.2.2)) (Γ_φφ p) p.1 ∧ Γ_φφ p ≠ 1 ∧
      -D * Γ p - (1 - D / 2) * p.1 * Γ_φ p +
        (1 - D / 2) * p.2.2 * Γ_g p + 2 * p.2.1 * Γ_α p = (1 - Γ_φφ p)⁻¹ - 1

/-- Unfolding characterization of `SolvesBareSGLoopEq`. -/
theorem SolvesBareSGLoopEq_def (D : ℝ) (Γ Γ_φ Γ_φφ Γ_α Γ_g : ℝ × ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ × ℝ)) :
    SolvesBareSGLoopEq D Γ Γ_φ Γ_φφ Γ_α Γ_g U ↔ ∀ p ∈ U,
      HasFDerivAt Γ (sgGradForm (Γ_φ p) (Γ_α p) (Γ_g p)) p ∧
        HasDerivAt (fun t ↦ Γ_φ (t, p.2.1, p.2.2)) (Γ_φφ p) p.1 ∧ Γ_φφ p ≠ 1 ∧
        -D * Γ p - (1 - D / 2) * p.1 * Γ_φ p +
          (1 - D / 2) * p.2.2 * Γ_g p + 2 * p.2.1 * Γ_α p = (1 - Γ_φφ p)⁻¹ - 1 :=
  Iff.rfl

/-- `@[simp]` characterization of `SolvesBareSGLoopEq`. -/
@[simp, grind =] theorem SolvesBareSGLoopEq_iff (D : ℝ) (Γ Γ_φ Γ_φφ Γ_α Γ_g : ℝ × ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ × ℝ)) :
    SolvesBareSGLoopEq D Γ Γ_φ Γ_φφ Γ_α Γ_g U ↔ ∀ p ∈ U,
      HasFDerivAt Γ (sgGradForm (Γ_φ p) (Γ_α p) (Γ_g p)) p ∧
        HasDerivAt (fun t ↦ Γ_φ (t, p.2.1, p.2.2)) (Γ_φφ p) p.1 ∧ Γ_φφ p ≠ 1 ∧
        -D * Γ p - (1 - D / 2) * p.1 * Γ_φ p +
          (1 - D / 2) * p.2.2 * Γ_g p + 2 * p.2.1 * Γ_α p = (1 - Γ_φφ p)⁻¹ - 1 :=
  Iff.rfl

/-- General chain-rule specialization `\eqref{eq:PD} → \eqref{eq:PDsG}`: under
`λ_i(α, g) = c_i α g^{2 m_i}` with `deg i = 2(m_i + 1)`, we have `α ∂_α = ∑ λ_i ∂_{λ_i}`,
`g ∂_g = ∑ 2 m_i λ_i ∂_{λ_i}`, and `2 α ∂_α + (1 - D/2) g ∂_g = ∑ w_D(2 m_i + 2) λ_i ∂_{λ_i}`. -/
theorem coupling_chainRule_PDsG {ι : Type*} [Fintype ι] (D : ℝ) (c : ι → ℝ) (m : ι → ℕ)
    {Γ : ℝ × (ι → ℝ) → ℝ} {Γ_φ : ℝ} {Γ_lam : ι → ℝ} (φ α g : ℝ)
    (hΓ : HasFDerivAt Γ (gradForm Γ_φ Γ_lam) (φ, fun i ↦ c i * α * g ^ (2 * m i))) :
    let Γ_sG : ℝ × ℝ × ℝ → ℝ := fun p ↦ Γ (p.1, fun i ↦ c i * p.2.1 * p.2.2 ^ (2 * m i))
    let dα : ℝ := ∑ i : ι, Γ_lam i * (c i * g ^ (2 * m i))
    let dg : ℝ := ∑ i : ι, Γ_lam i * (c i * α * ((2 * m i : ℕ) * g ^ (2 * m i - 1)))
    HasFDerivAt Γ_sG (sgGradForm Γ_φ dα dg) (φ, α, g) ∧
      α * dα = ∑ i : ι, (c i * α * g ^ (2 * m i)) * Γ_lam i ∧
      g * dg = ∑ i : ι, 2 * (m i : ℝ) * (c i * α * g ^ (2 * m i)) * Γ_lam i ∧
      2 * α * dα + (1 - D / 2) * g * dg =
        ∑ i : ι, couplingWeight D (2 * (m i + 1)) * (c i * α * g ^ (2 * m i)) * Γ_lam i := by
  intro Γ_sG dα dg
  let lamMap : ℝ × ℝ × ℝ → ℝ × (ι → ℝ) := fun p ↦ (p.1, fun i ↦ c i * p.2.1 * p.2.2 ^ (2 * m i))
  let Lα : (ℝ × ℝ × ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i ↦
    (c i * g ^ (2 * m i)) •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
    (c i * α * ((2 * m i : ℕ) * g ^ (2 * m i - 1))) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hsnd0 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (φ, α, g) :=
    hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (φ, α, g))
  have hfst : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (φ, α, g) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (α, g))).comp (φ, α, g) hsnd0
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (φ, α, g) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (α, g))).comp (φ, α, g) hsnd0
  have hlam : HasFDerivAt lamMap
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod Lα) (φ, α, g) := by
    refine HasFDerivAt.prodMk hasFDerivAt_fst (hasFDerivAt_pi.mpr fun i ↦ ?_)
    have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ c i * p.2.1)
        ((c i) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (φ, α, g) := hfst.const_mul (c i)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ (2 * m i))
        (((2 * m i : ℕ) * g ^ (2 * m i - 1)) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (φ, α, g) := by
      simpa [smul_smul] using hsnd.pow (2 * m i)
    refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]; ring
  have hcomp : HasFDerivAt Γ_sG (sgGradForm Γ_φ dα dg) (φ, α, g) := by
    refine (hΓ.comp (φ, α, g) hlam).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [Nat.cast_mul, Nat.cast_ofNat, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_pi', add_apply, smul_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul, gradForm_apply, mul_add, Finset.sum_add_distrib, sgGradForm_apply, Lα, dα, dg]
    rw [Finset.sum_mul, Finset.sum_mul, ← add_assoc]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hα : α * dα = ∑ i : ι, (c i * α * g ^ (2 * m i)) * Γ_lam i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hg : g * dg = ∑ i : ι, 2 * (m i : ℝ) * (c i * α * g ^ (2 * m i)) * Γ_lam i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos (m i) with hm | hm
    · simp [hm]
    · have hp : 2 * m i = (2 * m i - 1) + 1 := by omega
      calc g * (Γ_lam i * (c i * α * ((2 * m i : ℕ) * g ^ (2 * m i - 1))))
          = Γ_lam i * (c i * α * ((2 * m i : ℕ) * (g ^ (2 * m i - 1) * g))) := by ring
        _ = Γ_lam i * (c i * α * ((2 * m i : ℕ) * g ^ (2 * m i))) := by rw [← pow_succ, ← hp]
        _ = 2 * (m i : ℝ) * (c i * α * g ^ (2 * m i)) * Γ_lam i := by push_cast; ring
  have hcomb : 2 * α * dα + (1 - D / 2) * g * dg =
      ∑ i : ι, couplingWeight D (2 * (m i + 1)) * (c i * α * g ^ (2 * m i)) * Γ_lam i := by
    rw [show 2 * α * dα + (1 - D / 2) * g * dg = 2 * (α * dα) + (1 - D / 2) * (g * dg) by ring,
      hα, hg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [couplingWeight_apply]; push_cast; ring
  exact ⟨hcomp, hα, hg, hcomb⟩

/-- Reduction from `SolvesTropicalLoopEq` to `SolvesBareSGLoopEq` under any monomial coupling
substitution `λ_i(α, g) = c_i α g^{2 m_i}` with `deg i = 2(m_i + 1)`. -/
theorem solvesBareSGLoopEq_of_solvesTropicalLoopEq {ι : Type*} [Fintype ι] (D : ℝ)
    (c : ι → ℝ) (m : ι → ℕ) {Γ Γ_φ Γ_φφ : ℝ × (ι → ℝ) → ℝ}
    {Γ_lam : ι → ℝ × (ι → ℝ) → ℝ} {U : Set (ℝ × ℝ × ℝ)} {V : Set (ℝ × (ι → ℝ))}
    (hΓ : SolvesTropicalLoopEq D (fun i ↦ 2 * (m i + 1)) Γ Γ_φ Γ_φφ Γ_lam V)
    (hmap : ∀ p ∈ U, (p.1, fun i ↦ c i * p.2.1 * p.2.2 ^ (2 * m i)) ∈ V) :
    SolvesBareSGLoopEq D
      (fun p ↦ Γ (p.1, fun i ↦ c i * p.2.1 * p.2.2 ^ (2 * m i)))
      (fun p ↦ Γ_φ (p.1, fun i ↦ c i * p.2.1 * p.2.2 ^ (2 * m i)))
      (fun p ↦ Γ_φφ (p.1, fun i ↦ c i * p.2.1 * p.2.2 ^ (2 * m i)))
      (fun p ↦ ∑ i : ι, Γ_lam i (p.1, fun i ↦ c i * p.2.1 * p.2.2 ^ (2 * m i)) *
        (c i * p.2.2 ^ (2 * m i)))
      (fun p ↦ ∑ i : ι, Γ_lam i (p.1, fun i ↦ c i * p.2.1 * p.2.2 ^ (2 * m i)) *
        (c i * p.2.1 * ((2 * m i : ℕ) * p.2.2 ^ (2 * m i - 1))))
      U := by
  rw [SolvesBareSGLoopEq_iff]; intro ⟨φ, α, g⟩ hp
  obtain ⟨hΓf, hΓd2, hne, hpde⟩ :=
    (SolvesTropicalLoopEq_iff D (fun i ↦ 2 * (m i + 1)) Γ Γ_φ Γ_φφ Γ_lam V).mp
      hΓ _ (hmap (φ, α, g) hp)
  obtain ⟨hcomp, _, _, hcomb⟩ := coupling_chainRule_PDsG D c m φ α g hΓf
  refine ⟨hcomp, hΓd2, hne, ?_⟩
  have hsum : ∑ i : ι, couplingWeight D (2 * (m i + 1)) *
        (c i * α * g ^ (2 * m i)) * Γ_lam i (φ, fun i ↦ c i * α * g ^ (2 * m i)) =
      2 * α * (∑ i : ι, Γ_lam i (φ, fun i ↦ c i * α * g ^ (2 * m i)) * (c i * g ^ (2 * m i))) +
        (1 - D / 2) * g * (∑ i : ι, Γ_lam i (φ, fun i ↦ c i * α * g ^ (2 * m i)) *
          (c i * α * ((2 * m i : ℕ) * g ^ (2 * m i - 1)))) :=
    hcomb.symm
  dsimp at hpde ⊢; rw [hsum] at hpde; linear_combination hpde

/-- General potential `V(φ, α, g) = (α / g^2) * F(g * φ)` lies in the kernel of `\mathcal{P}_D`
`\eqref{eq:PDsG}` for any differentiable function `F` and `g ≠ 0`. -/
theorem generalPotential_in_kernel_PDsG (D : ℝ) {F : ℝ → ℝ} {F' : ℝ} (φ α : ℝ)
    {g : ℝ} (hg : g ≠ 0) (hF : HasDerivAt F F' (g * φ)) :
    let V : ℝ × ℝ × ℝ → ℝ := fun p ↦ (p.2.1 / p.2.2 ^ 2) * F (p.2.2 * p.1)
    let V_φ : ℝ := (α / g) * F'
    let V_α : ℝ := (1 / g ^ 2) * F (g * φ)
    let V_g : ℝ := α * (-2 / g ^ 3 * F (g * φ) + φ / g ^ 2 * F')
    HasFDerivAt V (sgGradForm V_φ V_α V_g) (φ, α, g) ∧
      -D * V (φ, α, g) - (1 - D / 2) * φ * V_φ +
        (1 - D / 2) * g * V_g + 2 * α * V_α = 0 := by
  intro V V_φ V_α V_g
  have hsnd0 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (φ, α, g) :=
    hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (φ, α, g))
  have hα : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (φ, α, g) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (α, g))).comp (φ, α, g) hsnd0
  have hg' : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (φ, α, g) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (α, g))).comp (φ, α, g) hsnd0
  have hq : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1 / p.2.2 ^ 2)
      ((1 / g ^ 2) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (-2 * α / g ^ 3) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (φ, α, g) := by
    have hg2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2)
        ((2 * g) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (φ, α, g) := by
      simpa [smul_smul] using hg'.pow 2
    refine ((hα.mul ((hasDerivAt_inv (pow_ne_zero 2 hg)).comp_hasFDerivAt
        (φ, α, g) hg2)).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ (div_eq_mul_inv p.2.1 (p.2.2 ^ 2)).symm)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]; field_simp [hg]; ring
  have harg : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * p.1)
      (g • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        φ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (φ, α, g) := by
    refine (hg'.mul hasFDerivAt_fst).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]
  have hFcomp : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ F (p.2.2 * p.1))
      ((F' * g) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (F' * φ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (φ, α, g) := by
    refine (hF.comp_hasFDerivAt (φ, α, g) harg).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]; ring
  have hV : HasFDerivAt V (sgGradForm V_φ V_α V_g) (φ, α, g) := by
    refine (hq.mul hFcomp).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul, V_φ, V_α, V_g]; field_simp [hg]; ring
  refine ⟨hV, ?_⟩
  dsimp [V, V_φ, V_α, V_g]; field_simp [hg]; ring

/-- The bare sine-Gordon potential `sgPotential α g φ = -(α / g^2) * (1 - cos(g * φ))` lies in the
kernel of `\mathcal{P}_D` `\eqref{eq:PDsG}` for `g ≠ 0`. -/
theorem sgPotential_in_kernel_PDsG (D φ α : ℝ) {g : ℝ} (hg : g ≠ 0) :
    let V : ℝ × ℝ × ℝ → ℝ := fun p ↦ sgPotential p.2.1 p.2.2 p.1
    let V_φ : ℝ := -(α / g) * Real.sin (g * φ)
    let V_α : ℝ := -(1 - Real.cos (g * φ)) / g ^ 2
    let V_g : ℝ := α * (2 * (1 - Real.cos (g * φ)) / g ^ 3 - φ * Real.sin (g * φ) / g ^ 2)
    HasFDerivAt V (sgGradForm V_φ V_α V_g) (φ, α, g) ∧
      -D * V (φ, α, g) - (1 - D / 2) * φ * V_φ +
        (1 - D / 2) * g * V_g + 2 * α * V_α = 0 := by
  have hF : HasDerivAt (fun x : ℝ ↦ -(1 - Real.cos x)) (-Real.sin (g * φ)) (g * φ) := by
    simpa [neg_sub] using (Real.hasDerivAt_cos (g * φ)).sub_const (1 : ℝ)
  obtain ⟨hV, hpde⟩ := generalPotential_in_kernel_PDsG D φ α hg hF
  refine ⟨(hV.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
    simp [sgPotential_apply]; ring)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_), ?_⟩
  · simp; ring
  · dsimp [sgPotential] at hpde ⊢; field_simp [hg]; ring

/-- Exact `ħ`-rescaling invariance of `sgPotential`: for `ℏ > 0`,
`ℏ * sgPotential α (√ℏ * g) (φ / √ℏ) = sgPotential α g φ`. -/
theorem hbar_rescale_sgPotential (α g φ : ℝ) {ℏ : ℝ} (hℏ : 0 < ℏ) :
    ℏ * sgPotential α (Real.sqrt ℏ * g) (φ / Real.sqrt ℏ) = sgPotential α g φ := by
  have hs : Real.sqrt ℏ ≠ 0 := Real.sqrt_ne_zero'.mpr hℏ
  have hsq : Real.sqrt ℏ ^ 2 = ℏ := Real.sq_sqrt hℏ.le
  simp only [sgPotential_apply]
  rw [show (Real.sqrt ℏ * g) * (φ / Real.sqrt ℏ) = g * φ by field_simp [hs]]
  by_cases hg : g = 0
  · subst hg; simp
  · field_simp [hs, hg, hℏ.ne']; rw [hsq]; ring

/-- Tree-level `ħ → 0⁺` boundary condition `\eqref{eq:Boundary_Cond}` for `sgPotential`. -/
theorem tendsto_hbar_sgPotential (α g φ : ℝ) :
    Tendsto (fun ℏ : ℝ ↦ ℏ * sgPotential α (Real.sqrt ℏ * g) (φ / Real.sqrt ℏ))
      (𝓝[>] 0) (𝓝 (sgPotential α g φ)) :=
  tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hℏ ↦
    (hbar_rescale_sgPotential α g φ hℏ).symm)

/-- General `ħ → 0⁺` boundary condition `\eqref{eq:Boundary_Cond}` for any decomposition
`Γ = sgPotential + R` whose remainder satisfies `ℏ * R(φ / √ℏ, α, √ℏ * g) → 0`. -/
theorem tendsto_hbar_sgBoundaryCond {Γ R : ℝ × ℝ × ℝ → ℝ} (α g φ : ℝ)
    (hdecomp : ∀ φ' α' g', Γ (φ', α', g') = sgPotential α' g' φ' + R (φ', α', g'))
    (hR : Tendsto (fun ℏ : ℝ ↦ ℏ * R (φ / Real.sqrt ℏ, α, Real.sqrt ℏ * g)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ℏ : ℝ ↦ ℏ * Γ (φ / Real.sqrt ℏ, α, Real.sqrt ℏ * g))
      (𝓝[>] 0) (𝓝 (sgPotential α g φ)) := by
  have hsum : (fun ℏ : ℝ ↦ ℏ * Γ (φ / Real.sqrt ℏ, α, Real.sqrt ℏ * g)) =
      (fun ℏ : ℝ ↦ ℏ * sgPotential α (Real.sqrt ℏ * g) (φ / Real.sqrt ℏ) +
        ℏ * R (φ / Real.sqrt ℏ, α, Real.sqrt ℏ * g)) := by
    ext ℏ; rw [hdecomp, mul_add]
  rw [hsum, ← add_zero (sgPotential α g φ)]
  exact (tendsto_hbar_sgPotential α g φ).add hR

/-- Scaling eigenvalue `-D + (2 - D)(q - r) + 2p` of `\mathcal{P}_D` on `α^p g^{2q} φ^{2r}`. -/
def sgPertEigenvalue (D : ℝ) (p q r : ℕ) : ℝ :=
  -D + (2 - D) * ((q : ℝ) - (r : ℝ)) + 2 * (p : ℝ)

/-- Unfolding equality for `sgPertEigenvalue`. -/
theorem sgPertEigenvalue_def (D : ℝ) (p q r : ℕ) :
    sgPertEigenvalue D p q r = -D + (2 - D) * ((q : ℝ) - (r : ℝ)) + 2 * (p : ℝ) := by
  unfold sgPertEigenvalue; rfl

/-- Pointwise evaluation formula for `sgPertEigenvalue`. -/
@[simp, grind =] theorem sgPertEigenvalue_apply (D : ℝ) (p q r : ℕ) :
    sgPertEigenvalue D p q r = -D + (2 - D) * ((q : ℝ) - (r : ℝ)) + 2 * (p : ℝ) := by
  unfold sgPertEigenvalue; rfl

/-- Loop-order factorization `sgPertEigenvalue D p q r = 2(p - 1) + (2 - D)(1 + q - r)`. -/
theorem sgPertEigenvalue_eq_loop (D : ℝ) (p q r : ℕ) :
    sgPertEigenvalue D p q r = 2 * ((p : ℝ) - 1) + (2 - D) * (1 + (q : ℝ) - (r : ℝ)) := by
  rw [sgPertEigenvalue_apply]; ring

/-- Tree-level kernel property: `sgPertEigenvalue D 1 (r - 1) r = 0` for all `r ≥ 1` and `D`. -/
theorem sgPertEigenvalue_tree (D : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    sgPertEigenvalue D 1 (r - 1) r = 0 := by
  rw [sgPertEigenvalue_apply, Nat.cast_sub hr]; push_cast; ring

/-- Recursive coefficient pair `(c_{p,q,r}(D), H_{p,q,r}(D))` solving
`\mathcal{P}_D Γ = (1 - ∂_φ^2 Γ)⁻¹ - 1` for `Γ = ∑ c_{p,q,r}(D) α^p g^{2q} φ^{2r}`. -/
noncomputable def sgPertPair (D : ℝ) (p q r : ℕ) : ℝ × ℝ :=
  if _ : p = 0 then (0, 0)
  else if _ : 1 + q < r then (0, 0)
  else if _ : 1 + q = r then
    (if p = 1 then (-1 : ℝ) ^ r / ((2 * r).factorial : ℝ) else 0, 0)
  else
    let W0 : ℝ := ((2 * r + 2) * (2 * r + 1) : ℝ) * (sgPertPair D p q (r + 1)).1
    let conv : ℝ := ∑ p₁ ∈ Finset.Ico 1 p, ∑ r₁ ∈ Finset.range (r + 1),
      ∑ q₁ ∈ Finset.Icc r₁ q,
        if _ : 1 ≤ p₁ ∧ p₁ < p then
          (((2 * r₁ + 2) * (2 * r₁ + 1) : ℝ) * (sgPertPair D p₁ q₁ (r₁ + 1)).1) *
            (sgPertPair D (p - p₁) (q - q₁) (r - r₁)).2
        else 0
    let H : ℝ := W0 + conv
    ((sgPertEigenvalue D p q r)⁻¹ * H, H)
termination_by (p, 1 + q - r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

/-- Perturbative coefficient of `α^p g^{2q} φ^{2r}` in `\Gamma^{\mathrm{tr}}`
`\eqref{eq:expansion}`. -/
noncomputable def sgPertCoeff (D : ℝ) (p q r : ℕ) : ℝ := (sgPertPair D p q r).1

/-- Unfolding equality for `sgPertCoeff`. -/
theorem sgPertCoeff_def (D : ℝ) : sgPertCoeff D = fun p q r ↦ (sgPertPair D p q r).1 := by
  unfold sgPertCoeff; rfl

/-- Pointwise evaluation formula for `sgPertCoeff`. -/
@[simp, grind =] theorem sgPertCoeff_apply (D : ℝ) (p q r : ℕ) :
    sgPertCoeff D p q r = (sgPertPair D p q r).1 := by
  unfold sgPertCoeff; rfl

/-- Coefficient of `α^p g^{2q} φ^{2r}` in `(1 - ∂_φ^2 \Gamma^{\mathrm{tr}})⁻¹ - 1`. -/
noncomputable def sgPertRHSCoeff (D : ℝ) (p q r : ℕ) : ℝ := (sgPertPair D p q r).2

/-- Unfolding equality for `sgPertRHSCoeff`. -/
theorem sgPertRHSCoeff_def (D : ℝ) : sgPertRHSCoeff D = fun p q r ↦ (sgPertPair D p q r).2 := by
  unfold sgPertRHSCoeff; rfl

/-- Pointwise evaluation formula for `sgPertRHSCoeff`. -/
@[simp, grind =] theorem sgPertRHSCoeff_apply (D : ℝ) (p q r : ℕ) :
    sgPertRHSCoeff D p q r = (sgPertPair D p q r).2 := by
  unfold sgPertRHSCoeff; rfl

private lemma sgPertPair_zero_left (D : ℝ) (q r : ℕ) : sgPertPair D 0 q r = (0, 0) := by
  rw [sgPertPair, dite_eq_left rfl]

private lemma sgPertPair_lt (D : ℝ) {p q r : ℕ} (h : 1 + q < r) :
    sgPertPair D p q r = (0, 0) := by
  by_cases hp0 : p = 0
  · rw [sgPertPair, dite_eq_left hp0]
  · rw [sgPertPair, dite_eq_right hp0, dite_eq_left h]

private lemma sgPertPair_tree (D : ℝ) {p q r : ℕ} (hp : 1 ≤ p) (h : 1 + q = r) :
    sgPertPair D p q r = (if p = 1 then (-1 : ℝ) ^ r / ((2 * r).factorial : ℝ) else 0, 0) := by
  rw [sgPertPair, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h]

private lemma sgPertPair_loop (D : ℝ) {p q r : ℕ} (hp : 1 ≤ p) (hr : r ≤ q) :
    sgPertPair D p q r =
      let H := ((2 * r + 2) * (2 * r + 1) : ℝ) * sgPertCoeff D p q (r + 1) +
        ∑ p₁ ∈ Finset.Ico 1 p, ∑ r₁ ∈ Finset.range (r + 1),
          ∑ q₁ ∈ Finset.Icc r₁ q,
            (((2 * r₁ + 2) * (2 * r₁ + 1) : ℝ) * sgPertCoeff D p₁ q₁ (r₁ + 1)) *
              sgPertRHSCoeff D (p - p₁) (q - q₁) (r - r₁)
      ((sgPertEigenvalue D p q r)⁻¹ * H, H) := by
  rw [sgPertPair, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  have hconv : (∑ p₁ ∈ Finset.Ico 1 p, ∑ r₁ ∈ Finset.range (r + 1),
      ∑ q₁ ∈ Finset.Icc r₁ q,
        if _ : 1 ≤ p₁ ∧ p₁ < p then
          (((2 * r₁ + 2) * (2 * r₁ + 1) : ℝ) * (sgPertPair D p₁ q₁ (r₁ + 1)).1) *
            (sgPertPair D (p - p₁) (q - q₁) (r - r₁)).2
        else 0) =
      ∑ p₁ ∈ Finset.Ico 1 p, ∑ r₁ ∈ Finset.range (r + 1),
        ∑ q₁ ∈ Finset.Icc r₁ q,
          (((2 * r₁ + 2) * (2 * r₁ + 1) : ℝ) * sgPertCoeff D p₁ q₁ (r₁ + 1)) *
            sgPertRHSCoeff D (p - p₁) (q - q₁) (r - r₁) := by
    refine Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun r₁ _ ↦
      Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.mem_Ico] at hp₁
    rw [dite_eq_left hp₁, sgPertCoeff_apply, sgPertRHSCoeff_apply]
  dsimp only
  rw [← sgPertCoeff_apply D p q (r + 1), hconv]

/-- Tree-level coefficient `sgPertCoeff D 1 q r = (-1)^r / (2r)!` when `1 + q = r`. -/
theorem sgPertCoeff_tree (D : ℝ) {q r : ℕ} (h : 1 + q = r) :
    sgPertCoeff D 1 q r = (-1 : ℝ) ^ r / ((2 * r).factorial : ℝ) := by
  rw [sgPertCoeff_apply, sgPertPair_tree D (by omega) h]; simp

/-- Loop-order step formula for `sgPertCoeff D p q r` when `p ≥ 1` and `r ≤ q`. -/
theorem sgPertCoeff_loop (D : ℝ) {p q r : ℕ} (hp : 1 ≤ p) (hr : r ≤ q) :
    sgPertCoeff D p q r = (sgPertEigenvalue D p q r)⁻¹ *
      (((2 * r + 2) * (2 * r + 1) : ℝ) * sgPertCoeff D p q (r + 1) +
        ∑ p₁ ∈ Finset.Ico 1 p, ∑ r₁ ∈ Finset.range (r + 1),
          ∑ q₁ ∈ Finset.Icc r₁ q,
            (((2 * r₁ + 2) * (2 * r₁ + 1) : ℝ) * sgPertCoeff D p₁ q₁ (r₁ + 1)) *
              sgPertRHSCoeff D (p - p₁) (q - q₁) (r - r₁)) := by
  rw [sgPertCoeff_apply, sgPertPair_loop D hp hr]

/-- Simplified `O(α)` recursion `sgPertCoeff D 1 q r` for `r ≤ q`. -/
theorem sgPertCoeff_one (D : ℝ) {q r : ℕ} (hr : r ≤ q) :
    sgPertCoeff D 1 q r = (sgPertEigenvalue D 1 q r)⁻¹ *
      (((2 * r + 2) * (2 * r + 1) : ℝ) * sgPertCoeff D 1 q (r + 1)) := by
  rw [sgPertCoeff_loop D (by omega) hr, Finset.Ico_self, Finset.sum_empty, add_zero]

/-- Formal 3-variable power series `\Gamma^{\mathrm{tr}}(D, φ, α, g) = ∑ c_{p,q,r}(D)
α^p (g^2)^q (φ^2)^r` in `MvPowerSeries (Fin 3) ℝ` (variables `0 ↦ α`, `1 ↦ g^2`, `2 ↦ φ^2`). -/
noncomputable def sgPertSeries (D : ℝ) : MvPowerSeries (Fin 3) ℝ :=
  fun d ↦ sgPertCoeff D (d 0) (d 1) (d 2)

/-- Unfolding equality for `sgPertSeries`. -/
theorem sgPertSeries_def (D : ℝ) :
    sgPertSeries D = fun d : Fin 3 →₀ ℕ ↦ sgPertCoeff D (d 0) (d 1) (d 2) := by
  unfold sgPertSeries; rfl

/-- Coefficient formula for `sgPertSeries`. -/
@[simp, grind =] theorem coeff_sgPertSeries (D : ℝ) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (sgPertSeries D) = sgPertCoeff D (d 0) (d 1) (d 2) := by
  unfold sgPertSeries; rfl

/-- Formal second derivative `\partial_φ^2` acting on series in `(α, g^2, φ^2)`. -/
noncomputable def sgDPhiSq : MvPowerSeries (Fin 3) ℝ →ₗ[ℝ] MvPowerSeries (Fin 3) ℝ where
  toFun f d := ((2 * d 2 + 2) * (2 * d 2 + 1) : ℝ) * MvPowerSeries.coeff (d + Finsupp.single 2 1) f
  map_add' f g := MvPowerSeries.ext fun d ↦ by
    change ((2 * d 2 + 2) * (2 * d 2 + 1) : ℝ) * (f (d + Finsupp.single 2 1) +
        g (d + Finsupp.single 2 1)) =
      ((2 * d 2 + 2) * (2 * d 2 + 1) : ℝ) * f (d + Finsupp.single 2 1) +
        ((2 * d 2 + 2) * (2 * d 2 + 1) : ℝ) * g (d + Finsupp.single 2 1)
    ring
  map_smul' r f := MvPowerSeries.ext fun d ↦ by
    change ((2 * d 2 + 2) * (2 * d 2 + 1) : ℝ) * (r * f (d + Finsupp.single 2 1)) =
      r * (((2 * d 2 + 2) * (2 * d 2 + 1) : ℝ) * f (d + Finsupp.single 2 1))
    ring

/-- Unfolding equality for `sgDPhiSq`. -/
theorem sgDPhiSq_def (f : MvPowerSeries (Fin 3) ℝ) :
    (sgDPhiSq f : (Fin 3 →₀ ℕ) → ℝ) = fun d ↦
      ((2 * d 2 + 2) * (2 * d 2 + 1) : ℝ) * MvPowerSeries.coeff (d + Finsupp.single 2 1) f := by
  unfold sgDPhiSq; rfl

/-- Coefficient formula for `sgDPhiSq`. -/
@[simp, grind =] theorem coeff_sgDPhiSq (d : Fin 3 →₀ ℕ) (f : MvPowerSeries (Fin 3) ℝ) :
    MvPowerSeries.coeff d (sgDPhiSq f) =
      ((2 * d 2 + 2) * (2 * d 2 + 1) : ℝ) * MvPowerSeries.coeff (d + Finsupp.single 2 1) f := by
  unfold sgDPhiSq; rfl

/-- Formal Callan--Symanzik operator `\mathcal{P}_D` `\eqref{eq:PDsG}` on series in
`(α, g^2, φ^2)`. -/
noncomputable def sgFormalP_D (D : ℝ) : MvPowerSeries (Fin 3) ℝ →ₗ[ℝ] MvPowerSeries (Fin 3) ℝ where
  toFun f d := sgPertEigenvalue D (d 0) (d 1) (d 2) * MvPowerSeries.coeff d f
  map_add' f g := MvPowerSeries.ext fun d ↦ by
    change sgPertEigenvalue D (d 0) (d 1) (d 2) * (f d + g d) =
      sgPertEigenvalue D (d 0) (d 1) (d 2) * f d + sgPertEigenvalue D (d 0) (d 1) (d 2) * g d
    ring
  map_smul' r f := MvPowerSeries.ext fun d ↦ by
    change sgPertEigenvalue D (d 0) (d 1) (d 2) * (r * f d) =
      r * (sgPertEigenvalue D (d 0) (d 1) (d 2) * f d)
    ring

/-- Unfolding equality for `sgFormalP_D`. -/
theorem sgFormalP_D_def (D : ℝ) (f : MvPowerSeries (Fin 3) ℝ) :
    (sgFormalP_D D f : (Fin 3 →₀ ℕ) → ℝ) =
      fun d ↦ sgPertEigenvalue D (d 0) (d 1) (d 2) * MvPowerSeries.coeff d f := by
  unfold sgFormalP_D; rfl

/-- Coefficient formula for `sgFormalP_D`. -/
@[simp, grind =] theorem coeff_sgFormalP_D (D : ℝ) (d : Fin 3 →₀ ℕ)
    (f : MvPowerSeries (Fin 3) ℝ) :
    MvPowerSeries.coeff d (sgFormalP_D D f) =
      sgPertEigenvalue D (d 0) (d 1) (d 2) * MvPowerSeries.coeff d f := by
  unfold sgFormalP_D; rfl

private lemma sgPertRHSCoeff_eq_zero_of_not_loop (D : ℝ) {p q r : ℕ} (h : ¬(1 ≤ p ∧ r ≤ q)) :
    sgPertRHSCoeff D p q r = 0 := by
  rw [sgPertRHSCoeff_apply]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [sgPertPair_zero_left]
  · have hle : 1 + q ≤ r := by omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [sgPertPair_lt D hlt]
    · rw [sgPertPair_tree D hp heq]

private lemma sgW_eq_zero_of_not_loop (D : ℝ) {p q r : ℕ} (h : ¬(1 ≤ p ∧ r ≤ q)) :
    ((2 * r + 2) * (2 * r + 1) : ℝ) * sgPertCoeff D p q (r + 1) = 0 := by
  rw [sgPertCoeff_apply]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [sgPertPair_zero_left]; simp
  · have hlt : 1 + q < r + 1 := by omega
    rw [sgPertPair_lt D hlt]; simp

private lemma coeff_mul_fin3 (f g : MvPowerSeries (Fin 3) ℝ) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (f * g) =
      ∑ p₁ ∈ Finset.range (d 0 + 1), ∑ q₁ ∈ Finset.range (d 1 + 1),
        ∑ r₁ ∈ Finset.range (d 2 + 1),
          MvPowerSeries.coeff
            (Finsupp.single 0 p₁ + Finsupp.single 1 q₁ + Finsupp.single 2 r₁) f *
          MvPowerSeries.coeff
            (Finsupp.single 0 (d 0 - p₁) + Finsupp.single 1 (d 1 - q₁) +
              Finsupp.single 2 (d 2 - r₁)) g := by
  rw [MvPowerSeries.coeff_mul]
  let mk3 : ℕ × ℕ × ℕ → (Fin 3 →₀ ℕ) := fun t ↦
    Finsupp.single 0 t.1 + Finsupp.single 1 t.2.1 + Finsupp.single 2 t.2.2
  have hmk3 : ∀ (u : Fin 3 →₀ ℕ), mk3 (u 0, u 1, u 2) = u := fun u ↦ by
    ext i; fin_cases i <;> simp [mk3]
  have hbij : ∑ uv ∈ Finset.antidiagonal d,
        MvPowerSeries.coeff uv.1 f * MvPowerSeries.coeff uv.2 g =
      ∑ t ∈ (Finset.range (d 0 + 1) ×ˢ Finset.range (d 1 + 1) ×ˢ Finset.range (d 2 + 1)),
        MvPowerSeries.coeff (mk3 t) f *
          MvPowerSeries.coeff (mk3 (d 0 - t.1, d 1 - t.2.1, d 2 - t.2.2)) g := by
    refine Finset.sum_bij (fun uv _ ↦ (uv.1 0, uv.1 1, uv.1 2)) ?_ ?_ ?_ ?_
    · intro uv huv
      have heq : uv.1 + uv.2 = d := Finset.mem_antidiagonal.mp huv
      have h0 : uv.1 0 ≤ d 0 := by
        have h := DFunLike.congr_fun heq 0; simp only [Finsupp.add_apply] at h; omega
      have h1 : uv.1 1 ≤ d 1 := by
        have h := DFunLike.congr_fun heq 1; simp only [Finsupp.add_apply] at h; omega
      have h2 : uv.1 2 ≤ d 2 := by
        have h := DFunLike.congr_fun heq 2; simp only [Finsupp.add_apply] at h; omega
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h0),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1),
          Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩⟩
    · intro uv₁ huv₁ uv₂ huv₂ heq
      have h1 : uv₁.1 + uv₁.2 = d := Finset.mem_antidiagonal.mp huv₁
      have h2 : uv₂.1 + uv₂.2 = d := Finset.mem_antidiagonal.mp huv₂
      have hu1 : uv₁.1 = uv₂.1 := by
        rw [← hmk3 uv₁.1, ← hmk3 uv₂.1]
        have ha : uv₁.1 0 = uv₂.1 0 := congrArg Prod.fst heq
        have hb : uv₁.1 1 = uv₂.1 1 := congrArg (fun x ↦ x.2.1) heq
        have hc : uv₁.1 2 = uv₂.1 2 := congrArg (fun x ↦ x.2.2) heq
        rw [ha, hb, hc]
      ext1
      · exact hu1
      · exact add_left_cancel (h1.trans (hu1 ▸ h2.symm))
    · intro ⟨p₁, q₁, r₁⟩ ht
      rcases Finset.mem_product.mp ht with ⟨hp₁, hqr⟩
      rcases Finset.mem_product.mp hqr with ⟨hq₁, hr₁⟩
      rw [Finset.mem_range] at hp₁ hq₁ hr₁
      refine ⟨(mk3 (p₁, q₁, r₁), mk3 (d 0 - p₁, d 1 - q₁, d 2 - r₁)),
        Finset.mem_antidiagonal.mpr ?_, ?_⟩
      · ext i; fin_cases i <;> simp [mk3] <;> dsimp only at hp₁ hq₁ hr₁ ⊢ <;> omega
      · ext1 <;> simp [mk3]
    · intro uv huv
      have heq : uv.1 + uv.2 = d := Finset.mem_antidiagonal.mp huv
      have hu2 : mk3 (d 0 - uv.1 0, d 1 - uv.1 1, d 2 - uv.1 2) = uv.2 := by
        ext i; fin_cases i <;> simp [mk3, ← heq]
      rw [hmk3 uv.1, hu2]
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [Finset.sum_product]

/-- Formal perturbative PDE theorem `\eqref{eq:Tr_Loop_Eq_sG}`: `sgPertSeries D` satisfies
`\mathcal{P}_D Γ = (1 - ∂_φ^2 Γ)⁻¹ - 1` in `MvPowerSeries (Fin 3) ℝ` whenever all loop-order
scaling eigenvalues `sgPertEigenvalue D p q r` (`1 ≤ p`, `r ≤ q`) are nonzero. -/
theorem sgFormalP_D_sgPertSeries (D : ℝ)
    (hnonres : ∀ p q r : ℕ, 1 ≤ p → r ≤ q → sgPertEigenvalue D p q r ≠ 0) :
    sgFormalP_D D (sgPertSeries D) = (1 - sgDPhiSq (sgPertSeries D))⁻¹ - 1 := by
  let W := sgDPhiSq (sgPertSeries D)
  let H : MvPowerSeries (Fin 3) ℝ := fun d ↦ sgPertRHSCoeff D (d 0) (d 1) (d 2)
  have hH_eq : H = W + W * H := by
    ext d; change sgPertRHSCoeff D (d 0) (d 1) (d 2) =
      MvPowerSeries.coeff d W + MvPowerSeries.coeff d (W * H)
    have hW_coeff : ∀ p q r : ℕ,
        MvPowerSeries.coeff (Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r) W =
          ((2 * r + 2) * (2 * r + 1) : ℝ) * sgPertCoeff D p q (r + 1) := fun p q r ↦ by
      simp only [W, coeff_sgDPhiSq, coeff_sgPertSeries]
      have h0 : (Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r +
          Finsupp.single 2 (1 : ℕ) : Fin 3 →₀ ℕ) 0 = p := by simp
      have h1 : (Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r +
          Finsupp.single 2 (1 : ℕ) : Fin 3 →₀ ℕ) 1 = q := by simp
      have h2 : (Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r +
          Finsupp.single 2 (1 : ℕ) : Fin 3 →₀ ℕ) 2 = r + 1 := by simp
      have h2' : (Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r :
          Fin 3 →₀ ℕ) 2 = r := by simp
      rw [h0, h1, h2, h2']
    have hd_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) := by
      ext i; fin_cases i <;> simp
    have hWd : MvPowerSeries.coeff d W =
        ((2 * d 2 + 2) * (2 * d 2 + 1) : ℝ) * sgPertCoeff D (d 0) (d 1) (d 2 + 1) := by
      conv_lhs => rw [hd_eq]
      exact hW_coeff (d 0) (d 1) (d 2)
    have hWH : MvPowerSeries.coeff d (W * H) =
        ∑ p₁ ∈ Finset.Ico 1 (d 0), ∑ r₁ ∈ Finset.range (d 2 + 1),
          ∑ q₁ ∈ Finset.Icc r₁ (d 1),
            (((2 * r₁ + 2) * (2 * r₁ + 1) : ℝ) * sgPertCoeff D p₁ q₁ (r₁ + 1)) *
              sgPertRHSCoeff D (d 0 - p₁) (d 1 - q₁) (d 2 - r₁) := by
      rw [coeff_mul_fin3]
      simp_rw [hW_coeff]
      have hH_coeff : ∀ p q r : ℕ,
          MvPowerSeries.coeff (Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r) H =
            sgPertRHSCoeff D p q r := fun p q r ↦ by
        change sgPertRHSCoeff D _ _ _ = _
        have h0 : (Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r :
            Fin 3 →₀ ℕ) 0 = p := by simp
        have h1 : (Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r :
            Fin 3 →₀ ℕ) 1 = q := by simp
        have h2 : (Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r :
            Fin 3 →₀ ℕ) 2 = r := by simp
        rw [h0, h1, h2]
      simp_rw [hH_coeff]
      have hp_filter : ∀ F : ℕ → ℝ, F 0 = 0 → F (d 0) = 0 →
          ∑ p₁ ∈ Finset.range (d 0 + 1), F p₁ = ∑ p₁ ∈ Finset.Ico 1 (d 0), F p₁ := by
        intro F hF0 hFd
        rcases Nat.eq_zero_or_pos (d 0) with hd0 | hd0
        · simp [hd0, hF0]
        · rw [Finset.sum_range_succ, hFd, add_zero,
            show Finset.range (d 0) = insert 0 (Finset.Ico 1 (d 0)) by
              ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
            Finset.sum_insert (by simp), hF0, zero_add]
      rw [hp_filter (fun p₁ ↦ ∑ q₁ ∈ Finset.range (d 1 + 1), ∑ r₁ ∈ Finset.range (d 2 + 1),
          (((2 * r₁ + 2) * (2 * r₁ + 1) : ℝ) * sgPertCoeff D p₁ q₁ (r₁ + 1)) *
            sgPertRHSCoeff D (d 0 - p₁) (d 1 - q₁) (d 2 - r₁))
        (Finset.sum_eq_zero fun q₁ _ ↦ Finset.sum_eq_zero fun r₁ _ ↦ by
          rw [sgW_eq_zero_of_not_loop D (by omega), zero_mul])
        (Finset.sum_eq_zero fun q₁ _ ↦ Finset.sum_eq_zero fun r₁ _ ↦ by
          rw [Nat.sub_self, sgPertRHSCoeff_eq_zero_of_not_loop D (by omega), mul_zero])]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      by_cases hr₁_le : r₁ ≤ d 1
      · refine (Finset.sum_subset (fun q₁ hq₁ ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.mem_Icc.mp hq₁).2)) fun q₁ hq₁ hnot ↦ ?_).symm
        have hlt : q₁ < r₁ := by
          rw [Finset.mem_range] at hq₁; rw [Finset.mem_Icc] at hnot; omega
        rw [sgW_eq_zero_of_not_loop D (by omega), zero_mul]
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        exact Finset.sum_eq_zero fun q₁ hq₁ ↦ by
          have hlt : q₁ < r₁ := by rw [Finset.mem_range] at hq₁; omega
          rw [sgW_eq_zero_of_not_loop D (by omega), zero_mul]
    rcases Nat.eq_zero_or_pos (d 0) with hd0 | hd0
    · rw [hd0, sgPertRHSCoeff_apply, sgPertPair_zero_left, hWd, hd0, sgPertCoeff_apply,
        sgPertPair_zero_left, mul_zero, zero_add, hWH]
      exact (Finset.sum_eq_zero fun p₁ hp₁ ↦ by
        rw [Finset.mem_Ico] at hp₁; omega).symm
    · by_cases hr : d 2 ≤ d 1
      · rw [sgPertRHSCoeff_apply, sgPertPair_loop D hd0 hr, hWd, hWH]
      · have hle : 1 + d 1 ≤ d 2 := by omega
        have h0_1 : sgPertRHSCoeff D (d 0) (d 1) (d 2) = 0 :=
          sgPertRHSCoeff_eq_zero_of_not_loop D (by omega)
        have h0_2 : ((2 * d 2 + 2) * (2 * d 2 + 1) : ℝ) *
            sgPertCoeff D (d 0) (d 1) (d 2 + 1) = 0 :=
          sgW_eq_zero_of_not_loop D (by omega)
        have h0_3 : ∑ p₁ ∈ Finset.Ico 1 (d 0), ∑ r₁ ∈ Finset.range (d 2 + 1),
            ∑ q₁ ∈ Finset.Icc r₁ (d 1),
              (((2 * r₁ + 2) * (2 * r₁ + 1) : ℝ) * sgPertCoeff D p₁ q₁ (r₁ + 1)) *
                sgPertRHSCoeff D (d 0 - p₁) (d 1 - q₁) (d 2 - r₁) = 0 := by
          refine Finset.sum_eq_zero fun p₁ hp₁ ↦ Finset.sum_eq_zero fun r₁ hr₁ ↦
            Finset.sum_eq_zero fun q₁ hq₁ ↦ ?_
          have hp1 : 1 ≤ p₁ := (Finset.mem_Ico.mp hp₁).1
          have hp_lt : p₁ < d 0 := (Finset.mem_Ico.mp hp₁).2
          have hq_le : q₁ ≤ d 1 := (Finset.mem_Icc.mp hq₁).2
          have hr_le : r₁ ≤ d 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
          have h1 : r₁ ≤ q₁ := (Finset.mem_Icc.mp hq₁).1
          rw [sgPertRHSCoeff_eq_zero_of_not_loop D (by omega), mul_zero]
        rw [h0_1, hWd, h0_2, hWH, h0_3, add_zero]
  have hconst : MvPowerSeries.constantCoeff (1 - W) ≠ 0 := by
    have hW0 : MvPowerSeries.constantCoeff W = 0 := by
      change MvPowerSeries.coeff 0 W = 0
      rw [coeff_sgDPhiSq, coeff_sgPertSeries]
      have h0 : (Finsupp.single (2 : Fin 3) (1 : ℕ)) 0 = 0 := by simp
      rw [zero_add, h0, sgPertCoeff_apply, sgPertPair_zero_left]; simp
    rw [map_sub, map_one, hW0, sub_zero]; exact one_ne_zero
  have hinv : 1 + H = (1 - W)⁻¹ := (MvPowerSeries.eq_inv_iff_mul_eq_one hconst).mpr (by
    calc (1 + H) * (1 - W) = 1 + H - (W + H * W) := by ring
      _ = 1 + (H - (W + W * H)) := by rw [mul_comm H W]; ring
      _ = 1 := by rw [← hH_eq, sub_self, add_zero])
  have hH_inv : H = (1 - W)⁻¹ - 1 := eq_sub_of_add_eq' hinv
  rw [← hH_inv]
  ext d; rw [coeff_sgFormalP_D, coeff_sgPertSeries]
  change sgPertEigenvalue D (d 0) (d 1) (d 2) * sgPertCoeff D (d 0) (d 1) (d 2) =
    sgPertRHSCoeff D (d 0) (d 1) (d 2)
  rcases Nat.eq_zero_or_pos (d 0) with hd0 | hd0
  · rw [hd0, sgPertCoeff_apply, sgPertRHSCoeff_apply, sgPertPair_zero_left]; simp
  · by_cases hr : d 2 ≤ d 1
    · rw [sgPertCoeff_apply, sgPertRHSCoeff_apply, sgPertPair_loop D hd0 hr]; dsimp
      rw [mul_inv_cancel_left₀ (hnonres (d 0) (d 1) (d 2) hd0 hr)]
    · have hle : 1 + d 1 ≤ d 2 := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · rw [sgPertCoeff_apply, sgPertRHSCoeff_apply, sgPertPair_lt D hlt]; simp
      · rw [sgPertCoeff_apply, sgPertRHSCoeff_apply, sgPertPair_tree D hd0 heq]; dsimp
        split_ifs with hd1
        · rw [hd1, sgPertEigenvalue_apply,
            show (d 1 : ℝ) - (d 2 : ℝ) = -1 by rw [← heq]; push_cast; ring]
          ring
        · simp

private lemma sgPertEigenvalue_one (D : ℝ) (q r : ℕ) :
    sgPertEigenvalue D 1 q r = -(D - 2) * (1 + (q : ℝ) - (r : ℝ)) := by
  rw [sgPertEigenvalue_apply]; ring

private lemma sgPertEigenvalue_two_same (D : ℝ) (r : ℕ) :
    sgPertEigenvalue D 2 r r = -(D - 4) := by
  rw [sgPertEigenvalue_apply]; ring

private lemma sgPertEigenvalue_two_succ (D : ℝ) (r : ℕ) :
    sgPertEigenvalue D 2 (r + 1) r = -2 * (D - 3) := by
  rw [sgPertEigenvalue_apply]; push_cast; ring

/-- Tree-level coefficients in `\eqref{eq:expansion}`: `-α φ^2 / 2`, `+α g^2 φ^4 / 4!`,
`-α g^4 φ^6 / 6!`, `+α g^6 φ^8 / 8!`. -/
theorem sgPertCoeff_tree_values (D : ℝ) :
    sgPertCoeff D 1 0 1 = -1 / 2 ∧ sgPertCoeff D 1 1 2 = 1 / 24 ∧
      sgPertCoeff D 1 2 3 = -1 / 720 ∧ sgPertCoeff D 1 3 4 = 1 / 40320 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sgPertCoeff_tree D rfl] <;> norm_num

/-- One-loop tadpole coefficients in `\eqref{eq:expansion}` (`D ≠ 2`):
`-α g^2 φ^2 / (2(D-2))`, `+α g^4 φ^4 / (4!(D-2))`, `-α g^6 φ^6 / (6!(D-2))`, and vacuum
tadpole `+α / (D-2)`. -/
theorem sgPertCoeff_oneLoop_tadpoles {D : ℝ} (hD : D ≠ 2) :
    sgPertCoeff D 1 0 0 = 1 / (D - 2) ∧ sgPertCoeff D 1 1 1 = -1 / (2 * (D - 2)) ∧
      sgPertCoeff D 1 2 2 = 1 / (24 * (D - 2)) ∧ sgPertCoeff D 1 3 3 = -1 / (720 * (D - 2)) := by
  have h2 : D - 2 ≠ 0 := sub_ne_zero.mpr hD
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [sgPertCoeff_one D (by omega), sgPertCoeff_tree D rfl, sgPertEigenvalue_one]
      norm_num; field_simp [h2]; ring

/-- Two-loop and three-loop tadpole coefficients in `\eqref{eq:expansion}` (`D ≠ 2`):
vacuum `+α g^2 / (2(D-2)^2)`, 2-leg `-α g^4 φ^2 / (4(D-2)^2)`, 4-leg `+α g^6 φ^4 / (48(D-2)^2)`,
and 3-loop 2-leg `-α g^6 φ^2 / (12(D-2)^3)`. -/
theorem sgPertCoeff_multiLoop_tadpoles {D : ℝ} (hD : D ≠ 2) :
    sgPertCoeff D 1 1 0 = 1 / (2 * (D - 2) ^ 2) ∧
      sgPertCoeff D 1 2 1 = -1 / (4 * (D - 2) ^ 2) ∧
      sgPertCoeff D 1 3 2 = 1 / (48 * (D - 2) ^ 2) ∧
      sgPertCoeff D 1 3 1 = -1 / (12 * (D - 2) ^ 3) := by
  have h2 : D - 2 ≠ 0 := sub_ne_zero.mpr hD
  obtain ⟨_, h11, h22, h33⟩ := sgPertCoeff_oneLoop_tadpoles hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sgPertCoeff_one D (by omega), h11, sgPertEigenvalue_one]
    norm_num; field_simp [h2]; ring
  · rw [sgPertCoeff_one D (by omega), h22, sgPertEigenvalue_one]
    norm_num; field_simp [h2]; ring
  · rw [sgPertCoeff_one D (by omega), h33, sgPertEigenvalue_one]
    norm_num; field_simp [h2]; ring
  · rw [sgPertCoeff_one D (by omega), sgPertCoeff_one D (by omega), h33,
      sgPertEigenvalue_one, sgPertEigenvalue_one]
    norm_num; field_simp [h2]; ring

private lemma sgPertRHSCoeff_one (D : ℝ) (q r : ℕ) :
    sgPertRHSCoeff D 1 q r =
      if r ≤ q then ((2 * r + 2) * (2 * r + 1) : ℝ) * sgPertCoeff D 1 q (r + 1) else 0 := by
  split_ifs with hr
  · rw [sgPertRHSCoeff_apply, sgPertPair_loop D (by omega) hr, Finset.Ico_self, Finset.sum_empty,
      add_zero]
  · exact sgPertRHSCoeff_eq_zero_of_not_loop D (by omega)

private lemma sgPertCoeff_two (D : ℝ) {q r : ℕ} (hr : r ≤ q) :
    sgPertCoeff D 2 q r = (sgPertEigenvalue D 2 q r)⁻¹ *
      (((2 * r + 2) * (2 * r + 1) : ℝ) * sgPertCoeff D 2 q (r + 1) +
        ∑ r₁ ∈ Finset.range (r + 1), ∑ q₁ ∈ Finset.Icc r₁ q,
          (((2 * r₁ + 2) * (2 * r₁ + 1) : ℝ) * sgPertCoeff D 1 q₁ (r₁ + 1)) *
            sgPertRHSCoeff D 1 (q - q₁) (r - r₁)) := by
  rw [sgPertCoeff_loop D (by omega) hr,
    show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]

/-- One-loop bubble coefficients in `\eqref{eq:expansion}` (`D ≠ 4`):
vacuum `+α^2 / (4-D)`, 2-leg `+α^2 g^2 φ^2 / (D-4)`, and 4-leg `-α^2 g^4 φ^4 / (3(D-4))`. -/
theorem sgPertCoeff_oneLoop_bubbles {D : ℝ} (hD : D ≠ 4) :
    sgPertCoeff D 2 0 0 = 1 / (4 - D) ∧ sgPertCoeff D 2 1 1 = 1 / (D - 4) ∧
      sgPertCoeff D 2 2 2 = -1 / (3 * (D - 4)) := by
  have h4 : D - 4 ≠ 0 := sub_ne_zero.mpr hD
  have h4' : 4 - D ≠ 0 := sub_ne_zero.mpr hD.symm
  obtain ⟨t0, t1, t2, _⟩ := sgPertCoeff_tree_values D
  have hz : ∀ q : ℕ, sgPertCoeff D 2 q (q + 1) = 0 := fun q ↦ by
    rw [sgPertCoeff_apply, sgPertPair_tree D (by omega) (by omega : 1 + q = q + 1)]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [sgPertCoeff_two D (by omega), hz 0, sgPertEigenvalue_two_same]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.Icc_self,
      Finset.sum_singleton, Nat.sub_self, le_refl, ↓reduceIte, mul_zero,
      sgPertRHSCoeff_one, t0]
    field_simp [h4, h4']; ring
  · rw [sgPertCoeff_two D (by omega), hz 1, sgPertEigenvalue_two_same]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.Icc_self,
      show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_insert, Finset.mem_singleton,
      zero_ne_one, not_false_eq_true, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self,
      sgPertRHSCoeff_one, t0, t1]
    norm_num; field_simp [h4]; ring
  · rw [sgPertCoeff_two D (by omega), hz 2, sgPertEigenvalue_two_same]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.Icc_self,
      show Finset.Icc 0 2 = {0, 1, 2} by decide,
      show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
      Finset.sum_singleton, Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
      sgPertRHSCoeff_one, t0, t1, t2]
    norm_num
    rw [sgPertCoeff_apply] at t0 t2
    simp only [t0, t2]
    field_simp [h4]; ring

/-- Two-loop sunrise plus bubble-tadpole coefficient in `\eqref{eq:expansion}`
(`D ≠ 2, 3, 4`): `+(3D - 8) α^2 g^4 φ^2 / ((D - 4)(D - 3)(D - 2))`. -/
theorem sgPertCoeff_twoLoop_sunriseBubble {D : ℝ} (hD2 : D ≠ 2) (hD3 : D ≠ 3) (hD4 : D ≠ 4) :
    sgPertCoeff D 2 2 1 = (3 * D - 8) / ((D - 4) * (D - 3) * (D - 2)) := by
  have h2 : D - 2 ≠ 0 := sub_ne_zero.mpr hD2
  have h3 : D - 3 ≠ 0 := sub_ne_zero.mpr hD3
  have h4 : D - 4 ≠ 0 := sub_ne_zero.mpr hD4
  obtain ⟨t0, t1, _, _⟩ := sgPertCoeff_tree_values D
  obtain ⟨_, o1, o2, _⟩ := sgPertCoeff_oneLoop_tadpoles hD2
  obtain ⟨_, _, b2⟩ := sgPertCoeff_oneLoop_bubbles hD4
  rw [sgPertCoeff_two D (by omega), b2, sgPertEigenvalue_two_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show Finset.Icc 0 2 = {0, 1, 2} by decide,
    show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
    sgPertRHSCoeff_one, t0, t1, o1, o2]
  norm_num
  rw [sgPertCoeff_apply] at t0 t1 o1 o2
  simp only [t0, t1, o1, o2]
  field_simp [h2, h3, h4]; ring

/-- All 16 explicit coefficients of `\Gamma^{\mathrm{tr}}(D, φ, α, g)` in `\eqref{eq:expansion}`
for generic dimension `D ≠ 2, 3, 4`. -/
theorem sgPertCoeff_all_sixteen_expansion {D : ℝ} (hD2 : D ≠ 2) (hD3 : D ≠ 3) (hD4 : D ≠ 4) :
    (sgPertCoeff D 1 0 1 = -1 / 2 ∧ sgPertCoeff D 1 1 2 = 1 / 24 ∧
      sgPertCoeff D 1 2 3 = -1 / 720 ∧ sgPertCoeff D 1 3 4 = 1 / 40320) ∧
    (sgPertCoeff D 1 1 1 = -1 / (2 * (D - 2)) ∧ sgPertCoeff D 1 2 2 = 1 / (24 * (D - 2)) ∧
      sgPertCoeff D 1 3 3 = -1 / (720 * (D - 2))) ∧
    (sgPertCoeff D 2 1 1 = 1 / (D - 4) ∧ sgPertCoeff D 2 2 2 = -1 / (3 * (D - 4))) ∧
    (sgPertCoeff D 1 2 1 = -1 / (4 * (D - 2) ^ 2) ∧
      sgPertCoeff D 1 3 2 = 1 / (48 * (D - 2) ^ 2)) ∧
    (sgPertCoeff D 2 2 1 = (3 * D - 8) / ((D - 4) * (D - 3) * (D - 2)) ∧
      sgPertCoeff D 1 3 1 = -1 / (12 * (D - 2) ^ 3)) ∧
    (sgPertCoeff D 1 0 0 = 1 / (D - 2) ∧ sgPertCoeff D 1 1 0 = 1 / (2 * (D - 2) ^ 2) ∧
      sgPertCoeff D 2 0 0 = 1 / (4 - D)) := by
  obtain ⟨ht0, ht1, ht2, ht3⟩ := sgPertCoeff_tree_values D
  obtain ⟨hv0, ho1, ho2, ho3⟩ := sgPertCoeff_oneLoop_tadpoles hD2
  obtain ⟨hv1, hm1, hm2, hm3⟩ := sgPertCoeff_multiLoop_tadpoles hD2
  obtain ⟨hv2, hb1, hb2⟩ := sgPertCoeff_oneLoop_bubbles hD4
  exact ⟨⟨ht0, ht1, ht2, ht3⟩, ⟨ho1, ho2, ho3⟩, ⟨hb1, hb2⟩, ⟨hm1, hm2⟩,
    ⟨sgPertCoeff_twoLoop_sunriseBubble hD2 hD3 hD4, hm3⟩, ⟨hv0, hv1, hv2⟩⟩

/-! ### Section 2: Feynman diagram evaluations via `PaperLib` Hepp bounds -/

/-- Single-vertex multigraph with `n` tadpole self-loops (`C_1` for `n = 1`, two-loop tadpole
for `n = 2`, three-loop tadpole for `n = 3`, and general `n`-tadpole daisy graph). -/
def daisyLoopGraph (n : ℕ) : Graph Unit (Fin n) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink _ _ _ := True
  isLink_symm _ _ := ⟨fun _ _ h ↦ h⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ _ _ := Or.inl (Subsingleton.elim _ _)
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨(), (), trivial⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Unfolding characterization of `daisyLoopGraph`. -/
theorem daisyLoopGraph_def (n : ℕ) :
    V(daisyLoopGraph n) = Set.univ ∧ E(daisyLoopGraph n) = Set.univ ∧
      ∀ e x y, (daisyLoopGraph n).IsLink e x y ↔ True := by
  unfold daisyLoopGraph; exact ⟨rfl, rfl, fun _ _ _ ↦ Iff.rfl⟩

/-- Vertex set of `daisyLoopGraph n` is `Set.univ`. -/
@[simp, grind =] theorem vertexSet_daisyLoopGraph (n : ℕ) : V(daisyLoopGraph n) = Set.univ := by
  unfold daisyLoopGraph; rfl

/-- Edge set of `daisyLoopGraph n` is `Set.univ`. -/
@[simp, grind =] theorem edgeSet_daisyLoopGraph (n : ℕ) : E(daisyLoopGraph n) = Set.univ := by
  unfold daisyLoopGraph; rfl

/-- Link characterization of `daisyLoopGraph n`. -/
theorem daisyLoopGraph_isLink (n : ℕ) (e : Fin n) (x y : Unit) :
    (daisyLoopGraph n).IsLink e x y ↔ True := by
  unfold daisyLoopGraph; rfl

private lemma daisyLoopGraph_connected (n : ℕ) : (daisyLoopGraph n).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  exact ⟨⟨(), Set.mem_univ _⟩,
    fun ⟨⟩ ⟨⟩ _ _ ↦ Graph.Reachable.refl (Set.mem_univ () : () ∈ V(daisyLoopGraph n))⟩

private lemma daisyLoopGraph_cyclomaticNumber (n : ℕ) :
    (daisyLoopGraph n).cyclomaticNumber = n := by
  rw [Graph.cyclomaticNumber_def,
    Graph.componentCount_eq_one_iff.mpr (daisyLoopGraph_connected n),
    vertexSet_daisyLoopGraph, edgeSet_daisyLoopGraph, Set.ncard_univ, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_unique]
  omega

private noncomputable def daisyDeleteEdgeIso (n : ℕ) (e : Fin (n + 1)) :
    Graph.Iso (daisyLoopGraph n) ((daisyLoopGraph (n + 1)).deleteEdges {e}) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨x.1, Set.mem_univ _⟩
      invFun := fun y ↦ ⟨y.1, Set.mem_univ _⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  edgeEquiv := Equiv.ofBijective
    (fun i : E(daisyLoopGraph n) ↦
      (⟨e.succAbove i.1, Set.mem_univ _, Fin.succAbove_ne e i.1⟩ :
        E((daisyLoopGraph (n + 1)).deleteEdges {e})))
    ⟨fun ⟨i, _⟩ ⟨j, _⟩ h ↦
        Subtype.ext (Fin.succAbove_right_injective (congrArg Subtype.val h)),
      fun ⟨f, _, hf⟩ ↦
        let ⟨i, hi⟩ := Fin.exists_succAbove_eq hf
        ⟨⟨i, Set.mem_univ _⟩, Subtype.ext hi⟩⟩
  map_isLink_iff := fun ⟨i, _⟩ ⟨_, _⟩ ⟨_, _⟩ ↦ by
    simp only [Graph.deleteEdges_isLink, Set.mem_singleton_iff, daisyLoopGraph_isLink,
      true_and, iff_true]
    exact Fin.succAbove_ne e i

/-- Exact rational Hepp bound `(daisyLoopGraph n).heppBound = (cyclicMultigraph 1).heppBound ^ n`
for all `n : ℕ`. -/
theorem heppBound_daisyLoopGraph (n : ℕ) :
    (daisyLoopGraph n).heppBound = (Graph.cyclicMultigraph 1).heppBound ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Graph.heppBound_of_edgeSet_eq_empty (by ext e; exact e.elim0)
  | succ n ih =>
    have hOm : (daisyLoopGraph (n + 1)).heppOmega =
        ((n + 1 : ℕ) : RatFunc ℚ) * (1 - RatFunc.X / 2) := by
      rw [Graph.heppOmega_eq, edgeSet_daisyLoopGraph, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin, daisyLoopGraph_cyclomaticNumber]
      simp only [Nat.cast_add, Nat.cast_one, map_div₀, map_add, map_one, map_ofNat, map_natCast]
      ring
    rw [Graph.heppBound_rec_finset (G := daisyLoopGraph (n + 1)) Finset.univ (by simp)
      Finset.univ_nonempty, hOm]
    simp_rw [fun e : Fin (n + 1) ↦ (daisyDeleteEdgeIso n e).heppBound_eq.symm]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ih, heppBound_cycle 1]
    have hn : ((n + 1 : ℕ) : RatFunc ℚ) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [Nat.cast_one, map_one]
    have hne : (1 - RatFunc.X / 2 : RatFunc ℚ) ≠ 0 := fun h ↦ by
      have h1 : RatFunc.eval (algebraMap ℚ ℝ) 0 (1 - RatFunc.X / 2) = 0 := by rw [h]; simp
      have h2 : RatFunc.eval (algebraMap ℚ ℝ) 0 (1 - RatFunc.X / 2) = 1 := by
        have hx : (1 - RatFunc.X / 2 : RatFunc ℚ) =
            algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 -
              Polynomial.C (1 / 2 : ℚ) * Polynomial.X) := by
          simp only [map_sub, map_one, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
          rw [map_div₀, map_one, map_ofNat]; ring
        rw [hx, RatFunc.eval_algebraMap]
        simp
      linarith
    field_simp [hn, hne]; ring

private lemma eval_ratFunc_div_local (D : ℝ) {p q : Polynomial ℚ}
    (hq : q.eval₂ (algebraMap ℚ ℝ) D ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℝ) D
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) q) =
      p.eval₂ (algebraMap ℚ ℝ) D / q.eval₂ (algebraMap ℚ ℝ) D := by
  let r := algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) q
  have hev := congrArg (Polynomial.eval₂ (algebraMap ℚ ℝ) D)
    ((RatFunc.num_mul_eq_mul_denom_iff (x := r) (fun h ↦ hq (by simp [h]))).mpr rfl)
  simp only [Polynomial.eval₂_mul] at hev
  exact (div_eq_div_iff (fun h0 ↦ hq (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero
    (algebraMap ℚ ℝ) D (RatFunc.denom_div_dvd p q) h0)) hq).mpr hev

/-- Real Hepp bound evaluation of `daisyLoopGraph n` (`n`-tadpole daisy graph) for `D ≠ 2`:
`(daisyLoopGraph n).heppBoundEval D = (1 / (1 - D / 2)) ^ n`. -/
theorem heppBoundEval_daisyLoopGraph (n : ℕ) {D : ℝ} (hD : D ≠ 2) :
    (daisyLoopGraph n).heppBoundEval D = (1 / (1 - D / 2)) ^ n := by
  let qBase : Polynomial ℚ := 1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X
  let q : Polynomial ℚ := qBase ^ n
  have hq : q.eval₂ (algebraMap ℚ ℝ) D ≠ 0 := by
    simp only [q, qBase, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, eq_ratCast]
    refine pow_ne_zero n fun h ↦ hD ?_
    norm_num at h; linarith
  have hqBase : algebraMap (Polynomial ℚ) (RatFunc ℚ) qBase = 1 - RatFunc.X / 2 := by
    simp only [qBase, map_sub, map_one, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [map_div₀, map_one, map_ofNat]; ring
  have hrat : (daisyLoopGraph n).heppBound =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 / algebraMap (Polynomial ℚ) (RatFunc ℚ) q := by
    rw [heppBound_daisyLoopGraph, heppBound_cycle 1, Nat.cast_one, map_one, div_pow,
      show q = qBase ^ n from rfl, map_pow, hqBase, one_pow]
    simp only [map_one]
  rw [Graph.heppBoundEval_apply, hrat, eval_ratFunc_div_local D hq]
  simp only [q, qBase, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, eq_ratCast, one_div, inv_pow]
  norm_num; congr 1; ring

private lemma inv_one_sub_half_eq {D : ℝ} (hD : D ≠ 2) :
    (1 : ℝ) / (1 - D / 2) = -2 / (D - 2) := by
  rw [div_eq_div_iff (fun h ↦ hD (by linarith)) (sub_ne_zero.mpr hD)]; ring

private lemma two_div_two_sub_half_eq {D : ℝ} (hD : D ≠ 4) :
    (2 : ℝ) / (2 - D / 2) = -4 / (D - 4) := by
  rw [div_eq_div_iff (fun h ↦ hD (by linarith)) (sub_ne_zero.mpr hD)]; ring

/-- Diagrammatic evaluation of the 1-loop tadpoles (`2`-, `4`-, and `6`-leg, §3.2) via
`(Graph.cyclicMultigraph 1).heppBoundEval D`, matching `sgPertCoeff` in `\eqref{eq:expansion}`. -/
theorem diagram_oneLoop_tadpoles (α g : ℝ) {D : ℝ} (hD : D ≠ 2) :
    (sgVertexCoupling α g 4 * (1 / 2) * (Graph.cyclicMultigraph 1).heppBoundEval D =
        (1 / 2) * α * g ^ 2 * (1 / (1 - D / 2)) ∧
      (sgVertexCoupling α g 4 * (1 / 2) * (Graph.cyclicMultigraph 1).heppBoundEval D) /
          ((2 : ℕ).factorial : ℝ) =
        sgPertCoeff D 1 1 1 * α * g ^ 2) ∧
    (sgVertexCoupling α g 6 * (1 / 2) * (Graph.cyclicMultigraph 1).heppBoundEval D =
        -(1 / 2) * α * g ^ 4 * (1 / (1 - D / 2)) ∧
      (sgVertexCoupling α g 6 * (1 / 2) * (Graph.cyclicMultigraph 1).heppBoundEval D) /
          ((4 : ℕ).factorial : ℝ) =
        sgPertCoeff D 1 2 2 * α * g ^ 4) ∧
    (sgVertexCoupling α g 8 * (1 / 2) * (Graph.cyclicMultigraph 1).heppBoundEval D =
        (1 / 2) * α * g ^ 6 * (1 / (1 - D / 2)) ∧
      (sgVertexCoupling α g 8 * (1 / 2) * (Graph.cyclicMultigraph 1).heppBoundEval D) /
          ((6 : ℕ).factorial : ℝ) =
        sgPertCoeff D 1 3 3 * α * g ^ 6) := by
  have h2 : D - 2 ≠ 0 := sub_ne_zero.mpr hD
  have hc1 : (Graph.cyclicMultigraph 1).heppBoundEval D = 1 / (1 - D / 2) := by
    simpa using heppBoundEval_cycle 1 (by norm_num; exact hD : D ≠ 2 * (1 : ℕ))
  obtain ⟨_, h4, h6, h8⟩ := sgVertexCoupling_low_orders α g
  obtain ⟨_, p11, p22, p33⟩ := sgPertCoeff_oneLoop_tadpoles hD
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h4, hc1]; ring
  · rw [h4, hc1, inv_one_sub_half_eq hD, p11]; norm_num; field_simp [h2]
  · rw [h6, hc1]; ring
  · rw [h6, hc1, inv_one_sub_half_eq hD, p22]; norm_num; field_simp [h2]
  · rw [h8, hc1]; ring
  · rw [h8, hc1, inv_one_sub_half_eq hD, p33]; norm_num; field_simp [h2]

/-- Diagrammatic evaluation of the 1-loop bubbles (`2`- and `4`-leg, §3.2) via
`(Graph.cyclicMultigraph 2).heppBoundEval D`, matching `sgPertCoeff` in `\eqref{eq:expansion}`. -/
theorem diagram_oneLoop_bubbles (α g : ℝ) {D : ℝ} (hD : D ≠ 4) :
    (sgVertexCoupling α g 4 * sgVertexCoupling α g 2 * (1 / 2) *
        (Graph.cyclicMultigraph 2).heppBoundEval D =
        -(1 / 2) * α ^ 2 * g ^ 2 * (2 / (2 - D / 2)) ∧
      (sgVertexCoupling α g 4 * sgVertexCoupling α g 2 * (1 / 2) *
          (Graph.cyclicMultigraph 2).heppBoundEval D) / ((2 : ℕ).factorial : ℝ) =
        sgPertCoeff D 2 1 1 * α ^ 2 * g ^ 2) ∧
    ((sgVertexCoupling α g 6 * sgVertexCoupling α g 2 * (1 / 2) +
          3 * (sgVertexCoupling α g 4 ^ 2 * (1 / 2))) *
        (Graph.cyclicMultigraph 2).heppBoundEval D =
        2 * α ^ 2 * g ^ 4 * (2 / (2 - D / 2)) ∧
      ((sgVertexCoupling α g 6 * sgVertexCoupling α g 2 * (1 / 2) +
            3 * (sgVertexCoupling α g 4 ^ 2 * (1 / 2))) *
          (Graph.cyclicMultigraph 2).heppBoundEval D) / ((4 : ℕ).factorial : ℝ) =
        sgPertCoeff D 2 2 2 * α ^ 2 * g ^ 4) := by
  have h4 : D - 4 ≠ 0 := sub_ne_zero.mpr hD
  have hc2 : (Graph.cyclicMultigraph 2).heppBoundEval D = 2 / (2 - D / 2) := by
    simpa using heppBoundEval_cycle 2 (by norm_num; exact hD : D ≠ 2 * (2 : ℕ))
  obtain ⟨h2, h4v, h6, _⟩ := sgVertexCoupling_low_orders α g
  obtain ⟨_, b11, b22⟩ := sgPertCoeff_oneLoop_bubbles hD
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h4v, h2, hc2]; ring
  · rw [h4v, h2, hc2, two_div_two_sub_half_eq hD, b11]; norm_num; field_simp [h4]; ring
  · rw [h6, h2, h4v, hc2]; ring
  · rw [h6, h2, h4v, hc2, two_div_two_sub_half_eq hD, b22]; norm_num; field_simp [h4]; ring

/-- Diagrammatic evaluation of the 2-loop double tadpoles (`2`- and `4`-leg, §3.2) via
`(twoLoopTadpole 1 1).heppBoundEval D`, matching `sgPertCoeff` in `\eqref{eq:expansion}`. -/
theorem diagram_twoLoop_doubleTadpoles (α g : ℝ) {D : ℝ} (hD : D ≠ 2) :
    (sgVertexCoupling α g 6 * (1 / 8) * (twoLoopTadpole 1 1).heppBoundEval D =
        -(1 / 8) * α * g ^ 4 * (1 / (1 - D / 2) ^ 2) ∧
      (sgVertexCoupling α g 6 * (1 / 8) * (twoLoopTadpole 1 1).heppBoundEval D) /
          ((2 : ℕ).factorial : ℝ) =
        sgPertCoeff D 1 2 1 * α * g ^ 4) ∧
    (sgVertexCoupling α g 8 * (1 / 8) * (twoLoopTadpole 1 1).heppBoundEval D =
        (1 / 8) * α * g ^ 6 * (1 / (1 - D / 2) ^ 2) ∧
      (sgVertexCoupling α g 8 * (1 / 8) * (twoLoopTadpole 1 1).heppBoundEval D) /
          ((4 : ℕ).factorial : ℝ) =
        sgPertCoeff D 1 3 2 * α * g ^ 6) := by
  have h2 : D - 2 ≠ 0 := sub_ne_zero.mpr hD
  have ht2 : (twoLoopTadpole 1 1).heppBoundEval D = 1 / (1 - D / 2) ^ 2 := by
    have h := heppBoundEval_twoLoopTadpole 1 1
      (by norm_num; exact hD : D ≠ 2 * (1 : ℕ)) (by norm_num; exact hD : D ≠ 2 * (1 : ℕ))
    push_cast at h; rw [h, ← sq, one_div, inv_pow, ← one_div]
  obtain ⟨_, _, h6, h8⟩ := sgVertexCoupling_low_orders α g
  obtain ⟨_, m21, m32, _⟩ := sgPertCoeff_multiLoop_tadpoles hD
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h6, ht2]; ring
  · rw [h6, ht2, ← one_div_pow, inv_one_sub_half_eq hD, m21]; norm_num; field_simp [h2]; ring
  · rw [h8, ht2]; ring
  · rw [h8, ht2, ← one_div_pow, inv_one_sub_half_eq hD, m32]; norm_num; field_simp [h2]; ring

/-- Diagrammatic evaluation of the 2-loop sunrise (`Θ_{1,1,1}`) plus two bubble-tadpoles
(`twoLoopTadpole 1 2 = C_1 ∨ C_2`) and the 3-loop triple tadpole (`daisyLoopGraph 3 = C_1^3`),
matching line 5 of `\eqref{eq:expansion}`. -/
theorem diagram_twoLoop_sunrise_and_threeLoop_tadpole (α g : ℝ)
    {D : ℝ} (hD2 : D ≠ 2) (hD3 : D ≠ 3) (hD4 : D ≠ 4) :
    let sunrise := sgVertexCoupling α g 4 ^ 2 * (1 / 6) * (Graph.thetaGraph 1 1 1).heppBoundEval D
    let bubbleTadpole :=
      sgVertexCoupling α g 6 * sgVertexCoupling α g 2 * (1 / 4) *
        (twoLoopTadpole 1 2).heppBoundEval D
    let tripleTadpole :=
      sgVertexCoupling α g 8 * (1 / 48) * (daisyLoopGraph 3).heppBoundEval D
    (sunrise = (1 / 2) * α ^ 2 * g ^ 4 * (1 / (3 - D)) * (2 / (2 - D / 2)) ∧
      bubbleTadpole = (1 / 4) * α ^ 2 * g ^ 4 * (1 / (1 - D / 2)) * (2 / (2 - D / 2)) ∧
      (sunrise + 2 * bubbleTadpole) / ((2 : ℕ).factorial : ℝ) =
        sgPertCoeff D 2 2 1 * α ^ 2 * g ^ 4) ∧
    (tripleTadpole = (1 / 48) * α * g ^ 6 * (1 / (1 - D / 2) ^ 3) ∧
      tripleTadpole / ((2 : ℕ).factorial : ℝ) = sgPertCoeff D 1 3 1 * α * g ^ 6) := by
  intro sunrise bubbleTadpole tripleTadpole
  have h2 : D - 2 ≠ 0 := sub_ne_zero.mpr hD2
  have h3 : D - 3 ≠ 0 := sub_ne_zero.mpr hD3
  have h4 : D - 4 ≠ 0 := sub_ne_zero.mpr hD4
  obtain ⟨hv2, hv4, hv6, hv8⟩ := sgVertexCoupling_low_orders α g
  have hth : (Graph.thetaGraph 1 1 1).heppBoundEval D = (3 / (3 - D)) * (2 / (2 - D / 2)) :=
    (heppBoundEval_banana_three hD3 hD4).1
  have hbt : (twoLoopTadpole 1 2).heppBoundEval D = (1 / (1 - D / 2)) * (2 / (2 - D / 2)) := by
    have h := heppBoundEval_twoLoopTadpole 1 2
      (by norm_num; exact hD2 : D ≠ 2 * (1 : ℕ)) (by norm_num; exact hD4 : D ≠ 2 * (2 : ℕ))
    push_cast at h; exact h
  have hd3 : (daisyLoopGraph 3).heppBoundEval D = 1 / (1 - D / 2) ^ 3 := by
    rw [heppBoundEval_daisyLoopGraph 3 hD2, one_div, inv_pow, ← one_div]
  have hsun : sunrise = (1 / 2) * α ^ 2 * g ^ 4 * (1 / (3 - D)) * (2 / (2 - D / 2)) := by
    dsimp [sunrise]; rw [hv4, hth]; ring
  have hbub : bubbleTadpole =
      (1 / 4) * α ^ 2 * g ^ 4 * (1 / (1 - D / 2)) * (2 / (2 - D / 2)) := by
    dsimp [bubbleTadpole]; rw [hv6, hv2, hbt]; ring
  have htri : tripleTadpole = (1 / 48) * α * g ^ 6 * (1 / (1 - D / 2) ^ 3) := by
    dsimp [tripleTadpole]; rw [hv8, hd3]; ring
  refine ⟨⟨hsun, hbub, ?_⟩, ⟨htri, ?_⟩⟩
  · have h3D : (1 : ℝ) / (3 - D) = -1 / (D - 3) := by
      rw [div_eq_div_iff (sub_ne_zero.mpr hD3.symm) h3]; ring
    rw [hsun, hbub, h3D, inv_one_sub_half_eq hD2, two_div_two_sub_half_eq hD4,
      sgPertCoeff_twoLoop_sunriseBubble hD2 hD3 hD4]
    norm_num; field_simp [h2, h3, h4]; ring
  · obtain ⟨_, _, _, m31⟩ := sgPertCoeff_multiLoop_tadpoles hD2
    rw [htri, ← one_div_pow, inv_one_sub_half_eq hD2, m31]; norm_num; field_simp [h2]; ring

/-- Diagrammatic evaluation of the 1- and 2-loop vacuum diagrams (§3.2, line 6 of
`\eqref{eq:expansion}` and `\eqref{eq:tadpoleexample}`). -/
theorem diagram_vacuum_diagrams (α g : ℝ) {D : ℝ} (hD2 : D ≠ 2) (hD4 : D ≠ 4) :
    sgVertexCoupling α g 2 * (1 / 2) * (Graph.cyclicMultigraph 1).heppBoundEval D =
        sgPertCoeff D 1 0 0 * α ∧
      sgVertexCoupling α g 4 * (1 / 8) * (twoLoopTadpole 1 1).heppBoundEval D =
        sgPertCoeff D 1 1 0 * α * g ^ 2 ∧
      sgVertexCoupling α g 2 ^ 2 * (1 / 4) * (Graph.cyclicMultigraph 2).heppBoundEval D =
        sgPertCoeff D 2 0 0 * α ^ 2 := by
  have h2 : D - 2 ≠ 0 := sub_ne_zero.mpr hD2
  have h4 : D - 4 ≠ 0 := sub_ne_zero.mpr hD4
  have hc1 : (Graph.cyclicMultigraph 1).heppBoundEval D = 1 / (1 - D / 2) := by
    simpa using heppBoundEval_cycle 1 (by norm_num; exact hD2 : D ≠ 2 * (1 : ℕ))
  have hc2 : (Graph.cyclicMultigraph 2).heppBoundEval D = 2 / (2 - D / 2) := by
    simpa using heppBoundEval_cycle 2 (by norm_num; exact hD4 : D ≠ 2 * (2 : ℕ))
  have ht2 : (twoLoopTadpole 1 1).heppBoundEval D = 1 / (1 - D / 2) ^ 2 := by
    have h := heppBoundEval_twoLoopTadpole 1 1
      (by norm_num; exact hD2 : D ≠ 2 * (1 : ℕ)) (by norm_num; exact hD2 : D ≠ 2 * (1 : ℕ))
    push_cast at h; rw [h, ← sq, one_div, inv_pow, ← one_div]
  obtain ⟨hv2, hv4, _, _⟩ := sgVertexCoupling_low_orders α g
  obtain ⟨p100, _, _, _⟩ := sgPertCoeff_oneLoop_tadpoles hD2
  obtain ⟨p110, _, _, _⟩ := sgPertCoeff_multiLoop_tadpoles hD2
  obtain ⟨p200, _, _⟩ := sgPertCoeff_oneLoop_bubbles hD4
  refine ⟨?_, ?_, ?_⟩
  · rw [hv2, hc1, inv_one_sub_half_eq hD2, p100]; field_simp [h2]
  · rw [hv4, ht2, ← one_div_pow, inv_one_sub_half_eq hD2, p110]; field_simp [h2]; ring
  · rw [hv2, hc2, two_div_two_sub_half_eq hD4, p200]; field_simp [h4]; ring

/-! ### Section 3: Dimensional regularization (`D = 2 - ε`) and daisy resummation -/

/-- Dimensional regularization (`D = 2 - ε`, `ε ≠ 0`) evaluation `\mathcal{H}_{2-ε}(C_1) = 2 / ε`
and `\mathcal{H}_{2-ε}(\text{daisy}_n) = (2 / ε)^n`. -/
theorem heppBoundEval_daisyLoopGraph_dimReg (n : ℕ) {ε : ℝ} (hε : ε ≠ 0) :
    (Graph.cyclicMultigraph 1).heppBoundEval (2 - ε) = 2 / ε ∧
      (daisyLoopGraph n).heppBoundEval (2 - ε) = (2 / ε) ^ n := by
  have hD : (2 : ℝ) - ε ≠ 2 := by intro h; apply hε; linarith
  have hc1 : (Graph.cyclicMultigraph 1).heppBoundEval (2 - ε) = 2 / ε := by
    have h := heppBoundEval_cycle 1
      (by norm_num; intro h; apply hε; linarith : (2 : ℝ) - ε ≠ 2 * (1 : ℕ))
    push_cast at h; rw [h, inv_one_sub_half_eq hD]; field_simp [hε]; ring
  refine ⟨hc1, ?_⟩
  rw [heppBoundEval_daisyLoopGraph n hD, inv_one_sub_half_eq hD]
  congr 1; field_simp [hε]; ring

/-- Dimensional-regularization evaluations of the 1-loop vacuum tadpole
`\eqref{eq:tadpoleexample}` (`-α / ε`) and 2-loop tadpole (`-(1 / 2!) α g^4 / ε^2`). -/
theorem tadpoles_dimReg (α g : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    sgVertexCoupling α g 2 * (1 / 2) * (Graph.cyclicMultigraph 1).heppBoundEval (2 - ε) =
        -α / ε ∧
      sgVertexCoupling α g 6 * (1 / 8) * (twoLoopTadpole 1 1).heppBoundEval (2 - ε) =
        -(1 / 2) * (α * g ^ 4 / ε ^ 2) := by
  have hD : (2 : ℝ) - ε ≠ 2 := by intro h; apply hε; linarith
  obtain ⟨hc1, _⟩ := heppBoundEval_daisyLoopGraph_dimReg 1 hε
  have ht2 : (twoLoopTadpole 1 1).heppBoundEval (2 - ε) = (2 / ε) ^ 2 := by
    have h := heppBoundEval_twoLoopTadpole 1 1
      (by norm_num; intro h; apply hε; linarith : (2 : ℝ) - ε ≠ 2 * (1 : ℕ))
      (by norm_num; intro h; apply hε; linarith : (2 : ℝ) - ε ≠ 2 * (1 : ℕ))
    push_cast at h; rw [h, ← sq, one_div, inv_pow, ← one_div, ← one_div_pow,
      inv_one_sub_half_eq hD]
    congr 1; field_simp [hε]; ring
  obtain ⟨hv2, _, hv6, _⟩ := sgVertexCoupling_low_orders α g
  refine ⟨?_, ?_⟩
  · rw [hv2, hc1]; ring
  · rw [hv6, ht2]; field_simp [hε]; ring

/-- Daisy vertex term for `n` tadpole insertions on a `2k`-leg vertex in `D = 2 - ε`:
`(-α (-g^2)^{k + n - 1}) * (1 / (n! * 2^n)) * (2 / ε)^n`. -/
noncomputable def daisyVertexTerm (α g ε : ℝ) (k n : ℕ) : ℝ :=
  (-α * (-g ^ 2) ^ (k + n - 1)) * (1 / ((n.factorial : ℝ) * 2 ^ n)) * (2 / ε) ^ n

/-- Unfolding equality for `daisyVertexTerm`. -/
theorem daisyVertexTerm_def (α g ε : ℝ) (k : ℕ) :
    daisyVertexTerm α g ε k = fun n : ℕ ↦
      (-α * (-g ^ 2) ^ (k + n - 1)) * (1 / ((n.factorial : ℝ) * 2 ^ n)) * (2 / ε) ^ n := by
  unfold daisyVertexTerm; rfl

/-- Pointwise evaluation formula for `daisyVertexTerm`. -/
@[simp, grind =] theorem daisyVertexTerm_apply (α g ε : ℝ) (k n : ℕ) :
    daisyVertexTerm α g ε k n =
      (-α * (-g ^ 2) ^ (k + n - 1)) * (1 / ((n.factorial : ℝ) * 2 ^ n)) * (2 / ε) ^ n := by
  unfold daisyVertexTerm; rfl

/-- Diagrammatic factorization of `daisyVertexTerm` into bare coupling `λ_{2(k+n)}`, symmetry
factor `1 / (n! 2^n)`, and Hepp bound `\mathcal{H}_{2-ε}(\text{daisy}_n)`. -/
theorem daisyVertexTerm_eq_diagram (α g : ℝ) {ε : ℝ} (hε : ε ≠ 0) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    daisyVertexTerm α g ε k n =
      sgVertexCoupling α g (2 * (k + n)) * (1 / ((n.factorial : ℝ) * 2 ^ n)) *
        (daisyLoopGraph n).heppBoundEval (2 - ε) := by
  rw [daisyVertexTerm_apply, sgVertexCoupling_two_mul α g (by omega),
    (heppBoundEval_daisyLoopGraph_dimReg n hε).2]

/-- Algebraic simplification of `daisyVertexTerm` into the exponential series term
`(-α (-g^2)^{k-1}) * ((-g^2 / ε)^n / n!)` for `k ≥ 1` and `ε ≠ 0`. -/
theorem daisyVertexTerm_eq_expTerm (α g : ℝ) {ε : ℝ} (hε : ε ≠ 0) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    daisyVertexTerm α g ε k n =
      (-α * (-g ^ 2) ^ (k - 1)) * (((n.factorial : ℝ))⁻¹ * (-g ^ 2 / ε) ^ n) := by
  rw [daisyVertexTerm_apply, show k + n - 1 = (k - 1) + n by omega, pow_add, div_pow, div_pow]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hε, hn]

/-- Daisy resummation `\eqref{eq:vertexren}`: summing `n ≥ 0` tadpole insertions on a `2k`-leg
vertex (`k ≥ 1`) gives `-α (-g^2)^{k-1} exp(-g^2 / ε)`. -/
theorem hasSum_daisyVertexTerm (α g : ℝ) {ε : ℝ} (hε : ε ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (daisyVertexTerm α g ε k) (-α * (-g ^ 2) ^ (k - 1) * Real.exp (-g ^ 2 / ε)) := by
  have hexp : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ))⁻¹ * (-g ^ 2 / ε) ^ n)
      (Real.exp (-g ^ 2 / ε)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-g ^ 2 / ε)
  refine (hexp.mul_left (-α * (-g ^ 2) ^ (k - 1))).congr_fun fun n ↦ ?_
  exact daisyVertexTerm_eq_expTerm α g hε hk n

/-- Dressed two-point vertex resummation `\eqref{eq:vertexren}` (`k = 1`):
`∑_{n ≥ 0} daisyVertexTerm α g ε 1 n = -α exp(-g^2 / ε)`. -/
theorem hasSum_daisyTwoPointVertex (α g : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    HasSum (daisyVertexTerm α g ε 1) (-α * Real.exp (-g ^ 2 / ε)) := by
  simpa using hasSum_daisyVertexTerm α g hε (k := 1) (by omega)

/-- Renormalized sine-Gordon mass coupling `\alpha_{\mathrm{ren}} = α \exp(-g^2 / ε)`
`\eqref{eq:renormalpha}`. -/
noncomputable def alphaRen (α g ε : ℝ) : ℝ := α * Real.exp (-g ^ 2 / ε)

/-- Unfolding equality for `alphaRen`. -/
theorem alphaRen_def (α g ε : ℝ) : alphaRen α g ε = α * Real.exp (-g ^ 2 / ε) := by
  unfold alphaRen; rfl

/-- Pointwise evaluation formula for `alphaRen`. -/
@[simp, grind =] theorem alphaRen_apply (α g ε : ℝ) :
    alphaRen α g ε = α * Real.exp (-g ^ 2 / ε) := by
  unfold alphaRen; rfl

/-- Renormalized vertex coupling identity: `sgVertexCoupling (alphaRen α g ε) g (2 * k)` equals
the daisy tadpole sum `∑' n, daisyVertexTerm α g ε k n` for every `k ≥ 1` and `ε ≠ 0`. -/
theorem sgVertexCoupling_alphaRen_eq_tsum (α g : ℝ) {ε : ℝ} (hε : ε ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    sgVertexCoupling (alphaRen α g ε) g (2 * k) = ∑' n : ℕ, daisyVertexTerm α g ε k n := by
  rw [sgVertexCoupling_two_mul (alphaRen α g ε) g hk, alphaRen_apply,
    (hasSum_daisyVertexTerm α g hε hk).tsum_eq]
  ring

/-- Renormalized 2-point and 4-point Feynman rules (`-α_ren` and `α_ren g^2`) and daisy
resummations. -/
theorem sgVertexCoupling_alphaRen_low_orders (α g : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    sgVertexCoupling (alphaRen α g ε) g 2 = -alphaRen α g ε ∧
      sgVertexCoupling (alphaRen α g ε) g 4 = alphaRen α g ε * g ^ 2 ∧
      sgVertexCoupling (alphaRen α g ε) g 2 = ∑' n : ℕ, daisyVertexTerm α g ε 1 n ∧
      sgVertexCoupling (alphaRen α g ε) g 4 = ∑' n : ℕ, daisyVertexTerm α g ε 2 n :=
  ⟨(sgVertexCoupling_low_orders (alphaRen α g ε) g).1,
    (sgVertexCoupling_low_orders (alphaRen α g ε) g).2.1,
    sgVertexCoupling_alphaRen_eq_tsum α g hε (k := 1) (by omega),
    sgVertexCoupling_alphaRen_eq_tsum α g hε (k := 2) (by omega)⟩

/-- Multiplicative cosine and potential renormalization identities under `α ↦ α_ren`. -/
theorem sgPotential_alphaRen (α g ε φ : ℝ) :
    -(alphaRen α g ε / g ^ 2) * Real.cos (g * φ) =
        -(α / g ^ 2) * Real.exp (-g ^ 2 / ε) * Real.cos (g * φ) ∧
      sgPotential (alphaRen α g ε) g φ = Real.exp (-g ^ 2 / ε) * sgPotential α g φ := by
  simp only [alphaRen_apply, sgPotential_apply]; constructor <;> ring

/-- Non-degenerate explicit `D = 2` witness for `SolvesBareSGLoopEq 2`: on
`U = {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ p.2.1 < 1}`,
`Γ(φ, α, g) = (1 / 2) * α * φ ^ 2 + (α / 2) * (Real.log α - Real.log (1 - α))` satisfies
`Γ_φφ = α ∉ {0, 1}` and `-2 Γ + 2 α ∂_α Γ = (1 - α)⁻¹ - 1`. -/
theorem solvesBareSGLoopEq_nonempty_witness :
    let Γ : ℝ × ℝ × ℝ → ℝ :=
      fun p ↦ (1 / 2) * p.2.1 * p.1 ^ 2 + (p.2.1 / 2) * (Real.log p.2.1 - Real.log (1 - p.2.1))
    let Γ_φ : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.1 * p.1
    let Γ_φφ : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.1
    let Γ_α : ℝ × ℝ × ℝ → ℝ := fun p ↦
      (1 / 2) * p.1 ^ 2 + (1 / 2) * (Real.log p.2.1 - Real.log (1 - p.2.1)) +
        (1 / 2) * (1 + p.2.1 / (1 - p.2.1))
    let Γ_g : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    let U : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ p.2.1 < 1}
    SolvesBareSGLoopEq 2 Γ Γ_φ Γ_φφ Γ_α Γ_g U ∧ (∀ p ∈ U, Γ_φφ p ≠ 0) := by
  intro Γ Γ_φ Γ_φφ Γ_α Γ_g U
  refine ⟨fun ⟨φ, α, g⟩ ⟨hα0, hα1⟩ ↦ ?_, fun ⟨_, α, _⟩ ⟨hα0, _⟩ ↦ hα0.ne'⟩
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hsnd0 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (φ, α, g) :=
    hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (φ, α, g))
  have hα : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (φ, α, g) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (α, g))).comp (φ, α, g) hsnd0
  have hterm1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * p.2.1 * p.1 ^ 2)
      ((α * φ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + ((1 / 2 : ℝ) * φ ^ 2) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (φ, α, g) := by
    refine ((hα.const_mul (1 / 2 : ℝ)).mul ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)
      (p := (φ, α, g))).pow 2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]; ring
  have hlog : HasDerivAt (fun a : ℝ ↦ (a / 2) * (Real.log a - Real.log (1 - a)))
      ((1 / 2) * (Real.log α - Real.log (1 - α)) + (1 / 2) * (1 + α / (1 - α))) α := by
    have h1sub : HasDerivAt (fun a : ℝ ↦ 1 - a) (-1) α :=
      ((hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α)).congr_deriv (by ring)
    refine (((hasDerivAt_id α).div_const 2).mul
      ((Real.hasDerivAt_log hα0.ne').sub (h1sub.log h1α))).congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    field_simp [hα0.ne', h1α]; ring
  have hfderiv : HasFDerivAt Γ (sgGradForm (Γ_φ (φ, α, g)) (Γ_α (φ, α, g))
      (Γ_g (φ, α, g))) (φ, α, g) := by
    refine (hterm1.add (hlog.comp_hasFDerivAt (φ, α, g) hα)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    dsimp only [Γ_φ, Γ_α, Γ_g]
    simp only [sgGradForm_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, smul_eq_mul]
    ring
  have hphi : HasDerivAt (fun t ↦ Γ_φ (t, α, g)) (Γ_φφ (φ, α, g)) φ := by
    simpa [Γ_φ, Γ_φφ] using (hasDerivAt_id φ).const_mul α
  refine ⟨hfderiv, hphi, ne_of_lt hα1, ?_⟩
  dsimp only [Γ, Γ_φ, Γ_φφ, Γ_α, Γ_g]
  field_simp [h1α]; ring

end Papers.arxiv_2610_12653
