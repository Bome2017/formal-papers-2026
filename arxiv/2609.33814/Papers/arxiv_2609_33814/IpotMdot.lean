module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel J. K. Chin, Maximilian Schiffer,
   "Annealed Sinkhorn with Momentum: Certified Unregularized Optimal Transport in Linear
   Memory", arXiv:2609.33814 (v1), https://arxiv.org/abs/2609.33814. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33814.Defs

/-!
# Equivalence of Primal--Dual BDRS with Warm-Started IPOT and Relation to MDOT

This module formalizes the exact iterate-by-iterate equivalence between primal--dual Bregman
Douglas--Rachford splitting (BDRS) and the warm-started Inexact Proximal Point Method for
Optimal Transport (IPOT) with a single inner Sinkhorn sweep (`L = 1`), together with the
connection between IPOT, Mirror Descent Optimal Transport (MDOT), and the entropic
regularization path under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_33814.ipotState`, `Papers.arxiv_2609_33814.ipotGamma`,
  `Papers.arxiv_2609_33814.ipotVPrev`, `Papers.arxiv_2609_33814.ipotU`,
  `Papers.arxiv_2609_33814.ipotV`: warm-started IPOT (`L = 1`) primal--dual state, scaling
  updates, and bridges to `Matrix.sinkhornUpdate` and `Matrix.IsDiagonalScaling`.
- `Papers.arxiv_2609_33814.bdrsState_eq_ipotState`,
  `Papers.arxiv_2609_33814.bdrs_eq_ipot`: exact equivalence between primal--dual BDRS and
  warm-started IPOT (`L = 1`) with kernel `gibbsKernel C η`.
- `Papers.arxiv_2609_33814.mdotSubproblemObjective`,
  `Papers.arxiv_2609_33814.ipotSubproblemObjective`,
  `Papers.arxiv_2609_33814.hasGradientAt_unregularizedTransportCost`,
  `Papers.arxiv_2609_33814.mdotSubproblemObjective_eq_ipotSubproblemObjective`,
  `Papers.arxiv_2609_33814.mdotSubproblemObjective_vecMulVec`: Frobenius gradient of the
  linear unregularized transport objective, negative-entropy MDOT subproblem objective,
  KL-proximal IPOT subproblem objective, and exact step-size identification `Δγ = 1 / β`.
- `Papers.arxiv_2609_33814.unregularizedTransportCost_add_inv_mul_relEntropy_eq`,
  `Papers.arxiv_2609_33814.exists_isMinOn_entropicPath`,
  `Papers.arxiv_2609_33814.exists_isDiagonalScaling_of_isMinOn_entropicPath`,
  `Papers.arxiv_2609_33814.eq_of_isMinOn_entropicPath`,
  `Papers.arxiv_2609_33814.mdotSubproblemObjective_eq_entropicPath`,
  `Papers.arxiv_2609_33814.mdot_subproblem_eq_entropicPath`,
  `Papers.arxiv_2609_33814.mdot_subproblem_isMinOn_iff_of_isMinOn`,
  `Papers.arxiv_2609_33814.mdot_exact_sequence_isMinOn_entropicPath`,
  `Papers.arxiv_2609_33814.ipot_exact_sequence_isMinOn_entropicPath`,
  `Papers.arxiv_2609_33814.mdot_eq_ipot_along_entropicPath`: existence, Gibbs diagonal-scaling
  characterization, uniqueness, and exact multi-step entropic-path equivalence for MDOT and
  exact IPOT under `γ_{k+1} = γ_k + Δγ_k`.

## Source correspondence

- Paper: `arXiv:2609.33814v1`.
- `main_content.tex` (§3.1, lines 97--103) and
  `appendices/app_bdrs_ipot.tex` (,
  lines 1--43): `ipotState`, `ipotGamma`, `ipotVPrev`, `ipotU`, `ipotV`,
  `ipotU_eq_sinkhornUpdate`, `ipotV_eq_sinkhornUpdate`, `bdrsState_eq_ipotState`,
  `bdrs_eq_ipot`.
- `appendices/app_bdrs_ipot.tex` (,
  lines 44--67): `hasGradientAt_unregularizedTransportCost`, `mdotSubproblemObjective`,
  `ipotSubproblemObjective`, `mdotSubproblemObjective_eq_ipotSubproblemObjective`,
  `mdotSubproblemObjective_vecMulVec`, `unregularizedTransportCost_add_inv_mul_relEntropy_eq`,
  `exists_isMinOn_entropicPath`, `exists_isDiagonalScaling_of_isMinOn_entropicPath`,
  `eq_of_isMinOn_entropicPath`, `mdotSubproblemObjective_eq_entropicPath`,
  `mdot_subproblem_eq_entropicPath`, `mdot_subproblem_isMinOn_iff_of_isMinOn`,
  `mdot_exact_sequence_isMinOn_entropicPath`, `ipot_exact_sequence_isMinOn_entropicPath`,
  `mdot_eq_ipot_along_entropicPath`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_33814

open Matrix Set
open scoped BigOperators Matrix

/-! ### 1. Equivalence of primal--dual BDRS and warm-started IPOT (`L = 1`) -/

section IPOTEquivalence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Warm-started IPOT (`L = 1`) state `(Γ^{(t)}, b^{(t-1)})` for kernel `G` and marginals
`μ, ν`, initialized at `(of fun _ _ ↦ 1, fun _ ↦ 1)`. -/
def ipotState (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    ℕ → Matrix ι κ ℝ × (κ → ℝ)
  | 0 => (of fun _ _ ↦ 1, fun _ ↦ 1)
  | t + 1 =>
    let st := ipotState G μ ν t
    let Γt := st.1
    let bPrev := st.2
    let at_ : ι → ℝ := fun i ↦ μ i / ∑ j, (Γt i j * G i j) * bPrev j
    let bt : κ → ℝ := fun j ↦ ν j / ∑ i, (Γt i j * G i j) * at_ i
    (of fun i j ↦ at_ i * (Γt i j * G i j) * bt j, bt)

@[simp, grind =]
theorem ipotState_zero (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    ipotState G μ ν 0 = (of fun _ _ ↦ 1, fun _ ↦ 1) := by rfl

/-- The IPOT (`L = 1`) primal transport matrix `Γ^{(t)}` at the start of iteration `t`. -/
def ipotGamma (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) : Matrix ι κ ℝ :=
  (ipotState G μ ν t).1

theorem ipotGamma_def (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    ipotGamma G μ ν t = (ipotState G μ ν t).1 := by rfl

/-- The previous column scaling vector `b^{(t-1)}` stored in IPOT state `t` (`b^{(-1)} = 1`). -/
def ipotVPrev (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) : κ → ℝ :=
  (ipotState G μ ν t).2

theorem ipotVPrev_def (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    ipotVPrev G μ ν t = (ipotState G μ ν t).2 := by rfl

/-- The IPOT (`L = 1`) row scaling vector `a^{(t)} = μ / ((Γ^{(t)} ⊙ G) b^{(t-1)})`. -/
def ipotU (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) : ι → ℝ :=
  fun i ↦ μ i / ∑ j, (ipotGamma G μ ν t i j * G i j) * ipotVPrev G μ ν t j

theorem ipotU_def (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    ipotU G μ ν t =
      fun i ↦ μ i / ∑ j, (ipotGamma G μ ν t i j * G i j) * ipotVPrev G μ ν t j := by rfl

@[simp, grind =]
theorem ipotU_apply (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) (i : ι) :
    ipotU G μ ν t i =
      μ i / ∑ j, (ipotGamma G μ ν t i j * G i j) * ipotVPrev G μ ν t j := by rfl

/-- Matrix-vector form of the IPOT (`L = 1`) row scaling update
`a^{(t)} = μ / ((Γ^{(t)} ⊙ G) *ᵥ b^{(t-1)})`. -/
theorem ipotU_eq_div_mulVec (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    ipotU G μ ν t = μ / ((ipotGamma G μ ν t ⊙ G) *ᵥ ipotVPrev G μ ν t) := by
  ext i; simp [ipotU_apply, mulVec_apply_eq_sum]

/-- Bridge expressing the IPOT (`L = 1`) row update `ipotU` via `Matrix.sinkhornUpdate`. -/
theorem ipotU_eq_sinkhornUpdate (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    ipotU G μ ν t = (ipotGamma G μ ν t ⊙ G).sinkhornUpdate μ (ipotVPrev G μ ν t) := by
  rw [sinkhornUpdate_def, ipotU_eq_div_mulVec]

/-- The IPOT (`L = 1`) column scaling vector `b^{(t)} = ν / ((Γ^{(t)} ⊙ G)ᵀ a^{(t)})`. -/
def ipotV (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) : κ → ℝ :=
  fun j ↦ ν j / ∑ i, (ipotGamma G μ ν t i j * G i j) * ipotU G μ ν t i

theorem ipotV_def (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    ipotV G μ ν t =
      fun j ↦ ν j / ∑ i, (ipotGamma G μ ν t i j * G i j) * ipotU G μ ν t i := by rfl

@[simp, grind =]
theorem ipotV_apply (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) (j : κ) :
    ipotV G μ ν t j =
      ν j / ∑ i, (ipotGamma G μ ν t i j * G i j) * ipotU G μ ν t i := by rfl

/-- Matrix-vector form of the IPOT (`L = 1`) column scaling update
`b^{(t)} = ν / ((Γ^{(t)} ⊙ G)ᵀ *ᵥ a^{(t)})`. -/
theorem ipotV_eq_div_mulVec_transpose (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    ipotV G μ ν t = ν / ((ipotGamma G μ ν t ⊙ G)ᵀ *ᵥ ipotU G μ ν t) := by
  ext j; simp [ipotV_apply, mulVec_apply_eq_sum]

/-- Bridge expressing the IPOT (`L = 1`) column update `ipotV` via `Matrix.sinkhornUpdate`. -/
theorem ipotV_eq_sinkhornUpdate (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    ipotV G μ ν t = (ipotGamma G μ ν t ⊙ G)ᵀ.sinkhornUpdate ν (ipotU G μ ν t) := by
  rw [sinkhornUpdate_def, ipotV_eq_div_mulVec_transpose]

theorem ipotState_succ (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    ipotState G μ ν (t + 1) =
      (of fun i j ↦ ipotU G μ ν t i * (ipotGamma G μ ν t i j * G i j) * ipotV G μ ν t j,
        ipotV G μ ν t) := by rfl

@[simp, grind =]
theorem ipotGamma_zero (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    ipotGamma G μ ν 0 = of fun _ _ ↦ 1 := by rfl

theorem ipotGamma_zero_apply (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (i : ι) (j : κ) :
    ipotGamma G μ ν 0 i j = 1 := by rfl

theorem ipotGamma_succ (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    ipotGamma G μ ν (t + 1) =
      of fun i j ↦ ipotU G μ ν t i * (ipotGamma G μ ν t i j * G i j) * ipotV G μ ν t j := by
  rfl

theorem ipotGamma_succ_apply (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) (i : ι)
    (j : κ) :
    ipotGamma G μ ν (t + 1) i j =
      ipotU G μ ν t i * (ipotGamma G μ ν t i j * G i j) * ipotV G μ ν t j := by rfl

/-- Diagonal-matrix form `Γ^{(t+1)} = \mathrm{diag}(a^{(t)}) (Γ^{(t)} ⊙ G) \mathrm{diag}(b^{(t)})`
of the single-step IPOT primal update. -/
theorem ipotGamma_succ_eq_diagonal_mul [DecidableEq ι] [DecidableEq κ] (G : Matrix ι κ ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    ipotGamma G μ ν (t + 1) =
      diagonal (ipotU G μ ν t) * (ipotGamma G μ ν t ⊙ G) * diagonal (ipotV G μ ν t) := by
  ext i j; simp [ipotGamma_succ_apply, diagonal_mul, mul_diagonal]

/-- Every updated IPOT transport plan `Γ^{(t+1)}` is a diagonal scaling of `Γ^{(t)} ⊙ G` by
`ipotU G μ ν t` and `ipotV G μ ν t`. -/
theorem isDiagonalScaling_ipotGamma_succ (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    IsDiagonalScaling (ipotGamma G μ ν (t + 1)) (ipotGamma G μ ν t ⊙ G)
      (ipotU G μ ν t) (ipotV G μ ν t) :=
  (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ ipotGamma_succ_apply G μ ν t i j

@[simp, grind =]
theorem ipotVPrev_zero (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    ipotVPrev G μ ν 0 = fun _ ↦ 1 := by rfl

theorem ipotVPrev_zero_apply (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (j : κ) :
    ipotVPrev G μ ν 0 j = 1 := by rfl

@[simp, grind =]
theorem ipotVPrev_succ (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) :
    ipotVPrev G μ ν (t + 1) = ipotV G μ ν t := by rfl

theorem ipotVPrev_succ_apply (G : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (t : ℕ) (j : κ) :
    ipotVPrev G μ ν (t + 1) j = ipotV G μ ν t j := by rfl

/-- Exact state equality between primal--dual BDRS and warm-started IPOT (`L = 1`) with kernel
`G = gibbsKernel C η`. -/
theorem bdrsState_eq_ipotState (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsState C r c η k = ipotState (gibbsKernel C η) r c k := by
  induction k with
  | zero => rw [bdrsState_zero, ipotState_zero]
  | succ k ih =>
    rw [bdrsState_succ, ipotState_succ]
    have hX : bdrsX C r c η k = ipotGamma (gibbsKernel C η) r c k := by
      rw [bdrsX_def, ipotGamma_def, ih]
    have hvp : bdrsVPrev C r c η k = ipotVPrev (gibbsKernel C η) r c k := by
      rw [bdrsVPrev_def, ipotVPrev_def, ih]
    have hu : bdrsU C r c η k = ipotU (gibbsKernel C η) r c k := by
      ext i; rw [bdrsU_apply, ipotU_apply, hX, hvp]
    have hv : bdrsV C r c η k = ipotV (gibbsKernel C η) r c k := by
      ext j; rw [bdrsV_apply, ipotV_apply, hX, hu]
    rw [hX, hu, hv]

/-- **Equivalence of primal--dual BDRS and warm-started IPOT (`L = 1`).** With
`G = gibbsKernel C η`, `μ = r`, and `ν = c`, the primal transport plans and row/column scaling
vectors of primal--dual BDRS coincide identically with those of warm-started IPOT (`L = 1`) at
every iteration `k`. -/
theorem bdrs_eq_ipot (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsX C r c η k = ipotGamma (gibbsKernel C η) r c k ∧
      bdrsU C r c η k = ipotU (gibbsKernel C η) r c k ∧
      bdrsV C r c η k = ipotV (gibbsKernel C η) r c k := by
  have hst := bdrsState_eq_ipotState C r c η k
  have hX : bdrsX C r c η k = ipotGamma (gibbsKernel C η) r c k := by
    rw [bdrsX_def, ipotGamma_def, hst]
  have hvp : bdrsVPrev C r c η k = ipotVPrev (gibbsKernel C η) r c k := by
    rw [bdrsVPrev_def, ipotVPrev_def, hst]
  have hu : bdrsU C r c η k = ipotU (gibbsKernel C η) r c k := by
    ext i; rw [bdrsU_apply, ipotU_apply, hX, hvp]
  have hv : bdrsV C r c η k = ipotV (gibbsKernel C η) r c k := by
    ext j; rw [bdrsV_apply, ipotV_apply, hX, hu]
  exact ⟨hX, hu, hv⟩

end IPOTEquivalence

/-! ### 2. Relationship with Mirror Descent Optimal Transport (MDOT) and entropic path -/

section MDOTPath

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section FrobeniusGradient

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- The linear unregularized optimal transport objective `f(X) = ⟨C, X⟩` has Frobenius gradient
`∇f(XPrev) = C` at every iterate `XPrev`. -/
theorem hasGradientAt_unregularizedTransportCost (C XPrev : Matrix ι κ ℝ) :
    HasGradientAt C.unregularizedTransportCost C XPrev := by
  rw [hasGradientAt_iff_isLittleO]
  have hzero :
      (fun X : Matrix ι κ ℝ ↦
        C.unregularizedTransportCost X - C.unregularizedTransportCost XPrev - ⟪C, X - XPrev⟫_ℝ) =
        0 := by
    ext X
    rw [Pi.zero_apply, ← unregularizedTransportCost_sub, unregularizedTransportCost_eq_inner,
      sub_self]
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

end FrobeniusGradient

/-- Negative-entropy Mirror Descent Optimal Transport (MDOT) subproblem objective
`⟨C, X⟩ + (1 / Δγ) * relEntropy X XPrev` at inverse-temperature step `Δγ` around `XPrev`. -/
def mdotSubproblemObjective (C XPrev : Matrix ι κ ℝ) (Δγ : ℝ) (X : Matrix ι κ ℝ) : ℝ :=
  C.unregularizedTransportCost X + (1 / Δγ) * relEntropy X XPrev

theorem mdotSubproblemObjective_def (C XPrev : Matrix ι κ ℝ) (Δγ : ℝ) :
    mdotSubproblemObjective C XPrev Δγ =
      fun X ↦ C.unregularizedTransportCost X + (1 / Δγ) * relEntropy X XPrev := by rfl

@[simp, grind =]
theorem mdotSubproblemObjective_apply (C XPrev : Matrix ι κ ℝ) (Δγ : ℝ) (X : Matrix ι κ ℝ) :
    mdotSubproblemObjective C XPrev Δγ X =
      C.unregularizedTransportCost X + (1 / Δγ) * relEntropy X XPrev := by rfl

/-- KL-proximal subproblem objective `⟨C, X⟩ + β * relEntropy X XPrev` underlying exact IPOT at
proximal weight `β` around `XPrev`. -/
def ipotSubproblemObjective (C XPrev : Matrix ι κ ℝ) (β : ℝ) (X : Matrix ι κ ℝ) : ℝ :=
  C.unregularizedTransportCost X + β * relEntropy X XPrev

theorem ipotSubproblemObjective_def (C XPrev : Matrix ι κ ℝ) (β : ℝ) :
    ipotSubproblemObjective C XPrev β =
      fun X ↦ C.unregularizedTransportCost X + β * relEntropy X XPrev := by rfl

@[simp, grind =]
theorem ipotSubproblemObjective_apply (C XPrev : Matrix ι κ ℝ) (β : ℝ) (X : Matrix ι κ ℝ) :
    ipotSubproblemObjective C XPrev β X =
      C.unregularizedTransportCost X + β * relEntropy X XPrev := by rfl

/-- Because `X ↦ ⟨C, X⟩` is linear with gradient `C`, the first-order mirror-descent model
`⟨C, XPrev⟩ + ⟨C, X - XPrev⟩ + (1 / Δγ) * relEntropy X XPrev` equals
`mdotSubproblemObjective C XPrev Δγ X`. -/
theorem mdotSubproblemObjective_eq_linearized (C XPrev : Matrix ι κ ℝ) (Δγ : ℝ)
    (X : Matrix ι κ ℝ) :
    C.unregularizedTransportCost XPrev + C.unregularizedTransportCost (X - XPrev) +
        (1 / Δγ) * relEntropy X XPrev =
      mdotSubproblemObjective C XPrev Δγ X := by
  rw [unregularizedTransportCost_sub, add_sub_cancel, mdotSubproblemObjective_apply]

/-- At step size `Δγ = 1 / β` (`β ≠ 0`), the MDOT negative-entropy subproblem objective coincides
identically with the general KL-proximal IPOT subproblem objective
`⟨C, X⟩ + β * relEntropy X XPrev`. -/
theorem mdotSubproblemObjective_one_div (C XPrev : Matrix ι κ ℝ) {β : ℝ} (hβ : β ≠ 0)
    (X : Matrix ι κ ℝ) :
    mdotSubproblemObjective C XPrev (1 / β) X =
      C.unregularizedTransportCost X + β * relEntropy X XPrev := by
  have hinv : 1 / (1 / β) = β := by
    rw [div_eq_iff (one_div_ne_zero hβ), mul_one_div_cancel hβ]
  rw [mdotSubproblemObjective_apply, hinv]

/-- Function-level identity between the MDOT subproblem objective at step `Δγ = 1 / β` (`β ≠ 0`)
and `ipotSubproblemObjective C XPrev β`. -/
theorem mdotSubproblemObjective_eq_ipotSubproblemObjective (C XPrev : Matrix ι κ ℝ) {β : ℝ}
    (hβ : β ≠ 0) :
    mdotSubproblemObjective C XPrev (1 / β) = ipotSubproblemObjective C XPrev β := by
  ext X; exact mdotSubproblemObjective_one_div C XPrev hβ X

/-- When the reference plan is the marginal outer product `vecMulVec r c` and `Δγ = 1 / β`
(`β ≠ 0`), the MDOT subproblem objective reduces to `C.entropicTransportObjective β r c X`. -/
theorem mdotSubproblemObjective_vecMulVec (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    {β : ℝ} (hβ : β ≠ 0) (X : Matrix ι κ ℝ) :
    mdotSubproblemObjective C (vecMulVec r c) (1 / β) X =
      C.entropicTransportObjective β r c X := by
  rw [mdotSubproblemObjective_one_div C (vecMulVec r c) hβ X, entropicTransportObjective_def,
    unregularizedTransportCost_def]

/-- For nonzero `γ` and entrywise positive `X0`, the entropic-path objective
`⟨C, P⟩ + (1 / γ) * relEntropy P X0` equals `(1 / γ) * relEntropy P (X0 ⊙ exp (-γ C))`. -/
theorem unregularizedTransportCost_add_inv_mul_relEntropy_eq (C X0 : Matrix ι κ ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) (hX0 : ∀ i j, 0 < X0 i j) (P : Matrix ι κ ℝ) :
    C.unregularizedTransportCost P + (1 / γ) * relEntropy P X0 =
      (1 / γ) * relEntropy P (of fun i j ↦ X0 i j * Real.exp (-γ * C i j)) := by
  have hlog (i : ι) (j : κ) :
      Real.log (of (fun i' j' ↦ X0 i' j' * Real.exp (-γ * C i' j')) i j) =
        Real.log (X0 i j) - γ * C i j := by
    rw [of_apply, Real.log_mul (hX0 i j).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  simp only [unregularizedTransportCost_def, relEntropy_def, hlog, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp
  ring

/-- Existence of a minimizer of `⟨C, Q⟩ + (1 / γ) * relEntropy Q X0` on `transportPolytope r c`
for any nonnegative marginals of equal total mass. -/
theorem exists_isMinOn_entropicPath (C X0 : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hmass : ∑ i, r i = ∑ j, c j) (γ : ℝ) :
    ∃ P ∈ transportPolytope r c,
      IsMinOn (fun Q ↦ C.unregularizedTransportCost Q + (1 / γ) * relEntropy Q X0)
        (transportPolytope r c) P := by
  have hcont : Continuous fun Q : Matrix ι κ ℝ ↦
      C.unregularizedTransportCost Q + (1 / γ) * relEntropy Q X0 :=
    (continuous_unregularizedTransportCost C).add
      (continuous_const.mul (continuous_relEntropy X0))
  exact (isCompact_transportPolytope r c).exists_isMinOn
    (transportPolytope_nonempty_of_nonneg hr hc hmass) hcont.continuousOn

/-- Any minimizer `P` of `⟨C, Q⟩ + (1 / γ) * relEntropy Q X0` (`0 < γ`) on
`transportPolytope r c` for strictly positive marginals `r, c` and strictly positive `X0` has the
Gibbs diagonal-scaling form `P i j = α i * (X0 i j * Real.exp (-γ * C i j)) * β j` with `α > 0`
and `β > 0`. -/
theorem exists_isDiagonalScaling_of_isMinOn_entropicPath (C X0 : Matrix ι κ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hX0 : ∀ i j, 0 < X0 i j) {γ : ℝ} (hγ : 0 < γ) {P : Matrix ι κ ℝ}
    (hP : P ∈ transportPolytope r c)
    (hmin : IsMinOn (fun Q ↦ C.unregularizedTransportCost Q + (1 / γ) * relEntropy Q X0)
      (transportPolytope r c) P) :
    ∃ (α : ι → ℝ) (β : κ → ℝ), (∀ i, 0 < α i) ∧ (∀ j, 0 < β j) ∧
      IsDiagonalScaling P (of fun i j ↦ X0 i j * Real.exp (-γ * C i j)) α β := by
  have hK : ∀ i j, 0 < (of fun i j ↦ X0 i j * Real.exp (-γ * C i j)) i j := fun i j ↦
    mul_pos (hX0 i j) (Real.exp_pos _)
  have hrelMin : ∀ Q : Matrix ι κ ℝ, (∀ i j, 0 ≤ Q i j) → HasMarginals Q r c →
      relEntropy P (of fun i j ↦ X0 i j * Real.exp (-γ * C i j)) ≤
        relEntropy Q (of fun i j ↦ X0 i j * Real.exp (-γ * C i j)) := by
    intro Q hQ0 hQm
    have hle := isMinOn_iff.1 hmin Q (mem_transportPolytope.2 ⟨hQ0, hQm⟩)
    rw [unregularizedTransportCost_add_inv_mul_relEntropy_eq C X0 hγ.ne' hX0 P,
      unregularizedTransportCost_add_inv_mul_relEntropy_eq C X0 hγ.ne' hX0 Q] at hle
    exact le_of_mul_le_mul_left hle (one_div_pos.2 hγ)
  obtain ⟨hP0, hPm⟩ := mem_transportPolytope.1 hP
  exact exists_isDiagonalScaling_of_relEntropy_minOn hK hr hc hP0 hPm hrelMin

/-- Uniqueness of the minimizer along the entropic regularization path for strictly positive
marginals `r, c`, strictly positive `X0`, and `0 < γ`. -/
theorem eq_of_isMinOn_entropicPath (C X0 : Matrix ι κ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hX0 : ∀ i j, 0 < X0 i j) {γ : ℝ} (hγ : 0 < γ) {P P' : Matrix ι κ ℝ}
    (hP : P ∈ transportPolytope r c)
    (hPmin : IsMinOn (fun Q ↦ C.unregularizedTransportCost Q + (1 / γ) * relEntropy Q X0)
      (transportPolytope r c) P)
    (hP' : P' ∈ transportPolytope r c)
    (hP'min : IsMinOn (fun Q ↦ C.unregularizedTransportCost Q + (1 / γ) * relEntropy Q X0)
      (transportPolytope r c) P') :
    P = P' := by
  obtain ⟨α, β, hα, hβ, hscal⟩ :=
    exists_isDiagonalScaling_of_isMinOn_entropicPath C X0 hr hc hX0 hγ hP hPmin
  obtain ⟨α', β', hα', hβ', hscal'⟩ :=
    exists_isDiagonalScaling_of_isMinOn_entropicPath C X0 hr hc hX0 hγ hP' hP'min
  exact hscal.eq_of_hasMarginals hscal'
    (fun i j ↦ mul_pos (hX0 i j) (Real.exp_pos _)) hα hβ hα' hβ'
    (mem_transportPolytope.1 hP).2 (mem_transportPolytope.1 hP').2

/-- Objective identity connecting the MDOT KL-proximal subproblem around a Gibbs diagonal scaling
`XPrev` at inverse temperature `0 ≤ γ` with step `0 < Δγ` to the entropic path objective at
`γ + Δγ` against `X0`. -/
theorem mdotSubproblemObjective_eq_entropicPath (C X0 XPrev : Matrix ι κ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} {γ Δγ : ℝ} (hX0 : ∀ i j, 0 < X0 i j) (hγ : 0 ≤ γ)
    (hΔγ : 0 < Δγ) {α : ι → ℝ} {β : κ → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hXPrev : ∀ i j, XPrev i j = α i * (X0 i j * Real.exp (-γ * C i j)) * β j)
    {X : Matrix ι κ ℝ} (hX : X ∈ transportPolytope r c) :
    mdotSubproblemObjective C XPrev Δγ X =
      ((γ + Δγ) / Δγ) *
          (C.unregularizedTransportCost X + (1 / (γ + Δγ)) * relEntropy X X0) -
        (1 / Δγ) * (∑ i, r i * Real.log (α i) + ∑ j, c j * Real.log (β j)) := by
  have hγΔγ : 0 < γ + Δγ := add_pos_of_nonneg_of_pos hγ hΔγ
  have hlog (i : ι) (j : κ) :
      Real.log (XPrev i j) =
        Real.log (X0 i j) - γ * C i j + (Real.log (α i) + Real.log (β j)) := by
    rw [hXPrev i j, Real.log_mul (mul_pos (hα i) (mul_pos (hX0 i j) (Real.exp_pos _))).ne'
      (hβ j).ne', Real.log_mul (hα i).ne' (mul_pos (hX0 i j) (Real.exp_pos _)).ne',
      Real.log_mul (hX0 i j).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hcell (i : ι) (j : κ) :
      X i j * Real.log (X i j) - X i j * Real.log (XPrev i j) =
        (X i j * Real.log (X i j) - X i j * Real.log (X0 i j)) +
          γ * (C i j * X i j) - X i j * (Real.log (α i) + Real.log (β j)) := by
    rw [hlog i j]
    ring
  have hrel :
      relEntropy X XPrev =
        relEntropy X X0 + γ * C.unregularizedTransportCost X -
          (∑ i, r i * Real.log (α i) + ∑ j, c j * Real.log (β j)) := by
    have hm := (mem_transportPolytope.1 hX).2
    rw [← hm.sum_sum_mul_add (fun i ↦ Real.log (α i)) (fun j ↦ Real.log (β j)),
      relEntropy_def, relEntropy_def, unregularizedTransportCost_def]
    calc ∑ i, ∑ j, (X i j * Real.log (X i j) - X i j * Real.log (XPrev i j))
        = ∑ i, ∑ j, ((X i j * Real.log (X i j) - X i j * Real.log (X0 i j)) +
            γ * (C i j * X i j) - X i j * (Real.log (α i) + Real.log (β j))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcell i j
      _ = ∑ i, ∑ j, (X i j * Real.log (X i j) - X i j * Real.log (X0 i j)) +
            γ * ∑ i, ∑ j, C i j * X i j -
              ∑ i, ∑ j, X i j * (Real.log (α i) + Real.log (β j)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mdotSubproblemObjective_apply, hrel]
  have hΔγ0 : Δγ ≠ 0 := hΔγ.ne'
  have hγΔγ0 : γ + Δγ ≠ 0 := hγΔγ.ne'
  field_simp
  ring

/-- **MDOT subproblem equivalence along the entropic regularization path.** When `XPrev` has the
Gibbs diagonal-scaling form `XPrev i j = α i * (X0 i j * Real.exp (-γ * C i j)) * β j` (`α > 0`,
`β > 0`, `X0 > 0`, `0 ≤ γ`, `0 < Δγ`), the MDOT subproblem objective at step `Δγ` agrees on
`Matrix.transportPolytope r c` with a positive scalar multiple of the entropic path objective at
`γ + Δγ` plus an additive constant, and hence has the exact same minimizers on the polytope. -/
theorem mdot_subproblem_eq_entropicPath (C X0 XPrev : Matrix ι κ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} {γ Δγ : ℝ} (hX0 : ∀ i j, 0 < X0 i j) (hγ : 0 ≤ γ)
    (hΔγ : 0 < Δγ) {α : ι → ℝ} {β : κ → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hXPrev : ∀ i j, XPrev i j = α i * (X0 i j * Real.exp (-γ * C i j)) * β j)
    {X : Matrix ι κ ℝ} (hX : X ∈ transportPolytope r c) :
    mdotSubproblemObjective C XPrev Δγ X =
      ((γ + Δγ) / Δγ) *
          (C.unregularizedTransportCost X + (1 / (γ + Δγ)) * relEntropy X X0) -
        (1 / Δγ) * (∑ i, r i * Real.log (α i) + ∑ j, c j * Real.log (β j)) ∧
      (IsMinOn (mdotSubproblemObjective C XPrev Δγ) (transportPolytope r c) X ↔
        IsMinOn (fun P ↦ C.unregularizedTransportCost P + (1 / (γ + Δγ)) * relEntropy P X0)
          (transportPolytope r c) X) := by
  have hEq := mdotSubproblemObjective_eq_entropicPath C X0 XPrev hX0 hγ hΔγ hα hβ hXPrev hX
  have hpos : 0 < (γ + Δγ) / Δγ := div_pos (add_pos_of_nonneg_of_pos hγ hΔγ) hΔγ
  refine ⟨hEq, ?_⟩
  constructor
  · intro hmin
    refine isMinOn_iff.2 fun P hP ↦ ?_
    have hPeq := mdotSubproblemObjective_eq_entropicPath C X0 XPrev hX0 hγ hΔγ hα hβ hXPrev hP
    have hle := isMinOn_iff.1 hmin P hP
    rw [hEq, hPeq, sub_le_sub_iff_right] at hle
    exact (mul_le_mul_iff_right₀ hpos).1 hle
  · intro hmin
    refine isMinOn_iff.2 fun P hP ↦ ?_
    have hPeq := mdotSubproblemObjective_eq_entropicPath C X0 XPrev hX0 hγ hΔγ hα hβ hXPrev hP
    have hle := isMinOn_iff.1 hmin P hP
    rw [hEq, hPeq, sub_le_sub_iff_right]
    exact mul_le_mul_of_nonneg_left hle hpos.le

/-- Inductive MDOT step equivalence: if `XPrev ∈ transportPolytope r c` minimizes the entropic
path objective against `X0` at inverse temperature `0 < γ`, then a plan
`X ∈ transportPolytope r c` minimizes the MDOT subproblem around `XPrev` with step `0 < Δγ` if
and only if it minimizes the entropic path objective at `γ + Δγ`. -/
theorem mdot_subproblem_isMinOn_iff_of_isMinOn (C X0 XPrev : Matrix ι κ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hX0 : ∀ i j, 0 < X0 i j) {γ Δγ : ℝ} (hγ : 0 < γ) (hΔγ : 0 < Δγ)
    (hXPrev : XPrev ∈ transportPolytope r c)
    (hXPrevMin : IsMinOn (fun Q ↦ C.unregularizedTransportCost Q + (1 / γ) * relEntropy Q X0)
      (transportPolytope r c) XPrev)
    {X : Matrix ι κ ℝ} (hX : X ∈ transportPolytope r c) :
    IsMinOn (mdotSubproblemObjective C XPrev Δγ) (transportPolytope r c) X ↔
      IsMinOn (fun P ↦ C.unregularizedTransportCost P + (1 / (γ + Δγ)) * relEntropy P X0)
        (transportPolytope r c) X := by
  obtain ⟨α, β, hα, hβ, hscal⟩ :=
    exists_isDiagonalScaling_of_isMinOn_entropicPath C X0 hr hc hX0 hγ hXPrev hXPrevMin
  have hXPrev_form : ∀ i j, XPrev i j = α i * (X0 i j * Real.exp (-γ * C i j)) * β j := by
    intro i j
    simpa using (isDiagonalScaling_def _ _ _ _).1 hscal i j
  exact (mdot_subproblem_eq_entropicPath C X0 XPrev hX0 hγ.le hΔγ hα hβ hXPrev_form hX).2

/-- Multi-step MDOT regularization-path theorem: starting from strictly positive `X0`, an exact
MDOT sequence `Xseq` with positive step sizes `Δγ` tracks the exact minimizers of the entropic
transport path at cumulative inverse temperature `γ_{k+1} = ∑_{t=0}^k Δγ_t`. -/
theorem mdot_exact_sequence_isMinOn_entropicPath (C X0 : Matrix ι κ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hX0 : ∀ i j, 0 < X0 i j) {Δγ : ℕ → ℝ} (hΔγ : ∀ k, 0 < Δγ k)
    {Xseq : ℕ → Matrix ι κ ℝ} (hseq0 : Xseq 0 = X0)
    (hseqMem : ∀ k, Xseq (k + 1) ∈ transportPolytope r c)
    (hseqMin : ∀ k,
      IsMinOn (mdotSubproblemObjective C (Xseq k) (Δγ k)) (transportPolytope r c)
        (Xseq (k + 1))) (k : ℕ) :
    IsMinOn
      (fun P ↦ C.unregularizedTransportCost P +
        (1 / ∑ t ∈ Finset.range (k + 1), Δγ t) * relEntropy P X0)
      (transportPolytope r c) (Xseq (k + 1)) := by
  induction k with
  | zero =>
    refine isMinOn_iff.2 fun P hP ↦ ?_
    have hsum0 : ∑ t ∈ Finset.range (0 + 1), Δγ t = Δγ 0 := by simp
    have h0 := isMinOn_iff.1 (hseqMin 0) P hP
    rw [mdotSubproblemObjective_apply, mdotSubproblemObjective_apply, hseq0] at h0
    rwa [hsum0]
  | succ k ih =>
    have hγpos : 0 < ∑ t ∈ Finset.range (k + 1), Δγ t :=
      Finset.sum_pos (fun t _ ↦ hΔγ t) ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
    have hiff := mdot_subproblem_isMinOn_iff_of_isMinOn C X0 (Xseq (k + 1)) hr hc hX0
      hγpos (hΔγ (k + 1)) (hseqMem k) ih (hseqMem (k + 1))
    have hstep := hiff.1 (hseqMin (k + 1))
    simpa only [Finset.sum_range_succ] using hstep

/-- Exact IPOT regularization-path theorem: under proximal weights `0 < β k`, an exact IPOT
sequence `Yseq` solving `ipotSubproblemObjective C (Yseq k) (β k)` on `transportPolytope r c`
minimizes the entropic transport path objective at cumulative inverse temperature
`∑_{t=0}^k (1 / β t)`. -/
theorem ipot_exact_sequence_isMinOn_entropicPath (C X0 : Matrix ι κ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hX0 : ∀ i j, 0 < X0 i j) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k)
    {Yseq : ℕ → Matrix ι κ ℝ} (hY0 : Yseq 0 = X0)
    (hYMem : ∀ k, Yseq (k + 1) ∈ transportPolytope r c)
    (hYMin : ∀ k,
      IsMinOn (ipotSubproblemObjective C (Yseq k) (β k)) (transportPolytope r c)
        (Yseq (k + 1))) (k : ℕ) :
    IsMinOn
      (fun P ↦ C.unregularizedTransportCost P +
        (1 / ∑ t ∈ Finset.range (k + 1), (1 / β t)) * relEntropy P X0)
      (transportPolytope r c) (Yseq (k + 1)) := by
  refine mdot_exact_sequence_isMinOn_entropicPath C X0 hr hc hX0
    (fun t ↦ one_div_pos.2 (hβ t)) hY0 hYMem (fun t ↦ ?_) k
  rw [mdotSubproblemObjective_eq_ipotSubproblemObjective C (Yseq t) (hβ t).ne']
  exact hYMin t

/-- **Exact MDOT and exact IPOT trace the same entropic-regularization path.** Under matched
strictly positive initialization `Xseq 0 = X0 = Yseq 0`, matched step sizes `Δγ k = 1 / β k`
(`0 < β k`), and inverse-temperature recursion `γ 0 = 0`, `γ (k + 1) = γ k + Δγ k`, exact MDOT
and exact IPOT produce the exact same sequence of transport plans `Xseq k = Yseq k` and minimize
the entropic-path objective at `γ (k + 1)` for every `k : ℕ`. -/
theorem mdot_eq_ipot_along_entropicPath (C X0 : Matrix ι κ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hX0 : ∀ i j, 0 < X0 i j) {β Δγ γ : ℕ → ℝ} (hβ : ∀ k, 0 < β k)
    (hΔγ : ∀ k, Δγ k = 1 / β k) (hγ0 : γ 0 = 0) (hγsucc : ∀ k, γ (k + 1) = γ k + Δγ k)
    {Xseq Yseq : ℕ → Matrix ι κ ℝ} (hXseq0 : Xseq 0 = X0) (hYseq0 : Yseq 0 = X0)
    (hXMem : ∀ k, Xseq (k + 1) ∈ transportPolytope r c)
    (hYMem : ∀ k, Yseq (k + 1) ∈ transportPolytope r c)
    (hXMin : ∀ k,
      IsMinOn (mdotSubproblemObjective C (Xseq k) (Δγ k)) (transportPolytope r c)
        (Xseq (k + 1)))
    (hYMin : ∀ k,
      IsMinOn (ipotSubproblemObjective C (Yseq k) (β k)) (transportPolytope r c)
        (Yseq (k + 1))) :
    (∀ k, Xseq k = Yseq k) ∧
      ∀ k, IsMinOn
        (fun P ↦ C.unregularizedTransportCost P + (1 / γ (k + 1)) * relEntropy P X0)
        (transportPolytope r c) (Xseq (k + 1)) := by
  have hΔγ_pos : ∀ k, 0 < Δγ k := fun k ↦ by rw [hΔγ k]; exact one_div_pos.2 (hβ k)
  have hγ_eq : ∀ k, γ k = ∑ t ∈ Finset.range k, Δγ t := by
    intro k
    induction k with
    | zero => simpa using hγ0
    | succ k ih => rw [hγsucc k, ih, Finset.sum_range_succ]
  have hXpath : ∀ k,
      IsMinOn (fun P ↦ C.unregularizedTransportCost P + (1 / γ (k + 1)) * relEntropy P X0)
        (transportPolytope r c) (Xseq (k + 1)) := fun k ↦ by
    rw [hγ_eq (k + 1)]
    exact mdot_exact_sequence_isMinOn_entropicPath C X0 hr hc hX0 hΔγ_pos hXseq0 hXMem hXMin k
  have hYpath : ∀ k,
      IsMinOn (fun P ↦ C.unregularizedTransportCost P + (1 / γ (k + 1)) * relEntropy P X0)
        (transportPolytope r c) (Yseq (k + 1)) := fun k ↦ by
    rw [hγ_eq (k + 1)]
    simpa [← hΔγ] using
      ipot_exact_sequence_isMinOn_entropicPath C X0 hr hc hX0 hβ hYseq0 hYMem hYMin k
  refine ⟨fun k ↦ ?_, hXpath⟩
  cases k with
  | zero => rw [hXseq0, hYseq0]
  | succ k =>
    have hγpos : 0 < γ (k + 1) := by
      rw [hγ_eq (k + 1)]
      exact Finset.sum_pos (fun t _ ↦ hΔγ_pos t) ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
    exact eq_of_isMinOn_entropicPath C X0 hr hc hX0 hγpos
      (hXMem k) (hXpath k) (hYMem k) (hYpath k)

end MDOTPath

end Papers.arxiv_2609_33814
