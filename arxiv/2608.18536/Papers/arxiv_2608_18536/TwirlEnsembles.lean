module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2608_18536.CircuitEnsemble
public import Papers.arxiv_2608_18536.SingleClifford
public import Papers.arxiv_2608_18536.SkolemNoether

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Positivity

/-!
# Twirled Two-Qubit Gate Ensembles, Gate-Count Decomposition, and Regularity Verification

This module formalizes the Clifford-twirled CNOT distribution (Definition 2.3), the
three-element cyclic twirl $\{I, R, R^2\}$
(Remark 2.1), the symmetric entangling twirl construction from
Sections 1.2 and 2.1, and the explicit layer/circuit gate-count decomposition (Figure 2 and
Section 2.1, line 285: $(n / 2) T$ two-qubit / CNOT gates and $2 n T$ single-qubit Clifford gates)
of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from
Shallow Clifford Circuits with Random Matchings* (`arXiv:2608.18536v1`), and proves that each
ensemble satisfies Definition 2.1 (`UniversalityConditions`).

## Main declarations

* `Papers.arxiv_2608_18536.uniformSingleCliffordPMF`,
  `Papers.arxiv_2608_18536.cyclicLocalTwirlPMF`,
  `Papers.arxiv_2608_18536.twirledGateDist`: single-qubit twirl distributions and two-qubit
  local twirling.
* `Papers.arxiv_2608_18536.cnotTwirlDist`,
  `Papers.arxiv_2608_18536.cyclicCnotTwirlDist`,
  `Papers.arxiv_2608_18536.symmetrizedEntanglingTwirlDist`: concrete two-qubit gate ensembles.
* `Papers.arxiv_2608_18536.TwirledLayerSample`,
  `Papers.arxiv_2608_18536.TwirledCircuitSample`,
  `Papers.arxiv_2608_18536.twirledCircuitSamplePMF`,
  `Papers.arxiv_2608_18536.twirledCircuitSamplePMF_map_evalMatrix`: explicit Figure 2 circuit
  realization with $(n / 2) T$ two-qubit gates and $2 n T$ single-qubit Clifford twirl gates whose
  unitary pushforward equals `randomMatchingCircuitDist`.
* `Papers.arxiv_2608_18536.universalityConditions_of_subgroup_twirl`,
  `Papers.arxiv_2608_18536.universalityConditions_cnotTwirlDist`,
  `Papers.arxiv_2608_18536.universalityConditions_cyclicCnotTwirlDist`,
  `Papers.arxiv_2608_18536.universalityConditions_symmetrizedEntanglingTwirlDist`: verification
  of Definition 2.1 (`UniversalityConditions`).

## Source correspondence

* `arxiv_ver.tex`:
  - Section 1.2, Corollary 1.3 (`\label{cor:CNOTs-main}`, lines 159–167) and Section 2.1
    (line 285, Figure 2): `TwirledCircuitSample`, `twirledCircuitSamplePMF_map_evalMatrix`.
  - Section 2.1, Definition 2.3 (`\label{definition: clifford-twirled cnot layer}`,
    lines 271–276): `cnotTwirlDist`, `universalityConditions_cnotTwirlDist`.
  - Section 2.1, Remark 2.1 (`\label{rmk:cyclic-local-twirl}`, lines 278–283):
    `cyclicLocalTwirlPMF`, `cyclicCnotTwirlDist`, `universalityConditions_cyclicCnotTwirlDist`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped ENNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Single-Qubit and Two-Qubit Twirled Gate Distributions -/

/-- Uniform distribution over the $24$ canonical single-qubit Clifford coset representatives
`singleCliffordMat p b`, pushing forward to the uniform distribution on $\mathcal{C}_1 / U(1)$. -/
def uniformSingleCliffordPMF : PMF (Matrix (Fin 2) (Fin 2) ℂ) :=
  (PMF.uniformFintype (Fin 6 × Fin 4)).map fun pb ↦ singleCliffordMat pb.1 pb.2

/-- Uniform distribution over the $3$-element cyclic local Clifford set $\{I, R, R^2\}$
($R = HS$) from Remark 2.1. -/
def cyclicLocalTwirlPMF : PMF (Matrix (Fin 2) (Fin 2) ℂ) :=
  (PMF.uniformFintype (Fin 3)).map fun r : Fin 3 ↦ cyclicTwirlMat ^ (r : ℕ)

/-- Two-qubit local twirl of a distribution `g₀` by four independent single-qubit gates
$A, B, C, D \sim q_1$, outputting $(A \otimes B) G_0 (C \otimes D)$. -/
def twirledGateDist (q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ))
    (g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) :
    PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :=
  q₁.bind fun A ↦ q₁.bind fun B ↦ q₁.bind fun C ↦ q₁.bind fun D ↦ g₀.bind fun G₀ ↦
    PMF.pure (Matrix.piKronecker ![A, B] * G₀ * Matrix.piKronecker ![C, D])

/-- Definitional unfolding of `twirledGateDist`. -/
lemma twirledGateDist_def (q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ))
    (g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) :
    twirledGateDist q₁ g₀ =
      q₁.bind fun A ↦ q₁.bind fun B ↦ q₁.bind fun C ↦ q₁.bind fun D ↦ g₀.bind fun G₀ ↦
        PMF.pure (Matrix.piKronecker ![A, B] * G₀ * Matrix.piKronecker ![C, D]) := rfl

/-- **Definition 2.3 (Clifford-twirled CNOT distribution $p_{2, \mathrm{CNOT}}$, lines 271–275)**:
$G = (A \otimes B)\,\mathrm{CNOT}_{1\to 2}\,(C \otimes D)$ with independent uniform
$A, B, C, D \in \mathcal{C}_1$. -/
def cnotTwirlDist : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :=
  twirledGateDist uniformSingleCliffordPMF (PMF.pure cnotMat)

/-- **Remark 2.1 (`\label{rmk:cyclic-local-twirl}`, lines 278–283)**:
locally twirled CNOT using independent uniform gates $A, B, C, D \in \{I, R, R^2\}$. -/
def cyclicCnotTwirlDist : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :=
  twirledGateDist cyclicLocalTwirlPMF (PMF.pure cnotMat)

/-- **Section 1.2 (lines 166–167)**: locally twirled distribution formed by choosing equiprobably
between a fixed two-qubit gate $G_0$ and its inverse $G_0^\dagger$, then applying independent
single-qubit twirls from $q_1$. -/
def symmetrizedEntanglingTwirlDist (q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ))
    (G₀ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :=
  twirledGateDist q₁
    ((PMF.uniformFintype Bool).map fun b : Bool ↦ if b then G₀ᴴ else G₀)

/-! ### 2. Projective Algebra and `UniversalityConditions` Verification -/

private lemma projTensor_mul_projTensor (a₁ a₂ b₁ b₂ : ProjectiveMatrix (Fin 2)) :
    projTensor (a₁ * a₂) (b₁ * b₂) = projTensor a₁ b₁ * projTensor a₂ b₂ := by
  refine Quotient.inductionOn₂ a₁ a₂ fun A₁ A₂ ↦ Quotient.inductionOn₂ b₁ b₂ fun B₁ B₂ ↦ ?_
  change toProjMatrix (Matrix.piKronecker ![A₁ * A₂, B₁ * B₂]) =
    toProjMatrix (Matrix.piKronecker ![A₁, B₁] * Matrix.piKronecker ![A₂, B₂])
  rw [Matrix.piKronecker_mul]
  congr 2; funext i; fin_cases i <;> rfl

private lemma projectiveUnitaryToMatrix_mul {α : Type*} [Fintype α] [DecidableEq α]
    (u v : ProjectiveUnitary α) :
    projectiveUnitaryToMatrix (u * v) =
      projectiveUnitaryToMatrix u * projectiveUnitaryToMatrix v := by
  refine Quotient.inductionOn₂ u v fun U V ↦ ?_
  change toProjMatrix ((U * V : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) =
    toProjMatrix (U : Matrix α α ℂ) * toProjMatrix (V : Matrix α α ℂ)
  rw [Submonoid.coe_mul, toProjMatrix_mul]

private lemma projectiveUnitaryToMatrix_inv {α : Type*} [Fintype α] [DecidableEq α]
    (u : ProjectiveUnitary α) :
    projectiveUnitaryToMatrix u⁻¹ = star (projectiveUnitaryToMatrix u) := by
  refine Quotient.inductionOn u fun U ↦ ?_
  have hinv : ((U⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) = (U : Matrix α α ℂ)ᴴ := by
    rw [← Unitary.star_eq_inv]; rfl
  change toProjMatrix ((U⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) =
    star (toProjMatrix (U : Matrix α α ℂ))
  rw [hinv, toProjMatrix_conjTranspose]

private lemma projectiveUnitaryToMatrix_injective {α : Type*} [Fintype α] [DecidableEq α] :
    Function.Injective (projectiveUnitaryToMatrix (α := α)) := by
  intro u v huv
  refine Quotient.inductionOn₂ u v (fun U V h ↦ ?_) huv
  exact Quotient.sound (toProjMatrix_eq_iff.mp h)

private lemma pmf_map_uniformFintype_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha (e.injective (e.apply_symm_apply b ▸ h).symm)
    simp [ite_eq_right hne]

private lemma isCliffordSingle_piKronecker2_conj_wt {U₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hU₀c : IsCliffordSingle U₀) (ν : Fin 2 → Fin 4) :
    pauliWeight (cliffordConjIndex (Matrix.piKronecker ![U₀, U₀]) ν) = pauliWeight ν := by
  have hU₀_mul : U₀ * U₀ᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU₀c.1
  have hU₀_conj : U₀ᴴ * U₀ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU₀c.1
  have hpi : IsClifford (Matrix.piKronecker ![U₀, U₀]) :=
    IsCliffordSingle.piKronecker fun i ↦ by fin_cases i <;> exact hU₀c
  choose s b hb using fun a ↦ hU₀c.2 a
  have hprod : Matrix.piKronecker ![U₀, U₀] * pauliString ν * (Matrix.piKronecker ![U₀, U₀])ᴴ =
      (if xor (s (ν 0)) (s (ν 1)) then (-1 : ℂ) else 1) •
        pauliString ![b (ν 0), b (ν 1)] := by
    have h1 : (fun i : Fin 2 ↦ singlePauli (ν i)) = ![singlePauli (ν 0), singlePauli (ν 1)] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [pauliString_def, h1, piKronecker_conjTranspose, piKronecker_mul, piKronecker_mul]
    have hfac :
        Matrix.piKronecker (fun i ↦ ![U₀, U₀] i * ![singlePauli (ν 0), singlePauli (ν 1)] i *
            (![U₀, U₀] i)ᴴ) =
          Matrix.piKronecker ![U₀ * singlePauli (ν 0) * U₀ᴴ, U₀ * singlePauli (ν 1) * U₀ᴴ] := by
      congr 1; funext i; fin_cases i <;> rfl
    rw [hfac, hb (ν 0), hb (ν 1)]
    ext x y
    simp only [Matrix.piKronecker_apply, Matrix.smul_apply, pauliString_apply,
      Fin.prod_univ_two, smul_eq_mul]
    cases s (ν 0) <;> cases s (ν 1) <;> simp
  have hbnz (a : Fin 4) : b a = 0 ↔ a = 0 := by
    constructor <;> intro hz
    · have hba := hb a; rw [hz] at hba
      have htr := congrArg Matrix.trace hba
      have htrL : (U₀ * singlePauli a * U₀ᴴ).trace = (singlePauli a).trace := by
        rw [Matrix.trace_mul_comm (U₀ * singlePauli a) U₀ᴴ, ← Matrix.mul_assoc, hU₀_conj,
          Matrix.one_mul]
      rw [htrL, trace_singlePauli, trace_smul, trace_singlePauli, smul_eq_mul] at htr
      by_contra hne; simp only [hne, ↓reduceIte] at htr
      cases hs : s a <;> simp [hs] at htr
    · subst hz
      have htr := congrArg Matrix.trace (hb 0)
      have htrL : (U₀ * singlePauli 0 * U₀ᴴ).trace = 2 := by simp [hU₀_mul]
      rw [htrL, trace_smul, trace_singlePauli, smul_eq_mul] at htr
      by_contra hne; simp [hne] at htr
  rw [(hpi.cliffordConj_eq_of_eq hprod).2, pauliWeight_pair]
  have hν_eq : ν = ![ν 0, ν 1] := funext fun i ↦ by fin_cases i <;> rfl
  conv_rhs => rw [hν_eq, pauliWeight_pair]
  simp only [ne_eq, hbnz]

/-- General criterion verifying `UniversalityConditions` (Definition 2.1) for
`twirledGateDist q₁ g₀` whenever `q₁` is supported on `IsCliffordSingle`, its projective image is
the uniform distribution on a subgroup `H ≤ ProjectiveClifford1` acting transitively on
`{X, Y, Z}` up to sign, and `g₀` is a Clifford-supported distribution assigning positive mass to an
entangling gate with star-symmetric projective distribution. -/
theorem universalityConditions_of_subgroup_twirl
    {q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ)}
    {g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (hq₁_cliff : ∀ U ∈ q₁.support, IsCliffordSingle U)
    (hq₁_proj : PMF.map toProjMatrix q₁ =
      (PMF.uniformFintype ↥H).map fun h : ↥H ↦ projectiveUnitaryToMatrix h.1.1)
    (hH_trans : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 →
      ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsCliffordSingle U),
        mkProjClifford1 hU ∈ H ∧
        ∃ s : Bool, U * singlePauli a * Uᴴ = (if s then (-1 : ℂ) else 1) • singlePauli b)
    (hg₀_cliff : ∀ G ∈ g₀.support, IsClifford G)
    (hg₀_ent : ∃ G ∈ g₀.support, IsEntanglingGate2 G)
    (hg₀_rev : PMF.map star (PMF.map toProjMatrix g₀) = PMF.map toProjMatrix g₀) :
    UniversalityConditions (twirledGateDist q₁ g₀) := by
  have hpi_cliff {A B : Matrix (Fin 2) (Fin 2) ℂ}
      (hA : IsCliffordSingle A) (hB : IsCliffordSingle B) :
      IsClifford (Matrix.piKronecker ![A, B]) :=
    IsCliffordSingle.piKronecker fun i ↦ by fin_cases i <;> [exact hA; exact hB]
  have hq₁_left (h : ProjectiveClifford1) (hh : h ∈ H) :
      PMF.map (fun m ↦ projectiveUnitaryToMatrix h.1 * m) (PMF.map toProjMatrix q₁) =
        PMF.map toProjMatrix q₁ := by
    rw [hq₁_proj, PMF.map_comp]
    have hmul : (PMF.uniformFintype ↥H).map (fun x : ↥H ↦ (⟨h, hh⟩ : ↥H) * x) =
        PMF.uniformFintype ↥H :=
      pmf_map_uniformFintype_equiv (Equiv.mulLeft (⟨h, hh⟩ : ↥H))
    conv_rhs => rw [← hmul, PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformFintype ↥H)) (funext fun x ↦ ?_)
    change projectiveUnitaryToMatrix h.1 * projectiveUnitaryToMatrix x.1.1 =
      projectiveUnitaryToMatrix (h * x.1).1
    rw [← projectiveUnitaryToMatrix_mul]; rfl
  have hq₁_right (h : ProjectiveClifford1) (hh : h ∈ H) :
      PMF.map (fun m ↦ m * projectiveUnitaryToMatrix h.1) (PMF.map toProjMatrix q₁) =
        PMF.map toProjMatrix q₁ := by
    rw [hq₁_proj, PMF.map_comp]
    have hmul : (PMF.uniformFintype ↥H).map (fun x : ↥H ↦ x * (⟨h, hh⟩ : ↥H)) =
        PMF.uniformFintype ↥H :=
      pmf_map_uniformFintype_equiv (Equiv.mulRight (⟨h, hh⟩ : ↥H))
    conv_rhs => rw [← hmul, PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformFintype ↥H)) (funext fun x ↦ ?_)
    change projectiveUnitaryToMatrix x.1.1 * projectiveUnitaryToMatrix h.1 =
      projectiveUnitaryToMatrix (x.1 * h).1
    rw [← projectiveUnitaryToMatrix_mul]; rfl
  have hq₁_star : PMF.map star (PMF.map toProjMatrix q₁) = PMF.map toProjMatrix q₁ := by
    rw [hq₁_proj, PMF.map_comp]
    have hinv : (PMF.uniformFintype ↥H).map (fun x : ↥H ↦ x⁻¹) = PMF.uniformFintype ↥H :=
      pmf_map_uniformFintype_equiv (Equiv.inv ↥H)
    conv_rhs => rw [← hinv, PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformFintype ↥H)) (funext fun x ↦ ?_)
    change star (projectiveUnitaryToMatrix x.1.1) = projectiveUnitaryToMatrix (x.1⁻¹).1
    rw [← projectiveUnitaryToMatrix_inv]; rfl
  have hproj_eq :
      PMF.map toProjMatrix (twirledGateDist q₁ g₀) =
        (PMF.map toProjMatrix q₁).bind fun a ↦
          (PMF.map toProjMatrix q₁).bind fun b ↦
            (PMF.map toProjMatrix q₁).bind fun c ↦
              (PMF.map toProjMatrix q₁).bind fun d ↦
                (PMF.map toProjMatrix g₀).bind fun g ↦
                  PMF.pure (projTensor a b * g * projTensor c d) := by
    rw [twirledGateDist_def]
    simp only [PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def,
      toProjMatrix_mul, projTensor_toProjMatrix]
  refine ⟨?_, ⟨H, hH_trans, ?_, ?_⟩, ?_, ?_⟩
  · intro U hU
    rw [twirledGateDist_def, PMF.mem_support_bind_iff] at hU
    rcases hU with ⟨A, hA, hU⟩; rw [PMF.mem_support_bind_iff] at hU
    rcases hU with ⟨B, hB, hU⟩; rw [PMF.mem_support_bind_iff] at hU
    rcases hU with ⟨C, hC, hU⟩; rw [PMF.mem_support_bind_iff] at hU
    rcases hU with ⟨D, hD, hU⟩; rw [PMF.mem_support_bind_iff] at hU
    rcases hU with ⟨G₀, hG₀, hU⟩; rw [PMF.mem_support_pure_iff] at hU
    subst hU
    exact ((hpi_cliff (hq₁_cliff A hA) (hq₁_cliff B hB)).mul (hg₀_cliff G₀ hG₀)).mul
      (hpi_cliff (hq₁_cliff C hC) (hq₁_cliff D hD))
  · intro h₁ h₂ hh₁ hh₂
    rw [hproj_eq]
    have hL₁ := hq₁_left h₁ hh₁
    have hL₂ := hq₁_left h₂ hh₂
    calc
      PMF.map (fun m ↦ projTensor (projectiveUnitaryToMatrix h₁.1)
          (projectiveUnitaryToMatrix h₂.1) * m) _
        = (PMF.map toProjMatrix q₁).bind fun a ↦
            (PMF.map toProjMatrix q₁).bind fun b ↦
              (PMF.map toProjMatrix q₁).bind fun c ↦
                (PMF.map toProjMatrix q₁).bind fun d ↦
                  (PMF.map toProjMatrix g₀).bind fun g ↦
                    PMF.pure (projTensor (projectiveUnitaryToMatrix h₁.1 * a)
                      (projectiveUnitaryToMatrix h₂.1 * b) * g * projTensor c d) := by
          simp_rw [PMF.map_bind, PMF.pure_map, ← mul_assoc, ← projTensor_mul_projTensor]
      _ = (PMF.map (fun m ↦ projectiveUnitaryToMatrix h₁.1 * m) (PMF.map toProjMatrix q₁)).bind
            fun a ↦
              (PMF.map (fun m ↦ projectiveUnitaryToMatrix h₂.1 * m) (PMF.map toProjMatrix q₁)).bind
                fun b ↦
                  (PMF.map toProjMatrix q₁).bind fun c ↦
                    (PMF.map toProjMatrix q₁).bind fun d ↦
                      (PMF.map toProjMatrix g₀).bind fun g ↦
                        PMF.pure (projTensor a b * g * projTensor c d) := by
          simp only [PMF.bind_map]
          rfl
      _ = _ := by rw [hL₁, hL₂]
  · intro h₁ h₂ hh₁ hh₂
    rw [hproj_eq]
    have hR₁ := hq₁_right h₁ hh₁
    have hR₂ := hq₁_right h₂ hh₂
    calc
      PMF.map (fun m ↦ m * projTensor (projectiveUnitaryToMatrix h₁.1)
          (projectiveUnitaryToMatrix h₂.1)) _
        = (PMF.map toProjMatrix q₁).bind fun a ↦
            (PMF.map toProjMatrix q₁).bind fun b ↦
              (PMF.map toProjMatrix q₁).bind fun c ↦
                (PMF.map toProjMatrix q₁).bind fun d ↦
                  (PMF.map toProjMatrix g₀).bind fun g ↦
                    PMF.pure (projTensor a b * g * projTensor (c * projectiveUnitaryToMatrix h₁.1)
                      (d * projectiveUnitaryToMatrix h₂.1)) := by
          simp_rw [PMF.map_bind, PMF.pure_map, mul_assoc, ← projTensor_mul_projTensor]
      _ = (PMF.map toProjMatrix q₁).bind fun a ↦
            (PMF.map toProjMatrix q₁).bind fun b ↦
              (PMF.map (fun m ↦ m * projectiveUnitaryToMatrix h₁.1) (PMF.map toProjMatrix q₁)).bind
                fun c ↦
                  (PMF.map (fun m ↦ m * projectiveUnitaryToMatrix h₂.1)
                      (PMF.map toProjMatrix q₁)).bind fun d ↦
                    (PMF.map toProjMatrix g₀).bind fun g ↦
                      PMF.pure (projTensor a b * g * projTensor c d) := by
          simp only [PMF.bind_map]
          rfl
      _ = _ := by rw [hR₁, hR₂]
  · rcases hg₀_ent with ⟨G₀, hG₀, hEnt⟩
    obtain ⟨U₀, hU₀⟩ := q₁.support_nonempty
    have hU₀c := hq₁_cliff U₀ hU₀
    have hU₀H := isCliffordSingle_conjTranspose hU₀c
    let piU₀ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := Matrix.piKronecker ![U₀, U₀]
    let W₀ := piU₀ * G₀ * piU₀
    have hW₀_supp : W₀ ∈ (twirledGateDist q₁ g₀).support := by
      rw [twirledGateDist_def, PMF.mem_support_bind_iff]
      refine ⟨U₀, hU₀, ?_⟩; rw [PMF.mem_support_bind_iff]
      refine ⟨U₀, hU₀, ?_⟩; rw [PMF.mem_support_bind_iff]
      refine ⟨U₀, hU₀, ?_⟩; rw [PMF.mem_support_bind_iff]
      refine ⟨U₀, hU₀, ?_⟩; rw [PMF.mem_support_bind_iff]
      exact ⟨G₀, hG₀, by simp [W₀, piU₀]⟩
    refine ⟨W₀, hW₀_supp, ?_⟩
    have hG₀c := hg₀_cliff G₀ hG₀
    have hpi_c : IsClifford piU₀ := hpi_cliff hU₀c hU₀c
    have hW₀c : IsClifford W₀ := (hpi_c.mul hG₀c).mul hpi_c
    rw [isEntanglingGate2_iff_isEntanglingClifford2 hW₀c]
    obtain ⟨_, ν, hν1, hν2⟩ := (isEntanglingGate2_iff_isEntanglingClifford2 hG₀c).mp hEnt
    let ν₀ := cliffordConjIndex piU₀ᴴ ν
    refine ⟨hW₀c, ν₀, ?_, ?_⟩
    · have hpiH_eq : piU₀ᴴ = Matrix.piKronecker ![U₀ᴴ, U₀ᴴ] := by
        dsimp [piU₀]; rw [piKronecker_conjTranspose]
        congr 1; funext i; fin_cases i <;> rfl
      dsimp [ν₀]; rw [hpiH_eq, isCliffordSingle_piKronecker2_conj_wt hU₀H, hν1]
    · have hstep1 : cliffordConjIndex piU₀ ν₀ = ν := cliffordConjIndex_apply_conjTranspose hpi_c ν
      have hconjW : cliffordConjIndex W₀ ν₀ = cliffordConjIndex piU₀ (cliffordConjIndex G₀ ν) := by
        dsimp [W₀]
        rw [cliffordConjIndex_mul (hpi_c.mul hG₀c) hpi_c, hstep1,
          cliffordConjIndex_mul hpi_c hG₀c]
      rw [hconjW, isCliffordSingle_piKronecker2_conj_wt hU₀c, hν2]
  · rw [hproj_eq, PMF.map_bind]
    simp only [PMF.map_bind, PMF.pure_map]
    have hmul_star (a b c d : ProjectiveMatrix (Fin 2)) (g : ProjectiveMatrix (Fin 2 → Fin 2)) :
        star (projTensor a b * g * projTensor c d) =
          projTensor (star c) (star d) * star g * projTensor (star a) (star b) := by
      refine Quotient.inductionOn₂ a b fun A B ↦ Quotient.inductionOn₂ c d fun C D ↦
        Quotient.inductionOn g fun G ↦ ?_
      change toProjMatrix ((Matrix.piKronecker ![A, B] * G * Matrix.piKronecker ![C, D])ᴴ) =
        toProjMatrix (Matrix.piKronecker ![Cᴴ, Dᴴ] * Gᴴ * Matrix.piKronecker ![Aᴴ, Bᴴ])
      rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc,
        piKronecker_conjTranspose, piKronecker_conjTranspose]
      have hAB : (fun i : Fin 2 ↦ (![A, B] i)ᴴ) = ![Aᴴ, Bᴴ] :=
        funext fun i ↦ by fin_cases i <;> rfl
      have hCD : (fun i : Fin 2 ↦ (![C, D] i)ᴴ) = ![Cᴴ, Dᴴ] :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hAB, hCD]
    simp only [hmul_star]
    rw [PMF.bind_comm (PMF.map toProjMatrix q₁) (PMF.map toProjMatrix q₁)]
    conv_lhs =>
      arg 2; ext b; rw [PMF.bind_comm (PMF.map toProjMatrix q₁) (PMF.map toProjMatrix q₁)]
      arg 2; ext c; rw [PMF.bind_comm (PMF.map toProjMatrix q₁) (PMF.map toProjMatrix q₁)]
    rw [PMF.bind_comm (PMF.map toProjMatrix q₁) (PMF.map toProjMatrix q₁)]
    conv_lhs =>
      arg 2; ext c
      rw [PMF.bind_comm (PMF.map toProjMatrix q₁) (PMF.map toProjMatrix q₁)]
      arg 2; ext d
      rw [PMF.bind_comm (PMF.map toProjMatrix q₁) (PMF.map toProjMatrix q₁)]
    conv_rhs => rw [← hq₁_star, ← hg₀_rev]
    simp only [PMF.bind_map, Function.comp_def]

private lemma uniformSingleCliffordPMF_proj
    (inst : Fintype ↥(⊤ : Subgroup ProjectiveClifford1)) :
    PMF.map toProjMatrix uniformSingleCliffordPMF =
      (@PMF.uniformFintype _ inst _).map fun h ↦ projectiveUnitaryToMatrix h.1.1 := by
  let e : Fin 6 × Fin 4 ≃ ↥(⊤ : Subgroup ProjectiveClifford1) :=
    (Equiv.ofBijective _ singleCliffordMat_bijective).trans
      { toFun := fun x ↦ ⟨x, Subgroup.mem_top x⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h1 : (PMF.uniformFintype (Fin 6 × Fin 4)).map e = @PMF.uniformFintype _ inst _ := by
    let : Fintype ↥(⊤ : Subgroup ProjectiveClifford1) := inst
    exact pmf_map_uniformFintype_equiv e
  rw [uniformSingleCliffordPMF, ← h1, PMF.map_comp, PMF.map_comp]
  rfl

private def cyclicGen : ProjectiveClifford1 := mkProjClifford1 isCliffordSingle_cyclicTwirlMat

private lemma cyclicGen_pow_three : cyclicGen ^ 3 = 1 := by
  apply Subtype.ext; apply projectiveUnitaryToMatrix_injective
  have hpow : projectiveUnitaryToMatrix ((cyclicGen ^ 3 : ProjectiveClifford1).1) =
      toProjMatrix (cyclicTwirlMat ^ 3) := by
    have h3 : cyclicGen ^ 3 = (cyclicGen * cyclicGen) * cyclicGen := by
      rw [pow_succ, pow_two]
    have hm3 : cyclicTwirlMat ^ 3 = (cyclicTwirlMat * cyclicTwirlMat) * cyclicTwirlMat := by
      rw [pow_succ, pow_two]
    rw [h3, hm3, Subgroup.coe_mul, Subgroup.coe_mul, projectiveUnitaryToMatrix_mul,
      projectiveUnitaryToMatrix_mul, toProjMatrix_mul, toProjMatrix_mul]
    rfl
  change projectiveUnitaryToMatrix ((cyclicGen ^ 3 : ProjectiveClifford1).1) =
    projectiveUnitaryToMatrix (1 : ProjectiveClifford1).1
  rw [hpow, show projectiveUnitaryToMatrix (1 : ProjectiveClifford1).1 = toProjMatrix 1 from rfl,
    toProjMatrix_eq_iff]
  exact areProjectivelyEq_cyclicTwirlMat_pow_three_one

private lemma cyclicGen_orderOf : orderOf cyclicGen = 3 := by
  have hdvd : orderOf cyclicGen ∣ 3 := orderOf_dvd_of_pow_eq_one cyclicGen_pow_three
  have hne1 : cyclicGen ≠ 1 := by
    intro h
    have hm := congrArg (fun x : ProjectiveClifford1 ↦ projectiveUnitaryToMatrix x.1) h
    rcases toProjMatrix_eq_iff.mp hm with ⟨z, hz, hmat⟩
    have hzz : star z * z = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
        Complex.ofReal_one]
    have hmat' : cyclicTwirlMat = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := hmat
    have hconj : cyclicTwirlMat * singlePauli 1 * cyclicTwirlMatᴴ = singlePauli 1 := by
      rw [hmat', conjTranspose_smul, conjTranspose_one, smul_mul_assoc, Matrix.one_mul,
        mul_smul_comm, Matrix.mul_one, smul_smul, hzz, one_smul]
    rw [cyclicTwirlMat_conj_pauliX] at hconj
    have htr := congrArg (fun M ↦ (M * singlePauli 1).trace) hconj
    simp only [Matrix.neg_mul, trace_neg, trace_singlePauli_mul_singlePauli, ↓reduceIte] at htr
    norm_num at htr
  rcases Nat.dvd_prime (by decide : Nat.Prime 3) |>.mp hdvd with h1 | h3
  · exact (hne1 (orderOf_eq_one_iff.mp h1)).elim
  · exact h3

private lemma toProjMatrix_cyclicTwirlMat_pow (r : Fin 3) :
    toProjMatrix (cyclicTwirlMat ^ (r : ℕ)) =
      projectiveUnitaryToMatrix ((cyclicGen ^ (r : ℕ) : ProjectiveClifford1).1) := by
  fin_cases r
  · change toProjMatrix (cyclicTwirlMat ^ 0) =
      projectiveUnitaryToMatrix ((cyclicGen ^ 0 : ProjectiveClifford1).1)
    rw [pow_zero, pow_zero, OneMemClass.coe_one, toProjMatrix_one]; rfl
  · change toProjMatrix (cyclicTwirlMat ^ 1) =
      projectiveUnitaryToMatrix ((cyclicGen ^ 1 : ProjectiveClifford1).1)
    rw [pow_one, pow_one]; rfl
  · change toProjMatrix (cyclicTwirlMat ^ 2) =
      projectiveUnitaryToMatrix ((cyclicGen ^ 2 : ProjectiveClifford1).1)
    rw [sq, sq, toProjMatrix_mul, Subgroup.coe_mul, projectiveUnitaryToMatrix_mul]
    rfl

private lemma isCliffordSingle_cyclicTwirlMat_pow (r : Fin 3) :
    IsCliffordSingle (cyclicTwirlMat ^ (r : ℕ)) := by
  fin_cases r
  · exact ⟨by simp, fun x ↦ ⟨false, x, by simp⟩⟩
  · simpa using isCliffordSingle_cyclicTwirlMat
  · rw [sq]; exact isCliffordSingle_mul isCliffordSingle_cyclicTwirlMat
      isCliffordSingle_cyclicTwirlMat

private lemma isCliffordSingle_of_mem_cyclicLocalTwirlPMF_support
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ cyclicLocalTwirlPMF.support) :
    IsCliffordSingle U := by
  rw [cyclicLocalTwirlPMF, PMF.mem_support_map_iff] at hU
  rcases hU with ⟨r, _, rfl⟩
  exact isCliffordSingle_cyclicTwirlMat_pow r

private lemma exists_cyclicGen_conj {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsCliffordSingle U),
      mkProjClifford1 hU ∈ Subgroup.zpowers cyclicGen ∧
      ∃ s : Bool, U * singlePauli a * Uᴴ = (if s then (-1 : ℂ) else 1) • singlePauli b := by
  obtain ⟨r, s, hrs⟩ := exists_cyclicTwirlMat_pow_conj_singlePauli ha hb
  have hr := isCliffordSingle_cyclicTwirlMat_pow r
  have hmem : mkProjClifford1 hr ∈ Subgroup.zpowers cyclicGen := by
    have heq : mkProjClifford1 hr = cyclicGen ^ (r : ℕ) := by
      apply Subtype.ext; apply projectiveUnitaryToMatrix_injective
      exact toProjMatrix_cyclicTwirlMat_pow r
    rw [heq]; exact Subgroup.mem_zpowers_iff.mpr ⟨(r : ℤ), rfl⟩
  exact ⟨cyclicTwirlMat ^ (r : ℕ), hr, hmem, s, hrs⟩

private lemma cyclicLocalTwirlPMF_proj :
    PMF.map toProjMatrix cyclicLocalTwirlPMF =
      (PMF.uniformFintype (↥(Subgroup.zpowers cyclicGen))).map
        fun h ↦ projectiveUnitaryToMatrix h.1.1 := by
  let f : Fin 3 → ↥(Subgroup.zpowers cyclicGen) :=
    fun r ↦ ⟨cyclicGen ^ (r : ℕ), Subgroup.mem_zpowers_iff.mpr ⟨(r : ℤ), rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun r₁ r₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hpow : cyclicGen ^ (r₁ : ℕ) = cyclicGen ^ (r₂ : ℕ) := congrArg Subtype.val h
      have hmod := pow_inj_mod.mp hpow
      rw [cyclicGen_orderOf] at hmod
      exact Fin.ext (by omega)
    · rw [Subgroup.mem_zpowers_iff] at hx
      rcases hx with ⟨k, rfl⟩
      refine ⟨⟨(k % 3).toNat, by omega⟩, Subtype.ext ?_⟩
      change cyclicGen ^ ((k % 3).toNat : ℕ) = cyclicGen ^ k
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
      have hzpow : cyclicGen ^ (3 : ℤ) = 1 := by simpa using cyclicGen_pow_three
      have hdiv : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
      conv_rhs => rw [hdiv, _root_.zpow_add, _root_.zpow_mul, hzpow, _root_.one_zpow, one_mul]
  let e : Fin 3 ≃ ↥(Subgroup.zpowers cyclicGen) := Equiv.ofBijective f hf_bij
  have h1 : (PMF.uniformFintype (Fin 3)).map e =
      PMF.uniformFintype (↥(Subgroup.zpowers cyclicGen)) :=
    pmf_map_uniformFintype_equiv e
  rw [cyclicLocalTwirlPMF, ← h1, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · (PMF.uniformFintype (Fin 3)))
    (funext toProjMatrix_cyclicTwirlMat_pow)

private lemma isEntanglingGate2_cnotMat : IsEntanglingGate2 cnotMat :=
  (isEntanglingGate2_iff_isEntanglingClifford2 isClifford_cnotMat).mpr
    isEntanglingClifford2_cnotMat

/-- **Definition 2.3 regularity theorem (`arxiv_ver.tex`, line 276)**: the Clifford-twirled CNOT
distribution $p_{2, \mathrm{CNOT}}$ satisfies all three regularity conditions of Definition 2.1
(`UniversalityConditions`). -/
theorem universalityConditions_cnotTwirlDist : UniversalityConditions cnotTwirlDist := by
  let instTop : Fintype ↥(⊤ : Subgroup ProjectiveClifford1) := Fintype.ofFinite _
  refine @universalityConditions_of_subgroup_twirl _ _ (⊤ : Subgroup ProjectiveClifford1) instTop
    ?_ (uniformSingleCliffordPMF_proj instTop) ?_ ?_ ?_ ?_
  · intro U hU
    rw [uniformSingleCliffordPMF, PMF.mem_support_map_iff] at hU
    rcases hU with ⟨⟨p, b⟩, _, rfl⟩
    exact isCliffordSingle_singleCliffordMat p b
  · intro a b ha hb
    obtain ⟨r, s, hrs⟩ := exists_cyclicTwirlMat_pow_conj_singlePauli ha hb
    exact ⟨cyclicTwirlMat ^ (r : ℕ), isCliffordSingle_cyclicTwirlMat_pow r,
      Subgroup.mem_top _, s, hrs⟩
  · intro G hG; rw [PMF.mem_support_pure_iff] at hG; subst hG; exact isClifford_cnotMat
  · exact ⟨cnotMat, by rw [PMF.mem_support_pure_iff], isEntanglingGate2_cnotMat⟩
  · rw [PMF.pure_map, PMF.pure_map, ← toProjMatrix_conjTranspose, cnotMat_conjTranspose]

/-- **Remark 2.1 regularity theorem (`\label{rmk:cyclic-local-twirl}`, lines 278–283)**: the
CNOT distribution twirled by the $3$-element cyclic local Clifford set $\{I, R, R^2\}$ satisfies
all three regularity conditions of Definition 2.1 (`UniversalityConditions`). -/
theorem universalityConditions_cyclicCnotTwirlDist :
    UniversalityConditions cyclicCnotTwirlDist := by
  refine universalityConditions_of_subgroup_twirl (Subgroup.zpowers cyclicGen)
    (fun _ hU ↦ isCliffordSingle_of_mem_cyclicLocalTwirlPMF_support hU)
    cyclicLocalTwirlPMF_proj (fun _ _ ha hb ↦ exists_cyclicGen_conj ha hb) ?_ ?_ ?_
  · intro G hG; rw [PMF.mem_support_pure_iff] at hG; subst hG; exact isClifford_cnotMat
  · exact ⟨cnotMat, by rw [PMF.mem_support_pure_iff], isEntanglingGate2_cnotMat⟩
  · rw [PMF.pure_map, PMF.pure_map, ← toProjMatrix_conjTranspose, cnotMat_conjTranspose]

/-- **Section 1.2 general entangling-gate regularity theorem (lines 166–167)**: for any entangling
two-qubit Clifford gate $G_0 \in \mathcal{C}_2$, choosing equiprobably between $G_0$ and
$G_0^\dagger$ and applying independent uniform or cyclic single-qubit Clifford twirls yields a
distribution satisfying `UniversalityConditions`. -/
theorem universalityConditions_symmetrizedEntanglingTwirlDist
    {q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ)} (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (hq₁_cliff : ∀ U ∈ q₁.support, IsCliffordSingle U)
    (hq₁_proj : PMF.map toProjMatrix q₁ =
      (PMF.uniformFintype ↥H).map fun h : ↥H ↦ projectiveUnitaryToMatrix h.1.1)
    (hH_trans : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 →
      ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsCliffordSingle U),
        mkProjClifford1 hU ∈ H ∧
        ∃ s : Bool, U * singlePauli a * Uᴴ = (if s then (-1 : ℂ) else 1) • singlePauli b)
    {G₀ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hG₀c : IsClifford G₀) (hG₀e : IsEntanglingGate2 G₀) :
    UniversalityConditions (symmetrizedEntanglingTwirlDist q₁ G₀) := by
  refine universalityConditions_of_subgroup_twirl H hq₁_cliff hq₁_proj hH_trans ?_ ?_ ?_
  · intro G hG
    rw [PMF.mem_support_map_iff] at hG
    rcases hG with ⟨b, _, rfl⟩
    cases b <;> [exact hG₀c; exact hG₀c.conjTranspose]
  · refine ⟨G₀, ?_, hG₀e⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨false, by simp, rfl⟩
  · have hnot : (PMF.uniformFintype Bool).map Bool.not = PMF.uniformFintype Bool :=
      pmf_map_uniformFintype_equiv
        { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not,
          right_inv := Bool.not_not }
    have hrhs : PMF.map toProjMatrix
        ((PMF.uniformFintype Bool).map fun b : Bool ↦ if b then G₀ᴴ else G₀) =
        PMF.map (toProjMatrix ∘ (fun b : Bool ↦ if b then G₀ᴴ else G₀) ∘ Bool.not)
          (PMF.uniformFintype Bool) := by
      conv_lhs => rw [← hnot, PMF.map_comp, PMF.map_comp]
      rfl
    conv_rhs => rw [hrhs]
    rw [PMF.map_comp, PMF.map_comp]
    have hss : star (star (toProjMatrix G₀)) = toProjMatrix G₀ := by
      rw [← toProjMatrix_conjTranspose, ← toProjMatrix_conjTranspose, conjTranspose_conjTranspose]
    refine congrArg (PMF.map · (PMF.uniformFintype Bool)) (funext fun b ↦ ?_)
    cases b <;> simp [hss]

/-- **Section 1.2 uniform-twirl entangling-gate regularity theorem (lines 166–167)**: for any
entangling two-qubit Clifford gate $G_0 \in \mathcal{C}_2$, choosing equiprobably between $G_0$
and $G_0^\dagger$ and applying independent uniform single-qubit Clifford twirls
`uniformSingleCliffordPMF` satisfies `UniversalityConditions`. -/
theorem universalityConditions_uniformSymmetrizedEntanglingTwirlDist
    {G₀ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hG₀c : IsClifford G₀) (hG₀e : IsEntanglingGate2 G₀) :
    UniversalityConditions (symmetrizedEntanglingTwirlDist uniformSingleCliffordPMF G₀) := by
  let instTop : Fintype ↥(⊤ : Subgroup ProjectiveClifford1) := Fintype.ofFinite _
  refine @universalityConditions_symmetrizedEntanglingTwirlDist
    uniformSingleCliffordPMF (⊤ : Subgroup ProjectiveClifford1) instTop
    ?_ (uniformSingleCliffordPMF_proj instTop) ?_ G₀ hG₀c hG₀e
  · intro U hU
    rw [uniformSingleCliffordPMF, PMF.mem_support_map_iff] at hU
    rcases hU with ⟨⟨p, b⟩, _, rfl⟩
    exact isCliffordSingle_singleCliffordMat p b
  · intro a b ha hb
    obtain ⟨r, s, hrs⟩ := exists_cyclicTwirlMat_pow_conj_singlePauli ha hb
    exact ⟨cyclicTwirlMat ^ (r : ℕ), isCliffordSingle_cyclicTwirlMat_pow r,
      Subgroup.mem_top _, s, hrs⟩

/-- **Section 1.2 & Remark 2.1 cyclic-twirl entangling-gate regularity theorem**: for any
entangling two-qubit Clifford gate $G_0 \in \mathcal{C}_2$, choosing equiprobably between $G_0$
and $G_0^\dagger$ and applying independent cyclic single-qubit Clifford twirls
`cyclicLocalTwirlPMF` satisfies `UniversalityConditions`. -/
theorem universalityConditions_cyclicSymmetrizedEntanglingTwirlDist
    {G₀ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hG₀c : IsClifford G₀) (hG₀e : IsEntanglingGate2 G₀) :
    UniversalityConditions (symmetrizedEntanglingTwirlDist cyclicLocalTwirlPMF G₀) :=
  universalityConditions_symmetrizedEntanglingTwirlDist (Subgroup.zpowers cyclicGen)
    (fun _ hU ↦ isCliffordSingle_of_mem_cyclicLocalTwirlPMF_support hU)
    cyclicLocalTwirlPMF_proj (fun _ _ ha hb ↦ exists_cyclicGen_conj ha hb) hG₀c hG₀e

/-! ### 3. Explicit Figure 2 Layer/Circuit Decomposition and Gate Counts -/

/-- Explicit gate-level realization of a single locally twirled random-matching layer
(Figure 2, and Section 2.1, line 285):
an ordered perfect matching `perm`, $n$ pre-matching single-qubit gates `preLocal`,
$n / 2$ matched two-qubit core gates `pairGates`, and $n$ post-matching single-qubit gates
`postLocal`. -/
structure TwirledLayerSample (n : ℕ) where
  /-- Ordered perfect matching permutation $\sigma \in S_n$. -/
  perm : Equiv.Perm (Fin n)
  /-- Pre-matching single-qubit gates $R_i$ ($n$ single-qubit gates). -/
  preLocal : Fin n → Matrix (Fin 2) (Fin 2) ℂ
  /-- Matched two-qubit core gates $G_k$ ($n / 2$ two-qubit gates, e.g. CNOT). -/
  pairGates : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ
  /-- Post-matching single-qubit gates $L_i$ ($n$ single-qubit gates). -/
  postLocal : Fin n → Matrix (Fin 2) (Fin 2) ℂ

/-- Unitary matrix implemented by a `TwirledLayerSample`:
$(\bigotimes_{i=1}^n L_i) \cdot \Gamma(\sigma, G) \cdot (\bigotimes_{i=1}^n R_i)$. -/
def TwirledLayerSample.evalMatrix {n : ℕ} (hn : Even n) (L : TwirledLayerSample n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.piKronecker L.postLocal *
    matchingLayerMatrix hn L.perm L.pairGates *
    Matrix.piKronecker L.preLocal

/-- Number of two-qubit core gates in one `TwirledLayerSample` ($n / 2$, Section 2.1, line 285). -/
def TwirledLayerSample.twoQubitGateCount {n : ℕ} (_L : TwirledLayerSample n) : ℕ :=
  Fintype.card (Fin (n / 2))

/-- Number of single-qubit twirl gates in one `TwirledLayerSample` ($2 n$: $n$ before and $n$ after
the two-qubit matching layer, Figure 2). -/
def TwirledLayerSample.singleQubitGateCount {n : ℕ} (_L : TwirledLayerSample n) : ℕ :=
  Fintype.card (Fin n) + Fintype.card (Fin n)

@[simp] lemma TwirledLayerSample.twoQubitGateCount_eq {n : ℕ} (L : TwirledLayerSample n) :
    L.twoQubitGateCount = n / 2 := by
  simp [twoQubitGateCount]

@[simp] lemma TwirledLayerSample.singleQubitGateCount_eq {n : ℕ} (L : TwirledLayerSample n) :
    L.singleQubitGateCount = 2 * n := by
  simp [singleQubitGateCount, two_mul]

/-- Factoring `TwirledLayerSample.evalMatrix` into a single `matchingLayerMatrix` with pair-wise
locally twirled gates $(L_{\sigma(2k)} \otimes L_{\sigma(2k+1)}) G_k
(R_{\sigma(2k)} \otimes R_{\sigma(2k+1)})$. -/
lemma TwirledLayerSample.evalMatrix_eq_matchingLayerMatrix {n : ℕ} (hn : Even n)
    (L : TwirledLayerSample n) :
    L.evalMatrix hn =
      matchingLayerMatrix hn L.perm fun k ↦
        Matrix.piKronecker ![L.postLocal (L.perm (slotPairEquiv hn (k, 0))),
            L.postLocal (L.perm (slotPairEquiv hn (k, 1)))] *
          L.pairGates k *
          Matrix.piKronecker ![L.preLocal (L.perm (slotPairEquiv hn (k, 0))),
            L.preLocal (L.perm (slotPairEquiv hn (k, 1)))] := by
  rw [evalMatrix, ← matchingLayerMatrix_piKronecker_single hn L.perm L.postLocal,
    ← matchingLayerMatrix_piKronecker_single hn L.perm L.preLocal,
    matchingLayerMatrix_mul, matchingLayerMatrix_mul]
  congr 1; funext k
  have hpost :
      (fun a : Fin 2 ↦ L.postLocal (L.perm (slotPairEquiv hn (k, a)))) =
        ![L.postLocal (L.perm (slotPairEquiv hn (k, 0))),
          L.postLocal (L.perm (slotPairEquiv hn (k, 1)))] :=
    funext fun a ↦ by fin_cases a <;> rfl
  have hpre :
      (fun a : Fin 2 ↦ L.preLocal (L.perm (slotPairEquiv hn (k, a)))) =
        ![L.preLocal (L.perm (slotPairEquiv hn (k, 0))),
          L.preLocal (L.perm (slotPairEquiv hn (k, 1)))] :=
    funext fun a ↦ by fin_cases a <;> rfl
  rw [hpost, hpre]

/-- Probability distribution on `TwirledLayerSample n` sampling a uniform ordered matching
$\sigma \in S_n$, $n / 2$ independent core two-qubit gates from $g_0$, and $2n$ independent
single-qubit twirl gates from $q_1$. -/
def twirledLayerSamplePMF (n : ℕ)
    (q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ))
    (g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) :
    PMF (TwirledLayerSample n) :=
  (PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun σ ↦
    (pmfFinPi (fun _ : Fin n ↦ q₁)).bind fun pre ↦
      (pmfFinPi (fun _ : Fin (n / 2) ↦ g₀)).bind fun G ↦
        (pmfFinPi (fun _ : Fin n ↦ q₁)).bind fun post ↦
          PMF.pure ⟨σ, pre, G, post⟩

private lemma pmfFinPi_reindex_slotPairEquiv {α : Type*} {n : ℕ} (hn : Even n)
    (σ : Equiv.Perm (Fin n)) (q : PMF α) :
    (pmfFinPi (fun _ : Fin n ↦ q)).map
        (fun (f : Fin n → α) (k : Fin (n / 2)) ↦
          (f (σ (slotPairEquiv hn (k, 0))), f (σ (slotPairEquiv hn (k, 1))))) =
      pmfFinPi (fun _ : Fin (n / 2) ↦
        q.bind fun a ↦ q.bind fun b ↦ PMF.pure (a, b)) := by
  classical
  let e : (Fin n → α) ≃ (Fin (n / 2) → α × α) :=
    { toFun := fun f k ↦ (f (σ (slotPairEquiv hn (k, 0))), f (σ (slotPairEquiv hn (k, 1))))
      invFun := fun g i ↦
        let ka := ((slotPairEquiv hn).trans σ).symm i
        if ka.2 = 0 then (g ka.1).1 else (g ka.1).2
      left_inv := fun f ↦ funext fun i ↦ by
        dsimp only
        set ka := ((slotPairEquiv hn).trans σ).symm i
        have hi : σ (slotPairEquiv hn ka) = i := ((slotPairEquiv hn).trans σ).apply_symm_apply i
        rcases Fin.exists_fin_two.mp ⟨ka.2, rfl⟩ with h0 | h1
        · have hka : (ka.1, (0 : Fin 2)) = ka := Prod.ext rfl h0.symm
          simp [h0, hka, hi]
        · have hka : (ka.1, (1 : Fin 2)) = ka := Prod.ext rfl h1.symm
          simp [h1, hka, hi]
      right_inv := fun g ↦ funext fun k ↦ by
        ext <;> simp }
  have hpair_apply (ab : α × α) :
      (q.bind fun a ↦ q.bind fun b ↦ PMF.pure (a, b)) ab = q ab.1 * q ab.2 := by
    rw [PMF.bind_apply, tsum_eq_single ab.1]
    · rw [PMF.bind_apply, tsum_eq_single ab.2]
      · simp
      · intro b hb
        have hne : ab ≠ (ab.1, b) := fun h ↦ hb (congrArg Prod.snd h).symm
        simp [PMF.pure_apply, ite_eq_right hne]
    · intro a ha
      have hzero : (q.bind fun b ↦ PMF.pure (a, b)) ab = 0 := by
        rw [PMF.bind_apply]
        refine tsum_eq_zero_iff.mpr fun b ↦ ?_
        have hne : ab ≠ (a, b) := fun h ↦ ha (congrArg Prod.fst h).symm
        simp [PMF.pure_apply, ite_eq_right hne]
      rw [hzero, mul_zero]
  ext g
  change (pmfFinPi (fun _ : Fin n ↦ q)).map e g = _
  rw [PMF.map_apply, tsum_eq_single (e.symm g)]
  · rw [ite_eq_left (e.apply_symm_apply g).symm, pmfFinPi_apply, pmfFinPi_apply]
    simp_rw [hpair_apply]
    have hprod :
        (∏ i : Fin n, q (e.symm g i)) =
          ∏ k : Fin (n / 2), ∏ a : Fin 2, q (e.symm g (σ (slotPairEquiv hn (k, a)))) := by
      calc
        (∏ i : Fin n, q (e.symm g i))
            = ∏ ka : Fin (n / 2) × Fin 2, q (e.symm g (((slotPairEquiv hn).trans σ) ka)) :=
              (Equiv.prod_comp ((slotPairEquiv hn).trans σ) fun i ↦ q (e.symm g i)).symm
        _ = ∏ k : Fin (n / 2), ∏ a : Fin 2, q (e.symm g (σ (slotPairEquiv hn (k, a)))) :=
              Fintype.prod_prod_type fun ka : Fin (n / 2) × Fin 2 ↦
                q (e.symm g (σ (slotPairEquiv hn ka)))
    rw [hprod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Fin.prod_univ_two]
    have h0 : e.symm g (σ (slotPairEquiv hn (k, 0))) = (g k).1 :=
      congrArg Prod.fst (congrFun (e.apply_symm_apply g) k)
    have h1 : e.symm g (σ (slotPairEquiv hn (k, 1))) = (g k).2 :=
      congrArg Prod.snd (congrFun (e.apply_symm_apply g) k)
    rw [h0, h1]
  · intro f hf
    have hne : g ≠ e f := fun h ↦ hf (e.injective (h.symm.trans (e.apply_symm_apply g).symm))
    simp [ite_eq_right hne]

private lemma pmfFinPi_zip3_map {α β γ δ : Type*} :
    ∀ {m : ℕ} (p₁ : Fin m → PMF α) (p₂ : Fin m → PMF β) (p₃ : Fin m → PMF γ)
      (f : Fin m → α → β → γ → δ),
      ((pmfFinPi p₁).bind fun x ↦ (pmfFinPi p₂).bind fun y ↦ (pmfFinPi p₃).bind fun z ↦
          PMF.pure (fun i ↦ f i (x i) (y i) (z i))) =
        pmfFinPi (fun i ↦
          (p₁ i).bind fun a ↦ (p₂ i).bind fun b ↦ (p₃ i).bind fun c ↦ PMF.pure (f i a b c))
  | 0, p₁, p₂, p₃, f => by
    simp only [pmfFinPi_zero, PMF.pure_bind]
    congr 1; exact Subsingleton.elim _ _
  | m + 1, p₁, p₂, p₃, f => by
    simp only [pmfFinPi_succ, PMF.bind_bind, PMF.pure_bind]
    have ih := pmfFinPi_zip3_map (fun i : Fin m ↦ p₁ i.succ)
      (fun i : Fin m ↦ p₂ i.succ) (fun i : Fin m ↦ p₃ i.succ) (fun i ↦ f i.succ)
    refine congrArg ((p₁ 0).bind) (funext fun a₀ ↦ ?_)
    rw [PMF.bind_comm (pmfFinPi fun i : Fin m ↦ p₁ i.succ) (p₂ 0)]
    refine congrArg ((p₂ 0).bind) (funext fun b₀ ↦ ?_)
    have hfn (xs : Fin m → α) (ys : Fin m → β) (c₀ : γ) (zs : Fin m → γ) :
        (fun i : Fin (m + 1) ↦
          f i (@Fin.cons m (fun _ ↦ α) a₀ xs i)
            (@Fin.cons m (fun _ ↦ β) b₀ ys i)
            (@Fin.cons m (fun _ ↦ γ) c₀ zs i)) =
          @Fin.cons m (fun _ ↦ δ) (f 0 a₀ b₀ c₀)
            (fun i : Fin m ↦ f i.succ (xs i) (ys i) (zs i)) := by
      funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    simp_rw [hfn]
    have hswap :
        ((pmfFinPi fun i : Fin m ↦ p₁ i.succ).bind fun xs ↦
            (pmfFinPi fun i : Fin m ↦ p₂ i.succ).bind fun ys ↦
              (p₃ 0).bind fun c₀ ↦
                (pmfFinPi fun i : Fin m ↦ p₃ i.succ).bind fun zs ↦
                  PMF.pure (@Fin.cons m (fun _ ↦ δ) (f 0 a₀ b₀ c₀)
                    (fun i : Fin m ↦ f i.succ (xs i) (ys i) (zs i)))) =
          (p₃ 0).bind fun c₀ ↦
            (pmfFinPi fun i : Fin m ↦ p₁ i.succ).bind fun xs ↦
              (pmfFinPi fun i : Fin m ↦ p₂ i.succ).bind fun ys ↦
                (pmfFinPi fun i : Fin m ↦ p₃ i.succ).bind fun zs ↦
                  PMF.pure (@Fin.cons m (fun _ ↦ δ) (f 0 a₀ b₀ c₀)
                    (fun i : Fin m ↦ f i.succ (xs i) (ys i) (zs i))) := by
      rw [← PMF.bind_comm (pmfFinPi fun i : Fin m ↦ p₁ i.succ) (p₃ 0)]
      refine congrArg ((pmfFinPi fun i : Fin m ↦ p₁ i.succ).bind) (funext fun xs ↦ ?_)
      rw [← PMF.bind_comm (pmfFinPi fun i : Fin m ↦ p₂ i.succ) (p₃ 0)]
    rw [hswap]
    refine congrArg ((p₃ 0).bind) (funext fun c₀ ↦ ?_)
    have hcons :
        ((pmfFinPi fun i : Fin m ↦ p₁ i.succ).bind fun xs ↦
            (pmfFinPi fun i : Fin m ↦ p₂ i.succ).bind fun ys ↦
              (pmfFinPi fun i : Fin m ↦ p₃ i.succ).bind fun zs ↦
                PMF.pure (@Fin.cons m (fun _ ↦ δ) (f 0 a₀ b₀ c₀)
                  (fun i : Fin m ↦ f i.succ (xs i) (ys i) (zs i)))) =
          ((pmfFinPi fun i : Fin m ↦ p₁ i.succ).bind fun xs ↦
            (pmfFinPi fun i : Fin m ↦ p₂ i.succ).bind fun ys ↦
              (pmfFinPi fun i : Fin m ↦ p₃ i.succ).bind fun zs ↦
                PMF.pure (fun i : Fin m ↦ f i.succ (xs i) (ys i) (zs i))).bind
            (fun ws ↦ PMF.pure (@Fin.cons m (fun _ ↦ δ) (f 0 a₀ b₀ c₀) ws)) := by
      simp [PMF.bind_bind, PMF.pure_bind]
    rw [hcons, ih]

/-- Pushing `twirledLayerSamplePMF` forward along `TwirledLayerSample.evalMatrix` yields
`randomMatchingLayerDist hn (twirledGateDist q₁ g₀)`. -/
theorem twirledLayerSamplePMF_map_evalMatrix {n : ℕ} (hn : Even n)
    (q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ))
    (g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) :
    (twirledLayerSamplePMF n q₁ g₀).map (TwirledLayerSample.evalMatrix hn) =
      randomMatchingLayerDist hn (twirledGateDist q₁ g₀) := by
  rw [twirledLayerSamplePMF, randomMatchingLayerDist_def, PMF.map_bind]
  refine congrArg ((PMF.uniformFintype (Equiv.Perm (Fin n))).bind) (funext fun σ ↦ ?_)
  simp only [PMF.map_bind, PMF.pure_map, TwirledLayerSample.evalMatrix_eq_matchingLayerMatrix]
  let pairQ := q₁.bind fun a ↦ q₁.bind fun b ↦ PMF.pure (a, b)
  have hreindex := pmfFinPi_reindex_slotPairEquiv hn σ q₁
  have hlhs :
      ((pmfFinPi fun _ : Fin n ↦ q₁).bind fun pre ↦
        (pmfFinPi fun _ : Fin (n / 2) ↦ g₀).bind fun G ↦
          (pmfFinPi fun _ : Fin n ↦ q₁).bind fun post ↦
            PMF.pure (matchingLayerMatrix hn σ fun k ↦
              Matrix.piKronecker ![post (σ (slotPairEquiv hn (k, 0))),
                  post (σ (slotPairEquiv hn (k, 1)))] *
                G k *
                Matrix.piKronecker ![pre (σ (slotPairEquiv hn (k, 0))),
                  pre (σ (slotPairEquiv hn (k, 1)))])) =
        (((pmfFinPi fun _ : Fin n ↦ q₁).map fun post k ↦
            (post (σ (slotPairEquiv hn (k, 0))), post (σ (slotPairEquiv hn (k, 1))))).bind
          fun postP ↦
            ((pmfFinPi fun _ : Fin n ↦ q₁).map fun pre k ↦
              (pre (σ (slotPairEquiv hn (k, 0))), pre (σ (slotPairEquiv hn (k, 1))))).bind
            fun preP ↦
              (pmfFinPi fun _ : Fin (n / 2) ↦ g₀).bind fun G ↦
                PMF.pure (matchingLayerMatrix hn σ fun k ↦
                  Matrix.piKronecker ![(postP k).1, (postP k).2] *
                    G k *
                    Matrix.piKronecker ![(preP k).1, (preP k).2])) := by
    simp only [PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm (pmfFinPi fun _ : Fin n ↦ q₁) (pmfFinPi fun _ : Fin n ↦ q₁)]
    refine congrArg ((pmfFinPi fun _ : Fin n ↦ q₁).bind) (funext fun post ↦ ?_)
    rw [PMF.bind_comm (pmfFinPi fun _ : Fin (n / 2) ↦ g₀) (pmfFinPi fun _ : Fin n ↦ q₁)]
  rw [hlhs, hreindex]
  have hfactor :
      ((pmfFinPi fun _ : Fin (n / 2) ↦ pairQ).bind fun postP ↦
        (pmfFinPi fun _ : Fin (n / 2) ↦ pairQ).bind fun preP ↦
          (pmfFinPi fun _ : Fin (n / 2) ↦ g₀).bind fun G ↦
            PMF.pure (matchingLayerMatrix hn σ fun k ↦
              Matrix.piKronecker ![(postP k).1, (postP k).2] *
                G k *
                Matrix.piKronecker ![(preP k).1, (preP k).2])) =
        ((pmfFinPi fun _ : Fin (n / 2) ↦ pairQ).bind fun postP ↦
          (pmfFinPi fun _ : Fin (n / 2) ↦ pairQ).bind fun preP ↦
            (pmfFinPi fun _ : Fin (n / 2) ↦ g₀).bind fun G ↦
              PMF.pure (fun k : Fin (n / 2) ↦
                Matrix.piKronecker ![(postP k).1, (postP k).2] *
                  G k *
                  Matrix.piKronecker ![(preP k).1, (preP k).2])).map
          (matchingLayerMatrix hn σ) := by
    simp [PMF.map_bind, PMF.pure_map]
  rw [hfactor]
  refine congrArg (PMF.map (matchingLayerMatrix hn σ)) ?_
  have hzip := pmfFinPi_zip3_map
    (fun _ : Fin (n / 2) ↦ pairQ) (fun _ : Fin (n / 2) ↦ pairQ) (fun _ : Fin (n / 2) ↦ g₀)
    (fun _ postP preP G ↦
      Matrix.piKronecker ![postP.1, postP.2] * G * Matrix.piKronecker ![preP.1, preP.2])
  rw [hzip]
  congr 1; funext k
  simp [pairQ, twirledGateDist_def, PMF.bind_bind, PMF.pure_bind]

/-- Explicit gate-level realization of a depth-$T$ locally twirled random-matching circuit
(Figure 1, Figure 2, and Section 2.1, line 285): $T$ sequential `TwirledLayerSample n` layers. -/
abbrev TwirledCircuitSample (n T : ℕ) := Fin T → TwirledLayerSample n

/-- Unitary matrix $U_T = \Gamma^{(T)} \cdots \Gamma^{(1)}$ implemented by a depth-$T$
`TwirledCircuitSample`. -/
def TwirledCircuitSample.evalMatrix {n : ℕ} (hn : Even n) :
    {T : ℕ} → TwirledCircuitSample n T → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
  | 0, _ => 1
  | T + 1, C =>
      (C (Fin.last T)).evalMatrix hn *
        TwirledCircuitSample.evalMatrix hn (fun r : Fin T ↦ C r.castSucc)

/-- Total number of two-qubit core gates across all $T$ layers of a `TwirledCircuitSample`
($(n / 2) T$, Section 2.1, line 285). -/
def TwirledCircuitSample.twoQubitGateCount {n T : ℕ} (C : TwirledCircuitSample n T) : ℕ :=
  ∑ r : Fin T, (C r).twoQubitGateCount

/-- Total number of single-qubit twirl gates across all $T$ layers of a `TwirledCircuitSample`
($2 n T$: $2n$ per layer across $T$ layers, Figure 2 and Corollary 1.3). -/
def TwirledCircuitSample.singleQubitGateCount {n T : ℕ} (C : TwirledCircuitSample n T) : ℕ :=
  ∑ r : Fin T, (C r).singleQubitGateCount

/-- Exact two-qubit / CNOT gate count $(n / 2) T$ of any depth-$T$ `TwirledCircuitSample`
(`arxiv_ver.tex`, line 285). -/
@[simp] theorem TwirledCircuitSample.twoQubitGateCount_eq {n T : ℕ}
    (C : TwirledCircuitSample n T) :
    C.twoQubitGateCount = (n / 2) * T := by
  simp [twoQubitGateCount, Nat.mul_comm]

/-- Exact single-qubit Clifford twirl gate count $2 n T$ of any depth-$T$ `TwirledCircuitSample`
(`arxiv_ver.tex`, lines 160 & 285, Figure 2). -/
@[simp] theorem TwirledCircuitSample.singleQubitGateCount_eq {n T : ℕ}
    (C : TwirledCircuitSample n T) :
    C.singleQubitGateCount = 2 * n * T := by
  simp [singleQubitGateCount, Nat.mul_comm, Nat.mul_left_comm]

/-- Probability distribution on depth-$T$ `TwirledCircuitSample n T` drawing $T$ independent
layers from `twirledLayerSamplePMF n q₁ g₀`. -/
def twirledCircuitSamplePMF (n : ℕ)
    (q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ))
    (g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) :
    (T : ℕ) → PMF (TwirledCircuitSample n T)
  | 0 => PMF.pure Fin.elim0
  | T + 1 =>
      (twirledCircuitSamplePMF n q₁ g₀ T).bind fun init ↦
        (twirledLayerSamplePMF n q₁ g₀).bind fun lastL ↦
          PMF.pure (Fin.snoc init lastL)

/-- Every gate in a `TwirledCircuitSample` drawn from `twirledCircuitSamplePMF n q₁ g₀ T` lies in
the supports of `q₁` (single-qubit gates) and `g₀` (two-qubit core gates). -/
theorem mem_twirledCircuitSamplePMF_support_gates {n : ℕ}
    {q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ)}
    {g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)} :
    ∀ {T : ℕ} {C : TwirledCircuitSample n T},
      C ∈ (twirledCircuitSamplePMF n q₁ g₀ T).support →
      ∀ r : Fin T,
        (∀ i : Fin n, (C r).preLocal i ∈ q₁.support) ∧
        (∀ k : Fin (n / 2), (C r).pairGates k ∈ g₀.support) ∧
        (∀ i : Fin n, (C r).postLocal i ∈ q₁.support)
  | 0, _, _, r => Fin.elim0 r
  | T + 1, C, hC, r => by
    rw [twirledCircuitSamplePMF, PMF.mem_support_bind_iff] at hC
    rcases hC with ⟨init, hinit, hC⟩
    rw [PMF.mem_support_bind_iff] at hC
    rcases hC with ⟨lastL, hlast, hC⟩
    rw [PMF.mem_support_pure_iff] at hC
    subst hC
    refine Fin.lastCases ?_ (fun j ↦ ?_) r
    · simp only [Fin.snoc_last]
      rw [twirledLayerSamplePMF, PMF.mem_support_bind_iff] at hlast
      rcases hlast with ⟨σ, _, hlast⟩
      rw [PMF.mem_support_bind_iff] at hlast
      rcases hlast with ⟨pre, hpre, hlast⟩
      rw [PMF.mem_support_bind_iff] at hlast
      rcases hlast with ⟨G, hG, hlast⟩
      rw [PMF.mem_support_bind_iff] at hlast
      rcases hlast with ⟨post, hpost, hlast⟩
      rw [PMF.mem_support_pure_iff] at hlast
      subst hlast
      exact ⟨(pmfFinPi_mem_support_iff _ _).mp hpre,
        (pmfFinPi_mem_support_iff _ _).mp hG,
        (pmfFinPi_mem_support_iff _ _).mp hpost⟩
    · simpa only [Fin.snoc_castSucc] using mem_twirledCircuitSamplePMF_support_gates hinit j

/-- Pushing `twirledCircuitSamplePMF n q₁ g₀ T` forward along `TwirledCircuitSample.evalMatrix`
reproduces `randomMatchingCircuitDist hn (twirledGateDist q₁ g₀) T` identically. -/
theorem twirledCircuitSamplePMF_map_evalMatrix {n : ℕ} (hn : Even n)
    (q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ))
    (g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) :
    ∀ T : ℕ,
      (twirledCircuitSamplePMF n q₁ g₀ T).map (TwirledCircuitSample.evalMatrix hn) =
        randomMatchingCircuitDist hn (twirledGateDist q₁ g₀) T
  | 0 => by
    rw [twirledCircuitSamplePMF, randomMatchingCircuitDist_zero, PMF.pure_map]
    rfl
  | T + 1 => by
    rw [twirledCircuitSamplePMF, randomMatchingCircuitDist_succ,
      ← twirledCircuitSamplePMF_map_evalMatrix hn q₁ g₀ T,
      ← twirledLayerSamplePMF_map_evalMatrix hn q₁ g₀]
    simp only [PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def,
      TwirledCircuitSample.evalMatrix, Fin.snoc_last, Fin.snoc_castSucc]

end Papers.arxiv_2608_18536
