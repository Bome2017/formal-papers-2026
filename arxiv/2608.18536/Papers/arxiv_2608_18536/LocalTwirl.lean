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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2608_18536.ChainDefs
public import Papers.arxiv_2608_18536.SecondMoment

import Mathlib.Tactic.Positivity

/-!
# Local Single-Qubit Twirl Identity `(eq:one-qubit-twirl)` and Invariant Basis $E_x$

This module formalizes the single-qubit twirl identity (`\label{eq:one-qubit-twirl}`,
lines 413–418), the invariant subspace basis $\{E_x \mid x \in \{0, 1\}^n\}$, and its
Hilbert–Schmidt orthogonality and linear independence (lines 419–436) of Emile Anand, Elia
Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford Circuits
with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.pauliTensor1`,
  `Papers.arxiv_2608_18536.pauliPairTensor`,
  `Papers.arxiv_2608_18536.singleTwirlOp`,
  `Papers.arxiv_2608_18536.multiTwirlOp`,
  `Papers.arxiv_2608_18536.secondMomentBasis`: diagonal Pauli tensor states, local twirl
  operators $\phi^{(1)}$ and $\phi^{(n)}$, and basis elements $E_x$.
* `Papers.arxiv_2608_18536.singleTwirlOp_pauliTensor1`,
  `Papers.arxiv_2608_18536.multiTwirlOp_pauliPairTensor`,
  `Papers.arxiv_2608_18536.trace_secondMomentBasis_mul_secondMomentBasis`,
  `Papers.arxiv_2608_18536.linearIndependent_secondMomentBasis`: Equation
  `(eq:one-qubit-twirl)`, $\phi^{(n)}[\sigma_\nu \otimes \sigma_\nu] = E_{b(\nu)}$, orthogonality,
  and linear independence of $\{E_x\}$.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 2.2, Equation `(eq:one-qubit-twirl)` (lines 410–418): `singleTwirlOp`,
    `singleTwirlOp_pauliTensor1`.
  - Section 2.2 (lines 419–436): `secondMomentBasis`, `trace_pauliPairTensor_mul_secondMomentBasis`,
    `trace_secondMomentBasis_mul_secondMomentBasis`, `linearIndependent_secondMomentBasis`,
    `multiTwirlOp_pauliPairTensor`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Papers.arxiv_2608_18536

/-! ### 1. Diagonal Pauli Tensors and Projective Single-Qubit Conjugation -/

/-- Single-qubit diagonal Pauli tensor $\sigma_\alpha \otimes \sigma_\alpha$. -/
def pauliTensor1 (α : Fin 4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  singlePauli α ⊗ₖ singlePauli α

/-- Definitional expansion of `pauliTensor1`. -/
lemma pauliTensor1_def (α : Fin 4) :
    pauliTensor1 α = singlePauli α ⊗ₖ singlePauli α := rfl

/-- $n$-qubit diagonal Pauli tensor $\sigma_\nu \otimes \sigma_\nu$. -/
def pauliPairTensor {n : ℕ} (ν : Fin n → Fin 4) :
    Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  pauliString ν ⊗ₖ pauliString ν

/-- Definitional expansion of `pauliPairTensor`. -/
lemma pauliPairTensor_def {n : ℕ} (ν : Fin n → Fin 4) :
    pauliPairTensor ν = pauliString ν ⊗ₖ pauliString ν := rfl

/-- Hilbert–Schmidt orthogonality of $n$-qubit diagonal Pauli tensors:
$\mathrm{tr}[(\sigma_\mu \otimes \sigma_\mu)(\sigma_\nu \otimes \sigma_\nu)] =
4^n \mathbf{1}\{\mu = \nu\}$. -/
@[simp] lemma trace_pauliPairTensor_mul_pauliPairTensor {n : ℕ} (μ ν : Fin n → Fin 4) :
    (pauliPairTensor μ * pauliPairTensor ν).trace = if μ = ν then (4 : ℂ) ^ n else 0 := by
  rw [pauliPairTensor_def, pauliPairTensor_def, ← mul_kronecker_mul, trace_kronecker,
    trace_pauliString_mul_pauliString]
  by_cases h : μ = ν
  · subst h; simp only [↓reduceIte]
    calc
      (2 : ℂ) ^ n * (2 : ℂ) ^ n = ((2 : ℂ) * 2) ^ n := (mul_pow 2 2 n).symm
      _ = (4 : ℂ) ^ n := by norm_num
  · simp [h]

/-- Action of a Clifford matrix $U$ on `pauliPairTensor ν` cancels global signs cleanly:
$(U \otimes U)(\sigma_\nu \otimes \sigma_\nu)(U \otimes U)^\dagger =
\sigma_{\mathrm{cliffordConjIndex}(U, \nu)} \otimes \sigma_{\mathrm{cliffordConjIndex}(U, \nu)}$. -/
lemma conjPairMatrix_pauliPairTensor_of_isClifford {n : ℕ}
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hU : IsClifford U) (ν : Fin n → Fin 4) :
    conjPairMatrix U (pauliPairTensor ν) = pauliPairTensor (cliffordConjIndex U ν) := by
  rw [pauliPairTensor_def, conjPairMatrix_kronecker, hU.conj_pauliString ν,
    smul_kronecker, kronecker_smul, smul_smul]
  have hs : (if cliffordConjSign U ν then (-1 : ℂ) else 1) *
      (if cliffordConjSign U ν then (-1 : ℂ) else 1) = 1 := by
    cases cliffordConjSign U ν <;> simp
  rw [hs, one_smul, pauliPairTensor_def]

/-- Canonical unitary matrix representative of a projective single-qubit Clifford element. -/
def projCliffordRep (h : ProjectiveClifford1) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Quotient.out (h.1 : Quotient (projUnitarySetoid (Fin 2))) :
    Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)

lemma isCliffordSingle_projCliffordRep (h : ProjectiveClifford1) :
    IsCliffordSingle (projCliffordRep h) := by
  let u : Matrix.unitaryGroup (Fin 2) ℂ :=
    Quotient.out (h.1 : Quotient (projUnitarySetoid (Fin 2)))
  have hout : toProjUnitary u = h.1 :=
    Quotient.out_eq (h.1 : Quotient (projUnitarySetoid (Fin 2)))
  change IsCliffordSingle (u : Matrix (Fin 2) (Fin 2) ℂ)
  exact (isProjClifford1_toProjUnitary u).mp (hout ▸ h.2)

@[simp] lemma toProjMatrix_projCliffordRep (h : ProjectiveClifford1) :
    toProjMatrix (projCliffordRep h) = projectiveUnitaryToMatrix h.1 := by
  let u : Matrix.unitaryGroup (Fin 2) ℂ :=
    Quotient.out (h.1 : Quotient (projUnitarySetoid (Fin 2)))
  have hout : toProjUnitary u = h.1 :=
    Quotient.out_eq (h.1 : Quotient (projUnitarySetoid (Fin 2)))
  change projectiveUnitaryToMatrix (toProjUnitary u) = projectiveUnitaryToMatrix h.1
  rw [hout]

/-- Conjugation permutation of $\{0, 1, 2, 3\}$ induced by `h : ProjectiveClifford1`. -/
def singleCliffordConjIndex (h : ProjectiveClifford1) (α : Fin 4) : Fin 4 :=
  ((isCliffordSingle_projCliffordRep h).2 α).choose_spec.choose

private lemma singleCliffordConjIndex_spec (h : ProjectiveClifford1) (α : Fin 4) :
    ∃ s : Bool, projCliffordRep h * singlePauli α * (projCliffordRep h)ᴴ =
      (if s then (-1 : ℂ) else 1) • singlePauli (singleCliffordConjIndex h α) :=
  ⟨((isCliffordSingle_projCliffordRep h).2 α).choose,
    ((isCliffordSingle_projCliffordRep h).2 α).choose_spec.choose_spec⟩

private lemma singleCliffordConjIndex_eq_of_eq {h : ProjectiveClifford1}
    {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hproj : toProjMatrix U = projectiveUnitaryToMatrix h.1) {α β : Fin 4} {s : Bool}
    (heq : U * singlePauli α * Uᴴ = (if s then (-1 : ℂ) else 1) • singlePauli β) :
    singleCliffordConjIndex h α = β := by
  have hrep : AreProjectivelyEq U (projCliffordRep h) :=
    toProjMatrix_eq_iff.mp (hproj.trans (toProjMatrix_projCliffordRep h).symm)
  rcases hrep with ⟨z, hz, rfl⟩
  have hzz : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  have heq' : projCliffordRep h * singlePauli α * (projCliffordRep h)ᴴ =
      (if s then (-1 : ℂ) else 1) • singlePauli β := by
    rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, hzz,
      one_smul] at heq
    exact heq
  obtain ⟨s₀, hs₀⟩ := singleCliffordConjIndex_spec h α
  have htr := congrArg (fun M ↦ (M * singlePauli β).trace) (hs₀.symm.trans heq')
  simp only [smul_mul_assoc, trace_smul, trace_singlePauli_mul_singlePauli, ↓reduceIte,
    smul_eq_mul] at htr
  by_contra hne
  simp only [hne, ↓reduceIte, mul_zero] at htr
  rcases mul_eq_zero.mp htr.symm with hs | h2
  · cases s <;> norm_num at hs
  · norm_num at h2

private lemma singleCliffordConjIndex_zero (h : ProjectiveClifford1) :
    singleCliffordConjIndex h 0 = 0 := by
  have hunit : projCliffordRep h * (projCliffordRep h)ᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using
      (isCliffordSingle_projCliffordRep h).1
  exact singleCliffordConjIndex_eq_of_eq (toProjMatrix_projCliffordRep h) (s := false)
    (by simp [hunit])

private lemma singleCliffordConjIndex_one (α : Fin 4) :
    singleCliffordConjIndex 1 α = α :=
  singleCliffordConjIndex_eq_of_eq (h := 1) (U := 1) rfl (s := false) (by simp)

private lemma singleCliffordConjIndex_mul (h₁ h₂ : ProjectiveClifford1) (α : Fin 4) :
    singleCliffordConjIndex (h₁ * h₂) α =
      singleCliffordConjIndex h₁ (singleCliffordConjIndex h₂ α) := by
  obtain ⟨s₂, hs₂⟩ := singleCliffordConjIndex_spec h₂ α
  obtain ⟨s₁, hs₁⟩ := singleCliffordConjIndex_spec h₁ (singleCliffordConjIndex h₂ α)
  have hproj : toProjMatrix (projCliffordRep h₁ * projCliffordRep h₂) =
      projectiveUnitaryToMatrix (h₁ * h₂).1 := by
    rw [toProjMatrix_mul, toProjMatrix_projCliffordRep, toProjMatrix_projCliffordRep,
      Subgroup.coe_mul]
    refine Quotient.inductionOn₂ (h₁.1 : Quotient (projUnitarySetoid (Fin 2)))
      (h₂.1 : Quotient (projUnitarySetoid (Fin 2))) fun U₁ U₂ ↦ ?_
    change projectiveUnitaryToMatrix (toProjUnitary U₁) *
        projectiveUnitaryToMatrix (toProjUnitary U₂) =
      projectiveUnitaryToMatrix (toProjUnitary (U₁ * U₂))
    rw [projectiveUnitaryToMatrix_toProjUnitary, projectiveUnitaryToMatrix_toProjUnitary,
      projectiveUnitaryToMatrix_toProjUnitary, Submonoid.coe_mul, toProjMatrix_mul]
  refine singleCliffordConjIndex_eq_of_eq hproj (s := xor s₂ s₁) ?_
  calc
    (projCliffordRep h₁ * projCliffordRep h₂) * singlePauli α *
        (projCliffordRep h₁ * projCliffordRep h₂)ᴴ
      = projCliffordRep h₁ * (projCliffordRep h₂ * singlePauli α * (projCliffordRep h₂)ᴴ) *
          (projCliffordRep h₁)ᴴ := by simp [Matrix.mul_assoc]
    _ = (if s₂ then (-1 : ℂ) else 1) •
          (projCliffordRep h₁ * singlePauli (singleCliffordConjIndex h₂ α) *
            (projCliffordRep h₁)ᴴ) := by
        rw [hs₂, Matrix.mul_smul, Matrix.smul_mul]
    _ = (if xor s₂ s₁ then (-1 : ℂ) else 1) •
          singlePauli (singleCliffordConjIndex h₁ (singleCliffordConjIndex h₂ α)) := by
        rw [hs₁, smul_smul]; congr 1; cases s₂ <;> cases s₁ <;> simp

private lemma singleCliffordConjIndex_eq_zero_iff (h : ProjectiveClifford1) (α : Fin 4) :
    singleCliffordConjIndex h α = 0 ↔ α = 0 := by
  constructor
  · intro hz
    have := congrArg (singleCliffordConjIndex h⁻¹) hz
    rw [← singleCliffordConjIndex_mul, inv_mul_cancel, singleCliffordConjIndex_one,
      singleCliffordConjIndex_zero] at this
    exact this
  · intro hz; subst hz; exact singleCliffordConjIndex_zero h

private lemma projConjPairMatrix_pauliTensor1 (h : ProjectiveClifford1) (α : Fin 4) :
    projConjPairMatrix (projectiveUnitaryToMatrix h.1) (pauliTensor1 α) =
      pauliTensor1 (singleCliffordConjIndex h α) := by
  rw [← toProjMatrix_projCliffordRep h, projConjPairMatrix_toProjMatrix,
    pauliTensor1_def, conjPairMatrix_kronecker]
  obtain ⟨s, hs⟩ := singleCliffordConjIndex_spec h α
  rw [hs, smul_kronecker, kronecker_smul, smul_smul]
  have hs1 : (if s then (-1 : ℂ) else 1) * (if s then (-1 : ℂ) else 1) = 1 := by
    cases s <;> simp
  rw [hs1, one_smul, pauliTensor1_def]

/-! ### 2. Equation `(eq:one-qubit-twirl)` and the Basis $E_x$ -/

/-- Single-qubit local twirl operator $\phi^{(1)}$ averaging over a subgroup
$H \le \mathcal{C}_1 / U(1)$. -/
def singleTwirlOp (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((Fintype.card ↥H : ℂ))⁻¹ •
    ∑ h : ↥H, projConjPairMatrix (projectiveUnitaryToMatrix h.1.1) M

/-- **Equation `(eq:one-qubit-twirl)` (lines 413–418)**: for any subgroup
$H \le \mathcal{C}_1 / U(1)$ acting transitively on $\{X, Y, Z\}$ up to sign,
$\phi^{(1)}[\sigma_0 \otimes \sigma_0] = \sigma_0 \otimes \sigma_0$ and
$\phi^{(1)}[\sigma_\alpha \otimes \sigma_\alpha] = \frac{1}{3} \sum_{\beta \in \{1,2,3\}}
\sigma_\beta \otimes \sigma_\beta$ for $\alpha \ne 0$. -/
theorem singleTwirlOp_pauliTensor1 (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (hH : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 →
      ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsCliffordSingle U),
        mkProjClifford1 hU ∈ H ∧
        ∃ s : Bool, U * singlePauli a * Uᴴ = (if s then (-1 : ℂ) else 1) • singlePauli b)
    (α : Fin 4) :
    singleTwirlOp H (pauliTensor1 α) =
      if α = 0 then pauliTensor1 0
      else ((3 : ℂ)⁻¹) • ∑ β ∈ ({1, 2, 3} : Finset (Fin 4)), pauliTensor1 β := by
  have hcard_pos : 0 < Fintype.card ↥H :=
    Fintype.card_pos_iff.mpr ⟨⟨1, H.one_mem⟩⟩
  have hcard_ne : (Fintype.card ↥H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  rw [singleTwirlOp]
  simp_rw [projConjPairMatrix_pauliTensor1]
  by_cases hα : α = 0
  · subst hα
    simp_rw [singleCliffordConjIndex_zero]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]
    simp
  · rw [ite_eq_right hα]
    let f : ↥H → Fin 4 := fun h ↦ singleCliffordConjIndex h.1 α
    have hmem_123 : ∀ a : Fin 4, a ≠ 0 → a ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
    have hf_mem : ∀ h ∈ (Finset.univ : Finset ↥H), f h ∈ ({1, 2, 3} : Finset (Fin 4)) :=
      fun h _ ↦ hmem_123 (f h) ((singleCliffordConjIndex_eq_zero_iff h.1 α).not.mpr hα)
    have hfib : (∑ h : ↥H, pauliTensor1 (f h)) =
        ∑ β ∈ ({1, 2, 3} : Finset (Fin 4)),
          ((Finset.univ.filter (fun h : ↥H ↦ f h = β)).card : ℂ) • pauliTensor1 β := by
      rw [← Finset.sum_fiberwise_of_maps_to hf_mem]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_congr rfl fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2]]
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    have heq_card (β γ : Fin 4) (hβ : β ∈ ({1, 2, 3} : Finset (Fin 4)))
        (hγ : γ ∈ ({1, 2, 3} : Finset (Fin 4))) :
        (Finset.univ.filter (fun h : ↥H ↦ f h = β)).card =
          (Finset.univ.filter (fun h : ↥H ↦ f h = γ)).card := by
      have hβ0 : β ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
        rcases hβ with rfl | rfl | rfl <;> decide
      have hγ0 : γ ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
        rcases hγ with rfl | rfl | rfl <;> decide
      obtain ⟨U, hU, hmem, s, hs⟩ := hH β γ hβ0 hγ0
      let g : ↥H := ⟨mkProjClifford1 hU, hmem⟩
      have hg_act : singleCliffordConjIndex g.1 β = γ :=
        singleCliffordConjIndex_eq_of_eq (h := g.1) (U := U) rfl hs
      refine Finset.card_bij (fun h _ ↦ g * h) ?_ ?_ ?_
      · intro h hh
        rw [Finset.mem_filter] at hh ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        change singleCliffordConjIndex (g.1 * h.1) α = γ
        rw [singleCliffordConjIndex_mul, show singleCliffordConjIndex h.1 α = β from hh.2, hg_act]
      · intro h₁ _ h₂ _ hmul; exact mul_left_cancel hmul
      · intro h hh
        rw [Finset.mem_filter] at hh
        refine ⟨g⁻¹ * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        change singleCliffordConjIndex ((g.1)⁻¹ * h.1) α = β
        rw [singleCliffordConjIndex_mul, show singleCliffordConjIndex h.1 α = γ from hh.2,
          ← hg_act, ← singleCliffordConjIndex_mul, inv_mul_cancel, singleCliffordConjIndex_one]
    let c : ℕ := (Finset.univ.filter (fun h : ↥H ↦ f h = 1)).card
    have hc_eq : ∀ β ∈ ({1, 2, 3} : Finset (Fin 4)),
        (Finset.univ.filter (fun h : ↥H ↦ f h = β)).card = c := fun β hβ ↦
      heq_card β 1 hβ (by simp)
    have hsum_card : 3 * c = Fintype.card ↥H := by
      have hpart := Finset.card_eq_sum_card_fiberwise hf_mem
      have hcongr : ∑ β ∈ ({1, 2, 3} : Finset (Fin 4)),
            (Finset.univ.filter (fun h : ↥H ↦ f h = β)).card =
          ∑ _β ∈ ({1, 2, 3} : Finset (Fin 4)), c :=
        Finset.sum_congr rfl fun β hβ ↦ hc_eq β hβ
      rw [← hpart, Finset.card_univ] at hcongr
      have hsum3 : (∑ _β ∈ ({1, 2, 3} : Finset (Fin 4)), c) = 3 * c := by simp
      linarith
    have hc_cpx : (c : ℂ) = (Fintype.card ↥H : ℂ) * (3 : ℂ)⁻¹ := by
      have hcast : (3 : ℂ) * (c : ℂ) = (Fintype.card ↥H : ℂ) := by exact_mod_cast hsum_card
      calc
        (c : ℂ) = ((3 : ℂ) * (c : ℂ)) * (3 : ℂ)⁻¹ := by
          rw [mul_assoc, mul_comm (c : ℂ), ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
        _ = (Fintype.card ↥H : ℂ) * (3 : ℂ)⁻¹ := by rw [hcast]
    rw [hfib]
    have hsum_rewrite :
        (∑ β ∈ ({1, 2, 3} : Finset (Fin 4)),
            ((Finset.univ.filter (fun h : ↥H ↦ f h = β)).card : ℂ) • pauliTensor1 β) =
          (c : ℂ) • ∑ β ∈ ({1, 2, 3} : Finset (Fin 4)), pauliTensor1 β := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [hc_eq β hβ]
    rw [hsum_rewrite, hc_cpx, smul_smul, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]

/-- Parallel $n$-qubit local twirl $\phi^{(n)} = \prod_{i=1}^n \phi^{(1)}_i$ averaging over
$n$ independent elements of $H \le \mathcal{C}_1 / U(1)$. -/
def multiTwirlOp {n : ℕ} (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (M : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ) :
    Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  ((Fintype.card (Fin n → ↥H) : ℂ))⁻¹ •
    ∑ f : Fin n → ↥H,
      conjPairMatrix (Matrix.piKronecker fun i ↦ projCliffordRep (f i).1) M

/-- Definitional expansion of `multiTwirlOp`. -/
lemma multiTwirlOp_def {n : ℕ} (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (M : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ) :
    multiTwirlOp H M =
      ((Fintype.card (Fin n → ↥H) : ℂ))⁻¹ •
        ∑ f : Fin n → ↥H,
          conjPairMatrix (Matrix.piKronecker fun i ↦ projCliffordRep (f i).1) M := rfl

/-- `multiTwirlOp` preserves zero. -/
@[simp] lemma multiTwirlOp_zero {n : ℕ} (H : Subgroup ProjectiveClifford1) [Fintype ↥H] :
    multiTwirlOp H (0 : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ) = 0 := by
  simp [multiTwirlOp_def]

/-- Additivity of `multiTwirlOp`. -/
lemma multiTwirlOp_add {n : ℕ} (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (M₁ M₂ : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ) :
    multiTwirlOp H (M₁ + M₂) = multiTwirlOp H M₁ + multiTwirlOp H M₂ := by
  simp [multiTwirlOp_def, conjPairMatrix_add, Finset.sum_add_distrib, smul_add]

/-- $\mathbb{C}$-homogeneity of `multiTwirlOp`. -/
lemma multiTwirlOp_smul {n : ℕ} (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (c : ℂ) (M : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ) :
    multiTwirlOp H (c • M) = c • multiTwirlOp H M := by
  rw [multiTwirlOp_def, multiTwirlOp_def]
  simp_rw [conjPairMatrix_smul, ← Finset.smul_sum, smul_comm _ c]

/-- `multiTwirlOp` commutes with finite sums. -/
lemma multiTwirlOp_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (f : ι → Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ) :
    multiTwirlOp H (∑ k ∈ s, f k) = ∑ k ∈ s, multiTwirlOp H (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, multiTwirlOp_add, ih]

/-- Basis matrix $E_x = 3^{-w(x)} \sum_{\upsilon : b(\upsilon) = x}
\sigma_\upsilon \otimes \sigma_\upsilon$ for $x \in \{0, 1\}^n$ (`arxiv_ver.tex`, line 420). -/
def secondMomentBasis {n : ℕ} (x : Fin n → Bool) :
    Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  ((3 : ℂ) ^ bitStringWeight x)⁻¹ •
    ∑ ν ∈ Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x),
      pauliPairTensor ν

/-- Definitional expansion of `secondMomentBasis`. -/
lemma secondMomentBasis_def {n : ℕ} (x : Fin n → Bool) :
    secondMomentBasis x =
      ((3 : ℂ) ^ bitStringWeight x)⁻¹ •
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x),
          pauliPairTensor ν := rfl

/-- Number of $n$-qubit Pauli strings sharing a fixed binary support $x$:
$|\{\nu \in \{0,1,2,3\}^n \mid b(\nu) = x\}| = 3^{w(x)}$. -/
lemma card_filter_pauliBinarySupport_eq {n : ℕ} (x : Fin n → Bool) :
    (Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x)).card =
      3 ^ bitStringWeight x := by
  have h4 : ∀ (a : Fin 4) (b : Bool),
      (decide (a ≠ 0) = b) ↔ a ∈ (if b then ({1, 2, 3} : Finset (Fin 4)) else {0}) := by decide
  have hpi :
      (Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x)) =
        Fintype.piFinset (fun i ↦ if x i then ({1, 2, 3} : Finset (Fin 4)) else {0}) := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
      pauliBinarySupport_apply, Fintype.mem_piFinset]
    exact forall_congr' fun i ↦ h4 (ν i) (x i)
  rw [hpi, Fintype.card_piFinset]
  have hprod :
      (∏ i : Fin n, (if x i then ({1, 2, 3} : Finset (Fin 4)) else {0}).card) =
        ∏ i : Fin n, 3 ^ (if x i then 1 else 0) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases x i <;> simp
  rw [hprod, Finset.prod_pow_eq_pow_sum, ← bitStringWeight_eq_sum_ite]

/-- Trace pairing `4^{-n} tr[(σ_ν ⊗ σ_ν) E_x]` (`arxiv_ver.tex`, lines 422–425). -/
lemma trace_pauliPairTensor_mul_secondMomentBasis {n : ℕ} (ν : Fin n → Fin 4)
    (x : Fin n → Bool) :
    ((4 : ℂ) ^ n)⁻¹ * (pauliPairTensor ν * secondMomentBasis x).trace =
      if pauliBinarySupport ν = x then ((3 : ℂ) ^ bitStringWeight x)⁻¹ else 0 := by
  rw [secondMomentBasis_def, Matrix.mul_smul, trace_smul, Finset.mul_sum, Matrix.trace_sum,
    smul_eq_mul]
  simp_rw [trace_pauliPairTensor_mul_pauliPairTensor]
  by_cases h : pauliBinarySupport ν = x
  · rw [ite_eq_left h]
    have hmem : ν ∈ Finset.univ.filter (fun μ : Fin n → Fin 4 ↦ pauliBinarySupport μ = x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [Finset.sum_eq_single ν]
    · simp only [↓reduceIte]
      rw [mul_left_comm ((4 : ℂ) ^ n)⁻¹, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), mul_one]
    · intro μ _ hμ; simp [Ne.symm hμ]
    · intro hnot; exact (hnot hmem).elim
  · rw [ite_eq_right h]
    have hsum0 :
        (∑ μ ∈ Finset.univ.filter (fun μ : Fin n → Fin 4 ↦ pauliBinarySupport μ = x),
          if ν = μ then (4 : ℂ) ^ n else 0) = 0 := by
      refine Finset.sum_eq_zero fun μ hμ ↦ ?_
      have hneq : ν ≠ μ := fun heq ↦ h (heq ▸ (Finset.mem_filter.mp hμ).2)
      simp [hneq]
    rw [hsum0, mul_zero, mul_zero]

/-- Hilbert–Schmidt orthogonality of `{E_x}`:
`4^{-n} tr[E_x E_y] = 3^{-w(x)} 1{x = y}` (`arxiv_ver.tex`, lines 426–429). -/
@[simp] lemma trace_secondMomentBasis_mul_secondMomentBasis {n : ℕ} (x y : Fin n → Bool) :
    ((4 : ℂ) ^ n)⁻¹ * (secondMomentBasis x * secondMomentBasis y).trace =
      if x = y then ((3 : ℂ) ^ bitStringWeight x)⁻¹ else 0 := by
  conv_lhs => rw [secondMomentBasis_def x]
  rw [Matrix.smul_mul, trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul,
    mul_left_comm, Finset.mul_sum]
  simp_rw [trace_pauliPairTensor_mul_secondMomentBasis]
  by_cases hxy : x = y
  · subst hxy; rw [ite_eq_left rfl]
    have hsum :
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x),
            if pauliBinarySupport ν = x then ((3 : ℂ) ^ bitStringWeight x)⁻¹ else 0) =
          (3 : ℂ) ^ bitStringWeight x * ((3 : ℂ) ^ bitStringWeight x)⁻¹ := by
      rw [Finset.sum_congr rfl fun ν hν ↦ ite_eq_left (Finset.mem_filter.mp hν).2]
      rw [Finset.sum_const, nsmul_eq_mul, card_filter_pauliBinarySupport_eq]
      push_cast; rfl
    rw [hsum, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]
  · rw [ite_eq_right hxy]
    have hsum0 :
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x),
            if pauliBinarySupport ν = y then ((3 : ℂ) ^ bitStringWeight y)⁻¹ else 0) = 0 := by
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      have hne : pauliBinarySupport ν ≠ y :=
        fun heq ↦ hxy ((Finset.mem_filter.mp hν).2.symm.trans heq)
      simp [hne]
    rw [hsum0, mul_zero]

/-- Linear independence of the basis `{E_x | x ∈ {0, 1}^n}` (`arxiv_ver.tex`, line 431). -/
theorem linearIndependent_secondMomentBasis (n : ℕ) :
    LinearIndependent ℂ (secondMomentBasis (n := n)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc x ↦ ?_
  have htr := congrArg (fun M ↦ ((4 : ℂ) ^ n)⁻¹ * (M * secondMomentBasis x).trace) hc
  simp only [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum, Matrix.smul_mul, trace_smul,
    smul_eq_mul, Matrix.zero_mul, trace_zero, mul_zero] at htr
  have hterm (y : Fin n → Bool) :
      ((4 : ℂ) ^ n)⁻¹ * (c y * (secondMomentBasis y * secondMomentBasis x).trace) =
        c y * (if y = x then ((3 : ℂ) ^ bitStringWeight y)⁻¹ else 0) := by
    rw [mul_left_comm, trace_secondMomentBasis_mul_secondMomentBasis]
  simp_rw [hterm] at htr
  rw [Finset.sum_eq_single x] at htr
  · simp only [↓reduceIte] at htr
    exact (mul_eq_zero.mp htr).resolve_right (inv_ne_zero (pow_ne_zero _ (by norm_num)))
  · intro y _ hy; simp [hy]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- **Equation `(eq:one-qubit-twirl)` iterated across $n$ qubits (line 434)**:
$\phi^{(n)}[\sigma_\nu \otimes \sigma_\nu] = E_{b(\nu)}$. -/
theorem multiTwirlOp_pauliPairTensor {n : ℕ} (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (hH : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 →
      ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsCliffordSingle U),
        mkProjClifford1 hU ∈ H ∧
        ∃ s : Bool, U * singlePauli a * Uᴴ = (if s then (-1 : ℂ) else 1) • singlePauli b)
    (ν : Fin n → Fin 4) :
    multiTwirlOp H (pauliPairTensor ν) = secondMomentBasis (pauliBinarySupport ν) := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  have hconj (f : Fin n → ↥H) :
      conjPairMatrix (Matrix.piKronecker fun i ↦ projCliffordRep (f i).1) (pauliPairTensor ν)
          (x₁, x₂) (y₁, y₂) =
        ∏ i : Fin n,
          conjPairMatrix (projCliffordRep (f i).1) (pauliTensor1 (ν i))
            (x₁ i, x₂ i) (y₁ i, y₂ i) := by
    rw [pauliPairTensor_def, conjPairMatrix_kronecker, pauliString_def,
      piKronecker_conjTranspose, piKronecker_mul, piKronecker_mul, kronecker_apply,
      Matrix.piKronecker_apply, Matrix.piKronecker_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pauliTensor1_def, conjPairMatrix_kronecker, kronecker_apply]
  have hprod_single :
      multiTwirlOp H (pauliPairTensor ν) (x₁, x₂) (y₁, y₂) =
        ∏ i : Fin n, singleTwirlOp H (pauliTensor1 (ν i)) (x₁ i, x₂ i) (y₁ i, y₂ i) := by
    rw [multiTwirlOp, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    simp_rw [hconj]
    rw [← Fintype.prod_sum fun i (h : ↥H) ↦
      conjPairMatrix (projCliffordRep h.1) (pauliTensor1 (ν i)) (x₁ i, x₂ i) (y₁ i, y₂ i)]
    have hcard : (Fintype.card (Fin n → ↥H) : ℂ)⁻¹ =
        ∏ _i : Fin n, (Fintype.card ↥H : ℂ)⁻¹ := by
      simp [Finset.prod_const]
    rw [hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [singleTwirlOp, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← toProjMatrix_projCliffordRep h.1, projConjPairMatrix_toProjMatrix]
  let w : Fin n → Fin 4 → ℂ := fun i a ↦
    if ν i = 0 then (if a = 0 then 1 else 0) else (if a = 0 then 0 else (3 : ℂ)⁻¹)
  have hsingle_exp (i : Fin n) :
      singleTwirlOp H (pauliTensor1 (ν i)) (x₁ i, x₂ i) (y₁ i, y₂ i) =
        ∑ a : Fin 4, w i a * pauliTensor1 a (x₁ i, x₂ i) (y₁ i, y₂ i) := by
    rw [singleTwirlOp_pauliTensor1 H hH (ν i)]
    by_cases hi : ν i = 0
    · simp [w, hi]
    · simp [w, hi, Fin.sum_univ_four, Matrix.smul_apply]
      ring
  have hprod_w (μ : Fin n → Fin 4) :
      (∏ i : Fin n, w i (μ i)) =
        if pauliBinarySupport μ = pauliBinarySupport ν then
          ((3 : ℂ) ^ bitStringWeight (pauliBinarySupport ν))⁻¹
        else 0 := by
    by_cases hμ : pauliBinarySupport μ = pauliBinarySupport ν
    · rw [ite_eq_left hμ]
      have hi_eq (i : Fin n) : decide (μ i ≠ 0) = decide (ν i ≠ 0) :=
        congrFun hμ i
      have hterm (i : Fin n) :
          w i (μ i) = (3 : ℂ)⁻¹ ^ (if pauliBinarySupport ν i then 1 else 0) := by
        dsimp [w]
        by_cases hνi : ν i = 0
        · have hμi : μ i = 0 := by
            have := hi_eq i; simp only [hνi, ne_eq, not_true_eq_false, decide_false,
              decide_eq_false_iff_not, not_not] at this
            exact this
          simp [hνi, hμi]
        · have hμi : μ i ≠ 0 := by
            have := hi_eq i; simp only [hνi, ne_eq, not_false_eq_true, decide_true,
              decide_eq_true_eq] at this
            exact this
          simp [hνi, hμi]
      simp_rw [hterm]
      rw [Finset.prod_pow_eq_pow_sum, ← bitStringWeight_eq_sum_ite, inv_pow]
    · rw [ite_eq_right hμ]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hμ
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      dsimp [w]
      rw [pauliBinarySupport_apply, pauliBinarySupport_apply] at hi
      by_cases hνi : ν i = 0
      · have hμi : μ i ≠ 0 := fun h0 ↦ hi (by simp [h0, hνi])
        simp [hνi, hμi]
      · have hμi : μ i = 0 := by
          by_contra h0
          exact hi (by simp [h0, hνi])
        simp [hνi, hμi]
  rw [hprod_single]
  simp_rw [hsingle_exp, Fintype.prod_sum]
  have hterm_pt (μ : Fin n → Fin 4) :
      (∏ i : Fin n, w i (μ i) * pauliTensor1 (μ i) (x₁ i, x₂ i) (y₁ i, y₂ i)) =
        (∏ i : Fin n, w i (μ i)) * pauliPairTensor μ (x₁, x₂) (y₁, y₂) := by
    rw [Finset.prod_mul_distrib]; congr 1
    rw [pauliPairTensor_def, kronecker_apply, pauliString_apply, pauliString_apply,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pauliTensor1_def, kronecker_apply]
  simp_rw [hterm_pt, hprod_w, ite_mul, zero_mul]
  rw [← Finset.sum_filter, secondMomentBasis_def, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Finset.mul_sum]

end Papers.arxiv_2608_18536
