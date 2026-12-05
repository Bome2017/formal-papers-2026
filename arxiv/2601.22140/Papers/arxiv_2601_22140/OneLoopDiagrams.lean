module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.FeynmanRulesCore
public import Papers.arxiv_2601_22140.FeynmanRules4A
public import Papers.arxiv_2601_22140.FeynmanRules4B
public import Papers.arxiv_2601_22140.FrequencyIntegrability
public import Papers.arxiv_2601_22140.GGLRegularisation

/-!
# One-Loop Schwinger–Keldysh Diagram Definitions and Exact Contractions

Formalizes Section 4.2 diagram integrands, Bose permutation invariance of
`vertex3`/`vertex4`, and exact algebraic contractions for `corr3x3-{rarr,raar,rara}` and
`corr4-{rr,ra}` in `arXiv:2601.22140v1`.

## Main declarations

* `vertex3_comp_perm`, `vertex4_comp_perm`: full Bose permutation invariance of `vertex3` and
  `vertex4`.
* `leftRetTail_eq`, `rightRetTailRarr_eq`, `rightRetTailRaar_eq`: exact external-tail contractions.
* `corr3x3RarrIntegrand_eq_eq1562`, `corr3x3Rarr_split_eq`, `corr3x3RaarIntegrand_eq_eq1602`,
  `oneLoop_total_eq_freqIntegrandD`, `corr4RRIntegrand_eq_eq1652`: exact contractions matching
  `eq (1562–1607)`, `eq (1652–1655)`, and `eq (1687–1689)`.
* `corr4RRGGLIntegrand_eq`, `corr3x3RaraGGLIntegrand_eq`,
  `corr3x3RaraNonunitaryGGLIntegrand_eq`, `corr4RaGGLIntegrand_eq`,
  `corr4RaNonunitaryGGLIntegrand_eq`: exact GGL-regularised loop contractions
  (`main.tex:1611–1676`).

## Source correspondence

* `main.tex` (`\label{sec:one-loop}`, lines 1546–1694).
-/

namespace Papers.arxiv_2601_22140

open Complex
open scoped BigOperators Nat

@[expose] public section

/-- Left external density insertion tail $V_{E_a r}(\omega) G_{ra}(p) = -i / \Delta(p)$. -/
noncomputable def leftExtTail {d : ℕ} (χ₀ D : ℂ) (p : FourMomentum d) : ℂ :=
  sourceVEar χ₀ (p.1 : ℂ) * propRA χ₀ D p

/-- Right external density insertion tail $G_{ra}(p) V_{a E_r}(-\omega) = -1 / \Delta(p)$. -/
noncomputable def rightExtTail {d : ℕ} (χ₀ D : ℂ) (p : FourMomentum d) : ℂ :=
  propRA χ₀ D p * sourceVaEr χ₀ (-(p.1 : ℂ))

/-- Retarded half of the partial-fraction split symmetric propagator (`eq (1152–1154)`):
$G_{rr}^+(p) = \mathfrak{D}(\omega) / (\chi_0 \omega^2 \beta \Delta(p))$. -/
noncomputable def propRRPlus {d : ℕ} (χ₀ β hb D : ℂ) (p : FourMomentum d) : ℂ :=
  freqD hb (p.1 : ℂ) / (χ₀ * (p.1 : ℂ) ^ 2 * β * diffusiveDenom D p)

/-- Combined left cubic vertex + background contact tail for `corr3x3-{rarr,raar}`. -/
noncomputable def leftRetTail {d : ℕ} (χ₀ χ₁ σ₁ β ħ D : ℂ) (p p₁ p₂ : FourMomentum d) : ℂ :=
  leftExtTail χ₀ D p * vertex3 χ₁ σ₁ β ħ ![.a, .r, .r] ![-p, p₁, p₂] +
    vertex3 χ₁ σ₁ β ħ ![.Ea, .r, .r] ![-p, p₁, p₂]

/-- Combined right cubic vertex + background contact tail for `corr3x3-{rarr,rara}`. -/
noncomputable def rightRetTailRarr {d : ℕ} (χ₀ χ₁ σ₁ β ħ D : ℂ)
    (p p₁ p₂ : FourMomentum d) : ℂ :=
  2 * vertex3 χ₁ σ₁ β ħ ![.a, .r, .r] ![-p₁, -p₂, p] * rightExtTail χ₀ D p +
    vertex3 χ₁ σ₁ β ħ ![.a, .r, .Er] ![-p₁, -p₂, p]

/-- Combined right cubic vertex + background contact tail for `corr3x3-raar`. -/
noncomputable def rightRetTailRaar {d : ℕ} (χ₀ χ₁ σ₁ β ħ D : ℂ)
    (p p₁ p₂ : FourMomentum d) : ℂ :=
  vertex3 χ₁ σ₁ β ħ ![.a, .a, .r] ![-p₁, -p₂, p] * rightExtTail χ₀ D p +
    vertex3 χ₁ σ₁ β ħ ![.a, .a, .Er] ![-p₁, -p₂, p]

/-- Half-integrand (before $p_1 \leftrightarrow p_2$ symmetrisation) of the four `corr3x3-rarr`
diagrams (`main.tex:1548–1571`). -/
noncomputable def corr3x3RarrHalfIntegrand {d : ℕ} (χ₀ σ₀ χ₁ σ₁ β ħ D : ℂ)
    (p p₁ p₂ : FourMomentum d) : ℂ :=
  leftRetTail χ₀ χ₁ σ₁ β ħ D p p₁ p₂ * propRA χ₀ D p₁ *
    propRR χ₀ σ₀ β (ħ * β) D p₂ * rightRetTailRarr χ₀ χ₁ σ₁ β ħ D p p₁ p₂

/-- Sum of the four `corr3x3-rarr` diagrams (`main.tex:1548–1571`). -/
noncomputable def corr3x3RarrIntegrand {d : ℕ} (χ₀ σ₀ χ₁ σ₁ β ħ D : ℂ)
    (p p₁ p₂ : FourMomentum d) : ℂ :=
  corr3x3RarrHalfIntegrand χ₀ σ₀ χ₁ σ₁ β ħ D p p₁ p₂ +
    corr3x3RarrHalfIntegrand χ₀ σ₀ χ₁ σ₁ β ħ D p p₂ p₁

/-- Retarded-pole half-integrand from `corr3x3-rarr` after dropping the $1/\Delta(-p'')$ piece
(`main.tex:1574–1585`). -/
noncomputable def corr3x3RarrRetHalfIntegrand {d : ℕ} (χ₀ χ₁ σ₁ β ħ D : ℂ)
    (p p₁ p₂ : FourMomentum d) : ℂ :=
  leftRetTail χ₀ χ₁ σ₁ β ħ D p p₁ p₂ * propRA χ₀ D p₁ *
    propRRPlus χ₀ β (ħ * β) D p₂ * rightRetTailRarr χ₀ χ₁ σ₁ β ħ D p p₁ p₂

/-- Symmetrised surviving `corr3x3-rarr` integrand (`main.tex:1574–1585`). -/
noncomputable def corr3x3RarrRetIntegrand {d : ℕ} (χ₀ χ₁ σ₁ β ħ D : ℂ)
    (p p₁ p₂ : FourMomentum d) : ℂ :=
  corr3x3RarrRetHalfIntegrand χ₀ χ₁ σ₁ β ħ D p p₁ p₂ +
    corr3x3RarrRetHalfIntegrand χ₀ χ₁ σ₁ β ħ D p p₂ p₁

/-- Half-integrand (before $p_1 \leftrightarrow p_2$ symmetrisation) of the four `corr3x3-raar`
diagrams (`main.tex:1589–1607`). -/
noncomputable def corr3x3RaarHalfIntegrand {d : ℕ} (χ₀ χ₁ σ₁ β ħ D : ℂ)
    (p p₁ p₂ : FourMomentum d) : ℂ :=
  leftRetTail χ₀ χ₁ σ₁ β ħ D p p₁ p₂ * propRA χ₀ D p₁ *
    propRA χ₀ D p₂ * rightRetTailRaar χ₀ χ₁ σ₁ β ħ D p p₁ p₂

/-- Sum of the four `corr3x3-raar` diagrams (`main.tex:1589–1607`). -/
noncomputable def corr3x3RaarIntegrand {d : ℕ} (χ₀ χ₁ σ₁ β ħ D : ℂ)
    (p p₁ p₂ : FourMomentum d) : ℂ :=
  corr3x3RaarHalfIntegrand χ₀ χ₁ σ₁ β ħ D p p₁ p₂ +
    corr3x3RaarHalfIntegrand χ₀ χ₁ σ₁ β ħ D p p₂ p₁

/-- Integrand of the eight 4-point `corr4-rr` tadpole diagrams (`main.tex:1638–1655`). -/
noncomputable def corr4RRIntegrand {d : ℕ} (χ₀ σ₀ χ₂ σ₂ β ħ D : ℂ)
    (p p₁ : FourMomentum d) : ℂ :=
  (3 * leftExtTail χ₀ D p *
      vertex4 χ₂ σ₂ β ħ ![.a, .r, .r, .r] ![-p, -p₁, p₁, p] * rightExtTail χ₀ D p +
    3 * vertex4 χ₂ σ₂ β ħ ![.Ea, .r, .r, .r] ![-p, -p₁, p₁, p] * rightExtTail χ₀ D p +
    leftExtTail χ₀ D p * vertex4 χ₂ σ₂ β ħ ![.a, .r, .r, .Er] ![-p, -p₁, p₁, p] +
    vertex4 χ₂ σ₂ β ħ ![.Ea, .r, .r, .Er] ![-p, -p₁, p₁, p]) *
    propRR χ₀ σ₀ β (ħ * β) D p₁

/-- GGL-regularised `corr4-rr` tadpole integrand (`main.tex:1638–1657`). -/
noncomputable def corr4RRGGLIntegrand {d : ℕ} (χ₀ σ₀ χ₂ σ₂ β ħ D Λ : ℝ) (N : ℕ)
    (p p₁ : FourMomentum d) : ℂ :=
  (3 * leftExtTail (χ₀ : ℂ) (D : ℂ) p *
      vertex4 (χ₂ : ℂ) (σ₂ : ℂ) (β : ℂ) (ħ : ℂ) ![.a, .r, .r, .r] ![-p, -p₁, p₁, p] *
        rightExtTail (χ₀ : ℂ) (D : ℂ) p +
    3 * vertex4 (χ₂ : ℂ) (σ₂ : ℂ) (β : ℂ) (ħ : ℂ) ![.Ea, .r, .r, .r] ![-p, -p₁, p₁, p] *
        rightExtTail (χ₀ : ℂ) (D : ℂ) p +
    leftExtTail (χ₀ : ℂ) (D : ℂ) p *
      vertex4 (χ₂ : ℂ) (σ₂ : ℂ) (β : ℂ) (ħ : ℂ) ![.a, .r, .r, .Er] ![-p, -p₁, p₁, p] +
    vertex4 (χ₂ : ℂ) (σ₂ : ℂ) (β : ℂ) (ħ : ℂ) ![.Ea, .r, .r, .Er] ![-p, -p₁, p₁, p]) *
    propRRGGL χ₀ σ₀ D Λ β (ħ * β) N p₁

/-- GGL-regularised `corr3x3-rara` integrand (`main.tex:1611–1616`). -/
noncomputable def corr3x3RaraGGLIntegrand {d : ℕ} (χ₀ χ₁ σ₁ β ħ D Λ : ℂ) (N : ℕ)
    (p p₁ p₂ : FourMomentum d) : ℂ :=
  (2 * leftExtTail χ₀ D p * vertex3 χ₁ σ₁ β ħ ![.a, .r, .a] ![-p, p₁, p₂] +
      vertex3 χ₁ σ₁ β ħ ![.Ea, .r, .a] ![-p, p₁, p₂]) *
    propRAGGL χ₀ D Λ N p₁ * propRAGGL χ₀ D Λ N (-p₂) *
    rightRetTailRarr χ₀ χ₁ σ₁ β ħ D p p₁ p₂

/-- GGL-regularised `corr3x3-rara-nonunitary` integrand (`main.tex:1620–1625`). -/
noncomputable def corr3x3RaraNonunitaryGGLIntegrand {d : ℕ} (χ₀ σ₀ χ₁ σ₁ β ħ D Λ : ℂ)
    (N : ℕ) (p p₁ p₂ : FourMomentum d) : ℂ :=
  2 * sourceVEar χ₀ (p.1 : ℂ) * propRR χ₀ σ₀ β (ħ * β) D p *
    vertex3 χ₁ σ₁ β ħ ![.r, .r, .a] ![-p, p₁, p₂] *
    propRAGGL χ₀ D Λ N p₁ * propRAGGL χ₀ D Λ N (-p₂) *
    rightRetTailRarr χ₀ χ₁ σ₁ β ħ D p p₁ p₂

/-- GGL-regularised `corr4-ra` integrand (`main.tex:1661–1667`). -/
noncomputable def corr4RaGGLIntegrand {d : ℕ} (χ₀ χ₂ σ₂ β ħ D Λ : ℂ) (N : ℕ)
    (p p₁ : FourMomentum d) : ℂ :=
  leftExtTail χ₀ D p *
    (4 * vertex4 χ₂ σ₂ β ħ ![.a, .a, .r, .r] ![-p, -p₁, p₁, p] * rightExtTail χ₀ D p +
      2 * vertex4 χ₂ σ₂ β ħ ![.a, .a, .r, .Er] ![-p, -p₁, p₁, p]) *
    propRAGGL χ₀ D Λ N p₁

/-- GGL-regularised `corr4-ra-nonunitary` integrand (`main.tex:1670–1676`). -/
noncomputable def corr4RaNonunitaryGGLIntegrand {d : ℕ} (χ₀ σ₀ χ₂ σ₂ β ħ D Λ : ℂ)
    (N : ℕ) (p p₁ : FourMomentum d) : ℂ :=
  sourceVEar χ₀ (p.1 : ℂ) * propRR χ₀ σ₀ β (ħ * β) D p *
    (6 * vertex4 χ₂ σ₂ β ħ ![.r, .a, .r, .r] ![-p, -p₁, p₁, p] * rightExtTail χ₀ D p +
      2 * vertex4 χ₂ σ₂ β ħ ![.r, .a, .r, .Er] ![-p, -p₁, p₁, p]) *
    propRAGGL χ₀ D Λ N p₁

end

public section

theorem leftExtTail_def {d : ℕ} (χ₀ D : ℂ) (p : FourMomentum d) :
    leftExtTail χ₀ D p = sourceVEar χ₀ (p.1 : ℂ) * propRA χ₀ D p := rfl

theorem rightExtTail_def {d : ℕ} (χ₀ D : ℂ) (p : FourMomentum d) :
    rightExtTail χ₀ D p = propRA χ₀ D p * sourceVaEr χ₀ (-(p.1 : ℂ)) := rfl

theorem propRRPlus_def {d : ℕ} (χ₀ β hb D : ℂ) (p : FourMomentum d) :
    propRRPlus χ₀ β hb D p = freqD hb (p.1 : ℂ) / (χ₀ * (p.1 : ℂ) ^ 2 * β * diffusiveDenom D p) :=
  rfl

/-! ### 1. Permutation Symmetries of `vertex3` and `vertex4` -/

private lemma legMult_comp_perm {n : ℕ} (t : Fin n → SKLegType) (τ : Equiv.Perm (Fin n))
    (x : SKLegType) : legMult (t ∘ τ) x = legMult t x := by
  rw [legMult_def, legMult_def]
  refine Finset.card_bij (fun i _ ↦ τ i) (fun i hi ↦ ?_) (fun a _ b _ h ↦ τ.injective h)
    (fun j hj ↦ ⟨τ.symm j, ?_, τ.apply_symm_apply j⟩)
  · simpa using hi
  · simpa using hj

private lemma symFactor_comp_perm {n : ℕ} (t : Fin n → SKLegType) (τ : Equiv.Perm (Fin n)) :
    symFactor (t ∘ τ) = symFactor t := by
  simp only [symFactor_def, symFactorNat_def, legMult_comp_perm]

/-- Full Bose permutation invariance of `vertex3`. -/
theorem vertex3_comp_perm {d : ℕ} (χ₁ σ₁ β ħ : ℂ) (t : Fin 3 → SKLegType)
    (p : Fin 3 → FourMomentum d) (τ : Equiv.Perm (Fin 3)) :
    vertex3 χ₁ σ₁ β ħ (t ∘ τ) (p ∘ τ) = vertex3 χ₁ σ₁ β ħ t p := by
  rw [vertex3_def, vertex3_def, symFactor_comp_perm]
  congr 2
  refine Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin 3) ↦
    vertex3Term χ₁ σ₁ β ħ t p (σ 0) (σ 1) (σ 2))

/-- Full Bose permutation invariance of `vertex4`. -/
theorem vertex4_comp_perm {d : ℕ} (χ₂ σ₂ β ħ : ℂ) (t : Fin 4 → SKLegType)
    (q : Fin 4 → FourMomentum d) (τ : Equiv.Perm (Fin 4)) :
    vertex4 χ₂ σ₂ β ħ (t ∘ τ) (q ∘ τ) = vertex4 χ₂ σ₂ β ħ t q := by
  rw [vertex4_def, vertex4_def, symFactor_comp_perm]
  congr 2
  refine Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin 4) ↦
    vertex4Term χ₂ σ₂ β ħ t q (σ 0) (σ 1) (σ 2) (σ 3))

/-! ### 2. Tail Contractions and Exact `corr3x3` / `corr4-rr` Identities (`eq (1562–1689)`) -/

private lemma kDot_neg_left' {d : ℕ} (p q : FourMomentum d) : kDot (-p) q = -kDot p q := by
  simp [kDot_def, inner_neg_left]

private lemma kDot_neg_right' {d : ℕ} (p q : FourMomentum d) : kDot p (-q) = -kDot p q := by
  simp [kDot_def, inner_neg_right]

private lemma kDot_add_left' {d : ℕ} (p q r : FourMomentum d) :
    kDot (p + q) r = kDot p r + kDot q r := by
  simp [kDot_def, inner_add_left]

private lemma kDot_add_right' {d : ℕ} (p q r : FourMomentum d) :
    kDot p (q + r) = kDot p q + kDot p r := by
  simp [kDot_def, inner_add_right]

private lemma kDot_comm' {d : ℕ} (p q : FourMomentum d) : kDot p q = kDot q p := by
  simp [kDot_def, real_inner_comm]

theorem leftExtTail_eq {d : ℕ} {χ₀ D : ℂ} (hχ₀ : χ₀ ≠ 0) {p : FourMomentum d}
    (hω : (p.1 : ℂ) ≠ 0) :
    leftExtTail χ₀ D p = -Complex.I / diffusiveDenom D p := by
  rw [leftExtTail_def, sourceVEar_def, propRA_def]
  field_simp [hχ₀, hω]

theorem rightExtTail_eq {d : ℕ} {χ₀ D : ℂ} (hχ₀ : χ₀ ≠ 0) {p : FourMomentum d}
    (hω : (p.1 : ℂ) ≠ 0) :
    rightExtTail χ₀ D p = -1 / diffusiveDenom D p := by
  rw [rightExtTail_def, propRA_def, sourceVaEr_def]
  field_simp [hχ₀, hω]

/-- Exact contraction of `leftRetTail` cancelling the external `Δ(p)` numerator pole. -/
theorem leftRetTail_eq {d : ℕ} {χ₀ χ₁ σ₁ β ħ D : ℂ} (hχ₀ : χ₀ ≠ 0) {p p₁ p₂ : FourMomentum d}
    (hp : p₁ + p₂ = p) (hω : (p.1 : ℂ) ≠ 0) (hΔ : diffusiveDenom D p ≠ 0) :
    leftRetTail χ₀ χ₁ σ₁ β ħ D p p₁ p₂ =
      -((χ₁ * D - σ₁) * (‖p.2‖ ^ 2 : ℂ) * (p₁.1 : ℂ) * (p₂.1 : ℂ)) /
        (2 * diffusiveDenom D p) := by
  have hp0 : -p + p₁ + p₂ = 0 := by rw [← hp]; abel
  rw [leftRetTail, leftExtTail_eq hχ₀ hω, vertex3_arr χ₁ σ₁ β ħ hp0,
    vertex3_Earr χ₁ σ₁ β ħ hp0]
  simp only [Prod.fst_neg, Prod.snd_neg, norm_neg, Complex.ofReal_neg]
  have hden := diffusiveDenom_def D p
  field_simp [hΔ]
  rw [hden]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three]
  ring

/-- Exact contraction of `rightRetTailRarr` (`corr3x3-rarr`). -/
theorem rightRetTailRarr_eq {d : ℕ} {χ₀ χ₁ σ₁ β ħ D : ℂ} (hχ₀ : χ₀ ≠ 0)
    {p p₁ p₂ : FourMomentum d} (hp : p₁ + p₂ = p) (hω : (p.1 : ℂ) ≠ 0)
    (hΔ : diffusiveDenom D p ≠ 0) :
    rightRetTailRarr χ₀ χ₁ σ₁ β ħ D p p₁ p₂ =
      (p₂.1 : ℂ) * (Complex.I * (p.1 : ℂ) * kDot p p₁ * σ₁ -
          D * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * χ₁ * (p₁.1 : ℂ) + σ₁ * kDot p₁ p₂)) /
        diffusiveDenom D p := by
  have hp0 : -p₁ + -p₂ + p = 0 := by rw [← hp]; abel
  have h12 : kDot (-p₁) (-p₂) = kDot p₁ p₂ := by rw [kDot_neg_left', kDot_neg_right', neg_neg]
  have hk_eq : kDot p₁ p₁ = (‖p₁.2‖ ^ 2 : ℂ) := by simp [kDot_def]
  have hkp : kDot p p₁ = kDot p₁ p₁ + kDot p₂ p₁ := by rw [← hp, kDot_add_left']
  have hk_add : (‖p₁.2‖ ^ 2 : ℂ) + kDot p₁ p₂ = kDot p p₁ := by
    rw [hkp, hk_eq, kDot_comm' p₂ p₁]
  rw [rightRetTailRarr, rightExtTail_eq hχ₀ hω, vertex3_arr χ₁ σ₁ β ħ hp0,
    vertex3_arEr χ₁ σ₁ β ħ hp0, h12]
  simp only [Prod.fst_neg, Prod.snd_neg, norm_neg, Complex.ofReal_neg]
  have hden := diffusiveDenom_def D p
  field_simp [hΔ]
  rw [hden, ← hk_add]
  ring_nf

private lemma sinh_neg_freq {hb ω : ℂ}
    (hsh : hb * ω ≠ 0 → Complex.sinh (hb * ω / 2) ≠ 0) :
    hb * (-ω) ≠ 0 → Complex.sinh (hb * (-ω) / 2) ≠ 0 := by
  intro hneg h0
  have h1 : hb * ω ≠ 0 := fun h ↦ hneg (by rw [mul_neg, h, neg_zero])
  rw [mul_neg, neg_div, Complex.sinh_neg, neg_eq_zero] at h0
  exact hsh h1 h0

/-- Exact contraction of `rightRetTailRaar` (`corr3x3-raar`). -/
theorem rightRetTailRaar_eq {d : ℕ} {χ₀ χ₁ σ₁ β ħ D : ℂ} (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0)
    {p p₁ p₂ : FourMomentum d} (hp : p₁ + p₂ = p) (hω : (p.1 : ℂ) ≠ 0)
    (hΔ : diffusiveDenom D p ≠ 0)
    (hsh₁ : ħ * β * (p₁.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p₁.1 : ℂ) / 2) ≠ 0)
    (hsh₂ : ħ * β * (p₂.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p₂.1 : ℂ) / 2) ≠ 0) :
    rightRetTailRaar χ₀ χ₁ σ₁ β ħ D p p₁ p₂ =
      (σ₁ / (2 * β * diffusiveDenom D p)) *
        (D * (‖p.2‖ ^ 2 : ℂ) * kDot p₁ p₂ * (freqD (ħ * β) (p₁.1 : ℂ) + freqD (ħ * β) (p₂.1 : ℂ)) +
          (Complex.I * (p₂.1 : ℂ) * kDot p p₁ - Complex.I * (p₁.1 : ℂ) * kDot p p₂) *
            (freqD (ħ * β) (p₁.1 : ℂ) - freqD (ħ * β) (p₂.1 : ℂ))) := by
  have hp0 : -p₁ + -p₂ + p = 0 := by rw [← hp]; abel
  have hsh₁' : ħ * β * ((-p₁).1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * ((-p₁).1 : ℂ) / 2) ≠ 0 := by
    rw [Prod.fst_neg, Complex.ofReal_neg]
    exact sinh_neg_freq hsh₁
  have hsh₂' : ħ * β * ((-p₂).1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * ((-p₂).1 : ℂ) / 2) ≠ 0 := by
    rw [Prod.fst_neg, Complex.ofReal_neg]
    exact sinh_neg_freq hsh₂
  have h12 : kDot (-p₁) (-p₂) = kDot p₁ p₂ := by rw [kDot_neg_left', kDot_neg_right', neg_neg]
  have h1p : kDot (-p₁) p = -kDot p p₁ := by rw [kDot_neg_left', kDot_comm']
  have h2p : kDot (-p₂) p = -kDot p p₂ := by rw [kDot_neg_left', kDot_comm']
  have hp_freq : (p.1 : ℂ) = (p₁.1 : ℂ) + (p₂.1 : ℂ) := by
    have h := congrArg (fun q : FourMomentum d ↦ (q.1 : ℂ)) hp
    simpa [Prod.fst_add, Complex.ofReal_add] using h.symm
  rw [rightRetTailRaar, rightExtTail_eq hχ₀ hω, vertex3_aar χ₁ σ₁ β ħ hp0 hβ hsh₁' hsh₂',
    vertex3_aaEr χ₁ σ₁ β ħ hp0 hβ hsh₁' hsh₂', h12, h1p, h2p]
  simp only [Prod.fst_neg, Complex.ofReal_neg, freqD_neg]
  have hden := diffusiveDenom_def D p
  have hΔ' : D * (‖p.2‖ ^ 2 : ℂ) - Complex.I * (p.1 : ℂ) ≠ 0 := hden ▸ hΔ
  set f₁ := freqD (ħ * β) (p₁.1 : ℂ)
  set f₂ := freqD (ħ * β) (p₂.1 : ℂ)
  rw [hden]
  field_simp [hβ, hΔ']
  rw [hp_freq]
  ring_nf

/-- Exact match between the four `corr3x3-rarr` diagrams and repaired `eq (1562–1571)`. -/
theorem corr3x3RarrIntegrand_eq_eq1562 {d : ℕ} {χ₀ σ₀ χ₁ σ₁ β ħ D : ℂ}
    (hσ : σ₀ = D * χ₀) (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0) {p p₁ p₂ : FourMomentum d}
    (hp : p₁ + p₂ = p) (hω : (p.1 : ℂ) ≠ 0) (hω₁ : (p₁.1 : ℂ) ≠ 0) (hω₂ : (p₂.1 : ℂ) ≠ 0)
    (hΔ : diffusiveDenom D p ≠ 0) (hΔ₁ : diffusiveDenom D p₁ ≠ 0)
    (hΔS₁ : diffusiveSymDenom D p₁ ≠ 0) (hΔ₂ : diffusiveDenom D p₂ ≠ 0)
    (hΔS₂ : diffusiveSymDenom D p₂ ≠ 0) :
    corr3x3RarrIntegrand χ₀ σ₀ χ₁ σ₁ β ħ D p p₁ p₂ =
      -((‖p.2‖ ^ 2 : ℂ) * (χ₁ * D - σ₁) / (2 * β * χ₀ ^ 2 * diffusiveDenom D p ^ 2)) *
        ((Complex.I * (p.1 : ℂ) * kDot p p₁ * σ₁ -
            D * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * χ₁ * (p₁.1 : ℂ) + σ₁ * kDot p₁ p₂)) *
            (2 * D * (‖p₂.2‖ ^ 2 : ℂ) * freqD (ħ * β) (p₂.1 : ℂ) /
              (diffusiveDenom D p₁ * diffusiveSymDenom D p₂)) +
          (Complex.I * (p.1 : ℂ) * kDot p p₂ * σ₁ -
            D * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * χ₁ * (p₂.1 : ℂ) + σ₁ * kDot p₂ p₁)) *
            (2 * D * (‖p₁.2‖ ^ 2 : ℂ) * freqD (ħ * β) (p₁.1 : ℂ) /
              (diffusiveDenom D p₂ * diffusiveSymDenom D p₁))) := by
  have hp' : p₂ + p₁ = p := by rw [add_comm]; exact hp
  have hhalf (q₁ q₂ : FourMomentum d) (hq : q₁ + q₂ = p) (hqω₁ : (q₁.1 : ℂ) ≠ 0)
      (hqω₂ : (q₂.1 : ℂ) ≠ 0) (hqΔ₁ : diffusiveDenom D q₁ ≠ 0)
      (hqΔS₂ : diffusiveSymDenom D q₂ ≠ 0) :
      corr3x3RarrHalfIntegrand χ₀ σ₀ χ₁ σ₁ β ħ D p q₁ q₂ =
        -((‖p.2‖ ^ 2 : ℂ) * (χ₁ * D - σ₁) / (2 * β * χ₀ ^ 2 * diffusiveDenom D p ^ 2)) *
          ((Complex.I * (p.1 : ℂ) * kDot p q₁ * σ₁ -
              D * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * χ₁ * (q₁.1 : ℂ) + σ₁ * kDot q₁ q₂)) *
            (2 * D * (‖q₂.2‖ ^ 2 : ℂ) * freqD (ħ * β) (q₂.1 : ℂ) /
              (diffusiveDenom D q₁ * diffusiveSymDenom D q₂))) := by
    rw [corr3x3RarrHalfIntegrand, leftRetTail_eq hχ₀ hq hω hΔ, propRA_def, propRR_def,
      rightRetTailRarr_eq hχ₀ hq hω hΔ, hσ]
    field_simp [hχ₀, hβ, hω, hqω₁, hqω₂, hΔ, hqΔ₁, hqΔS₂]
  rw [corr3x3RarrIntegrand, hhalf p₁ p₂ hp hω₁ hω₂ hΔ₁ hΔS₂, hhalf p₂ p₁ hp' hω₂ hω₁ hΔ₂ hΔS₁]
  ring

/-- Retarded splitting identity `corr3x3-rarr` (`eq (1574–1585)`): replacing `propRR` by
`propRRPlus` isolates the surviving `1 / (Δ(p') Δ(p''))` half. -/
theorem corr3x3Rarr_split_eq {d : ℕ} {χ₀ χ₁ σ₁ β ħ D : ℂ} (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0)
    {p p₁ p₂ : FourMomentum d} (hp : p₁ + p₂ = p) (hω : (p.1 : ℂ) ≠ 0) (hω₁ : (p₁.1 : ℂ) ≠ 0)
    (hω₂ : (p₂.1 : ℂ) ≠ 0) (hΔ : diffusiveDenom D p ≠ 0) (hΔ₁ : diffusiveDenom D p₁ ≠ 0)
    (hΔ₂ : diffusiveDenom D p₂ ≠ 0) :
    corr3x3RarrRetIntegrand χ₀ χ₁ σ₁ β ħ D p p₁ p₂ =
      -((‖p.2‖ ^ 2 : ℂ) * (χ₁ * D - σ₁) / (2 * β * χ₀ ^ 2 * diffusiveDenom D p ^ 2)) *
        ((Complex.I * (p.1 : ℂ) * kDot p p₁ * σ₁ -
            D * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * χ₁ * (p₁.1 : ℂ) + σ₁ * kDot p₁ p₂)) *
            (freqD (ħ * β) (p₂.1 : ℂ) / (diffusiveDenom D p₁ * diffusiveDenom D p₂)) +
          (Complex.I * (p.1 : ℂ) * kDot p p₂ * σ₁ -
            D * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * χ₁ * (p₂.1 : ℂ) + σ₁ * kDot p₂ p₁)) *
            (freqD (ħ * β) (p₁.1 : ℂ) / (diffusiveDenom D p₂ * diffusiveDenom D p₁))) := by
  have hp' : p₂ + p₁ = p := by rw [add_comm]; exact hp
  have hhalf (q₁ q₂ : FourMomentum d) (hq : q₁ + q₂ = p) (hqω₁ : (q₁.1 : ℂ) ≠ 0)
      (hqω₂ : (q₂.1 : ℂ) ≠ 0) (hqΔ₁ : diffusiveDenom D q₁ ≠ 0)
      (hqΔ₂ : diffusiveDenom D q₂ ≠ 0) :
      corr3x3RarrRetHalfIntegrand χ₀ χ₁ σ₁ β ħ D p q₁ q₂ =
        -((‖p.2‖ ^ 2 : ℂ) * (χ₁ * D - σ₁) / (2 * β * χ₀ ^ 2 * diffusiveDenom D p ^ 2)) *
          ((Complex.I * (p.1 : ℂ) * kDot p q₁ * σ₁ -
              D * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * χ₁ * (q₁.1 : ℂ) + σ₁ * kDot q₁ q₂)) *
            (freqD (ħ * β) (q₂.1 : ℂ) / (diffusiveDenom D q₁ * diffusiveDenom D q₂))) := by
    rw [corr3x3RarrRetHalfIntegrand, leftRetTail_eq hχ₀ hq hω hΔ, propRA_def, propRRPlus_def,
      rightRetTailRarr_eq hχ₀ hq hω hΔ]
    field_simp [hχ₀, hβ, hω, hqω₁, hqω₂, hΔ, hqΔ₁, hqΔ₂]
  rw [corr3x3RarrRetIntegrand, hhalf p₁ p₂ hp hω₁ hω₂ hΔ₁ hΔ₂, hhalf p₂ p₁ hp' hω₂ hω₁ hΔ₂ hΔ₁]
  ring

/-- Exact match between the four `corr3x3-raar` diagrams and `eq (1602–1607)`. -/
theorem corr3x3RaarIntegrand_eq_eq1602 {d : ℕ} {χ₀ χ₁ σ₁ β ħ D : ℂ}
    (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0) {p p₁ p₂ : FourMomentum d} (hp : p₁ + p₂ = p)
    (hω : (p.1 : ℂ) ≠ 0) (hω₁ : (p₁.1 : ℂ) ≠ 0) (hω₂ : (p₂.1 : ℂ) ≠ 0)
    (hΔ : diffusiveDenom D p ≠ 0) (hΔ₁ : diffusiveDenom D p₁ ≠ 0)
    (hΔ₂ : diffusiveDenom D p₂ ≠ 0)
    (hsh₁ : ħ * β * (p₁.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p₁.1 : ℂ) / 2) ≠ 0)
    (hsh₂ : ħ * β * (p₂.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p₂.1 : ℂ) / 2) ≠ 0) :
    corr3x3RaarIntegrand χ₀ χ₁ σ₁ β ħ D p p₁ p₂ =
      -((‖p.2‖ ^ 2 : ℂ) * (χ₁ * D - σ₁) * σ₁ / (2 * β * χ₀ ^ 2 * diffusiveDenom D p ^ 2)) *
        ((D * (‖p.2‖ ^ 2 : ℂ) * kDot p₁ p₂ * freqD (ħ * β) (p₁.1 : ℂ) +
            Complex.I * (p₂.1 : ℂ) * kDot p p₁ *
              (freqD (ħ * β) (p₁.1 : ℂ) - freqD (ħ * β) (p₂.1 : ℂ))) /
            (diffusiveDenom D p₁ * diffusiveDenom D p₂) +
          (D * (‖p.2‖ ^ 2 : ℂ) * kDot p₂ p₁ * freqD (ħ * β) (p₂.1 : ℂ) +
            Complex.I * (p₁.1 : ℂ) * kDot p p₂ *
              (freqD (ħ * β) (p₂.1 : ℂ) - freqD (ħ * β) (p₁.1 : ℂ))) /
            (diffusiveDenom D p₂ * diffusiveDenom D p₁)) := by
  have hp' : p₂ + p₁ = p := by rw [add_comm]; exact hp
  have hhalf (q₁ q₂ : FourMomentum d) (hq : q₁ + q₂ = p) (hqω₁ : (q₁.1 : ℂ) ≠ 0)
      (hqω₂ : (q₂.1 : ℂ) ≠ 0) (hqΔ₁ : diffusiveDenom D q₁ ≠ 0)
      (hqΔ₂ : diffusiveDenom D q₂ ≠ 0)
      (hqsh₁ : ħ * β * (q₁.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (q₁.1 : ℂ) / 2) ≠ 0)
      (hqsh₂ : ħ * β * (q₂.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (q₂.1 : ℂ) / 2) ≠ 0) :
      corr3x3RaarHalfIntegrand χ₀ χ₁ σ₁ β ħ D p q₁ q₂ =
        -((‖p.2‖ ^ 2 : ℂ) * (χ₁ * D - σ₁) * σ₁ / (2 * β * χ₀ ^ 2 * diffusiveDenom D p ^ 2)) *
          ((D * (‖p.2‖ ^ 2 : ℂ) * kDot q₁ q₂ *
              (freqD (ħ * β) (q₁.1 : ℂ) + freqD (ħ * β) (q₂.1 : ℂ)) +
            (Complex.I * (q₂.1 : ℂ) * kDot p q₁ - Complex.I * (q₁.1 : ℂ) * kDot p q₂) *
              (freqD (ħ * β) (q₁.1 : ℂ) - freqD (ħ * β) (q₂.1 : ℂ))) /
            (2 * (diffusiveDenom D q₁ * diffusiveDenom D q₂))) := by
    rw [corr3x3RaarHalfIntegrand, leftRetTail_eq hχ₀ hq hω hΔ, propRA_def, propRA_def,
      rightRetTailRaar_eq hχ₀ hβ hq hω hΔ hqsh₁ hqsh₂]
    set f₁ := freqD (ħ * β) (q₁.1 : ℂ)
    set f₂ := freqD (ħ * β) (q₂.1 : ℂ)
    field_simp [hχ₀, hβ, hω, hqω₁, hqω₂, hΔ, hqΔ₁, hqΔ₂]
  rw [corr3x3RaarIntegrand, hhalf p₁ p₂ hp hω₁ hω₂ hΔ₁ hΔ₂ hsh₁ hsh₂,
    hhalf p₂ p₁ hp' hω₂ hω₁ hΔ₂ hΔ₁ hsh₂ hsh₁]
  have hden21 : diffusiveDenom D p₂ * diffusiveDenom D p₁ =
      diffusiveDenom D p₁ * diffusiveDenom D p₂ := mul_comm _ _
  have hk21 : kDot p₂ p₁ = kDot p₁ p₂ := kDot_comm' p₂ p₁
  set f₁ := freqD (ħ * β) (p₁.1 : ℂ)
  set f₂ := freqD (ħ * β) (p₂.1 : ℂ)
  rw [hden21, hk21]
  field_simp [hχ₀, hβ, hΔ, hΔ₁, hΔ₂]
  ring

/-- Cancellation of `corr3x3-rarr` (surviving retarded piece) + `corr3x3-raar` into
`freqIntegrandD` (`eq (1687–1689)`). -/
theorem oneLoop_total_eq_freqIntegrandD {d : ℕ} {χ₀ χ₁ σ₁ β ħ D : ℂ} (hχ₀ : χ₀ ≠ 0)
    (hβ : β ≠ 0) {p p₁ : FourMomentum d} (hω : (p.1 : ℂ) ≠ 0) (hω₁ : (p₁.1 : ℂ) ≠ 0)
    (hω₂ : ((p - p₁).1 : ℂ) ≠ 0) (hΔ : diffusiveDenom D p ≠ 0)
    (hΔ₁ : diffusiveDenom D p₁ ≠ 0) (hΔ₂ : diffusiveDenom D (p - p₁) ≠ 0)
    (hsh₁ : ħ * β * (p₁.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p₁.1 : ℂ) / 2) ≠ 0)
    (hsh₂ : ħ * β * ((p - p₁).1 : ℂ) ≠ 0 →
      Complex.sinh (ħ * β * ((p - p₁).1 : ℂ) / 2) ≠ 0) :
    let p₂ := p - p₁
    let lam := (σ₁ - χ₁ * D) / χ₀ ^ 2
    corr3x3RarrRetIntegrand χ₀ χ₁ σ₁ β ħ D p p₁ p₂ +
        corr3x3RaarIntegrand χ₀ χ₁ σ₁ β ħ D p p₁ p₂ =
      ((‖p.2‖ ^ 4 : ℂ) * χ₀ ^ 2 * lam ^ 2 / (2 * β * diffusiveDenom D p ^ 2)) *
        freqIntegrandD (D * (‖p₁.2‖ ^ 2 : ℂ)) (D * (‖p₂.2‖ ^ 2 : ℂ)) (ħ * β)
          (p.1 : ℂ) (p₁.1 : ℂ) := by
  intro p₂ lam
  have hp : p₁ + p₂ = p := add_sub_cancel p₁ p
  have hk_add : kDot p p₁ + kDot p p₂ = (‖p.2‖ ^ 2 : ℂ) := by
    rw [← kDot_add_right', hp]; simp [kDot_def]
  have hω_add : (p₁.1 : ℂ) + (p₂.1 : ℂ) = (p.1 : ℂ) := by
    simp [p₂, Prod.fst_sub, Complex.ofReal_sub]
  have hp₂_fst : (p₂.1 : ℂ) = (p.1 : ℂ) - (p₁.1 : ℂ) := by
    simp [p₂, Prod.fst_sub, Complex.ofReal_sub]
  have hk21 : kDot p₂ p₁ = kDot p₁ p₂ := kDot_comm' p₂ p₁
  have hden1 : diffusiveDenom D p₁ = D * (‖p₁.2‖ ^ 2 : ℂ) - Complex.I * (p₁.1 : ℂ) := rfl
  have hden2 : diffusiveDenom D p₂ = D * (‖p₂.2‖ ^ 2 : ℂ) - Complex.I * (p₂.1 : ℂ) := rfl
  have hden21 : diffusiveDenom D p₂ * diffusiveDenom D p₁ =
      diffusiveDenom D p₁ * diffusiveDenom D p₂ := mul_comm _ _
  have hden1' : D * (‖p₁.2‖ ^ 2 : ℂ) - Complex.I * (p₁.1 : ℂ) ≠ 0 := hden1 ▸ hΔ₁
  have hden2' : D * (‖p₂.2‖ ^ 2 : ℂ) - Complex.I * (p₂.1 : ℂ) ≠ 0 := hden2 ▸ hΔ₂
  rw [corr3x3Rarr_split_eq hχ₀ hβ hp hω hω₁ hω₂ hΔ hΔ₁ hΔ₂,
    corr3x3RaarIntegrand_eq_eq1602 hχ₀ hβ hp hω hω₁ hω₂ hΔ hΔ₁ hΔ₂ hsh₁ hsh₂,
    freqIntegrandD_def, hden21, hk21, hden1, hden2]
  change _ = _ * ((Complex.I * (p₁.1 : ℂ) * freqD (ħ * β) ((p.1 : ℂ) - (p₁.1 : ℂ)) +
      Complex.I * ((p.1 : ℂ) - (p₁.1 : ℂ)) * freqD (ħ * β) (p₁.1 : ℂ)) /
    ((D * (‖p₁.2‖ ^ 2 : ℂ) - Complex.I * (p₁.1 : ℂ)) *
      (D * (‖p₂.2‖ ^ 2 : ℂ) - Complex.I * ((p.1 : ℂ) - (p₁.1 : ℂ)))))
  rw [← hp₂_fst]
  set f₁ := freqD (ħ * β) (p₁.1 : ℂ)
  set f₂ := freqD (ħ * β) (p₂.1 : ℂ)
  have hpow4 : (‖p.2‖ ^ 4 : ℂ) = (‖p.2‖ ^ 2 : ℂ) * (‖p.2‖ ^ 2 : ℂ) := by ring
  dsimp only [lam]
  field_simp [hχ₀, hβ, hΔ, hden1', hden2']
  rw [hpow4, ← hω_add, ← hk_add]
  ring

/-- Exact match between the eight `corr4-rr` diagrams and `eq (1652–1655)`. -/
theorem corr4RRIntegrand_eq_eq1652 {d : ℕ} {χ₀ σ₀ χ₂ σ₂ β ħ D : ℂ}
    (hσ : σ₀ = D * χ₀) (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0) {p p₁ : FourMomentum d}
    (hω : (p.1 : ℂ) ≠ 0) (hω₁ : (p₁.1 : ℂ) ≠ 0) (hΔ : diffusiveDenom D p ≠ 0)
    (hΔS₁ : diffusiveSymDenom D p₁ ≠ 0) :
    corr4RRIntegrand χ₀ σ₀ χ₂ σ₂ β ħ D p p₁ =
      ((‖p.2‖ ^ 2 : ℂ) / (β * χ₀ * diffusiveDenom D p ^ 2)) *
        (D ^ 2 * (‖p.2‖ ^ 2 : ℂ) * χ₂ - Complex.I * (p.1 : ℂ) * σ₂) *
        (D * (‖p₁.2‖ ^ 2 : ℂ) * freqD (ħ * β) (p₁.1 : ℂ) / diffusiveSymDenom D p₁) := by
  have hq0 : -p + -p₁ + p₁ + p = 0 := by abel
  have hk11 : kDot (-p) (-p₁) = kDot p p₁ := by rw [kDot_neg_left', kDot_neg_right', neg_neg]
  have hk11' : kDot (-p) p₁ = -kDot p p₁ := kDot_neg_left' p p₁
  rw [corr4RRIntegrand, leftExtTail_eq hχ₀ hω, rightExtTail_eq hχ₀ hω, propRR_def,
    vertex4_arrr χ₂ σ₂ β ħ hq0, vertex4_Earrr χ₂ σ₂ β ħ hq0,
    vertex4_arrEr χ₂ σ₂ β ħ hq0, vertex4_EarrEr χ₂ σ₂ β ħ hq0, hk11, hk11']
  simp only [Prod.fst_neg, Prod.snd_neg, norm_neg, Complex.ofReal_neg]
  have hden := diffusiveDenom_def D p
  set f₁ := freqD (ħ * β) (p₁.1 : ℂ)
  rw [hσ]
  field_simp [hχ₀, hβ, hω₁, hΔ, hΔS₁]
  rw [hden]
  ring_nf

/-- Exact `corr4-rr` GGL contraction (`main.tex:1652–1657`). -/
theorem corr4RRGGLIntegrand_eq {d : ℕ} {χ₀ σ₀ χ₂ σ₂ β ħ D Λ : ℝ}
    (hσ : σ₀ = D * χ₀) (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0) (hD : 0 < D) (_hΛ : Λ ≠ 0) (N : ℕ)
    {p : FourMomentum d} (hω : p.1 ≠ 0) (k' : EuclideanSpace ℝ (Fin d)) (hk' : k' ≠ 0)
    (ω' : ℝ) (hω' : ω' ≠ 0) :
    let p₁ : FourMomentum d := (ω', k')
    corr4RRGGLIntegrand χ₀ σ₀ χ₂ σ₂ β ħ D Λ N p p₁ =
      ((‖p.2‖ ^ 2 : ℂ) / (2 * (β : ℂ) * (χ₀ : ℂ) * diffusiveDenom (D : ℂ) p ^ 2)) *
        ((D : ℂ) ^ 2 * (‖p.2‖ ^ 2 : ℂ) * (χ₂ : ℂ) -
          Complex.I * (p.1 : ℂ) * (σ₂ : ℂ)) *
        (freqD ((ħ * β : ℝ) : ℂ) (ω' : ℂ) * (2 * (‖k'‖ ^ 2 : ℂ) * (D : ℂ)) *
          (kSqSigmaOverDeltaSymGGL χ₀ σ₀ D Λ N p₁ / ((‖k'‖ ^ 2 : ℂ) * (σ₀ : ℂ)))) := by
  intro p₁
  have hχ₀C : (χ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ₀
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hωC : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hp₁C : (p₁.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω'
  have hk'C : (‖k'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk')
  have hσC : (σ₀ : ℂ) = (D : ℂ) * (χ₀ : ℂ) := by exact_mod_cast hσ
  have hΔ : diffusiveDenom (D : ℂ) p ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    rw [diffusiveDenom_def, ← Complex.ofReal_pow] at him
    simp only [Complex.sub_im, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, zero_add, zero_sub] at him
    exact hω (neg_eq_zero.mp him)
  have hq0 : -p + -p₁ + p₁ + p = 0 := by abel
  have hk11 : kDot (-p) (-p₁) = kDot p p₁ := by rw [kDot_neg_left', kDot_neg_right', neg_neg]
  have hk11' : kDot (-p) p₁ = -kDot p p₁ := kDot_neg_left' p p₁
  rw [corr4RRGGLIntegrand, leftExtTail_eq hχ₀C hωC, rightExtTail_eq hχ₀C hωC, propRRGGL_def,
    vertex4_arrr (χ₂ : ℂ) (σ₂ : ℂ) (β : ℂ) (ħ : ℂ) hq0,
    vertex4_Earrr (χ₂ : ℂ) (σ₂ : ℂ) (β : ℂ) (ħ : ℂ) hq0,
    vertex4_arrEr (χ₂ : ℂ) (σ₂ : ℂ) (β : ℂ) (ħ : ℂ) hq0,
    vertex4_EarrEr (χ₂ : ℂ) (σ₂ : ℂ) (β : ℂ) (ħ : ℂ) hq0, hk11, hk11']
  simp only [Prod.fst_neg, Prod.snd_neg, norm_neg, Complex.ofReal_neg]
  have hden := diffusiveDenom_def (D : ℂ) p
  set f₁ := freqD ((ħ * β : ℝ) : ℂ) (ω' : ℂ)
  rw [hσC]
  field_simp [hχ₀C, hβC, hDC, hp₁C, hk'C, hΔ]
  rw [hden]
  ring_nf

/-- Exact contraction of the `corr3x3-rara` GGL integrand away from `ω' ∈ {0, ω}`. -/
theorem corr3x3RaraGGLIntegrand_eq {d : ℕ} {χ₀ χ₁ σ₁ β ħ D Λ : ℂ} (N : ℕ)
    (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0) {p p₁ : FourMomentum d} (hω : (p.1 : ℂ) ≠ 0)
    (hω₁ : (p₁.1 : ℂ) ≠ 0) (hω₂ : ((p - p₁).1 : ℂ) ≠ 0) (hΔ : diffusiveDenom D p ≠ 0)
    (_hΛ : Λ ≠ 0) (hGGL₁ : deltaGGL D Λ N p₁ ≠ 0)
    (hGGL₂ : deltaGGL D Λ N (-(p - p₁)) ≠ 0)
    (hsh : ħ * β * (p.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p.1 : ℂ) / 2) ≠ 0)
    (hsh₂ : ħ * β * ((p - p₁).1 : ℂ) ≠ 0 →
      Complex.sinh (ħ * β * ((p - p₁).1 : ℂ) / 2) ≠ 0) :
    let p₂ := p - p₁
    corr3x3RaraGGLIntegrand χ₀ χ₁ σ₁ β ħ D Λ N p p₁ p₂ =
      -((σ₁ / (β * χ₀ ^ 2 * diffusiveDenom D p ^ 2)) *
          ((p₁.1 : ℂ) * kDot p p₂ *
              (freqD (ħ * β) (p.1 : ℂ) + freqD (ħ * β) (p₂.1 : ℂ)) +
            ((p₂.1 : ℂ) * kDot p p₁ + Complex.I * D * (‖p.2‖ ^ 2 : ℂ) * kDot p₂ p₁) *
              (freqD (ħ * β) (p.1 : ℂ) - freqD (ħ * β) (p₂.1 : ℂ))) *
          (Complex.I * (p.1 : ℂ) * kDot p p₁ * σ₁ -
            D * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * χ₁ * (p₁.1 : ℂ) + σ₁ * kDot p₁ p₂))) /
        ((p₁.1 : ℂ) * (deltaGGL D Λ N p₁ * deltaGGL D Λ N (-p₂))) := by
  intro p₂
  have hp : p₁ + p₂ = p := add_sub_cancel p₁ p
  have hperm1 : vertex3 χ₁ σ₁ β ħ ![.a, .r, .a] ![-p, p₁, p₂] =
      vertex3 χ₁ σ₁ β ħ ![.a, .a, .r] ![-p, p₂, p₁] := by
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    rw [← vertex3_comp_perm χ₁ σ₁ β ħ ![.a, .a, .r] ![-p, p₂, p₁] τ]
    congr 1 <;> (funext i; fin_cases i <;> rfl)
  have hperm2 : vertex3 χ₁ σ₁ β ħ ![.Ea, .r, .a] ![-p, p₁, p₂] =
      vertex3 χ₁ σ₁ β ħ ![.Ea, .a, .r] ![-p, p₂, p₁] := by
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    rw [← vertex3_comp_perm χ₁ σ₁ β ħ ![.Ea, .a, .r] ![-p, p₂, p₁] τ]
    congr 1 <;> (funext i; fin_cases i <;> rfl)
  have hp0 : -p + p₂ + p₁ = 0 := by rw [← hp]; abel
  have hsh' : ħ * β * ((-p).1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * ((-p).1 : ℂ) / 2) ≠ 0 := by
    rw [Prod.fst_neg, Complex.ofReal_neg]
    exact sinh_neg_freq hsh
  have hL :
      2 * leftExtTail χ₀ D p * vertex3 χ₁ σ₁ β ħ ![.a, .r, .a] ![-p, p₁, p₂] +
          vertex3 χ₁ σ₁ β ħ ![.Ea, .r, .a] ![-p, p₁, p₂] =
        (σ₁ / (β * diffusiveDenom D p)) *
          ((p₁.1 : ℂ) * kDot p p₂ *
              (freqD (ħ * β) (p.1 : ℂ) + freqD (ħ * β) (p₂.1 : ℂ)) +
            ((p₂.1 : ℂ) * kDot p p₁ + Complex.I * D * (‖p.2‖ ^ 2 : ℂ) * kDot p₂ p₁) *
              (freqD (ħ * β) (p.1 : ℂ) - freqD (ħ * β) (p₂.1 : ℂ))) := by
    rw [hperm1, hperm2, leftExtTail_eq hχ₀ hω, vertex3_aar χ₁ σ₁ β ħ hp0 hβ hsh' hsh₂,
      vertex3_Eaar χ₁ σ₁ β ħ hp0 hβ hsh' hsh₂]
    have hk_p : kDot (-p) p₂ = -kDot p p₂ := kDot_neg_left' p p₂
    have hk_p1 : kDot (-p) p₁ = -kDot p p₁ := kDot_neg_left' p p₁
    rw [hk_p, hk_p1]
    simp only [Prod.fst_neg, Complex.ofReal_neg, freqD_neg]
    have hden := diffusiveDenom_def D p
    have hω_rel : (p₂.1 : ℂ) = (p.1 : ℂ) - (p₁.1 : ℂ) := by
      simp [p₂, Prod.fst_sub, Complex.ofReal_sub]
    set fω := freqD (ħ * β) (p.1 : ℂ)
    set f₂ := freqD (ħ * β) (p₂.1 : ℂ)
    field_simp [hβ, hΔ]
    rw [hden, hω_rel]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [corr3x3RaraGGLIntegrand, hL, propRAGGL_def, propRAGGL_def,
    rightRetTailRarr_eq hχ₀ hp hω hΔ]
  have hp₂n : ((-p₂).1 : ℂ) = -(p₂.1 : ℂ) := by simp
  have hω₂' : (p₂.1 : ℂ) ≠ 0 := hω₂
  have hGGL₂' : deltaGGL D Λ N (-p₂) ≠ 0 := hGGL₂
  set fω := freqD (ħ * β) (p.1 : ℂ)
  set f₂ := freqD (ħ * β) (p₂.1 : ℂ)
  rw [hp₂n]
  field_simp [hχ₀, hβ, hω₁, hω₂', hΔ, hGGL₁, hGGL₂']

/-- Exact unconditional GGL contraction of `corr3x3-rara-nonunitary` away from `ω' ∈ {0, ω}`. -/
theorem corr3x3RaraNonunitaryGGLIntegrand_eq {d : ℕ} {χ₀ σ₀ χ₁ σ₁ β ħ D Λ : ℂ} (N : ℕ)
    (hχ₀ : χ₀ ≠ 0) {p p₁ : FourMomentum d} (hω : (p.1 : ℂ) ≠ 0) (hω₁ : (p₁.1 : ℂ) ≠ 0)
    (hω₂ : ((p - p₁).1 : ℂ) ≠ 0) (hΔ : diffusiveDenom D p ≠ 0) (_hβ : β ≠ 0)
    (_hΔS : diffusiveSymDenom D p ≠ 0) (_hΛ : Λ ≠ 0) (hGGL₁ : deltaGGL D Λ N p₁ ≠ 0)
    (hGGL₂ : deltaGGL D Λ N (-(p - p₁)) ≠ 0)
    (_hsh : ħ * β * (p.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p.1 : ℂ) / 2) ≠ 0) :
    let p₂ := p - p₁
    corr3x3RaraNonunitaryGGLIntegrand χ₀ σ₀ χ₁ σ₁ β ħ D Λ N p p₁ p₂ =
      (sourceVEar χ₀ (p.1 : ℂ) * propRR χ₀ σ₀ β (ħ * β) D p *
          (Complex.I / (χ₀ ^ 2 * diffusiveDenom D p)) * (p.1 : ℂ)) *
        (((χ₁ * Complex.I * (p₂.1 : ℂ) + σ₁ * (‖p₂.2‖ ^ 2 : ℂ)) *
            (Complex.I * (p.1 : ℂ) * kDot p p₁ * σ₁ -
              D * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * χ₁ * (p₁.1 : ℂ) + σ₁ * kDot p₁ p₂))) /
          (deltaGGL D Λ N p₁ * deltaGGL D Λ N (-p₂))) := by
  intro p₂
  have hp : p₁ + p₂ = p := add_sub_cancel p₁ p
  have hperm : vertex3 χ₁ σ₁ β ħ ![.r, .r, .a] ![-p, p₁, p₂] =
      vertex3 χ₁ σ₁ β ħ ![.a, .r, .r] ![p₂, -p, p₁] := by
    let τ : Equiv.Perm (Fin 3) :=
      { toFun := ![1, 2, 0], invFun := ![2, 0, 1],
        left_inv := fun i ↦ by fin_cases i <;> rfl,
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    rw [← vertex3_comp_perm χ₁ σ₁ β ħ ![.a, .r, .r] ![p₂, -p, p₁] τ]
    congr 1 <;> (funext i; fin_cases i <;> rfl)
  have hp0 : p₂ + -p + p₁ = 0 := by rw [← hp]; abel
  have hω₂' : (p₂.1 : ℂ) ≠ 0 := hω₂
  have hGGL₂' : deltaGGL D Λ N (-p₂) ≠ 0 := hGGL₂
  rw [corr3x3RaraNonunitaryGGLIntegrand, hperm, vertex3_arr χ₁ σ₁ β ħ hp0,
    propRAGGL_def, propRAGGL_def, rightRetTailRarr_eq hχ₀ hp hω hΔ]
  simp only [Prod.fst_neg, Complex.ofReal_neg]
  field_simp [hχ₀, hω₁, hω₂', hΔ, hGGL₁, hGGL₂']

/-- Exact GGL contraction of `corr4-ra` away from `ω' = 0`. -/
theorem corr4RaGGLIntegrand_eq {d : ℕ} {χ₀ χ₂ σ₂ β ħ D Λ : ℂ} (N : ℕ)
    (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0) {p p₁ : FourMomentum d} (hω : (p.1 : ℂ) ≠ 0)
    (hω₁ : (p₁.1 : ℂ) ≠ 0) (hΔ : diffusiveDenom D p ≠ 0)
    (_hΛ : Λ ≠ 0) (hGGL : deltaGGL D Λ N p₁ ≠ 0)
    (hshω : ħ * β * (p.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p.1 : ℂ) / 2) ≠ 0)
    (hshω₁ : ħ * β * (p₁.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p₁.1 : ℂ) / 2) ≠ 0)
    (hsh_sub : ħ * β * ((p.1 : ℂ) - (p₁.1 : ℂ)) ≠ 0 →
      Complex.sinh (ħ * β * ((p.1 : ℂ) - (p₁.1 : ℂ)) / 2) ≠ 0) :
    corr4RaGGLIntegrand χ₀ χ₂ σ₂ β ħ D Λ N p p₁ =
      (leftExtTail χ₀ D p * (σ₂ / (β * χ₀ * diffusiveDenom D p))) *
        ((-Complex.I * D * (‖p.2‖ ^ 2 : ℂ) * kDot p p₁) * (p₁.1 : ℂ) *
            (freqD (ħ * β) (p.1 : ℂ) + freqD (ħ * β) (p₁.1 : ℂ)) +
          (-Complex.I * D * (‖p.2‖ ^ 2 : ℂ) * kDot p p₁) * (p₁.1 : ℂ) *
            (freqD (ħ * β) (p.1 : ℂ) - freqD (ħ * β) ((p.1 : ℂ) - (p₁.1 : ℂ))) +
          (p₁.1 : ℂ) ^ 2 * (‖p.2‖ ^ 2 : ℂ) * (freqD (ħ * β) (p.1 : ℂ) - freqD (ħ * β) 0) +
          (p.1 : ℂ) * (p₁.1 : ℂ) * kDot p p₁ *
            (freqD (ħ * β) (p₁.1 : ℂ) - freqD (ħ * β) ((p.1 : ℂ) - (p₁.1 : ℂ))) -
          (Complex.I * (p.1 : ℂ) * D * (‖p.2‖ ^ 2 : ℂ) * (‖p₁.2‖ ^ 2 : ℂ)) *
            (freqD (ħ * β) (p₁.1 : ℂ) - freqD (ħ * β) 0)) /
        ((p₁.1 : ℂ) * deltaGGL D Λ N p₁) := by
  have hq0 : -p + -p₁ + p₁ + p = 0 := by abel
  have hsh₁' : ħ * β * ((-p).1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * ((-p).1 : ℂ) / 2) ≠ 0 := by
    rw [Prod.fst_neg, Complex.ofReal_neg]
    exact sinh_neg_freq hshω
  have hsh₂' : ħ * β * ((-p₁).1 : ℂ) ≠ 0 →
      Complex.sinh (ħ * β * ((-p₁).1 : ℂ) / 2) ≠ 0 := by
    rw [Prod.fst_neg, Complex.ofReal_neg]
    exact sinh_neg_freq hshω₁
  have hsh₁₃' : ħ * β * (((-p).1 : ℂ) + (p₁.1 : ℂ)) ≠ 0 →
      Complex.sinh (ħ * β * (((-p).1 : ℂ) + (p₁.1 : ℂ)) / 2) ≠ 0 := by
    rw [Prod.fst_neg, Complex.ofReal_neg,
      show -(p.1 : ℂ) + (p₁.1 : ℂ) = -((p.1 : ℂ) - (p₁.1 : ℂ)) by ring]
    exact sinh_neg_freq hsh_sub
  have hsh₂₃' : ħ * β * (((-p₁).1 : ℂ) + (p₁.1 : ℂ)) ≠ 0 →
      Complex.sinh (ħ * β * (((-p₁).1 : ℂ) + (p₁.1 : ℂ)) / 2) ≠ 0 :=
    fun h ↦ False.elim (h (by simp))
  have hk_12 : kDot (-p) (-p₁) = kDot p p₁ := by rw [kDot_neg_left', kDot_neg_right', neg_neg]
  have hk_13 : kDot (-p) p₁ = -kDot p p₁ := kDot_neg_left' p p₁
  have hk_14 : kDot (-p) p = -(‖p.2‖ ^ 2 : ℂ) := by
    rw [kDot_neg_left', kDot_def, real_inner_self_eq_norm_sq]; push_cast; rfl
  have hk_23 : kDot (-p₁) p₁ = -(‖p₁.2‖ ^ 2 : ℂ) := by
    rw [kDot_neg_left', kDot_def, real_inner_self_eq_norm_sq]; push_cast; rfl
  have hk_24 : kDot (-p₁) p = -kDot p p₁ := by rw [kDot_neg_left', kDot_comm']
  have hf_13 : freqD (ħ * β) ((-p).1 + p₁.1) = freqD (ħ * β) ((p.1 : ℂ) - (p₁.1 : ℂ)) := by
    rw [Prod.fst_neg, Complex.ofReal_neg,
      show -(p.1 : ℂ) + (p₁.1 : ℂ) = -((p.1 : ℂ) - (p₁.1 : ℂ)) by ring, freqD_neg]
  have hf_14 : freqD (ħ * β) ((-p).1 + p.1) = freqD (ħ * β) 0 := by simp [Prod.fst_neg]
  have hf_23 : freqD (ħ * β) ((-p₁).1 + p₁.1) = freqD (ħ * β) 0 := by simp [Prod.fst_neg]
  have hf_24 : freqD (ħ * β) ((-p₁).1 + p.1) = freqD (ħ * β) ((p.1 : ℂ) - (p₁.1 : ℂ)) := by
    rw [Prod.fst_neg, Complex.ofReal_neg,
      show -(p₁.1 : ℂ) + (p.1 : ℂ) = (p.1 : ℂ) - (p₁.1 : ℂ) by ring]
  rw [corr4RaGGLIntegrand, rightExtTail_eq hχ₀ hω, propRAGGL_def,
    vertex4_aarr χ₂ σ₂ β ħ hq0 hβ hsh₁' hsh₂' hsh₁₃' hsh₂₃',
    vertex4_aarEr χ₂ σ₂ β ħ hq0 hβ hsh₁' hsh₂' hsh₁₃' hsh₂₃',
    hk_12, hk_13, hk_14, hk_23, hk_24, hf_13, hf_14, hf_23, hf_24]
  simp only [Prod.fst_neg, Complex.ofReal_neg, freqD_neg]
  have hden := diffusiveDenom_def D p
  set fω := freqD (ħ * β) (p.1 : ℂ)
  set f₁ := freqD (ħ * β) (p₁.1 : ℂ)
  set f₂ := freqD (ħ * β) ((p.1 : ℂ) - (p₁.1 : ℂ))
  set f₀ := freqD (ħ * β) 0
  field_simp [hχ₀, hβ, hω₁, hΔ, hGGL]
  rw [hden]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exact unconditional GGL contraction of `corr4-ra-nonunitary` away from `ω' = 0`. -/
theorem corr4RaNonunitaryGGLIntegrand_eq {d : ℕ} {χ₀ σ₀ χ₂ σ₂ β ħ D Λ : ℂ} (N : ℕ)
    (hχ₀ : χ₀ ≠ 0) {p p₁ : FourMomentum d} (hω : (p.1 : ℂ) ≠ 0) (hω₁ : (p₁.1 : ℂ) ≠ 0)
    (hΔ : diffusiveDenom D p ≠ 0) (_hβ : β ≠ 0) (_hΔS : diffusiveSymDenom D p ≠ 0)
    (_hΛ : Λ ≠ 0) (hGGL : deltaGGL D Λ N p₁ ≠ 0)
    (_hsh : ħ * β * (p.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p.1 : ℂ) / 2) ≠ 0) :
    corr4RaNonunitaryGGLIntegrand χ₀ σ₀ χ₂ σ₂ β ħ D Λ N p p₁ =
      (sourceVEar χ₀ (p.1 : ℂ) * propRR χ₀ σ₀ β (ħ * β) D p * (p.1 : ℂ) /
          (χ₀ * diffusiveDenom D p)) *
        ((-χ₂ * D * (‖p.2‖ ^ 2 : ℂ) * (p₁.1 : ℂ) + σ₂ * (p.1 : ℂ) * kDot p p₁ +
            Complex.I * σ₂ * D * (‖p.2‖ ^ 2 : ℂ) * (kDot p p₁ - (‖p₁.2‖ ^ 2 : ℂ))) /
          deltaGGL D Λ N p₁) := by
  have hq0 : -p + -p₁ + p₁ + p = 0 := by abel
  have hperm1 : vertex4 χ₂ σ₂ β ħ ![.r, .a, .r, .r] ![-p, -p₁, p₁, p] =
      vertex4 χ₂ σ₂ β ħ ![.a, .r, .r, .r] ![-p₁, -p, p₁, p] := by
    let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    rw [← vertex4_comp_perm χ₂ σ₂ β ħ ![.a, .r, .r, .r] ![-p₁, -p, p₁, p] τ]
    congr 1 <;> (funext i; fin_cases i <;> rfl)
  have hperm2 : vertex4 χ₂ σ₂ β ħ ![.r, .a, .r, .Er] ![-p, -p₁, p₁, p] =
      vertex4 χ₂ σ₂ β ħ ![.a, .r, .r, .Er] ![-p₁, -p, p₁, p] := by
    let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    rw [← vertex4_comp_perm χ₂ σ₂ β ħ ![.a, .r, .r, .Er] ![-p₁, -p, p₁, p] τ]
    congr 1 <;> (funext i; fin_cases i <;> rfl)
  have hq0' : -p₁ + -p + p₁ + p = 0 := by rw [← hq0]; abel
  have hk_12 : kDot (-p₁) (-p) = kDot p p₁ := by rw [kDot_neg_left', kDot_neg_right', kDot_comm',
    neg_neg]
  have hk_13 : kDot (-p₁) p₁ = -(‖p₁.2‖ ^ 2 : ℂ) := by
    rw [kDot_neg_left', kDot_def, real_inner_self_eq_norm_sq]; push_cast; rfl
  rw [corr4RaNonunitaryGGLIntegrand, hperm1, hperm2, rightExtTail_eq hχ₀ hω, propRAGGL_def,
    vertex4_arrr χ₂ σ₂ β ħ hq0', vertex4_arrEr χ₂ σ₂ β ħ hq0', hk_12, hk_13]
  simp only [Prod.fst_neg, Prod.snd_neg, norm_neg, Complex.ofReal_neg]
  have hden := diffusiveDenom_def D p
  set rr := propRR χ₀ σ₀ β (ħ * β) D p
  field_simp [hχ₀, hω₁, hΔ, hGGL]
  rw [hden]
  ring_nf
  simp only [Complex.I_sq]
  ring

end

end Papers.arxiv_2601_22140
