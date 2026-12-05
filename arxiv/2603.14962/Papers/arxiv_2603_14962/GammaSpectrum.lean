module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Aditya Purwa
   Santika, "Further Results on the Quadratic Embedding Constants of Corona Graphs",
   arXiv:2603.14962, https://arxiv.org/abs/2603.14962. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14962.CoronaPsiInverse
public import Papers.arxiv_2603_14962.GammaPartition

/-!
# Spectral Region Characterizations for `Γ₁` and `Γ₃`

This module characterizes membership of Lagrange multipliers `λ` in
`(G.corona H).qecLagrangeSpectrum` across `coronaGamma1Set H` (`Γ₁`) and `coronaGamma3Set H`
(`Γ₃`) under standard Lean axioms.

## Main declarations

- **Nonsingular region (`Γ₁`) characterization**:
  `mem_qecLagrangeSpectrum_corona_of_mem_gamma1_iff`, `le_coronaPsiInv_qec_of_mem_gamma1`,
  `isGreatest_gamma1_inter_qecLagrangeSpectrum`.
- **Shifted-eigenvalue region (`Γ₃`) characterization**:
  `mem_qecLagrangeSpectrum_corona_of_mem_gamma3_iff`,
  `mem_qecLagrangeSpectrum_corona_gamma3_iff_of_zero_not_mem`,
  `mem_qecLagrangeSpectrum_corona_gamma3_iff_of_qec_neg`.

## Source correspondence

Corresponds to `FBS-Mathematical_Sciences.tex`:
- Section 3 (lines 419--438, `\label{lemma:Gamma1}`):
  `mem_qecLagrangeSpectrum_corona_of_mem_gamma1_iff`, `le_coronaPsiInv_qec_of_mem_gamma1`,
  `isGreatest_gamma1_inter_qecLagrangeSpectrum`.
- Section 3 (lines 513--657, `\label{lemma 3: Gamma_3}`):
  `mem_qecLagrangeSpectrum_corona_of_mem_gamma3_iff`,
  `mem_qecLagrangeSpectrum_corona_gamma3_iff_of_zero_not_mem`,
  `mem_qecLagrangeSpectrum_corona_gamma3_iff_of_qec_neg`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2603_14962

/-! ### 1. Nonsingular Region (`Γ₁`) Characterization -/

section Gamma1Characterization

private lemma mulVec_eq_of_not_mem_adjSpectrum {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (H : SimpleGraph V₂) [DecidableRel H.Adj] {lam : ℝ} (h : -2 - lam ∉ adjSpectrum H)
    {v w : V₂ → ℝ}
    (heq : ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ v =
      ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ w) :
    v = w := by
  let M := (H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
    dsimp [M]; rw [add_comm (2 : ℝ) lam]
    exact mt (mem_adjSpectrum_iff_det_eq_zero H lam).mpr h)
  calc
    v = (M⁻¹ * M) *ᵥ v := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
    _ = M⁻¹ *ᵥ (M *ᵥ w) := by rw [heq]
    _ = (M⁻¹ * M) *ᵥ w := Matrix.mulVec_mulVec w M⁻¹ M
    _ = w := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

/-- **Sharp `Γ₁` QEC Lagrange characterization**: for a finite connected graph `G`, finite graph
`H`, and `λ ∈ coronaGamma1Set H`, `λ` belongs to `(G.corona H).qecLagrangeSpectrum` if and only if
either `coronaPsiDenomPoly H λ = 0` (at a pole of `ψ_H`) or `coronaPsiDenomPoly H λ ≠ 0` and
`coronaPsi H λ ∈ G.qecLagrangeSpectrum`. -/
theorem mem_qecLagrangeSpectrum_corona_of_mem_gamma1_iff {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    (hG : G.Connected) {lam : ℝ} (hlam : lam ∈ coronaGamma1Set H) :
    lam ∈ (G.corona H).qecLagrangeSpectrum ↔
      coronaPsiDenomPoly H lam = 0 ∨
        (coronaPsiDenomPoly H lam ≠ 0 ∧ coronaPsi H lam ∈ G.qecLagrangeSpectrum) := by
  classical
  have hspec : -2 - lam ∉ adjSpectrum H := (mem_coronaGamma1Set_iff.mp hlam).2
  rw [mem_qecLagrangeSpectrum_corona_iff H hG]
  let r : V₂ → ℝ := coronaResolventVec H lam
  let α : ℝ := 1 + lam * coronaResolventQuad H lam
  let β : ℝ := 1 + lam ^ 2 * ∑ i : V₂, (r i) ^ 2
  have hβ_pos : 0 < β := by
    dsimp [β]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg lam) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (r i)))
  have hQ_zero_iff : coronaPsiDenomPoly H lam = 0 ↔ α = 0 :=
    coronaPsiDenomPoly_eq_zero_iff_resolvent H hspec
  have hr_sum : ∑ i : V₂, r i = coronaResolventQuad H lam := by
    simp [coronaResolventQuad_def, r, dotProduct]
  have hMr : ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ r = 1 :=
    shiftedAdj_mulVec_coronaResolventVec H hspec
  constructor
  · rintro ⟨ξ₀, ξ, mu, hred⟩
    rw [isCoronaReducedLagrange_iff, isCoronaReducedLagrange_eq12_iff_adjMatrix] at hred
    obtain ⟨h11, h12, h13, h14⟩ := hred
    have hξ_eq : ∀ i : V₂, ξ i = (lam * r i) • ξ₀ := by
      have hv_eq : ∀ x : V₁, (fun j ↦ ξ j x) = (lam * ξ₀ x) • r := fun x ↦ by
        refine mulVec_eq_of_not_mem_adjSpectrum H hspec ?_
        rw [h12 x, Matrix.mulVec_smul, hMr]
      intro i
      ext x
      have hx := congrFun (hv_eq x) i
      simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
      linarith
    by_cases hQ : coronaPsiDenomPoly H lam = 0
    · exact Or.inl hQ
    · right
      have hα_ne : α ≠ 0 := mt hQ_zero_iff.mpr hQ
      refine ⟨hQ, ?_⟩
      have hsum_ξ₀ : ∑ x : V₁, ξ₀ x = 0 := by
        have hsum_i : ∀ i : V₂, ∑ x : V₁, ξ i x = (lam * r i) * ∑ x : V₁, ξ₀ x := fun i ↦ by
          simp [hξ_eq i, ← Finset.mul_sum]
        have h13' : α * ∑ x : V₁, ξ₀ x = 0 := by
          calc
            α * ∑ x : V₁, ξ₀ x
              = (∑ x : V₁, ξ₀ x) + lam * (∑ i : V₂, r i) * (∑ x : V₁, ξ₀ x) := by
                  dsimp [α]; rw [hr_sum]; ring
            _ = (∑ x : V₁, ξ₀ x) + ∑ i : V₂, ∑ x : V₁, ξ i x := by
                  congr 1
                  simp_rw [hsum_i, ← Finset.sum_mul, ← Finset.mul_sum]
            _ = 0 := h13
        exact (mul_eq_zero.mp h13').resolve_left hα_ne
      have hsq_ξ₀ : β * ∑ x : V₁, ξ₀ x ^ 2 = 1 := by
        have hsum_sq_i : ∀ i : V₂, ∑ x : V₁, (ξ i x) ^ 2 =
            (lam ^ 2 * (r i) ^ 2) * ∑ x : V₁, ξ₀ x ^ 2 := fun i ↦ by
          rw [hξ_eq i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by simp; ring
        calc
          β * ∑ x : V₁, ξ₀ x ^ 2
            = (∑ x : V₁, ξ₀ x ^ 2) + lam ^ 2 * (∑ i : V₂, (r i) ^ 2) * (∑ x : V₁, ξ₀ x ^ 2) := by
                dsimp [β]; ring
          _ = (∑ x : V₁, ξ₀ x ^ 2) + ∑ i : V₂, ∑ x : V₁, (ξ i x) ^ 2 := by
                congr 1
                simp_rw [hsum_sq_i, ← Finset.sum_mul, ← Finset.mul_sum]
          _ = 1 := h14
      have h11' : α • ((G.distanceMatrix ℝ) *ᵥ ξ₀) - lam • ξ₀ = (mu / 2) • 1 := by
        have hsum_D : ∑ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) =
            (lam * coronaResolventQuad H lam) • ((G.distanceMatrix ℝ) *ᵥ ξ₀) := by
          have hterm : ∀ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) =
              (lam * r i) • ((G.distanceMatrix ℝ) *ᵥ ξ₀) := fun i ↦ by
            rw [hξ_eq i, Matrix.mulVec_smul]
          simp_rw [hterm, ← Finset.sum_smul, ← Finset.mul_sum, hr_sum]
        rw [hsum_ξ₀, zero_smul, sub_zero, hsum_D] at h11
        ext x
        have hx := congrFun h11 x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one, α] at hx ⊢
        linarith
      let s : ℝ := Real.sqrt β
      let f : V₁ → ℝ := s • ξ₀
      let eta : ℝ := s * mu / α
      have hpsi : coronaPsi H lam = lam / α := by
        rw [coronaPsi_eq_resolvent_div H hspec, ← coronaResolventVec_def,
          ← coronaResolventQuad_def]
      refine ⟨f, eta, SimpleGraph.isQECLagrangeSolution_iff_mulVec.mpr ⟨?_, ?_, ?_⟩⟩
      · rw [hpsi]
        ext x
        have hx := congrFun h11' x
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, f, eta] at hx ⊢
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hmul : α * (s * ((G.distanceMatrix ℝ) *ᵥ ξ₀) x - lam / α * (s * ξ₀ x) -
            s * mu / α / 2) = s * (α * ((G.distanceMatrix ℝ) *ᵥ ξ₀) x - lam * ξ₀ x - mu / 2) := by
          field_simp [hα_ne]
        have hrhs : α * ((G.distanceMatrix ℝ) *ᵥ ξ₀) x - lam * ξ₀ x - mu / 2 = 0 := by linarith
        rw [hrhs, mul_zero] at hmul
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα_ne)
      · simp [f, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_ξ₀]
      · have hsq : ∑ v : V₁, f v ^ 2 = s ^ 2 * ∑ v : V₁, ξ₀ v ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by simp [f]; ring
        rw [hsq, Real.sq_sqrt hβ_pos.le, hsq_ξ₀]
  · rintro (hQ0 | ⟨hQ_ne, f, eta, hsol⟩)
    · have hα0 : α = 0 := hQ_zero_iff.mp hQ0
      have : Nonempty V₁ := hG.nonempty
      have hcard_pos : (0 : ℝ) < Fintype.card V₁ := Nat.cast_pos.mpr Fintype.card_pos
      let N : ℝ := β * Fintype.card V₁
      have hN_pos : 0 < N := mul_pos hβ_pos hcard_pos
      let c : ℝ := (Real.sqrt N)⁻¹
      let ξ₀ : V₁ → ℝ := c • 1
      let ξ : V₂ → V₁ → ℝ := fun i ↦ (lam * r i) • ξ₀
      let mu : ℝ := -2 * ((Fintype.card V₁ : ℝ) * c + lam * c)
      have hD_sum : (G.distanceMatrix ℝ) *ᵥ ξ₀ + ∑ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) =
          α • ((G.distanceMatrix ℝ) *ᵥ ξ₀) := by
        have hterm : ∀ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) =
            (lam * r i) • ((G.distanceMatrix ℝ) *ᵥ ξ₀) := fun i ↦ Matrix.mulVec_smul _ _ _
        simp_rw [hterm, ← Finset.sum_smul, ← Finset.mul_sum, hr_sum]
        ext x; simp [α, add_mul]
      refine ⟨ξ₀, ξ, mu, ?_⟩
      rw [isCoronaReducedLagrange_iff, isCoronaReducedLagrange_eq12_iff_adjMatrix]
      refine ⟨?_, fun x ↦ ?_, ?_, ?_⟩
      · have hzero_D : (G.distanceMatrix ℝ) *ᵥ ξ₀ + ∑ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) =
            0 := by
          rw [hD_sum, hα0, zero_smul]
        ext x
        have hz := congrFun hzero_D x
        simp only [Pi.add_apply, Pi.zero_apply] at hz
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
          ξ₀, mu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hz ⊢
        linarith
      · have hvec : (fun j : V₂ ↦ ξ j x) = (lam * ξ₀ x) • r := by
          ext j; simp [ξ]; ring
        rw [hvec, Matrix.mulVec_smul, hMr]
      · have hsum_ξ₀ : ∑ x : V₁, ξ₀ x = (Fintype.card V₁ : ℝ) * c := by
          simp [ξ₀, mul_comm]
        have hsum_ξ : ∑ i : V₂, ∑ x : V₁, ξ i x =
            lam * coronaResolventQuad H lam * ((Fintype.card V₁ : ℝ) * c) := by
          calc
            ∑ i : V₂, ∑ x : V₁, ξ i x
              = ∑ i : V₂, (lam * r i) * ((Fintype.card V₁ : ℝ) * c) :=
                  Finset.sum_congr rfl fun i _ ↦ by
                    simp only [ξ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_ξ₀]
            _ = (lam * ∑ i : V₂, r i) * ((Fintype.card V₁ : ℝ) * c) := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = lam * coronaResolventQuad H lam * ((Fintype.card V₁ : ℝ) * c) := by rw [hr_sum]
        rw [hsum_ξ₀, hsum_ξ]
        calc
          (Fintype.card V₁ : ℝ) * c +
              lam * coronaResolventQuad H lam * ((Fintype.card V₁ : ℝ) * c)
            = α * ((Fintype.card V₁ : ℝ) * c) := by dsimp [α]; ring
          _ = 0 := by rw [hα0, zero_mul]
      · have hsq0 : ∑ x : V₁, ξ₀ x ^ 2 = (Fintype.card V₁ : ℝ) * c ^ 2 := by
          simp [ξ₀, mul_comm]
        have hsqi : ∑ i : V₂, ∑ x : V₁, (ξ i x) ^ 2 =
            lam ^ 2 * (∑ i : V₂, (r i) ^ 2) * ((Fintype.card V₁ : ℝ) * c ^ 2) := by
          calc
            ∑ i : V₂, ∑ x : V₁, (ξ i x) ^ 2
              = ∑ i : V₂, (lam ^ 2 * (r i) ^ 2) * ((Fintype.card V₁ : ℝ) * c ^ 2) :=
                  Finset.sum_congr rfl fun i _ ↦ by
                    rw [← hsq0, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun x _ ↦ by simp [ξ]; ring
            _ = lam ^ 2 * (∑ i : V₂, (r i) ^ 2) * ((Fintype.card V₁ : ℝ) * c ^ 2) := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [hsq0, hsqi]
        have htot : (Fintype.card V₁ : ℝ) * c ^ 2 +
            lam ^ 2 * (∑ i : V₂, (r i) ^ 2) * ((Fintype.card V₁ : ℝ) * c ^ 2) = N * c ^ 2 := by
          dsimp [N, β]; ring
        rw [htot]
        dsimp [c]
        rw [inv_pow, Real.sq_sqrt hN_pos.le, mul_inv_cancel₀ hN_pos.ne']
    · have hα_ne : α ≠ 0 := mt hQ_zero_iff.mpr hQ_ne
      obtain ⟨hf_eq, hf_sum, hf_sq⟩ := SimpleGraph.isQECLagrangeSolution_iff_mulVec.mp hsol
      have hpsi : coronaPsi H lam = lam / α := by
        rw [coronaPsi_eq_resolvent_div H hspec, ← coronaResolventVec_def,
          ← coronaResolventQuad_def]
      rw [hpsi] at hf_eq
      let s : ℝ := Real.sqrt β
      let ξ₀ : V₁ → ℝ := s⁻¹ • f
      let ξ : V₂ → V₁ → ℝ := fun i ↦ (lam * r i) • ξ₀
      let mu : ℝ := α * s⁻¹ * eta
      have hsum_ξ₀ : ∑ x : V₁, ξ₀ x = 0 := by
        simp [ξ₀, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf_sum]
      refine ⟨ξ₀, ξ, mu, ?_⟩
      rw [isCoronaReducedLagrange_iff, isCoronaReducedLagrange_eq12_iff_adjMatrix]
      refine ⟨?_, fun x ↦ ?_, ?_, ?_⟩
      · have hD_sum : ∑ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) =
            (lam * coronaResolventQuad H lam) • ((G.distanceMatrix ℝ) *ᵥ ξ₀) := by
          have hterm : ∀ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) =
              (lam * r i) • ((G.distanceMatrix ℝ) *ᵥ ξ₀) := fun i ↦ Matrix.mulVec_smul _ _ _
          simp_rw [hterm, ← Finset.sum_smul, ← Finset.mul_sum, hr_sum]
        rw [hsum_ξ₀, zero_smul, sub_zero, hD_sum]
        have hDξ₀ : (G.distanceMatrix ℝ) *ᵥ ξ₀ = s⁻¹ • ((G.distanceMatrix ℝ) *ᵥ f) :=
          Matrix.mulVec_smul _ _ _
        rw [hDξ₀]
        ext x
        have hx := congrFun hf_eq x
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hx
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one, ξ₀, mu]
        have hident : s⁻¹ * ((G.distanceMatrix ℝ) *ᵥ f) x - lam * (s⁻¹ * f x) +
            lam * coronaResolventQuad H lam * (s⁻¹ * ((G.distanceMatrix ℝ) *ᵥ f) x) =
            α * s⁻¹ * (((G.distanceMatrix ℝ) *ᵥ f) x - lam / α * f x) := by
          field_simp [hα_ne]
          dsimp [α]
          ring
        rw [hident, hx]
        ring
      · have hvec : (fun j : V₂ ↦ ξ j x) = (lam * ξ₀ x) • r := by
          ext j; simp [ξ]; ring
        rw [hvec, Matrix.mulVec_smul, hMr]
      · rw [hsum_ξ₀, zero_add]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [ξ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_ξ₀]
      · have hsq0 : ∑ x : V₁, ξ₀ x ^ 2 = β⁻¹ := by
          have h1 : ∑ x : V₁, ξ₀ x ^ 2 = s⁻¹ ^ 2 * ∑ x : V₁, f x ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by simp [ξ₀]; ring
          rw [h1, hf_sq, mul_one, inv_pow, Real.sq_sqrt hβ_pos.le]
        have hsqi : ∑ i : V₂, ∑ x : V₁, (ξ i x) ^ 2 =
            lam ^ 2 * (∑ i : V₂, (r i) ^ 2) * β⁻¹ := by
          calc
            ∑ i : V₂, ∑ x : V₁, (ξ i x) ^ 2
              = ∑ i : V₂, (lam ^ 2 * (r i) ^ 2) * β⁻¹ :=
                  Finset.sum_congr rfl fun i _ ↦ by
                    rw [← hsq0, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun x _ ↦ by simp [ξ]; ring
            _ = lam ^ 2 * (∑ i : V₂, (r i) ^ 2) * β⁻¹ := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [hsq0, hsqi]
        have htot : β⁻¹ + lam ^ 2 * (∑ i : V₂, (r i) ^ 2) * β⁻¹ = β * β⁻¹ := by
          dsimp [β]; ring
        rw [htot, mul_inv_cancel₀ hβ_pos.ne']

/-- Every element of `(G.corona H).qecLagrangeSpectrum ∩ coronaGamma1Set H` is bounded above by
`coronaPsiInv H G.qec`. -/
theorem le_coronaPsiInv_qec_of_mem_gamma1 {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected) {lam : ℝ}
    (hspec : lam ∈ (G.corona H).qecLagrangeSpectrum) (hlam : lam ∈ coronaGamma1Set H) :
    lam ≤ coronaPsiInv H G.qec := by
  obtain ⟨hlam0, _⟩ := mem_coronaGamma1Set_iff.mp hlam
  rcases (mem_qecLagrangeSpectrum_corona_of_mem_gamma1_iff H hG hlam).mp hspec with
    hQ0 | ⟨_, hpsi_mem⟩
  · by_contra hgt
    push Not at hgt
    have hpole : coronaPsiPole H < lam := (coronaPsiPole_lt_coronaPsiInv H G.qec).trans hgt
    by_cases heq : lam = coronaPsiMaxZero H
    · subst heq
      have hpos : 0 < coronaPsiMaxZero H := (coronaPsiMaxZero_nonneg H).lt_of_ne' hlam0
      exact (coronaPsiDenomPoly_pos_of_gt_pole H (Or.inl hpos) (coronaPsiPole_lt_maxZero H)).ne' hQ0
    · exact coronaPsiDenomPoly_ne_zero_of_gt_pole_ne_maxZero H hpole heq hQ0
  · have hpsi_le : coronaPsi H lam ≤ G.qec := G.isGreatest_qecLagrangeSpectrum.2 hpsi_mem
    by_contra hgt
    push Not at hgt
    have hinv_pole := coronaPsiPole_lt_coronaPsiInv H G.qec
    have hlt := strictMonoOn_coronaPsi_Ioi_pole H hinv_pole (hinv_pole.trans hgt) hgt
    rw [coronaPsi_coronaPsiInv] at hlt
    linarith

/-- When `coronaPsiInv H G.qec ∈ coronaGamma1Set H`, `coronaPsiInv H G.qec` is the greatest
element of `(G.corona H).qecLagrangeSpectrum ∩ coronaGamma1Set H`. -/
theorem isGreatest_gamma1_inter_qecLagrangeSpectrum {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected)
    (hmem : coronaPsiInv H G.qec ∈ coronaGamma1Set H) :
    IsGreatest ((G.corona H).qecLagrangeSpectrum ∩ coronaGamma1Set H) (coronaPsiInv H G.qec) := by
  refine ⟨⟨?_, hmem⟩, fun lam hlam ↦ le_coronaPsiInv_qec_of_mem_gamma1 hG hlam.1 hlam.2⟩
  obtain ⟨h0, _⟩ := mem_coronaGamma1Set_iff.mp hmem
  rw [mem_qecLagrangeSpectrum_corona_of_mem_gamma1_iff H hG hmem]
  right
  refine ⟨?_, ?_⟩
  · by_cases heq : coronaPsiInv H G.qec = coronaPsiMaxZero H
    · rw [heq] at h0 ⊢
      have hpos : 0 < coronaPsiMaxZero H := (coronaPsiMaxZero_nonneg H).lt_of_ne' h0
      exact (coronaPsiDenomPoly_pos_of_gt_pole H (Or.inl hpos) (coronaPsiPole_lt_maxZero H)).ne'
    · exact coronaPsiDenomPoly_ne_zero_of_gt_pole_ne_maxZero H
        (coronaPsiPole_lt_coronaPsiInv H G.qec) heq
  · rw [coronaPsi_coronaPsiInv]
    exact G.isGreatest_qecLagrangeSpectrum.1

end Gamma1Characterization

/-! ### 2. Shifted-Eigenvalue Region (`Γ₃`) Characterization -/

section Gamma3Characterization

/-- **Sharp `Γ₃` QEC Lagrange characterization**: for a finite connected graph `G`, finite graph
`H`, and `λ ∈ coronaGamma3Set H`, `λ` belongs to `(G.corona H).qecLagrangeSpectrum` if and only if
either `ker(A_H + (2 + λ) I)` contains a nonzero zero-sum vector or `(0 : ℝ)` belongs to
`G.qecLagrangeSpectrum`. -/
theorem mem_qecLagrangeSpectrum_corona_of_mem_gamma3_iff {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    (hG : G.Connected) {lam : ℝ} (hlam : lam ∈ coronaGamma3Set H) :
    lam ∈ (G.corona H).qecLagrangeSpectrum ↔
      (∃ x : V₂ → ℝ, x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0) ∨
        (0 : ℝ) ∈ G.qecLagrangeSpectrum := by
  classical
  obtain ⟨hspec, hlam0⟩ := mem_coronaGamma3Set_iff.mp hlam
  rw [mem_qecLagrangeSpectrum_corona_iff H hG]
  let M : Matrix V₂ V₂ ℝ := (H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)
  have hM_eq : shiftedAdj H (2 + lam) = M := shiftedAdj_def H (2 + lam)
  constructor
  · rintro ⟨ξ₀, ξ, mu, hred⟩
    by_cases hker : ∃ x : V₂ → ℝ, x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0
    · exact Or.inl hker
    · right
      have hkerM : ¬ ∃ x : V₂ → ℝ, x ≠ 0 ∧ M *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0 := by
        rwa [← hM_eq]
      have hnot_one : ¬ ∃ y : V₂ → ℝ, M *ᵥ y = 1 :=
        not_exists_shiftedAdj_mulVec_eq_one_of_ker_inter_ortho_eq_bot H hspec hkerM
      rw [isCoronaReducedLagrange_iff, isCoronaReducedLagrange_eq12_iff_adjMatrix] at hred
      obtain ⟨h11, h12, h13, h14⟩ := hred
      have h12M : ∀ x : V₁, M *ᵥ (fun j ↦ ξ j x) = (lam * ξ₀ x) • (1 : V₂ → ℝ) := h12
      have hsum_ξ₀ : ∑ v : V₁, ξ₀ v = 0 := by
        let x : V₂ → ℝ := fun j ↦ ∑ v : V₁, ξ j v
        have hMx : M *ᵥ x = (lam * ∑ v : V₁, ξ₀ v) • (1 : V₂ → ℝ) := by
          have hx_sum : x = ∑ v : V₁, fun j ↦ ξ j v := by ext j; simp [x]
          rw [hx_sum, Matrix.mulVec_sum]
          simp_rw [h12M, ← Finset.sum_smul, ← Finset.mul_sum]
        by_contra hne
        have hc : lam * ∑ v : V₁, ξ₀ v ≠ 0 := mul_ne_zero hlam0 hne
        refine hnot_one ⟨(lam * ∑ v : V₁, ξ₀ v)⁻¹ • x, ?_⟩
        rw [Matrix.mulVec_smul, hMx, smul_smul, inv_mul_cancel₀ hc, one_smul]
      have hξ₀_zero : ξ₀ = 0 := by
        let y : V₂ → ℝ := fun j ↦ ∑ v : V₁, ξ j v * ξ₀ v
        have hMy : M *ᵥ y = (lam * ∑ v : V₁, ξ₀ v ^ 2) • (1 : V₂ → ℝ) := by
          have hy_sum : y = ∑ v : V₁, ξ₀ v • fun j ↦ ξ j v := by
            ext j; simp [y, mul_comm]
          rw [hy_sum, Matrix.mulVec_sum]
          have hterm : ∀ v : V₁, M *ᵥ (ξ₀ v • fun j ↦ ξ j v) =
              (lam * ξ₀ v ^ 2) • (1 : V₂ → ℝ) := fun v ↦ by
            rw [Matrix.mulVec_smul, h12M v, smul_smul]
            congr 1; ring
          simp_rw [hterm, ← Finset.sum_smul, ← Finset.mul_sum]
        have hsq0 : ∑ v : V₁, ξ₀ v ^ 2 = 0 := by
          by_contra hne
          have hc : lam * ∑ v : V₁, ξ₀ v ^ 2 ≠ 0 := mul_ne_zero hlam0 hne
          refine hnot_one ⟨(lam * ∑ v : V₁, ξ₀ v ^ 2)⁻¹ • y, ?_⟩
          rw [Matrix.mulVec_smul, hMy, smul_smul, inv_mul_cancel₀ hc, one_smul]
        ext v
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ sq_nonneg (ξ₀ u)).mp
          hsq0 v (Finset.mem_univ v))
      have hξ_ker : ∀ v : V₁, ∀ i : V₂, (M *ᵥ (fun j ↦ ξ j v)) i = 0 := fun v i ↦ by
        have hv := congrFun (h12M v) i
        simp only [hξ₀_zero, Pi.zero_apply, mul_zero, Pi.smul_apply, smul_eq_mul, zero_mul] at hv
        exact hv
      obtain ⟨x₀, u, hx₀_norm, _, hx₀_sum, hξ_eq⟩ :=
        exists_smul_of_shiftedAdj_mulVec_eq_zero_of_ker_inter_ortho_eq_bot H hspec hkerM hξ_ker
      have hx₀_sq : ∑ i : V₂, (x₀ i) ^ 2 = 1 := by simpa only [dotProduct, sq] using hx₀_norm
      have hu_sum : ∑ v : V₁, u v = 0 := by
        rw [hsum_ξ₀, zero_add] at h13
        have h13' : (∑ i : V₂, x₀ i) * (∑ v : V₁, u v) = 0 := by
          rw [Finset.sum_mul]
          convert h13 using 1
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [hξ_eq i]; simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact (mul_eq_zero.mp h13').resolve_left hx₀_sum
      have hu_sq : ∑ v : V₁, u v ^ 2 = 1 := by
        have h0_sq : ∑ x : V₁, ξ₀ x ^ 2 = 0 := by simp [hξ₀_zero]
        rw [h0_sq, zero_add] at h14
        have h14' : (∑ i : V₂, (x₀ i) ^ 2) * (∑ v : V₁, u v ^ 2) = 1 := by
          rw [Finset.sum_mul]
          convert h14 using 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hξ_eq i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring
        rwa [hx₀_sq, one_mul] at h14'
      have hDu : (G.distanceMatrix ℝ) *ᵥ u = ((mu / ∑ i : V₂, x₀ i) / 2) • (1 : V₁ → ℝ) := by
        rw [hξ₀_zero] at h11
        have hsum_D : ∑ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) =
            (∑ i : V₂, x₀ i) • ((G.distanceMatrix ℝ) *ᵥ u) := by
          have hterm : ∀ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) =
              x₀ i • ((G.distanceMatrix ℝ) *ᵥ u) := fun i ↦ by
            rw [hξ_eq i, Matrix.mulVec_smul]
          simp_rw [hterm, ← Finset.sum_smul]
        rw [hsum_D] at h11
        ext v
        have hv := congrFun h11 v
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Matrix.mulVec_zero,
          Finset.sum_const_zero, zero_smul, Pi.one_apply, smul_eq_mul, mul_one, sub_zero] at hv
        simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        refine eq_div_of_mul_eq two_ne_zero (eq_div_of_mul_eq hx₀_sum ?_)
        linarith
      exact ⟨u, mu / ∑ i : V₂, x₀ i,
        SimpleGraph.isQECLagrangeSolution_iff_mulVec.mpr
          ⟨by simp [hDu], hu_sum, hu_sq⟩⟩
  · rintro (⟨x, hx0, hx_ker, hx_sum⟩ | ⟨u, eta, hsol⟩)
    · have : Nonempty V₁ := hG.nonempty
      have hcard_pos : (0 : ℝ) < Fintype.card V₁ := Nat.cast_pos.mpr Fintype.card_pos
      have hx_sq_pos : 0 < ∑ i : V₂, (x i) ^ 2 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ i₀))
      let S : ℝ := (Fintype.card V₁ : ℝ) * ∑ i : V₂, (x i) ^ 2
      have hS_pos : 0 < S := mul_pos hcard_pos hx_sq_pos
      let c : ℝ := (Real.sqrt S)⁻¹
      let x' : V₂ → ℝ := c • x
      have hx'_ker : M *ᵥ x' = 0 := by
        dsimp [x']
        rw [← hM_eq, Matrix.mulVec_smul, hx_ker, smul_zero]
      have hx'_sum : ∑ i : V₂, x' i = 0 := by
        simp [x', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx_sum]
      refine ⟨0, fun i ↦ (x' i) • (1 : V₁ → ℝ), 0, ?_⟩
      rw [isCoronaReducedLagrange_iff, isCoronaReducedLagrange_eq12_iff_adjMatrix]
      refine ⟨?_, fun v ↦ ?_, ?_, ?_⟩
      · have hterm : ∀ i : V₂, (G.distanceMatrix ℝ) *ᵥ ((x' i) • (1 : V₁ → ℝ)) =
            (x' i) • ((G.distanceMatrix ℝ) *ᵥ (1 : V₁ → ℝ)) := fun i ↦ Matrix.mulVec_smul _ _ _
        simp_rw [hterm, ← Finset.sum_smul, hx'_sum, zero_smul]
        ext v
        simp [Matrix.mulVec_zero]
      · simp only [Pi.zero_apply, mul_zero, zero_smul, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one]
        exact hx'_ker
      · simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, Pi.smul_apply, Pi.one_apply,
          smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.mul_sum, hx'_sum, mul_zero]
      · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, zero_add, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hsq : (∑ i : V₂, (x' i) ^ 2) * (Fintype.card V₁ : ℝ) = c ^ 2 * S := by
          dsimp [x', S]
          simp only [mul_pow, ← Finset.mul_sum]
          ring
        rw [← Finset.mul_sum, mul_comm (Fintype.card V₁ : ℝ), hsq]
        dsimp [c]
        rw [inv_pow, Real.sq_sqrt hS_pos.le, inv_mul_cancel₀ hS_pos.ne']
    · obtain ⟨hu_eq, hu_sum, hu_sq⟩ := SimpleGraph.isQECLagrangeSolution_iff_mulVec.mp hsol
      simp only [zero_smul, sub_zero] at hu_eq
      rw [adjSpectrum_def] at hspec
      obtain ⟨w, hw0, hw⟩ := hspec
      have hw_sq_pos : 0 < ∑ i : V₂, (w i) ^ 2 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ i₀))
      let r_w : ℝ := (Real.sqrt (∑ i : V₂, (w i) ^ 2))⁻¹
      let w' : V₂ → ℝ := r_w • w
      have hw'_sq : ∑ i : V₂, (w' i) ^ 2 = 1 := by
        have h1 : ∑ i : V₂, (w' i) ^ 2 = r_w ^ 2 * ∑ i : V₂, (w i) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [w']; ring
        rw [h1, inv_pow, Real.sq_sqrt hw_sq_pos.le, inv_mul_cancel₀ hw_sq_pos.ne']
      have hw'_ker : M *ᵥ w' = 0 := by
        dsimp [w', M]
        rw [Matrix.mulVec_smul, Matrix.add_mulVec, hw, Matrix.smul_mulVec, Matrix.one_mulVec]
        ext i
        simp only [Pi.zero_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      refine ⟨0, fun i ↦ (w' i) • u, (∑ i : V₂, w' i) * eta, ?_⟩
      rw [isCoronaReducedLagrange_iff, isCoronaReducedLagrange_eq12_iff_adjMatrix]
      refine ⟨?_, fun v ↦ ?_, ?_, ?_⟩
      · have hterm : ∀ i : V₂, (G.distanceMatrix ℝ) *ᵥ ((w' i) • u) =
            (w' i) • ((eta / 2) • (1 : V₁ → ℝ)) := fun i ↦ by
          rw [Matrix.mulVec_smul, hu_eq]
        simp_rw [hterm, ← Finset.sum_smul, smul_smul, mul_div_assoc]
        ext v
        simp [Matrix.mulVec_zero]
      · have hvec : (fun j : V₂ ↦ ((w' j) • u) v) = (u v) • w' := by
          ext j; simp [mul_comm]
        rw [hvec, Matrix.mulVec_smul, hw'_ker, smul_zero, Pi.zero_apply, mul_zero, zero_smul]
      · simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu_sum]
      · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, zero_add]
        have hterm : ∀ i : V₂, ∑ x : V₁, ((w' i • u) x) ^ 2 = (w' i) ^ 2 := fun i ↦ by
          have h1 : ∑ x : V₁, ((w' i • u) x) ^ 2 = (w' i) ^ 2 * ∑ x : V₁, u x ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring
          rw [h1, hu_sq, mul_one]
        simp_rw [hterm, hw'_sq]

/-- When `(0 : ℝ) ∉ G.qecLagrangeSpectrum`, `λ ∈ coronaGamma3Set H` belongs to
`(G.corona H).qecLagrangeSpectrum` if and only if `ker(A_H + (2 + λ) I)` contains a nonzero
zero-sum vector. -/
theorem mem_qecLagrangeSpectrum_corona_gamma3_iff_of_zero_not_mem {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (h0 : (0 : ℝ) ∉ G.qecLagrangeSpectrum) {lam : ℝ}
    (hlam : lam ∈ coronaGamma3Set H) :
    lam ∈ (G.corona H).qecLagrangeSpectrum ↔
      ∃ x : V₂ → ℝ, x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0 := by
  rw [mem_qecLagrangeSpectrum_corona_of_mem_gamma3_iff H hG hlam]
  exact or_iff_left h0

/-- When `G.qec < 0`, `(0 : ℝ) ∉ G.qecLagrangeSpectrum`, so `λ ∈ coronaGamma3Set H` belongs to
`(G.corona H).qecLagrangeSpectrum` if and only if `ker(A_H + (2 + λ) I)` contains a nonzero
zero-sum vector. -/
theorem mem_qecLagrangeSpectrum_corona_gamma3_iff_of_qec_neg {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hqec : G.qec < 0) {lam : ℝ} (hlam : lam ∈ coronaGamma3Set H) :
    lam ∈ (G.corona H).qecLagrangeSpectrum ↔
      ∃ x : V₂ → ℝ, x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0 :=
  mem_qecLagrangeSpectrum_corona_gamma3_iff_of_zero_not_mem hG
    (fun h0 ↦ hqec.not_ge (G.isGreatest_qecLagrangeSpectrum.2 h0)) hlam

end Gamma3Characterization

end Papers.arxiv_2603_14962
