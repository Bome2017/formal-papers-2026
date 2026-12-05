module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Papers.arxiv_2609_18865.Models

import PaperLib.Analysis.OperatorAlgebraClassification.QwepTsirelson
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Halmos Binary Dilation and Equivalence of Quantum Correlation Models

Halmos `2 × 2` block projection dilation of binary POVMs, commuting
binary-POVM dilation on separate ancillas (Remark L910–920), equivalence between finite-dimensional
mixed-state binary POVM correlations and projective tensor correlations
(`MixedPOVMCorrelations = FiniteTensorCorrelations`), and the limit inclusion
$C_{qa} \subseteq C_{qc}$.

## Main declarations

* `Papers.arxiv_2609_18865.halmosBinaryDilation`,
  `Papers.arxiv_2609_18865.isStarProjection_halmosBinaryDilation`,
  `Papers.arxiv_2609_18865.compression_halmosBinaryDilation`:
  Halmos `2 × 2` block projection dilation of a positive contraction `0 ≤ E ≤ 1`.
* `Papers.arxiv_2609_18865.commute_halmosBinaryDilation_separate_ancillas`,
  `Papers.arxiv_2609_18865.mem_commutingOperatorCorrelations_of_commutingBinaryPOVM`:
  simultaneous commuting dilation of commuting binary POVMs on separate `2`-dimensional ancillas.
* `Papers.arxiv_2609_18865.finiteTensorCorrelations_subset_mixedPOVMCorrelations`,
  `Papers.arxiv_2609_18865.mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations`,
  `Papers.arxiv_2609_18865.approxTensorCorrelations_subset_cqc`:
  equivalence of mixed-state binary POVM and projective tensor correlations, and $C_{qa} \subseteq
  C_{qc}$.

## Source correspondence

* `prl-Nonsemialgebraicity.tex`, , , Remark
  (L910–920).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace NNReal Topology
open CStarAlgebra Set

namespace Papers.arxiv_2609_18865

section HalmosDilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Halmos `2 × 2` block projection dilation of a positive contraction `E : H →L[ℂ] H`
(`supp:eq:dilation`):
`Ê = [[E, √(E(1 - E))], [√(E(1 - E)), 1 - E]]` on `WithLp 2 (H × H)`. -/
def halmosBinaryDilation (E : H →L[ℂ] H) :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  ContinuousLinearMap.blockOp E (CFC.sqrt (E * (1 - E))) (CFC.sqrt (E * (1 - E))) (1 - E)

/-- Definitional formula for `halmosBinaryDilation`. -/
theorem halmosBinaryDilation_def (E : H →L[ℂ] H) :
    halmosBinaryDilation E =
      ContinuousLinearMap.blockOp E (CFC.sqrt (E * (1 - E))) (CFC.sqrt (E * (1 - E))) (1 - E) :=
  by rfl

private lemma adjoint_mul_self_nonneg (T : H →L[ℂ] H) : 0 ≤ T.adjoint * T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have h1 : ⟪(T.adjoint * T) v, v⟫_ℂ = ((‖T v‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪T.adjoint (T v), v⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [h1]
  exact ⟨by rw [RCLike.re_to_complex, Complex.ofReal_re],
    by rw [RCLike.re_to_complex, Complex.ofReal_re]; positivity⟩

private lemma commute_sqrt_of_commute {A B : H →L[ℂ] H} (hAB : Commute A B) :
    Commute (CFC.sqrt A) B := by
  simpa [CFC.sqrt] using hAB.cfcₙ_nnreal NNReal.sqrt

private lemma nonneg_mul_one_sub {E : H →L[ℂ] H} (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    0 ≤ E * (1 - E) := by
  have h1 : 0 ≤ 1 - E := sub_nonneg.mpr hE1
  have hcomm : Commute E (1 - E) := Commute.sub_right (Commute.one_right E) rfl
  have h1c : Commute (CFC.sqrt E) (1 - E) := commute_sqrt_of_commute hcomm
  have hcs : Commute (CFC.sqrt E) (CFC.sqrt (1 - E)) :=
    (commute_sqrt_of_commute h1c.symm).symm
  have hfac : E * (1 - E) =
      (CFC.sqrt E * CFC.sqrt (1 - E)).adjoint * (CFC.sqrt E * CFC.sqrt (1 - E)) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul,
      (CFC.sqrt_nonneg (1 - E)).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg E).isSelfAdjoint.star_eq]
    calc E * (1 - E)
        = (CFC.sqrt E * CFC.sqrt E) * (CFC.sqrt (1 - E) * CFC.sqrt (1 - E)) := by
            rw [CFC.sqrt_mul_sqrt_self E hE0, CFC.sqrt_mul_sqrt_self (1 - E) h1]
      _ = CFC.sqrt E * (CFC.sqrt E * CFC.sqrt (1 - E)) * CFC.sqrt (1 - E) := by
            simp only [mul_assoc]
      _ = CFC.sqrt E * (CFC.sqrt (1 - E) * CFC.sqrt E) * CFC.sqrt (1 - E) := by
            rw [hcs.eq]
      _ = (CFC.sqrt E * CFC.sqrt (1 - E)) * (CFC.sqrt E * CFC.sqrt (1 - E)) := by
            simp only [mul_assoc]
      _ = (CFC.sqrt (1 - E) * CFC.sqrt E) * (CFC.sqrt E * CFC.sqrt (1 - E)) := by
            rw [hcs.eq]
  rw [hfac]
  exact adjoint_mul_self_nonneg _

/-- For every positive contraction `0 ≤ E ≤ 1`, `halmosBinaryDilation E` is an orthogonal
projection (`IsStarProjection`). -/
theorem isStarProjection_halmosBinaryDilation {E : H →L[ℂ] H} (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    IsStarProjection (halmosBinaryDilation E) := by
  set S : H →L[ℂ] H := CFC.sqrt (E * (1 - E))
  have hprod_nn : 0 ≤ E * (1 - E) := nonneg_mul_one_sub hE0 hE1
  have hS_sq : S * S = E * (1 - E) := CFC.sqrt_mul_sqrt_self (E * (1 - E)) hprod_nn
  have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg (E * (1 - E))).isSelfAdjoint
  have hcomm_E_prod : Commute (E * (1 - E)) E := by
    change E * (1 - E) * E = E * (E * (1 - E))
    noncomm_ring
  have hcomm_SE : Commute S E := commute_sqrt_of_commute hcomm_E_prod
  refine ⟨?_, ?_⟩
  · change halmosBinaryDilation E * halmosBinaryDilation E = halmosBinaryDilation E
    rw [halmosBinaryDilation_def, ContinuousLinearMap.blockOp_mul_blockOp,
      ContinuousLinearMap.blockOp_eq_iff]
    change (E * E + S * S = E) ∧ (E * S + S * (1 - E) = S) ∧
      (S * E + (1 - E) * S = S) ∧ (S * S + (1 - E) * (1 - E) = 1 - E)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hS_sq]; noncomm_ring
    · rw [hcomm_SE.symm.eq]; noncomm_ring
    · rw [hcomm_SE.eq]; noncomm_ring
    · rw [hS_sq]; noncomm_ring
  · rw [halmosBinaryDilation_def, ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
    exact ⟨hE0.isSelfAdjoint, (sub_nonneg.mpr hE1).isSelfAdjoint, hS_sa.adjoint_eq.symm⟩

/-- Compression of `halmosBinaryDilation E` along the isometry `v ↦ (v, 0)` recovers `E`
(`J* Ê J = E`, `supp:eq:dilation`). -/
@[simp]
theorem compression_halmosBinaryDilation (E : H →L[ℂ] H) :
    WithLp.fstL 2 ℂ H H ∘L halmosBinaryDilation E ∘L WithLp.inlL 2 ℂ H H = E := by
  exact ContinuousLinearMap.blockEntry11_blockOp E _ _ _

/-- If `E` and `G` are positive contractions that commute, then the corresponding dilated
operators on separate `2`-dimensional ancillas commute (Remark L910–920). -/
theorem commute_halmosBinaryDilation_separate_ancillas {E G : H →L[ℂ] H}
    (hcomm : Commute E G) :
    let Ahat : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) →L[ℂ]
        WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) :=
      ContinuousLinearMap.blockOp (halmosBinaryDilation E) 0 0 (halmosBinaryDilation E)
    let SG : H →L[ℂ] H := CFC.sqrt (G * (1 - G))
    let liftG (T : H →L[ℂ] H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      ContinuousLinearMap.blockOp T 0 0 T
    let Bhat : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) →L[ℂ]
        WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) :=
      ContinuousLinearMap.blockOp (liftG G) (liftG SG) (liftG SG) (liftG (1 - G))
    Commute Ahat Bhat := by
  intro Ahat SG liftG Bhat
  set SE : H →L[ℂ] H := CFC.sqrt (E * (1 - E))
  have hcomm_prodE_G : Commute (E * (1 - E)) G :=
    hcomm.mul_left (Commute.sub_left (Commute.one_left G) hcomm)
  have hcomm_SE_G : Commute SE G := commute_sqrt_of_commute hcomm_prodE_G
  have hcomm_prodG_E : Commute (G * (1 - G)) E :=
    hcomm.symm.mul_left (Commute.sub_left (Commute.one_left E) hcomm.symm)
  have hcomm_SG_E : Commute SG E := commute_sqrt_of_commute hcomm_prodG_E
  have hcomm_prodG_SE : Commute (G * (1 - G)) SE :=
    hcomm_SE_G.symm.mul_left (Commute.sub_left (Commute.one_left SE) hcomm_SE_G.symm)
  have hcomm_SG_SE : Commute SG SE := commute_sqrt_of_commute hcomm_prodG_SE
  have hcomm_lift (T : H →L[ℂ] H) (hTE : Commute E T) (hTSE : Commute SE T) :
      halmosBinaryDilation E * liftG T = liftG T * halmosBinaryDilation E := by
    rw [halmosBinaryDilation_def]
    dsimp only [liftG]
    rw [ContinuousLinearMap.blockOp_mul_blockOp, ContinuousLinearMap.blockOp_mul_blockOp,
      ContinuousLinearMap.blockOp_eq_iff]
    change (E * T + SE * 0 = T * E + 0 * SE) ∧ (E * 0 + SE * T = T * SE + 0 * (1 - E)) ∧
      (SE * T + (1 - E) * 0 = 0 * E + T * SE) ∧ (SE * 0 + (1 - E) * T = 0 * SE + T * (1 - E))
    refine ⟨by simp [hTE.eq], by simp [hTSE.eq], by simp [hTSE.eq], ?_⟩
    simp only [mul_zero, zero_mul, zero_add, sub_mul, mul_sub, one_mul, mul_one, hTE.eq]
  have h1 : halmosBinaryDilation E * liftG G = liftG G * halmosBinaryDilation E :=
    hcomm_lift G hcomm hcomm_SE_G
  have h2 : halmosBinaryDilation E * liftG SG = liftG SG * halmosBinaryDilation E :=
    hcomm_lift SG hcomm_SG_E.symm hcomm_SG_SE.symm
  have h3 : halmosBinaryDilation E * liftG (1 - G) = liftG (1 - G) * halmosBinaryDilation E :=
    hcomm_lift (1 - G) (Commute.sub_right (Commute.one_right E) hcomm)
      (Commute.sub_right (Commute.one_right SE) hcomm_SE_G)
  change Ahat * Bhat = Bhat * Ahat
  dsimp only [Ahat, Bhat]
  rw [ContinuousLinearMap.blockOp_mul_blockOp, ContinuousLinearMap.blockOp_mul_blockOp,
    ContinuousLinearMap.blockOp_eq_iff]
  change (halmosBinaryDilation E * liftG G + 0 * liftG SG =
      liftG G * halmosBinaryDilation E + liftG SG * 0) ∧
    (halmosBinaryDilation E * liftG SG + 0 * liftG (1 - G) =
      liftG G * 0 + liftG SG * halmosBinaryDilation E) ∧
    (0 * liftG G + halmosBinaryDilation E * liftG SG =
      liftG SG * halmosBinaryDilation E + liftG (1 - G) * 0) ∧
    (0 * liftG SG + halmosBinaryDilation E * liftG (1 - G) =
      liftG SG * 0 + liftG (1 - G) * halmosBinaryDilation E)
  exact ⟨by simp [h1], by simp [h2], by simp [h2], by simp [h3]⟩

end HalmosDilation

private lemma isCompletePVMSystem_binary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Z : Type*} (P : Z → H →L[ℂ] H) (hP : ∀ z, IsStarProjection (P z)) :
    IsCompletePVMSystem H (fun z (a : Output2) ↦ if a = 1 then P z else 1 - P z) := by
  refine ⟨fun z a ↦ ?_, fun z a₁ a₂ hne ↦ ?_, fun z ↦ ?_⟩
  · fin_cases a
    · exact (hP z).one_sub
    · exact hP z
  · fin_cases a₁ <;> fin_cases a₂
    · exact (hne rfl).elim
    · simp [(hP z).isIdempotentElem.eq, sub_mul]
    · simp [(hP z).isIdempotentElem.eq, mul_sub]
    · exact (hne rfl).elim
  · simp [Fin.sum_univ_two]

/-- Every binary correlation generated by commuting positive contractions (binary POVMs)
`0 ≤ E_i ≤ 1`, `0 ≤ G_j ≤ 1` with `E_i G_j = G_j E_i` on an arbitrary complex Hilbert space `H`
lies in `CommutingOperatorCorrelations` (Remark L910–920). -/
theorem mem_commutingOperatorCorrelations_of_commutingBinaryPOVM {X Y : Type*}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : X → H →L[ℂ] H) (G : Y → H →L[ℂ] H) (ψ : H)
    (hE0 : ∀ x, 0 ≤ E x) (hE1 : ∀ x, E x ≤ 1)
    (hG0 : ∀ y, 0 ≤ G y) (hG1 : ∀ y, G y ≤ 1)
    (hcomm : ∀ x y, E x * G y = G y * E x) (hψ : ‖ψ‖ = 1) :
    (fun x y (a b : Output2) ↦
      (⟪ψ, ((if a = 1 then E x else 1 - E x) * (if b = 1 then G y else 1 - G y)) ψ⟫_ℂ).re) ∈
      CommutingOperatorCorrelations X Y Output2 Output2 := by
  let H1 := WithLp 2 (H × H)
  let H2 := WithLp 2 (H1 × H1)
  let liftG (T : H →L[ℂ] H) : H1 →L[ℂ] H1 := ContinuousLinearMap.blockOp T 0 0 T
  let Ahat (x : X) : H2 →L[ℂ] H2 :=
    ContinuousLinearMap.blockOp (halmosBinaryDilation (E x)) 0 0 (halmosBinaryDilation (E x))
  let Bhat (y : Y) : H2 →L[ℂ] H2 :=
    ContinuousLinearMap.blockOp (liftG (G y)) (liftG (CFC.sqrt (G y * (1 - G y))))
      (liftG (CFC.sqrt (G y * (1 - G y)))) (liftG (1 - G y))
  let Ehat : X → Output2 → H2 →L[ℂ] H2 := fun x a ↦ if a = 1 then Ahat x else 1 - Ahat x
  let Fhat : Y → Output2 → H2 →L[ℂ] H2 := fun y b ↦ if b = 1 then Bhat y else 1 - Bhat y
  let ψ2 : H2 := WithLp.inlL 2 ℂ H1 H1 (WithLp.inlL 2 ℂ H H ψ)
  have hAhat_proj (x : X) : IsStarProjection (Ahat x) := by
    have hP := isStarProjection_halmosBinaryDilation (hE0 x) (hE1 x)
    refine ⟨?_, ?_⟩
    · change Ahat x * Ahat x = Ahat x
      dsimp only [Ahat]
      rw [ContinuousLinearMap.blockOp_mul_blockOp, ContinuousLinearMap.blockOp_eq_iff]
      change (halmosBinaryDilation (E x) * halmosBinaryDilation (E x) + 0 = _) ∧
        (_ = (0 : H1 →L[ℂ] H1)) ∧ (_ = (0 : H1 →L[ℂ] H1)) ∧
        (0 + halmosBinaryDilation (E x) * halmosBinaryDilation (E x) = _)
      simp [hP.isIdempotentElem.eq]
    · dsimp only [Ahat]
      rw [ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
      exact ⟨hP.isSelfAdjoint, hP.isSelfAdjoint, by simp⟩
  have hlift_mul (T₁ T₂ : H →L[ℂ] H) : liftG T₁ * liftG T₂ = liftG (T₁ * T₂) := by
    dsimp only [liftG]
    rw [ContinuousLinearMap.blockOp_mul_blockOp]
    simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add]
    rfl
  have hlift_add (T₁ T₂ : H →L[ℂ] H) : liftG T₁ + liftG T₂ = liftG (T₁ + T₂) := by
    dsimp only [liftG]; rw [← ContinuousLinearMap.blockOp_add]; simp
  have hlift_sa {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) : IsSelfAdjoint (liftG T) :=
    (ContinuousLinearMap.isSelfAdjoint_blockOp_iff (A := T) (B := (0 : H →L[ℂ] H))
      (C := (0 : H →L[ℂ] H)) (D := T)).mpr ⟨hT, hT, by simp⟩
  have hBhat_proj (y : Y) : IsStarProjection (Bhat y) := by
    set S : H →L[ℂ] H := CFC.sqrt (G y * (1 - G y))
    have hprod_nn : 0 ≤ G y * (1 - G y) := nonneg_mul_one_sub (hG0 y) (hG1 y)
    have hS_sq : S * S = G y * (1 - G y) := CFC.sqrt_mul_sqrt_self _ hprod_nn
    have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg _).isSelfAdjoint
    have hcomm_G_prod : Commute (G y * (1 - G y)) (G y) := by
      change G y * (1 - G y) * G y = G y * (G y * (1 - G y)); noncomm_ring
    have hcomm_SG : Commute S (G y) := commute_sqrt_of_commute hcomm_G_prod
    refine ⟨?_, ?_⟩
    · change Bhat y * Bhat y = Bhat y
      dsimp only [Bhat]
      rw [ContinuousLinearMap.blockOp_mul_blockOp, ContinuousLinearMap.blockOp_eq_iff]
      change (liftG (G y) * liftG (G y) + liftG S * liftG S = liftG (G y)) ∧
        (liftG (G y) * liftG S + liftG S * liftG (1 - G y) = liftG S) ∧
        (liftG S * liftG (G y) + liftG (1 - G y) * liftG S = liftG S) ∧
        (liftG S * liftG S + liftG (1 - G y) * liftG (1 - G y) = liftG (1 - G y))
      simp only [hlift_mul, hlift_add, hS_sq]
      refine ⟨congrArg liftG (by noncomm_ring),
        congrArg liftG (by rw [hcomm_SG.symm.eq]; noncomm_ring),
        congrArg liftG (by rw [hcomm_SG.eq]; noncomm_ring),
        congrArg liftG (by noncomm_ring)⟩
    · dsimp only [Bhat]
      rw [ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
      exact ⟨hlift_sa (hG0 y).isSelfAdjoint, hlift_sa (sub_nonneg.mpr (hG1 y)).isSelfAdjoint,
        (hlift_sa hS_sa).adjoint_eq.symm⟩
  have hcomm_AB (x : X) (y : Y) : Commute (Ahat x) (Bhat y) :=
    commute_halmosBinaryDilation_separate_ancillas (hcomm x y)
  have hcomm_EF (x : X) (y : Y) (a b : Output2) : Ehat x a * Fhat y b = Fhat y b * Ehat x a := by
    dsimp only [Ehat, Fhat]
    split_ifs
    · exact (hcomm_AB x y).eq
    · exact (Commute.sub_right (Commute.one_right _) (hcomm_AB x y)).eq
    · exact (Commute.sub_left (Commute.one_left _) (hcomm_AB x y)).eq
    · exact (Commute.sub_left (Commute.one_left _)
        (Commute.sub_right (Commute.one_right _) (hcomm_AB x y))).eq
  have hψ2_norm : ‖ψ2‖ = 1 := by
    dsimp only [ψ2]
    rw [← WithLp.toContinuousLinearMap_inlLi, ← WithLp.toContinuousLinearMap_inlLi]
    change ‖WithLp.inlLi 2 ℂ H1 H1 (WithLp.inlLi 2 ℂ H H ψ)‖ = 1
    rw [(WithLp.inlLi 2 ℂ H1 H1).norm_map, (WithLp.inlLi 2 ℂ H H).norm_map, hψ]
  refine ⟨H2, inferInstance, inferInstance, inferInstance, Ehat, Fhat, ψ2,
    isCompletePVMSystem_binary Ahat hAhat_proj, isCompletePVMSystem_binary Bhat hBhat_proj,
    hcomm_EF, hψ2_norm, ?_⟩
  ext x y a b
  rw [pvmCorrelationTable_apply]
  congr 1
  have hcomp2 (M : H2 →L[ℂ] H2) : ⟪ψ2, M ψ2⟫_ℂ = ⟪ψ, M.blockEntry11.blockEntry11 ψ⟫_ℂ := by
    dsimp only [ψ2]
    rw [← ContinuousLinearMap.adjoint_inner_right, WithLp.adjoint_inlL,
      ← ContinuousLinearMap.adjoint_inner_right, WithLp.adjoint_inlL]
    rfl
  have hinner_AB (x : X) (y : Y) : ⟪ψ2, (Ahat x * Bhat y) ψ2⟫_ℂ = ⟪ψ, (E x * G y) ψ⟫_ℂ := by
    rw [hcomp2]
    have hmul : (Ahat x * Bhat y).blockEntry11 = halmosBinaryDilation (E x) * liftG (G y) := by
      dsimp only [Ahat, Bhat]
      rw [ContinuousLinearMap.blockOp_mul_blockOp, ContinuousLinearMap.blockEntry11_blockOp]
      simp; rfl
    have hmul2 : (halmosBinaryDilation (E x) * liftG (G y)).blockEntry11 = E x * G y := by
      rw [halmosBinaryDilation_def]; dsimp only [liftG]
      rw [ContinuousLinearMap.blockOp_mul_blockOp, ContinuousLinearMap.blockEntry11_blockOp]
      simp; rfl
    rw [hmul, hmul2]
  have hinner_A (x : X) : ⟪ψ2, Ahat x ψ2⟫_ℂ = ⟪ψ, E x ψ⟫_ℂ := by
    rw [hcomp2]; dsimp only [Ahat]
    rw [ContinuousLinearMap.blockEntry11_blockOp, halmosBinaryDilation_def,
      ContinuousLinearMap.blockEntry11_blockOp]
  have hinner_B (y : Y) : ⟪ψ2, Bhat y ψ2⟫_ℂ = ⟪ψ, G y ψ⟫_ℂ := by
    rw [hcomp2]; dsimp only [Bhat, liftG]
    rw [ContinuousLinearMap.blockEntry11_blockOp, ContinuousLinearMap.blockEntry11_blockOp]
  have hinner_one : ⟪ψ2, ψ2⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hψ2_norm, hψ]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.zero_ne_one, ↓reduceIte, Ehat, Fhat,
      mul_sub, sub_mul, one_mul, mul_one, sub_apply, one_apply_eq_self, inner_sub_right,
      hinner_one, hinner_A, hinner_B, hinner_AB]

/-- Every finite-dimensional tensor-product PVM correlation lies in `MixedPOVMCorrelations`. -/
theorem finiteTensorCorrelations_subset_mixedPOVMCorrelations (X Y A B : Type*)
    [Fintype A] [Fintype B] :
    FiniteTensorCorrelations X Y A B ⊆ MixedPOVMCorrelations X Y A B := by
  rintro p ⟨dA, dB, hdA, hdB, E, F, ξ, hE, hF, hξ, rfl⟩
  rw [mem_mixedPOVMCorrelations_iff]
  refine ⟨dA, dB, ?_⟩
  rw [mem_fixedDimQuantumCorrelations_iff]
  refine ⟨hdA, hdB, pureStateDensity ξ, E, F, isDensityOperatorCLM_pureStateDensity hξ,
    isFiniteDimPOVM_iff.mpr ⟨fun x a ↦ (hE.1 x a).nonneg, hE.2.2⟩,
    isFiniteDimPOVM_iff.mpr ⟨fun y b ↦ (hF.1 y b).nonneg, hF.2.2⟩,
    (povmCorrelationTable_pureStateDensity ξ E F).symm⟩

private lemma halmosBinaryDilation_finHilb {d : ℕ} {X : Type*}
    (E : X → Output2 → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (hE : IsFiniteDimPOVM E) :
    ∃ (Ehat : X → Output2 → EuclideanSpace ℂ (Fin (d + d)) →L[ℂ] EuclideanSpace ℂ (Fin (d + d)))
      (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d + d))),
      IsCompletePVMSystem (EuclideanSpace ℂ (Fin (d + d))) Ehat ∧
      ∀ x a, ι.toContinuousLinearMap.adjoint ∘L Ehat x a ∘L ι.toContinuousLinearMap = E x a := by
  rw [isFiniteDimPOVM_iff] at hE
  let eAdd : EuclideanSpace ℂ (Fin (d + d)) ≃ₗᵢ[ℂ]
      WithLp 2 (EuclideanSpace ℂ (Fin d) × EuclideanSpace ℂ (Fin d)) :=
    { toFun := fun v ↦ WithLp.toLp 2
        (WithLp.toLp 2 fun i ↦ v (Fin.castAdd d i), WithLp.toLp 2 fun j ↦ v (Fin.natAdd d j))
      invFun := fun p ↦ WithLp.toLp 2 <| Fin.addCases (fun i ↦ p.fst i) (fun j ↦ p.snd j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
      right_inv := fun p ↦ by apply WithLp.ofLp_injective 2; ext i <;> simp
      norm_map' := fun v ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(WithLp.toLp 2 fun i ↦ v (Fin.castAdd d i) : EuclideanSpace ℂ (Fin d))‖ ^ 2 +
          ‖(WithLp.toLp 2 fun j ↦ v (Fin.natAdd d j) : EuclideanSpace ℂ (Fin d))‖ ^ 2 = ‖v‖ ^ 2
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_add] }
  have hE1 (x : X) : E x 1 ≤ 1 := by
    have hsum : E x 0 + E x 1 = 1 := by simpa [Fin.sum_univ_two] using hE.2 x
    rw [← hsum]
    exact le_add_of_nonneg_left (hE.1 x 0)
  let Phat (x : X) : EuclideanSpace ℂ (Fin (d + d)) →L[ℂ] EuclideanSpace ℂ (Fin (d + d)) :=
    eAdd.symm.toLinearIsometry.toContinuousLinearMap ∘L halmosBinaryDilation (E x 1) ∘L
      eAdd.toLinearIsometry.toContinuousLinearMap
  have hPhat_proj (x : X) : IsStarProjection (Phat x) := by
    have hP := isStarProjection_halmosBinaryDilation (hE.1 x 1) (hE1 x)
    refine ⟨?_, ?_⟩
    · change Phat x * Phat x = Phat x
      ext1 v
      change eAdd.symm (halmosBinaryDilation (E x 1) (eAdd (eAdd.symm
        (halmosBinaryDilation (E x 1) (eAdd v))))) = _
      rw [eAdd.apply_symm_apply]
      exact congrArg eAdd.symm (DFunLike.congr_fun hP.isIdempotentElem.eq (eAdd v))
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      ext1 w; apply ext_inner_left ℂ; intro u
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪eAdd.symm (halmosBinaryDilation (E x 1) (eAdd u)), w⟫_ℂ =
        ⟪u, eAdd.symm (halmosBinaryDilation (E x 1) (eAdd w))⟫_ℂ
      rw [← eAdd.inner_map_map, eAdd.apply_symm_apply, ← eAdd.inner_map_map u,
        eAdd.apply_symm_apply, ← ContinuousLinearMap.adjoint_inner_right,
        hP.isSelfAdjoint.adjoint_eq]
  let Ehat : X → Output2 → EuclideanSpace ℂ (Fin (d + d)) →L[ℂ] EuclideanSpace ℂ (Fin (d + d)) :=
    fun x a ↦ if a = 1 then Phat x else 1 - Phat x
  let ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d + d)) :=
    eAdd.symm.toLinearIsometry.comp
      (WithLp.inlLi 2 ℂ (EuclideanSpace ℂ (Fin d)) (EuclideanSpace ℂ (Fin d)))
  refine ⟨Ehat, ι, isCompletePVMSystem_binary Phat hPhat_proj, fun x a ↦ ?_⟩
  have h1_comp : ι.toContinuousLinearMap.adjoint ∘L Phat x ∘L ι.toContinuousLinearMap = E x 1 := by
    ext1 v; apply ext_inner_left ℂ; intro u
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    change ⟪eAdd.symm (WithLp.inlL 2 ℂ _ _ u),
      eAdd.symm (halmosBinaryDilation (E x 1) (eAdd (eAdd.symm (WithLp.inlL 2 ℂ _ _ v))))⟫_ℂ =
      ⟪u, E x 1 v⟫_ℂ
    rw [eAdd.apply_symm_apply, eAdd.symm.inner_map_map]
    simp [halmosBinaryDilation, WithLp.prod_inner_apply]
  have h_iso : ι.toContinuousLinearMap.adjoint ∘L ι.toContinuousLinearMap = 1 := by
    ext1 v; apply ext_inner_left ℂ; intro u
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      one_apply_eq_self]
    exact ι.inner_map_map u v
  fin_cases a
  · have hE0 : E x 0 = 1 - E x 1 := by
      have hsum : E x 0 + E x 1 = 1 := by simpa [Fin.sum_univ_two] using hE.2 x
      exact eq_sub_of_add_eq hsum
    ext1 v
    have ha := DFunLike.congr_fun h_iso v
    have hb := DFunLike.congr_fun h1_comp v
    have hsub : (ι.toContinuousLinearMap.adjoint ∘L (1 - Phat x) ∘L ι.toContinuousLinearMap) v =
        v - E x 1 v := by
      change ι.toContinuousLinearMap.adjoint
        (ι.toContinuousLinearMap v - Phat x (ι.toContinuousLinearMap v)) = v - E x 1 v
      rw [map_sub]
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        congrArg₂ (· - ·) ha hb
    simpa [Ehat, hE0] using hsub
  · simpa [Ehat] using h1_comp

private lemma tensorIsometry_inner_and_mul {dA dB dA' dB' : ℕ}
    (ιA : EuclideanSpace ℂ (Fin dA) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA'))
    (ιB : EuclideanSpace ℂ (Fin dB) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dB')) :
    ∃ V : EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA' × Fin dB'),
      (∀ u v, ⟪V u, V v⟫_ℂ = ⟪u, v⟫_ℂ) ∧
      (∀ (ψ : EuclideanSpace ℂ (Fin dA × Fin dB))
        (T : EuclideanSpace ℂ (Fin dA') →L[ℂ] EuclideanSpace ℂ (Fin dA'))
        (S : EuclideanSpace ℂ (Fin dB') →L[ℂ] EuclideanSpace ℂ (Fin dB')),
        ⟪V ψ, (tensorLeftCLM (dB := dB') T * tensorRightCLM (dA := dA') S) (V ψ)⟫_ℂ =
          ⟪ψ, (tensorLeftCLM (dB := dB)
                (ιA.toContinuousLinearMap.adjoint ∘L T ∘L ιA.toContinuousLinearMap) *
              tensorRightCLM (dA := dA)
                (ιB.toContinuousLinearMap.adjoint ∘L S ∘L ιB.toContinuousLinearMap)) ψ⟫_ℂ) := by
  let V : EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA' × Fin dB') :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ξ ↦ WithLp.toLp 2 fun q ↦
          ∑ i : Fin dA, ∑ j : Fin dB, ξ (i, j) * ιA (PiLp.single 2 i 1) q.1 *
            ιB (PiLp.single 2 j 1) q.2
        map_add' := fun ξ₁ ξ₂ ↦ by
          ext q; simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c ξ ↦ by
          ext q; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
  have horth {d d' : ℕ} (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d'))
      (i₁ i₂ : Fin d) :
      ∑ q : Fin d', starRingEnd ℂ (ι (PiLp.single 2 i₁ 1) q) * ι (PiLp.single 2 i₂ 1) q =
        if i₁ = i₂ then 1 else 0 := by
    have h := ι.inner_map_map (PiLp.single 2 i₁ (1 : ℂ)) (PiLp.single 2 i₂ (1 : ℂ))
    rw [PiLp.inner_apply, PiLp.inner_apply] at h
    convert h using 1
    · exact Finset.sum_congr rfl fun q _ ↦ by simp [RCLike.inner_apply, mul_comm]
    · symm; rw [Finset.sum_eq_single i₁]
      · by_cases hi : i₁ = i₂ <;> simp [hi]
      · intro k _ hki; simp [hki]
      · simp
  have hsum_swap {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      (f : α → β → γ → δ → ℂ) :
      (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
        ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
    calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d
        = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hV_inner (u v : EuclideanSpace ℂ (Fin dA × Fin dB)) : ⟪V u, V v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hterm (q₁ : Fin dA') (q₂ : Fin dB') :
        ⟪V u (q₁, q₂), V v (q₁, q₂)⟫_ℂ =
          ∑ p₁ : Fin dA × Fin dB, ∑ p₂ : Fin dA × Fin dB,
            (starRingEnd ℂ (u p₁) * v p₂) *
              (starRingEnd ℂ (ιA (PiLp.single 2 p₁.1 1) q₁) * ιA (PiLp.single 2 p₂.1 1) q₁) *
              (starRingEnd ℂ (ιB (PiLp.single 2 p₁.2 1) q₂) * ιB (PiLp.single 2 p₂.2 1) q₂) := by
      simp only [V, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, RCLike.inner_apply, Fintype.sum_prod_type, map_sum, map_mul,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
        Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ by ring
    simp_rw [hterm]
    rw [hsum_swap, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    trans ∑ i₂ : Fin dA, ∑ j₂ : Fin dB,
        (starRingEnd ℂ (u (i₁, j₁)) * v (i₂, j₂)) *
          (if i₁ = i₂ then 1 else 0) * (if j₁ = j₂ then 1 else 0)
    · refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [← horth ιA i₁ i₂, ← horth ιB j₁ j₂]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    · rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single j₁]
        · simp [RCLike.inner_apply, mul_comm]
        · intro j₂ _ hne; simp [Ne.symm hne]
        · simp
      · intro i₂ _ hne; simp [Ne.symm hne]
      · simp
  refine ⟨V, hV_inner, fun ψ T S ↦ ?_⟩
  have hcol_R (q₁ : Fin dA') :
      (WithLp.toLp 2 fun q₂ ↦ V ψ (q₁, q₂) : EuclideanSpace ℂ (Fin dB')) =
        ∑ i : Fin dA, ∑ j : Fin dB,
          (ψ (i, j) * ιA (PiLp.single 2 i 1) q₁) • ιB (PiLp.single 2 j 1) := by
    ext q₂
    change ∑ i : Fin dA, ∑ j : Fin dB, ψ (i, j) * ιA (PiLp.single 2 i 1) q₁ *
        ιB (PiLp.single 2 j 1) q₂ = _
    simp
  have hR_apply (q₁ : Fin dA') (q₂ : Fin dB') :
      tensorRightCLM (dA := dA') S (V ψ) (q₁, q₂) =
        ∑ i : Fin dA, ∑ j : Fin dB,
          ψ (i, j) * ιA (PiLp.single 2 i 1) q₁ * S (ιB (PiLp.single 2 j 1)) q₂ := by
    rw [tensorRightCLM_apply, hcol_R q₁, map_sum]; simp_rw [map_sum, map_smul]; simp [mul_assoc]
  have hcol_L (q₂ : Fin dB') :
      (WithLp.toLp 2 fun q₁ ↦ tensorRightCLM (dA := dA') S (V ψ) (q₁, q₂) :
          EuclideanSpace ℂ (Fin dA')) =
        ∑ i : Fin dA, ∑ j : Fin dB,
          (ψ (i, j) * S (ιB (PiLp.single 2 j 1)) q₂) • ιA (PiLp.single 2 i 1) := by
    ext q₁
    change tensorRightCLM (dA := dA') S (V ψ) (q₁, q₂) = _
    rw [hR_apply]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hLR_apply (q₁ : Fin dA') (q₂ : Fin dB') :
      (tensorLeftCLM (dB := dB') T * tensorRightCLM (dA := dA') S) (V ψ) (q₁, q₂) =
        ∑ i : Fin dA, ∑ j : Fin dB,
          ψ (i, j) * T (ιA (PiLp.single 2 i 1)) q₁ * S (ιB (PiLp.single 2 j 1)) q₂ := by
    change tensorLeftCLM (dB := dB') T (tensorRightCLM (dA := dA') S (V ψ)) (q₁, q₂) = _
    rw [tensorLeftCLM_apply, hcol_L q₂, map_sum]; simp_rw [map_sum, map_smul]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let TA := ιA.toContinuousLinearMap.adjoint ∘L T ∘L ιA.toContinuousLinearMap
  let SB := ιB.toContinuousLinearMap.adjoint ∘L S ∘L ιB.toContinuousLinearMap
  have hRHS_entry (i₁ : Fin dA) (j₁ : Fin dB) :
      (tensorLeftCLM (dB := dB) TA * tensorRightCLM (dA := dA) SB) ψ (i₁, j₁) =
        ∑ i₂ : Fin dA, ∑ j₂ : Fin dB,
          ψ (i₂, j₂) * ⟪ιA (PiLp.single 2 i₁ 1), T (ιA (PiLp.single 2 i₂ 1))⟫_ℂ *
            ⟪ιB (PiLp.single 2 j₁ 1), S (ιB (PiLp.single 2 j₂ 1))⟫_ℂ := by
    have hψ_row (i : Fin dA) :
        (WithLp.toLp 2 fun j ↦ ψ (i, j) : EuclideanSpace ℂ (Fin dB)) =
          ∑ j : Fin dB, ψ (i, j) • PiLp.single 2 j (1 : ℂ) := by
      ext j; simp [Pi.single_apply]
    have hSB_apply (i : Fin dA) (j : Fin dB) :
        tensorRightCLM (dA := dA) SB ψ (i, j) =
          ∑ j₂ : Fin dB, ψ (i, j₂) *
            ⟪ιB (PiLp.single 2 j 1), S (ιB (PiLp.single 2 j₂ 1))⟫_ℂ := by
      rw [tensorRightCLM_apply, hψ_row i, map_sum]; simp_rw [map_smul]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j₂ _ ↦ congrArg (ψ (i, j₂) * ·) ?_
      have hin : ⟪PiLp.single 2 j (1 : ℂ), SB (PiLp.single 2 j₂ 1)⟫_ℂ =
          SB (PiLp.single 2 j₂ 1) j := by simp [PiLp.inner_apply]
      rw [← hin]; dsimp only [SB]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]; rfl
    have hcol' : (WithLp.toLp 2 fun i ↦ tensorRightCLM (dA := dA) SB ψ (i, j₁) :
          EuclideanSpace ℂ (Fin dA)) =
        ∑ i₂ : Fin dA, tensorRightCLM (dA := dA) SB ψ (i₂, j₁) • PiLp.single 2 i₂ (1 : ℂ) := by
      ext i; simp [Pi.single_apply]
    change tensorLeftCLM (dB := dB) TA (tensorRightCLM (dA := dA) SB ψ) (i₁, j₁) = _
    rw [tensorLeftCLM_apply, hcol', map_sum]; simp_rw [map_smul, hSB_apply]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hin : ⟪PiLp.single 2 i₁ (1 : ℂ), TA (PiLp.single 2 i₂ 1)⟫_ℂ =
        TA (PiLp.single 2 i₂ 1) i₁ := by simp [PiLp.inner_apply]
    rw [← hin]; dsimp only [TA]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    change (ψ (i₂, j₂) * ⟪ιB (PiLp.single 2 j₁ 1), S (ιB (PiLp.single 2 j₂ 1))⟫_ℂ) *
        ⟪ιA (PiLp.single 2 i₁ 1), T (ιA (PiLp.single 2 i₂ 1))⟫_ℂ = _
    ring
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hLHS_term (q₁ : Fin dA') (q₂ : Fin dB') :
      ⟪V ψ (q₁, q₂), (tensorLeftCLM (dB := dB') T * tensorRightCLM (dA := dA') S) (V ψ)
          (q₁, q₂)⟫_ℂ =
        ∑ p₁ : Fin dA × Fin dB, ∑ p₂ : Fin dA × Fin dB,
          (starRingEnd ℂ (ψ p₁) * ψ p₂) *
            (starRingEnd ℂ (ιA (PiLp.single 2 p₁.1 1) q₁) * T (ιA (PiLp.single 2 p₂.1 1)) q₁) *
            (starRingEnd ℂ (ιB (PiLp.single 2 p₁.2 1) q₂) * S (ιB (PiLp.single 2 p₂.2 1)) q₂) := by
    rw [hLR_apply]
    simp only [V, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, RCLike.inner_apply, Fintype.sum_prod_type, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ by ring
  simp_rw [hLHS_term]
  rw [hsum_swap, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Fintype.sum_prod_type, RCLike.inner_apply, hRHS_entry i₁ j₁, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have hA_in : (∑ q₁ : Fin dA',
      starRingEnd ℂ (ιA (PiLp.single 2 i₁ 1) q₁) * T (ιA (PiLp.single 2 i₂ 1)) q₁) =
      ⟪ιA (PiLp.single 2 i₁ 1), T (ιA (PiLp.single 2 i₂ 1))⟫_ℂ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun q₁ _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have hB_in : (∑ q₂ : Fin dB',
      starRingEnd ℂ (ιB (PiLp.single 2 j₁ 1) q₂) * S (ιB (PiLp.single 2 j₂ 1)) q₂) =
      ⟪ιB (PiLp.single 2 j₁ 1), S (ιB (PiLp.single 2 j₂ 1))⟫_ℂ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun q₂ _ ↦ by simp [RCLike.inner_apply, mul_comm]
  calc ∑ q₁ : Fin dA', ∑ q₂ : Fin dB',
        starRingEnd ℂ (ψ (i₁, j₁)) * ψ (i₂, j₂) *
          (starRingEnd ℂ (ιA (PiLp.single 2 i₁ 1) q₁) * T (ιA (PiLp.single 2 i₂ 1)) q₁) *
          (starRingEnd ℂ (ιB (PiLp.single 2 j₁ 1) q₂) * S (ιB (PiLp.single 2 j₂ 1)) q₂)
      = (starRingEnd ℂ (ψ (i₁, j₁)) * ψ (i₂, j₂)) *
          (∑ q₁ : Fin dA',
            starRingEnd ℂ (ιA (PiLp.single 2 i₁ 1) q₁) * T (ιA (PiLp.single 2 i₂ 1)) q₁) *
          (∑ q₂ : Fin dB',
            starRingEnd ℂ (ιB (PiLp.single 2 j₁ 1) q₂) * S (ιB (PiLp.single 2 j₂ 1)) q₂) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm.symm
    _ = _ := by rw [hA_in, hB_in]; ring

/-- In any finite bipartite scenario with binary outputs, mixed-state POVM correlations coincide
with `FiniteTensorCorrelations` ($C_q^{\mathrm{povm}} = C_q$, `supp:lem:limit` step 1). -/
theorem mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations (X Y : Type*) :
    MixedPOVMCorrelations X Y Output2 Output2 =
      FiniteTensorCorrelations X Y Output2 Output2 := by
  classical
  refine Subset.antisymm ?_ (finiteTensorCorrelations_subset_mixedPOVMCorrelations X Y _ _)
  intro p hp
  rw [mem_mixedPOVMCorrelations_iff] at hp
  obtain ⟨dA, dB, hp⟩ := hp
  rw [mem_fixedDimQuantumCorrelations_iff] at hp
  obtain ⟨hdA, hdB, ρ, E, G, hρ, hE, hG, rfl⟩ := hp
  rw [isDensityOperatorCLM_iff] at hρ
  obtain ⟨Ehat, ιA, hEhat, hιA⟩ := halmosBinaryDilation_finHilb E hE
  obtain ⟨Ghat, ιB, hGhat, hιB⟩ := halmosBinaryDilation_finHilb G hG
  obtain ⟨V, hV_inner, hV_mul⟩ := tensorIsometry_inner_and_mul ιA ιB
  let hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin dA × Fin dB)) = dA * dB := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let b := hρ.1.isSelfAdjoint.isSymmetric.eigenvectorBasis hn
  let μ := hρ.1.isSelfAdjoint.isSymmetric.eigenvalues hn
  have hρ_eig (k : Fin (dA * dB)) : ρ (b k) = (μ k : ℂ) • b k :=
    hρ.1.isSelfAdjoint.isSymmetric.apply_eigenvectorBasis hn k
  have hμ_nn (k : Fin (dA * dB)) : 0 ≤ μ k := by
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hρ.1
    rw [ContinuousLinearMap.isPositive_iff_complex] at hpos
    have hv := (hpos (b k)).2
    rw [hρ_eig k, inner_smul_left, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k] at hv
    simpa using hv
  have hμ_sum : ∑ k : Fin (dA * dB), μ k = 1 := by
    have htr : finTrace ρ = ∑ k : Fin (dA * dB), (μ k : ℂ) := by
      rw [finTrace_eq_sum_orthonormalBasis b]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hρ_eig k, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
      simp
    have hre := congrArg Complex.re (htr.symm.trans hρ.2)
    simpa [Complex.re_sum] using hre
  have hpure (ψ : EuclideanSpace ℂ (Fin dA × Fin dB)) (hψ : ‖ψ‖ = 1) :
      povmCorrelationTable (pureStateDensity ψ) E G ∈
        FiniteTensorCorrelations X Y Output2 Output2 := by
    have hV_norm : ‖V ψ‖ = 1 := by
      have hsq : ⟪V ψ, V ψ⟫_ℂ = 1 := by
        rw [hV_inner, inner_self_eq_norm_sq_to_K, hψ]; simp
      have hsqR : ‖V ψ‖ ^ 2 = 1 := by
        have hre := congrArg Complex.re hsq
        rw [inner_self_eq_norm_sq_to_K] at hre
        simpa [sq] using hre
      nlinarith [norm_nonneg (V ψ)]
    refine ⟨dA + dA, dB + dB, by omega, by omega, Ehat, Ghat, V ψ, hEhat, hGhat, hV_norm, ?_⟩
    ext x y a b
    rw [povmCorrelationTable_pureStateDensity, pvmCorrelationTable_apply, pvmCorrelationTable_apply]
    congr 1
    rw [hV_mul ψ (Ehat x a) (Ghat y b), hιA x a, hιB y b]
  have hdecomp : povmCorrelationTable ρ E G =
      ∑ k : Fin (dA * dB), μ k • povmCorrelationTable (pureStateDensity (b k)) E G := by
    ext x y a b_o
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, povmCorrelationTable_apply,
      finTrace_pureStateDensity_mul]
    rw [finTrace_eq_sum_orthonormalBasis b, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul :
        (ρ * (tensorLeftCLM (dB := dB) (E x a) * tensorRightCLM (dA := dA) (G y b_o))) (b k) =
        ρ ((tensorLeftCLM (dB := dB) (E x a) * tensorRightCLM (dA := dA) (G y b_o)) (b k)) := rfl
    rw [hmul, ← ContinuousLinearMap.adjoint_inner_left, hρ.1.isSelfAdjoint.adjoint_eq, hρ_eig k,
      inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hdecomp]
  exact (convex_finiteTensorCorrelations X Y Output2 Output2).sum_mem (fun k _ ↦ hμ_nn k) hμ_sum
    fun k _ ↦ hpure (b k) (b.orthonormal.1 k)

/-- **Binary commuting-projection representation.** Every binary correlation `p ∈ C_{qc}` admits
outcome-`1` orthogonal projections `A_x, B_y` (`A_x B_y = B_y A_x`) and a unit vector `ψ` on a
complete complex Hilbert space realizing `p` via `A_x^1 = A_x`, `A_x^0 = 1 - A_x`
(`supp:eq:commuting`). -/
theorem exists_commuting_projection_repr_of_mem_cqc {X Y : Type*}
    {p : BipartiteCorrelation X Y Output2 Output2}
    (hp : p ∈ CommutingOperatorCorrelations X Y Output2 Output2) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : X → H →L[ℂ] H) (B : Y → H →L[ℂ] H) (ψ : H),
      ‖ψ‖ = 1 ∧ (∀ x, IsStarProjection (A x)) ∧ (∀ y, IsStarProjection (B y)) ∧
      (∀ x y, A x * B y = B y * A x) ∧
      ∀ x y (a b : Output2),
        p x y a b =
          (⟪ψ, ((if a = 1 then A x else 1 - A x) *
            (if b = 1 then B y else 1 - B y)) ψ⟫_ℂ).re := by
  obtain ⟨H, _, _, _, E, F, ψ, hE, hF, hcomm, hξ, rfl⟩ := hp
  have hE0 (x : X) : E x 0 = 1 - E x 1 :=
    eq_sub_of_add_eq (by simpa [Fin.sum_univ_two] using hE.2.2 x)
  have hF0 (y : Y) : F y 0 = 1 - F y 1 :=
    eq_sub_of_add_eq (by simpa [Fin.sum_univ_two] using hF.2.2 y)
  refine ⟨H, inferInstance, inferInstance, inferInstance, fun x ↦ E x 1, fun y ↦ F y 1, ψ,
    hξ, fun x ↦ hE.1 x 1, fun y ↦ hF.1 y 1, fun x y ↦ hcomm x y 1 1, fun x y a b ↦ ?_⟩
  rw [pvmCorrelationTable_apply]
  fin_cases a <;> fin_cases b <;> simp [hE0, hF0]

/-- **Limit inclusion (`supp:lem:limit`).** In any fixed finite bipartite scenario with binary
outputs, every correlation in the closure $C_{qa} = \overline{C_q}$ of finite-dimensional
mixed-state POVM tensor-product correlations belongs to the commuting-operator set $C_{qc}$. -/
theorem approxTensorCorrelations_subset_cqc (X Y : Type) [Finite X] [Finite Y] :
    closure (MixedPOVMCorrelations X Y Output2 Output2) ⊆
      CommutingOperatorCorrelations X Y Output2 Output2 := by
  rw [mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations]
  exact approxTensorCorrelations_subset_commutingOperatorCorrelations X Y Output2 Output2

/-- **Commuting representation for limits (`supp:lem:limit`, `supp:eq:commuting`).** In any fixed
finite bipartite scenario with binary outputs, every `p` in the closure of finite-dimensional
mixed-state POVM tensor-product correlations has a commuting-projection representation
`p(a, b | i, j) = Re ⟨ψ, A_i^a B_j^b ψ⟩` with `A_i^1 = A_i`, `A_i^0 = 1 - A_i`, `B_j^1 = B_j`,
`B_j^0 = 1 - B_j`. -/
theorem exists_commuting_projection_repr_of_mem_closure_mixedPOVM {X Y : Type} [Finite X]
    [Finite Y] {p : BipartiteCorrelation X Y Output2 Output2}
    (hp : p ∈ closure (MixedPOVMCorrelations X Y Output2 Output2)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : X → H →L[ℂ] H) (B : Y → H →L[ℂ] H) (ψ : H),
      ‖ψ‖ = 1 ∧ (∀ x, IsStarProjection (A x)) ∧ (∀ y, IsStarProjection (B y)) ∧
      (∀ x y, A x * B y = B y * A x) ∧
      ∀ x y (a b : Output2),
        p x y a b =
          (⟪ψ, ((if a = 1 then A x else 1 - A x) *
            (if b = 1 then B y else 1 - B y)) ψ⟫_ℂ).re :=
  exists_commuting_projection_repr_of_mem_cqc (approxTensorCorrelations_subset_cqc X Y hp)

end Papers.arxiv_2609_18865
