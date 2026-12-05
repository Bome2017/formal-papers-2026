module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Ram Narayan Mohapatra,
   Kasun Tharuka Dewage, "Refined upper bounds for the numerical radius via weighted operator
   means", arXiv:2602.04134, https://arxiv.org/abs/2602.04134v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
public import PaperLib.Analysis.InnerProductSpace.KatoInequality
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog

/-!
# Foundational Operator-Theoretic Helpers for `arXiv:2602.04134v2`

Auxiliary lemmas on complex Hilbert space operators (`H →L[ℂ] H`) supporting the weighted
numerical-radius bounds in Mondal, Mohapatra, and Dewage (`arXiv:2602.04134v2`):
- Equality of spectral radius, numerical radius, and operator norm for normal operators.
- Equality of `|T|` and `|T*|` for normal operators.
- Lipschitz continuity of the numerical radius and norm continuity of `t ↦ P ^ t`
  (`continuous_rpow_of_isStrictlyPositive`) for strictly positive operators `P`.
- Algebraic, norm, numerical-radius, modulus, and functional-calculus identities for `2 × 2`
  block-diagonal and off-diagonal operators on `WithLp 2 (H × H)`.
-/

public section

namespace Papers.arxiv_2602_04134

open Filter Topology
open scoped InnerProduct InnerProductSpace ComplexConjugate ENNReal NNReal

section NormalAndContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a normal operator `T : H →L[ℂ] H` on a complete complex Hilbert space, its numerical
radius coincides with its operator norm. -/
theorem isStarNormal_numericalRadius_eq_opNorm (T : H →L[ℂ] H) [IsStarNormal T] :
    T.numericalRadius = ‖T‖ := by
  refine le_antisymm T.numericalRadius_le_opNorm ?_
  have hspec : (spectralRadius ℂ T).toReal = ‖T‖ := by
    simp [IsStarNormal.spectralRadius_eq_nnNorm T]
  exact hspec ▸ T.toReal_spectralRadius_le_numericalRadius

/-- For a normal operator `T : H →L[ℂ] H` on a complete complex Hilbert space, its real-valued
spectral radius coincides with its numerical radius. -/
theorem isStarNormal_toReal_spectralRadius_eq_numericalRadius (T : H →L[ℂ] H) [IsStarNormal T] :
    (spectralRadius ℂ T).toReal = T.numericalRadius := by
  rw [isStarNormal_numericalRadius_eq_opNorm T]
  simp [IsStarNormal.spectralRadius_eq_nnNorm T]

/-- For a normal operator `T : H →L[ℂ] H`, `|T*| = |T|`. -/
theorem isStarNormal_modulus_adjoint_eq (T : H →L[ℂ] H) [IsStarNormal T] :
    (T†).modulus = T.modulus := by
  symm
  rw [ContinuousLinearMap.eq_modulus_iff]
  refine ⟨T.isPositive_modulus, ?_⟩
  rw [T.modulus_comp_modulus, ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint]
  exact star_comm_self' T

/-- The numerical radius `T ↦ T.numericalRadius` is `1`-Lipschitz in the operator norm. -/
theorem lipschitzWith_numericalRadius {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    LipschitzWith 1 (ContinuousLinearMap.numericalRadius (𝕜 := ℂ) (E := K)) := by
  refine LipschitzWith.of_dist_le_mul fun S T ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have hST : S.numericalRadius - T.numericalRadius ≤ ‖S - T‖ := by
    have h1 := ContinuousLinearMap.numericalRadius_add_le (S - T) T
    rw [sub_add_cancel] at h1
    linarith [(S - T).numericalRadius_le_opNorm]
  have hTS : T.numericalRadius - S.numericalRadius ≤ ‖S - T‖ := by
    have h1 := ContinuousLinearMap.numericalRadius_add_le (T - S) S
    rw [sub_add_cancel] at h1
    rw [← norm_neg (S - T), neg_sub]
    linarith [(T - S).numericalRadius_le_opNorm]
  exact ⟨by linarith, hST⟩

/-- The numerical radius is continuous with respect to the operator norm. -/
theorem continuous_numericalRadius {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Continuous (ContinuousLinearMap.numericalRadius (𝕜 := ℂ) (E := K)) :=
  lipschitzWith_numericalRadius.continuous

/-- For a strictly positive operator `P : H →L[ℂ] H`, the real power map `t ↦ P ^ t` is
norm-continuous on `ℝ`. -/
theorem continuous_rpow_of_isStrictlyPositive {P : H →L[ℂ] H} (hP : IsStrictlyPositive P) :
    Continuous fun t : ℝ ↦ P ^ t :=
  CFC.continuousOn_rpow_prod.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨hP, trivial⟩

end NormalAndContinuity

section BlockDiag

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Off-diagonal `2 × 2` block operator `[[0, A], [B, 0]]` on `WithLp 2 (H × H)`. -/
@[expose]
noncomputable def offDiagBlockOp (A B : H →L[ℂ] H) :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  ContinuousLinearMap.blockOp 0 A B 0

/-- Diagonal `2 × 2` block operator `[[X, 0], [0, Y]]` on `WithLp 2 (H × H)`. -/
@[expose]
noncomputable def diagBlockOp (X Y : H →L[ℂ] H) :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  ContinuousLinearMap.blockOp X 0 0 Y

theorem offDiagBlockOp_def (A B : H →L[ℂ] H) :
    offDiagBlockOp A B = ContinuousLinearMap.blockOp 0 A B 0 := rfl

theorem diagBlockOp_def (X Y : H →L[ℂ] H) :
    diagBlockOp X Y = ContinuousLinearMap.blockOp X 0 0 Y := rfl

@[simp]
theorem diagBlockOp_apply (X Y : H →L[ℂ] H) (x : WithLp 2 (H × H)) :
    diagBlockOp X Y x = WithLp.toLp 2 (X x.fst, Y x.snd) := by
  simp [diagBlockOp_def]

@[simp]
theorem offDiagBlockOp_apply (A B : H →L[ℂ] H) (x : WithLp 2 (H × H)) :
    offDiagBlockOp A B x = WithLp.toLp 2 (A x.snd, B x.fst) := by
  simp [offDiagBlockOp_def]

theorem diagBlockOp_add (X₁ X₂ Y₁ Y₂ : H →L[ℂ] H) :
    diagBlockOp (X₁ + X₂) (Y₁ + Y₂) = diagBlockOp X₁ Y₁ + diagBlockOp X₂ Y₂ := by
  simpa [diagBlockOp_def] using ContinuousLinearMap.blockOp_add X₁ X₂ (0 : H →L[ℂ] H) 0 0 0 Y₁ Y₂

theorem diagBlockOp_comp (X₁ X₂ Y₁ Y₂ : H →L[ℂ] H) :
    diagBlockOp X₁ Y₁ ∘L diagBlockOp X₂ Y₂ = diagBlockOp (X₁ ∘L X₂) (Y₁ ∘L Y₂) := by
  simp [diagBlockOp_def]

/-- The operator norm of a block-diagonal operator `diag(X, Y)` is `max ‖X‖ ‖Y‖`. -/
theorem opNorm_diagBlockOp (X Y : H →L[ℂ] H) :
    ‖diagBlockOp X Y‖ = max ‖X‖ ‖Y‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    simp only [diagBlockOp_apply]
    have hX : ‖X x.fst‖ ^ 2 ≤ (max ‖X‖ ‖Y‖) ^ 2 * ‖x.fst‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((X.le_opNorm x.fst).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
    have hY : ‖Y x.snd‖ ^ 2 ≤ (max ‖X‖ ‖Y‖) ^ 2 * ‖x.snd‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((Y.le_opNorm x.snd).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
    have hnorm : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x
    calc ‖(WithLp.toLp 2 (X x.fst, Y x.snd)).fst‖ ^ 2 +
            ‖(WithLp.toLp 2 (X x.fst, Y x.snd)).snd‖ ^ 2
        = ‖X x.fst‖ ^ 2 + ‖Y x.snd‖ ^ 2 := rfl
      _ ≤ (max ‖X‖ ‖Y‖) ^ 2 * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) := by linarith
      _ = (max ‖X‖ ‖Y‖ * ‖x‖) ^ 2 := by rw [← hnorm]; ring
  · simpa [diagBlockOp_def] using
      (ContinuousLinearMap.blockOp X (0 : H →L[ℂ] H) 0 Y).opNorm_blockEntry11_le
  · simpa [diagBlockOp_def] using
      (ContinuousLinearMap.blockOp X (0 : H →L[ℂ] H) 0 Y).opNorm_blockEntry22_le

/-- The numerical radius of a block-diagonal operator `diag(X, Y)` is `max w(X) w(Y)`. -/
theorem numericalRadius_diagBlockOp (X Y : H →L[ℂ] H) :
    (diagBlockOp X Y).numericalRadius = max X.numericalRadius Y.numericalRadius := by
  have hm_nonneg : 0 ≤ max X.numericalRadius Y.numericalRadius :=
    le_max_of_le_left X.numericalRadius_nonneg
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [ContinuousLinearMap.numericalRadius_le_iff hm_nonneg]
    intro x hx
    have hsum : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, hx, one_pow]
    have hinner : ⟪x, diagBlockOp X Y x⟫_ℂ = ⟪x.fst, X x.fst⟫_ℂ + ⟪x.snd, Y x.snd⟫_ℂ := by
      simp [WithLp.prod_inner_apply]
    rw [hinner]
    calc ‖⟪x.fst, X x.fst⟫_ℂ + ⟪x.snd, Y x.snd⟫_ℂ‖
        ≤ ‖⟪x.fst, X x.fst⟫_ℂ‖ + ‖⟪x.snd, Y x.snd⟫_ℂ‖ := norm_add_le _ _
      _ ≤ X.numericalRadius * ‖x.fst‖ ^ 2 + Y.numericalRadius * ‖x.snd‖ ^ 2 :=
          add_le_add (X.norm_inner_apply_self_le_numericalRadius x.fst)
            (Y.norm_inner_apply_self_le_numericalRadius x.snd)
      _ ≤ max X.numericalRadius Y.numericalRadius * ‖x.fst‖ ^ 2 +
            max X.numericalRadius Y.numericalRadius * ‖x.snd‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      _ = max X.numericalRadius Y.numericalRadius := by
          rw [← mul_add, hsum, mul_one]
  · rw [ContinuousLinearMap.numericalRadius_le_iff (diagBlockOp X Y).numericalRadius_nonneg]
    intro u hu
    have hu_in : ‖WithLp.inlLi 2 ℂ H H u‖ = 1 := by simpa using hu
    have hq := (diagBlockOp X Y).norm_inner_apply_self_le_numericalRadius (WithLp.inlLi 2 ℂ H H u)
    have hinner : ⟪WithLp.inlLi 2 ℂ H H u, diagBlockOp X Y (WithLp.inlLi 2 ℂ H H u)⟫_ℂ =
        ⟪u, X u⟫_ℂ := by
      simp [WithLp.prod_inner_apply]
    simpa [hu_in, hinner, hu] using hq
  · rw [ContinuousLinearMap.numericalRadius_le_iff (diagBlockOp X Y).numericalRadius_nonneg]
    intro v hv
    have hv_in : ‖WithLp.inrLi 2 ℂ H H v‖ = 1 := by simpa using hv
    have hq := (diagBlockOp X Y).norm_inner_apply_self_le_numericalRadius (WithLp.inrLi 2 ℂ H H v)
    have hinner : ⟪WithLp.inrLi 2 ℂ H H v, diagBlockOp X Y (WithLp.inrLi 2 ℂ H H v)⟫_ℂ =
        ⟪v, Y v⟫_ℂ := by
      simp [WithLp.prod_inner_apply]
    simpa [hv_in, hinner, hv] using hq

variable [CompleteSpace H]

/-- A block-diagonal operator `diag(P, Q)` is positive whenever `P` and `Q` are positive. -/
theorem isPositive_diagBlockOp {P Q : H →L[ℂ] H} (hP : P.IsPositive) (hQ : Q.IsPositive) :
    (diagBlockOp P Q).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def, ← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [diagBlockOp_def, ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
    exact ⟨hP.isSelfAdjoint, hQ.isSelfAdjoint, by simp⟩
  · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, WithLp.prod_inner_apply,
      diagBlockOp_apply, map_add]
    exact add_nonneg (hP.re_inner_nonneg_left x.fst) (hQ.re_inner_nonneg_left x.snd)

/-- The modulus of the off-diagonal block operator `[[0, A], [B, 0]]` is `diag(|B|, |A|)`. -/
theorem modulus_offDiagBlockOp (A B : H →L[ℂ] H) :
    (offDiagBlockOp A B).modulus = diagBlockOp B.modulus A.modulus := by
  symm
  rw [ContinuousLinearMap.eq_modulus_iff]
  refine ⟨isPositive_diagBlockOp B.isPositive_modulus A.isPositive_modulus, ?_⟩
  rw [diagBlockOp_comp, B.modulus_comp_modulus, A.modulus_comp_modulus]
  simp [offDiagBlockOp_def, diagBlockOp_def]

/-- The modulus of the adjoint of `[[0, A], [B, 0]]` is `diag(|A*|, |B*|)`. -/
theorem modulus_adjoint_offDiagBlockOp (A B : H →L[ℂ] H) :
    ((offDiagBlockOp A B)†).modulus = diagBlockOp (A†).modulus (B†).modulus := by
  have hadj : (offDiagBlockOp A B)† = offDiagBlockOp (B†) (A†) := by
    simp [offDiagBlockOp_def]
  rw [hadj, modulus_offDiagBlockOp]

private theorem tendsto_aeval_cfc_rpow {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {T : K →L[ℂ] K} (hT : IsSelfAdjoint T) {M t : ℝ} (ht : 0 ≤ t)
    (hsub : spectrum ℝ T ⊆ Set.Icc 0 M) (q : ℕ → Polynomial ℝ)
    (hq : Tendsto (fun n ↦ Polynomial.toContinuousMapOn (q n) (Set.Icc 0 M)) atTop
      (nhds ⟨fun x : Set.Icc (0 : ℝ) M ↦ (x : ℝ) ^ t,
        (Real.continuous_rpow_const ht).comp continuous_subtype_val⟩)) :
    Tendsto (fun n ↦ Polynomial.aeval T (q n)) atTop (nhds (cfc (fun x : ℝ ↦ x ^ t) T)) := by
  let ι : C(spectrum ℝ T, Set.Icc (0 : ℝ) M) :=
    ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  let gM : C(Set.Icc (0 : ℝ) M, ℝ) :=
    ⟨fun x ↦ (x : ℝ) ^ t, (Real.continuous_rpow_const ht).comp continuous_subtype_val⟩
  have hcont_res : Continuous (fun f : C(Set.Icc (0 : ℝ) M, ℝ) ↦ f.comp ι) :=
    ContinuousMap.continuous_precomp ι
  have h1 : Tendsto (fun n ↦ cfcHom hT ((Polynomial.toContinuousMapOn (q n) (Set.Icc 0 M)).comp ι))
      atTop (nhds (cfcHom hT (gM.comp ι))) :=
    (cfcHom_continuous (R := ℝ) hT).continuousAt.tendsto.comp
      (hcont_res.continuousAt.tendsto.comp hq)
  have hlim_eq : cfcHom hT (gM.comp ι) = cfc (fun x : ℝ ↦ x ^ t) T := by
    have hcont_t : ContinuousOn (fun x : ℝ ↦ x ^ t) (spectrum ℝ T) :=
      (Real.continuous_rpow_const ht).continuousOn
    rw [cfc_apply (fun x : ℝ ↦ x ^ t) T hT]
    congr 1
  have hterm_eq : ∀ n, cfcHom hT ((Polynomial.toContinuousMapOn (q n) (Set.Icc 0 M)).comp ι) =
      Polynomial.aeval T (q n) := by
    intro n
    rw [← cfc_polynomial (q n) T hT, cfc_apply (q n).eval T hT]
    congr 1
  simpa only [hterm_eq, hlim_eq] using h1

/-- Real powers of positive block-diagonal operators act diagonally:
`diag(P, Q) ^ t = diag(P ^ t, Q ^ t)` for `0 ≤ P`, `0 ≤ Q`, `0 ≤ t`. -/
theorem rpow_diagBlockOp {P Q : H →L[ℂ] H} (hP : 0 ≤ P) (hQ : 0 ≤ Q) {t : ℝ} (ht : 0 ≤ t) :
    (diagBlockOp P Q) ^ t = diagBlockOp (P ^ t) (Q ^ t) := by
  have hPQ : 0 ≤ diagBlockOp P Q :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_diagBlockOp (ContinuousLinearMap.nonneg_iff_isPositive.mp hP)
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ))
  have hspec_P : spectrum ℝ P ⊆ Set.Ici 0 :=
    fun _ hx ↦ spectrum_nonneg_of_nonneg hP hx
  have hspec_Q : spectrum ℝ Q ⊆ Set.Ici 0 :=
    fun _ hx ↦ spectrum_nonneg_of_nonneg hQ hx
  have hspec_PQ : spectrum ℝ (diagBlockOp P Q) ⊆ Set.Ici 0 :=
    fun _ hx ↦ spectrum_nonneg_of_nonneg hPQ hx
  rw [CFC.rpow_eq_cfc_real hPQ, CFC.rpow_eq_cfc_real hP, CFC.rpow_eq_cfc_real hQ]
  have hdiag_pow : ∀ n : ℕ, (diagBlockOp P Q) ^ n = diagBlockOp (P ^ n) (Q ^ n) := by
    intro n
    induction n with
    | zero =>
      simp [diagBlockOp_def]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ, pow_succ, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, diagBlockOp_comp]
  have hdiag_poly : ∀ p : Polynomial ℝ,
      Polynomial.aeval (diagBlockOp P Q) p =
        diagBlockOp (Polynomial.aeval P p) (Polynomial.aeval Q p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, ihp, ihq, diagBlockOp_add]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, hdiag_pow]
      ext x : 1
      simp only [FunLike.coe_smul, Pi.smul_apply, diagBlockOp_apply]
      rfl
  set M : ℝ := max (max ‖P‖ ‖Q‖) ‖diagBlockOp P Q‖ + 1
  have hone_H : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hone_HH : ‖(1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hsub_P : spectrum ℝ P ⊆ Set.Icc 0 M := fun x hx ↦
    ⟨hspec_P hx, (le_abs_self x).trans ((spectrum.norm_le_norm_mul_of_mem hx).trans
      (by nlinarith [norm_nonneg P, le_max_left ‖P‖ ‖Q‖,
        le_max_left (max ‖P‖ ‖Q‖) ‖diagBlockOp P Q‖]))⟩
  have hsub_Q : spectrum ℝ Q ⊆ Set.Icc 0 M := fun x hx ↦
    ⟨hspec_Q hx, (le_abs_self x).trans ((spectrum.norm_le_norm_mul_of_mem hx).trans
      (by nlinarith [norm_nonneg Q, le_max_right ‖P‖ ‖Q‖,
        le_max_left (max ‖P‖ ‖Q‖) ‖diagBlockOp P Q‖]))⟩
  have hsub_PQ : spectrum ℝ (diagBlockOp P Q) ⊆ Set.Icc 0 M := fun x hx ↦
    ⟨hspec_PQ hx, (le_abs_self x).trans ((spectrum.norm_le_norm_mul_of_mem hx).trans
      (by nlinarith [norm_nonneg (diagBlockOp P Q),
        le_max_right (max ‖P‖ ‖Q‖) ‖diagBlockOp P Q‖]))⟩
  let g : C(Set.Icc (0 : ℝ) M, ℝ) :=
    ⟨fun x ↦ (x : ℝ) ^ t, (Real.continuous_rpow_const ht).comp continuous_subtype_val⟩
  have hmem : g ∈ (polynomialFunctions (Set.Icc (0 : ℝ) M)).topologicalClosure :=
    continuousMap_mem_polynomialFunctions_closure 0 M g
  change g ∈ closure (polynomialFunctions (Set.Icc (0 : ℝ) M) : Set C(Set.Icc (0 : ℝ) M, ℝ)) at hmem
  rw [mem_closure_iff_seq_limit] at hmem
  obtain ⟨u, hu_mem, hu_tend⟩ := hmem
  choose q hq_eq using fun n ↦ hu_mem n
  have hu_tend' : Tendsto (fun n ↦ Polynomial.toContinuousMapOn (q n) (Set.Icc 0 M)) atTop
      (nhds g) := by
    convert hu_tend using 2 with n
    exact (hq_eq n).2
  have hlim_PQ := tendsto_aeval_cfc_rpow hPQ.isSelfAdjoint ht hsub_PQ q hu_tend'
  have hlim_P := tendsto_aeval_cfc_rpow hP.isSelfAdjoint ht hsub_P q hu_tend'
  have hlim_Q := tendsto_aeval_cfc_rpow hQ.isSelfAdjoint ht hsub_Q q hu_tend'
  have hlim_diag : Tendsto (fun n ↦ diagBlockOp (Polynomial.aeval P (q n))
      (Polynomial.aeval Q (q n))) atTop
      (nhds (diagBlockOp (cfc (fun x : ℝ ↦ x ^ t) P) (cfc (fun x : ℝ ↦ x ^ t) Q))) := by
    rw [Metric.tendsto_nhds] at hlim_P hlim_Q ⊢
    intro ε hε
    filter_upwards [hlim_P ε hε, hlim_Q ε hε] with n hnP hnQ
    rw [dist_eq_norm] at hnP hnQ ⊢
    have hsub_eq : diagBlockOp (Polynomial.aeval P (q n)) (Polynomial.aeval Q (q n)) -
        diagBlockOp (cfc (fun x : ℝ ↦ x ^ t) P) (cfc (fun x : ℝ ↦ x ^ t) Q) =
        diagBlockOp (Polynomial.aeval P (q n) - cfc (fun x : ℝ ↦ x ^ t) P)
          (Polynomial.aeval Q (q n) - cfc (fun x : ℝ ↦ x ^ t) Q) := by
      ext x : 1
      simp only [sub_apply, diagBlockOp_apply]
      rfl
    rw [hsub_eq, opNorm_diagBlockOp]
    exact max_lt hnP hnQ
  have hlim_PQ' : Tendsto (fun n ↦ diagBlockOp (Polynomial.aeval P (q n))
      (Polynomial.aeval Q (q n))) atTop
      (nhds (cfc (fun x : ℝ ↦ x ^ t) (diagBlockOp P Q))) := by
    simpa only [hdiag_poly] using hlim_PQ
  exact tendsto_nhds_unique hlim_PQ' hlim_diag

end BlockDiag

end Papers.arxiv_2602_04134
