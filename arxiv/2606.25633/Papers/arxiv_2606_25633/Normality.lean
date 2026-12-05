module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma, "Complex symmetric
   generalized product type operators on weighted Bergman spaces", arXiv:2606.25633,
   https://arxiv.org/abs/2606.25633. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25633.ComplexSymmetric
public import Papers.arxiv_2606_25633.SelfAdjoint

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Normality of Complex Symmetric Weighted Composition-Differentiation Operators (`arXiv:2606.25633`)

Formalization under standard Lean axioms of Section 3, Theorems 3 and 4
of Aakriti Sharma, "Complex symmetric generalized product type operators on weighted Bergman spaces"
(`arXiv:2606.25633`), together with Erratum 5 and Erratum 6 counterexamples and joint
intended-domain non-vacuity witnesses.

## Main declarations

* `theorem3_normal_iff`: repaired Theorem 3 characterization of normal
  $J W_{u_\alpha, \vartheta_\alpha}$-complex symmetric operators $W_{u,\vartheta}^n$ on
  $A_\beta^2(\mathbb{D})$ satisfying the fixed-point hypothesis
  $\vartheta(\overline{\alpha}) = \overline{\alpha}$.
* `erratum5_theorem3_missingFactorial_counterexample`: Erratum 5 counterexample ($n = 2$) refuting
  the un-repaired formula $u(z) = u^{(n)}(0) z^n$ when $1 / n!$ is omitted.
* `theorem3_nonvacuity_witness`: joint non-vacuity witness on $A_{1/2}^2(\mathbb{D})$ ($n = 1$).
* `theorem4_normal_iff`, `theorem4_normal_zero_symbol_iff`: repaired Theorem 4 characterization of
  normal $J W_{u_\alpha, \vartheta_\alpha}$-complex symmetric operators $W_{u,\vartheta}^n$ on
  $A_\beta^2(\mathbb{D})$ satisfying the vanishing-derivative hypothesis
  $\vartheta'(\overline{\alpha}) = 0$.
* `erratum6_theorem4_nonzeroConstSymbol_counterexample`,
  `erratum6_theorem4_firstDeriv_counterexample`: Erratum 6 counterexamples refuting both
  $\vartheta(z) = \vartheta'(0) z$ for non-zero constant symbols and $u'(0)$ in place of
  $u^{(n)}(0) / n!$.
* `theorem4_nonvacuity_witness`: joint non-vacuity witness on $A_{1/2}^2(\mathbb{D})$ ($n = 1$).

## Source correspondence

* Section 3, Theorem 3: `theorem3_normal_iff`,
  `erratum5_theorem3_missingFactorial_counterexample`, `theorem3_nonvacuity_witness`.
* Section 3, Theorem 4: `theorem4_normal_iff`, `theorem4_normal_zero_symbol_iff`,
  `erratum6_theorem4_nonzeroConstSymbol_counterexample`,
  `erratum6_theorem4_firstDeriv_counterexample`, `theorem4_nonvacuity_witness`.

## Formalization Notes

1. **Erratum 5 (Section 3, Theorem 3)**: omits the $1 / n!$ Taylor factor in
   $u(z) = (u^{(n)}(0) / n!) z^n$ (inherited from Theorem 1) and the involution condition
   $\kappa \alpha = \overline{\alpha}$.
2. **Erratum 6 (Section 3, Theorem 4)**: when $\vartheta'(\overline{\alpha}) = 0$, Theorem 1 forces
   $\vartheta(z) \equiv \vartheta(0)$ to be constant on $\mathbb{D}$ rather than $\vartheta(z) =
   \vartheta'(0) z = 0$, and $W_{u,\vartheta}^n = u \otimes K_{\vartheta(0)}^{(n)}$ is normal if
   and only if $u$ is a non-zero scalar multiple of $K_{\vartheta(0)}^{(n)}$, i.e.,
   $u(z) = (u^{(n)}(0) / n!) z^n / (1 - \overline{\vartheta(0)} z)^{\beta + n + 2}$; moreover, the
   paper writes the first derivative $u'(0)$ instead of $u^{(n)}(0) / n!$.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal Real

namespace Papers.arxiv_2606_25633

open Complex.DiskWeightedBergmanSpace

/-! ### Shared Helpers for Normal Operators and Constant Symbols -/

section Helpers

private lemma adjoint_apply_of_isStarNormal_eq_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hN : IsStarNormal T)
    {x : H} {γ : ℂ} (hx : T x = γ • x) : T.adjoint x = star γ • x := by
  let S : H →L[ℂ] H := T - γ • ContinuousLinearMap.id ℂ H
  have hS_adj : S.adjoint = T.adjoint - star γ • ContinuousLinearMap.id ℂ H := by
    rw [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_id, starRingEnd_apply]
  have hSN : IsStarNormal S := by
    rw [isStarNormal_iff, Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint]
    have hT : T.adjoint * T = T * T.adjoint := by
      simpa [Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint] using hN.star_comm_self
    ext y
    have hTy : T.adjoint (T y) = T (T.adjoint y) := DFunLike.congr_fun hT y
    change S.adjoint (S y) = S (S.adjoint y)
    rw [hS_adj]
    dsimp only [S]
    simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      map_sub, map_smul]
    rw [hTy]; module
  have hnorm := ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hSN x
  have hSx : S x = 0 := by simp [S, hx]
  rw [hSx, norm_zero, eq_comm, norm_eq_zero, hS_adj] at hnorm
  exact sub_eq_zero.mp (by simpa using hnorm)

private lemma iteratedDeriv_monomial_self {β : ℝ} [Fact (-1 < β)] (n : ℕ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    iteratedDeriv n (monomial 2 β n : ℂ → ℂ) w = (n.factorial : ℂ) := by
  have hev : (monomial 2 β n : ℂ → ℂ) =ᶠ[𝓝 w] fun z : ℂ ↦ z ^ n := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact monomial_apply_of_mem 2 β n hz
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_pow n n, Nat.descFactorial_self, Nat.sub_self,
    pow_zero, mul_one]

private lemma memLp_weight_of_isBoundedWeightedCompDiff {β : ℝ} [Fact (-1 < β)] {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : IsBoundedWeightedCompDiff β n u ϑ) :
    MemLp u (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) := by
  have hmem := (hW.memLp (monomial 2 β n)).const_smul ((n.factorial : ℂ)⁻¹)
  refine hmem.ae_eq ((ae_mem_ball_weightedDiskAreaMeasure β).mono fun z hz ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, weightedCompDiffFun_apply,
    iteratedDeriv_monomial_self n (hW.mapsTo hz)]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

private lemma weightedCompDiffOp_eq_rankOneOp_of_eqOn_const {β : ℝ} [Fact (-1 < β)] {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : IsBoundedWeightedCompDiff β n u ϑ)
    (hu_mem : MemLp u (ENNReal.ofReal 2) (weightedDiskAreaMeasure β))
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1) (hϑ_const : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = w₀) :
    weightedCompDiffOp β n hW =
      ContinuousLinearMap.rankOneOp
        (mkOfDifferentiableOn 2 β u hW.differentiableOn_weight hu_mem)
        (derivReproducingKernel β n w₀ hw₀) := by
  ext f z hz
  rw [weightedCompDiffOp_apply_of_mem β n hW f hz, hϑ_const z hz,
    ContinuousLinearMap.rankOneOp_apply, DiskWeightedBergmanSpace.smul_apply,
    mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz, inner_derivReproducingKernel n hw₀ f, mul_comm]

end Helpers

/-! ### Section 3, Theorem 3 and Erratum 5 -/

section Theorem3

/-- For `-1 < β`, `n : ℕ`, a bounded weighted composition-differentiation operator `W_{u,ϑ}^n`
with `u` not identically zero on `Metric.ball (0 : ℂ) 1`, and a Möbius conjugation
`moebiusConjugation β α 1 kappa hα (by simp) hkappa` (`α ∈ Metric.ball (0 : ℂ) 1`, `‖kappa‖ = 1`,
`kappa * α = star α`) with respect to which `W_{u,ϑ}^n` is complex symmetric and satisfies
`ϑ (star α) = star α`, `W_{u,ϑ}^n` is normal if and only if
`u z = (iteratedDeriv n u 0 / n.factorial) * z ^ n` and `ϑ z = deriv ϑ 0 * z` for all
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem theorem3_normal_iff {β : ℝ} [Fact (-1 < β)] {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    (hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) {α kappa : ℂ}
    (hα : α ∈ ball (0 : ℂ) 1) (hkappa : ‖kappa‖ = 1) (hka : kappa * α = star α)
    (hcs : ContinuousLinearMap.IsCSymmetric
      (Complex.DiskWeightedBergmanSpace.moebiusConjugation β α 1 kappa hα (by simp) hkappa)
      (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW))
    (hfix : ϑ (star α) = star α) :
    IsStarNormal (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW) ↔
      (∀ z ∈ ball (0 : ℂ) 1, u z = (iteratedDeriv n u 0 / (n.factorial : ℂ)) * z ^ n) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ϑ z = deriv ϑ 0 * z) := by
  constructor
  · intro hN
    obtain ⟨hu_cs, hϑ_cs⟩ := (theorem1_complexSymmetric_iff hW hu_nz hα hkappa hka).mp hcs
    set r₀ : ℝ := 1 - ‖α‖ ^ 2
    have hr₀_pos : 0 < r₀ := by
      have ha1 : ‖α‖ < 1 := mem_ball_zero_iff.mp hα; nlinarith [norm_nonneg α]
    have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
    have hr₀_cpow_ne : (r₀ : ℂ) ^ (β + n + 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hr₀_ne)
    have hden1 : ∀ z : ℂ,
        1 - α * ϑ (star α) + z * (star kappa * ϑ (star α) - α) = (r₀ : ℂ) := fun z ↦ by
      rw [hfix, ← moebiusKernelDen_eq_one_sub_add hka (star α) z,
        moebiusKernelDen_star_alpha_left hka z]
    have hden2 : ∀ z : ℂ,
        1 - ϑ (star α) * α + z * (star kappa * ϑ (star α) - α) = (r₀ : ℂ) := fun z ↦ by
      rw [mul_comm (ϑ (star α)) α]; exact hden1 z
    let γ : ℂ := iteratedDeriv n u (star α) / (n.factorial : ℂ)
    have hu_poly : ∀ z ∈ ball (0 : ℂ) 1, u z = γ * (z - star α) ^ n := fun z hz ↦ by
      have h := hu_cs z hz; rw [hden1 z] at h; dsimp only [γ]
      have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hr₀_cpow_ne, hfac_ne] at h ⊢
      exact h
    have hϑ_aff : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = star α + deriv ϑ (star α) * (z - star α) :=
      fun z hz ↦ by
        have h := hϑ_cs z hz; rw [hden2 z, hfix] at h
        field_simp [hr₀_ne] at h; linear_combination h
    have hγ_ne : γ ≠ 0 := by
      rintro h0; obtain ⟨z₀, hz₀, huz₀⟩ := hu_nz
      exact huz₀ (by rw [hu_poly z₀ hz₀, h0, zero_mul])
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    let K₀ := reproducingKernel β 0 h0
    have hK₀_ev : ∀ w ∈ ball (0 : ℂ) 1,
        (K₀ : ℂ → ℂ) =ᶠ[𝓝 w] fun _ : ℂ ↦ ((β + 1 : ℝ) : ℂ) := fun w hw ↦ by
      filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ
      rw [reproducingKernel_apply_of_mem β 0 h0 hζ, weightedBergmanKernel_def]
      simp
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hTK₀ : weightedCompDiffOp β 0 hW K₀ = γ • K₀ := by
        ext z hz
        rw [weightedCompDiffOp_apply_of_mem β 0 hW K₀ hz, DiskWeightedBergmanSpace.smul_apply,
          hu_poly z hz, pow_zero, mul_one, iteratedDeriv_zero,
          (hK₀_ev (ϑ z) (hW.mapsTo hz)).self_of_nhds, (hK₀_ev z hz).self_of_nhds]
      have hadj := adjoint_apply_of_isStarNormal_eq_smul hN hTK₀
      rw [lemma1_adjoint_reproducingKernel hW h0, hu_poly 0 h0, pow_zero, mul_one] at hadj
      have hker_eq : derivReproducingKernel β 0 (ϑ 0) (hW.mapsTo h0) = K₀ :=
        smul_right_injective _ (star_ne_zero.mpr hγ_ne) hadj
      have hϑ0 : ϑ 0 = 0 := by
        have hin := congrArg (fun f : DiskWeightedBergmanSpace 2 β ↦ ⟪f, monomial 2 β 1⟫_ℂ) hker_eq
        rw [inner_derivReproducingKernel 0 (hW.mapsTo h0) (monomial 2 β 1),
          inner_reproducingKernel h0 (monomial 2 β 1), iteratedDeriv_zero,
          monomial_apply_of_mem 2 β 1 (hW.mapsTo h0), monomial_apply_of_mem 2 β 1 h0,
          pow_one, pow_one] at hin
        exact hin
      have hϑ_lin : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = deriv ϑ (star α) * z := fun z hz ↦ by
        have h0' := hϑ_aff 0 h0; rw [hϑ0] at h0'
        linear_combination hϑ_aff z hz - h0'
      have hder0 : deriv ϑ 0 = deriv ϑ (star α) := by
        have hd_lin : HasDerivAt (fun z : ℂ ↦ deriv ϑ (star α) * z) (deriv ϑ (star α)) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (deriv ϑ (star α))
        rw [← hd_lin.deriv]
        exact Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_ball.mem_nhds h0) hϑ_lin)
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ by rw [hder0]; exact hϑ_lin z hz⟩
      have hu0 := hu_poly 0 h0
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, pow_zero,
        mul_one] at hu0 ⊢
      rw [hu_poly z hz, pow_zero, mul_one, hu0]
    · have hTK₀ : weightedCompDiffOp β n hW K₀ = (0 : ℂ) • K₀ := by
        ext z hz
        rw [weightedCompDiffOp_apply_of_mem β n hW K₀ hz, zero_smul,
          DiskWeightedBergmanSpace.zero_apply, (hK₀_ev (ϑ z) (hW.mapsTo hz)).iteratedDeriv_eq n]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
        rw [iteratedDeriv_succ', deriv_const']; simp
      have hadj := adjoint_apply_of_isStarNormal_eq_smul hN hTK₀
      rw [star_zero, zero_smul, lemma1_adjoint_reproducingKernel hW h0] at hadj
      have hin := congrArg (fun f : DiskWeightedBergmanSpace 2 β ↦ ⟪f, monomial 2 β n⟫_ℂ) hadj
      rw [inner_smul_left, starRingEnd_apply, star_star,
        inner_derivReproducingKernel n (hW.mapsTo h0) (monomial 2 β n),
        iteratedDeriv_monomial_self n (hW.mapsTo h0), inner_zero_left] at hin
      have hu0 : u 0 = 0 :=
        (mul_eq_zero.mp hin).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      have hsa0 : star α = 0 := by
        have h := hu_poly 0 h0
        rw [hu0, zero_sub] at h
        have hpow : (-star α) ^ n = 0 := (mul_eq_zero.mp h.symm).resolve_left hγ_ne
        exact neg_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · have h := hu_poly z hz; dsimp only [γ] at h; simpa [hsa0] using h
      · have h := hϑ_aff z hz; simpa [hsa0] using h
  · rintro ⟨hu_eq, hϑ_eq⟩
    exact ContinuousLinearMap.isDiagonalOnBasis_isStarNormal
      (isDiagonalOnBasis_monomial_weight_symbol hW hu_eq hϑ_eq)

/-- For `β = 0`, `n = 2`, `α = 0`, `kappa = 1`, `u z = z ^ 2`, and `ϑ z = z / 2`, `W_{u,ϑ}^2` is
bounded, normal, and `moebiusConjugation 0 0 1 1`-complex symmetric on `A_0^2(𝔻)` with
`ϑ (star 0) = star 0`, yet `u (1 / 2) = 1 / 4 ≠ 1 / 2 = iteratedDeriv 2 u 0 * (1 / 2) ^ 2` when the
`1 / n!` factor is omitted. -/
theorem erratum5_theorem3_missingFactorial_counterexample :
    ∃ hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff
        0 2 (fun z : ℂ ↦ z ^ 2) (fun z : ℂ ↦ z / 2),
      (∃ z₀ ∈ ball (0 : ℂ) 1, (fun z : ℂ ↦ z ^ 2) z₀ ≠ 0) ∧
      ContinuousLinearMap.IsCSymmetric
        (Complex.DiskWeightedBergmanSpace.moebiusConjugation
          0 0 1 1 (by simp) (by simp) (by simp))
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 2 hW) ∧
      (fun z : ℂ ↦ z / 2) (star (0 : ℂ)) = star (0 : ℂ) ∧
      IsStarNormal (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 2 hW) ∧
      (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧
      (fun z : ℂ ↦ z ^ 2) (1 / 2) ≠
        iteratedDeriv 2 (fun z : ℂ ↦ z ^ 2) 0 * (1 / 2 : ℂ) ^ 2 := by
  let u : ℂ → ℂ := fun z ↦ z ^ 2
  let ϑ : ℂ → ℂ := fun z ↦ z / 2
  have hW : IsBoundedWeightedCompDiff 0 2 u ϑ :=
    isBoundedWeightedCompDiff_of_supNorm_lt_one 0 2 (differentiableOn_pow 2)
      (differentiable_id.div_const 2).differentiableOn (by norm_num : (1 / 2 : ℝ) < 1)
      (fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        dsimp only [ϑ]; rw [norm_div, Complex.norm_ofNat]; linarith)
      (fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        dsimp only [u]; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz1.le)
  have hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0 :=
    ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num, by dsimp only [u]; norm_num⟩
  have hu_iter2 : iteratedDeriv 2 u 0 = 2 := by
    have h := iteratedDeriv_sub_pow_mul (a := (0 : ℂ)) 2 (analyticAt_const (v := (1 : ℂ)))
    simp [u] at h ⊢
  have hϑ_der : deriv ϑ 0 = 1 / 2 := by
    have hd := ((hasDerivAt_id (0 : ℂ)).div_const 2).deriv; simp [ϑ] at hd ⊢
  have hcs : ContinuousLinearMap.IsCSymmetric
      (moebiusConjugation 0 0 1 1 (by simp) (by simp) (by simp)) (weightedCompDiffOp 0 2 hW) :=
    (theorem1_complexSymmetric_iff hW hu_nz (by simp) (by simp) (by simp)).mpr
      ⟨fun z _ ↦ by simp [hu_iter2, ϑ]; rfl,
       fun z _ ↦ by simp [hϑ_der, show ϑ 0 = 0 by simp [ϑ]]; dsimp only [ϑ]; norm_num; ring⟩
  have hN : IsStarNormal (weightedCompDiffOp 0 2 hW) :=
    ContinuousLinearMap.isDiagonalOnBasis_isStarNormal
      (isDiagonalOnBasis_monomial_weight_symbol hW (a := 1) (c := 1 / 2)
        (fun z _ ↦ by simp [u]) (fun z _ ↦ by dsimp only [ϑ]; ring))
  refine ⟨hW, hu_nz, hcs, by simp, hN, by rw [mem_ball_zero_iff]; norm_num, ?_⟩
  rw [hu_iter2]; dsimp only [u]; norm_num

/-- Explicit bounded, normal, `moebiusConjugation`-complex symmetric weighted
composition-differentiation operator of order `n = 1` on `DiskWeightedBergmanSpace 2 (1 / 2)`
satisfying `ϑ (star α) = star α` with non-zero weight `u z = z` and symbol `ϑ z = z / 2`. -/
theorem theorem3_nonvacuity_witness :
    ∃ (u ϑ : ℂ → ℂ)
      (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff (1 / 2) 1 u ϑ)
      (hα : (0 : ℂ) ∈ ball (0 : ℂ) 1) (hkappa : ‖(1 : ℂ)‖ = 1),
      (∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) ∧
      (1 : ℂ) * (0 : ℂ) = star (0 : ℂ) ∧
      ϑ (star (0 : ℂ)) = star (0 : ℂ) ∧
      ContinuousLinearMap.IsCSymmetric
        (Complex.DiskWeightedBergmanSpace.moebiusConjugation
          (1 / 2) 0 1 1 hα (by simp) hkappa)
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp (1 / 2) 1 hW) ∧
      IsStarNormal (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp (1 / 2) 1 hW) := by
  let u : ℂ → ℂ := fun z ↦ z
  let ϑ : ℂ → ℂ := fun z ↦ z / 2
  have hW : IsBoundedWeightedCompDiff (1 / 2) 1 u ϑ :=
    isBoundedWeightedCompDiff_of_supNorm_lt_one (1 / 2) 1 differentiableOn_id
      (differentiable_id.div_const 2).differentiableOn (by norm_num : (1 / 2 : ℝ) < 1)
      (fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        dsimp only [ϑ]; rw [norm_div, Complex.norm_ofNat]; linarith)
      (fun z hz ↦ (mem_ball_zero_iff.mp hz).le)
  have hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0 :=
    ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num, by dsimp only [u]; norm_num⟩
  have hϑ_der : deriv ϑ 0 = 1 / 2 := by
    have hd := ((hasDerivAt_id (0 : ℂ)).div_const 2).deriv; simp [ϑ] at hd ⊢
  have hcs : ContinuousLinearMap.IsCSymmetric
      (moebiusConjugation (1 / 2) 0 1 1 (by simp) (by simp) (by simp))
      (weightedCompDiffOp (1 / 2) 1 hW) :=
    (theorem1_complexSymmetric_iff hW hu_nz (by simp) (by simp) (by simp)).mpr
      ⟨fun z _ ↦ by simp [u, ϑ],
       fun z _ ↦ by simp [hϑ_der, show ϑ 0 = 0 by simp [ϑ]]; dsimp only [ϑ]; norm_num; ring⟩
  have hN : IsStarNormal (weightedCompDiffOp (1 / 2) 1 hW) :=
    ContinuousLinearMap.isDiagonalOnBasis_isStarNormal
      (isDiagonalOnBasis_monomial_weight_symbol hW (a := 1) (c := 1 / 2)
        (fun z _ ↦ by simp [u]) (fun z _ ↦ by dsimp only [ϑ]; ring))
  exact ⟨u, ϑ, hW, by simp, by simp, hu_nz, by simp, by simp [ϑ], hcs, hN⟩

end Theorem3

/-! ### Section 3, Theorem 4 and Erratum 6 -/

section Theorem4

/-- For `-1 < β`, `n : ℕ`, a bounded weighted composition-differentiation operator `W_{u,ϑ}^n`
with `u` not identically zero on `Metric.ball (0 : ℂ) 1`, and a Möbius conjugation
`moebiusConjugation β α 1 kappa hα (by simp) hkappa` (`α ∈ Metric.ball (0 : ℂ) 1`, `‖kappa‖ = 1`,
`kappa * α = star α`) with respect to which `W_{u,ϑ}^n` is complex symmetric and satisfies
`deriv ϑ (star α) = 0`, `W_{u,ϑ}^n` is normal if and only if
`u z = (iteratedDeriv n u 0 / n.factorial) * z ^ n / (1 - star (ϑ 0) * z) ^ (β + n + 2)` and
`ϑ z = ϑ 0` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem theorem4_normal_iff {β : ℝ} [Fact (-1 < β)] {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    (hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) {α kappa : ℂ}
    (hα : α ∈ ball (0 : ℂ) 1) (hkappa : ‖kappa‖ = 1) (hka : kappa * α = star α)
    (hcs : ContinuousLinearMap.IsCSymmetric
      (Complex.DiskWeightedBergmanSpace.moebiusConjugation β α 1 kappa hα (by simp) hkappa)
      (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW))
    (hder : deriv ϑ (star α) = 0) :
    IsStarNormal (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW) ↔
      (∀ z ∈ ball (0 : ℂ) 1,
        u z = (iteratedDeriv n u 0 / (n.factorial : ℂ)) * z ^ n /
          (1 - star (ϑ 0) * z) ^ (β + n + 2 : ℂ)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ϑ z = ϑ 0) := by
  obtain ⟨_, hϑ_cs⟩ := (theorem1_complexSymmetric_iff hW hu_nz hα hkappa hka).mp hcs
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hϑ_const_sa : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = ϑ (star α) := fun z hz ↦ by
    have h := hϑ_cs z hz; rw [hder] at h; simpa using h
  have hϑ0_eq : ϑ 0 = ϑ (star α) := hϑ_const_sa 0 h0
  have hϑ_const : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = ϑ 0 := fun z hz ↦
    (hϑ_const_sa z hz).trans hϑ0_eq.symm
  let w₀ : ℂ := ϑ 0
  have hw₀ : w₀ ∈ ball (0 : ℂ) 1 := hW.mapsTo h0
  have hu_mem := memLp_weight_of_isBoundedWeightedCompDiff hW
  let u_elt := mkOfDifferentiableOn 2 β u hW.differentiableOn_weight hu_mem
  let k_elt := derivReproducingKernel β n w₀ hw₀
  have hrank : weightedCompDiffOp β n hW = ContinuousLinearMap.rankOneOp u_elt k_elt :=
    weightedCompDiffOp_eq_rankOneOp_of_eqOn_const hW hu_mem hw₀ hϑ_const
  have hu_ne : u_elt ≠ 0 := fun h ↦ by
    obtain ⟨z₀, hz₀, huz₀⟩ := hu_nz
    have hz := congrArg (fun f : DiskWeightedBergmanSpace 2 β ↦ f z₀) h
    rw [mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz₀,
      DiskWeightedBergmanSpace.zero_apply] at hz
    exact huz₀ hz
  have hk_ne : k_elt ≠ 0 := fun h ↦ by
    have hin := congrArg (fun f : DiskWeightedBergmanSpace 2 β ↦ ⟪f, monomial 2 β n⟫_ℂ) h
    rw [inner_derivReproducingKernel n hw₀ (monomial 2 β n), iteratedDeriv_monomial_self n hw₀,
      inner_zero_left] at hin
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) hin
  have hβ : -1 < β := Fact.out
  let Ksa : ℂ := ((β + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ))
  have hKsa_ne : Ksa ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Complex.ofReal_ne_zero.mpr (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]))
  rw [hrank, ContinuousLinearMap.isStarNormal_rankOneOp_iff u_elt k_elt hu_ne hk_ne]
  constructor
  · rintro ⟨c, hc⟩
    have hu_c : ∀ z ∈ ball (0 : ℂ) 1,
        u z = (c * Ksa) * z ^ n * (1 - star w₀ * z) ^ (-(β + n + 2 : ℂ)) := fun z hz ↦ by
      have hcz := congrArg (fun f : DiskWeightedBergmanSpace 2 β ↦ f z) hc
      rw [mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz, DiskWeightedBergmanSpace.smul_apply,
        derivReproducingKernel_apply_of_mem β n w₀ hw₀ hz, weightedBergmanDerivKernel_def] at hcz
      dsimp only [Ksa]; linear_combination hcz
    have hg_an : AnalyticAt ℂ
        (fun z : ℂ ↦ (c * Ksa) * (1 - star w₀ * z) ^ (-(β + n + 2 : ℂ))) 0 :=
      analyticAt_const.mul (analyticAt_cpow_const (f := fun z : ℂ ↦ 1 - star w₀ * z)
        (by fun_prop) (by simp : (1 - star w₀ * (0 : ℂ)) ∈ slitPlane) (-(β + n + 2 : ℂ)))
    have hev : u =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦
        (z - 0) ^ n * ((c * Ksa) * (1 - star w₀ * z) ^ (-(β + n + 2 : ℂ))) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with z hz
      rw [hu_c z hz, sub_zero]; ring
    have hiter : iteratedDeriv n u 0 / (n.factorial : ℂ) = c * Ksa := by
      rw [hev.iteratedDeriv_eq n, iteratedDeriv_sub_pow_mul n hg_an]
      simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one]
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    refine ⟨fun z hz ↦ ?_, hϑ_const⟩
    rw [hu_c z hz, hiter, Complex.cpow_neg, div_eq_mul_inv]
  · rintro ⟨hu_eq, _⟩
    refine ⟨(iteratedDeriv n u 0 / (n.factorial : ℂ)) / Ksa, ?_⟩
    ext z hz
    rw [mkOfDifferentiableOn_apply_of_mem 2 β _ _ _ hz, DiskWeightedBergmanSpace.smul_apply,
      derivReproducingKernel_apply_of_mem β n w₀ hw₀ hz, weightedBergmanDerivKernel_def,
      show ((β + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ)) * z ^ n *
          (1 - star w₀ * z) ^ (-(β + n + 2 : ℂ)) =
        Ksa * z ^ n * (1 - star w₀ * z) ^ (-(β + n + 2 : ℂ)) by dsimp only [Ksa],
      hu_eq z hz, div_eq_mul_inv, ← Complex.cpow_neg]
    dsimp only [w₀]
    field_simp [hKsa_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Specialization of `theorem4_normal_iff` when the constant symbol vanishes (`ϑ (star α) = 0`),
recovering `u z = (iteratedDeriv n u 0 / n.factorial) * z ^ n` and `ϑ z = 0`. -/
theorem theorem4_normal_zero_symbol_iff {β : ℝ} [Fact (-1 < β)] {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    (hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) {α kappa : ℂ}
    (hα : α ∈ ball (0 : ℂ) 1) (hkappa : ‖kappa‖ = 1) (hka : kappa * α = star α)
    (hcs : ContinuousLinearMap.IsCSymmetric
      (Complex.DiskWeightedBergmanSpace.moebiusConjugation β α 1 kappa hα (by simp) hkappa)
      (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW))
    (hder : deriv ϑ (star α) = 0) (hzero : ϑ (star α) = 0) :
    IsStarNormal (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW) ↔
      (∀ z ∈ ball (0 : ℂ) 1, u z = (iteratedDeriv n u 0 / (n.factorial : ℂ)) * z ^ n) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ϑ z = 0) := by
  obtain ⟨_, hϑ_cs⟩ := (theorem1_complexSymmetric_iff hW hu_nz hα hkappa hka).mp hcs
  have hϑ0 : ϑ 0 = 0 := by
    have h := hϑ_cs 0 (mem_ball_self zero_lt_one)
    rw [hder, hzero] at h; simpa using h
  rw [theorem4_normal_iff hW hu_nz hα hkappa hka hcs hder]
  simp [hϑ0]

/-- For `β = 0`, `n = 1`, `α = 0`, `kappa = 1`, `ϑ z = Complex.I / 4`, and
`u z = z / (1 + (Complex.I / 4) * z) ^ (3 : ℂ)`, `W_{u,ϑ}^1` is bounded, self-adjoint (hence
normal), and `moebiusConjugation 0 0 1 1`-complex symmetric on `A_0^2(𝔻)` with
`deriv ϑ (star 0) = 0`, yet `ϑ (1 / 2) = Complex.I / 4 ≠ deriv ϑ 0 * (1 / 2)` and
`u (1 / 2) ≠ deriv u 0 * (1 / 2) ^ 1`. -/
theorem erratum6_theorem4_nonzeroConstSymbol_counterexample :
    ∃ (u ϑ : ℂ → ℂ)
      (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff 0 1 u ϑ),
      (∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) ∧
      deriv ϑ (star (0 : ℂ)) = 0 ∧
      ContinuousLinearMap.IsCSymmetric
        (Complex.DiskWeightedBergmanSpace.moebiusConjugation
          0 0 1 1 (by simp) (by simp) (by simp))
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 1 hW) ∧
      IsStarNormal (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 1 hW) ∧
      (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧
      ϑ (1 / 2) ≠ deriv ϑ 0 * (1 / 2) ∧
      u (1 / 2) ≠ deriv u 0 * (1 / 2 : ℂ) ^ 1 := by
  let u : ℂ → ℂ := fun z ↦ z / (1 + (Complex.I / 4) * z) ^ (3 : ℂ)
  let ϑ : ℂ → ℂ := fun _ ↦ Complex.I / 4
  have hW_raw := isBoundedWeightedCompDiff_fracLinear 0 1 0 (Complex.I / 4)
    (-(Complex.I / 4)) 0 (by norm_num : (0 : ℝ) ≤ 3)
    (by rw [norm_neg, norm_div, Complex.norm_I]; norm_num)
    (by rw [norm_div, Complex.norm_I, norm_zero, show ‖(4 : ℂ)‖ = 4 by norm_num]; norm_num)
  rw [show (fun z : ℂ ↦ (z - 0) ^ 1 / (1 - -(Complex.I / 4) * z) ^ ((3 : ℝ) : ℂ)) = u by
      ext z; dsimp only [u]
      rw [sub_zero, pow_one, neg_mul, sub_neg_eq_add, show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num],
    show (fun z : ℂ ↦ Complex.I / 4 + 0 * (z - 0) / (1 - -(Complex.I / 4) * z)) = ϑ by
      ext z; simp [ϑ]] at hW_raw
  have hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0 := ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num,
    div_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (by
      rw [show (1 : ℂ) + (Complex.I / 4) * (1 / 2) = 1 - -(Complex.I / 8) * 1 by ring]
      exact one_sub_mul_mem_slitPlane_of_norm_lt_one (u := -(Complex.I / 8)) (v := 1)
        (by rw [mul_one, norm_neg, norm_div, Complex.norm_I]; norm_num)))))⟩
  have hu_der0 : deriv u 0 = 1 := by
    have hg : AnalyticAt ℂ (fun z : ℂ ↦ (1 + (Complex.I / 4) * z) ^ (-(3 : ℂ))) 0 :=
      analyticAt_cpow_const (f := fun z : ℂ ↦ 1 + (Complex.I / 4) * z) (by fun_prop)
        (by simp : (1 + (Complex.I / 4) * (0 : ℂ)) ∈ slitPlane) (-(3 : ℂ))
    have hev : u =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ ↦ (z - 0) ^ 1 * (1 + (Complex.I / 4) * z) ^ (-(3 : ℂ)) := by
      filter_upwards with z; simp [u, div_eq_mul_inv, Complex.cpow_neg]
    have h := hev.iteratedDeriv_eq 1
    rw [iteratedDeriv_one, iteratedDeriv_sub_pow_mul 1 hg] at h
    simpa using h
  have hcs : ContinuousLinearMap.IsCSymmetric
      (moebiusConjugation 0 0 1 1 (by simp) (by simp) (by simp))
      (weightedCompDiffOp 0 1 hW_raw) :=
    (theorem1_complexSymmetric_iff hW_raw hu_nz (by simp) (by simp) (by simp)).mpr
      ⟨fun z _ ↦ by
        simp only [star_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero, Complex.ofReal_one, Complex.one_cpow, one_mul, iteratedDeriv_one, hu_der0,
          Nat.factorial_one, Nat.cast_one, div_one, pow_one, zero_mul, star_one]
        dsimp only [u, ϑ]
        rw [show ((0 : ℝ) + 1 + 2 : ℂ) = (3 : ℂ) by norm_num, mul_comm z (Complex.I / 4)],
       fun z _ ↦ by simp [ϑ]⟩
  have hstar_c1 : star (Complex.I / 4) = -(Complex.I / 4) := by
    rw [Complex.star_def, map_div₀, Complex.conj_I, map_ofNat]; ring
  have hsa : IsSelfAdjoint (weightedCompDiffOp 0 1 hW_raw) :=
    (theorem2_selfAdjoint_iff hW_raw hu_nz).mpr ⟨1, 0, Complex.I / 4,
      by rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num, by norm_num,
      fun z _ ↦ by
        rw [hstar_c1, neg_mul, sub_neg_eq_add, Complex.ofReal_one, one_mul, pow_one,
          show ((0 : ℝ) + (1 : ℕ) + 2 : ℂ) = (3 : ℂ) by norm_num],
      fun z _ ↦ by simp [ϑ]⟩
  refine ⟨u, ϑ, hW_raw, hu_nz, by simp [ϑ], hcs, hsa.isStarNormal,
    by rw [mem_ball_zero_iff]; norm_num, ?_, ?_⟩
  · simp only [ϑ, deriv_const', zero_mul]
    intro h; have him := congrArg Complex.im h; norm_num at him
  · rw [hu_der0, pow_one, one_mul]
    dsimp only [u]
    rw [show ((1 : ℂ) + (Complex.I / 4) * (1 / 2)) ^ (3 : ℂ) = (1 + Complex.I / 8) ^ 3 by
      rw [show (1 : ℂ) + (Complex.I / 4) * (1 / 2) = 1 + Complex.I / 8 by ring]; simp]
    intro h
    have hden_ne : (1 + Complex.I / 8) ^ 3 ≠ 0 := pow_ne_zero 3 (by
      intro h0; have hre := congrArg Complex.re h0; norm_num at hre)
    have h1 : (1 / 2 : ℂ) = (1 / 2 : ℂ) * (1 + Complex.I / 8) ^ 3 :=
      (div_eq_iff hden_ne).mp h
    have him := congrArg Complex.im h1
    have hcub : (1 / 2 : ℂ) * (1 + Complex.I / 8) ^ 3 =
        (61 / 128 : ℂ) + (191 / 1024 : ℂ) * Complex.I := by
      have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      calc (1 / 2 : ℂ) * (1 + Complex.I / 8) ^ 3
          = (1 / 2 : ℂ) * (1 + 3 * (Complex.I / 8) + 3 * (Complex.I ^ 2 / 64) +
              Complex.I ^ 3 / 512) := by ring
        _ = (61 / 128 : ℂ) + (191 / 1024 : ℂ) * Complex.I := by
            rw [Complex.I_sq, hi3]; ring
    rw [hcub] at him; norm_num at him

/-- For `β = 0`, `n = 2`, `α = 0`, `kappa = 1`, `ϑ z = 0`, and `u z = z ^ 2`, `W_{u,ϑ}^2` is
bounded, normal, and `moebiusConjugation 0 0 1 1`-complex symmetric on `A_0^2(𝔻)` with
`deriv ϑ (star 0) = 0`, yet `deriv u 0 = 0` so `u (1 / 2) = 1 / 4 ≠ deriv u 0 * (1 / 2) ^ 2`. -/
theorem erratum6_theorem4_firstDeriv_counterexample :
    ∃ hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff
        0 2 (fun z : ℂ ↦ z ^ 2) (fun _ : ℂ ↦ (0 : ℂ)),
      (∃ z₀ ∈ ball (0 : ℂ) 1, (fun z : ℂ ↦ z ^ 2) z₀ ≠ 0) ∧
      deriv (fun _ : ℂ ↦ (0 : ℂ)) (star (0 : ℂ)) = 0 ∧
      ContinuousLinearMap.IsCSymmetric
        (Complex.DiskWeightedBergmanSpace.moebiusConjugation
          0 0 1 1 (by simp) (by simp) (by simp))
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 2 hW) ∧
      IsStarNormal (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 2 hW) ∧
      (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧
      (fun z : ℂ ↦ z ^ 2) (1 / 2) ≠
        deriv (fun z : ℂ ↦ z ^ 2) 0 * (1 / 2 : ℂ) ^ 2 := by
  let u : ℂ → ℂ := fun z ↦ z ^ 2
  let ϑ : ℂ → ℂ := fun _ ↦ 0
  have hW : IsBoundedWeightedCompDiff 0 2 u ϑ :=
    isBoundedWeightedCompDiff_of_supNorm_lt_one (r := 0) (M := 1) 0 2 (differentiableOn_pow 2)
      (differentiableOn_const 0) zero_lt_one (fun _ _ ↦ by simp [ϑ])
      (fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        dsimp only [u]; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz1.le)
  have hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0 :=
    ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num, by dsimp only [u]; norm_num⟩
  have hu_iter2 : iteratedDeriv 2 u 0 = 2 := by
    have h := iteratedDeriv_sub_pow_mul (a := (0 : ℂ)) 2 (analyticAt_const (v := (1 : ℂ)))
    simp [u] at h ⊢
  have hcs : ContinuousLinearMap.IsCSymmetric
      (moebiusConjugation 0 0 1 1 (by simp) (by simp) (by simp)) (weightedCompDiffOp 0 2 hW) :=
    (theorem1_complexSymmetric_iff hW hu_nz (by simp) (by simp) (by simp)).mpr
      ⟨fun z _ ↦ by simp [hu_iter2, ϑ]; rfl, fun z _ ↦ by simp [ϑ]⟩
  have hN : IsStarNormal (weightedCompDiffOp 0 2 hW) :=
    ContinuousLinearMap.isDiagonalOnBasis_isStarNormal
      (isDiagonalOnBasis_monomial_weight_symbol hW (a := 1) (c := 0)
        (fun z _ ↦ by simp [u]) (fun z _ ↦ by simp [ϑ]))
  refine ⟨hW, hu_nz, by simp, hcs, hN, by rw [mem_ball_zero_iff]; norm_num, ?_⟩
  simp [show deriv (fun z : ℂ ↦ z ^ 2) 0 = 0 by simp]

/-- Explicit bounded, normal, `moebiusConjugation`-complex symmetric weighted
composition-differentiation operator of order `n = 1` on `DiskWeightedBergmanSpace 2 (1 / 2)`
satisfying `deriv ϑ (star α) = 0` with non-zero constant symbol `ϑ z = Complex.I / 4` and weight
`u z = z / (1 + (Complex.I / 4) * z) ^ (7 / 2)`. -/
theorem theorem4_nonvacuity_witness :
    ∃ (u ϑ : ℂ → ℂ)
      (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff (1 / 2) 1 u ϑ)
      (hα : (0 : ℂ) ∈ ball (0 : ℂ) 1) (hkappa : ‖(1 : ℂ)‖ = 1),
      (∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) ∧
      (1 : ℂ) * (0 : ℂ) = star (0 : ℂ) ∧
      deriv ϑ (star (0 : ℂ)) = 0 ∧
      ϑ 0 ≠ 0 ∧
      ContinuousLinearMap.IsCSymmetric
        (Complex.DiskWeightedBergmanSpace.moebiusConjugation
          (1 / 2) 0 1 1 hα (by simp) hkappa)
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp (1 / 2) 1 hW) ∧
      IsStarNormal (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp (1 / 2) 1 hW) := by
  let u : ℂ → ℂ := fun z ↦ z / (1 + (Complex.I / 4) * z) ^ (7 / 2 : ℂ)
  let ϑ : ℂ → ℂ := fun _ ↦ Complex.I / 4
  have hW_raw := isBoundedWeightedCompDiff_fracLinear (1 / 2) 1 0 (Complex.I / 4)
    (-(Complex.I / 4)) 0 (by norm_num : (0 : ℝ) ≤ 7 / 2)
    (by rw [norm_neg, norm_div, Complex.norm_I]; norm_num)
    (by rw [norm_div, Complex.norm_I, norm_zero, show ‖(4 : ℂ)‖ = 4 by norm_num]; norm_num)
  rw [show (fun z : ℂ ↦ (z - 0) ^ 1 / (1 - -(Complex.I / 4) * z) ^ ((7 / 2 : ℝ) : ℂ)) = u by
      ext z; dsimp only [u]
      rw [sub_zero, pow_one, neg_mul, sub_neg_eq_add,
        show ((7 / 2 : ℝ) : ℂ) = (7 / 2 : ℂ) by push_cast; norm_num],
    show (fun z : ℂ ↦ Complex.I / 4 + 0 * (z - 0) / (1 - -(Complex.I / 4) * z)) = ϑ by
      ext z; simp [ϑ]] at hW_raw
  have hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0 := ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num,
    div_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (by
      rw [show (1 : ℂ) + (Complex.I / 4) * (1 / 2) = 1 - -(Complex.I / 8) * 1 by ring]
      exact one_sub_mul_mem_slitPlane_of_norm_lt_one (u := -(Complex.I / 8)) (v := 1)
        (by rw [mul_one, norm_neg, norm_div, Complex.norm_I]; norm_num)))))⟩
  have hu_der0 : deriv u 0 = 1 := by
    have hg : AnalyticAt ℂ (fun z : ℂ ↦ (1 + (Complex.I / 4) * z) ^ (-(7 / 2 : ℂ))) 0 :=
      analyticAt_cpow_const (f := fun z : ℂ ↦ 1 + (Complex.I / 4) * z) (by fun_prop)
        (by simp : (1 + (Complex.I / 4) * (0 : ℂ)) ∈ slitPlane) (-(7 / 2 : ℂ))
    have hev : u =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ ↦ (z - 0) ^ 1 * (1 + (Complex.I / 4) * z) ^ (-(7 / 2 : ℂ)) := by
      filter_upwards with z; simp [u, div_eq_mul_inv, Complex.cpow_neg]
    have h := hev.iteratedDeriv_eq 1
    rw [iteratedDeriv_one, iteratedDeriv_sub_pow_mul 1 hg] at h
    simpa using h
  have hcs : ContinuousLinearMap.IsCSymmetric
      (moebiusConjugation (1 / 2) 0 1 1 (by simp) (by simp) (by simp))
      (weightedCompDiffOp (1 / 2) 1 hW_raw) :=
    (theorem1_complexSymmetric_iff hW_raw hu_nz (by simp) (by simp) (by simp)).mpr
      ⟨fun z _ ↦ by
        simp only [star_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero, Complex.ofReal_one, Complex.one_cpow, one_mul, iteratedDeriv_one, hu_der0,
          Nat.factorial_one, Nat.cast_one, div_one, pow_one, zero_mul, star_one]
        dsimp only [u, ϑ]
        rw [show ((1 / 2 : ℝ) + 1 + 2 : ℂ) = (7 / 2 : ℂ) by norm_num, mul_comm z (Complex.I / 4)],
       fun z _ ↦ by simp [ϑ]⟩
  have hstar_c1 : star (Complex.I / 4) = -(Complex.I / 4) := by
    rw [Complex.star_def, map_div₀, Complex.conj_I, map_ofNat]; ring
  have hsa : IsSelfAdjoint (weightedCompDiffOp (1 / 2) 1 hW_raw) :=
    (theorem2_selfAdjoint_iff hW_raw hu_nz).mpr ⟨1, 0, Complex.I / 4,
      by rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num, by norm_num,
      fun z _ ↦ by
        rw [hstar_c1, neg_mul, sub_neg_eq_add, Complex.ofReal_one, one_mul, pow_one,
          show ((1 / 2 : ℝ) + (1 : ℕ) + 2 : ℂ) = (7 / 2 : ℂ) by norm_num],
      fun z _ ↦ by simp [ϑ]⟩
  exact ⟨u, ϑ, hW_raw, by simp, by simp, hu_nz, by simp, by simp [ϑ],
    by dsimp only [ϑ]; intro h; have him := congrArg Complex.im h; norm_num at him,
    hcs, hsa.isStarNormal⟩

end Theorem4

end Papers.arxiv_2606_25633

end

end
