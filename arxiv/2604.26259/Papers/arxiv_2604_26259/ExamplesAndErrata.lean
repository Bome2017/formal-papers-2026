module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Closing in on the
   kernel of an operator between Banach spaces", arXiv:2604.26259,
   https://arxiv.org/abs/2604.26259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.arxiv_2604_26259.Defs
public import Papers.arxiv_2604_26259.ZStability
public import Papers.arxiv_2604_26259.MainTheorem

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Concrete instantiations and counterexamples on canonical normed and Banach spaces for
Douglas S. Bridges, *Closing in on the kernel of an operator between Banach spaces*
(`arXiv:2604.26259`).

## Main declarations

* `Papers.arxiv_2604_26259.nonvacuity_proj_fst`: joint satisfiability of all hypotheses of
  `thm_apr21c1` on the canonical projection `LinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →ₗ[ℝ] ℝ` with
  nontrivial 1-dimensional kernel.
* `Papers.arxiv_2604_26259.erratum_apr20p1_counterexample`: nonzero unbounded linear functional
  on the finitely supported sequences inside `lp (fun _ : ℕ ↦ ℝ) ⊤` showing that `δ_r = 0` exists
  for every `r > 0` while `0 < δ_r` and normability fail (`apr20p1`, line 224).
* `Papers.arxiv_2604_26259.erratum_apr21p1_counterexample`: multiplication by `2` on `ℝ` showing
  that `δ_1 = 2 ≠ 1 * ‖T‖⁻¹ = 1 / 2`, confirming `δ_r = r * ‖T⁻¹‖⁻¹` (`apr21p1`, line 404).

## Source correspondence

* `nonvacuity_proj_fst`: intended-domain witness for Theorem `apr21c1`
  (`close_to_the_kernel_010526.tex`, lines 487–496).
* `erratum_apr20p1_counterexample`: counterexample for Proposition `apr20p1` `(c)`
  (`close_to_the_kernel_010526.tex`, lines 202–235 and 300).
* `erratum_apr21p1_counterexample`: counterexample for Proposition `apr21p1` formula
  (`close_to_the_kernel_010526.tex`, lines 403–404 and 437).

## Formalization Notes

* Formalizes compiling counterexamples for both statement discrepancies documented in
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2604_26259

@[expose] public section

section IntendedDomainNonVacuity

/-- For the first coordinate projection `T = LinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →ₗ[ℝ] ℝ`, the distance
from `(x₁, x₂)` to `ker T` equals `|x₁|`. -/
private lemma infDist_ker_fst (p : ℝ × ℝ) :
    Metric.infDist p (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) : Set (ℝ × ℝ)) = |p.1| := by
  have hmem : (0, p.2) ∈ (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) : Set (ℝ × ℝ)) := by
    simp [LinearMap.mem_ker]
  have hle : Metric.infDist p (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) : Set (ℝ × ℝ)) ≤ |p.1| := by
    calc
      Metric.infDist p (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) : Set (ℝ × ℝ)) ≤
          dist p (0, p.2) := Metric.infDist_le_dist_of_mem hmem
      _ = |p.1| := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp
  have hge : |p.1| ≤ Metric.infDist p (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) : Set (ℝ × ℝ)) := by
    have : Nonempty (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) : Set (ℝ × ℝ)) :=
      ⟨⟨(0, 0), by simp [LinearMap.mem_ker]⟩⟩
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun ⟨q, hq⟩ ↦ ?_
    have hq1 : q.1 = 0 := by simpa [LinearMap.mem_ker] using hq
    rw [Prod.dist_eq, Real.dist_eq, hq1, sub_zero]
    exact le_max_left _ _
  exact le_antisymm hle hge

/-- **Intended-domain non-vacuity witness for `thm_apr21c1`**: the projection
`LinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →ₗ[ℝ] ℝ` on the separable Banach space `ℝ × ℝ` satisfies every
hypothesis of `thm_apr21c1` simultaneously with a nontrivial kernel and `δ_1 = 1`, hence is
uniformly Z-stable on `ℝ × ℝ`. -/
theorem nonvacuity_proj_fst :
    let T : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
    T ≠ 0 ∧
    SeqContinuous T ∧
    Function.Surjective T ∧
    IsLocated (LinearMap.ker T : Set (ℝ × ℝ)) ∧
    IsGLB (kernelDistOuterSet T 1) 1 ∧
    IsUniformlyZStableOn T Set.univ := by
  intro T
  have hne : T ≠ 0 := by
    intro h0
    have h1 : T (1, 0) = 0 := by simp [h0]
    simp [T] at h1
  have hseq : SeqContinuous T := continuous_fst.seqContinuous
  have hsurj : Function.Surjective T := fun y ↦ ⟨(y, 0), rfl⟩
  have hker : IsLocated (LinearMap.ker T : Set (ℝ × ℝ)) :=
    isLocated_of_nonempty ⟨0, by simp⟩
  have hglb : IsGLB (kernelDistOuterSet T 1) 1 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [infDist_ker_fst] at hp
      simpa [T, Real.norm_eq_abs] using hp
    · intro L hL
      exact hL ⟨(1, 0), by rw [infDist_ker_fst]; simp, by simp [T]⟩
  refine ⟨hne, hseq, hsurj, hker, hglb, ?_⟩
  exact thm_apr21c1 hne hseq hsurj hker ⟨1, zero_lt_one, 1, hglb⟩

end IntendedDomainNonVacuity

section ErrataCounterexamples

/-- The sequence space `ℓ∞(ℕ, ℝ)` used to construct the finitely supported subspace `c₀₀`. -/
abbrev SeqLInf := lp (fun _ : ℕ ↦ ℝ) ⊤

/-- The `n`-th standard unit vector in `ℓ∞(ℕ, ℝ)`. -/
noncomputable def unitVecLInf (n : ℕ) : SeqLInf :=
  lp.single ⊤ n (1 : ℝ)

/-- Linear independence of the standard unit vectors in `ℓ∞(ℕ, ℝ)`. -/
theorem linearIndependent_unitVecLInf : LinearIndependent ℝ unitVecLInf := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h0 : (∑ j ∈ s, g j • unitVecLInf j) i = (0 : SeqLInf) i := by
    rw [hg]
  rw [lp.coeFn_zero, Pi.zero_apply] at h0
  have hsum : ∀ t : Finset ℕ,
      (∑ j ∈ t, g j • unitVecLInf j) i = ∑ j ∈ t, g j * (unitVecLInf j i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih]
  rw [hsum s, Finset.sum_eq_single i] at h0
  · simp only [unitVecLInf, lp.single_apply, Pi.single_eq_same, mul_one] at h0
    exact h0
  · intro j _ hji
    simp [unitVecLInf, hji.symm]
  · intro hnot
    exact absurd hi hnot

/-- The normed subspace `c₀₀ ⊆ ℓ∞(ℕ, ℝ)` of finitely supported real sequences. -/
noncomputable def finsuppSubspaceLInf : Submodule ℝ SeqLInf :=
  Submodule.span ℝ (Set.range unitVecLInf)

/-- The canonical basis of `c₀₀`. -/
noncomputable def finsuppBasisLInf : Module.Basis ℕ ℝ finsuppSubspaceLInf :=
  Module.Basis.span linearIndependent_unitVecLInf

/-- The unbounded linear functional `T(e_n) = n + 1` on `c₀₀`. -/
noncomputable def unboundedCoordFunctional : finsuppSubspaceLInf →ₗ[ℝ] ℝ :=
  finsuppBasisLInf.constr ℝ (fun n : ℕ ↦ (n + 1 : ℝ))

/-- Norm of the `n`-th basis vector in `c₀₀`. -/
private lemma norm_finsuppBasisLInf (n : ℕ) : ‖finsuppBasisLInf n‖ = 1 := by
  have h1 : (finsuppBasisLInf n : SeqLInf) = unitVecLInf n :=
    congrArg Subtype.val (Module.Basis.span_apply linearIndependent_unitVecLInf n)
  change ‖(finsuppBasisLInf n : SeqLInf)‖ = 1
  rw [h1, unitVecLInf, lp.norm_single (by simp)]
  simp

/-- Value of `unboundedCoordFunctional` on the `n`-th basis vector. -/
private lemma unboundedCoordFunctional_basis (n : ℕ) :
    unboundedCoordFunctional (finsuppBasisLInf n) = (n + 1 : ℝ) := by
  simp [unboundedCoordFunctional]

/-- **Counterexample to literal Proposition `apr20p1` `(c) → (a)/(b)`**
(`close_to_the_kernel_010526.tex`, lines 202–235 and 300): on the normed space `c₀₀ ⊆ ℓ∞(ℕ, ℝ)`,
the nonzero linear functional `T(e_n) = n + 1` satisfies `IsGLB (normPreimageLowerSet T r) 0` for
every `r > 0` (so literal condition `(c)` holds), whereas `hasPosInfNormPreimageLower T r` fails
for all `r > 0` and `IsNormable T` fails. -/
theorem erratum_apr20p1_counterexample :
    unboundedCoordFunctional ≠ 0 ∧
    (∀ r > 0, IsGLB (normPreimageLowerSet unboundedCoordFunctional r) 0) ∧
    (∀ r > 0, ¬ hasPosInfNormPreimageLower unboundedCoordFunctional r) ∧
    ¬ IsNormable unboundedCoordFunctional := by
  have hne : unboundedCoordFunctional ≠ 0 := by
    intro h0
    have h1 : unboundedCoordFunctional (finsuppBasisLInf 0) = (1 : ℝ) := by
      rw [unboundedCoordFunctional_basis]
      norm_num
    have h2 : unboundedCoordFunctional (finsuppBasisLInf 0) =
        (0 : finsuppSubspaceLInf →ₗ[ℝ] ℝ) (finsuppBasisLInf 0) := by
      rw [h0]
    rw [LinearMap.zero_apply] at h2
    linarith
  have hglb0 : ∀ r > 0, IsGLB (normPreimageLowerSet unboundedCoordFunctional r) 0 := by
    intro r hr
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact norm_nonneg x
    · intro L hL
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (max r (r / L))
      have hn1 : r < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
      have hn2 : r / L < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      set α : ℝ := r / ((n : ℝ) + 1)
      have hα_pos : 0 < α := div_pos hr hn_pos
      set x : finsuppSubspaceLInf := α • finsuppBasisLInf n
      have hTx : r ≤ ‖unboundedCoordFunctional x‖ := by
        have hval : unboundedCoordFunctional x = r := by
          simp only [x, map_smul, unboundedCoordFunctional_basis, smul_eq_mul, α]
          exact div_mul_cancel₀ r hn_pos.ne'
        rw [hval, Real.norm_eq_abs, abs_of_pos hr]
      have hx_norm : ‖x‖ = r / ((n : ℝ) + 1) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, norm_finsuppBasisLInf, mul_one]
      have hL_le : L ≤ ‖x‖ := hL ⟨x, hTx, rfl⟩
      rw [hx_norm, le_div_iff₀ hn_pos] at hL_le
      rw [div_lt_iff₀ hlt] at hn2
      nlinarith
  have hno_pos : ∀ r > 0, ¬ hasPosInfNormPreimageLower unboundedCoordFunctional r := by
    rintro r hr ⟨d, hd_pos, hd_glb⟩
    have hd0 : d = 0 := hd_glb.unique (hglb0 r hr)
    linarith
  have hno_norm : ¬ IsNormable unboundedCoordFunctional := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hmem : ‖unboundedCoordFunctional (finsuppBasisLInf n)‖ ∈
        unitBallImageNorms unboundedCoordFunctional :=
      ⟨finsuppBasisLInf n, (norm_finsuppBasisLInf n).le, rfl⟩
    have hle : ‖unboundedCoordFunctional (finsuppBasisLInf n)‖ ≤ M := hM.1 hmem
    rw [unboundedCoordFunctional_basis, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
    linarith
  exact ⟨hne, hglb0, hno_pos, hno_norm⟩

/-- **Counterexample to literal Proposition `apr21p1` formula** (`close_to_the_kernel_010526.tex`,
lines 403–404 and 437): for the multiplication-by-`2` operator `T(x) = 2x` on the separable Banach
space `ℝ`, all hypotheses of Proposition `apr21p1` and normability of `T⁻¹` hold, `‖T‖ = 2`,
`‖T⁻¹‖ = 1 / 2`, and `δ_1 = inf C_1 = 2`, so `δ_1 ≠ 1 * ‖T‖⁻¹` whereas `δ_1 = 1 * ‖T⁻¹‖⁻¹`. -/
theorem erratum_apr21p1_counterexample :
    let T : ℝ →ₗ[ℝ] ℝ := (2 : ℝ) • LinearMap.id
    have hinj : Function.Injective T := fun x y hxy ↦ by
      simp only [T, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul] at hxy
      linarith
    have hsurj : Function.Surjective T := fun y ↦ ⟨y / 2, by
      simp only [T, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
      ring⟩
    let e : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.ofBijective T ⟨hinj, hsurj⟩
    T ≠ 0 ∧
    SeqContinuous T ∧
    IsNormable T ∧
    opNormOfLinear T = 2 ∧
    IsNormable e.symm.toLinearMap ∧
    opNormOfLinear e.symm.toLinearMap = 1 / 2 ∧
    IsGLB (normImageOuterSet T 1) 2 ∧
    (2 : ℝ) ≠ 1 * (opNormOfLinear T)⁻¹ ∧
    (2 : ℝ) = 1 * (opNormOfLinear e.symm.toLinearMap)⁻¹ := by
  intro T hinj hsurj e
  have hne : T ≠ 0 := by
    intro h0
    have h1 : T 1 = 0 := by simp [h0]
    simp [T] at h1
  have hseq : SeqContinuous T := by
    have hcont : Continuous T := continuous_const.mul continuous_id
    exact hcont.seqContinuous
  let Tcont : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hTcont_eq : Tcont.toLinearMap = T := rfl
  have hnormT_pair := isNormable_of_continuousLinearMap Tcont
  rw [hTcont_eq] at hnormT_pair
  have hopT : opNormOfLinear T = 2 := by
    rw [hnormT_pair.2]
    simp only [Tcont, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    norm_num
  have hsymm_apply : ∀ y : ℝ, e.symm y = (1 / 2 : ℝ) * y := by
    intro y
    apply hinj
    have h1 : T (e.symm y) = e (e.symm y) := rfl
    rw [h1, LinearEquiv.apply_symm_apply]
    simp [T]
  let Scont : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hScont_eq : Scont.toLinearMap = e.symm.toLinearMap := by
    ext
    simp [Scont, hsymm_apply]
  have hnormS_pair := isNormable_of_continuousLinearMap Scont
  rw [hScont_eq] at hnormS_pair
  have hopS : opNormOfLinear e.symm.toLinearMap = 1 / 2 := by
    rw [hnormS_pair.2]
    simp only [Scont, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    norm_num
  have hglb : IsGLB (normImageOuterSet T 1) 2 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simp only [T, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul,
        Real.norm_eq_abs, abs_mul] at hx ⊢
      have habs2 : |(2 : ℝ)| = 2 := by norm_num
      rw [habs2]
      linarith
    · intro L hL
      have hmem : ‖T 1‖ ∈ normImageOuterSet T 1 := ⟨1, by simp, rfl⟩
      have hle : L ≤ ‖T 1‖ := hL hmem
      have hT1 : ‖T 1‖ = 2 := by
        simp only [T, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one,
          Real.norm_eq_abs]
        norm_num
      linarith
  refine ⟨hne, hseq, hnormT_pair.1, hopT, hnormS_pair.1, hopS, hglb, ?_, ?_⟩
  · rw [hopT]
    norm_num
  · rw [hopS]
    norm_num

end ErrataCounterexamples

end

end Papers.arxiv_2604_26259
