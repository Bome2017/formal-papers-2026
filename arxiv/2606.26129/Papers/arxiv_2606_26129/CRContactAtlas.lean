module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl J. Kreder III, "Universal Hermitian
   Projective Calculus for CH2", arXiv:2606.26129, https://arxiv.org/abs/2606.26129. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26129/README.md.
-/

public import Papers.arxiv_2606_26129.Defs
public import Papers.arxiv_2606_26129.StrataAndPairs
public import Papers.arxiv_2606_26129.CrossRatioAndCovariance
public import Papers.arxiv_2606_26129.HeisenbergContact
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Full CR/Contact Atlas of the Null Boundary of `CH^2`

Section 17 (`Full CR/contact atlas`) of `arXiv:2606.26129` under standard Lean axioms: unitary
transitivity on null lines, boundary charts with omitted pole, atlas coverage and uniqueness,
contact-conformal overlaps, invariant covariance, affine/inversion transitions, and CR circles.
-/
namespace Papers.arxiv_2606_26129
open scoped Topology
public section

private theorem projEquiv_symm_eq {W : Type*} [AddCommGroup W] [Module ℂ W]
    (g : W ≃ₗ[ℂ] W) (x : Projectivization ℂ W) : projEquiv g.symm x = (projEquiv g).symm x := by
  apply (projEquiv g).injective; induction x using Projectivization.ind with | h v hv =>
    rw [(projEquiv g).apply_symm_apply, projEquiv_mk, projEquiv_mk]; congr 1
    exact g.apply_symm_apply v
private theorem projEquiv_refl_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (x : Projectivization ℂ W) : projEquiv (LinearEquiv.refl ℂ W) x = x := by
  induction x using Projectivization.ind with | h v _ => rw [projEquiv_mk]; rfl

/-! ### Proposition (Unitary transitivity on null lines) -/
section UnitaryTransitivity
theorem siegelInfLift_ne_zero : siegelInfLift ≠ 0 := ne_zero_of_mem_VNull siegelInfLift_mem_VNull
theorem siegelNullLift_ne_zero (ζ : ℂ) (t : ℝ) : siegelNullLift ζ t ≠ 0 :=
  ne_zero_of_mem_VNull (siegelNullLift_mem_VNull ζ t)
/-- Standard boundary point at infinity `∞ = [(1, 0, 0)]` in the Siegel model. -/
noncomputable def siegelInf : Projectivization ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ siegelInfLift siegelInfLift_ne_zero
theorem siegelInf_def :
    siegelInf = Projectivization.mk ℂ siegelInfLift siegelInfLift_ne_zero := by rfl
/-- Standard finite origin `0 = [(0, 0, 1)] = [ξ̂(0, 0)]` in the Siegel model. -/
noncomputable def siegelOrigin : Projectivization ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (siegelNullLift 0 0) (siegelNullLift_ne_zero 0 0)
theorem siegelOrigin_def :
    siegelOrigin = Projectivization.mk ℂ (siegelNullLift 0 0) (siegelNullLift_ne_zero 0 0) :=
  by rfl
theorem siegelInf_mem_boundaryCH2 : siegelInf ∈ boundaryCH2 siegelForm :=
  (mk_mem_boundaryCH2_iff siegelInfLift_ne_zero).mpr siegelInfLift_mem_VNull
theorem siegelOrigin_mem_boundaryCH2 : siegelOrigin ∈ boundaryCH2 siegelForm :=
  (mk_mem_boundaryCH2_iff (siegelNullLift_ne_zero 0 0)).mpr (siegelNullLift_mem_VNull 0 0)
theorem siegelInf_ne_siegelOrigin : siegelInf ≠ siegelOrigin := by
  intro heq; rw [siegelInf_def, siegelOrigin_def, Projectivization.mk_eq_mk_iff] at heq
  rcases heq with ⟨a, ha⟩; have h2 := congrFun ha 2
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, siegelNullLift_two, mul_one,
    siegelInfLift_two] at h2; exact a.ne_zero h2

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
/-- Every null vector `ξ ∈ V_0` in a signature `(2, 1)` Hermitian space extends to an ordered
Siegel basis `(ξ, e, η)` yielding a Hermitian isometry `Φ : V ≃ₗ[ℂ] ℂ³` with `Φ ξ = (1, 0, 0)`. -/
theorem exists_siegel_isometry_of_mem_VNull {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {ξ : V} (hξ : ξ ∈ VNull h) : ∃ Φ : V ≃ₗ[ℂ] (Fin 3 → ℂ),
      (∀ z w : V, siegelForm (Φ z) (Φ w) = h z w) ∧ Φ ξ = siegelInfLift := by
  have hξ_ne := ne_zero_of_mem_VNull hξ; have hξ0 := self_eq_zero_of_mem_VNull hξ
  obtain ⟨v, hv⟩ : ∃ v : V, h ξ v ≠ 0 := by
    by_contra hall; push Not at hall; exact hξ_ne (hh.nondegenerate_left hall)
  set u : V := (star (h ξ v))⁻¹ • v; set η : V := u - (h u u / 2) • ξ
  have hξu : h ξ u = 1 := by
    simp only [u, map_smulₛₗ, smul_eq_mul]; change star ((star (h ξ v))⁻¹) * h ξ v = 1
    rw [star_inv₀, star_star, inv_mul_cancel₀ hv]
  have huξ : h u ξ = 1 := by rw [← hh.isHermitian.star_apply ξ u, hξu, star_one]
  have hξη : h ξ η = 1 := by simp only [η, map_sub, map_smulₛₗ, hξu, hξ0, smul_zero, sub_zero]
  have hηξ : h η ξ = 1 := by rw [← hh.isHermitian.star_apply ξ η, hξη, star_one]
  have hη0 : h η η = 0 := by
    simp only [η, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
      smul_eq_mul, hξu, huξ, hξ0, mul_zero, sub_zero]
    change h u u - (h u u / 2) * 1 - star (h u u / 2) * 1 = 0
    rw [star_div₀, hh.isHermitian.self_star u, star_ofNat]; ring
  have hη : η ∈ VNull h := (mem_VNull_iff h η).mpr
    ⟨fun h0 => one_ne_zero (by rw [← hξη, h0, map_zero]), hη0⟩
  have hne_mk : Projectivization.mk ℂ ξ hξ_ne ≠ Projectivization.mk ℂ η
      (ne_zero_of_mem_VNull hη) := fun heq => by
    rcases (Projectivization.mk_eq_mk_iff ..).mp heq with ⟨a, ha⟩
    exact one_ne_zero (hξη.symm.trans (by
      rw [← show (a : ℂ) • η = ξ from ha, map_smul, LinearMap.smul_apply, hη0, smul_zero]))
  obtain ⟨_, ⟨hP_pos, p, hp_ne, hp_eq, hξ_ch, hη_ch⟩, _⟩ :=
    unique_chain_through_boundary_points hh hξ hη hne_mk
  have hp_pos : p ∈ VPos h := (mk_mem_positivePoles_iff hh.isHermitian hp_ne).mp (hp_eq ▸ hP_pos)
  have hξp := (mem_hermOrth_iff h p ξ).mp ((mk_mem_boundaryChain_iff hξ_ne).mp hξ_ch).1
  have hηp := (mem_hermOrth_iff h p η).mp ((mk_mem_boundaryChain_iff _).mp hη_ch).1
  set r : ℝ := Real.sqrt (h p p).re; let e : V := ((r⁻¹ : ℝ) : ℂ) • p
  have hr_pos : 0 < r := Real.sqrt_pos.mpr ((mem_VPos_iff h p).mp hp_pos)
  have hξe : h ξ e = 0 := by simp only [e, map_smulₛₗ, hξp, smul_zero]
  have hηe : h η e = 0 := by simp only [e, map_smulₛₗ, hηp, smul_zero]
  have heξ := hh.isHermitian.eq_zero_comm.mp hξe; have heη := hh.isHermitian.eq_zero_comm.mp hηe
  have hee : h e e = 1 := by
    rw [show e = ((r⁻¹ : ℝ) : ℂ) • p from rfl, form_smul_smul, hh.isHermitian.self_eq_ofReal p]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    have hrr : r * r = (h p p).re := Real.mul_self_sqrt (le_of_lt ((mem_VPos_iff h p).mp hp_pos))
    rw [show r⁻¹ * r⁻¹ * (h p p).re = 1 by rw [← hrr]; field_simp [hr_pos.ne']]
    exact Complex.ofReal_one
  have hli : LinearIndependent ℂ ![ξ, e, η] := by
    rw [Fintype.linearIndependent_iff]; intro c hsum i
    have hp (w : V) : c 0 * h ξ w + c 1 * h e w + c 2 * h η w = 0 := by
      simpa [Fin.sum_univ_three] using show h (∑ j : Fin 3, c j • ![ξ, e, η] j) w = 0 by
        rw [hsum, map_zero]; rfl
    fin_cases i
    · simpa [hξη, heη, hη0] using hp η
    · simpa [hξe, hee, hηe] using hp e
    · simpa [hξ0, heξ, hηξ] using hp ξ
  let _ : FiniteDimensional ℂ V := hh.finiteDimensional
  let b : Module.Basis (Fin 3) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hh.finrank_eq_three])
  have hb : b 0 = ξ ∧ b 1 = e ∧ b 2 = η := by simp [b]
  refine ⟨b.equivFun, fun z w => ?_, ?_⟩
  · conv_rhs => rw [← b.sum_repr z, ← b.sum_repr w]
    simp only [Fin.sum_univ_three, hb.1, hb.2.1, hb.2.2, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, hξ0, hξe, hξη, heξ, hee, heη, hηξ, hηe, hη0,
      mul_zero, mul_one, add_zero, zero_add, siegelForm_apply, Module.Basis.equivFun_apply,
      Complex.star_def]; ring
  · ext i; rw [Module.Basis.equivFun_apply, ← hb.1, b.repr_self, Finsupp.single_apply]
    fin_cases i <;> simp
/-- Unitary transitivity on nonzero null vectors in any signature `(2, 1)` Hermitian space. -/
theorem exists_unitary_transitivity_VNull {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {ξ ξ' : V} (hξ : ξ ∈ VNull h) (hξ' : ξ' ∈ VNull h) :
    ∃ g : V ≃ₗ[ℂ] V, IsHermitianUnitary h g ∧ g ξ = ξ' := by
  obtain ⟨Φ, hΦ, hΦξ⟩ := exists_siegel_isometry_of_mem_VNull hh hξ
  obtain ⟨Φ', hΦ', hΦ'ξ'⟩ := exists_siegel_isometry_of_mem_VNull hh hξ'
  exact ⟨Φ.trans Φ'.symm, (isHermitianUnitary_iff h _).mpr fun z w => by
      change h (Φ'.symm (Φ z)) (Φ'.symm (Φ w)) = h z w
      rw [← hΦ', Φ'.apply_symm_apply, Φ'.apply_symm_apply, hΦ],
    by change Φ'.symm (Φ ξ) = ξ'; rw [hΦξ, ← hΦ'ξ', Φ'.symm_apply_apply]⟩
/-- Proposition (Unitary transitivity on null lines): any two boundary points are unitary-eq. -/
theorem exists_unitary_transitivity_boundaryCH2 {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {x x' : Projectivization ℂ V} (hx : x ∈ boundaryCH2 h) (hx' : x' ∈ boundaryCH2 h) :
    ∃ g : V ≃ₗ[ℂ] V, IsHermitianUnitary h g ∧ projEquiv g x = x' := by
  induction x using Projectivization.ind with | h ξ hξ_ne =>
  induction x' using Projectivization.ind with | h ξ' hξ'_ne =>
  rw [mk_mem_boundaryCH2_iff] at hx hx'
  obtain ⟨g, hg, hgξ⟩ := exists_unitary_transitivity_VNull hh hx hx'
  exact ⟨g, hg, by rw [projEquiv_mk]; congr 1⟩
/-- Siegel-model specialization: any `ω ∈ ∂CH²` is sent to `∞` by a Siegel unitary map `g`. -/
theorem exists_siegel_unitary_to_inf {ω : Projectivization ℂ (Fin 3 → ℂ)}
    (hω : ω ∈ boundaryCH2 siegelForm) : ∃ g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ),
      IsHermitianUnitary siegelForm g ∧ projEquiv g ω = siegelInf :=
  exists_unitary_transitivity_boundaryCH2 siegelForm_hasSignature21 hω siegelInf_mem_boundaryCH2
end UnitaryTransitivity

/-! ### Definition (Boundary charts with omitted pole) and Proposition (Coverage & uniqueness) -/
section BoundaryCharts
private theorem siegelNull_coord2_eq_zero_iff {z : Fin 3 → ℂ} (hz : z ∈ VNull siegelForm) :
    z 2 = 0 ↔ Projectivization.mk ℂ z (ne_zero_of_mem_VNull hz) = siegelInf := by
  have hz_ne := ne_zero_of_mem_VNull hz; have hz0 := self_eq_zero_of_mem_VNull hz
  refine ⟨fun h2 => ?_, fun heq => ?_⟩
  · have h1 : z 1 = 0 := by
      rw [siegelForm_apply, h2, star_zero, mul_zero, zero_mul, zero_add, add_zero] at hz0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp
        (by rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; exact hz0)))
    have h0 : z 0 ≠ 0 := fun h0' => hz_ne (by ext i; fin_cases i <;> assumption)
    rw [siegelInf_def, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (z 0) h0, by ext i; fin_cases i <;> simp [h1, h2]⟩
  · rw [siegelInf_def, Projectivization.mk_eq_mk_iff] at heq
    rcases heq with ⟨a, ha⟩; simpa using (congrFun ha 2).symm
private theorem siegelNullLift_of_mem_VNull {z : Fin 3 → ℂ} (hz : z ∈ VNull siegelForm)
    (h2 : z 2 ≠ 0) : siegelNullLift (z 1 / z 2) (2 * (z 0 / z 2).im) = (z 2)⁻¹ • z := by
  have hw0 := self_eq_zero_of_mem_VNull (smul_mem_VNull hz (inv_ne_zero h2))
  simp only [siegelForm_apply, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h2, star_one, mul_one,
    one_mul, ← div_eq_inv_mul] at hw0
  have hre : 2 * (z 0 / z 2).re + (‖z 1‖ / ‖z 2‖) ^ 2 = 0 := by
    have h := congrArg Complex.re hw0
    simp only [Complex.add_re, Complex.zero_re, Complex.star_def, Complex.conj_re] at h
    rw [show (z 1 / z 2 * (starRingEnd ℂ) (z 1 / z 2)).re = (‖z 1‖ / ‖z 2‖) ^ 2 by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_div]] at h; linarith
  ext i; fin_cases i
  · change siegelNullLift (z 1 / z 2) (2 * (z 0 / z 2).im) 0 = (z 2)⁻¹ * z 0
    rw [siegelNullLift_zero, ← div_eq_inv_mul]
    exact Complex.ext (by simp [-Complex.ofReal_pow]; linarith) (by simp [-Complex.ofReal_pow])
  · simp [div_eq_inv_mul]
  · simp [inv_mul_cancel₀ h2]
/-- Standard finite Heisenberg chart `ψ_∞([Z₀ : Z₁ : Z₂]) = (Z₁ / Z₂, 2 Im(Z₀ / Z₂))` on `ℙ(ℂ³)`. -/
noncomputable def stdHeisenbergChart (x : Projectivization ℂ (Fin 3 → ℂ)) : ℂ × ℝ :=
  Projectivization.lift
    (fun z : {v : Fin 3 → ℂ // v ≠ 0} => (z.1 1 / z.1 2, 2 * (z.1 0 / z.1 2).im))
    (fun u _ t ht => by
      have ht0 : t ≠ 0 := fun h0 => u.2 (by rw [h0, zero_smul] at ht; exact ht)
      rw [ht]; simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht0]) x
@[simp] theorem stdHeisenbergChart_mk (z : Fin 3 → ℂ) (hz : z ≠ 0) :
    stdHeisenbergChart (Projectivization.mk ℂ z hz) = (z 1 / z 2, 2 * (z 0 / z 2).im) := by
  rw [stdHeisenbergChart, Projectivization.lift_mk]
/-- Inverse of the standard finite Heisenberg chart: `(ζ, t) ↦ [ξ̂(ζ, t)]`. -/
noncomputable def stdHeisenbergInv (p : ℂ × ℝ) : Projectivization ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (siegelNullLift p.1 p.2) (siegelNullLift_ne_zero p.1 p.2)
theorem stdHeisenbergInv_def (p : ℂ × ℝ) : stdHeisenbergInv p =
    Projectivization.mk ℂ (siegelNullLift p.1 p.2) (siegelNullLift_ne_zero p.1 p.2) := by rfl
theorem stdHeisenbergInv_mem_boundaryCH2 (p : ℂ × ℝ) :
    stdHeisenbergInv p ∈ boundaryCH2 siegelForm :=
  (mk_mem_boundaryCH2_iff (siegelNullLift_ne_zero p.1 p.2)).mpr (siegelNullLift_mem_VNull p.1 p.2)
theorem stdHeisenbergInv_ne_siegelInf (p : ℂ × ℝ) : stdHeisenbergInv p ≠ siegelInf := by
  simp [stdHeisenbergInv_def, ← siegelNull_coord2_eq_zero_iff (siegelNullLift_mem_VNull p.1 p.2)]
@[simp] theorem stdHeisenbergChart_stdHeisenbergInv (p : ℂ × ℝ) :
    stdHeisenbergChart (stdHeisenbergInv p) = p := by
  rcases p with ⟨ζ, t⟩; rw [stdHeisenbergInv_def, stdHeisenbergChart_mk]
  simp only [siegelNullLift_zero, siegelNullLift_one, siegelNullLift_two, div_one]
  exact Prod.ext rfl (by simp [-Complex.ofReal_pow]; ring)
theorem stdHeisenbergInv_stdHeisenbergChart {x : Projectivization ℂ (Fin 3 → ℂ)}
    (hx : x ∈ boundaryCH2 siegelForm) (hne : x ≠ siegelInf) :
    stdHeisenbergInv (stdHeisenbergChart x) = x := by
  induction x using Projectivization.ind with | h z hz_ne =>
  rw [mk_mem_boundaryCH2_iff] at hx
  have h2 : z 2 ≠ 0 := fun h0 => hne ((siegelNull_coord2_eq_zero_iff hx).mp h0)
  rw [stdHeisenbergChart_mk, stdHeisenbergInv_def, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 (z 2)⁻¹ (inv_ne_zero h2), (siegelNullLift_of_mem_VNull hx h2).symm⟩
theorem stdHeisenbergInv_injective : Function.Injective stdHeisenbergInv := fun _ _ hpq => by
  simpa using congrArg stdHeisenbergChart hpq
theorem stdHeisenbergInv_eq_iff (p q : ℂ × ℝ) :
    stdHeisenbergInv p = stdHeisenbergInv q ↔ p = q := stdHeisenbergInv_injective.eq_iff
/-- Domain `U_ω = ∂CH² \ {ω}` of a boundary chart omitting the pole `ω`. -/
def chartDomain {V : Type*} [AddCommGroup V] [Module ℂ V] (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (ω : Projectivization ℂ V) : Set (Projectivization ℂ V) := boundaryCH2 h \ {ω}
@[simp] theorem mem_chartDomain_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (ω x : Projectivization ℂ V) :
    x ∈ chartDomain h ω ↔ x ∈ boundaryCH2 h ∧ x ≠ ω := by rfl
/-- Boundary chart `ψ_g(x) = ψ_∞(g x)` sending the omitted pole to `∞`. -/
noncomputable def boundaryChart (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (x : Projectivization ℂ (Fin 3 → ℂ)) : ℂ × ℝ := stdHeisenbergChart (projEquiv g x)
theorem boundaryChart_def (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (x) :
    boundaryChart g x = stdHeisenbergChart (projEquiv g x) := by rfl
/-- Inverse `ψ_g⁻¹(p) = g⁻¹([ξ̂(p)])` of the boundary chart `boundaryChart g`. -/
noncomputable def boundaryChartInv (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (p : ℂ × ℝ) :
    Projectivization ℂ (Fin 3 → ℂ) := projEquiv g.symm (stdHeisenbergInv p)
theorem boundaryChartInv_def (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (p) :
    boundaryChartInv g p = projEquiv g.symm (stdHeisenbergInv p) := by rfl
theorem projEquiv_boundaryChartInv (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (p : ℂ × ℝ) :
    projEquiv g (boundaryChartInv g p) = stdHeisenbergInv p := by
  rw [boundaryChartInv_def, projEquiv_symm_eq, (projEquiv g).apply_symm_apply]
@[simp] theorem boundaryChart_boundaryChartInv (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (p : ℂ × ℝ) :
    boundaryChart g (boundaryChartInv g p) = p := by
  rw [boundaryChart_def, projEquiv_boundaryChartInv, stdHeisenbergChart_stdHeisenbergInv]
theorem boundaryChartInv_injective (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) :
    Function.Injective (boundaryChartInv g) :=
  (projEquiv g.symm).injective.comp stdHeisenbergInv_injective
variable {g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)}
theorem boundaryChartInv_mem_chartDomain (hg : IsHermitianUnitary siegelForm g)
    {ω : Projectivization ℂ (Fin 3 → ℂ)} (hω : projEquiv g ω = siegelInf) (p : ℂ × ℝ) :
    boundaryChartInv g p ∈ chartDomain siegelForm ω :=
  ⟨by rw [boundaryChartInv_def, hg.symm.projEquiv_mem_boundaryCH2_iff]
      exact stdHeisenbergInv_mem_boundaryCH2 p,
   fun heq => stdHeisenbergInv_ne_siegelInf p (by rw [← projEquiv_boundaryChartInv g p, heq, hω])⟩
theorem boundaryChartInv_boundaryChart (hg : IsHermitianUnitary siegelForm g)
    {ω x : Projectivization ℂ (Fin 3 → ℂ)} (hω : projEquiv g ω = siegelInf)
    (hx : x ∈ chartDomain siegelForm ω) : boundaryChartInv g (boundaryChart g x) = x := by
  have hne : projEquiv g x ≠ siegelInf := fun h => hx.2 ((projEquiv g).injective (h.trans hω.symm))
  rw [boundaryChartInv_def, boundaryChart_def,
    stdHeisenbergInv_stdHeisenbergChart ((hg.projEquiv_mem_boundaryCH2_iff x).mpr hx.1) hne,
    projEquiv_symm_eq, (projEquiv g).symm_apply_apply]
theorem boundaryChart_eq_iff (hg : IsHermitianUnitary siegelForm g)
    {ω x : Projectivization ℂ (Fin 3 → ℂ)} (hω : projEquiv g ω = siegelInf)
    (hx : x ∈ chartDomain siegelForm ω) (p : ℂ × ℝ) :
    boundaryChart g x = p ↔ projEquiv g x = stdHeisenbergInv p :=
  ⟨fun hp => by rw [← hp, ← projEquiv_boundaryChartInv g (boundaryChart g x),
      boundaryChartInv_boundaryChart hg hω hx],
   fun hp => by rw [boundaryChart_def, hp, stdHeisenbergChart_stdHeisenbergInv]⟩
/-- Projective Heisenberg atlas on `∂CH²` assigning to each omitted pole `ω` a unitary `g_ω`. -/
structure ProjectiveHeisenbergAtlas where
  /-- Hermitian-unitary chart map sending the omitted pole `ω` to `∞`. -/
  chartEquiv : boundaryCH2 siegelForm → ((Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
  /-- Each chart map preserves the Siegel Hermitian form. -/
  unitary : ∀ ω, IsHermitianUnitary siegelForm (chartEquiv ω)
  /-- Each chart map sends its omitted pole `ω` to `siegelInf`. -/
  maps_pole : ∀ ω, projEquiv (chartEquiv ω) ω.1 = siegelInf
/-- Canonical projective Heisenberg atlas obtained via unitary transitivity on null lines. -/
noncomputable def canonicalSiegelAtlas : ProjectiveHeisenbergAtlas where
  chartEquiv ω := Classical.choose (exists_siegel_unitary_to_inf ω.2)
  unitary ω := (Classical.choose_spec (exists_siegel_unitary_to_inf ω.2)).1
  maps_pole ω := (Classical.choose_spec (exists_siegel_unitary_to_inf ω.2)).2
/-- Forward boundary chart `ψ_ω` of an atlas `A` at omitted pole `ω`. -/
noncomputable def ProjectiveHeisenbergAtlas.chart (A : ProjectiveHeisenbergAtlas)
    (ω : boundaryCH2 siegelForm) := boundaryChart (A.chartEquiv ω)
/-- Inverse boundary chart `ψ_ω⁻¹` of an atlas `A` at omitted pole `ω`. -/
noncomputable def ProjectiveHeisenbergAtlas.chartInv (A : ProjectiveHeisenbergAtlas)
    (ω : boundaryCH2 siegelForm) := boundaryChartInv (A.chartEquiv ω)
/-- Proposition (Atlas coverage): the chart domains `U_ω = ∂CH² \ {ω}` cover `∂CH²`. -/
theorem iUnion_chartDomain_eq_boundaryCH2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) :
    (⋃ ω ∈ boundaryCH2 h, chartDomain h ω) = boundaryCH2 h := by
  ext x; simp only [Set.mem_iUnion, mem_chartDomain_iff, exists_prop]
  refine ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ?_⟩
  induction x using Projectivization.ind with | h ξ hξ_ne =>
  rw [mk_mem_boundaryCH2_iff] at hx
  obtain ⟨Φ, hΦ, hΦξ⟩ := exists_siegel_isometry_of_mem_VNull hh hx
  set η : V := Φ.symm (siegelNullLift 0 0)
  have hη : η ∈ VNull h := (mem_VNull_iff h η).mpr
    ⟨Φ.symm.map_ne_zero_iff.mpr (siegelNullLift_ne_zero 0 0), by
      rw [← hΦ, Φ.apply_symm_apply]; exact self_eq_zero_of_mem_VNull (siegelNullLift_mem_VNull 0 0)⟩
  refine ⟨Projectivization.mk ℂ η (ne_zero_of_mem_VNull hη),
    (mk_mem_boundaryCH2_iff _).mpr hη, (mk_mem_boundaryCH2_iff hξ_ne).mpr hx, fun heq => ?_⟩
  rcases (Projectivization.mk_eq_mk_iff ..).mp heq with ⟨a, ha⟩
  have h2 := congrFun (congrArg Φ ha) 2
  rw [Units.smul_def, map_smul, Φ.apply_symm_apply, hΦξ] at h2
  simp only [Pi.smul_apply, smul_eq_mul, siegelNullLift_two, mul_one, siegelInfLift_two] at h2
  exact a.ne_zero h2
end BoundaryCharts

/-! ### Theorem (Contact-conformal chart overlaps) and Corollary (Atlas covariance) -/
section ChartOverlaps
/-- Chart transition map `φ = ψ_{g₂} ∘ ψ_{g₁}⁻¹ : ℂ × ℝ → ℂ × ℝ`. -/
noncomputable def chartTransition (g₁ g₂ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (p : ℂ × ℝ) : ℂ × ℝ :=
  boundaryChart g₂ (boundaryChartInv g₁ p)
theorem chartTransition_def (g₁ g₂ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (p : ℂ × ℝ) :
    chartTransition g₁ g₂ p = boundaryChart g₂ (boundaryChartInv g₁ p) := by rfl
/-- Overlap domain of `chartTransition g₁ g₂` where the projective denominator is nonzero. -/
def chartOverlapDomain (g₁ g₂ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) : Set (ℂ × ℝ) :=
  {p | (g₁.symm.trans g₂) (siegelNullLift p.1 p.2) 2 ≠ 0}
@[simp] theorem mem_chartOverlapDomain_iff (g₁ g₂ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (p : ℂ × ℝ) :
    p ∈ chartOverlapDomain g₁ g₂ ↔ (g₁.symm.trans g₂) (siegelNullLift p.1 p.2) 2 ≠ 0 := by rfl
/-- Projective lift scaling factor `ρ(p) = ((g₂ g₁⁻¹ ξ̂(p))₂)⁻¹` on the chart overlap. -/
noncomputable def chartTransitionRho (g₁ g₂ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (p : ℂ × ℝ) : ℂ :=
  ((g₁.symm.trans g₂) (siegelNullLift p.1 p.2) 2)⁻¹
theorem chartTransitionRho_def (g₁ g₂ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (p : ℂ × ℝ) :
    chartTransitionRho g₁ g₂ p = ((g₁.symm.trans g₂) (siegelNullLift p.1 p.2) 2)⁻¹ := by rfl
/-- Real-coordinate expression `φ_ℝ : ℝ³ → ℝ³` of a chart transition `g₂ g₁⁻¹`. -/
noncomputable def chartTransitionReal (g₁ g₂ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (p : Fin 3 → ℝ) : Fin 3 → ℝ := heisenbergToReal (chartTransition g₁ g₂ (realToHeisenberg p))
theorem chartTransitionReal_def (g₁ g₂ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (p : Fin 3 → ℝ) :
    chartTransitionReal g₁ g₂ p =
      heisenbergToReal (chartTransition g₁ g₂ (realToHeisenberg p)) := by rfl
variable {g₁ g₂ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)}
theorem chartTransitionRho_ne_zero {p : ℂ × ℝ} (hp : p ∈ chartOverlapDomain g₁ g₂) :
    chartTransitionRho g₁ g₂ p ≠ 0 := inv_ne_zero hp
theorem mem_chartOverlapDomain_iff_ne_pole (hg₁ : IsHermitianUnitary siegelForm g₁)
    (hg₂ : IsHermitianUnitary siegelForm g₂) {ω₂ : Projectivization ℂ (Fin 3 → ℂ)}
    (hω₂ : projEquiv g₂ ω₂ = siegelInf) (p : ℂ × ℝ) :
    p ∈ chartOverlapDomain g₁ g₂ ↔ boundaryChartInv g₁ p ≠ ω₂ := by
  have hz := ((hg₁.symm.trans hg₂).mem_VNull_iff _).mpr (siegelNullLift_mem_VNull p.1 p.2)
  rw [mem_chartOverlapDomain_iff, not_iff_not, siegelNull_coord2_eq_zero_iff hz,
    show Projectivization.mk ℂ ((g₁.symm.trans g₂) (siegelNullLift p.1 p.2))
        (ne_zero_of_mem_VNull hz) = projEquiv g₂ (boundaryChartInv g₁ p) by
      rw [boundaryChartInv_def, stdHeisenbergInv_def, projEquiv_mk, projEquiv_mk]; rfl, ← hω₂]
  exact (projEquiv g₂).injective.eq_iff
theorem chartTransition_eq_coords (g₁ g₂ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (p : ℂ × ℝ) :
    let z := (g₁.symm.trans g₂) (siegelNullLift p.1 p.2)
    chartTransition g₁ g₂ p = (z 1 / z 2, 2 * (z 0 / z 2).im) := by
  rw [chartTransition_def, boundaryChart_def, boundaryChartInv_def, stdHeisenbergInv_def,
    projEquiv_mk, projEquiv_mk, stdHeisenbergChart_mk]; rfl
theorem siegelNullLift_chartTransition (hg₁ : IsHermitianUnitary siegelForm g₁)
    (hg₂ : IsHermitianUnitary siegelForm g₂) {p : ℂ × ℝ} (hp : p ∈ chartOverlapDomain g₁ g₂) :
    siegelNullLift (chartTransition g₁ g₂ p).1 (chartTransition g₁ g₂ p).2 =
      chartTransitionRho g₁ g₂ p • (g₁.symm.trans g₂) (siegelNullLift p.1 p.2) := by
  have hz := ((hg₁.symm.trans hg₂).mem_VNull_iff _).mpr (siegelNullLift_mem_VNull p.1 p.2)
  rw [chartTransition_eq_coords, chartTransitionRho_def]; exact siegelNullLift_of_mem_VNull hz hp
private noncomputable def equivRealCLM (G : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) :
    (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap (G.toLinearMap.restrictScalars ℝ)
private theorem contDiff_equivLiftCoord (G : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ => G (siegelNullLiftReal q) i) := by
  let c (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let o := Complex.ofRealCLM
  have ho (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun q => o (c j q)) :=
    o.contDiff.comp (c j).contDiff
  have hlift : ContDiff ℝ (⊤ : ℕ∞) siegelNullLiftReal := by
    rw [show siegelNullLiftReal = fun q => ![(-(o (c 0 q ^ 2 + c 1 q ^ 2)) +
        Complex.I * o (c 2 q)) * (2 : ℂ)⁻¹, o (c 0 q) + Complex.I * o (c 1 q), 1] by
        ext q j; fin_cases j
        · dsimp [o, c]; rw [siegelNullLiftReal_def, siegelNullLift_zero, div_eq_mul_inv,
            show ‖(realToHeisenberg q).1‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq],
            realToHeisenberg_snd]
        · apply Complex.ext <;> simp [siegelNullLiftReal_def, c, o]
        · simp [siegelNullLiftReal_def], contDiff_pi]
    intro j; fin_cases j
    · exact ((o.contDiff.comp (((c 0).contDiff.pow 2).add ((c 1).contDiff.pow 2))).neg.add
        (contDiff_const.mul (ho 2))).mul contDiff_const
    · exact (ho 0).add (contDiff_const.mul (ho 1))
    · exact contDiff_const
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).contDiff.comp
    ((equivRealCLM G).contDiff.comp hlift)
private theorem isOpen_chartOverlapReal (g₁ g₂ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) :
    IsOpen {q : Fin 3 → ℝ | realToHeisenberg q ∈ chartOverlapDomain g₁ g₂} := by
  rw [show {q : Fin 3 → ℝ | realToHeisenberg q ∈ chartOverlapDomain g₁ g₂} =
      (fun q : Fin 3 → ℝ => (g₁.symm.trans g₂) (siegelNullLiftReal q) 2) ⁻¹' {y | y ≠ 0} from
      Set.ext fun q => (mem_chartOverlapDomain_iff _ _ _).trans
        (by rw [← siegelNullLiftReal_def]; rfl)]
  exact isOpen_ne.preimage (contDiff_equivLiftCoord (g₁.symm.trans g₂) 2).continuous
/-- On the open overlap domain, the real-coordinate chart transition is smooth (`C^∞`). -/
theorem contDiffAt_chartTransitionReal {p : Fin 3 → ℝ}
    (hp : realToHeisenberg p ∈ chartOverlapDomain g₁ g₂) :
    ContDiffAt ℝ (⊤ : ℕ∞) (chartTransitionReal g₁ g₂) p := by
  let G := g₁.symm.trans g₂
  have hf (i : Fin 3) := (contDiff_equivLiftCoord G i).contDiffAt (x := p)
  have hinv := (hf 2).inv (by rwa [siegelNullLiftReal_def])
  rw [show chartTransitionReal g₁ g₂ = fun q =>
      ![Complex.reCLM (G (siegelNullLiftReal q) 1 * (G (siegelNullLiftReal q) 2)⁻¹),
        Complex.imCLM (G (siegelNullLiftReal q) 1 * (G (siegelNullLiftReal q) 2)⁻¹),
        2 * Complex.imCLM (G (siegelNullLiftReal q) 0 * (G (siegelNullLiftReal q) 2)⁻¹)] by
      ext q i; fin_cases i <;> simp [chartTransitionReal_def, chartTransition_eq_coords,
        siegelNullLiftReal_def, div_eq_mul_inv, G], contDiffAt_pi]
  intro i; fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp p ((hf 1).mul hinv)
  · exact Complex.imCLM.contDiff.contDiffAt.comp p ((hf 1).mul hinv)
  · exact contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp p ((hf 0).mul hinv))
private theorem contDiffAt_chartTransitionRhoReal {p : Fin 3 → ℝ}
    (hp : realToHeisenberg p ∈ chartOverlapDomain g₁ g₂) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q => chartTransitionRho g₁ g₂ (realToHeisenberg q)) p := by
  rw [show (fun q => chartTransitionRho g₁ g₂ (realToHeisenberg q)) =
      fun q => ((g₁.symm.trans g₂) (siegelNullLiftReal q) 2)⁻¹ from
      funext fun q => by rw [chartTransitionRho_def, siegelNullLiftReal_def]]
  exact (contDiff_equivLiftCoord _ 2).contDiffAt.inv (by rwa [siegelNullLiftReal_def])
/-- Theorem (Contact-conformal chart overlaps, 1-form law): `φ* θ_p = |ρ(p)|² θ_p`. -/
theorem formPullback_chartTransition_theta (hg₁ : IsHermitianUnitary siegelForm g₁)
    (hg₂ : IsHermitianUnitary siegelForm g₂) {p : Fin 3 → ℝ}
    (hp : realToHeisenberg p ∈ chartOverlapDomain g₁ g₂) :
    formPullback (chartTransitionReal g₁ g₂) heisenbergTheta p =
      (‖chartTransitionRho g₁ g₂ (realToHeisenberg p)‖ ^ 2) • heisenbergTheta p := by
  let G := g₁.symm.trans g₂; let φ := chartTransitionReal g₁ g₂; let s := siegelNullLiftReal
  let ρR : (Fin 3 → ℝ) → ℂ := fun q => chartTransitionRho g₁ g₂ (realToHeisenberg q)
  have hGu := (isHermitianUnitary_iff siegelForm G).mp (hg₁.symm.trans hg₂)
  have hlift_pt : ∀ {q}, realToHeisenberg q ∈ chartOverlapDomain g₁ g₂ →
      s (φ q) = ρR q • equivRealCLM G (s q) := fun {q} hq => by
    rw [show s (φ q) = siegelNullLift (chartTransition g₁ g₂ (realToHeisenberg q)).1
        (chartTransition g₁ g₂ (realToHeisenberg q)).2 by
      dsimp only [s, φ]
      rw [siegelNullLiftReal_def, chartTransitionReal_def, realToHeisenberg_heisenbergToReal]]
    rw [siegelNullLift_chartTransition hg₁ hg₂ hq, ← siegelNullLiftReal_def]; rfl
  have hlift_eq : (fun q => s (φ q)) =ᶠ[𝓝 p] fun q => ρR q • equivRealCLM G (s q) := by
    filter_upwards [(isOpen_chartOverlapReal g₁ g₂).mem_nhds hp] with q hq using hlift_pt hq
  have hderiv_eq := (fderiv_comp p (differentiableAt_siegelNullLiftReal _)
    ((contDiffAt_chartTransitionReal hp).differentiableAt (by simp))).symm.trans
    (hlift_eq.fderiv_eq.trans
      (((contDiffAt_chartTransitionRhoReal hp).differentiableAt (by simp)).hasFDerivAt.smul
        ((equivRealCLM G).hasFDerivAt.comp p
          (differentiableAt_siegelNullLiftReal p).hasFDerivAt)).fderiv)
  ext v; rw [show v = ![v 0] by ext i; fin_cases i; rfl, formPullback_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    show (fun i : Fin 1 => fderiv ℝ φ p (![v 0] i)) = ![fderiv ℝ φ p (v 0)] by
      ext i j; fin_cases i; rfl,
    heisenbergTheta_eq_two_im_siegelForm, heisenbergTheta_eq_two_im_siegelForm]
  have hfv : fderiv ℝ s (φ p) (fderiv ℝ φ p (v 0)) =
      ρR p • G (fderiv ℝ s p (v 0)) + (fderiv ℝ ρR p (v 0)) • G (s p) := by
    simpa [equivRealCLM] using congrArg (fun L => L (v 0)) hderiv_eq
  rw [show siegelForm (fderiv ℝ s (φ p) (fderiv ℝ φ p (v 0))) (s (φ p)) =
        ((‖ρR p‖ ^ 2 : ℝ) : ℂ) * siegelForm (fderiv ℝ s p (v 0)) (s p) by
      rw [hfv, hlift_pt hp]
      have h0 : siegelForm (s p) (s p) = 0 := by
        rw [show s p = siegelNullLift _ _ from siegelNullLiftReal_def p]
        exact self_eq_zero_of_mem_VNull (siegelNullLift_mem_VNull _ _)
      simp only [equivRealCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
        LinearEquiv.coe_coe, map_add, LinearMap.add_apply, LinearMap.smul_apply, map_smulₛₗ,
        RingHom.id_apply, smul_eq_mul, hGu, h0, mul_zero, add_zero]
      rw [← mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq],
    Complex.im_ofReal_mul]; ring
/-- Theorem (Contact-conformal chart overlaps, volume-form law):
`φ* (θ ∧ dθ)_p = |ρ(p)|⁴ (θ ∧ dθ)_p`. -/
theorem formPullback_chartTransition_volume (hg₁ : IsHermitianUnitary siegelForm g₁)
    (hg₂ : IsHermitianUnitary siegelForm g₂) {p : Fin 3 → ℝ}
    (hp : realToHeisenberg p ∈ chartOverlapDomain g₁ g₂) :
    formPullback (chartTransitionReal g₁ g₂)
        (formWedge heisenbergTheta (extDeriv heisenbergTheta)) p =
      (‖chartTransitionRho g₁ g₂ (realToHeisenberg p)‖ ^ 4) •
        formWedge heisenbergTheta (extDeriv heisenbergTheta) p := by
  let ρR : (Fin 3 → ℝ) → ℂ := fun q => chartTransitionRho g₁ g₂ (realToHeisenberg q)
  have hρ := (contDiffAt_chartTransitionRhoReal hp).differentiableAt (by simp)
  have hre := Complex.reCLM.differentiableAt.comp p hρ
  have him := Complex.imCLM.differentiableAt.comp p hρ
  have hlam : DifferentiableAt ℝ (fun q => ‖ρR q‖ ^ 2) p :=
    ((hre.mul hre).add (him.mul him)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
      dsimp only; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl)
  simpa [show (‖ρR p‖ ^ 2) ^ 2 = ‖ρR p‖ ^ 4 by ring] using
    formPullback_wedge_extDeriv_of_contactConformal
      ((contDiffAt_chartTransitionReal hp).of_le (by simp))
      (differentiableAt_heisenbergTheta p) (differentiableAt_heisenbergTheta _) hlam
      (by filter_upwards [(isOpen_chartOverlapReal g₁ g₂).mem_nhds hp] with q hq
          exact formPullback_chartTransition_theta hg₁ hg₂ hq)
/-- Corollary (Atlas covariance): pair kernel, cross-ratio, triple product, and Cartan phase. -/
theorem heisenbergKernel_chartTransition (hg₁ : IsHermitianUnitary siegelForm g₁)
    (hg₂ : IsHermitianUnitary siegelForm g₂) {p q : ℂ × ℝ}
    (hp : p ∈ chartOverlapDomain g₁ g₂) (hq : q ∈ chartOverlapDomain g₁ g₂) :
    heisenbergKernel (chartTransition g₁ g₂ p) (chartTransition g₁ g₂ q) =
      chartTransitionRho g₁ g₂ p * star (chartTransitionRho g₁ g₂ q) * heisenbergKernel p q := by
  rw [heisenbergKernel_def, heisenbergKernel_def, siegelNullLift_chartTransition hg₁ hg₂ hp,
    siegelNullLift_chartTransition hg₁ hg₂ hq, form_smul_smul,
    (isHermitianUnitary_iff siegelForm _).mp (hg₁.symm.trans hg₂)]
theorem crossRatio_chartTransition (hg₁ : IsHermitianUnitary siegelForm g₁)
    (hg₂ : IsHermitianUnitary siegelForm g₂) {a b c d : ℂ × ℝ}
    (ha : a ∈ chartOverlapDomain g₁ g₂) (hb : b ∈ chartOverlapDomain g₁ g₂)
    (hc : c ∈ chartOverlapDomain g₁ g₂) (hd : d ∈ chartOverlapDomain g₁ g₂) :
    crossRatio siegelForm
      (siegelNullLift (chartTransition g₁ g₂ a).1 (chartTransition g₁ g₂ a).2)
      (siegelNullLift (chartTransition g₁ g₂ b).1 (chartTransition g₁ g₂ b).2)
      (siegelNullLift (chartTransition g₁ g₂ c).1 (chartTransition g₁ g₂ c).2)
      (siegelNullLift (chartTransition g₁ g₂ d).1 (chartTransition g₁ g₂ d).2) =
    crossRatio siegelForm (siegelNullLift a.1 a.2) (siegelNullLift b.1 b.2)
      (siegelNullLift c.1 c.2) (siegelNullLift d.1 d.2) := by
  rw [siegelNullLift_chartTransition hg₁ hg₂ ha, siegelNullLift_chartTransition hg₁ hg₂ hb,
    siegelNullLift_chartTransition hg₁ hg₂ hc, siegelNullLift_chartTransition hg₁ hg₂ hd,
    crossRatio_smul siegelForm (chartTransitionRho_ne_zero ha) (chartTransitionRho_ne_zero hb)
      (chartTransitionRho_ne_zero hc) (chartTransitionRho_ne_zero hd),
    crossRatio_unitary siegelForm (hg₁.symm.trans hg₂)]
theorem tripleProduct_chartTransition (hg₁ : IsHermitianUnitary siegelForm g₁)
    (hg₂ : IsHermitianUnitary siegelForm g₂) {p₁ p₂ p₃ : ℂ × ℝ}
    (h₁ : p₁ ∈ chartOverlapDomain g₁ g₂) (h₂ : p₂ ∈ chartOverlapDomain g₁ g₂)
    (h₃ : p₃ ∈ chartOverlapDomain g₁ g₂) :
    tripleProduct siegelForm
      (siegelNullLift (chartTransition g₁ g₂ p₁).1 (chartTransition g₁ g₂ p₁).2)
      (siegelNullLift (chartTransition g₁ g₂ p₂).1 (chartTransition g₁ g₂ p₂).2)
      (siegelNullLift (chartTransition g₁ g₂ p₃).1 (chartTransition g₁ g₂ p₃).2) =
    ((‖chartTransitionRho g₁ g₂ p₁‖ ^ 2 * ‖chartTransitionRho g₁ g₂ p₂‖ ^ 2 *
        ‖chartTransitionRho g₁ g₂ p₃‖ ^ 2 : ℝ) : ℂ) *
      tripleProduct siegelForm (siegelNullLift p₁.1 p₁.2) (siegelNullLift p₂.1 p₂.2)
        (siegelNullLift p₃.1 p₃.2) := by
  rw [siegelNullLift_chartTransition hg₁ hg₂ h₁, siegelNullLift_chartTransition hg₁ hg₂ h₂,
    siegelNullLift_chartTransition hg₁ hg₂ h₃, tripleProduct_smul_complex,
    tripleProduct_unitary siegelForm (hg₁.symm.trans hg₂)]; simp only [norm_mul, mul_pow]
theorem triplePhase_chartTransition (hg₁ : IsHermitianUnitary siegelForm g₁)
    (hg₂ : IsHermitianUnitary siegelForm g₂) {p₁ p₂ p₃ : ℂ × ℝ}
    (h₁ : p₁ ∈ chartOverlapDomain g₁ g₂) (h₂ : p₂ ∈ chartOverlapDomain g₁ g₂)
    (h₃ : p₃ ∈ chartOverlapDomain g₁ g₂) :
    triplePhase siegelForm
      (siegelNullLift (chartTransition g₁ g₂ p₁).1 (chartTransition g₁ g₂ p₁).2)
      (siegelNullLift (chartTransition g₁ g₂ p₂).1 (chartTransition g₁ g₂ p₂).2)
      (siegelNullLift (chartTransition g₁ g₂ p₃).1 (chartTransition g₁ g₂ p₃).2) =
    triplePhase siegelForm (siegelNullLift p₁.1 p₁.2) (siegelNullLift p₂.1 p₂.2)
      (siegelNullLift p₃.1 p₃.2) := by
  rw [triplePhase_def, tripleProduct_chartTransition hg₁ hg₂ h₁ h₂ h₃]
  have hp : ∀ {q}, q ∈ chartOverlapDomain g₁ g₂ → 0 < ‖chartTransitionRho g₁ g₂ q‖ :=
    fun hq => norm_pos_iff.mpr (chartTransitionRho_ne_zero hq)
  exact triplePhase_smul_pos (by have := hp h₁; have := hp h₂; have := hp h₃; positivity)
end ChartOverlaps

/-! ### Proposition (Affine and inversion transitions) -/
section AffineAndInversionTransitions
/-- Compactified boundary projection `(ℂ × ℝ) ∪ {∞} → ∂CH²`. -/
noncomputable def compactSiegelProj : Option (ℂ × ℝ) → Projectivization ℂ (Fin 3 → ℂ)
  | none => siegelInf
  | some p => stdHeisenbergInv p
@[simp] theorem compactSiegelProj_none : compactSiegelProj none = siegelInf := by rfl
@[simp] theorem compactSiegelProj_some (p : ℂ × ℝ) :
    compactSiegelProj (some p) = stdHeisenbergInv p := by rfl
private theorem siegelNullLift0_add_star (g : ℂ × ℝ) :
    siegelNullLift g.1 g.2 0 + (starRingEnd ℂ) (siegelNullLift g.1 g.2 0) +
      g.1 * (starRingEnd ℂ) g.1 = 0 := by
  have h0 := self_eq_zero_of_mem_VNull (siegelNullLift_mem_VNull g.1 g.2)
  simp only [siegelForm_apply, siegelNullLift_one, siegelNullLift_two, star_one, mul_one,
    one_mul, Complex.star_def] at h0; linear_combination h0
private theorem unit_complex_mul_star {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) :
    (⟨c, s⟩ : ℂ) * (starRingEnd ℂ) (⟨c, s⟩ : ℂ) = 1 :=
  Complex.ext (by simp; nlinarith) (by simp; ring)
private theorem chartTransition_refl_of_lift {G : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)}
    {p q : ℂ × ℝ} {c : ℂ} (hc : c ≠ 0)
    (hlift : G (siegelNullLift p.1 p.2) = c • siegelNullLift q.1 q.2) :
    p ∈ chartOverlapDomain (LinearEquiv.refl ℂ (Fin 3 → ℂ)) G ∧
    chartTransitionRho (LinearEquiv.refl ℂ (Fin 3 → ℂ)) G p = c⁻¹ ∧
    chartTransition (LinearEquiv.refl ℂ (Fin 3 → ℂ)) G p = q := by
  have h2 : G (siegelNullLift p.1 p.2) 2 = c := by rw [hlift]; simp
  refine ⟨by change G (siegelNullLift p.1 p.2) 2 ≠ 0; rwa [h2],
    by change (G (siegelNullLift p.1 p.2) 2)⁻¹ = c⁻¹; rw [h2], ?_⟩
  rw [chartTransition_def, boundaryChart_def, boundaryChartInv_def, LinearEquiv.refl_symm,
    projEquiv_refl_apply, stdHeisenbergInv_def, projEquiv_mk,
    show Projectivization.mk ℂ (G (siegelNullLift p.1 p.2))
        (G.map_ne_zero_iff.mpr (siegelNullLift_ne_zero p.1 p.2)) = stdHeisenbergInv q by
      rw [stdHeisenbergInv_def, Projectivization.mk_eq_mk_iff]; exact ⟨Units.mk0 c hc, hlift.symm⟩,
    stdHeisenbergChart_stdHeisenbergInv]
/-- Siegel Hermitian-unitary equivalence fixing `∞` that induces `heisenbergSim g c s r`. -/
noncomputable def siegelAffineEquiv (g : ℂ × ℝ) (c s r : ℝ) (hc : c ^ 2 + s ^ 2 = 1) (hr : r ≠ 0) :
    (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun Z :=
    ![(r : ℂ) * Z 0 - star g.1 * ((⟨c, s⟩ : ℂ) * Z 1) +
        siegelNullLift g.1 g.2 0 * (((r⁻¹ : ℝ) : ℂ) * Z 2),
      (⟨c, s⟩ : ℂ) * Z 1 + g.1 * (((r⁻¹ : ℝ) : ℂ) * Z 2), ((r⁻¹ : ℝ) : ℂ) * Z 2]
  invFun Z :=
    ![((r⁻¹ : ℝ) : ℂ) * (Z 0 + star g.1 * Z 1 + star (siegelNullLift g.1 g.2 0) * Z 2),
      star (⟨c, s⟩ : ℂ) * (Z 1 - g.1 * Z 2), (r : ℂ) * Z 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  left_inv Z := by
    have hr' := Complex.ofReal_ne_zero.mpr hr; have hu := unit_complex_mul_star hc
    ext i; fin_cases i <;> simp [Complex.ofReal_inv, -siegelNullLift_zero]
    · field_simp [hr']; linear_combination Z 2 * siegelNullLift0_add_star g
    · linear_combination Z 1 * hu
    · field_simp [hr']
  right_inv Z := by
    have hr' := Complex.ofReal_ne_zero.mpr hr; have hu := unit_complex_mul_star hc
    have ha := siegelNullLift0_add_star g
    ext i; fin_cases i <;> simp [Complex.ofReal_inv, -siegelNullLift_zero]
    · field_simp [hr']; linear_combination Z 2 * ha - (starRingEnd ℂ) g.1 * (Z 1 - g.1 * Z 2) * hu
    · field_simp [hr']; linear_combination (Z 1 - g.1 * Z 2) * hu
    · field_simp [hr']
section AffineLemmas
variable (g : ℂ × ℝ) {c s r : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (hr : r ≠ 0)
@[simp] theorem siegelAffineEquiv_zero (Z : Fin 3 → ℂ) : siegelAffineEquiv g c s r hc hr Z 0 =
    (r : ℂ) * Z 0 - star g.1 * ((⟨c, s⟩ : ℂ) * Z 1) +
      siegelNullLift g.1 g.2 0 * (((r⁻¹ : ℝ) : ℂ) * Z 2) := by rfl
@[simp] theorem siegelAffineEquiv_one (Z : Fin 3 → ℂ) : siegelAffineEquiv g c s r hc hr Z 1 =
    (⟨c, s⟩ : ℂ) * Z 1 + g.1 * (((r⁻¹ : ℝ) : ℂ) * Z 2) := by rfl
@[simp] theorem siegelAffineEquiv_two (Z : Fin 3 → ℂ) :
    siegelAffineEquiv g c s r hc hr Z 2 = ((r⁻¹ : ℝ) : ℂ) * Z 2 := by rfl
theorem siegelAffineEquiv_isHermitianUnitary :
    IsHermitianUnitary siegelForm (siegelAffineEquiv g c s r hc hr) := by
  have hr' := Complex.ofReal_ne_zero.mpr hr; rw [isHermitianUnitary_iff]; intro Z W
  simp only [siegelForm_apply, siegelAffineEquiv_zero, siegelAffineEquiv_one,
    siegelAffineEquiv_two, star_add, star_sub, star_mul, Complex.star_def,
    Complex.conj_ofReal, starRingEnd_self_apply]
  rw [Complex.ofReal_inv]; field_simp [hr']
  linear_combination Z 2 * (starRingEnd ℂ) (W 2) * siegelNullLift0_add_star g +
    (r : ℂ) ^ 2 * Z 1 * (starRingEnd ℂ) (W 1) * unit_complex_mul_star hc
theorem siegelAffineEquiv_infLift :
    siegelAffineEquiv g c s r hc hr siegelInfLift = (r : ℂ) • siegelInfLift := by
  ext i; fin_cases i <;> simp
theorem projEquiv_siegelAffineEquiv_inf :
    projEquiv (siegelAffineEquiv g c s r hc hr) siegelInf = siegelInf := by
  rw [siegelInf_def, projEquiv_mk, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 _ (Complex.ofReal_ne_zero.mpr hr), (siegelAffineEquiv_infLift g hc hr).symm⟩
theorem siegelAffineEquiv_nullLift (p : ℂ × ℝ) :
    siegelAffineEquiv g c s r hc hr (siegelNullLift p.1 p.2) =
      ((r⁻¹ : ℝ) : ℂ) • siegelNullLift (heisenbergSim g c s r p).1 (heisenbergSim g c s r p).2 := by
  have hr' := Complex.ofReal_ne_zero.mpr hr
  have hfst : (heisenbergSim g c s r p).1 = g.1 + (⟨c, s⟩ : ℂ) * ((r : ℂ) * p.1) := by
    rw [heisenbergSim_def, heisenbergLeftMul_apply, heisenbergRot_fst_eq, heisenbergDil_apply]
  have hsnd : (heisenbergSim g c s r p).2 = g.2 + r ^ 2 * p.2 +
      2 * (g.1.im * ((⟨c, s⟩ : ℂ) * ((r : ℂ) * p.1)).re -
        g.1.re * ((⟨c, s⟩ : ℂ) * ((r : ℂ) * p.1)).im) := by
    rw [heisenbergSim_def, heisenbergLeftMul_apply, ← heisenbergRot_fst_eq]
    simp only [heisenbergRot_apply, heisenbergDil_apply, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  ext i; fin_cases i <;> dsimp
  · rw [siegelAffineEquiv_zero, siegelNullLift_zero, siegelNullLift_one, siegelNullLift_two,
      siegelNullLift_zero, siegelNullLift_zero, hfst, hsnd, Complex.ofReal_inv]; field_simp [hr']
    exact Complex.ext (by
        simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, -Complex.ofReal_pow]
        linear_combination (p.1.re ^ 2 + p.1.im ^ 2) * r ^ 2 * hc)
      (by simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, -Complex.ofReal_pow]; ring)
  · rw [siegelAffineEquiv_one, siegelNullLift_one, siegelNullLift_one, siegelNullLift_two,
      hfst, Complex.ofReal_inv]; field_simp [hr']; ring
  · rw [siegelAffineEquiv_two, siegelNullLift_two, siegelNullLift_two]
/-- Proposition (Affine transitions): every affine Heisenberg similarity is a global chart
transition induced by `siegelAffineEquiv`, with constant projective weight `ρ(p) = r`. -/
theorem chartTransition_siegelAffineEquiv (p : ℂ × ℝ) :
    p ∈ chartOverlapDomain (LinearEquiv.refl ℂ (Fin 3 → ℂ)) (siegelAffineEquiv g c s r hc hr) ∧
    chartTransitionRho (LinearEquiv.refl ℂ (Fin 3 → ℂ)) (siegelAffineEquiv g c s r hc hr) p =
      (r : ℂ) ∧
    chartTransition (LinearEquiv.refl ℂ (Fin 3 → ℂ)) (siegelAffineEquiv g c s r hc hr) p =
      heisenbergSim g c s r p := by
  simpa [Complex.ofReal_inv] using chartTransition_refl_of_lift
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr)) (siegelAffineEquiv_nullLift g hc hr p)
/-- Compactified affine similarities agree with the projective action of `siegelAffineEquiv`. -/
theorem projEquiv_siegelAffineEquiv_compact (x : Option (ℂ × ℝ)) :
    projEquiv (siegelAffineEquiv g c s r hc hr) (compactSiegelProj x) =
      compactSiegelProj (compactHeisenbergSim g c s r x) := by
  cases x with
  | none => simpa using projEquiv_siegelAffineEquiv_inf g hc hr
  | some p =>
    simp only [compactSiegelProj_some, compactHeisenbergSim_some, stdHeisenbergInv_def,
      projEquiv_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 ((r⁻¹ : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr)),
      (siegelAffineEquiv_nullLift g hc hr p).symm⟩
end AffineLemmas
/-- The Siegel coordinate swap sends the finite origin to `∞`, supplying the chart `ψ_0`. -/
theorem projEquiv_siegelSwap_origin : projEquiv siegelSwap siegelOrigin = siegelInf := by
  rw [siegelOrigin_def, siegelInf_def, projEquiv_mk]; congr 1; exact siegelSwap_origin
/-- Proposition (Inversion transition): standard Heisenberg inversion is the chart transition
between the standard chart (`id`, omitting `∞`) and the swap chart (`siegelSwap`, omitting `0`). -/
theorem chartTransition_siegelSwap {p : ℂ × ℝ} (hp : p ≠ (0, 0)) :
    p ∈ chartOverlapDomain (LinearEquiv.refl ℂ (Fin 3 → ℂ)) siegelSwap ∧
    chartTransitionRho (LinearEquiv.refl ℂ (Fin 3 → ℂ)) siegelSwap p = heisenbergInvAlpha p ∧
    chartTransition (LinearEquiv.refl ℂ (Fin 3 → ℂ)) siegelSwap p = heisenbergInv p := by
  have hlift : siegelSwap (siegelNullLift p.1 p.2) =
      (heisenbergInvAlpha p)⁻¹ • siegelNullLift (heisenbergInv p).1 (heisenbergInv p).2 := by
    rw [siegelNullLift_heisenbergInv hp, inv_smul_smul₀ (heisenbergInvAlpha_ne_zero hp)]
  simpa using chartTransition_refl_of_lift (inv_ne_zero (heisenbergInvAlpha_ne_zero hp)) hlift
/-- Compactified Heisenberg inversion agrees with the projective action of `siegelSwap`. -/
theorem projEquiv_siegelSwap_compact (x : Option (ℂ × ℝ)) :
    projEquiv siegelSwap (compactSiegelProj x) = compactSiegelProj (compactHeisenbergInv x) := by
  cases x with
  | none =>
    simp only [compactSiegelProj_none, compactHeisenbergInv_none, compactSiegelProj_some,
      siegelInf_def, stdHeisenbergInv_def, projEquiv_mk]; congr 1; exact siegelSwap_infLift
  | some p =>
    by_cases hp : p = (0, 0)
    · subst hp; simp only [compactSiegelProj_some, compactHeisenbergInv_origin,
        compactSiegelProj_none]; exact projEquiv_siegelSwap_origin
    · rw [compactHeisenbergInv_some_of_ne_zero hp]
      simp only [compactSiegelProj_some, stdHeisenbergInv_def, projEquiv_mk,
        Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 (heisenbergInvAlpha p)⁻¹ (inv_ne_zero (heisenbergInvAlpha_ne_zero hp)), by
        change (heisenbergInvAlpha p)⁻¹ • siegelNullLift (heisenbergInv p).1 (heisenbergInv p).2 = _
        rw [siegelNullLift_heisenbergInv hp, inv_smul_smul₀ (heisenbergInvAlpha_ne_zero hp)]⟩
end AffineAndInversionTransitions

/-! ### Definition (Atlas CR circle) and Theorem (Chains are the CR circles of the atlas) -/
section AtlasCRCircles
/-- A boundary subset `S ⊆ ∂CH²` is an atlas CR circle in chart `g` if some `q ∈ V_+` cuts out `S`
by `H(ξ̂(ζ, t), q) = 0` on finite points and `H(ξ̂(∞), q) = 0` at `g⁻¹(∞)`. -/
def IsAtlasCRCircleInChart (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (S : Set (Projectivization ℂ (Fin 3 → ℂ))) : Prop :=
  S ⊆ boundaryCH2 siegelForm ∧ ∃ q ∈ VPos siegelForm,
    (∀ p : ℂ × ℝ, boundaryChartInv g p ∈ S ↔ siegelForm (siegelNullLift p.1 p.2) q = 0) ∧
    (projEquiv g.symm siegelInf ∈ S ↔ siegelForm siegelInfLift q = 0)
theorem isAtlasCRCircleInChart_iff (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (S : Set (Projectivization ℂ (Fin 3 → ℂ))) :
    IsAtlasCRCircleInChart g S ↔ S ⊆ boundaryCH2 siegelForm ∧ ∃ q ∈ VPos siegelForm,
      (∀ p : ℂ × ℝ, boundaryChartInv g p ∈ S ↔ siegelForm (siegelNullLift p.1 p.2) q = 0) ∧
      (projEquiv g.symm siegelInf ∈ S ↔ siegelForm siegelInfLift q = 0) := by rfl
/-- An atlas CR circle is a boundary subset satisfying `IsAtlasCRCircleInChart` in some chart. -/
def IsAtlasCRCircle (S : Set (Projectivization ℂ (Fin 3 → ℂ))) : Prop :=
  ∃ g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ),
    IsHermitianUnitary siegelForm g ∧ IsAtlasCRCircleInChart g S
theorem isAtlasCRCircle_iff (S : Set (Projectivization ℂ (Fin 3 → ℂ))) :
    IsAtlasCRCircle S ↔ ∃ g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ),
      IsHermitianUnitary siegelForm g ∧ IsAtlasCRCircleInChart g S := by rfl
theorem siegelForm_siegelNullLift_eq (ζ : ℂ) (t : ℝ) (q : Fin 3 → ℂ) :
    siegelForm (siegelNullLift ζ t) q =
      ((-((‖ζ‖ ^ 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2) * star (q 2) +
        ζ * star (q 1) + star (q 0) := by simp [siegelForm_apply]
private theorem mem_boundaryCH2_of_mem_boundaryChain {p : Fin 3 → ℂ}
    {x : Projectivization ℂ (Fin 3 → ℂ)} (hx : x ∈ boundaryChain siegelForm p) :
    x ∈ boundaryCH2 siegelForm := by
  induction x using Projectivization.ind with | h z hz =>
    rw [mk_mem_boundaryChain_iff] at hx; exact (mk_mem_boundaryCH2_iff hz).mpr hx.2
variable {g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)}
theorem boundaryChartInv_mem_boundaryChain_iff (hg : IsHermitianUnitary siegelForm g)
    (p : Fin 3 → ℂ) (ζ : ℂ) (t : ℝ) :
    boundaryChartInv g (ζ, t) ∈ boundaryChain siegelForm p ↔
      siegelForm (siegelNullLift ζ t) (g p) = 0 := by
  rw [← hg.projEquiv_mem_boundaryChain_iff p (boundaryChartInv g (ζ, t)),
    projEquiv_boundaryChartInv, stdHeisenbergInv_def, mk_mem_boundaryChain_iff, mem_hermOrth_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, siegelNullLift_mem_VNull ζ t⟩⟩
theorem boundaryChartInv_mem_boundaryChain_explicit_iff (hg : IsHermitianUnitary siegelForm g)
    (p : Fin 3 → ℂ) (ζ : ℂ) (t : ℝ) :
    boundaryChartInv g (ζ, t) ∈ boundaryChain siegelForm p ↔
      ((-((‖ζ‖ ^ 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2) * star (g p 2) +
        ζ * star (g p 1) + star (g p 0) = 0 := by
  rw [boundaryChartInv_mem_boundaryChain_iff hg, siegelForm_siegelNullLift_eq]
theorem omitted_pole_mem_boundaryChain_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) {ω : V} (hω : ω ∈ VNull h) (p : V) :
    Projectivization.mk ℂ ω (ne_zero_of_mem_VNull hω) ∈ boundaryChain h p ↔ h ω p = 0 := by
  rw [mk_mem_boundaryChain_iff, mem_hermOrth_iff]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hω⟩⟩
theorem siegelInf_mem_boundaryChain_iff (p : Fin 3 → ℂ) :
    siegelInf ∈ boundaryChain siegelForm p ↔ p 2 = 0 := by
  rw [siegelInf_def, omitted_pole_mem_boundaryChain_iff siegelForm siegelInfLift_mem_VNull p]
  simp [siegelForm_apply]
/-- Every Hermitian boundary chain `C_p` (`p ∈ V_+`) is an atlas CR circle in every chart `g`. -/
theorem boundaryChain_isAtlasCRCircleInChart (hg : IsHermitianUnitary siegelForm g)
    {p : Fin 3 → ℂ} (hp : p ∈ VPos siegelForm) :
    IsAtlasCRCircleInChart g (boundaryChain siegelForm p) :=
  ⟨fun _ => mem_boundaryCH2_of_mem_boundaryChain, g p, (hg.mem_VPos_iff p).mpr hp,
    fun q => boundaryChartInv_mem_boundaryChain_iff hg p q.1 q.2, by
      rw [← hg.projEquiv_mem_boundaryChain_iff p (projEquiv g.symm siegelInf),
        projEquiv_symm_eq, (projEquiv g).apply_symm_apply, siegelInf_def,
        omitted_pole_mem_boundaryChain_iff siegelForm siegelInfLift_mem_VNull (g p)]⟩
/-- Chart-specific CR-circle characterization: `S` is an atlas CR circle in `g` iff `S = C_p`. -/
theorem isAtlasCRCircleInChart_iff_exists_boundaryChain (hg : IsHermitianUnitary siegelForm g)
    (S : Set (Projectivization ℂ (Fin 3 → ℂ))) :
    IsAtlasCRCircleInChart g S ↔ ∃ p ∈ VPos siegelForm, S = boundaryChain siegelForm p := by
  refine ⟨?_, fun ⟨_, hp_pos, hS⟩ => hS ▸ boundaryChain_isAtlasCRCircleInChart hg hp_pos⟩
  rintro ⟨hS_sub, q, hq_pos, hfin, hinf⟩
  refine ⟨g.symm q, (hg.symm.mem_VPos_iff q).mpr hq_pos, ?_⟩
  set ω := projEquiv g.symm siegelInf
  have hω : projEquiv g ω = siegelInf := by
    rw [show ω = projEquiv g.symm siegelInf from rfl, projEquiv_symm_eq]
    exact (projEquiv g).apply_symm_apply _
  ext x; by_cases hx_bd : x ∈ boundaryCH2 siegelForm
  · by_cases hxω : x = ω
    · subst hxω; rw [hinf, ← hg.projEquiv_mem_boundaryChain_iff (g.symm q) ω, hω,
        g.apply_symm_apply, siegelInf_def,
        omitted_pole_mem_boundaryChain_iff siegelForm siegelInfLift_mem_VNull q]
    · set p := boundaryChart g x
      rw [← boundaryChartInv_boundaryChart hg hω ⟨hx_bd, hxω⟩, hfin p,
        boundaryChartInv_mem_boundaryChain_iff hg (g.symm q) p.1 p.2, g.apply_symm_apply]
  · exact ⟨fun hxS => absurd (hS_sub hxS) hx_bd,
      fun hxC => absurd (mem_boundaryCH2_of_mem_boundaryChain hxC) hx_bd⟩
/-- Chart independence of atlas CR circles: holding in one chart iff holding in every chart. -/
theorem isAtlasCRCircle_iff_forall (S : Set (Projectivization ℂ (Fin 3 → ℂ))) :
    IsAtlasCRCircle S ↔ ∀ g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ),
      IsHermitianUnitary siegelForm g → IsAtlasCRCircleInChart g S :=
  ⟨fun ⟨_, hg₀, hS⟩ _ hg => (isAtlasCRCircleInChart_iff_exists_boundaryChain hg S).mpr
      ((isAtlasCRCircleInChart_iff_exists_boundaryChain hg₀ S).mp hS),
   fun hall => ⟨LinearEquiv.refl ℂ (Fin 3 → ℂ), isHermitianUnitary_refl siegelForm,
      hall _ (isHermitianUnitary_refl siegelForm)⟩⟩
/-- Theorem (Chains are the CR circles of the atlas): the atlas CR circles are precisely the
Hermitian boundary chains `C_p` with `p ∈ V_+`. -/
theorem isAtlasCRCircle_iff_exists_boundaryChain (S : Set (Projectivization ℂ (Fin 3 → ℂ))) :
    IsAtlasCRCircle S ↔ ∃ p ∈ VPos siegelForm, S = boundaryChain siegelForm p :=
  ⟨fun ⟨_, hg, hS⟩ => (isAtlasCRCircleInChart_iff_exists_boundaryChain hg S).mp hS,
   fun ⟨_, hp_pos, hS⟩ => ⟨LinearEquiv.refl ℂ (Fin 3 → ℂ), isHermitianUnitary_refl siegelForm,
      hS ▸ boundaryChain_isAtlasCRCircleInChart (isHermitianUnitary_refl siegelForm) hp_pos⟩⟩
theorem boundaryChain_isAtlasCRCircle {p : Fin 3 → ℂ} (hp : p ∈ VPos siegelForm) :
    IsAtlasCRCircle (boundaryChain siegelForm p) :=
  (isAtlasCRCircle_iff_exists_boundaryChain (boundaryChain siegelForm p)).mpr ⟨p, hp, rfl⟩
end AtlasCRCircles
end
end Papers.arxiv_2606_26129
