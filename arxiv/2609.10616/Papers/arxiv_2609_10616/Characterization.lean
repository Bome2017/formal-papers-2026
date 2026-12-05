module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Dbeibia, "A note on the Browder
   S-spectrum of a bounded quaternionic operator", arXiv:2609.10616,
   https://arxiv.org/abs/2609.10616. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10616.Factorization
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Topology.Algebra.Module.Complement

/-!
# Characterization and Perturbation Stability of the Browder $S$-Spectrum

This module formalizes Section 4 of Mohamed Ali Dbeibia, *"A note on the
Browder S-spectrum of a bounded quaternionic operator"* (`arXiv:2609.10616`):

- `Papers.arxiv_2609_10616.rieszSphereProjection_mem_Bo_of_mem_sd`,
  `commute_rieszSphereProjection_of_mem_sd`, `sQuadraticPencil_add_rieszSphereProjection_mem_G`,
  `notMem_sS_add_rieszSphereProjection`: perturbation by the Riesz projector
  $P_{[q]}$ for $q \in \sigma_d^S(A)$.
- `Papers.arxiv_2609_10616.sS_eq_sAxialSphere_of_isNilpotent`: localization
  by nilpotence: if $Q_q(T)$ is nilpotent on a nonzero real normed right $\mathbb{H}$-space $M$,
  then $\sigma_S(T) = [q]$.
- `Papers.arxiv_2609_10616.sigb_eq_sS_sdiff_sd`: Arzini--Jaatit spectral
  characterization $\sigma_b^S(A) = \sigma_S(A) \setminus \sigma_d^S(A)$.
- `Papers.arxiv_2609_10616.sigb_eq_iInter_CA`: main theorem
  $\sigma_b^S(A) = \bigcap_{K \in \mathcal{C}_A} \sigma_S(A + K)$.
- `Papers.arxiv_2609_10616.sigb_add_eq_sigb_of_mem_CA`: pointwise
  stability $\sigma_b^S(A + K) = \sigma_b^S(A)$ for $K \in \mathcal{C}_A$.
- `Papers.arxiv_2609_10616.sigb_eq_iInter_CA_inter_Boo`: finite-rank
  refinement
  $\sigma_b^S(A) = \bigcap_{K \in \mathcal{C}_A \cap \mathcal{B}_{00}(V)} \sigma_S(A + K)$.

## Source correspondence

- `Arxiv_paper.tex`:
  -  (lines 257–267)
  -  (lines 269–283)
  -  (lines 286–318)
  -  (lines 322–331)
  -  (lines 335–358)
  -  (lines 360–374).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Submodule Module.End Polynomial Topology
open scoped Quaternion InnerProductSpace

namespace Papers.arxiv_2609_10616

/-! ### 1. Perturbation by the Riesz projector (`lem:proj`) -/

section RieszProjectorPerturbation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- **Lemma (`lem:proj`, compactness)**: if $q \in \sigma_d^S(A)$, then
$P_{[q]} \in \mathcal{B}_0(V)$. -/
theorem rieszSphereProjection_mem_Bo_of_mem_sd {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ} (hq : q ∈ sd A) :
    Quaternion.rieszSphereProjection A q ∈ Bo V :=
  R2_Boo_subset_Bo hq.2

/-- **Lemma (`lem:proj`, commutativity)**: if $q \in \sigma_d^S(A)$, then $P_{[q]}$ commutes with
$A$. -/
theorem commute_rieszSphereProjection_of_mem_sd {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ} (hq : q ∈ sd A) :
    Commute A (Quaternion.rieszSphereProjection A q) :=
  (R5_riesz_projection hq.1).2.1.symm

/-- **Lemma (`lem:proj`, invertibility)**: if $q \in \sigma_d^S(A)$, then $Q_q(A + P_{[q]})$ is
invertible. -/
theorem sQuadraticPencil_add_rieszSphereProjection_mem_G {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : q ∈ sd A) :
    Quaternion.sQuadraticPencil q (A + Quaternion.rieszSphereProjection A q) ∈ G V := by
  have h1 := R7_riesz_invertibility hq.1
  have h5 := R5_riesz_projection hq.1
  rwa [← perturbation_identity_idempotent h5.1 h5.2.1.symm q] at h1

/-- **Lemma (`lem:proj`, spectral exclusion)**: if $q \in \sigma_d^S(A)$, then
$q \notin \sigma_S(A + P_{[q]})$. -/
theorem notMem_sS_add_rieszSphereProjection {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ} (hq : q ∈ sd A) :
    q ∉ sS (A + Quaternion.rieszSphereProjection A q) := by
  rw [mem_sS_iff, not_not]
  exact sQuadraticPencil_add_rieszSphereProjection_mem_G hq

end RieszProjectorPerturbation

/-! ### 2. Localization by nilpotence (`lem:loc`) -/

section Localization

private lemma sQuadraticPoly_monic (q : ℍ) : (sQuadraticPoly q).Monic := by
  rw [sQuadraticPoly_def, show (X ^ 2 - C (2 * q.re) * X + C (‖q‖ ^ 2) : ℝ[X]) =
    X ^ 2 + (-C (2 * q.re) * X + C (‖q‖ ^ 2)) by ring]
  exact Polynomial.monic_X_pow_add (by compute_degree!)

private lemma sQuadraticPoly_natDegree (q : ℍ) : (sQuadraticPoly q).natDegree = 2 := by
  rw [sQuadraticPoly_def, show (X ^ 2 - C (2 * q.re) * X + C (‖q‖ ^ 2) : ℝ[X]) =
    X ^ 2 + (-C (2 * q.re) * X + C (‖q‖ ^ 2)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · compute_degree!

private lemma norm_sq_eq_re_sq_add_norm_im_sq (r : ℍ) : ‖r‖ ^ 2 = r.re ^ 2 + ‖r.im‖ ^ 2 := by
  have h1 := r.normSq_def'
  rw [Quaternion.normSq_eq_norm_mul_self, ← sq] at h1
  have him : r.im.normSq = ‖r.im‖ ^ 2 := by
    rw [Quaternion.normSq_eq_norm_mul_self, sq]
  have him2 : r.im.normSq = r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2 := by
    simp [Quaternion.normSq_def']
  linarith

private lemma isCoprime_sQuadraticPoly_of_notMem {q s : ℍ} (hs : s ∉ Quaternion.sAxialSphere q) :
    IsCoprime (sQuadraticPoly q) (sQuadraticPoly s) := by
  refine EuclideanDomain.isCoprime_of_dvd (fun h ↦ (sQuadraticPoly_monic q).ne_zero h.1) ?_
  intro D hD_nu hD0 hDq hDs
  have hDq_deg : D.natDegree ≤ 2 :=
    sQuadraticPoly_natDegree q ▸ Polynomial.natDegree_le_of_dvd hDq (sQuadraticPoly_monic q).ne_zero
  have hD_pos : 0 < D.natDegree := by
    by_contra h0
    have hdeg0 : D.natDegree = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
    have hC : D = C (D.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hcoeff0 : D.coeff 0 ≠ 0 := fun hc0 ↦ hD0 (by rw [hC, hc0, map_zero])
    exact hD_nu (by rw [hC]; exact isUnit_C.mpr hcoeff0.isUnit)
  interval_cases hdeg : D.natDegree
  · obtain ⟨a, ha⟩ : ∃ a : ℝ, D.IsRoot a := by
      have hlin : D = C (D.coeff 1) * X + C (D.coeff 0) :=
        Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hdeg.le)
      have hlc : D.coeff 1 ≠ 0 := by
        rw [← hdeg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hD0
      refine ⟨-D.coeff 0 / D.coeff 1, ?_⟩
      rw [Polynomial.IsRoot]
      calc D.eval (-D.coeff 0 / D.coeff 1)
          = (C (D.coeff 1) * X + C (D.coeff 0)).eval (-D.coeff 0 / D.coeff 1) := by rw [← hlin]
        _ = D.coeff 1 * (-D.coeff 0 / D.coeff 1) + D.coeff 0 := by simp
        _ = 0 := by rw [neg_div, mul_neg, mul_div_cancel₀ _ hlc, neg_add_cancel]
    have hroot : ∀ r : ℍ, D ∣ sQuadraticPoly r → r.re = a ∧ r.im = 0 := by
      intro r hr
      have hr0 : (sQuadraticPoly r).eval a = 0 :=
        Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hr ha
      rw [sQuadraticPoly_def] at hr0
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hr0
      have hnorm : ‖r‖ ^ 2 = r.re ^ 2 + ‖r.im‖ ^ 2 := norm_sq_eq_re_sq_add_norm_im_sq r
      have hsq : (a - r.re) ^ 2 + ‖r.im‖ ^ 2 = 0 := by linarith
      have him0 : ‖r.im‖ = 0 := by nlinarith [sq_nonneg (a - r.re), sq_nonneg ‖r.im‖]
      have hre : r.re = a := by nlinarith [sq_nonneg (a - r.re), sq_nonneg ‖r.im‖]
      exact ⟨hre, norm_eq_zero.mp him0⟩
    obtain ⟨hq_re, hq_im⟩ := hroot q hDq
    obtain ⟨hs_re, hs_im⟩ := hroot s hDs
    apply hs
    rw [Quaternion.mem_sAxialSphere_iff_re_eq_and_norm_im_eq]
    exact ⟨hs_re.trans hq_re.symm, by simp [hs_im, hq_im]⟩
  · have hd_eq : ∀ r : ℍ, D ∣ sQuadraticPoly r →
        (C (D.leadingCoeff⁻¹) * D = sQuadraticPoly r) := by
      intro r ⟨E, hE⟩
      have hE0 : E ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hE
        exact (sQuadraticPoly_monic r).ne_zero hE
      have hdeg_r : (D * E).natDegree = 2 := by
        rw [← hE]
        exact sQuadraticPoly_natDegree r
      rw [Polynomial.natDegree_mul hD0 hE0, hdeg] at hdeg_r
      have hE_deg : E.natDegree = 0 := by omega
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hE_deg
      have hlc : c * D.leadingCoeff = 1 := by
        have hlc' := congrArg Polynomial.leadingCoeff hE
        rw [Polynomial.leadingCoeff_mul, ← hc, Polynomial.leadingCoeff_C,
          (sQuadraticPoly_monic r).leadingCoeff, mul_comm] at hlc'
        exact hlc'.symm
      have hc_inv : c = D.leadingCoeff⁻¹ := eq_inv_of_mul_eq_one_left hlc
      rw [← hc_inv, hc, mul_comm, ← hE]
    have heq : sQuadraticPoly q = sQuadraticPoly s :=
      (hd_eq q hDq).symm.trans (hd_eq s hDs)
    have hcoeff1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) heq
    have hcoeff0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) heq
    simp only [sQuadraticPoly_def, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hcoeff1 hcoeff0
    norm_num at hcoeff1 hcoeff0
    exact hs ⟨hcoeff1.symm, hcoeff0.symm⟩

/-- **Lemma (`lem:loc`, localization by nilpotence)**: let $M$ be a nonzero real normed right
quaternionic space, $T \in \mathcal{B}(M)$, and $q \in \mathbb{H}$. If $Q_q(T)$ is nilpotent,
then $\sigma_S(T) = [q]$. -/
theorem sS_eq_sAxialSphere_of_isNilpotent {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [Module ℍᵐᵒᵖ M] [IsScalarTower ℝ ℍᵐᵒᵖ M] [Nontrivial M] (T : M →L[ℍᵐᵒᵖ] M) {q : ℍ}
    (hnil : IsNilpotent (Quaternion.sQuadraticPencil q T)) :
    sS T = Quaternion.sAxialSphere q := by
  ext s
  constructor
  · intro hs
    by_contra hs_not
    obtain ⟨u, v, huv⟩ := isCoprime_sQuadraticPoly_of_notMem hs_not
    have heval : Polynomial.aeval T u * Quaternion.sQuadraticPencil q T +
        Polynomial.aeval T v * Quaternion.sQuadraticPencil s T = 1 := by
      have h := congrArg (Polynomial.aeval T) huv
      simpa only [map_add, map_mul, map_one, aeval_sQuadraticPoly] using h
    have hcomm_uQ : Commute (Polynomial.aeval T u) (Quaternion.sQuadraticPencil q T) := by
      rw [← aeval_sQuadraticPoly]
      exact (Commute.all u (sQuadraticPoly q)).map (Polynomial.aeval T)
    have hcomm_vQ : Commute (Polynomial.aeval T v) (Quaternion.sQuadraticPencil s T) := by
      rw [← aeval_sQuadraticPoly]
      exact (Commute.all v (sQuadraticPoly s)).map (Polynomial.aeval T)
    have hnil_uQ : IsNilpotent (Polynomial.aeval T u * Quaternion.sQuadraticPencil q T) :=
      hcomm_uQ.isNilpotent_mul_left hnil
    have hW : IsUnit (1 - Polynomial.aeval T u * Quaternion.sQuadraticPencil q T) :=
      hnil_uQ.isUnit_one_sub
    have hprod_eq : Polynomial.aeval T v * Quaternion.sQuadraticPencil s T =
        1 - Polynomial.aeval T u * Quaternion.sQuadraticPencil q T :=
      eq_sub_of_add_eq' heval
    have hprod_unit : IsUnit (Polynomial.aeval T v * Quaternion.sQuadraticPencil s T) :=
      hprod_eq ▸ hW
    have hQs_unit : IsUnit (Quaternion.sQuadraticPencil s T) :=
      (hcomm_vQ.isUnit_mul_iff.mp hprod_unit).2
    exact (mem_sS_iff.mp hs) hQs_unit
  · intro hs
    have hq_mem : q ∈ sS T := by
      rw [mem_sS_iff]
      exact hnil.not_isUnit
    exact R4_isAxiallySymmetric_sS T hq_mem hs

end Localization

/-! ### 3. Characterization, main theorem, pointwise stability, and finite-rank refinement -/

section MainCharacterization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
private theorem isUnit_restrictCLM_of_bijective {B : V →L[ℍᵐᵒᵖ] V} {S : Submodule ℍᵐᵒᵖ V}
    (hS : ∀ x ∈ S, B x ∈ S) (hS_closed : IsClosed (S : Set V))
    (hinj : ∀ x ∈ S, B x = 0 → x = 0) (hsurj : ∀ y ∈ S, ∃ x ∈ S, B x = y) :
    IsUnit (Quaternion.restrictCLM B hS) := by
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hbij : Function.Bijective (Quaternion.restrictCLM B hS) := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · apply Subtype.ext
      rw [← sub_eq_zero]
      apply hinj (x.1 - y.1) (S.sub_mem x.2 y.2)
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    · obtain ⟨x, hxS, hx⟩ := hsurj y.1 y.2
      exact ⟨⟨x, hxS⟩, Subtype.ext hx⟩
  rw [← Quaternion.isUnit_restrictScalars_iff]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr hbij

omit [InnerProductSpace ℝ V] [CompleteSpace V] [IsBoundedSMul ℍᵐᵒᵖ V]
  [IsScalarTower ℝ ℍᵐᵒᵖ V] in
private theorem pow_zero_restrictCLM_ker {B : V →L[ℍᵐᵒᵖ] V} (m : ℕ) :
    let N := LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m)
    let hN : ∀ x ∈ N, B x ∈ N := fun x hx ↦ by
      change ((B : Module.End ℍᵐᵒᵖ V) ^ m) (B x) = 0
      have hcomm : (B : Module.End ℍᵐᵒᵖ V) ^ m * (B : Module.End ℍᵐᵒᵖ V) =
          (B : Module.End ℍᵐᵒᵖ V) * (B : Module.End ℍᵐᵒᵖ V) ^ m :=
        (pow_succ _ _).symm.trans (pow_succ' _ _)
      have hx' : ((B : Module.End ℍᵐᵒᵖ V) ^ m) x = 0 := hx
      change ((B : Module.End ℍᵐᵒᵖ V) ^ m * (B : Module.End ℍᵐᵒᵖ V)) x = 0
      rw [hcomm]
      change B (((B : Module.End ℍᵐᵒᵖ V) ^ m) x) = 0
      rw [hx', B.map_zero]
    (Quaternion.restrictCLM B hN) ^ m = 0 := by
  intro N hN
  rw [Quaternion.restrictCLM_pow]
  ext x
  have hx : ((B : Module.End ℍᵐᵒᵖ V) ^ m) x.1 = 0 := x.2
  rw [FunLike.coe_zero, Pi.zero_apply, Submodule.coe_zero]
  change ((B ^ m : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V) x.1 = 0
  rw [ContinuousLinearMap.toLinearMap_pow]
  exact hx

omit [CompleteSpace V] [IsBoundedSMul ℍᵐᵒᵖ V] in
private theorem sS_restrictCLM_congr {A : V →L[ℍᵐᵒᵖ] V} {S₁ S₂ : Submodule ℍᵐᵒᵖ V}
    (hS : S₁ = S₂) (h₁ : ∀ x ∈ S₁, A x ∈ S₁) (h₂ : ∀ x ∈ S₂, A x ∈ S₂) :
    Quaternion.sSpectrum (S₁ →L[ℍᵐᵒᵖ] S₁) (Quaternion.restrictCLM A h₁) =
      sS (Quaternion.restrictCLM A h₂) := by
  subst hS
  rfl

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
private theorem isUnit_sQuadraticPencil_of_br_notMem {B : V →L[ℍᵐᵒᵖ] V} {m : ℕ}
    (hB_dsc : HasDescentAt (B : Module.End ℍᵐᵒᵖ V) m)
    (hm_pos : 1 ≤ m) (hM_closed : IsClosed (LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m) : Set V))
    (hcompl : IsCompl (LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m))
      (LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m)))
    (hM_B : ∀ x ∈ LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m),
      B x ∈ LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m)) :
    IsUnit (Quaternion.restrictCLM B hM_B) := by
  refine isUnit_restrictCLM_of_bijective hM_B hM_closed ?_ ?_
  · intro x hxM hBx
    have hxN : x ∈ LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m) := by
      have h1 : (B : Module.End ℍᵐᵒᵖ V) ^ 1 = (B : Module.End ℍᵐᵒᵖ V) := pow_one _
      have hle : LinearMap.ker (B : Module.End ℍᵐᵒᵖ V) ≤
          LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m) := by
        rw [← h1]
        exact (B : Module.End ℍᵐᵒᵖ V).iterateKer.monotone hm_pos
      exact hle hBx
    exact Submodule.disjoint_def.mp hcompl.disjoint x hxM hxN
  · intro y hy
    have hy' : y ∈ LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ (m + 1)) := by
      rw [← hB_dsc]
      exact hy
    obtain ⟨z, hz⟩ := hy'
    refine ⟨((B : Module.End ℍᵐᵒᵖ V) ^ m) z, ⟨z, rfl⟩, ?_⟩
    rw [pow_succ'] at hz
    exact hz

/-- **Lemma (`lem:A`, Arzini--Jaatit spectral characterization)**: for every
$A \in \mathcal{B}(V)$, $\sigma_b^S(A) = \sigma_S(A) \setminus \sigma_d^S(A)$. -/
theorem sigb_eq_sS_sdiff_sd (A : V →L[ℍᵐᵒᵖ] V) : sigb A = sS A \ sd A := by
  ext q
  constructor
  · intro hq
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hunit : Quaternion.sQuadraticPencil q A ∈ G V := by
        simpa [mem_sS_iff] using hnot
      exact hq (R3_G_subset_Br hunit)
    · intro hsd
      have hP_Bo : Quaternion.rieszSphereProjection A q ∈ Bo V :=
        rieszSphereProjection_mem_Bo_of_mem_sd hsd
      have hcomm : Commute A (Quaternion.rieszSphereProjection A q) :=
        commute_rieszSphereProjection_of_mem_sd hsd
      have hR : Quaternion.sQuadraticPencil q (A + Quaternion.rieszSphereProjection A q) ∈ G V :=
        sQuadraticPencil_add_rieszSphereProjection_mem_G hsd
      exact hq (sQuadraticPencil_mem_Br_of_isUnit_add hP_Bo hcomm hR)
  · rintro ⟨hq_sS, hq_not_sd⟩ hB
    set B : V →L[ℍᵐᵒᵖ] V := Quaternion.sQuadraticPencil q A
    set m : ℕ := (Module.End.ascent (B : Module.End ℍᵐᵒᵖ V)).toNat
    have ha_lt : Module.End.ascent (B : Module.End ℍᵐᵒᵖ V) < ⊤ :=
      (ascent_lt_top_iff _).mpr hB.2.1
    have ha_eq : Module.End.ascent (B : Module.End ℍᵐᵒᵖ V) = m :=
      (ENat.natCast_toNat ha_lt.ne).symm
    have hd_eq : Module.End.descent (B : Module.End ℍᵐᵒᵖ V) = m := by
      rw [← ascent_eq_descent_of_mem_Br hB, ha_eq]
    have hB_dsc : HasDescentAt (B : Module.End ℍᵐᵒᵖ V) m :=
      (descent_le_natCast_iff _ m).mp hd_eq.le
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have ha0 : Module.End.ascent (B : Module.End ℍᵐᵒᵖ V) = 0 := by rw [ha_eq, hm0, Nat.cast_zero]
      have hd0 : Module.End.descent (B : Module.End ℍᵐᵒᵖ V) = 0 := by rw [hd_eq, hm0, Nat.cast_zero]
      have hker0 : LinearMap.ker (B : Module.End ℍᵐᵒᵖ V) = ⊥ :=
        (ascent_eq_zero_iff _).mp ha0
      have hran0 : LinearMap.range (B : Module.End ℍᵐᵒᵖ V) = ⊤ :=
        (descent_eq_zero_iff _).mp hd0
      have hunit : IsUnit B := by
        rw [← Quaternion.isUnit_restrictScalars_iff]
        exact ContinuousLinearMap.isUnit_iff_bijective.mpr
          ⟨LinearMap.ker_eq_bot.mp (show (B.restrictScalars ℝ : V →ₗ[ℝ] V).ker = ⊥ from by
            ext v; simpa using Submodule.ext_iff.mp hker0 v),
          LinearMap.range_eq_top.mp (show (B.restrictScalars ℝ : V →ₗ[ℝ] V).range = ⊤ from by
            ext v; simpa using Submodule.ext_iff.mp hran0 v)⟩
      exact (mem_sS_iff.mp hq_sS) hunit
    have hkerB_ne : LinearMap.ker (B : Module.End ℍᵐᵒᵖ V) ≠ ⊥ := by
      intro hbot
      have ha0 : Module.End.ascent (B : Module.End ℍᵐᵒᵖ V) = 0 :=
        (ascent_eq_zero_iff (B : Module.End ℍᵐᵒᵖ V)).mpr hbot
      rw [ha0] at ha_eq
      have hm0 : m = 0 := Nat.cast_injective ha_eq.symm
      omega
    have hsplit := R1_riesz_splitting_of_mem_Br hB
    have hcompl : IsCompl (LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m))
        (LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m)) := hsplit.1
    have hM_closed : IsClosed (LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m) : Set V) :=
      hsplit.2.1
    have htop : (LinearMap.range (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m)).IsTopCompl
        (LinearMap.ker (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m)) := hsplit.2.2.2.1
    set M : Submodule ℍᵐᵒᵖ V := LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m)
    set N : Submodule ℍᵐᵒᵖ V := LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m)
    have htop' : (M.restrictScalars ℝ).IsTopCompl (N.restrictScalars ℝ) := by
      have hB_rs : ((B.restrictScalars ℝ : V →L[ℝ] V) : Module.End ℝ V) =
          (B : Module.End ℍᵐᵒᵖ V).restrictScalars ℝ := rfl
      have hM_eq : M.restrictScalars ℝ =
          LinearMap.range (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m) :=
        Submodule.ext fun v ↦ by
          change v ∈ LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m) ↔
            v ∈ LinearMap.range (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m)
          refine exists_congr fun y ↦ ?_
          rw [hB_rs, Quaternion.linearMap_restrictScalars_pow_apply]
      have hN_eq : N.restrictScalars ℝ =
          LinearMap.ker (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m) :=
        Submodule.ext fun v ↦ by
          change ((B : Module.End ℍᵐᵒᵖ V) ^ m) v = 0 ↔
            (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m) v = 0
          rw [hB_rs, Quaternion.linearMap_restrictScalars_pow_apply]
      rw [hM_eq, hN_eq]
      exact htop
    have hcomm_AB : Commute A B := Quaternion.sQuadraticPencil_commute_self q A
    have hcomm_ABm : Commute A (B ^ m) := hcomm_AB.pow_right m
    have hM_A : ∀ x ∈ M, A x ∈ M := by
      rintro x ⟨y, rfl⟩
      refine ⟨A y, ?_⟩
      have h := DFunLike.congr_fun hcomm_ABm.eq y
      change A (((B ^ m : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V) y) =
        ((B ^ m : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V) (A y) at h
      simpa only [← ContinuousLinearMap.toLinearMap_pow] using h.symm
    have hN_A : ∀ x ∈ N, A x ∈ N := by
      intro x hx
      change ((B : Module.End ℍᵐᵒᵖ V) ^ m) (A x) = 0
      have h := DFunLike.congr_fun hcomm_ABm.eq x
      change A (((B ^ m : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V) x) =
        ((B ^ m : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V) (A x) at h
      have hx' : ((B ^ m : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V) x = 0 := by
        rw [ContinuousLinearMap.toLinearMap_pow]
        exact hx
      rw [← ContinuousLinearMap.toLinearMap_pow, ← h, hx', A.map_zero]
    have hM_B : ∀ x ∈ M, B x ∈ M := hsplit.2.2.2.2.1
    have hN_B : ∀ x ∈ N, B x ∈ N := hsplit.2.2.2.2.2
    have hN_nontriv : Nontrivial N := by
      rw [nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
      obtain ⟨v, hv⟩ := (Submodule.ne_bot_iff _).mp hkerB_ne
      refine ⟨v, ?_, hv.2⟩
      have hle : LinearMap.ker (B : Module.End ℍᵐᵒᵖ V) ≤ N := by
        have h1 : (B : Module.End ℍᵐᵒᵖ V) ^ 1 = (B : Module.End ℍᵐᵒᵖ V) := pow_one _
        rw [← h1]
        exact (B : Module.End ℍᵐᵒᵖ V).iterateKer.monotone hm_pos
      exact hle hv.1
    have hN_nil : IsNilpotent (Quaternion.sQuadraticPencil q (Quaternion.restrictCLM A hN_A)) := by
      rw [Quaternion.sQuadraticPencil_restrictCLM q A hN_A hN_B]
      exact ⟨m, pow_zero_restrictCLM_ker m⟩
    have hN_sS : sS (Quaternion.restrictCLM A hN_A) = Quaternion.sAxialSphere q :=
      sS_eq_sAxialSphere_of_isNilpotent (Quaternion.restrictCLM A hN_A) hN_nil
    have hM_unit : IsUnit (Quaternion.sQuadraticPencil q (Quaternion.restrictCLM A hM_A)) := by
      rw [Quaternion.sQuadraticPencil_restrictCLM q A hM_A hM_B]
      exact isUnit_sQuadraticPencil_of_br_notMem hB_dsc hm_pos hM_closed hcompl hM_B
    have hM_not_q : q ∉ sS (Quaternion.restrictCLM A hM_A) := by
      rw [mem_sS_iff, not_not]
      exact hM_unit
    have hM_disj : Disjoint (Quaternion.sAxialSphere q)
        (sS (Quaternion.restrictCLM A hM_A)) := by
      rw [Set.disjoint_left]
      intro p hp hpM
      exact hM_not_q (R4_isAxiallySymmetric_sS _ hpM (Quaternion.mem_sAxialSphere_comm.mp hp))
    set P : V →L[ℍᵐᵒᵖ] V :=
      { toLinearMap := M.projection N hcompl
        cont := ((M.restrictScalars ℝ).projectionL (N.restrictScalars ℝ) htop').continuous }
    have hP_idem : P * P = P := by
      ext v
      exact (Submodule.projection_eq_self_iff hcompl _).mpr
        (Submodule.projection_apply_mem hcompl v)
    have hP_range : LinearMap.range (P : V →ₗ[ℍᵐᵒᵖ] V) = M :=
      Submodule.range_projection hcompl
    have hP_ker : LinearMap.ker (P : V →ₗ[ℍᵐᵒᵖ] V) = N :=
      Submodule.ker_projection hcompl
    have hcomm_PA : Commute P A := by
      ext v
      have hdecomp : v = M.projection N hcompl v + N.projection M hcompl.symm v :=
        (Submodule.projection_add_projection_eq_self hcompl v).symm
      set m₁ := M.projection N hcompl v
      set n₁ := N.projection M hcompl.symm v
      have hm₁ : m₁ ∈ M := Submodule.projection_apply_mem hcompl v
      have hn₁ : n₁ ∈ N := Submodule.projection_apply_mem hcompl.symm v
      have hAm₁ : A m₁ ∈ M := hM_A m₁ hm₁
      have hAn₁ : A n₁ ∈ N := hN_A n₁ hn₁
      have hP_m : P m₁ = m₁ := (Submodule.projection_eq_self_iff hcompl m₁).mpr hm₁
      have hP_n : P n₁ = 0 := (Submodule.projection_apply_eq_zero_iff hcompl).mpr hn₁
      have hP_Am : P (A m₁) = A m₁ := (Submodule.projection_eq_self_iff hcompl (A m₁)).mpr hAm₁
      have hP_An : P (A n₁) = 0 := (Submodule.projection_apply_eq_zero_iff hcompl).mpr hAn₁
      change P (A v) = A (P v)
      calc P (A v) = P (A (m₁ + n₁)) := by rw [← hdecomp]
        _ = P (A m₁) + P (A n₁) := by rw [A.map_add, P.map_add]
        _ = A m₁ := by rw [hP_Am, hP_An, add_zero]
        _ = A (m₁ + 0) := by rw [add_zero]
        _ = A (P m₁ + P n₁) := by rw [hP_m, hP_n]
        _ = A (P v) := by rw [← P.map_add, ← hdecomp]
    have hsplit_sS := R6_spectral_splitting A P hP_idem hcomm_PA
    have hM_spec_eq := sS_restrictCLM_congr hP_range (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨A y, (DFunLike.congr_fun hcomm_PA.eq.symm y).symm⟩) hM_A
    have hN_spec_eq := sS_restrictCLM_congr hP_ker (fun x hx ↦ by
      change P (A x) = 0
      have hhc : P (A x) = A (P x) := DFunLike.congr_fun hcomm_PA.eq x
      rw [hhc, show P x = 0 from hx, A.map_zero]) hN_A
    have hsS_union : sS A = Quaternion.sAxialSphere q ∪ sS (Quaternion.restrictCLM A hM_A) := by
      rw [hsplit_sS, hM_spec_eq, hN_spec_eq, hN_sS, Set.union_comm]
    have hM_sS_closed : IsClosed (sS (Quaternion.restrictCLM A hM_A)) := by
      have : CompleteSpace M := hM_closed.completeSpace_coe
      exact R4_isClosed_sS (Quaternion.restrictCLM A hM_A)
    have hiso : Quaternion.IsIsolatedAxialSphere A q := by
      rw [Quaternion.isIsolatedAxialSphere_iff, ← sS_def]
      refine ⟨hq_sS, (sS (Quaternion.restrictCLM A hM_A))ᶜ, hM_sS_closed.isOpen_compl, ?_⟩
      rw [hsS_union, Set.inter_union_distrib_left, Set.compl_inter_self, Set.union_empty,
        Set.inter_eq_right.mpr (Set.subset_compl_iff_disjoint_right.mpr hM_disj)]
    exact hq_not_sd ((R8_mem_sd_iff_sQuadraticPencil_mem_W hiso).mpr (R3_Br_subset_W hB))

/-- **Theorem (`thm:main`)**: for every $A \in \mathcal{B}(V)$,
$\sigma_b^S(A) = \bigcap_{K \in \mathcal{C}_A} \sigma_S(A + K)$. -/
theorem sigb_eq_iInter_CA (A : V →L[ℍᵐᵒᵖ] V) : sigb A = ⋂ K ∈ CA A, sS (A + K) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.subset_iInter₂ fun K hK ↦ ?_
    exact sigb_subset_sS_add hK.1 hK.2
  · intro q hq
    by_contra hnot
    have hsplit : q ∈ rS A ∨ q ∈ sd A := by
      rw [← compl_sS]
      by_cases hmem : q ∈ sS A
      · right
        by_contra hnot_sd
        exact hnot ((sigb_eq_sS_sdiff_sd A).symm ▸ ⟨hmem, hnot_sd⟩)
      · exact Or.inl hmem
    rcases hsplit with h_rS | h_sd
    · have h0_CA : (0 : V →L[ℍᵐᵒᵖ] V) ∈ CA A := by
        rw [mem_CA_iff, mem_Bo_iff]
        exact ⟨by simpa only [FunLike.coe_zero] using isCompactOperator_zero,
          Commute.zero_right A⟩
      have hq0 : q ∈ sS (A + 0) := Set.mem_iInter₂.mp hq 0 h0_CA
      rw [add_zero, ← compl_rS] at hq0
      exact hq0 h_rS
    · have hP_CA : Quaternion.rieszSphereProjection A q ∈ CA A :=
        ⟨rieszSphereProjection_mem_Bo_of_mem_sd h_sd,
          commute_rieszSphereProjection_of_mem_sd h_sd⟩
      have hqP : q ∈ sS (A + Quaternion.rieszSphereProjection A q) :=
        Set.mem_iInter₂.mp hq _ hP_CA
      exact notMem_sS_add_rieszSphereProjection h_sd hqP

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
/-- **Theorem (`thm:pointwise`, pointwise stability)**: for every $A \in \mathcal{B}(V)$ and
$K \in \mathcal{C}_A$, $\sigma_b^S(A + K) = \sigma_b^S(A)$. -/
theorem sigb_add_eq_sigb_of_mem_CA (A : V →L[ℍᵐᵒᵖ] V) {K : V →L[ℍᵐᵒᵖ] V} (hK : K ∈ CA A) :
    sigb (A + K) = sigb A := by
  ext q
  simp only [mem_sigb_iff, mem_Br_iff]
  have hpert := perturbation_identity hK.2 q
  set K' : V →L[ℍᵐᵒᵖ] V := (2 : ℝ) • (A * K) + K ^ 2 - (2 * q.re) • K
  have hK'_Bo : K' ∈ Bo V := by
    rw [mem_Bo_iff]
    have hK_Bo : IsCompactOperator K := hK.1
    have h1 : IsCompactOperator (⇑(A * K)) := hK_Bo.clm_comp (A.restrictScalars ℝ)
    have h2 : IsCompactOperator (⇑(K ^ 2)) := by
      rw [sq]
      exact hK_Bo.clm_comp (K.restrictScalars ℝ)
    have h3 : IsCompactOperator (⇑((2 : ℝ) • (A * K))) := by
      simpa only [FunLike.coe_smul] using h1.smul (2 : ℝ)
    have h4 : IsCompactOperator (⇑((2 * q.re) • K)) := by
      simpa only [FunLike.coe_smul] using hK_Bo.smul (2 * q.re)
    exact (h3.add h2).sub h4
  have hcomm_K'_A : Commute K' A := by
    have hc1 : Commute (A * K) A := (Commute.refl A).mul_left hK.2.symm
    have hc2 : Commute (K ^ 2) A := hK.2.symm.pow_left 2
    have hc3 : Commute K A := hK.2.symm
    exact ((hc1.smul_left 2).add_left hc2).sub_left (hc3.smul_left (2 * q.re))
  have hcomm_BK' : Commute (Quaternion.sQuadraticPencil q A) K' :=
    commute_sQuadraticPencil_of_commute q hcomm_K'_A.symm
  rw [hpert]
  exact (Quaternion.isBrowderLinearMap_add_iff_of_isCompactOperator_of_commute hK'_Bo
    hcomm_BK').not

/-- **Corollary (`cor:finite`, finite-rank refinement)**: for every $A \in \mathcal{B}(V)$,
$\sigma_b^S(A) = \bigcap_{K \in \mathcal{C}_A \cap \mathcal{B}_{00}(V)} \sigma_S(A + K)$. -/
theorem sigb_eq_iInter_CA_inter_Boo (A : V →L[ℍᵐᵒᵖ] V) :
    sigb A = ⋂ K ∈ CA A ∩ Boo V, sS (A + K) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [sigb_eq_iInter_CA A]
    exact Set.iInter₂_mono' fun K hK ↦ ⟨K, hK.1, Subset.rfl⟩
  · intro q hq
    by_contra hnot
    have hsplit : q ∈ rS A ∨ q ∈ sd A := by
      rw [← compl_sS]
      by_cases hmem : q ∈ sS A
      · right
        by_contra hnot_sd
        exact hnot ((sigb_eq_sS_sdiff_sd A).symm ▸ ⟨hmem, hnot_sd⟩)
      · exact Or.inl hmem
    rcases hsplit with h_rS | h_sd
    · have h0_CA_Boo : (0 : V →L[ℍᵐᵒᵖ] V) ∈ CA A ∩ Boo V := by
        refine ⟨⟨?_, Commute.zero_right A⟩, ?_⟩
        · rw [mem_Bo_iff]
          simpa only [FunLike.coe_zero] using isCompactOperator_zero
        · rw [mem_Boo_iff, LinearMap.HasFiniteRange, ContinuousLinearMap.toLinearMap_zero,
            LinearMap.range_zero]
          exact Submodule.fg_bot
      have hq0 : q ∈ sS (A + 0) := Set.mem_iInter₂.mp hq 0 h0_CA_Boo
      rw [add_zero, ← compl_rS] at hq0
      exact hq0 h_rS
    · have hP_CA_Boo : Quaternion.rieszSphereProjection A q ∈ CA A ∩ Boo V :=
        ⟨⟨rieszSphereProjection_mem_Bo_of_mem_sd h_sd,
          commute_rieszSphereProjection_of_mem_sd h_sd⟩, h_sd.2⟩
      have hqP : q ∈ sS (A + Quaternion.rieszSphereProjection A q) :=
        Set.mem_iInter₂.mp hq _ hP_CA_Boo
      exact notMem_sS_add_rieszSphereProjection h_sd hqP

end MainCharacterization

end Papers.arxiv_2609_10616
