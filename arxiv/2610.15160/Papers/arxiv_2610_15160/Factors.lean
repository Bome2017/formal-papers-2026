module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "Zero-divisor graphs and
   zero-divisor real rank of $C^*$-algebras", arXiv:2610.15160,
   https://arxiv.org/abs/2610.15160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import Papers.arxiv_2610_15160.MatTwoAndDiffuseFactors

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Order.Zorn

/-!
# Type-I Factor Classification and Positive Zero-Divisor Graphs of Von Neumann Factors

This module completes Section 2 (Corollary 2.1) of Ali Taghavi, *"Zero-divisor graphs and
zero-divisor real rank of $C^*$-algebras"* (`arXiv:2610.15160`, `Positive_Graph-ZDRR.tex`,
lines 597--657), proved entirely under standard Lean axioms:

- **Type-I factor classification (`exists_starAlgEquiv_clm_of_isFactor_typeI`)**:
  Every von Neumann factor $M \subseteq \mathcal{B}(H)$ possessing a minimal projection is
  $*$-isomorphic to $\mathcal{B}(K)$ for a complete Hilbert subspace $K \le H$.
- **Corollary 2.1 (`connected_and_diam_le_four_of_isFactor`,
  `connected_and_diam_le_three_of_no_minimal_projection`, `posZeroDivisorGraph_factor`,
  `factor_hypotheses_nonvacuous_fin_three`)**:
  For every von Neumann factor $M \not\simeq \mathbb{C}, M_2(\mathbb{C})$, $\Gamma_+(M)$ is
  connected with $\mathrm{diam}\,\Gamma_+(M) \le 4$ (equal to $4$ in Type I and $\le 3$ when
  $M$ has no minimal projection).
-/

public section

namespace Papers.arxiv_2610_15160

open scoped CStarAlgebra InnerProductSpace Cardinal ComplexOrder Papers.arxiv_2610_15160

/-! ### Section 4: Type-I Factor Classification and Full Corollary 2.1 -/

section TypeIFactors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma real_imag_decomp_complex {A : Type*} [Ring A] [StarRing A] [Module ℂ A]
    [StarModule ℂ A] (y : A) :
    let h₁ : A := (2 : ℂ)⁻¹ • (y + star y)
    let h₂ : A := (-(Complex.I * (2 : ℂ)⁻¹)) • (y - star y)
    IsSelfAdjoint h₁ ∧ IsSelfAdjoint h₂ ∧ y = h₁ + Complex.I • h₂ := by
  refine ⟨?_, ?_, ?_⟩
  · change star ((2 : ℂ)⁻¹ • (y + star y)) = (2 : ℂ)⁻¹ • (y + star y)
    have hc : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
    rw [star_smul, hc, star_add, star_star, add_comm]
  · change star ((-(Complex.I * (2 : ℂ)⁻¹)) • (y - star y)) =
        (-(Complex.I * (2 : ℂ)⁻¹)) • (y - star y)
    have hc : star (-(Complex.I * (2 : ℂ)⁻¹)) = Complex.I * (2 : ℂ)⁻¹ := by simp
    rw [star_smul, hc, star_sub, star_star, ← neg_sub y (star y), smul_neg, neg_smul]
  · rw [smul_smul, smul_add, smul_sub]
    have hI : Complex.I * -(Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring
    rw [hI]
    have hsum : ((2 : ℂ)⁻¹ • y + (2 : ℂ)⁻¹ • star y) +
        ((2 : ℂ)⁻¹ • y - (2 : ℂ)⁻¹ • star y) = ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • y := by
      rw [add_smul]; abel
    rw [hsum]; norm_num

private lemma isProjectionCentral_of_isFactor [Nontrivial H] {M : VonNeumannAlgebra H}
    (hM : M.IsFactor) : StarProjection.IsProjectionCentral M := by
  rw [StarProjection.isProjectionCentral_iff]
  have h1ne : (1 : M) ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (congrArg (fun a : M ↦ (a : H →L[ℂ] H) x) h0)
  refine ⟨h1ne, fun z hz ↦ ?_⟩
  have hz_center : (z : H →L[ℂ] H) ∈ M.center := by
    rw [VonNeumannAlgebra.mem_center_iff, VonNeumannAlgebra.mem_commutant_iff]
    exact ⟨z.2, fun g hg ↦ congrArg Subtype.val (hz.mul_comm ⟨g, hg⟩)⟩
  rw [VonNeumannAlgebra.isFactor_iff.mp hM, VonNeumannAlgebra.mem_bot] at hz_center
  obtain ⟨c, hc⟩ := hz_center
  have hzc : (z : H →L[ℂ] H) = c • (1 : H →L[ℂ] H) := by
    rw [← hc, Algebra.algebraMap_eq_smul_one]
  have hidem : (c * c) • (1 : H →L[ℂ] H) = c • (1 : H →L[ℂ] H) := by
    have h := congrArg Subtype.val hz.isStarProjection.isIdempotentElem.eq
    change (z : H →L[ℂ] H) * (z : H →L[ℂ] H) = (z : H →L[ℂ] H) at h
    rwa [hzc, smul_mul_smul_comm, mul_one] at h
  have hcc : c * c = c := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hx' := congrArg (fun T : H →L[ℂ] H ↦ T x) hidem
    simp only [smul_apply, one_apply_eq_self] at hx'
    exact smul_left_injective ℂ hx hx'
  by_cases hc0 : c = 0
  · exact Or.inl (Subtype.ext (by rw [hzc, hc0, zero_smul]; rfl))
  · have hc1 : c = 1 := mul_left_cancel₀ hc0 (by simpa using hcc)
    exact Or.inr (Subtype.ext (by rw [hzc, hc1, one_smul]; rfl))

private lemma minimal_corner_eq_smul {M : VonNeumannAlgebra H} {p₀ : M}
    (hp₀ : StarProjection.IsMinimalProjection p₀) (x : M) :
    ∃ c : ℂ, p₀ * x * p₀ = c • p₀ := by
  have hp_clm : IsStarProjection p₀.1 := VonNeumannAlgebra.isStarProjection_coe hp₀.isStarProjection
  have _ := cornerSubspace_nontrivial hp_clm (fun h ↦ hp₀.ne_zero (Subtype.ext h))
  let N := VonNeumannAlgebra.cornerVonNeumannAlgebra M p₀.2 hp_clm
  let emb := VonNeumannAlgebra.cornerEmbed M p₀.2 hp_clm
  have hproj_trivial : ∀ e₀ : N, IsStarProjection e₀ → e₀ = 0 ∨ e₀ = 1 := fun e₀ he₀ ↦ by
    have he := isStarProjection_map_nonUnital emb he₀
    have hep : StarProjection.ProjLe (emb e₀) p₀ := by
      rw [StarProjection.projLe_iff]
      exact Subtype.ext (VonNeumannAlgebra.mul_liftCornerOp_eq hp_clm e₀.1).2
    rcases hp₀.eq_zero_or_eq_of_projLe he hep with h0 | h1
    · exact Or.inl (VonNeumannAlgebra.cornerEmbed_injective M p₀.2 hp_clm
        (h0.trans (map_zero emb).symm))
    · exact Or.inr (VonNeumannAlgebra.cornerEmbed_injective M p₀.2 hp_clm
        (Subtype.ext (by rw [h1]; exact (VonNeumannAlgebra.liftCornerOp_one hp_clm).symm)))
  have hpos_scalar : ∀ a : N, 0 ≤ a → ∃ r : ℝ, a = (r : ℂ) • (1 : N) := fun a ha ↦ by
    rcases spectral_dichotomy_of_nonneg ha with hr | ⟨e₀, he₀, he₀0, he₀1, _⟩
    · exact hr
    · rcases hproj_trivial e₀ he₀ with rfl | rfl <;> contradiction
  have hsa_scalar : ∀ h : N, IsSelfAdjoint h → ∃ r : ℝ, h = (r : ℂ) • (1 : N) := fun h hh ↦ by
    have hh_clm : IsSelfAdjoint h.1 := by
      simpa [IsSelfAdjoint] using congrArg Subtype.val hh.star_eq
    have hnonneg : 0 ≤ h + (‖h.1‖ : ℂ) • (1 : N) := by
      have hle := clm_neg_norm_smul_one_le_of_isSelfAdjoint hh_clm
      change (0 : VonNeumannAlgebra.cornerSubspace p₀.1 →L[ℂ]
        VonNeumannAlgebra.cornerSubspace p₀.1) ≤ h.1 + (‖h.1‖ : ℂ) • 1
      have hle' : -((‖h.1‖ : ℂ) • (1 : VonNeumannAlgebra.cornerSubspace p₀.1 →L[ℂ]
          VonNeumannAlgebra.cornerSubspace p₀.1)) ≤ h.1 := by simpa using hle
      simpa [sub_eq_add_neg] using sub_nonneg.mpr hle'
    obtain ⟨r, hr⟩ := hpos_scalar _ hnonneg
    refine ⟨r - ‖h.1‖, ?_⟩
    rw [Complex.ofReal_sub, sub_smul, ← hr, add_sub_cancel_right]
  let y : N :=
    ⟨VonNeumannAlgebra.compressOp p₀.1 x.1,
      VonNeumannAlgebra.compressOp_mem_cornerVonNeumannAlgebra p₀.2 hp_clm x.2⟩
  obtain ⟨hh₁, hh₂, hdecomp⟩ := real_imag_decomp_complex y
  obtain ⟨r₁, hr₁⟩ := hsa_scalar _ hh₁
  obtain ⟨r₂, hr₂⟩ := hsa_scalar _ hh₂
  have hy_eq : y = ((r₁ : ℂ) + Complex.I * (r₂ : ℂ)) • (1 : N) := by
    rw [hdecomp, hr₁, hr₂, smul_smul, ← add_smul]
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_⟩
  have hemb_y : emb y = p₀ * x * p₀ :=
    Subtype.ext (VonNeumannAlgebra.liftCornerOp_compressOp hp_clm x.1)
  have hemb_1 : emb 1 = p₀ := Subtype.ext (VonNeumannAlgebra.liftCornerOp_one hp_clm)
  rw [← hemb_y, hy_eq, map_smul, hemb_1]

private lemma minimal_corner_eq_inner_smul {M : VonNeumannAlgebra H} {p₀ : M}
    (hp₀ : StarProjection.IsMinimalProjection p₀) {ξ₀ : H}
    (hξ₀_mem : ξ₀ ∈ VonNeumannAlgebra.cornerSubspace p₀.1) (hξ₀_norm : ‖ξ₀‖ = 1) (x : M) :
    p₀ * x * p₀ = ⟪ξ₀, x.1 ξ₀⟫_ℂ • p₀ := by
  obtain ⟨c, hc⟩ := minimal_corner_eq_smul hp₀ x
  have hpξ : p₀.1 ξ₀ = ξ₀ := VonNeumannAlgebra.mem_cornerSubspace_iff.mp hξ₀_mem
  have hc_eq : c = ⟪ξ₀, x.1 ξ₀⟫_ℂ := by
    have h1 : ⟪ξ₀, ((p₀ * x * p₀ : M) : H →L[ℂ] H) ξ₀⟫_ℂ = ⟪ξ₀, x.1 ξ₀⟫_ℂ := by
      change ⟪ξ₀, p₀.1 (x.1 (p₀.1 ξ₀))⟫_ℂ = ⟪ξ₀, x.1 ξ₀⟫_ℂ; rw [hpξ]
      have hadj := ContinuousLinearMap.adjoint_inner_right p₀.1 ξ₀ (x.1 ξ₀)
      change ⟪ξ₀, (star p₀.1) (x.1 ξ₀)⟫_ℂ = ⟪p₀.1 ξ₀, x.1 ξ₀⟫_ℂ at hadj
      rwa [(VonNeumannAlgebra.isStarProjection_coe hp₀.isStarProjection).isSelfAdjoint.star_eq,
        hpξ] at hadj
    have h2 : ⟪ξ₀, ((c • p₀ : M) : H →L[ℂ] H) ξ₀⟫_ℂ = c := by
      change ⟪ξ₀, c • p₀.1 ξ₀⟫_ℂ = c
      rw [hpξ, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ₀_norm]; simp
    rw [← h2, ← hc, h1]
  rwa [hc_eq] at hc

private lemma isMinimalProjection_of_murrayVonNeumannEquiv {M : VonNeumannAlgebra H} {p q : M}
    (hp : StarProjection.IsMinimalProjection p) (hq : IsStarProjection q)
    (heq : StarProjection.MurrayVonNeumannEquiv p q) :
    StarProjection.IsMinimalProjection q := by
  rw [StarProjection.isMinimalProjection_iff]
  have hq0 : q ≠ 0 := fun h0 ↦ hp.ne_zero
    ((StarProjection.murrayVonNeumannEquiv_zero_left_iff hp.isStarProjection).mp (h0 ▸ heq).symm)
  refine ⟨hq0, hq, fun e he heq_le ↦ ?_⟩
  let v : M := heq.normalizedWitness
  have hvvs := heq.normalizedWitness_mul_star_self hp.isStarProjection hq
  have hvp := heq.normalizedWitness_mul_right hp.isStarProjection
  let f : M := star v * e * v
  have hf_sp : IsStarProjection f := ⟨by
    change (star v * e * v) * (star v * e * v) = star v * e * v
    calc star v * e * v * (star v * e * v)
        = star v * e * (v * star v) * e * v := by simp only [mul_assoc]
      _ = star v * (e * q) * e * v := by rw [hvvs]; simp only [mul_assoc]
      _ = star v * (e * e) * v := by rw [heq_le.mul_eq]; simp only [mul_assoc]
      _ = star v * e * v := by rw [he.isIdempotentElem.eq],
    by simp only [IsSelfAdjoint, f, star_mul, star_star, he.isSelfAdjoint.star_eq, mul_assoc]⟩
  have hfp : StarProjection.ProjLe f p := by
    rw [StarProjection.projLe_iff]; dsimp [f]; rw [mul_assoc, hvp]
  have hvev : v * f * star v = e := by
    dsimp only [f]
    calc v * (star v * e * v) * star v = (v * star v) * e * (v * star v) := by simp only [mul_assoc]
      _ = e := by rw [hvvs, heq_le.mul_eq_right he hq, heq_le.mul_eq]
  rcases hp.eq_zero_or_eq_of_projLe hf_sp hfp with h0 | h1
  · exact Or.inl (by rw [← hvev, h0, mul_zero, zero_mul])
  · exact Or.inr (by rw [← hvev, h1, hvp, hvvs])

private lemma murrayVonNeumannSubequiv_of_minimal {M : VonNeumannAlgebra H}
    (hC : StarProjection.IsProjectionCentral M) {p q : M}
    (hp : StarProjection.IsMinimalProjection p) (hq : IsStarProjection q) (hq0 : q ≠ 0) :
    StarProjection.MurrayVonNeumannSubequiv p q := by
  rcases VonNeumannAlgebra.murrayVonNeumannSubequiv_or_of_isProjectionCentral hC
      hp.isStarProjection hq with hle | hge
  · exact hle
  · obtain ⟨r, hr, hrp, hqr⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hge
    have hr0 : r ≠ 0 := fun h0 ↦ hq0
      ((StarProjection.murrayVonNeumannEquiv_zero_left_iff hq).mp (h0 ▸ hqr).symm)
    have hr_eq : r = p := (hp.eq_zero_or_eq_of_projLe hr hrp).resolve_left hr0
    exact StarProjection.murrayVonNeumannSubequiv_iff.mpr
      ⟨q, hq, StarProjection.projLe_refl hq, (hr_eq ▸ hqr).symm⟩

private lemma murrayVonNeumannEquiv_of_minimal {M : VonNeumannAlgebra H}
    (hC : StarProjection.IsProjectionCentral M) {p q : M}
    (hp : StarProjection.IsMinimalProjection p) (hq : StarProjection.IsMinimalProjection q) :
    StarProjection.MurrayVonNeumannEquiv p q := by
  obtain ⟨r, hr, hrq, hpr⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp
    (murrayVonNeumannSubequiv_of_minimal hC hp hq.isStarProjection hq.ne_zero)
  have hr0 : r ≠ 0 := fun h0 ↦ hp.ne_zero
    ((StarProjection.murrayVonNeumannEquiv_zero_left_iff hp.isStarProjection).mp (h0 ▸ hpr).symm)
  rwa [(hq.eq_zero_or_eq_of_projLe hr hrq).resolve_left hr0] at hpr

private lemma exists_maximal_orthogonal_minimal_family [Nontrivial H] {M : VonNeumannAlgebra H}
    (hM : M.IsFactor) {p₀ : M} (hp₀ : StarProjection.IsMinimalProjection p₀) :
    ∃ S : Set M, (∀ q ∈ S, StarProjection.IsMinimalProjection q) ∧
      S.Pairwise (fun q₁ q₂ ↦ q₁ * q₂ = 0) ∧
      VonNeumannAlgebra.projSupFamily (fun q : S ↦ q.1) = 1 := by
  let ℱ : Set (Set M) :=
    {S : Set M | (∀ q ∈ S, StarProjection.IsMinimalProjection q) ∧
      S.Pairwise (fun q₁ q₂ ↦ q₁ * q₂ = 0)}
  have hchain : ∀ C ⊆ ℱ, IsChain (· ⊆ ·) C → ∃ ub ∈ ℱ, ∀ s ∈ C, s ⊆ ub := fun C hCF hC ↦
    ⟨⋃₀ C, ⟨fun q ⟨s, hs, hqs⟩ ↦ (hCF hs).1 q hqs,
      fun q₁ ⟨s₁, hs₁, hq₁⟩ q₂ ⟨s₂, hs₂, hq₂⟩ hne ↦ by
        rcases hC.total hs₁ hs₂ with h12 | h21
        · exact (hCF hs₂).2 (h12 hq₁) hq₂ hne
        · exact (hCF hs₁).2 hq₁ (h21 hq₂) hne⟩,
      fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
  obtain ⟨S, hSF, hSmax⟩ := zorn_subset ℱ hchain
  refine ⟨S, hSF.1, hSF.2, ?_⟩
  let P : M := VonNeumannAlgebra.projSupFamily (fun q : S ↦ q.1)
  have hP : IsStarProjection P := VonNeumannAlgebra.isStarProjection_projSupFamily _
  by_contra hP1
  obtain ⟨r, hr, hr1P, hp₀r⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp
    (murrayVonNeumannSubequiv_of_minimal (isProjectionCentral_of_isFactor hM) hp₀ hP.one_sub
      (sub_ne_zero.mpr (Ne.symm hP1)))
  have hr_min := isMinimalProjection_of_murrayVonNeumannEquiv hp₀ hr hp₀r
  have horth : ∀ q ∈ S, q * r = 0 := fun q hqS ↦ by
    have hqP := VonNeumannAlgebra.projLe_projSupFamily (fun i : S ↦ i.1)
      (fun i ↦ (hSF.1 i.1 i.2).isStarProjection) ⟨q, hqS⟩
    calc q * r = (q * P) * ((1 - P) * r) := by rw [hqP.mul_eq, hr1P.mul_eq_right hr hP.one_sub]
      _ = q * (P * (1 - P)) * r := by simp only [mul_assoc]
      _ = 0 := by rw [mul_sub, mul_one, hP.isIdempotentElem.eq, sub_self, mul_zero, zero_mul]
  have hr_not_mem : r ∉ S := fun hrS ↦ hr_min.ne_zero (by
    have h := horth r hrS; rwa [hr.isIdempotentElem.eq] at h)
  have hins : insert r S ∈ ℱ := ⟨fun q hq ↦ hq.elim (fun h ↦ h ▸ hr_min) (hSF.1 q),
    fun q₁ hq₁ q₂ hq₂ hne ↦ by
      rcases hq₁ with rfl | hq₁ <;> rcases hq₂ with rfl | hq₂
      · exact absurd rfl hne
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
          (hSF.1 q₂ hq₂).isStarProjection hr (horth q₂ hq₂)
      · exact horth q₁ hq₁
      · exact hSF.2 hq₁ hq₂ hne⟩
  exact hr_not_mem (hSmax hins (Set.subset_insert r S) (Set.mem_insert r S))

private lemma eq_zero_of_forall_proj_apply_eq_zero {M : VonNeumannAlgebra H} {ι : Type*}
    {q : ι → M} (hq : ∀ i, IsStarProjection (q i))
    (hsup : VonNeumannAlgebra.projSupFamily q = 1) {z : H}
    (hz : ∀ i, (q i : H →L[ℂ] H) z = 0) : z = 0 := by
  have hdef := VonNeumannAlgebra.projSupFamily_def q
  rw [hsup] at hdef
  let W : Submodule ℂ H := (⨆ i, (q i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
  have hW_top : W = ⊤ := eq_top_iff.mpr fun x _ ↦ Submodule.starProjection_eq_self_iff.mp
    (by rw [← hdef]; rfl)
  have hW_le : W ≤ (ℂ ∙ z)ᗮ := by
    apply Submodule.topologicalClosure_minimal
    · refine iSup_le fun i ↦ ?_
      rw [cornerSubspace_eq_range_topologicalClosure
        (VonNeumannAlgebra.isStarProjection_coe (hq i))]
      intro u hu v hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have hqi := VonNeumannAlgebra.isStarProjection_coe (hq i)
      have hadj := ContinuousLinearMap.adjoint_inner_right (q i : H →L[ℂ] H) (c • z) u
      change ⟪c • z, (star (q i : H →L[ℂ] H)) u⟫_ℂ = ⟪(q i : H →L[ℂ] H) (c • z), u⟫_ℂ at hadj
      rw [hqi.isSelfAdjoint.star_eq] at hadj
      calc ⟪c • z, u⟫_ℂ = ⟪c • z, (q i : H →L[ℂ] H) u⟫_ℂ := by
            rw [VonNeumannAlgebra.mem_cornerSubspace_iff.mp hu]
        _ = ⟪(q i : H →L[ℂ] H) (c • z), u⟫_ℂ := hadj
        _ = 0 := by rw [map_smul, hz i, smul_zero, inner_zero_left]
    · exact (ℂ ∙ z).isClosed_orthogonal
  exact inner_self_eq_zero.mp
    (hW_le (by rw [hW_top]; trivial) z (Submodule.mem_span_singleton_self z))

private noncomputable def lpDiagMap {A K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : K →L[ℂ] K) : lp (fun _ : A ↦ K) 2 →L[ℂ] lp (fun _ : A ↦ K) 2 := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hpt : ∀ (f : lp (fun _ : A ↦ K) 2) (α : A),
      ‖T (f α)‖ ^ (2 : ENNReal).toReal ≤
        ‖T‖ ^ (2 : ENNReal).toReal * ‖f α‖ ^ (2 : ENNReal).toReal := fun f α ↦
    calc ‖T (f α)‖ ^ (2 : ENNReal).toReal
        ≤ (‖T‖ * ‖f α‖) ^ (2 : ENNReal).toReal :=
          Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm (f α)) h2.le
      _ = ‖T‖ ^ (2 : ENNReal).toReal * ‖f α‖ ^ (2 : ENNReal).toReal :=
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  have hmem : ∀ f : lp (fun _ : A ↦ K) 2, Memℓp (fun α ↦ T (f α)) 2 := fun f ↦ by
    rw [memℓp_gen_iff h2]
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (hpt f)
      (((lp.memℓp f).summable h2).mul_left _)
  let F : lp (fun _ : A ↦ K) 2 →ₗ[ℂ] lp (fun _ : A ↦ K) 2 :=
    { toFun := fun f ↦ ⟨fun α ↦ T (f α), hmem f⟩
      map_add' := fun f g ↦ by ext α; exact map_add T (f α) (g α)
      map_smul' := fun c f ↦ by ext α; exact map_smul T c (f α) }
  refine F.mkContinuous ‖T‖ fun f ↦
    (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h2).mp ?_
  rw [lp.norm_rpow_eq_tsum h2 (F f), Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    lp.norm_rpow_eq_tsum h2 f, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (hpt f) ((lp.memℓp (F f)).summable h2)
    (((lp.memℓp f).summable h2).mul_left _)

/-- **Type-I factor classification**: every von Neumann factor $M \subseteq \mathcal{B}(H)$
containing a minimal projection is $*$-isomorphic to $\mathcal{B}(K)$ for a complete Hilbert
subspace $K \le H$ (`Positive_Graph-ZDRR.tex`, line 608). -/
theorem exists_starAlgEquiv_clm_of_isFactor_typeI [Nontrivial H] {M : VonNeumannAlgebra H}
    (hM : M.IsFactor) (hI : ∃ p₀ : M, StarProjection.IsMinimalProjection p₀) :
    ∃ (K : Submodule ℂ H) (_ : CompleteSpace K), Nonempty (M ≃⋆ₐ[ℂ] (K →L[ℂ] K)) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hI
  have hp₀_sp := hp₀.isStarProjection
  have hp₀_clm := VonNeumannAlgebra.isStarProjection_coe hp₀_sp
  have hC := isProjectionCentral_of_isFactor hM
  obtain ⟨S, hSmin, hSorth, hSsup⟩ := exists_maximal_orthogonal_minimal_family hM hp₀
  let v : S → M := fun i ↦
    (murrayVonNeumannEquiv_of_minimal hC hp₀ (hSmin i.1 i.2)).normalizedWitness
  have hv_init : ∀ i : S, star (v i) * v i = p₀ := fun i ↦
    (murrayVonNeumannEquiv_of_minimal hC hp₀ (hSmin i.1 i.2)).star_normalizedWitness_mul_self
      hp₀_sp (hSmin i.1 i.2).isStarProjection
  have hv_final : ∀ i : S, v i * star (v i) = i.1 := fun i ↦
    (murrayVonNeumannEquiv_of_minimal hC hp₀ (hSmin i.1 i.2)).normalizedWitness_mul_star_self
      hp₀_sp (hSmin i.1 i.2).isStarProjection
  have hv_left : ∀ i : S, i.1 * v i = v i := fun i ↦
    (murrayVonNeumannEquiv_of_minimal hC hp₀ (hSmin i.1 i.2)).left_mul_normalizedWitness
      (hSmin i.1 i.2).isStarProjection
  have hv_right : ∀ i : S, v i * p₀ = v i := fun i ↦
    (murrayVonNeumannEquiv_of_minimal hC hp₀ (hSmin i.1 i.2)).normalizedWitness_mul_right hp₀_sp
  have hsv_left : ∀ i : S, p₀ * star (v i) = star (v i) := fun i ↦ by
    have h := congrArg star (hv_right i); simpa [hp₀_sp.isSelfAdjoint.star_eq] using h
  have hv_orth : ∀ i j : S, i ≠ j → star (v i) * v j = 0 := fun i j hij ↦ by
    have h1 : star (v i) * i.1 = star (v i) := by
      have h := congrArg star (hv_left i)
      simpa [(hSmin i.1 i.2).isStarProjection.isSelfAdjoint.star_eq] using h
    calc star (v i) * v j = (star (v i) * i.1) * (j.1 * v j) := by rw [h1, hv_left j]
      _ = star (v i) * (i.1 * j.1) * v j := by simp only [mul_assoc]
      _ = 0 := by rw [hSorth i.2 j.2 (fun h ↦ hij (Subtype.ext h)), mul_zero, zero_mul]
  obtain ⟨A, w, _⟩ := exists_hilbertBasis ℂ (VonNeumannAlgebra.cornerSubspace p₀.1)
  have hA_ne : Nonempty A := by
    have _ := cornerSubspace_nontrivial hp₀_clm (fun h ↦ hp₀.ne_zero (Subtype.ext h))
    obtain ⟨u, hu⟩ := exists_ne (0 : VonNeumannAlgebra.cornerSubspace p₀.1)
    by_contra hA; rw [not_nonempty_iff] at hA
    exact hu (by rw [← w.repr.symm_apply_apply u,
      show w.repr u = 0 by ext α; exact hA.elim α, map_zero])
  obtain ⟨α₀⟩ := hA_ne
  let e : S × A → H := fun p ↦ (v p.1).1 (w p.2).1
  have he_inner : ∀ p q : S × A, ⟪e p, e q⟫_ℂ = if p = q then 1 else 0 := fun ⟨i, α⟩ ⟨j, β⟩ ↦ by
    have hstep : ⟪e (i, α), e (j, β)⟫_ℂ =
        ⟪(w α).1, ((star (v i) * v j : M) : H →L[ℂ] H) (w β).1⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right (v i).1 (w α).1 ((v j).1 (w β).1)).symm
    rw [hstep]
    by_cases hij : i = j
    · subst hij
      rw [hv_init i, VonNeumannAlgebra.mem_cornerSubspace_iff.mp (w β).2]
      change ⟪w α, w β⟫_ℂ = _
      by_cases hαβ : α = β
      · subst hαβ; simp [w.orthonormal.1 α]
      · simp [hαβ, w.orthonormal.2 hαβ]
    · rw [hv_orth i j hij]
      have hne : (i, α) ≠ (j, β) := fun h ↦ hij (congrArg Prod.fst h)
      simp [hne]
  let Ksub : A → Submodule ℂ H := fun α ↦
    (Submodule.span ℂ (Set.range (fun i : S ↦ e (i, α)))).topologicalClosure
  let K : Submodule ℂ H := Ksub α₀
  have hKsub_cl : ∀ α : A, IsClosed (Ksub α : Set H) := fun α ↦
    Submodule.isClosed_topologicalClosure _
  have _ : ∀ α : A, CompleteSpace (Ksub α) := fun α ↦ (hKsub_cl α).completeSpace_coe
  have _ : CompleteSpace K := (hKsub_cl α₀).completeSpace_coe
  let eSub : ∀ α : A, S → Ksub α := fun α i ↦
    ⟨e (i, α), Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have heSub_ortho : ∀ α : A, Orthonormal ℂ (eSub α) := fun α ↦ by
    rw [orthonormal_iff_ite]; intro i j; change ⟪e (i, α), e (j, α)⟫_ℂ = _; simp [he_inner]
  have heSub_orth_bot : ∀ α : A, (Submodule.span ℂ (Set.range (eSub α)))ᗮ = ⊥ := fun α ↦ by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hle : Ksub α ≤ (ℂ ∙ x.1)ᗮ := by
      apply Submodule.topologicalClosure_minimal
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩ u hu
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have h0 : ⟪e (i, α), x.1⟫_ℂ = 0 := hx (eSub α i) (Submodule.subset_span ⟨i, rfl⟩)
        rw [inner_smul_left, ← inner_conj_symm, h0, map_zero, mul_zero]
      · exact (ℂ ∙ x.1).isClosed_orthogonal
    exact Subtype.ext (inner_self_eq_zero.mp (hle x.2 x.1 (Submodule.mem_span_singleton_self x.1)))
  let bSub : ∀ α : A, HilbertBasis S ℂ (Ksub α) := fun α ↦
    HilbertBasis.mkOfOrthogonalEqBot (heSub_ortho α) (heSub_orth_bot α)
  let bK : HilbertBasis S ℂ K := bSub α₀
  let V : A → (K →ₗᵢ[ℂ] H) := fun α ↦
    (Ksub α).subtypeₗᵢ.comp ((bK.repr.trans (bSub α).repr.symm).toLinearIsometry)
  have hV_bK : ∀ (α : A) (i : S), V α (bK i) = e (i, α) := fun α i ↦ by
    change ((bSub α).repr.symm (bK.repr (bK i)) : H) = e (i, α)
    rw [HilbertBasis.repr_self, HilbertBasis.repr_symm_single]
    change ((bSub α) i : H) = e (i, α); rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hV_α₀ : ∀ y : K, V α₀ y = y.1 := fun y ↦ by
    change ((bK.repr.symm (bK.repr y)) : H) = y.1; rw [LinearIsometryEquiv.symm_apply_apply]
  have hV_ortho : OrthogonalFamily ℂ (fun _ : A ↦ K) V := fun α β hαβ y z ↦ by
    have hle : Ksub α ≤ (Ksub β)ᗮ := by
      apply Submodule.topologicalClosure_minimal
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩ u hu
        have hle2 : Ksub β ≤ (ℂ ∙ e (i, α))ᗮ := by
          apply Submodule.topologicalClosure_minimal
          · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩ w hw
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
            have hne : (i, α) ≠ (j, β) := fun h ↦ hαβ (congrArg Prod.snd h)
            rw [inner_smul_left, he_inner]; simp [hne]
          · exact (ℂ ∙ e (i, α)).isClosed_orthogonal
        rw [← inner_conj_symm, hle2 hu (e (i, α)) (Submodule.mem_span_singleton_self _), map_zero]
      · exact (Ksub β).isClosed_orthogonal
    have h0 : ⟪V β z, V α y⟫_ℂ = 0 := hle ((bK.repr.trans (bSub α).repr.symm) y).2 (V β z)
      ((bK.repr.trans (bSub β).repr.symm) z).2
    rw [← inner_conj_symm, h0, map_zero]
  have hV_top : (⨆ α : A, LinearMap.range (V α).toLinearMap).topologicalClosure = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    rw [Submodule.eq_bot_iff]; intro z hz
    apply eq_zero_of_forall_proj_apply_eq_zero (fun i : S ↦ (hSmin i.1 i.2).isStarProjection) hSsup
    intro i
    have hvi_z : (star (v i)).1 z ∈ VonNeumannAlgebra.cornerSubspace p₀.1 := by
      rw [VonNeumannAlgebra.mem_cornerSubspace_iff]
      change (p₀ * star (v i)).1 z = (star (v i)).1 z; rw [hsv_left i]
    have hzero_sv : (⟨(star (v i)).1 z, hvi_z⟩ : VonNeumannAlgebra.cornerSubspace p₀.1) = 0 := by
      apply w.repr.injective; ext α
      rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      change ⟪(w α).1, (ContinuousLinearMap.adjoint (v i).1) z⟫_ℂ = 0
      rw [ContinuousLinearMap.adjoint_inner_right (v i).1 (w α).1 z]
      exact hz (e (i, α)) (Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem α ⟨bK i, hV_bK α i⟩))
    have hsv0 : (star (v i)).1 z = 0 := congrArg Subtype.val hzero_sv
    calc i.1.1 z = (v i * star (v i)).1 z := by rw [hv_final i]
      _ = (v i).1 ((star (v i)).1 z) := rfl
      _ = 0 := by rw [hsv0, map_zero]
  have hHilbSum : IsHilbertSum ℂ (fun _ : A ↦ K) V := IsHilbertSum.mk hV_ortho hV_top.ge
  have hξ₀_mem : (w α₀).1 ∈ VonNeumannAlgebra.cornerSubspace p₀.1 := (w α₀).2
  have hξ₀_norm : ‖(w α₀).1‖ = 1 := w.orthonormal.1 α₀
  have hM_inv : ∀ (x : M) (y : H), y ∈ K → x.1 y ∈ K := fun x ↦ by
    have hsub : K ≤ K.comap x.1.toLinearMap := by
      apply Submodule.topologicalClosure_minimal
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
        let y : H := x.1 (e (j, α₀))
        let z : H := y - K.starProjection y
        have hi_K : ∀ i : S, ∀ u ∈ K, i.1.1 u ∈ K := fun i u hu ↦ by
          have hsub_i : K ≤ K.comap i.1.1.toLinearMap := by
            apply Submodule.topologicalClosure_minimal
            · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
              change (i.1 * v k).1 (w α₀).1 ∈ K
              by_cases hik : i = k
              · subst hik; rw [hv_left i]
                exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
              · have h0 : i.1 * v k = 0 := by
                  rw [← hv_left k, ← mul_assoc, hSorth i.2 k.2 (fun h ↦ hik (Subtype.ext h)),
                    zero_mul]
                rw [h0]; exact K.zero_mem
            · exact (hKsub_cl α₀).preimage i.1.1.continuous
          exact hsub_i hu
        have hz0 : z = 0 := by
          apply eq_zero_of_forall_proj_apply_eq_zero (fun i : S ↦ (hSmin i.1 i.2).isStarProjection)
            hSsup
          intro i
          have hi_y : i.1.1 y ∈ K := by
            have h1 : i.1 * x * v j = v i * (p₀ * (star (v i) * x * v j) * p₀) := by
              calc i.1 * x * v j = (v i * star (v i)) * x * (v j * p₀) := by
                    rw [hv_final i, hv_right j]
                _ = v i * (p₀ * star (v i)) * x * v j * p₀ := by
                    rw [hsv_left i]; simp only [mul_assoc]
                _ = v i * (p₀ * (star (v i) * x * v j) * p₀) := by simp only [mul_assoc]
            have hiy : i.1.1 y = ⟪(w α₀).1, (star (v i) * x * v j).1 (w α₀).1⟫_ℂ • e (i, α₀) := by
              change (i.1 * x * v j).1 (w α₀).1 = _
              rw [h1, minimal_corner_eq_inner_smul hp₀ hξ₀_mem hξ₀_norm, mul_smul_comm, hv_right i]
              rfl
            rw [hiy]
            exact K.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))
          have hm1 : i.1.1 z ∈ K := by
            dsimp only [z]; rw [map_sub]
            exact K.sub_mem hi_y (hi_K i _ (Submodule.starProjection_apply_mem K y))
          have hm2 : i.1.1 z ∈ Kᗮ := fun u hu ↦ by
            have hadj := ContinuousLinearMap.adjoint_inner_right i.1.1 u z
            change ⟪u, (star i.1.1) z⟫_ℂ = ⟪i.1.1 u, z⟫_ℂ at hadj
            rw [(VonNeumannAlgebra.isStarProjection_coe
              (hSmin i.1 i.2).isStarProjection).isSelfAdjoint.star_eq] at hadj
            rw [hadj]
            exact Submodule.sub_starProjection_mem_orthogonal y (i.1.1 u) (hi_K i u hu)
          exact inner_self_eq_zero.mp (hm2 (i.1.1 z) hm1)
        change y ∈ K; rw [sub_eq_zero.mp hz0]; exact Submodule.starProjection_apply_mem K y
      · exact (hKsub_cl α₀).preimage x.1.continuous
    exact fun y hy ↦ hsub hy
  let restrictOp : M → (K →L[ℂ] K) := fun x ↦
    (LinearMap.restrict x.1.toLinearMap (fun y hy ↦ hM_inv x y hy)).mkContinuous ‖x.1‖ fun y ↦
      x.1.le_opNorm y.1
  let Φ : M →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := restrictOp
      map_one' := by ext y; rfl
      map_mul' := fun _ _ ↦ by ext z; rfl
      map_zero' := by ext y; rfl
      map_add' := fun _ _ ↦ by ext z; rfl
      commutes' := fun c ↦ by ext y; simp [Algebra.algebraMap_eq_smul_one, restrictOp]
      map_star' := fun x ↦ ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ by
        change ⟪z.1, (star x).1 y.1⟫_ℂ = ⟪z, (ContinuousLinearMap.adjoint (restrictOp x)) y⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_right]
        exact ContinuousLinearMap.adjoint_inner_right x.1 z.1 y.1 }
  have hΦ_inj : Function.Injective Φ := fun x₁ x₂ hΦeq ↦ by
    let d : M := x₁ - x₂
    have hdiff0 : Φ d = 0 := by dsimp only [d]; rw [map_sub, hΦeq, sub_self]
    suffices d = 0 from sub_eq_zero.mp this
    have hd_corner : ∀ i j : S, i.1 * d * j.1 = 0 := fun i j ↦ by
      have hdK : d.1 (e (j, α₀)) = 0 := by
        have h := congrArg (fun T : K →L[ℂ] K ↦ (T (bK j) : H)) hdiff0
        change d.1 ((bK j : K) : H) = 0 at h
        rwa [show ((bK j : K) : H) = e (j, α₀) by rw [← hV_α₀, hV_bK]] at h
      have hinner : ⟪(w α₀).1, (star (v i) * d * v j).1 (w α₀).1⟫_ℂ = 0 := by
        change ⟪(w α₀).1, (ContinuousLinearMap.adjoint (v i).1) (d.1 (e (j, α₀)))⟫_ℂ = 0
        rw [ContinuousLinearMap.adjoint_inner_right, hdK, inner_zero_right]
      have hcor := minimal_corner_eq_inner_smul hp₀ hξ₀_mem hξ₀_norm (star (v i) * d * v j)
      rw [hinner, zero_smul] at hcor
      have hprod : i.1 * d * j.1 = v i * (p₀ * (star (v i) * d * v j) * p₀) * star (v j) := by
        calc i.1 * d * j.1 = (v i * star (v i)) * d * (v j * star (v j)) := by
              rw [hv_final i, hv_final j]
          _ = (v i * (p₀ * star (v i))) * d * ((v j * p₀) * star (v j)) := by
              rw [hsv_left i, hv_right j]
          _ = v i * (p₀ * (star (v i) * d * v j) * p₀) * star (v j) := by simp only [mul_assoc]
      rw [hprod, hcor, mul_zero, zero_mul]
    apply Subtype.ext; ext u
    have hker : ∀ (j : S) (y : H), d.1 (j.1.1 y) = 0 := fun j y ↦
      eq_zero_of_forall_proj_apply_eq_zero (fun i : S ↦ (hSmin i.1 i.2).isStarProjection) hSsup
        fun i ↦ by change (i.1 * d * j.1).1 y = 0; rw [hd_corner i j]; rfl
    let W : Submodule ℂ H :=
      (⨆ j : S, (j.1.1 : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
    have hle : W ≤ LinearMap.ker d.1.toLinearMap := by
      apply Submodule.topologicalClosure_minimal
      · refine iSup_le fun j ↦ ?_
        apply Submodule.topologicalClosure_minimal
        · rintro _ ⟨y, rfl⟩; exact hker j y
        · exact d.1.isClosed_ker
      · exact d.1.isClosed_ker
    have htop : W = ⊤ := by
      have hdef := VonNeumannAlgebra.projSupFamily_def (fun j : S ↦ j.1)
      rw [hSsup] at hdef
      exact eq_top_iff.mpr fun y _ ↦ Submodule.starProjection_eq_self_iff.mp
        (by rw [← hdef]; rfl)
    simpa using hle (by rw [htop]; trivial)
  have hΦ_surj : Function.Surjective Φ := fun T ↦ by
    let U : H ≃ₗᵢ[ℂ] lp (fun _ : A ↦ K) 2 := hHilbSum.linearIsometryEquiv
    let xCLM : H →L[ℂ] H :=
      U.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((lpDiagMap T).comp U.toLinearIsometry.toContinuousLinearMap)
    have hxV : ∀ (α : A) (y : K), xCLM (V α y) = V α (T y) := fun α y ↦ by
      have hU : U (V α y) = lp.single (E := fun _ : A ↦ K) 2 α y :=
        U.symm.injective (by rw [LinearIsometryEquiv.symm_apply_apply,
          hHilbSum.linearIsometryEquiv_symm_apply_single])
      have hdiag : lpDiagMap T (lp.single (E := fun _ : A ↦ K) 2 α y) =
          lp.single (E := fun _ : A ↦ K) 2 α (T y) := by
        apply lp.ext; funext β
        change T ((lp.single (E := fun _ : A ↦ K) 2 α y) β) =
          (lp.single (E := fun _ : A ↦ K) 2 α (T y)) β
        by_cases hβα : β = α
        · subst hβα; simp [lp.single_apply]
        · simp [lp.single_apply, hβα]
      change U.symm (lpDiagMap T (U (V α y))) = V α (T y)
      rw [hU, hdiag, hHilbSum.linearIsometryEquiv_symm_apply_single]
    have hx_mem : xCLM ∈ M := by
      rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
      intro b hb
      have hcomm_gen : ∀ (α : A) (j : S), b (xCLM (V α (bK j))) = xCLM (b (V α (bK j))) := by
        intro α j
        have hinner_eq : ∀ (γ : A) (k : S),
            ⟪V γ (bK k), b (xCLM (V α (bK j)))⟫_ℂ = ⟪V γ (bK k), xCLM (b (V α (bK j)))⟫_ℂ := by
          intro γ k
          have hbw_mem : b (w α).1 ∈ VonNeumannAlgebra.cornerSubspace p₀.1 := by
            rw [VonNeumannAlgebra.mem_cornerSubspace_iff]
            have hbp := (VonNeumannAlgebra.mem_commutant_iff.mp hb) p₀.1 p₀.2
            calc p₀.1 (b (w α).1) = (p₀.1 * b) (w α).1 := rfl
              _ = (b * p₀.1) (w α).1 := by rw [hbp]
              _ = b (w α).1 := by
                change b (p₀.1 (w α).1) = _
                rw [VonNeumannAlgebra.mem_cornerSubspace_iff.mp (w α).2]
          let bw : VonNeumannAlgebra.cornerSubspace p₀.1 := ⟨b (w α).1, hbw_mem⟩
          have hbvj : b (V α (bK j)) = (v j).1 (b (w α).1) := by
            rw [hV_bK α j]
            exact (ContinuousLinearMap.ext_iff.mp
              ((VonNeumannAlgebra.mem_commutant_iff.mp hb) (v j).1 (v j).2) (w α).1).symm
          let Lrhs : H →L[ℂ] ℂ := (innerSL ℂ (V γ (bK k))).comp (xCLM.comp (v j).1)
          have hsum_rhs := ((w.hasSum_repr bw).map
            (VonNeumannAlgebra.cornerSubspace p₀.1).subtypeL
            (VonNeumannAlgebra.cornerSubspace p₀.1).subtypeL.continuous).map Lrhs Lrhs.continuous
          have hrhs : ⟪V γ (bK k), xCLM (b (V α (bK j)))⟫_ℂ =
              w.repr bw γ * ⟪bK k, T (bK j)⟫_ℂ := by
            have h1 : HasSum (fun β : A ↦ if β = γ then w.repr bw γ * ⟪bK k, T (bK j)⟫_ℂ else 0)
                (Lrhs (b (w α).1)) := by
              convert hsum_rhs using 1
              · ext β
                dsimp only [Function.comp_apply]
                rw [map_smul, map_smul]
                change _ = w.repr bw β • ⟪V γ (bK k), xCLM ((v j).1 (w β).1)⟫_ℂ
                rw [show (v j).1 (w β).1 = V β (bK j) from (hV_bK β j).symm, hxV β (bK j),
                  smul_eq_mul]
                split_ifs with hβγ
                · subst hβγ; rw [(V β).inner_map_map]
                · rw [hV_ortho (Ne.symm hβγ), mul_zero]
              · rfl
            simpa [Lrhs, hbvj] using
              h1.unique (hasSum_ite_eq γ (w.repr bw γ * ⟪bK k, T (bK j)⟫_ℂ))
          let Llhs : K →L[ℂ] ℂ :=
            (innerSL ℂ (V γ (bK k))).comp (b.comp (V α).toContinuousLinearMap)
          have hsum_lhs := (bK.hasSum_repr (T (bK j))).map Llhs Llhs.continuous
          have hlhs : ⟪V γ (bK k), b (xCLM (V α (bK j)))⟫_ℂ =
              bK.repr (T (bK j)) k * w.repr bw γ := by
            have h1 : HasSum (fun i : S ↦ if i = k then bK.repr (T (bK j)) k * w.repr bw γ else 0)
                (Llhs (T (bK j))) := by
              convert hsum_lhs using 1; ext i
              dsimp only [Function.comp_apply]
              rw [map_smul]
              change _ = bK.repr (T (bK j)) i • ⟪V γ (bK k), b (V α (bK i))⟫_ℂ
              rw [hV_bK γ k, hV_bK α i, smul_eq_mul]
              have hbvi : b ((v i).1 (w α).1) = (v i).1 (b (w α).1) :=
                (ContinuousLinearMap.ext_iff.mp
                  ((VonNeumannAlgebra.mem_commutant_iff.mp hb) (v i).1 (v i).2) (w α).1).symm
              dsimp only [e]; rw [hbvi]
              rw [(ContinuousLinearMap.adjoint_inner_right (v k).1 (w γ).1 _).symm]
              split_ifs with hik
              · subst hik
                change _ = bK.repr (T (bK j)) i *
                  ⟪(w γ).1, ((star (v i) * v i : M) : H →L[ℂ] H) (b (w α).1)⟫_ℂ
                rw [hv_init i, VonNeumannAlgebra.mem_cornerSubspace_iff.mp hbw_mem,
                  HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]; rfl
              · change _ = bK.repr (T (bK j)) i *
                  ⟪(w γ).1, ((star (v k) * v i : M) : H →L[ℂ] H) (b (w α).1)⟫_ℂ
                rw [hv_orth k i (Ne.symm hik)]; simp
            simpa [Llhs, hxV α (bK j)] using
              h1.unique (hasSum_ite_eq k (bK.repr (T (bK j)) k * w.repr bw γ))
          rw [hlhs, hrhs, HilbertBasis.repr_apply_apply, mul_comm]
        let diff : H := b (xCLM (V α (bK j))) - xCLM (b (V α (bK j)))
        suffices diff = 0 from sub_eq_zero.mp this
        have hle : (⨆ γ : A, LinearMap.range (V γ).toLinearMap).topologicalClosure ≤
            (ℂ ∙ diff)ᗮ := by
          apply Submodule.topologicalClosure_minimal
          · refine iSup_le fun γ ↦ ?_
            rintro _ ⟨y, rfl⟩
            have hsub : (Submodule.span ℂ (Set.range bK)).topologicalClosure ≤
                ((ℂ ∙ diff)ᗮ).comap (V γ).toContinuousLinearMap.toLinearMap := by
              apply Submodule.topologicalClosure_minimal
              · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩ u hu
                obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
                have h0 : ⟪V γ (bK k), diff⟫_ℂ = 0 := by
                  dsimp only [diff]; rw [inner_sub_right, hinner_eq γ k, sub_self]
                change ⟪c • diff, V γ (bK k)⟫_ℂ = 0
                rw [inner_smul_left, ← inner_conj_symm, h0, map_zero, mul_zero]
              · exact (ℂ ∙ diff).isClosed_orthogonal.preimage
                  (V γ).toContinuousLinearMap.continuous
            exact hsub (by rw [bK.dense_span]; trivial)
          · exact (ℂ ∙ diff).isClosed_orthogonal
        exact inner_self_eq_zero.mp
          (hle (by rw [hV_top]; trivial) diff (Submodule.mem_span_singleton_self diff))
      have hker : (⨆ α : A, LinearMap.range (V α).toLinearMap).topologicalClosure ≤
          LinearMap.ker (b * xCLM - xCLM * b).toLinearMap := by
        apply Submodule.topologicalClosure_minimal
        · refine iSup_le fun α ↦ ?_
          rintro _ ⟨y, rfl⟩
          have hsub : (Submodule.span ℂ (Set.range bK)).topologicalClosure ≤
              (LinearMap.ker (b * xCLM - xCLM * b).toLinearMap).comap
                (V α).toContinuousLinearMap.toLinearMap := by
            apply Submodule.topologicalClosure_minimal
            · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
              exact sub_eq_zero.mpr (hcomm_gen α j)
            · exact (b * xCLM - xCLM * b).isClosed_ker.preimage
                (V α).toContinuousLinearMap.continuous
          exact hsub (by rw [bK.dense_span]; trivial)
        · exact (b * xCLM - xCLM * b).isClosed_ker
      ext y; exact sub_eq_zero.mp (hker (by rw [hV_top]; trivial))
    refine ⟨⟨xCLM, hx_mem⟩, ContinuousLinearMap.ext fun y ↦ Subtype.ext ?_⟩
    change xCLM y.1 = (T y).1
    rw [← hV_α₀ y, hxV α₀ y, hV_α₀ (T y)]
  exact ⟨K, inferInstance, ⟨StarAlgEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩⟩

private noncomputable def clmStarAlgEquivComplexOfFinrankOne {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (h1 : Module.finrank ℂ K = 1) : (K →L[ℂ] K) ≃⋆ₐ[ℂ] ℂ := by
  have _ : Nontrivial K := Module.nontrivial_of_finrank_eq_succ h1
  let w : K := (exists_ne (0 : K)).choose
  have hw0 : w ≠ 0 := (exists_ne (0 : K)).choose_spec
  let u : K := (‖w‖⁻¹ : ℂ) • w
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hspan : ℂ ∙ u = ⊤ := by
    have _ : FiniteDimensional ℂ K := Module.finite_of_finrank_pos (by omega)
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu0, h1])
  have happly : ∀ (T : K →L[ℂ] K) (x : K), T x = ⟪u, T u⟫_ℂ • x := fun T x ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show T u ∈ ℂ ∙ u by rw [hspan]; trivial)
    have hc_eq : c = ⟪u, T u⟫_ℂ := by
      rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]; simp
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (show x ∈ ℂ ∙ u by rw [hspan]; trivial)
    calc T (t • u) = t • T u := map_smul T t u
      _ = t • (c • u) := by rw [← hc]
      _ = ⟪u, T u⟫_ℂ • (t • u) := by rw [hc_eq, smul_comm]
  exact
    { toFun := fun T ↦ ⟪u, T u⟫_ℂ
      invFun := fun c ↦ c • (1 : K →L[ℂ] K)
      left_inv := fun T ↦ ContinuousLinearMap.ext fun x ↦ by simpa using (happly T x).symm
      right_inv := fun c ↦ by simp [inner_self_eq_norm_sq_to_K, hu_norm]
      map_mul' := fun T S ↦ by
        change ⟪u, T (S u)⟫_ℂ = ⟪u, T u⟫_ℂ * ⟪u, S u⟫_ℂ
        conv_lhs =>
          rw [happly S u, map_smul, happly T u, inner_smul_right, inner_smul_right,
            inner_self_eq_norm_sq_to_K, hu_norm]
        simp [mul_comm]
      map_add' := fun T S ↦ by simp
      map_smul' := fun c T ↦ by simp
      map_star' := fun T ↦ by
        change ⟪u, (ContinuousLinearMap.adjoint T) u⟫_ℂ = star ⟪u, T u⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]; rfl }

private lemma three_le_rank_of_typeI_not_complex_not_matTwo {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} [Nontrivial H] (e : M ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (hC : IsEmpty (M ≃⋆ₐ[ℂ] ℂ))
    (hM2 : IsEmpty (M ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    (3 : Cardinal) ≤ Module.rank ℂ K := by
  by_contra! hlt
  have _ : FiniteDimensional ℂ K :=
    Module.rank_lt_aleph0_iff.mp (hlt.trans (Cardinal.ofNat_lt_aleph0 (n := 3)))
  have hfin_lt : Module.finrank ℂ K < 3 := by
    rw [← Module.finrank_eq_rank ℂ K] at hlt; exact Nat.cast_lt.mp hlt
  have hK_nt : Nontrivial K := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hM01 : (1 : M) = 0 := e.injective (Subsingleton.elim _ _)
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (congrArg (fun a : M ↦ (a : H →L[ℂ] H) x) hM01)
  have hpos : 0 < Module.finrank ℂ K := Module.finrank_pos
  rcases (by omega : Module.finrank ℂ K = 1 ∨ Module.finrank ℂ K = 2) with h1 | h2
  · exact hC.elim (e.trans (clmStarAlgEquivComplexOfFinrankOne h1))
  · exact hM2.elim (e.trans (clmStarAlgEquivCStarMatrixOfFinrankEq h2))

/-- **Corollary 2.1 (non-Type-I / no minimal projection case)** (,
`Positive_Graph-ZDRR.tex`, lines 603--605): If $M$ is a von Neumann algebra with no minimal
projection, then $\Gamma_+(M)$ is connected with $\mathrm{ediam}\,\Gamma_+(M) \le 3$ and
$\mathrm{diam}\,\Gamma_+(M) \le 3$. -/
theorem connected_and_diam_le_three_of_no_minimal_projection [Nontrivial H]
    {M : VonNeumannAlgebra H} (hNotI : ¬ ∃ p : M, StarProjection.IsMinimalProjection p) :
    (posZeroDivisorGraph M).Connected ∧
      (posZeroDivisorGraph M).ediam ≤ 3 ∧
      (posZeroDivisorGraph M).diam ≤ 3 := by
  have hdiff : StarProjection.IsDiffuse M :=
    StarProjection.isDiffuse_iff.mpr fun p hp ↦ hNotI ⟨p, hp⟩
  exact ⟨connected_posZeroDivisorGraph_of_isDiffuse hdiff,
    ediam_posZeroDivisorGraph_le_three_of_isDiffuse hdiff,
    diam_posZeroDivisorGraph_le_three_of_isDiffuse hdiff⟩

/-- **Corollary 2.1 (general von Neumann factor bound)** (,
`Positive_Graph-ZDRR.tex`, lines 597--605): Let $M$ be a von Neumann factor on a nontrivial
complex Hilbert space $H$. If $M \not\simeq \mathbb{C}$ and $M \not\simeq M_2(\mathbb{C})$, then
$\Gamma_+(M)$ is connected with $\mathrm{ediam}\,\Gamma_+(M) \le 4$ and
$\mathrm{diam}\,\Gamma_+(M) \le 4$. -/
theorem connected_and_diam_le_four_of_isFactor [Nontrivial H] {M : VonNeumannAlgebra H}
    (hM : M.IsFactor) (hC : IsEmpty (M ≃⋆ₐ[ℂ] ℂ))
    (hM2 : IsEmpty (M ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    (posZeroDivisorGraph M).Connected ∧
      (posZeroDivisorGraph M).ediam ≤ 4 ∧
      (posZeroDivisorGraph M).diam ≤ 4 := by
  by_cases hI : ∃ p₀ : M, StarProjection.IsMinimalProjection p₀
  · obtain ⟨K, _, ⟨e⟩⟩ := exists_starAlgEquiv_clm_of_isFactor_typeI hM hI
    have h3 := three_le_rank_of_typeI_not_complex_not_matTwo e hC hM2
    refine ⟨(connected_posZeroDivisorGraph_iff_of_starAlgEquiv e).mpr
        (connected_posZeroDivisorGraph_clm_of_three_le_rank h3), ?_, ?_⟩
    · rw [ediam_posZeroDivisorGraph_eq_of_starAlgEquiv e,
        ediam_posZeroDivisorGraph_clm_of_three_le_rank h3]
    · rw [diam_posZeroDivisorGraph_eq_of_starAlgEquiv e,
        diam_posZeroDivisorGraph_clm_of_three_le_rank h3]
  · obtain ⟨hconn, hediam, hdiam⟩ := connected_and_diam_le_three_of_no_minimal_projection hI
    exact ⟨hconn, hediam.trans (by decide), hdiam.trans (by decide)⟩

/-- **Corollary 2.1 (full combined statement)** (,
`Positive_Graph-ZDRR.tex`, lines 597--605): For any von Neumann factor $M \not\simeq \mathbb{C},
M_2(\mathbb{C})$, $\Gamma_+(M)$ is connected with $\mathrm{ediam}\,\Gamma_+(M) \le 4$ and
$\mathrm{diam}\,\Gamma_+(M) \le 4$; moreover, $\mathrm{ediam}\,\Gamma_+(M) = 4$ and
$\mathrm{diam}\,\Gamma_+(M) = 4$ when $M$ is of type I (possesses a minimal projection), and
$\mathrm{ediam}\,\Gamma_+(M) \le 3$ and $\mathrm{diam}\,\Gamma_+(M) \le 3$ when $M$ is not of
type I (has no minimal projection). -/
theorem posZeroDivisorGraph_factor [Nontrivial H] {M : VonNeumannAlgebra H}
    (hM : M.IsFactor) (hC : IsEmpty (M ≃⋆ₐ[ℂ] ℂ))
    (hM2 : IsEmpty (M ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    (posZeroDivisorGraph M).Connected ∧
      (posZeroDivisorGraph M).ediam ≤ 4 ∧
      (posZeroDivisorGraph M).diam ≤ 4 ∧
      ((∃ p : M, StarProjection.IsMinimalProjection p) →
        (posZeroDivisorGraph M).ediam = 4 ∧ (posZeroDivisorGraph M).diam = 4) ∧
      ((¬ ∃ p : M, StarProjection.IsMinimalProjection p) →
        (posZeroDivisorGraph M).ediam ≤ 3 ∧ (posZeroDivisorGraph M).diam ≤ 3) := by
  obtain ⟨hconn, hediam4, hdiam4⟩ := connected_and_diam_le_four_of_isFactor hM hC hM2
  refine ⟨hconn, hediam4, hdiam4, fun hI ↦ ?_, fun hNotI ↦ ?_⟩
  · obtain ⟨K, _, ⟨e⟩⟩ := exists_starAlgEquiv_clm_of_isFactor_typeI hM hI
    have h3 := three_le_rank_of_typeI_not_complex_not_matTwo e hC hM2
    exact ⟨by rw [ediam_posZeroDivisorGraph_eq_of_starAlgEquiv e,
        ediam_posZeroDivisorGraph_clm_of_three_le_rank h3],
      by rw [diam_posZeroDivisorGraph_eq_of_starAlgEquiv e,
        diam_posZeroDivisorGraph_clm_of_three_le_rank h3]⟩
  · exact (connected_and_diam_le_three_of_no_minimal_projection hNotI).2

/-- Non-vacuity witness for Corollary 2.1: the type $\mathrm{I}_3$ factor
$\mathcal{B}(\mathbb{C}^3) = \top \le \mathcal{B}(\mathbb{C}^3)$ satisfies all hypotheses of
`posZeroDivisorGraph_factor`. -/
theorem factor_hypotheses_nonvacuous_fin_three :
    let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 3)) := ⊤
    M.IsFactor ∧ IsEmpty (M ≃⋆ₐ[ℂ] ℂ) ∧ IsEmpty (M ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  intro M
  let eTop : M ≃⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :=
    { toFun := Subtype.val, invFun := fun T ↦ ⟨T, by simp [M]⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  have hfinM : Module.finrank ℂ M = 9 := by
    have h1 := eTop.toAlgEquiv.toLinearEquiv.finrank_eq
    have hclm := (clmStarAlgEquivCStarMatrixOfFinrankEq
      (show Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 3 by simp))
        |>.toAlgEquiv.toLinearEquiv.finrank_eq
    have hmat : Module.finrank ℂ (CStarMatrix (Fin 3) (Fin 3) ℂ) = 9 := by
      rw [← (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin 3) (A := ℂ)).toAlgEquiv
        |>.toLinearEquiv.finrank_eq, Module.finrank_matrix]
      norm_num
    rw [h1, hclm, hmat]
  refine ⟨VonNeumannAlgebra.isFactor_top, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · have h := e.toAlgEquiv.toLinearEquiv.finrank_eq; rw [hfinM, Module.finrank_self] at h; omega
  · have h := e.toAlgEquiv.toLinearEquiv.finrank_eq
    have hmat2 : Module.finrank ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) = 4 := by
      rw [← (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin 2) (A := ℂ)).toAlgEquiv
        |>.toLinearEquiv.finrank_eq, Module.finrank_matrix]
      norm_num
    rw [hfinM, hmat2] at h; omega

end TypeIFactors

end Papers.arxiv_2610_15160
