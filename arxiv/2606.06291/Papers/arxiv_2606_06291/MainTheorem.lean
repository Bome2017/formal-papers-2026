module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, "Mixed Minkowski-Covering
   Inequalities for Convex Bodies and Lattices", arXiv:2606.06291,
   https://arxiv.org/abs/2606.06291. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06291.Preliminaries
public import Papers.arxiv_2606_06291.RogersShephardSection

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Main Mixed Minkowski–Covering Inequalities

Formalization of Section 2 and Section 3 of `arXiv:2606.06291` ("Mixed Minkowski-Covering
Inequalities for Convex Bodies and Lattices" by Aled Williams):

- **Theorem 1 (`mixed_minkowski_covering_quotient`, `\label{thm:main}`)**: for an origin-symmetric
  convex body `K` with nonempty interior, a full-rank discrete lattice `L` in an `n`-dimensional
  real inner product space `E`, and `0 ≤ r ≤ n` with linearly independent lattice vectors
  $v_0, \ldots, v_{r-1} \in L$ satisfying $v_j \in \lambda_j(K, L)\,K$ and spanning
  $L_r = \mathrm{lin}(v_0, \ldots, v_{r-1})$,
  $$\left(\prod_{j=0}^{r-1} \lambda_j(K, L)\right) \rho_{L_r}^{\,n-r}
    \ge \frac{2^r (n-r)!}{n!} \frac{\det(L)}{\mathrm{vol}_n(K)},$$
  where $\rho_{L_r} = \mu(\pi_{L_r^\perp}(K), \pi_{L_r^\perp}(L))$ is the quotient covering radius.
- **Corollary 2 (`mixed_minkowski_covering_radius`, `\label{cor:covering-radius}`)**: since
  $\rho_{L_r} \le \mu(K, L)$,
  $$\left(\prod_{j=0}^{r-1} \lambda_j(K, L)\right) \mu(K, L)^{\,n-r}
    \ge \frac{2^r (n-r)!}{n!} \frac{\det(L)}{\mathrm{vol}_n(K)}.$$
- **Corollary 3 (`mixed_minkowski_covering_minima`, `\label{cor:covering-minima}`)**: for
  $0 \le r < n$, since $\rho_{L_r} \le \mu_{n-r}(K, L)$ where $\mu_d(K, L)$ is the $d$-th
  Kannan–Lovász covering minimum,
  $$\left(\prod_{j=0}^{r-1} \lambda_j(K, L)\right) \mu_{n-r}(K, L)^{\,n-r}
    \ge \frac{2^r (n-r)!}{n!} \frac{\det(L)}{\mathrm{vol}_n(K)}.$$

## Main declarations

- `Papers.«arxiv-2606.06291».exists_linearIndependent_mem_smul_successiveMin`
- `Papers.«arxiv-2606.06291».quotientCoveringRadius`
- `Papers.«arxiv-2606.06291».mixed_minkowski_covering_quotient`
- `Papers.«arxiv-2606.06291».exists_subspace_mixed_minkowski_covering_quotient`
- `Papers.«arxiv-2606.06291».quotientCoveringRadius_le_coveringRadius`
- `Papers.«arxiv-2606.06291».mixed_minkowski_covering_radius`
- `Papers.«arxiv-2606.06291».coveringMin`
- `Papers.«arxiv-2606.06291».quotientCoveringRadius_le_coveringMin`
- `Papers.«arxiv-2606.06291».mixed_minkowski_covering_minima`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.06291`), Sections 2 and 3:
- Theorem 1 (`\label{thm:main}`): `mixed_minkowski_covering_quotient`.
- Corollary 2 (`\label{cor:covering-radius}`): `mixed_minkowski_covering_radius`.
- Corollary 3 (`\label{cor:covering-minima}`): `mixed_minkowski_covering_minima`.
-/

public section

open Filter MeasureTheory Module Set Submodule
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2606_06291

section SubspaceSelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Existence of `r` linearly independent lattice vectors `v_0, ..., v_{r-1} ∈ L` with
`v_j ∈ λ_j(K, L) • K` for any `0 ≤ r ≤ finrank ℝ E`. -/
theorem exists_linearIndependent_mem_smul_successiveMin
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty)
    {r : ℕ} (hr : r ≤ Module.finrank ℝ E) :
    ∃ v : Fin r → E, LinearIndependent ℝ v ∧ (∀ j, v j ∈ L) ∧
      ∀ j : Fin r,
        v j ∈ ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩ • (K : Set E) := by
  have h0K := zero_mem_interior_of_symm hsymm hint
  obtain ⟨a, ha_li, ha⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin L h0K
  let ι : Fin r → Fin (Module.finrank ℝ E) := fun j ↦ ⟨j, lt_of_lt_of_le j.isLt hr⟩
  have hι_inj : Function.Injective ι := fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)
  refine ⟨a ∘ ι, ha_li.comp ι hι_inj, fun j ↦ (ha (ι j)).1, fun j ↦ ?_⟩
  rcases (ZLattice.successiveMin_nonneg L K (ι j)).eq_or_lt with h0 | hpos
  · have hg0 : gauge (K : Set E) (a (ι j)) = 0 := (ha (ι j)).2.trans h0.symm
    have hmem_nhds : (K : Set E) ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0K
    have ha0 : a (ι j) = 0 :=
      (gauge_eq_zero (absorbent_nhds_zero hmem_nhds)
        ((NormedSpace.isVonNBounded_iff ℝ).mpr K.isBounded)).mp hg0
    rw [← h0, zero_smul_set K.nonempty]
    exact ha0
  · exact (ConvexBody.gauge_le_iff_mem_smul h0K hpos).mp ((ha (ι j)).2.le)

omit [FiniteDimensional ℝ E] in
/-- The span of `r` linearly independent vectors has dimension `r`. -/
private lemma finrank_span_range_eq {r : ℕ} {v : Fin r → E} (hv_li : LinearIndependent ℝ v) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = r := by
  rw [finrank_span_eq_card hv_li, Fintype.card_fin]

omit [FiniteDimensional ℝ E] in
/-- The section lattice `L ∩ span(v)` is full-rank in `span(v)` whenever `v` lies in `L`. -/
lemma isZLattice_sectionLattice_span_range (L : Submodule ℤ E) [DiscreteTopology L]
    {r : ℕ} {v : Fin r → E} (hvL : ∀ j, v j ∈ L) :
    IsZLattice ℝ (sectionLattice L (Submodule.span ℝ (Set.range v))) where
  span_top := by
    set V := Submodule.span ℝ (Set.range v)
    rw [eq_top_iff]
    intro x _
    have hxV : (x : E) ∈ Submodule.span ℝ (Set.range v) := x.2
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hxV
    obtain ⟨c, hc⟩ := hxV
    have hval : (x : E) = ∑ j : Fin r, c j • v j := by
      rw [← hc, Finsupp.sum_fintype c (fun i a ↦ a • v i) (fun _ ↦ zero_smul _ _)]
    have hx_eq : x = ∑ j : Fin r, c j • (⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩ : V) := by
      ext
      rw [Submodule.coe_sum]
      exact hval
    rw [hx_eq]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j) ?_
    exact Submodule.subset_span (mem_sectionLattice_iff.2 (hvL j))

end SubspaceSelection

section QuotientCoveringRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Quotient (or projected) covering radius** $\rho_{L_r} = \mu(\pi_{L_r^\perp}(K),
\pi_{L_r^\perp}(L))$ associated to a subspace $V \le E$. -/
@[expose] noncomputable def quotientCoveringRadius (L : Submodule ℤ E) (K : ConvexBody E)
    (V : Submodule ℝ E) : ℝ :=
  ZLattice.coveringRadius (projectedLattice L V) (projectedBody K V)

/-- Definitional unfolding of `quotientCoveringRadius`. -/
lemma quotientCoveringRadius_def (L : Submodule ℤ E) (K : ConvexBody E)
    (V : Submodule ℝ E) :
    quotientCoveringRadius L K V =
      ZLattice.coveringRadius (projectedLattice L V) (projectedBody K V) :=
  rfl

/-- Every quotient covering radius $\rho_V$ is bounded above by the ambient covering radius
$\mu(K, L)$. -/
theorem quotientCoveringRadius_le_coveringRadius
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty)
    (V : Submodule ℝ E) :
    quotientCoveringRadius L K V ≤ ZLattice.coveringRadius L K := by
  have h0K := zero_mem_interior_of_symm hsymm hint
  rw [quotientCoveringRadius, ZLattice.coveringRadius_def]
  refine csInf_le ⟨0, fun t ht ↦ ht.1⟩ ⟨ZLattice.coveringRadius_nonneg L K, fun y ↦ ?_⟩
  obtain ⟨x, hxL, hxy⟩ := ZLattice.exists_mem_sub_mem_coveringRadius_smul L h0K (y : E)
  obtain ⟨u, huK, hu_eq⟩ := mem_smul_set.1 hxy
  refine ⟨Vᗮ.orthogonalProjectionOnto x, mem_projectedLattice_iff.2 ⟨x, hxL, rfl⟩,
    mem_smul_set.2 ⟨Vᗮ.orthogonalProjectionOnto u, mem_projectedBody_iff.2 ⟨u, huK, rfl⟩, ?_⟩⟩
  have hy_proj : Vᗮ.orthogonalProjectionOnto (y : E) = y :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.2 y.2)
  calc ZLattice.coveringRadius L K • Vᗮ.orthogonalProjectionOnto u
      = Vᗮ.orthogonalProjectionOnto (ZLattice.coveringRadius L K • u) :=
          (map_smul _ _ _).symm
    _ = Vᗮ.orthogonalProjectionOnto ((y : E) - x) := by rw [hu_eq]
    _ = y - Vᗮ.orthogonalProjectionOnto x := by rw [map_sub, hy_proj]

end QuotientCoveringRadius

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 1 (Quotient form, `\label{thm:main}`)**: for an origin-symmetric convex body `K`
with nonempty interior, a full-rank discrete lattice `L` in `E`, and `0 ≤ r ≤ n` with linearly
independent lattice vectors `v_0, ..., v_{r-1} ∈ L` satisfying `v_j ∈ λ_j(K, L) • K`,
$$\left(\prod_{j=0}^{r-1} \lambda_j(K, L)\right) \rho_{L_r}^{\,n-r}
  \ge \frac{2^r (n-r)!}{n!} \frac{\det(L)}{\mathrm{vol}_n(K)}.$$ -/
theorem mixed_minkowski_covering_quotient
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty)
    {r : ℕ} (hr : r ≤ Module.finrank ℝ E) {v : Fin r → E}
    (hv_li : LinearIndependent ℝ v) (hvL : ∀ j, v j ∈ L)
    (hvK : ∀ j : Fin r,
      v j ∈ ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩ • (K : Set E)) :
    ((2 : ℝ) ^ r * ((Module.finrank ℝ E - r).factorial : ℝ) /
        ((Module.finrank ℝ E).factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set E)) ≤
    (∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩) *
      quotientCoveringRadius L K (Submodule.span ℝ (Set.range v)) ^ (Module.finrank ℝ E - r) := by
  have h0K := zero_mem_interior_of_symm hsymm hint
  have hvolK_pos := volumeReal_pos_of_symm hsymm hint
  set V := Submodule.span ℝ (Set.range v)
  have hvV : ∀ j, v j ∈ V := fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  have hV_dim : Module.finrank ℝ V = r := finrank_span_range_eq hv_li
  have hdim_sum : r + Module.finrank ℝ Vᗮ = Module.finrank ℝ E := by
    rw [← hV_dim]
    exact Submodule.finrank_add_finrank_orthogonal V
  have hVort_dim : Module.finrank ℝ Vᗮ = Module.finrank ℝ E - r := by omega
  have : IsZLattice ℝ (sectionLattice L V) := isZLattice_sectionLattice_span_range L hvL
  obtain ⟨hdisc_proj, hfull_proj, hcov_fac⟩ :=
    covolume_eq_covolume_sectionLattice_mul_covolume_projectedLattice L V
  set Ksec := sectionBody K V (interior_subset h0K)
  set Kproj := projectedBody K V
  have hsec_symm := sectionBody_symm hsymm V (interior_subset h0K)
  have hsec_int : (interior (Ksec : Set V)).Nonempty := ⟨0, zero_mem_interior_sectionBody h0K V⟩
  have hproj_symm := projectedBody_symm hsymm V
  have hproj_int : (interior (Kproj : Set Vᗮ)).Nonempty :=
    ⟨0, zero_mem_interior_projectedBody h0K V⟩
  have hmink_sec := prod_successiveMin_ge_minkowski_lower (sectionLattice L V) hsec_symm hsec_int
  have hsec_vol_pos := volumeReal_pos_of_symm hsec_symm hsec_int
  conv_lhs at hmink_sec => rw [hV_dim]
  rw [mul_div_assoc', div_le_iff₀ hsec_vol_pos] at hmink_sec
  let eV : Fin r ≃ Fin (Module.finrank ℝ V) := finCongr hV_dim.symm
  have hprod_sec_le :
      ∏ i : Fin (Module.finrank ℝ V), ZLattice.successiveMin (sectionLattice L V) Ksec i ≤
        ∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩ := by
    rw [← eV.prod_comp]
    have hle_pt : ∀ j : Fin r,
        ZLattice.successiveMin (sectionLattice L V) Ksec (eV j) ≤
          ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩ :=
      fun j ↦ successiveMin_sectionBody_le L hsymm hint hr hv_li hvL hvK hvV hV_dim j
    suffices hsub : ∀ s : Finset (Fin r),
        ∏ j ∈ s, ZLattice.successiveMin (sectionLattice L V) Ksec (eV j) ≤
          ∏ j ∈ s, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩ from hsub Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hle_pt a) ih
        (Finset.prod_nonneg fun j _ ↦
          ZLattice.successiveMin_nonneg (sectionLattice L V) Ksec (eV j))
        (ZLattice.successiveMin_nonneg L K ⟨a, lt_of_lt_of_le a.isLt hr⟩)
  set Pr : ℝ := ∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩
  have hPr_nn : 0 ≤ Pr :=
    Finset.prod_nonneg fun j _ ↦ ZLattice.successiveMin_nonneg L K ⟨j, lt_of_lt_of_le j.isLt hr⟩
  have hcovΓ_le :
      ZLattice.covolume (sectionLattice L V) volume ≤
        ((r.factorial : ℝ) / (2 : ℝ) ^ r) * (volume.real (Ksec : Set V) * Pr) := by
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have h1 : ((2 : ℝ) ^ r / (r.factorial : ℝ)) *
        ZLattice.covolume (sectionLattice L V) volume ≤ Pr * volume.real (Ksec : Set V) :=
      hmink_sec.trans (mul_le_mul_of_nonneg_right hprod_sec_le hsec_vol_pos.le)
    rw [div_mul_eq_mul_div, div_le_iff₀ hrf_pos] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ h2r_pos]
    linarith [show Pr * volume.real (Ksec : Set V) * (r.factorial : ℝ) =
      (r.factorial : ℝ) * (volume.real (Ksec : Set V) * Pr) by ring]
  have hcovΛ_le :
      ZLattice.covolume (projectedLattice L V) volume ≤
        quotientCoveringRadius L K V ^ (Module.finrank ℝ E - r) *
          volume.real (Kproj : Set Vᗮ) := by
    have h := covolume_le_coveringRadius_pow_mul_volumeReal (projectedLattice L V)
      hproj_symm hproj_int
    rwa [hVort_dim] at h
  have hcovL_le :
      ZLattice.covolume L volume ≤
        ((r.factorial : ℝ) / (2 : ℝ) ^ r) *
          (Pr * quotientCoveringRadius L K V ^ (Module.finrank ℝ E - r)) *
          (volume.real (Ksec : Set V) * volume.real (Kproj : Set Vᗮ)) := by
    rw [hcov_fac]
    have hΓ_nn : 0 ≤ ZLattice.covolume (sectionLattice L V) volume := ENNReal.toReal_nonneg
    have hΛ_nn : 0 ≤ ZLattice.covolume (projectedLattice L V) volume := ENNReal.toReal_nonneg
    calc ZLattice.covolume (sectionLattice L V) volume *
            ZLattice.covolume (projectedLattice L V) volume
        ≤ (((r.factorial : ℝ) / (2 : ℝ) ^ r) * (volume.real (Ksec : Set V) * Pr)) *
            (quotientCoveringRadius L K V ^ (Module.finrank ℝ E - r) *
              volume.real (Kproj : Set Vᗮ)) :=
          mul_le_mul hcovΓ_le hcovΛ_le hΛ_nn (by positivity)
      _ = ((r.factorial : ℝ) / (2 : ℝ) ^ r) *
            (Pr * quotientCoveringRadius L K V ^ (Module.finrank ℝ E - r)) *
            (volume.real (Ksec : Set V) * volume.real (Kproj : Set Vᗮ)) := by ring
  have hrs := rogers_shephard_section_projection h0K V
  have hKsec_eq : (Ksec : Set V) = V.subtype ⁻¹' (K : Set E) :=
    Set.ext fun _ ↦ mem_sectionBody_iff
  have hKproj_eq : (Kproj : Set Vᗮ) = Vᗮ.orthogonalProjectionOnto '' (K : Set E) :=
    Set.ext fun _ ↦ mem_projectedBody_iff
  rw [hV_dim, hVort_dim, ← hKsec_eq, ← hKproj_eq] at hrs
  have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hnrf_pos : (0 : ℝ) < ((Module.finrank ℝ E - r).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnf_pos : (0 : ℝ) < ((Module.finrank ℝ E).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hprod_vol_le :
      volume.real (Ksec : Set V) * volume.real (Kproj : Set Vᗮ) ≤
        ((Module.finrank ℝ E).factorial : ℝ) /
          ((r.factorial : ℝ) * ((Module.finrank ℝ E - r).factorial : ℝ)) *
          volume.real (K : Set E) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hrf_pos hnrf_pos)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hnf_pos] at hrs
    linarith
  have hcomb :
      ZLattice.covolume L volume ≤
        (Pr * quotientCoveringRadius L K V ^ (Module.finrank ℝ E - r)) *
          (((Module.finrank ℝ E).factorial : ℝ) /
            ((2 : ℝ) ^ r * ((Module.finrank ℝ E - r).factorial : ℝ))) *
          volume.real (K : Set E) := by
    have hcoeff_nn : 0 ≤ ((r.factorial : ℝ) / (2 : ℝ) ^ r) *
        (Pr * quotientCoveringRadius L K V ^ (Module.finrank ℝ E - r)) := by
      have : 0 ≤ quotientCoveringRadius L K V := ZLattice.coveringRadius_nonneg _ _
      positivity
    calc ZLattice.covolume L volume
        ≤ ((r.factorial : ℝ) / (2 : ℝ) ^ r) *
            (Pr * quotientCoveringRadius L K V ^ (Module.finrank ℝ E - r)) *
            (volume.real (Ksec : Set V) * volume.real (Kproj : Set Vᗮ)) := hcovL_le
      _ ≤ ((r.factorial : ℝ) / (2 : ℝ) ^ r) *
            (Pr * quotientCoveringRadius L K V ^ (Module.finrank ℝ E - r)) *
            (((Module.finrank ℝ E).factorial : ℝ) /
              ((r.factorial : ℝ) * ((Module.finrank ℝ E - r).factorial : ℝ)) *
              volume.real (K : Set E)) :=
          mul_le_mul_of_nonneg_left hprod_vol_le hcoeff_nn
      _ = (Pr * quotientCoveringRadius L K V ^ (Module.finrank ℝ E - r)) *
            (((Module.finrank ℝ E).factorial : ℝ) /
              ((2 : ℝ) ^ r * ((Module.finrank ℝ E - r).factorial : ℝ))) *
            volume.real (K : Set E) := by
          field_simp [hrf_pos.ne', hnrf_pos.ne', h2r_pos.ne']
  rw [mul_div_assoc', div_le_iff₀ hvolK_pos, div_mul_eq_mul_div, div_le_iff₀ hnf_pos]
  rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (mul_pos h2r_pos hnrf_pos)] at hcomb
  linarith

/-- Existential-subspace packaging of Theorem 1 (`\label{thm:main}`): for every `0 ≤ r ≤ n`, there
exist linearly independent lattice vectors `v_0, ..., v_{r-1} ∈ L` with `v_j ∈ λ_j(K, L) • K`
whose span `L_r` satisfies the mixed Minkowski–covering quotient inequality. -/
theorem exists_subspace_mixed_minkowski_covering_quotient
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty)
    {r : ℕ} (hr : r ≤ Module.finrank ℝ E) :
    ∃ v : Fin r → E, LinearIndependent ℝ v ∧ (∀ j, v j ∈ L) ∧
      (∀ j : Fin r,
        v j ∈ ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩ • (K : Set E)) ∧
      ((2 : ℝ) ^ r * ((Module.finrank ℝ E - r).factorial : ℝ) /
          ((Module.finrank ℝ E).factorial : ℝ)) *
        (ZLattice.covolume L volume / volume.real (K : Set E)) ≤
      (∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩) *
        quotientCoveringRadius L K (Submodule.span ℝ (Set.range v)) ^ (Module.finrank ℝ E - r) := by
  obtain ⟨v, hv_li, hvL, hvK⟩ := exists_linearIndependent_mem_smul_successiveMin L hsymm hint hr
  exact ⟨v, hv_li, hvL, hvK, mixed_minkowski_covering_quotient L hsymm hint hr hv_li hvL hvK⟩

/-- **Corollary 2 (Covering-radius form, `\label{cor:covering-radius}`)**: for an origin-symmetric
convex body `K` with nonempty interior, a full-rank discrete lattice `L` in `E`, and `0 ≤ r ≤ n`,
$$\left(\prod_{j=0}^{r-1} \lambda_j(K, L)\right) \mu(K, L)^{\,n-r}
  \ge \frac{2^r (n-r)!}{n!} \frac{\det(L)}{\mathrm{vol}_n(K)}.$$ -/
theorem mixed_minkowski_covering_radius
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty)
    {r : ℕ} (hr : r ≤ Module.finrank ℝ E) :
    ((2 : ℝ) ^ r * ((Module.finrank ℝ E - r).factorial : ℝ) /
        ((Module.finrank ℝ E).factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set E)) ≤
    (∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩) *
      ZLattice.coveringRadius L K ^ (Module.finrank ℝ E - r) := by
  obtain ⟨v, hv_li, hvL, hvK, hthm⟩ :=
    exists_subspace_mixed_minkowski_covering_quotient L hsymm hint hr
  refine hthm.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact pow_le_pow_left₀ (ZLattice.coveringRadius_nonneg _ _)
      (quotientCoveringRadius_le_coveringRadius L hsymm hint _) _
  · exact Finset.prod_nonneg fun j _ ↦
      ZLattice.successiveMin_nonneg L K ⟨j, lt_of_lt_of_le j.isLt hr⟩

end MainTheorems

section CoveringMinima

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Image of a lattice `L` under a linear projection `π : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
def projectedLatticeLinear {d : ℕ} (L : Submodule ℤ E)
    (π : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  L.map (π.restrictScalars ℤ)

/-- Image of a convex body `K` under a linear projection `π : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
def projectedBodyLinear {d : ℕ} (K : ConvexBody E)
    (π : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) : ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := π '' (K : Set E)
  convex' := K.convex.linear_image π
  isCompact' := K.isCompact.image π.toContinuousLinearMap.continuous
  nonempty' := K.nonempty.image π

/-- The **`d`-th covering minimum** $\mu_d(K, L)$ (Kannan–Lovász 1988), defined as the supremum
of covering radii $\mu(\pi(K), \pi(L))$ over all surjective linear projections
$\pi : E \to \mathbb{R}^d$ for which $\pi(L)$ is a discrete full-rank lattice. -/
noncomputable def coveringMin (L : Submodule ℤ E) (K : ConvexBody E) (d : ℕ) : ℝ :=
  sSup {t : ℝ | ∃ (π : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (_ : DiscreteTopology (projectedLatticeLinear L π)),
    Function.Surjective π ∧
    IsZLattice ℝ (projectedLatticeLinear L π) ∧
    t = ZLattice.coveringRadius (projectedLatticeLinear L π) (projectedBodyLinear K π)}

/-- Every quotient covering radius $\rho_V$ with $\dim V^\perp = d$ is bounded above by the
$d$-th covering minimum $\mu_d(K, L)$. -/
theorem quotientCoveringRadius_le_coveringMin
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty)
    (V : Submodule ℝ E) [DiscreteTopology (projectedLattice L V)]
    [IsZLattice ℝ (projectedLattice L V)] :
    quotientCoveringRadius L K V ≤ coveringMin L K (Module.finrank ℝ Vᗮ) := by
  have h0K := zero_mem_interior_of_symm hsymm hint
  set d := Module.finrank ℝ Vᗮ
  let oVort : OrthonormalBasis (Fin d) ℝ Vᗮ := stdOrthonormalBasis ℝ Vᗮ
  let e : Vᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := oVort.repr
  let π : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    e.toLinearEquiv.toLinearMap.comp Vᗮ.orthogonalProjectionOnto.toLinearMap
  have hπ_surj : Function.Surjective π :=
    e.surjective.comp fun y ↦ ⟨(y : E), Subtype.ext (Submodule.starProjection_eq_self_iff.2 y.2)⟩
  have hlat_iff : ∀ z : EuclideanSpace ℝ (Fin d),
      z ∈ projectedLatticeLinear L π ↔ e.symm z ∈ projectedLattice L V := by
    intro z
    rw [projectedLatticeLinear, Submodule.mem_map, mem_projectedLattice_iff]
    constructor
    · rintro ⟨x, hxL, rfl⟩
      refine ⟨x, hxL, ?_⟩
      exact (e.symm_apply_apply (Vᗮ.orthogonalProjectionOnto x)).symm
    · rintro ⟨x, hxL, hx_eq⟩
      refine ⟨x, hxL, ?_⟩
      change e (Vᗮ.orthogonalProjectionOnto x) = z
      rw [hx_eq, e.apply_symm_apply]
  have hcomap : (projectedLattice L V).comap
      (e.symm.toLinearEquiv.toLinearMap.restrictScalars ℤ) = projectedLatticeLinear L π := by
    ext z
    rw [Submodule.mem_comap]
    exact (hlat_iff z).symm
  have hdisc_π : DiscreteTopology (projectedLatticeLinear L π) := by
    rw [← hcomap]
    exact ZLattice.comap_discreteTopology ℝ (projectedLattice L V)
      e.symm.toContinuousLinearEquiv.continuous e.symm.injective
  have hfull_π : IsZLattice ℝ (projectedLatticeLinear L π) := by
    refine ⟨eq_top_iff.2 fun z _ ↦ ?_⟩
    have hz_span : e.symm z ∈ Submodule.span ℝ (projectedLattice L V : Set Vᗮ) := by
      rw [IsZLattice.span_top]
      trivial
    have hmap : ∀ w ∈ Submodule.span ℝ (projectedLattice L V : Set Vᗮ),
        e w ∈ Submodule.span ℝ (projectedLatticeLinear L π : Set (EuclideanSpace ℝ (Fin d))) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hw
      intro u hu
      refine Submodule.subset_span ?_
      change e u ∈ projectedLatticeLinear L π
      rw [hlat_iff, e.symm_apply_apply]
      exact hu
    simpa using hmap (e.symm z) hz_span
  have hcov_eq :
      ZLattice.coveringRadius (projectedLatticeLinear L π) (projectedBodyLinear K π) =
        quotientCoveringRadius L K V := by
    rw [quotientCoveringRadius, ZLattice.coveringRadius_def, ZLattice.coveringRadius_def]
    congr 1; ext t
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    constructor
    · intro h y
      obtain ⟨z, hzL, hzK⟩ := h (e y)
      rw [hlat_iff] at hzL
      obtain ⟨u, ⟨x, hxK, rfl⟩, hu_eq⟩ := mem_smul_set.1 hzK
      refine ⟨e.symm z, hzL, mem_smul_set.2
        ⟨Vᗮ.orthogonalProjectionOnto x, mem_projectedBody_iff.2 ⟨x, hxK, rfl⟩, ?_⟩⟩
      apply e.injective
      rw [map_sub, e.apply_symm_apply, map_smul]
      exact hu_eq
    · intro h z
      obtain ⟨w, hwL, hwK⟩ := h (e.symm z)
      obtain ⟨u, huK, hu_eq⟩ := mem_smul_set.1 hwK
      change u ∈ projectedBody K V at huK
      rw [mem_projectedBody_iff] at huK
      obtain ⟨x, hxK, rfl⟩ := huK
      refine ⟨e w, ?_, mem_smul_set.2 ⟨e (Vᗮ.orthogonalProjectionOnto x), ⟨x, hxK, rfl⟩, ?_⟩⟩
      · rw [hlat_iff, e.symm_apply_apply]
        exact hwL
      · rw [← map_smul, hu_eq, map_sub, e.apply_symm_apply]
  have hbdd : BddAbove {t : ℝ | ∃ (π : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      (_ : DiscreteTopology (projectedLatticeLinear L π)),
      Function.Surjective π ∧
      IsZLattice ℝ (projectedLatticeLinear L π) ∧
      t = ZLattice.coveringRadius (projectedLatticeLinear L π) (projectedBodyLinear K π)} := by
    refine ⟨ZLattice.coveringRadius L K, ?_⟩
    rintro t ⟨π', _, hπ'_surj, _, rfl⟩
    rw [ZLattice.coveringRadius_def]
    refine csInf_le ⟨0, fun s hs ↦ hs.1⟩ ⟨ZLattice.coveringRadius_nonneg L K, fun z ↦ ?_⟩
    obtain ⟨x, hx_eq⟩ := hπ'_surj z
    obtain ⟨y, hyL, hxy⟩ := ZLattice.exists_mem_sub_mem_coveringRadius_smul L h0K x
    obtain ⟨u, huK, hu_eq⟩ := mem_smul_set.1 hxy
    refine ⟨π' y, Submodule.mem_map.2 ⟨y, hyL, rfl⟩,
      mem_smul_set.2 ⟨π' u, ⟨u, huK, rfl⟩, ?_⟩⟩
    rw [← map_smul, hu_eq, map_sub, hx_eq]
  exact le_csSup hbdd ⟨π, hdisc_π, hπ_surj, hfull_π, hcov_eq.symm⟩

/-- **Corollary 3 (Covering-minimum form, `\label{cor:covering-minima}`)**: for an
origin-symmetric convex body `K` with nonempty interior, a full-rank discrete lattice `L` in `E`,
and `0 ≤ r < n`,
$$\left(\prod_{j=0}^{r-1} \lambda_j(K, L)\right) \mu_{n-r}(K, L)^{\,n-r}
  \ge \frac{2^r (n-r)!}{n!} \frac{\det(L)}{\mathrm{vol}_n(K)}.$$ -/
theorem mixed_minkowski_covering_minima
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty)
    {r : ℕ} (hr : r < Module.finrank ℝ E) :
    ((2 : ℝ) ^ r * ((Module.finrank ℝ E - r).factorial : ℝ) /
        ((Module.finrank ℝ E).factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set E)) ≤
    (∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_trans j.isLt hr⟩) *
      coveringMin L K (Module.finrank ℝ E - r) ^ (Module.finrank ℝ E - r) := by
  obtain ⟨v, hv_li, hvL, hvK, hthm⟩ :=
    exists_subspace_mixed_minkowski_covering_quotient L hsymm hint hr.le
  set V := Submodule.span ℝ (Set.range v)
  have hV_dim : Module.finrank ℝ V = r := finrank_span_range_eq hv_li
  have hdim_sum : r + Module.finrank ℝ Vᗮ = Module.finrank ℝ E := by
    rw [← hV_dim]
    exact Submodule.finrank_add_finrank_orthogonal V
  have hVort_dim : Module.finrank ℝ Vᗮ = Module.finrank ℝ E - r := by omega
  have : IsZLattice ℝ (sectionLattice L V) := isZLattice_sectionLattice_span_range L hvL
  obtain ⟨hdisc_proj, hfull_proj, _⟩ :=
    covolume_eq_covolume_sectionLattice_mul_covolume_projectedLattice L V
  refine hthm.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · have hle := quotientCoveringRadius_le_coveringMin L hsymm hint V
    rw [hVort_dim] at hle
    exact pow_le_pow_left₀ (ZLattice.coveringRadius_nonneg _ _) hle _
  · exact Finset.prod_nonneg fun j _ ↦
      ZLattice.successiveMin_nonneg L K ⟨j, lt_trans j.isLt hr⟩

end CoveringMinima

section EndpointSpecializations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- At `r = 0`, Corollary 2 (`mixed_minkowski_covering_radius`) specializes directly to the
covering-density lower bound `\eqref{cover_density_lower}`. -/
theorem mixed_minkowski_covering_radius_zero_iff
    (L : Submodule ℤ E) {K : ConvexBody E} :
    (((2 : ℝ) ^ (0 : ℕ) * ((Module.finrank ℝ E - 0).factorial : ℝ) /
        ((Module.finrank ℝ E).factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set E)) ≤
      (∏ j : Fin 0, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt (Nat.zero_le _)⟩) *
        ZLattice.coveringRadius L K ^ (Module.finrank ℝ E - 0)) ↔
      (ZLattice.covolume L volume / volume.real (K : Set E) ≤
        ZLattice.coveringRadius L K ^ Module.finrank ℝ E) := by
  have hfact : ((Module.finrank ℝ E).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp [hfact]

/-- At `r = finrank ℝ E`, Theorem 1 (`mixed_minkowski_covering_quotient`) specializes directly to
Minkowski's second theorem lower bound `\eqref{minkowski_lower}`. -/
theorem mixed_minkowski_covering_quotient_finrank_iff
    (L : Submodule ℤ E) {K : ConvexBody E} (V : Submodule ℝ E) :
    (((2 : ℝ) ^ Module.finrank ℝ E * ((Module.finrank ℝ E - Module.finrank ℝ E).factorial : ℝ) /
        ((Module.finrank ℝ E).factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set E)) ≤
      (∏ j : Fin (Module.finrank ℝ E), ZLattice.successiveMin L K j) *
        quotientCoveringRadius L K V ^ (Module.finrank ℝ E - Module.finrank ℝ E)) ↔
      (((2 : ℝ) ^ Module.finrank ℝ E / ((Module.finrank ℝ E).factorial : ℝ)) *
        (ZLattice.covolume L volume / volume.real (K : Set E)) ≤
        ∏ j : Fin (Module.finrank ℝ E), ZLattice.successiveMin L K j) := by
  simp

end EndpointSpecializations

end Papers.arxiv_2606_06291

end
