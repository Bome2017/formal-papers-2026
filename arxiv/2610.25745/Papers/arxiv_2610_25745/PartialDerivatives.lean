module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu, "Combinatorial Calabi
   flows on infinitely triangulated surfaces", arXiv:2610.25745,
   https://arxiv.org/abs/2610.25745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25745.EuclideanStability
public import Papers.arxiv_2610_25745.EuclideanVariation
public import Papers.arxiv_2610_25745.HyperbolicStability
public import Papers.arxiv_2610_25745.HyperbolicVariation

import PaperLib.Geometry.DiscreteConformal.EuclideanTriangle

/-!
# Coordinate Partial Derivatives, Hyperbolic Variational Identities, and Single-Triangle Stability

Establishes explicit coordinate partial-derivative formulas via `Function.update` for Euclidean and
hyperbolic interior angles, triangle areas, and combinatorial curvatures, the hyperbolic cosine-law
and half-angle-tangent identity (`Eq:VP1`), the vertex area-variation sum identity
(`Eq:A_i_explicit`), and the surface-independent single-triangle hyperbolic vertex-scaling
stability theorem (`lem: hvac`).

## Main declarations

- `Papers.arxiv_2610_25745.hasDerivAt_triAngle_update_adj`,
  `Papers.arxiv_2610_25745.hasDerivAt_triAngle_update_self`,
  `Papers.arxiv_2610_25745.hasDerivAt_discreteCurvature_update`: coordinate partial derivatives
  of Euclidean angles and combinatorial curvature (`Lem: VP`, `remark:KUVP`).
- `Papers.arxiv_2610_25745.hyperAnglePartial_eq_cosh_div_and_half_tan`,
  `Papers.arxiv_2610_25745.hasDerivAt_hyperTriAngle_update_adj`,
  `Papers.arxiv_2610_25745.hasDerivAt_hyperTriAngle_update_self`: hyperbolic angle partial
  derivatives and equivalence of the cosine-law and half-angle-tangent forms (`Lem: HVP`, `Eq:VP1`,
  `eq:theta_ui`).
- `Papers.arxiv_2610_25745.hasDerivAt_hyperTriArea_update_self`,
  `Papers.arxiv_2610_25745.hyperAreaWeightA_eq_sum_area_partials`,
  `Papers.arxiv_2610_25745.hasDerivAt_hyperCurvature_update`: Glickenstein–Thomas area partial
  derivative (`eq:ddarea`), explicit area-variation weight identity (`Eq:A_i_explicit`), and
  hyperbolic curvature partial derivatives (`remark: hkiujkiui`).
- `Papers.arxiv_2610_25745.hyper_single_triangle_stability`: surface-independent three-edge
  formulation of hyperbolic vertex-scaling angle stability (`lem: hvac`).

## Source correspondence

Corresponds to Section 2.1 (`Lem: VP`, `remark:KUVP`), Section 3.1 (`Lem: HVP`, `Eq:VP1`,
`remark: hkiujkiui`, `remark: hdarea`, `eq:ddarea`, `Eq:A_i_explicit`, `eq:theta_ui`), and
Section 3.2 (`lem: hvac`) of Yuerong Bian and Xu Xu, *Combinatorial Calabi Flows on Infinitely
Triangulated Surfaces* (`arXiv:2610.25745v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open DiscreteConformal AbstractSimplicialComplex PreAbstractSimplicialComplex Set

section PartialDerivativesSection

variable {V : Type*}

private lemma hasDerivAt_update_self [DecidableEq V] (u : V → ℝ) (j : V) :
    HasDerivAt (fun x ↦ Function.update u j x j) 1 (u j) := by
  simpa only [Function.update_self] using hasDerivAt_id' (u j)

private lemma hasDerivAt_update_of_ne [DecidableEq V] (u : V → ℝ) {j v : V} (hv : v ≠ j) :
    HasDerivAt (fun x ↦ Function.update u j x v) 0 (u j) := by
  simpa only [Function.update_of_ne hv] using hasDerivAt_const (u j) (u v)

private lemma hasDerivAt_update_triple_self [DecidableEq V] (u : V → ℝ) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) :
    HasDerivAt (fun x ↦ Function.update u i x i) 1 (u i) ∧
      HasDerivAt (fun x ↦ Function.update u i x j) 0 (u i) ∧
      HasDerivAt (fun x ↦ Function.update u i x k) 0 (u i) :=
  ⟨hasDerivAt_update_self u i, hasDerivAt_update_of_ne u hij.symm,
    hasDerivAt_update_of_ne u hik.symm⟩

/-! ### 1. Euclidean Coordinate Partial Derivatives (`Lem: VP`, `remark:KUVP`) -/

/-- Off-diagonal Euclidean angle partial derivatives (`Lem: VP`):
`∂θ_i^{jk}/∂u_j = ∂θ_j^{ik}/∂u_i = (1 / 2) cot θ_k^{ij}`. -/
theorem hasDerivAt_triAngle_update_adj [DecidableEq V] {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} (hij_ne : i ≠ j) (hjk_ne : j ≠ k)
    (hik_ne : i ≠ k) (hij : 0 < l i j) (hik : 0 < l i k) (hjk : 0 < l j k) {u : V → ℝ}
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u i, u j, u k]) :
    HasDerivAt (fun x ↦ triAngle (conformalScale (Function.update u j x) l) i j k)
        ((1 / 2 : ℝ) * Real.cot (triAngle (conformalScale u l) k i j)) (u j) ∧
      HasDerivAt (fun x ↦ triAngle (conformalScale (Function.update u i x) l) j i k)
        ((1 / 2 : ℝ) * Real.cot (triAngle (conformalScale u l) k i j)) (u i) := by
  constructor
  · have h := hasDerivAt_triAngle_conformalScale hl_symm hij hik hjk
      (u := fun x ↦ Function.update u j x) (t₀ := u j)
      (by simpa only [Function.update_eq_self] using hadm)
      (hasDerivAt_update_of_ne u hij_ne) (hasDerivAt_update_self u j)
      (hasDerivAt_update_of_ne u hjk_ne.symm)
    rw [Function.update_eq_self] at h
    exact h.congr_deriv (by ring)
  · have hadm_swap : IsEuclidTriAdmissible (fun _ ↦ 0)
        ![l i k ^ 2 / 2, l j k ^ 2 / 2, l j i ^ 2 / 2] ![u j, u i, u k] := by
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have hσ : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 := by decide
      have hη : ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ∘ σ =
          ![l i k ^ 2 / 2, l j k ^ 2 / 2, l j i ^ 2 / 2] := by
        ext m; fin_cases m <;> simp [hσ.1, hσ.2.1, hσ.2.2, hl_symm i j]
      have hu_p : ![u i, u j, u k] ∘ σ = ![u j, u i, u k] := by
        ext m; fin_cases m <;> simp [hσ.1, hσ.2.1, hσ.2.2]
      rw [← hη, ← hu_p]
      exact (isEuclidTriAdmissible_comp_perm_iff _ _ _ σ).mpr hadm
    have h := hasDerivAt_triAngle_conformalScale hl_symm (hl_symm i j ▸ hij) hjk hik
      (u := fun x ↦ Function.update u i x) (t₀ := u i)
      (by simpa only [Function.update_eq_self] using hadm_swap)
      (hasDerivAt_update_of_ne u hij_ne.symm) (hasDerivAt_update_self u i)
      (hasDerivAt_update_of_ne u hik_ne.symm)
    rw [Function.update_eq_self, triAngle_swap (conformalScale_symm hl_symm u j i)] at h
    exact h.congr_deriv (by ring)

/-- Diagonal Euclidean angle partial derivative (`Lem: VP`):
`∂θ_i^{jk}/∂u_i = -(1 / 2) (cot θ_j^{ik} + cot θ_k^{ij})`. -/
theorem hasDerivAt_triAngle_update_self [DecidableEq V] {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} (hij_ne : i ≠ j) (hik_ne : i ≠ k)
    (hij : 0 < l i j) (hik : 0 < l i k) (hjk : 0 < l j k) {u : V → ℝ}
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u i, u j, u k]) :
    HasDerivAt (fun x ↦ triAngle (conformalScale (Function.update u i x) l) i j k)
      (-(1 / 2 : ℝ) * (Real.cot (triAngle (conformalScale u l) j i k) +
        Real.cot (triAngle (conformalScale u l) k i j))) (u i) := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_update_triple_self u hij_ne hik_ne
  have h := hasDerivAt_triAngle_conformalScale hl_symm hij hik hjk
    (by simpa only [Function.update_eq_self] using hadm) h1 h2 h3
  rw [Function.update_eq_self] at h
  exact h.congr_deriv (by ring)

/-- Coordinate partial derivative `∂K_i/∂u_j = euclidCurvatureDeriv T l₀ u i j` of Euclidean
combinatorial curvature for all `i, j ∈ V` (`remark:KUVP`, `Eq: evdkdu1`, `Eq: evdkdu2`). -/
theorem hasDerivAt_discreteCurvature_update [DecidableEq V] {T : AbstractSimplicialComplex V}
    {l₀ : V → V → ℝ} (hl₀_symm : ∀ a b, l₀ a b = l₀ b a) {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) {u : V → ℝ} (hadm : IsStarAdmissible T l₀ i u)
    (j : V) :
    HasDerivAt (fun x ↦ discreteCurvature T (conformalScale (Function.update u j x) l₀) i)
      (euclidCurvatureDeriv T l₀ u i j) (u j) := by
  let u' : V → ℝ := fun v ↦ if v = j then 1 else 0
  have hder : ∀ v : V, HasDerivAt (fun x ↦ Function.update u j x v) (u' v) (u j) := fun v ↦ by
    by_cases hv : v = j
    · subst hv; simpa [u'] using hasDerivAt_update_self u v
    · simpa [u', hv] using hasDerivAt_update_of_ne u hv
  have h := hasDerivAt_discreteCurvature_conformalScale' hl₀_symm hlink
    (u := fun x ↦ Function.update u j x) (u' := u') (t₀ := u j)
    (by simpa only [Function.update_eq_self] using hadm) (hder i) (fun k _ ↦ hder k)
  rw [Function.update_eq_self] at h
  refine h.congr_deriv ?_
  have hfin : {k : V | T.oneSkeleton.Adj i k}.Finite := by
    rw [show {k : V | T.oneSkeleton.Adj i k} = (T.vertexLink i).vertices from
      Set.ext fun _ ↦ T.mem_vertices_vertexLink_iff.symm]
    exact (isLinkCycle_iff.mp hlink).1
  let _ : Fintype {k : V // T.oneSkeleton.Adj i k} := hfin.fintype
  rw [finsum_eq_sum_of_fintype]
  by_cases hji : j = i
  · subst hji
    have hsum0 : (∑ k : {k : V // T.oneSkeleton.Adj j k},
        euclidCurvatureDeriv T l₀ u j k.1 * u' k.1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [u', k.2.ne.symm]
    rw [hsum0]; simp [u']
  · by_cases hadj : T.oneSkeleton.Adj i j
    · have hsum_j : (∑ k : {k : V // T.oneSkeleton.Adj i k},
          euclidCurvatureDeriv T l₀ u i k.1 * u' k.1) = euclidCurvatureDeriv T l₀ u i j := by
        rw [Finset.sum_eq_single ⟨j, hadj⟩]
        · simp [u']
        · intro k _ hk
          have hkj : k.1 ≠ j := fun h' ↦ hk (Subtype.ext h')
          simp [u', hkj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum_j]; simp [u', Ne.symm hji]
    · have hsum0 : (∑ k : {k : V // T.oneSkeleton.Adj i k},
          euclidCurvatureDeriv T l₀ u i k.1 * u' k.1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hkj : k.1 ≠ j := fun h' ↦ hadj (h' ▸ k.2)
          simp [u', hkj]
      rw [hsum0, euclidCurvatureDeriv_eq_zero_of_ne_not_adj T l₀ u hji hadj]
      simp [u', Ne.symm hji]

/-! ### 2. Hyperbolic Variational Identities and Coordinate Partials (`Lem: HVP`, `Eq:VP1`) -/

/-- Equivalence between the hyperbolic cosine-law fraction and the half-angle-tangent expression in
Lemma `Lem: HVP` (`Eq:VP1`):
`(cosh d_{jk} + cosh d_{ik} - cosh d_{ij} - 1) / (𝒜 (cosh d_{ij} + 1))`
`= (1 / (2 cosh²(d_{ij} / 2))) tan((θ_i^{jk} + θ_j^{ik} - θ_k^{ij}) / 2)`,
where `𝒜 = sinh d_{ik} sinh d_{ij} sin θ_i^{jk}`. -/
theorem hyperAnglePartial_eq_cosh_div_and_half_tan {d : V → V → ℝ}
    (hd_symm : ∀ a b, d a b = d b a) {i j k : V} (hij : 0 < d i j) (hik : 0 < d i k)
    (hjk : 0 < d j k) {u : V → ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) :
    let d' := hyperConformalScale u d
    let A := Real.sinh (d' i k) * Real.sinh (d' i j) * Real.sin (hyperTriAngle d' i j k)
    (Real.cosh (d' j k) + Real.cosh (d' i k) - Real.cosh (d' i j) - 1) /
        (A * (Real.cosh (d' i j) + 1)) =
      (1 / (2 * Real.cosh (d' i j / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i j k) := by
  intro d' A
  rw [← hyperEdgeWeight_two_eq_half_tan hd_symm hij hik hjk hadm]
  obtain ⟨hc0, hc1, hc2⟩ := hyperCoshEdgeLen_vertexScaling d u (i := i) (j := j) (k := k)
  set c0 := hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 0
  set c1 := hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 1
  set c2 := hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 2
  have hc2_gt : 1 < c2 := hadm.2.1 2
  have hG_pos : 0 < hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] :=
    hadm.hyperGramDet_pos
  have hsG_pos : 0 < Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) :=
    Real.sqrt_pos.mpr hG_pos
  have hd'ij : 0 < d' i j := hyperConformalScale_pos_iff.mpr hij
  have hd'ik : 0 < d' i k := hyperConformalScale_pos_iff.mpr hik
  have hsh_ij : 0 < Real.sinh (d' i j) := Real.sinh_pos_iff.mpr hd'ij
  have hsh_ik : 0 < Real.sinh (d' i k) := Real.sinh_pos_iff.mpr hd'ik
  have hsqrt1 : Real.sqrt (c1 ^ 2 - 1) = Real.sinh (d' i k) := by
    have hsq : c1 ^ 2 - 1 = Real.sinh (d' i k) ^ 2 := by
      rw [hc1]; linarith [Real.cosh_sq_sub_sinh_sq (d' i k)]
    rw [hsq, Real.sqrt_sq hsh_ik.le]
  have hsqrt2 : Real.sqrt (c2 ^ 2 - 1) = Real.sinh (d' i j) := by
    have hsq : c2 ^ 2 - 1 = Real.sinh (d' i j) ^ 2 := by
      rw [hc2]; linarith [Real.cosh_sq_sub_sinh_sq (d' i j)]
    rw [hsq, Real.sqrt_sq hsh_ij.le]
  have hA_eq : A = Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) := by
    dsimp only [A]
    rw [hyperTriAngle_conformalScale_eq_hyperAngle hij.le hik.le hjk.le hadm,
      hadm.sin_hyperAngle 0, triNext_zero, triPrev_zero]
    change Real.sinh (d' i k) * Real.sinh (d' i j) *
        (Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) /
          (Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1))) = _
    rw [hsqrt1, hsqrt2]
    have h1ne := hsh_ik.ne'
    have h2ne := hsh_ij.ne'
    field_simp
  have hw_eq : hyperEdgeWeight (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 2 =
      (c0 + c1 - c2 - 1) /
        ((c2 + 1) * Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k])) := by
    have hpv : HyperParamValid (fun _ : Fin 3 ↦ (0 : ℝ)) ![u i, u j, u k] :=
      fun _ h1 ↦ absurd h1 zero_ne_one
    rw [hyperEdgeWeight_def, hyperEdgeWeightNum_eq_cosLaw (fun _ ↦ Or.inl rfl) hpv 2,
      triNext_two, triPrev_two]
    simp only [hyperVertexCosh_zero]
    change (1 * (c2 * c0 - c1) + 1 * (c2 * c1 - c0) + 1 * (1 - c2 ^ 2)) /
        ((c2 ^ 2 - 1) * Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k])) = _
    have hc2_ne : c2 - 1 ≠ 0 := by linarith
    have hc2p_ne : c2 + 1 ≠ 0 := by linarith
    have hsG_ne := hsG_pos.ne'
    rw [show 1 * (c2 * c0 - c1) + 1 * (c2 * c1 - c0) + 1 * (1 - c2 ^ 2) =
        (c2 - 1) * (c0 + c1 - c2 - 1) by ring,
      show c2 ^ 2 - 1 = (c2 - 1) * (c2 + 1) by ring]
    field_simp
  rw [hw_eq, hA_eq, ← hc0, ← hc1, ← hc2, mul_comm _ (c2 + 1)]

/-- Off-diagonal hyperbolic angle partial derivatives (`Lem: HVP`, `Eq:VP1`):
both `∂θ_i^{jk}/∂u_j` and `∂θ_j^{ik}/∂u_i` equal `(1 / (2 cosh²(d_{ij}/2))) tan Θ_{ij}` (and hence
also the hyperbolic cosine-law fraction of `hyperAnglePartial_eq_cosh_div_and_half_tan`). -/
theorem hasDerivAt_hyperTriAngle_update_adj [DecidableEq V] {d : V → V → ℝ}
    (hd_symm : ∀ a b, d a b = d b a) {i j k : V} (hij_ne : i ≠ j) (hjk_ne : j ≠ k)
    (hik_ne : i ≠ k) (hij : 0 < d i j) (hik : 0 < d i k) (hjk : 0 < d j k) {u : V → ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) :
    let d' := hyperConformalScale u d
    let pij := (1 / (2 * Real.cosh (d' i j / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i j k)
    HasDerivAt (fun x ↦ hyperTriAngle (hyperConformalScale (Function.update u j x) d) i j k)
        pij (u j) ∧
      HasDerivAt (fun x ↦ hyperTriAngle (hyperConformalScale (Function.update u i x) d) j i k)
        pij (u i) := by
  intro d' pij
  constructor
  · have h := hasDerivAt_hyperTriAngle_conformalScale hd_symm hij hik hjk
      (u := fun x ↦ Function.update u j x) (t₀ := u j)
      (by simpa only [Function.update_eq_self] using hadm)
      (hasDerivAt_update_of_ne u hij_ne) (hasDerivAt_update_self u j)
      (hasDerivAt_update_of_ne u hjk_ne.symm)
    rw [Function.update_eq_self] at h
    exact h.congr_deriv (by dsimp only [pij, d']; ring)
  · have hadm_swap : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d j i k) ![u j, u i, u k] := by
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have hσ : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 := by decide
      have hη : hvsη d i j k ∘ σ = hvsη d j i k := by
        ext m; fin_cases m <;> simp [hσ.1, hσ.2.1, hσ.2.2, hvsη_def, hd_symm i j]
      have hu_p : ![u i, u j, u k] ∘ σ = ![u j, u i, u k] := by
        ext m; fin_cases m <;> simp [hσ.1, hσ.2.1, hσ.2.2]
      rw [← hη, ← hu_p]
      exact (isHyperTriAdmissible_perm σ).mpr hadm
    have h := hasDerivAt_hyperTriAngle_conformalScale hd_symm (hd_symm i j ▸ hij) hjk hik
      (u := fun x ↦ Function.update u i x) (t₀ := u i)
      (by simpa only [Function.update_eq_self] using hadm_swap)
      (hasDerivAt_update_of_ne u hij_ne.symm) (hasDerivAt_update_self u i)
      (hasDerivAt_update_of_ne u hik_ne.symm)
    rw [Function.update_eq_self] at h
    have hs_ji : d' j i = d' i j := hyperConformalScale_symm hd_symm u j i
    have hha : hyperHalfAngleDiff d' j i k = hyperHalfAngleDiff d' i j k := by
      rw [hyperHalfAngleDiff_def, hyperHalfAngleDiff_def,
        hyperTriAngle_swap (hyperConformalScale_symm hd_symm u i k),
        hyperTriAngle_swap (hyperConformalScale_symm hd_symm u j k),
        hyperTriAngle_swap hs_ji]
      ring
    exact h.congr_deriv (by dsimp only [pij, d'] at *; rw [hs_ji, hha]; ring)

/-- Diagonal hyperbolic angle partial derivative (`remark: hdarea`, `eq:theta_ui`):
`∂θ_i^{jk}/∂u_i = -cosh d_{ij} (∂θ_j^{ik}/∂u_i) - cosh d_{ik} (∂θ_k^{ij}/∂u_i)`. -/
theorem hasDerivAt_hyperTriAngle_update_self [DecidableEq V] {d : V → V → ℝ}
    (hd_symm : ∀ a b, d a b = d b a) {i j k : V} (hij_ne : i ≠ j) (hik_ne : i ≠ k)
    (hij : 0 < d i j) (hik : 0 < d i k) (hjk : 0 < d j k) {u : V → ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) :
    let d' := hyperConformalScale u d
    let pij := (1 / (2 * Real.cosh (d' i j / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i j k)
    let pik := (1 / (2 * Real.cosh (d' i k / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i k j)
    HasDerivAt (fun x ↦ hyperTriAngle (hyperConformalScale (Function.update u i x) d) i j k)
      (-Real.cosh (d' i j) * pij - Real.cosh (d' i k) * pik) (u i) := by
  intro d' pij pik
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_update_triple_self u hij_ne hik_ne
  have h := hasDerivAt_hyperTriAngle_conformalScale hd_symm hij hik hjk
    (by simpa only [Function.update_eq_self] using hadm) h1 h2 h3
  rw [Function.update_eq_self] at h
  exact h.congr_deriv (by dsimp only [pij, pik, d']; ring)

/-- Glickenstein–Thomas hyperbolic triangle area partial derivative (`remark: hdarea`,
`eq:ddarea`):
`∂Area(△ijk)/∂u_i = (cosh d_{ij} - 1) (∂θ_j^{ik}/∂u_i) + (cosh d_{ik} - 1) (∂θ_k^{ij}/∂u_i)`. -/
theorem hasDerivAt_hyperTriArea_update_self [DecidableEq V] {d : V → V → ℝ}
    (hd_symm : ∀ a b, d a b = d b a) {i j k : V} (hij_ne : i ≠ j) (hik_ne : i ≠ k)
    (hij : 0 < d i j) (hik : 0 < d i k) (hjk : 0 < d j k) {u : V → ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) :
    let d' := hyperConformalScale u d
    let pij := (1 / (2 * Real.cosh (d' i j / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i j k)
    let pik := (1 / (2 * Real.cosh (d' i k / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i k j)
    HasDerivAt (fun x ↦ hyperTriArea (hyperConformalScale (Function.update u i x) d) i j k)
      ((Real.cosh (d' i j) - 1) * pij + (Real.cosh (d' i k) - 1) * pik) (u i) := by
  intro d' pij pik
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_update_triple_self u hij_ne hik_ne
  have h := hasDerivAt_hyperTriArea_conformalScale hd_symm hij hik hjk
    (by simpa only [Function.update_eq_self] using hadm) h1 h2 h3
  rw [Function.update_eq_self] at h
  exact h.congr_deriv (by dsimp only [pij, pik, d']; ring)

/-- Equivalence between the explicit vertex area-variation weight `hyperAreaWeightA`
(`Eq:A_i_explicit`) and the sum of area partial derivatives `∑_{△ijk ∈ F} ∂Area(△ijk)/∂u_i`
at vertex `i` (`remark: hdarea`). -/
theorem hyperAreaWeightA_eq_sum_area_partials [DecidableEq V] {T : AbstractSimplicialComplex V}
    {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {i : V} {u : V → ℝ} (hadm : IsHyperStarAdmissible T d₀ i u) :
    hyperAreaWeightA T (hyperConformalScale u d₀) i =
      (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
        deriv (fun x ↦ hyperTriArea (hyperConformalScale (Function.update u i x) d₀) i
          p.1.1 p.1.2) (u i) := by
  classical
  let d := hyperConformalScale u d₀
  have hsplit : ∀ j : V,
      (Real.cosh (d i j) - 1) * (1 / (2 * Real.cosh (d i j / 2) ^ 2)) =
        Real.tanh (d i j / 2) ^ 2 := fun j ↦ by
    have hcosh_sub : Real.cosh (d i j) - 1 = 2 * Real.sinh (d i j / 2) ^ 2 := by
      have hc := Real.cosh_two_mul (d i j / 2)
      rw [show 2 * (d i j / 2) = d i j by ring] at hc
      linarith [Real.cosh_sq_sub_sinh_sq (d i j / 2)]
    rw [hcosh_sub, Real.tanh_eq_sinh_div_cosh, div_pow]
    have hc_pos : 0 < Real.cosh (d i j / 2) := Real.cosh_pos _
    field_simp
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  let _ : Fintype {p : V × V // IsTriangle T i p.1 p.2} := (hT.tri_finite i).fintype
  let _ : ∀ j : {j : V // T.oneSkeleton.Adj i j}, Fintype {k : V // IsTriangle T i j.1 k} :=
    fun j ↦ (hT.edge_tri_finite i j.1).fintype
  have hderiv_p : ∀ p : {p : V × V // IsTriangle T i p.1 p.2},
      deriv (fun x ↦ hyperTriArea (hyperConformalScale (Function.update u i x) d₀) i
          p.1.1 p.1.2) (u i) =
        Real.tanh (d i p.1.1 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2) +
          Real.tanh (d i p.1.2 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1) := by
    intro p
    obtain ⟨h1, h2, h3, hadm_p⟩ := (isHyperStarAdmissible_iff.mp hadm) p.1.1 p.1.2 p.2
    have hder := (hasDerivAt_hyperTriArea_update_self hd₀.symm p.2.1 p.2.2.2.1.symm h1 h2 h3
      hadm_p).deriv
    rw [hder]
    change (Real.cosh (d i p.1.1) - 1) *
          ((1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
            Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2)) +
        (Real.cosh (d i p.1.2) - 1) *
          ((1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
            Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1)) = _
    rw [← mul_assoc, hsplit p.1.1, ← mul_assoc, hsplit p.1.2]
  rw [finsum_eq_sum_of_fintype]
  simp_rw [hderiv_p, Finset.sum_add_distrib]
  let eSwap : {p : V × V // IsTriangle T i p.1 p.2} ≃ {p : V × V // IsTriangle T i p.1 p.2} :=
    ⟨fun p ↦ ⟨(p.1.2, p.1.1), p.2.swap_23⟩, fun p ↦ ⟨(p.1.2, p.1.1), p.2.swap_23⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsw : (∑ p : {p : V × V // IsTriangle T i p.1 p.2},
        Real.tanh (d i p.1.2 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1)) =
      ∑ p : {p : V × V // IsTriangle T i p.1 p.2},
        Real.tanh (d i p.1.1 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2) := by
    rw [← Equiv.sum_comp eSwap]; rfl
  rw [hsw, ← two_mul, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  let eSig : {p : V × V // IsTriangle T i p.1 p.2} ≃
      Σ j : {j : V // T.oneSkeleton.Adj i j}, {k : V // IsTriangle T i j.1 k} :=
    ⟨fun p ↦ ⟨⟨p.1.1, p.2.adj_12⟩, ⟨p.1.2, p.2⟩⟩,
     fun q ↦ ⟨(q.1.1, q.2.1), q.2.2⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [hyperAreaWeightA_def, finsum_eq_sum_of_fintype,
    Fintype.sum_equiv eSig
      (fun p ↦ Real.tanh (d i p.1.1 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2))
      (fun q ↦ Real.tanh (d i q.1.1 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i q.1.1 q.2.1))
      (fun _ ↦ rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]

/-- Coordinate partial derivative `∂K_i/∂u_j = hyperCurvatureDeriv T d₀ u i j` of hyperbolic
combinatorial curvature for all `i, j ∈ V` (`remark: hkiujkiui`, `Eq:hvdkdu1`, `Eq:hvdkdu2`). -/
theorem hasDerivAt_hyperCurvature_update [DecidableEq V] {T : AbstractSimplicialComplex V}
    {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {i : V} {u : V → ℝ} (hadm : IsHyperStarAdmissible T d₀ i u) (j : V) :
    HasDerivAt (fun x ↦ hyperCurvature T (hyperConformalScale (Function.update u j x) d₀) i)
      (hyperCurvatureDeriv T d₀ u i j) (u j) := by
  let u' : V → ℝ := fun v ↦ if v = j then 1 else 0
  have hder : ∀ v : V, HasDerivAt (fun x ↦ Function.update u j x v) (u' v) (u j) := fun v ↦ by
    by_cases hv : v = j
    · subst hv; simpa [u'] using hasDerivAt_update_self u v
    · simpa [u', hv] using hasDerivAt_update_of_ne u hv
  have h := hasDerivAt_hyperCurvature_conformalScale' hT hd₀
    (u := fun x ↦ Function.update u j x) (u' := u') (t₀ := u j)
    (by simpa only [Function.update_eq_self] using hadm) (hder i) (fun k _ ↦ hder k)
  rw [Function.update_eq_self] at h
  refine h.congr_deriv ?_
  let _ : Fintype {k : V // T.oneSkeleton.Adj i k} := (hT.adj_finite i).fintype
  rw [finsum_eq_sum_of_fintype]
  by_cases hji : j = i
  · subst hji
    have hsum0 : (∑ k : {k : V // T.oneSkeleton.Adj j k},
        hyperCurvatureDeriv T d₀ u j k.1 * u' k.1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [u', k.2.ne.symm]
    rw [hsum0]; simp [u']
  · by_cases hadj : T.oneSkeleton.Adj i j
    · have hsum_j : (∑ k : {k : V // T.oneSkeleton.Adj i k},
          hyperCurvatureDeriv T d₀ u i k.1 * u' k.1) = hyperCurvatureDeriv T d₀ u i j := by
        rw [Finset.sum_eq_single ⟨j, hadj⟩]
        · simp [u']
        · intro k _ hk
          have hkj : k.1 ≠ j := fun h' ↦ hk (Subtype.ext h')
          simp [u', hkj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum_j]; simp [u', Ne.symm hji]
    · have hsum0 : (∑ k : {k : V // T.oneSkeleton.Adj i k},
          hyperCurvatureDeriv T d₀ u i k.1 * u' k.1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hkj : k.1 ≠ j := fun h' ↦ hadj (h' ▸ k.2)
          simp [u', hkj]
      rw [hsum0, hyperCurvatureDeriv_eq_zero_of_ne_not_adj T d₀ u hji hadj]
      simp [u', Ne.symm hji]

/-! ### 3. Surface-Independent Single-Triangle Hyperbolic Stability (`lem: hvac`) -/

/-- Surface-independent three-edge formulation of hyperbolic vertex-scaling angle stability
(`lem: hvac`): for positive side lengths `(a, b, c)` satisfying strict triangle inequalities and
hyperbolic interior angles at least `ε > 0`, scaling by `(u₀, u₁, u₂)` with
`|u₀|, |u₁|, |u₂| ≤ hyperDelta0 ε` preserves all three strict triangle inequalities and perturbs
each hyperbolic interior angle by at most `ε / 2`. -/
theorem hyper_single_triangle_stability {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a < b + c) (hbca : b < c + a) (hcab : c < a + b) {ε : ℝ} (hε : 0 < ε)
    (hθa : ε ≤ Real.arccos ((Real.cosh c * Real.cosh b - Real.cosh a) /
      (Real.sinh c * Real.sinh b)))
    (hθb : ε ≤ Real.arccos ((Real.cosh a * Real.cosh c - Real.cosh b) /
      (Real.sinh a * Real.sinh c)))
    (hθc : ε ≤ Real.arccos ((Real.cosh b * Real.cosh a - Real.cosh c) /
      (Real.sinh b * Real.sinh a)))
    {u₀ u₁ u₂ : ℝ} (hu₀ : |u₀| ≤ hyperDelta0 ε) (hu₁ : |u₁| ≤ hyperDelta0 ε)
    (hu₂ : |u₂| ≤ hyperDelta0 ε) :
    let a' := 2 * Real.arsinh (Real.exp ((u₁ + u₂) / 2) * Real.sinh (a / 2))
    let b' := 2 * Real.arsinh (Real.exp ((u₀ + u₂) / 2) * Real.sinh (b / 2))
    let c' := 2 * Real.arsinh (Real.exp ((u₀ + u₁) / 2) * Real.sinh (c / 2))
    (a' < b' + c' ∧ b' < c' + a' ∧ c' < a' + b') ∧
      |Real.arccos ((Real.cosh c' * Real.cosh b' - Real.cosh a') /
          (Real.sinh c' * Real.sinh b')) -
        Real.arccos ((Real.cosh c * Real.cosh b - Real.cosh a) /
          (Real.sinh c * Real.sinh b))| ≤ ε / 2 ∧
      |Real.arccos ((Real.cosh a' * Real.cosh c' - Real.cosh b') /
          (Real.sinh a' * Real.sinh c')) -
        Real.arccos ((Real.cosh a * Real.cosh c - Real.cosh b) /
          (Real.sinh a * Real.sinh c))| ≤ ε / 2 ∧
      |Real.arccos ((Real.cosh b' * Real.cosh a' - Real.cosh c') /
          (Real.sinh b' * Real.sinh a')) -
        Real.arccos ((Real.cosh b * Real.cosh a - Real.cosh c) /
          (Real.sinh b * Real.sinh a))| ≤ ε / 2 := by
  let d₀ : Fin 3 → Fin 3 → ℝ := fun p q ↦
    match p.1, q.1 with
    | 0, 1 | 1, 0 => c
    | 0, 2 | 2, 0 => b
    | _, _ => a
  let u : Fin 3 → ℝ := fun p ↦ if p = 0 then u₀ else if p = 1 then u₁ else u₂
  have hd₀ : IsPHMetric diskSingleTriangle d₀ := by
    rw [isPHMetric_iff]
    refine ⟨fun p q ↦ ?_, fun p q _ ↦ ?_, fun p q r htr ↦ ?_⟩
    · fin_cases p <;> fin_cases q <;> rfl
    · fin_cases p <;> fin_cases q <;> assumption
    · rw [isTriangle_iff] at htr
      rcases htr with ⟨hpq, hqr, hrp, _⟩
      have habc' : a < c + b := by linarith
      have hbca' : b < a + c := by linarith
      have hcab' : c < b + a := by linarith
      fin_cases p <;> fin_cases q <;> fin_cases r <;>
        first
        | exact absurd rfl hpq
        | exact absurd rfl hqr
        | exact absurd rfl hrp
        | exact habc
        | exact habc'
        | exact hbca
        | exact hbca'
        | exact hcab
        | exact hcab'
  have htri : IsTriangle diskSingleTriangle 0 1 2 := by
    rw [isTriangle_iff]
    change 0 ≠ 1 ∧ 1 ≠ 2 ∧ 2 ≠ 0 ∧ ({0, 1, 2} : Finset (Fin 3)) ∈ diskSingleTriangle.faces
    rw [diskSingleTriangle_def]
    decide
  have h01 : d₀ 0 1 = c := rfl
  have h10 : d₀ 1 0 = c := rfl
  have h02 : d₀ 0 2 = b := rfl
  have h20 : d₀ 2 0 = b := rfl
  have h12 : d₀ 1 2 = a := rfl
  have h21 : d₀ 2 1 = a := rfl
  have hu0 : u 0 = u₀ := rfl
  have hu1 : u 1 = u₁ := rfl
  have hu2 : u 2 = u₂ := rfl
  have hθ0 : ε ≤ hyperTriAngle d₀ 0 1 2 := by
    rw [hyperTriAngle_def, hyperTriCosAngle_def, h01, h02, h12]; exact hθa
  have hθ1 : ε ≤ hyperTriAngle d₀ 1 2 0 := by
    rw [hyperTriAngle_def, hyperTriCosAngle_def, h12, h10, h20]; exact hθb
  have hθ2 : ε ≤ hyperTriAngle d₀ 2 0 1 := by
    rw [hyperTriAngle_def, hyperTriCosAngle_def, h20, h21, h01]; exact hθc
  have hstab := hyperTriangle_vertexScaling_stability hd₀ htri hε hθ0 hθ1 hθ2
    (u := u) (by simpa [hu0] using hu₀) (by simpa [hu1] using hu₁) (by simpa [hu2] using hu₂)
  dsimp only
  have hs01 : hyperConformalScale u d₀ 0 1 =
      2 * Real.arsinh (Real.exp ((u₀ + u₁) / 2) * Real.sinh (c / 2)) := by
    rw [hyperConformalScale_apply, hu0, hu1, h01]
  have hs10 : hyperConformalScale u d₀ 1 0 =
      2 * Real.arsinh (Real.exp ((u₀ + u₁) / 2) * Real.sinh (c / 2)) := by
    rw [hyperConformalScale_apply, hu1, hu0, h10, add_comm]
  have hs02 : hyperConformalScale u d₀ 0 2 =
      2 * Real.arsinh (Real.exp ((u₀ + u₂) / 2) * Real.sinh (b / 2)) := by
    rw [hyperConformalScale_apply, hu0, hu2, h02]
  have hs20 : hyperConformalScale u d₀ 2 0 =
      2 * Real.arsinh (Real.exp ((u₀ + u₂) / 2) * Real.sinh (b / 2)) := by
    rw [hyperConformalScale_apply, hu2, hu0, h20, add_comm]
  have hs12 : hyperConformalScale u d₀ 1 2 =
      2 * Real.arsinh (Real.exp ((u₁ + u₂) / 2) * Real.sinh (a / 2)) := by
    rw [hyperConformalScale_apply, hu1, hu2, h12]
  have hs21 : hyperConformalScale u d₀ 2 1 =
      2 * Real.arsinh (Real.exp ((u₁ + u₂) / 2) * Real.sinh (a / 2)) := by
    rw [hyperConformalScale_apply, hu2, hu1, h21, add_comm]
  rcases hstab with ⟨ht1, ht2, ht3, ha1, ha2, ha3⟩
  rw [hs12, hs01, hs02] at ht1
  rw [hs02, hs01, hs12] at ht2
  rw [hs01, hs12, hs02] at ht3
  rw [hyperTriAngle_def, hyperTriAngle_def, hyperTriCosAngle_def, hyperTriCosAngle_def,
    hs01, hs02, hs12, h01, h02, h12] at ha1
  rw [hyperTriAngle_def, hyperTriAngle_def, hyperTriCosAngle_def, hyperTriCosAngle_def,
    hs12, hs10, hs20, h12, h10, h20] at ha2
  rw [hyperTriAngle_def, hyperTriAngle_def, hyperTriCosAngle_def, hyperTriCosAngle_def,
    hs20, hs21, hs01, h20, h21, h01] at ha3
  exact ⟨⟨by linarith, by linarith, by linarith⟩, ha1, ha2, ha3⟩

end PartialDerivativesSection

end Papers.arxiv_2610_25745
