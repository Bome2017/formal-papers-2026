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

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2606_26129.Defs
public import Papers.arxiv_2606_26129.StrataAndPairs
public import Papers.arxiv_2606_26129.TripleAndCycles

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hermitian Triangle Trigonometry for `CH^2`

Formalizes Section 10 over general fields with involution `(K, *)` and complex signature `(2, 1)`
Hermitian spaces:
- Normalized invariants `triangleOmega` (`Ω₁₂₃`), `triangleTheta` (`Θ₁₂₃`),
  `hermitian_triangle_constraint`, modulus identity, and orientation-reversal extremes.
- Vertex polar spread `vertexSpread` (`s₂`), `cofactorPolar` via `Matrix.adjugate`,
  `eq_smul_cofactorPolar`, and `vertexSpread_cofactor_formula`.
- Cross laws (`hermitian_cross_law_cleared`, `hermitian_cross_law`), `hermitian_pythagoras`,
  spread numerators `spreadNum1`/`2`/`3`, `cyclic_hermitian_spread_law`, and cyclic Pythagoras.
- Ideal boundary triangles (`IsIdealTriangle`, `ideal_triangle_gramDet3`,
  `ideal_triangle_chain_test`), chain triangles (`chain_triangle_constraint`,
  `chain_triangle_cyclic_spread_law`), and `chain_tangency_discriminator`.
- Typed mixed triangle projective descent (`form_eq_zero_smul_iff`, `projOrth`,
  `projNormalizedTriplePhase`, `mixed_triangle_projective_descent`).
-/

namespace Papers.arxiv_2606_26129

public section

section NormalizedTriangleInvariants

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

/-- Normalized Hermitian triangle phase invariant `Ω₁₂₃ = (h₁₂ h₂₃ h₃₁) / (a₁ a₂ a₃)`. -/
def triangleOmega (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) : K := tripleCycle h z₁ z₂ z₃
theorem triangleOmega_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    triangleOmega h z₁ z₂ z₃ = tripleCycle h z₁ z₂ z₃ := by rfl
theorem triangleOmega_eq (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    triangleOmega h z₁ z₂ z₃ = (h z₁ z₂ * h z₂ z₃ * h z₃ z₁) / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) := by
  rw [triangleOmega_def, tripleCycle_def]

/-- Realized triangle phase trace `Θ₁₂₃ = Ω₁₂₃ + star Ω₁₂₃`. -/
def triangleTheta (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) : K :=
  triangleOmega h z₁ z₂ z₃ + star (triangleOmega h z₁ z₂ z₃)
theorem triangleTheta_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    triangleTheta h z₁ z₂ z₃ = triangleOmega h z₁ z₂ z₃ + star (triangleOmega h z₁ z₂ z₃) := by rfl

theorem triangleOmega_smul (h : V →ₗ[K] V →ₗ⋆[K] K) {l₁ l₂ l₃ : K}
    (h₁ : scalarNorm l₁ ≠ 0) (h₂ : scalarNorm l₂ ≠ 0) (h₃ : scalarNorm l₃ ≠ 0) (z₁ z₂ z₃ : V) :
    triangleOmega h (l₁ • z₁) (l₂ • z₂) (l₃ • z₃) = triangleOmega h z₁ z₂ z₃ := by
  rw [triangleOmega_def, triangleOmega_def, tripleCycle_smul h h₁ h₂ h₃]
theorem triangleTheta_smul (h : V →ₗ[K] V →ₗ⋆[K] K) {l₁ l₂ l₃ : K}
    (h₁ : scalarNorm l₁ ≠ 0) (h₂ : scalarNorm l₂ ≠ 0) (h₃ : scalarNorm l₃ ≠ 0) (z₁ z₂ z₃ : V) :
    triangleTheta h (l₁ • z₁) (l₂ • z₂) (l₃ • z₃) = triangleTheta h z₁ z₂ z₃ := by
  rw [triangleTheta_def, triangleTheta_def, triangleOmega_smul h h₁ h₂ h₃]
theorem triangleOmega_cycle (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    triangleOmega h z₁ z₂ z₃ = triangleOmega h z₂ z₃ z₁ := by
  rw [triangleOmega_eq, triangleOmega_eq]; ring
theorem triangleOmega_reverse {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (z₁ z₂ z₃ : V) :
    triangleOmega h z₁ z₃ z₂ = star (triangleOmega h z₁ z₂ z₃) := by
  rw [triangleOmega_eq, triangleOmega_eq, star_div₀, star_mul, star_mul, star_mul, star_mul,
    hh.star_apply, hh.star_apply, hh.star_apply, hh.self_star, hh.self_star, hh.self_star]
  congr 1 <;> ring
theorem triangleTheta_cycle (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    triangleTheta h z₁ z₂ z₃ = triangleTheta h z₂ z₃ z₁ := by
  rw [triangleTheta_def, triangleTheta_def, triangleOmega_cycle]
theorem triangleTheta_reverse {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (z₁ z₂ z₃ : V) :
    triangleTheta h z₁ z₃ z₂ = triangleTheta h z₁ z₂ z₃ := by
  rw [triangleTheta_def, triangleTheta_def, triangleOmega_reverse hh, star_star, add_comm]
theorem gramDet3_cycle {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (z₁ z₂ z₃ : V) :
    gramDet3 h z₁ z₂ z₃ = gramDet3 h z₂ z₃ z₁ := by
  rw [gramDet3_eq_three_point_identity hh, gramDet3_eq_three_point_identity hh]
  rw [show h z₁ z₂ * h z₂ z₃ * h z₃ z₁ = h z₂ z₃ * h z₃ z₁ * h z₁ z₂ by ring]; ring

/-- Hermitian triangle constraint and modulus identity over any field with involution:
`D₁₂₃ / (a₁ a₂ a₃) = q₁₂ + q₂₃ + q₃₁ - 2 + Θ₁₂₃` and
`Ω₁₂₃ * star Ω₁₂₃ = (1 - q₁₂) (1 - q₂₃) (1 - q₃₁)`. -/
theorem hermitian_triangle_constraint {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ : V} (h₁ : h z₁ z₁ ≠ 0) (h₂ : h z₂ z₂ ≠ 0) (h₃ : h z₃ z₃ ≠ 0) :
    gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) =
        quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 + triangleTheta h z₁ z₂ z₃ ∧
      triangleOmega h z₁ z₂ z₃ * star (triangleOmega h z₁ z₂ z₃) =
        (1 - quadrance h z₁ z₂) * (1 - quadrance h z₂ z₃) * (1 - quadrance h z₃ z₁) := by
  have hpq (u v : V) : pairCycle h u v = 1 - quadrance h u v := by
    rw [pairCycle_eq_pairInv, quadrance_def]; ring
  exact ⟨by rw [gramDet3_div_eq_cycles hh h₁ h₂ h₃, triangleTheta_def, triangleOmega_def,
      hpq z₁ z₂, hpq z₂ z₃, hpq z₃ z₁]; ring,
    by rw [triangleOmega_def, tripleCycle_mul_star hh h₁ h₂ h₃, hpq z₁ z₂, hpq z₂ z₃, hpq z₃ z₁]⟩

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem triangleTheta_eq_two_re (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z₁ z₂ z₃ : W) :
    triangleTheta h z₁ z₂ z₃ = ((2 * (triangleOmega h z₁ z₂ z₃).re : ℝ) : ℂ) := by
  rw [triangleTheta_def, Complex.star_def, Complex.add_conj]
theorem triangleOmega_norm_sq {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ : W} (h₁ : h z₁ z₁ ≠ 0) (h₂ : h z₂ z₂ ≠ 0) (h₃ : h z₃ z₃ ≠ 0) :
    ((‖triangleOmega h z₁ z₂ z₃‖ ^ 2 : ℝ) : ℂ) =
      (1 - quadrance h z₁ z₂) * (1 - quadrance h z₂ z₃) * (1 - quadrance h z₃ z₁) := by
  rw [← (hermitian_triangle_constraint hh h₁ h₂ h₃).2, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
theorem triangleOmega_reverse_eq_self_iff {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    (z₁ z₂ z₃ : W) :
    triangleOmega h z₁ z₃ z₂ = triangleOmega h z₁ z₂ z₃ ↔ (triangleOmega h z₁ z₂ z₃).im = 0 := by
  rw [triangleOmega_reverse hh, Complex.star_def, Complex.conj_eq_iff_im]
theorem triangleTheta_eq_zero_iff_re_zero (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z₁ z₂ z₃ : W) :
    triangleTheta h z₁ z₂ z₃ = 0 ↔ (triangleOmega h z₁ z₂ z₃).re = 0 := by
  rw [triangleTheta_eq_two_re, Complex.ofReal_eq_zero]; simp

end NormalizedTriangleInvariants

section VertexSpreadAndCrossLaw

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

/-- Vertex polar spread `s₂ = q_H([p₃], [p₁])` associated to two side polars meeting at a vertex.
-/
def vertexSpread (h : V →ₗ[K] V →ₗ⋆[K] K) (p q : V) : K := quadrance h p q
theorem vertexSpread_def (h : V →ₗ[K] V →ₗ⋆[K] K) (p q : V) :
    vertexSpread h p q = quadrance h p q := by rfl
theorem vertexSpread_smul (h : V →ₗ[K] V →ₗ⋆[K] K) {lam mu : K}
    (hlam : scalarNorm lam ≠ 0) (hmu : scalarNorm mu ≠ 0) (p q : V) :
    vertexSpread h (lam • p) (mu • q) = vertexSpread h p q := by
  rw [vertexSpread_def, vertexSpread_def, quadrance_smul h hlam hmu]
theorem vertexSpread_eq_one_iff_orth {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {p q : V} (hp : h p p ≠ 0) (hq : h q q ≠ 0) : vertexSpread h p q = 1 ↔ h p q = 0 := by
  rw [vertexSpread_def, quadrance_def, sub_eq_self, pairInv_def, div_eq_zero_iff, mul_eq_zero,
    hh.eq_zero_comm (z := p) (w := q), or_self]
  exact ⟨fun hd => hd.resolve_right (mul_ne_zero hp hq), Or.inl⟩

/-- Explicit cofactor side polar opposite vertex `i : Fin 3`, built from the `i`-th row of
`adjugate (gramMatrix3 h z₁ z₂ z₃)`. -/
def cofactorPolar (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) (i : Fin 3) : V :=
  ∑ k : Fin 3, (gramMatrix3 h z₁ z₂ z₃).adjugate i k • ![z₁, z₂, z₃] k
theorem cofactorPolar_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) (i : Fin 3) :
    cofactorPolar h z₁ z₂ z₃ i =
      ∑ k : Fin 3, (gramMatrix3 h z₁ z₂ z₃).adjugate i k • ![z₁, z₂, z₃] k := by rfl
theorem cofactorPolar_mem_span (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) (i : Fin 3) :
    cofactorPolar h z₁ z₂ z₃ i ∈ Submodule.span K ({z₁, z₂, z₃} : Set V) := by
  rw [cofactorPolar_def]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (by fin_cases k <;> simp))

theorem cofactorPolar_pair_vertex (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) (i j : Fin 3) :
    h (cofactorPolar h z₁ z₂ z₃ i) (![z₁, z₂, z₃] j) =
      if i = j then gramDet3 h z₁ z₂ z₃ else 0 := by
  rw [cofactorPolar_def, map_sum, LinearMap.sum_apply,
    show (∑ k : Fin 3, h ((gramMatrix3 h z₁ z₂ z₃).adjugate i k • ![z₁, z₂, z₃] k)
      (![z₁, z₂, z₃] j)) = ((gramMatrix3 h z₁ z₂ z₃).adjugate * gramMatrix3 h z₁ z₂ z₃) i j by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by
        rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, gramMatrix3_apply],
    Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, gramDet3_def]
  split_ifs <;> simp

theorem cofactorPolar_pair_cofactorPolar (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) (i j : Fin 3) :
    h (cofactorPolar h z₁ z₂ z₃ i) (cofactorPolar h z₁ z₂ z₃ j) =
      star ((gramMatrix3 h z₁ z₂ z₃).adjugate j i) * gramDet3 h z₁ z₂ z₃ := by
  conv_lhs => rw [cofactorPolar_def h z₁ z₂ z₃ j]
  rw [map_sum]
  simp_rw [map_smulₛₗ, smul_eq_mul, cofactorPolar_pair_vertex, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]; rfl

private theorem adjugate_gramMatrix3_two_two (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    (gramMatrix3 h z₁ z₂ z₃).adjugate 2 2 = gramDet2 h z₁ z₂ := by
  rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply, gramDet2_def]
private theorem adjugate_gramMatrix3_zero_zero (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    (gramMatrix3 h z₁ z₂ z₃).adjugate 0 0 = gramDet2 h z₂ z₃ := by
  rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply, gramDet2_def]
private theorem adjugate_gramMatrix3_zero_two (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    (gramMatrix3 h z₁ z₂ z₃).adjugate 0 2 = h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃ := by
  rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply]; ring
private theorem adjugate_gramMatrix3_two_zero (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    (gramMatrix3 h z₁ z₂ z₃).adjugate 2 0 = h z₂ z₁ * h z₃ z₂ - h z₂ z₂ * h z₃ z₁ := by
  rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply]
private theorem star_gramDet2 {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (z w : V) :
    star (gramDet2 h z w) = gramDet2 h z w := by
  rw [gramDet2_def, star_sub, star_mul, star_mul, hh.self_star, hh.self_star, hh.star_apply,
    hh.star_apply]; ring

private theorem linearIndependent_of_gramDet3_ne_zero (h : V →ₗ[K] V →ₗ⋆[K] K) {z₁ z₂ z₃ : V}
    (hd : gramDet3 h z₁ z₂ z₃ ≠ 0) : LinearIndependent K ![z₁, z₂, z₃] := by
  rw [Fintype.linearIndependent_iff]; intro c hc k; set G := gramMatrix3 h z₁ z₂ z₃
  have hrow (j : Fin 3) : ∑ i : Fin 3, c i * G i j = 0 := by
    have h0 : h (∑ i : Fin 3, c i • ![z₁, z₂, z₃] i) (![z₁, z₂, z₃] j) = 0 := by rw [hc]; simp
    simpa [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      G, gramMatrix3_apply] using h0
  have hmul : G.det * c k = 0 := calc
    G.det * c k = ∑ i : Fin 3, c i * (G * G.adjugate) i k := by
      rw [Matrix.mul_adjugate]; simp [Matrix.smul_apply, Matrix.one_apply, mul_comm]
    _ = ∑ j : Fin 3, (∑ i : Fin 3, c i * G i j) * G.adjugate j k := by
      simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    _ = 0 := by simp [hrow]
  exact (mul_eq_zero.mp hmul).resolve_left (by rwa [← gramDet3_def])

private theorem set_triple_eq_range {α : Type*} (z₁ z₂ z₃ : α) :
    ({z₁, z₂, z₃} : Set α) = Set.range ![z₁, z₂, z₃] := by
  ext x; exact ⟨by rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩],
    by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩

omit [StarRing K] in
private theorem mem_span_triple_iff {z₁ z₂ z₃ p : V} :
    p ∈ Submodule.span K ({z₁, z₂, z₃} : Set V) ↔
      ∃ c : Fin 3 → K, p = ∑ i : Fin 3, c i • ![z₁, z₂, z₃] i := by
  rw [set_triple_eq_range, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

/-- Any vector in `span {z₁, z₂, z₃}` orthogonal to two vertices is a scalar multiple of the
corresponding `cofactorPolar`. -/
theorem eq_smul_cofactorPolar {h : V →ₗ[K] V →ₗ⋆[K] K} {z₁ z₂ z₃ p : V} (i : Fin 3)
    (hd : gramDet3 h z₁ z₂ z₃ ≠ 0) (hp_span : p ∈ Submodule.span K ({z₁, z₂, z₃} : Set V))
    (horth : ∀ j : Fin 3, j ≠ i → h p (![z₁, z₂, z₃] j) = 0) :
    p = (h p (![z₁, z₂, z₃] i) / gramDet3 h z₁ z₂ z₃) • cofactorPolar h z₁ z₂ z₃ i := by
  rcases mem_span_triple_iff.mp hp_span with ⟨c, rfl⟩; set G := gramMatrix3 h z₁ z₂ z₃
  have hGdet : G.det ≠ 0 := by rwa [← gramDet3_def]
  have hrow (j : Fin 3) : ∑ m : Fin 3, c m * G m j =
      if j = i then h (∑ m : Fin 3, c m • ![z₁, z₂, z₃] m) (![z₁, z₂, z₃] i) else 0 := by
    rw [show ∑ m : Fin 3, c m * G m j = h (∑ m : Fin 3, c m • ![z₁, z₂, z₃] m) (![z₁, z₂, z₃] j)
      by simp [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, G,
        gramMatrix3_apply]]
    split_ifs with hji
    · subst hji; rfl
    · exact horth j hji
  have hcoeff (k : Fin 3) : c k =
      (h (∑ m : Fin 3, c m • ![z₁, z₂, z₃] m) (![z₁, z₂, z₃] i) / G.det) * G.adjugate i k := by
    have hmul : G.det * c k =
        h (∑ m : Fin 3, c m • ![z₁, z₂, z₃] m) (![z₁, z₂, z₃] i) * G.adjugate i k := calc
      G.det * c k = ∑ m : Fin 3, c m * (G * G.adjugate) m k := by
        rw [Matrix.mul_adjugate]; simp [Matrix.smul_apply, Matrix.one_apply, mul_comm]
      _ = ∑ j : Fin 3, (∑ m : Fin 3, c m * G m j) * G.adjugate j k := by
        simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      _ = _ := by simp [hrow]
    have hdiv := congrArg (· / G.det) hmul
    rwa [mul_div_cancel_left₀ _ hGdet, mul_div_right_comm] at hdiv
  rw [cofactorPolar_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, gramDet3_def, hcoeff k]

/-- Vertex spread cofactor formula over any field with involution `(K, *)`: for nondegenerate
`z₁, z₂, z₃` (`D₁₂₃ ≠ 0`, `Δ₁₂ ≠ 0`, `Δ₂₃ ≠ 0`) and nonzero side polars
`p₃, p₁ ∈ span {z₁, z₂, z₃}`, both polars are non-null and
`1 - s₂ = ((h₁₂ h₂₃ - a₂ h₁₃) * star (h₁₂ h₂₃ - a₂ h₁₃)) / (Δ₁₂ Δ₂₃)`. -/
theorem vertexSpread_cofactor_formula {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ p₃ p₁ : V} (hd : gramDet3 h z₁ z₂ z₃ ≠ 0)
    (h12 : gramDet2 h z₁ z₂ ≠ 0) (h23 : gramDet2 h z₂ z₃ ≠ 0)
    (hp₃_ne : p₃ ≠ 0) (hp₃_span : p₃ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V))
    (hp₃_1 : h p₃ z₁ = 0) (hp₃_2 : h p₃ z₂ = 0)
    (hp₁_ne : p₁ ≠ 0) (hp₁_span : p₁ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V))
    (hp₁_2 : h p₁ z₂ = 0) (hp₁_3 : h p₁ z₃ = 0) :
    h p₃ p₃ ≠ 0 ∧ h p₁ p₁ ≠ 0 ∧ 1 - vertexSpread h p₃ p₁ =
      ((h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃) * star (h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃)) /
        (gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃) := by
  set c₃ := cofactorPolar h z₁ z₂ z₃ 2; set c₁ := cofactorPolar h z₁ z₂ z₃ 0
  set l₃ := h p₃ z₃ / gramDet3 h z₁ z₂ z₃; set l₁ := h p₁ z₁ / gramDet3 h z₁ z₂ z₃
  have hp₃_eq : p₃ = l₃ • c₃ := by
    simpa [c₃, l₃] using eq_smul_cofactorPolar 2 hd hp₃_span (fun j hj => by
      fin_cases j; exacts [hp₃_1, hp₃_2, (hj rfl).elim])
  have hp₁_eq : p₁ = l₁ • c₁ := by
    simpa [c₁, l₁] using eq_smul_cofactorPolar 0 hd hp₁_span (fun j hj => by
      fin_cases j; exacts [(hj rfl).elim, hp₁_2, hp₁_3])
  have hl₃ : scalarNorm l₃ ≠ 0 :=
    (scalarNorm_ne_zero_iff l₃).mpr fun h0 => hp₃_ne (by rw [hp₃_eq, h0, zero_smul])
  have hl₁ : scalarNorm l₁ ≠ 0 :=
    (scalarNorm_ne_zero_iff l₁).mpr fun h0 => hp₁_ne (by rw [hp₁_eq, h0, zero_smul])
  have hc₃₃ : h c₃ c₃ = gramDet2 h z₁ z₂ * gramDet3 h z₁ z₂ z₃ := by
    rw [cofactorPolar_pair_cofactorPolar, adjugate_gramMatrix3_two_two, star_gramDet2 hh]
  have hc₁₁ : h c₁ c₁ = gramDet2 h z₂ z₃ * gramDet3 h z₁ z₂ z₃ := by
    rw [cofactorPolar_pair_cofactorPolar, adjugate_gramMatrix3_zero_zero, star_gramDet2 hh]
  have hc₃₁ : h c₃ c₁ = star (h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃) * gramDet3 h z₁ z₂ z₃ := by
    rw [cofactorPolar_pair_cofactorPolar, adjugate_gramMatrix3_zero_two]
  have hc₁₃ : h c₁ c₃ = (h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃) * gramDet3 h z₁ z₂ z₃ := by
    rw [cofactorPolar_pair_cofactorPolar, adjugate_gramMatrix3_two_zero, star_sub, star_mul,
      star_mul, hh.star_apply, hh.star_apply, hh.self_star, hh.star_apply]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hp₃_eq, form_smul_smul, ← scalarNorm_def, hc₃₃]; exact mul_ne_zero hl₃ (mul_ne_zero h12 hd)
  · rw [hp₁_eq, form_smul_smul, ← scalarNorm_def, hc₁₁]; exact mul_ne_zero hl₁ (mul_ne_zero h23 hd)
  · rw [hp₃_eq, hp₁_eq, vertexSpread_smul h hl₃ hl₁, vertexSpread_def, quadrance_def,
      sub_sub_cancel, pairInv_def, hc₃₁, hc₁₃, hc₃₃, hc₁₁]
    have hden : gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ ≠ 0 := mul_ne_zero h12 h23
    field_simp [hd, h12, h23, hden]

/-- Spread numerator `Σ₁ = Δ₃₁ Δ₁₂ - (h₃₁ h₁₂ - a₁ h₃₂) star(h₃₁ h₁₂ - a₁ h₃₂)` at vertex `z₁`. -/
def spreadNum1 (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) : K :=
  gramDet2 h z₃ z₁ * gramDet2 h z₁ z₂ -
    (h z₃ z₁ * h z₁ z₂ - h z₁ z₁ * h z₃ z₂) * star (h z₃ z₁ * h z₁ z₂ - h z₁ z₁ * h z₃ z₂)

/-- Spread numerator `Σ₂ = Δ₁₂ Δ₂₃ - (h₁₂ h₂₃ - a₂ h₁₃) star(h₁₂ h₂₃ - a₂ h₁₃)` at vertex `z₂`. -/
def spreadNum2 (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) : K :=
  gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ -
    (h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃) * star (h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃)

/-- Spread numerator `Σ₃ = Δ₂₃ Δ₃₁ - (h₂₃ h₃₁ - a₃ h₂₁) star(h₂₃ h₃₁ - a₃ h₂₁)` at vertex `z₃`. -/
def spreadNum3 (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) : K :=
  gramDet2 h z₂ z₃ * gramDet2 h z₃ z₁ -
    (h z₂ z₃ * h z₃ z₁ - h z₃ z₃ * h z₂ z₁) * star (h z₂ z₃ * h z₃ z₁ - h z₃ z₃ * h z₂ z₁)

theorem spreadNum1_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    spreadNum1 h z₁ z₂ z₃ = gramDet2 h z₃ z₁ * gramDet2 h z₁ z₂ -
      (h z₃ z₁ * h z₁ z₂ - h z₁ z₁ * h z₃ z₂) *
        star (h z₃ z₁ * h z₁ z₂ - h z₁ z₁ * h z₃ z₂) := by rfl
theorem spreadNum2_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    spreadNum2 h z₁ z₂ z₃ = gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ -
      (h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃) *
        star (h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃) := by rfl
theorem spreadNum3_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    spreadNum3 h z₁ z₂ z₃ = gramDet2 h z₂ z₃ * gramDet2 h z₃ z₁ -
      (h z₂ z₃ * h z₃ z₁ - h z₃ z₃ * h z₂ z₁) *
        star (h z₂ z₃ * h z₃ z₁ - h z₃ z₃ * h z₂ z₁) := by rfl

/-- Polynomial spread-numerator identities `Σᵢ = aᵢ D₁₂₃` over any field with involution. -/
theorem spreadNum2_eq {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (z₁ z₂ z₃ : V) :
    spreadNum2 h z₁ z₂ z₃ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃ := by
  rw [spreadNum2_def, gramDet2_def, gramDet2_def, gramDet3_eq_three_point_identity hh]
  simp only [star_sub, star_mul, hh.star_apply]; ring
theorem spreadNum1_eq {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (z₁ z₂ z₃ : V) :
    spreadNum1 h z₁ z₂ z₃ = h z₁ z₁ * gramDet3 h z₁ z₂ z₃ := by
  rw [gramDet3_cycle hh z₁ z₂ z₃, gramDet3_cycle hh z₂ z₃ z₁, ← spreadNum2_eq hh z₃ z₁ z₂,
    spreadNum1_def, spreadNum2_def]
theorem spreadNum3_eq {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (z₁ z₂ z₃ : V) :
    spreadNum3 h z₁ z₂ z₃ = h z₃ z₃ * gramDet3 h z₁ z₂ z₃ := by
  rw [gramDet3_cycle hh z₁ z₂ z₃, ← spreadNum2_eq hh z₂ z₃ z₁, spreadNum3_def, spreadNum2_def]

/-- Hermitian cross law (denominator-cleared form) over any field with involution:
`Δ₁₂ Δ₂₃ s₂ = a₂ D₁₂₃`. -/
theorem hermitian_cross_law_cleared {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ p₃ p₁ : V} (hd : gramDet3 h z₁ z₂ z₃ ≠ 0) (h12 : gramDet2 h z₁ z₂ ≠ 0)
    (h23 : gramDet2 h z₂ z₃ ≠ 0) (hp₃_ne : p₃ ≠ 0)
    (hp₃_span : p₃ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₃_1 : h p₃ z₁ = 0)
    (hp₃_2 : h p₃ z₂ = 0) (hp₁_ne : p₁ ≠ 0)
    (hp₁_span : p₁ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₁_2 : h p₁ z₂ = 0)
    (hp₁_3 : h p₁ z₃ = 0) :
    gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ * vertexSpread h p₃ p₁ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃ := by
  have hcof := (vertexSpread_cofactor_formula hh hd h12 h23 hp₃_ne hp₃_span hp₃_1 hp₃_2
    hp₁_ne hp₁_span hp₁_2 hp₁_3).2.2
  have hden : gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ ≠ 0 := mul_ne_zero h12 h23
  rw [show vertexSpread h p₃ p₁ = spreadNum2 h z₁ z₂ z₃ / (gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃) by
    rw [spreadNum2_def, show vertexSpread h p₃ p₁ = 1 - (1 - vertexSpread h p₃ p₁) by ring, hcof]
    field_simp [hden], mul_div_cancel₀ _ hden, spreadNum2_eq hh]

/-- Hermitian cross law (normalized form) over any field with involution:
`q₁₂ q₂₃ s₂ = D₁₂₃ / (a₁ a₂ a₃) = q₁₂ + q₂₃ + q₃₁ - 2 + Θ₁₂₃`. -/
theorem hermitian_cross_law {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ p₃ p₁ : V} (ha₁ : h z₁ z₁ ≠ 0) (ha₂ : h z₂ z₂ ≠ 0) (ha₃ : h z₃ z₃ ≠ 0)
    (hd : gramDet3 h z₁ z₂ z₃ ≠ 0) (h12 : gramDet2 h z₁ z₂ ≠ 0) (h23 : gramDet2 h z₂ z₃ ≠ 0)
    (hp₃_ne : p₃ ≠ 0) (hp₃_span : p₃ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V))
    (hp₃_1 : h p₃ z₁ = 0) (hp₃_2 : h p₃ z₂ = 0) (hp₁_ne : p₁ ≠ 0)
    (hp₁_span : p₁ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₁_2 : h p₁ z₂ = 0)
    (hp₁_3 : h p₁ z₃ = 0) :
    quadrance h z₁ z₂ * quadrance h z₂ z₃ * vertexSpread h p₃ p₁ =
        gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) ∧
      quadrance h z₁ z₂ * quadrance h z₂ z₃ * vertexSpread h p₃ p₁ =
        quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 + triangleTheta h z₁ z₂ z₃ :=
  by
  have h1 : quadrance h z₁ z₂ * quadrance h z₂ z₃ * vertexSpread h p₃ p₁ =
      gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) := by
    rw [quadrance_eq_gramDet2_div h ha₁ ha₂, quadrance_eq_gramDet2_div h ha₂ ha₃,
      show gramDet2 h z₁ z₂ / (h z₁ z₁ * h z₂ z₂) * (gramDet2 h z₂ z₃ / (h z₂ z₂ * h z₃ z₃)) *
        vertexSpread h p₃ p₁ = (gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ * vertexSpread h p₃ p₁) /
          (h z₁ z₁ * h z₂ z₂ * h z₂ z₂ * h z₃ z₃) by ring,
      hermitian_cross_law_cleared hh hd h12 h23 hp₃_ne hp₃_span hp₃_1 hp₃_2
        hp₁_ne hp₁_span hp₁_2 hp₁_3]
    field_simp [ha₁, ha₂, ha₃]
  exact ⟨h1, h1.trans (hermitian_triangle_constraint hh ha₁ ha₂ ha₃).1⟩

/-- Hermitian Pythagoras at vertex `z₂`: if `h(p₃, p₁) = 0` (equivalently `s₂ = 1`), then
`q₁₂ q₂₃ = q₁₂ + q₂₃ + q₃₁ - 2 + Θ₁₂₃` and `Δ₁₂ Δ₂₃ = a₂ D₁₂₃`. -/
theorem hermitian_pythagoras {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ p₃ p₁ : V} (ha₁ : h z₁ z₁ ≠ 0) (ha₂ : h z₂ z₂ ≠ 0) (ha₃ : h z₃ z₃ ≠ 0)
    (hd : gramDet3 h z₁ z₂ z₃ ≠ 0) (h12 : gramDet2 h z₁ z₂ ≠ 0) (h23 : gramDet2 h z₂ z₃ ≠ 0)
    (hp₃_ne : p₃ ≠ 0) (hp₃_span : p₃ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V))
    (hp₃_1 : h p₃ z₁ = 0) (hp₃_2 : h p₃ z₂ = 0) (hp₁_ne : p₁ ≠ 0)
    (hp₁_span : p₁ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₁_2 : h p₁ z₂ = 0)
    (hp₁_3 : h p₁ z₃ = 0) (horth : h p₃ p₁ = 0) :
    quadrance h z₁ z₂ * quadrance h z₂ z₃ =
        quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 + triangleTheta h z₁ z₂ z₃ ∧
      gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃ := by
  have hs1 : vertexSpread h p₃ p₁ = 1 := by
    have hcof := vertexSpread_cofactor_formula hh hd h12 h23 hp₃_ne hp₃_span hp₃_1 hp₃_2
      hp₁_ne hp₁_span hp₁_2 hp₁_3
    rw [vertexSpread_def]; exact quadrance_eq_one_of_orth h hcof.1 hcof.2.1 horth
  have hcl := hermitian_cross_law_cleared hh hd h12 h23 hp₃_ne hp₃_span hp₃_1 hp₃_2
    hp₁_ne hp₁_span hp₁_2 hp₁_3
  have hnorm := (hermitian_cross_law hh ha₁ ha₂ ha₃ hd h12 h23 hp₃_ne hp₃_span hp₃_1 hp₃_2
    hp₁_ne hp₁_span hp₁_2 hp₁_3).2
  rw [hs1, mul_one] at hcl hnorm; exact ⟨hnorm, hcl⟩

omit [StarRing K] in
private theorem span_triple_cycle (z₁ z₂ z₃ : V) :
    Submodule.span K ({z₁, z₂, z₃} : Set V) = Submodule.span K ({z₂, z₃, z₁} : Set V) := by
  congr 1; ext x; simp [or_comm, or_left_comm]

/-- Cyclic Hermitian spread law over any field with involution:
`Δ₃₁ Δ₁₂ s₁ = a₁ D₁₂₃`, `Δ₁₂ Δ₂₃ s₂ = a₂ D₁₂₃`, `Δ₂₃ Δ₃₁ s₃ = a₃ D₁₂₃`, and in normalized form
`q₃₁ q₁₂ s₁ = q₁₂ q₂₃ s₂ = q₂₃ q₃₁ s₃ = D₁₂₃ / (a₁ a₂ a₃) = q₁₂ + q₂₃ + q₃₁ - 2 + Θ₁₂₃`. -/
theorem cyclic_hermitian_spread_law {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ p₁ p₂ p₃ : V} (ha₁ : h z₁ z₁ ≠ 0) (ha₂ : h z₂ z₂ ≠ 0) (ha₃ : h z₃ z₃ ≠ 0)
    (hd : gramDet3 h z₁ z₂ z₃ ≠ 0) (h12 : gramDet2 h z₁ z₂ ≠ 0) (h23 : gramDet2 h z₂ z₃ ≠ 0)
    (h31 : gramDet2 h z₃ z₁ ≠ 0) (hp₁_ne : p₁ ≠ 0)
    (hp₁_span : p₁ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₁_2 : h p₁ z₂ = 0)
    (hp₁_3 : h p₁ z₃ = 0) (hp₂_ne : p₂ ≠ 0)
    (hp₂_span : p₂ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₂_3 : h p₂ z₃ = 0)
    (hp₂_1 : h p₂ z₁ = 0) (hp₃_ne : p₃ ≠ 0)
    (hp₃_span : p₃ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₃_1 : h p₃ z₁ = 0)
    (hp₃_2 : h p₃ z₂ = 0) :
    (gramDet2 h z₃ z₁ * gramDet2 h z₁ z₂ * vertexSpread h p₂ p₃ = h z₁ z₁ * gramDet3 h z₁ z₂ z₃ ∧
      gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ * vertexSpread h p₃ p₁ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃ ∧
      gramDet2 h z₂ z₃ * gramDet2 h z₃ z₁ * vertexSpread h p₁ p₂ = h z₃ z₃ * gramDet3 h z₁ z₂ z₃) ∧
    (quadrance h z₃ z₁ * quadrance h z₁ z₂ * vertexSpread h p₂ p₃ =
        quadrance h z₁ z₂ * quadrance h z₂ z₃ * vertexSpread h p₃ p₁ ∧
      quadrance h z₁ z₂ * quadrance h z₂ z₃ * vertexSpread h p₃ p₁ =
        quadrance h z₂ z₃ * quadrance h z₃ z₁ * vertexSpread h p₁ p₂ ∧
      quadrance h z₂ z₃ * quadrance h z₃ z₁ * vertexSpread h p₁ p₂ =
        gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) ∧
      gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) =
        quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 + triangleTheta h z₁ z₂ z₃) :=
  by
  have hd231 : gramDet3 h z₂ z₃ z₁ ≠ 0 := by rwa [← gramDet3_cycle hh z₁ z₂ z₃]
  have hd312 : gramDet3 h z₃ z₁ z₂ ≠ 0 := by rwa [← gramDet3_cycle hh z₂ z₃ z₁]
  have hsp231 := span_triple_cycle (K := K) z₁ z₂ z₃
  have hsp312 := hsp231.trans (span_triple_cycle (K := K) z₂ z₃ z₁)
  have hcl2 := hermitian_cross_law_cleared hh hd h12 h23 hp₃_ne hp₃_span hp₃_1 hp₃_2
    hp₁_ne hp₁_span hp₁_2 hp₁_3
  have hcl1 := hermitian_cross_law_cleared hh hd312 h31 h12 hp₂_ne (hsp312 ▸ hp₂_span)
    hp₂_3 hp₂_1 hp₃_ne (hsp312 ▸ hp₃_span) hp₃_1 hp₃_2
  have hcl3 := hermitian_cross_law_cleared hh hd231 h23 h31 hp₁_ne (hsp231 ▸ hp₁_span)
    hp₁_2 hp₁_3 hp₂_ne (hsp231 ▸ hp₂_span) hp₂_3 hp₂_1
  rw [← gramDet3_cycle hh z₂ z₃ z₁, ← gramDet3_cycle hh z₁ z₂ z₃] at hcl1
  rw [← gramDet3_cycle hh z₁ z₂ z₃] at hcl3
  have hn2 := (hermitian_cross_law hh ha₁ ha₂ ha₃ hd h12 h23 hp₃_ne hp₃_span hp₃_1 hp₃_2
    hp₁_ne hp₁_span hp₁_2 hp₁_3).1
  have hn1 : quadrance h z₃ z₁ * quadrance h z₁ z₂ * vertexSpread h p₂ p₃ =
      gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) := by
    have h0 := (hermitian_cross_law hh ha₃ ha₁ ha₂ hd312 h31 h12 hp₂_ne (hsp312 ▸ hp₂_span)
      hp₂_3 hp₂_1 hp₃_ne (hsp312 ▸ hp₃_span) hp₃_1 hp₃_2).1
    rw [← gramDet3_cycle hh z₂ z₃ z₁, ← gramDet3_cycle hh z₁ z₂ z₃] at h0; rw [h0]; ring
  have hn3 : quadrance h z₂ z₃ * quadrance h z₃ z₁ * vertexSpread h p₁ p₂ =
      gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) := by
    have h0 := (hermitian_cross_law hh ha₂ ha₃ ha₁ hd231 h23 h31 hp₁_ne (hsp231 ▸ hp₁_span)
      hp₁_2 hp₁_3 hp₂_ne (hsp231 ▸ hp₂_span) hp₂_3 hp₂_1).1
    rw [← gramDet3_cycle hh z₁ z₂ z₃] at h0; rw [h0]; ring
  exact ⟨⟨hcl1, hcl2, hcl3⟩, ⟨hn1.trans hn2.symm, hn2.trans hn3.symm, hn3,
    (hermitian_triangle_constraint hh ha₁ ha₂ ha₃).1⟩⟩

/-- Cyclic Hermitian Pythagoras at vertex `z₁` (`h(p₂, p₃) = 0`, equivalently `s₁ = 1`). -/
theorem cyclic_hermitian_pythagoras_v1 {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ p₂ p₃ : V} (ha₁ : h z₁ z₁ ≠ 0) (ha₂ : h z₂ z₂ ≠ 0) (ha₃ : h z₃ z₃ ≠ 0)
    (hd : gramDet3 h z₁ z₂ z₃ ≠ 0) (h31 : gramDet2 h z₃ z₁ ≠ 0) (h12 : gramDet2 h z₁ z₂ ≠ 0)
    (hp₂_ne : p₂ ≠ 0) (hp₂_span : p₂ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V))
    (hp₂_3 : h p₂ z₃ = 0) (hp₂_1 : h p₂ z₁ = 0) (hp₃_ne : p₃ ≠ 0)
    (hp₃_span : p₃ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₃_1 : h p₃ z₁ = 0)
    (hp₃_2 : h p₃ z₂ = 0) (horth : h p₂ p₃ = 0) :
    quadrance h z₃ z₁ * quadrance h z₁ z₂ =
        quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 + triangleTheta h z₁ z₂ z₃ ∧
      gramDet2 h z₃ z₁ * gramDet2 h z₁ z₂ = h z₁ z₁ * gramDet3 h z₁ z₂ z₃ := by
  have hsp := (span_triple_cycle (K := K) z₁ z₂ z₃).trans (span_triple_cycle (K := K) z₂ z₃ z₁)
  have h0 := hermitian_pythagoras hh ha₃ ha₁ ha₂
    (by rwa [← gramDet3_cycle hh z₂ z₃ z₁, ← gramDet3_cycle hh z₁ z₂ z₃]) h31 h12
    hp₂_ne (hsp ▸ hp₂_span) hp₂_3 hp₂_1 hp₃_ne (hsp ▸ hp₃_span) hp₃_1 hp₃_2 horth
  rw [← gramDet3_cycle hh z₂ z₃ z₁, ← gramDet3_cycle hh z₁ z₂ z₃,
    ← triangleTheta_cycle h z₂ z₃ z₁, ← triangleTheta_cycle h z₁ z₂ z₃] at h0
  exact ⟨by rw [h0.1]; ring, h0.2⟩

/-- Cyclic Hermitian Pythagoras at vertex `z₃` (`h(p₁, p₂) = 0`, equivalently `s₃ = 1`). -/
theorem cyclic_hermitian_pythagoras_v3 {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ p₁ p₂ : V} (ha₁ : h z₁ z₁ ≠ 0) (ha₂ : h z₂ z₂ ≠ 0) (ha₃ : h z₃ z₃ ≠ 0)
    (hd : gramDet3 h z₁ z₂ z₃ ≠ 0) (h23 : gramDet2 h z₂ z₃ ≠ 0) (h31 : gramDet2 h z₃ z₁ ≠ 0)
    (hp₁_ne : p₁ ≠ 0) (hp₁_span : p₁ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V))
    (hp₁_2 : h p₁ z₂ = 0) (hp₁_3 : h p₁ z₃ = 0) (hp₂_ne : p₂ ≠ 0)
    (hp₂_span : p₂ ∈ Submodule.span K ({z₁, z₂, z₃} : Set V)) (hp₂_3 : h p₂ z₃ = 0)
    (hp₂_1 : h p₂ z₁ = 0) (horth : h p₁ p₂ = 0) :
    quadrance h z₂ z₃ * quadrance h z₃ z₁ =
        quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 + triangleTheta h z₁ z₂ z₃ ∧
      gramDet2 h z₂ z₃ * gramDet2 h z₃ z₁ = h z₃ z₃ * gramDet3 h z₁ z₂ z₃ := by
  have hsp := span_triple_cycle (K := K) z₁ z₂ z₃
  have h0 := hermitian_pythagoras hh ha₂ ha₃ ha₁
    (by rwa [← gramDet3_cycle hh z₁ z₂ z₃]) h23 h31
    hp₁_ne (hsp ▸ hp₁_span) hp₁_2 hp₁_3 hp₂_ne (hsp ▸ hp₂_span) hp₂_3 hp₂_1 horth
  rw [← gramDet3_cycle hh z₁ z₂ z₃, ← triangleTheta_cycle h z₁ z₂ z₃] at h0
  exact ⟨by rw [h0.1]; ring, h0.2⟩

end VertexSpreadAndCrossLaw

section Signature21Triangles

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- In signature `(2, 1)`, any three vectors with `gramDet3 ≠ 0` span the ambient space `W`. -/
theorem span_triple_eq_top_of_sig21 {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z₁ z₂ z₃ : W} (hd : gramDet3 h z₁ z₂ z₃ ≠ 0) :
    Submodule.span ℂ ({z₁, z₂, z₃} : Set W) = ⊤ := by
  let _ : FiniteDimensional ℂ W := hh.finiteDimensional
  rw [set_triple_eq_range]
  exact Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card (linearIndependent_of_gramDet3_ne_zero h hd),
      Fintype.card_fin, hh.finrank_eq_three])

/-- In signature `(2, 1)`, the vertex spread cofactor formula and Hermitian cross law hold for
any nonzero side polars `p₃, p₁ : W` without a separate span assumption. -/
theorem vertexSpread_cofactor_and_cross_law_sig21 {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    (hh : HasSignature21 h) {z₁ z₂ z₃ p₃ p₁ : W}
    (ha₁ : h z₁ z₁ ≠ 0) (ha₂ : h z₂ z₂ ≠ 0) (ha₃ : h z₃ z₃ ≠ 0)
    (hli : LinearIndependent ℂ ![z₁, z₂, z₃]) (h12 : gramDet2 h z₁ z₂ ≠ 0)
    (h23 : gramDet2 h z₂ z₃ ≠ 0) (hp₃_ne : p₃ ≠ 0) (hp₃_1 : h p₃ z₁ = 0) (hp₃_2 : h p₃ z₂ = 0)
    (hp₁_ne : p₁ ≠ 0) (hp₁_2 : h p₁ z₂ = 0) (hp₁_3 : h p₁ z₃ = 0) :
    h p₃ p₃ ≠ 0 ∧ h p₁ p₁ ≠ 0 ∧ 1 - vertexSpread h p₃ p₁ =
        ((‖h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃‖ ^ 2 : ℝ) : ℂ) /
          (gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃) ∧
      gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ * vertexSpread h p₃ p₁ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃ ∧
      quadrance h z₁ z₂ * quadrance h z₂ z₃ * vertexSpread h p₃ p₁ =
        quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 + triangleTheta h z₁ z₂ z₃ :=
  by
  have hd : gramDet3 h z₁ z₂ z₃ ≠ 0 := (hh.gramDet3_eq_zero_iff z₁ z₂ z₃).not.mpr (not_not.mpr hli)
  have hmem (v : W) : v ∈ Submodule.span ℂ ({z₁, z₂, z₃} : Set W) :=
    span_triple_eq_top_of_sig21 hh hd ▸ Submodule.mem_top
  have hcof := vertexSpread_cofactor_formula hh.isHermitian hd h12 h23 hp₃_ne (hmem _) hp₃_1 hp₃_2
    hp₁_ne (hmem _) hp₁_2 hp₁_3
  have hsq : (h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃) *
      star (h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃) =
        ((‖h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star (h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃) =
      starRingEnd ℂ (h z₁ z₂ * h z₂ z₃ - h z₂ z₂ * h z₁ z₃) from rfl, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  exact ⟨hcof.1, hcof.2.1, hsq ▸ hcof.2.2,
    hermitian_cross_law_cleared hh.isHermitian hd h12 h23 hp₃_ne (hmem _) hp₃_1 hp₃_2 hp₁_ne
      (hmem _) hp₁_2 hp₁_3,
    (hermitian_cross_law hh.isHermitian ha₁ ha₂ ha₃ hd h12 h23 hp₃_ne (hmem _) hp₃_1 hp₃_2 hp₁_ne
      (hmem _) hp₁_2 hp₁_3).2⟩

/-- Cyclic Hermitian spread law in signature `(2, 1)` for any nonzero side polars `p₁, p₂, p₃`. -/
theorem cyclic_hermitian_spread_law_sig21 {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z₁ z₂ z₃ p₁ p₂ p₃ : W} (ha₁ : h z₁ z₁ ≠ 0) (ha₂ : h z₂ z₂ ≠ 0) (ha₃ : h z₃ z₃ ≠ 0)
    (hli : LinearIndependent ℂ ![z₁, z₂, z₃]) (h12 : gramDet2 h z₁ z₂ ≠ 0)
    (h23 : gramDet2 h z₂ z₃ ≠ 0) (h31 : gramDet2 h z₃ z₁ ≠ 0) (hp₁_ne : p₁ ≠ 0)
    (hp₁_2 : h p₁ z₂ = 0) (hp₁_3 : h p₁ z₃ = 0) (hp₂_ne : p₂ ≠ 0) (hp₂_3 : h p₂ z₃ = 0)
    (hp₂_1 : h p₂ z₁ = 0) (hp₃_ne : p₃ ≠ 0) (hp₃_1 : h p₃ z₁ = 0) (hp₃_2 : h p₃ z₂ = 0) :
    (gramDet2 h z₃ z₁ * gramDet2 h z₁ z₂ * vertexSpread h p₂ p₃ = h z₁ z₁ * gramDet3 h z₁ z₂ z₃ ∧
      gramDet2 h z₁ z₂ * gramDet2 h z₂ z₃ * vertexSpread h p₃ p₁ = h z₂ z₂ * gramDet3 h z₁ z₂ z₃ ∧
      gramDet2 h z₂ z₃ * gramDet2 h z₃ z₁ * vertexSpread h p₁ p₂ = h z₃ z₃ * gramDet3 h z₁ z₂ z₃) ∧
    (quadrance h z₃ z₁ * quadrance h z₁ z₂ * vertexSpread h p₂ p₃ =
        quadrance h z₁ z₂ * quadrance h z₂ z₃ * vertexSpread h p₃ p₁ ∧
      quadrance h z₁ z₂ * quadrance h z₂ z₃ * vertexSpread h p₃ p₁ =
        quadrance h z₂ z₃ * quadrance h z₃ z₁ * vertexSpread h p₁ p₂ ∧
      quadrance h z₂ z₃ * quadrance h z₃ z₁ * vertexSpread h p₁ p₂ =
        gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) ∧
      gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) =
        quadrance h z₁ z₂ + quadrance h z₂ z₃ + quadrance h z₃ z₁ - 2 + triangleTheta h z₁ z₂ z₃) :=
  by
  have hd : gramDet3 h z₁ z₂ z₃ ≠ 0 := (hh.gramDet3_eq_zero_iff z₁ z₂ z₃).not.mpr (not_not.mpr hli)
  have hmem (v : W) : v ∈ Submodule.span ℂ ({z₁, z₂, z₃} : Set W) :=
    span_triple_eq_top_of_sig21 hh hd ▸ Submodule.mem_top
  exact cyclic_hermitian_spread_law hh.isHermitian ha₁ ha₂ ha₃ hd h12 h23 h31
    hp₁_ne (hmem _) hp₁_2 hp₁_3 hp₂_ne (hmem _) hp₂_3 hp₂_1 hp₃_ne (hmem _) hp₃_1 hp₃_2

end Signature21Triangles

section IdealBoundaryTriangles

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Pairwise transverse ideal boundary triangle: three null vectors `ξ₁, ξ₂, ξ₃ ∈ V₀` with
nonzero pairwise pairings `h(ξᵢ, ξⱼ) ≠ 0` for `i ≠ j`. -/
def IsIdealTriangle (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (ξ₁ ξ₂ ξ₃ : W) : Prop :=
  ξ₁ ∈ VNull h ∧ ξ₂ ∈ VNull h ∧ ξ₃ ∈ VNull h ∧ h ξ₁ ξ₂ ≠ 0 ∧ h ξ₂ ξ₃ ≠ 0 ∧ h ξ₃ ξ₁ ≠ 0
@[simp] theorem isIdealTriangle_iff (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (ξ₁ ξ₂ ξ₃ : W) :
    IsIdealTriangle h ξ₁ ξ₂ ξ₃ ↔
      ξ₁ ∈ VNull h ∧ ξ₂ ∈ VNull h ∧ ξ₃ ∈ VNull h ∧ h ξ₁ ξ₂ ≠ 0 ∧ h ξ₂ ξ₃ ≠ 0 ∧ h ξ₃ ξ₁ ≠ 0 := by
  rfl
theorem IsIdealTriangle.mem_VNull₁ {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {ξ₁ ξ₂ ξ₃ : W}
    (hI : IsIdealTriangle h ξ₁ ξ₂ ξ₃) : ξ₁ ∈ VNull h := ((isIdealTriangle_iff ..).mp hI).1
theorem IsIdealTriangle.mem_VNull₂ {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {ξ₁ ξ₂ ξ₃ : W}
    (hI : IsIdealTriangle h ξ₁ ξ₂ ξ₃) : ξ₂ ∈ VNull h := ((isIdealTriangle_iff ..).mp hI).2.1
theorem IsIdealTriangle.mem_VNull₃ {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {ξ₁ ξ₂ ξ₃ : W}
    (hI : IsIdealTriangle h ξ₁ ξ₂ ξ₃) : ξ₃ ∈ VNull h := ((isIdealTriangle_iff ..).mp hI).2.2.1
theorem ideal_triangle_tripleProduct_ne_zero {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {ξ₁ ξ₂ ξ₃ : W}
    (hIdeal : IsIdealTriangle h ξ₁ ξ₂ ξ₃) : tripleProduct h ξ₁ ξ₂ ξ₃ ≠ 0 := by
  rw [tripleProduct_def, neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero hIdeal.2.2.2.1 hIdeal.2.2.2.2.1) hIdeal.2.2.2.2.2

/-- Ideal triangle determinant identity:
`D_∂ = h(ξ₁, ξ₂) h(ξ₂, ξ₃) h(ξ₃, ξ₁) + conj(...) = -T_∂ - conj(T_∂)`. -/
theorem ideal_triangle_gramDet3 {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {ξ₁ ξ₂ ξ₃ : W} (hIdeal : IsIdealTriangle h ξ₁ ξ₂ ξ₃) :
    gramDet3 h ξ₁ ξ₂ ξ₃ = -tripleProduct h ξ₁ ξ₂ ξ₃ - star (tripleProduct h ξ₁ ξ₂ ξ₃) ∧
      gramDet3 h ξ₁ ξ₂ ξ₃ =
        h ξ₁ ξ₂ * h ξ₂ ξ₃ * h ξ₃ ξ₁ + star (h ξ₁ ξ₂ * h ξ₂ ξ₃ * h ξ₃ ξ₁) := by
  have h1 := gramDet3_of_VNull hh hIdeal.mem_VNull₁ hIdeal.mem_VNull₂ hIdeal.mem_VNull₃
  exact ⟨by rw [h1]; ring, by rw [h1, tripleProduct_def, star_neg]; ring⟩

private theorem mk_ne_of_null_pair_ne_zero {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} {ξ η : W}
    (hξ : ξ ∈ VNull h) (hη : η ∈ VNull h) (hne : h ξ η ≠ 0) :
    Projectivization.mk ℂ ξ (ne_zero_of_mem_VNull hξ) ≠
      Projectivization.mk ℂ η (ne_zero_of_mem_VNull hη) := by
  intro heq; rcases (Projectivization.mk_eq_mk_iff ℂ ξ η _ _).mp heq with ⟨a, ha⟩
  exact hne (by rw [← show (a : ℂ) • η = ξ from ha, LinearMap.map_smul, LinearMap.smul_apply,
    self_eq_zero_of_mem_VNull hη, smul_zero])

private theorem mem_span_pair_of_not_linearIndependent_three {u v w : W}
    (hli : LinearIndependent ℂ ![u, v]) (hdep : ¬ LinearIndependent ℂ ![u, v, w]) :
    w ∈ Submodule.span ℂ ({u, v} : Set W) := by
  by_contra hnot; apply hdep; rw [Fintype.linearIndependent_iff]; intro c hc i
  have hsum : c 0 • u + c 1 • v + c 2 • w = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hc
  have hc2 : c 2 = 0 := by
    by_contra h2; apply hnot; rw [Submodule.mem_span_pair]
    refine ⟨-(c 0 / c 2), -(c 1 / c 2), ?_⟩
    rw [← inv_smul_smul₀ h2 w, eq_neg_of_add_eq_zero_right hsum, smul_neg, smul_add, smul_smul,
      smul_smul, neg_add]; simp only [div_eq_inv_mul, mul_comm, neg_smul]
  rw [hc2, zero_smul, add_zero] at hsum
  have hc01 := LinearIndependent.pair_iff.mp hli (c 0) (c 1) hsum
  fin_cases i <;> [exact hc01.1; exact hc01.2; exact hc2]

/-- Ideal triangle chain test: under `HasSignature21 h`, three pairwise transverse boundary points
lie on a common chain `C_p` (`p ∈ V_+`) iff `D_∂ = 0` iff `Re(T_∂) = 0`. -/
theorem ideal_triangle_chain_test {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {ξ₁ ξ₂ ξ₃ : W} (hIdeal : IsIdealTriangle h ξ₁ ξ₂ ξ₃) :
    ((∃ p ∈ VPos h,
        Projectivization.mk ℂ ξ₁ (ne_zero_of_mem_VNull hIdeal.mem_VNull₁) ∈ boundaryChain h p ∧
        Projectivization.mk ℂ ξ₂ (ne_zero_of_mem_VNull hIdeal.mem_VNull₂) ∈ boundaryChain h p ∧
        Projectivization.mk ℂ ξ₃ (ne_zero_of_mem_VNull hIdeal.mem_VNull₃) ∈ boundaryChain h p) ↔
      gramDet3 h ξ₁ ξ₂ ξ₃ = 0) ∧
    (gramDet3 h ξ₁ ξ₂ ξ₃ = 0 ↔ (tripleProduct h ξ₁ ξ₂ ξ₃).re = 0) := by
  have h1 := hIdeal.mem_VNull₁; have h2 := hIdeal.mem_VNull₂; have h3 := hIdeal.mem_VNull₃
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, hp_pos, hc1, hc2, hc3⟩; by_contra hd_ne
    have htop := span_triple_eq_top_of_sig21 hh hd_ne
    have ho1 : h ξ₁ p = 0 := (mem_hermOrth_iff h p ξ₁).mp ((mk_mem_boundaryChain_iff _).mp hc1).1
    have ho2 : h ξ₂ p = 0 := (mem_hermOrth_iff h p ξ₂).mp ((mk_mem_boundaryChain_iff _).mp hc2).1
    have ho3 : h ξ₃ p = 0 := (mem_hermOrth_iff h p ξ₃).mp ((mk_mem_boundaryChain_iff _).mp hc3).1
    exact ne_zero_of_mem_VPos hp_pos (hh.nondegenerate_right fun w => by
      rcases mem_span_triple_iff.mp (htop ▸ Submodule.mem_top : w ∈ _) with ⟨c, rfl⟩
      simp [Fin.sum_univ_three, ho1, ho2, ho3])
  · intro hd0
    have hne12 := mk_ne_of_null_pair_ne_zero h1 h2 ((isIdealTriangle_iff ..).mp hIdeal).2.2.2.1
    have hmem3 := mem_span_pair_of_not_linearIndependent_three
      ((linearIndependent_pair_iff_mk_ne (ne_zero_of_mem_VNull h1)
        (ne_zero_of_mem_VNull h2)).mpr hne12) ((hh.gramDet3_eq_zero_iff ξ₁ ξ₂ ξ₃).mp hd0)
    obtain ⟨_, ⟨hP_pos, p, hp_ne, hP_eq, hc1, hc2⟩, _⟩ :=
      unique_chain_through_boundary_points hh h1 h2 hne12
    have ho1 : h ξ₁ p = 0 := (mem_hermOrth_iff h p ξ₁).mp ((mk_mem_boundaryChain_iff _).mp hc1).1
    have ho2 : h ξ₂ p = 0 := (mem_hermOrth_iff h p ξ₂).mp ((mk_mem_boundaryChain_iff _).mp hc2).1
    rcases Submodule.mem_span_pair.mp hmem3 with ⟨a, b, hab⟩
    exact ⟨p, (mk_mem_positivePoles_iff hh.isHermitian hp_ne).mp (hP_eq ▸ hP_pos), hc1, hc2,
      (mk_mem_boundaryChain_iff _).mpr ⟨(mem_hermOrth_iff h p ξ₃).mpr
        (by rw [← hab]; simp [ho1, ho2]), h3⟩⟩
  · rw [(ideal_triangle_gramDet3 hh.isHermitian hIdeal).1,
      show -tripleProduct h ξ₁ ξ₂ ξ₃ - star (tripleProduct h ξ₁ ξ₂ ξ₃) =
        -(tripleProduct h ξ₁ ξ₂ ξ₃ + starRingEnd ℂ (tripleProduct h ξ₁ ξ₂ ξ₃)) by
        change -tripleProduct h ξ₁ ξ₂ ξ₃ - starRingEnd ℂ (tripleProduct h ξ₁ ξ₂ ξ₃) = _; ring,
      Complex.add_conj, neg_eq_zero, Complex.ofReal_eq_zero]; simp

end IdealBoundaryTriangles

section ChainTrianglesAndTangency

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Chain (pole) triangle constraint for three positive poles `p₁, p₂, p₃ ∈ V_+`:
`D_+ / (b₁ b₂ b₃) = S₁₂ + S₂₃ + S₃₁ - 2 + Θ_+` and
`Ω_+ * star Ω_+ = (1 - S₁₂) (1 - S₂₃) (1 - S₃₁)`. -/
theorem chain_triangle_constraint {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {p₁ p₂ p₃ : W} (hp₁ : p₁ ∈ VPos h) (hp₂ : p₂ ∈ VPos h) (hp₃ : p₃ ∈ VPos h) :
    gramDet3 h p₁ p₂ p₃ / (h p₁ p₁ * h p₂ p₂ * h p₃ p₃) =
        polarSpread h p₁ p₂ + polarSpread h p₂ p₃ + polarSpread h p₃ p₁ - 2 +
          triangleTheta h p₁ p₂ p₃ ∧
      triangleOmega h p₁ p₂ p₃ * star (triangleOmega h p₁ p₂ p₃) =
        (1 - polarSpread h p₁ p₂) * (1 - polarSpread h p₂ p₃) * (1 - polarSpread h p₃ p₁) := by
  simp only [polarSpread_def]
  exact hermitian_triangle_constraint hh (self_ne_zero_of_mem_VPos hp₁)
    (self_ne_zero_of_mem_VPos hp₂) (self_ne_zero_of_mem_VPos hp₃)

/-- Cyclic pole-spread law for a nondegenerate chain triangle `p₁, p₂, p₃ ∈ V_+`. -/
theorem chain_triangle_cyclic_spread_law {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p₁ p₂ p₃ w₁ w₂ w₃ : W} (hp₁ : p₁ ∈ VPos h) (hp₂ : p₂ ∈ VPos h) (hp₃ : p₃ ∈ VPos h)
    (hli : LinearIndependent ℂ ![p₁, p₂, p₃]) (h12 : gramDet2 h p₁ p₂ ≠ 0)
    (h23 : gramDet2 h p₂ p₃ ≠ 0) (h31 : gramDet2 h p₃ p₁ ≠ 0) (hw₁_ne : w₁ ≠ 0)
    (hw₁_2 : h w₁ p₂ = 0) (hw₁_3 : h w₁ p₃ = 0) (hw₂_ne : w₂ ≠ 0) (hw₂_3 : h w₂ p₃ = 0)
    (hw₂_1 : h w₂ p₁ = 0) (hw₃_ne : w₃ ≠ 0) (hw₃_1 : h w₃ p₁ = 0) (hw₃_2 : h w₃ p₂ = 0) :
    (gramDet2 h p₃ p₁ * gramDet2 h p₁ p₂ * vertexSpread h w₂ w₃ = h p₁ p₁ * gramDet3 h p₁ p₂ p₃ ∧
      gramDet2 h p₁ p₂ * gramDet2 h p₂ p₃ * vertexSpread h w₃ w₁ = h p₂ p₂ * gramDet3 h p₁ p₂ p₃ ∧
      gramDet2 h p₂ p₃ * gramDet2 h p₃ p₁ * vertexSpread h w₁ w₂ = h p₃ p₃ * gramDet3 h p₁ p₂ p₃) ∧
    (polarSpread h p₃ p₁ * polarSpread h p₁ p₂ * vertexSpread h w₂ w₃ =
        polarSpread h p₁ p₂ * polarSpread h p₂ p₃ * vertexSpread h w₃ w₁ ∧
      polarSpread h p₁ p₂ * polarSpread h p₂ p₃ * vertexSpread h w₃ w₁ =
        polarSpread h p₂ p₃ * polarSpread h p₃ p₁ * vertexSpread h w₁ w₂ ∧
      polarSpread h p₂ p₃ * polarSpread h p₃ p₁ * vertexSpread h w₁ w₂ =
        gramDet3 h p₁ p₂ p₃ / (h p₁ p₁ * h p₂ p₂ * h p₃ p₃) ∧
      gramDet3 h p₁ p₂ p₃ / (h p₁ p₁ * h p₂ p₂ * h p₃ p₃) =
        polarSpread h p₁ p₂ + polarSpread h p₂ p₃ + polarSpread h p₃ p₁ - 2 +
          triangleTheta h p₁ p₂ p₃) := by
  simp only [polarSpread_def]
  exact cyclic_hermitian_spread_law_sig21 hh (self_ne_zero_of_mem_VPos hp₁)
    (self_ne_zero_of_mem_VPos hp₂) (self_ne_zero_of_mem_VPos hp₃) hli h12 h23 h31
    hw₁_ne hw₁_2 hw₁_3 hw₂_ne hw₂_3 hw₂_1 hw₃_ne hw₃_1 hw₃_2

private theorem gramDet2_eq_zero_iff_re_eq_zero {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    (p q : W) : gramDet2 h p q = 0 ↔ (gramDet2 h p q).re = 0 := by
  have him : (gramDet2 h p q).im = 0 := by
    rw [gramDet2_def, ← pairDen_def, ← pairNum_def, pairDen_def, hh.pairNum_eq_normSq p q,
      hh.self_eq_ofReal p, hh.self_eq_ofReal q, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.ofReal_im]
  exact ⟨fun h0 => by rw [h0, Complex.zero_re], fun hre => Complex.ext hre him⟩

private theorem boundaryChain_inter_subsingleton {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q : W} (hli : LinearIndependent ℂ ![p, q]) :
    (boundaryChain h p ∩ boundaryChain h q).Subsingleton := by
  let _ : FiniteDimensional ℂ W := hh.finiteDimensional
  intro x hx y hy
  induction x using Projectivization.ind with | h u hu =>
  induction y using Projectivization.ind with | h v hv =>
    have hmem {w : W} {hw : w ≠ 0} (hwm : Projectivization.mk ℂ w hw ∈
        boundaryChain h p ∩ boundaryChain h q) :
        w ∈ hermOrthSubmodule h (Submodule.span ℂ ({p, q} : Set W)) := by
      rw [hermOrthSubmodule_span_pair, Submodule.mem_inf]
      exact ⟨((mk_mem_boundaryChain_iff hw).mp hwm.1).1, ((mk_mem_boundaryChain_iff hw).mp hwm.2).1⟩
    have hspan : Submodule.span ℂ {v} = hermOrthSubmodule h (Submodule.span ℂ ({p, q} : Set W)) :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hmem hy)))
        (by rw [finrank_span_singleton hv, finrank_hermOrthSubmodule_span_pair hh hli])
    rcases Submodule.mem_span_singleton.mp (hspan ▸ hmem hx) with ⟨c, hc⟩
    exact (Projectivization.mk_eq_mk_iff ℂ u v hu hv).mpr
      ⟨Units.mk0 c (fun h0 => hu (by rw [h0, zero_smul] at hc; exact hc.symm)), hc⟩

/-- Chain tangency discriminator: for linearly independent positive poles `p, q ∈ V_+`, the chains
`C_p` and `C_q` meet on the boundary if and only if `Δ_H(p, q) = 0`. -/
theorem chain_tangency_discriminator {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q : W} (hp : p ∈ VPos h) (hq : q ∈ VPos h) (hli : LinearIndependent ℂ ![p, q]) :
    (boundaryChain h p ∩ boundaryChain h q).Nonempty ↔ gramDet2 h p q = 0 := by
  rw [gramDet2_eq_zero_iff_re_eq_zero hh.isHermitian p q,
    (geodesic_position_zero_iff hh hp hq hli).1]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx, fun y hy => boundaryChain_inter_subsingleton hh hli hy hx⟩,
    fun ⟨x, hx, _⟩ => ⟨x, hx⟩⟩

/-- When `Δ_H(p, q) = 0` for linearly independent positive poles `p, q ∈ V_+`, the intersection
`C_p ∩ C_q` is the unique null projective line `P(span {p, q}⊥)`, represented by
`nullJoinWitness h p q`. -/
theorem chain_tangency_intersection_eq {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {p q : W} (hp : p ∈ VPos h) (hq : q ∈ VPos h) (hli : LinearIndependent ℂ ![p, q])
    (hg : gramDet2 h p q = 0) :
    ∃ hv : nullJoinWitness h p q ≠ 0,
      Submodule.span ℂ {nullJoinWitness h p q} =
          hermOrthSubmodule h (Submodule.span ℂ ({p, q} : Set W)) ∧
        boundaryChain h p ∩ boundaryChain h q =
          {Projectivization.mk ℂ (nullJoinWitness h p q) hv} ∧
        boundaryChain h p ∩ boundaryChain h q =
          {x | ∃ (u : W) (hu : u ≠ 0), x = Projectivization.mk ℂ u hu ∧
            u ∈ hermOrthSubmodule h (Submodule.span ℂ ({p, q} : Set W))} := by
  let _ : FiniteDimensional ℂ W := hh.finiteDimensional
  have hp_ne := ne_zero_of_mem_VPos hp; have hq_ne := ne_zero_of_mem_VPos hq
  have hv : nullJoinWitness h p q ≠ 0 := nullJoinWitness_ne_zero h (self_ne_zero_of_mem_VPos hp)
    hp_ne hq_ne ((linearIndependent_pair_iff_mk_ne hp_ne hq_ne).mp hli)
  have hvp : h (nullJoinWitness h p q) p = 0 := by rw [nullJoinWitness_def]; simp; ring
  have hvq : h (nullJoinWitness h p q) q = 0 := by
    rw [nullJoinWitness_def]; simp only [map_sub, LinearMap.sub_apply, LinearMap.map_smul,
      LinearMap.smul_apply, smul_eq_mul]; rw [gramDet2_def] at hg; linear_combination hg
  have hv_orth : nullJoinWitness h p q ∈ hermOrthSubmodule h (Submodule.span ℂ ({p, q} : Set W)) :=
    by rw [hermOrthSubmodule_span_pair, Submodule.mem_inf, mem_hermOrth_iff, mem_hermOrth_iff]
       exact ⟨hvp, hvq⟩
  have hv_null : nullJoinWitness h p q ∈ VNull h :=
    (mem_VNull_iff h _).mpr ⟨hv, nullJoinWitness_self_eq_zero hh.isHermitian hg⟩
  have hspan : Submodule.span ℂ {nullJoinWitness h p q} =
      hermOrthSubmodule h (Submodule.span ℂ ({p, q} : Set W)) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_orth))
      (by rw [finrank_span_singleton hv, finrank_hermOrthSubmodule_span_pair hh hli])
  have hv_mem : Projectivization.mk ℂ (nullJoinWitness h p q) hv ∈
      boundaryChain h p ∩ boundaryChain h q :=
    ⟨(mk_mem_boundaryChain_iff hv).mpr ⟨(mem_hermOrth_iff h p _).mpr hvp, hv_null⟩,
     (mk_mem_boundaryChain_iff hv).mpr ⟨(mem_hermOrth_iff h q _).mpr hvq, hv_null⟩⟩
  have hsing : boundaryChain h p ∩ boundaryChain h q =
      {Projectivization.mk ℂ (nullJoinWitness h p q) hv} := by
    ext x; simp only [Set.mem_singleton_iff]
    exact ⟨fun hx => boundaryChain_inter_subsingleton hh hli hx hv_mem, fun hx => hx ▸ hv_mem⟩
  refine ⟨hv, hspan, hsing, ?_⟩
  rw [hsing]; ext x; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨fun hx => ⟨nullJoinWitness h p q, hv, hx, hv_orth⟩, ?_⟩
  rintro ⟨u, hu, rfl, hu_orth⟩
  rcases Submodule.mem_span_singleton.mp (hspan ▸ hu_orth) with ⟨c, hc⟩
  exact (Projectivization.mk_eq_mk_iff ℂ u _ hu hv).mpr
    ⟨Units.mk0 c (fun h0 => hu (by rw [h0, zero_smul] at hc; exact hc.symm)), hc⟩

end ChainTrianglesAndTangency

section MixedTriangleDescent

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

/-- Incidence (`h(x, y) = 0`) is invariant under nonzero scaling of both representatives over any
field with involution `(K, *)`. -/
theorem form_eq_zero_smul_iff (h : V →ₗ[K] V →ₗ⋆[K] K) {lam mu : K}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (x y : V) : h (lam • x) (mu • y) = 0 ↔ h x y = 0 := by
  rw [form_smul_smul, mul_eq_zero_iff_left (mul_ne_zero hlam ((star_ne_zero_iff mu).mpr hmu))]
theorem form_ne_zero_smul_iff (h : V →ₗ[K] V →ₗ⋆[K] K) {lam mu : K}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (x y : V) : h (lam • x) (mu • y) ≠ 0 ↔ h x y ≠ 0 :=
  not_congr (form_eq_zero_smul_iff h hlam hmu x y)
theorem gramDet2_eq_zero_smul_iff (h : V →ₗ[K] V →ₗ⋆[K] K) {lam mu : K}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (x y : V) :
    gramDet2 h (lam • x) (mu • y) = 0 ↔ gramDet2 h x y = 0 := by
  rw [gramDet2_smul, mul_eq_zero_iff_left (mul_ne_zero ((scalarNorm_ne_zero_iff lam).mpr hlam)
    ((scalarNorm_ne_zero_iff mu).mpr hmu))]
theorem tripleProduct_ne_zero_smul_iff (h : V →ₗ[K] V →ₗ⋆[K] K) {l₁ l₂ l₃ : K}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (x₁ x₂ x₃ : V) :
    tripleProduct h (l₁ • x₁) (l₂ • x₂) (l₃ • x₃) ≠ 0 ↔ tripleProduct h x₁ x₂ x₃ ≠ 0 := by
  rw [tripleProduct_smul, ne_eq, mul_eq_zero_iff_left
    (mul_ne_zero (mul_ne_zero ((scalarNorm_ne_zero_iff l₁).mpr h₁)
      ((scalarNorm_ne_zero_iff l₂).mpr h₂)) ((scalarNorm_ne_zero_iff l₃).mpr h₃))]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

private theorem scalar_ne_zero_of_eq_smul {a b : {v : W // v ≠ 0}} {t : ℂ} (ht : a.1 = t • b.1) :
    t ≠ 0 := fun h0 => a.2 (by rw [h0, zero_smul] at ht; exact ht)

/-- Projective orthogonality / incidence relation `h([x], [y]) = 0` descended to `ℙ ℂ W`. -/
noncomputable def projOrth (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (x y : Projectivization ℂ W) : Prop :=
  Projectivization.lift (fun u => Projectivization.lift (fun v => h u.1 v.1 = 0)
    (fun _ b _ ht => propext (by
      rw [ht]; simpa only [one_smul] using
        form_eq_zero_smul_iff h one_ne_zero (scalar_ne_zero_of_eq_smul ht) u.1 b.1)) y)
    (fun _ b _ ht => by
      induction y using Projectivization.ind with | h v hv =>
        simp only [Projectivization.lift_mk]; rw [ht]
        exact propext (by simpa only [one_smul] using
          form_eq_zero_smul_iff h (scalar_ne_zero_of_eq_smul ht) one_ne_zero b.1 v)) x
@[simp] theorem projOrth_mk (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (x y : W) (hx : x ≠ 0) (hy : y ≠ 0) :
    projOrth h (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy) ↔ h x y = 0 := by
  rw [projOrth, Projectivization.lift_mk, Projectivization.lift_mk]

/-- Projective descent of the mixed triple-product phase class `T_H / ‖T_H‖` to `ℙ ℂ W`. -/
noncomputable def projNormalizedTriplePhase (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ)
    (x₁ x₂ x₃ : Projectivization ℂ W) : ℂ :=
  Projectivization.lift (fun z₁ => Projectivization.lift (fun z₂ => Projectivization.lift
    (fun z₃ => normalizedTriplePhase h z₁.1 z₂.1 z₃.1)
    (fun _ b _ ht => by
      rw [ht]; simpa only [one_smul] using
        normalizedTriplePhase_smul h one_ne_zero one_ne_zero (scalar_ne_zero_of_eq_smul ht)
          z₁.1 z₂.1 b.1) x₃)
    (fun _ b _ ht => by
      induction x₃ using Projectivization.ind with | h z₃ hz₃ =>
        simp only [Projectivization.lift_mk]; rw [ht]
        simpa only [one_smul] using normalizedTriplePhase_smul h one_ne_zero
          (scalar_ne_zero_of_eq_smul ht) one_ne_zero z₁.1 b.1 z₃) x₂)
    (fun _ b _ ht => by
      induction x₂ using Projectivization.ind with | h z₂ hz₂ =>
        induction x₃ using Projectivization.ind with | h z₃ hz₃ =>
          simp only [Projectivization.lift_mk]; rw [ht]
          simpa only [one_smul] using normalizedTriplePhase_smul h
            (scalar_ne_zero_of_eq_smul ht) one_ne_zero one_ne_zero b.1 z₂ z₃) x₁
@[simp] theorem projNormalizedTriplePhase_mk (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z₁ z₂ z₃ : W)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) :
    projNormalizedTriplePhase h (Projectivization.mk ℂ z₁ hz₁) (Projectivization.mk ℂ z₂ hz₂)
      (Projectivization.mk ℂ z₃ hz₃) = normalizedTriplePhase h z₁ z₂ z₃ := by
  rw [projNormalizedTriplePhase, Projectivization.lift_mk, Projectivization.lift_mk,
    Projectivization.lift_mk]

/-- Projective descent of the normalized triangle phase invariant `Ω₁₂₃` to `ℙ ℂ W`. -/
noncomputable def projTriangleOmega (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ)
    (x₁ x₂ x₃ : Projectivization ℂ W) : ℂ := projTripleCycle h x₁ x₂ x₃
@[simp] theorem projTriangleOmega_mk (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z₁ z₂ z₃ : W)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) :
    projTriangleOmega h (Projectivization.mk ℂ z₁ hz₁) (Projectivization.mk ℂ z₂ hz₂)
      (Projectivization.mk ℂ z₃ hz₃) = triangleOmega h z₁ z₂ z₃ := by
  rw [projTriangleOmega, projTripleCycle_mk, triangleOmega_def]

/-- Projective descent of the realized triangle phase trace `Θ₁₂₃ = Ω₁₂₃ + conj(Ω₁₂₃)` to
`ℙ ℂ W`. -/
noncomputable def projTriangleTheta (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ)
    (x₁ x₂ x₃ : Projectivization ℂ W) : ℂ :=
  projTriangleOmega h x₁ x₂ x₃ + star (projTriangleOmega h x₁ x₂ x₃)
@[simp] theorem projTriangleTheta_mk (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z₁ z₂ z₃ : W)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) :
    projTriangleTheta h (Projectivization.mk ℂ z₁ hz₁) (Projectivization.mk ℂ z₂ hz₂)
      (Projectivization.mk ℂ z₃ hz₃) = triangleTheta h z₁ z₂ z₃ := by
  rw [projTriangleTheta, projTriangleOmega_mk, triangleTheta_def]

/-- Mixed triangle projective descent: zero/nonzero incidence, non-null pair invariants
(`q_H, η_H, Δ_H`-vanishing and polar spread), and the mixed triple-product phase class are all
independent of nonzero representative rescalings. -/
theorem mixed_triangle_projective_descent (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ)
    {l₁ l₂ l₃ : ℂ} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (x₁ x₂ x₃ : W) :
    (h (l₁ • x₁) (l₂ • x₂) = 0 ↔ h x₁ x₂ = 0) ∧
      pairInv h (l₁ • x₁) (l₂ • x₂) = pairInv h x₁ x₂ ∧
      quadrance h (l₁ • x₁) (l₂ • x₂) = quadrance h x₁ x₂ ∧
      polarSpread h (l₁ • x₁) (l₂ • x₂) = polarSpread h x₁ x₂ ∧
      (gramDet2 h (l₁ • x₁) (l₂ • x₂) = 0 ↔ gramDet2 h x₁ x₂ = 0) ∧
      (tripleProduct h (l₁ • x₁) (l₂ • x₂) (l₃ • x₃) ≠ 0 ↔ tripleProduct h x₁ x₂ x₃ ≠ 0) ∧
      normalizedTriplePhase h (l₁ • x₁) (l₂ • x₂) (l₃ • x₃) =
        normalizedTriplePhase h x₁ x₂ x₃ :=
  ⟨form_eq_zero_smul_iff h h₁ h₂ x₁ x₂, pairInv_smul_complex h h₁ h₂ x₁ x₂,
   quadrance_smul_complex h h₁ h₂ x₁ x₂, polarSpread_smul_complex h h₁ h₂ x₁ x₂,
   gramDet2_eq_zero_smul_iff h h₁ h₂ x₁ x₂, tripleProduct_ne_zero_smul_iff h h₁ h₂ h₃ x₁ x₂ x₃,
   normalizedTriplePhase_smul h h₁ h₂ h₃ x₁ x₂ x₃⟩

end MixedTriangleDescent

end

end Papers.arxiv_2606_26129
