module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyavrat Deshpande, Gargi Lather,
   "Spectral properties of the resistance Laplacian with applications to data clustering and
   anomaly detection", arXiv:2609.04768, https://arxiv.org/abs/2609.04768. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2609_04768.DeviationSpectrum

/-!
# Fundamental Subspaces and Rank of the Resistance Deviation Operator

Formalizes the complete characterization of the kernel, image, and rank of the resistance
deviation operator `T` across all three zero-deviation regimes on any finite graph `G`:
(i) positive zero-deviation multiplicity `m_0 > 0`, (ii) no zero deviations (`m_0 = 0`) with
nonzero reciprocal-deviation sum `s ≠ 0`, and (iii) no zero deviations (`m_0 = 0`) with
vanishing reciprocal-deviation sum `s = 0`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_04768.zeroDeviationFinset`,
  `Papers.arxiv_2609_04768.zeroDeviationCount`,
  `Papers.arxiv_2609_04768.invDeviationSum`,
  `Papers.arxiv_2609_04768.isUnit_resistanceDeviationMatrix_of_zeroDeviationCount_eq_zero`,
  `Papers.arxiv_2609_04768.resistanceDeviationMatrix_inv_eq_diagonal`:
  the zero-deviation vertex set `Z = {i ∈ V : δ_i = 0}`, count `m_0 = |Z|`, reciprocal-deviation
  sum `s = ∑ i, δ_i⁻¹`, and invertibility and explicit inverse of `Δ` when `m_0 = 0`.
- `Papers.arxiv_2609_04768.disjoint_span_one_ker_deviation_inf_oneOrthogonal`,
  `Papers.arxiv_2609_04768.ker_resistanceDeviationOp_of_pos`,
  `Papers.arxiv_2609_04768.finrank_ker_resistanceDeviationOp_of_pos`,
  `Papers.arxiv_2609_04768.linearIndependent_centeringProj_single_compl_zero`,
  `Papers.arxiv_2609_04768.range_resistanceDeviationOp_eq_constOn_zero_of_pos`,
  `Papers.arxiv_2609_04768.range_resistanceDeviationOp_eq_span_proj_of_pos`,
  `Papers.arxiv_2609_04768.rank_resistanceDeviationOp_of_pos`:
  regime `m_0 > 0` (`ker T = span{1} ⊕ (ker Δ ∩ 1⊥)`, both descriptions of `Im T`, linear
  independence of `{P e_i : i ∉ Z}`, and `rank T = |V| - m_0`).
- `Papers.arxiv_2609_04768.ker_resistanceDeviationOp_of_zero_of_ne_zero`,
  `Papers.arxiv_2609_04768.range_resistanceDeviationOp_of_zero_of_ne_zero`,
  `Papers.arxiv_2609_04768.rank_resistanceDeviationOp_of_zero_of_ne_zero`:
  regime `m_0 = 0, s ≠ 0` (`ker T = span{1}`, `Im T = 1⊥`, and `rank T = |V| - 1`).
- `Papers.arxiv_2609_04768.linearIndependent_one_and_inv_deviation_one`,
  `Papers.arxiv_2609_04768.ker_resistanceDeviationOp_of_zero_of_eq_zero`,
  `Papers.arxiv_2609_04768.range_resistanceDeviationOp_of_zero_of_eq_zero`,
  `Papers.arxiv_2609_04768.rank_resistanceDeviationOp_of_zero_of_eq_zero`:
  regime `m_0 = 0, s = 0` (linear independence of `1` and `Δ⁻¹ 1`,
  `ker T = span{1, Δ⁻¹ 1}`, `Im T = {y : 1ᵀ y = 0 ∧ 1ᵀ Δ⁻¹ y = 0}`, and `rank T = |V| - 2`).

## Source correspondence

`29aug.tex` (`arXiv:2609.04768v1`), Section 2.1, Corollary 2.6
(`funda subspaces T`, lines 700–899).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04768

open Matrix SimpleGraph

/-! ### 1. Zero-Deviation Locus, Count `m_0`, Reciprocal Sum `s`, and Invertibility of `Δ` -/

section ZeroDeviationAndInverse

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex subset `Z = {i ∈ V : δ_i = 0}` of vertices with zero resistance deviation. -/
noncomputable def zeroDeviationFinset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  deviationLevelSet G 0

theorem zeroDeviationFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    zeroDeviationFinset G = deviationLevelSet G 0 := by rfl

@[simp, grind =]
theorem mem_zeroDeviationFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj] {i : V} :
    i ∈ zeroDeviationFinset G ↔ resistanceDeviation G i = 0 :=
  mem_deviationLevelSet_iff

/-- The number `m_0 = |Z|` of vertices with zero resistance deviation. -/
noncomputable def zeroDeviationCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (zeroDeviationFinset G).card

theorem zeroDeviationCount_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    zeroDeviationCount G = (zeroDeviationFinset G).card := by rfl

/-- `zeroDeviationCount G` coincides with `deviationMultiplicity G 0`. -/
theorem zeroDeviationCount_eq_deviationMultiplicity_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    zeroDeviationCount G = deviationMultiplicity G 0 := by
  rw [zeroDeviationCount_def, zeroDeviationFinset_def, deviationMultiplicity_def]

/-- `0 < zeroDeviationCount G` holds if and only if some vertex has zero resistance deviation. -/
theorem zeroDeviationCount_pos_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    0 < zeroDeviationCount G ↔ ∃ i : V, resistanceDeviation G i = 0 := by
  simp [zeroDeviationCount_def, Finset.card_pos, Finset.Nonempty]

/-- `zeroDeviationCount G = 0` holds if and only if every vertex has nonzero resistance
deviation. -/
theorem zeroDeviationCount_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    zeroDeviationCount G = 0 ↔ ∀ i : V, resistanceDeviation G i ≠ 0 := by
  simp [zeroDeviationCount_def, Finset.ext_iff]

/-- Sum `s = ∑ i : V, δ_i⁻¹` of the reciprocal resistance deviations of `G`. -/
noncomputable def invDeviationSum (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i : V, (resistanceDeviation G i)⁻¹

theorem invDeviationSum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    invDeviationSum G = ∑ i : V, (resistanceDeviation G i)⁻¹ := by rfl

/-- `invDeviationSum G` equals the value of `deviationSecularFun G` at `0`. -/
theorem invDeviationSum_eq_deviationSecularFun_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    invDeviationSum G = deviationSecularFun G 0 := by
  rw [invDeviationSum_def, deviationSecularFun_zero_eq]

private lemma resistanceDeviationMatrix_mul_diagonal_inv {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm0 : zeroDeviationCount G = 0) :
    resistanceDeviationMatrix G *
        Matrix.diagonal (fun i ↦ (resistanceDeviation G i)⁻¹) = 1 := by
  have hδ := zeroDeviationCount_eq_zero_iff.mp hm0
  rw [resistanceDeviationMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i : V ↦ resistanceDeviation G i * (resistanceDeviation G i)⁻¹) =
      fun _ ↦ 1 :=
    funext fun i ↦ mul_inv_cancel₀ (hδ i)
  rw [h1, Matrix.diagonal_one]

private lemma diagonal_inv_mul_resistanceDeviationMatrix {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm0 : zeroDeviationCount G = 0) :
    Matrix.diagonal (fun i ↦ (resistanceDeviation G i)⁻¹) *
        resistanceDeviationMatrix G = 1 := by
  have hδ := zeroDeviationCount_eq_zero_iff.mp hm0
  rw [resistanceDeviationMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i : V ↦ (resistanceDeviation G i)⁻¹ * resistanceDeviation G i) =
      fun _ ↦ 1 :=
    funext fun i ↦ inv_mul_cancel₀ (hδ i)
  rw [h1, Matrix.diagonal_one]

/-- When `zeroDeviationCount G = 0`, the resistance deviation matrix `Δ` is invertible. -/
theorem isUnit_resistanceDeviationMatrix_of_zeroDeviationCount_eq_zero
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : zeroDeviationCount G = 0) :
    IsUnit (resistanceDeviationMatrix G) :=
  isUnit_iff_exists.mpr ⟨Matrix.diagonal fun i ↦ (resistanceDeviation G i)⁻¹,
    resistanceDeviationMatrix_mul_diagonal_inv hm0,
    diagonal_inv_mul_resistanceDeviationMatrix hm0⟩

/-- Explicit diagonal formula for `Δ⁻¹` when `zeroDeviationCount G = 0`. -/
theorem resistanceDeviationMatrix_inv_eq_diagonal
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : zeroDeviationCount G = 0) :
    (resistanceDeviationMatrix G)⁻¹ =
      Matrix.diagonal fun i ↦ (resistanceDeviation G i)⁻¹ :=
  Matrix.inv_eq_right_inv (resistanceDeviationMatrix_mul_diagonal_inv hm0)

/-- Coordinatewise formula `((Δ⁻¹ *ᵥ 1) i) = δ_i⁻¹` when `zeroDeviationCount G = 0`. -/
theorem resistanceDeviationMatrix_inv_mulVec_one_apply
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : zeroDeviationCount G = 0) (i : V) :
    ((resistanceDeviationMatrix G)⁻¹ *ᵥ (1 : V → ℝ)) i = (resistanceDeviation G i)⁻¹ := by
  rw [resistanceDeviationMatrix_inv_eq_diagonal hm0, Matrix.mulVec_diagonal,
    Pi.one_apply, mul_one]

/-- When `zeroDeviationCount G = 0`, `Δ⁻¹ *ᵥ 1` coincides with `deviationSecularVec G 0`. -/
theorem resistanceDeviationMatrix_inv_mulVec_one_eq_secularVec
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : zeroDeviationCount G = 0) :
    (resistanceDeviationMatrix G)⁻¹ *ᵥ (1 : V → ℝ) = deviationSecularVec G 0 := by
  ext i
  rw [resistanceDeviationMatrix_inv_mulVec_one_apply hm0, deviationSecularVec_apply, sub_zero]

private lemma isSymm_resistanceDeviationMatrix_inv
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : zeroDeviationCount G = 0) :
    (resistanceDeviationMatrix G)⁻¹.IsSymm := by
  rw [resistanceDeviationMatrix_inv_eq_diagonal hm0]
  exact Matrix.isSymm_diagonal _

end ZeroDeviationAndInverse

/-! ### 2. Orthogonal Decomposition Helpers and Regime (i): `m_0 > 0` -/

section RegimePos

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eq_mean_smul_one_add_centeringProj (x : V → ℝ) :
    x = ((Fintype.card V : ℝ)⁻¹ * ∑ k : V, x k) • (1 : V → ℝ) +
      Matrix.centeringProj V *ᵥ x := by
  ext i
  simp [Matrix.centeringProj_mulVec_apply]

private lemma resistanceDeviationOp_mulVec_centeringProj [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    resistanceDeviationOp G *ᵥ (Matrix.centeringProj V *ᵥ x) =
      resistanceDeviationOp G *ᵥ x := by
  rw [Matrix.mulVec_mulVec, resistanceDeviationOp_eq_proj_conj,
    Matrix.mul_assoc (Matrix.centeringProj V * resistanceDeviationMatrix G),
    Matrix.centeringProj_mul_centeringProj]

private lemma dotProduct_mulVec_eq_zero_of_mem_ker
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ}
    (hu : u ∈ LinearMap.ker (resistanceDeviationOp G).mulVecLin) (x : V → ℝ) :
    u ⬝ᵥ (resistanceDeviationOp G *ᵥ x) = 0 := by
  have h0 : resistanceDeviationOp G *ᵥ u = 0 := LinearMap.mem_ker.mp hu
  rw [(isSymm_resistanceDeviationOp G).dotProduct_mulVec_comm, h0, dotProduct_zero]

private lemma rank_add_finrank_ker_resistanceDeviationOp
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (resistanceDeviationOp G).rank +
      Module.finrank ℝ (LinearMap.ker (resistanceDeviationOp G).mulVecLin) =
      Fintype.card V := by
  change Module.finrank ℝ (LinearMap.range (resistanceDeviationOp G).mulVecLin) +
    Module.finrank ℝ (LinearMap.ker (resistanceDeviationOp G).mulVecLin) = Fintype.card V
  rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

omit [Fintype V] [DecidableEq V] in
private lemma one_ne_zero_vec [Nonempty V] : (1 : V → ℝ) ≠ 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact fun h ↦ one_ne_zero (congrFun h v₀)

omit [Fintype V] [DecidableEq V] in
private lemma finrank_span_one [Nonempty V] :
    Module.finrank ℝ (ℝ ∙ (1 : V → ℝ)) = 1 :=
  finrank_span_singleton one_ne_zero_vec

omit [DecidableEq V] in
private noncomputable def coordSumLinearMap : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : V, x i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

omit [DecidableEq V] in
private lemma finrank_oneOrthogonal [Nonempty V] :
    Module.finrank ℝ (oneOrthogonal V) = Fintype.card V - 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hker : oneOrthogonal V = LinearMap.ker (coordSumLinearMap (V := V)) := by
    ext x
    rw [mem_oneOrthogonal_iff, LinearMap.mem_ker]
    rfl
  have hsurj : LinearMap.range (coordSumLinearMap (V := V)) = ⊤ :=
    Submodule.eq_top_iff'.mpr fun c ↦
      ⟨Pi.single v₀ c, by simp [coordSumLinearMap]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (coordSumLinearMap (V := V))
  rw [hsurj, finrank_top, Module.finrank_self, ← hker, Module.finrank_pi] at hrk
  omega

/-- `span{1}` and `ker Δ ∩ 1⊥` intersect trivially on any nonempty graph. -/
theorem disjoint_span_one_ker_deviation_inf_oneOrthogonal [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint (ℝ ∙ (1 : V → ℝ))
      (LinearMap.ker (resistanceDeviationMatrix G).mulVecLin ⊓ oneOrthogonal V) := by
  rw [Submodule.disjoint_def]
  intro x hx1 hxK
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
  have hsum := mem_oneOrthogonal_iff.mp hxK.2
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  have hc0 : c = 0 :=
    (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp [hc0]

private lemma ker_deviation_inf_oneOrthogonal_eq_levelSubspace_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    LinearMap.ker (resistanceDeviationMatrix G).mulVecLin ⊓ oneOrthogonal V =
      deviationLevelSubspace G 0 := by
  ext x
  rw [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    mem_deviationLevelSubspace_iff, and_congr_left_iff]
  intro _
  rw [funext_iff]
  simp only [resistanceDeviationMatrix_mulVec_apply, Pi.zero_apply, mul_eq_zero,
    mem_deviationLevelSet_iff]
  exact ⟨fun h j hj ↦ (h j).resolve_left hj, fun h j ↦ by
    by_cases hj : resistanceDeviation G j = 0
    · exact Or.inl hj
    · exact Or.inr (h j hj)⟩

private lemma ker_resistanceDeviationOp_eq_span_one_sup [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    LinearMap.ker (resistanceDeviationOp G).mulVecLin =
      (ℝ ∙ (1 : V → ℝ)) ⊔
        (LinearMap.ker (resistanceDeviationOp G).mulVecLin ⊓ oneOrthogonal V) := by
  apply le_antisymm
  · intro x hx
    let a : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ k : V, x k
    let y : V → ℝ := Matrix.centeringProj V *ᵥ x
    have hy_ker : y ∈ LinearMap.ker (resistanceDeviationOp G).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, resistanceDeviationOp_mulVec_centeringProj]
      exact LinearMap.mem_ker.mp hx
    rw [eq_mean_smul_one_add_centeringProj x]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨a, rfl⟩)
      ⟨hy_ker, centeringProj_mulVec_mem_oneOrthogonal x⟩
  · refine sup_le ?_ inf_le_left
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact resistanceDeviationOp_mulVec_one G

private lemma oneOrthogonal_inf_eigenspace_zero_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    oneOrthogonal V ⊓ Module.End.eigenspace (resistanceDeviationOp G).mulVecLin 0 =
      LinearMap.ker (resistanceDeviationOp G).mulVecLin ⊓ oneOrthogonal V := by
  ext y
  simp [and_comm]

/-- **Kernel of `T` when `m_0 > 0`**:
`ker T = span{1} ⊕ (ker Δ ∩ 1⊥)`. -/
theorem ker_resistanceDeviationOp_of_pos [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : 0 < zeroDeviationCount G) :
    LinearMap.ker (resistanceDeviationOp G).mulVecLin =
      (ℝ ∙ (1 : V → ℝ)) ⊔
        (LinearMap.ker (resistanceDeviationMatrix G).mulVecLin ⊓ oneOrthogonal V) := by
  obtain ⟨j₀, hj₀⟩ := zeroDeviationCount_pos_iff.mp hm0
  obtain ⟨i₀, hi₀⟩ := exists_distinctDeviation_eq G j₀
  have hi₀_zero : distinctDeviation G i₀ = 0 := hi₀.trans hj₀
  have hK : LinearMap.ker (resistanceDeviationOp G).mulVecLin ⊓ oneOrthogonal V =
      LinearMap.ker (resistanceDeviationMatrix G).mulVecLin ⊓ oneOrthogonal V := by
    rw [← oneOrthogonal_inf_eigenspace_zero_eq, ← hi₀_zero,
      ← deviationLevelSubspace_eq_eigenspace_oneOrthogonal G i₀, hi₀_zero,
      ker_deviation_inf_oneOrthogonal_eq_levelSubspace_zero]
  rw [ker_resistanceDeviationOp_eq_span_one_sup, hK]

/-- **Nullity of `T` when `m_0 > 0`**: `dim(ker T) = m_0`. -/
theorem finrank_ker_resistanceDeviationOp_of_pos [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : 0 < zeroDeviationCount G) :
    Module.finrank ℝ (LinearMap.ker (resistanceDeviationOp G).mulVecLin) =
      zeroDeviationCount G := by
  rw [ker_resistanceDeviationOp_of_pos hm0]
  set K := LinearMap.ker (resistanceDeviationMatrix G).mulVecLin ⊓ oneOrthogonal V
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ (1 : V → ℝ)) K
  rw [(disjoint_span_one_ker_deviation_inf_oneOrthogonal G).eq_bot, finrank_bot,
    add_zero, finrank_span_one] at hsup
  obtain ⟨j₀, hj₀⟩ := zeroDeviationCount_pos_iff.mp hm0
  obtain ⟨i₀, hi₀⟩ := exists_distinctDeviation_eq G j₀
  have hi₀_zero : distinctDeviation G i₀ = 0 := hi₀.trans hj₀
  have hfinK : Module.finrank ℝ K = zeroDeviationCount G - 1 := by
    rw [show K = deviationLevelSubspace G (distinctDeviation G i₀) by
        rw [hi₀_zero]; exact ker_deviation_inf_oneOrthogonal_eq_levelSubspace_zero G,
      finrank_deviationLevelSubspace_distinctDeviation G i₀, hi₀_zero,
      ← zeroDeviationCount_eq_deviationMultiplicity_zero]
  omega

/-- **Linear independence of `{P e_i : i ∉ Z}` when `m_0 > 0`.** -/
theorem linearIndependent_centeringProj_single_compl_zero
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : 0 < zeroDeviationCount G) :
    LinearIndependent ℝ
      (fun i : {i : V // i ∉ zeroDeviationFinset G} ↦
        Matrix.centeringProj V *ᵥ Pi.single i.1 (1 : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let u : V → ℝ :=
    ∑ j : {i : V // i ∉ zeroDeviationFinset G}, g j • Pi.single j.1 (1 : ℝ)
  have hPu : Matrix.centeringProj V *ᵥ u = 0 := by
    simpa only [u, Matrix.mulVec_sum, Matrix.mulVec_smul] using hg
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hm0
  have huz₀ : u z₀ = 0 := by
    simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hzj : z₀ ≠ j.1 := fun h ↦ j.2 (h ▸ hz₀)
    rw [Pi.single_eq_of_ne hzj, mul_zero]
  have hmean : (Fintype.card V : ℝ)⁻¹ * ∑ v : V, u v = 0 := by
    have hz := congrFun hPu z₀
    rw [Matrix.centeringProj_mulVec_apply, huz₀, zero_sub, Pi.zero_apply, neg_eq_zero] at hz
    exact hz
  intro i
  have hui : u i.1 = g i := by
    simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i.1 ≠ j.1 := fun h ↦ hji (Subtype.ext h.symm)
      rw [Pi.single_eq_of_ne hij, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hi := congrFun hPu i.1
  rw [Matrix.centeringProj_mulVec_apply, hui, hmean, sub_zero, Pi.zero_apply] at hi
  exact hi

private def constOnZeroSubmodule (G : SimpleGraph V) [DecidableRel G.Adj] :
    Submodule ℝ (V → ℝ) where
  carrier := {y : V → ℝ | y ∈ oneOrthogonal V ∧
    ∀ i ∈ zeroDeviationFinset G, ∀ j ∈ zeroDeviationFinset G, y i = y j}
  add_mem' {_ _} hx hy := ⟨(oneOrthogonal V).add_mem hx.1 hy.1,
    fun i hi j hj ↦ by simp [hx.2 i hi j hj, hy.2 i hi j hj]⟩
  zero_mem' := ⟨(oneOrthogonal V).zero_mem, fun _ _ _ _ ↦ rfl⟩
  smul_mem' c {_} hx := ⟨(oneOrthogonal V).smul_mem c hx.1,
    fun i hi j hj ↦ by simp [hx.2 i hi j hj]⟩

private lemma span_proj_eq_constOnZeroSubmodule
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : 0 < zeroDeviationCount G) :
    Submodule.span ℝ
      ((fun i : V ↦ Matrix.centeringProj V *ᵥ Pi.single i (1 : ℝ)) ''
        {i : V | i ∉ zeroDeviationFinset G}) = constOnZeroSubmodule G := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro w ⟨k, hk, rfl⟩
    refine ⟨centeringProj_mulVec_mem_oneOrthogonal _, fun i hi j hj ↦ ?_⟩
    have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
    have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
    simp [Matrix.centeringProj_mulVec_apply, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk]
  · intro y hy
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hm0
    let u : V → ℝ := y - y z₀ • (1 : V → ℝ)
    have hu_eq : u = ∑ i : {i : V // i ∉ zeroDeviationFinset G},
        u i.1 • Pi.single i.1 (1 : ℝ) := by
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hv : v ∈ zeroDeviationFinset G
      · have huv : u v = 0 := by
          simp [u, hy.2 v hv z₀ hz₀]
        rw [huv, eq_comm]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hvi : v ≠ i.1 := fun h ↦ i.2 (h ▸ hv)
        rw [Pi.single_eq_of_ne hvi, mul_zero]
      · rw [Finset.sum_eq_single ⟨v, hv⟩]
        · simp
        · intro j _ hjv
          have hvj : v ≠ j.1 := fun h ↦ hjv (Subtype.ext h.symm)
          rw [Pi.single_eq_of_ne hvj, mul_zero]
        · exact fun h ↦ absurd
            (Finset.mem_univ (⟨v, hv⟩ : {i : V // i ∉ zeroDeviationFinset G})) h
    have hPu : Matrix.centeringProj V *ᵥ u = y := by
      rw [show u = y - y z₀ • (1 : V → ℝ) from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul,
        (centeringProj_mulVec_eq_self_iff (V := V)).mpr hy.1,
        Matrix.centeringProj_mulVec_one, smul_zero, sub_zero]
    rw [← hPu, hu_eq, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Matrix.mulVec_smul]
    have hmem : Matrix.centeringProj V *ᵥ Pi.single i.1 (1 : ℝ) ∈
        (fun k : V ↦ Matrix.centeringProj V *ᵥ Pi.single k (1 : ℝ)) ''
          {k : V | k ∉ zeroDeviationFinset G} := ⟨i.1, i.2, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

private lemma range_resistanceDeviationOp_eq_constOnZeroSubmodule [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : 0 < zeroDeviationCount G) :
    LinearMap.range (resistanceDeviationOp G).mulVecLin = constOnZeroSubmodule G := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    refine ⟨resistanceDeviationOp_mulVec_mem_oneOrthogonal G x, fun i hi j hj ↦ ?_⟩
    let v : V → ℝ := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
    have hv1 : v ∈ oneOrthogonal V := by simp [v, mem_oneOrthogonal_iff]
    have hvΔ : v ∈ LinearMap.ker (resistanceDeviationMatrix G).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext k
      by_cases hki : k = i
      · subst hki
        simp [v, mem_zeroDeviationFinset_iff.mp hi]
      · by_cases hkj : k = j
        · subst hkj
          simp [v, mem_zeroDeviationFinset_iff.mp hj]
        · simp [v, hki, hkj]
    have hv_ker : v ∈ LinearMap.ker (resistanceDeviationOp G).mulVecLin := by
      rw [ker_resistanceDeviationOp_of_pos hm0]
      exact Submodule.mem_sup_right ⟨hvΔ, hv1⟩
    have hdot := dotProduct_mulVec_eq_zero_of_mem_ker G hv_ker x
    have hvi : Pi.single i (1 : ℝ) ⬝ᵥ (resistanceDeviationOp G *ᵥ x) =
        (resistanceDeviationOp G *ᵥ x) i := by simp [dotProduct, Pi.single_apply]
    have hvj : Pi.single j (1 : ℝ) ⬝ᵥ (resistanceDeviationOp G *ᵥ x) =
        (resistanceDeviationOp G *ᵥ x) j := by simp [dotProduct, Pi.single_apply]
    rw [show v = Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) from rfl,
      sub_dotProduct, hvi, hvj] at hdot
    exact sub_eq_zero.mp hdot
  · rw [← span_proj_eq_constOnZeroSubmodule hm0]
    have himg : ((fun i : V ↦ Matrix.centeringProj V *ᵥ Pi.single i (1 : ℝ)) ''
        {i : V | i ∉ zeroDeviationFinset G}) =
        Set.range (fun i : {i : V // i ∉ zeroDeviationFinset G} ↦
          Matrix.centeringProj V *ᵥ Pi.single i.1 (1 : ℝ)) := by
      ext w; simp
    rw [himg, finrank_span_eq_card (linearIndependent_centeringProj_single_compl_zero hm0)]
    have hcard : Fintype.card {i : V // i ∉ zeroDeviationFinset G} =
        Fintype.card V - zeroDeviationCount G := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, ← zeroDeviationCount_def]
    have hrk := rank_add_finrank_ker_resistanceDeviationOp G
    rw [finrank_ker_resistanceDeviationOp_of_pos hm0] at hrk
    change (resistanceDeviationOp G).rank = _
    omega

/-- **First image formula for `T` when `m_0 > 0`**:
`Im T = {y ∈ 1⊥ : ∀ i ∈ Z, ∀ j ∈ Z, y i = y j}`. -/
theorem range_resistanceDeviationOp_eq_constOn_zero_of_pos [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : 0 < zeroDeviationCount G) :
    (LinearMap.range (resistanceDeviationOp G).mulVecLin : Set (V → ℝ)) =
      {y : V → ℝ | y ∈ oneOrthogonal V ∧
        ∀ i ∈ zeroDeviationFinset G, ∀ j ∈ zeroDeviationFinset G, y i = y j} :=
  congrArg SetLike.coe (range_resistanceDeviationOp_eq_constOnZeroSubmodule hm0)

/-- **Second image formula for `T` when `m_0 > 0`**:
`Im T = span{P e_i : i ∉ Z}`. -/
theorem range_resistanceDeviationOp_eq_span_proj_of_pos [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : 0 < zeroDeviationCount G) :
    LinearMap.range (resistanceDeviationOp G).mulVecLin =
      Submodule.span ℝ
        ((fun i : V ↦ Matrix.centeringProj V *ᵥ Pi.single i (1 : ℝ)) ''
          {i : V | i ∉ zeroDeviationFinset G}) :=
  (range_resistanceDeviationOp_eq_constOnZeroSubmodule hm0).trans
    (span_proj_eq_constOnZeroSubmodule hm0).symm

/-- **Rank of `T` when `m_0 > 0`**: `rank T = |V| - m_0`. -/
theorem rank_resistanceDeviationOp_of_pos [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm0 : 0 < zeroDeviationCount G) :
    (resistanceDeviationOp G).rank = Fintype.card V - zeroDeviationCount G := by
  have hrk := rank_add_finrank_ker_resistanceDeviationOp G
  rw [finrank_ker_resistanceDeviationOp_of_pos hm0] at hrk
  omega

end RegimePos

/-! ### 3. Regime (ii): `m_0 = 0` and `s ≠ 0` -/

section RegimeZeroNeZero

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Kernel of `T` when `m_0 = 0` and `s ≠ 0`**: `ker T = span{1}`. -/
theorem ker_resistanceDeviationOp_of_zero_of_ne_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm0 : zeroDeviationCount G = 0) (hs : invDeviationSum G ≠ 0) :
    LinearMap.ker (resistanceDeviationOp G).mulVecLin = (ℝ ∙ (1 : V → ℝ)) := by
  have hδ := zeroDeviationCount_eq_zero_iff.mp hm0
  have hf0 : deviationSecularFun G 0 ≠ 0 :=
    invDeviationSum_eq_deviationSecularFun_zero G ▸ hs
  have hbot : LinearMap.ker (resistanceDeviationOp G).mulVecLin ⊓ oneOrthogonal V = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hy_ker, hy1⟩
    have hTy : resistanceDeviationOp G *ᵥ y = (0 : ℝ) • y := by
      simpa using LinearMap.mem_ker.mp hy_ker
    obtain ⟨c, hc, rfl⟩ := (eigenvector_oneOrthogonal_of_not_mem_iff hδ).mp ⟨hy1, hTy⟩
    have hc0 : c = 0 := by_contra fun hcne ↦ hf0 (hc hcne)
    simp [hc0]
  rw [ker_resistanceDeviationOp_eq_span_one_sup, hbot, sup_bot_eq]

/-- **Image of `T` when `m_0 = 0` and `s ≠ 0`**: `Im T = 1⊥`. -/
theorem range_resistanceDeviationOp_of_zero_of_ne_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm0 : zeroDeviationCount G = 0) (hs : invDeviationSum G ≠ 0) :
    LinearMap.range (resistanceDeviationOp G).mulVecLin = oneOrthogonal V := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    exact resistanceDeviationOp_mulVec_mem_oneOrthogonal G x
  · have hrk := rank_add_finrank_ker_resistanceDeviationOp G
    rw [ker_resistanceDeviationOp_of_zero_of_ne_zero hm0 hs, finrank_span_one] at hrk
    change (resistanceDeviationOp G).rank = Module.finrank ℝ (oneOrthogonal V)
    rw [finrank_oneOrthogonal]
    omega

/-- **Rank of `T` when `m_0 = 0` and `s ≠ 0`**: `rank T = |V| - 1`. -/
theorem rank_resistanceDeviationOp_of_zero_of_ne_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm0 : zeroDeviationCount G = 0) (hs : invDeviationSum G ≠ 0) :
    (resistanceDeviationOp G).rank = Fintype.card V - 1 := by
  have hrk := rank_add_finrank_ker_resistanceDeviationOp G
  rw [ker_resistanceDeviationOp_of_zero_of_ne_zero hm0 hs, finrank_span_one] at hrk
  omega

end RegimeZeroNeZero

/-! ### 4. Regime (iii): `m_0 = 0` and `s = 0` -/

section RegimeZeroEqZero

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma one_dotProduct_inv_deviation_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm0 : zeroDeviationCount G = 0) :
    (1 : V → ℝ) ⬝ᵥ ((resistanceDeviationMatrix G)⁻¹ *ᵥ (1 : V → ℝ)) =
      invDeviationSum G := by
  simp only [dotProduct, Pi.one_apply, one_mul,
    resistanceDeviationMatrix_inv_mulVec_one_apply hm0, invDeviationSum_def]

private lemma inv_deviation_one_ne_zero [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm0 : zeroDeviationCount G = 0) :
    (resistanceDeviationMatrix G)⁻¹ *ᵥ (1 : V → ℝ) ≠ 0 := by
  rw [resistanceDeviationMatrix_inv_mulVec_one_eq_secularVec hm0]
  exact deviationSecularVec_ne_zero (zeroDeviationCount_eq_zero_iff.mp hm0)

/-- **Linear independence of `1` and `Δ⁻¹ 1` when `m_0 = 0` and `s = 0`.** -/
theorem linearIndependent_one_and_inv_deviation_one [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm0 : zeroDeviationCount G = 0) (hs : invDeviationSum G = 0) :
    LinearIndependent ℝ
      ![(1 : V → ℝ), (resistanceDeviationMatrix G)⁻¹ *ᵥ (1 : V → ℝ)] := by
  set w := (resistanceDeviationMatrix G)⁻¹ *ᵥ (1 : V → ℝ)
  have hw_ne : w ≠ 0 := inv_deviation_one_ne_zero hm0
  have h1w : (1 : V → ℝ) ⬝ᵥ w = 0 := (one_dotProduct_inv_deviation_one hm0).trans hs
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg0 : g 0 = 0 := by
    have hdot := congrArg ((1 : V → ℝ) ⬝ᵥ ·) hg
    simp only [dotProduct_zero, dotProduct_add, dotProduct_smul, h1w, smul_eq_mul,
      mul_zero, add_zero] at hdot
    have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
    rw [h11] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hg
    exact (smul_eq_zero.mp hg).resolve_right hw_ne
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- **Kernel of `T` when `m_0 = 0` and `s = 0`**:
`ker T = span{1, Δ⁻¹ 1}`. -/
theorem ker_resistanceDeviationOp_of_zero_of_eq_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm0 : zeroDeviationCount G = 0) (hs : invDeviationSum G = 0) :
    LinearMap.ker (resistanceDeviationOp G).mulVecLin =
      Submodule.span ℝ {(1 : V → ℝ), (resistanceDeviationMatrix G)⁻¹ *ᵥ (1 : V → ℝ)} := by
  have hδ := zeroDeviationCount_eq_zero_iff.mp hm0
  have hf0 : deviationSecularFun G 0 = 0 :=
    invDeviationSum_eq_deviationSecularFun_zero G ▸ hs
  have hspan : LinearMap.ker (resistanceDeviationOp G).mulVecLin ⊓ oneOrthogonal V =
      ℝ ∙ ((resistanceDeviationMatrix G)⁻¹ *ᵥ (1 : V → ℝ)) := by
    rw [← oneOrthogonal_inf_eigenspace_zero_eq,
      eigenspace_oneOrthogonal_eq_span_of_secular_eq_zero hδ hf0,
      resistanceDeviationMatrix_inv_mulVec_one_eq_secularVec hm0]
  rw [ker_resistanceDeviationOp_eq_span_one_sup, hspan, ← Submodule.span_union,
    Set.singleton_union]

private lemma finrank_ker_resistanceDeviationOp_of_zero_of_eq_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm0 : zeroDeviationCount G = 0) (hs : invDeviationSum G = 0) :
    Module.finrank ℝ (LinearMap.ker (resistanceDeviationOp G).mulVecLin) = 2 := by
  rw [ker_resistanceDeviationOp_of_zero_of_eq_zero hm0 hs]
  have hrange : ({(1 : V → ℝ), (resistanceDeviationMatrix G)⁻¹ *ᵥ (1 : V → ℝ)} :
      Set (V → ℝ)) =
      Set.range ![(1 : V → ℝ), (resistanceDeviationMatrix G)⁻¹ *ᵥ (1 : V → ℝ)] := by
    ext v
    simp [or_comm]
  rw [hrange, finrank_span_eq_card (linearIndependent_one_and_inv_deviation_one hm0 hs),
    Fintype.card_fin]

private noncomputable def twoConstraintLinearMap (G : SimpleGraph V) [DecidableRel G.Adj] :
    (V → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun y := ![(1 : V → ℝ) ⬝ᵥ y, (1 : V → ℝ) ⬝ᵥ ((resistanceDeviationMatrix G)⁻¹ *ᵥ y)]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec_add, dotProduct_add]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec_smul, dotProduct_smul]

/-- **Image of `T` when `m_0 = 0` and `s = 0`**:
`Im T = {y : V → ℝ | 1 ⬝ᵥ y = 0 ∧ 1 ⬝ᵥ (Δ⁻¹ *ᵥ y) = 0}`. -/
theorem range_resistanceDeviationOp_of_zero_of_eq_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm0 : zeroDeviationCount G = 0) (hs : invDeviationSum G = 0) :
    (LinearMap.range (resistanceDeviationOp G).mulVecLin : Set (V → ℝ)) =
      {y : V → ℝ | (1 : V → ℝ) ⬝ᵥ y = 0 ∧
        (1 : V → ℝ) ⬝ᵥ ((resistanceDeviationMatrix G)⁻¹ *ᵥ y) = 0} := by
  set w := (resistanceDeviationMatrix G)⁻¹ *ᵥ (1 : V → ℝ)
  have hw_ne : w ≠ 0 := inv_deviation_one_ne_zero hm0
  have h1w : (1 : V → ℝ) ⬝ᵥ w = 0 := (one_dotProduct_inv_deviation_one hm0).trans hs
  have hw_dot : ∀ y : V → ℝ,
      (1 : V → ℝ) ⬝ᵥ ((resistanceDeviationMatrix G)⁻¹ *ᵥ y) = w ⬝ᵥ y := fun y ↦ by
    rw [(isSymm_resistanceDeviationMatrix_inv hm0).dotProduct_mulVec_comm,
      dotProduct_comm]
  have hker_set : (LinearMap.ker (twoConstraintLinearMap G) : Set (V → ℝ)) =
      {y : V → ℝ | (1 : V → ℝ) ⬝ᵥ y = 0 ∧
        (1 : V → ℝ) ⬝ᵥ ((resistanceDeviationMatrix G)⁻¹ *ᵥ y) = 0} := by
    ext y
    simp [funext_iff, Fin.forall_fin_two, twoConstraintLinearMap]
  rw [← hker_set]
  congr 1
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    have h1_ker : (1 : V → ℝ) ∈ LinearMap.ker (resistanceDeviationOp G).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, resistanceDeviationOp_mulVec_one]
    have hw_ker : w ∈ LinearMap.ker (resistanceDeviationOp G).mulVecLin := by
      rw [ker_resistanceDeviationOp_of_zero_of_eq_zero hm0 hs]
      exact Submodule.subset_span (by simp [w])
    rw [LinearMap.mem_ker]
    ext i
    fin_cases i
    · simpa [twoConstraintLinearMap] using
        dotProduct_mulVec_eq_zero_of_mem_ker G h1_ker x
    · change (1 : V → ℝ) ⬝ᵥ
        ((resistanceDeviationMatrix G)⁻¹ *ᵥ (resistanceDeviationOp G *ᵥ x)) = 0
      rw [hw_dot]
      exact dotProduct_mulVec_eq_zero_of_mem_ker G hw_ker x
  · have hsurj : LinearMap.range (twoConstraintLinearMap G) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro p
      have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hww : w ⬝ᵥ w ≠ 0 := dotProduct_self_eq_zero.not.mpr hw_ne
      refine ⟨(p 0 * (Fintype.card V : ℝ)⁻¹) • (1 : V → ℝ) + (p 1 * (w ⬝ᵥ w)⁻¹) • w, ?_⟩
      ext i
      fin_cases i
      · change (1 : V → ℝ) ⬝ᵥ
          ((p 0 * (Fintype.card V : ℝ)⁻¹) • (1 : V → ℝ) + (p 1 * (w ⬝ᵥ w)⁻¹) • w) = p 0
        have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, h11, h1w, smul_eq_mul,
          smul_eq_mul, mul_zero, add_zero, mul_assoc, inv_mul_cancel₀ hn, mul_one]
      · change (1 : V → ℝ) ⬝ᵥ ((resistanceDeviationMatrix G)⁻¹ *ᵥ
          ((p 0 * (Fintype.card V : ℝ)⁻¹) • (1 : V → ℝ) + (p 1 * (w ⬝ᵥ w)⁻¹) • w)) = p 1
        rw [hw_dot, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm w 1,
          h1w, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_assoc,
          inv_mul_cancel₀ hww, mul_one]
    have hrkΦ := LinearMap.finrank_range_add_finrank_ker (twoConstraintLinearMap G)
    rw [hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin] at hrkΦ
    have hrkT := rank_add_finrank_ker_resistanceDeviationOp G
    rw [finrank_ker_resistanceDeviationOp_of_zero_of_eq_zero hm0 hs] at hrkT
    change (resistanceDeviationOp G).rank = _
    omega

/-- **Rank of `T` when `m_0 = 0` and `s = 0`**: `rank T = |V| - 2`. -/
theorem rank_resistanceDeviationOp_of_zero_of_eq_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm0 : zeroDeviationCount G = 0) (hs : invDeviationSum G = 0) :
    (resistanceDeviationOp G).rank = Fintype.card V - 2 := by
  have hrk := rank_add_finrank_ker_resistanceDeviationOp G
  rw [finrank_ker_resistanceDeviationOp_of_zero_of_eq_zero hm0 hs] at hrk
  omega

end RegimeZeroEqZero

end Papers.arxiv_2609_04768
