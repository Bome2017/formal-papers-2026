module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshav Raj Acharya, "H-integrable solutions
   to 2d dimensional canonical systems", arXiv:2609.13208, https://arxiv.org/abs/2609.13208.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13208.GronwallAndIdentities

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Symplectic Isotropic Subspaces, Dimension Bounds, and Optimality

Formalizes the symplectic isotropic subspace theory and repaired Theorems 2.6 and 2.7 of
`arXiv:2609.13208` (`main.tex`, lines 294–398):

- `IsJIsotropic`, `jSympOrth`, `isJIsotropic_iff_le_jSympOrth`, and `finrank_le_of_isJIsotropic`:
  $J$-isotropic subspaces $W \subseteq \mathbb{C}^{2d}$, their symplectic orthogonal complements
  $W^{\perp_J}$, and the isotropic dimension bound $\dim_{\mathbb{C}} W \le d$.
- Repaired Theorem 2.6 (`inner_J_eq_sub_integral_of_tendsto`,
  `isJIsotropic_hIntegrableSubspace_iff_boundary_eq`,
  `finrank_hIntegrableSubspace_le_of_isJIsotropic`, `finrank_hIntegrableSubspace_le_of_boundary_eq`,
  `isLimitPointAtTop_of_boundary_eq`): exact characterization of when $\mathcal{S}$ is
  $J$-isotropic via the asymptotic boundary-energy identity
  $\lim_{N \to \infty} \langle Y(N,z)c_1, J Y(N,z)c_2 \rangle =
    (z - \bar{z}) \int_0^\infty \langle Y(t,z)c_1, H(t) Y(t,z)c_2 \rangle\,dt$,
  yielding $\dim_{\mathbb{C}} \mathcal{S} \le d$ (the limit-point case), contrasted with
  `not_isLimitPointAtTop_of_isLimitCircleAtTop` in the limit-circle case
  $\mathcal{S} = \mathbb{C}^{2d}$.
- Repaired Theorem 2.7 (`pos_tail_energy_of_coercive`, `posDefOn_tailGram_of_coercive`,
  `not_isHIntegrable_of_coercive_of_not_integrableOn_norm_sq`,
  `finrank_hIntegrableSubspace_eq_of_subspace_le_of_finrank_le`,
  `hIntegrableSubspace_eq_of_subspace_le_of_finrank_le`,
  `not_isHIntegrable_of_notMem_of_subspace_le_of_finrank_le`,
  `not_isHIntegrable_of_starProjection_ne_zero`):
  coercivity of $H(t)$ on a $d$-dimensional subspace $S \subseteq \mathcal{S}$ on $[T, \infty)$
  together with the limit-point bound $\dim_{\mathbb{C}} \mathcal{S} \le d$ implies
  $\mathcal{S} = S$, $\dim_{\mathbb{C}} \mathcal{S} = d$, strict positivity of the tail Gramian
  on $S \setminus \{0\}$, and infinite $H$-energy for every solution with a nonzero component in
  $S^\perp$.

## Main declarations

- `Papers.arxiv_2609_13208.IsJIsotropic`, `Papers.arxiv_2609_13208.jSympOrth`,
  `Papers.arxiv_2609_13208.isJIsotropic_iff_le_jSympOrth`,
  `Papers.arxiv_2609_13208.finrank_le_of_isJIsotropic`.
- `Papers.arxiv_2609_13208.tendsto_inner_J_solOfVec_atTop`,
  `Papers.arxiv_2609_13208.inner_J_eq_sub_integral_of_tendsto`,
  `Papers.arxiv_2609_13208.isJIsotropic_hIntegrableSubspace_iff_boundary_eq`,
  `Papers.arxiv_2609_13208.finrank_hIntegrableSubspace_le_of_isJIsotropic`,
  `Papers.arxiv_2609_13208.finrank_hIntegrableSubspace_le_of_boundary_eq`,
  `Papers.arxiv_2609_13208.isLimitPointAtTop_of_boundary_eq`,
  `Papers.arxiv_2609_13208.not_isLimitPointAtTop_of_isLimitCircleAtTop`.
- `Papers.arxiv_2609_13208.pos_tail_energy_of_coercive`,
  `Papers.arxiv_2609_13208.posDefOn_tailGram_of_coercive`,
  `Papers.arxiv_2609_13208.not_isHIntegrable_of_coercive_of_not_integrableOn_norm_sq`,
  `Papers.arxiv_2609_13208.finrank_hIntegrableSubspace_eq_of_subspace_le_of_finrank_le`,
  `Papers.arxiv_2609_13208.hIntegrableSubspace_eq_of_subspace_le_of_finrank_le`,
  `Papers.arxiv_2609_13208.not_isHIntegrable_of_starProjection_ne_zero`.

## Source correspondence

- `main.tex` (`arXiv:2609.13208`):
  - Symplectic isotropic preliminaries (lines 294–315): `IsJIsotropic`, `jSympOrth`,
    `isJIsotropic_iff_le_jSympOrth`, `finrank_le_of_isJIsotropic`.
  - Theorem 2.6 (lines 319–332): `tendsto_inner_J_solOfVec_atTop`,
    `inner_J_eq_sub_integral_of_tendsto`, `isJIsotropic_hIntegrableSubspace_iff_boundary_eq`,
    `finrank_hIntegrableSubspace_le_of_isJIsotropic`, `isLimitPointAtTop_of_boundary_eq`.
  - Theorem 2.7 (lines 335–394): `pos_tail_energy_of_coercive`, `posDefOn_tailGram_of_coercive`,
    `not_isHIntegrable_of_coercive_of_not_integrableOn_norm_sq`,
    `finrank_hIntegrableSubspace_eq_of_subspace_le_of_finrank_le`,
    `hIntegrableSubspace_eq_of_subspace_le_of_finrank_le`,
    `not_isHIntegrable_of_starProjection_ne_zero`.

## Formalization Notes

- Theorem 2.6 (`main.tex:319-332`) omits the asymptotic boundary-energy matching condition
  $\lim_{N \to \infty} y_1(N,z)^* J y_2(N,z) =
    (z - \bar{z}) \int_0^\infty y_1(t,z)^* H(t) y_2(t,z)\,dt$
  (for instance in the limit-circle case $H(t) = \frac{1}{2d} e^{-t} I_{2d}$ where
  $\dim_{\mathbb{C}} \mathcal{S} = 2d > d$); see `README.md#formalization-notes` and
  `Papers/arxiv_2609_13208/ErrataCounterexamples.lean`.
- Theorem 2.7 (`main.tex:335-394`) omits $S \subseteq \mathcal{S}$ and
  $\dim_{\mathbb{C}} \mathcal{S} \le d$ and invokes the false rank inequality
  $\mathrm{rank} \int_T^\infty Y^* H Y\,dt \le d$; see `README.md#formalization-notes` and
  `Papers/arxiv_2609_13208/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2609_13208

open Filter MeasureTheory Set Submodule
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### Symplectic Isotropic Subspaces in $\mathbb{C}^{2d}$ -/

section SymplecticIsotropic

/-- A $\mathbb{C}$-subspace `W` of `StateSpace d` is *$J$-isotropic* if the sesquilinear
symplectic pairing `⟪u, J v⟫` vanishes for all `u, v ∈ W`. -/
@[expose] def IsJIsotropic (d : ℕ) (W : Submodule ℂ (StateSpace d)) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, ⟪u, Matrix.toEuclideanLin (J d) v⟫_ℂ = 0

theorem isJIsotropic_iff (d : ℕ) (W : Submodule ℂ (StateSpace d)) :
    IsJIsotropic d W ↔ ∀ u ∈ W, ∀ v ∈ W, ⟪u, Matrix.toEuclideanLin (J d) v⟫_ℂ = 0 :=
  Iff.rfl

theorem isJIsotropic_mono {d : ℕ} {W₁ W₂ : Submodule ℂ (StateSpace d)}
    (hW : IsJIsotropic d W₂) (hle : W₁ ≤ W₂) : IsJIsotropic d W₁ :=
  fun u hu v hv ↦ hW u (hle hu) v (hle hv)

/-- The symplectic orthogonal complement `W^{\perp_J}` of a subspace `W` of `StateSpace d`. -/
def jSympOrth (d : ℕ) (W : Submodule ℂ (StateSpace d)) : Submodule ℂ (StateSpace d) where
  carrier := { x : StateSpace d | ∀ w ∈ W, ⟪x, Matrix.toEuclideanLin (J d) w⟫_ℂ = 0 }
  zero_mem' := fun _ _ ↦ inner_zero_left _
  add_mem' {x y} hx hy w hw := by
    rw [inner_add_left, hx w hw, hy w hw, add_zero]
  smul_mem' a {x} hx w hw := by
    rw [inner_smul_left, hx w hw, mul_zero]

@[simp]
theorem mem_jSympOrth_iff (d : ℕ) (W : Submodule ℂ (StateSpace d)) (x : StateSpace d) :
    x ∈ jSympOrth d W ↔ ∀ w ∈ W, ⟪x, Matrix.toEuclideanLin (J d) w⟫_ℂ = 0 :=
  Iff.rfl

/-- A subspace `W` is $J$-isotropic if and only if `W ≤ jSympOrth d W`. -/
theorem isJIsotropic_iff_le_jSympOrth (d : ℕ) (W : Submodule ℂ (StateSpace d)) :
    IsJIsotropic d W ↔ W ≤ jSympOrth d W :=
  Iff.rfl

/-- Multiplication by `J d` on `StateSpace d` is injective (since `J d * J d = -1`). -/
theorem toEuclideanLin_J_injective (d : ℕ) :
    Function.Injective (Matrix.toEuclideanLin (J d)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hsq : Matrix.toEuclideanLin (J d) (Matrix.toEuclideanLin (J d) v) = -v := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec, J_mul_J, Matrix.neg_mulVec]
  rw [hv, map_zero] at hsq
  exact neg_eq_zero.mp hsq.symm

/-- The complex vector space dimension of `StateSpace d = ℂ^{2d}` is `2 * d`. -/
theorem finrank_stateSpace (d : ℕ) : Module.finrank ℂ (StateSpace d) = 2 * d := by
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Every $J$-isotropic subspace `W` of `StateSpace d` satisfies `dim_ℂ W ≤ d`. -/
theorem finrank_le_of_isJIsotropic (d : ℕ) {W : Submodule ℂ (StateSpace d)}
    (hW : IsJIsotropic d W) :
    Module.finrank ℂ W ≤ d := by
  let f : W →ₗ[ℂ] Wᗮ :=
    { toFun := fun x ↦
        ⟨Matrix.toEuclideanLin (J d) x.1,
          (Submodule.mem_orthogonal W _).mpr fun w hw ↦ hW w hw x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun a x ↦ Subtype.ext (map_smul _ a x.1) }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : Matrix.toEuclideanLin (J d) x.1 = Matrix.toEuclideanLin (J d) y.1 :=
      congrArg Subtype.val hxy
    exact Subtype.ext (toEuclideanLin_J_injective d h1)
  have hle_orth : Module.finrank ℂ W ≤ Module.finrank ℂ Wᗮ :=
    LinearMap.finrank_le_finrank_of_injective hf_inj
  have hsum : Module.finrank ℂ W + Module.finrank ℂ Wᗮ = 2 * d := by
    rw [Submodule.finrank_add_finrank_orthogonal W, finrank_stateSpace d]
  omega

end SymplecticIsotropic

/-! ### Repaired Theorem 2.6: Boundary Symplectic Identity and Dimension Bound -/

section Theorem26

variable {d : ℕ}

private lemma tendsto_intervalIntegral_Ioi_of_integrableOn' {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun N : ℝ ↦ ∫ t in (0 : ℝ)..N, g t) atTop (𝓝 (∫ t in Ioi 0, g t)) := by
  have htend : Tendsto (fun N : ℝ ↦ ∫ t in Ioi 0, (Ioc 0 N).indicator g t)
      atTop (𝓝 (∫ t in Ioi 0, g t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ ‖g t‖) ?_ ?_ hg.norm ?_
    · refine Eventually.of_forall fun N ↦ ?_
      exact hg.aestronglyMeasurable.indicator measurableSet_Ioc
    · refine Eventually.of_forall fun N ↦ ae_of_all _ fun t ↦ ?_
      exact norm_indicator_le_norm_self g t
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun t ht ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t] with N hN
      simp [Set.indicator_of_mem (show t ∈ Ioc 0 N from ⟨ht, hN⟩)]
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  rw [intervalIntegral.integral_of_le hN,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self]

/-- Exact asymptotic limit of `⟪Y(N) c₁, J Y(N) c₂⟫` as `N → ∞` for $H$-integrable initial
vectors `c₁, c₂ ∈ hIntegrableSubspace hH z`. -/
theorem tendsto_inner_J_solOfVec_atTop [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {c₁ c₂ : StateSpace d}
    (hc₁ : c₁ ∈ hIntegrableSubspace hH z) (hc₂ : c₂ ∈ hIntegrableSubspace hH z) :
    Tendsto
      (fun N : ℝ ↦ ⟪solOfVec hH z c₁ N, Matrix.toEuclideanLin (J d) (solOfVec hH z c₂ N)⟫_ℂ)
      atTop
      (𝓝 (⟪c₁, Matrix.toEuclideanLin (J d) c₂⟫_ℂ +
        (z - star z) * ∫ t in Ioi 0,
          ⟪solOfVec hH z c₁ t, Matrix.toEuclideanLin (H t) (solOfVec hH z c₂ t)⟫_ℂ)) := by
  let g : ℝ → ℂ :=
    fun t ↦ ⟪solOfVec hH z c₁ t, Matrix.toEuclideanLin (H t) (solOfVec hH z c₂ t)⟫_ℂ
  have hg : IntegrableOn g (Ioi 0) :=
    integrableOn_inner_H_solOfVec_of_isHIntegrable hH z hc₁ hc₂
  have htend_int := tendsto_intervalIntegral_Ioi_of_integrableOn' hg
  have htend_rhs : Tendsto
      (fun N : ℝ ↦ ⟪c₁, Matrix.toEuclideanLin (J d) c₂⟫_ℂ + (z - star z) * ∫ t in (0 : ℝ)..N, g t)
      atTop
      (𝓝 (⟪c₁, Matrix.toEuclideanLin (J d) c₂⟫_ℂ + (z - star z) * ∫ t in Ioi 0, g t)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul htend_int)
  refine htend_rhs.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  have hlag := lagrange_identity_solOfVec hH z hN c₁ c₂
  linear_combination -hlag

/-- **Asymptotic Lagrange identity (Eq. (2.13))**: for any `c₁, c₂ ∈ hIntegrableSubspace hH z`
with `lim_{N → ∞} ⟪Y(N) c₁, J Y(N) c₂⟫ = L`,
`⟪c₁, J c₂⟫ = L - (z - z̄) ∫_0^∞ ⟪Y(t) c₁, H(t) Y(t) c₂⟫ dt`. -/
theorem inner_J_eq_sub_integral_of_tendsto [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {c₁ c₂ : StateSpace d}
    (hc₁ : c₁ ∈ hIntegrableSubspace hH z) (hc₂ : c₂ ∈ hIntegrableSubspace hH z)
    {L : ℂ}
    (hL : Tendsto
      (fun N : ℝ ↦ ⟪solOfVec hH z c₁ N, Matrix.toEuclideanLin (J d) (solOfVec hH z c₂ N)⟫_ℂ)
      atTop (𝓝 L)) :
    ⟪c₁, Matrix.toEuclideanLin (J d) c₂⟫_ℂ =
      L - (z - star z) * ∫ t in Ioi 0,
        ⟪solOfVec hH z c₁ t, Matrix.toEuclideanLin (H t) (solOfVec hH z c₂ t)⟫_ℂ := by
  have heq := tendsto_nhds_unique hL (tendsto_inner_J_solOfVec_atTop hH z hc₁ hc₂)
  linear_combination -heq

/-- **Repaired Theorem 2.6 (isotropy criterion)**: `hIntegrableSubspace hH z` is $J$-isotropic
if and only if for all `c₁, c₂ ∈ hIntegrableSubspace hH z`,
`lim_{N → ∞} ⟪Y(N) c₁, J Y(N) c₂⟫ = (z - z̄) ∫_0^∞ ⟪Y(t) c₁, H(t) Y(t) c₂⟫ dt`. -/
theorem isJIsotropic_hIntegrableSubspace_iff_boundary_eq [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) :
    IsJIsotropic d (hIntegrableSubspace hH z) ↔
      ∀ c₁ ∈ hIntegrableSubspace hH z, ∀ c₂ ∈ hIntegrableSubspace hH z,
        Tendsto
          (fun N : ℝ ↦
            ⟪solOfVec hH z c₁ N, Matrix.toEuclideanLin (J d) (solOfVec hH z c₂ N)⟫_ℂ)
          atTop
          (𝓝 ((z - star z) * ∫ t in Ioi 0,
            ⟪solOfVec hH z c₁ t, Matrix.toEuclideanLin (H t) (solOfVec hH z c₂ t)⟫_ℂ)) := by
  constructor
  · intro hiso c₁ hc₁ c₂ hc₂
    have ht := tendsto_inner_J_solOfVec_atTop hH z hc₁ hc₂
    rwa [hiso c₁ hc₁ c₂ hc₂, zero_add] at ht
  · intro hbound c₁ hc₁ c₂ hc₂
    rw [inner_J_eq_sub_integral_of_tendsto hH z hc₁ hc₂ (hbound c₁ hc₁ c₂ hc₂), sub_self]

/-- On the real axis `z.im = 0`, vanishing of the boundary symplectic pairing along
$H$-integrable solutions implies that `hIntegrableSubspace hH z` is $J$-isotropic. -/
theorem isJIsotropic_hIntegrableSubspace_of_real_of_boundary_vanish [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) {z : ℂ} (hz : z.im = 0)
    (hbound : ∀ c₁ ∈ hIntegrableSubspace hH z, ∀ c₂ ∈ hIntegrableSubspace hH z,
      Tendsto
        (fun N : ℝ ↦ ⟪solOfVec hH z c₁ N, Matrix.toEuclideanLin (J d) (solOfVec hH z c₂ N)⟫_ℂ)
        atTop (𝓝 0)) :
    IsJIsotropic d (hIntegrableSubspace hH z) := by
  rw [isJIsotropic_hIntegrableSubspace_iff_boundary_eq]
  intro c₁ hc₁ c₂ hc₂
  have hz_sub : z - star z = 0 := by
    apply Complex.ext <;> simp [hz]
  rw [hz_sub, zero_mul]
  exact hbound c₁ hc₁ c₂ hc₂

/-- Whenever `hIntegrableSubspace hH z` is $J$-isotropic, `dim_ℂ (hIntegrableSubspace hH z) ≤ d`. -/
theorem finrank_hIntegrableSubspace_le_of_isJIsotropic [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ)
    (hiso : IsJIsotropic d (hIntegrableSubspace hH z)) :
    Module.finrank ℂ (hIntegrableSubspace hH z) ≤ d :=
  finrank_le_of_isJIsotropic d hiso

/-- **Repaired Theorem 2.6 (dimension bound)**: if the boundary-energy matching condition holds
on `hIntegrableSubspace hH z`, then `dim_ℂ (hIntegrableSubspace hH z) ≤ d`. -/
theorem finrank_hIntegrableSubspace_le_of_boundary_eq [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ)
    (hbound : ∀ c₁ ∈ hIntegrableSubspace hH z, ∀ c₂ ∈ hIntegrableSubspace hH z,
      Tendsto
        (fun N : ℝ ↦ ⟪solOfVec hH z c₁ N, Matrix.toEuclideanLin (J d) (solOfVec hH z c₂ N)⟫_ℂ)
        atTop
        (𝓝 ((z - star z) * ∫ t in Ioi 0,
          ⟪solOfVec hH z c₁ t, Matrix.toEuclideanLin (H t) (solOfVec hH z c₂ t)⟫_ℂ))) :
    Module.finrank ℂ (hIntegrableSubspace hH z) ≤ d :=
  finrank_le_of_isJIsotropic d
    ((isJIsotropic_hIntegrableSubspace_iff_boundary_eq hH z).mpr hbound)

/-- Under the boundary-energy matching condition of Theorem 2.6, the canonical system is in the
limit-point case at `+∞`. -/
theorem isLimitPointAtTop_of_boundary_eq [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ)
    (hbound : ∀ c₁ ∈ hIntegrableSubspace hH z, ∀ c₂ ∈ hIntegrableSubspace hH z,
      Tendsto
        (fun N : ℝ ↦ ⟪solOfVec hH z c₁ N, Matrix.toEuclideanLin (J d) (solOfVec hH z c₂ N)⟫_ℂ)
        atTop
        (𝓝 ((z - star z) * ∫ t in Ioi 0,
          ⟪solOfVec hH z c₁ t, Matrix.toEuclideanLin (H t) (solOfVec hH z c₂ t)⟫_ℂ))) :
    IsLimitPointAtTop hH z :=
  finrank_hIntegrableSubspace_le_of_boundary_eq hH z hbound

/-- In the limit-circle case (`hIntegrableSubspace hH z = ⊤`), the dimension of the
$H$-integrable solution space is `2 * d`. -/
theorem finrank_hIntegrableSubspace_eq_of_isLimitCircleAtTop [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (hlc : IsLimitCircleAtTop hH z) :
    Module.finrank ℂ (hIntegrableSubspace hH z) = 2 * d := by
  rw [isLimitCircleAtTop_iff] at hlc
  rw [hlc, finrank_top, finrank_stateSpace d]

/-- For `d ≥ 1`, a canonical system in the limit-circle case at `+∞` is never in the
limit-point case at `+∞`. -/
theorem not_isLimitPointAtTop_of_isLimitCircleAtTop [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (hlc : IsLimitCircleAtTop hH z) :
    ¬ IsLimitPointAtTop hH z := by
  rw [isLimitPointAtTop_iff, finrank_hIntegrableSubspace_eq_of_isLimitCircleAtTop hH z hlc]
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  omega

end Theorem26

/-! ### Repaired Theorem 2.7: Coercivity on a Rank-$d$ Subspace and Optimality -/

section Theorem27

variable {d : ℕ}

private noncomputable def toEuclideanℝCLM₂ (A : Mat2d d) :
    StateSpace d →L[ℝ] StateSpace d :=
  ((Matrix.toEuclideanLin A).restrictScalars ℝ).toContinuousLinearMap

private lemma continuous_quadFormAt (A : Mat2d d) :
    Continuous (fun v : StateSpace d ↦ RCLike.re ⟪v, Matrix.toEuclideanLin A v⟫_ℂ) := by
  have h1 : Continuous (fun v : StateSpace d ↦ toEuclideanℝCLM₂ A v) :=
    (toEuclideanℝCLM₂ A).continuous
  exact RCLike.continuous_re.comp (Continuous.inner (𝕜 := ℂ) continuous_id h1)

private lemma tendsto_sum_univ {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [Fintype ι] {f : ι → ℕ → E} {l : ι → E}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i, f i n) atTop (𝓝 (∑ i, l i)) := by
  classical
  have h : ∀ s : Finset ι, Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert i s hi ih =>
      simpa [Finset.sum_insert hi] using (hf i).add ih
  exact h Finset.univ

/-- Upgrades pointwise-in-`v` almost-everywhere coercivity on a subspace `S` to a single
full-measure set in `[T, ∞)` on which coercivity holds simultaneously for all `v ∈ S`, using
a countable rational-coordinate dense family in a finite basis of `S`. -/
theorem ae_forall_mem_coercive_of_forall_mem_ae {H : ℝ → Mat2d d}
    {S : Submodule ℂ (StateSpace d)} {δ T : ℝ}
    (hcoerc : ∀ v ∈ S, ∀ᵐ t ∂volume.restrict (Ici T),
      δ * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, Matrix.toEuclideanLin (H t) v⟫_ℂ) :
    ∀ᵐ t ∂volume.restrict (Ici T), ∀ v ∈ S,
      δ * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, Matrix.toEuclideanLin (H t) v⟫_ℂ := by
  let b := Module.finBasis ℂ S
  let coeffOf : ℚ × ℚ → ℂ := fun q ↦ ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I
  let vecOf : (Fin (Module.finrank ℂ S) → ℚ × ℚ) → S :=
    fun q ↦ ∑ i, coeffOf (q i) • b i
  have hq_ae : ∀ᵐ t ∂volume.restrict (Ici T),
      ∀ q : Fin (Module.finrank ℂ S) → ℚ × ℚ,
        δ * ‖(vecOf q : StateSpace d)‖ ^ 2 ≤
          RCLike.re ⟪(vecOf q : StateSpace d), Matrix.toEuclideanLin (H t) (vecOf q)⟫_ℂ := by
    rw [ae_all_iff]
    intro q
    exact hcoerc (vecOf q).1 (vecOf q).2
  filter_upwards [hq_ae] with t ht v hv
  let x : S := ⟨v, hv⟩
  have happrox : ∀ (i : Fin (Module.finrank ℂ S)) (n : ℕ),
      ∃ q : ℚ × ℚ, ‖coeffOf q - b.repr x i‖ ≤ 2 / ((n : ℝ) + 1) := by
    intro i n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ :=
      exists_rat_btwn (show (b.repr x i).re - 1 / ((n : ℝ) + 1) < (b.repr x i).re by linarith)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ :=
      exists_rat_btwn (show (b.repr x i).im - 1 / ((n : ℝ) + 1) < (b.repr x i).im by linarith)
    refine ⟨(q₁, q₂), ?_⟩
    have hre : ‖(coeffOf (q₁, q₂) - b.repr x i).re‖ ≤ 1 / ((n : ℝ) + 1) := by
      rw [Real.norm_eq_abs, abs_le]
      simp only [coeffOf, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_zero, add_zero]
      constructor <;> linarith
    have him : ‖(coeffOf (q₁, q₂) - b.repr x i).im‖ ≤ 1 / ((n : ℝ) + 1) := by
      rw [Real.norm_eq_abs, abs_le]
      simp only [coeffOf, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one,
        add_zero, zero_add]
      constructor <;> linarith
    calc ‖coeffOf (q₁, q₂) - b.repr x i‖
      _ ≤ ‖(coeffOf (q₁, q₂) - b.repr x i).re‖ + ‖(coeffOf (q₁, q₂) - b.repr x i).im‖ :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_le_add hre him
      _ = 2 / ((n : ℝ) + 1) := by ring
  choose qn hqn using fun n i ↦ happrox i n
  have htend_coeff : ∀ i, Tendsto (fun n : ℕ ↦ coeffOf (qn n i)) atTop (𝓝 (b.repr x i)) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hqn n i) ?_
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_x : Tendsto (fun n : ℕ ↦ vecOf (qn n)) atTop (𝓝 x) := by
    have hsum : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    rw [hsum]
    exact tendsto_sum_univ fun i ↦ (htend_coeff i).smul_const (b i)
  let f : S → ℝ := fun y ↦ δ * ‖(y : StateSpace d)‖ ^ 2
  let g : S → ℝ := fun y ↦ RCLike.re ⟪(y : StateSpace d), Matrix.toEuclideanLin (H t) y⟫_ℂ
  have hf_cont : Continuous f :=
    continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2)
  have hg_cont : Continuous g :=
    (continuous_quadFormAt (H t)).comp continuous_subtype_val
  exact le_of_tendsto_of_tendsto
    ((hf_cont.tendsto x).comp htend_x) ((hg_cont.tendsto x).comp htend_x)
    (Eventually.of_forall fun n ↦ ht (qn n))

/-- **Strict positivity of finite-horizon tail $H$-energy**: if `H(t)` is coercive with constant
`δ > 0` on a subspace `S` for a.e. `t ≥ T ≥ 0`, `c` is nonzero, and `Y(t, z) c ∈ S` for all
`t ≥ T`, then `∫_T^R (Y(t, z) c)^* H(t) (Y(t, z) c) dt > 0` for every `R > T`. -/
theorem pos_tail_energy_of_coercive [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {S : Submodule ℂ (StateSpace d)}
    {δ T R : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T) (hTR : T < R)
    (hcoerc : ∀ v ∈ S, ∀ᵐ t ∂volume.restrict (Ici T),
      δ * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, Matrix.toEuclideanLin (H t) v⟫_ℂ)
    {c : StateSpace d} (hc_ne : c ≠ 0)
    (hinv : ∀ t ≥ T, solOfVec hH z c t ∈ S) :
    0 < ∫ t in T..R, hEnergyDensity H (solOfVec hH z c) t := by
  have hu_cont : ContinuousOn (solOfVec hH z c) (Icc T R) :=
    (isCanonicalSolution_solOfVec hH z c).1.mono fun _ hx ↦ hT.trans hx.1
  have hlow_cont : ContinuousOn (fun t ↦ δ * ‖solOfVec hH z c t‖ ^ 2) (Icc T R) :=
    continuousOn_const.mul ((continuous_norm.comp_continuousOn hu_cont).pow 2)
  have hlow_int : IntervalIntegrable (fun t ↦ δ * ‖solOfVec hH z c t‖ ^ 2) volume T R :=
    hlow_cont.intervalIntegrable_of_Icc hTR.le
  have hE_int_0R : IntegrableOn (hEnergyDensity H (solOfVec hH z c)) (Icc 0 R) := by
    let phi : Mat2d d →L[ℝ] ℝ :=
      ({ toFun := fun A ↦ RCLike.re ⟪c, Matrix.toEuclideanLin A c⟫_ℂ
         map_add' := fun A B ↦ by simp [map_add, inner_add_right]
         map_smul' := fun r A ↦ by
           have h1 : Matrix.toEuclideanLin (r • A) c = (r : ℂ) • Matrix.toEuclideanLin A c := by
             ext i; simp [Matrix.toEuclideanLin, Matrix.smul_mulVec]
           change RCLike.re ⟪c, Matrix.toEuclideanLin (r • A) c⟫_ℂ =
             r * RCLike.re ⟪c, Matrix.toEuclideanLin A c⟫_ℂ
           rw [h1, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul]
           rfl } : Mat2d d →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hint_phi :
        IntegrableOn (fun t ↦ phi ((fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t)) (Icc 0 R) :=
      phi.integrable_comp (integrableOn_conjTranspose_fundMatrix_mul_H_mul_fundMatrix hH z R)
    refine hint_phi.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
    change RCLike.re
        ⟪c, Matrix.toEuclideanLin ((fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t) c⟫_ℂ =
      hEnergyDensity H (solOfVec hH z c) t
    rw [inner_toEuclideanLin_conjTranspose_mul_mul]
    rfl
  have hE_int : IntervalIntegrable (hEnergyDensity H (solOfVec hH z c)) volume T R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hTR.le).mpr
      (hE_int_0R.mono_set (Icc_subset_Icc_left hT))
  have hae_coerc := ae_forall_mem_coercive_of_forall_mem_ae hcoerc
  have hpt : (fun t ↦ δ * ‖solOfVec hH z c t‖ ^ 2) ≤ᵐ[volume.restrict (Icc T R)]
      hEnergyDensity H (solOfVec hH z c) := by
    have hsub : Icc T R ⊆ Ici T := fun _ hx ↦ hx.1
    have hae_Icc : ∀ᵐ t ∂volume.restrict (Icc T R), ∀ v ∈ S,
        δ * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, Matrix.toEuclideanLin (H t) v⟫_ℂ :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hae_coerc
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_Icc] with t ht hall
    exact hall (solOfVec hH z c t) (hinv t ht.1)
  have hmono : (∫ t in T..R, δ * ‖solOfVec hH z c t‖ ^ 2) ≤
      ∫ t in T..R, hEnergyDensity H (solOfVec hH z c) t :=
    intervalIntegral.integral_mono_ae_restrict hTR.le hlow_int hE_int hpt
  have hpos_low : 0 < ∫ t in T..R, δ * ‖solOfVec hH z c t‖ ^ 2 := by
    refine intervalIntegral.integral_pos hTR hlow_cont
      (fun t _ ↦ by positivity) ⟨T, left_mem_Icc.mpr hTR.le, ?_⟩
    have hsolT_ne : solOfVec hH z c T ≠ 0 := by
      intro h0
      apply hc_ne
      obtain ⟨U, hU⟩ := isUnit_fundMatrix hH z hT
      have h1 : Matrix.toEuclideanLin ((U⁻¹ : (Mat2d d)ˣ) : Mat2d d)
          (Matrix.toEuclideanLin (U : Mat2d d) c) = c := by
        ext i
        simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
      have h0' : Matrix.toEuclideanLin (U : Mat2d d) c = 0 := by
        change Matrix.toEuclideanLin (fundMatrix hH z T) c = 0 at h0
        rwa [← hU] at h0
      rw [h0', map_zero] at h1
      exact h1.symm
    have hnorm_pos : 0 < ‖solOfVec hH z c T‖ := norm_pos_iff.mpr hsolT_ne
    positivity
  exact hpos_low.trans_le hmono

/-- **Tail Gramian positivity on `S`**: if `S ≤ hIntegrableSubspace hH z`, `H(t)` is coercive
on `S` with constant `δ > 0` for a.e. `t ≥ T ≥ 0`, and `S` is invariant under `Y(t, z)` for
`t ≥ T`, then `∫_T^∞ (Y(t, z) c)^* H(t) (Y(t, z) c) dt > 0` for every nonzero `c ∈ S`. -/
theorem posDefOn_tailGram_of_coercive [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {S : Submodule ℂ (StateSpace d)}
    (hS_le : S ≤ hIntegrableSubspace hH z) {δ T : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T)
    (hcoerc : ∀ v ∈ S, ∀ᵐ t ∂volume.restrict (Ici T),
      δ * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, Matrix.toEuclideanLin (H t) v⟫_ℂ)
    (hinv : ∀ c ∈ S, ∀ t ≥ T, solOfVec hH z c t ∈ S)
    {c : StateSpace d} (hcS : c ∈ S) (hc_ne : c ≠ 0) :
    0 < ∫ t in Ioi T, hEnergyDensity H (solOfVec hH z c) t := by
  have hc_int : IntegrableOn (hEnergyDensity H (solOfVec hH z c)) (Ioi 0) :=
    (mem_hIntegrableSubspace_iff hH z c).mp (hS_le hcS)
  have hc_int_T : IntegrableOn (hEnergyDensity H (solOfVec hH z c)) (Ioi T) :=
    hc_int.mono_set (Ioi_subset_Ioi hT)
  have hae_nn : ∀ᵐ t ∂volume.restrict (Ioi T),
      0 ≤ hEnergyDensity H (solOfVec hH z c) t := by
    have hae_psd : ∀ᵐ t ∂volume.restrict (Ioi T), (H t).PosSemidef :=
      ae_mono (Measure.restrict_mono (Ioi_subset_Ici hT) le_rfl) hH.ae_posSemidef
    filter_upwards [hae_psd] with t hpsd
    exact hEnergyDensity_nonneg_of_posSemidef hpsd _
  have hle_tail : (∫ t in T..(T + 1), hEnergyDensity H (solOfVec hH z c) t) ≤
      ∫ t in Ioi T, hEnergyDensity H (solOfVec hH z c) t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set hc_int_T hae_nn Ioc_subset_Ioi_self.eventuallySubset
  have hpos_fin : 0 < ∫ t in T..(T + 1), hEnergyDensity H (solOfVec hH z c) t :=
    pos_tail_energy_of_coercive hH z hδ hT (by linarith) hcoerc hc_ne (hinv c hcS)
  exact hpos_fin.trans_le hle_tail

/-- **Infinite $H$-energy under coercivity and $L^2$-divergence**: if `H(t)` is coercive on
`S` for a.e. `t ≥ T ≥ 0`, `u` is continuous on `[T, ∞)` with `u(t) ∈ S` for all `t ≥ T`, and
`∫_T^∞ ‖u(t)‖^2 dt = ∞`, then `u` is not $H$-integrable. -/
theorem not_isHIntegrable_of_coercive_of_not_integrableOn_norm_sq {H : ℝ → Mat2d d}
    {S : Submodule ℂ (StateSpace d)} {δ T : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T)
    (hcoerc : ∀ v ∈ S, ∀ᵐ t ∂volume.restrict (Ici T),
      δ * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, Matrix.toEuclideanLin (H t) v⟫_ℂ)
    {u : ℝ → StateSpace d} (hu_cont : ContinuousOn u (Ici T))
    (hu_mem : ∀ t ≥ T, u t ∈ S)
    (hnot_l2 : ¬ IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioi T)) :
    ¬ IsHIntegrable H u := by
  intro hu_int
  have hu_int_T : IntegrableOn (hEnergyDensity H u) (Ioi T) :=
    hu_int.mono_set (Ioi_subset_Ioi hT)
  have hae_coerc := ae_forall_mem_coercive_of_forall_mem_ae hcoerc
  have hae_Ioi : ∀ᵐ t ∂volume.restrict (Ioi T), ∀ v ∈ S,
      δ * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, Matrix.toEuclideanLin (H t) v⟫_ℂ :=
    ae_mono (Measure.restrict_mono Ioi_subset_Ici_self le_rfl) hae_coerc
  have hae_meas : AEStronglyMeasurable (fun t ↦ ‖u t‖ ^ 2) (volume.restrict (Ioi T)) :=
    ((continuous_norm.comp_continuousOn (hu_cont.mono Ioi_subset_Ici_self)).pow
      2).aestronglyMeasurable measurableSet_Ioi
  have hl2 : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioi T) := by
    refine (hu_int_T.div_const δ).mono' hae_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_Ioi] with t ht hall
    rw [Real.norm_of_nonneg (sq_nonneg _), le_div_iff₀ hδ, mul_comm]
    exact hall (u t) (hu_mem t ht.le)
  exact hnot_l2 hl2

/-- **Repaired Theorem 2.7 (sharp dimension equality)**: if `S` is a $d$-dimensional subspace
contained in `hIntegrableSubspace hH z` and `dim_ℂ (hIntegrableSubspace hH z) ≤ d` (for example
via `finrank_hIntegrableSubspace_le_of_boundary_eq`), then
`dim_ℂ (hIntegrableSubspace hH z) = d`. -/
theorem finrank_hIntegrableSubspace_eq_of_subspace_le_of_finrank_le [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {S : Submodule ℂ (StateSpace d)}
    (hS_dim : Module.finrank ℂ S = d) (hS_le : S ≤ hIntegrableSubspace hH z)
    (h_le_d : Module.finrank ℂ (hIntegrableSubspace hH z) ≤ d) :
    Module.finrank ℂ (hIntegrableSubspace hH z) = d := by
  have hge : d ≤ Module.finrank ℂ (hIntegrableSubspace hH z) :=
    le_trans hS_dim.ge (Submodule.finrank_mono hS_le)
  omega

/-- **Repaired Theorem 2.7 (exact subspace identification)**: under the hypotheses of
`finrank_hIntegrableSubspace_eq_of_subspace_le_of_finrank_le`, `hIntegrableSubspace hH z = S`. -/
theorem hIntegrableSubspace_eq_of_subspace_le_of_finrank_le [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {S : Submodule ℂ (StateSpace d)}
    (hS_dim : Module.finrank ℂ S = d) (hS_le : S ≤ hIntegrableSubspace hH z)
    (h_le_d : Module.finrank ℂ (hIntegrableSubspace hH z) ≤ d) :
    hIntegrableSubspace hH z = S := by
  have heq_d := finrank_hIntegrableSubspace_eq_of_subspace_le_of_finrank_le hH z hS_dim hS_le h_le_d
  exact (Submodule.eq_of_le_of_finrank_eq hS_le (hS_dim.trans heq_d.symm)).symm

/-- Under the hypotheses of Theorem 2.7, any initial vector `c ∉ S` produces a non-$H$-integrable
solution. -/
theorem not_isHIntegrable_of_notMem_of_subspace_le_of_finrank_le [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {S : Submodule ℂ (StateSpace d)}
    (hS_dim : Module.finrank ℂ S = d) (hS_le : S ≤ hIntegrableSubspace hH z)
    (h_le_d : Module.finrank ℂ (hIntegrableSubspace hH z) ≤ d)
    {c : StateSpace d} (hc : c ∉ S) :
    ¬ IsHIntegrable H (solOfVec hH z c) := by
  rw [← mem_hIntegrableSubspace_iff hH z c,
    hIntegrableSubspace_eq_of_subspace_le_of_finrank_le hH z hS_dim hS_le h_le_d]
  exact hc

/-- **Repaired Theorem 2.7 (non-integrability outside `S`)**: under the hypotheses of Theorem 2.7,
any solution `Y(t, z) c` whose initial vector `c` has a nonzero orthogonal projection onto `Sᗮ`
fails to be $H$-integrable. -/
theorem not_isHIntegrable_of_starProjection_ne_zero [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {S : Submodule ℂ (StateSpace d)}
    (hS_dim : Module.finrank ℂ S = d) (hS_le : S ≤ hIntegrableSubspace hH z)
    (h_le_d : Module.finrank ℂ (hIntegrableSubspace hH z) ≤ d)
    {c : StateSpace d} (hc_perp : Sᗮ.starProjection c ≠ 0) :
    ¬ IsHIntegrable H (solOfVec hH z c) := by
  refine not_isHIntegrable_of_notMem_of_subspace_le_of_finrank_le hH z hS_dim hS_le h_le_d ?_
  intro hcS
  apply hc_perp
  have hmem_orth : Sᗮ.starProjection c ∈ Sᗮ := Submodule.starProjection_apply_mem Sᗮ c
  have hsub_mem : c - Sᗮ.starProjection c ∈ Sᗮᗮ := Submodule.sub_starProjection_mem_orthogonal c
  rw [Submodule.orthogonal_orthogonal] at hsub_mem
  have hmem_S : Sᗮ.starProjection c ∈ S := by
    simpa using sub_mem hcS hsub_mem
  have hbot : Sᗮ.starProjection c ∈ S ⊓ Sᗮ := ⟨hmem_S, hmem_orth⟩
  rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot

end Theorem27

end Papers.arxiv_2609_13208
