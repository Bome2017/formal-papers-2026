module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A capacitary
   approach to Lyapunov-type inequalities for elliptic problems on weighted graphs",
   arXiv:2607.08405, https://arxiv.org/abs/2607.08405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08405.CapacitaryLyapunov
public import Papers.arxiv_2607_08405.LatticeGeometry

import Papers.arxiv_2607_08405.LocalMorrey

/-!
# Inner-Radius Capacitary and Lyapunov-Type Estimates and Lattice Sharpness

Standard weighted integer lattice graph $\mathbb{Z}^D$ ($D \ge 2$) satisfying `(G1)`–`(G3)`, the
inner-radius bound for the capacitary radius $\mathcal{R}_p(\Omega)$ in the supercritical regime
$p > D$, the resulting inner-radius $\ell^1$-Lyapunov inequality, and the sharpness of the exponent
$p - D$ on closed balls $B(0, R) \subset \mathbb{Z}^D$ (`arXiv:2607.08405`), proved under standard
Lean axioms.

## Main declarations

- **Integer lattice weighted graph**: `intLatticeWeight`, `intLatticeWeight_def`,
  `intLatticeWeight_eq_ite`, `intLatticeWeight_of_adj`, `intLatticeWeight_of_not_adj`,
  `intLatticeMeasure`, `intLatticeMeasure_def`, `intLatticeMeasure_apply`,
  `measureSet_intLatticeMeasure`, `infinite_intLattice`, `isEdgeWeight_intLatticeWeight`,
  `graphBall_intLatticeGraph_eq`, `innerRadius_intL1Ball_eq`,
  `innerRadius_graphBall_intLatticeGraph_eq`, `hasBoundedGeometry_intLattice`,
  `hasPolyVolumeGrowth_intLattice`, `hasRelIsoperimetry_intLattice`.
- **Inner-radius capacitary bound**: `thm_cap_radius_inner`.
- **Inner-radius Lyapunov inequality**: `th_inner_radius_lyap`.
- **Sharpness of the exponent $p - D$**: `prop_sharp_p_gt_dim`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`):
- Section 3.2: `intLatticeWeight`, `intLatticeMeasure`,
  `measureSet_intLatticeMeasure`, `infinite_intLattice`, `isEdgeWeight_intLatticeWeight`,
  `graphBall_intLatticeGraph_eq`, `innerRadius_intL1Ball_eq`,
  `innerRadius_graphBall_intLatticeGraph_eq`, `hasBoundedGeometry_intLattice`,
  `hasPolyVolumeGrowth_intLattice`, `hasRelIsoperimetry_intLattice`.
- Section 3.2 and Section 5.2:
  `thm_cap_radius_inner`.
- Section 3.2: `th_inner_radius_lyap`.
- Section 3.2 and Section 5.2:
  `prop_sharp_p_gt_dim`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

/-! ### Standard Weighted Integer Lattice Graph -/

section IntLatticeModel

open Combinatorics.Grid WeightedGraph

/-- Unit nearest-neighbor edge weight on the $D$-dimensional integer lattice graph
`SimpleGraph.intLatticeGraph D`. -/
noncomputable def intLatticeWeight (D : ℕ) : (Fin D → ℤ) → (Fin D → ℤ) → ℝ :=
  simpleGraphWeight (SimpleGraph.intLatticeGraph D)

lemma intLatticeWeight_def (D : ℕ) :
    intLatticeWeight D = simpleGraphWeight (SimpleGraph.intLatticeGraph D) := by rfl

lemma intLatticeWeight_eq_ite (D : ℕ) (x y : Fin D → ℤ) :
    intLatticeWeight D x y = if (SimpleGraph.intLatticeGraph D).Adj x y then 1 else 0 := by
  rw [intLatticeWeight_def, simpleGraphWeight_eq_ite]

lemma intLatticeWeight_of_adj (D : ℕ) {x y : Fin D → ℤ}
    (h : (SimpleGraph.intLatticeGraph D).Adj x y) :
    intLatticeWeight D x y = 1 := by
  rw [intLatticeWeight_def, simpleGraphWeight_of_adj h]

lemma intLatticeWeight_of_not_adj (D : ℕ) {x y : Fin D → ℤ}
    (h : ¬(SimpleGraph.intLatticeGraph D).Adj x y) :
    intLatticeWeight D x y = 0 := by
  rw [intLatticeWeight_def, simpleGraphWeight_of_not_adj h]

/-- Counting measure $\mu(x) = 1$ on $\mathbb{Z}^D$ (`Fin D → ℤ`). -/
def intLatticeMeasure (D : ℕ) : (Fin D → ℤ) → ℝ := fun _ ↦ 1

lemma intLatticeMeasure_def (D : ℕ) : intLatticeMeasure D = fun _ ↦ 1 := by rfl

@[simp, grind =]
lemma intLatticeMeasure_apply (D : ℕ) (x : Fin D → ℤ) : intLatticeMeasure D x = 1 := by rfl

/-- Measure of a finite vertex set $A \subseteq \mathbb{Z}^D$ under `intLatticeMeasure D`. -/
@[simp, grind =]
lemma measureSet_intLatticeMeasure (D : ℕ) (A : Finset (Fin D → ℤ)) :
    measureSet (intLatticeMeasure D) A = (A.card : ℝ) := by
  rw [measureSet_def]
  simp

/-- The $D$-dimensional integer lattice $\mathbb{Z}^D$ is infinite whenever $D \ge 1$. -/
theorem infinite_intLattice (D : ℕ) (hD : 1 ≤ D) : Infinite (Fin D → ℤ) :=
  Infinite.of_injective (fun n : ℤ ↦ fun _ : Fin D ↦ n) fun _ _ h ↦ congrFun h ⟨0, hD⟩

/-- The unit nearest-neighbor weight `intLatticeWeight D` is a valid edge weight compatible with
`SimpleGraph.intLatticeGraph D`. -/
theorem isEdgeWeight_intLatticeWeight (D : ℕ) :
    IsEdgeWeight (SimpleGraph.intLatticeGraph D) (intLatticeWeight D) := by
  rw [isEdgeWeight_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · by_cases h : (SimpleGraph.intLatticeGraph D).Adj x y
    · rw [intLatticeWeight_of_adj D h]; exact zero_le_one
    · rw [intLatticeWeight_of_not_adj D h]
  · by_cases h : (SimpleGraph.intLatticeGraph D).Adj x y
    · rw [intLatticeWeight_of_adj D h, intLatticeWeight_of_adj D h.symm]
    · rw [intLatticeWeight_of_not_adj D h, intLatticeWeight_of_not_adj D (fun h' ↦ h h'.symm)]
  · by_cases h : (SimpleGraph.intLatticeGraph D).Adj x y
    · rw [intLatticeWeight_of_adj D h]; exact iff_of_true h zero_lt_one
    · rw [intLatticeWeight_of_not_adj D h]; exact iff_of_false h (lt_irrefl 0)

/-- Closed graph balls of radius $R \ge 0$ in `SimpleGraph.intLatticeGraph D` coincide with
closed $\ell_1$-balls of radius $\lfloor R \rfloor$. -/
theorem graphBall_intLatticeGraph_eq (D : ℕ) (x : Fin D → ℤ) {R : ℝ} (hR : 0 ≤ R) :
    graphBall (SimpleGraph.intLatticeGraph D) x R =
      Combinatorics.Grid.intL1Ball x (Nat.floor R) := by
  ext y
  rw [mem_graphBall_iff (SimpleGraph.connected_intLatticeGraph D) hR,
    SimpleGraph.intLatticeGraph_dist_eq_intL1Dist, ← Nat.le_floor_iff hR, mem_intL1Ball]

/-- For $D \ge 1$, the inner radius of the closed $\ell_1$-ball $B^1_r(x_0) \subseteq \mathbb{Z}^D$
in `SimpleGraph.intLatticeGraph D` is $r + 1$. -/
theorem innerRadius_intL1Ball_eq (D : ℕ) (hD : 1 ≤ D) (x₀ : Fin D → ℤ) (r : ℕ) :
    innerRadius (SimpleGraph.intLatticeGraph D) (Combinatorics.Grid.intL1Ball x₀ r) = r + 1 := by
  have hInf : Infinite (Fin D → ℤ) := infinite_intLattice D hD
  have hcompl := intL1Ball_distToCompl D hD x₀ r
  refine le_antisymm ?_ ?_
  · rw [innerRadius_def]
    refine Finset.sup_le fun x hx ↦ ?_
    obtain ⟨y, hy, hdist⟩ := hcompl.1 x hx
    have hle : distToCompl (SimpleGraph.intLatticeGraph D) (intL1Ball x₀ r) x ≤
        (SimpleGraph.intLatticeGraph D).dist x y := by
      rw [distToCompl_def]
      exact Nat.sInf_le ⟨y, hy, rfl⟩
    rw [SimpleGraph.intLatticeGraph_dist_eq_intL1Dist] at hle
    exact hle.trans hdist
  · obtain ⟨y, hy, hdist⟩ :=
      exists_notMem_dist_eq_distToCompl (SimpleGraph.intLatticeGraph D) (intL1Ball x₀ r) x₀
    have hlow : r + 1 ≤ distToCompl (SimpleGraph.intLatticeGraph D) (intL1Ball x₀ r) x₀ := by
      rw [← hdist, SimpleGraph.intLatticeGraph_dist_eq_intL1Dist]
      exact hcompl.2 y hy
    exact hlow.trans (distToCompl_le_innerRadius (SimpleGraph.intLatticeGraph D)
      (self_mem_intL1Ball x₀ r))

/-- For $D \ge 1$, the inner radius of the closed graph ball $B(x_0, R) \subseteq \mathbb{Z}^D$ of
integer radius $R \in \mathbb{N}$ in `SimpleGraph.intLatticeGraph D` is $R + 1$. -/
theorem innerRadius_graphBall_intLatticeGraph_eq (D : ℕ) (hD : 1 ≤ D) (x₀ : Fin D → ℤ)
    (R : ℕ) :
    innerRadius (SimpleGraph.intLatticeGraph D)
      (graphBall (SimpleGraph.intLatticeGraph D) x₀ (R : ℝ)) = R + 1 := by
  rw [graphBall_intLatticeGraph_eq D x₀ (Nat.cast_nonneg R), Nat.floor_natCast,
    innerRadius_intL1Ball_eq D hD x₀ R]

/-- For $D \ge 2$, the standard weighted lattice graph $\mathbb{Z}^D$ satisfies bounded geometry
`(G1)` with constant $2D$. -/
theorem hasBoundedGeometry_intLattice (D : ℕ) (hD : 2 ≤ D) :
    HasBoundedGeometry (SimpleGraph.intLatticeGraph D) (intLatticeWeight D)
      (intLatticeMeasure D) (2 * D) := by
  have h1 : (1 : ℝ) ≤ 2 * (D : ℝ) := by
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hinv : ((2 * (D : ℝ))⁻¹ : ℝ) ≤ 1 := inv_le_one_of_one_le₀ h1
  rw [hasBoundedGeometry_iff]
  refine ⟨?_, fun x ↦ ?_, fun x y hadj ↦ ?_, fun x ↦ ?_⟩
  · exact h1
  · rw [intLatticeMeasure_apply]; exact ⟨hinv, by linarith⟩
  · rw [intLatticeWeight_of_adj D hadj]; exact ⟨hinv, by linarith⟩
  · rw [SimpleGraph.intLatticeGraph_degree]; push_cast; exact le_rfl

/-- For $D \ge 2$, the standard weighted lattice graph $\mathbb{Z}^D$ satisfies two-sided
polynomial volume growth `(G2)` with exponent $D$ and constant $(2D)^D$. -/
theorem hasPolyVolumeGrowth_intLattice (D : ℕ) (hD : 2 ≤ D) :
    HasPolyVolumeGrowth (SimpleGraph.intLatticeGraph D) (intLatticeMeasure D) D
      ((2 * D : ℝ) ^ D) := by
  have hD_gt : (1 : ℝ) < (D : ℝ) := by
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have h2D1 : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have hC1 : (1 : ℝ) ≤ (2 * D : ℝ) ^ D := one_le_pow₀ h2D1
  rw [hasPolyVolumeGrowth_iff]
  refine ⟨hD_gt, hC1, fun x R hR ↦ ?_⟩
  rw [graphBall_intLatticeGraph_eq D x (by linarith), measureSet_intLatticeMeasure,
    Real.rpow_natCast]
  exact ⟨card_intL1Ball_ge D hD x hR, card_intL1Ball_le_mul_rpow D hD x hR⟩

/-- For $D \ge 2$, the standard weighted lattice graph $\mathbb{Z}^D$ satisfies the relative
isoperimetric inequality `(G3)` in balls with constant $12 \cdot 2^D (5D)^D$. -/
theorem hasRelIsoperimetry_intLattice (D : ℕ) (hD : 2 ≤ D) :
    HasRelIsoperimetry (SimpleGraph.intLatticeGraph D) (intLatticeWeight D)
      (intLatticeMeasure D) (12 * (2 : ℝ) ^ D * (5 * (D : ℝ)) ^ D) := by
  let C₂ : ℝ := 12 * (2 : ℝ) ^ D * (5 * (D : ℝ)) ^ D
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hC₂ : 1 ≤ C₂ := by
    dsimp only [C₂]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    have h5 : (1 : ℝ) ≤ (5 * (D : ℝ)) ^ D := one_le_pow₀ (by linarith)
    nlinarith
  rw [hasRelIsoperimetry_iff]
  refine ⟨hC₂, fun x₀ R hR A hA ↦ ?_⟩
  have hR0 : 0 ≤ R := by linarith
  rw [graphBall_intLatticeGraph_eq D x₀ hR0] at hA ⊢
  let r : ℕ := Nat.floor R
  have hr1 : 1 ≤ r := (Nat.le_floor_iff hR0).mpr (by simpa using hR)
  have hr_le : (r : ℝ) ≤ R := Nat.floor_le hR0
  have hiso := intL1Ball_rel_isoperimetric D hD x₀ r hr1 A hA
  have hbdry_eq : relEdgeBoundary (SimpleGraph.intLatticeGraph D) (intLatticeWeight D)
      (intL1Ball x₀ r) A =
      ∑ x ∈ A, ∑ _y ∈ (intL1Ball x₀ r \ A).filter ((SimpleGraph.intLatticeGraph D).Adj x),
        (1 : ℝ) := by
    rw [relEdgeBoundary_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    exact intLatticeWeight_of_adj D (Finset.mem_filter.mp hy).2
  have hsum_nn : 0 ≤ ∑ x ∈ A,
      ∑ _y ∈ (intL1Ball x₀ r \ A).filter ((SimpleGraph.intLatticeGraph D).Adj x), (1 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_one
  rw [measureSet_intLatticeMeasure, measureSet_intLatticeMeasure, hbdry_eq]
  refine hiso.trans ?_
  gcongr

end IntLatticeModel

/-! ### Inner-Radius Capacitary and Lyapunov-Type Inequalities -/

section InnerRadiusBounds

/-- Under bounded geometry `(G1)`, two-sided polynomial volume growth `(G2)`, and relative
isoperimetry `(G3)`, in the supercritical regime $p > D$ the capacitary radius satisfies
$\mathcal{R}_p(\Omega) \le C r_\Omega^{p - D}$ for every nonempty finite subset $\Omega \subset V$,
with $C > 0$ independent of $\Omega$. -/
theorem thm_cap_radius_inner {V : Type*} [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} {C₀ D C₁ C₂ p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (hG2 : HasPolyVolumeGrowth G μ D C₁)
    (hG3 : HasRelIsoperimetry G ω μ C₂) (hpD : D < p) :
    ∃ C > 0, ∀ Ω : Finset V, Ω.Nonempty →
      capRadius ω p Ω ≤ C * (innerRadius G Ω : ℝ) ^ (p - D) := by
  have hp : 1 < p := hG2.one_lt_dim.trans hpD
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨C_M, hC_M, hmor⟩ := local_morrey hG hG1 hG2 hG3 hpD
  let C : ℝ := 2 * C_M ^ p
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun Ω hΩ ↦ ?_⟩
  let r : ℝ := (innerRadius G Ω : ℝ)
  have hr_ge : 1 ≤ r := by
    dsimp only [r]
    exact_mod_cast one_le_innerRadius hG hΩ
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  refine (capRadius_le_inv_of_forall hΩ ω p (C := (C * r ^ (p - D))⁻¹)
    (by positivity) fun x hx ↦ ?_).trans_eq (inv_inv _)
  refine le_pointCap_of_forall hx fun φ hφ hφx ↦ ?_
  obtain ⟨y, hy, hdist⟩ := exists_notMem_dist_le_innerRadius G hx
  have hxB : x ∈ graphBall G x r := self_mem_graphBall G x hr_pos.le
  have hyB : y ∈ graphBall G x r :=
    (mem_graphBall_iff hG hr_pos.le).mpr (by dsimp only [r]; exact_mod_cast hdist)
  have hφy : φ y = 0 := (mem_dirichletSpace_iff.mp hφ) y hy
  have hdiff_eq : |φ x - φ y| = 1 := by rw [hφx, hφy, sub_zero, abs_one]
  have hmor_xy := hmor x r hr_ge φ x hxB y hyB
  rw [hdiff_eq] at hmor_xy
  have hball_le := ballEdgeEnergy_le_two_mul_pEnergy hω hp0 hφ (graphBall G x (2 * r))
  have hball_nn : 0 ≤ ballEdgeEnergy G ω p (graphBall G x (2 * r)) φ :=
    ballEdgeEnergy_nonneg G (fun z _ z' _ _ ↦ hω.nonneg z z') p φ
  have hrpow_ball :
      (ballEdgeEnergy G ω p (graphBall G x (2 * r)) φ) ^ (1 / p) ≤
        (2 * pEnergy ω p φ) ^ (1 / p) :=
    Real.rpow_le_rpow hball_nn hball_le (one_div_nonneg.mpr hp0.le)
  have h1_le : 1 ≤ C_M * r ^ (1 - D / p) * (2 * pEnergy ω p φ) ^ (1 / p) :=
    hmor_xy.trans (mul_le_mul_of_nonneg_left hrpow_ball
      (mul_nonneg hC_M.le (Real.rpow_nonneg hr_pos.le _)))
  have hpow := Real.rpow_le_rpow zero_le_one h1_le hp0.le
  have hE_nn : 0 ≤ pEnergy ω p φ := pEnergy_nonneg hω.nonneg p φ
  rw [Real.one_rpow, Real.mul_rpow (mul_nonneg hC_M.le (Real.rpow_nonneg hr_pos.le _))
    (Real.rpow_nonneg (mul_nonneg (by norm_num) hE_nn) _),
    Real.mul_rpow hC_M.le (Real.rpow_nonneg hr_pos.le _),
    ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul (mul_nonneg (by norm_num) hE_nn),
    one_div_mul_cancel hp0.ne', Real.rpow_one,
    show (1 - D / p) * p = p - D by field_simp [hp0.ne']] at hpow
  have hC_mul : 1 ≤ (C * r ^ (p - D)) * pEnergy ω p φ := by
    refine hpow.trans_eq ?_
    dsimp only [C]
    ring
  have hCr_pos : 0 < C * r ^ (p - D) := by positivity
  exact (inv_le_iff_one_le_mul₀' hCr_pos).mpr hC_mul

/-- Under `(G1)`–`(G3)` and $p > D$, any nontrivial solution $u$ of the discrete $p$-Laplacian
Dirichlet problem on a nonempty finite set $\Omega$ with potential $w$ satisfies the inner-radius
Lyapunov inequality $c r_\Omega^{-(p - D)} \le \|w_+\|_{\ell^1(\Omega, \mu)}$. -/
theorem th_inner_radius_lyap {V : Type*} [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} {C₀ D C₁ C₂ p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (hG2 : HasPolyVolumeGrowth G μ D C₁)
    (hG3 : HasRelIsoperimetry G ω μ C₂) (hpD : D < p) :
    ∃ c > 0, ∀ Ω : Finset V, Ω.Nonempty → ∀ w u : V → ℝ,
      IsDirichletSol G ω μ p Ω w u → u ≠ 0 →
        c * (innerRadius G Ω : ℝ) ^ (-(p - D)) ≤ lpNorm μ Ω 1 (fun x ↦ posPart (w x)) := by
  have hμ : ∀ x, 0 < μ x := hG1.measure_pos
  have hp : 1 < p := hG2.one_lt_dim.trans hpD
  obtain ⟨C, hC_pos, hcap⟩ := thm_cap_radius_inner hG hω hG1 hG2 hG3 hpD
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun Ω hΩ w u hsol hu_ne ↦ ?_⟩
  have hr_pos : 0 < (innerRadius G Ω : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le (one_le_innerRadius hG hΩ)
  have hcap_pos : 0 < capRadius ω p Ω := capRadius_pos hG hω hp hΩ
  have hinv_le : (C * (innerRadius G Ω : ℝ) ^ (p - D))⁻¹ ≤ (capRadius ω p Ω)⁻¹ :=
    inv_anti₀ hcap_pos (hcap Ω hΩ)
  have hinv_eq : (C * (innerRadius G Ω : ℝ) ^ (p - D))⁻¹ =
      C⁻¹ * (innerRadius G Ω : ℝ) ^ (-(p - D)) := by
    rw [mul_inv, Real.rpow_neg hr_pos.le]
  rw [hinv_eq] at hinv_le
  exact hinv_le.trans (lyapunov_capRadius hG hω hμ hp hΩ hsol hu_ne)

end InnerRadiusBounds

/-! ### Sharpness of the Exponent $p - D$ on $\mathbb{Z}^D$ -/

section LatticeSharpness

open Combinatorics.Grid

private lemma abs_posPart_sub_posPart_le (a b : ℝ) : |posPart a - posPart b| ≤ |a - b| := by
  rw [posPart_def, posPart_def]
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
    linarith
  · simp [max_eq_left ha, max_eq_left hb]

/-- Sharpness of the exponent $p - D$ on the $D$-dimensional integer lattice ($D \ge 2$, $p > D$):
for every $\beta < p - D$ and every $C_* > 0$, there exists $R_0 > 1$ such that for all integers
$R \ge R_0$, the Dirichlet problem on $B(0, R) \subset \mathbb{Z}^D$ admits a nonnegative potential
$w_R$ and a nontrivial solution $u_R$ with
$\|w_R\|_{\ell^1(B(0, R), \mu)} < C_* / r_{B(0, R)}^\beta$. -/
theorem prop_sharp_p_gt_dim (D : ℕ) (hD : 2 ≤ D) {p β C_star : ℝ} (hpD : (D : ℝ) < p)
    (hβ : β < p - D) (hC_star : 0 < C_star) :
    ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
      ∃ w_R u_R : (Fin D → ℤ) → ℝ,
        (∀ x, 0 ≤ w_R x) ∧
        IsDirichletSol (SimpleGraph.intLatticeGraph D) (intLatticeWeight D)
          (intLatticeMeasure D) p
          (graphBall (SimpleGraph.intLatticeGraph D) 0 (R : ℝ)) w_R u_R ∧
        u_R ≠ 0 ∧
        lpNorm (intLatticeMeasure D)
            (graphBall (SimpleGraph.intLatticeGraph D) 0 (R : ℝ)) 1 w_R <
          C_star / (innerRadius (SimpleGraph.intLatticeGraph D)
            (graphBall (SimpleGraph.intLatticeGraph D) 0 (R : ℝ)) : ℝ) ^ β := by
  have hD1 : 1 ≤ D := by omega
  have hInf : Infinite (Fin D → ℤ) := infinite_intLattice D hD1
  have hD_real : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hdiff : 0 < p - D := sub_pos.mpr hpD
  let α : ℝ := (1 + max 0 (β / (p - D))) / 2
  have hdiv_lt : β / (p - D) < 1 := (div_lt_one hdiff).mpr hβ
  have hmax_nn : 0 ≤ max 0 (β / (p - D)) := le_max_left 0 _
  have hmax_lt : max 0 (β / (p - D)) < 1 := max_lt zero_lt_one hdiv_lt
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt : α < 1 := by dsimp only [α]; linarith
  have hβα : β < α * (p - D) := by
    have hdiv_lt_α : β / (p - D) < α := by
      dsimp only [α]
      have : β / (p - D) ≤ max 0 (β / (p - D)) := le_max_right 0 _
      linarith
    exact (div_lt_iff₀ hdiff).mp hdiv_lt_α
  let δ : ℝ := α * (p - D) - β
  have hδ : 0 < δ := sub_pos.mpr hβα
  let C_tot : ℝ := (D : ℝ) * (2 * (D : ℝ) + 1) * (2 * D : ℝ) ^ (2 * D) *
    (4 * D : ℝ) ^ D * (2 : ℝ) ^ p
  have hC_tot : 0 < C_tot := by dsimp only [C_tot]; positivity
  let K_β : ℝ := max 1 ((2 : ℝ) ^ β)
  have hK_β_ge1 : 1 ≤ K_β := le_max_left 1 _
  have hK_β_ge2 : (2 : ℝ) ^ β ≤ K_β := le_max_right 1 _
  have hK_β : 0 < K_β := lt_of_lt_of_le zero_lt_one hK_β_ge1
  let M : ℝ := C_tot * K_β
  have hM : 0 < M := mul_pos hC_tot hK_β
  let R₀ : ℝ := max 4 (max ((2 : ℝ) ^ (1 / α)) ((M / C_star) ^ (1 / δ) + 1))
  have hR₀ : 1 < R₀ := lt_of_lt_of_le (by norm_num) (le_max_left 4 _)
  refine ⟨R₀, hR₀, fun R hR ↦ ?_⟩
  rw [graphBall_intLatticeGraph_eq D 0 (Nat.cast_nonneg R), Nat.floor_natCast]
  have hR4 : (4 : ℝ) ≤ (R : ℝ) := (le_max_left 4 _).trans hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hR_pow_α : (2 : ℝ) ^ (1 / α) ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_right 4 _)).trans hR
  have hR_pow_δ : (M / C_star) ^ (1 / δ) < (R : ℝ) := by
    have h1 : (M / C_star) ^ (1 / δ) + 1 ≤ R₀ :=
      (le_max_right _ _).trans (le_max_right 4 _)
    linarith
  let G := SimpleGraph.intLatticeGraph D
  let ω := intLatticeWeight D
  let μ := intLatticeMeasure D
  have hω : IsEdgeWeight G ω := isEdgeWeight_intLatticeWeight D
  have hμ : ∀ x, 0 < μ x := fun _ ↦ zero_lt_one
  let Ω_R : Finset (Fin D → ℤ) := intL1Ball 0 R
  let ρ_R : ℝ := (R : ℝ) ^ α
  have hρ_pos : 0 < ρ_R := Real.rpow_pos_of_pos hR_pos α
  have hρ_ge2 : 2 ≤ ρ_R := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hR_pow_α hα_pos.le
    rwa [← Real.rpow_mul zero_le_two, one_div_mul_cancel hα_pos.ne', Real.rpow_one] at hpow
  have hρ_ge1 : 1 ≤ ρ_R := by linarith
  have hρ_le_R : ρ_R ≤ (R : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hR1 hα_lt.le).trans_eq (Real.rpow_one (R : ℝ))
  let r_A : ℕ := Nat.floor ρ_R
  let A_R : Finset (Fin D → ℤ) := intL1Ball 0 r_A
  have hr_A_le : r_A ≤ R := Nat.cast_le.mp ((Nat.floor_le hρ_pos.le).trans hρ_le_R)
  have hAΩ : A_R ⊆ Ω_R := intL1Ball_mono 0 hr_A_le
  have hA_ne : A_R.Nonempty := ⟨0, self_mem_intL1Ball 0 r_A⟩
  obtain ⟨u_R, hu_R_mem, hu_R_ne, _, _, hu_R_pde⟩ :=
    localizedEigenvalue_attained (SimpleGraph.connected_intLatticeGraph D) hω hμ hp hA_ne hAΩ
  let lam_R : ℝ := localizedEigenvalue ω μ p Ω_R A_R
  let w_R : (Fin D → ℤ) → ℝ := fun x ↦ lam_R * (A_R : Set (Fin D → ℤ)).indicator 1 x
  have hlam_nn : 0 ≤ lam_R := localizedEigenvalue_nonneg hω.nonneg μ p Ω_R A_R
  have hw_nn : ∀ x, 0 ≤ w_R x := fun x ↦ by
    dsimp only [w_R]
    rw [Set.indicator_apply]
    split_ifs <;> simp [hlam_nn]
  have hsol : IsDirichletSol G ω μ p Ω_R w_R u_R :=
    (isDirichletSol_iff G ω μ p Ω_R w_R u_R).mpr ⟨hu_R_mem, hu_R_pde⟩
  refine ⟨w_R, u_R, hw_nn, hsol, hu_R_ne, ?_⟩
  let η_R : (Fin D → ℤ) → ℝ := fun x ↦ posPart (1 - (intL1Norm x : ℝ) / ρ_R)
  have hη_AR : η_R ∈ dirichletSpace (Fin D → ℤ) A_R := by
    rw [mem_dirichletSpace_iff]
    intro x hx
    rw [mem_intL1Ball, intL1Dist_zero_left, not_le] at hx
    have hx_gt : ρ_R < (intL1Norm x : ℝ) := by
      have hfl : ρ_R < (r_A : ℝ) + 1 := Nat.lt_floor_add_one ρ_R
      have hcast : ((r_A : ℝ) + 1) ≤ (intL1Norm x : ℝ) := by exact_mod_cast hx
      linarith
    have hdiv : 1 ≤ (intL1Norm x : ℝ) / ρ_R := (one_le_div hρ_pos).mpr hx_gt.le
    exact posPart_of_nonpos (sub_nonpos.mpr hdiv)
  have hη_ΩR : η_R ∈ dirichletSpace (Fin D → ℤ) Ω_R :=
    fun x hx ↦ hη_AR x fun hxA ↦ hx (hAΩ hxA)
  let T : Finset (Fin D → ℤ) := A_R ∪ A_R.biUnion fun v ↦ G.neighborFinset v
  have hE_η : pEnergy ω p η_R ≤
      (D : ℝ) * (2 * (D : ℝ) + 1) * (2 * D : ℝ) ^ D * ρ_R ^ ((D : ℝ) - p) := by
    rw [pEnergy_eq_sum_finset hω hp0 hη_AR]
    have hstep : ∀ x y : Fin D → ℤ, G.Adj x y →
        ω x y * |η_R y - η_R x| ^ p ≤ ρ_R ^ (-p) := fun x y hadj ↦ by
      dsimp only [ω]
      rw [intLatticeWeight_of_adj D hadj, one_mul]
      have hadj_diff : |((intL1Norm x : ℝ) - (intL1Norm y : ℝ))| = 1 := by
        have h1 := SimpleGraph.abs_intL1Dist_sub_eq_one_of_adj (0 : Fin D → ℤ) hadj
        rw [intL1Dist_zero_left, intL1Dist_zero_left] at h1
        exact_mod_cast h1
      have hη_diff : |η_R y - η_R x| ≤ ρ_R⁻¹ := by
        refine (abs_posPart_sub_posPart_le _ _).trans ?_
        rw [show (1 - (intL1Norm y : ℝ) / ρ_R) - (1 - (intL1Norm x : ℝ) / ρ_R) =
            ((intL1Norm x : ℝ) - (intL1Norm y : ℝ)) / ρ_R by ring,
          abs_div, abs_of_pos hρ_pos, hadj_diff, one_div]
      calc |η_R y - η_R x| ^ p
          ≤ (ρ_R⁻¹) ^ p := Real.rpow_le_rpow (abs_nonneg _) hη_diff hp0.le
        _ = ρ_R ^ (-p) := by rw [Real.inv_rpow hρ_pos.le, ← Real.rpow_neg hρ_pos.le]
    have hinner : ∀ x ∈ T,
        ∑ y ∈ G.neighborFinset x, ω x y * |η_R y - η_R x| ^ p ≤
          (2 * (D : ℝ)) * ρ_R ^ (-p) := fun x _ ↦ by
      calc ∑ y ∈ G.neighborFinset x, ω x y * |η_R y - η_R x| ^ p
          ≤ ∑ _y ∈ G.neighborFinset x, ρ_R ^ (-p) := Finset.sum_le_sum fun y hy ↦
            hstep x y ((G.mem_neighborFinset x y).mp hy)
        _ = ((G.neighborFinset x).card : ℝ) * ρ_R ^ (-p) := by simp
        _ = (2 * (D : ℝ)) * ρ_R ^ (-p) := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.intLatticeGraph_degree]
            push_cast; ring
    have hT_card : T.card ≤ (2 * D + 1) * A_R.card := by
      have hbi : (A_R.biUnion fun v ↦ G.neighborFinset v).card ≤ A_R.card * (2 * D) := by
        calc (A_R.biUnion fun v ↦ G.neighborFinset v).card
            ≤ ∑ v ∈ A_R, (G.neighborFinset v).card := Finset.card_biUnion_le
          _ = ∑ _v ∈ A_R, (2 * D) := Finset.sum_congr rfl fun v _ ↦ by
              rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.intLatticeGraph_degree]
          _ = A_R.card * (2 * D) := by simp
      calc T.card
          ≤ A_R.card + (A_R.biUnion fun v ↦ G.neighborFinset v).card := Finset.card_union_le _ _
        _ ≤ A_R.card + A_R.card * (2 * D) := Nat.add_le_add_left hbi _
        _ = (2 * D + 1) * A_R.card := by ring
    have hT_card_real : (T.card : ℝ) ≤ (2 * (D : ℝ) + 1) * (A_R.card : ℝ) := by
      exact_mod_cast hT_card
    have hAR_card : (A_R.card : ℝ) ≤ (2 * D : ℝ) ^ D * ρ_R ^ (D : ℝ) := by
      simpa only [Real.rpow_natCast] using card_intL1Ball_le_mul_rpow D hD 0 hρ_ge1
    calc (1 / 2 : ℝ) * ∑ x ∈ T, ∑ y ∈ G.neighborFinset x, ω x y * |η_R y - η_R x| ^ p
        ≤ (1 / 2 : ℝ) * ∑ _x ∈ T, (2 * (D : ℝ)) * ρ_R ^ (-p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by norm_num)
      _ = (D : ℝ) * (T.card : ℝ) * ρ_R ^ (-p) := by simp; ring
      _ ≤ (D : ℝ) * ((2 * (D : ℝ) + 1) * (A_R.card : ℝ)) * ρ_R ^ (-p) := by
          gcongr
      _ ≤ (D : ℝ) * ((2 * (D : ℝ) + 1) * ((2 * D : ℝ) ^ D * ρ_R ^ (D : ℝ))) * ρ_R ^ (-p) := by
          gcongr
      _ = (D : ℝ) * (2 * (D : ℝ) + 1) * (2 * D : ℝ) ^ D * (ρ_R ^ (D : ℝ) * ρ_R ^ (-p)) := by
          ring
      _ = (D : ℝ) * (2 * (D : ℝ) + 1) * (2 * D : ℝ) ^ D * ρ_R ^ ((D : ℝ) - p) := by
          rw [← Real.rpow_add hρ_pos, sub_eq_add_neg]
  let B_half : Finset (Fin D → ℤ) := intL1Ball 0 (Nat.floor (ρ_R / 2))
  have hB_half_sub : B_half ⊆ A_R := intL1Ball_mono 0 (Nat.floor_mono (by linarith))
  have hnorm_lb : ((4 * D : ℝ) ^ D)⁻¹ * (2 : ℝ) ^ (-p) * ρ_R ^ (D : ℝ) ≤
      (lpNorm μ A_R p η_R) ^ p := by
    have hη_half : ∀ x ∈ B_half, (2 : ℝ) ^ (-p) ≤ |η_R x| ^ p := fun x hx ↦ by
      rw [mem_intL1Ball, intL1Dist_zero_left] at hx
      have hx_le : (intL1Norm x : ℝ) ≤ ρ_R / 2 :=
        (Nat.cast_le.mpr hx).trans (Nat.floor_le (by linarith))
      have hge_half : (1 / 2 : ℝ) ≤ 1 - (intL1Norm x : ℝ) / ρ_R := by
        have hdiv_le : (intL1Norm x : ℝ) / ρ_R ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hρ_pos (by norm_num)]
          linarith
        linarith
      have hη_ge : (1 / 2 : ℝ) ≤ η_R x := by
        dsimp only [η_R]
        rw [posPart_eq_self (by linarith)]
        exact hge_half
      calc (2 : ℝ) ^ (-p) = ((2 : ℝ)⁻¹) ^ p := by
            rw [Real.rpow_neg zero_le_two, Real.inv_rpow zero_le_two]
        _ = (1 / 2 : ℝ) ^ p := by rw [one_div]
        _ ≤ |η_R x| ^ p := Real.rpow_le_rpow (by norm_num)
            (hη_ge.trans (le_abs_self _)) hp0.le
    have hsum_ge : (B_half.card : ℝ) * (2 : ℝ) ^ (-p) ≤ (lpNorm μ A_R p η_R) ^ p := by
      rw [lpNorm_rpow hp0 (fun x _ ↦ (hμ x).le)]
      calc (B_half.card : ℝ) * (2 : ℝ) ^ (-p)
          = ∑ _x ∈ B_half, (2 : ℝ) ^ (-p) := by simp
        _ ≤ ∑ x ∈ B_half, |η_R x| ^ p := Finset.sum_le_sum hη_half
        _ = ∑ x ∈ B_half, μ x * |η_R x| ^ p := Finset.sum_congr rfl fun x _ ↦ by
            simp [μ]
        _ ≤ ∑ x ∈ A_R, μ x * |η_R x| ^ p :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_half_sub fun x _ _ ↦
              mul_nonneg (hμ x).le (Real.rpow_nonneg (abs_nonneg _) _)
    have hcard_half := card_intL1Ball_ge D hD 0 (show 1 ≤ ρ_R / 2 by linarith)
    have hpow_half : (((2 * D : ℝ) ^ D)⁻¹) * (ρ_R / 2) ^ D =
        ((4 * D : ℝ) ^ D)⁻¹ * ρ_R ^ (D : ℝ) := by
      rw [div_pow, Real.rpow_natCast, show (4 * (D : ℝ)) ^ D = (2 * (D : ℝ)) ^ D * (2 : ℝ) ^ D by
        rw [← mul_pow]; ring_nf, mul_inv]
      ring
    rw [hpow_half] at hcard_half
    calc ((4 * D : ℝ) ^ D)⁻¹ * (2 : ℝ) ^ (-p) * ρ_R ^ (D : ℝ)
        = (((4 * D : ℝ) ^ D)⁻¹ * ρ_R ^ (D : ℝ)) * (2 : ℝ) ^ (-p) := by ring
      _ ≤ (B_half.card : ℝ) * (2 : ℝ) ^ (-p) := by gcongr
      _ ≤ (lpNorm μ A_R p η_R) ^ p := hsum_ge
  have hnorm_pow_pos : 0 < (lpNorm μ A_R p η_R) ^ p :=
    lt_of_lt_of_le (by positivity) hnorm_lb
  have hnorm_pos : 0 < lpNorm μ A_R p η_R :=
    lt_of_le_of_ne (lpNorm_nonneg (fun x _ ↦ (hμ x).le) p η_R) fun h0 ↦ by
      rw [← h0, Real.zero_rpow hp0.ne'] at hnorm_pow_pos
      exact lt_irrefl 0 hnorm_pow_pos
  have hlam_le : lam_R ≤ ((D : ℝ) * (2 * (D : ℝ) + 1) * (2 * D : ℝ) ^ D * (4 * D : ℝ) ^ D *
      (2 : ℝ) ^ p) * ρ_R ^ (-p) := by
    have hdiv : lam_R ≤ ((D : ℝ) * (2 * (D : ℝ) + 1) * (2 * D : ℝ) ^ D * ρ_R ^ ((D : ℝ) - p)) /
        (((4 * D : ℝ) ^ D)⁻¹ * (2 : ℝ) ^ (-p) * ρ_R ^ (D : ℝ)) :=
      (localizedEigenvalue_le_div hω.nonneg hη_ΩR hnorm_pos).trans
        (div_le_div₀ (by positivity) hE_η (by positivity) hnorm_lb)
    refine hdiv.trans_eq ?_
    have hρD_eq : ρ_R ^ ((D : ℝ) - p) / ρ_R ^ (D : ℝ) = ρ_R ^ (-p) := by
      rw [← Real.rpow_sub hρ_pos, sub_sub_cancel_left]
    rw [show ((D : ℝ) * (2 * (D : ℝ) + 1) * (2 * D : ℝ) ^ D * ρ_R ^ ((D : ℝ) - p)) /
        (((4 * D : ℝ) ^ D)⁻¹ * (2 : ℝ) ^ (-p) * ρ_R ^ (D : ℝ)) =
        ((D : ℝ) * (2 * (D : ℝ) + 1) * (2 * D : ℝ) ^ D /
            (((4 * D : ℝ) ^ D)⁻¹ * (2 : ℝ) ^ (-p))) *
          (ρ_R ^ ((D : ℝ) - p) / ρ_R ^ (D : ℝ)) by ring,
      hρD_eq, div_eq_mul_inv, mul_inv, inv_inv, Real.rpow_neg zero_le_two, inv_inv]
    ring
  have hw_norm_eq : lpNorm μ Ω_R 1 w_R = lam_R * (A_R.card : ℝ) := by
    rw [lpNorm_def, one_div_one, Real.rpow_one]
    have hsum : ∑ x ∈ Ω_R, μ x * |w_R x| ^ (1 : ℝ) =
        ∑ x ∈ Ω_R, lam_R * (if x ∈ A_R then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun x _ ↦ by
        dsimp only [μ]
        rw [intLatticeMeasure_apply, one_mul, Real.rpow_one, abs_of_nonneg (hw_nn x)]
        simp [w_R, Set.indicator_apply]
    rw [hsum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAΩ,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hw_norm_le : lpNorm μ Ω_R 1 w_R ≤ C_tot * (R : ℝ) ^ (-(α * (p - D))) := by
    have hAR_card : (A_R.card : ℝ) ≤ (2 * D : ℝ) ^ D * ρ_R ^ (D : ℝ) := by
      simpa only [Real.rpow_natCast] using card_intL1Ball_le_mul_rpow D hD 0 hρ_ge1
    have hρ_prod : ρ_R ^ (-p) * ρ_R ^ (D : ℝ) = (R : ℝ) ^ (-(α * (p - D))) := by
      rw [← Real.rpow_add hρ_pos]
      dsimp only [ρ_R]
      rw [← Real.rpow_mul hR_pos.le, show α * (-p + (D : ℝ)) = -(α * (p - D)) by ring]
    calc lpNorm μ Ω_R 1 w_R
        = lam_R * (A_R.card : ℝ) := hw_norm_eq
      _ ≤ (((D : ℝ) * (2 * (D : ℝ) + 1) * (2 * D : ℝ) ^ D * (4 * D : ℝ) ^ D * (2 : ℝ) ^ p) *
            ρ_R ^ (-p)) * ((2 * D : ℝ) ^ D * ρ_R ^ (D : ℝ)) :=
          mul_le_mul hlam_le hAR_card (Nat.cast_nonneg _) (by positivity)
      _ = ((D : ℝ) * (2 * (D : ℝ) + 1) * ((2 * D : ℝ) ^ D * (2 * D : ℝ) ^ D) *
            (4 * D : ℝ) ^ D * (2 : ℝ) ^ p) * (ρ_R ^ (-p) * ρ_R ^ (D : ℝ)) := by ring
      _ = C_tot * (R : ℝ) ^ (-(α * (p - D))) := by
          rw [hρ_prod, ← pow_add, show D + D = 2 * D by ring]
  have hr_eq : (innerRadius G Ω_R : ℝ) = (R : ℝ) + 1 := by
    rw [innerRadius_intL1Ball_eq D hD1 0 R]
    push_cast
    ring
  have hr_pos : 0 < (R : ℝ) + 1 := by linarith
  have hR1_pow_le : ((R : ℝ) + 1) ^ β ≤ K_β * (R : ℝ) ^ β := by
    rcases le_or_gt β 0 with hβ0 | hβ0
    · have h1 := Real.rpow_le_rpow_of_nonpos hR_pos (by linarith : (R : ℝ) ≤ (R : ℝ) + 1) hβ0
      exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg hR_pos.le β) hK_β_ge1)
    · have h1 := Real.rpow_le_rpow hr_pos.le (by linarith : (R : ℝ) + 1 ≤ 2 * (R : ℝ)) hβ0.le
      rw [Real.mul_rpow zero_le_two hR_pos.le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hK_β_ge2 (Real.rpow_nonneg hR_pos.le β))
  have hprod_lt : C_tot * (R : ℝ) ^ (-(α * (p - D))) * ((R : ℝ) + 1) ^ β < C_star := by
    have hpow_δ : M / C_star < (R : ℝ) ^ δ := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (div_pos hM hC_star).le _) hR_pow_δ hδ
      rwa [← Real.rpow_mul (div_pos hM hC_star).le, one_div_mul_cancel hδ.ne',
        Real.rpow_one] at h1
    have hM_lt : M * (R : ℝ) ^ (-δ) < C_star := by
      calc M * (R : ℝ) ^ (-δ)
          < ((R : ℝ) ^ δ * C_star) * (R : ℝ) ^ (-δ) :=
            mul_lt_mul_of_pos_right ((div_lt_iff₀ hC_star).mp hpow_δ)
              (Real.rpow_pos_of_pos hR_pos (-δ))
        _ = C_star * ((R : ℝ) ^ δ * (R : ℝ) ^ (-δ)) := by ring
        _ = C_star := by
            rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    calc C_tot * (R : ℝ) ^ (-(α * (p - D))) * ((R : ℝ) + 1) ^ β
        ≤ C_tot * (R : ℝ) ^ (-(α * (p - D))) * (K_β * (R : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_left hR1_pow_le (by positivity)
      _ = M * ((R : ℝ) ^ (-(α * (p - D))) * (R : ℝ) ^ β) := by dsimp only [M]; ring
      _ = M * (R : ℝ) ^ (-δ) := by
          rw [← Real.rpow_add hR_pos, show -(α * (p - D)) + β = -δ by dsimp only [δ]; ring]
      _ < C_star := hM_lt
  rw [hr_eq, lt_div_iff₀ (Real.rpow_pos_of_pos hr_pos β)]
  exact (mul_le_mul_of_nonneg_right hw_norm_le
    (Real.rpow_nonneg hr_pos.le β)).trans_lt hprod_lt

end LatticeSharpness

end Papers.arxiv_2607_08405
