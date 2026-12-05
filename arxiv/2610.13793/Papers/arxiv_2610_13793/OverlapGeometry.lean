module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nibedita Ghosh, "Analysis of an inexact
   Schwarz domain decomposition method in 3D", arXiv:2610.13793, https://arxiv.org/abs/2610.13793.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Cap
public import Papers.arxiv_2610_13793.SphericalHarmonics3D

/-!
# Geometry of Two Overlapping Balls in 3D (`arXiv:2610.13793`)

Formalizes the overlapping two-ball domain $\Omega = B_1 \cup B_2$, spherical-cap
identifications of the interior boundaries $\Gamma_1 = \partial B_1 \cap B_2$ and
$\Gamma_2 = \partial B_2 \cap B_1$, surface-measure nullity of the intersection circle
$\partial \Gamma_1$, the rescaling homeomorphism between $\partial B_1$ and $\partial B_2$, and
concrete non-vacuity witnesses from Section 4 of Nibedita Ghosh, *Analysis of an inexact Schwarz
domain decomposition method in 3D* (`arXiv:2610.13793`, `main.tex`,
lines 272–278).

## Main declarations

* `Papers.arxiv_2610_13793.eastUnit3`, `Papers.arxiv_2610_13793.ball2Center`,
  `Papers.arxiv_2610_13793.ball2`,
  `Papers.arxiv_2610_13793.sphere2`, `Papers.arxiv_2610_13793.domainUnion`,
  `Papers.arxiv_2610_13793.IsOverlappingBalls`.
* `Papers.arxiv_2610_13793.overlapThreshold1`, `Papers.arxiv_2610_13793.interiorBdry1`,
  `Papers.arxiv_2610_13793.closedInteriorBdry1`, `Papers.arxiv_2610_13793.extBdry1`,
  `Papers.arxiv_2610_13793.interiorBdry1_eq_openSphericalCap`,
  `Papers.arxiv_2610_13793.closedInteriorBdry1_eq_closedSphericalCap`,
  `Papers.arxiv_2610_13793.closure_interiorBdry1`,
  `Papers.arxiv_2610_13793.frontier_interiorBdry1`,
  `Papers.arxiv_2610_13793.sphereMeasure3_frontier_interiorBdry1`,
  `Papers.arxiv_2610_13793.sphereMeasure3_openSphericalCap_pos`,
  `Papers.arxiv_2610_13793.interiorBdry1_nonempty`,
  `Papers.arxiv_2610_13793.compl_closedInteriorBdry1_nonempty`.
* `Papers.arxiv_2610_13793.ball2Map`, `Papers.arxiv_2610_13793.ball2Inv`,
  `Papers.arxiv_2610_13793.sphere2Equiv`,
  `Papers.arxiv_2610_13793.overlapThreshold2`, `Papers.arxiv_2610_13793.interiorBdry2`,
  `Papers.arxiv_2610_13793.closedInteriorBdry2`, `Papers.arxiv_2610_13793.interiorBdry2Sphere`,
  `Papers.arxiv_2610_13793.closedInteriorBdry2Sphere`, `Papers.arxiv_2610_13793.extBdry2Sphere`,
  `Papers.arxiv_2610_13793.closure_interiorBdry2Sphere`,
  `Papers.arxiv_2610_13793.interiorBdry2_nonempty`,
  `Papers.arxiv_2610_13793.closure_interiorBdry2`.
* Witnesses: `Papers.arxiv_2610_13793.isOverlappingBalls_witness`,
  `Papers.arxiv_2610_13793.interiorBdry1_witness_nonempty`,
  `Papers.arxiv_2610_13793.interiorBdry2_witness_nonempty`,
  `Papers.arxiv_2610_13793.compl_closedInteriorBdry1_witness_nonempty`.

## Source correspondence

* `main.tex`, Section 4 (`\label{sec:4}`, `\eqref{eqn:led}`,
  lines 272–278): two overlapping balls $B_1 = B_1(0)$, $B_2 = B_R(m, 0, 0)$, union
  $\Omega = B_1 \cup B_2$, and interior/exterior boundary decompositions
  $\partial B_i = \Gamma_i \cup (\partial B_i \setminus \Gamma_i)$.

## Formalization Notes

None (in `main.tex` line 278, $\partial B$ stands for $\partial \Omega$, the outer boundary of
$\Omega = B_1 \cup B_2$).
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2610_13793

/-! ### First Ball, Overlapping Condition, and Spherical-Cap Geometry -/

/-- The unit vector $(1, 0, 0)$ on $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
def eastUnit3 : UnitSphere3 :=
  ⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp⟩

lemma eastUnit3_def : (eastUnit3 : E3) = WithLp.toLp 2 ![1, 0, 0] := rfl

@[simp, grind =]
lemma eastUnit3_apply (i : Fin 3) : (eastUnit3 : E3) i = ![1, 0, 0] i := rfl

/-- Center $(m, 0, 0) \in \mathbb{R}^3$ of the second ball $B_2$. -/
def ball2Center (m : ℝ) : E3 := WithLp.toLp 2 ![m, 0, 0]

lemma ball2Center_def (m : ℝ) : ball2Center m = WithLp.toLp 2 ![m, 0, 0] := rfl

@[simp, grind =]
lemma ball2Center_apply (m : ℝ) (i : Fin 3) : ball2Center m i = ![m, 0, 0] i := rfl

/-- `ball2Center m` equals `m • (eastUnit3 : E3)`. -/
theorem ball2Center_eq_smul_eastUnit3 (m : ℝ) : ball2Center m = m • (eastUnit3 : E3) := by
  ext i; fin_cases i <;> simp

/-- Euclidean norm of `ball2Center m` is `|m|`. -/
theorem norm_ball2Center (m : ℝ) : ‖ball2Center m‖ = |m| := by
  rw [ball2Center_eq_smul_eastUnit3, norm_smul, norm_eq_of_mem_sphere eastUnit3, mul_one,
    Real.norm_eq_abs]

/-- The second open ball $B_2 = B_R(m, 0, 0) \subset \mathbb{R}^3$. -/
def ball2 (m R : ℝ) : Set E3 := Metric.ball (ball2Center m) R

lemma ball2_def (m R : ℝ) : ball2 m R = Metric.ball (ball2Center m) R := rfl

@[simp, grind =]
theorem mem_ball2_iff (m R : ℝ) (x : E3) : x ∈ ball2 m R ↔ dist x (ball2Center m) < R :=
  Metric.mem_ball

/-- `ball2 m R` is an open subset of $\mathbb{R}^3$. -/
theorem isOpen_ball2 (m R : ℝ) : IsOpen (ball2 m R) := by
  rw [ball2_def]; exact isOpen_ball

/-- The boundary sphere $\partial B_2 = S_R(m, 0, 0) \subset \mathbb{R}^3$. -/
abbrev sphere2 (m R : ℝ) : Type := Metric.sphere (ball2Center m) R

/-- The overlapping union domain $\Omega = B_1 \cup B_2 \subset \mathbb{R}^3$. -/
def domainUnion (m R : ℝ) : Set E3 := unitBall3 ∪ ball2 m R

lemma domainUnion_def (m R : ℝ) : domainUnion m R = unitBall3 ∪ ball2 m R := rfl

@[simp, grind =]
theorem mem_domainUnion_iff (m R : ℝ) (x : E3) :
    x ∈ domainUnion m R ↔ x ∈ unitBall3 ∨ x ∈ ball2 m R := Iff.rfl

/-- `domainUnion m R` is an open subset of $\mathbb{R}^3$. -/
theorem isOpen_domainUnion (m R : ℝ) : IsOpen (domainUnion m R) := by
  rw [domainUnion_def, unitBall3_def, ball2_def]; exact isOpen_ball.union isOpen_ball

/-- Proper overlap condition for the two balls $B_1 = B_1(0)$ and $B_2 = B_R(m, 0, 0)$:
$0 < m$, $0 < R$, $|1 - R| < m$, and $m < 1 + R$. -/
def IsOverlappingBalls (m R : ℝ) : Prop :=
  0 < m ∧ 0 < R ∧ |1 - R| < m ∧ m < 1 + R

lemma isOverlappingBalls_def (m R : ℝ) :
    IsOverlappingBalls m R = (0 < m ∧ 0 < R ∧ |1 - R| < m ∧ m < 1 + R) := rfl

@[simp, grind =]
theorem isOverlappingBalls_iff (m R : ℝ) :
    IsOverlappingBalls m R ↔ 0 < m ∧ 0 < R ∧ |1 - R| < m ∧ m < 1 + R := Iff.rfl

/-- Inner-product threshold $(1 + m^2 - R^2) / (2 m)$ defining the spherical cap
$\Gamma_1 = \partial B_1 \cap B_2$ on $\mathbb{S}^2$. -/
def overlapThreshold1 (m R : ℝ) : ℝ := (1 + m ^ 2 - R ^ 2) / (2 * m)

lemma overlapThreshold1_def (m R : ℝ) :
    overlapThreshold1 m R = (1 + m ^ 2 - R ^ 2) / (2 * m) := rfl

@[simp, grind =]
lemma overlapThreshold1_apply (m R : ℝ) :
    overlapThreshold1 m R = (1 + m ^ 2 - R ^ 2) / (2 * m) := rfl

/-- Under `IsOverlappingBalls m R`, `overlapThreshold1 m R` lies strictly inside $(-1, 1)$. -/
theorem overlapThreshold1_mem_Ioo {m R : ℝ} (h : IsOverlappingBalls m R) :
    overlapThreshold1 m R ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨hm, hR, hlt1, hlt2⟩ := (isOverlappingBalls_iff m R).mp h
  have h1mR : 1 - R < m := (le_abs_self _).trans_lt hlt1
  have hRm1 : R - 1 < m := (neg_le_abs _).trans_lt hlt1 |>.trans_eq' (by ring)
  rw [Set.mem_Ioo, overlapThreshold1_apply, lt_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

/-- The interior boundary $\Gamma_1 = \partial B_1 \cap B_2$ viewed as a subset of
$\mathbb{S}^2$. -/
def interiorBdry1 (m R : ℝ) : Set UnitSphere3 := {ξ : UnitSphere3 | (ξ : E3) ∈ ball2 m R}

lemma interiorBdry1_def (m R : ℝ) :
    interiorBdry1 m R = {ξ : UnitSphere3 | (ξ : E3) ∈ ball2 m R} := rfl

@[simp, grind =]
theorem mem_interiorBdry1_iff (m R : ℝ) (ξ : UnitSphere3) :
    ξ ∈ interiorBdry1 m R ↔ (ξ : E3) ∈ ball2 m R := Iff.rfl

/-- The closed interior boundary $\overline{\Gamma}_1 = \partial B_1 \cap \overline{B_2}$ inside
$\mathbb{S}^2$. -/
def closedInteriorBdry1 (m R : ℝ) : Set UnitSphere3 :=
  {ξ : UnitSphere3 | (ξ : E3) ∈ Metric.closedBall (ball2Center m) R}

lemma closedInteriorBdry1_def (m R : ℝ) :
    closedInteriorBdry1 m R =
      {ξ : UnitSphere3 | (ξ : E3) ∈ Metric.closedBall (ball2Center m) R} := rfl

@[simp, grind =]
theorem mem_closedInteriorBdry1_iff (m R : ℝ) (ξ : UnitSphere3) :
    ξ ∈ closedInteriorBdry1 m R ↔ (ξ : E3) ∈ Metric.closedBall (ball2Center m) R := Iff.rfl

/-- Compactness of `closedInteriorBdry1 m R` as a subtype. -/
instance instCompactSpaceClosedInteriorBdry1 (m R : ℝ) :
    CompactSpace (closedInteriorBdry1 m R) :=
  isCompact_iff_compactSpace.mp
    ((isClosed_closedBall.preimage continuous_subtype_val).isCompact)

/-- The exterior boundary $\partial B_1 \setminus \Gamma_1$ inside $\mathbb{S}^2$. -/
def extBdry1 (m R : ℝ) : Set UnitSphere3 := (interiorBdry1 m R)ᶜ

lemma extBdry1_def (m R : ℝ) : extBdry1 m R = (interiorBdry1 m R)ᶜ := rfl

@[simp, grind =]
theorem mem_extBdry1_iff (m R : ℝ) (ξ : UnitSphere3) :
    ξ ∈ extBdry1 m R ↔ ξ ∉ interiorBdry1 m R := Iff.rfl

/-- Identification of $\Gamma_1 = \partial B_1 \cap B_2$ with the open spherical cap around
`eastUnit3` at threshold `overlapThreshold1 m R`. -/
theorem interiorBdry1_eq_openSphericalCap {m R : ℝ} (hm : 0 < m) (hR : 0 < R) :
    interiorBdry1 m R = Metric.openSphericalCap (eastUnit3 : E3) (overlapThreshold1 m R) := by
  ext ξ
  rw [mem_interiorBdry1_iff, mem_ball2_iff, Metric.mem_openSphericalCap, dist_eq_norm,
    ← sq_lt_sq₀ (norm_nonneg _) hR.le, norm_sub_sq_real, norm_eq_of_mem_sphere ξ,
    ball2Center_eq_smul_eastUnit3, real_inner_smul_right, norm_smul,
    norm_eq_of_mem_sphere eastUnit3, mul_one, Real.norm_of_nonneg hm.le, overlapThreshold1_apply,
    div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Identification of $\overline{\Gamma}_1 = \partial B_1 \cap \overline{B_2}$ with the closed
spherical cap around `eastUnit3` at threshold `overlapThreshold1 m R`. -/
theorem closedInteriorBdry1_eq_closedSphericalCap {m R : ℝ} (hm : 0 < m) (hR : 0 < R) :
    closedInteriorBdry1 m R =
      Metric.closedSphericalCap (eastUnit3 : E3) (overlapThreshold1 m R) := by
  ext ξ
  rw [mem_closedInteriorBdry1_iff, Metric.mem_closedBall, Metric.mem_closedSphericalCap,
    dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hR.le, norm_sub_sq_real, norm_eq_of_mem_sphere ξ,
    ball2Center_eq_smul_eastUnit3, real_inner_smul_right, norm_smul,
    norm_eq_of_mem_sphere eastUnit3, mul_one, Real.norm_of_nonneg hm.le, overlapThreshold1_apply,
    div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- `interiorBdry1 m R` is open in $\mathbb{S}^2$. -/
theorem isOpen_interiorBdry1 (m R : ℝ) : IsOpen (interiorBdry1 m R) := by
  rw [interiorBdry1_def]; exact (isOpen_ball2 m R).preimage continuous_subtype_val

/-- `closedInteriorBdry1 m R` is closed in $\mathbb{S}^2$. -/
theorem isClosed_closedInteriorBdry1 (m R : ℝ) : IsClosed (closedInteriorBdry1 m R) := by
  rw [closedInteriorBdry1_def]; exact isClosed_closedBall.preimage continuous_subtype_val

/-- `closedInteriorBdry1 m R` is compact in $\mathbb{S}^2$. -/
theorem isCompact_closedInteriorBdry1 (m R : ℝ) : IsCompact (closedInteriorBdry1 m R) :=
  (isClosed_closedInteriorBdry1 m R).isCompact

/-- `extBdry1 m R` is closed in $\mathbb{S}^2$. -/
theorem isClosed_extBdry1 (m R : ℝ) : IsClosed (extBdry1 m R) := by
  rw [extBdry1_def]; exact (isOpen_interiorBdry1 m R).isClosed_compl

/-- `extBdry1 m R` is compact in $\mathbb{S}^2$. -/
theorem isCompact_extBdry1 (m R : ℝ) : IsCompact (extBdry1 m R) :=
  (isClosed_extBdry1 m R).isCompact

/-- `interiorBdry1 m R` is contained in `closedInteriorBdry1 m R`. -/
theorem interiorBdry1_subset_closedInteriorBdry1 (m R : ℝ) :
    interiorBdry1 m R ⊆ closedInteriorBdry1 m R := fun ξ hξ ↦ by
  rw [mem_closedInteriorBdry1_iff]
  rw [mem_interiorBdry1_iff, mem_ball2_iff] at hξ
  exact Metric.ball_subset_closedBall hξ

private lemma closure_openSphericalCap_eq_closedSphericalCap (a : UnitSphere3) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    closure (Metric.openSphericalCap (a : E3) t) = Metric.closedSphericalCap (a : E3) t := by
  refine Subset.antisymm (closure_minimal (Metric.openSphericalCap_subset_closedSphericalCap _ _)
    (Metric.isClosed_closedSphericalCap _ _)) fun ξ hξ ↦ ?_
  rw [Metric.mem_closedSphericalCap] at hξ
  rcases lt_or_eq_of_le hξ with hlt | heq
  · exact subset_closure (Metric.mem_openSphericalCap.mpr hlt)
  · let w : E3 := (ξ : E3) - t • (a : E3)
    have hw_sq : ‖w‖ ^ 2 = 1 - t ^ 2 := by
      dsimp only [w]
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere ξ, real_inner_smul_right, norm_smul,
        norm_eq_of_mem_sphere a, mul_one, Real.norm_eq_abs, sq_abs, heq]
      ring
    have hnorm_w : 0 < ‖w‖ :=
      norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hw_sq; nlinarith [ht.1, ht.2]
    have hw_norm : ‖w‖ = √(1 - t ^ 2) := by rw [← Real.sqrt_sq (norm_nonneg w), hw_sq]
    let q : UnitSphere3 := ⟨‖w‖⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_w.ne']⟩
    have haq : ⟪(a : E3), (q : E3)⟫_ℝ = 0 := by
      have hwa : ⟪w, (a : E3)⟫_ℝ = 0 := by
        dsimp only [w]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere a, heq]
        ring
      rw [real_inner_comm, show (q : E3) = ‖w‖⁻¹ • w from rfl, real_inner_smul_left, hwa,
        mul_zero]
    let θ₀ : ℝ := Real.arccos t
    have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr ht.2
    have hθ₀_lt : θ₀ < Real.pi := Real.arccos_lt_pi.mpr ht.1
    have hγ_eq : TauCeti.greatCircle a q haq θ₀ = ξ := Subtype.ext <| by
      rw [TauCeti.coe_greatCircle_apply, Real.cos_arccos ht.1.le ht.2.le, Real.sin_arccos,
        ← hw_norm]
      change t • (a : E3) + ‖w‖ • (‖w‖⁻¹ • w) = (ξ : E3)
      rw [smul_smul, mul_inv_cancel₀ hnorm_w.ne', one_smul]; dsimp only [w]; abel
    have hcont_γ : Continuous (TauCeti.greatCircle a q haq) := by
      rw [continuous_induced_rng]
      change Continuous fun φ ↦ (TauCeti.greatCircle a q haq φ : E3)
      simp_rw [TauCeti.coe_greatCircle_apply]
      fun_prop
    refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
    have hpre : ∀ᶠ θ in 𝓝 θ₀, TauCeti.greatCircle a q haq θ ∈ U :=
      (hcont_γ.continuousAt.tendsto.mono_right (by rw [hγ_eq])).eventually hU
    obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.mp hpre
    let θ₁ : ℝ := θ₀ - min (δ / 2) (θ₀ / 2)
    have hθ₁_pos : 0 < θ₁ := by dsimp only [θ₁]; linarith [min_le_right (δ / 2) (θ₀ / 2)]
    have hθ₁_lt : θ₁ < θ₀ := by
      dsimp only [θ₁]; linarith [lt_min (half_pos hδ) (half_pos hθ₀_pos)]
    have hdist : dist θ₁ θ₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hθ₁_lt)]
      dsimp only [θ₁]; linarith [min_le_left (δ / 2) (θ₀ / 2)]
    refine ⟨TauCeti.greatCircle a q haq θ₁, hδU hdist, Metric.mem_openSphericalCap.mpr ?_⟩
    rw [TauCeti.inner_greatCircle_left, ← Real.cos_arccos ht.1.le ht.2.le]
    exact Real.strictAntiOn_cos ⟨hθ₁_pos.le, (hθ₁_lt.trans hθ₀_lt).le⟩
      ⟨hθ₀_pos.le, hθ₀_lt.le⟩ hθ₁_lt

/-- Under `IsOverlappingBalls m R`, the closure of `interiorBdry1 m R` in $\mathbb{S}^2$ is
`closedInteriorBdry1 m R`. -/
theorem closure_interiorBdry1 {m R : ℝ} (h : IsOverlappingBalls m R) :
    closure (interiorBdry1 m R) = closedInteriorBdry1 m R := by
  obtain ⟨hm, hR, _, _⟩ := (isOverlappingBalls_iff m R).mp h
  rw [interiorBdry1_eq_openSphericalCap hm hR, closedInteriorBdry1_eq_closedSphericalCap hm hR]
  exact closure_openSphericalCap_eq_closedSphericalCap eastUnit3 (overlapThreshold1_mem_Ioo h)

/-- Under `IsOverlappingBalls m R`, the frontier of `interiorBdry1 m R` in $\mathbb{S}^2$ is
`closedInteriorBdry1 m R \ interiorBdry1 m R`. -/
theorem frontier_interiorBdry1 {m R : ℝ} (h : IsOverlappingBalls m R) :
    frontier (interiorBdry1 m R) = closedInteriorBdry1 m R \ interiorBdry1 m R := by
  rw [frontier, closure_interiorBdry1 h, (isOpen_interiorBdry1 m R).interior_eq]

private lemma frontier_interiorBdry1_eq_preimage {m R : ℝ} (h : IsOverlappingBalls m R) :
    frontier (interiorBdry1 m R) =
      (fun ξ : UnitSphere3 ↦ ⟪(eastUnit3 : E3), (ξ : E3)⟫_ℝ) ⁻¹' {overlapThreshold1 m R} := by
  obtain ⟨hm, hR, _, _⟩ := (isOverlappingBalls_iff m R).mp h
  rw [frontier_interiorBdry1 h, interiorBdry1_eq_openSphericalCap hm hR,
    closedInteriorBdry1_eq_closedSphericalCap hm hR]
  ext ξ
  simp only [Set.mem_sdiff, Metric.mem_closedSphericalCap, Metric.mem_openSphericalCap,
    Set.mem_preimage, Set.mem_singleton_iff, real_inner_comm (ξ : E3) (eastUnit3 : E3)]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) h1, fun heq ↦ ⟨heq.ge, heq.not_gt⟩⟩

/-- Under `IsOverlappingBalls m R`, the boundary circle `frontier (interiorBdry1 m R)` has zero
surface measure on $\mathbb{S}^2$. -/
theorem sphereMeasure3_frontier_interiorBdry1 {m R : ℝ} (h : IsOverlappingBalls m R) :
    sphereMeasure3 (frontier (interiorBdry1 m R)) = 0 := by
  rw [frontier_interiorBdry1_eq_preimage h, sphereMeasure3_def]
  have hmeas : Measurable (fun ξ : UnitSphere3 ↦ ⟪(eastUnit3 : E3), (ξ : E3)⟫_ℝ) := by fun_prop
  rw [← Measure.map_apply hmeas (measurableSet_singleton _),
    MvPolynomial.map_inner_toSphere_fin_three eastUnit3, smul_apply,
    Measure.restrict_apply (measurableSet_singleton _)]
  have hvol : volume ({overlapThreshold1 m R} ∩ Set.Icc (-1 : ℝ) 1) = 0 :=
    measure_mono_null Set.inter_subset_left (by simp)
  rw [hvol, smul_zero]

/-- For every unit vector `a` and threshold `t < 1`, the open spherical cap
`Metric.openSphericalCap (a : E3) t` has strictly positive `sphereMeasure3` surface measure. -/
theorem sphereMeasure3_openSphericalCap_pos (a : UnitSphere3) {t : ℝ} (ht : t < 1) :
    0 < sphereMeasure3 (Metric.openSphericalCap (a : E3) t) := by
  have hmeas : Measurable (fun ξ : UnitSphere3 ↦ ⟪(a : E3), (ξ : E3)⟫_ℝ) := by fun_prop
  have hset : Metric.openSphericalCap (a : E3) t =
      (fun ξ : UnitSphere3 ↦ ⟪(a : E3), (ξ : E3)⟫_ℝ) ⁻¹' Set.Ioi t := by
    ext ξ; simp only [Metric.mem_openSphericalCap, Set.mem_preimage, Set.mem_Ioi, real_inner_comm]
  rw [hset, sphereMeasure3_def, ← Measure.map_apply hmeas measurableSet_Ioi,
    MvPolynomial.map_inner_toSphere_fin_three a, smul_apply,
    Measure.restrict_apply measurableSet_Ioi, smul_eq_mul]
  have hsub : Set.Ioo (max t (-1)) 1 ⊆ Set.Ioi t ∩ Set.Icc (-1 : ℝ) 1 := fun s hs ↦
    ⟨(le_max_left t (-1)).trans_lt hs.1, ⟨(le_max_right t (-1)).trans hs.1.le, hs.2.le⟩⟩
  have hvol : 0 < volume (Set.Ioo (max t (-1)) 1) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr (max_lt ht (by norm_num))
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (hvol.trans_le (measure_mono hsub)).ne'

/-- Under `IsOverlappingBalls m R`, `interiorBdry1 m R` is nonempty. -/
theorem interiorBdry1_nonempty {m R : ℝ} (h : IsOverlappingBalls m R) :
    (interiorBdry1 m R).Nonempty := by
  obtain ⟨hm, hR, _, _⟩ := (isOverlappingBalls_iff m R).mp h
  refine ⟨eastUnit3, ?_⟩
  rw [interiorBdry1_eq_openSphericalCap hm hR, Metric.mem_openSphericalCap,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere eastUnit3, one_pow]
  exact (overlapThreshold1_mem_Ioo h).2

/-- Under `IsOverlappingBalls m R`, the complement `(closedInteriorBdry1 m R)ᶜ` is nonempty. -/
theorem compl_closedInteriorBdry1_nonempty {m R : ℝ} (h : IsOverlappingBalls m R) :
    ((closedInteriorBdry1 m R)ᶜ).Nonempty := by
  obtain ⟨hm, hR, _, _⟩ := (isOverlappingBalls_iff m R).mp h
  refine ⟨-eastUnit3, ?_⟩
  rw [Set.mem_compl_iff, closedInteriorBdry1_eq_closedSphericalCap hm hR,
    Metric.mem_closedSphericalCap, coe_neg_sphere, inner_neg_left,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere eastUnit3, one_pow, not_le]
  exact (overlapThreshold1_mem_Ioo h).1

/-! ### Rescaling Homeomorphism and Second Ball Geometry -/

/-- Affine map $x \mapsto (m, 0, 0) + R x$ sending the unit ball $B_1$ onto $B_2$. -/
def ball2Map (m R : ℝ) (x : E3) : E3 := ball2Center m + R • x

lemma ball2Map_def (m R : ℝ) (x : E3) : ball2Map m R x = ball2Center m + R • x := rfl

@[simp, grind =]
lemma ball2Map_apply (m R : ℝ) (x : E3) : ball2Map m R x = ball2Center m + R • x := rfl

/-- Inverse affine normalization $y \mapsto R^{-1} (y - (m, 0, 0))$ sending $B_2$ onto $B_1$. -/
def ball2Inv (m R : ℝ) (y : E3) : E3 := R⁻¹ • (y - ball2Center m)

lemma ball2Inv_def (m R : ℝ) (y : E3) : ball2Inv m R y = R⁻¹ • (y - ball2Center m) := rfl

@[simp, grind =]
lemma ball2Inv_apply (m R : ℝ) (y : E3) : ball2Inv m R y = R⁻¹ • (y - ball2Center m) := rfl

/-- Right-inverse identity `ball2Map m R (ball2Inv m R y) = y` for `R ≠ 0`. -/
theorem ball2Map_ball2Inv {m R : ℝ} (hR : R ≠ 0) (y : E3) :
    ball2Map m R (ball2Inv m R y) = y := by
  simp [ball2Map_apply, ball2Inv_apply, smul_smul, hR]

/-- Left-inverse identity `ball2Inv m R (ball2Map m R x) = x` for `R ≠ 0`. -/
theorem ball2Inv_ball2Map {m R : ℝ} (hR : R ≠ 0) (x : E3) :
    ball2Inv m R (ball2Map m R x) = x := by
  simp [ball2Map_apply, ball2Inv_apply, smul_smul, hR]

/-- `ball2Map m R x ∈ ball2 m R` if and only if `x ∈ unitBall3` for `0 < R`. -/
theorem ball2Map_mem_ball2_iff {m R : ℝ} (hR : 0 < R) (x : E3) :
    ball2Map m R x ∈ ball2 m R ↔ x ∈ unitBall3 := by
  rw [mem_ball2_iff, mem_unitBall3_iff, ball2Map_apply, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg hR.le, mul_lt_iff_lt_one_right hR]

/-- `ball2Inv m R y ∈ unitBall3` if and only if `y ∈ ball2 m R` for `0 < R`. -/
theorem ball2Inv_mem_unitBall3_iff {m R : ℝ} (hR : 0 < R) (y : E3) :
    ball2Inv m R y ∈ unitBall3 ↔ y ∈ ball2 m R := by
  rw [mem_unitBall3_iff, mem_ball2_iff, ball2Inv_apply, dist_eq_norm, norm_smul, norm_inv,
    Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR, mul_one]

/-- `ball2Map m R x ∈ Metric.sphere (ball2Center m) R` iff `x ∈ Metric.sphere 0 1` for `0 < R`. -/
theorem ball2Map_mem_sphere_iff {m R : ℝ} (hR : 0 < R) (x : E3) :
    ball2Map m R x ∈ Metric.sphere (ball2Center m) R ↔ x ∈ Metric.sphere (0 : E3) 1 := by
  rw [mem_sphere, mem_sphere_zero_iff_norm, ball2Map_apply, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg hR.le, mul_comm, mul_eq_right₀ hR.ne']

/-- `ball2Inv m R y ∈ Metric.sphere 0 1` iff `y ∈ Metric.sphere (ball2Center m) R` for `0 < R`. -/
theorem ball2Inv_mem_sphere_iff {m R : ℝ} (hR : 0 < R) (y : E3) :
    ball2Inv m R y ∈ Metric.sphere (0 : E3) 1 ↔ y ∈ Metric.sphere (ball2Center m) R := by
  rw [mem_sphere_zero_iff_norm, mem_sphere, ball2Inv_apply, dist_eq_norm, norm_smul, norm_inv,
    Real.norm_of_nonneg hR.le, inv_mul_eq_iff_eq_mul₀ hR.ne', mul_one]

/-- Rescaling homeomorphism `UnitSphere3 ≃ₜ sphere2 m R` for `0 < R`. -/
def sphere2Equiv (m R : ℝ) (hR : 0 < R) : UnitSphere3 ≃ₜ sphere2 m R where
  toFun ξ := ⟨ball2Map m R (ξ : E3), (ball2Map_mem_sphere_iff hR (ξ : E3)).mpr ξ.2⟩
  invFun η := ⟨ball2Inv m R (η : E3), (ball2Inv_mem_sphere_iff hR (η : E3)).mpr η.2⟩
  left_inv ξ := Subtype.ext (ball2Inv_ball2Map hR.ne' (ξ : E3))
  right_inv η := Subtype.ext (ball2Map_ball2Inv hR.ne' (η : E3))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    simp only [ball2Map_apply]
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    simp only [ball2Inv_apply]
    fun_prop

lemma sphere2Equiv_def (m R : ℝ) (hR : 0 < R) (ξ : UnitSphere3) :
    (sphere2Equiv m R hR ξ : sphere2 m R) =
      ⟨ball2Map m R (ξ : E3), (ball2Map_mem_sphere_iff hR (ξ : E3)).mpr ξ.2⟩ := rfl

@[simp, grind =]
lemma coe_sphere2Equiv_apply (m R : ℝ) (hR : 0 < R) (ξ : UnitSphere3) :
    ((sphere2Equiv m R hR ξ : sphere2 m R) : E3) = ball2Map m R (ξ : E3) := rfl

@[simp, grind =]
lemma coe_sphere2Equiv_symm_apply (m R : ℝ) (hR : 0 < R) (η : sphere2 m R) :
    ((sphere2Equiv m R hR).symm η : E3) = ball2Inv m R (η : E3) := rfl

/-- Inner-product threshold $(m^2 + R^2 - 1) / (2 m R)$ characterizing the preimage of
$\Gamma_2 = \partial B_2 \cap B_1$ on $\mathbb{S}^2$ under `sphere2Equiv`. -/
def overlapThreshold2 (m R : ℝ) : ℝ := (m ^ 2 + R ^ 2 - 1) / (2 * m * R)

lemma overlapThreshold2_def (m R : ℝ) :
    overlapThreshold2 m R = (m ^ 2 + R ^ 2 - 1) / (2 * m * R) := rfl

@[simp, grind =]
lemma overlapThreshold2_apply (m R : ℝ) :
    overlapThreshold2 m R = (m ^ 2 + R ^ 2 - 1) / (2 * m * R) := rfl

/-- Under `IsOverlappingBalls m R`, `overlapThreshold2 m R` lies strictly inside $(-1, 1)$. -/
theorem overlapThreshold2_mem_Ioo {m R : ℝ} (h : IsOverlappingBalls m R) :
    overlapThreshold2 m R ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨hm, hR, hlt1, hlt2⟩ := (isOverlappingBalls_iff m R).mp h
  have h1mR : 1 - R < m := (le_abs_self _).trans_lt hlt1
  have hRm1 : R - 1 < m := (neg_le_abs _).trans_lt hlt1 |>.trans_eq' (by ring)
  rw [Set.mem_Ioo, overlapThreshold2_apply, lt_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

/-- The interior boundary $\Gamma_2 = \partial B_2 \cap B_1$ in $\mathbb{R}^3$. -/
def interiorBdry2 (m R : ℝ) : Set E3 := Metric.sphere (ball2Center m) R ∩ unitBall3

lemma interiorBdry2_def (m R : ℝ) :
    interiorBdry2 m R = Metric.sphere (ball2Center m) R ∩ unitBall3 := rfl

@[simp, grind =]
theorem mem_interiorBdry2_iff (m R : ℝ) (y : E3) :
    y ∈ interiorBdry2 m R ↔ y ∈ Metric.sphere (ball2Center m) R ∧ y ∈ unitBall3 := Iff.rfl

/-- The closed interior boundary $\overline{\Gamma}_2 = \partial B_2 \cap \overline{B_1}$ in
$\mathbb{R}^3$. -/
def closedInteriorBdry2 (m R : ℝ) : Set E3 :=
  Metric.sphere (ball2Center m) R ∩ Metric.closedBall 0 1

lemma closedInteriorBdry2_def (m R : ℝ) :
    closedInteriorBdry2 m R = Metric.sphere (ball2Center m) R ∩ Metric.closedBall 0 1 := rfl

@[simp, grind =]
theorem mem_closedInteriorBdry2_iff (m R : ℝ) (y : E3) :
    y ∈ closedInteriorBdry2 m R ↔
      y ∈ Metric.sphere (ball2Center m) R ∧ y ∈ Metric.closedBall (0 : E3) 1 := Iff.rfl

/-- The interior boundary $\Gamma_2$ viewed as a subset of `sphere2 m R`. -/
def interiorBdry2Sphere (m R : ℝ) : Set (sphere2 m R) :=
  {η : sphere2 m R | (η : E3) ∈ unitBall3}

lemma interiorBdry2Sphere_def (m R : ℝ) :
    interiorBdry2Sphere m R = {η : sphere2 m R | (η : E3) ∈ unitBall3} := rfl

@[simp, grind =]
theorem mem_interiorBdry2Sphere_iff (m R : ℝ) (η : sphere2 m R) :
    η ∈ interiorBdry2Sphere m R ↔ (η : E3) ∈ unitBall3 := Iff.rfl

/-- The closed interior boundary $\overline{\Gamma}_2$ viewed as a subset of `sphere2 m R`. -/
def closedInteriorBdry2Sphere (m R : ℝ) : Set (sphere2 m R) :=
  {η : sphere2 m R | (η : E3) ∈ Metric.closedBall 0 1}

lemma closedInteriorBdry2Sphere_def (m R : ℝ) :
    closedInteriorBdry2Sphere m R = {η : sphere2 m R | (η : E3) ∈ Metric.closedBall 0 1} := rfl

@[simp, grind =]
theorem mem_closedInteriorBdry2Sphere_iff (m R : ℝ) (η : sphere2 m R) :
    η ∈ closedInteriorBdry2Sphere m R ↔ (η : E3) ∈ Metric.closedBall (0 : E3) 1 := Iff.rfl

/-- The exterior boundary $\partial B_2 \setminus \Gamma_2$ inside `sphere2 m R`. -/
def extBdry2Sphere (m R : ℝ) : Set (sphere2 m R) := (interiorBdry2Sphere m R)ᶜ

lemma extBdry2Sphere_def (m R : ℝ) :
    extBdry2Sphere m R = (interiorBdry2Sphere m R)ᶜ := rfl

@[simp, grind =]
theorem mem_extBdry2Sphere_iff (m R : ℝ) (η : sphere2 m R) :
    η ∈ extBdry2Sphere m R ↔ η ∉ interiorBdry2Sphere m R := Iff.rfl

/-- Preimage of `interiorBdry2Sphere m R` under `sphere2Equiv m R hR` is the open spherical cap
around `-eastUnit3` at threshold `overlapThreshold2 m R`. -/
theorem preimage_sphere2Equiv_interiorBdry2Sphere {m R : ℝ} (hm : 0 < m) (hR : 0 < R) :
    (sphere2Equiv m R hR) ⁻¹' interiorBdry2Sphere m R =
      Metric.openSphericalCap (-(eastUnit3 : E3)) (overlapThreshold2 m R) := by
  ext ξ
  rw [Set.mem_preimage, mem_interiorBdry2Sphere_iff, mem_unitBall3_iff, coe_sphere2Equiv_apply,
    ball2Map_apply, Metric.mem_openSphericalCap, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_add_sq_real, norm_ball2Center, sq_abs, norm_smul, Real.norm_of_nonneg hR.le,
    norm_eq_of_mem_sphere ξ, mul_one, ball2Center_eq_smul_eastUnit3, real_inner_smul_left,
    real_inner_smul_right, inner_neg_right, real_inner_comm (eastUnit3 : E3) (ξ : E3),
    overlapThreshold2_apply, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Preimage of `closedInteriorBdry2Sphere m R` under `sphere2Equiv m R hR` is the closed spherical
cap around `-eastUnit3` at threshold `overlapThreshold2 m R`. -/
theorem preimage_sphere2Equiv_closedInteriorBdry2Sphere {m R : ℝ} (hm : 0 < m) (hR : 0 < R) :
    (sphere2Equiv m R hR) ⁻¹' closedInteriorBdry2Sphere m R =
      Metric.closedSphericalCap (-(eastUnit3 : E3)) (overlapThreshold2 m R) := by
  ext ξ
  rw [Set.mem_preimage, mem_closedInteriorBdry2Sphere_iff, mem_closedBall_zero_iff,
    coe_sphere2Equiv_apply, ball2Map_apply, Metric.mem_closedSphericalCap,
    ← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_add_sq_real, norm_ball2Center, sq_abs,
    norm_smul, Real.norm_of_nonneg hR.le, norm_eq_of_mem_sphere ξ, mul_one,
    ball2Center_eq_smul_eastUnit3, real_inner_smul_left, real_inner_smul_right, inner_neg_right,
    real_inner_comm (eastUnit3 : E3) (ξ : E3), overlapThreshold2_apply, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- `interiorBdry2Sphere m R` is open in `sphere2 m R`. -/
theorem isOpen_interiorBdry2Sphere (m R : ℝ) : IsOpen (interiorBdry2Sphere m R) := by
  rw [interiorBdry2Sphere_def, unitBall3_def]; exact isOpen_ball.preimage continuous_subtype_val

/-- `closedInteriorBdry2Sphere m R` is closed in `sphere2 m R`. -/
theorem isClosed_closedInteriorBdry2Sphere (m R : ℝ) :
    IsClosed (closedInteriorBdry2Sphere m R) := by
  rw [closedInteriorBdry2Sphere_def]; exact isClosed_closedBall.preimage continuous_subtype_val

/-- `closedInteriorBdry2Sphere m R` is compact in `sphere2 m R`. -/
theorem isCompact_closedInteriorBdry2Sphere (m R : ℝ) :
    IsCompact (closedInteriorBdry2Sphere m R) := by
  have : CompactSpace (sphere2 m R) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (ball2Center m) R)
  exact (isClosed_closedInteriorBdry2Sphere m R).isCompact

/-- `extBdry2Sphere m R` is closed in `sphere2 m R`. -/
theorem isClosed_extBdry2Sphere (m R : ℝ) : IsClosed (extBdry2Sphere m R) := by
  rw [extBdry2Sphere_def]; exact (isOpen_interiorBdry2Sphere m R).isClosed_compl

/-- `interiorBdry2Sphere m R` is contained in `closedInteriorBdry2Sphere m R`. -/
theorem interiorBdry2Sphere_subset_closedInteriorBdry2Sphere (m R : ℝ) :
    interiorBdry2Sphere m R ⊆ closedInteriorBdry2Sphere m R := fun η hη ↦ by
  rw [mem_closedInteriorBdry2Sphere_iff]
  rw [mem_interiorBdry2Sphere_iff, unitBall3_def] at hη
  exact Metric.ball_subset_closedBall hη

/-- Under `IsOverlappingBalls m R`, the closure of `interiorBdry2Sphere m R` in `sphere2 m R` is
`closedInteriorBdry2Sphere m R`. -/
theorem closure_interiorBdry2Sphere {m R : ℝ} (h : IsOverlappingBalls m R) :
    closure (interiorBdry2Sphere m R) = closedInteriorBdry2Sphere m R := by
  obtain ⟨hm, hR, _, _⟩ := (isOverlappingBalls_iff m R).mp h
  let e := sphere2Equiv m R hR
  have himg : interiorBdry2Sphere m R = e '' (e ⁻¹' interiorBdry2Sphere m R) :=
    (e.image_preimage _).symm
  have himg_cl : closedInteriorBdry2Sphere m R = e '' (e ⁻¹' closedInteriorBdry2Sphere m R) :=
    (e.image_preimage _).symm
  rw [himg, ← e.image_closure, preimage_sphere2Equiv_interiorBdry2Sphere hm hR,
    ← coe_neg_sphere eastUnit3,
    closure_openSphericalCap_eq_closedSphericalCap (-eastUnit3) (overlapThreshold2_mem_Ioo h),
    coe_neg_sphere, ← preimage_sphere2Equiv_closedInteriorBdry2Sphere hm hR, ← himg_cl]

/-- Under `IsOverlappingBalls m R`, `interiorBdry2 m R` is nonempty. -/
theorem interiorBdry2_nonempty {m R : ℝ} (h : IsOverlappingBalls m R) :
    (interiorBdry2 m R).Nonempty := by
  obtain ⟨hm, hR, _, _⟩ := (isOverlappingBalls_iff m R).mp h
  refine ⟨(sphere2Equiv m R hR (-eastUnit3) : E3), (sphere2Equiv m R hR (-eastUnit3)).2, ?_⟩
  have hmem : -eastUnit3 ∈ (sphere2Equiv m R hR) ⁻¹' interiorBdry2Sphere m R := by
    rw [preimage_sphere2Equiv_interiorBdry2Sphere hm hR, Metric.mem_openSphericalCap,
      coe_neg_sphere, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere eastUnit3, one_pow]
    exact (overlapThreshold2_mem_Ioo h).2
  exact (mem_interiorBdry2Sphere_iff m R _).mp hmem

/-- Under `IsOverlappingBalls m R`, `closure (interiorBdry2 m R) = closedInteriorBdry2 m R`. -/
theorem closure_interiorBdry2 {m R : ℝ} (h : IsOverlappingBalls m R) :
    closure (interiorBdry2 m R) = closedInteriorBdry2 m R := by
  obtain ⟨_, hR, _, _⟩ := (isOverlappingBalls_iff m R).mp h
  have hsub : interiorBdry2 m R ⊆ closedInteriorBdry2 m R := fun y hy ↦ by
    rw [mem_interiorBdry2_iff, unitBall3_def] at hy
    exact ⟨hy.1, Metric.ball_subset_closedBall hy.2⟩
  have hcl : IsClosed (closedInteriorBdry2 m R) := by
    rw [closedInteriorBdry2_def]; exact isClosed_sphere.inter isClosed_closedBall
  refine Subset.antisymm (closure_minimal hsub hcl) fun y hy ↦ ?_
  rw [mem_closedInteriorBdry2_iff] at hy
  let η : sphere2 m R := ⟨y, hy.1⟩
  have hη : η ∈ closure (interiorBdry2Sphere m R) := by
    rw [closure_interiorBdry2Sphere h, mem_closedInteriorBdry2Sphere_iff]; exact hy.2
  have himg := image_closure_subset_closure_image (f := (Subtype.val : sphere2 m R → E3))
    continuous_subtype_val ⟨η, hη, rfl⟩
  have heq : (Subtype.val '' interiorBdry2Sphere m R) = interiorBdry2 m R := by
    ext z
    simp only [Set.mem_image, mem_interiorBdry2Sphere_iff, Subtype.exists, mem_interiorBdry2_iff]
    exact ⟨fun ⟨_, ha, hmem, rfl⟩ ↦ ⟨ha, hmem⟩, fun ⟨hz1, hz2⟩ ↦ ⟨z, hz1, hz2, rfl⟩⟩
  rwa [heq] at himg

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete overlapping-balls witness at $m = 1$, $R = 19 / 20$. -/
theorem isOverlappingBalls_witness : IsOverlappingBalls 1 (19 / 20) := by
  rw [isOverlappingBalls_iff]; norm_num

/-- Non-vacuity witness: $\Gamma_1$ is nonempty at $m = 1$, $R = 19 / 20$. -/
theorem interiorBdry1_witness_nonempty : (interiorBdry1 1 (19 / 20)).Nonempty :=
  interiorBdry1_nonempty isOverlappingBalls_witness

/-- Non-vacuity witness: $\Gamma_2$ is nonempty at $m = 1$, $R = 19 / 20$. -/
theorem interiorBdry2_witness_nonempty : (interiorBdry2 1 (19 / 20)).Nonempty :=
  interiorBdry2_nonempty isOverlappingBalls_witness

/-- Non-vacuity witness: $(\overline{\Gamma}_1)^c$ is nonempty at $m = 1$, $R = 19 / 20$. -/
theorem compl_closedInteriorBdry1_witness_nonempty :
    ((closedInteriorBdry1 1 (19 / 20))ᶜ).Nonempty :=
  compl_closedInteriorBdry1_nonempty isOverlappingBalls_witness

end Papers.arxiv_2610_13793

end
