module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Jorge
   Rivera-Noriega, "A class of non-cylindrical domains for parabolic equations",
   arXiv:2601.12609, https://arxiv.org/abs/2601.12609. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Spherical Distance Identity, Coordinate Splitting, and Space-Time Balls

Shared geometric infrastructure for Alberto Domínguez Corella and Jorge Rivera-Noriega,
*"A class of non-cylindrical domains for parabolic equations"* (`arXiv:2601.12609`).

## Main declarations

* `Papers.arxiv_2601_12609.norm_smul_sub_smul_sq_sub_sq` and
  `Papers.arxiv_2601_12609.spherical_sub_norm_sq`: the spherical distance identity (Lemma 1)
  expressing `‖ω₁ - ω₂‖ ^ 2` in terms of `‖r₁ • ω₁ - r₂ • ω₂‖ ^ 2 - |r₁ - r₂| ^ 2`.
* `Papers.arxiv_2601_12609.splitLast` and `Papers.arxiv_2601_12609.joinLast`: coordinate
  decomposition between `EuclideanSpace ℝ (Fin (m + 1))` and `EuclideanSpace ℝ (Fin m) × ℝ`.
* `Papers.arxiv_2601_12609.euclidBallSpaceTime`: the Euclidean ball in space-time
  `ℝ × EuclideanSpace ℝ (Fin m)` used in Definition 4, together with membership, metric-ball
  comparison, and openness lemmas.
* `Papers.arxiv_2601_12609.Internal`: shared radial normalization, oriented rotation to the
  last coordinate axis, angular Lipschitz estimate, and `WithLp 2` coordinate equivalences.
-/

public section

namespace Papers.arxiv_2601_12609

open Set Metric Topology

/-! ### Spherical distance identity (Lemma 1) -/

/-- Bilinear form of the spherical distance identity on the unit sphere in `ℝ^n`:
`‖r₁ • ω₁ - r₂ • ω₂‖ ^ 2 - |r₁ - r₂| ^ 2 = r₁ * r₂ * ‖ω₁ - ω₂‖ ^ 2` for `ω₁, ω₂ ∈ S^{n-1}`. -/
theorem norm_smul_sub_smul_sq_sub_sq {n : ℕ}
    (ω₁ ω₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r₁ r₂ : ℝ) :
    ‖r₁ • (ω₁ : EuclideanSpace ℝ (Fin n)) - r₂ • ω₂‖ ^ 2 - |r₁ - r₂| ^ 2 =
      r₁ * r₂ * ‖(ω₁ : EuclideanSpace ℝ (Fin n)) - ω₂‖ ^ 2 := by
  have hω₁ : ‖(ω₁ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.1 ω₁.2
  have hω₂ : ‖(ω₂ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.1 ω₂.2
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, hω₁, hω₂, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real, mul_one, sq_abs]
  ring

/-- **Spherical distance identity.** For `ω₁, ω₂` on the unit sphere of `ℝ^n` and `r₁, r₂ > 0`,
`‖ω₁ - ω₂‖ ^ 2 = r₁⁻¹ * r₂⁻¹ * (‖r₁ • ω₁ - r₂ • ω₂‖ ^ 2 - |r₁ - r₂| ^ 2)`. -/
theorem spherical_sub_norm_sq {n : ℕ}
    (ω₁ ω₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ‖(ω₁ : EuclideanSpace ℝ (Fin n)) - ω₂‖ ^ 2 =
      r₁⁻¹ * r₂⁻¹ *
        (‖r₁ • (ω₁ : EuclideanSpace ℝ (Fin n)) - r₂ • ω₂‖ ^ 2 - |r₁ - r₂| ^ 2) := by
  rw [norm_smul_sub_smul_sq_sub_sq]
  field_simp [hr₁.ne', hr₂.ne']

/-! ### Coordinate splitting in `ℝ^{m+1}` -/

/-- Split a vector in `EuclideanSpace ℝ (Fin (m + 1))` into its first `m` coordinates in
`EuclideanSpace ℝ (Fin m)` and its last coordinate in `ℝ`. -/
@[expose] def splitLast {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin m) × ℝ :=
  (WithLp.toLp 2 (Fin.init x.ofLp), x.ofLp (Fin.last m))

/-- Combine a vector in `EuclideanSpace ℝ (Fin m)` and a scalar in `ℝ` into
`EuclideanSpace ℝ (Fin (m + 1))`. -/
@[expose] def joinLast {m : ℕ} (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2)

@[simp]
theorem joinLast_ofLp_castSucc {m : ℕ} (p : EuclideanSpace ℝ (Fin m) × ℝ) (i : Fin m) :
    (joinLast p).ofLp i.castSucc = p.1.ofLp i := by
  simp [joinLast]

@[simp]
theorem joinLast_ofLp_last {m : ℕ} (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    (joinLast p).ofLp (Fin.last m) = p.2 := by
  simp [joinLast]

@[simp]
theorem splitLast_joinLast {m : ℕ} (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    splitLast (joinLast p) = p := by
  ext i <;> simp [splitLast, joinLast]

@[simp]
theorem joinLast_splitLast {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    joinLast (splitLast x) = x := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp [splitLast, joinLast]

@[simp]
theorem norm_joinLast_sq {m : ℕ} (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    ‖joinLast p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [joinLast, Real.norm_eq_abs, sq_abs]

@[simp]
theorem norm_splitLast_fst_le {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖(splitLast x).1‖ ≤ ‖x‖ := by
  have hsq : ‖(splitLast x).1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_joinLast_sq (splitLast x)
    rw [joinLast_splitLast] at h
    nlinarith [sq_nonneg (splitLast x).2]
  nlinarith [norm_nonneg (splitLast x).1, norm_nonneg x]

@[simp]
theorem abs_splitLast_snd_le {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    |(splitLast x).2| ≤ ‖x‖ := by
  have hsq : |(splitLast x).2| ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_joinLast_sq (splitLast x)
    rw [joinLast_splitLast] at h
    have habs : |(splitLast x).2| ^ 2 = (splitLast x).2 ^ 2 := sq_abs _
    nlinarith [sq_nonneg ‖(splitLast x).1‖]
  nlinarith [abs_nonneg (splitLast x).2, norm_nonneg x]

/-! ### Euclidean ball in space-time (Definition 4) -/

/-- The Euclidean ball of radius `r` centered at `c = (t₀, x₀)` in space-time
`ℝ × EuclideanSpace ℝ (Fin m)`. -/
@[expose] def euclidBallSpaceTime {m : ℕ} (c : ℝ × EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {u | Real.sqrt ((u.1 - c.1) ^ 2 + ‖u.2 - c.2‖ ^ 2) < r}

@[simp]
theorem mem_euclidBallSpaceTime_iff {m : ℕ} {c u : ℝ × EuclideanSpace ℝ (Fin m)} {r : ℝ} :
    u ∈ euclidBallSpaceTime c r ↔ Real.sqrt ((u.1 - c.1) ^ 2 + ‖u.2 - c.2‖ ^ 2) < r :=
  Iff.rfl

theorem mem_euclidBallSpaceTime_self {m : ℕ} {c : ℝ × EuclideanSpace ℝ (Fin m)}
    {r : ℝ} (hr : 0 < r) :
    c ∈ euclidBallSpaceTime c r := by
  simpa using hr

theorem euclidBallSpaceTime_subset_ball {m : ℕ} (c : ℝ × EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    euclidBallSpaceTime c r ⊆ Metric.ball c r := by
  intro u hu
  rw [mem_euclidBallSpaceTime_iff] at hu
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
  have h1 : |u.1 - c.1| ≤ Real.sqrt ((u.1 - c.1) ^ 2 + ‖u.2 - c.2‖ ^ 2) := by
    calc |u.1 - c.1| = Real.sqrt ((u.1 - c.1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((u.1 - c.1) ^ 2 + ‖u.2 - c.2‖ ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : ‖u.2 - c.2‖ ≤ Real.sqrt ((u.1 - c.1) ^ 2 + ‖u.2 - c.2‖ ^ 2) := by
    calc ‖u.2 - c.2‖ = Real.sqrt (‖u.2 - c.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((u.1 - c.1) ^ 2 + ‖u.2 - c.2‖ ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨h1.trans_lt hu, h2.trans_lt hu⟩

theorem ball_subset_euclidBallSpaceTime {m : ℕ} (c : ℝ × EuclideanSpace ℝ (Fin m))
    {r : ℝ} (hr : 0 < r) :
    Metric.ball c (r / 2) ⊆ euclidBallSpaceTime c r := by
  intro u hu
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at hu
  rw [mem_euclidBallSpaceTime_iff, Real.sqrt_lt' hr]
  have h1 : (u.1 - c.1) ^ 2 < (r / 2) ^ 2 := by
    have habs : |u.1 - c.1| ^ 2 = (u.1 - c.1) ^ 2 := sq_abs _
    nlinarith [abs_nonneg (u.1 - c.1), hu.1]
  have h2 : ‖u.2 - c.2‖ ^ 2 < (r / 2) ^ 2 := by
    nlinarith [norm_nonneg (u.2 - c.2), hu.2]
  nlinarith

theorem isOpen_euclidBallSpaceTime {m : ℕ} (c : ℝ × EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    IsOpen (euclidBallSpaceTime c r) := by
  have hcont : Continuous (fun u : ℝ × EuclideanSpace ℝ (Fin m) =>
      Real.sqrt ((u.1 - c.1) ^ 2 + ‖u.2 - c.2‖ ^ 2)) :=
    (((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).norm.pow 2)).sqrt
  exact isOpen_lt hcont continuous_const

/-! ### Internal shared spherical and coordinate helpers -/

namespace Internal

lemma sphere_one_ne_zero {n : ℕ}
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (ω : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
  intro h
  have hnorm := mem_sphere_zero_iff_norm.1 ω.2
  simp [h] at hnorm

/-- Unit radial vector `‖x‖⁻¹ • x` on `S^m` for `x ≠ 0`. -/
noncomputable def radialUnit {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩

lemma coe_radialUnit {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ≠ 0) :
    (radialUnit x hx : EuclideanSpace ℝ (Fin (m + 1))) = ‖x‖⁻¹ • x := by
  rfl

lemma norm_smul_radialUnit {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ≠ 0) :
    ‖x‖ • (radialUnit x hx : EuclideanSpace ℝ (Fin (m + 1))) = x := by
  rw [coe_radialUnit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

lemma radialUnit_smul {m : ℕ}
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) {r : ℝ} (hr : 0 < r) :
    radialUnit (r • (ω : EuclideanSpace ℝ (Fin (m + 1))))
      (smul_ne_zero hr.ne' (sphere_one_ne_zero ω)) = ω := by
  have hω : ‖(ω : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 ω.2
  ext1
  rw [coe_radialUnit, norm_smul, Real.norm_of_nonneg hr.le, hω, mul_one, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

lemma continuous_radialUnit {m : ℕ} :
    Continuous (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) =>
      radialUnit x.1 x.2) := by
  have hu_cont :
      ContinuousOn (fun x : EuclideanSpace ℝ (Fin (m + 1)) => ‖x‖⁻¹ • x) ({0}ᶜ) :=
    (continuous_norm.continuousOn.inv₀ (fun _ hx => norm_ne_zero_iff.2 hx)).smul
      continuousOn_id
  exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hu_cont) _

private lemma det_equiv_eq {n : ℕ}
    (e b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (((e.equiv b (Equiv.refl (Fin n))).toLinearEquiv :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).det =
      e.toBasis.det b :=
  Module.Basis.det_basis b.toBasis e.toBasis

lemma exists_oriented_rotation_to_last {m : ℕ}
    (ω₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ (R : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ),
      (R.toLinearMap).det = 1 ∧ (s = 1 ∨ s = -1) ∧
      R (joinLast (0, s)) = (ω₀ : EuclideanSpace ℝ (Fin (m + 1))) := by
  cases m with
  | zero =>
    refine ⟨LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)),
      (ω₀ : EuclideanSpace ℝ (Fin 1)).ofLp 0, LinearMap.det_id, ?_, ?_⟩
    · have hω : ‖(ω₀ : EuclideanSpace ℝ (Fin 1))‖ = 1 := mem_sphere_zero_iff_norm.1 ω₀.2
      have hsq : ((ω₀ : EuclideanSpace ℝ (Fin 1)).ofLp 0) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (ω₀ : EuclideanSpace ℝ (Fin 1))
        rw [hω, one_pow] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      exact sq_eq_one_iff.1 hsq
    · ext i
      fin_cases i
      simp [joinLast]
  | succ k =>
    let e := EuclideanSpace.basisFun (Fin (k + 2)) ℝ
    have hω₀_ne : (ω₀ : EuclideanSpace ℝ (Fin (k + 2))) ≠ 0 := sphere_one_ne_zero ω₀
    have hω₀_norm : ‖(ω₀ : EuclideanSpace ℝ (Fin (k + 2)))‖ = 1 :=
      mem_sphere_zero_iff_norm.1 ω₀.2
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) = (k + 1) + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let bperp : OrthonormalBasis (Fin (k + 1)) ℝ
        (ℝ ∙ (ω₀ : EuclideanSpace ℝ (Fin (k + 2))))ᗮ :=
      OrthonormalBasis.fromOrthogonalSpanSingleton (k + 1) hω₀_ne
    let v : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 2)) :=
      Fin.snoc (fun j => (bperp j : EuclideanSpace ℝ (Fin (k + 2))))
        (ω₀ : EuclideanSpace ℝ (Fin (k + 2)))
    have hv_on : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [v, hω₀_norm]
      · simp only [v, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm,
          ↓reduceIte]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.mem_span_singleton_self _) (bperp j').2
      · simp only [v, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last i', ↓reduceIte]
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.mem_span_singleton_self _) (bperp i').2
      · simp only [v, Fin.snoc_castSucc, Fin.castSucc_inj]
        exact orthonormal_iff_ite.1 bperp.orthonormal i' j'
    have hcard : Fintype.card (Fin (k + 2)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) := by
      rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    let b₀ : OrthonormalBasis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))) :=
      (basisOfLinearIndependentOfCardEqFinrank hv_on.linearIndependent hcard).toOrthonormalBasis
        (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hv_on)
    have hb₀_apply : ∀ i, b₀ i = v i := fun i => by simp [b₀]
    have hdet_cases := OrthonormalBasis.det_to_matrix_orthonormalBasis_real e b₀
    rcases hdet_cases with hdet1 | hdetm1
    · let R := e.equiv b₀ (Equiv.refl (Fin (k + 2)))
      refine ⟨R, 1, ?_, Or.inl rfl, ?_⟩
      · have hd := det_equiv_eq e b₀
        change (R.toLinearEquiv :
          EuclideanSpace ℝ (Fin (k + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2))).det =
          e.toBasis.det b₀ at hd
        rw [hd, hdet1]
      · have hjoin : joinLast ((0 : EuclideanSpace ℝ (Fin (k + 1))), (1 : ℝ)) =
            e (Fin.last (k + 1)) := by
          ext i
          refine Fin.lastCases ?_ ?_ i <;> simp [joinLast, e, EuclideanSpace.basisFun_apply]
        rw [hjoin]
        simp [R, OrthonormalBasis.equiv_apply, hb₀_apply, v]
    · let v' : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 2)) := Function.update v 0 (- v 0)
      have hv'_on : Orthonormal ℝ v' := by
        rw [orthonormal_iff_ite]
        intro i j
        have hv_orth := orthonormal_iff_ite.1 hv_on
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · subst hi hj
          simp only [v', Function.update_self, inner_neg_left, inner_neg_right, neg_neg, ↓reduceIte]
          exact hv_orth 0 0
        · subst hi
          simp [v', hj, Ne.symm hj, hv_orth 0 j]
        · subst hj
          simp [v', hi, hv_orth i 0]
        · simp [v', hi, hj, hv_orth i j]
      let b₁ : OrthonormalBasis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))) :=
        (basisOfLinearIndependentOfCardEqFinrank hv'_on.linearIndependent hcard).toOrthonormalBasis
          (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hv'_on)
      have hb₁_apply : ∀ i, b₁ i = v' i := fun i => by simp [b₁]
      let R := e.equiv b₁ (Equiv.refl (Fin (k + 2)))
      refine ⟨R, 1, ?_, Or.inl rfl, ?_⟩
      · have hd := det_equiv_eq e b₁
        change (R.toLinearEquiv :
          EuclideanSpace ℝ (Fin (k + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2))).det =
          e.toBasis.det b₁ at hd
        have hb₁_eq : (b₁ : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 2))) =
            Function.update (b₀ : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 2))) 0
              ((-1 : ℝ) • b₀ 0) := by
          funext i
          simp only [hb₁_apply, v', Function.update_apply, hb₀_apply, neg_smul, one_smul]
        rw [hd, hb₁_eq, AlternatingMap.map_update_smul, Function.update_eq_self, hdetm1]
        norm_num
      · have hjoin : joinLast ((0 : EuclideanSpace ℝ (Fin (k + 1))), (1 : ℝ)) =
            e (Fin.last (k + 1)) := by
          ext i
          refine Fin.lastCases ?_ ?_ i <;> simp [joinLast, e, EuclideanSpace.basisFun_apply]
        have hlast_ne : Fin.last (k + 1) ≠ (0 : Fin (k + 2)) :=
          Fin.ne_of_gt (Nat.succ_pos k)
        rw [hjoin]
        simp [R, OrthonormalBasis.equiv_apply, hb₁_apply, v', hlast_ne, v]

lemma norm_radialUnit_sub_le_of_same_init {m : ℕ}
    {x' : EuclideanSpace ℝ (Fin m)} {t₁ t₂ lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (ht₁ : lam₀ / 2 ≤ |t₁|) (ht₂ : lam₀ / 2 ≤ |t₂|) (ht_sign : 0 ≤ t₁ * t₂) :
    let u₁ := joinLast (x', t₁)
    let u₂ := joinLast (x', t₂)
    have hu₁ : u₁ ≠ 0 := by
      intro h
      have h1 : t₁ = 0 := by
        simpa [u₁, joinLast] using congrArg (fun z => z.ofLp (Fin.last m)) h
      rw [h1, abs_zero] at ht₁
      linarith
    have hu₂ : u₂ ≠ 0 := by
      intro h
      have h2 : t₂ = 0 := by
        simpa [u₂, joinLast] using congrArg (fun z => z.ofLp (Fin.last m)) h
      rw [h2, abs_zero] at ht₂
      linarith
    ‖(radialUnit u₁ hu₁ : EuclideanSpace ℝ (Fin (m + 1))) -
      radialUnit u₂ hu₂‖ ≤ (4 * ‖x'‖ / lam₀ ^ 2) * |t₁ - t₂| := by
  intro u₁ u₂ hu₁ hu₂
  set r₁ := ‖u₁‖
  set r₂ := ‖u₂‖
  have hr₁_ge : |t₁| ≤ r₁ := by
    simpa [r₁, u₁] using abs_splitLast_snd_le u₁
  have hr₂_ge : |t₂| ≤ r₂ := by
    simpa [r₂, u₂] using abs_splitLast_snd_le u₂
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hsum_ge : lam₀ ≤ r₁ + r₂ := by linarith
  have hu₁_sq : r₁ ^ 2 = ‖x'‖ ^ 2 + t₁ ^ 2 := by
    simp [r₁, u₁]
  have hu₂_sq : r₂ ^ 2 = ‖x'‖ ^ 2 + t₂ ^ 2 := by
    simp [r₂, u₂]
  have hdiff_sq : ‖u₁ - u₂‖ ^ 2 = (t₁ - t₂) ^ 2 := by
    have hsub : u₁ - u₂ = joinLast (0, t₁ - t₂) := by
      ext i
      refine Fin.lastCases ?_ ?_ i <;> simp [u₁, u₂, joinLast, PiLp.sub_apply]
    rw [hsub, norm_joinLast_sq]
    simp
  have hr_diff : r₁ - r₂ = (t₁ + t₂) / (r₁ + r₂) * (t₁ - t₂) := by
    have h1 : (r₁ - r₂) * (r₁ + r₂) = (t₁ + t₂) * (t₁ - t₂) := by nlinarith
    rw [div_mul_eq_mul_div, eq_div_iff (by linarith)]
    exact h1
  have hr₁_sub : r₁ - |t₁| ≤ ‖x'‖ ^ 2 / lam₀ := by
    have h1 : (r₁ - |t₁|) * (r₁ + |t₁|) = ‖x'‖ ^ 2 := by
      have : |t₁| ^ 2 = t₁ ^ 2 := sq_abs t₁
      nlinarith
    rw [le_div_iff₀ hlam₀]
    nlinarith [norm_nonneg x']
  have hr₂_sub : r₂ - |t₂| ≤ ‖x'‖ ^ 2 / lam₀ := by
    have h1 : (r₂ - |t₂|) * (r₂ + |t₂|) = ‖x'‖ ^ 2 := by
      have : |t₂| ^ 2 = t₂ ^ 2 := sq_abs t₂
      nlinarith
    rw [le_div_iff₀ hlam₀]
    nlinarith [norm_nonneg x']
  have hsq_eq : (t₁ + t₂) ^ 2 = (|t₁| + |t₂|) ^ 2 := by
    rcases mul_nonneg_iff.1 ht_sign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]
      ring
  have hnum_bound : ‖u₁ - u₂‖ ^ 2 - |r₁ - r₂| ^ 2 ≤ (4 * ‖x'‖ ^ 2 / lam₀ ^ 2) * (t₁ - t₂) ^ 2 := by
    rw [hdiff_sq, sq_abs, hr_diff]
    have hratio : 1 - ((t₁ + t₂) / (r₁ + r₂)) ^ 2 ≤ 4 * ‖x'‖ ^ 2 / lam₀ ^ 2 := by
      have hsq_pos : 0 < (r₁ + r₂) ^ 2 := sq_pos_of_pos (by linarith)
      rw [div_pow, one_sub_div hsq_pos.ne', div_le_div_iff₀ hsq_pos (sq_pos_of_pos hlam₀), hsq_eq]
      have h2 : (r₁ + r₂) - (|t₁| + |t₂|) ≤ 2 * ‖x'‖ ^ 2 / lam₀ := by
        calc (r₁ + r₂) - (|t₁| + |t₂|) = (r₁ - |t₁|) + (r₂ - |t₂|) := by ring
          _ ≤ ‖x'‖ ^ 2 / lam₀ + ‖x'‖ ^ 2 / lam₀ := add_le_add hr₁_sub hr₂_sub
          _ = 2 * ‖x'‖ ^ 2 / lam₀ := by ring
      have h3 : ((r₁ + r₂) - (|t₁| + |t₂|)) * lam₀ ≤ 2 * ‖x'‖ ^ 2 :=
        (le_div_iff₀ hlam₀).1 h2
      have h4 : (r₁ + r₂) ^ 2 - (|t₁| + |t₂|) ^ 2 =
          ((r₁ + r₂) - (|t₁| + |t₂|)) * ((r₁ + r₂) + (|t₁| + |t₂|)) := by ring
      have h5 : (r₁ + r₂) + (|t₁| + |t₂|) ≤ 2 * (r₁ + r₂) := by linarith
      have h6 : 0 ≤ (r₁ + r₂) - (|t₁| + |t₂|) := by linarith
      calc ((r₁ + r₂) ^ 2 - (|t₁| + |t₂|) ^ 2) * lam₀ ^ 2
          = (((r₁ + r₂) - (|t₁| + |t₂|)) * lam₀) *
              (((r₁ + r₂) + (|t₁| + |t₂|)) * lam₀) := by ring
        _ ≤ (2 * ‖x'‖ ^ 2) * (2 * (r₁ + r₂) * lam₀) := by
            have ha : 0 ≤ ((r₁ + r₂) - (|t₁| + |t₂|)) * lam₀ := mul_nonneg h6 hlam₀.le
            have hb : ((r₁ + r₂) + (|t₁| + |t₂|)) * lam₀ ≤ 2 * (r₁ + r₂) * lam₀ :=
              mul_le_mul_of_nonneg_right h5 hlam₀.le
            exact mul_le_mul h3 hb (mul_nonneg (by positivity) hlam₀.le) (by positivity)
        _ = 4 * ‖x'‖ ^ 2 * (r₁ + r₂) * lam₀ := by ring
        _ ≤ 4 * ‖x'‖ ^ 2 * (r₁ + r₂) * (r₁ + r₂) :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
        _ = 4 * ‖x'‖ ^ 2 * (r₁ + r₂) ^ 2 := by ring
    calc (t₁ - t₂) ^ 2 - ((t₁ + t₂) / (r₁ + r₂) * (t₁ - t₂)) ^ 2
        = (1 - ((t₁ + t₂) / (r₁ + r₂)) ^ 2) * (t₁ - t₂) ^ 2 := by ring
      _ ≤ (4 * ‖x'‖ ^ 2 / lam₀ ^ 2) * (t₁ - t₂) ^ 2 :=
          mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  have hsphere := spherical_sub_norm_sq (radialUnit u₁ hu₁) (radialUnit u₂ hu₂) hr₁_pos hr₂_pos
  rw [norm_smul_radialUnit, norm_smul_radialUnit] at hsphere
  have hsq_bound : ‖(radialUnit u₁ hu₁ : EuclideanSpace ℝ (Fin (m + 1))) - radialUnit u₂ hu₂‖ ^ 2 ≤
      ((4 * ‖x'‖ / lam₀ ^ 2) * |t₁ - t₂|) ^ 2 := by
    have hprod : lam₀ ^ 2 / 4 ≤ r₁ * r₂ := by nlinarith
    have hinv_le : r₁⁻¹ * r₂⁻¹ ≤ 4 / lam₀ ^ 2 := by
      have h1 := inv_anti₀ (by positivity : 0 < lam₀ ^ 2 / 4) hprod
      rw [mul_inv, inv_div] at h1
      exact h1
    have hnonneg_diff : 0 ≤ ‖u₁ - u₂‖ ^ 2 - |r₁ - r₂| ^ 2 := by
      have := norm_smul_sub_smul_sq_sub_sq (radialUnit u₁ hu₁) (radialUnit u₂ hu₂) r₁ r₂
      rw [norm_smul_radialUnit, norm_smul_radialUnit] at this
      rw [this]
      positivity
    calc ‖(radialUnit u₁ hu₁ : EuclideanSpace ℝ (Fin (m + 1))) - radialUnit u₂ hu₂‖ ^ 2
        = r₁⁻¹ * r₂⁻¹ * (‖u₁ - u₂‖ ^ 2 - |r₁ - r₂| ^ 2) := hsphere
      _ ≤ (4 / lam₀ ^ 2) * ((4 * ‖x'‖ ^ 2 / lam₀ ^ 2) * (t₁ - t₂) ^ 2) :=
          mul_le_mul hinv_le hnum_bound hnonneg_diff (by positivity)
      _ = ((4 * ‖x'‖ / lam₀ ^ 2) * |t₁ - t₂|) ^ 2 := by
          rw [mul_pow, sq_abs]
          ring
  nlinarith [norm_nonneg ((radialUnit u₁ hu₁ : EuclideanSpace ℝ (Fin (m + 1))) - radialUnit u₂ hu₂),
    mul_nonneg (by positivity : 0 ≤ 4 * ‖x'‖ / lam₀ ^ 2) (abs_nonneg (t₁ - t₂))]

/-- Linear isometry equivalence between `ℝ` and `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def realEquivE1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 => t)
  invFun y := y.ofLp 0
  left_inv _ := rfl
  right_inv y := by
    ext i
    fin_cases i
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' t := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs]
    rfl

/-- Linear isometry equivalence splitting off the last coordinate into the first factor of
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))`. -/
noncomputable def splitLastLinearIsometryEquiv {m : ℕ} :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) where
  toFun x := WithLp.toLp 2 ((splitLast x).2, (splitLast x).1)
  invFun z := joinLast (z.snd, z.fst)
  left_inv x := by simp
  right_inv z := by
    simp only [splitLast_joinLast]
    exact WithLp.toLp_ofLp (p := 2) z
  map_add' x y := by
    rw [← WithLp.toLp_add]
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl ?_)
    ext i
    simp [splitLast, Fin.init_def]
  map_smul' c x := by
    rw [← WithLp.toLp_smul]
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl ?_)
    ext i
    simp [splitLast, Fin.init_def]
  norm_map' x := by
    change ‖WithLp.toLp 2 ((splitLast x).2, (splitLast x).1)‖ = ‖x‖
    rw [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    have hsq := norm_joinLast_sq (splitLast x)
    rw [joinLast_splitLast] at hsq
    rw [add_comm, ← hsq, Real.sqrt_sq (norm_nonneg x)]

@[simp]
theorem splitLastLinearIsometryEquiv_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    splitLastLinearIsometryEquiv x = WithLp.toLp 2 ((splitLast x).2, (splitLast x).1) := by
  rfl

@[simp]
theorem splitLastLinearIsometryEquiv_symm_apply {m : ℕ}
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    splitLastLinearIsometryEquiv.symm z = joinLast (z.snd, z.fst) := by
  rfl

end Internal

end Papers.arxiv_2601_12609
