module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2607_20135.ProjectionTowers

/-!
# Model Decomposition for Closed Projection Towers

Direct-sum decomposition of the lamplighter representation $\rho_{\tau, x} : \Gamma \to U(H)$
restricted to the support subspace $\mathrm{range}(P_\tau)$ of a closed projection tower
$(P_0, \dots, P_{j-1}; R)$ of positive height $j > 0$ into twisted cyclic shift model
representations $\bigoplus_{k=0}^{r-1} \pi_{x, \mu_k}$ where $r = \dim_{\mathbb{C}} P_0 H$,
completing Lemma 3.3 (`lem:tower_to_rep`) of Alon Dogon and Thomas Vidick, *Polynomial
Hilbert-Schmidt stability of the lamplighter group*, `arXiv:2607.20135v1`, proved under standard
Lean axioms.

## Main declarations

- `exists_linearIsometryEquiv_closedProjTowerRep_eq_lampModelRep`: unitary equivalence between the
  restriction of `closedProjTowerRep hτ x` to `LinearMap.range (projTowerSupp P)` and the
  orthogonal direct sum `⊕ k, lampModelRep x (μ k)`.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Section 3, Lemma 3.3 (`\label{lem:tower_to_rep}`, lines 445 & 451–455):
    `exists_linearIsometryEquiv_closedProjTowerRep_eq_lampModelRep`.
-/

public section

namespace Papers.arxiv_2607_20135

open scoped InnerProductSpace

section ModelDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma star_pow_mul_pow' {R : H →ₗ[ℂ] H} (hR : R ∈ unitary (H →ₗ[ℂ] H)) (n : ℕ) :
    (star R) ^ n * R ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (star R) ^ (n + 1) * R ^ (n + 1)
        = (star R) ^ n * (star R * R) * R ^ n := by rw [pow_succ, pow_succ']; simp only [mul_assoc]
      _ = (star R) ^ n * R ^ n := by rw [Unitary.star_mul_self_of_mem hR, mul_one]
      _ = 1 := ih

private lemma pow_mul_star_pow' {R : H →ₗ[ℂ] H} (hR : R ∈ unitary (H →ₗ[ℂ] H)) (n : ℕ) :
    R ^ n * (star R) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc R ^ (n + 1) * (star R) ^ (n + 1)
        = R ^ n * (R * star R) * (star R) ^ n := by rw [pow_succ, pow_succ']; simp only [mul_assoc]
      _ = R ^ n * (star R) ^ n := by rw [Unitary.mul_star_self_of_mem hR, mul_one]
      _ = 1 := ih

private lemma commute_star_of_mem_unitary' {U Q : H →ₗ[ℂ] H} (hU : U ∈ unitary (H →ₗ[ℂ] H))
    (hUQ : Commute U Q) : Commute (star U) Q := by
  rw [commute_iff_eq]
  calc star U * Q = star U * Q * (U * star U) := by rw [Unitary.mul_star_self_of_mem hU, mul_one]
    _ = star U * (Q * U) * star U := by simp only [mul_assoc]
    _ = star U * (U * Q) * star U := by rw [← hUQ.eq]
    _ = (star U * U) * Q * star U := by simp only [mul_assoc]
    _ = Q * star U := by rw [Unitary.star_mul_self_of_mem hU, one_mul]

private lemma proj_mul_supp_eq' {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (i : Fin j) :
    P i * projTowerSupp P = P i := by
  rw [projTowerSupp_def, Finset.mul_sum, Finset.sum_eq_single i]
  · exact (hP i).isIdempotentElem.eq
  · intro k _ hki; exact horth hki.symm
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma supp_mul_proj_eq' {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (i : Fin j) :
    projTowerSupp P * P i = P i := by
  rw [projTowerSupp_def, Finset.sum_mul, Finset.sum_eq_single i]
  · exact (hP i).isIdempotentElem.eq
  · intro k _ hki; exact horth hki
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def blockDiagOp {r j : ℕ} (M : Fin r → _root_.Matrix (Fin j) (Fin j) ℂ) :
    PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j)) →ₗ[ℂ]
      PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j)) where
  toFun f := WithLp.toLp 2 fun k ↦ _root_.Matrix.toEuclideanLin (M k) (f k)
  map_add' f g := by ext k i; simp
  map_smul' c f := by ext k i; simp

private lemma blockDiagOp_one {r j : ℕ} :
    blockDiagOp (fun _ : Fin r ↦ (1 : _root_.Matrix (Fin j) (Fin j) ℂ)) = 1 := by
  ext f k i; simp [blockDiagOp, _root_.Matrix.toLpLin_one]

private lemma blockDiagOp_mul {r j : ℕ} (M₁ M₂ : Fin r → _root_.Matrix (Fin j) (Fin j) ℂ) :
    blockDiagOp (fun k ↦ M₁ k * M₂ k) = blockDiagOp M₁ * blockDiagOp M₂ := by
  ext f k i
  change (_root_.Matrix.toEuclideanLin (M₁ k * M₂ k) (f k)) i =
    (_root_.Matrix.toEuclideanLin (M₁ k) (_root_.Matrix.toEuclideanLin (M₂ k) (f k))) i
  rw [_root_.Matrix.toLpLin_mul_same 2 (M₁ k) (M₂ k)]; rfl

private lemma blockDiagOp_star {r j : ℕ} (M : Fin r → _root_.Matrix (Fin j) (Fin j) ℂ) :
    star (blockDiagOp M) = blockDiagOp (fun k ↦ star (M k)) := by
  rw [_root_.LinearMap.star_eq_adjoint]; symm; rw [_root_.LinearMap.eq_adjoint_iff]
  intro f g
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ⟪_root_.Matrix.toEuclideanLin (star (M k)) (f k), g k⟫_ℂ =
    ⟪f k, _root_.Matrix.toEuclideanLin (M k) (g k)⟫_ℂ
  rw [← _root_.LinearMap.adjoint_inner_right,
    ← _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← _root_.Matrix.star_eq_conjTranspose, star_star]

private lemma blockDiagOp_single_self {r j : ℕ}
    (M : Fin r → _root_.Matrix (Fin j) (Fin j) ℂ) (k : Fin r) (v : EuclideanSpace ℂ (Fin j)) :
    (blockDiagOp M (PiLp.single 2 k v)) k = _root_.Matrix.toEuclideanLin (M k) v := by
  change _root_.Matrix.toEuclideanLin (M k)
    ((PiLp.single 2 k v : PiLp 2 fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j)) k) = _
  simp

private lemma blockDiagOp_single_ne {r j : ℕ}
    (M : Fin r → _root_.Matrix (Fin j) (Fin j) ℂ) {k k' : Fin r} (hk : k' ≠ k)
    (v : EuclideanSpace ℂ (Fin j)) :
    (blockDiagOp M (PiLp.single 2 k v)) k' = 0 := by
  change _root_.Matrix.toEuclideanLin (M k')
    ((PiLp.single 2 k v : PiLp 2 fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j)) k') = 0
  simp [hk]

private lemma toEuclideanLin_basisFun_apply {j : ℕ} (M : _root_.Matrix (Fin j) (Fin j) ℂ)
    (m i : Fin j) :
    (_root_.Matrix.toEuclideanLin M (EuclideanSpace.basisFun (Fin j) ℂ m)) i = M i m := by
  rw [_root_.Matrix.toLpLin_apply]
  change _root_.Matrix.mulVec M ⇑(EuclideanSpace.basisFun (Fin j) ℂ m) i = M i m
  simp [_root_.Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]

/-- Direct-sum model-representation decomposition (`lem:tower_to_rep`): for a closed projection
tower `(P; R)` of positive height `j > 0`, letting `r = finrank ℂ (range (P 0))`, there exist
eigenvalues `μ : Fin r → Circle` of `(R^*)^j` on `range (P 0)` and a linear isometry equivalence
`Φ : range (projTowerSupp P) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j))`
intertwining the restriction of `closedProjTowerRep hτ x g` to `range (projTowerSupp P)` with
the block-diagonal model representation `⊕ k, lampModelRep x (μ k) g`. -/
theorem exists_linearIsometryEquiv_closedProjTowerRep_eq_lampModelRep
    {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R)
    (x : Fin j → Bool) (hj : 0 < j) :
    ∃ (μ : Fin (Module.finrank ℂ (_root_.LinearMap.range (P ⟨0, hj⟩))) → Circle)
      (Φ : _root_.LinearMap.range (projTowerSupp P) ≃ₗᵢ[ℂ]
        PiLp 2 (fun _ : Fin (Module.finrank ℂ (_root_.LinearMap.range (P ⟨0, hj⟩))) ↦
          EuclideanSpace ℂ (Fin j))),
      ∀ (g : SimpleGraph.LamplighterGroup) (v : _root_.LinearMap.range (projTowerSupp P))
        (k : Fin (Module.finrank ℂ (_root_.LinearMap.range (P ⟨0, hj⟩)))),
        Φ ⟨(closedProjTowerRep hτ x g : H →ₗ[ℂ] H) v,
          closedProjTowerRep_mem_range_projTowerSupp hτ x g v.2⟩ k =
          _root_.Matrix.toEuclideanLin
            (lampModelRep x (μ k) g : _root_.Matrix (Fin j) (Fin j) ℂ) (Φ v k) := by
  let Q₀ : H →ₗ[ℂ] H := P ⟨0, hj⟩
  let E₀ : Submodule ℂ H := _root_.LinearMap.range Q₀
  let r : ℕ := Module.finrank ℂ E₀
  have hQ₀ : IsStarProjection Q₀ := hτ.isProjTower.isStarProjection ⟨0, hj⟩
  have hTj_conj : (star R) ^ j * Q₀ * R ^ j = Q₀ := by
    simpa [Q₀] using hτ.star_pow_mul_apply_mul_pow hj ⟨0, hj⟩ j
  have hTj_comm : Commute ((star R) ^ j) Q₀ := by
    rw [commute_iff_eq]
    calc (star R) ^ j * Q₀ = (star R) ^ j * Q₀ * (R ^ j * (star R) ^ j) := by
          rw [pow_mul_star_pow' hτ.isProjTower.mem_unitary j, mul_one]
      _ = ((star R) ^ j * Q₀ * R ^ j) * (star R) ^ j := by simp only [mul_assoc]
      _ = Q₀ * (star R) ^ j := by rw [hTj_conj]
  let U₀ : E₀ →ₗ[ℂ] E₀ := subspaceCompress Q₀ ((star R) ^ j)
  have hstarRj_unit : (star R) ^ j ∈ unitary (H →ₗ[ℂ] H) :=
    pow_mem (Unitary.star_mem hτ.isProjTower.mem_unitary) j
  have hU₀ : U₀ ∈ unitary (E₀ →ₗ[ℂ] E₀) := by
    rw [Unitary.mem_iff, ← subspaceCompress_star]
    refine ⟨?_, ?_⟩
    · rw [subspaceCompress_mul_of_commute hQ₀ (commute_star_of_mem_unitary' hstarRj_unit hTj_comm),
        star_pow, star_star, pow_mul_star_pow' hτ.isProjTower.mem_unitary j, subspaceCompress_one]
    · rw [subspaceCompress_mul_of_commute hQ₀ hTj_comm, star_pow, star_star,
        star_pow_mul_pow' hτ.isProjTower.mem_unitary j, subspaceCompress_one]
  obtain ⟨b₀, μ, hb₀⟩ := LinearMap.exists_orthonormalBasis_eigenvector_of_mem_unitary hU₀
  have hdim_level : ∀ m : Fin j, Module.finrank ℂ (_root_.LinearMap.range (P m)) = r := fun m ↦ by
    have hp_m := (_root_.LinearMap.isProj_range_iff_isIdempotentElem (P m)).mpr
      (hτ.isProjTower.isStarProjection m).isIdempotentElem
    have hp_0 := (_root_.LinearMap.isProj_range_iff_isIdempotentElem Q₀).mpr hQ₀.isIdempotentElem
    have htr_m : _root_.LinearMap.trace ℂ H (P m) = _root_.LinearMap.trace ℂ H Q₀ := by
      have hm : (star R) ^ m.1 * Q₀ * R ^ m.1 = P m := by
        simpa [Q₀, Nat.mod_eq_of_lt m.2] using hτ.star_pow_mul_apply_mul_pow hj ⟨0, hj⟩ m.1
      rw [← hm, _root_.LinearMap.trace_mul_comm, ← mul_assoc,
        pow_mul_star_pow' hτ.isProjTower.mem_unitary m.1, one_mul]
    exact Nat.cast_injective (show (Module.finrank ℂ (_root_.LinearMap.range (P m)) : ℂ) = r by
      rw [← hp_m.trace, htr_m, hp_0.trace])
  have hdim_supp : Module.finrank ℂ (_root_.LinearMap.range (projTowerSupp P)) = r * j := by
    have hp_supp := (_root_.LinearMap.isProj_range_iff_isIdempotentElem (projTowerSupp P)).mpr
      hτ.isProjTower.isStarProjection_projTowerSupp.isIdempotentElem
    have htr : ∀ m : Fin j, _root_.LinearMap.trace ℂ H (P m) = (r : ℂ) := fun m ↦ by
      rw [((_root_.LinearMap.isProj_range_iff_isIdempotentElem (P m)).mpr
        (hτ.isProjTower.isStarProjection m).isIdempotentElem).trace, hdim_level m]
    exact Nat.cast_injective (by
      rw [← hp_supp.trace, projTowerSupp_def, map_sum]; simp_rw [htr]
      simp [mul_comm])
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · have hdim0 : Module.finrank ℂ (_root_.LinearMap.range (projTowerSupp P)) = 0 := by
      rw [hdim_supp, hr0, zero_mul]
    have : Subsingleton (_root_.LinearMap.range (projTowerSupp P)) :=
      Module.finrank_zero_iff.mp hdim0
    have : IsEmpty (Fin r) := by rw [hr0]; exact Fin.isEmpty
    have : Subsingleton (PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j))) :=
      (WithLp.equiv 2 (∀ _ : Fin r, EuclideanSpace ℂ (Fin j))).injective.subsingleton
    refine ⟨μ, LinearIsometryEquiv.ofBounds (0 : _root_.LinearMap.range (projTowerSupp P) ≃ₗ[ℂ] _)
      (fun y ↦ by rw [Subsingleton.elim y 0]; simp)
      (fun y ↦ by rw [Subsingleton.elim y 0]; simp),
      fun _ _ k ↦ Fin.elim0 (hr0 ▸ k)⟩
  · have hQ_supp : IsStarProjection (projTowerSupp P) :=
      hτ.isProjTower.isStarProjection_projTowerSupp
    have hPQ : ∀ i : Fin j, P i * projTowerSupp P = P i :=
      proj_mul_supp_eq' hτ.isProjTower.isStarProjection (fun _ _ h ↦ hτ.isProjTower.pairwise_mul h)
    let suppRep := closedProjTowerSubspaceRep hτ hQ_supp hPQ hτ.commute_projTowerSupp x
    let ιkm := (k : Fin r) × Fin j
    have : Nonempty ιkm := ⟨⟨⟨0, hr⟩, ⟨0, hj⟩⟩⟩
    let vVec : ιkm → H := fun km ↦ ((star R) ^ km.2.1) (b₀ km.1 : H)
    have hv_range_P : ∀ (k : Fin r) (m : Fin j),
        vVec ⟨k, m⟩ ∈ _root_.LinearMap.range (P m) := fun k m ↦ by
      have hm_conj : (star R) ^ m.1 * Q₀ * R ^ m.1 = P m := by
        simpa [Q₀, Nat.mod_eq_of_lt m.2] using hτ.star_pow_mul_apply_mul_pow hj ⟨0, hj⟩ m.1
      have hPm_mul : P m * (star R) ^ m.1 = (star R) ^ m.1 * Q₀ := by
        calc P m * (star R) ^ m.1 = ((star R) ^ m.1 * Q₀ * R ^ m.1) * (star R) ^ m.1 := by
              rw [hm_conj]
          _ = (star R) ^ m.1 * Q₀ * (R ^ m.1 * (star R) ^ m.1) := by simp only [mul_assoc]
          _ = (star R) ^ m.1 * Q₀ := by
              rw [pow_mul_star_pow' hτ.isProjTower.mem_unitary m.1, mul_one]
      have hQ₀b : Q₀ (b₀ k : H) = (b₀ k : H) := by
        rcases (b₀ k).2 with ⟨z, hz⟩
        rw [← hz]; change (Q₀ * Q₀) z = Q₀ z
        exact congr_arg (fun T : H →ₗ[ℂ] H ↦ T z) hQ₀.isIdempotentElem.eq
      refine ⟨vVec ⟨k, m⟩, ?_⟩
      change (P m * (star R) ^ m.1) (b₀ k : H) = vVec ⟨k, m⟩
      rw [hPm_mul]; change ((star R) ^ m.1) (Q₀ (b₀ k : H)) = _; rw [hQ₀b]
    have hv_range_supp : ∀ km : ιkm, vVec km ∈ _root_.LinearMap.range (projTowerSupp P) :=
      fun km ↦ by
      rcases hv_range_P km.1 km.2 with ⟨z, hz⟩
      refine ⟨vVec km, ?_⟩
      have hQP_m := supp_mul_proj_eq' hτ.isProjTower.isStarProjection
        (fun _ _ h ↦ hτ.isProjTower.pairwise_mul h) km.2
      change projTowerSupp P (vVec km) = vVec km
      rw [← hz]; change (projTowerSupp P * P km.2) z = P km.2 z; rw [hQP_m]
    let w : ιkm → _root_.LinearMap.range (projTowerSupp P) := fun km ↦ ⟨vVec km, hv_range_supp km⟩
    have hw_orth : Orthonormal ℂ w := by
      rw [orthonormal_iff_ite]; intro a b
      change ⟪vVec a, vVec b⟫_ℂ = if a = b then 1 else 0
      by_cases hm : a.2 = b.2
      · have hU_unit : (star R) ^ a.2.1 ∈ unitary (H →ₗ[ℂ] H) :=
          pow_mem (Unitary.star_mem hτ.isProjTower.mem_unitary) _
        have hinner : ⟪vVec a, vVec b⟫_ℂ = ⟪(b₀ a.1 : H), (b₀ b.1 : H)⟫_ℂ := by
          dsimp [vVec]; rw [hm, ← _root_.LinearMap.adjoint_inner_left]
          change ⟪(star ((star R) ^ b.2.1) * (star R) ^ b.2.1) (b₀ a.1 : H), (b₀ b.1 : H)⟫_ℂ = _
          rw [Unitary.star_mul_self_of_mem (hm ▸ hU_unit)]; rfl
        rw [hinner, ← Submodule.coe_inner, (orthonormal_iff_ite.mp b₀.orthonormal) a.1 b.1]
        have hab : (a = b) ↔ (a.1 = b.1) := by
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; dsimp at hm ⊢; subst hm
          exact ⟨fun h ↦ by cases h; rfl, fun h ↦ by subst h; rfl⟩
        simp [hab]
      · have hne : a ≠ b := fun h ↦ hm (congr_arg Sigma.snd h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        rcases hv_range_P a.1 a.2 with ⟨za, hza⟩
        rcases hv_range_P b.1 b.2 with ⟨zb, hzb⟩
        rw [← hza, ← hzb, ← _root_.LinearMap.adjoint_inner_right]
        change ⟪za, (star (P a.2) * P b.2) zb⟫_ℂ = 0
        rw [(hτ.isProjTower.isStarProjection a.2).isSelfAdjoint.star_eq,
          hτ.isProjTower.pairwise_mul hm, _root_.LinearMap.zero_apply, inner_zero_right]
    have hcard : Fintype.card ιkm =
        Module.finrank ℂ (_root_.LinearMap.range (projTowerSupp P)) := by
      rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Fintype.card_fin, hdim_supp]
    let bDom := (basisOfOrthonormalOfCardEqFinrank hw_orth hcard).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hw_orth)
    have hbDom_apply : ∀ km : ιkm, bDom km = w km := fun km ↦ by
      dsimp [bDom]; rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    let eTarg := Pi.orthonormalBasis (fun _ : Fin r ↦ EuclideanSpace.basisFun (Fin j) ℂ)
    let Φ := bDom.repr.trans eTarg.repr.symm
    have hΦ_apply : ∀ (k : Fin r) (m : Fin j),
        Φ (w ⟨k, m⟩) = PiLp.single 2 k (EuclideanSpace.basisFun (Fin j) ℂ m) := fun k m ↦ by
      change eTarg.repr.symm (bDom.repr (w ⟨k, m⟩)) = _
      rw [← hbDom_apply ⟨k, m⟩, bDom.repr_self, eTarg.repr_symm_single ⟨k, m⟩,
        Pi.orthonormalBasis_apply]
    let modelDirect : SimpleGraph.LamplighterGroup →*
        unitary (PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j)) →ₗ[ℂ]
          PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j))) :=
      { toFun := fun g ↦
          ⟨blockDiagOp (fun k ↦ (lampModelRep x (μ k) g : _root_.Matrix (Fin j) (Fin j) ℂ)), by
            rw [Unitary.mem_iff, blockDiagOp_star, ← blockDiagOp_mul, ← blockDiagOp_mul]
            exact ⟨by
              have h1 : (fun k ↦ star (lampModelRep x (μ k) g : _root_.Matrix (Fin j) (Fin j) ℂ) *
                    (lampModelRep x (μ k) g : _root_.Matrix (Fin j) (Fin j) ℂ)) = fun _ ↦ 1 :=
                funext fun k ↦ Unitary.star_mul_self_of_mem (lampModelRep x (μ k) g).2
              rw [h1, blockDiagOp_one],
              by
              have h1 : (fun k ↦ (lampModelRep x (μ k) g : _root_.Matrix (Fin j) (Fin j) ℂ) *
                    star (lampModelRep x (μ k) g : _root_.Matrix (Fin j) (Fin j) ℂ)) = fun _ ↦ 1 :=
                funext fun k ↦ Unitary.mul_star_self_of_mem (lampModelRep x (μ k) g).2
              rw [h1, blockDiagOp_one]⟩⟩
        map_one' := Subtype.ext (by simpa using blockDiagOp_one)
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (by simp [map_mul, blockDiagOp_mul]) }
    let conjΦ : (_root_.LinearMap.range (projTowerSupp P) →ₗ[ℂ]
          _root_.LinearMap.range (projTowerSupp P)) →*
        (PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j)) →ₗ[ℂ]
          PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j))) :=
      { toFun := fun T ↦ Φ.toLinearMap ∘ₗ T ∘ₗ Φ.symm.toLinearMap
        map_one' := by ext f; simp
        map_mul' := fun T₁ T₂ ↦ by ext f; simp }
    have hconjΦ_star : ∀ T, star (conjΦ T) = conjΦ (star T) := fun T ↦ by
      rw [_root_.LinearMap.star_eq_adjoint, _root_.LinearMap.star_eq_adjoint]
      symm; rw [_root_.LinearMap.eq_adjoint_iff]
      intro f g
      change ⟪Φ ((_root_.LinearMap.adjoint T) (Φ.symm f)), g⟫_ℂ =
        ⟪f, Φ (T (Φ.symm g))⟫_ℂ
      conv_lhs => rhs; rw [← Φ.apply_symm_apply g]
      rw [Φ.inner_map_map, _root_.LinearMap.adjoint_inner_left, ← Φ.inner_map_map,
        Φ.apply_symm_apply]
    let towerConj : SimpleGraph.LamplighterGroup →*
        unitary (PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j)) →ₗ[ℂ]
          PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j))) :=
      { toFun := fun g ↦
          ⟨conjΦ (suppRep g : _), by
            have hg := (suppRep g).2
            rw [Unitary.mem_iff, hconjΦ_star, ← map_mul, ← map_mul,
              Unitary.star_mul_self_of_mem hg, Unitary.mul_star_self_of_mem hg, map_one]
            exact ⟨rfl, rfl⟩⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (by simp [map_mul]) }
    let suppEnd : SimpleGraph.LamplighterGroup →
        (_root_.LinearMap.range (projTowerSupp P) →ₗ[ℂ] _root_.LinearMap.range (projTowerSupp P)) :=
      fun g ↦ (suppRep g : _)
    have hhom_eq : towerConj = modelDirect := by
      apply lampHom_ext <;> apply Subtype.ext <;> apply eTarg.toBasis.ext <;> intro ⟨k, m⟩
      · have he_eq : eTarg ⟨k, m⟩ = Φ (w ⟨k, m⟩) := by rw [hΦ_apply, Pi.orthonormalBasis_apply]
        change Φ (suppEnd lampGenA (Φ.symm (eTarg ⟨k, m⟩))) =
          blockDiagOp (fun k' ↦ (lampModelRep x (μ k') lampGenA : _)) (eTarg ⟨k, m⟩)
        rw [he_eq, Φ.symm_apply_apply]
        have hA_w : ((suppEnd lampGenA (w ⟨k, m⟩) : _root_.LinearMap.range (projTowerSupp P)) : H) =
            (if x m then (-1 : ℂ) else 1) • (w ⟨k, m⟩ : H) := by
          have hsub :
              ((suppEnd lampGenA (w ⟨k, m⟩) : _root_.LinearMap.range (projTowerSupp P)) : H) =
              (closedProjTowerRep hτ x lampGenA : H →ₗ[ℂ] H) (vVec ⟨k, m⟩) := by
            dsimp only [suppEnd, suppRep]
            rw [subspaceCompress_closedProjTowerRep hτ hQ_supp hPQ hτ.commute_projTowerSupp x
              lampGenA]
            exact subspaceCompress_coe_of_mem_invariant hQ_supp
              (commute_closedProjTowerRep_projTowerSupp hτ x lampGenA) (w ⟨k, m⟩)
          rw [hsub, coe_closedProjTowerRep_lampGenA, projTowerOpA_apply]
          rcases hv_range_P k m with ⟨z, hz⟩
          have hP_v : ∀ i : Fin j,
              P i (vVec ⟨k, m⟩) = if i = m then vVec ⟨k, m⟩ else 0 := fun i ↦ by
            rw [← hz]; change (P i * P m) z = _
            by_cases him : i = m
            · subst him; rw [ite_eq_left rfl,
                (hτ.isProjTower.isStarProjection i).isIdempotentElem.eq]
            · rw [ite_eq_right him, hτ.isProjTower.pairwise_mul him, _root_.LinearMap.zero_apply]
          have hsupp_v : projTowerSupp P (vVec ⟨k, m⟩) = vVec ⟨k, m⟩ := by
            rw [projTowerSupp_apply]; simp_rw [hP_v]; simp
          rw [hsupp_v, sub_self, add_zero]; simp_rw [hP_v]; simp [smul_ite]; rfl
        rw [show suppEnd lampGenA (w ⟨k, m⟩) = (if x m then (-1 : ℂ) else 1) • w ⟨k, m⟩ from
          Subtype.ext hA_w, map_smul, hΦ_apply]
        ext k' i
        rw [PiLp.smul_apply, PiLp.single_apply]
        by_cases hk : k = k'
        · subst hk
          rw [blockDiagOp_single_self, toEuclideanLin_basisFun_apply, coe_lampModelRep_lampGenA]
          simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
            PiLp.single_apply]
          by_cases him : i = m
          · subst him; simp [lampSignDiag_apply_self]
          · simp [him]
        · rw [blockDiagOp_single_ne _ (Ne.symm hk)]; simp [Ne.symm hk]
      · have he_eq : eTarg ⟨k, m⟩ = Φ (w ⟨k, m⟩) := by rw [hΦ_apply, Pi.orthonormalBasis_apply]
        change Φ (suppEnd lampGenT (Φ.symm (eTarg ⟨k, m⟩))) =
          blockDiagOp (fun k' ↦ (lampModelRep x (μ k') lampGenT : _)) (eTarg ⟨k, m⟩)
        rw [he_eq, Φ.symm_apply_apply]
        have hT_v : ((suppEnd lampGenT (w ⟨k, m⟩) : _root_.LinearMap.range (projTowerSupp P)) : H) =
            star R (vVec ⟨k, m⟩) := by
          have hsub :
              ((suppEnd lampGenT (w ⟨k, m⟩) : _root_.LinearMap.range (projTowerSupp P)) : H) =
              (closedProjTowerRep hτ x lampGenT : H →ₗ[ℂ] H) (vVec ⟨k, m⟩) := by
            dsimp only [suppEnd, suppRep]
            rw [subspaceCompress_closedProjTowerRep hτ hQ_supp hPQ hτ.commute_projTowerSupp x
              lampGenT]
            exact subspaceCompress_coe_of_mem_invariant hQ_supp
              (commute_closedProjTowerRep_projTowerSupp hτ x lampGenT) (w ⟨k, m⟩)
          rwa [coe_closedProjTowerRep_lampGenT, projTowerOpT_def] at hsub
        by_cases hm : m.1 + 1 < j
        · have hT_w : suppEnd lampGenT (w ⟨k, m⟩) = w ⟨k, ⟨m.1 + 1, hm⟩⟩ := by
            apply Subtype.ext; rw [hT_v]; dsimp [vVec]
            rw [← mul_apply_eq_comp, ← pow_succ']
          rw [hT_w, hΦ_apply, hΦ_apply]; ext k' i
          rw [PiLp.single_apply]
          by_cases hk : k = k'
          · subst hk
            rw [blockDiagOp_single_self, toEuclideanLin_basisFun_apply, coe_lampModelRep_lampGenT,
              cyclicShiftMatrix_apply]
            have hm_ne : ¬ (i.1 = 0 ∧ m.1 + 1 = j) := fun h ↦ by omega
            have hi_iff : (i.1 ≠ 0 ∧ m.1 + 1 = i.1) ↔ (i = ⟨m.1 + 1, hm⟩) := by
              rw [Fin.ext_iff]; dsimp only; omega
            simp only [hm_ne, ↓reduceIte, hi_iff, EuclideanSpace.basisFun_apply, PiLp.single_apply]
          · rw [blockDiagOp_single_ne _ (Ne.symm hk)]; simp [Ne.symm hk]
        · have hm_last : m.1 + 1 = j := by omega
          have hT_w : suppEnd lampGenT (w ⟨k, m⟩) = (μ k : ℂ) • w ⟨k, ⟨0, hj⟩⟩ := by
            apply Subtype.ext; rw [hT_v]
            change star R (((star R) ^ m.1) (b₀ k : H)) = (μ k : ℂ) • (b₀ k : H)
            rw [← mul_apply_eq_comp, ← pow_succ', hm_last]
            have hb_eig := congr_arg Subtype.val (hb₀ k)
            have hU_coe : ((U₀ (b₀ k) : E₀) : H) = ((star R) ^ j) (b₀ k : H) :=
              subspaceCompress_coe_of_mem_invariant hQ₀ hTj_comm (b₀ k)
            rw [← hU_coe, hb_eig]; rfl
          rw [hT_w, map_smul, hΦ_apply, hΦ_apply]; ext k' i
          rw [PiLp.smul_apply, PiLp.single_apply]
          by_cases hk : k = k'
          · subst hk
            rw [blockDiagOp_single_self, toEuclideanLin_basisFun_apply, coe_lampModelRep_lampGenT,
              cyclicShiftMatrix_apply]
            have hlast_ne : ¬ (i.1 ≠ 0 ∧ m.1 + 1 = i.1) := fun h ↦ by omega
            have hi0 : (i.1 = 0 ∧ m.1 + 1 = j) ↔ (i = ⟨0, hj⟩) := by
              rw [Fin.ext_iff]; simp [hm_last]
            simp only [hlast_ne, ↓reduceIte, hi0, PiLp.smul_apply, smul_eq_mul,
              EuclideanSpace.basisFun_apply, PiLp.single_apply]
            split_ifs <;> simp
          · rw [blockDiagOp_single_ne _ (Ne.symm hk)]; simp [Ne.symm hk]
    refine ⟨μ, Φ, fun g v k ↦ ?_⟩
    have hg := congr_arg (fun T : PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j)) →ₗ[ℂ]
        PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℂ (Fin j)) ↦ (T (Φ v)) k)
      (congr_arg Subtype.val (DFunLike.congr_fun hhom_eq g))
    change (conjΦ (suppEnd g) (Φ v)) k =
      (blockDiagOp (fun k' ↦ (lampModelRep x (μ k') g : _)) (Φ v)) k at hg
    dsimp only [conjΦ, _root_.MonoidHom.coe_mk, OneHom.coe_mk] at hg
    change Φ (suppEnd g (Φ.symm (Φ v))) k = _ at hg
    rw [Φ.symm_apply_apply] at hg
    have hv_eq : suppEnd g v = ⟨(closedProjTowerRep hτ x g : H →ₗ[ℂ] H) v,
        closedProjTowerRep_mem_range_projTowerSupp hτ x g v.2⟩ := by
      apply Subtype.ext; dsimp only [suppEnd, suppRep]
      rw [subspaceCompress_closedProjTowerRep hτ hQ_supp hPQ hτ.commute_projTowerSupp x g]
      exact subspaceCompress_coe_of_mem_invariant hQ_supp
        (commute_closedProjTowerRep_projTowerSupp hτ x g) v
    rw [← hv_eq]; exact hg

end ModelDecomposition

section ModelWitness

private lemma toEuclideanLin_mul_eq' {d : ℕ} (A B : _root_.Matrix (Fin d) (Fin d) ℂ) :
    _root_.Matrix.toEuclideanLin (A * B) =
      _root_.Matrix.toEuclideanLin A * _root_.Matrix.toEuclideanLin B := by
  rw [Module.End.mul_eq_comp]
  exact _root_.Matrix.toLpLin_mul_same 2 A B

private lemma star_toEuclideanLin_eq' {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ) :
    star (_root_.Matrix.toEuclideanLin A) = _root_.Matrix.toEuclideanLin (star A) := by
  rw [_root_.LinearMap.star_eq_adjoint,
    ← _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← _root_.Matrix.star_eq_conjTranspose]

/-- Unconditional, non-degenerate finite-dimensional witness on `EuclideanSpace ℂ (Fin 3)` with
height $j = 2$, $P_0 = \mathrm{diag}(1, 0, 0)$, $P_1 = \mathrm{diag}(0, 1, 0)$, coordinate-swap
unitary $R$ ($e_0 \leftrightarrow e_1$, fixing $e_2$), and $x = [\mathrm{false}, \mathrm{true}]$,
instantiating `closedProjTowerRep_apply_of_mem_range_one_sub` and
`exists_linearIsometryEquiv_closedProjTowerRep_eq_lampModelRep`. -/
theorem witness_closedProjTower_and_modelRep :
    ∃ (P : Fin 2 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)))
      (R : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
      (hτ : IsClosedProjTower P R)
      (v : EuclideanSpace ℂ (Fin 3)),
      R * (1 - projTowerSupp P) = 1 - projTowerSupp P ∧
      P 0 ≠ 0 ∧
      P 1 ≠ 0 ∧
      1 - projTowerSupp P ≠ 0 ∧
      v ≠ 0 ∧
      v ∈ _root_.LinearMap.range (1 - projTowerSupp P) ∧
      (∀ g : SimpleGraph.LamplighterGroup,
        (closedProjTowerRep hτ ![false, true] g :
          EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) v = v) ∧
      (∃ (μ : Fin (Module.finrank ℂ (_root_.LinearMap.range (P ⟨0, Nat.zero_lt_two⟩))) → Circle)
        (Φ : _root_.LinearMap.range (projTowerSupp P) ≃ₗᵢ[ℂ]
          PiLp 2 (fun _ :
              Fin (Module.finrank ℂ (_root_.LinearMap.range (P ⟨0, Nat.zero_lt_two⟩))) ↦
            EuclideanSpace ℂ (Fin 2))),
        ∀ (g : SimpleGraph.LamplighterGroup) (w : _root_.LinearMap.range (projTowerSupp P))
          (k : Fin (Module.finrank ℂ (_root_.LinearMap.range (P ⟨0, Nat.zero_lt_two⟩)))),
          Φ ⟨(closedProjTowerRep hτ ![false, true] g :
                EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) w,
              closedProjTowerRep_mem_range_projTowerSupp hτ ![false, true] g w.2⟩ k =
            _root_.Matrix.toEuclideanLin
              (lampModelRep ![false, true] (μ k) g : _root_.Matrix (Fin 2) (Fin 2) ℂ)
              (Φ w k)) := by
  let P₀M : _root_.Matrix (Fin 3) (Fin 3) ℂ := _root_.Matrix.diagonal ![1, 0, 0]
  let P₁M : _root_.Matrix (Fin 3) (Fin 3) ℂ := _root_.Matrix.diagonal ![0, 1, 0]
  let PM : Fin 2 → _root_.Matrix (Fin 3) (Fin 3) ℂ := fun i ↦ if i = 0 then P₀M else P₁M
  let RM : _root_.Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  let P : Fin 2 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
    fun i ↦ _root_.Matrix.toEuclideanLin (PM i)
  let R : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
    _root_.Matrix.toEuclideanLin RM
  have hstar_PM : ∀ i : Fin 2, star (PM i) = PM i := fun i ↦ by
    rw [_root_.Matrix.star_eq_conjTranspose]
    ext k l; fin_cases i <;> fin_cases k <;> fin_cases l <;> simp [PM, P₀M, P₁M]
  have hmul_PM : ∀ i : Fin 2, PM i * PM i = PM i := fun i ↦ by
    ext k l
    simp only [_root_.Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;> fin_cases l <;> simp [PM, P₀M, P₁M]
  have hP : ∀ i : Fin 2, IsStarProjection (P i) := fun i ↦ by
    rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint, star_toEuclideanLin_eq']
    refine ⟨?_, congr_arg _root_.Matrix.toEuclideanLin (hstar_PM i)⟩
    change _root_.Matrix.toEuclideanLin (PM i) * _root_.Matrix.toEuclideanLin (PM i) =
      _root_.Matrix.toEuclideanLin (PM i)
    rw [← toEuclideanLin_mul_eq', hmul_PM i]
  have horth : Pairwise fun i₁ i₂ : Fin 2 ↦ P i₁ * P i₂ = 0 := fun i₁ i₂ hne ↦ by
    change _root_.Matrix.toEuclideanLin (PM i₁) * _root_.Matrix.toEuclideanLin (PM i₂) = 0
    rw [← toEuclideanLin_mul_eq']
    have hm : PM i₁ * PM i₂ = 0 := by
      ext k l
      simp only [_root_.Matrix.mul_apply, Fin.sum_univ_three, _root_.Matrix.zero_apply]
      fin_cases i₁ <;> fin_cases i₂
      · exact absurd rfl hne
      · fin_cases k <;> fin_cases l <;> simp [PM, P₀M, P₁M]
      · fin_cases k <;> fin_cases l <;> simp [PM, P₀M, P₁M]
      · exact absurd rfl hne
    rw [hm, map_zero]
  have hstar_RM : star RM = RM := by
    rw [_root_.Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [RM]
  have hRM_sq : RM * RM = 1 := by
    ext i j
    simp only [_root_.Matrix.mul_apply, Fin.sum_univ_three, _root_.Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [RM]
  have hR_unit : R ∈ unitary (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := by
    rw [Unitary.mem_iff, star_toEuclideanLin_eq', hstar_RM]
    change _root_.Matrix.toEuclideanLin RM * _root_.Matrix.toEuclideanLin RM = 1 ∧
      _root_.Matrix.toEuclideanLin RM * _root_.Matrix.toEuclideanLin RM = 1
    rw [← toEuclideanLin_mul_eq', hRM_sq, _root_.Matrix.toLpLin_one 2]
    exact ⟨rfl, rfl⟩
  have hconj01 : star R * P 0 * R = P 1 := by
    dsimp [R, P]
    rw [star_toEuclideanLin_eq', hstar_RM, ← toEuclideanLin_mul_eq', ← toEuclideanLin_mul_eq']
    congr 1; ext i j
    simp only [_root_.Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [RM, PM, P₀M, P₁M]
  have hconj10 : star R * P 1 * R = P 0 := by
    dsimp [R, P]
    rw [star_toEuclideanLin_eq', hstar_RM, ← toEuclideanLin_mul_eq', ← toEuclideanLin_mul_eq']
    congr 1; ext i j
    simp only [_root_.Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [RM, PM, P₀M, P₁M]
  have hτ : IsClosedProjTower P R := by
    refine isClosedProjTower_iff.mpr
      ⟨isProjTower_iff.mpr ⟨hP, horth, hR_unit, fun i hi ↦ ?_⟩, fun _ ↦ hconj10⟩
    have hi0 : i = 0 := by omega
    subst hi0; exact hconj01
  let complM : _root_.Matrix (Fin 3) (Fin 3) ℂ := _root_.Matrix.diagonal ![0, 0, 1]
  have hcompl_eq : 1 - projTowerSupp P = _root_.Matrix.toEuclideanLin complM := by
    rw [projTowerSupp_def, Fin.sum_univ_two]
    change 1 - (_root_.Matrix.toEuclideanLin (PM 0) + _root_.Matrix.toEuclideanLin (PM 1)) =
      _root_.Matrix.toEuclideanLin complM
    rw [Module.End.one_eq_id, ← _root_.Matrix.toLpLin_one 2, ← map_add, ← map_sub]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [PM, P₀M, P₁M, complM]
  have hR_compl : R * (1 - projTowerSupp P) = 1 - projTowerSupp P := by
    rw [hcompl_eq]
    change _root_.Matrix.toEuclideanLin RM * _root_.Matrix.toEuclideanLin complM =
      _root_.Matrix.toEuclideanLin complM
    rw [← toEuclideanLin_mul_eq']
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [RM, complM, _root_.Matrix.mul_apply, Fin.sum_univ_three]
  have hP0_ne : P 0 ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp
      (_root_.LinearMap.congr_fun h (EuclideanSpace.single 0 (1 : ℂ)))) 0
    simp [P, PM, P₀M, _root_.Matrix.toLpLin_apply] at h0
  have hP1_ne : P 1 ≠ 0 := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp
      (_root_.LinearMap.congr_fun h (EuclideanSpace.single 1 (1 : ℂ)))) 1
    simp [P, PM, P₁M, _root_.Matrix.toLpLin_apply] at h1
  let v : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 (1 : ℂ)
  have hv_fix : (1 - projTowerSupp P) v = v := by
    rw [hcompl_eq]; ext i; fin_cases i <;>
      simp [complM, v, _root_.Matrix.toLpLin_apply]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h2 := congr_fun (congr_arg WithLp.ofLp h) 2
    simp [v] at h2
  have hcompl_ne : 1 - projTowerSupp P ≠ 0 := fun h ↦ hv_ne (by simpa [h] using hv_fix.symm)
  have hv_mem : v ∈ _root_.LinearMap.range (1 - projTowerSupp P) := ⟨v, hv_fix⟩
  exact ⟨P, R, hτ, v, hR_compl, hP0_ne, hP1_ne, hcompl_ne, hv_ne, hv_mem,
    fun g ↦ closedProjTowerRep_apply_of_mem_range_one_sub hτ ![false, true] hR_compl g hv_mem,
    exists_linearIsometryEquiv_closedProjTowerRep_eq_lampModelRep hτ ![false, true]
      Nat.zero_lt_two⟩

end ModelWitness

end Papers.arxiv_2607_20135
