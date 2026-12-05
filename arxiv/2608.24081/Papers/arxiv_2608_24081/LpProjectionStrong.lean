module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2608_24081.LpProductFubini

import Papers.arxiv_2608_24081.LpTaylorAnd2D

/-!
# Higher-Dimensional Failure of the Strong $L_p$ Projection Inequality

This module formalizes the higher-dimensional lifting and main negative theorem
(`thm:ratio-Lp-zonoid`) from Section 2.1 of *Volume and Projection Inequalities II: Determinants and
$L_p$-Sums* (`arXiv:2608.24081`):

1. **Product Fubini formula** (re-exported from `Papers.arxiv_2608_24081.LpProductFubini`):
   `volume_real_lpMinkowskiSum_lpUnitBall` and `volume_real_lpMinkowskiSum_smul_lpUnitBall`.
2. **Coordinate-segment extension**: for $n \ge 2$ ($n = 2 + m$), appending
   $[-e_2, e_2] \oplus_p \dots \oplus_p [-e_{n-1}, e_{n-1}]$ to a planar $L_p$-zonotope $A$ yields
   $A_{\mathrm{embed}} \oplus_p (B_q^m)_{\mathrm{embed}}$ and scales the volume-to-projection ratio
   along $e_1^\perp$ by the common positive constant $c(2, m, q) / c(1, m, q)$.
3. **Failure in every dimension $n \ge 2$ (`exists_strong_lp_projection_counterexample`)**: for
   every $1 < p < 2$ and every $n \ge 2$, there exist $L_p$-zonotopes $A, B \subset \mathbb{R}^n$
   and a unit direction $u \in S^{n - 1}$ violating the strong $L_p$ projection inequality.

## Main declarations

- `Papers.arxiv_2608_24081.StrongLpProjectionQuestion`
- `Papers.arxiv_2608_24081.exists_strong_lp_projection_counterexample`
- `Papers.arxiv_2608_24081.not_strongLpProjectionQuestion`

## Source correspondence

- Section 1.1 (, L173–182): `StrongLpProjectionQuestion`.
- Section 2.1 (L190–194, L713–723): `exists_strong_lp_projection_counterexample`,
  `not_strongLpProjectionQuestion` (`thm:ratio-Lp-zonoid`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2608_24081

private def extendLpTail (m : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) :
    ConvexBody (EuclideanSpace ℝ (Fin (2 + m))) :=
  (K.map (lpEmbedLeft 2 m).toContinuousLinearMap).lpMinkowskiSum
    (one_le_ennrealOfReal hp)
    (lpZonotope hp fun i : Fin m ↦ lpEmbedRight 2 m (EuclideanSpace.single i (1 : ℝ)))
    (zero_mem_map_convexBody _ h0K) (zero_mem_lpZonotope hp _)

private lemma zero_mem_extendLpTail (m : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) :
    (0 : EuclideanSpace ℝ (Fin (2 + m))) ∈ extendLpTail m hp K h0K := by
  rw [extendLpTail, ← SetLike.mem_coe, ConvexBody.coe_lpMinkowskiSum]
  exact Convex.zero_mem_lpMinkowskiSum
    (ConvexBody.isCompact _).isBounded (zero_mem_map_convexBody _ h0K)
    (ConvexBody.isCompact _).isBounded (zero_mem_lpZonotope hp _)

private lemma isLpZonotope_extendLpTail (m : ℕ) {p : ℝ} (hp : 1 ≤ p)
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} (hK : IsLpZonotope p K) :
    IsLpZonotope p (extendLpTail m hp K hK.zero_mem) := by
  rw [extendLpTail]
  exact (hK.map (lpEmbedLeft 2 m).toContinuousLinearMap).lpMinkowskiSum hp
    (isLpZonotope_lpZonotope hp _) (zero_mem_map_convexBody _ hK.zero_mem)
    (zero_mem_lpZonotope hp _)

private lemma eq_of_innerSupportFun_eq_dm {k : ℕ}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin k))}
    (h : ∀ u : EuclideanSpace ℝ (Fin k), K.innerSupportFun u = L.innerSupportFun u) : K = L := by
  apply ConvexBody.eq_iff_supportFun_eq.mpr
  ext φ
  set u : EuclideanSpace ℝ (Fin k) := (InnerProductSpace.toDual ℝ _).symm φ
  have hφ : φ = InnerProductSpace.toDual ℝ _ u :=
    ((InnerProductSpace.toDual ℝ _).apply_symm_apply φ).symm
  rw [hφ, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual, h u]

private lemma innerSupportFun_map_clm {k l : ℕ}
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin l))
    (K : ConvexBody (EuclideanSpace ℝ (Fin k))) (u : EuclideanSpace ℝ (Fin l)) :
    (K.map T).innerSupportFun u = K.innerSupportFun (LinearMap.adjoint T.toLinearMap u) := by
  rw [ConvexBody.innerSupportFun_def, ConvexBody.coe_map, ← Convex.supportFun_def]
  change Convex.supportFun (T.toLinearMap '' (K : Set (EuclideanSpace ℝ (Fin k)))) u = _
  rw [Convex.supportFun_image_linearMap, Convex.supportFun_eq_innerSupportFun]

private lemma lpMinkowskiSum_congr_dm {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {K₁ K₂ L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin k))}
    (hK : K₁ = K₂) (hL : L₁ = L₂)
    (h0K₁ : (0 : EuclideanSpace ℝ (Fin k)) ∈ K₁) (h0L₁ : (0 : EuclideanSpace ℝ (Fin k)) ∈ L₁)
    (h0K₂ : (0 : EuclideanSpace ℝ (Fin k)) ∈ K₂) (h0L₂ : (0 : EuclideanSpace ℝ (Fin k)) ∈ L₂) :
    K₁.lpMinkowskiSum hp L₁ h0K₁ h0L₁ = K₂.lpMinkowskiSum hp L₂ h0K₂ h0L₂ := by
  subst hK; subst hL; rfl

private lemma extendLpTail_eq_lpMinkowskiSum_lpUnitBall (m : ℕ) {p q : ℝ}
    (hp1 : 1 < p) (hpq : Real.HolderConjugate p q)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) :
    let K_emb := K.map (lpEmbedLeft 2 m).toContinuousLinearMap
    let B_emb := (ConvexBody.lpUnitBall m q hpq.symm.lt.le).map
      (lpEmbedRight 2 m).toContinuousLinearMap
    have h0K_emb : (0 : EuclideanSpace ℝ (Fin (2 + m))) ∈ K_emb :=
      zero_mem_map_convexBody _ h0K
    have h0B_emb : (0 : EuclideanSpace ℝ (Fin (2 + m))) ∈ B_emb :=
      zero_mem_map_convexBody _ (by
        rw [ConvexBody.mem_lpUnitBall]; simp [Real.zero_rpow hpq.symm.pos.ne'])
    extendLpTail m hp1.le K h0K =
      K_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B_emb h0K_emb h0B_emb := by
  intro K_emb B_emb h0K_emb h0B_emb
  have hB_eq : lpZonotope hp1.le
      (fun i : Fin m ↦ lpEmbedRight 2 m (EuclideanSpace.single i (1 : ℝ))) = B_emb :=
    eq_of_innerSupportFun_eq_dm fun u ↦ by
      have hpq_sum := hpq.inv_add_inv_eq_one
      have hp_ne : p ≠ 0 := (zero_lt_one.trans hp1).ne'
      have hq_ne : q ≠ 0 := hpq.symm.pos.ne'
      have hqm1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hpq.symm.lt.ne'
      have hexp1 : q / (q - 1) = p := by
        have h1 : p + q = p * q := by field_simp [hp_ne, hq_ne] at hpq_sum; linarith
        rw [div_eq_iff hqm1_ne]; linarith
      have hexp2 : (q - 1) / q = 1 / p := by
        have h1 : p + q = p * q := by field_simp [hp_ne, hq_ne] at hpq_sum; linarith
        rw [div_eq_div_iff hq_ne hp_ne]; linarith
      rw [innerSupportFun_lpZonotope, innerSupportFun_map_clm,
        ConvexBody.innerSupportFun_lpUnitBall m hpq.symm.lt, hexp1, hexp2]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hsing : ⟪lpEmbedRight 2 m (EuclideanSpace.single i (1 : ℝ)), u⟫ =
          (LinearMap.adjoint (lpEmbedRight 2 m).toContinuousLinearMap.toLinearMap u) i := by
        have h1 := LinearMap.adjoint_inner_right
          (lpEmbedRight 2 m).toContinuousLinearMap.toLinearMap
          (EuclideanSpace.single i (1 : ℝ)) u
        change ⟪EuclideanSpace.single i (1 : ℝ),
          LinearMap.adjoint (lpEmbedRight 2 m).toContinuousLinearMap.toLinearMap u⟫ =
          ⟪lpEmbedRight 2 m (EuclideanSpace.single i (1 : ℝ)), u⟫ at h1
        rw [← h1, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
      rw [hsing]
  exact lpMinkowskiSum_congr_dm (one_le_ennrealOfReal hp1.le) rfl hB_eq _ _ _ _

private lemma extendLpTail_lpMinkowskiSum_eq (m : ℕ) {p q : ℝ}
    (hp1 : 1 < p) (hpq : Real.HolderConjugate p q)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (h0A : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A) (h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B) :
    let AB := A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B h0A h0B
    have h0AB : (0 : EuclideanSpace ℝ (Fin 2)) ∈ AB := by
      rw [← SetLike.mem_coe, ConvexBody.coe_lpMinkowskiSum]
      exact Convex.zero_mem_lpMinkowskiSum A.isCompact.isBounded h0A B.isCompact.isBounded h0B
    let AB_emb := AB.map (lpEmbedLeft 2 m).toContinuousLinearMap
    let B2_emb := (((2 : ℝ) ^ (1 / p)) • ConvexBody.lpUnitBall m q hpq.symm.lt.le).map
      (lpEmbedRight 2 m).toContinuousLinearMap
    have h0AB_emb : (0 : EuclideanSpace ℝ (Fin (2 + m))) ∈ AB_emb :=
      zero_mem_map_convexBody _ h0AB
    have h0B2_emb : (0 : EuclideanSpace ℝ (Fin (2 + m))) ∈ B2_emb :=
      zero_mem_map_convexBody _ (zero_mem_smul_lpUnitBall hpq.symm.lt.le _)
    (extendLpTail m hp1.le A h0A).lpMinkowskiSum (one_le_ennrealOfReal hp1.le)
        (extendLpTail m hp1.le B h0B)
        (zero_mem_extendLpTail m hp1.le A h0A) (zero_mem_extendLpTail m hp1.le B h0B) =
      AB_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B2_emb h0AB_emb h0B2_emb := by
  intro AB h0AB AB_emb B2_emb h0AB_emb h0B2_emb
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have h2pos : 0 ≤ (2 : ℝ) ^ (1 / p) := by positivity
  have hA_eq := extendLpTail_eq_lpMinkowskiSum_lpUnitBall m hp1 hpq A h0A
  have hB_eq := extendLpTail_eq_lpMinkowskiSum_lpUnitBall m hp1 hpq B h0B
  rw [lpMinkowskiSum_congr_dm (one_le_ennrealOfReal hp1.le) hA_eq hB_eq _ _
    (by
      rw [← SetLike.mem_coe, ConvexBody.coe_lpMinkowskiSum]
      exact Convex.zero_mem_lpMinkowskiSum
        (ConvexBody.isCompact _).isBounded (zero_mem_map_convexBody _ h0A)
        (ConvexBody.isCompact _).isBounded (zero_mem_map_convexBody _ (by
          rw [ConvexBody.mem_lpUnitBall]; simp [Real.zero_rpow hpq.symm.pos.ne'])))
    (by
      rw [← SetLike.mem_coe, ConvexBody.coe_lpMinkowskiSum]
      exact Convex.zero_mem_lpMinkowskiSum
        (ConvexBody.isCompact _).isBounded (zero_mem_map_convexBody _ h0B)
        (ConvexBody.isCompact _).isBounded (zero_mem_map_convexBody _ (by
          rw [ConvexBody.mem_lpUnitBall]; simp [Real.zero_rpow hpq.symm.pos.ne'])))]
  refine eq_of_innerSupportFun_eq_dm fun u ↦ ?_
  have hrpow_cancel : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / p)) ^ p = x := fun x hx ↦ by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hlp : ∀ (X Y : ConvexBody (EuclideanSpace ℝ (Fin (2 + m))))
      (hX : (0 : EuclideanSpace ℝ (Fin (2 + m))) ∈ X)
      (hY : (0 : EuclideanSpace ℝ (Fin (2 + m))) ∈ Y),
      (X.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) Y hX hY).innerSupportFun u =
        (X.innerSupportFun u ^ p + Y.innerSupportFun u ^ p) ^ (1 / p) := fun X Y hX hY ↦ by
    rw [ConvexBody.innerSupportFun_lpMinkowskiSum,
      Convex.lpSupportFun_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le,
      Convex.supportFun_eq_innerSupportFun, Convex.supportFun_eq_innerSupportFun]
  rw [hlp, hlp, hlp, hlp]
  set u₁ : EuclideanSpace ℝ (Fin 2) :=
    LinearMap.adjoint (lpEmbedLeft 2 m).toContinuousLinearMap.toLinearMap u
  set u₂ : EuclideanSpace ℝ (Fin m) :=
    LinearMap.adjoint (lpEmbedRight 2 m).toContinuousLinearMap.toLinearMap u
  have hK_eval : ∀ K : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (K.map (lpEmbedLeft 2 m).toContinuousLinearMap).innerSupportFun u =
        K.innerSupportFun u₁ := fun K ↦ innerSupportFun_map_clm _ K u
  have hB1_eval :
      ((ConvexBody.lpUnitBall m q hpq.symm.lt.le).map
        (lpEmbedRight 2 m).toContinuousLinearMap).innerSupportFun u =
      (ConvexBody.lpUnitBall m q hpq.symm.lt.le).innerSupportFun u₂ :=
    innerSupportFun_map_clm _ _ u
  have hB2_eval : B2_emb.innerSupportFun u =
      (2 : ℝ) ^ (1 / p) * (ConvexBody.lpUnitBall m q hpq.symm.lt.le).innerSupportFun u₂ := by
    dsimp [B2_emb]
    rw [innerSupportFun_map_clm, ConvexBody.innerSupportFun_def, ConvexBody.coe_smul,
      ← Convex.supportFun_def,
      Convex.supportFun_smul_set_of_nonneg (ConvexBody.lpUnitBall m q hpq.symm.lt.le).nonempty
        (ConvexBody.lpUnitBall m q hpq.symm.lt.le).isCompact.isBounded h2pos,
      Convex.supportFun_eq_innerSupportFun]
  have hAB_eval : AB.innerSupportFun u₁ =
      (A.innerSupportFun u₁ ^ p + B.innerSupportFun u₁ ^ p) ^ (1 / p) := by
    dsimp [AB]
    rw [ConvexBody.innerSupportFun_lpMinkowskiSum,
      Convex.lpSupportFun_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le,
      Convex.supportFun_eq_innerSupportFun, Convex.supportFun_eq_innerSupportFun]
  have h0U : (0 : EuclideanSpace ℝ (Fin m)) ∈ ConvexBody.lpUnitBall m q hpq.symm.lt.le := by
    simp [ConvexBody.mem_lpUnitBall, Real.zero_rpow hpq.symm.pos.ne']
  have hAn : 0 ≤ A.innerSupportFun u₁ := by simpa using A.inner_le_innerSupportFun u₁ h0A
  have hBn : 0 ≤ B.innerSupportFun u₁ := by simpa using B.inner_le_innerSupportFun u₁ h0B
  have hUn : 0 ≤ (ConvexBody.lpUnitBall m q hpq.symm.lt.le).innerSupportFun u₂ := by
    simpa using (ConvexBody.lpUnitBall m q hpq.symm.lt.le).inner_le_innerSupportFun u₂ h0U
  rw [hK_eval A, hK_eval B, hK_eval AB, hB1_eval, hB2_eval, hAB_eval,
    hrpow_cancel _ (by positivity), hrpow_cancel _ (by positivity),
    hrpow_cancel _ (by positivity), Real.mul_rpow h2pos (by positivity),
    hrpow_cancel 2 zero_le_two]
  ring_nf

private lemma val_one_2m (m : ℕ) : ((1 : Fin (2 + m)).1 : ℕ) = 1 := by
  change 1 % (2 + m) = 1
  exact Nat.mod_eq_of_lt (by omega)

private def dropIdx1 (m : ℕ) (j : Fin (1 + m)) : Fin (2 + m) :=
  if j.1 = 0 then ⟨0, by omega⟩ else ⟨j.1 + 1, by omega⟩

private lemma dropIdx1_ne_one (m : ℕ) (j : Fin (1 + m)) : dropIdx1 m j ≠ (1 : Fin (2 + m)) := by
  intro h
  have hv : (dropIdx1 m j).1 = (1 : Fin (2 + m)).1 := congrArg Fin.val h
  rw [val_one_2m] at hv
  by_cases hj : j.1 = 0
  · simp [dropIdx1, hj] at hv
  · simp [dropIdx1, hj] at hv

private lemma dropIdx1_castAdd_zero (m : ℕ) (i : Fin 1) :
    dropIdx1 m (Fin.castAdd m i) = Fin.castAdd m (0 : Fin 2) := by
  fin_cases i; apply Fin.ext; simp [dropIdx1]

private lemma dropIdx1_natAdd (m : ℕ) (k : Fin m) :
    dropIdx1 m (Fin.natAdd 1 k) = Fin.natAdd 2 k := by
  apply Fin.ext; simp [dropIdx1]; omega

private def liftIdx1 (m : ℕ) (z : EuclideanSpace ℝ (Fin (1 + m))) (k : Fin (2 + m)) : ℝ :=
  if k.1 = 0 then z ⟨0, by omega⟩
  else if k.1 = 1 then 0
  else z ⟨k.1 - 1, by omega⟩

private def orthE1Equiv1m (m : ℕ) :
    (ℝ ∙ (EuclideanSpace.single (1 : Fin (2 + m)) (1 : ℝ)))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (1 + m)) where
  toFun y := WithLp.toLp 2 (fun j : Fin (1 + m) ↦
    (y : EuclideanSpace ℝ (Fin (2 + m))) (dropIdx1 m j))
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl
  invFun z := ⟨WithLp.toLp 2 (liftIdx1 m z), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, EuclideanSpace.inner_single_right,
      one_mul, starRingEnd_apply, star_trivial]
    change liftIdx1 m z (1 : Fin (2 + m)) = 0
    dsimp [liftIdx1]
    split_ifs with h0 h1
    · exfalso; have hv := val_one_2m m; change 1 % (2 + m) = 1 at hv; omega
    · rfl
    · exact absurd (val_one_2m m) h1⟩
  left_inv y := by
    ext k
    have hy1 : (y : EuclideanSpace ℝ (Fin (2 + m))) 1 = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      rwa [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
    change liftIdx1 m (WithLp.toLp 2 fun j ↦
      (y : EuclideanSpace ℝ (Fin (2 + m))) (dropIdx1 m j)) k =
      (y : EuclideanSpace ℝ (Fin (2 + m))) k
    dsimp [liftIdx1]
    split_ifs with hk0 hk1
    · have hk : dropIdx1 m ⟨0, by omega⟩ = k := Fin.ext (by simp [dropIdx1, hk0])
      exact congrArg (fun idx ↦ (y : EuclideanSpace ℝ (Fin (2 + m))) idx) hk
    · have hk : k = (1 : Fin (2 + m)) := Fin.ext (by rw [hk1, val_one_2m])
      rw [hk, hy1]
    · have hkne0 : k.1 - 1 ≠ 0 := by omega
      have hk : dropIdx1 m ⟨k.1 - 1, by omega⟩ = k := Fin.ext (by simp [dropIdx1, hkne0]; omega)
      exact congrArg (fun idx ↦ (y : EuclideanSpace ℝ (Fin (2 + m))) idx) hk
  right_inv z := by
    ext j
    change liftIdx1 m z (dropIdx1 m j) = z j
    dsimp [liftIdx1]
    split_ifs with h_if0 h_if1
    · have hj0 : j.1 = 0 := by
        by_contra hj
        simp [dropIdx1, hj] at h_if0
      exact congrArg (fun idx ↦ z idx) (Fin.ext hj0.symm)
    · exfalso
      by_cases hj : j.1 = 0
      · simp [dropIdx1, hj] at h_if1
      · simp [dropIdx1, hj] at h_if1
    · have hjne : j.1 ≠ 0 := by
        intro hj
        exact h_if0 (by simp [dropIdx1, hj])
      have hgt1 : (dropIdx1 m j).1 = j.1 + 1 := by simp [dropIdx1, hjne]
      exact congrArg (fun idx ↦ z idx) (Fin.ext (by simp [hgt1]))
  norm_map' y := by
    have hy1 : (y : EuclideanSpace ℝ (Fin (2 + m))) 1 = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      rwa [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
    change ‖WithLp.toLp 2 (fun j : Fin (1 + m) ↦
      (y : EuclideanSpace ℝ (Fin (2 + m))) (dropIdx1 m j))‖ =
      ‖(y : EuclideanSpace ℝ (Fin (2 + m)))‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    change ∑ j : Fin (1 + m), ‖(y : EuclideanSpace ℝ (Fin (2 + m))) (dropIdx1 m j)‖ ^ 2 =
      ∑ k : Fin (2 + m), ‖(y : EuclideanSpace ℝ (Fin (2 + m))) k‖ ^ 2
    rw [Fin.sum_univ_add (a := 1) (b := m), Fin.sum_univ_add (a := 2) (b := m),
      Fin.sum_univ_one, Fin.sum_univ_two]
    have h0 : dropIdx1 m (Fin.castAdd m 0) = Fin.castAdd m (0 : Fin 2) :=
      dropIdx1_castAdd_zero m 0
    have h1_eq : Fin.castAdd m (1 : Fin 2) = (1 : Fin (2 + m)) :=
      Fin.ext (by rw [Fin.val_castAdd, val_one_2m]; rfl)
    have htail : ∑ k : Fin m,
        ‖(y : EuclideanSpace ℝ (Fin (2 + m))) (dropIdx1 m (Fin.natAdd 1 k))‖ ^ 2 =
        ∑ k : Fin m, ‖(y : EuclideanSpace ℝ (Fin (2 + m))) (Fin.natAdd 2 k)‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [dropIdx1_natAdd]
    rw [h0, h1_eq, hy1, htail, norm_zero, zero_pow two_ne_zero, add_zero]

private lemma projArea_lpMinkowskiSum_smul_lpUnitBall_e₁ (m : ℕ) {p q r : ℝ}
    (hp1 : 1 < p) (hpq : Real.HolderConjugate p q) (hr : 0 < r)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) :
    let K_emb := K.map (lpEmbedLeft 2 m).toContinuousLinearMap
    let B_emb := (r • ConvexBody.lpUnitBall m q hpq.symm.lt.le).map
      (lpEmbedRight 2 m).toContinuousLinearMap
    have h0K_emb : (0 : EuclideanSpace ℝ (Fin (2 + m))) ∈ K_emb :=
      zero_mem_map_convexBody _ h0K
    have h0B_emb : (0 : EuclideanSpace ℝ (Fin (2 + m))) ∈ B_emb :=
      zero_mem_map_convexBody _ (zero_mem_smul_lpUnitBall hpq.symm.lt.le r)
    (K_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B_emb h0K_emb h0B_emb).projArea
      (EuclideanSpace.single (1 : Fin (2 + m)) (1 : ℝ)) =
      r ^ m * lpBallSliceConstant 1 m q hpq.symm.lt.le *
        K.projArea (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  intro K_emb B_emb h0K_emb h0B_emb
  have hq1 : 1 < q := hpq.symm.lt
  let u2m : EuclideanSpace ℝ (Fin (2 + m)) := EuclideanSpace.single (1 : Fin (2 + m)) (1 : ℝ)
  let u2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let P2m : EuclideanSpace ℝ (Fin (2 + m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (1 + m)) :=
    (orthE1Equiv1m m).toLinearEquiv.toLinearMap.comp
      ((ℝ ∙ u2m)ᗮ.starProjection.toLinearMap.codRestrict (ℝ ∙ u2m)ᗮ
        (Submodule.starProjection_apply_mem _))
  let P2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0),
      map_add' := fun _ _ ↦ by ext i; rfl, map_smul' := fun _ _ ↦ by ext i; rfl }
  let K₁ : ConvexBody (EuclideanSpace ℝ (Fin 1)) := K.map P2.toContinuousLinearMap
  have h0K₁ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ K₁ := zero_mem_map_convexBody _ h0K
  have hu2m_zero : ∀ j : Fin (1 + m), u2m (dropIdx1 m j) = 0 := fun j ↦ by
    change Pi.single (M := fun _ : Fin (2 + m) ↦ ℝ) (1 : Fin (2 + m)) (1 : ℝ) (dropIdx1 m j) = 0
    exact Pi.single_eq_of_ne (M := fun _ : Fin (2 + m) ↦ ℝ) (dropIdx1_ne_one m j) (1 : ℝ)
  have hproj_coord : ∀ (v : EuclideanSpace ℝ (Fin (2 + m))) (j : Fin (1 + m)),
      ((ℝ ∙ u2m)ᗮ.starProjection v) (dropIdx1 m j) = v (dropIdx1 m j) := by
    intro v j
    have hdiff : v - (ℝ ∙ u2m)ᗮ.starProjection v ∈ ℝ ∙ u2m := by
      have hmem := (ℝ ∙ u2m)ᗮ.sub_starProjection_mem_orthogonal v
      rwa [Submodule.orthogonal_orthogonal] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff
    have hk := congrArg (fun w : EuclideanSpace ℝ (Fin (2 + m)) ↦ w.ofLp (dropIdx1 m j)) hc
    change c * u2m (dropIdx1 m j) =
      v (dropIdx1 m j) - ((ℝ ∙ u2m)ᗮ.starProjection v) (dropIdx1 m j) at hk
    rw [hu2m_zero j, mul_zero] at hk
    linarith
  have hP2m_apply : ∀ (v : EuclideanSpace ℝ (Fin (2 + m))) (j : Fin (1 + m)),
      (P2m v) j = v (dropIdx1 m j) := fun v j ↦ by
    change ((ℝ ∙ u2m)ᗮ.starProjection v) (dropIdx1 m j) = v (dropIdx1 m j)
    exact hproj_coord v j
  have hP2m_left : ∀ x : EuclideanSpace ℝ (Fin 2),
      P2m ((lpEmbedLeft 2 m).toContinuousLinearMap x) =
        (lpEmbedLeft 1 m).toContinuousLinearMap (P2 x) := by
    intro x; ext j
    rw [hP2m_apply]
    change lpEmbedLeft 2 m x (dropIdx1 m j) = lpEmbedLeft 1 m (P2 x) j
    refine Fin.addCases ?_ ?_ j
    · intro i
      rw [dropIdx1_castAdd_zero m i, lpEmbedLeft_apply_castAdd, lpEmbedLeft_apply_castAdd]; rfl
    · intro k
      rw [dropIdx1_natAdd m k, lpEmbedLeft_apply_natAdd, lpEmbedLeft_apply_natAdd]
  have hP2m_right : ∀ y : EuclideanSpace ℝ (Fin m),
      P2m ((lpEmbedRight 2 m).toContinuousLinearMap y) =
        (lpEmbedRight 1 m).toContinuousLinearMap y := by
    intro y; ext j
    rw [hP2m_apply]
    change lpEmbedRight 2 m y (dropIdx1 m j) = lpEmbedRight 1 m y j
    refine Fin.addCases ?_ ?_ j
    · intro i
      rw [dropIdx1_castAdd_zero m i, lpEmbedRight_apply_castAdd, lpEmbedRight_apply_castAdd]
    · intro k
      rw [dropIdx1_natAdd m k, lpEmbedRight_apply_natAdd, lpEmbedRight_apply_natAdd]
  have hpre_isom : (orthE1Equiv1m m).symm ⁻¹'
      (Subtype.val ⁻¹' ((ℝ ∙ u2m)ᗮ.starProjection ''
        ((K_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B_emb h0K_emb h0B_emb :
          ConvexBody (EuclideanSpace ℝ (Fin (2 + m)))) :
          Set (EuclideanSpace ℝ (Fin (2 + m))))) : Set (ℝ ∙ u2m)ᗮ) =
      (((K₁.map (lpEmbedLeft 1 m).toContinuousLinearMap).lpMinkowskiSum
        (one_le_ennrealOfReal hp1.le)
        ((r • ConvexBody.lpUnitBall m q hq1.le).map
          (lpEmbedRight 1 m).toContinuousLinearMap)
        (zero_mem_map_convexBody _ h0K₁)
        (zero_mem_map_convexBody _ (zero_mem_smul_lpUnitBall hq1.le r)) :
        ConvexBody (EuclideanSpace ℝ (Fin (1 + m)))) : Set (EuclideanSpace ℝ (Fin (1 + m)))) := by
    have himg : (orthE1Equiv1m m).symm ⁻¹'
        (Subtype.val ⁻¹' ((ℝ ∙ u2m)ᗮ.starProjection ''
          ((K_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B_emb h0K_emb h0B_emb :
            ConvexBody (EuclideanSpace ℝ (Fin (2 + m)))) :
            Set (EuclideanSpace ℝ (Fin (2 + m))))) : Set (ℝ ∙ u2m)ᗮ) =
        P2m '' ((K_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B_emb h0K_emb h0B_emb :
          ConvexBody (EuclideanSpace ℝ (Fin (2 + m)))) : Set (EuclideanSpace ℝ (Fin (2 + m)))) := by
      ext z; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨x, hx, hxz⟩
        refine ⟨x, hx, ?_⟩
        have hy_eq : (⟨(ℝ ∙ u2m)ᗮ.starProjection x,
            Submodule.starProjection_apply_mem _ x⟩ : (ℝ ∙ u2m)ᗮ) = (orthE1Equiv1m m).symm z :=
          Subtype.ext hxz
        change orthE1Equiv1m m ⟨(ℝ ∙ u2m)ᗮ.starProjection x,
          Submodule.starProjection_apply_mem _ x⟩ = z
        rw [hy_eq, LinearIsometryEquiv.apply_symm_apply]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        change (ℝ ∙ u2m)ᗮ.starProjection x =
          ((orthE1Equiv1m m).symm (orthE1Equiv1m m
            ⟨(ℝ ∙ u2m)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩) :
            EuclideanSpace ℝ (Fin (2 + m)))
        rw [LinearIsometryEquiv.symm_apply_apply]
    rw [himg, ConvexBody.coe_lpMinkowskiSum, ConvexBody.coe_lpMinkowskiSum,
      Convex.image_linearMap_lpMinkowskiSum (one_le_ennrealOfReal hp1.le) P2m
        K_emb.isCompact.isBounded h0K_emb B_emb.isCompact.isBounded h0B_emb]
    congr 1
    · ext z; simp only [K_emb, K₁, ConvexBody.coe_map, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨P2.toContinuousLinearMap x, ⟨x, hx, rfl⟩, (hP2m_left x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨(lpEmbedLeft 2 m).toContinuousLinearMap x, ⟨x, hx, rfl⟩, hP2m_left x⟩
    · ext z; simp only [B_emb, ConvexBody.coe_map, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, (hP2m_right y).symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(lpEmbedRight 2 m).toContinuousLinearMap y, ⟨y, hy, rfl⟩, hP2m_right y⟩
  have hvol_2m : volume.real
      (Subtype.val ⁻¹' ((ℝ ∙ u2m)ᗮ.starProjection ''
        ((K_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B_emb h0K_emb h0B_emb :
          ConvexBody (EuclideanSpace ℝ (Fin (2 + m)))) :
          Set (EuclideanSpace ℝ (Fin (2 + m))))) : Set (ℝ ∙ u2m)ᗮ) =
      volume.real (((K₁.map (lpEmbedLeft 1 m).toContinuousLinearMap).lpMinkowskiSum
        (one_le_ennrealOfReal hp1.le)
        ((r • ConvexBody.lpUnitBall m q hq1.le).map
          (lpEmbedRight 1 m).toContinuousLinearMap)
        (zero_mem_map_convexBody _ h0K₁)
        (zero_mem_map_convexBody _ (zero_mem_smul_lpUnitBall hq1.le r)) :
        ConvexBody (EuclideanSpace ℝ (Fin (1 + m)))) : Set (EuclideanSpace ℝ (Fin (1 + m)))) := by
    rw [measureReal_def,
      ← (orthE1Equiv1m m).symm.measurePreserving.measure_preimage_equiv
        (f := (orthE1Equiv1m m).symm.toMeasurableEquiv)]
    change (volume ((orthE1Equiv1m m).symm ⁻¹'
      (Subtype.val ⁻¹' ((ℝ ∙ u2m)ᗮ.starProjection ''
        ((K_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B_emb h0K_emb h0B_emb :
          ConvexBody (EuclideanSpace ℝ (Fin (2 + m)))) :
          Set (EuclideanSpace ℝ (Fin (2 + m))))) : Set (ℝ ∙ u2m)ᗮ))).toReal = _
    rw [hpre_isom, ← measureReal_def]
  rw [ConvexBody.projArea_def, show ‖u2m‖ = 1 by simp [u2m], one_mul]
  change volume.real
      (Subtype.val ⁻¹' ((ℝ ∙ u2m)ᗮ.starProjection ''
        ((K_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B_emb h0K_emb h0B_emb :
          ConvexBody (EuclideanSpace ℝ (Fin (2 + m)))) :
          Set (EuclideanSpace ℝ (Fin (2 + m))))) : Set (ℝ ∙ u2m)ᗮ) = _
  rw [hvol_2m, volume_real_lpMinkowskiSum_smul_lpUnitBall hp1 hpq hr K₁ h0K₁]
  congr 1
  let e1 : (ℝ ∙ u2)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (y : EuclideanSpace ℝ (Fin 2)) 0),
      map_add' := fun _ _ ↦ by ext i; rfl, map_smul' := fun _ _ ↦ by ext i; rfl,
      invFun := fun z ↦ ⟨WithLp.toLp 2 ![z 0, 0], by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, EuclideanSpace.inner_single_right]
        simp⟩,
      left_inv := fun y ↦ by
        ext i
        have hy1 : (y : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
          have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
          rwa [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
        fin_cases i <;> simp [hy1],
      right_inv := fun _ ↦ by ext i; fin_cases i; simp,
      norm_map' := fun y ↦ by
        have hy1 : (y : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
          have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
          rwa [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
        change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (y : EuclideanSpace ℝ (Fin 2)) 0)‖ =
          ‖(y : EuclideanSpace ℝ (Fin 2))‖
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Fin.sum_univ_two,
          hy1, norm_zero, zero_pow two_ne_zero, add_zero] }
  have hu2_zero : u2 0 = 0 := by
    have hinner : ⟪u2, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = 0 := by
      dsimp [u2]
      rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
      rfl
    rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at hinner
    exact hinner
  have hK₁_pre : e1.symm ⁻¹'
      (Subtype.val ⁻¹' ((ℝ ∙ u2)ᗮ.starProjection '' (K : Set (EuclideanSpace ℝ (Fin 2)))) :
        Set (ℝ ∙ u2)ᗮ) = (K₁ : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext z; simp only [K₁, ConvexBody.coe_map, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hxz⟩
      refine ⟨x, hx, ?_⟩
      have hx0 : x 0 = z 0 := by
        have hdiff : x - (e1.symm z : EuclideanSpace ℝ (Fin 2)) ∈ ℝ ∙ u2 := by
          rw [← hxz]
          have hmem := (ℝ ∙ u2)ᗮ.sub_starProjection_mem_orthogonal x
          rwa [Submodule.orthogonal_orthogonal] at hmem
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hc
        change c * u2 0 = x 0 - z 0 at h0
        rw [hu2_zero, mul_zero] at h0; linarith
      ext i; fin_cases i; exact hx0
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (K := (ℝ ∙ u2)ᗮ) (e1.symm (P2.toContinuousLinearMap x)).2 fun w hw ↦ by
          have hw1 : w 1 = 0 := by
            have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw
            rwa [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
          change ⟪x - (e1.symm (P2.toContinuousLinearMap x) : EuclideanSpace ℝ (Fin 2)), w⟫ = 0
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
          change starRingEnd ℝ (w 0) * (x 0 - x 0) + starRingEnd ℝ (w 1) * (x 1 - 0) = 0
          rw [hw1]; simp
  rw [ConvexBody.projArea_def, show ‖u2‖ = 1 by simp [u2], one_mul]
  symm
  rw [measureReal_def,
    ← e1.symm.measurePreserving.measure_preimage_equiv (f := e1.symm.toMeasurableEquiv)]
  change (volume (e1.symm ⁻¹'
    (Subtype.val ⁻¹' ((ℝ ∙ u2)ᗮ.starProjection '' (K : Set (EuclideanSpace ℝ (Fin 2)))) :
      Set (ℝ ∙ u2)ᗮ))).toReal = _
  rw [hK₁_pre, ← measureReal_def]

/-- **Failure of the strong $L_p$ projection inequality in every dimension $n \ge 2$**
(`thm:ratio-Lp-zonoid`): for every $1 < p < 2$ and every $n \ge 2$, there exist $L_p$-zonotopes
$A, B \subset \mathbb{R}^n$ and a unit vector $u \in S^{n - 1}$ with strictly positive projection
areas onto $u^\perp$ such that
$\bigl(\mathrm{vol}_n(A \oplus_p B) / \mathrm{vol}_{n - 1}(P_{u^\perp}(A \oplus_p B))\bigr)^p <
\bigl(\mathrm{vol}_n(A) / \mathrm{vol}_{n - 1}(P_{u^\perp} A)\bigr)^p +
\bigl(\mathrm{vol}_n(B) / \mathrm{vol}_{n - 1}(P_{u^\perp} B)\bigr)^p$. -/
theorem exists_strong_lp_projection_counterexample {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
      (hA : IsLpZonotope p A) (hB : IsLpZonotope p B), ‖u‖ = 1 ∧
      0 < A.projArea u ∧ 0 < B.projArea u ∧
      0 < (A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B hA.zero_mem hB.zero_mem).projArea u ∧
      (volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B hA.zero_mem hB.zero_mem :
        ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) /
        (A.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B hA.zero_mem hB.zero_mem).projArea u) ^ p <
        (volume.real ((A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) / A.projArea u) ^ p +
        (volume.real ((B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) / B.projArea u) ^ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpq : Real.HolderConjugate p (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]; refine ⟨hp1, ?_⟩
    field_simp [show p - 1 ≠ 0 by linarith]; ring
  set q : ℝ := p / (p - 1)
  have hq1 : 1 < q := hpq.symm.lt
  obtain ⟨A₂, B₂, hA₂_zon, hB₂_zon, hPA₂_pos, hPB₂_pos, hPAB₂_pos, hstrict₂⟩ :=
    exists_planar_strong_lp_counterexample_at_e1 hp1 hp2
  let u₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let AB₂ := A₂.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B₂ hA₂_zon.zero_mem hB₂_zon.zero_mem
  have h0AB₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ AB₂ := by
    dsimp [AB₂]
    rw [← SetLike.mem_coe, ConvexBody.coe_lpMinkowskiSum]
    exact Convex.zero_mem_lpMinkowskiSum A₂.isCompact.isBounded hA₂_zon.zero_mem
      B₂.isCompact.isBounded hB₂_zon.zero_mem
  let A' := extendLpTail m hp1.le A₂ hA₂_zon.zero_mem
  let B' := extendLpTail m hp1.le B₂ hB₂_zon.zero_mem
  let u' : EuclideanSpace ℝ (Fin (2 + m)) := EuclideanSpace.single (1 : Fin (2 + m)) (1 : ℝ)
  have hc2_pos : 0 < lpBallSliceConstant 2 m q hq1.le := lpBallSliceConstant_pos 2 m q hq1.le
  have hc1_pos : 0 < lpBallSliceConstant 1 m q hq1.le := lpBallSliceConstant_pos 1 m q hq1.le
  have hVA' : volume.real ((A' : ConvexBody (EuclideanSpace ℝ (Fin (2 + m)))) :
      Set (EuclideanSpace ℝ (Fin (2 + m)))) =
      lpBallSliceConstant 2 m q hq1.le *
        volume.real ((A₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp [A']
    have hA'_eq := extendLpTail_eq_lpMinkowskiSum_lpUnitBall m hp1 hpq A₂ hA₂_zon.zero_mem
    rw [hA'_eq, volume_real_lpMinkowskiSum_lpUnitBall hp1 hpq A₂ hA₂_zon.zero_mem]
  have hVB' : volume.real ((B' : ConvexBody (EuclideanSpace ℝ (Fin (2 + m)))) :
      Set (EuclideanSpace ℝ (Fin (2 + m)))) =
      lpBallSliceConstant 2 m q hq1.le *
        volume.real ((B₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp [B']
    have hB'_eq := extendLpTail_eq_lpMinkowskiSum_lpUnitBall m hp1 hpq B₂ hB₂_zon.zero_mem
    rw [hB'_eq, volume_real_lpMinkowskiSum_lpUnitBall hp1 hpq B₂ hB₂_zon.zero_mem]
  have hVAB' : volume.real ((A'.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B'
      (zero_mem_extendLpTail m hp1.le A₂ hA₂_zon.zero_mem)
      (zero_mem_extendLpTail m hp1.le B₂ hB₂_zon.zero_mem) :
        ConvexBody (EuclideanSpace ℝ (Fin (2 + m)))) :
        Set (EuclideanSpace ℝ (Fin (2 + m)))) =
      ((2 : ℝ) ^ (1 / p)) ^ m * lpBallSliceConstant 2 m q hq1.le *
        volume.real ((AB₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp [A', B']
    have hAB'_eq := extendLpTail_lpMinkowskiSum_eq m hp1 hpq A₂ B₂ hA₂_zon.zero_mem hB₂_zon.zero_mem
    rw [hAB'_eq, volume_real_lpMinkowskiSum_smul_lpUnitBall hp1 hpq
      (by positivity : 0 < (2 : ℝ) ^ (1 / p)) AB₂ h0AB₂]
  have hPA' : A'.projArea u' = lpBallSliceConstant 1 m q hq1.le * A₂.projArea u₂ := by
    dsimp [A', u', u₂]
    have hA'_eq := extendLpTail_eq_lpMinkowskiSum_lpUnitBall m hp1 hpq A₂ hA₂_zon.zero_mem
    rw [hA'_eq]
    have h1 : (1 : ℝ) • ConvexBody.lpUnitBall m q hq1.le = ConvexBody.lpUnitBall m q hq1.le :=
      one_smul ℝ _
    have hproj1 := projArea_lpMinkowskiSum_smul_lpUnitBall_e₁ m hp1 hpq zero_lt_one A₂
      hA₂_zon.zero_mem
    dsimp at hproj1
    have hcongr :
        ((A₂.map (lpEmbedLeft 2 m).toContinuousLinearMap).lpMinkowskiSum
          (one_le_ennrealOfReal hp1.le)
          (((ConvexBody.lpUnitBall m q hq1.le).map (lpEmbedRight 2 m).toContinuousLinearMap))
          (zero_mem_map_convexBody _ hA₂_zon.zero_mem)
          (zero_mem_map_convexBody _ (by
            rw [ConvexBody.mem_lpUnitBall]; simp [Real.zero_rpow hpq.symm.pos.ne']))) =
        ((A₂.map (lpEmbedLeft 2 m).toContinuousLinearMap).lpMinkowskiSum
          (one_le_ennrealOfReal hp1.le)
          (((1 : ℝ) • ConvexBody.lpUnitBall m q hq1.le).map
            (lpEmbedRight 2 m).toContinuousLinearMap)
          (zero_mem_map_convexBody _ hA₂_zon.zero_mem)
          (zero_mem_map_convexBody _ (zero_mem_smul_lpUnitBall hq1.le 1))) :=
      lpMinkowskiSum_congr_dm (one_le_ennrealOfReal hp1.le) rfl (by rw [h1]) _ _ _ _
    rw [hcongr, hproj1, one_pow, one_mul]
  have hPB' : B'.projArea u' = lpBallSliceConstant 1 m q hq1.le * B₂.projArea u₂ := by
    dsimp [B', u', u₂]
    have hB'_eq := extendLpTail_eq_lpMinkowskiSum_lpUnitBall m hp1 hpq B₂ hB₂_zon.zero_mem
    rw [hB'_eq]
    have h1 : (1 : ℝ) • ConvexBody.lpUnitBall m q hq1.le = ConvexBody.lpUnitBall m q hq1.le :=
      one_smul ℝ _
    have hproj1 := projArea_lpMinkowskiSum_smul_lpUnitBall_e₁ m hp1 hpq zero_lt_one B₂
      hB₂_zon.zero_mem
    dsimp at hproj1
    have hcongr :
        ((B₂.map (lpEmbedLeft 2 m).toContinuousLinearMap).lpMinkowskiSum
          (one_le_ennrealOfReal hp1.le)
          (((ConvexBody.lpUnitBall m q hq1.le).map (lpEmbedRight 2 m).toContinuousLinearMap))
          (zero_mem_map_convexBody _ hB₂_zon.zero_mem)
          (zero_mem_map_convexBody _ (by
            rw [ConvexBody.mem_lpUnitBall]; simp [Real.zero_rpow hpq.symm.pos.ne']))) =
        ((B₂.map (lpEmbedLeft 2 m).toContinuousLinearMap).lpMinkowskiSum
          (one_le_ennrealOfReal hp1.le)
          (((1 : ℝ) • ConvexBody.lpUnitBall m q hq1.le).map
            (lpEmbedRight 2 m).toContinuousLinearMap)
          (zero_mem_map_convexBody _ hB₂_zon.zero_mem)
          (zero_mem_map_convexBody _ (zero_mem_smul_lpUnitBall hq1.le 1))) :=
      lpMinkowskiSum_congr_dm (one_le_ennrealOfReal hp1.le) rfl (by rw [h1]) _ _ _ _
    rw [hcongr, hproj1, one_pow, one_mul]
  have hPAB' : (A'.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B'
      (zero_mem_extendLpTail m hp1.le A₂ hA₂_zon.zero_mem)
      (zero_mem_extendLpTail m hp1.le B₂ hB₂_zon.zero_mem)).projArea u' =
      ((2 : ℝ) ^ (1 / p)) ^ m * lpBallSliceConstant 1 m q hq1.le * AB₂.projArea u₂ := by
    dsimp [A', B', u', u₂]
    have hAB'_eq := extendLpTail_lpMinkowskiSum_eq m hp1 hpq A₂ B₂ hA₂_zon.zero_mem hB₂_zon.zero_mem
    rw [hAB'_eq, projArea_lpMinkowskiSum_smul_lpUnitBall_e₁ m hp1 hpq
      (by positivity : 0 < (2 : ℝ) ^ (1 / p)) AB₂ h0AB₂]
  refine ⟨A', B', u', isLpZonotope_extendLpTail m hp1.le hA₂_zon,
    isLpZonotope_extendLpTail m hp1.le hB₂_zon, by simp [u'],
    by rw [hPA']; exact mul_pos hc1_pos hPA₂_pos,
    by rw [hPB']; exact mul_pos hc1_pos hPB₂_pos,
    by rw [hPAB']; exact mul_pos (mul_pos (by positivity) hc1_pos) hPAB₂_pos, ?_⟩
  rw [hVA', hVB', hVAB', hPA', hPB', hPAB']
  let κ : ℝ := lpBallSliceConstant 2 m q hq1.le / lpBallSliceConstant 1 m q hq1.le
  have hκ_pos : 0 < κ := div_pos hc2_pos hc1_pos
  set VA₂ : ℝ := volume.real ((A₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)))
  set VB₂ : ℝ := volume.real ((B₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)))
  set VAB₂ : ℝ := volume.real ((AB₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)))
  have hratioA : (lpBallSliceConstant 2 m q hq1.le * VA₂) /
      (lpBallSliceConstant 1 m q hq1.le * A₂.projArea u₂) =
      κ * (VA₂ / A₂.projArea u₂) := by dsimp [κ]; ring
  have hratioB : (lpBallSliceConstant 2 m q hq1.le * VB₂) /
      (lpBallSliceConstant 1 m q hq1.le * B₂.projArea u₂) =
      κ * (VB₂ / B₂.projArea u₂) := by dsimp [κ]; ring
  have hratioAB : (((2 : ℝ) ^ (1 / p)) ^ m * lpBallSliceConstant 2 m q hq1.le * VAB₂) /
      (((2 : ℝ) ^ (1 / p)) ^ m * lpBallSliceConstant 1 m q hq1.le * AB₂.projArea u₂) =
      κ * (VAB₂ / AB₂.projArea u₂) := by
    have hr_ne : ((2 : ℝ) ^ (1 / p)) ^ m ≠ 0 := by positivity
    dsimp [κ]; field_simp [hr_ne, hc1_pos.ne', hPAB₂_pos.ne']
  rw [hratioA, hratioB, hratioAB,
    Real.mul_rpow hκ_pos.le (div_nonneg measureReal_nonneg (ConvexBody.projArea_nonneg _ _)),
    Real.mul_rpow hκ_pos.le (div_nonneg measureReal_nonneg (ConvexBody.projArea_nonneg _ _)),
    Real.mul_rpow hκ_pos.le (div_nonneg measureReal_nonneg (ConvexBody.projArea_nonneg _ _)),
    ← mul_add]
  exact mul_lt_mul_of_pos_left hstrict₂ (Real.rpow_pos_of_pos hκ_pos p)

/-- Formal statement of Question A (`ques:ratio-Lp-zonoid`): for `p ≥ 1` and dimension `n`,
does every pair of $L_p$-zonoids $A, B \subset \mathbb{R}^n$ and unit direction
$u \in S^{n - 1}$ satisfy
$\bigl(\mathrm{vol}_n(A \oplus_p B) / \mathrm{vol}_{n - 1}(P_{u^\perp}(A \oplus_p B))\bigr)^p \ge
\bigl(\mathrm{vol}_n(A) / \mathrm{vol}_{n - 1}(P_{u^\perp} A)\bigr)^p +
\bigl(\mathrm{vol}_n(B) / \mathrm{vol}_{n - 1}(P_{u^\perp} B)\bigr)^p$? -/
def StrongLpProjectionQuestion (p : ℝ) (n : ℕ) : Prop :=
  ∀ (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (hA : IsLpZonoid p A) (hB : IsLpZonoid p B), ‖u‖ = 1 →
    (volume.real ((A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) / A.projArea u) ^ p +
      (volume.real ((B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) / B.projArea u) ^ p ≤
      (volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
          hA.zero_mem hB.zero_mem : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) /
        (A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
          hA.zero_mem hB.zero_mem).projArea u) ^ p

/-- Definitional unfolding of `StrongLpProjectionQuestion`. -/
theorem strongLpProjectionQuestion_def (p : ℝ) (n : ℕ) :
    StrongLpProjectionQuestion p n =
      (∀ (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
        (hA : IsLpZonoid p A) (hB : IsLpZonoid p B), ‖u‖ = 1 →
        (volume.real ((A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n))) / A.projArea u) ^ p +
          (volume.real ((B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n))) / B.projArea u) ^ p ≤
          (volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
              hA.zero_mem hB.zero_mem : ConvexBody (EuclideanSpace ℝ (Fin n))) :
              Set (EuclideanSpace ℝ (Fin n))) /
            (A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
              hA.zero_mem hB.zero_mem).projArea u) ^ p) := by rfl

/-- Characterization of `StrongLpProjectionQuestion`. -/
@[simp, grind =]
theorem strongLpProjectionQuestion_iff {p : ℝ} {n : ℕ} :
    StrongLpProjectionQuestion p n ↔
      ∀ (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
        (hA : IsLpZonoid p A) (hB : IsLpZonoid p B), ‖u‖ = 1 →
        (volume.real ((A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n))) / A.projArea u) ^ p +
          (volume.real ((B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n))) / B.projArea u) ^ p ≤
          (volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
              hA.zero_mem hB.zero_mem : ConvexBody (EuclideanSpace ℝ (Fin n))) :
              Set (EuclideanSpace ℝ (Fin n))) /
            (A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
              hA.zero_mem hB.zero_mem).projArea u) ^ p := Iff.rfl

/-- Question A (`ques:ratio-Lp-zonoid`) has a negative answer for every `1 < p < 2` and every
dimension `n ≥ 2` (`thm:ratio-Lp-zonoid`). -/
theorem not_strongLpProjectionQuestion {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {n : ℕ} (hn : 2 ≤ n) : ¬ StrongLpProjectionQuestion p n := by
  intro h
  obtain ⟨A, B, u, hA, hB, hu, _, _, _, hlt⟩ :=
    exists_strong_lp_projection_counterexample hp1 hp2 hn
  exact absurd (h A B u hA.isLpZonoid hB.isLpZonoid hu) hlt.not_ge

end Papers.arxiv_2608_24081
