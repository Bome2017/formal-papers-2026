module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.NormalBundleMeasure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Intrinsic `k`-Dimensional Submanifold Parametrization and Measure on `ξ ∈ Ξ_k(ℍ^{m+1})`

This module constructs the intrinsic `k`-dimensional hyperbolic parametrization and Riemannian
submanifold measure on every totally geodesic `k`-plane `ξ ∈ Ξ_k(ℍ^{m+1})` (Remark 2.6 of Datta,
Deshmukh, and Kumar, `arXiv:2610.39502v1`), in Lean with standard axioms:

* `Papers.arxiv_2610_39502.xiKIsoParam`: global isometric homeomorphism
  `HypSpace (k - 1) ≃ₜ xiKSet ξ` for `1 ≤ k`, sending `hypOrigin (k - 1)` to `originFoot ξ`.
* `Papers.arxiv_2610_39502.xiKSubmanifoldMeasure`: intrinsic `k`-dimensional Riemannian measure
  on `ξ`, independent of frame choice (`xiKSubmanifoldMeasure_eq_map_of_isometry`) and
  `LorentzGroup m`-equivariant (`map_lorentz_xiKSubmanifoldMeasure`).
* `Papers.arxiv_2610_39502.lintegral_xiKSubmanifoldMeasure_polar`,
  `Papers.arxiv_2610_39502.integral_xiKSubmanifoldMeasure_polar`: polar decomposition centered
  at `originFoot ξ`.

## Source correspondence

* Section 2 (`\label{HyperbolicSpacePreliminariesSection}`, Remark 2.6
  `\label{SmallSubmanifoldsSame}`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

private lemma exists_lorentzOrthonormal_space {m k : ℕ} (ξ : XiK m k) :
    ∃ (p₀ : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (m + 1))))
      (u : Fin k → ℝ × EuclideanSpace ℝ (Fin (m + 1))),
      (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) = hypLift (originFoot ξ).ofWithMetric ∧
      (∀ i, u i ∈ ξ.1) ∧
      (∀ i, lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) (u i) = 0) ∧
      (∀ i j, lorentzForm (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ w ∈ ξ.1, w = (-lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) w) •
        (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + ∑ i : Fin k, lorentzForm (u i) w • u i) := by
  let p₀ : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (m + 1))) :=
    hypSpaceToHyperboloid m (originFoot ξ)
  have hp₀_eq :
      (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) = hypLift (originFoot ξ).ofWithMetric := by
    rw [coe_hypSpaceToHyperboloid_apply]
  let b := (stdOrthonormalBasis ℝ (xiKSlice ξ)).reindex (finCongr (finrank_xiKSlice ξ))
  let u : Fin k → ℝ × EuclideanSpace ℝ (Fin (m + 1)) :=
    fun i ↦ ((0 : ℝ), (b i : EuclideanSpace ℝ (Fin (m + 1))))
  have hu_mem : ∀ i, u i ∈ ξ.1 := fun i ↦ mem_xiKSlice_iff.mp (b i).2
  have hu_orth : ∀ i, lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) (u i) = 0 := by
    intro i
    rw [hp₀_eq, lorentzForm_apply, hypLift_fst, hypLift_snd, mul_zero, sub_zero]
    exact (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp
      (originFoot_ofWithMetric_mem_slice_orth ξ) _ (b i).2
  have hu_ortho : ∀ i j, lorentzForm (u i) (u j) = if i = j then 1 else 0 := by
    intro i j
    rw [lorentzForm_apply, zero_mul, sub_zero]
    change ⟪(b i : EuclideanSpace ℝ (Fin (m + 1))),
      (b j : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ = if i = j then 1 else 0
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      change ⟪b i, b i⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    · rw [ite_eq_right hij]
      change ⟪b i, b j⟫_ℝ = 0
      exact b.orthonormal.2 hij
  refine ⟨p₀, u, hp₀_eq, hu_mem, hu_orth, hu_ortho, fun w hw ↦ ?_⟩
  have hsplit : ∃ (a : ℝ) (z : EuclideanSpace ℝ (Fin (m + 1))), z ∈ xiKSlice ξ ∧
      w = a • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + ((0 : ℝ), z) := by
    have hmem_sp := xiK_eq_span_originFoot_sup_slice ξ
    rw [hmem_sp] at hw
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨z, hz, rfl⟩ := hw₂
    rw [← hp₀_eq] at hsum
    exact ⟨a, z, hz, hsum.symm⟩
  obtain ⟨a, z, hz, rfl⟩ := hsplit
  have hzp : lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) ((0 : ℝ), z) = 0 := by
    rw [hp₀_eq, lorentzForm_apply, hypLift_fst, hypLift_snd, mul_zero, sub_zero]
    exact (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp
      (originFoot_ofWithMetric_mem_slice_orth ξ) z hz
  have hlor_p : -lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (a • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + ((0 : ℝ), z)) = a := by
    simp only [map_add, map_smul, smul_eq_mul, TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one,
      hzp, add_zero]
    ring
  have hlor_u : ∀ i : Fin k, lorentzForm (u i)
      (a • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + ((0 : ℝ), z)) =
      ⟪(b i : EuclideanSpace ℝ (Fin (m + 1))), z⟫_ℝ := fun i ↦ by
    have h0 : lorentzForm (u i) (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
      rw [lorentzForm_comm]; exact hu_orth i
    simp only [map_add, map_smul, smul_eq_mul, h0, mul_zero, zero_add]
    rw [lorentzForm_apply]
    simp [u]
  have hz_exp : z = ∑ i : Fin k, ⟪(b i : EuclideanSpace ℝ (Fin (m + 1))), z⟫_ℝ •
      (b i : EuclideanSpace ℝ (Fin (m + 1))) := by
    have hb := b.sum_repr' ⟨z, hz⟩
    have hcoe := congrArg Subtype.val hb
    simpa [Submodule.coe_sum, Submodule.coe_smul] using hcoe.symm
  rw [hlor_p]
  simp_rw [hlor_u]
  congr 1
  ext1
  · simp only [Prod.fst_sum, Prod.smul_fst, u, smul_zero, Finset.sum_const_zero]
  · simp only [Prod.snd_sum, Prod.smul_snd, u]
    exact hz_exp

private lemma xiKSubspaceIso_exists {m k : ℕ} (hk : 1 ≤ k) (ξ : XiK m k) :
    ∃ φ : HypSpace (k - 1) ≃ₜ {x : HypSpace m // x ∈ xiKSet ξ},
      φ (hypOrigin (k - 1)) = ⟨originFoot ξ, originFoot_mem_xiKSet ξ⟩ ∧
      ∀ x y : HypSpace (k - 1), hypDist (φ x).1 (φ y).1 = hypDist x y := by
  obtain ⟨p₀, u, hp₀_eq, hu_mem, hu_orth, hu_ortho, hdecomp⟩ :=
    exists_lorentzOrthonormal_space ξ
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  let eFin : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq
  let L_lin : (ℝ × EuclideanSpace ℝ (Fin ((k - 1) + 1))) →ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
    { toFun := fun v ↦ v.1 • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) +
        ∑ i : Fin ((k - 1) + 1), v.2 i • u (eFin i)
      map_add' := fun a b ↦ by
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c a ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, smul_add,
          Finset.smul_sum, smul_smul, RingHom.id_apply] }
  let L : (ℝ × EuclideanSpace ℝ (Fin ((k - 1) + 1))) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
    { toLinearMap := L_lin
      cont := LinearMap.continuous_of_finiteDimensional L_lin }
  have hL_apply : ∀ v : ℝ × EuclideanSpace ℝ (Fin ((k - 1) + 1)),
      L v = v.1 • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) +
        ∑ i : Fin ((k - 1) + 1), v.2 i • u (eFin i) := fun _ ↦ rfl
  have hL_lor : ∀ a b, lorentzForm (L a) (L b) = lorentzForm a b := by
    intro a b
    have hu_orth' : ∀ i, lorentzForm (u i) (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) = 0 :=
      fun i ↦ by rw [lorentzForm_comm, hu_orth i]
    have hL_ortho' : ∀ i j : Fin ((k - 1) + 1),
        lorentzForm (u (eFin i)) (u (eFin j)) = if i = j then 1 else 0 := by
      intro i j
      rw [hu_ortho]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : eFin i ≠ eFin j := fun h ↦ hij (eFin.injective h)
        simp [hij, hne]
    have h_right : ∀ v, lorentzForm v (L b) =
        b.1 * lorentzForm v ↑p₀ + ∑ j, b.2 j * lorentzForm v (u (eFin j)) := fun v ↦ by
      rw [hL_apply]; simp only [map_add, map_smul, map_sum, smul_eq_mul]
    have h_left : ∀ w, lorentzForm (L a) w =
        a.1 * lorentzForm ↑p₀ w + ∑ i, a.2 i * lorentzForm (u (eFin i)) w := fun w ↦ by
      rw [lorentzForm_comm, hL_apply]
      simp only [map_add, map_smul, map_sum, smul_eq_mul]
      simp_rw [lorentzForm_comm w]
    rw [h_left]
    simp_rw [h_right]
    simp only [TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one, hu_orth, hu_orth', hL_ortho',
      mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [lorentzForm_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    simp_rw [mul_comm (b.2 _) (a.2 _)]
    ring
  let L_inv_lin : (ℝ × EuclideanSpace ℝ (Fin (m + 1))) →ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin ((k - 1) + 1))) :=
    { toFun := fun w ↦
        (-lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) w,
          WithLp.toLp 2 (fun i : Fin ((k - 1) + 1) ↦ lorentzForm (u (eFin i)) w))
      map_add' := fun a b ↦ by
        apply Prod.ext
        · simp [map_add]; ring
        · ext i; simp [map_add]
      map_smul' := fun c a ↦ by
        apply Prod.ext
        · simp [map_smul]; ring
        · ext i; simp [map_smul] }
  let L_inv : (ℝ × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin ((k - 1) + 1))) :=
    { toLinearMap := L_inv_lin
      cont := LinearMap.continuous_of_finiteDimensional L_inv_lin }
  have hLinv_apply : ∀ w : ℝ × EuclideanSpace ℝ (Fin (m + 1)),
      L_inv w = (-lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) w,
        WithLp.toLp 2 (fun i : Fin ((k - 1) + 1) ↦ lorentzForm (u (eFin i)) w)) :=
    fun _ ↦ rfl
  have hL_mem : ∀ x : HypSpace (k - 1),
      L (hypLift x.ofWithMetric) ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (m + 1))) := by
    intro x
    rw [mem_hyperboloid]
    have hsq : lorentzForm (L (hypLift x.ofWithMetric)) (L (hypLift x.ofWithMetric)) = -1 := by
      rw [hL_lor, lorentzForm_hypLift_self]
    have hmink : minkowskiNormSq (L (hypLift x.ofWithMetric)) = 1 := by
      linarith [lorentzForm_self (L (hypLift x.ofWithMetric))]
    have hfst_ne : (L (hypLift x.ofWithMetric)).1 ≠ 0 := by
      intro h0
      rw [minkowskiNormSq_def, h0, sq, zero_mul, zero_sub] at hmink
      nlinarith [sq_nonneg ‖(L (hypLift x.ofWithMetric)).2‖]
    have hpos : 0 < (L (hypLift x.ofWithMetric)).1 := by
      by_contra hle; push Not at hle
      have hneg_mem : -(L (hypLift x.ofWithMetric)) ∈
          TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (m + 1))) := by
        rw [mem_hyperboloid]
        refine ⟨neg_pos.mpr (lt_of_le_of_ne hle hfst_ne), ?_⟩
        rw [minkowskiNormSq_def, Prod.fst_neg, Prod.snd_neg, neg_sq, norm_neg,
          ← minkowskiNormSq_def]
        exact hmink
      have hcs :=
        TauCeti.Hyperboloid.lorentzForm_le_neg_one p₀ ⟨-(L (hypLift x.ofWithMetric)), hneg_mem⟩
      have hp0_L :
          lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) (L (hypLift x.ofWithMetric)) =
          -hypTime x.ofWithMetric := by
        have h := hL_lor (1, 0) (hypLift x.ofWithMetric)
        have hL10 : L ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin ((k - 1) + 1)))) =
            (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) := by
          rw [hL_apply]
          simp
        rw [hL10] at h
        rw [h, lorentzForm_apply, hypLift_fst, hypLift_snd, one_mul, inner_zero_left, zero_sub]
      rw [map_neg, hp0_L, neg_neg] at hcs
      linarith [hypTime_pos x.ofWithMetric]
    exact ⟨hpos, hmink⟩
  have hL_in_xi : ∀ x : HypSpace (k - 1), L (hypLift x.ofWithMetric) ∈ ξ.1 := fun x ↦ by
    have hp₀_mem : (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) ∈ ξ.1 := by
      rw [hp₀_eq]; exact mem_xiKSet_iff.mp (originFoot_mem_xiKSet ξ)
    rw [hL_apply]
    exact ξ.1.add_mem (ξ.1.smul_mem _ hp₀_mem)
      (ξ.1.sum_mem fun i _ ↦ ξ.1.smul_mem _ (hu_mem _))
  let toFun_raw : HypSpace (k - 1) → HypSpace m := fun x ↦
    ((hypSpaceToHyperboloid m).symm ⟨L (hypLift x.ofWithMetric), hL_mem x⟩)
  have htoFun_lift : ∀ x : HypSpace (k - 1),
      hypLift (toFun_raw x).ofWithMetric = L (hypLift x.ofWithMetric) := fun x ↦ by
    change hypLift ((hypSpaceToHyperboloid m).symm
      ⟨L (hypLift x.ofWithMetric), hL_mem x⟩).ofWithMetric = _
    rw [← coe_hypSpaceToHyperboloid_apply, (hypSpaceToHyperboloid m).apply_symm_apply]
  have htoFun_mem : ∀ x : HypSpace (k - 1), toFun_raw x ∈ xiKSet ξ := fun x ↦ by
    rw [mem_xiKSet_iff, htoFun_lift]; exact hL_in_xi x
  have hL_Linv : ∀ w ∈ ξ.1, L (L_inv w) = w := fun w hw ↦ by
    have h1 := hdecomp w hw
    have heq_sum : ∑ i : Fin ((k - 1) + 1), lorentzForm (u (eFin i)) w • u (eFin i) =
        ∑ i : Fin k, lorentzForm (u i) w • u i :=
      Fintype.sum_equiv eFin _ _ fun _ ↦ rfl
    rw [hL_apply, hLinv_apply]
    change (-lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) w) •
        (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) +
        ∑ i : Fin ((k - 1) + 1), lorentzForm (u (eFin i)) w • u (eFin i) = w
    rw [heq_sum, ← h1]
  have hy_mem_fn : ∀ y : {x : HypSpace m // x ∈ xiKSet ξ},
      L_inv (hypLift y.1.ofWithMetric) ∈
        TauCeti.hyperboloid (EuclideanSpace ℝ (Fin ((k - 1) + 1))) := fun y ↦ by
    have hdecomp_y : L (L_inv (hypLift y.1.ofWithMetric)) = hypLift y.1.ofWithMetric :=
      hL_Linv _ (mem_xiKSet_iff.mp y.2)
    have hsq :
        lorentzForm (L_inv (hypLift y.1.ofWithMetric)) (L_inv (hypLift y.1.ofWithMetric)) = -1 := by
      rw [← hL_lor, hdecomp_y, lorentzForm_hypLift_self]
    have hmink : minkowskiNormSq (L_inv (hypLift y.1.ofWithMetric)) = 1 := by
      linarith [lorentzForm_self (L_inv (hypLift y.1.ofWithMetric))]
    have hfst : 0 < (L_inv (hypLift y.1.ofWithMetric)).1 := by
      change 0 < -lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) (hypLift y.1.ofWithMetric)
      have hcs := TauCeti.Hyperboloid.lorentzForm_le_neg_one p₀ (hypSpaceToHyperboloid m y.1)
      rw [coe_hypSpaceToHyperboloid_apply] at hcs
      linarith
    exact mem_hyperboloid.mpr ⟨hfst, hmink⟩
  let invFun_raw : {x : HypSpace m // x ∈ xiKSet ξ} → HypSpace (k - 1) := fun y ↦
    (hypSpaceToHyperboloid (k - 1)).symm ⟨L_inv (hypLift y.1.ofWithMetric), hy_mem_fn y⟩
  let φ : HypSpace (k - 1) ≃ₜ {x : HypSpace m // x ∈ xiKSet ξ} :=
    { toFun := fun x ↦ ⟨toFun_raw x, htoFun_mem x⟩
      invFun := invFun_raw
      left_inv := fun x ↦ by
        dsimp only [invFun_raw]
        apply (hypSpaceToHyperboloid (k - 1)).injective
        apply Subtype.ext
        rw [coe_hypSpaceToHyperboloid_apply, coe_hypSpaceToHyperboloid_apply,
          ← coe_hypSpaceToHyperboloid_apply (x := _),
          (hypSpaceToHyperboloid (k - 1)).apply_symm_apply]
        change L_inv (hypLift (toFun_raw x).ofWithMetric) = hypLift x.ofWithMetric
        rw [htoFun_lift]
        apply Prod.ext
        · have h := hL_lor (1, 0) (hypLift x.ofWithMetric)
          have hL10 : L ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin ((k - 1) + 1)))) =
              (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) := by
            rw [hL_apply]; simp
          rw [hL10] at h
          rw [hLinv_apply]
          change -lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1)))
              (L (hypLift x.ofWithMetric)) = (hypLift x.ofWithMetric).1
          rw [h, lorentzForm_apply, hypLift_fst, hypLift_snd, one_mul, inner_zero_left, zero_sub,
            neg_neg]
        · rw [hLinv_apply]
          ext i
          change lorentzForm (u (eFin i)) (L (hypLift x.ofWithMetric)) =
            (hypLift x.ofWithMetric).2 i
          have heq_ui : u (eFin i) = L (0, EuclideanSpace.single i 1) := by
            rw [hL_apply]
            simp only [zero_smul, zero_add, EuclideanSpace.single]
            symm
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [hj]
            · intro hi; exact (hi (Finset.mem_univ _)).elim
          rw [heq_ui, hL_lor, lorentzForm_apply, hypLift_fst, hypLift_snd, zero_mul, sub_zero,
            EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      right_inv := fun y ↦ by
        dsimp only [invFun_raw]
        apply Subtype.ext; apply (hypSpaceToHyperboloid m).injective; apply Subtype.ext
        rw [coe_hypSpaceToHyperboloid_apply, htoFun_lift, ← coe_hypSpaceToHyperboloid_apply,
          (hypSpaceToHyperboloid (k - 1)).apply_symm_apply, coe_hypSpaceToHyperboloid_apply]
        exact hL_Linv _ (mem_xiKSet_iff.mp y.2)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (hypSpaceToHyperboloid m).symm.continuous.comp (Continuous.subtype_mk ?_ _)
        have hcont_lift : Continuous (fun x : HypSpace (k - 1) ↦ hypLift x.ofWithMetric) := by
          have heq : (fun x : HypSpace (k - 1) ↦ hypLift x.ofWithMetric) =
              fun x ↦ (hypTime x.ofWithMetric, x.ofWithMetric) :=
            funext fun x ↦ Prod.ext (hypLift_fst _) (hypLift_snd _)
          rw [heq]
          exact (contDiff_hypTime.continuous.comp WithMetric.continuous_ofWithMetric).prodMk
            WithMetric.continuous_ofWithMetric
        exact L.continuous.comp hcont_lift
      continuous_invFun := by
        refine (hypSpaceToHyperboloid (k - 1)).symm.continuous.comp (Continuous.subtype_mk ?_ _)
        have hcont_lift : Continuous (fun y : {x : HypSpace m // x ∈ xiKSet ξ} ↦
            hypLift y.1.ofWithMetric) := by
          have heq : (fun y : {x : HypSpace m // x ∈ xiKSet ξ} ↦ hypLift y.1.ofWithMetric) =
              fun y ↦ (hypTime y.1.ofWithMetric, y.1.ofWithMetric) :=
            funext fun y ↦ Prod.ext (hypLift_fst _) (hypLift_snd _)
          rw [heq]
          exact (contDiff_hypTime.continuous.comp
            (WithMetric.continuous_ofWithMetric.comp continuous_subtype_val)).prodMk
            (WithMetric.continuous_ofWithMetric.comp continuous_subtype_val)
        exact L_inv.continuous.comp hcont_lift }
  refine ⟨φ, ?_, ?_⟩
  · apply Subtype.ext; apply (hypSpaceToHyperboloid m).injective; apply Subtype.ext
    change (hypSpaceToHyperboloid m (toFun_raw (hypOrigin (k - 1)))).1 =
      (hypSpaceToHyperboloid m (originFoot ξ)).1
    rw [coe_hypSpaceToHyperboloid_apply, coe_hypSpaceToHyperboloid_apply, htoFun_lift,
      ofWithMetric_hypOrigin, hypLift_zero, hL_apply, hp₀_eq]
    simp
  · intro x y
    refine Real.cosh_injOn (hypDist_nonneg _ _) (hypDist_nonneg _ _) ?_
    change Real.cosh (hypDist (toFun_raw x) (toFun_raw y)) = Real.cosh (hypDist x y)
    rw [cosh_hypDist, cosh_hypDist, htoFun_lift, htoFun_lift, hL_lor]

private noncomputable def xiKSubspaceIsoData {m k : ℕ} (hk : 1 ≤ k) (ξ : XiK m k) :
    {φ : HypSpace (k - 1) ≃ₜ {x : HypSpace m // x ∈ xiKSet ξ} //
      φ (hypOrigin (k - 1)) = ⟨originFoot ξ, originFoot_mem_xiKSet ξ⟩ ∧
      ∀ x y : HypSpace (k - 1), hypDist (φ x).1 (φ y).1 = hypDist x y} :=
  let h := Classical.choose_spec (xiKSubspaceIso_exists hk ξ)
  ⟨Classical.choose (xiKSubspaceIso_exists hk ξ), h.1, h.2⟩

/-- Intrinsic global isometric parametrization `ℍ^k ≃ₜ ξ` (`HypSpace (k - 1) ≃ₜ xiKSet ξ`) for
`1 ≤ k`, sending `hypOrigin (k - 1)` to `originFoot ξ`. -/
def xiKIsoParam {m k : ℕ} (hk : 1 ≤ k) (ξ : XiK m k) :
    HypSpace (k - 1) ≃ₜ {x : HypSpace m // x ∈ xiKSet ξ} :=
  (xiKSubspaceIsoData hk ξ).1

@[simp]
theorem xiKIsoParam_hypOrigin {m k : ℕ} (hk : 1 ≤ k) (ξ : XiK m k) :
    xiKIsoParam hk ξ (hypOrigin (k - 1)) = ⟨originFoot ξ, originFoot_mem_xiKSet ξ⟩ :=
  (xiKSubspaceIsoData hk ξ).2.1

@[simp]
theorem hypDist_xiKIsoParam {m k : ℕ} (hk : 1 ≤ k) (ξ : XiK m k) (x y : HypSpace (k - 1)) :
    hypDist (xiKIsoParam hk ξ x).1 (xiKIsoParam hk ξ y).1 = hypDist x y :=
  (xiKSubspaceIsoData hk ξ).2.2 x y

@[simp]
theorem hypDist_originFoot_xiKIsoParam {m k : ℕ} (hk : 1 ≤ k) (ξ : XiK m k)
    (x : HypSpace (k - 1)) :
    hypDist (originFoot ξ) (xiKIsoParam hk ξ x).1 = hypDist (hypOrigin (k - 1)) x := by
  have h := hypDist_xiKIsoParam hk ξ (hypOrigin (k - 1)) x
  simpa only [xiKIsoParam_hypOrigin] using h

/-- Intrinsic `k`-dimensional Riemannian measure on `xiKSet ξ ⊆ HypSpace m` (for `1 ≤ k`),
obtained as pushforward of `riemannianVolume (𝓡 k) (HypSpace (k - 1))` into `HypSpace m` along
`xiKIsoParam hk ξ` (independent of the choice of frame by isometry invariance). -/
def xiKSubmanifoldMeasure {m k : ℕ} (hk : 1 ≤ k) (ξ : XiK m k) : Measure (HypSpace m) :=
  (riemannianVolume (𝓡 ((k - 1) + 1)) (HypSpace (k - 1))).map
    (fun x ↦ (xiKIsoParam hk ξ x).1)

theorem xiKSubmanifoldMeasure_def {m k : ℕ} (hk : 1 ≤ k) (ξ : XiK m k) :
    xiKSubmanifoldMeasure hk ξ =
      (riemannianVolume (𝓡 ((k - 1) + 1)) (HypSpace (k - 1))).map
        (fun x ↦ (xiKIsoParam hk ξ x).1) := by rfl

private lemma measurable_xiKIsoParam_val {m k : ℕ} (hk : 1 ≤ k) (ξ : XiK m k) :
    Measurable (fun x : HypSpace (k - 1) ↦ (xiKIsoParam hk ξ x).1) :=
  (continuous_subtype_val.comp (xiKIsoParam hk ξ).continuous).measurable

/-- Polar decomposition on `ξ ∈ Ξ_k(ℍ^{m+1})` centered at `originFoot ξ`: for any measurable
`F : HypSpace m → ℝ≥0∞`, `∫⁻ x, F x ∂(xiKSubmanifoldMeasure hk ξ)` equals the `k`-dimensional
hyperbolic polar integral on `HypSpace (k - 1)` centered at `hypOrigin (k - 1)`. -/
theorem lintegral_xiKSubmanifoldMeasure_polar {m k : ℕ} (hk : 1 ≤ k) (ξ : XiK m k)
    {F : HypSpace m → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂xiKSubmanifoldMeasure hk ξ =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        (∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin ((k - 1) + 1))) 1,
          F ((xiKIsoParam hk ξ (hypPolarOrigin r ω)).1)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin ((k - 1) + 1)))).toSphere) *
          ENNReal.ofReal (Real.sinh r ^ (k - 1)) := by
  rw [xiKSubmanifoldMeasure_def, lintegral_map hF (measurable_xiKIsoParam_val hk ξ)]
  simpa only [Function.comp_apply, hypPolarAt_hypOrigin] using
    lintegral_hypSpace_eq_polar (hypOrigin (k - 1)) (hF.comp (measurable_xiKIsoParam_val hk ξ))

/-- **Bochner polar decomposition on `ξ ∈ Ξ_k(ℍ^{m+1})`** centered at `originFoot ξ`. -/
theorem integral_xiKSubmanifoldMeasure_polar {m k : ℕ} (hk : 1 ≤ k) (ξ : XiK m k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E}
    (hf : Integrable f (xiKSubmanifoldMeasure hk ξ)) :
    ∫ x, f x ∂xiKSubmanifoldMeasure hk ξ =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin ((k - 1) + 1))) 1,
        (∫ t in Set.Ioi (0 : ℝ),
          Real.sinh t ^ (k - 1) • f ((xiKIsoParam hk ξ (hypPolarOrigin t ω)).1))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin ((k - 1) + 1)))).toSphere := by
  rw [xiKSubmanifoldMeasure_def] at hf ⊢
  rw [integral_map (measurable_xiKIsoParam_val hk ξ).aemeasurable hf.aestronglyMeasurable]
  have hf' : Integrable (fun x ↦ f (xiKIsoParam hk ξ x).1)
      (riemannianVolume (𝓡 ((k - 1) + 1)) (HypSpace (k - 1))) :=
    (integrable_map_measure hf.aestronglyMeasurable
      (measurable_xiKIsoParam_val hk ξ).aemeasurable).1 hf
  simpa only [Function.comp_apply, hypPolarAt_hypOrigin] using
    integral_hypSpace_polar (hypOrigin (k - 1)) hf'

/-- Any two global isometries `φ₁, φ₂ : HypSpace (k - 1) ≃ₜ xiKSet ξ` induce the SAME submanifold
measure on `HypSpace m`, proving intrinsic independence of the choice of frame on `ξ`. -/
theorem xiKSubmanifoldMeasure_eq_map_of_isometry {m k : ℕ} (hk : 1 ≤ k) (ξ : XiK m k)
    (φ : HypSpace (k - 1) ≃ₜ {x : HypSpace m // x ∈ xiKSet ξ})
    (hφ : ∀ x y : HypSpace (k - 1), hypDist (φ x).1 (φ y).1 = hypDist x y) :
    (riemannianVolume (𝓡 ((k - 1) + 1)) (HypSpace (k - 1))).map (fun x ↦ (φ x).1) =
      xiKSubmanifoldMeasure hk ξ := by
  let H : HypSpace (k - 1) → HypSpace (k - 1) := fun x ↦ (xiKIsoParam hk ξ).symm (φ x)
  have hH_dist : ∀ x y, hypDist (H x) (H y) = hypDist x y := fun x y ↦ by
    have h1 := hypDist_xiKIsoParam hk ξ (H x) (H y)
    simp only [H, Homeomorph.apply_symm_apply] at h1
    rw [← h1, hφ x y]
  obtain ⟨A, hA⟩ := exists_lorentzGroup_of_hypDist_eq H hH_dist
  have hcomp : (fun x : HypSpace (k - 1) ↦ (φ x).1) =
      (fun x ↦ (xiKIsoParam hk ξ x).1) ∘ ⇑A.toIsom := by
    funext x
    have hx : A.toIsom x = H x := by
      rw [LorentzGroup.toIsom_apply]
      exact (hA x).symm
    change (φ x).1 = (xiKIsoParam hk ξ (A.toIsom x)).1
    rw [hx]; simp [H]
  have hmp : MeasurePreserving (⇑A.toIsom)
      (riemannianVolume (𝓡 ((k - 1) + 1)) (HypSpace (k - 1)))
      (riemannianVolume (𝓡 ((k - 1) + 1)) (HypSpace (k - 1))) :=
    A.toIsom.measurePreserving_riemannianVolume
  have hmeasA : Measurable (⇑A.toIsom) := A.toIsom.continuous.measurable
  rw [hcomp, ← Measure.map_map (measurable_xiKIsoParam_val hk ξ) hmeasA, hmp.map_eq,
    xiKSubmanifoldMeasure_def]

/-- `LorentzGroup m`-equivariance of `xiKSubmanifoldMeasure`: for any `A : LorentzGroup m`,
`(xiKSubmanifoldMeasure hk ξ).map (A • ·) = xiKSubmanifoldMeasure hk (lorentzActXiK A ξ)`. -/
theorem map_lorentz_xiKSubmanifoldMeasure {m k : ℕ} (hk : 1 ≤ k)
    (A : LorentzGroup m) (ξ : XiK m k) :
    (xiKSubmanifoldMeasure hk ξ).map (fun x ↦ A • x) =
      xiKSubmanifoldMeasure hk (lorentzActXiK A ξ) := by
  have hsmul_eq : (fun x : HypSpace m ↦ A • x) = ⇑A.toIsom.toDiffeomorph :=
    funext fun x ↦ by rw [RiemannianIsometry.coe_toDiffeomorph, LorentzGroup.toIsom_apply]
  have hsmul_inv_eq : (fun x : HypSpace m ↦ A⁻¹ • x) = ⇑A⁻¹.toIsom.toDiffeomorph :=
    funext fun x ↦ by rw [RiemannianIsometry.coe_toDiffeomorph, LorentzGroup.toIsom_apply]
  let φ : HypSpace (k - 1) ≃ₜ {x : HypSpace m // x ∈ xiKSet (lorentzActXiK A ξ)} :=
    { toFun := fun x ↦ ⟨A • (xiKIsoParam hk ξ x).1, by
        rw [mem_xiKSet_lorentzActXiK, inv_smul_smul]; exact (xiKIsoParam hk ξ x).2⟩
      invFun := fun y ↦ (xiKIsoParam hk ξ).symm ⟨A⁻¹ • y.1, by
        rw [← mem_xiKSet_lorentzActXiK]; exact y.2⟩
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by apply Subtype.ext; simp
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hcontA : Continuous (fun x : HypSpace m ↦ A • x) := by
          rw [hsmul_eq]; exact A.toIsom.toDiffeomorph.continuous
        exact hcontA.comp (continuous_subtype_val.comp (xiKIsoParam hk ξ).continuous)
      continuous_invFun := by
        refine (xiKIsoParam hk ξ).symm.continuous.comp (Continuous.subtype_mk ?_ _)
        have hcontAinv : Continuous (fun x : HypSpace m ↦ A⁻¹ • x) := by
          rw [hsmul_inv_eq]; exact A⁻¹.toIsom.toDiffeomorph.continuous
        exact hcontAinv.comp continuous_subtype_val }
  have hφ_dist : ∀ x y : HypSpace (k - 1), hypDist (φ x).1 (φ y).1 = hypDist x y := fun x y ↦ by
    change hypDist (A • (xiKIsoParam hk ξ x).1) (A • (xiKIsoParam hk ξ y).1) = hypDist x y
    rw [hypDist_smul, hypDist_xiKIsoParam]
  have hcontA : Measurable (fun x : HypSpace m ↦ A • x) := by
    rw [hsmul_eq]; exact A.toIsom.toDiffeomorph.continuous.measurable
  rw [xiKSubmanifoldMeasure_def, Measure.map_map hcontA (measurable_xiKIsoParam_val hk ξ)]
  exact xiKSubmanifoldMeasure_eq_map_of_isometry hk (lorentzActXiK A ξ) φ hφ_dist

end Papers.arxiv_2610_39502
