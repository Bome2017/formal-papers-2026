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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_20135.JointShiftPVM
public import Papers.arxiv_2607_20135.TowerDecomposition
public import Papers.arxiv_2607_20135.ApproxProjTowers

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polynomial Hilbert–Schmidt Stability of the Lamplighter Group

Assembly of the polynomial Hilbert–Schmidt stability theorem for the lamplighter group
$\Gamma = \mathbb{Z}/2 \wr \mathbb{Z}$ (`SimpleGraph.LamplighterGroup`), combining preprocessing
of approximate lamplighter generators, the joint-eigenspace projection-valued measure on the full
shift, the clopen tower decomposition, approximate closed projection tower rounding, and
direct-sum unitary representation assembly, following Alon Dogon and Thomas Vidick, *Polynomial
Hilbert–Schmidt stability of the lamplighter group*, `arXiv:2607.20135v1`, proved under standard
Lean axioms.

## Main declarations

- `towerStepDefect`, `sum_towerStepDefect_le`: total stepwise Hilbert–Schmidt shift defect across
  all towers in a clopen tower decomposition (`O(η)`).
- `exists_boolPattern_mul_pvmLin_eq`: sign action of $B_0$ on tower-level projections when bases
  have singleton $\pi_{\max(h_k, t)}$-projections.
- `exists_subspaceRep_of_long_tower`, `sum_shortTower_wrapDefect_le`,
  `exists_subspaceRep_of_short_tower`: rounding long and short approximate projection towers to
  exact subspace unitary representations of $\Gamma$, and total short-tower wrap-around defect
  $O(\delta + t^2 \eta)$.
- `directSumTowerRep`: orthogonal direct-sum unitary representation of $\Gamma$ on $H$.
- `exists_commuting_unitary_lamplighter_of_approx_ge`,
  `exists_commuting_unitary_lamplighter_of_approx`,
  `Matrix.exists_commuting_unitary_lamplighter_of_approx_ge`,
  `Matrix.exists_commuting_unitary_lamplighter_of_approx`,
  `witness_main_stability_matrix`: polynomial Hilbert–Schmidt stability for linear operators and
  square complex matrices, together with a non-abelian $2 \times 2$ unitary witness.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Section 4.3, Lemma 4.4 (`\label{lem:clb}`, lines 787–809):
    `towerStepDefect`, `sum_towerStepDefect_le`.
  - Section 4.3, Claim 4.6 (`\label{claim:b-B}`, lines 835–848):
    `exists_boolPattern_mul_pvmLin_eq`.
  - Section 4.3, Lemma 4.7 (`\label{lem:tower-long}`, lines 855–896):
    `exists_subspaceRep_of_long_tower`.
  - Section 4.3, Lemma 4.8 (`\label{lem:clb2}`, lines 900–926):
    `shortTowerWrapDefect`, `sum_shortTower_wrapDefect_le`.
  - Section 4.3, Lemma 4.9 (`\label{lem:tower-short}`, lines 930–942):
    `exists_subspaceRep_of_short_tower`.
  - Theorem 1.1 (`\label{thm:main}`, lines 57–67) & Proof of Theorem 1.1 (lines 951–1009):
    `directSumTowerRep`, `exists_commuting_unitary_lamplighter_of_approx_ge`,
    `exists_commuting_unitary_lamplighter_of_approx`,
    `Matrix.exists_commuting_unitary_lamplighter_of_approx_ge`,
    `Matrix.exists_commuting_unitary_lamplighter_of_approx`.
-/

public section

namespace Papers.arxiv_2607_20135

open Function MeasureTheory Set
open scoped InnerProductSpace ComplexOrder ComplexConjugate

section PVMTowerDefects

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Images of clopen subsets of `ℤ → Bool` under `cantorShift ^ q` are Borel measurable. -/
theorem measurableSet_cantorShift_zpow_image {s : Set (ℤ → Bool)} (hs : IsClopen s) (q : ℤ) :
    MeasurableSet ((cantorShift ^ q) '' s) :=
  (cantorShift ^ q).preimage_symm ▸
    (hs.preimage (cantorShift ^ q).symm.continuous).isOpen.measurableSet

private lemma pvmLin_biUnion_finset {X : Type*} [MeasurableSpace X]
    (E : TauCeti.ProjValMeasure X H) {ι : Type*} (s : Finset ι) (f : ι → Set X)
    (hf : ∀ i, MeasurableSet (f i)) (hdisj : (s : Set ι).PairwiseDisjoint f) :
    pvmLin E (⋃ i ∈ s, f i) (MeasurableSet.biUnion s.countable_toSet fun i _ ↦ hf i) =
      ∑ i ∈ s, pvmLin E (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (pvmLin_congr E (by simp) _ .empty).trans (by simp)
  | @insert a s ha ih =>
    have hU : MeasurableSet (⋃ i ∈ s, f i) :=
      MeasurableSet.biUnion s.countable_toSet fun i _ ↦ hf i
    rw [pvmLin_congr E (Finset.set_biUnion_insert a s f) _ ((hf a).union hU),
      pvmLin_union E (hf a) hU (disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj
        (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) fun h ↦ ha (h ▸ hi)),
      Finset.sum_insert ha, ih fun _ hx _ hy ↦
        hdisj (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)]

private lemma hsNorm_pvmLin_sub_sq {X : Type*} [MeasurableSpace X]
    (E : TauCeti.ProjValMeasure X H) {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    LinearMap.hsNorm (pvmLin E A hA - pvmLin E B hB) ^ 2 =
      (pvmTraceMeasure E).real (symmDiff A B) := by
  have hsp (U V : Set X) (hU : MeasurableSet U) (hV : MeasurableSet V) :
      pvmLin E U hU = pvmLin E (U \ V) (hU.diff hV) + pvmLin E (U ∩ V) (hU.inter hV) :=
    (pvmLin_congr E (Set.sdiff_union_inter U V).symm hU _).trans (pvmLin_union E (hU.diff hV)
      (hU.inter hV) (disjoint_of_subset_right inter_subset_right disjoint_sdiff_self_left))
  rw [show pvmLin E A hA - pvmLin E B hB = pvmLin E (A \ B) (hA.diff hB) -
        pvmLin E (B \ A) (hB.diff hA) by rw [hsp A B hA hB, hsp B A hB hA,
          pvmLin_congr E (inter_comm B A) (hB.inter hA) (hA.inter hB)]; abel,
    LinearMap.hsNorm_sq, ← _root_.LinearMap.star_eq_adjoint, star_sub,
    (isStarProjection_pvmLin E _).isSelfAdjoint.star_eq,
    (isStarProjection_pvmLin E _).isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub,
    (isStarProjection_pvmLin E _).isIdempotentElem.eq,
    (isStarProjection_pvmLin E _).isIdempotentElem.eq,
    pvmLin_mul_eq_zero_of_disjoint E _ _ disjoint_sdiff_sdiff,
    pvmLin_mul_eq_zero_of_disjoint E _ _ disjoint_sdiff_sdiff.symm, sub_zero, zero_sub,
    sub_neg_eq_add, ← pvmLin_union E (hA.diff hB) (hB.diff hA) disjoint_sdiff_sdiff,
    pvmLin_congr E (symmDiff_def A B).symm _ (hA.symmDiff hB), pvmLin_def,
    pvmTraceMeasure_real_apply E]

/-- Total squared Hilbert–Schmidt step defect along tower `k`: sum over `i < h k` of
`‖T^* E_{L^i b_k} T - E_{L^{i + 1} b_k}‖_HS^2`. -/
noncomputable def towerStepDefect (E : TauCeti.ProjValMeasure (ℤ → Bool) H) (T : H →ₗ[ℂ] H)
    {K : ℕ} (b : Fin K → Set (ℤ → Bool)) (h : Fin K → ℕ)
    (hb : ∀ k : Fin K, IsClopen (b k)) (k : Fin K) : ℝ :=
  ∑ i : Fin (h k), LinearMap.hsNorm (star T * pvmLin E ((cantorShift ^ (i.1 : ℤ)) '' b k)
    (measurableSet_cantorShift_zpow_image (hb k) (i.1 : ℤ)) * T -
    pvmLin E ((cantorShift ^ ((i.1 + 1 : ℕ) : ℤ)) '' b k)
    (measurableSet_cantorShift_zpow_image (hb k) ((i.1 + 1 : ℕ) : ℤ))) ^ 2

/-- Definitional unfolding of `towerStepDefect`. -/
lemma towerStepDefect_def (E : TauCeti.ProjValMeasure (ℤ → Bool) H) (T : H →ₗ[ℂ] H)
    {K : ℕ} (b : Fin K → Set (ℤ → Bool)) (h : Fin K → ℕ)
    (hb : ∀ k : Fin K, IsClopen (b k)) (k : Fin K) :
    towerStepDefect E T b h hb k = ∑ i : Fin (h k), LinearMap.hsNorm
      (star T * pvmLin E ((cantorShift ^ (i.1 : ℤ)) '' b k)
          (measurableSet_cantorShift_zpow_image (hb k) (i.1 : ℤ)) * T -
        pvmLin E ((cantorShift ^ ((i.1 + 1 : ℕ) : ℤ)) '' b k)
          (measurableSet_cantorShift_zpow_image (hb k) ((i.1 + 1 : ℕ) : ℤ))) ^ 2 := by rfl

/-- Nonnegativity of `towerStepDefect`. -/
lemma towerStepDefect_nonneg (E : TauCeti.ProjValMeasure (ℤ → Bool) H) (T : H →ₗ[ℂ] H)
    {K : ℕ} (b : Fin K → Set (ℤ → Bool)) (h : Fin K → ℕ)
    (hb : ∀ k : Fin K, IsClopen (b k)) (k : Fin K) :
    0 ≤ towerStepDefect E T b h hb k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_pred_towerStepDefect_le (E : TauCeti.ProjValMeasure (ℤ → Bool) H)
    (T : H →ₗ[ℂ] H) {K : ℕ} (b : Fin K → Set (ℤ → Bool)) (h : Fin K → ℕ)
    (hb : ∀ k : Fin K, IsClopen (b k)) (k : Fin K) :
    let P : Fin (h k) → (H →ₗ[ℂ] H) := fun i ↦ pvmLin E ((cantorShift ^ (i.1 : ℤ)) '' b k)
      (measurableSet_cantorShift_zpow_image (hb k) (i.1 : ℤ))
    (∑ i : Fin (h k - 1),
      LinearMap.hsNorm (star T * P ⟨i.1, by omega⟩ * T - P ⟨i.1 + 1, by omega⟩) ^ 2) ≤
      towerStepDefect E T b h hb k :=
  (Finset.sum_map Finset.univ (Fin.castLEEmb (Nat.sub_le (h k) 1)) _).symm.le.trans
    ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
      (towerStepDefect_def E T b h hb k).symm)

private lemma isStarProjection_star_mul_mul_unitary {T P : H →ₗ[ℂ] H}
    (hT : T ∈ unitary (H →ₗ[ℂ] H)) (hP : IsStarProjection P) :
    IsStarProjection (star T * P * T) :=
  (isStarProjection_iff _).mpr ⟨by simp only [IsIdempotentElem, mul_assoc]; rw [← mul_assoc T,
      Unitary.mul_star_self_of_mem hT, one_mul, ← mul_assoc P P T, hP.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, star_mul, star_mul, star_star, hP.isSelfAdjoint.star_eq, mul_assoc]⟩

/-- Total stepwise Hilbert–Schmidt defect bound across a pairwise disjoint $(M - 1)$-defined
clopen tower family when `E` is $(M - 1, \eta)$-equivariant with respect to `T`. -/
theorem sum_towerStepDefect_le {E : TauCeti.ProjValMeasure (ℤ → Bool) H} {T : H →ₗ[ℂ] H}
    {M K : ℕ} {η : ℝ} (hE : IsApproxEquivariantPVM cantorShift (M - 1) η T E)
    {b : Fin K → Set (ℤ → Bool)} {h : Fin K → ℕ}
    (htow : ∀ k : Fin K, IsClopenTower cantorShift (b k) (h k))
    (hdisj : Pairwise fun k₁ k₂ : Fin K ↦
      Disjoint (towerSet cantorShift (b k₁) (h k₁)) (towerSet cantorShift (b k₂) (h k₂)))
    (hdef : ∀ (k : Fin K) (i : ℕ), i < h k →
      IsWindowDefined (M - 1) ((cantorShift ^ (i : ℤ)) '' b k)) :
    ∑ k : Fin K, towerStepDefect E T b h (fun k ↦ (htow k).1) k ≤ 4 * η := by
  classical
  let 𝒳 := symmWindow (M - 1) → Bool; let ι := (k : Fin K) × Fin (h k); have hT := hE.mem_unitary
  let P : 𝒳 → (H →ₗ[ℂ] H) :=
    fun x ↦ star T * pvmLin E (windowCyl x) (measurableSet_windowCyl x) * T
  let Q : 𝒳 → (H →ₗ[ℂ] H) := fun x ↦
    pvmLin E (cantorShift '' windowCyl x) (measurableSet_homeomorph_image_windowCyl cantorShift x)
  have hP_orth : Pairwise fun x y : 𝒳 ↦ P x * P y = 0 := fun x y hxy ↦ by
    dsimp only [P]; simp only [mul_assoc]; rw [← mul_assoc T (star T),
      Unitary.mul_star_self_of_mem hT, one_mul, ← mul_assoc (pvmLin E _ _) _ T,
      pvmLin_mul_eq_zero_of_disjoint E _ _ (disjoint_windowCyl_of_ne hxy), zero_mul, mul_zero]
  let S : ι → Set (ℤ → Bool) := fun p ↦ (cantorShift ^ (p.2.1 : ℤ)) '' b p.1
  let B : ι → Finset 𝒳 := fun p ↦ (windowProj (M - 1) '' S p).toFinset
  have hB_disj : Pairwise fun p₁ p₂ : ι ↦ Disjoint (B p₁) (B p₂) := fun ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne ↦ by
    dsimp only [B]; rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
    refine (hdef k₁ i₁.1 i₁.2).disjoint_image_windowProj ?_
    by_cases hk : k₁ = k₂
    · subst hk; exact (htow k₁).2 fun hi ↦ hne (congrArg (Sigma.mk k₁) hi)
    · exact (hdisj hk).mono (fun _ hx ↦ mem_towerSet_iff.mpr ⟨i₁, hx⟩)
        (fun _ hx ↦ mem_towerSet_iff.mpr ⟨i₂, hx⟩)
  have hSp (p : ι) : S p = ⋃ x ∈ B p, windowCyl x := by
    simpa [B, S] using (hdef p.1 p.2.1 p.2.2).eq_biUnion_windowCyl
  have hsum_P (p : ι) : star T * pvmLin E (S p)
      (measurableSet_cantorShift_zpow_image (htow p.1).1 (p.2.1 : ℤ)) * T = ∑ x ∈ B p, P x := by
    rw [pvmLin_congr E (hSp p) _ (MeasurableSet.biUnion (B p).countable_toSet fun x _ ↦
        measurableSet_windowCyl x), pvmLin_biUnion_finset E (B p) _ measurableSet_windowCyl
      fun _ _ _ _ hxy ↦ disjoint_windowCyl_of_ne hxy, Finset.mul_sum, Finset.sum_mul]
  have hsum_Q (p : ι) : pvmLin E ((cantorShift ^ ((p.2.1 + 1 : ℕ) : ℤ)) '' b p.1)
      (measurableSet_cantorShift_zpow_image (htow p.1).1 ((p.2.1 + 1 : ℕ) : ℤ)) =
        ∑ x ∈ B p, Q x := by
    have hshift : (cantorShift ^ ((p.2.1 + 1 : ℕ) : ℤ)) '' b p.1 =
        ⋃ x ∈ B p, cantorShift '' windowCyl x := by
      rw [← image_iUnion₂, ← hSp p, ← image_comp]
      exact congr_arg (· '' b p.1) (funext fun z ↦ by
        change (cantorShift ^ ((p.2.1 : ℤ) + 1)) z = cantorShift ((cantorShift ^ (p.2.1 : ℤ)) z)
        rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply])
    exact (pvmLin_congr E hshift _ (MeasurableSet.biUnion (B p).countable_toSet fun x _ ↦
        measurableSet_homeomorph_image_windowCyl cantorShift x)).trans
      (pvmLin_biUnion_finset E (B p) _ _ fun _ _ _ _ hxy ↦
        (Set.disjoint_image_iff cantorShift.injective).mpr (disjoint_windowCyl_of_ne hxy))
  have hbound := LinearMap.sum_hsNorm_sq_sum_sub_le (P := P) (Q := Q)
    (fun x ↦ isStarProjection_star_mul_mul_unitary hT (isStarProjection_pvmLin E _)) hP_orth
    (fun x ↦ isStarProjection_pvmLin E _) (fun _ _ hxy ↦ pvmLin_mul_eq_zero_of_disjoint E _ _
      ((Set.disjoint_image_iff cantorShift.injective).mpr (disjoint_windowCyl_of_ne hxy))) hB_disj
  rw [← show ∑ p : ι, LinearMap.hsNorm (∑ x ∈ B p, P x - ∑ x ∈ B p, Q x) ^ 2 =
      ∑ k : Fin K, towerStepDefect E T b h (fun k ↦ (htow k).1) k by
    rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      by rw [← hsum_P ⟨k, i⟩, ← hsum_Q ⟨k, i⟩]]
  linarith only [hbound, show ∑ x : 𝒳, LinearMap.hsNorm (P x - Q x) ^ 2 ≤ η by
    simpa only [LinearMap.hsNorm_sub_comm (P _) (Q _)] using hE.sum_hsNorm_sq_le]

/-- Sign action of $B_0$ on the level projections $E_{L^i b_k}$ when each base $b_k$ has
singleton $\pi_{\max(h_k, t)}$-projection and every level $L^i b_k$ is $M$-defined. -/
theorem exists_boolPattern_mul_pvmLin_eq {M t K : ℕ}
    {B : symmWindow M → (H →ₗ[ℂ] H)} (hB_sa : ∀ i, IsSelfAdjoint (B i))
    (hB_sq : ∀ i, B i ^ 2 = 1) (hB_comm : ∀ i j, Commute (B i) (B j))
    {b : Fin K → Set (ℤ → Bool)} {h : Fin K → ℕ} (hb_clopen : ∀ k : Fin K, IsClopen (b k))
    (hdef : ∀ (k : Fin K) (i : ℕ), i < h k →
      IsWindowDefined M ((cantorShift ^ (i : ℤ)) '' b k))
    (hproj : ∀ k : Fin K,
      ∃ x₀ : symmWindow (max (h k) t) → Bool, windowProj (max (h k) t) '' (b k) = {x₀})
    (k : Fin K) :
    ∃ xTau : Fin (h k) → Bool, ∀ i : Fin (h k),
      B ⟨0, zero_mem_symmWindow M⟩ *
          pvmLin (jointShiftPVM B hB_sa hB_sq hB_comm) ((cantorShift ^ (i.1 : ℤ)) '' b k)
            (measurableSet_cantorShift_zpow_image (hb_clopen k) (i.1 : ℤ)) =
        (if xTau i then (-1 : ℂ) else 1) •
          pvmLin (jointShiftPVM B hB_sa hB_sq hB_comm) ((cantorShift ^ (i.1 : ℤ)) '' b k)
            (measurableSet_cantorShift_zpow_image (hb_clopen k) (i.1 : ℤ)) := by
  obtain ⟨x₀, hx₀⟩ := hproj k
  let idx (i : Fin (h k)) : symmWindow (max (h k) t) := ⟨-(i.1 : ℤ), mem_symmWindow_iff.mpr
    ⟨by have := i.isLt; have := le_max_left (h k) t; omega, by omega⟩⟩
  refine ⟨fun i ↦ x₀ (idx i), fun i ↦ ?_⟩
  rw [pvmLin_congr (jointShiftPVM B hB_sa hB_sq hB_comm) rfl
    (measurableSet_cantorShift_zpow_image (hb_clopen k) (i.1 : ℤ)) (hdef k i.1 i.2).measurableSet]
  refine mul_pvmLin_jointShiftPVM_of_isWindowDefined B hB_sa hB_sq hB_comm (hdef k i.1 i.2) ?_
  rintro _ ⟨w, hw, rfl⟩; rw [cantorShift_zpow_apply, zero_sub]
  exact congr_fun (Set.mem_singleton_iff.mp
    (show windowProj (max (h k) t) w ∈ ({x₀} : Set _) from hx₀ ▸ ⟨w, hw, rfl⟩)) (idx i)

end PVMTowerDefects

section SubspaceRepresentations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma proj_mul_projTowerSupp {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (i : Fin j) :
    P i * projTowerSupp P = P i := by
  rw [projTowerSupp_def, Finset.mul_sum, Finset.sum_eq_single i]
  exacts [(hP i).isIdempotentElem.eq, fun _ _ h ↦ horth h.symm,
    fun h ↦ absurd (Finset.mem_univ i) h]

private lemma projTowerSupp_mul_proj {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (i : Fin j) :
    projTowerSupp P * P i = P i := by
  rw [projTowerSupp_def, Finset.sum_mul, Finset.sum_eq_single i]
  exacts [(hP i).isIdempotentElem.eq, fun _ _ h ↦ horth h, fun h ↦ absurd (Finset.mem_univ i) h]

private lemma hsNorm_sub_sq_le_two {X Y : H →ₗ[ℂ] H} :
    LinearMap.hsNorm (X - Y) ^ 2 ≤ 2 * LinearMap.hsNorm X ^ 2 + 2 * LinearMap.hsNorm Y ^ 2 := by
  nlinarith [pow_le_pow_left₀ (LinearMap.hsNorm_nonneg _) (LinearMap.hsNorm_sub_le X Y) 2,
    sq_nonneg (LinearMap.hsNorm X - LinearMap.hsNorm Y)]

private lemma hsNorm_add_sq_le_two {X Y : H →ₗ[ℂ] H} :
    LinearMap.hsNorm (X + Y) ^ 2 ≤ 2 * LinearMap.hsNorm X ^ 2 + 2 * LinearMap.hsNorm Y ^ 2 := by
  nlinarith [pow_le_pow_left₀ (LinearMap.hsNorm_nonneg _) (LinearMap.hsNorm_add_le X Y) 2,
    sq_nonneg (LinearMap.hsNorm X - LinearMap.hsNorm Y)]

private lemma exists_subspaceRep_of_isApproxClosedProjTower {j : ℕ} (hj : 1 ≤ j)
    {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂) {P : Fin j → (H →ₗ[ℂ] H)} {T B₀ : H →ₗ[ℂ] H}
    (hτ : IsApproxClosedProjTower δ₁ δ₂ P T) (x : Fin j → Bool)
    (hBP : ∀ i : Fin j, B₀ * P i = (if x i then (-1 : ℂ) else 1) • P i) :
    ∃ ρ : SimpleGraph.LamplighterGroup →* unitary (_root_.LinearMap.range (projTowerSupp P) →ₗ[ℂ]
        _root_.LinearMap.range (projTowerSupp P)),
      let Q := projTowerSupp P; let ι := (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap
      LinearMap.hsNorm (Q * B₀ * Q - ι ∘ₗ (ρ lampGenA : _) ∘ₗ ι.adjoint) ^ 2 ≤ 4 * (j : ℝ) * δ₁ ∧
      LinearMap.hsNorm (Q * T * Q - ι ∘ₗ (ρ lampGenT⁻¹ : _) ∘ₗ ι.adjoint) ^ 2 ≤
        130 * ((j : ℝ) ^ 2 * δ₁ + δ₂) := by
  obtain ⟨P', R', hclosed, hclose, hsub, hR'_r, hR'_l, hsupp_diff⟩ :=
    exists_closedProjTower_close_of_approx hτ hδ₂
  let Q := projTowerSupp P; let Q' := projTowerSupp P'
  let ι := (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap
  have hQ := hτ.isStarProjection_projTowerSupp
  have hQ' := hclosed.isProjTower.isStarProjection_projTowerSupp
  have hPQ (i : Fin j) : P' i * Q = P' i := by
    rw [← (hsub i).1, mul_assoc, proj_mul_projTowerSupp hτ.isStarProjection
      (fun _ _ h ↦ hτ.pairwise_mul h) i, (hsub i).1]
  have hQ'Q : Q' * Q = Q' := by
    dsimp [Q']; rw [projTowerSupp_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ hPQ i
  have hQQ' : Q * Q' = Q' := by
    have h := congr_arg star hQ'Q
    rwa [star_mul, hQ.isSelfAdjoint.star_eq, hQ'.isSelfAdjoint.star_eq] at h
  have h1Q'_l : (1 - Q') * (Q - Q') = Q - Q' := by
    rw [sub_mul, one_mul, mul_sub, hQ'Q, hQ'.isIdempotentElem.eq, sub_self, sub_zero]
  have h1Q'_r : (Q - Q') * (1 - Q') = Q - Q' := by
    rw [mul_sub, mul_one, sub_mul, hQQ', hQ'.isIdempotentElem.eq, sub_self, sub_zero]
  have hRQ : Commute R' Q := show R' * Q = Q * R' by
    calc R' * Q = R' * Q' + (R' * (1 - Q')) * (Q - Q') := by
          rw [mul_assoc, h1Q'_l, ← mul_add, add_sub_cancel]
      _ = Q' * R' + (Q - Q') * ((1 - Q') * R') := by
          rw [hR'_r, h1Q'_l, hR'_l, h1Q'_r, hclosed.commute_projTowerSupp.eq]
      _ = Q * R' := by rw [← mul_assoc, h1Q'_r, ← add_mul, add_sub_cancel]
  let ρ := closedProjTowerSubspaceRep hclosed hQ hPQ hRQ x
  refine ⟨ρ, ?_, ?_⟩
  · let c : Fin j → ℂ := fun i ↦ if x i then (-1 : ℂ) else 1
    let D : Fin j → (H →ₗ[ℂ] H) := fun i ↦ P i - P' i
    have hQB₀Q : Q * B₀ * Q = ∑ i : Fin j, c i • P i := by
      rw [mul_assoc, show B₀ * Q = ∑ i : Fin j, c i • P i by
          rw [show Q = ∑ i : Fin j, P i from projTowerSupp_def P, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ hBP i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_smul_comm, projTowerSupp_mul_proj hτ.isStarProjection
          (fun _ _ h ↦ hτ.pairwise_mul h) i]
    have hD_orth : Pairwise fun i₁ i₂ : Fin j ↦ D i₁ * D i₂ = 0 := fun i₁ i₂ hne ↦ by
      have h12 : P i₁ * D i₂ = 0 := by
        rw [mul_sub, ← (hsub i₂).2.1, ← mul_assoc, hτ.pairwise_mul hne, zero_mul, sub_self]
      dsimp only [D]; rw [sub_mul, h12, zero_sub, ← (hsub i₁).1, mul_assoc, h12, mul_zero, neg_zero]
    rw [show Q * B₀ * Q - ι ∘ₗ (ρ lampGenA : _) ∘ₗ ι.adjoint =
        ∑ i : Fin j, D i * ((c i - 1) • (1 : H →ₗ[ℂ] H)) by
      rw [hQB₀Q, subtype_comp_closedProjTowerSubspaceRep_lampGenA hclosed hQ hPQ hRQ x,
        show Q - Q' = ∑ i : Fin j, D i by
          dsimp [Q, Q', D]; rw [projTowerSupp_def, projTowerSupp_def, Finset.sum_sub_distrib],
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [D, c]; rw [mul_smul_comm, mul_one, sub_smul, one_smul, smul_sub]; abel,
      LinearMap.hsNorm_sum_mul_left_sq Finset.univ (fun i _ ↦
        LinearMap.isStarProjection_sub_of_mul_eq (hclosed.isProjTower.isStarProjection i)
          (hτ.isStarProjection i) (hsub i).1) (fun _ _ _ _ hne ↦ hD_orth hne)]
    refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ ?_).trans
      ((Finset.mul_sum _ _ _).symm.le.trans ((mul_le_mul_of_nonneg_left
        hclose.sum_hsNorm_sq_le (by norm_num)).trans_eq (mul_assoc 4 (j : ℝ) δ₁).symm))
    rw [mul_smul_comm, mul_one, LinearMap.hsNorm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by dsimp [c]; cases x i <;> norm_num) (sq_nonneg _)
  · have hQRQ : Q * R' * Q = Q' * R' * Q' + (Q - Q') := by
      have h1 : Q' * R' * (Q - Q') = 0 := by rw [hclosed.commute_projTowerSupp.symm.eq, mul_assoc,
        show Q' * (Q - Q') = 0 by rw [mul_sub, hQ'Q, hQ'.isIdempotentElem.eq, sub_self], mul_zero]
      have h2 : (Q - Q') * R' * Q' = 0 := by rw [mul_assoc, hclosed.commute_projTowerSupp.eq,
        ← mul_assoc, show (Q - Q') * Q' = 0 by rw [sub_mul, hQQ', hQ'.isIdempotentElem.eq,
        sub_self], zero_mul]
      have h3 : (Q - Q') * R' * (Q - Q') = Q - Q' := by rw [← h1Q'_r, mul_assoc _ (1 - Q') R',
        hR'_l, h1Q'_r, (LinearMap.isStarProjection_sub_of_mul_eq hQ' hQ hQ'Q).isIdempotentElem.eq]
      rw [show Q * R' * Q = (Q' + (Q - Q')) * R' * (Q' + (Q - Q')) by rw [add_sub_cancel],
        add_mul, mul_add, add_mul, add_mul, h1, h2, h3]; abel
    have htri := (show Q * T * Q - ι ∘ₗ (ρ lampGenT⁻¹ : _) ∘ₗ ι.adjoint = (Q * T * Q -
        Q' * R' * Q') - (Q - Q') by rw [subtype_comp_closedProjTowerSubspaceRep_lampGenT_inv
        hclosed hQ hPQ hRQ x, hQRQ]; abel) ▸
      hsNorm_sub_sq_le_two (X := Q * T * Q - Q' * R' * Q') (Y := Q - Q')
    have h2 : LinearMap.hsNorm (Q - Q') ^ 2 ≤ (j : ℝ) * δ₁ := hsupp_diff ▸ hclose.sum_hsNorm_sq_le
    dsimp only [Q, Q', ι] at htri h2
    nlinarith only [htri, hclose.hsNorm_supp_mul_sq_le, h2,
      show (j : ℝ) ≤ (j : ℝ) ^ 2 by nlinarith only [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj],
      hτ.nonneg_left, hδ₂]

/-- Rounding a long approximate projection tower ($h_k \ge t$) coming from `jointShiftPVM`
to a unitary lamplighter representation on the range of the tower support projection. -/
theorem exists_subspaceRep_of_long_tower {M t K : ℕ}
    {B : symmWindow M → (H →ₗ[ℂ] H)} (hB_sa : ∀ i, IsSelfAdjoint (B i))
    (hB_sq : ∀ i, B i ^ 2 = 1) (hB_comm : ∀ i j, Commute (B i) (B j))
    {T : H →ₗ[ℂ] H} (hT : T ∈ unitary (H →ₗ[ℂ] H))
    {b : Fin K → Set (ℤ → Bool)} {h : Fin K → ℕ}
    (ht : 1 ≤ t) (htow : ∀ k : Fin K, IsClopenTower cantorShift (b k) (h k))
    (hdef : ∀ (k : Fin K) (i : ℕ), i < h k →
      IsWindowDefined M ((cantorShift ^ (i : ℤ)) '' b k))
    (hproj : ∀ k : Fin K,
      ∃ x₀ : symmWindow (max (h k) t) → Bool, windowProj (max (h k) t) '' (b k) = {x₀})
    (k : Fin K) (hk_long : t ≤ h k) :
    let E := jointShiftPVM B hB_sa hB_sq hB_comm
    let P : Fin (h k) → (H →ₗ[ℂ] H) := fun i ↦
      pvmLin E ((cantorShift ^ (i.1 : ℤ)) '' b k)
        (measurableSet_cantorShift_zpow_image (htow k).1 (i.1 : ℤ))
    let Q := projTowerSupp P
    let ι := (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap
    let δ₁ := towerStepDefect E T b h (fun k ↦ (htow k).1) k
    ∃ (δ₂ : ℝ) (ρ : SimpleGraph.LamplighterGroup →*
        unitary (_root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q)),
      0 ≤ δ₂ ∧ IsApproxClosedProjTower δ₁ δ₂ P T ∧
      δ₂ ≤ 4 * ((LinearMap.normTrace Q).re / (t : ℝ) + (h k : ℝ) * δ₁) ∧
      LinearMap.hsNorm (Q * B ⟨0, zero_mem_symmWindow M⟩ * Q -
        ι ∘ₗ (ρ lampGenA : _) ∘ₗ ι.adjoint) ^ 2 ≤ 4 * (h k : ℝ) * δ₁ ∧
      LinearMap.hsNorm (Q * T * Q - ι ∘ₗ (ρ lampGenT⁻¹ : _) ∘ₗ ι.adjoint) ^ 2 ≤
        650 * ((h k : ℝ) ^ 2 * δ₁ + (LinearMap.normTrace Q).re / (t : ℝ)) := by
  classical
  let E := jointShiftPVM B hB_sa hB_sq hB_comm
  let P : Fin (h k) → (H →ₗ[ℂ] H) := fun i ↦ pvmLin E ((cantorShift ^ (i.1 : ℤ)) '' b k)
    (measurableSet_cantorShift_zpow_image (htow k).1 (i.1 : ℤ))
  let Q := projTowerSupp P; let δ₁ := towerStepDefect E T b h (fun k ↦ (htow k).1) k
  have hj : 1 ≤ h k := ht.trans hk_long; have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hP_proj : ∀ i, IsStarProjection (P i) := fun _ ↦ isStarProjection_pvmLin E _
  let δw := LinearMap.hsNorm (star T * P ⟨h k - 1, Nat.sub_lt hj Nat.one_pos⟩ * T - P ⟨0, hj⟩) ^ 2
  have hτ_raw : IsApproxClosedProjTower δ₁ δw P T := isApproxClosedProjTower_iff.mpr ⟨hP_proj,
    fun _ _ hne ↦ pvmLin_mul_eq_zero_of_disjoint E _ _ ((htow k).2 hne), hT,
    sum_pred_towerStepDefect_le E T b h (fun m ↦ (htow m).1) k, fun _ ↦ le_rfl⟩
  have htr_Q_nn :=
    LinearMap.re_normTrace_nonneg_of_isStarProjection hτ_raw.isStarProjection_projTowerSupp
  have htr_i (i : Fin (h k)) :
      (LinearMap.normTrace (P i)).re ≤ (LinearMap.normTrace Q).re / (t : ℝ) + (h k : ℝ) * δ₁ := by
    have hdiv := div_le_div_of_nonneg_left htr_Q_nn ht_pos ((Nat.cast_le (α := ℝ)).mpr hk_long)
    have hi := hτ_raw.re_normTrace_apply_le hj i; dsimp only [Q] at hdiv ⊢; linarith only [hi, hdiv]
  have hwrap : δw ≤ 4 * ((LinearMap.normTrace Q).re / (t : ℝ) + (h k : ℝ) * δ₁) := by
    have htri : δw ≤ 2 * LinearMap.hsNorm (star T *
        P ⟨h k - 1, Nat.sub_lt hj Nat.one_pos⟩ * T) ^ 2 + 2 * LinearMap.hsNorm (P ⟨0, hj⟩) ^ 2 :=
      hsNorm_sub_sq_le_two
    rw [LinearMap.hsNorm_mul_right_of_mem_unitary hT, LinearMap.hsNorm_mul_left_of_mem_unitary
      (Unitary.star_mem hT), LinearMap.hsNorm_sq_of_isStarProjection (hP_proj _),
      LinearMap.hsNorm_sq_of_isStarProjection (hP_proj _)] at htri
    linarith only [htri, htr_i ⟨h k - 1, Nat.sub_lt hj Nat.one_pos⟩, htr_i ⟨0, hj⟩]
  let δ₂ := 4 * ((LinearMap.normTrace Q).re / (t : ℝ) + (h k : ℝ) * δ₁)
  have hδ₁_nn := towerStepDefect_nonneg E T b h (fun k ↦ (htow k).1) k
  have hδ₂_nn : 0 ≤ δ₂ := by positivity
  obtain ⟨xTau, hxTau⟩ :=
    exists_boolPattern_mul_pvmLin_eq hB_sa hB_sq hB_comm (fun m ↦ (htow m).1) hdef hproj k
  obtain ⟨ρ, hρA, hρT⟩ := exists_subspaceRep_of_isApproxClosedProjTower hj hδ₂_nn
    (hτ_raw.mono le_rfl hwrap) xTau hxTau
  refine ⟨δ₂, ρ, hδ₂_nn, hτ_raw.mono le_rfl hwrap, le_rfl, hρA, hρT.trans ?_⟩
  have hhk := mul_le_mul_of_nonneg_right (show (h k : ℝ) ≤ (h k : ℝ) ^ 2 by
    nlinarith only [show (1 : ℝ) ≤ (h k : ℝ) from Nat.one_le_cast.mpr hj]) hδ₁_nn
  dsimp [δ₂]; linarith only [hhk, div_nonneg htr_Q_nn ht_pos.le]

/-- Squared Hilbert–Schmidt wrap-around defect for tower `k`:
`‖T^* E_{L^{h_k - 1} b_k} T - E_{b_k}‖_HS^2`. -/
noncomputable def shortTowerWrapDefect (E : TauCeti.ProjValMeasure (ℤ → Bool) H) (T : H →ₗ[ℂ] H)
    {K : ℕ} (b : Fin K → Set (ℤ → Bool)) (h : Fin K → ℕ)
    (hb : ∀ k : Fin K, IsClopen (b k)) (k : Fin K) : ℝ :=
  LinearMap.hsNorm (star T * pvmLin E ((cantorShift ^ ((h k - 1 : ℕ) : ℤ)) '' b k)
    (measurableSet_cantorShift_zpow_image (hb k) ((h k - 1 : ℕ) : ℤ)) * T -
    pvmLin E (b k) (hb k).isOpen.measurableSet) ^ 2

/-- Definitional unfolding of `shortTowerWrapDefect`. -/
lemma shortTowerWrapDefect_def (E : TauCeti.ProjValMeasure (ℤ → Bool) H) (T : H →ₗ[ℂ] H)
    {K : ℕ} (b : Fin K → Set (ℤ → Bool)) (h : Fin K → ℕ)
    (hb : ∀ k : Fin K, IsClopen (b k)) (k : Fin K) :
    shortTowerWrapDefect E T b h hb k = LinearMap.hsNorm
      (star T * pvmLin E ((cantorShift ^ ((h k - 1 : ℕ) : ℤ)) '' b k)
        (measurableSet_cantorShift_zpow_image (hb k) ((h k - 1 : ℕ) : ℤ)) * T -
        pvmLin E (b k) (hb k).isOpen.measurableSet) ^ 2 := by rfl

/-- Nonnegativity of `shortTowerWrapDefect`. -/
lemma shortTowerWrapDefect_nonneg (E : TauCeti.ProjValMeasure (ℤ → Bool) H) (T : H →ₗ[ℂ] H)
    {K : ℕ} (b : Fin K → Set (ℤ → Bool)) (h : Fin K → ℕ)
    (hb : ∀ k : Fin K, IsClopen (b k)) (k : Fin K) :
    0 ≤ shortTowerWrapDefect E T b h hb k := sq_nonneg _

/-- Total short-tower wrap-around defect bound: for short $\delta$-closed towers ($h_k < t$)
whose $R_b$-defined bases satisfy $R_b + t \le M - 1$, the sum of wrap-around defects is at most
$4 \delta + (2 t^2 + 8) \eta$. -/
theorem sum_shortTower_wrapDefect_le [Nontrivial H]
    {E : TauCeti.ProjValMeasure (ℤ → Bool) H} {T : H →ₗ[ℂ] H}
    {M t K R_b : ℕ} {η δ : ℝ} (hδ : 0 ≤ δ) (hE : IsApproxEquivariantPVM cantorShift (M - 1) η T E)
    (hRb : R_b + t ≤ M - 1) {b : Fin K → Set (ℤ → Bool)} {h : Fin K → ℕ}
    (hh1 : ∀ k : Fin K, 1 ≤ h k) (htow : ∀ k : Fin K, IsClopenTower cantorShift (b k) (h k))
    (hdisj : Pairwise fun k₁ k₂ : Fin K ↦
      Disjoint (towerSet cantorShift (b k₁) (h k₁)) (towerSet cantorShift (b k₂) (h k₂)))
    (hb_def : ∀ k : Fin K, IsWindowDefined R_b (b k))
    (hdef : ∀ (k : Fin K) (i : ℕ), i < h k →
      IsWindowDefined (M - 1) ((cantorShift ^ (i : ℤ)) '' b k))
    (hshort : ∀ k : Fin K, h k < t →
      IsDeltaClosedTower cantorShift (pvmTraceMeasure E) δ (b k) (h k)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ h k < t),
        shortTowerWrapDefect E T b h (fun k ↦ (htow k).1) k ≤
      4 * δ + (2 * (t : ℝ) ^ 2 + 8) * η := by
  classical
  let μ := pvmTraceMeasure E; have hμ := hE.isApproxInvariantMeasure
  have : IsProbabilityMeasure μ := hμ.1; have hη := hμ.nonneg
  let S_short := Finset.univ.filter (fun k : Fin K ↦ h k < t); let J := Finset.Ico 1 t
  have hsum_split : ∑ k ∈ S_short, shortTowerWrapDefect E T b h (fun k ↦ (htow k).1) k ≤
      2 * ∑ k ∈ S_short, μ.real (symmDiff ((cantorShift ^ (h k : ℤ)) '' b k) (b k)) +
        2 * ∑ k ∈ S_short, towerStepDefect E T b h (fun k ↦ (htow k).1) k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    let Pq (q : ℤ) := pvmLin E ((cantorShift ^ q) '' b k)
      (measurableSet_cantorShift_zpow_image (htow k).1 q)
    let Eb := pvmLin E (b k) (htow k).1.isOpen.measurableSet
    have htri : shortTowerWrapDefect E T b h (fun k ↦ (htow k).1) k ≤
        2 * LinearMap.hsNorm (star T * Pq ((h k - 1 : ℕ) : ℤ) * T - Pq (h k : ℤ)) ^ 2 +
          2 * LinearMap.hsNorm (Pq (h k : ℤ) - Eb) ^ 2 := by
      rw [shortTowerWrapDefect_def, show star T * Pq ((h k - 1 : ℕ) : ℤ) * T - Eb =
        (star T * Pq ((h k - 1 : ℕ) : ℤ) * T - Pq (h k : ℤ)) + (Pq (h k : ℤ) - Eb) by abel]
      exact hsNorm_add_sq_le_two
    have hk1 := hh1 k
    have hstep_le : LinearMap.hsNorm (star T * Pq ((h k - 1 : ℕ) : ℤ) * T - Pq (h k : ℤ)) ^ 2 ≤
        towerStepDefect E T b h (fun k ↦ (htow k).1) k :=
      le_trans (by dsimp only [Pq]; rw [pvmLin_congr E (congrArg
          (fun q : ℤ ↦ (cantorShift ^ q) '' b k) (by omega : (h k : ℤ) = ((h k - 1 + 1 : ℕ) : ℤ)))
          _ (measurableSet_cantorShift_zpow_image (htow k).1 ((h k - 1 + 1 : ℕ) : ℤ))])
        ((Finset.single_le_sum (f := fun i : Fin (h k) ↦ LinearMap.hsNorm (star T * Pq (i.1 : ℤ) * T
          - Pq ((i.1 + 1 : ℕ) : ℤ)) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ (⟨h k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ : Fin (h k)))).trans_eq
          (towerStepDefect_def E T b h _ k).symm)
    have h_symm := hsNorm_pvmLin_sub_sq E
      (measurableSet_cantorShift_zpow_image (htow k).1 (h k : ℤ)) (htow k).1.isOpen.measurableSet
    linarith only [htri, hstep_le, h_symm]
  have hfib : ∑ k ∈ S_short, μ.real (symmDiff ((cantorShift ^ (h k : ℤ)) '' b k) (b k)) =
      ∑ j ∈ J, ∑ r : {k : Fin K // h k = j},
        μ.real (symmDiff ((cantorShift ^ (j : ℤ)) '' b r.1) (b r.1)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := h) fun k hk ↦
      Finset.mem_Ico.mpr ⟨hh1 k, (Finset.mem_filter.mp hk).2⟩]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show S_short.filter (fun k ↦ h k = j) = Finset.univ.filter (fun k ↦ h k = j) by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_short]
        exact ⟨And.right, fun hkj ↦ ⟨hkj.symm ▸ (Finset.mem_Ico.mp hj).2, hkj⟩⟩,
      Finset.sum_subtype (p := fun k : Fin K ↦ h k = j) _ (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [r.2]
  have hb_sub (k : Fin K) : b k ⊆ towerSet cantorShift (b k) (h k) := fun x hx ↦
    mem_towerSet_iff.mpr ⟨⟨0, hh1 k⟩, ⟨x, hx, by simp⟩⟩
  have hj_bound : ∀ j ∈ J, ∑ r : {k : Fin K // h k = j},
      μ.real (symmDiff ((cantorShift ^ (j : ℤ)) '' b r.1) (b r.1)) ≤
      2 * δ * μ.real (⋃ r : {k : Fin K // h k = j}, b r.1) + (j : ℝ) * η := fun j hj ↦ by
    have hbj_disj : Pairwise fun r₁ r₂ : {k : Fin K // h k = j} ↦ Disjoint (b r₁.1) (b r₂.1) :=
      fun r₁ r₂ hne ↦ (hdisj fun h ↦ hne (Subtype.ext h)).mono (hb_sub r₁.1) (hb_sub r₂.1)
    have hclosed : (1 - δ) * μ.real (⋃ r : {k : Fin K // h k = j}, b r.1) ≤
        ∑ r : {k : Fin K // h k = j}, μ.real (((cantorShift ^ (j : ℤ)) '' b r.1) ∩ b r.1) := by
      rw [measureReal_iUnion_fintype hbj_disj fun r ↦ (hb_def r.1).measurableSet, Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ ↦ by
        have hc := isDeltaClosedTower_iff.mp (hshort r.1 (r.2.symm ▸ (Finset.mem_Ico.mp hj).2))
        rwa [r.2] at hc
    have hqj : (j : ℤ).natAbs + R_b ≤ M - 1 := by
      rw [Int.natAbs_natCast]; have := (Finset.mem_Ico.mp hj).2; omega
    simpa [Int.natAbs_natCast] using hμ.sum_measureReal_symmDiff_zpow_le hqj
      (fun r : {k : Fin K // h k = j} ↦ hb_def r.1) hbj_disj hclosed
  have hBj_sum : ∑ j ∈ J, μ.real (⋃ r : {k : Fin K // h k = j}, b r.1) ≤ 1 :=
    (sum_measureReal_le_measureReal_univ (fun _ _ ↦ MeasurableSet.iUnion fun r ↦
      (hb_def r.1).measurableSet) fun j₁ _ j₂ _ hne ↦ by
        dsimp only [Function.onFun]; rw [disjoint_iUnion_left]; intro r₁
        rw [disjoint_iUnion_right]; intro r₂
        exact (hdisj fun heq ↦ hne (r₁.2.symm.trans ((congrArg h heq).trans r₂.2))).mono
          (hb_sub r₁.1) (hb_sub r₂.1)).trans_eq probReal_univ
  have hj_eta_sum : ∑ j ∈ J, (j : ℝ) * η ≤ (t : ℝ) ^ 2 * η := by
    have hJ : (J.card : ℝ) ≤ t := by
      exact_mod_cast (show J.card ≤ t by dsimp [J]; rw [Nat.card_Ico]; omega)
    have h1 := (Finset.sum_le_sum fun j (hj : j ∈ J) ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).2.le) hη).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
    exact h1.trans ((mul_le_mul_of_nonneg_right hJ (mul_nonneg (Nat.cast_nonneg _) hη)).trans_eq
      (by ring))
  have hs := hfib ▸ Finset.sum_le_sum hj_bound
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hstep_sum := (Finset.sum_le_univ_sum_of_nonneg (s := S_short) fun k ↦
    towerStepDefect_nonneg E T b h (fun k ↦ (htow k).1) k).trans
    (sum_towerStepDefect_le hE htow hdisj hdef)
  linarith only [hsum_split, hs, hj_eta_sum, hstep_sum,
    (mul_le_mul_of_nonneg_left hBj_sum (by positivity : 0 ≤ 2 * δ)).trans_eq (mul_one _)]

/-- Rounding a short approximate projection tower ($h_k < t$) coming from `jointShiftPVM`
to a unitary lamplighter representation on the range of the tower support projection. -/
theorem exists_subspaceRep_of_short_tower {M t K : ℕ}
    {B : symmWindow M → (H →ₗ[ℂ] H)} (hB_sa : ∀ i, IsSelfAdjoint (B i))
    (hB_sq : ∀ i, B i ^ 2 = 1) (hB_comm : ∀ i j, Commute (B i) (B j))
    {T : H →ₗ[ℂ] H} (hT : T ∈ unitary (H →ₗ[ℂ] H))
    {b : Fin K → Set (ℤ → Bool)} {h : Fin K → ℕ}
    (hh1 : ∀ k : Fin K, 1 ≤ h k) (htow : ∀ k : Fin K, IsClopenTower cantorShift (b k) (h k))
    (hdef : ∀ (k : Fin K) (i : ℕ), i < h k →
      IsWindowDefined M ((cantorShift ^ (i : ℤ)) '' b k))
    (hproj : ∀ k : Fin K,
      ∃ x₀ : symmWindow (max (h k) t) → Bool, windowProj (max (h k) t) '' (b k) = {x₀})
    (k : Fin K) :
    let E := jointShiftPVM B hB_sa hB_sq hB_comm
    let P : Fin (h k) → (H →ₗ[ℂ] H) := fun i ↦
      pvmLin E ((cantorShift ^ (i.1 : ℤ)) '' b k)
        (measurableSet_cantorShift_zpow_image (htow k).1 (i.1 : ℤ))
    let Q := projTowerSupp P
    let ι := (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap
    let δ₁ := towerStepDefect E T b h (fun k ↦ (htow k).1) k
    let δ₂ := shortTowerWrapDefect E T b h (fun k ↦ (htow k).1) k
    ∃ ρ : SimpleGraph.LamplighterGroup →*
        unitary (_root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q),
      IsApproxClosedProjTower δ₁ δ₂ P T ∧
      LinearMap.hsNorm (Q * B ⟨0, zero_mem_symmWindow M⟩ * Q -
        ι ∘ₗ (ρ lampGenA : _) ∘ₗ ι.adjoint) ^ 2 ≤ 4 * (h k : ℝ) * δ₁ ∧
      LinearMap.hsNorm (Q * T * Q - ι ∘ₗ (ρ lampGenT⁻¹ : _) ∘ₗ ι.adjoint) ^ 2 ≤
        130 * ((h k : ℝ) ^ 2 * δ₁ + δ₂) := by
  classical
  let E := jointShiftPVM B hB_sa hB_sq hB_comm
  let P : Fin (h k) → (H →ₗ[ℂ] H) := fun i ↦ pvmLin E ((cantorShift ^ (i.1 : ℤ)) '' b k)
    (measurableSet_cantorShift_zpow_image (htow k).1 (i.1 : ℤ))
  have hτ : IsApproxClosedProjTower (towerStepDefect E T b h (fun k ↦ (htow k).1) k)
      (shortTowerWrapDefect E T b h (fun k ↦ (htow k).1) k) P T :=
    isApproxClosedProjTower_iff.mpr ⟨fun _ ↦ isStarProjection_pvmLin E _, fun _ _ hne ↦
      pvmLin_mul_eq_zero_of_disjoint E _ _ ((htow k).2 hne), hT,
      sum_pred_towerStepDefect_le E T b h (fun m ↦ (htow m).1) k, fun _ ↦ by
        dsimp only [P]; rw [shortTowerWrapDefect_def, pvmLin_congr E
          (by ext x; simp : (cantorShift ^ ((0 : ℕ) : ℤ)) '' b k = b k) _
          (htow k).1.isOpen.measurableSet]⟩
  obtain ⟨xTau, hxTau⟩ :=
    exists_boolPattern_mul_pvmLin_eq hB_sa hB_sq hB_comm (fun m ↦ (htow m).1) hdef hproj k
  obtain ⟨ρ, hρA, hρT⟩ := exists_subspaceRep_of_isApproxClosedProjTower (hh1 k)
    (shortTowerWrapDefect_nonneg E T b h (fun k ↦ (htow k).1) k) hτ xTau hxTau
  exact ⟨ρ, hτ, hρA, hρT⟩

end SubspaceRepresentations

section DirectSumAssembly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private abbrev SubEnd (Q : H →ₗ[ℂ] H) := _root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q

private noncomputable def blockLift (Q : H →ₗ[ℂ] H) (X : SubEnd Q) : H →ₗ[ℂ] H :=
  (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ X ∘ₗ
    (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint

private lemma blockLift_one {Q : H →ₗ[ℂ] H} (hQ : IsStarProjection Q) :
    blockLift Q (1 : SubEnd Q) = Q := by
  have := FiniteDimensional.completeSpace ℂ H
  let F := _root_.LinearMap.range Q; let ιF := F.subtypeₗᵢ.toLinearMap
  dsimp [blockLift]; rw [Module.End.one_eq_id, _root_.LinearMap.id_comp]
  exact _root_.LinearMap.IsStarProjection.ext ((isStarProjection_iff _).mpr ⟨_root_.LinearMap.ext
      fun v ↦ congrArg ιF (DFunLike.congr_fun F.subtypeₗᵢ.adjoint_comp_self' (ιF.adjoint v)),
    by rw [IsSelfAdjoint, _root_.LinearMap.star_eq_adjoint, _root_.LinearMap.adjoint_comp,
      _root_.LinearMap.adjoint_adjoint]⟩) hQ
    (by rw [_root_.LinearMap.range_self_comp_adjoint]; exact F.range_subtype)

private lemma blockLift_mul (Q : H →ₗ[ℂ] H) (X Y : SubEnd Q) :
    blockLift Q X * blockLift Q Y = blockLift Q (X * Y) := by
  have := FiniteDimensional.completeSpace ℂ H
  let ι := (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap
  exact _root_.LinearMap.ext fun v ↦ congrArg ι (congrArg X (DFunLike.congr_fun
    (_root_.LinearMap.range Q).subtypeₗᵢ.adjoint_comp_self' (Y (ι.adjoint v))))

private lemma blockLift_star (Q : H →ₗ[ℂ] H) (X : SubEnd Q) :
    star (blockLift Q X) = blockLift Q (star X) := by
  have := FiniteDimensional.completeSpace ℂ H; dsimp [blockLift]
  simp only [_root_.LinearMap.star_eq_adjoint, _root_.LinearMap.adjoint_comp,
    _root_.LinearMap.adjoint_adjoint, _root_.LinearMap.comp_assoc]

private lemma proj_mul_blockLift {Q : H →ₗ[ℂ] H} (hQ : IsStarProjection Q) (X : SubEnd Q) :
    Q * blockLift Q X = blockLift Q X :=
  (congr_arg (· * blockLift Q X) (blockLift_one hQ)).symm.trans (by rw [blockLift_mul, one_mul])

private lemma blockLift_mul_proj {Q : H →ₗ[ℂ] H} (hQ : IsStarProjection Q) (X : SubEnd Q) :
    blockLift Q X * Q = blockLift Q X :=
  (congr_arg (blockLift Q X * ·) (blockLift_one hQ)).symm.trans (by rw [blockLift_mul, mul_one])

private noncomputable def directSumOp {K : ℕ} (Q : Fin K → (H →ₗ[ℂ] H)) (Pe : H →ₗ[ℂ] H)
    (X : ∀ k : Fin K, SubEnd (Q k)) : H →ₗ[ℂ] H :=
  (∑ k : Fin K, blockLift (Q k) (X k)) + Pe

private lemma star_proj_mul_eq_zero {A B : H →ₗ[ℂ] H}
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : A * B = 0) : B * A = 0 := by
  simpa [star_mul, hA.isSelfAdjoint.star_eq, hB.isSelfAdjoint.star_eq] using congr_arg star hAB

private lemma mul_directSumOp {K : ℕ} {Q : Fin K → (H →ₗ[ℂ] H)} {Pe : H →ₗ[ℂ] H}
    (hQ : ∀ k : Fin K, IsStarProjection (Q k)) (hPe : IsStarProjection Pe)
    (hQQ : Pairwise fun k₁ k₂ : Fin K ↦ Q k₁ * Q k₂ = 0) (hQPe : ∀ k : Fin K, Q k * Pe = 0)
    (X : ∀ k : Fin K, SubEnd (Q k)) :
    (∀ k : Fin K, Q k * directSumOp Q Pe X = blockLift (Q k) (X k)) ∧
      Pe * directSumOp Q Pe X = Pe :=
  ⟨fun k ↦ by
    rw [directSumOp, mul_add, Finset.mul_sum, hQPe k, add_zero, Finset.sum_eq_single k]
    exacts [proj_mul_blockLift (hQ k) (X k), fun m _ hmk ↦ by
      rw [← proj_mul_blockLift (hQ m) (X m), ← mul_assoc, hQQ hmk.symm, zero_mul],
      fun h ↦ absurd (Finset.mem_univ k) h],
  by
    rw [directSumOp, mul_add, Finset.mul_sum, hPe.isIdempotentElem.eq, Finset.sum_eq_zero,
      zero_add]
    exact fun m _ ↦ by rw [← proj_mul_blockLift (hQ m) (X m), ← mul_assoc,
      star_proj_mul_eq_zero (hQ m) hPe (hQPe m), zero_mul]⟩

private lemma directSumOp_mul {K : ℕ} {Q : Fin K → (H →ₗ[ℂ] H)} {Pe : H →ₗ[ℂ] H}
    (hQ : ∀ k : Fin K, IsStarProjection (Q k)) (hPe : IsStarProjection Pe)
    (hQQ : Pairwise fun k₁ k₂ : Fin K ↦ Q k₁ * Q k₂ = 0) (hQPe : ∀ k : Fin K, Q k * Pe = 0)
    (X Y : ∀ k : Fin K, SubEnd (Q k)) :
    directSumOp Q Pe X * directSumOp Q Pe Y = directSumOp Q Pe (fun k ↦ X k * Y k) := by
  obtain ⟨hQmul, hPemul⟩ := mul_directSumOp hQ hPe hQQ hQPe Y
  change ((∑ k : Fin K, blockLift (Q k) (X k)) + Pe) * directSumOp Q Pe Y =
    (∑ k : Fin K, blockLift (Q k) (X k * Y k)) + Pe
  rw [add_mul, Finset.sum_mul, hPemul]
  exact congrArg (· + Pe) (Finset.sum_congr rfl fun k _ ↦ by
    rw [← blockLift_mul_proj (hQ k) (X k), mul_assoc, hQmul k, blockLift_mul])

/-- Orthogonal direct-sum unitary representation of `SimpleGraph.LamplighterGroup` on `H`
built from subspace representations on pairwise orthogonal projections `Q k` together with the
identity action on the residual projection `Pe`. -/
noncomputable def directSumTowerRep {K : ℕ} {Q : Fin K → (H →ₗ[ℂ] H)} {Pe : H →ₗ[ℂ] H}
    (hQ : ∀ k : Fin K, IsStarProjection (Q k)) (hPe : IsStarProjection Pe)
    (hQQ : Pairwise fun k₁ k₂ : Fin K ↦ Q k₁ * Q k₂ = 0) (hQPe : ∀ k : Fin K, Q k * Pe = 0)
    (hsum : (∑ k : Fin K, Q k) + Pe = 1)
    (ρ : ∀ k : Fin K, SimpleGraph.LamplighterGroup →*
      unitary (_root_.LinearMap.range (Q k) →ₗ[ℂ] _root_.LinearMap.range (Q k))) :
    SimpleGraph.LamplighterGroup →* unitary (H →ₗ[ℂ] H) where
  toFun g := ⟨directSumOp Q Pe (fun k ↦ (ρ k g : _)), by
    have hone : directSumOp Q Pe (fun _ ↦ 1) = 1 := by
      simpa [directSumOp, blockLift_one (hQ _)] using hsum
    rw [Unitary.mem_iff, show star (directSumOp Q Pe fun k ↦ (ρ k g : _)) = directSumOp Q Pe
        (fun k ↦ star (ρ k g : _)) by simp only [directSumOp, star_add, star_sum,
        hPe.isSelfAdjoint.star_eq, blockLift_star], directSumOp_mul hQ hPe hQQ hQPe,
      directSumOp_mul hQ hPe hQQ hQPe]
    exact ⟨by simp_rw [Unitary.star_mul_self_of_mem (ρ _ g).2]; exact hone,
      by simp_rw [Unitary.mul_star_self_of_mem (ρ _ g).2]; exact hone⟩⟩
  map_one' := Subtype.ext (by simpa [directSumOp, blockLift_one (hQ _)] using hsum)
  map_mul' _ _ := Subtype.ext (by
    simp only [Submonoid.coe_mul, directSumOp_mul hQ hPe hQQ hQPe, map_mul])

/-- Definitional unfolding of `directSumTowerRep`. -/
lemma directSumTowerRep_def {K : ℕ} {Q : Fin K → (H →ₗ[ℂ] H)} {Pe : H →ₗ[ℂ] H}
    (hQ : ∀ k : Fin K, IsStarProjection (Q k)) (hPe : IsStarProjection Pe)
    (hQQ : Pairwise fun k₁ k₂ : Fin K ↦ Q k₁ * Q k₂ = 0) (hQPe : ∀ k : Fin K, Q k * Pe = 0)
    (hsum : (∑ k : Fin K, Q k) + Pe = 1)
    (ρ : ∀ k : Fin K, SimpleGraph.LamplighterGroup →*
      unitary (_root_.LinearMap.range (Q k) →ₗ[ℂ] _root_.LinearMap.range (Q k)))
    (g : SimpleGraph.LamplighterGroup) :
    (directSumTowerRep hQ hPe hQQ hQPe hsum ρ g : H →ₗ[ℂ] H) =
      (∑ k : Fin K, (_root_.LinearMap.range (Q k)).subtypeₗᵢ.toLinearMap ∘ₗ
        (ρ k g : _root_.LinearMap.range (Q k) →ₗ[ℂ] _root_.LinearMap.range (Q k)) ∘ₗ
        (_root_.LinearMap.range (Q k)).subtypeₗᵢ.toLinearMap.adjoint) + Pe := by rfl

/-- Coercion of `directSumTowerRep` evaluated at `g : SimpleGraph.LamplighterGroup`. -/
@[simp] theorem coe_directSumTowerRep_apply {K : ℕ} {Q : Fin K → (H →ₗ[ℂ] H)} {Pe : H →ₗ[ℂ] H}
    (hQ : ∀ k : Fin K, IsStarProjection (Q k)) (hPe : IsStarProjection Pe)
    (hQQ : Pairwise fun k₁ k₂ : Fin K ↦ Q k₁ * Q k₂ = 0) (hQPe : ∀ k : Fin K, Q k * Pe = 0)
    (hsum : (∑ k : Fin K, Q k) + Pe = 1)
    (ρ : ∀ k : Fin K, SimpleGraph.LamplighterGroup →*
      unitary (_root_.LinearMap.range (Q k) →ₗ[ℂ] _root_.LinearMap.range (Q k)))
    (g : SimpleGraph.LamplighterGroup) :
    (directSumTowerRep hQ hPe hQQ hQPe hsum ρ g : H →ₗ[ℂ] H) =
      (∑ k : Fin K, (_root_.LinearMap.range (Q k)).subtypeₗᵢ.toLinearMap ∘ₗ
        (ρ k g : _root_.LinearMap.range (Q k) →ₗ[ℂ] _root_.LinearMap.range (Q k)) ∘ₗ
        (_root_.LinearMap.range (Q k)).subtypeₗᵢ.toLinearMap.adjoint) + Pe := by rfl

private lemma directSumTowerRep_sub_hsNorm_sq_le {K : ℕ}
    {Q : Fin K → (H →ₗ[ℂ] H)} {Pe U : H →ₗ[ℂ] H}
    (hQ : ∀ k : Fin K, IsStarProjection (Q k)) (hPe : IsStarProjection Pe)
    (hQQ : Pairwise fun k₁ k₂ : Fin K ↦ Q k₁ * Q k₂ = 0) (hQPe : ∀ k : Fin K, Q k * Pe = 0)
    (hsum : (∑ k : Fin K, Q k) + Pe = 1)
    (ρ : ∀ k : Fin K, SimpleGraph.LamplighterGroup →* unitary (SubEnd (Q k)))
    (g : SimpleGraph.LamplighterGroup) (hU : U ∈ unitary (H →ₗ[ℂ] H)) {εD εC : Fin K → ℝ}
    (hD_k : ∀ k : Fin K,
      LinearMap.hsNorm (Q k * U * Q k - blockLift (Q k) (ρ k g : _)) ^ 2 ≤ εD k)
    (hC_k : ∀ k : Fin K, LinearMap.hsNorm (Q k * U - U * Q k) ^ 2 ≤ εC k) :
    LinearMap.hsNorm (U - (directSumTowerRep hQ hPe hQQ hQPe hsum ρ g : H →ₗ[ℂ] H)) ^ 2 ≤
      (∑ k : Fin K, εD k) + 2 * (∑ k : Fin K, εC k) + 4 * (LinearMap.normTrace Pe).re := by
  let S : H →ₗ[ℂ] H := directSumTowerRep hQ hPe hQQ hQPe hsum ρ g
  have hPeQ (k) : Pe * Q k = 0 := star_proj_mul_eq_zero (hQ k) hPe (hQPe k)
  obtain ⟨hQS, hPeS⟩ := mul_directSumOp hQ hPe hQQ hQPe (fun k ↦ (ρ k g : _))
  have hS_eq : S = directSumOp Q Pe (fun k ↦ (ρ k g : _)) := rfl
  let Proj : Fin K ⊕ Unit → (H →ₗ[ℂ] H) := Sum.elim Q (fun _ ↦ Pe)
  have hProj_orth : Pairwise fun i j ↦ Proj i * Proj j = 0 := by
    rintro (k₁ | ⟨⟩) (k₂ | ⟨⟩) hne; exacts [hQQ fun h ↦ hne (congrArg Sum.inl h), hQPe k₁,
      hPeQ k₂, absurd rfl hne]
  have hProj_sum : ∑ i, Proj i = 1 := by simpa [Fintype.sum_sum_type, Proj] using hsum
  rw [LinearMap.hsNorm_sq_eq_sum_sum_block Finset.univ Finset.univ (fun i _ ↦ Sum.rec hQ
      (fun _ ↦ hPe) i) (fun _ _ _ _ hne ↦ hProj_orth hne) hProj_sum
    (fun i _ ↦ Sum.rec hQ (fun _ ↦ hPe) i) (fun _ _ _ _ hne ↦ hProj_orth hne) hProj_sum (U - S)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Proj, Sum.elim_inl,
    Sum.elim_inr, add_assoc]
  have hk_row (k : Fin K) : (∑ k' : Fin K, LinearMap.hsNorm (Q k * (U - S) * Q k') ^ 2) +
      LinearMap.hsNorm (Q k * (U - S) * Pe) ^ 2 ≤ εD k + εC k := by
    let Prem : {k' : Fin K // k' ≠ k} ⊕ Unit → (H →ₗ[ℂ] H) :=
      Sum.elim (fun k' ↦ Q k'.1) (fun _ ↦ Pe)
    have hpyth := LinearMap.hsNorm_mul_sum_proj_sq Finset.univ (P := Prem)
      (fun i _ ↦ Sum.rec (fun k' ↦ hQ k'.1) (fun _ ↦ hPe) i) (fun i _ j _ hne ↦ by
        rcases i with k₁ | ⟨⟩ <;> rcases j with k₂ | ⟨⟩; exacts [hQQ fun h ↦
          hne (congrArg Sum.inl (Subtype.ext h)), hQPe k₁.1, hPeQ k₂.1, absurd rfl hne]) (Q k * U)
    rw [show ∑ i, Prem i = 1 - Q k by
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Prem,
        Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_subtype (Finset.univ.erase k) (fun _ ↦ by simp) Q,
        eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ Q (Finset.mem_univ k)), ← hsum]
      abel] at hpyth
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Prem, Sum.elim_inl,
      Sum.elim_inr] at hpyth
    have hrow_split : ∑ k' : Fin K, LinearMap.hsNorm (Q k * (U - S) * Q k') ^ 2 =
        LinearMap.hsNorm (Q k * (U - S) * Q k) ^ 2 +
          ∑ k' : {k' : Fin K // k' ≠ k}, LinearMap.hsNorm (Q k * U * Q k'.1) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; congr 1
      refine (Finset.sum_congr rfl fun k' hk' ↦ ?_).trans (Finset.sum_subtype
        (Finset.univ.erase k) (fun _ ↦ by simp) (fun k' ↦ LinearMap.hsNorm (Q k * U * Q k') ^ 2))
      rw [mul_sub, sub_mul, hS_eq, hQS k, ← blockLift_mul_proj (hQ k), mul_assoc (blockLift _ _),
        hQQ (Finset.ne_of_mem_erase hk').symm, mul_zero, sub_zero]
    have hrem_le : LinearMap.hsNorm (Q k * U * (1 - Q k)) ^ 2 ≤ εC k := by
      rw [show Q k * U * (1 - Q k) = Q k * (Q k * U - U * Q k) by rw [mul_sub, mul_one, mul_sub,
        ← mul_assoc (Q k) (Q k), (hQ k).isIdempotentElem.eq, mul_assoc]]
      exact (pow_le_pow_left₀ (LinearMap.hsNorm_nonneg _)
        (LinearMap.hsNorm_mul_left_le_of_isStarProjection (hQ k) _) 2).trans (hC_k k)
    have hdiag_k : LinearMap.hsNorm (Q k * (U - S) * Q k) ^ 2 ≤ εD k := by
      rw [mul_sub, sub_mul, hS_eq, hQS k, blockLift_mul_proj (hQ k)]; exact hD_k k
    rw [show Q k * (U - S) * Pe = Q k * U * Pe by rw [mul_sub, sub_mul, hS_eq, hQS k,
      ← blockLift_mul_proj (hQ k), mul_assoc (blockLift _ _) (Q k) Pe, hQPe k, mul_zero, sub_zero]]
    linarith only [hpyth, hrow_split, hdiag_k, hrem_le]
  have hPek : ∑ k : Fin K, LinearMap.hsNorm (Pe * (U - S) * Q k) ^ 2 ≤ ∑ k : Fin K, εC k :=
    Finset.sum_le_sum fun k _ ↦ by
      rw [show Pe * (U - S) * Q k = Pe * ((U * Q k - Q k * U) * Q k) by
        rw [mul_sub, sub_mul, hS_eq, hPeS, hPeQ k, sub_zero, sub_mul, mul_sub,
          mul_assoc U (Q k) (Q k), (hQ k).isIdempotentElem.eq, ← mul_assoc Pe U (Q k),
          ← mul_assoc Pe (Q k * U) (Q k), ← mul_assoc Pe (Q k) U, hPeQ k, zero_mul, zero_mul,
          sub_zero]]
      exact (pow_le_pow_left₀ (LinearMap.hsNorm_nonneg _)
        ((LinearMap.hsNorm_mul_left_le_of_isStarProjection hPe _).trans
          (LinearMap.hsNorm_mul_right_le_of_isStarProjection (hQ k) _)) 2).trans
        (by rw [LinearMap.hsNorm_sub_comm]; exact hC_k k)
  have hPePe : LinearMap.hsNorm (Pe * (U - S) * Pe) ^ 2 ≤ 4 * (LinearMap.normTrace Pe).re := by
    rw [mul_sub, sub_mul, hS_eq, hPeS, hPe.isIdempotentElem.eq]
    have htri := hsNorm_sub_sq_le_two (X := Pe * U * Pe) (Y := Pe)
    have h2 := pow_le_pow_left₀ (LinearMap.hsNorm_nonneg _)
      ((LinearMap.hsNorm_mul_right_le_of_isStarProjection hPe (Pe * U)).trans_eq
        (LinearMap.hsNorm_mul_right_of_mem_unitary hU Pe)) 2
    rw [LinearMap.hsNorm_sq_of_isStarProjection hPe] at htri h2; linarith only [htri, h2]
  linarith only [(Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hk_row k).trans_eq
    Finset.sum_add_distrib, hPek, hPePe]

end DirectSumAssembly

section TheoremMain

universe u

private lemma iteratedLog_le_self (N : ℕ) : Nat.iteratedLog N ≤ N := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ 2
    · rw [Nat.iteratedLog_of_le_two hn]; exact Nat.zero_le _
    · have hgt : 2 < n := not_le.mp hn
      rw [Nat.iteratedLog_of_gt_two hgt]
      have hlt := Nat.ceil_log_lt_self hgt; have := ih _ hlt; omega

private lemma tower_params_bounds {C₀ : ℕ} (hC₀ : 0 < C₀) {C₁ C_err : ℝ}
    (hC₁ : 0 < C₁) (hC_err : 0 < C_err) :
    ∃ C c K_err c₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < K_err ∧ 0 < c₀ ∧ 101000 + 8 * C_err ≤ K_err ∧
      ∀ {κ : ℝ}, 0 < κ → κ < 2 → ∀ {M : ℕ}, ⌈C * κ ^ (-21 : ℝ)⌉₊ ≤ M →
        ∀ {ε : ℝ}, ε ≤ c * κ ^ 7 / (M : ℝ) ^ 2 →
          let t : ℕ := ⌈(1316 : ℝ) * κ ^ (-2 : ℝ)⌉₊; let υ : ℝ := c₀ * κ ^ 14
          let ℓ₀ : ℕ := ⌈C₁ * (t : ℝ) * Real.log (1 / υ) / υ⌉₊
          let M₀ : ℕ := C₀ * t * (t * ℓ₀ + t ^ 3 + t * Nat.iteratedLog (ℓ₀ + 2))
          1 ≤ t ∧ (t : ℝ) ≤ 1320 * κ ^ (-2 : ℝ) ∧ M₀ + 1 ≤ M ∧ 0 < υ ∧ υ ≤ 1 / 2 ∧
            (0 ≤ ε → 102400 * (M : ℝ) ^ 4 * ε ^ 2 ≤ υ) ∧
            658 / (t : ℝ) + K_err * (t : ℝ) ^ 6 * (3 * υ) ≤ κ ^ 2 := by
  let K_err : ℝ := 101000 + 8 * C_err; let c₀ : ℝ := (6 * K_err * (1320 : ℝ) ^ 6)⁻¹
  let K_log : ℝ := 2 * c₀⁻¹ + 14; let K_ℓ : ℝ := C₁ * 1320 * K_log / c₀ + (2 : ℝ) ^ 17
  let K_in : ℝ := 1320 * K_ℓ + (1320 : ℝ) ^ 3 * (2 : ℝ) ^ 13 + 1320 * (K_ℓ + 2 * (2 : ℝ) ^ 17)
  let C : ℝ := (C₀ : ℝ) * 1320 * K_in + (2 : ℝ) ^ 21; let c : ℝ := Real.sqrt (c₀ / 102400)
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_half : c₀ * (2 : ℝ) ^ 14 ≤ 1 / 2 := by
    rw [show c₀ * (2 : ℝ) ^ 14 = (2 : ℝ) ^ 14 / (6 * K_err * (1320 : ℝ) ^ 6) by dsimp [c₀]; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [show (101000 : ℝ) ≤ K_err by dsimp [K_err]; linarith only [hC_err]]
  refine ⟨C, c, K_err, c₀, by positivity, by positivity, by positivity, hc₀_pos, le_rfl, ?_⟩
  intro κ hκ hκ2 M hM ε hε t υ ℓ₀ M₀
  let z : ℝ := κ⁻¹; have hz_pos : 0 < z := inv_pos.mpr hκ
  have hz_two : 1 ≤ 2 * z := by
    linarith only [(one_div_le_one_div_of_le hκ hκ2.le).trans_eq (one_div κ)]
  have hz_pow (n : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ n * z ^ n :=
    (one_le_pow₀ hz_two).trans_eq (mul_pow _ _ _)
  have hrpow (n : ℕ) : κ ^ (-(n : ℝ)) = z ^ n := by
    rw [Real.rpow_neg hκ.le, Real.rpow_natCast, inv_pow]
  have hκ_rpow2 : κ ^ (-2 : ℝ) = z ^ 2 := by simpa using hrpow 2
  have hκz : κ = z⁻¹ := (inv_inv κ).symm
  have ht_ge : 1316 * z ^ 2 ≤ (t : ℝ) := by dsimp [t]; rw [hκ_rpow2]; exact Nat.le_ceil _
  have ht_le : (t : ℝ) ≤ 1320 * z ^ 2 := by
    have hlt : (t : ℝ) < 1316 * z ^ 2 + 1 := by
      dsimp [t]; rw [hκ_rpow2]; exact Nat.ceil_lt_add_one (by positivity)
    nlinarith only [hlt, hz_pow 2]
  have hυ_pos : 0 < υ := by positivity
  have hυ_half : υ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ.le hκ2.le 14) hc₀_pos.le).trans hc₀_half
  have hυ_eq : υ = c₀ * (z ^ 14)⁻¹ := by dsimp [υ]; rw [hκz, inv_pow]
  have hlog_le : Real.log (1 / υ) ≤ K_log * z := by
    rw [show 1 / υ = c₀⁻¹ * z ^ 14 by dsimp [υ, z]; ring,
      Real.log_mul (inv_ne_zero hc₀_pos.ne') (pow_ne_zero 14 hz_pos.ne'), Real.log_pow]
    nlinarith only [Real.log_le_sub_one_of_pos (inv_pos.mpr hc₀_pos),
      Real.log_le_sub_one_of_pos hz_pos,
      le_mul_of_one_le_right (inv_nonneg.mpr hc₀_pos.le) hz_two,
      show K_log = 2 * c₀⁻¹ + 14 from rfl]
  have hlog_nn : 0 ≤ Real.log (1 / υ) :=
    Real.log_nonneg (by rw [one_le_div hυ_pos]; linarith only [hυ_half])
  have hℓ₀_le : (ℓ₀ : ℝ) ≤ K_ℓ * z ^ 17 := by
    have hnum : C₁ * (t : ℝ) * Real.log (1 / υ) / υ ≤ (C₁ * 1320 * K_log / c₀) * z ^ 17 :=
      (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ht_le hC₁.le) hlog_le
        hlog_nn (by positivity)) hυ_pos.le).trans_eq
        (by rw [hυ_eq, div_mul_eq_div_div, div_inv_eq_mul]; ring)
    have hdiv_nn : 0 ≤ C₁ * (t : ℝ) * Real.log (1 / υ) / υ :=
      div_nonneg (mul_nonneg (mul_nonneg hC₁.le (Nat.cast_nonneg _)) hlog_nn) hυ_pos.le
    nlinarith only [Nat.ceil_lt_add_one hdiv_nn, hnum, hz_pow 17,
      show K_ℓ = C₁ * 1320 * K_log / c₀ + (2 : ℝ) ^ 17 from rfl]
  have hM₀_le : (M₀ : ℝ) + 1 ≤ C * z ^ 21 := by
    have hit : (Nat.iteratedLog (ℓ₀ + 2) : ℝ) ≤ (K_ℓ + 2 * (2 : ℝ) ^ 17) * z ^ 17 := by
      have h1 : (Nat.iteratedLog (ℓ₀ + 2) : ℝ) ≤ (ℓ₀ : ℝ) + 2 := by
        exact_mod_cast iteratedLog_le_self (ℓ₀ + 2)
      nlinarith only [h1, hℓ₀_le, hz_pow 17]
    have htℓ := (mul_le_mul ht_le hℓ₀_le (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by ring : 1320 * z ^ 2 * (K_ℓ * z ^ 17) = 1320 * K_ℓ * z ^ 19)
    have ht3 : (t : ℝ) ^ 3 ≤ (1320 : ℝ) ^ 3 * (2 : ℝ) ^ 13 * z ^ 19 :=
      (le_mul_of_one_le_right (by positivity) (hz_pow 13)).trans ((mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le 3) (by positivity)).trans_eq (by ring))
    have htit := (mul_le_mul ht_le hit (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by ring : 1320 * z ^ 2 * ((K_ℓ + 2 * (2 : ℝ) ^ 17) * z ^ 17) =
        1320 * (K_ℓ + 2 * (2 : ℝ) ^ 17) * z ^ 19)
    have hM₀' := (show (M₀ : ℝ) = (C₀ : ℝ) * (t : ℝ) * ((t : ℝ) * (ℓ₀ : ℝ) + (t : ℝ) ^ 3 +
        (t : ℝ) * (Nat.iteratedLog (ℓ₀ + 2) : ℝ)) by dsimp [M₀]; push_cast; ring) ▸
      (mul_le_mul (mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg _)) (show (t : ℝ) * (ℓ₀ : ℝ) +
        (t : ℝ) ^ 3 + (t : ℝ) * (Nat.iteratedLog (ℓ₀ + 2) : ℝ) ≤ K_in * z ^ 19 by
          dsimp [K_in]; linarith only [htℓ, ht3, htit]) (by positivity) (by positivity)).trans_eq
      (by ring : (C₀ : ℝ) * (1320 * z ^ 2) * (K_in * z ^ 19) = (C₀ : ℝ) * 1320 * K_in * z ^ 21)
    dsimp [C]; linarith only [hM₀', hz_pow 21]
  have hM₀_lt : M₀ + 1 ≤ M := Nat.cast_le.mp (by push_cast; exact hM₀_le.trans ((by
    simpa using hrpow 21 : κ ^ (-21 : ℝ) = z ^ 21) ▸
      (Nat.le_ceil _).trans (by exact_mod_cast hM)))
  refine ⟨Nat.ceil_pos.mpr (by rw [hκ_rpow2]; positivity), hκ_rpow2 ▸ ht_le, hM₀_lt,
    hυ_pos, hυ_half, fun hε0 ↦ ?_, ?_⟩
  · have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc 102400 * (M : ℝ) ^ 4 * ε ^ 2
        ≤ 102400 * (M : ℝ) ^ 4 * (c * κ ^ 7 / (M : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε0 hε 2) (by positivity)
      _ = 102400 * c ^ 2 * κ ^ 14 := by field_simp
      _ = υ := by dsimp [c, υ]; rw [Real.sq_sqrt (by positivity)]; ring
  · have ht_term : 658 / (t : ℝ) ≤ κ ^ 2 / 2 := (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) ht_ge).trans_eq (by rw [hκz, inv_pow, div_eq_mul_inv, mul_inv]; ring)
    have hc₀_eq : 3 * K_err * (1320 : ℝ) ^ 6 * c₀ = 1 / 2 := by
      dsimp [c₀]; rw [mul_inv_eq_iff_eq_mul₀ (by positivity)]; linarith
    have hυ_term : K_err * (t : ℝ) ^ 6 * (3 * υ) ≤ κ ^ 2 / 2 :=
      calc K_err * (t : ℝ) ^ 6 * (3 * υ)
          ≤ K_err * (1320 * z ^ 2) ^ 6 * (3 * (c₀ * (z ^ 14)⁻¹)) := by
            rw [← hυ_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le 6) (by positivity)) (by positivity)
        _ = (3 * K_err * (1320 : ℝ) ^ 6 * c₀) * (z ^ 2)⁻¹ := by field_simp [hz_pos.ne']
        _ = κ ^ 2 / 2 := by rw [hc₀_eq, hκz, inv_pow]; ring
    exact (add_le_add ht_term hυ_term).trans_eq (add_halves _)

/-- Polynomial Hilbert–Schmidt stability of `SimpleGraph.LamplighterGroup` on any
finite-dimensional complex inner product space (monotone `M ≥ ⌈C κ^(-21)⌉₊` and `ε ≤ c κ^7 / M^2`
form). -/
theorem exists_commuting_unitary_lamplighter_of_approx_ge :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {κ : ℝ}, 0 < κ →
        ∀ {M : ℕ}, ⌈C * κ ^ (-21 : ℝ)⌉₊ ≤ M →
          ∀ {ε : ℝ}, ε ≤ c * κ ^ 7 / (M : ℝ) ^ 2 →
            ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
              [FiniteDimensional ℂ H] {A T : H →ₗ[ℂ] H}
              (_ : A ∈ unitary (H →ₗ[ℂ] H)) (hT : T ∈ unitary (H →ₗ[ℂ] H)),
              LinearMap.hsNorm (A ^ 2 - 1) ≤ ε →
              (∀ i : ℕ, i ≤ 2 * M → LinearMap.hsNorm
                ⁅A, (((⟨T, hT⟩ : unitary (H →ₗ[ℂ] H)) ^ (-(i : ℤ)) :
                    unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) * A *
                  (((⟨T, hT⟩ : unitary (H →ₗ[ℂ] H)) ^ (i : ℤ) :
                    unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H)⁆ ≤ ε) →
              ∃ (A' : H →ₗ[ℂ] H) (_ : A' ∈ unitary (H →ₗ[ℂ] H))
                (T' : H →ₗ[ℂ] H) (hT' : T' ∈ unitary (H →ₗ[ℂ] H)),
                A' ^ 2 = 1 ∧
                (∀ i : ℤ, Commute A'
                  ((((⟨T', hT'⟩ : unitary (H →ₗ[ℂ] H)) ^ (-i) :
                      unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) * A' *
                    (((⟨T', hT'⟩ : unitary (H →ₗ[ℂ] H)) ^ i :
                      unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H))) ∧
                LinearMap.hsNorm (A - A') ≤ κ ∧ LinearMap.hsNorm (T - T') ≤ κ := by
  classical
  obtain ⟨C₀, C₁, C_err, hC₀_pos, hC₁_pos, hC_err_pos, hDecomp⟩ := exists_tower_decomposition
  obtain ⟨C, c, K_err, c₀, hC_pos, hc_pos, _, hc₀_pos, hK_err_ge, hParams⟩ :=
    tower_params_bounds hC₀_pos hC₁_pos hC_err_pos
  refine ⟨C, c, hC_pos, hc_pos, fun {κ} hκ {M} hM {ε} hε {H} _ _ _ {A T} hA hT hA_sq hcomm ↦ ?_⟩
  by_cases hsub : Subsingleton H
  · exact ⟨1, one_mem _, 1, one_mem _, one_pow 2, fun _ ↦ Commute.one_left _,
      by rw [Subsingleton.elim (A - 1) 0, LinearMap.hsNorm_zero]; exact hκ.le,
      by rw [Subsingleton.elim (T - 1) 0, LinearMap.hsNorm_zero]; exact hκ.le⟩
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
  by_cases hκ2 : 2 ≤ κ
  · exact ⟨1, one_mem _, 1, one_mem _, one_pow 2, fun _ ↦ Commute.one_left _,
      (LinearMap.hsNorm_sub_le_two_of_mem_unitary hA (one_mem _)).trans hκ2,
      (LinearMap.hsNorm_sub_le_two_of_mem_unitary hT (one_mem _)).trans hκ2⟩
  obtain ⟨ht1, _, hM₀_lt, hυ_pos, hυ_half, hη_le, hκ_sq_le⟩ := hParams hκ (lt_of_not_ge hκ2) hM hε
  let t : ℕ := ⌈(1316 : ℝ) * κ ^ (-2 : ℝ)⌉₊; let υ : ℝ := c₀ * κ ^ 14
  let ℓ₀ : ℕ := ⌈C₁ * (t : ℝ) * Real.log (1 / υ) / υ⌉₊
  let M₀ : ℕ := C₀ * t * (t * ℓ₀ + t ^ 3 + t * Nat.iteratedLog (ℓ₀ + 2))
  have hM₀_sub : M₀ ≤ M - 1 := by dsimp [M₀, ℓ₀, υ, t] at hM₀_lt ⊢; omega
  have hM1 : 1 ≤ M := by omega
  obtain ⟨B, hB_props, hB_comm, hAB₀, _, hB_shift⟩ :=
    exists_commuting_involutions_of_approx_lamplighter_of_one_le hA hT hM1 hA_sq hcomm
  let hB_sa := fun i ↦ (hB_props i).2.1; let hB_sq := fun i ↦ (hB_props i).2.2
  let B₀ : H →ₗ[ℂ] H := B ⟨0, zero_mem_symmWindow M⟩
  let E := jointShiftPVM B hB_sa hB_sq hB_comm; let μ := pvmTraceMeasure E
  let ε' : ℝ := 25600 * (M : ℝ) ^ 2 * ε ^ 2; let η : ℝ := 4 * (M : ℝ) ^ 2 * ε'
  have hE := isApproxEquivariantPVM_jointShiftPVM hM1 hT hB_sa hB_sq hB_comm hB_shift
  have hη_υ : η ≤ υ := (show η = 102400 * (M : ℝ) ^ 4 * ε ^ 2 by dsimp [η, ε']; ring).symm ▸
    hη_le ((LinearMap.hsNorm_nonneg _).trans hA_sq)
  have hη_nn : 0 ≤ η := by positivity
  obtain ⟨e, K, b, h, he_def, he_meas, _, hh1, htow, hdisj, he_disj, hcov, htdef, _, _,
    ⟨R_b, hRb, hb_Rdef⟩, hdich, hproj⟩ :=
    hDecomp ht1 hυ_pos hυ_half hυ_pos hυ_half μ (hE.isApproxInvariantMeasure.anti hM₀_sub)
  have hdef_sub (k : Fin K) (i : ℕ) (hi : i < h k) :
      IsWindowDefined (M - 1) ((cantorShift ^ (i : ℤ)) '' b k) := (htdef k i hi).mono (by omega)
  have hdef_M (k : Fin K) (i : ℕ) (hi : i < h k) :
      IsWindowDefined M ((cantorShift ^ (i : ℤ)) '' b k) :=
    (hdef_sub k i hi).mono (Nat.sub_le M 1)
  have hh_upper (k : Fin K) : h k ≤ 6 * t := by rcases hdich k with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  let P : ∀ k : Fin K, Fin (h k) → (H →ₗ[ℂ] H) := fun k i ↦ pvmLin E
    ((cantorShift ^ (i.1 : ℤ)) '' b k) (measurableSet_cantorShift_zpow_image (htow k).1 (i.1 : ℤ))
  let Q : Fin K → (H →ₗ[ℂ] H) := fun k ↦ projTowerSupp (P k)
  let Pe : H →ₗ[ℂ] H := pvmLin E e he_def.measurableSet
  have hQ_eq (k : Fin K) : Q k = pvmLin E (towerSet cantorShift (b k) (h k))
      (isClopen_towerSet (htow k).1 (h k)).isOpen.measurableSet := by
    dsimp [Q, P]; rw [projTowerSupp_def, ← pvmLin_biUnion_finset E Finset.univ _ _
      (fun _ _ _ _ hne ↦ (htow k).2 hne)]; exact pvmLin_congr E (by simp [towerSet_def]) _ _
  have hQ_proj (k : Fin K) : IsStarProjection (Q k) := hQ_eq k ▸ isStarProjection_pvmLin E _
  have hPe_proj : IsStarProjection Pe := isStarProjection_pvmLin E _
  have hQQ : Pairwise fun k₁ k₂ : Fin K ↦ Q k₁ * Q k₂ = 0 := fun k₁ k₂ hne ↦ by
    dsimp only; rw [hQ_eq k₁, hQ_eq k₂]; exact pvmLin_mul_eq_zero_of_disjoint E _ _ (hdisj hne)
  have hQPe (k : Fin K) : Q k * Pe = 0 := by
    rw [hQ_eq k]; exact pvmLin_mul_eq_zero_of_disjoint E _ _ (he_disj k).symm
  have hQ_sum : (∑ k : Fin K, Q k) + Pe = 1 := by
    have hU : MeasurableSet (⋃ k : Fin K, towerSet cantorShift (b k) (h k)) :=
      MeasurableSet.iUnion fun k ↦ (isClopen_towerSet (htow k).1 (h k)).isOpen.measurableSet
    rw [show ∑ k : Fin K, Q k = pvmLin E (⋃ k : Fin K, towerSet cantorShift (b k) (h k)) hU by
          simp_rw [hQ_eq]; rw [← pvmLin_biUnion_finset E Finset.univ _ _ (fun _ _ _ _ hne ↦
            hdisj hne)]; exact pvmLin_congr E (by simp) _ hU, ← pvmLin_union E hU
        he_def.measurableSet (disjoint_iUnion_left.mpr fun k ↦ (he_disj k).symm)]
    exact (pvmLin_congr E (by rw [← hcov, Set.sdiff_union_self, Set.univ_union]) _
      MeasurableSet.univ).trans (pvmLin_univ E)
  let δ₁ : Fin K → ℝ := fun k ↦ towerStepDefect E T b h (fun m ↦ (htow m).1) k
  let f : Fin K → ℝ := fun k ↦ if t ≤ h k then (LinearMap.normTrace (Q k)).re / (t : ℝ)
    else shortTowerWrapDefect E T b h (fun m ↦ (htow m).1) k
  let δ₂ : Fin K → ℝ := fun k ↦
    if t ≤ h k then 4 * ((LinearMap.normTrace (Q k)).re / (t : ℝ) + (h k : ℝ) * δ₁ k)
    else shortTowerWrapDefect E T b h (fun m ↦ (htow m).1) k
  have hδ₂_nn (k : Fin K) : 0 ≤ δ₂ k := by
    dsimp [δ₂]; split_ifs
    · have := LinearMap.re_normTrace_nonneg_of_isStarProjection (hQ_proj k)
      have := towerStepDefect_nonneg E T b h (fun m ↦ (htow m).1) k; positivity
    · exact shortTowerWrapDefect_nonneg E T b h (fun m ↦ (htow m).1) k
  have hex_rep (k : Fin K) : ∃ ρk : SimpleGraph.LamplighterGroup →*
        unitary (_root_.LinearMap.range (Q k) →ₗ[ℂ] _root_.LinearMap.range (Q k)),
      IsApproxClosedProjTower (δ₁ k) (δ₂ k) (P k) T ∧
      LinearMap.hsNorm (Q k * B₀ * Q k - blockLift (Q k) (ρk lampGenA : _)) ^ 2 ≤
        4 * (h k : ℝ) * δ₁ k ∧
      LinearMap.hsNorm (Q k * T * Q k - blockLift (Q k) (ρk lampGenT⁻¹ : _)) ^ 2 ≤
        650 * ((h k : ℝ) ^ 2 * δ₁ k + f k) := by
    by_cases hk : t ≤ h k
    · obtain ⟨_, ρk, _, hτ, hδ₂', hA_k, hT_k⟩ :=
        exists_subspaceRep_of_long_tower hB_sa hB_sq hB_comm hT ht1 htow hdef_M hproj k hk
      exact ⟨ρk, by dsimp [δ₂]; simp only [hk, ↓reduceIte]; exact hτ.mono le_rfl hδ₂',
        hA_k, by dsimp [f]; simp only [hk, ↓reduceIte]; exact hT_k⟩
    · obtain ⟨ρk, hτ, hA_k, hT_k⟩ :=
        exists_subspaceRep_of_short_tower hB_sa hB_sq hB_comm hT hh1 htow hdef_M hproj k
      have h1 : 0 ≤ (h k : ℝ) ^ 2 * δ₁ k := mul_nonneg (sq_nonneg (h k : ℝ))
        (towerStepDefect_nonneg E T b h (fun m ↦ (htow m).1) k)
      have h2 := shortTowerWrapDefect_nonneg E T b h (fun m ↦ (htow m).1) k
      exact ⟨ρk, by dsimp [δ₂]; simp only [hk, ↓reduceIte]; exact hτ, hA_k, by
        dsimp only [f]; simp only [hk, ↓reduceIte]; dsimp only [Q, P, blockLift, δ₁] at h1 ⊢
        linarith only [hT_k, h1, h2]⟩
  let ρ := fun k ↦ (hex_rep k).choose
  have hB₀Q (k : Fin K) : Commute B₀ (Q k) := by
    obtain ⟨xTau, hxTau⟩ :=
      exists_boolPattern_mul_pvmLin_eq hB_sa hB_sq hB_comm (fun m ↦ (htow m).1) hdef_M hproj k
    have hstar : star (B₀ * Q k) = B₀ * Q k := by
      rw [show B₀ * Q k = ∑ i : Fin (h k), (if xTau i then (-1 : ℂ) else 1) • P k i by
        dsimp [Q, P]; rw [projTowerSupp_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hxTau i, star_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [star_smul, show star (P k i) = P k i from
          (isStarProjection_pvmLin E _).isSelfAdjoint.star_eq]
        cases xTau i <;> simp
    change B₀ * Q k = Q k * B₀
    rw [← hstar, star_mul, (hQ_proj k).isSelfAdjoint.star_eq,
      (hB_sa ⟨0, zero_mem_symmWindow M⟩).star_eq]
  let ρ_tot := directSumTowerRep hQ_proj hPe_proj hQQ hQPe hQ_sum ρ
  let uA' : unitary (H →ₗ[ℂ] H) := ρ_tot lampGenA
  let uT' : unitary (H →ₗ[ℂ] H) := ρ_tot lampGenT⁻¹
  refine ⟨uA', uA'.2, uT', uT'.2, ?_, ?_, ?_, ?_⟩
  · change ((uA' ^ 2 : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) = 1
    rw [show uA' = ρ_tot lampGenA from rfl, ← map_pow, lampGenA_sq, map_one]; rfl
  · intro i
    have hinv : ρ_tot (lampGenT ^ i) = uT' ^ (-i) := by
      dsimp [uT']; rw [← map_zpow, inv_zpow', neg_neg]
    have hpos : ρ_tot (lampGenT ^ (-i)) = uT' ^ i := by dsimp [uT']; rw [← map_zpow, inv_zpow']
    simpa [uA', map_mul, hinv, hpos] using
      ((commute_lampGenA_conj_zpow i).map ρ_tot).map (Submonoid.subtype _)
  all_goals
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
    have hstep_tot : ∑ k : Fin K, δ₁ k ≤ 4 * η := sum_towerStepDefect_le hE htow hdisj hdef_sub
    have hpow_δ (p : ℕ) : ∑ k : Fin K, (h k : ℝ) ^ p * δ₁ k ≤ (6 * (t : ℝ)) ^ p * (4 * η) :=
      ((Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (Nat.cast_nonneg _) (by exact_mod_cast hh_upper k) p)
        (towerStepDefect_nonneg E T b h _ k)).trans_eq (Finset.mul_sum _ _ _).symm).trans
        (mul_le_mul_of_nonneg_left hstep_tot (by positivity))
    have hhδ_sum : ∑ k : Fin K, (h k : ℝ) * δ₁ k ≤ 24 * (t : ℝ) * η := by
      simpa [pow_one] using (hpow_δ 1).trans_eq (by ring)
    have hPe_tr : (LinearMap.normTrace Pe).re ≤ C_err * (t : ℝ) ^ 6 * (υ + υ + η) := by
      dsimp [Pe]; rw [pvmLin_def, ← pvmTraceMeasure_real_apply E he_def.measurableSet]
      exact he_meas
    have htη : (t : ℝ) * η ≤ (t : ℝ) ^ 6 * η :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ ht_ge1 (by omega)) hη_nn
    have h1η : η ≤ (t : ℝ) ^ 6 * η := le_mul_of_one_le_left hη_nn (one_le_pow₀ ht_ge1)
    have hη_t6 : (t : ℝ) ^ 6 * η ≤ (t : ℝ) ^ 6 * υ :=
      mul_le_mul_of_nonneg_left hη_υ (by positivity)
    have hC_t6 : C_err * (t : ℝ) ^ 6 * (υ + υ + η) ≤ C_err * (t : ℝ) ^ 6 * (3 * υ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hη_υ]) (by positivity)
    have hK_t6 : (101000 + 8 * C_err) * ((t : ℝ) ^ 6 * υ) ≤ K_err * ((t : ℝ) ^ 6 * υ) :=
      mul_le_mul_of_nonneg_right hK_err_ge (by positivity)
    have ht6υ_nn : 0 ≤ (t : ℝ) ^ 6 * υ := by positivity
  · have hB₀A' := directSumTowerRep_sub_hsNorm_sq_le hQ_proj hPe_proj hQQ hQPe hQ_sum ρ lampGenA
      (hB_props ⟨0, zero_mem_symmWindow M⟩).1 (fun k ↦ (hex_rep k).choose_spec.2.1)
      (εC := fun _ ↦ 0) fun k ↦ by
        rw [(hB₀Q k).symm.eq, sub_self, LinearMap.hsNorm_zero]; norm_num
    simp only [Finset.sum_const_zero, mul_zero, add_zero] at hB₀A'
    have htri := (show A - (uA' : H →ₗ[ℂ] H) = (A - B₀) + (B₀ - (uA' : H →ₗ[ℂ] H)) by abel) ▸
      hsNorm_add_sq_le_two (X := A - B₀) (Y := B₀ - (uA' : H →ₗ[ℂ] H))
    have hε'η : ε' ≤ η := le_mul_of_one_le_left (by positivity)
      (by nlinarith only [(Nat.one_le_cast (α := ℝ)).mpr hM1])
    have hsum_A : ∑ k : Fin K, 4 * (h k : ℝ) * δ₁ k ≤ 96 * (t : ℝ) * η := by
      simp_rw [mul_assoc]; rw [← Finset.mul_sum]; linarith only [hhδ_sum]
    have hA_err : 2 * ε' + 192 * (t : ℝ) * η + 8 * (C_err * (t : ℝ) ^ 6 * (υ + υ + η)) ≤
        K_err * (t : ℝ) ^ 6 * (3 * υ) := by
      linarith only [hε'η, htη, h1η, hη_t6, hC_t6, hK_t6, ht6υ_nn]
    exact le_of_sq_le_sq (by linarith only [htri, hAB₀, hB₀A', hsum_A, hPe_tr, hA_err,
      show (0 : ℝ) ≤ 658 / (t : ℝ) by positivity, hκ_sq_le]) hκ.le
  · have hf_sum : ∑ k : Fin K, f k ≤ 1 / (t : ℝ) + (4 * υ + (2 * (t : ℝ) ^ 2 + 8) * η) := by
      have htr := congr_arg (fun X ↦ (LinearMap.normTrace X).re) hQ_sum
      simp only [LinearMap.normTrace_add, LinearMap.normTrace_sum, LinearMap.normTrace_one,
        Complex.add_re, Complex.one_re, Complex.re_sum] at htr
      have hQ_tr : ∑ k : Fin K, (LinearMap.normTrace (Q k)).re ≤ 1 := by
        linarith only [htr, LinearMap.re_normTrace_nonneg_of_isStarProjection hPe_proj]
      have hlong : ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ t ≤ h k),
          (LinearMap.normTrace (Q k)).re / (t : ℝ) ≤ 1 / (t : ℝ) :=
        (Finset.sum_le_univ_sum_of_nonneg fun k ↦ div_nonneg
          (LinearMap.re_normTrace_nonneg_of_isStarProjection (hQ_proj k)) ht_pos.le).trans
          ((Finset.sum_div _ _ _).symm.trans_le (div_le_div_of_nonneg_right hQ_tr ht_pos.le))
      have hshort : ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ h k < t),
          shortTowerWrapDefect E T b h (fun m ↦ (htow m).1) k ≤
          4 * υ + (2 * (t : ℝ) ^ 2 + 8) * η :=
        sum_shortTower_wrapDefect_le hυ_pos.le hE (by omega : R_b + t ≤ M - 1) hh1 htow hdisj
          hb_Rdef hdef_sub fun k hk ↦ by
            rcases hdich k with ⟨_, hcl⟩ | ⟨hle, _⟩; exacts [hcl, absurd hle (not_le.mpr hk)]
      dsimp only [f]; rw [Finset.sum_ite]; simp_rw [not_le]
      exact add_le_add hlong hshort
    have hδ₂_sum : ∑ k : Fin K, δ₂ k ≤
        4 * ∑ k : Fin K, (h k : ℝ) * δ₁ k + 4 * ∑ k : Fin K, f k := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using Finset.sum_le_sum
        fun k (_ : k ∈ Finset.univ) ↦ show δ₂ k ≤ 4 * ((h k : ℝ) * δ₁ k) + 4 * f k by
          have h1 : 0 ≤ (h k : ℝ) * δ₁ k := mul_nonneg (Nat.cast_nonneg _)
            (towerStepDefect_nonneg E T b h (fun m ↦ (htow m).1) k)
          have h2 := shortTowerWrapDefect_nonneg E T b h (fun m ↦ (htow m).1) k
          dsimp [δ₂, f]; split_ifs <;> linarith only [h1, h2]
    have hTT' := directSumTowerRep_sub_hsNorm_sq_le hQ_proj hPe_proj hQQ hQPe hQ_sum ρ
      lampGenT⁻¹ hT (fun k ↦ (hex_rep k).choose_spec.2.2)
      fun k ↦ (hex_rep k).choose_spec.1.hsNorm_comm_projTowerSupp_sq_le_mul (hh1 k) (hδ₂_nn k)
    have hh2δ_sum : ∑ k : Fin K, (h k : ℝ) ^ 2 * δ₁ k ≤ 144 * (t : ℝ) ^ 2 * η := by
      simpa using (hpow_δ 2).trans_eq (by ring)
    have hT_sum : ∑ k : Fin K, 650 * ((h k : ℝ) ^ 2 * δ₁ k + f k) =
        650 * ∑ k : Fin K, (h k : ℝ) ^ 2 * δ₁ k + 650 * ∑ k : Fin K, f k := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib, hT_sum] at hTT'
    have ht2η : (t : ℝ) ^ 2 * η ≤ (t : ℝ) ^ 6 * η :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht_ge1 (by omega)) hη_nn
    have h1υ : υ ≤ (t : ℝ) ^ 6 * υ := le_mul_of_one_le_left hυ_pos.le (one_le_pow₀ ht_ge1)
    have hT_err : 94916 * (t : ℝ) ^ 2 * η + 240 * (t : ℝ) * η + 5264 * η + 2632 * υ +
        4 * (C_err * (t : ℝ) ^ 6 * (υ + υ + η)) ≤ K_err * (t : ℝ) ^ 6 * (3 * υ) := by
      linarith only [ht2η, htη, h1η, h1υ, hη_t6, hC_t6, hK_t6, ht6υ_nn,
        mul_nonneg hC_err_pos.le ht6υ_nn]
    have h658 : 658 * (1 / (t : ℝ)) = 658 / (t : ℝ) := by ring
    exact le_of_sq_le_sq (by linarith only [hTT', hh2δ_sum, hhδ_sum, hf_sum, hδ₂_sum, hPe_tr,
      hT_err, h658, hκ_sq_le]) hκ.le

/-- Polynomial Hilbert–Schmidt stability of `SimpleGraph.LamplighterGroup` on any
finite-dimensional complex inner product space at the canonical threshold
`M = ⌈C κ^(-21)⌉₊`, `ε = c κ^7 / M^2`. -/
theorem exists_commuting_unitary_lamplighter_of_approx :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {κ : ℝ}, 0 < κ →
        let M : ℕ := ⌈C * κ ^ (-21 : ℝ)⌉₊
        let ε : ℝ := c * κ ^ 7 / (M : ℝ) ^ 2
        ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          [FiniteDimensional ℂ H] {A T : H →ₗ[ℂ] H}
          (_ : A ∈ unitary (H →ₗ[ℂ] H)) (hT : T ∈ unitary (H →ₗ[ℂ] H)),
          LinearMap.hsNorm (A ^ 2 - 1) ≤ ε →
          (∀ i : ℕ, i ≤ 2 * M → LinearMap.hsNorm
            ⁅A, (((⟨T, hT⟩ : unitary (H →ₗ[ℂ] H)) ^ (-(i : ℤ)) :
                unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) * A *
              (((⟨T, hT⟩ : unitary (H →ₗ[ℂ] H)) ^ (i : ℤ) :
                unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H)⁆ ≤ ε) →
          ∃ (A' : H →ₗ[ℂ] H) (_ : A' ∈ unitary (H →ₗ[ℂ] H))
            (T' : H →ₗ[ℂ] H) (hT' : T' ∈ unitary (H →ₗ[ℂ] H)),
            A' ^ 2 = 1 ∧
            (∀ i : ℤ, Commute A'
              ((((⟨T', hT'⟩ : unitary (H →ₗ[ℂ] H)) ^ (-i) :
                  unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) * A' *
                (((⟨T', hT'⟩ : unitary (H →ₗ[ℂ] H)) ^ i :
                  unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H))) ∧
            LinearMap.hsNorm (A - A') ≤ κ ∧ LinearMap.hsNorm (T - T') ≤ κ := by
  obtain ⟨C, c, hC, hc, hmain⟩ := exists_commuting_unitary_lamplighter_of_approx_ge.{u}
  exact ⟨C, c, hC, hc, fun {κ} hκ {H} _ _ _ {A T} hA hT hA_sq hcomm ↦
    hmain hκ le_rfl le_rfl hA hT hA_sq hcomm⟩

namespace Matrix

private lemma coe_unitary_zpow_starAlgEquiv {R₁ R₂ : Type*} [Ring R₁] [StarRing R₁]
    [Algebra ℂ R₁] [Ring R₂] [StarRing R₂] [Algebra ℂ R₂] (Ψ : R₁ ≃⋆ₐ[ℂ] R₂) {u : R₁}
    (hu : u ∈ unitary R₁) (k : ℤ) :
    Ψ (((⟨u, hu⟩ : unitary R₁) ^ k : unitary R₁) : R₁) =
      (((⟨Ψ u, Unitary.map_mem Ψ hu⟩ : unitary R₂) ^ k : unitary R₂) : R₂) :=
  congr_arg Subtype.val (map_zpow ({
    toFun := fun v ↦ ⟨Ψ v, Unitary.map_mem Ψ v.2⟩
    map_one' := Subtype.ext (map_one Ψ)
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul Ψ _ _) } : unitary R₁ →* unitary R₂) ⟨u, hu⟩ k)

/-- Polynomial Hilbert–Schmidt stability of `SimpleGraph.LamplighterGroup` for $d \times d$
complex unitary matrices (monotone `M ≥ ⌈C κ^(-21)⌉₊` and `ε ≤ c κ^7 / M^2` form). -/
theorem exists_commuting_unitary_lamplighter_of_approx_ge :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {κ : ℝ}, 0 < κ →
        ∀ {M : ℕ}, ⌈C * κ ^ (-21 : ℝ)⌉₊ ≤ M →
          ∀ {ε : ℝ}, ε ≤ c * κ ^ 7 / (M : ℝ) ^ 2 →
            ∀ (d : ℕ) {A T : _root_.Matrix (Fin d) (Fin d) ℂ}
              (_ : A ∈ unitary (_root_.Matrix (Fin d) (Fin d) ℂ))
              (hT : T ∈ unitary (_root_.Matrix (Fin d) (Fin d) ℂ)),
              Matrix.hsNorm (A ^ 2 - 1) ≤ ε →
              (∀ i : ℕ, i ≤ 2 * M → Matrix.hsNorm
                ⁅A, (((⟨T, hT⟩ : unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) ^ (-(i : ℤ)) :
                    unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) :
                      _root_.Matrix (Fin d) (Fin d) ℂ) * A *
                  (((⟨T, hT⟩ : unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) ^ (i : ℤ) :
                    unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) :
                      _root_.Matrix (Fin d) (Fin d) ℂ)⁆ ≤ ε) →
              ∃ (A' : _root_.Matrix (Fin d) (Fin d) ℂ)
                (_ : A' ∈ unitary (_root_.Matrix (Fin d) (Fin d) ℂ))
                (T' : _root_.Matrix (Fin d) (Fin d) ℂ)
                (hT' : T' ∈ unitary (_root_.Matrix (Fin d) (Fin d) ℂ)),
                A' ^ 2 = 1 ∧
                (∀ i : ℤ, Commute A'
                  ((((⟨T', hT'⟩ : unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) ^ (-i) :
                      unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) :
                        _root_.Matrix (Fin d) (Fin d) ℂ) * A' *
                    (((⟨T', hT'⟩ : unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) ^ i :
                      unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) :
                        _root_.Matrix (Fin d) (Fin d) ℂ))) ∧
                Matrix.hsNorm (A - A') ≤ κ ∧ Matrix.hsNorm (T - T') ≤ κ := by
  obtain ⟨C, c, hC, hc, hmain⟩ :=
    Papers.arxiv_2607_20135.exists_commuting_unitary_lamplighter_of_approx_ge.{0}
  refine ⟨C, c, hC, hc, fun {κ} hκ {M} hM {ε} hε d {A T} hA hT hA_sq hcomm ↦ ?_⟩
  let E := EuclideanSpace ℂ (Fin d); let b := EuclideanSpace.basisFun (Fin d) ℂ
  let Φ := _root_.LinearMap.toMatrixOrthonormal b
  have hhs (X : E →ₗ[ℂ] E) : LinearMap.hsNorm X = Matrix.hsNorm (Φ X) := by
    rw [← LinearMap.hsNorm_toMatrix b X, _root_.LinearMap.toMatrixOrthonormal_apply]; rfl
  have hT_lin : Φ.symm T ∈ unitary (E →ₗ[ℂ] E) := Unitary.map_mem Φ.symm hT
  have hz (k : ℤ) : Φ (((⟨Φ.symm T, hT_lin⟩ : unitary (E →ₗ[ℂ] E)) ^ k :
        unitary (E →ₗ[ℂ] E)) : E →ₗ[ℂ] E) =
      (((⟨T, hT⟩ : unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) ^ k :
        unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) : _root_.Matrix (Fin d) (Fin d) ℂ) := by
    rw [coe_unitary_zpow_starAlgEquiv Φ hT_lin k, show (⟨Φ (Φ.symm T),
      Unitary.map_mem Φ hT_lin⟩ : unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) = ⟨T, hT⟩ from
      Subtype.ext (Φ.apply_symm_apply T)]
  obtain ⟨A'l, hA'l, T'l, hT'l, hA'_sq, hcomm_out, hdistA, hdistT⟩ :=
    hmain hκ hM hε (Unitary.map_mem Φ.symm hA) hT_lin
      (by rw [hhs, map_sub, map_pow, map_one, Φ.apply_symm_apply]; exact hA_sq) fun i hi ↦ by
        rw [hhs]; simp only [Ring.lie_def, map_sub, map_mul, Φ.apply_symm_apply, hz]
        exact hcomm i hi
  refine ⟨Φ A'l, Unitary.map_mem Φ hA'l, Φ T'l, Unitary.map_mem Φ hT'l,
    by rw [← map_pow, hA'_sq, map_one], fun i ↦ ?_,
    by rw [hhs, map_sub, Φ.apply_symm_apply] at hdistA; exact hdistA,
    by rw [hhs, map_sub, Φ.apply_symm_apply] at hdistT; exact hdistT⟩
  have hc := (hcomm_out i).map Φ
  rwa [map_mul, map_mul, coe_unitary_zpow_starAlgEquiv Φ hT'l (-i),
    coe_unitary_zpow_starAlgEquiv Φ hT'l i] at hc

/-- Polynomial Hilbert–Schmidt stability of `SimpleGraph.LamplighterGroup` for $d \times d$
complex unitary matrices at the canonical threshold `M = ⌈C κ^(-21)⌉₊`, `ε = c κ^7 / M^2`. -/
theorem exists_commuting_unitary_lamplighter_of_approx :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {κ : ℝ}, 0 < κ →
        let M : ℕ := ⌈C * κ ^ (-21 : ℝ)⌉₊
        let ε : ℝ := c * κ ^ 7 / (M : ℝ) ^ 2
        ∀ (d : ℕ) {A T : _root_.Matrix (Fin d) (Fin d) ℂ}
          (_ : A ∈ unitary (_root_.Matrix (Fin d) (Fin d) ℂ))
          (hT : T ∈ unitary (_root_.Matrix (Fin d) (Fin d) ℂ)),
          Matrix.hsNorm (A ^ 2 - 1) ≤ ε →
          (∀ i : ℕ, i ≤ 2 * M → Matrix.hsNorm
            ⁅A, (((⟨T, hT⟩ : unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) ^ (-(i : ℤ)) :
                unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) :
                  _root_.Matrix (Fin d) (Fin d) ℂ) * A *
              (((⟨T, hT⟩ : unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) ^ (i : ℤ) :
                unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) :
                  _root_.Matrix (Fin d) (Fin d) ℂ)⁆ ≤ ε) →
          ∃ (A' : _root_.Matrix (Fin d) (Fin d) ℂ)
            (_ : A' ∈ unitary (_root_.Matrix (Fin d) (Fin d) ℂ))
            (T' : _root_.Matrix (Fin d) (Fin d) ℂ)
            (hT' : T' ∈ unitary (_root_.Matrix (Fin d) (Fin d) ℂ)),
            A' ^ 2 = 1 ∧
            (∀ i : ℤ, Commute A'
              ((((⟨T', hT'⟩ : unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) ^ (-i) :
                  unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) :
                    _root_.Matrix (Fin d) (Fin d) ℂ) * A' *
                (((⟨T', hT'⟩ : unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) ^ i :
                  unitary (_root_.Matrix (Fin d) (Fin d) ℂ)) :
                    _root_.Matrix (Fin d) (Fin d) ℂ))) ∧
            Matrix.hsNorm (A - A') ≤ κ ∧ Matrix.hsNorm (T - T') ≤ κ := by
  obtain ⟨C, c, hC, hc, hmain⟩ := exists_commuting_unitary_lamplighter_of_approx_ge
  exact ⟨C, c, hC, hc, fun {κ} hκ d {A T} hA hT hA_sq hcomm ↦
    hmain hκ le_rfl le_rfl d hA hT hA_sq hcomm⟩

end Matrix

end TheoremMain

/-- Non-abelian $2 \times 2$ unitary witness instantiating
`Matrix.exists_commuting_unitary_lamplighter_of_approx` at `d = 2` and `κ = 1 / 2` with
`A = ![![1, 0], ![0, -1]]` and `T = ![![0, 1], ![1, 0]]`. -/
theorem witness_main_stability_matrix :
    let A : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![1, 0], ![0, -1]]
    let T : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![0, 1], ![1, 0]]
    A * T ≠ T * A ∧
    A ∈ unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ) ∧
    T ∈ unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ) ∧
    A ^ 2 = 1 ∧
    ∃ (A' : _root_.Matrix (Fin 2) (Fin 2) ℂ)
      (_ : A' ∈ unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ))
      (T' : _root_.Matrix (Fin 2) (Fin 2) ℂ)
      (hT' : T' ∈ unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ)),
      A' ^ 2 = 1 ∧
      (∀ i : ℤ, Commute A'
        ((((⟨T', hT'⟩ : unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ)) ^ (-i) :
            unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ)) :
              _root_.Matrix (Fin 2) (Fin 2) ℂ) * A' *
          (((⟨T', hT'⟩ : unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ)) ^ i :
            unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ)) :
              _root_.Matrix (Fin 2) (Fin 2) ℂ))) ∧
      Matrix.hsNorm (A - A') ≤ 1 / 2 ∧ Matrix.hsNorm (T - T') ≤ 1 / 2 := by
  let A : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![1, 0], ![0, -1]]
  let T : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![0, 1], ![1, 0]]
  have hAT_ne : A * T ≠ T * A := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A, T, _root_.Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hA_star : star A = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, _root_.Matrix.star_apply]
  have hT_star : star T = T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, _root_.Matrix.star_apply]
  have hA_sq : A ^ 2 = 1 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  have hT_sq : T ^ 2 = 1 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  have hA_u : A ∈ unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Unitary.mem_iff, hA_star, ← sq, hA_sq]
    exact ⟨rfl, rfl⟩
  have hT_u : T ∈ unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Unitary.mem_iff, hT_star, ← sq, hT_sq]
    exact ⟨rfl, rfl⟩
  have hTAT : T * A * T = -A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, T, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  let uT : unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ) := ⟨T, hT_u⟩
  have huT_sq : uT ^ 2 = 1 := Subtype.ext hT_sq
  have huT_inv : uT⁻¹ = uT := by
    rw [inv_eq_iff_mul_eq_one, ← sq, huT_sq]
  have huT_pow : ∀ n : ℕ, ((uT ^ (n : ℤ) : unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ)) :
      _root_.Matrix (Fin 2) (Fin 2) ℂ) = if Even n then 1 else T := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, zpow_add, zpow_one]
      change ((uT ^ (n : ℤ) : unitary _) : _root_.Matrix (Fin 2) (Fin 2) ℂ) * T = _
      rw [ih]
      split_ifs with h1 h2 h2
      · exact absurd h2 (by simpa [Nat.even_add_one] using h1)
      · rw [one_mul]
      · rw [← sq, hT_sq]
      · exact absurd h1 (by simpa [Nat.even_add_one] using h2)
  have huT_neg_pow : ∀ n : ℕ, ((uT ^ (-(n : ℤ)) : unitary (_root_.Matrix (Fin 2) (Fin 2) ℂ)) :
      _root_.Matrix (Fin 2) (Fin 2) ℂ) = if Even n then 1 else T := by
    intro n
    rw [zpow_neg, ← inv_zpow, huT_inv, huT_pow]
  obtain ⟨C, c, hC, hc, hmain⟩ := Matrix.exists_commuting_unitary_lamplighter_of_approx
  have hκ : (0 : ℝ) < 1 / 2 := by norm_num
  have hε_nn : (0 : ℝ) ≤ c * ((1 / 2 : ℝ) ^ (7 : ℕ)) /
      ((⌈C * (1 / 2 : ℝ) ^ (-21 : ℝ)⌉₊ : ℕ) : ℝ) ^ 2 := by positivity
  refine ⟨hAT_ne, hA_u, hT_u, hA_sq, hmain hκ 2 hA_u hT_u ?_ ?_⟩
  · rw [hA_sq, sub_self, Matrix.hsNorm_zero]
    exact hε_nn
  · intro i _
    have hconj : (((uT ^ (-(i : ℤ)) : unitary _) : _root_.Matrix (Fin 2) (Fin 2) ℂ) * A *
        ((uT ^ (i : ℤ) : unitary _) : _root_.Matrix (Fin 2) (Fin 2) ℂ)) =
        if Even i then A else -A := by
      rw [huT_neg_pow, huT_pow]
      split_ifs
      · simp
      · exact hTAT
    have hcomm0 : ⁅A, (((uT ^ (-(i : ℤ)) : unitary _) : _root_.Matrix (Fin 2) (Fin 2) ℂ) * A *
        ((uT ^ (i : ℤ) : unitary _) : _root_.Matrix (Fin 2) (Fin 2) ℂ))⁆ = 0 := by
      rw [hconj, Ring.lie_def]
      split_ifs <;> simp
    rw [hcomm0, Matrix.hsNorm_zero]
    exact hε_nn

end Papers.arxiv_2607_20135
