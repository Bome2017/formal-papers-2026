module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Shima Shabani, Michael
   Breuss, "Reservoir Zero-Coordinatewise Projected Subspace Search for Minimization Over Sparse
   Symmetric Sets in Machine Learning", arXiv:2606.28124, https://arxiv.org/abs/2606.28124.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Optimization.EdgeConcave
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2606_28124.SymmetricSets

/-!
# Sparse Metric Projections, Local Stability, and Concrete Symmetric Constraints

Metric projection characterizations, local stability of sparse projections under symmetric
structure, and concrete symmetric constraint classes (`arXiv:2606.28124`, Sections 1.1, 3(iv),
4.1, and 4.1.4):

1. **Sparse metric projection bridge**: `mem_metricProjSet_iff_forall_norm_le` bridges
   `NormedSpace.metricProjSet` to Euclidean norm minimization on `EuclideanSpace ℝ (Fin n)`.
2. **Local stability of sparse projections**: near any full-support
   feasible point $\hat{x} \in C \cap C_s$ with $T = I_1(\hat{x})$, the lifted restricted
   projection $U_T \mathrm{proj}_{C_T}(x_T)$ (via `Optimization.metricProj`) selects an element of
   `NormedSpace.metricProjSet (C ∩ sparseSet n s) x`, converges to $\hat{x}$, and eventually has
   exact support $T$ (`exists_metricProjSet_restricted_near_fullSupport`).
3. **Concrete symmetric constraint sets**: `Set.univ`, `nonnegOrthant`,
   `Optimization.stdSimplex (Fin n)`, `Metric.closedBall 0 r`, `lpClosedBall n p r`
   ($\ell_p$-norm balls for $p \in [1, \infty]$), and symmetric `Optimization.closedBox`, together
   with closedness, convexity, compactness, `IsSymmetricConstraint`, `sparseSet` intersection
   nonemptiness, and restricted ZCW subproblem attainment on compact feasible sets.

## Main declarations

- `Papers.arxiv_2606_28124.mem_metricProjSet_iff_forall_norm_le`.
- `Papers.arxiv_2606_28124.exists_metricProjSet_restricted_near_fullSupport`.
- `Papers.arxiv_2606_28124.zero_mem_sparseSet`,
  `Papers.arxiv_2606_28124.isSymmetricConstraint_univ`,
  `Papers.arxiv_2606_28124.nonempty_univ_inter_sparseSet`.
- `Papers.arxiv_2606_28124.nonnegOrthant`,
  `Papers.arxiv_2606_28124.nonnegOrthant_def`,
  `Papers.arxiv_2606_28124.mem_nonnegOrthant_iff`,
  `Papers.arxiv_2606_28124.zero_mem_nonnegOrthant`,
  `Papers.arxiv_2606_28124.isClosed_nonnegOrthant`,
  `Papers.arxiv_2606_28124.convex_nonnegOrthant`,
  `Papers.arxiv_2606_28124.isSymmetricConstraint_nonnegOrthant`,
  `Papers.arxiv_2606_28124.nonempty_nonnegOrthant_inter_sparseSet`.
- `Papers.arxiv_2606_28124.isSymmetricConstraint_stdSimplex`,
  `Papers.arxiv_2606_28124.nonempty_stdSimplex_inter_sparseSet`.
- `Papers.arxiv_2606_28124.isCompact_closedBall`,
  `Papers.arxiv_2606_28124.isSymmetricConstraint_closedBall`,
  `Papers.arxiv_2606_28124.nonempty_closedBall_inter_sparseSet`.
- `Papers.arxiv_2606_28124.lpClosedBall`,
  `Papers.arxiv_2606_28124.lpClosedBall_def`,
  `Papers.arxiv_2606_28124.mem_lpClosedBall_iff`,
  `Papers.arxiv_2606_28124.zero_mem_lpClosedBall`,
  `Papers.arxiv_2606_28124.isClosed_lpClosedBall`,
  `Papers.arxiv_2606_28124.convex_lpClosedBall`,
  `Papers.arxiv_2606_28124.isCompact_lpClosedBall`,
  `Papers.arxiv_2606_28124.isSymmetricConstraint_lpClosedBall`,
  `Papers.arxiv_2606_28124.nonempty_lpClosedBall_inter_sparseSet`.
- `Papers.arxiv_2606_28124.isSymmetricConstraint_centered_closedBox`,
  `Papers.arxiv_2606_28124.nonempty_centered_closedBox_inter_sparseSet`.
- `Papers.arxiv_2606_28124.isCompact_liftedFixedSupport`,
  `Papers.arxiv_2606_28124.isCompact_restrictedSet`,
  `Papers.arxiv_2606_28124.bddBelow_image_liftedFixedSupport_of_isCompact`,
  `Papers.arxiv_2606_28124.exists_isMinOn_liftedFixedSupport_of_isCompact`.

## Source correspondence

- Lemma 4: `mem_metricProjSet_iff_forall_norm_le`,
  `exists_metricProjSet_restricted_near_fullSupport`.
- Concrete symmetric constraint classes (`RZCW-PSS.tex`, Section 4.1.1):
  `isSymmetricConstraint_univ`, `nonnegOrthant`, `isSymmetricConstraint_stdSimplex`,
  `isSymmetricConstraint_closedBall`, `lpClosedBall`,
  `isSymmetricConstraint_centered_closedBox`, `isCompact_closedBall`, `isCompact_lpClosedBall`,
  `bddBelow_image_liftedFixedSupport_of_isCompact`,
  `exists_isMinOn_liftedFixedSupport_of_isCompact`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2606_28124

/-! ### 1. Canonical sparse metric projection bridge -/

section MetricProjBridge

variable {n : ℕ}

/-- Norm-minimization characterization of `NormedSpace.metricProjSet` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem mem_metricProjSet_iff_forall_norm_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x z : EuclideanSpace ℝ (Fin n)} :
    z ∈ NormedSpace.metricProjSet Ω x ↔ z ∈ Ω ∧ ∀ y ∈ Ω, ‖z - x‖ ≤ ‖y - x‖ := by
  constructor
  · intro hz
    have hz' := (NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨z, hz.1⟩).mp hz
    refine ⟨hz'.1, fun y hy ↦ ?_⟩
    rw [norm_sub_rev z x, norm_sub_rev y x]
    simpa only [dist_eq_norm] using hz'.2 y hy
  · rintro ⟨hz, hmin⟩
    refine (NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨z, hz⟩).mpr ⟨hz, fun y hy ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x z, norm_sub_rev x y]
    exact hmin y hy

end MetricProjBridge

/-! ### 2. Local stability of sparse projections -/

section SparseProjectionStability

variable {n : ℕ}

private lemma exists_injOn_finset_of_card_le {α : Type*}
    (B D : Finset α) (hcard : B.card ≤ D.card) :
    ∃ f : α → α, Set.InjOn f B ∧ ∀ b ∈ B, f b ∈ D := by
  classical
  induction B using Finset.induction_on generalizing D with
  | empty => exact ⟨id, by simp, by simp⟩
  | @insert b B hb ih =>
    rw [Finset.card_insert_of_notMem hb] at hcard
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨d, hdD⟩ := hDne
    have hle : B.card ≤ (D.erase d).card := by
      rw [Finset.card_erase_of_mem hdD]; omega
    obtain ⟨f, hf_inj, hf_mem⟩ := ih (D.erase d) hle
    refine ⟨Function.update f b d, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with hxb | hxB <;>
        rcases Finset.mem_insert.mp hy with hyb | hyB
      · rw [hxb, hyb]
      · exfalso
        have hfy := hf_mem y hyB
        have hne : y ≠ b := fun h ↦ hb (h ▸ hyB)
        rw [hxb, Function.update_self, Function.update_of_ne hne] at hxy
        exact (Finset.mem_erase.mp (hxy ▸ hfy)).1 rfl
      · exfalso
        have hfx := hf_mem x hxB
        have hne : x ≠ b := fun h ↦ hb (h ▸ hxB)
        rw [hyb, Function.update_of_ne hne, Function.update_self] at hxy
        exact (Finset.mem_erase.mp (hxy.symm ▸ hfx)).1 rfl
      · have hxb' : x ≠ b := fun h ↦ hb (h ▸ hxB)
        have hyb' : y ≠ b := fun h ↦ hb (h ▸ hyB)
        rw [Function.update_of_ne hxb', Function.update_of_ne hyb'] at hxy
        exact hf_inj hxB hyB hxy
    · rcases Finset.mem_insert.mp hx with hxb | hxB
      · simpa [hxb] using hdD
      · have hxb' : x ≠ b := fun h ↦ hb (h ▸ hxB)
        rw [Function.update_of_ne hxb']
        exact Finset.erase_subset d D (hf_mem x hxB)

private lemma norm_sq_restricted_proj_le {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {T : Finset (Fin n)}
    {z x : EuclideanSpace ℝ (Fin n)} (hz_ne : (restrictedSet C T).Nonempty) (hzC : z ∈ C)
    (hz_supp : activeSupport z ⊆ T) :
    ‖embedSupport T (Optimization.metricProj (restrictedSet C T) (restrictSupport T x)) - x‖ ^ 2 ≤
      ‖z - x‖ ^ 2 := by
  classical
  set wProj := Optimization.metricProj (restrictedSet C T) (restrictSupport T x)
  set wZ := restrictSupport T z
  have hwZ_mem : wZ ∈ restrictedSet C T := restrictSupport_mem_restrictedSet hzC hz_supp
  have hvi : ⟪restrictSupport T x - wProj, wZ - wProj⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hz_ne (isClosed_restrictedSet hC_closed T)
      (convex_restrictedSet hC_conv T) (restrictSupport T x) hwZ_mem
  have hsplit : ∀ w : EuclideanSpace ℝ T,
      ‖embedSupport T w - x‖ ^ 2 =
        ‖w - restrictSupport T x‖ ^ 2 + ∑ i ∈ Tᶜ, (x i) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hsplit_sum := Finset.sum_add_sum_compl T fun i : Fin n ↦ (embedSupport T w i - x i) ^ 2
    have hT : ∑ i ∈ T, (embedSupport T w i - x i) ^ 2 =
        ∑ j : T, (w j - restrictSupport T x j) ^ 2 := by
      rw [← Finset.sum_coe_sort T fun i ↦ (embedSupport T w i - x i) ^ 2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.2]
    have hTc : ∑ i ∈ Tᶜ, (embedSupport T w i - x i) ^ 2 = ∑ i ∈ Tᶜ, (x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiT : i ∉ T := Finset.mem_compl.mp hi
      simp [hiT]
    change ∑ i : Fin n, (embedSupport T w i - x i) ^ 2 =
      (∑ j : T, (w j - restrictSupport T x j) ^ 2) + ∑ i ∈ Tᶜ, (x i) ^ 2
    rw [← hsplit_sum, hT, hTc]
  have hproj_le : ‖wProj - restrictSupport T x‖ ^ 2 ≤ ‖wZ - restrictSupport T x‖ ^ 2 := by
    have hexp : ‖wZ - restrictSupport T x‖ ^ 2 =
        ‖wZ - wProj‖ ^ 2 + ‖wProj - restrictSupport T x‖ ^ 2 +
          2 * ⟪wZ - wProj, wProj - restrictSupport T x⟫_ℝ := by
      rw [show wZ - restrictSupport T x = (wZ - wProj) + (wProj - restrictSupport T x) by abel,
        norm_add_sq_real]
      ring
    have hinner_ge : 0 ≤ ⟪wZ - wProj, wProj - restrictSupport T x⟫_ℝ := by
      have hcomm : ⟪wZ - wProj, wProj - restrictSupport T x⟫_ℝ =
          -⟪restrictSupport T x - wProj, wZ - wProj⟫_ℝ := by
        calc ⟪wZ - wProj, wProj - restrictSupport T x⟫_ℝ
            = ⟪wProj - restrictSupport T x, wZ - wProj⟫_ℝ := real_inner_comm _ _
          _ = -⟪restrictSupport T x - wProj, wZ - wProj⟫_ℝ := by
              rw [← inner_neg_left, neg_sub]
      linarith
    linarith [sq_nonneg ‖wZ - wProj‖]
  rw [hsplit wProj, ← embedSupport_restrictSupport_of_subset hz_supp, hsplit wZ]
  linarith

private lemma exists_swap_into_support_le_norm {kind : SymmetryKind}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsSymmetricConstraint kind C)
    {s : ℕ} {xHat x : EuclideanSpace ℝ (Fin n)} (hfull : IsFullSupport s xHat) {ε : ℝ}
    (hT_ge : ∀ i ∈ activeSupport xHat, ε ≤ |x i|)
    (hTc_lt : ∀ j ∉ activeSupport xHat, |x j| < ε)
    (hnonneg_ge : kind = .nonnegType1 → ∀ i ∈ activeSupport xHat, ε ≤ x i)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C ∩ sparseSet n s) :
    ∃ y' ∈ C, activeSupport y' ⊆ activeSupport xHat ∧ ‖y' - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
  classical
  set T := activeSupport xHat
  set B := activeSupport y \ T
  set D := T \ activeSupport y
  have hcard_BD : B.card ≤ D.card := by
    have h1 : (activeSupport y ∩ T).card + B.card = (activeSupport y).card :=
      Finset.card_inter_add_card_sdiff (activeSupport y) T
    have h2 : (T ∩ activeSupport y).card + D.card = T.card :=
      Finset.card_inter_add_card_sdiff T (activeSupport y)
    have hy_le : (activeSupport y).card ≤ T.card := by
      rw [card_activeSupport_eq_l0Norm, card_activeSupport_eq_l0Norm, hfull]
      exact mem_sparseSet_iff.mp hy.2
    rw [Finset.inter_comm] at h2
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := exists_injOn_finset_of_card_le B D hcard_BD
  suffices hpair : ∀ (S : Finset (Fin n)) (g : Fin n → Fin n),
      S ⊆ B → (∀ b ∈ S, g b ∈ D) → Set.InjOn g S →
      ∃ z ∈ C, (∀ d ∈ D \ S.image g, z d = 0) ∧
        (∀ i, i ∉ T ∪ (B \ S) → z i = 0) ∧ ‖z - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 by
    obtain ⟨z, hzC, _, hz_supp, hz_norm⟩ := hpair B f Finset.Subset.rfl hf_mem hf_inj
    refine ⟨z, hzC, fun i hi ↦ ?_, hz_norm⟩
    by_contra hiT
    exact (mem_activeSupport_iff.mp hi) (hz_supp i (by simp [hiT]))
  intro S g hSB hgD hg_inj
  induction S using Finset.induction_on generalizing g with
  | empty =>
    refine ⟨y, hy.1, fun d hd ↦ ?_, fun i hi ↦ ?_, le_rfl⟩
    · simp only [Finset.image_empty, Finset.sdiff_empty, Finset.mem_sdiff,
        mem_activeSupport_iff, not_not, D] at hd
      exact hd.2
    · simp only [Finset.sdiff_empty, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, B] at hi
      by_contra hyi
      exact hi.2 (mem_activeSupport_iff.mpr hyi) hi.1
  | @insert b S hbS ih =>
    have hSB' : S ⊆ B := Finset.Subset.trans (Finset.subset_insert b S) hSB
    have hgD' : ∀ a ∈ S, g a ∈ D := fun a ha ↦ hgD a (Finset.mem_insert_of_mem ha)
    have hg_inj' : Set.InjOn g S := hg_inj.mono (Finset.coe_subset.mpr (Finset.subset_insert b S))
    obtain ⟨z, hzC, hz_D, hz_supp, hz_norm⟩ := ih g hSB' hgD' hg_inj'
    set d := g b
    have hbB : b ∈ B := hSB (Finset.mem_insert_self b S)
    have hdD : d ∈ D := hgD b (Finset.mem_insert_self b S)
    have hb_not_T : b ∉ T := (Finset.mem_sdiff.mp hbB).2
    have hd_T : d ∈ T := (Finset.mem_sdiff.mp hdD).1
    have hbd : b ≠ d := fun h ↦ hb_not_T (h ▸ hd_T)
    have hd_not_img : d ∉ S.image g := by
      intro himg
      rw [Finset.mem_image] at himg
      obtain ⟨a, haS, ha_eq⟩ := himg
      have heq := hg_inj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem haS))
        (Finset.mem_coe.mpr (Finset.mem_insert_self b S)) ha_eq
      exact hbS (heq ▸ haS)
    have hzd : z d = 0 := hz_D d (Finset.mem_sdiff.mpr ⟨hdD, hd_not_img⟩)
    set zSwap := permVec (Equiv.swap b d) z
    have hzSwapC : zSwap ∈ C := hC.isType1Symmetric z (Equiv.swap b d) hzC
    have hchoose : ∃ z' ∈ C, z' b = 0 ∧ (∀ i, i ≠ b → i ≠ d → z' i = z i) ∧
        (z' d = z b ∨ (kind = .type2 ∧ z' d = -(z b))) ∧
        (kind = .type2 → 0 ≤ z' d * x d) := by
      cases hkind : kind with
      | nonnegType1 =>
        refine ⟨zSwap, hzSwapC, ?_, fun i hib hid ↦ ?_, Or.inl ?_, fun h ↦ by simp at h⟩
        · simp [zSwap, hzd]
        · simp [zSwap, Equiv.swap_apply_of_ne_of_ne hib hid]
        · simp [zSwap]
      | type2 =>
        by_cases hsign : 0 ≤ z b * x d
        · refine ⟨zSwap, hzSwapC, ?_, fun i hib hid ↦ ?_, Or.inl ?_, fun _ ↦ ?_⟩
          · simp [zSwap, hzd]
          · simp [zSwap, Equiv.swap_apply_of_ne_of_ne hib hid]
          · simp [zSwap]
          · simpa [zSwap] using hsign
        · have hflip_vec : ∀ i, Function.update (fun _ : Fin n ↦ (1 : ℝ)) d (-1) i = 1 ∨
              Function.update (fun _ : Fin n ↦ (1 : ℝ)) d (-1) i = -1 := fun i ↦ by
            by_cases hi : i = d
            · right; simp [hi]
            · left; simp [hi]
          have hflipC :
              BoxProjection.signFlip (Function.update (fun _ : Fin n ↦ (1 : ℝ)) d (-1))
                zSwap ∈ C :=
            hC.signFlip_mem hkind hflip_vec hzSwapC
          refine ⟨_, hflipC, ?_, fun i hib hid ↦ ?_, Or.inr ⟨rfl, ?_⟩, fun _ ↦ ?_⟩
          · simp [BoxProjection.signFlip_apply, Function.update_of_ne hbd, zSwap, hzd]
          · simp [BoxProjection.signFlip_apply, Function.update_of_ne hid, zSwap,
              Equiv.swap_apply_of_ne_of_ne hib hid]
          · simp [BoxProjection.signFlip_apply, zSwap]
          · simp only [BoxProjection.signFlip_apply, Function.update_self, zSwap, permVec_apply,
              Equiv.swap_apply_right, neg_mul]
            linarith
    obtain ⟨z', hz'C, hz'b, hz'other, hz'd_cases, hz'type2⟩ := hchoose
    refine ⟨z', hz'C, fun d' hd' ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · rw [Finset.mem_sdiff] at hd'
      have hd'ne_d : d' ≠ d := by
        intro heq
        exact hd'.2 (heq ▸ Finset.mem_image_of_mem g (Finset.mem_insert_self b S))
      have hd'ne_b : d' ≠ b := fun heq ↦ hb_not_T (heq ▸ (Finset.mem_sdiff.mp hd'.1).1)
      have hd'not_S : d' ∉ S.image g := fun h ↦
        hd'.2 (Finset.image_subset_image (Finset.subset_insert b S) h)
      rw [hz'other d' hd'ne_b hd'ne_d]
      exact hz_D d' (Finset.mem_sdiff.mpr ⟨hd'.1, hd'not_S⟩)
    · by_cases hib : i = b
      · rw [hib, hz'b]
      · have hid : i ≠ d := fun h ↦ hi (Finset.mem_union_left _ (h ▸ hd_T))
        rw [hz'other i hib hid]
        refine hz_supp i fun hi' ↦ hi ?_
        rcases Finset.mem_union.mp hi' with hiT | hiBS
        · exact Finset.mem_union_left _ hiT
        · rw [Finset.mem_sdiff] at hiBS
          exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨hiBS.1, fun h ↦ by
              rcases Finset.mem_insert.mp h with rfl | hS
              · exact hib rfl
              · exact hiBS.2 hS⟩)
    · refine le_trans ?_ hz_norm
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have hsum_diff :
          (∑ i : Fin n, (z' i - x i) ^ 2) - ∑ i : Fin n, (z i - x i) ^ 2 =
            ((z' b - x b) ^ 2 + (z' d - x d) ^ 2) - ((z b - x b) ^ 2 + (z d - x d) ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        have hpair_sum :
            Finset.sum ({b, d} : Finset (Fin n))
              (fun i ↦ (z' i - x i) ^ 2 - (z i - x i) ^ 2) =
            ((z' b - x b) ^ 2 + (z' d - x d) ^ 2) - ((z b - x b) ^ 2 + (z d - x d) ^ 2) := by
          rw [Finset.sum_pair hbd]
          ring
        rw [← hpair_sum]
        refine (Finset.sum_subset (Finset.subset_univ {b, d}) fun i _ hi ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hz'other i hi.1 hi.2, sub_self]
      have hpair_nonpos :
          ((z' b - x b) ^ 2 + (z' d - x d) ^ 2) - ((z b - x b) ^ 2 + (z d - x d) ^ 2) ≤ 0 := by
        have hz'd_sq : z' d ^ 2 = z b ^ 2 := by
          rcases hz'd_cases with h | ⟨_, h⟩
          · rw [h]
          · rw [h]; ring
        have hprod : z b * x b ≤ z' d * x d := by
          cases hkind : kind with
          | nonnegType1 =>
            have hzb_nn : 0 ≤ z b := hC.nonneg_of_nonnegType1 hkind hzC b
            have hzd_eq : z' d = z b := by
              rcases hz'd_cases with h | ⟨hc, _⟩
              · exact h
              · simp [hkind] at hc
            have hxb_le : x b ≤ x d :=
              (le_abs_self (x b)).trans ((hTc_lt b hb_not_T).le.trans (hnonneg_ge hkind d hd_T))
            rw [hzd_eq]
            exact mul_le_mul_of_nonneg_left hxb_le hzb_nn
          | type2 =>
            have hzd_abs : |z' d| = |z b| := by
              rcases hz'd_cases with h | ⟨_, h⟩ <;> simp [h]
            have hzd_xd_eq : z' d * x d = |z b| * |x d| := by
              have hnonneg := hz'type2 hkind
              rw [← abs_of_nonneg hnonneg, abs_mul, hzd_abs]
            have hxb_lt : |x b| ≤ |x d| := (hTc_lt b hb_not_T).le.trans (hT_ge d hd_T)
            rw [hzd_xd_eq]
            exact (le_abs_self _).trans ((abs_mul (z b) (x b)).le.trans
              (mul_le_mul_of_nonneg_left hxb_lt (abs_nonneg _)))
        rw [hz'b, hzd]
        linarith [hz'd_sq]
      simp only [PiLp.sub_apply]
      linarith

/-- **Local stability of sparse projections.** Near any
full-support feasible point $\hat{x} \in C \cap C_s$ with $T = I_1(\hat{x})$, the lifted
restricted convex projection $U_T \mathrm{proj}_{C_T}(x_T)$ selects a sparse projection in
`NormedSpace.metricProjSet (C ∩ sparseSet n s) x`, converges to $\hat{x}$ as $x \to \hat{x}$,
and eventually has exact support $T$. -/
theorem exists_metricProjSet_restricted_near_fullSupport {kind : SymmetryKind}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsSymmetricConstraint kind C)
    {s : ℕ} {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : xHat ∈ C ∩ sparseSet n s)
    (hfull : IsFullSupport s xHat) :
    let T := activeSupport xHat
    let sel : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ embedSupport T (Optimization.metricProj (restrictedSet C T) (restrictSupport T x))
    (∃ δ > 0, ∀ x, ‖x - xHat‖ < δ →
      sel x ∈ NormedSpace.metricProjSet (C ∩ sparseSet n s) x ∧ IsSuperSupport s (sel x) T) ∧
    Tendsto sel (𝓝 xHat) (𝓝 xHat) ∧
    ∃ δ' > 0, ∀ x, ‖x - xHat‖ < δ' → activeSupport (sel x) = T := by
  classical
  intro T sel
  have hTcard : T.card = s := by
    rw [card_activeSupport_eq_l0Norm, isFullSupport_iff.mp hfull]
  have hxHat_T : restrictSupport T xHat ∈ restrictedSet C T :=
    restrictSupport_mem_restrictedSet hxHat.1 Finset.Subset.rfl
  have hCT_ne : (restrictedSet C T).Nonempty := ⟨restrictSupport T xHat, hxHat_T⟩
  have hsel_mem_sparse : ∀ x, sel x ∈ C ∩ sparseSet n s := fun x ↦ by
    have hm : Optimization.metricProj (restrictedSet C T) (restrictSupport T x) ∈
        restrictedSet C T :=
      Optimization.metricProj_mem hCT_ne (isClosed_restrictedSet hC.isClosed T)
        (convex_restrictedSet hC.convex T) _
    refine ⟨mem_restrictedSet_iff.mp hm, ?_⟩
    rw [mem_sparseSet_iff, ← hTcard]
    exact l0Norm_embedSupport_le T _
  have hsel_super : ∀ x, IsSuperSupport s (sel x) T := fun x ↦
    ⟨hTcard, activeSupport_embedSupport_subset T _⟩
  have hsel_xHat : sel xHat = xHat := by
    have hfix : Optimization.metricProj (restrictedSet C T) (restrictSupport T xHat) =
        restrictSupport T xHat := Optimization.metricProj_eq_self hxHat_T
    simp only [sel, hfix]
    exact embedSupport_restrictSupport_of_subset Finset.Subset.rfl
  have hcont : Continuous sel :=
    (embedSupport T).continuous.comp
      ((Optimization.continuous_metricProj (restrictedSet C T)).comp (restrictSupport T).continuous)
  have htend : Tendsto sel (𝓝 xHat) (𝓝 xHat) := by
    simpa only [hsel_xHat] using (hcont.continuousAt (x := xHat)).tendsto
  have hdelta_proj : ∃ δ > 0, ∀ x, ‖x - xHat‖ < δ →
      sel x ∈ NormedSpace.metricProjSet (C ∩ sparseSet n s) x ∧ IsSuperSupport s (sel x) T := by
    by_cases hTne : T.Nonempty
    · let m : ℝ := T.inf' hTne fun i ↦ |xHat i|
      have hm_pos : 0 < m := by
        obtain ⟨i, hiT, hi_eq⟩ := T.exists_mem_eq_inf' hTne fun i ↦ |xHat i|
        change 0 < T.inf' hTne fun i ↦ |xHat i|
        rw [hi_eq, abs_pos]
        exact mem_activeSupport_iff.mp hiT
      refine ⟨m / 2, by positivity, fun x hx ↦
        ⟨mem_metricProjSet_iff_forall_norm_le.mpr ⟨hsel_mem_sparse x, fun y hy ↦ ?_⟩,
          hsel_super x⟩⟩
      have hcoord : ∀ k : Fin n, |x k - xHat k| < m / 2 := fun k ↦
        (EuclideanSpace.abs_apply_le_pi_norm (x - xHat) k).trans_lt
          ((EuclideanSpace.pi_norm_le_norm (x - xHat)).trans_lt hx)
      have hT_ge : ∀ i ∈ T, m / 2 ≤ |x i| := fun i hi ↦ by
        have hmi : m ≤ |xHat i| := Finset.inf'_le (fun j ↦ |xHat j|) hi
        have htri := abs_sub_abs_le_abs_sub (xHat i) (x i)
        rw [abs_sub_comm] at htri
        linarith [hcoord i]
      have hTc_lt : ∀ j ∉ T, |x j| < m / 2 := fun j hj ↦ by
        have hj0 : xHat j = 0 := by
          by_contra hne
          exact hj (mem_activeSupport_iff.mpr hne)
        simpa [hj0] using hcoord j
      have hnonneg_ge : kind = .nonnegType1 → ∀ i ∈ T, m / 2 ≤ x i := by
        intro hkind i hi
        have hxHat_nn : 0 ≤ xHat i := hC.nonneg_of_nonnegType1 hkind hxHat.1 i
        have hmi : m ≤ xHat i := by
          have hle := Finset.inf'_le (fun j ↦ |xHat j|) hi
          rwa [abs_of_nonneg hxHat_nn] at hle
        have hc := abs_le.mp (hcoord i).le
        linarith
      obtain ⟨y', hy'C, hy'_supp, hy'_norm⟩ :=
        exists_swap_into_support_le_norm hC hfull hT_ge hTc_lt hnonneg_ge hy
      have hsel_sq : ‖sel x - x‖ ^ 2 ≤ ‖y' - x‖ ^ 2 :=
        norm_sq_restricted_proj_le hC.isClosed hC.convex hCT_ne hy'C hy'_supp
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsel_sq.trans hy'_norm)
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      refine ⟨1, zero_lt_one, fun x _ ↦
        ⟨mem_metricProjSet_iff_forall_norm_le.mpr ⟨hsel_mem_sparse x, fun y hy ↦ ?_⟩,
          hsel_super x⟩⟩
      have hy_supp : activeSupport y ⊆ T := by
        have h0 : EuclideanSpace.l0Norm y = 0 := by
          have hs0 : s = 0 := by simpa [hTne] using hTcard.symm
          exact Nat.eq_zero_of_le_zero (hs0 ▸ mem_sparseSet_iff.mp hy.2)
        rw [← card_activeSupport_eq_l0Norm, Finset.card_eq_zero] at h0
        simp [h0]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (norm_sq_restricted_proj_le hC.isClosed hC.convex hCT_ne hy.1 hy_supp)
  have hdelta_supp : ∃ δ' > 0, ∀ x, ‖x - xHat‖ < δ' → activeSupport (sel x) = T := by
    by_cases hTne : T.Nonempty
    · let m : ℝ := T.inf' hTne fun i ↦ |xHat i|
      have hm_pos : 0 < m := by
        obtain ⟨i, hiT, hi_eq⟩ := T.exists_mem_eq_inf' hTne fun i ↦ |xHat i|
        change 0 < T.inf' hTne fun i ↦ |xHat i|
        rw [hi_eq, abs_pos]
        exact mem_activeSupport_iff.mp hiT
      obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.tendsto_nhds_nhds.mp htend m hm_pos
      refine ⟨δ', hδ'_pos, fun x hx ↦ Finset.Subset.antisymm
        (activeSupport_embedSupport_subset T _) fun i hiT ↦ ?_⟩
      rw [mem_activeSupport_iff]
      intro h0
      have hdist : ‖sel x - xHat‖ < m := by
        simpa only [dist_eq_norm] using hδ' (by simpa only [dist_eq_norm] using hx)
      have hi_abs : |xHat i| < m := by
        have habs := EuclideanSpace.abs_apply_le_pi_norm (sel x - xHat) i
        have hle := EuclideanSpace.pi_norm_le_norm (sel x - xHat)
        have hsub : |xHat i| = |(sel x - xHat) i| := by simp [h0]
        linarith
      linarith [Finset.inf'_le (fun j ↦ |xHat j|) hiT]
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      exact ⟨1, zero_lt_one, fun x _ ↦
        Finset.Subset.antisymm (activeSupport_embedSupport_subset T _) (by simp [hTne])⟩
  exact ⟨hdelta_proj, htend, hdelta_supp⟩

end SparseProjectionStability

/-! ### 3. Concrete symmetric constraint sets and compact subproblem attainment -/

section ConcreteSymmetricConstraints

/-- The zero vector belongs to `sparseSet n s` for all `n` and `s`. -/
theorem zero_mem_sparseSet (n s : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ sparseSet n s := by
  rw [mem_sparseSet_iff, EuclideanSpace.l0Norm_zero]
  exact Nat.zero_le s

/-- The whole space `Set.univ` is a type-2 symmetric constraint set. -/
theorem isSymmetricConstraint_univ {n : ℕ} :
    IsSymmetricConstraint .type2 (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
  ⟨isClosed_univ, convex_univ, fun _ _ _ ↦ Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- `Set.univ ∩ sparseSet n s` is nonempty for all `n` and `s`. -/
theorem nonempty_univ_inter_sparseSet (n s : ℕ) :
    ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ∩ sparseSet n s).Nonempty :=
  ⟨0, Set.mem_univ _, zero_mem_sparseSet n s⟩

/-- The nonnegative orthant $\{x \in \mathbb{R}^n : x_i \ge 0\ \forall i\}$, defined via the
canonical `ProperCone.nonnegOrthant`. -/
@[expose, nolint defsWithUnderscore]
def nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) :
    nonnegOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} := rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- The zero vector lies in `nonnegOrthant n`. -/
theorem zero_mem_nonnegOrthant (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ nonnegOrthant n :=
  (ProperCone.nonnegOrthant (Fin n)).zero_mem

/-- `nonnegOrthant n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) :=
  (ProperCone.nonnegOrthant (Fin n)).isClosed

/-- `nonnegOrthant n` is convex over `ℝ`. -/
theorem convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) :=
  (ProperCone.nonnegOrthant (Fin n)).convex

/-- `nonnegOrthant n` is a nonnegative type-1 symmetric constraint set. -/
theorem isSymmetricConstraint_nonnegOrthant {n : ℕ} :
    IsSymmetricConstraint .nonnegType1 (nonnegOrthant n) :=
  ⟨isClosed_nonnegOrthant n, convex_nonnegOrthant n,
    fun _ π hx i ↦ hx (π i), fun _ hx i ↦ hx i⟩

/-- `nonnegOrthant n ∩ sparseSet n s` is nonempty for all `n` and `s`. -/
theorem nonempty_nonnegOrthant_inter_sparseSet (n s : ℕ) :
    (nonnegOrthant n ∩ sparseSet n s).Nonempty :=
  ⟨0, zero_mem_nonnegOrthant n, zero_mem_sparseSet n s⟩

/-- `Optimization.stdSimplex (Fin n)` is a nonnegative type-1 symmetric constraint set. -/
theorem isSymmetricConstraint_stdSimplex {n : ℕ} :
    IsSymmetricConstraint .nonnegType1 (Optimization.stdSimplex (Fin n)) := by
  refine ⟨Optimization.isClosed_stdSimplex, Optimization.convex_stdSimplex,
    fun x π hx ↦ ⟨fun i ↦ hx.1 (π i), ?_⟩, fun _ hx i ↦ hx.1 i⟩
  simpa only [permVec_apply] using (Equiv.sum_comp π (fun i ↦ x i)).trans hx.2

/-- For `0 < n` and `1 ≤ s`, `Optimization.stdSimplex (Fin n) ∩ sparseSet n s` is nonempty. -/
theorem nonempty_stdSimplex_inter_sparseSet {n s : ℕ} (hn : 0 < n) (hs : 1 ≤ s) :
    (Optimization.stdSimplex (Fin n) ∩ sparseSet n s).Nonempty := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  refine ⟨e₀, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · by_cases hi : i = i₀ <;> simp [e₀, PiLp.single_apply, hi]
  · simp [e₀, PiLp.single_apply]
  · rw [mem_sparseSet_iff, EuclideanSpace.l0Norm_single_of_ne_zero i₀ one_ne_zero]
    exact hs

/-- Any closed Euclidean ball `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r` is compact. -/
theorem isCompact_closedBall (n : ℕ) (r : ℝ) :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
  ProperSpace.isCompact_closedBall 0 r

/-- Every closed $\ell_2$ ball centered at the origin is a type-2 symmetric constraint set. -/
theorem isSymmetricConstraint_closedBall {n : ℕ} {r : ℝ} :
    IsSymmetricConstraint .type2 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
  refine ⟨Metric.isClosed_closedBall, convex_closedBall 0 r, fun x π hx ↦ ?_, fun x y hy hx ↦ ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right, norm_permVec] using hx
  · simpa only [Metric.mem_closedBall, dist_zero_right, BoxProjection.norm_signFlip hy x] using hx

/-- For `0 ≤ r`, `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ sparseSet n s` is nonempty.
-/
theorem nonempty_closedBall_inter_sparseSet (n s : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ sparseSet n s).Nonempty :=
  ⟨0, Metric.mem_closedBall_self hr, zero_mem_sparseSet n s⟩

/-- Closed $\ell_p$ ball $\{x \in \mathbb{R}^n : \|x\|_p \le r\}$ for $p \in [1, \infty]$. -/
@[expose, nolint defsWithUnderscore]
def lpClosedBall (n : ℕ) (p : ℝ≥0∞) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖WithLp.toLp p (fun i ↦ x i)‖ ≤ r}

/-- Definitional unfolding of `lpClosedBall`. -/
theorem lpClosedBall_def (n : ℕ) (p : ℝ≥0∞) (r : ℝ) :
    lpClosedBall n p r = {x : EuclideanSpace ℝ (Fin n) | ‖WithLp.toLp p (fun i ↦ x i)‖ ≤ r} :=
  rfl

/-- Membership characterization for `lpClosedBall`. -/
@[simp, grind =]
theorem mem_lpClosedBall_iff {n : ℕ} {p : ℝ≥0∞} {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpClosedBall n p r ↔ ‖WithLp.toLp p (fun i ↦ x i)‖ ≤ r := Iff.rfl

/-- For `0 ≤ r` and `Fact (1 ≤ p)`, the origin lies in `lpClosedBall n p r`. -/
theorem zero_mem_lpClosedBall (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ} (hr : 0 ≤ r) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ lpClosedBall n p r := by
  rw [mem_lpClosedBall_iff,
    show (fun i ↦ (0 : EuclideanSpace ℝ (Fin n)) i) = (0 : Fin n → ℝ) from rfl,
    WithLp.toLp_zero, norm_zero]
  exact hr

/-- `lpClosedBall n p r` is closed in `EuclideanSpace ℝ (Fin n)` for `Fact (1 ≤ p)`. -/
theorem isClosed_lpClosedBall (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) :
    IsClosed (lpClosedBall n p r) :=
  isClosed_le (continuous_norm.comp ((PiLp.continuous_toLp p _).comp
    (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ))) continuous_const

/-- `lpClosedBall n p r` is convex over `ℝ` for `Fact (1 ≤ p)`. -/
theorem convex_lpClosedBall (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) :
    Convex ℝ (lpClosedBall n p r) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] PiLp p (fun _ : Fin n ↦ ℝ) :=
    { toFun := fun x ↦ WithLp.toLp p (fun i ↦ x i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpre : lpClosedBall n p r = L ⁻¹' Metric.closedBall 0 r := by
    ext x
    simp only [mem_lpClosedBall_iff, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    rfl
  rw [hpre]
  exact (convex_closedBall (0 : PiLp p (fun _ : Fin n ↦ ℝ)) r).linear_preimage L

private lemma norm_toLp_permVec {n : ℕ} (p : ℝ≥0∞) (hp : Fact (1 ≤ p))
    (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp p (fun i ↦ permVec π x i)‖ = ‖WithLp.toLp p (fun i ↦ x i)‖ := by
  rcases p.dichotomy with rfl | hp1
  · simp only [PiLp.norm_eq_ciSup, permVec_apply]
    exact Equiv.iSup_comp (g := fun i ↦ ‖x i‖) π
  · have hpos : 0 < p.toReal := zero_lt_one.trans_le hp1
    simp only [PiLp.norm_eq_sum hpos, permVec_apply]
    rw [Equiv.sum_comp π fun i ↦ ‖x i‖ ^ p.toReal]

private lemma norm_toLp_signFlip {n : ℕ} (p : ℝ≥0∞) (hp : Fact (1 ≤ p))
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp p (fun i ↦ BoxProjection.signFlip y x i)‖ =
      ‖WithLp.toLp p (fun i ↦ x i)‖ := by
  have hnorm : ∀ i, ‖BoxProjection.signFlip y x i‖ = ‖x i‖ := fun i ↦ by
    simp only [Real.norm_eq_abs, BoxProjection.abs_signFlip_apply hy x i]
  rcases p.dichotomy with rfl | hp1
  · simp only [PiLp.norm_eq_ciSup, hnorm]
  · simp only [PiLp.norm_eq_sum (zero_lt_one.trans_le hp1), hnorm]

/-- Every closed $\ell_p$ ball centered at the origin (`1 ≤ p`) is a type-2 symmetric constraint
set. -/
theorem isSymmetricConstraint_lpClosedBall {n : ℕ} (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] {r : ℝ} :
    IsSymmetricConstraint .type2 (lpClosedBall n p r) :=
  ⟨isClosed_lpClosedBall n p r, convex_lpClosedBall n p r,
    fun x π hx ↦ (norm_toLp_permVec p hp π x).le.trans hx,
    fun x _ hy hx ↦ (norm_toLp_signFlip p hp hy x).le.trans hx⟩

/-- For `0 ≤ r` and `Fact (1 ≤ p)`, `lpClosedBall n p r ∩ sparseSet n s` is nonempty. -/
theorem nonempty_lpClosedBall_inter_sparseSet (n s : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ}
    (hr : 0 ≤ r) : (lpClosedBall n p r ∩ sparseSet n s).Nonempty :=
  ⟨0, zero_mem_lpClosedBall n p hr, zero_mem_sparseSet n s⟩

/-- For `Fact (1 ≤ p)`, `lpClosedBall n p r` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_lpClosedBall (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) :
    IsCompact (lpClosedBall n p r) :=
  (Optimization.isCompact_closedBox (fun _ : Fin n ↦ -r) (fun _ ↦ r)).of_isClosed_subset
    (isClosed_lpClosedBall n p r) fun x hx i ↦ abs_le.mp <| by
      simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (WithLp.toLp p (fun j ↦ x j)) i).trans hx

/-- Centered hyperbox `Optimization.closedBox (fun _ : Fin n ↦ -a) (fun _ ↦ a)` is a type-2
symmetric constraint set. -/
theorem isSymmetricConstraint_centered_closedBox {n : ℕ} {a : ℝ} :
    IsSymmetricConstraint .type2 (Optimization.closedBox (fun _ : Fin n ↦ -a) (fun _ ↦ a)) := by
  refine ⟨Optimization.isClosed_closedBox _ _, Optimization.convex_closedBox _ _,
    fun x π hx i ↦ hx (π i), fun x y hy hx i ↦ ?_⟩
  rw [Optimization.mem_closedBox_iff] at hx
  rw [Set.mem_Icc, ← abs_le, BoxProjection.abs_signFlip_apply hy x i, abs_le]
  exact hx i

/-- For `0 ≤ a`,
`Optimization.closedBox (fun _ : Fin n ↦ -a) (fun _ ↦ a) ∩ sparseSet n s` is nonempty. -/
theorem nonempty_centered_closedBox_inter_sparseSet (n s : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (Optimization.closedBox (fun _ : Fin n ↦ -a) (fun _ ↦ a) ∩ sparseSet n s).Nonempty :=
  ⟨0, fun _ ↦ ⟨neg_nonpos.mpr ha, ha⟩, zero_mem_sparseSet n s⟩

/-- If `C` is compact, then `liftedFixedSupport C T` is compact. -/
theorem isCompact_liftedFixedSupport {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsCompact C) (T : Finset (Fin n)) : IsCompact (liftedFixedSupport C T) :=
  hC.of_isClosed_subset (isClosed_liftedFixedSupport hC.isClosed T) fun _ hx ↦ hx.1

/-- If `C` is compact, then `restrictedSet C T` is compact. -/
theorem isCompact_restrictedSet {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsCompact C) (T : Finset (Fin n)) : IsCompact (restrictedSet C T) :=
  (embedSupport T).isometry.isClosedEmbedding.isCompact_preimage hC

/-- When `C` is compact, the image of `liftedFixedSupport C T` under any continuous objective
is bounded below. -/
theorem bddBelow_image_liftedFixedSupport_of_isCompact {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) (T : Finset (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (liftedFixedSupport C T)) :
    BddBelow (f '' liftedFixedSupport C T) :=
  ((isCompact_liftedFixedSupport hC T).image_of_continuousOn hf).bddBelow

/-- When `C` is compact and `liftedFixedSupport C T` is nonempty, any continuous objective
attains its minimum on the restricted ZCW subproblem feasible set `liftedFixedSupport C T`. -/
theorem exists_isMinOn_liftedFixedSupport_of_isCompact {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) {T : Finset (Fin n)}
    (hne : (liftedFixedSupport C T).Nonempty) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (liftedFixedSupport C T)) :
    ∃ z ∈ liftedFixedSupport C T, IsMinOn f (liftedFixedSupport C T) z :=
  (isCompact_liftedFixedSupport hC T).exists_isMinOn hne hf

end ConcreteSymmetricConstraints

end Papers.arxiv_2606_28124
