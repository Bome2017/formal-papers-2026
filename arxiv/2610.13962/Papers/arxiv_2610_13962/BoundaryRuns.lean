module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Agarwal, "A Power-Diagram Upper Bound
   for Twenty-Six Variable-Radius Disks in a Square", arXiv:2610.13962 (v1),
   https://arxiv.org/abs/2610.13962. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13962.EulerBudget
public import Papers.arxiv_2610_13962.FourTransitions
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.LeftRight

/-!
# Boundary Cells, Open Boundary Runs, and the Four-Transition Corner Cycle
Formalizes Lemma `\label{lem:boundary-runs}` on boundary cells and open boundary runs of generic
clipped power diagrams in $Q = [0, 1]^2$, the $T \ge 4$ bound for distinct corner owners, and the
$T = 4$ corner-cycle exterior-angle sum (`sections/proof.tex`, lines 169--192, 391--402, 547--608).
## Source correspondence
- `sections/proof.tex` (`\label{lem:boundary-runs}`, lines 169--192, 391--402, 547--608):
  `IsUnitSquareDiskPacking.three_le_card_boundaryCells`, `squareBoundaryParam`,
  `IsGenericClippedPowerDiagram.openBoundaryRun`, `IsGenericClippedPowerDiagram.runOwner`,
  `IsUnitSquareDiskPacking.card_boundaryCells_le_transitionCount`,
  `IsGenericClippedPowerDiagram.even_ncard_incident_transitions`,
  `IsUnitSquareDiskPacking.exists_fourTransition_corner_angles`.
-/

public section
namespace Papers.arxiv_2610_13962
open EuclideanGeometry Filter Function MeasureTheory Metric Polygon Real Set
open scoped RealInnerProductSpace Topology
section ThreeBoundaryCells
variable {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
private lemma ball_disjoint_other_clippedPowerCell (h : IsUnitSquareDiskPacking z r) {c i : Fin n}
    (hci : c ≠ i) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ ball (z c) (r c)) :
    p ∉ clippedPowerCell z r i := fun hpi ↦ by
  have hle := (mem_clippedPowerCell_iff_laguerrePower.mp hpi).2 c
  rw [laguerrePower_def, laguerrePower_def] at hle
  have htri := dist_comm (z c) p ▸ dist_triangle (z c) p (z i); have hpc := mem_ball.mp hp
  have h1 := (sq_lt_sq₀ dist_nonneg (h.radius_nonneg c)).mpr hpc
  have h2 : (r i) ^ 2 < dist p (z i) ^ 2 :=
    (sq_lt_sq₀ (h.radius_nonneg i) dist_nonneg).mpr (by linarith [h.add_radius_le_dist hci])
  linarith
private lemma exists_pos_ray_mem_frontier {p v : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ interior unitCoordSquare) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ frontier unitCoordSquare := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ p + t • v; set S : Set ℝ := f ⁻¹' unitCoordSquare
  have hf : Continuous f := by fun_prop
  have hpQ : p ∈ unitCoordSquare := interior_subset hp; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hS_bdd : BddAbove S := ⟨2 / ‖v‖, fun t ht ↦ by
    rcases le_or_gt t 0 with ht0 | ht_pos; · exact ht0.trans (by positivity)
    obtain ⟨⟨qx0, qx1⟩, ⟨qy0, py1'⟩⟩ := mem_unitCoordSquare_iff.mp ht
    obtain ⟨⟨px0, px1⟩, ⟨py0, py1⟩⟩ := mem_unitCoordSquare_iff.mp hpQ
    have hd : dist (f t) p ^ 2 ≤ 2 := by rw [dist_sq_eq]; nlinarith
    rw [dist_eq_norm, show f t - p = t • v from add_sub_cancel_left p _, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hd
    exact (le_div_iff₀ hv_pos).mpr (by nlinarith [mul_pos ht_pos hv_pos])⟩
  have hstep : ∀ s, f s ∈ interior unitCoordSquare → ∃ δ > 0, s + δ ∈ S := fun s hs ↦ by
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
      (hf.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hs))
    exact ⟨ε / 2, half_pos hε, preimage_mono interior_subset <| hb <| by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith⟩
  obtain ⟨δ₀, hδ₀, hmem0⟩ := hstep 0 (by simpa [f] using hp)
  refine ⟨sSup S, hδ₀.trans_le (le_csSup hS_bdd (by simpa using hmem0)),
    isClosed_unitCoordSquare.frontier_eq.symm ▸
      ⟨(isClosed_unitCoordSquare.preimage hf).csSup_mem ⟨0, by simp [f, hpQ]⟩ hS_bdd, fun hi ↦ ?_⟩⟩
  obtain ⟨δ, hδ, hmem'⟩ := hstep (sSup S) hi; linarith [le_csSup hS_bdd hmem']
/-- Any unit-square packing of $n \ge 3$ disks has at least three boundary cells. -/
theorem IsUnitSquareDiskPacking.three_le_card_boundaryCells (h : IsUnitSquareDiskPacking z r)
    (hn : 3 ≤ n) : 3 ≤ (boundaryCells z r).card := by
  by_contra hlt; obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_superset_card_eq
    (s := boundaryCells z r) (by omega) (by rw [Fintype.card_fin]; omega : 2 ≤ Fintype.card (Fin n))
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hB_card
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({a, b} : Finset (Fin n)))
    (t := Finset.univ) (by rw [Finset.card_pair hab, Finset.card_fin]; omega)
  have hca : c ≠ a := fun e ↦ hc (by simp [e]); have hcb : c ≠ b := fun e ↦ hc (by simp [e])
  have hq_ab : ∀ q ∈ frontier unitCoordSquare,
      q ∈ clippedPowerCell z r a ∨ q ∈ clippedPowerCell z r b := fun q hq ↦ by
    obtain ⟨i, hqi⟩ := mem_iUnion.mp
      (iUnion_clippedPowerCell (by omega) z r ▸ (isClosed_unitCoordSquare.frontier_eq ▸ hq).1)
    rcases Finset.mem_insert.mp (hB_sub (mem_boundaryCells_iff.mpr ⟨q, hqi, hq⟩)) with rfl | hb' <;>
      [exact Or.inl hqi; exact Or.inr (Finset.mem_singleton.mp hb' ▸ hqi)]
  let H := {x : EuclideanSpace ℝ (Fin 2) |
    ⟪(2 : ℝ) • (z b - z a), x⟫ = ‖z b‖ ^ 2 - (r b) ^ 2 - (‖z a‖ ^ 2 - (r a) ^ 2)}
  have hdiff_ne : (ball (z c) (r c) \ H).Nonempty := by_contra fun hemp ↦
    (measure_ball_pos volume (z c) (h.radius_pos c)).ne' <| measure_mono_null
      (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hemp))
      (h.volume_radicalHyperplane_eq_zero hab)
  obtain ⟨p, hp_ball, hp_notH⟩ := hdiff_ne
  have hp_ne : laguerrePower (z a) ((r a) ^ 2) p ≠ laguerrePower (z b) ((r b) ^ 2) p := fun heq ↦
    hp_notH <| by
      simp only [H, mem_ofPred_eq, real_inner_smul_left, inner_sub_left]
      rw [laguerrePower_def, laguerrePower_def, dist_eq_norm, dist_eq_norm, norm_sub_sq_real,
        norm_sub_sq_real, real_inner_comm (z a) p, real_inner_comm (z b) p] at heq; linarith
  clear hB_sub hB_card hc H hp_notH
  wlog hlt_pow : laguerrePower (z a) ((r a) ^ 2) p < laguerrePower (z b) ((r b) ^ 2) p
    generalizing a b
  · exact this b a hab.symm hcb hca (fun q hq ↦ (hq_ab q hq).symm) hp_ne.symm
      ((lt_or_gt_of_ne hp_ne).resolve_left hlt_pow)
  have hp_int : p ∈ interior unitCoordSquare := isOpen_ball.subset_interior_iff.mpr
    (ball_subset_closedBall.trans (h.closedBall_subset c)) hp_ball
  let v : EuclideanSpace ℝ (Fin 2) := planarPoint (-(z b 1 - z a 1)) (z b 0 - z a 0)
  have hv_ne : v ≠ 0 := fun hv0 ↦ (h.center_ne_of_ne hab.symm) <| by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hv0
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hv0
    ext k; fin_cases k <;> simp [v] at h0 h1 ⊢ <;> linarith
  obtain ⟨t₁, ht₁, hq₁⟩ := exists_pos_ray_mem_frontier hp_int hv_ne
  obtain ⟨t₂, ht₂, hq₂⟩ := exists_pos_ray_mem_frontier hp_int (neg_ne_zero.mpr hv_ne)
  have hnot_b : ∀ s : ℝ, p + s • v ∉ clippedPowerCell z r b := fun s hs ↦ by
    have hinv : laguerrePower (z a) ((r a) ^ 2) (p + s • v) -
        laguerrePower (z b) ((r b) ^ 2) (p + s • v) =
        laguerrePower (z a) ((r a) ^ 2) p - laguerrePower (z b) ((r b) ^ 2) p := by
      dsimp [v]; simp only [laguerrePower_def, dist_sq_eq, PiLp.add_apply, PiLp.smul_apply,
        planarPoint_apply_zero, planarPoint_apply_one, smul_eq_mul]; ring
    linarith [(mem_clippedPowerCell_iff_laguerrePower.mp hs).2 a]
  have hcomb : (t₂ / (t₁ + t₂)) • (p + t₁ • v) + (t₁ / (t₁ + t₂)) • (p + t₂ • (-v)) = p := by
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    field_simp [(add_pos ht₁ ht₂).ne']; ring
  exact ball_disjoint_other_clippedPowerCell h hca hp_ball <| hcomb ▸
    (convex_clippedPowerCell z r a) ((hq_ab _ hq₁).resolve_right (hnot_b t₁))
      ((hq_ab _ hq₂).resolve_right (by simpa [smul_neg, ← neg_smul] using hnot_b (-t₂)))
      (by positivity) (by positivity) (by field_simp [(add_pos ht₁ ht₂).ne']; ring)
end ThreeBoundaryCells
section SquareBoundaryParam
/-- Counterclockwise 4-periodic parameterization of $\partial Q = \mathrm{frontier}([0, 1]^2)$. -/
noncomputable def squareBoundaryParam (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let u := s - 4 * (⌊s / 4⌋ : ℝ)
  if u < 1 then planarPoint u 0 else if u < 2 then planarPoint 1 (u - 1)
  else if u < 3 then planarPoint (3 - u) 1 else planarPoint 0 (4 - u)
/-- Definitional unfolding of `squareBoundaryParam`. -/
lemma squareBoundaryParam_def (s : ℝ) : squareBoundaryParam s = (let u := s - 4 * (⌊s / 4⌋ : ℝ)
    if u < 1 then planarPoint u 0 else if u < 2 then planarPoint 1 (u - 1)
    else if u < 3 then planarPoint (3 - u) 1 else planarPoint 0 (4 - u)) := by rfl
/-- `squareBoundaryParam` is periodic with period `4`. -/
theorem periodic_squareBoundaryParam : Periodic squareBoundaryParam 4 := fun s ↦ by
  have hu : (s + 4) - 4 * (⌊(s + 4) / 4⌋ : ℝ) = s - 4 * (⌊s / 4⌋ : ℝ) := by
    rw [show (s + 4) / 4 = s / 4 + 1 by ring, Int.floor_add_one]; push_cast; ring
  dsimp only [squareBoundaryParam]; rw [hu]
private lemma squareBoundaryParam_of_mem_Ico {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 4) :
    squareBoundaryParam s = if s < 1 then planarPoint s 0 else if s < 2 then planarPoint 1 (s - 1)
      else if s < 3 then planarPoint (3 - s) 1 else planarPoint 0 (4 - s) := by
  have hfl : ⌊s / 4⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simp [squareBoundaryParam_def, hfl]
private lemma squareBoundaryParam_eq_affine_on_side (w : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (w.val : ℝ) ((w.val : ℝ) + 1)) : squareBoundaryParam t =
      (1 - (t - w.val)) • unitSquareCorner w + (t - w.val) • unitSquareCorner (finRotate 4 w) := by
  have ⟨hr0, hr1, hr2, hr3⟩ :
      finRotate 4 0 = 1 ∧ finRotate 4 1 = 2 ∧ finRotate 4 2 = 3 ∧ finRotate 4 3 = 0 := by decide
  have hI {s : ℝ} (h0 : 0 ≤ s) (h4 : s < 4) := squareBoundaryParam_of_mem_Ico ⟨h0, h4⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · fin_cases w
    · rw [hI (by norm_num) (by norm_num)]; ext k; fin_cases k <;> norm_num [hr0]
    · rw [hI (by norm_num) (by norm_num)]; ext k; fin_cases k <;> norm_num [hr1]
    · rw [hI (by norm_num) (by norm_num)]; ext k; fin_cases k <;> norm_num [hr2]
    · change squareBoundaryParam (3 + 1) = _; rw [show (3 : ℝ) + 1 = 0 + 4 by ring,
        periodic_squareBoundaryParam 0, hI (by norm_num) (by norm_num)]
      ext k; fin_cases k <;> norm_num [hr3]
  · rw [hI ((Nat.cast_nonneg _).trans ht.1) (hlt.trans_le (by exact_mod_cast w.isLt))]
    fin_cases w <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, hr0, hr1, hr2, hr3] at ht hlt ⊢; split_ifs <;>
      first | linarith [ht.1, hlt] | (ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitSquareCorner_zero, unitSquareCorner_one,
        unitSquareCorner_two, unitSquareCorner_three, planarPoint_apply_zero,
        planarPoint_apply_one] <;> ring))
/-- `squareBoundaryParam` is continuous on $\mathbb{R}$. -/
theorem continuous_squareBoundaryParam : Continuous squareBoundaryParam := by
  have hIcc : ∀ m : ℤ, ContinuousOn squareBoundaryParam (Icc (m : ℝ) ((m : ℝ) + 1)) := fun m ↦ by
    have hm_nn : 0 ≤ m % 4 := Int.emod_nonneg m (by norm_num)
    have hm_lt : m % 4 < 4 := Int.emod_lt_of_pos m (by norm_num)
    let w : Fin 4 := ⟨(m % 4).toNat, by omega⟩; have hed : m = 4 * (m / 4) + (w.val : ℤ) := by
      have : (w.val : ℤ) = m % 4 := Int.toNat_of_nonneg hm_nn; omega
    have hdecomp : (m : ℝ) = 4 * ((m / 4 : ℤ) : ℝ) + (w.val : ℝ) := by exact_mod_cast hed
    refine (Continuous.continuousOn (f := fun t : ℝ ↦ (1 - (t - (m : ℝ))) • unitSquareCorner w +
      (t - (m : ℝ)) • unitSquareCorner (finRotate 4 w)) (by fun_prop)).congr fun t ht ↦ ?_
    have hper := (periodic_squareBoundaryParam.int_mul (-(m / 4)) t).symm
    rw [show t + ((-(m / 4) : ℤ) : ℝ) * 4 = t - 4 * ((m / 4 : ℤ) : ℝ) by push_cast; ring] at hper
    rw [hper, squareBoundaryParam_eq_affine_on_side w ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      show t - 4 * ((m / 4 : ℤ) : ℝ) - (w.val : ℝ) = t - (m : ℝ) by linarith]
  refine continuous_iff_continuousAt.mpr fun x ↦ continuousAt_iff_continuous_left_right.mpr ?_
  set m : ℤ := ⌊x⌋; have hlo := Int.floor_le x; have hhi := Int.lt_floor_add_one x
  refine ⟨?_, (hIcc m x ⟨hlo, hhi.le⟩).mono_of_mem_nhdsWithin <|
    mem_of_superset (Ico_mem_nhdsGE hhi) fun t ht ↦ ⟨hlo.trans ht.1, ht.2.le⟩⟩
  rcases eq_or_lt_of_le hlo with hx_eq | hx_gt
  · exact (hIcc (m - 1) x ⟨by push_cast; linarith, by push_cast; linarith⟩).mono_of_mem_nhdsWithin
      <| mem_of_superset (Ioc_mem_nhdsLE (show ((m - 1 : ℤ) : ℝ) < x by push_cast; linarith))
        fun t ht ↦ ⟨ht.1.le, by push_cast; linarith [ht.2, hx_eq]⟩
  · exact (hIcc m x ⟨hlo, hhi.le⟩).mono_of_mem_nhdsWithin <|
      mem_of_superset (Ioc_mem_nhdsLE hx_gt) fun t ht ↦ ⟨ht.1.le, ht.2.trans hhi.le⟩
/-- `squareBoundaryParam` maps `0, 1, 2, 3` to `unitSquareCorner c`. -/
@[simp] theorem squareBoundaryParam_natCast_corner (c : Fin 4) :
    squareBoundaryParam (c.val : ℝ) = unitSquareCorner c := by
  simpa using squareBoundaryParam_eq_affine_on_side c ⟨le_rfl, by linarith⟩
/-- `squareBoundaryParam` maps `(w, w + 1)` bijectively onto `openSquareSide w`. -/
theorem bijOn_squareBoundaryParam_openSquareSide (w : Fin 4) :
    BijOn squareBoundaryParam (Ioo (w.val : ℝ) ((w.val : ℝ) + 1)) (openSquareSide w) := by
  refine ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ heq ↦ ?_, fun x hx ↦ ?_⟩
  · rw [openSquareSide_eq_openSegment, openSegment_eq_image]; exact ⟨t - w.val,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      (squareBoundaryParam_eq_affine_on_side w ⟨ht.1.le, ht.2.le⟩).symm⟩
  · rw [squareBoundaryParam_eq_affine_on_side w ⟨ht₁.1.le, ht₁.2.le⟩,
      squareBoundaryParam_eq_affine_on_side w ⟨ht₂.1.le, ht₂.2.le⟩] at heq
    have hdiff : (t₁ - t₂) • (unitSquareCorner (finRotate 4 w) - unitSquareCorner w) = 0 := by
      ext k; have hk := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p k) heq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply] at hk ⊢; linarith
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right <| sub_ne_zero.mpr <|
      injective_unitSquareCorner.ne (show finRotate 4 w ≠ w by fin_cases w <;> decide))
  · rw [openSquareSide_eq_openSegment, openSegment_eq_image] at hx; obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hx
    have hmem : (w.val : ℝ) + θ ∈ Icc (w.val : ℝ) ((w.val : ℝ) + 1) := ⟨by linarith, by linarith⟩
    exact ⟨(w.val : ℝ) + θ, ⟨by linarith, by linarith⟩,
      by simpa using squareBoundaryParam_eq_affine_on_side w hmem⟩
private lemma mem_Ico_four_trichotomy {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 4) :
    (∃ c : Fin 4, t = (c.val : ℝ)) ∨ ∃ w : Fin 4, t ∈ Ioo (w.val : ℝ) ((w.val : ℝ) + 1) := by
  have hk_eq : (⌊t⌋.toNat : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht.1)
  have ht_lt : ⌊t⌋ < 4 := Int.floor_lt.mpr (by norm_num; exact ht.2)
  let w : Fin 4 := ⟨⌊t⌋.toNat, by omega⟩
  have hlo : (w.val : ℝ) ≤ t := by exact_mod_cast (hk_eq.symm ▸ Int.floor_le t)
  have hhi : t < (w.val : ℝ) + 1 := by exact_mod_cast (hk_eq.symm ▸ Int.lt_floor_add_one t)
  exact (eq_or_lt_of_le hlo).imp (fun e ↦ ⟨w, e.symm⟩) (fun hgt ↦ ⟨w, hgt, hhi⟩)
/-- `squareBoundaryParam` maps `[0, 4)` bijectively onto `frontier unitCoordSquare`. -/
theorem bijOn_squareBoundaryParam_Ico_frontier :
    BijOn squareBoundaryParam (Ico (0 : ℝ) 4) (frontier unitCoordSquare) := by
  have hside := bijOn_squareBoundaryParam_openSquareSide
  refine ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ heq ↦ ?_, fun x hx ↦ ?_⟩
  · rw [frontier_unitCoordSquare_eq]; rcases mem_Ico_four_trichotomy ht with ⟨c, rfl⟩ | ⟨w, hw⟩ <;>
      [exact Or.inl (mem_iUnion.mpr ⟨c, squareBoundaryParam_natCast_corner c⟩);
       exact Or.inr (mem_iUnion.mpr ⟨w, (hside w).mapsTo hw⟩)]
  · rcases mem_Ico_four_trichotomy ht₁ with ⟨c₁, rfl⟩ | ⟨w₁, hw₁⟩ <;>
      rcases mem_Ico_four_trichotomy ht₂ with ⟨c₂, rfl⟩ | ⟨w₂, hw₂⟩
    · rw [squareBoundaryParam_natCast_corner, squareBoundaryParam_natCast_corner] at heq
      exact congrArg (fun c : Fin 4 ↦ (c.val : ℝ)) (injective_unitSquareCorner heq)
    · rw [squareBoundaryParam_natCast_corner] at heq
      exact (unitSquareCorner_notMem_openSquareSide c₁ w₂ (heq ▸ (hside w₂).mapsTo hw₂)).elim
    · rw [squareBoundaryParam_natCast_corner] at heq
      exact (unitSquareCorner_notMem_openSquareSide c₂ w₁ (heq.symm ▸ (hside w₁).mapsTo hw₁)).elim
    · have hw_eq : w₁ = w₂ := by_contra fun hne ↦ disjoint_left.mp
        (disjoint_openSquareSide hne) ((hside w₁).mapsTo hw₁) (heq ▸ (hside w₂).mapsTo hw₂)
      subst hw_eq; exact (hside w₁).injOn hw₁ hw₂ heq
  · rw [frontier_unitCoordSquare_eq] at hx; rcases hx with hx | hx
    · obtain ⟨c, rfl⟩ := mem_iUnion.mp hx; exact ⟨c.val,
        ⟨Nat.cast_nonneg _, by exact_mod_cast c.isLt⟩, squareBoundaryParam_natCast_corner c⟩
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hx; obtain ⟨t, ht, rfl⟩ := (hside w).surjOn hw
      exact ⟨t, ⟨(Nat.cast_nonneg _).trans ht.1.le, ht.2.trans_le (by exact_mod_cast w.isLt)⟩, rfl⟩
private lemma squareBoundaryParam_mem_frontier (s : ℝ) :
    squareBoundaryParam s ∈ frontier unitCoordSquare := by
  let u := s - 4 * (⌊s / 4⌋ : ℝ); have hu : u ∈ Ico (0 : ℝ) 4 :=
    ⟨by linarith [Int.floor_le (s / 4)], by linarith [Int.lt_floor_add_one (s / 4)]⟩
  have h : ⌊u / 4⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have e : squareBoundaryParam s = squareBoundaryParam u := by simp [squareBoundaryParam_def, u, h]
  exact e ▸ bijOn_squareBoundaryParam_Ico_frontier.mapsTo hu
end SquareBoundaryParam
section OpenBoundaryRuns
variable {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
private lemma finRotate_val_eq {m : ℕ} (k : Fin m) :
    (finRotate m k).val = if k.val + 1 < m then k.val + 1 else 0 := by
  rcases m with _ | m; · exact k.elim0
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hlt | heq
  · change (finRotate (m + 1) ⟨k.val, hlt.trans_le m.le_succ⟩).val = _
    rw [finRotate_of_lt hlt]; simp [Nat.succ_lt_succ hlt]
  · rw [show k = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext heq, finRotate_last']; simp
private lemma existsUnique_owner_of_mem_frontier_sdiff (hg : IsGenericClippedPowerDiagram z r)
    (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier unitCoordSquare \ boundaryTransitionSet z r) :
    ∃! i : Fin n, x ∈ clippedPowerCell z r i := by
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (iUnion_clippedPowerCell hn z r ▸
    (isClosed_unitCoordSquare.frontier_eq ▸ hx.1).1)
  refine ⟨i₀, hi₀, fun i hi ↦ by_contra fun hne ↦ ?_⟩
  have hx_fr := hx.1; rw [frontier_unitCoordSquare_eq] at hx_fr; rcases hx_fr with hcorner | hside
  · obtain ⟨c, rfl⟩ := mem_iUnion.mp hcorner
    exact hne (((hg.mem_clippedPowerCell_unitSquareCorner_iff hn).mp hi).trans
      ((hg.mem_clippedPowerCell_unitSquareCorner_iff hn).mp hi₀).symm)
  · obtain ⟨w, hw⟩ := mem_iUnion.mp hside
    exact hx.2 (mem_boundaryTransitionSet_iff.mpr ⟨⟨w, hw⟩, i, i₀, hne, hi, hi₀⟩)
/-- Local constancy of cell ownership on connected subsets of $\partial Q \setminus \mathcal{T}$. -/
theorem IsGenericClippedPowerDiagram.existsUnique_owner_of_isConnected_sdiff
    (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) {R : Set (EuclideanSpace ℝ (Fin 2))}
    (hR_conn : IsConnected R) (hR_sub : R ⊆ frontier unitCoordSquare \ boundaryTransitionSet z r) :
    ∃! i : Fin n, R ⊆ clippedPowerCell z r i := by
  obtain ⟨x₀, hx₀⟩ := hR_conn.nonempty
  obtain ⟨i₀, hi₀, hi₀_u⟩ := existsUnique_owner_of_mem_frontier_sdiff hg hn (hR_sub hx₀)
  refine ⟨i₀, fun y hy ↦ by_contra fun hnot ↦ ?_, fun i hi ↦ hi₀_u i (hi hx₀)⟩
  set V : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ j ∈ ({i₀}ᶜ : Set (Fin n)), clippedPowerCell z r j
  have hcov : R ⊆ clippedPowerCell z r i₀ ∪ V := fun x hx ↦ by
    obtain ⟨j, hj, _⟩ := existsUnique_owner_of_mem_frontier_sdiff hg hn (hR_sub hx)
    rcases eq_or_ne j i₀ with rfl | hne <;> [exact Or.inl hj; exact Or.inr (mem_biUnion hne hj)]
  obtain ⟨w, hwR, hwi₀, hwV⟩ := isPreconnected_closed_iff.mp hR_conn.isPreconnected _ _
    (isClosed_clippedPowerCell z r i₀) ((toFinite _).isClosed_biUnion fun j _ ↦
      isClosed_clippedPowerCell z r j) hcov ⟨x₀, hx₀, hi₀⟩ ⟨y, hy, (hcov hy).resolve_left hnot⟩
  obtain ⟨j, hj_ne, hwj⟩ := mem_iUnion₂.mp hwV
  exact hj_ne ((existsUnique_owner_of_mem_frontier_sdiff hg hn (hR_sub hwR)).unique hwj hwi₀)
private lemma endpoints_of_Ioo_subset {i : Fin n} {a b : ℝ} (hab : a < b)
    (hsub : squareBoundaryParam '' Ioo a b ⊆ clippedPowerCell z r i) :
    squareBoundaryParam a ∈ clippedPowerCell z r i ∧
      squareBoundaryParam b ∈ clippedPowerCell z r i := by
  have himg : squareBoundaryParam '' Icc a b ⊆ clippedPowerCell z r i :=
    (closure_Ioo hab.ne ▸ image_closure_subset_closure_image continuous_squareBoundaryParam).trans
      ((isClosed_clippedPowerCell z r i).closure_subset_iff.mpr hsub)
  exact ⟨himg ⟨a, left_mem_Icc.mpr hab.le, rfl⟩, himg ⟨b, right_mem_Icc.mpr hab.le, rfl⟩⟩
private lemma exists_owner_of_Ioo_disjoint (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    {a b : ℝ} (hab : a < b)
    (hdisj : Disjoint (squareBoundaryParam '' Ioo a b) (boundaryTransitionSet z r)) :
    ∃ i : Fin n, squareBoundaryParam a ∈ clippedPowerCell z r i ∧
      squareBoundaryParam b ∈ clippedPowerCell z r i := by
  obtain ⟨i, hi, _⟩ := hg.existsUnique_owner_of_isConnected_sdiff hn
    ((isConnected_Ioo hab).image _ continuous_squareBoundaryParam.continuousOn) fun _ ⟨s, hs, e⟩ ↦
      e ▸ ⟨squareBoundaryParam_mem_frontier s, disjoint_left.mp hdisj ⟨s, hs, rfl⟩⟩
  exact ⟨i, endpoints_of_Ioo_subset hab hi⟩
private lemma bijOn_param_boundaryTransitionSet : BijOn squareBoundaryParam
    {t ∈ Ico (0 : ℝ) 4 | squareBoundaryParam t ∈ boundaryTransitionSet z r}
    (boundaryTransitionSet z r) := by
  refine ⟨fun _ ht ↦ ht.2, fun _ ht₁ _ ht₂ h ↦
    bijOn_squareBoundaryParam_Ico_frontier.injOn ht₁.1 ht₂.1 h, fun x hx ↦ ?_⟩
  obtain ⟨⟨w, hxw⟩, _⟩ := mem_boundaryTransitionSet_iff.mp hx
  obtain ⟨t, ht, hteq⟩ := bijOn_squareBoundaryParam_Ico_frontier.surjOn
    (by rw [frontier_unitCoordSquare_eq]; exact Or.inr (mem_iUnion.mpr ⟨w, hxw⟩))
  exact ⟨t, ⟨ht, hteq.symm ▸ hx⟩, hteq⟩
private lemma finite_param_boundaryTransitionSet (hg : IsGenericClippedPowerDiagram z r) :
    {t ∈ Ico (0 : ℝ) 4 | squareBoundaryParam t ∈ boundaryTransitionSet z r}.Finite :=
  hg.finite_boundaryTransitionSet.finite_of_encard_le <| by
    rw [← InjOn.encard_image bijOn_param_boundaryTransitionSet.injOn,
      bijOn_param_boundaryTransitionSet.image_eq]
private lemma card_toFinset_param_eq (hg : IsGenericClippedPowerDiagram z r) :
    (finite_param_boundaryTransitionSet hg).toFinset.card = transitionCount z r := by
  rw [← ncard_eq_toFinset_card _ (finite_param_boundaryTransitionSet hg), transitionCount_def]
  exact ncard_congr (fun t _ ↦ squareBoundaryParam t) (fun _ ht ↦ ht.2)
    (fun _ _ ht₁ ht₂ h ↦ bijOn_param_boundaryTransitionSet.injOn ht₁ ht₂ h)
    fun x hx ↦ let ⟨t, ht, heq⟩ := bijOn_param_boundaryTransitionSet.surjOn hx; ⟨t, ht, heq⟩
namespace IsGenericClippedPowerDiagram
/-- Strictly increasing enumeration in `(0, 4)` of the transition parameters. -/
noncomputable def transitionParam (hg : IsGenericClippedPowerDiagram z r) :
    Fin (transitionCount z r) → ℝ :=
  (finite_param_boundaryTransitionSet hg).toFinset.orderEmbOfFin (card_toFinset_param_eq hg)
/-- `hg.transitionParam` is strictly increasing. -/
theorem strictMono_transitionParam (hg : IsGenericClippedPowerDiagram z r) :
    StrictMono hg.transitionParam := ((finite_param_boundaryTransitionSet hg).toFinset.orderEmbOfFin
  (card_toFinset_param_eq hg)).strictMono
/-- Range characterization of `hg.transitionParam`. -/
theorem range_transitionParam (hg : IsGenericClippedPowerDiagram z r) : range hg.transitionParam =
    {t ∈ Ico (0 : ℝ) 4 | squareBoundaryParam t ∈ boundaryTransitionSet z r} := by
  change range ((finite_param_boundaryTransitionSet hg).toFinset.orderEmbOfFin _) = _
  rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]
private lemma range_comp_transitionParam (hg : IsGenericClippedPowerDiagram z r) :
    range (squareBoundaryParam ∘ hg.transitionParam) = boundaryTransitionSet z r := by
  rw [range_comp, hg.range_transitionParam, bijOn_param_boundaryTransitionSet.image_eq]
private lemma transitionParam_mem_side (hg : IsGenericClippedPowerDiagram z r)
    (k : Fin (transitionCount z r)) :
    squareBoundaryParam (hg.transitionParam k) ∈ boundaryTransitionSet z r ∧
      ∃! w : Fin 4, hg.transitionParam k ∈ Ioo (w.val : ℝ) ((w.val : ℝ) + 1) := by
  have hmem := hg.range_transitionParam ▸ mem_range_self k
  obtain ⟨w, hxw, hwu⟩ := existsUnique_openSquareSide_of_mem_boundaryTransitionSet hmem.2
  obtain ⟨t, ht, hteq⟩ := (bijOn_squareBoundaryParam_openSquareSide w).surjOn hxw
  have heq_t : hg.transitionParam k = t := bijOn_squareBoundaryParam_Ico_frontier.injOn hmem.1
    ⟨(Nat.cast_nonneg _).trans ht.1.le, ht.2.trans_le (by exact_mod_cast w.isLt)⟩ hteq.symm
  exact ⟨hmem.2, w, heq_t ▸ ht,
    fun w' hw' ↦ hwu w' ((bijOn_squareBoundaryParam_openSquareSide w').mapsTo hw')⟩
/-- Every transition parameter satisfies `0 < hg.transitionParam k < 4`. -/
theorem transitionParam_mem_Ioo (hg : IsGenericClippedPowerDiagram z r)
    (k : Fin (transitionCount z r)) : hg.transitionParam k ∈ Ioo (0 : ℝ) 4 :=
  let ⟨_, w, hw, _⟩ := transitionParam_mem_side hg k
  ⟨(Nat.cast_nonneg _).trans_lt hw.1, hw.2.trans_le (by exact_mod_cast w.isLt)⟩
/-- The `k`-th open boundary run along $\partial Q$ between consecutive transition points. -/
noncomputable def openBoundaryRun (hg : IsGenericClippedPowerDiagram z r)
    (k : Fin (transitionCount z r)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  squareBoundaryParam '' Ioo (hg.transitionParam k) (if hk : k.val + 1 < transitionCount z r
    then hg.transitionParam ⟨k.val + 1, hk⟩ else hg.transitionParam ⟨0, k.pos⟩ + 4)
/-- Definitional unfolding of `openBoundaryRun`. -/
lemma openBoundaryRun_def (hg : IsGenericClippedPowerDiagram z r) (k : Fin (transitionCount z r)) :
    hg.openBoundaryRun k = squareBoundaryParam '' Ioo (hg.transitionParam k)
      (if hk : k.val + 1 < transitionCount z r then hg.transitionParam ⟨k.val + 1, hk⟩
       else hg.transitionParam ⟨0, k.pos⟩ + 4) := by rfl
private lemma transitionParam_lt_upper (hg : IsGenericClippedPowerDiagram z r)
    (k : Fin (transitionCount z r)) : hg.transitionParam k < if hk : k.val + 1 < transitionCount z r
      then hg.transitionParam ⟨k.val + 1, hk⟩ else hg.transitionParam ⟨0, k.pos⟩ + 4 := by
  split_ifs with hk; · exact hg.strictMono_transitionParam (Fin.lt_def.mpr (Nat.lt_succ_self k.val))
  linarith [(hg.transitionParam_mem_Ioo k).2, (hg.transitionParam_mem_Ioo ⟨0, k.pos⟩).1]
private noncomputable def runParamReduced (hg : IsGenericClippedPowerDiagram z r)
    (k : Fin (transitionCount z r)) : Set ℝ := if hk : k.val + 1 < transitionCount z r then
  Ioo (hg.transitionParam k) (hg.transitionParam ⟨k.val + 1, hk⟩)
  else Ioo (hg.transitionParam k) 4 ∪ Ico 0 (hg.transitionParam ⟨0, k.pos⟩)
private lemma openBoundaryRun_eq_image_reduced (hg : IsGenericClippedPowerDiagram z r)
    (k : Fin (transitionCount z r)) :
    hg.openBoundaryRun k = squareBoundaryParam '' runParamReduced hg k := by
  rw [hg.openBoundaryRun_def]; dsimp [runParamReduced]; split_ifs with hk; · rfl
  ext x; refine ⟨fun ⟨s, hs, e⟩ ↦ ?_, fun ⟨u, hu, e⟩ ↦ ?_⟩
  · rcases lt_or_ge s 4 with hs4 | hs4; · exact ⟨s, Or.inl ⟨hs.1, hs4⟩, e⟩
    exact ⟨s - 4, Or.inr ⟨by linarith, by linarith [hs.2]⟩,
      by simpa [e] using (periodic_squareBoundaryParam (s - 4)).symm⟩
  · rcases hu with hu | hu
    · exact ⟨u, ⟨hu.1, by linarith [(hg.transitionParam_mem_Ioo ⟨0, k.pos⟩).1, hu.2]⟩, e⟩
    · exact ⟨u + 4, ⟨by linarith [(hg.transitionParam_mem_Ioo k).2, hu.1], by linarith [hu.2]⟩,
        e ▸ periodic_squareBoundaryParam u⟩
private lemma runParamReduced_subset_sdiff (hg : IsGenericClippedPowerDiagram z r)
    (k : Fin (transitionCount z r)) :
    runParamReduced hg k ⊆ Ico (0 : ℝ) 4 \ range hg.transitionParam := by
  intro u hu; have hmono := hg.strictMono_transitionParam.monotone
  dsimp [runParamReduced] at hu; split_ifs at hu with hk
  · refine ⟨⟨by linarith [(hg.transitionParam_mem_Ioo k).1, hu.1],
      hu.2.trans (hg.transitionParam_mem_Ioo _).2⟩, fun ⟨m, hm⟩ ↦ ?_⟩
    rcases le_or_gt m.val k.val with hle | hgt
    · linarith [hmono (Fin.le_def.mpr hle), hm, hu.1]
    · linarith [hmono (Fin.le_def.mpr hgt : (⟨k.val + 1, hk⟩ : Fin _) ≤ m), hm, hu.2]
  · rcases hu with hu | hu
    · exact ⟨⟨by linarith [(hg.transitionParam_mem_Ioo k).1, hu.1], hu.2⟩,
        fun ⟨m, hm⟩ ↦ by linarith [hmono (Fin.le_def.mpr (by omega) : m ≤ k), hm, hu.1]⟩
    · exact ⟨⟨hu.1, hu.2.trans (hg.transitionParam_mem_Ioo _).2⟩, fun ⟨m, hm⟩ ↦ by
        linarith [hmono (Fin.le_def.mpr (Nat.zero_le _) : ⟨0, k.pos⟩ ≤ m), hm, hu.2]⟩
private lemma disjoint_runParamReduced (hg : IsGenericClippedPowerDiagram z r)
    {k₁ k₂ : Fin (transitionCount z r)} (hne : k₁ ≠ k₂) :
    Disjoint (runParamReduced hg k₁) (runParamReduced hg k₂) := by
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [disjoint_left]; intro u hu₁ hu₂; have hmono := hg.strictMono_transitionParam.monotone
  have hk₁ : k₁.val + 1 < transitionCount z r := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) k₂.isLt
  dsimp [runParamReduced] at hu₁ hu₂; simp only [hk₁, ↓reduceDIte] at hu₁
  have hle := hmono (Fin.le_def.mpr (Nat.succ_le_of_lt hlt) : ⟨k₁.val + 1, hk₁⟩ ≤ k₂)
  split_ifs at hu₂ with hk₂; · linarith [hu₁.2, hu₂.1]
  rcases hu₂ with hu₂ | hu₂; · linarith [hu₁.2, hu₂.1]
  linarith [hmono (Fin.le_def.mpr (Nat.zero_le _) : ⟨0, k₂.pos⟩ ≤ k₁), hu₁.1, hu₂.2]
private lemma image_Ico_sdiff_range_eq (hg : IsGenericClippedPowerDiagram z r) :
    squareBoundaryParam '' (Ico (0 : ℝ) 4 \ range hg.transitionParam) =
      frontier unitCoordSquare \ boundaryTransitionSet z r := by
  ext x; refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ ⟨bijOn_squareBoundaryParam_Ico_frontier.mapsTo hu.1,
    fun htr ↦ hu.2 (hg.range_transitionParam.symm ▸ ⟨hu.1, htr⟩)⟩, fun ⟨hx_fr, hx_not⟩ ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := bijOn_squareBoundaryParam_Ico_frontier.surjOn hx_fr
  exact ⟨u, ⟨hu, fun hr ↦ hx_not (hg.range_transitionParam ▸ hr).2⟩, rfl⟩
/-- Every open boundary run is nonempty and connected. -/
theorem isConnected_openBoundaryRun (hg : IsGenericClippedPowerDiagram z r)
    (k : Fin (transitionCount z r)) : IsConnected (hg.openBoundaryRun k) :=
  hg.openBoundaryRun_def k ▸ (isConnected_Ioo (transitionParam_lt_upper hg k)).image _
    continuous_squareBoundaryParam.continuousOn
/-- Every open boundary run lies in `frontier unitCoordSquare \ boundaryTransitionSet z r`. -/
theorem openBoundaryRun_subset_sdiff (hg : IsGenericClippedPowerDiagram z r)
    (k : Fin (transitionCount z r)) :
    hg.openBoundaryRun k ⊆ frontier unitCoordSquare \ boundaryTransitionSet z r := by
  rw [openBoundaryRun_eq_image_reduced, ← image_Ico_sdiff_range_eq hg]
  exact image_mono (runParamReduced_subset_sdiff hg k)
/-- Distinct open boundary runs are disjoint. -/
theorem pairwiseDisjoint_openBoundaryRun (hg : IsGenericClippedPowerDiagram z r) :
    Pairwise (Disjoint on hg.openBoundaryRun) := fun k₁ k₂ hne ↦ by
  change Disjoint (hg.openBoundaryRun k₁) (hg.openBoundaryRun k₂)
  rw [openBoundaryRun_eq_image_reduced, openBoundaryRun_eq_image_reduced, disjoint_left]
  rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩; have hu_eq := bijOn_squareBoundaryParam_Ico_frontier.injOn
    (runParamReduced_subset_sdiff hg k₁ hu₁).1 (runParamReduced_subset_sdiff hg k₂ hu₂).1 heq.symm
  exact disjoint_left.mp (disjoint_runParamReduced hg hne) hu₁ (hu_eq ▸ hu₂)
/-- For $T > 0$, the $T$ open boundary runs partition $\partial Q \setminus \mathcal{T}$. -/
theorem iUnion_openBoundaryRun (hg : IsGenericClippedPowerDiagram z r)
    (hT : 0 < transitionCount z r) : ⋃ k : Fin (transitionCount z r), hg.openBoundaryRun k =
      frontier unitCoordSquare \ boundaryTransitionSet z r := by
  have hiU : ⋃ k : Fin (transitionCount z r), runParamReduced hg k =
      Ico (0 : ℝ) 4 \ range hg.transitionParam := by
    refine Subset.antisymm (iUnion_subset fun k ↦ runParamReduced_subset_sdiff hg k) fun u hu ↦ ?_
    classical
    rcases lt_or_ge u (hg.transitionParam ⟨0, hT⟩) with hlt0 | hge0
    · refine mem_iUnion.mpr ⟨⟨transitionCount z r - 1, Nat.sub_lt hT zero_lt_one⟩, ?_⟩
      have hnot : ¬ (transitionCount z r - 1 + 1 < transitionCount z r) := by omega
      dsimp [runParamReduced]; simp only [hnot, ↓reduceDIte]; exact Or.inr ⟨hu.1.1, hlt0⟩
    · let S := Finset.univ.filter fun m : Fin (transitionCount z r) ↦ hg.transitionParam m ≤ u
      have hS_ne : S.Nonempty := ⟨⟨0, hT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge0⟩⟩
      let k := S.max' hS_ne; have hk_lt : hg.transitionParam k < u :=
        (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2.lt_of_ne fun e ↦ hu.2 ⟨k, e⟩
      refine mem_iUnion.mpr ⟨k, ?_⟩; dsimp [runParamReduced]; split_ifs with hk_next
      · exact ⟨hk_lt, lt_of_not_ge fun hge ↦ (Nat.not_succ_le_self k.val) <| Fin.le_def.mp <|
          Finset.le_max' S ⟨k.val + 1, hk_next⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)⟩
      · exact Or.inl ⟨hk_lt, hu.1.2⟩
  simp_rw [openBoundaryRun_eq_image_reduced, ← image_iUnion, hiU, image_Ico_sdiff_range_eq]
/-- Unique cell owner of the `k`-th open boundary run (`1 ≤ n`). -/
noncomputable def runOwner (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (k : Fin (transitionCount z r)) : Fin n := (hg.existsUnique_owner_of_isConnected_sdiff hn
  (hg.isConnected_openBoundaryRun k) (hg.openBoundaryRun_subset_sdiff k)).choose
/-- `hg.openBoundaryRun k` is contained in `clippedPowerCell z r (hg.runOwner hn k)`. -/
theorem openBoundaryRun_subset_clippedPowerCell_runOwner (hg : IsGenericClippedPowerDiagram z r)
    (hn : 1 ≤ n) (k : Fin (transitionCount z r)) :
    hg.openBoundaryRun k ⊆ clippedPowerCell z r (hg.runOwner hn k) :=
  (hg.existsUnique_owner_of_isConnected_sdiff hn
    (hg.isConnected_openBoundaryRun k) (hg.openBoundaryRun_subset_sdiff k)).choose_spec.1
/-- For $x$ in the $k$-th open boundary run, $x \in P_i \iff i = \mathrm{runOwner}\,k$. -/
theorem mem_clippedPowerCell_of_mem_openBoundaryRun_iff (hg : IsGenericClippedPowerDiagram z r)
    (hn : 1 ≤ n) {k : Fin (transitionCount z r)} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ hg.openBoundaryRun k) {i : Fin n} :
    x ∈ clippedPowerCell z r i ↔ i = hg.runOwner hn k :=
  ⟨fun hxi ↦ (existsUnique_owner_of_mem_frontier_sdiff hg hn
      (hg.openBoundaryRun_subset_sdiff k hx)).unique hxi
      (hg.openBoundaryRun_subset_clippedPowerCell_runOwner hn k hx),
    fun e ↦ e ▸ hg.openBoundaryRun_subset_clippedPowerCell_runOwner hn k hx⟩
/-- Every run owner belongs to `boundaryCells z r`. -/
theorem runOwner_mem_boundaryCells (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (k : Fin (transitionCount z r)) : hg.runOwner hn k ∈ boundaryCells z r :=
  let ⟨x, hx⟩ := (hg.isConnected_openBoundaryRun k).nonempty
  mem_boundaryCells_iff.mpr ⟨x, hg.openBoundaryRun_subset_clippedPowerCell_runOwner hn k hx,
    (hg.openBoundaryRun_subset_sdiff k hx).1⟩
/-- Both endpoints of run `k` belong to `clippedPowerCell z r (hg.runOwner hn k)`. -/
theorem transitionParam_mem_clippedPowerCell_runOwner (hg : IsGenericClippedPowerDiagram z r)
    (hn : 1 ≤ n) (k : Fin (transitionCount z r)) :
    squareBoundaryParam (hg.transitionParam k) ∈ clippedPowerCell z r (hg.runOwner hn k) ∧
      squareBoundaryParam (hg.transitionParam (finRotate (transitionCount z r) k)) ∈
        clippedPowerCell z r (hg.runOwner hn k) := by
  obtain ⟨h1, h2⟩ := endpoints_of_Ioo_subset (transitionParam_lt_upper hg k)
    (hg.openBoundaryRun_def k ▸ hg.openBoundaryRun_subset_clippedPowerCell_runOwner hn k)
  refine ⟨h1, ?_⟩; have hval := finRotate_val_eq k; split_ifs at h2 with hk
  · rwa [show finRotate (transitionCount z r) k = ⟨k.val + 1, hk⟩ from
      Fin.ext (by rw [hval]; simp [hk])]
  · rw [periodic_squareBoundaryParam] at h2
    rwa [show finRotate (transitionCount z r) k = ⟨0, k.pos⟩ from Fin.ext (by rw [hval]; simp [hk])]
/-- Consecutive open boundary runs across `hg.transitionParam k` have distinct owners. -/
theorem runOwner_pred_ne_self (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (k : Fin (transitionCount z r)) :
    hg.runOwner hn ((finRotate (transitionCount z r)).symm k) ≠ hg.runOwner hn k := by
  intro heq; set i := hg.runOwner hn k; set t₀ := hg.transitionParam k
  obtain ⟨hx₀_tr, w, hw_t₀, _⟩ := transitionParam_mem_side hg k
  have hx₀_i := (hg.transitionParam_mem_clippedPowerCell_runOwner hn k).1
  obtain ⟨_, a, b, hab, hxa, hxb⟩ := mem_boundaryTransitionSet_iff.mp hx₀_tr
  obtain ⟨j, hij, hx₀_j⟩ : ∃ j : Fin n, i ≠ j ∧ squareBoundaryParam t₀ ∈ clippedPowerCell z r j :=
    if hia : i = a then ⟨b, hia ▸ hab, hxb⟩ else ⟨a, hia, hxa⟩
  obtain ⟨kij, hkij⟩ := exists_otherDiskIndex_eq hij.symm
  set u := if hk : k.val + 1 < transitionCount z r then hg.transitionParam ⟨k.val + 1, hk⟩
    else hg.transitionParam ⟨0, k.pos⟩ + 4; set k_prev := (finRotate (transitionCount z r)).symm k
  have hk_val : k.val = if k_prev.val + 1 < transitionCount z r then k_prev.val + 1 else 0 := by
    rw [← Equiv.apply_symm_apply (finRotate (transitionCount z r)) k]; exact finRotate_val_eq k_prev
  let l := if k_prev.val + 1 < transitionCount z r then max (w.val : ℝ) (hg.transitionParam k_prev)
    else (w.val : ℝ)
  have hl_lt : l < t₀ := by
    dsimp [l]; split_ifs with hkp; swap; · exact hw_t₀.1
    simp only [hkp, ↓reduceIte] at hk_val; refine max_lt hw_t₀.1 ?_
    rw [show t₀ = hg.transitionParam ⟨k_prev.val + 1, hkp⟩ from
      congrArg hg.transitionParam (Fin.ext hk_val)]
    exact hg.strictMono_transitionParam (Fin.lt_def.mpr (Nat.lt_succ_self _))
  have hM : 0 < min (min ((w.val : ℝ) + 1 - t₀) (u - t₀)) (t₀ - l) := lt_min
    (lt_min (sub_pos.mpr hw_t₀.2) (sub_pos.mpr (transitionParam_lt_upper hg k))) (sub_pos.mpr hl_lt)
  let δ := min (min ((w.val : ℝ) + 1 - t₀) (u - t₀)) (t₀ - l) / 2; have hδ : 0 < δ := half_pos hM
  obtain ⟨⟨hd1, hd2⟩, hd3⟩ : (δ < (w.val : ℝ) + 1 - t₀ ∧ δ < u - t₀) ∧ δ < t₀ - l :=
    (lt_min_iff.mp (half_lt_self hM)).imp_left lt_min_iff.mp
  have hl_w : (w.val : ℝ) ≤ l := by dsimp [l]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  have ha_pos_run : squareBoundaryParam (t₀ + δ) ∈ hg.openBoundaryRun k :=
    hg.openBoundaryRun_def k ▸ ⟨t₀ + δ, ⟨by linarith, by change t₀ + δ < u; linarith⟩, rfl⟩
  have ha_neg_run : squareBoundaryParam (t₀ - δ) ∈ hg.openBoundaryRun k_prev := by
    rw [openBoundaryRun_eq_image_reduced]; refine ⟨t₀ - δ, ?_, rfl⟩
    dsimp [runParamReduced, l] at hd3 ⊢; split_ifs at hk_val hd3 ⊢ with hkp
    · rw [show (⟨k_prev.val + 1, hkp⟩ : Fin _) = k from Fin.ext hk_val.symm]
      exact ⟨by linarith [le_max_right (w.val : ℝ) (hg.transitionParam k_prev)], by linarith⟩
    · rw [← show k = ⟨0, k_prev.pos⟩ from Fin.ext hk_val]
      exact Or.inr ⟨by linarith [Nat.cast_nonneg (α := ℝ) w.val], by linarith⟩
  have ha_pos_i := hg.openBoundaryRun_subset_clippedPowerCell_runOwner hn k ha_pos_run
  have ha_neg_i : squareBoundaryParam (t₀ - δ) ∈ clippedPowerCell z r i :=
    heq ▸ hg.openBoundaryRun_subset_clippedPowerCell_runOwner hn k_prev ha_neg_run
  have hmid : squareBoundaryParam (t₀ - δ) + squareBoundaryParam (t₀ + δ) =
      (2 : ℝ) • squareBoundaryParam t₀ := by
    rw [squareBoundaryParam_eq_affine_on_side w ⟨by linarith, by linarith [hw_t₀.2]⟩,
      squareBoundaryParam_eq_affine_on_side w ⟨by linarith [hw_t₀.1], by linarith⟩,
      squareBoundaryParam_eq_affine_on_side w ⟨hw_t₀.1.le, hw_t₀.2.le⟩]
    ext m; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  set idx := Fin.castAdd 4 kij; have hle : ∀ s, squareBoundaryParam s ∈ clippedPowerCell z r i →
      ⟪clippedPowerCellNormal z i idx, squareBoundaryParam s⟫ ≤ clippedPowerCellRhs z r i idx :=
    fun s hs ↦ mem_ofPred_eq.mp (mem_iInter.mp
      (clippedPowerCell_eq_iInter_halfPlane z r i ▸ hs) idx)
  have heq0 := (mem_clippedPowerCell_otherDiskIndex_iff_inner_eq hx₀_i kij).mp (hkij.symm ▸ hx₀_j)
  have hlin : ⟪clippedPowerCellNormal z i idx, squareBoundaryParam (t₀ - δ)⟫ +
      ⟪clippedPowerCellNormal z i idx, squareBoundaryParam (t₀ + δ)⟫ =
      2 * clippedPowerCellRhs z r i idx := by rw [← inner_add_right, hmid, inner_smul_right, heq0]
  exact hij ((hg.mem_clippedPowerCell_of_mem_openBoundaryRun_iff hn ha_pos_run).mp (hkij ▸
    (mem_clippedPowerCell_otherDiskIndex_iff_inner_eq ha_pos_i kij).mpr
      (by linarith [hle _ ha_neg_i, hle _ ha_pos_i]))).symm
/-- The two cells owning `squareBoundaryParam (hg.transitionParam k)` are adjacent run owners. -/
theorem owners_transitionParam_eq_pair (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (k : Fin (transitionCount z r)) :
    {i : Fin n | squareBoundaryParam (hg.transitionParam k) ∈ clippedPowerCell z r i} =
      {hg.runOwner hn ((finRotate (transitionCount z r)).symm k), hg.runOwner hn k} := by
  have hk_rot := Equiv.apply_symm_apply (finRotate (transitionCount z r)) k
  have h1 := hk_rot ▸ (hg.transitionParam_mem_clippedPowerCell_runOwner hn _).2
  have h2 := (hg.transitionParam_mem_clippedPowerCell_runOwner hn k).1
  exact (eq_of_subset_of_ncard_le (by rintro m (rfl | rfl) <;> assumption)
    (by rw [hg.ncard_owners_of_mem_boundaryTransitionSet (transitionParam_mem_side hg k).1,
      ncard_pair (hg.runOwner_pred_ne_self hn k)])).symm
/-- For $T > 0$, every boundary cell owns at least one open boundary run. -/
theorem exists_runOwner_eq_of_mem_boundaryCells (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (hT : 0 < transitionCount z r) {i : Fin n} (hi : i ∈ boundaryCells z r) :
    ∃ k : Fin (transitionCount z r), hg.runOwner hn k = i := by
  obtain ⟨x, hxi, hx_fr⟩ := mem_boundaryCells_iff.mp hi
  by_cases htr : x ∈ boundaryTransitionSet z r
  · obtain ⟨k, rfl⟩ := range_comp_transitionParam hg ▸ htr
    rcases (hg.owners_transitionParam_eq_pair hn k ▸ hxi :
        i ∈ ({hg.runOwner hn ((finRotate _).symm k), hg.runOwner hn k} : Set (Fin n))) with h1 | h2
      <;> [exact ⟨_, h1.symm⟩; exact ⟨k, h2.symm⟩]
  · obtain ⟨k, hxk⟩ := (mem_iUnion (s := hg.openBoundaryRun)).mp
      (by rw [hg.iUnion_openBoundaryRun hT]; exact ⟨hx_fr, htr⟩)
    exact ⟨k, ((hg.mem_clippedPowerCell_of_mem_openBoundaryRun_iff hn hxk).mp hxi).symm⟩
end IsGenericClippedPowerDiagram
/-- For $n \ge 3$, a generic clipped power diagram satisfies `(boundaryCells z r).card ≤ T`. -/
theorem IsUnitSquareDiskPacking.card_boundaryCells_le_transitionCount
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 3 ≤ n) :
    (boundaryCells z r).card ≤ transitionCount z r := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hn; have h3 := h.three_le_card_boundaryCells hn
  have hT : 0 < transitionCount z r := by_contra fun h0 ↦ by
    have htr_empty : boundaryTransitionSet z r = ∅ :=
      (ncard_eq_zero hg.finite_boundaryTransitionSet).mp
        (transitionCount_def z r ▸ Nat.eq_zero_of_le_zero (not_lt.mp h0))
    have hfr_eq : frontier unitCoordSquare = squareBoundaryParam '' Icc (0 : ℝ) 4 :=
      Subset.antisymm (fun x hx ↦ let ⟨t, ht, heq⟩ :=
          bijOn_squareBoundaryParam_Ico_frontier.surjOn hx; ⟨t, ⟨ht.1, ht.2.le⟩, heq⟩)
        (by rintro _ ⟨s, _, rfl⟩; exact squareBoundaryParam_mem_frontier s)
    obtain ⟨i₀, hi₀, _⟩ := hg.existsUnique_owner_of_isConnected_sdiff hn1
      (hfr_eq ▸ (isConnected_Icc (by norm_num)).image _ continuous_squareBoundaryParam.continuousOn)
      (by rw [htr_empty, sdiff_empty]); have hsub : boundaryCells z r ⊆ {i₀} := fun i hi ↦ by
      obtain ⟨x, hxi, hx_fr⟩ := mem_boundaryCells_iff.mp hi
      exact Finset.mem_singleton.mpr ((existsUnique_owner_of_mem_frontier_sdiff hg hn1
        ⟨hx_fr, by simp [htr_empty]⟩).unique hxi (hi₀ hx_fr))
    have hle1 := (Finset.card_le_card hsub).trans (Finset.card_singleton i₀).le; omega
  classical
  have hsub : boundaryCells z r ⊆ Finset.univ.image (hg.runOwner hn1) := fun i hi ↦
    let ⟨k, hk⟩ := hg.exists_runOwner_eq_of_mem_boundaryCells hn1 hT hi
    hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
/-- Every generic diagram of $n \ge 3$ disks has at least three transitions ($T \ge 3$). -/
theorem IsUnitSquareDiskPacking.three_le_transitionCount (h : IsUnitSquareDiskPacking z r)
    (hg : IsGenericClippedPowerDiagram z r) (hn : 3 ≤ n) : 3 ≤ transitionCount z r :=
  (h.three_le_card_boundaryCells hn).trans (h.card_boundaryCells_le_transitionCount hg hn)
namespace IsGenericClippedPowerDiagram
/-- Number of open boundary runs owned by cell `i : Fin n`. -/
noncomputable def cellRunCount (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (i : Fin n) : ℕ := by
  classical exact (Finset.univ.filter fun k ↦ hg.runOwner hn k = i).card
/-- Definitional unfolding of `cellRunCount`. -/
lemma cellRunCount_def (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) (i : Fin n) :
    hg.cellRunCount hn i =
      by classical exact (Finset.univ.filter fun k ↦ hg.runOwner hn k = i).card := by rfl
/-- The sum of `cellRunCount` over all $n$ cells equals `transitionCount z r`. -/
theorem sum_cellRunCount_eq_transitionCount (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) :
    ∑ i : Fin n, hg.cellRunCount hn i = transitionCount z r := by
  classical
  simp_rw [hg.cellRunCount_def]; simpa using (Finset.card_eq_sum_card_fiberwise
    (f := hg.runOwner hn) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
/-- For $T > 0$, every corner owner owns at least one open boundary run. -/
theorem one_le_cellRunCount_of_cornerOwner (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (hT : 0 < transitionCount z r) (c : Fin 4) : 1 ≤ hg.cellRunCount hn (hg.cornerOwner hn c) := by
  classical
  obtain ⟨k, hk⟩ := hg.exists_runOwner_eq_of_mem_boundaryCells hn hT
    (hg.cornerOwner_mem_boundaryCells hn c)
  rw [hg.cellRunCount_def]
  exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
/-- The number of boundary transitions incident to cell `i` is twice `hg.cellRunCount hn i`. -/
theorem ncard_incident_transitions_eq_two_mul_cellRunCount (hg : IsGenericClippedPowerDiagram z r)
    (hn : 1 ≤ n) (i : Fin n) :
    ({x ∈ boundaryTransitionSet z r | x ∈ clippedPowerCell z r i}).ncard =
      2 * hg.cellRunCount hn i := by
  classical
  let φ := squareBoundaryParam ∘ hg.transitionParam; let rot := finRotate (transitionCount z r)
  have hφ_inj : Injective φ := fun k₁ k₂ heq ↦ hg.strictMono_transitionParam.injective
    (bijOn_squareBoundaryParam_Ico_frontier.injOn (hg.range_transitionParam ▸ mem_range_self k₁).1
      (hg.range_transitionParam ▸ mem_range_self k₂).1 heq)
  let A := Finset.univ.filter fun k : Fin (transitionCount z r) ↦ hg.runOwner hn (rot.symm k) = i
  let B := Finset.univ.filter fun k : Fin (transitionCount z r) ↦ hg.runOwner hn k = i
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun k hkA hkB ↦ hg.runOwner_pred_ne_self
    hn k ((Finset.mem_filter.mp hkA).2.trans (Finset.mem_filter.mp hkB).2.symm)
  have hA_eq : A = B.image rot := by
    ext k; simp only [A, B, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hk ↦ ⟨rot.symm k, hk, Equiv.apply_symm_apply _ k⟩,
      by rintro ⟨m, hm, rfl⟩; rwa [Equiv.symm_apply_apply]⟩
  have himg : ({x ∈ boundaryTransitionSet z r | x ∈ clippedPowerCell z r i} : Set _) =
      ((A ∪ B).image φ : Set _) := by
    ext x; simp only [mem_sep_iff, Finset.coe_image, Finset.coe_union, mem_image,
      mem_union, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A, B, φ]
    refine ⟨fun ⟨hx_tr, hxi⟩ ↦ ?_, fun ⟨k, hkAB, e⟩ ↦ e ▸ ⟨(transitionParam_mem_side hg k).1, ?_⟩⟩
    · obtain ⟨k, rfl⟩ := range_comp_transitionParam hg ▸ hx_tr
      exact ⟨k, (hg.owners_transitionParam_eq_pair hn k ▸ hxi :
        i ∈ ({hg.runOwner hn (rot.symm k), hg.runOwner hn k} : Set _)).imp Eq.symm Eq.symm, rfl⟩
    · have hm : i ∈ ({hg.runOwner hn (rot.symm k), hg.runOwner hn k} : Set (Fin n)) :=
        hkAB.imp Eq.symm Eq.symm; rwa [← hg.owners_transitionParam_eq_pair hn k] at hm
  rw [himg, ncard_coe_finset, Finset.card_image_of_injective _ hφ_inj,
    Finset.card_union_of_disjoint hdisj, hA_eq, Finset.card_image_of_injective _ rot.injective,
    hg.cellRunCount_def]; ring
/-- Every cell in a generic clipped power diagram is incident to an even number of transitions. -/
theorem even_ncard_incident_transitions (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (i : Fin n) : Even ({x ∈ boundaryTransitionSet z r | x ∈ clippedPowerCell z r i}).ncard := by
  rw [hg.ncard_incident_transitions_eq_two_mul_cellRunCount hn i]; exact even_two_mul _
end IsGenericClippedPowerDiagram
end OpenBoundaryRuns
section FourTransitionsCycle
variable {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
/-- Distinct corner owners at the endpoints of `openSquareSide w` force a transition on `w`. -/
theorem IsGenericClippedPowerDiagram.nonempty_openSquareSide_inter_boundaryTransitionSet_of_ne
    (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) {w : Fin 4}
    (hne : hg.cornerOwner hn w ≠ hg.cornerOwner hn (finRotate 4 w)) :
    (openSquareSide w ∩ boundaryTransitionSet z r).Nonempty := by
  by_contra hemp; rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty,
    ← (bijOn_squareBoundaryParam_openSquareSide w).image_eq] at hemp
  obtain ⟨i, hc1, hc2⟩ := exists_owner_of_Ioo_disjoint hg hn (by linarith) hemp
  rw [squareBoundaryParam_natCast_corner] at hc1
  rw [show squareBoundaryParam ((w.val : ℝ) + 1) = unitSquareCorner (finRotate 4 w) by
    simpa using squareBoundaryParam_eq_affine_on_side w ⟨by linarith, le_rfl⟩] at hc2
  exact hne (((hg.mem_clippedPowerCell_unitSquareCorner_iff hn).mp hc1).symm.trans
    ((hg.mem_clippedPowerCell_unitSquareCorner_iff hn).mp hc2))
private lemma exists_side_transitions (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (hinj : Injective (hg.cornerOwner hn)) : ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 2), Injective x ∧
      ∀ w, x w ∈ openSquareSide w ∩ boundaryTransitionSet z r := by
  choose f hf using fun w : Fin 4 ↦ hg.nonempty_openSquareSide_inter_boundaryTransitionSet_of_ne hn
    (hinj.ne (show w ≠ finRotate 4 w by fin_cases w <;> decide))
  exact ⟨f, fun w₁ w₂ heq ↦ by_contra fun hw ↦
    disjoint_left.mp (disjoint_openSquareSide hw) (hf w₁).1 (heq ▸ (hf w₂).1), hf⟩
/-- If the four square corners have four pairwise distinct owners, then $T \ge 4$. -/
theorem IsGenericClippedPowerDiagram.four_le_transitionCount_of_injective_cornerOwner
    (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (hinj : Injective (hg.cornerOwner hn)) : 4 ≤ transitionCount z r := by
  obtain ⟨f, hf_inj, hf⟩ := exists_side_transitions hg hn hinj
  have hle := ncard_le_ncard (s := range f) (t := boundaryTransitionSet z r)
    (by rintro _ ⟨w, rfl⟩; exact (hf w).2) hg.finite_boundaryTransitionSet
  rwa [ncard_range_of_injective hf_inj, Nat.card_fin, ← transitionCount_def] at hle
/-- For four distinct corner owners and $T = 4$, the corner cells exhaust `boundaryCells` and carry
marked transition-angle sums in `cornerAngleDomain` adding to $4\pi$. -/
theorem IsUnitSquareDiskPacking.exists_fourTransition_corner_angles
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (hinj : Injective (hg.cornerOwner hn)) (hT4 : transitionCount z r = 4) :
    boundaryCells z r = Finset.univ.image (hg.cornerOwner hn) ∧ ∃ s : Fin 4 → ℝ,
      (∀ c, s c ∈ cornerAngleDomain (h.cellSideCount (hg.cornerOwner hn c))) ∧
      (∀ c, (r (hg.cornerOwner hn c)) ^ 2 ≤ volume.real (clippedPowerCell z r
        (hg.cornerOwner hn c)) * cornerMaxRecipCost (h.cellSideCount (hg.cornerOwner hn c)) (s c)) ∧
      ∑ c : Fin 4, s c = 4 * Real.pi := by
  classical
  have hside := bijOn_squareBoundaryParam_openSquareSide; let ic := hg.cornerOwner hn
  have hci {c i} := (hg.mem_clippedPowerCell_unitSquareCorner_iff hn (c := c) (i := i)).mp
  have hb_eq : boundaryCells z r = Finset.univ.image ic := by
    have hsub1 : Finset.univ.image ic ⊆ boundaryCells z r := fun i hi ↦
      let ⟨c, _, hc⟩ := Finset.mem_image.mp hi; hc ▸ hg.cornerOwner_mem_boundaryCells hn c
    have hsub2 : boundaryCells z r ⊆ Finset.univ.image (hg.runOwner hn) := fun i hi ↦
      let ⟨k, hk⟩ := hg.exists_runOwner_eq_of_mem_boundaryCells hn (by omega) hi
      hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
    refine (Finset.eq_of_subset_of_card_le hsub1 ?_).symm
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    exact (Finset.card_le_card hsub2).trans (Finset.card_image_le.trans (by simp [hT4]))
  obtain ⟨x, hx_inj, hx⟩ := exists_side_transitions hg hn hinj
  have htr_eq : boundaryTransitionSet z r = range x := (eq_of_subset_of_ncard_le
    (by rintro _ ⟨w, rfl⟩; exact (hx w).2) (by rw [ncard_range_of_injective hx_inj, Nat.card_fin,
      ← transitionCount_def, hT4]) hg.finite_boundaryTransitionSet).symm
  choose t ht_mem ht_eq using fun w ↦ (hside w).surjOn (hx w).1
  have hno_tr : ∀ (w : Fin 4) {s : ℝ}, s ∈ Ioo (w.val : ℝ) ((w.val : ℝ) + 1) → s ≠ t w →
      squareBoundaryParam s ∉ boundaryTransitionSet z r := fun w {s} hs hne htr ↦ by
    obtain ⟨w', hw'⟩ := htr_eq ▸ htr; have hww' : w' = w := by_contra fun hne_w ↦
      disjoint_left.mp (disjoint_openSquareSide hne_w) (hx w').1 (hw' ▸ (hside w).mapsTo hs)
    subst hww'; exact hne ((hside w').injOn hs (ht_mem w') (hw'.symm.trans (ht_eq w').symm))
  have hx_start : ∀ w : Fin 4, x w ∈ clippedPowerCell z r (hg.cornerOwner hn w) := fun w ↦ by
    obtain ⟨i, hc1, _⟩ := exists_owner_of_Ioo_disjoint hg hn (ht_mem w).1 <|
      disjoint_left.mpr fun _ ⟨s, hs, e⟩ ↦ e ▸ hno_tr w ⟨hs.1, hs.2.trans (ht_mem w).2⟩ hs.2.ne
    rw [squareBoundaryParam_natCast_corner] at hc1; rwa [← hci hc1, ← ht_eq w]
  have hx_end : ∀ w : Fin 4, x w ∈ clippedPowerCell z r (hg.cornerOwner hn (finRotate 4 w)) := by
    intro w; obtain ⟨i, _, hc2⟩ := exists_owner_of_Ioo_disjoint hg hn (ht_mem w).2 <|
      disjoint_left.mpr fun _ ⟨s, hs, e⟩ ↦ e ▸ hno_tr w ⟨(ht_mem w).1.trans hs.1, hs.2⟩ hs.1.ne'
    rw [show squareBoundaryParam ((w.val : ℝ) + 1) = unitSquareCorner (finRotate 4 w) by
      simpa using squareBoundaryParam_eq_affine_on_side w ⟨by linarith, le_rfl⟩] at hc2
    rwa [← hci hc2, ← ht_eq w]
  have hex_v : ∀ (c : Fin 4) {p}, p ∈ boundaryTransitionSet z r → p ∈ clippedPowerCell z r (ic c) →
      ∃ j : Fin (h.cellSideCount (ic c)), h.cellPolygon (ic c) j = p := fun c {p} hp_tr hp_m ↦ by
    obtain ⟨_, a, b, ja, jb, _, _, hown, ⟨hja, _⟩, ⟨hjb, _⟩, _⟩ :=
      h.transition_owners_and_angles hg hp_tr
    exact (hown ▸ hp_m : ic c ∈ ({a, b} : Set (Fin n))).elim (· ▸ ⟨ja, hja⟩) (· ▸ ⟨jb, hjb⟩)
  choose jc hjc_spec _ using fun c ↦ h.existsUnique_corner_vertex hg hn c
  choose j_in hj_in using fun c : Fin 4 ↦ hex_v c (hx ((finRotate 4).symm c)).2
    (by simpa [ic, Equiv.apply_symm_apply] using hx_end ((finRotate 4).symm c))
  choose j_out hj_out using fun c : Fin 4 ↦ hex_v c (hx c).2 (hx_start c)
  have h12 : ∀ c : Fin 4, j_in c ≠ j_out c := fun c heq ↦ disjoint_left.mp
    (disjoint_openSquareSide (show (finRotate 4).symm c ≠ c by fin_cases c <;> decide))
    (hx ((finRotate 4).symm c)).1 (((hj_in c).symm.trans (heq ▸ hj_out c)) ▸ (hx c).1)
  have h1c : ∀ c : Fin 4, j_in c ≠ jc c := fun c heq ↦ unitSquareCorner_notMem_openSquareSide c
    ((finRotate 4).symm c) ((hjc_spec c).1 ▸ heq ▸ hj_in c ▸ (hx ((finRotate 4).symm c)).1)
  have h2c : ∀ c : Fin 4, j_out c ≠ jc c := fun c heq ↦
    unitSquareCorner_notMem_openSquareSide c c ((hjc_spec c).1 ▸ heq ▸ hj_out c ▸ (hx c).1)
  refine ⟨hb_eq, fun c ↦ exteriorAngle (h.cellPolygon (ic c)) (j_in c) +
      exteriorAngle (h.cellPolygon (ic c)) (j_out c),
    fun c ↦ exteriorAngle_add_mem_cornerAngleDomain (h.isStrictlyPosConvex_cellPolygon _)
      (h12 c) (h1c c) (h2c c) (hjc_spec c).2.2.2, fun c ↦ ?_, ?_⟩
  · have hb := sq_le_volume_real_hull_mul_cornerMaxRecipCost
      (h.isStrictlyPosConvex_cellPolygon (ic c)) (h12 c) (h1c c) (h2c c) (hjc_spec c).2.2.2
      (h.radius_pos _) (by rw [h.hull_cellPolygon]; exact h.closedBall_subset_clippedPowerCell _)
    rwa [h.hull_cellPolygon] at hb
  · have hpair_pi : ∀ w : Fin 4, exteriorAngle (h.cellPolygon (ic (finRotate 4 w)))
        (j_in (finRotate 4 w)) + exteriorAngle (h.cellPolygon (ic w)) (j_out w) = Real.pi := by
      intro w; obtain ⟨_, a, b, ja, jb, _, _, hown, ⟨_, hja_u⟩, ⟨_, hjb_u⟩, _, _, _, _, hsum, _⟩ :=
        h.transition_owners_and_angles hg (hx w).2
      dsimp [ic]; have hw_ne := hinj.ne (show w ≠ finRotate 4 w by fin_cases w <;> decide)
      have hj_rot : h.cellPolygon (hg.cornerOwner hn (finRotate 4 w)) (j_in (finRotate 4 w)) = x w
        := by simpa [ic, Equiv.symm_apply_apply] using hj_in (finRotate 4 w)
      rcases (hown ▸ hx_start w : hg.cornerOwner hn w ∈ ({a, b} : Set (Fin n))) with h1 | h1 <;>
        rcases (hown ▸ hx_end w : hg.cornerOwner hn (finRotate 4 w) ∈ ({a, b} : Set _)) with h2 | h2
      · exact (hw_ne (h1.trans h2.symm)).elim
      · subst h1 h2; rw [hjb_u _ hj_rot, hja_u _ (hj_out w), add_comm]; exact hsum
      · subst h1 h2; rw [hja_u _ hj_rot, hjb_u _ (hj_out w)]; exact hsum
      · exact (hw_ne (h1.trans h2.symm)).elim
    rw [Finset.sum_add_distrib, ← Equiv.sum_comp (finRotate 4)
      (fun c ↦ exteriorAngle (h.cellPolygon (ic c)) (j_in c)), ← Finset.sum_add_distrib]
    simp_rw [hpair_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
end FourTransitionsCycle
end Papers.arxiv_2610_13962
