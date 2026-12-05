module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22031.Connections

/-!
# Multiple Pendulum-Type Systems: Lattice Geometry, Separation, and Coercivity

Integer-lattice geometry (`integerLattice`), periodic pendulum potentials (`IsPendulumPotential`),
sublevel separation threshold (`pendulumThreshold`), cell decomposition, canonical unit-ball
cells (`pendulumUnitCell`), displacement bound,
uniform bounded minimization, and normalized minimal `c`-connections for Section 4.3 of
`Piero-Renan_2026_.tex`.
Multiplicity, geometric distinctness, entire/brake-orbit corollaries, and
witnesses are formalized in `Papers.arxiv_2606_22031.PendulumMultiplicity`.

(In `\label{R:2}`, if `R₁` satisfies `(J_c)` for a partition, translating `q₀` (`‖q₀ t‖ ≤ R₁`) by
`-ζ⁻` gives `‖ζ⁻‖ ≤ R₁ + 1 / 2` and `‖q t‖ ≤ 2 * R₁ + 1 / 2`, so taking the uniform radius
`R := R₁ + 1 / 2` in `\label{L:decompZpm}` directly yields `‖q t‖ ≤ 2 * R`.)

## Main declarations

* `Papers.arxiv_2606_22031.integerLattice`, `Papers.arxiv_2606_22031.mem_integerLattice_iff`,
  `Papers.arxiv_2606_22031.basisVec_mem_integerLattice`,
  `Papers.arxiv_2606_22031.one_le_dist_of_mem_integerLattice_ne`,
  `Papers.arxiv_2606_22031.sub_unitCube_mem_integerLattice`,
  `Papers.arxiv_2606_22031.finite_closedBall_inter_integerLattice`,
  `Papers.arxiv_2606_22031.fin_le_card_of_closure_eq_integerLattice`:
  integer lattice `ℤ^N` geometry.
* `Papers.arxiv_2606_22031.IsPendulumPotential`,
  `Papers.arxiv_2606_22031.pendulumThreshold`,
  `Papers.arxiv_2606_22031.pendulumThreshold_pos`:
  periodic pendulum potentials `(V₅)–(V₆)` and threshold `c^* > 0`.
* `Papers.arxiv_2606_22031.exists_pendulum_delta`, `Papers.arxiv_2606_22031.pendulumCell`,
  `Papers.arxiv_2606_22031.pendulumUnitCell`,
  `Papers.arxiv_2606_22031.pendulumCell_eq_pendulumUnitCell`,
  `Papers.arxiv_2606_22031.isSublevelSeparated_pendulumPartition`,
  `Papers.arxiv_2606_22031.isSublevelSeparated_pendulumUnitCell`:
  cell decomposition.
* `Papers.arxiv_2606_22031.exists_disp_bound_of_actionOn_le`:
  displacement bound.
* `Papers.arxiv_2606_22031.hasBoundedMinimization_pendulum_of_admissible`,
  `Papers.arxiv_2606_22031.hasBoundedMinimization_pendulumUnitCell`:
  uniform bounded minimization.
* `Papers.arxiv_2606_22031.exists_pendulum_minimalCConnection`,
  `Papers.arxiv_2606_22031.exists_pendulum_minimalCConnection_unitCell`:
  normalized minimal `c`-connections.

## Source correspondence

* `\label{eq:deltac}`,
  `\label{R:2}`: Section 4.3.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2606_22031

/-! ### Integer lattice geometry in `EuclideanSpace ℝ (Fin N)` -/

section IntegerLattice

/-- Integer lattice `ℤ^N` inside `EuclideanSpace ℝ (Fin N)`. -/
def integerLattice (N : ℕ) : AddSubgroup (EuclideanSpace ℝ (Fin N)) where
  carrier := {x | ∀ i : Fin N, ∃ k : ℤ, x i = (k : ℝ)}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' hx hy i := let ⟨kx, hkx⟩ := hx i; let ⟨ky, hky⟩ := hy i; ⟨kx + ky, by simp [hkx, hky]⟩
  neg_mem' hx i := let ⟨k, hk⟩ := hx i; ⟨-k, by simp [hk]⟩

theorem integerLattice_def (N : ℕ) :
    (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) =
      {x | ∀ i : Fin N, ∃ k : ℤ, x i = (k : ℝ)} := rfl

@[simp, grind =]
theorem mem_integerLattice_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ integerLattice N ↔ ∀ i : Fin N, ∃ k : ℤ, x i = (k : ℝ) := Iff.rfl

/-- Canonical basis vector `EuclideanSpace.single i 1` lies in `integerLattice N`. -/
theorem basisVec_mem_integerLattice {N : ℕ} (i : Fin N) :
    EuclideanSpace.single i (1 : ℝ) ∈ integerLattice N := fun j ↦ by
  by_cases hj : j = i
  · subst hj; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [hj]⟩

/-- Distinct points of `integerLattice N` are at distance at least `1`. -/
theorem one_le_dist_of_mem_integerLattice_ne {N : ℕ} {ξ η : EuclideanSpace ℝ (Fin N)}
    (hξ : ξ ∈ integerLattice N) (hη : η ∈ integerLattice N) (hne : ξ ≠ η) :
    1 ≤ dist ξ η := by
  obtain ⟨i, hi⟩ : ∃ i : Fin N, ξ i ≠ η i := by
    by_contra hall; push Not at hall; exact hne (PiLp.ext hall)
  obtain ⟨kx, hkx⟩ := hξ i; obtain ⟨ky, hky⟩ := hη i
  have h1 : (1 : ℝ) ≤ |(kx - ky : ℤ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 fun h ↦ hi (by rw [hkx, hky, h]))
  rw [Int.cast_abs, Int.cast_sub, ← hkx, ← hky] at h1
  rw [dist_eq_norm]
  exact h1.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ - η) i)

/-- Every point of `EuclideanSpace ℝ (Fin N)` differs from a unit-cube vector in `[0, 1)^N` by
an element of `integerLattice N`. -/
theorem sub_unitCube_mem_integerLattice {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ∃ y : EuclideanSpace ℝ (Fin N), (∀ i : Fin N, y i ∈ Set.Ico (0 : ℝ) 1) ∧
      x - y ∈ integerLattice N :=
  ⟨WithLp.toLp 2 (fun i ↦ Int.fract (x i)),
    fun i ↦ ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩,
    fun i ↦ ⟨⌊x i⌋, Int.self_sub_fract (x i)⟩⟩

theorem isClosed_integerLattice (N : ℕ) :
    IsClosed (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro x hx
  rw [mem_compl_iff, SetLike.mem_coe, mem_integerLattice_iff] at hx; push Not at hx
  obtain ⟨i, hi⟩ := hx
  let r : ℝ := min (x i - (⌊x i⌋ : ℝ)) ((⌊x i⌋ : ℝ) + 1 - x i)
  refine ⟨r, lt_min (sub_pos.2 (lt_of_le_of_ne (Int.floor_le (x i)) fun h ↦ hi ⌊x i⌋ h.symm))
    (sub_pos.2 (Int.lt_floor_add_one (x i))), fun y hy hy_mem ↦ ?_⟩
  obtain ⟨k, hk⟩ := hy_mem i
  have hlt := abs_lt.1 ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i :
    |y i - x i| ≤ ‖y - x‖).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.1 hy))
  have h1 : ⌊x i⌋ < k := Int.cast_lt.1 (by
    rw [← hk]; linarith [min_le_left (x i - (⌊x i⌋ : ℝ)) ((⌊x i⌋ : ℝ) + 1 - x i)])
  have h2 : k < ⌊x i⌋ + 1 := by
    have hlt' : (k : ℝ) < (⌊x i⌋ : ℝ) + 1 := by
      rw [← hk]; linarith [min_le_right (x i - (⌊x i⌋ : ℝ)) ((⌊x i⌋ : ℝ) + 1 - x i)]
    exact_mod_cast hlt'
  omega

theorem infDist_add_integerLattice {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ integerLattice N) :
    Metric.infDist (x + ξ) (integerLattice N) = Metric.infDist x (integerLattice N) := by
  have hle : ∀ (z η : EuclideanSpace ℝ (Fin N)), η ∈ integerLattice N →
      Metric.infDist (z + η) (integerLattice N) ≤ Metric.infDist z (integerLattice N) :=
    fun z η hη ↦ (Metric.le_infDist ⟨0, (integerLattice N).zero_mem⟩).2 fun w hw ↦
      (Metric.infDist_le_dist_of_mem ((integerLattice N).add_mem hw hη)).trans_eq
        (dist_add_right z w η)
  refine le_antisymm (hle x ξ hξ) ?_
  simpa [add_assoc, add_neg_cancel, add_zero] using hle (x + ξ) (-ξ) ((integerLattice N).neg_mem hξ)

/-- Any closed ball intersects `integerLattice N` in a finite set. -/
theorem finite_closedBall_inter_integerLattice (N : ℕ) (R : ℝ) :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R ∩
      (integerLattice N : Set (EuclideanSpace ℝ (Fin N)))).Finite := by
  let f : EuclideanSpace ℝ (Fin N) → (Fin N → ℤ) := fun x i ↦ ⌊x i⌋
  have hinj : Set.InjOn f (Metric.closedBall 0 R ∩ integerLattice N) := fun x hx y hy hxy ↦
    PiLp.ext fun i ↦ by
      obtain ⟨kx, hkx⟩ := hx.2 i; obtain ⟨ky, hky⟩ := hy.2 i
      have hfx : f x i = kx := by simp [f, hkx]
      have hfy : f y i = ky := by simp [f, hky]
      rw [hkx, hky, show kx = ky by rw [← hfx, ← hfy, hxy]]
  have himg : f '' (Metric.closedBall 0 R ∩ integerLattice N) ⊆
      {g : Fin N → ℤ | ∀ i : Fin N, g i ∈ Set.Icc ⌊-R⌋ ⌊R⌋} := by
    rintro _ ⟨x, hx, rfl⟩ i
    have hxi : |x i| ≤ R :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1)
    exact ⟨Int.floor_mono (abs_le.1 hxi).1, Int.floor_mono (abs_le.1 hxi).2⟩
  exact ((Set.Finite.pi' fun _ ↦ Set.finite_Icc _ _).subset himg).of_finite_image hinj

/-- Any finite generating family of `integerLattice N` has at least `N` vectors. -/
theorem fin_le_card_of_closure_eq_integerLattice {N k : ℕ}
    {ξ : Fin k → EuclideanSpace ℝ (Fin N)}
    (hgen : AddSubgroup.closure (Set.range ξ) = integerLattice N) : N ≤ k := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range ξ)
  have htop : S = ⊤ := by
    rw [eq_top_iff]; intro x _
    rw [show x = ∑ i : Fin N, x i • EuclideanSpace.single i (1 : ℝ) from
      PiLp.ext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]]
    refine S.sum_mem fun i _ ↦ S.smul_mem (x i)
      ((AddSubgroup.closure_le S.toAddSubgroup).2 Submodule.subset_span ?_)
    rw [hgen]; exact basisVec_mem_integerLattice i
  have hfinrank : Module.finrank ℝ S = N := by rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have hrange : (Set.range ξ).toFinset.card ≤ k := by
    simpa [Set.toFinset_range] using Finset.card_image_le (f := ξ) (s := Finset.univ)
  exact hfinrank.symm.trans_le
    ((finrank_span_le_card (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) (Set.range ξ)).trans hrange)

end IntegerLattice

/-! ### Pendulum potentials `(V₅)–(V₆)`, threshold `c^*`, and cell decomposition -/

section PendulumPotential

/-- Multiple pendulum potential hypotheses `(V₅)–(V₆)` on `EuclideanSpace ℝ (Fin N)`:
`ℤ^N`-periodicity, nonnegativity, and zero locus equal to `ℤ^N`. -/
def IsPendulumPotential {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ x, ∀ ξ ∈ integerLattice N, V (x + ξ) = V x) ∧
    (∀ x, 0 ≤ V x) ∧ (∀ x, V x = 0 ↔ x ∈ integerLattice N)

theorem isPendulumPotential_def {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsPendulumPotential V =
      ((∀ x, ∀ ξ ∈ integerLattice N, V (x + ξ) = V x) ∧
        (∀ x, 0 ≤ V x) ∧ (∀ x, V x = 0 ↔ x ∈ integerLattice N)) := rfl

@[simp, grind =]
theorem isPendulumPotential_iff {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsPendulumPotential V ↔
      (∀ x, ∀ ξ ∈ integerLattice N, V (x + ξ) = V x) ∧
        (∀ x, 0 ≤ V x) ∧ (∀ x, V x = 0 ↔ x ∈ integerLattice N) := Iff.rfl

namespace IsPendulumPotential

variable {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}

theorem periodic (h : IsPendulumPotential V) (x : EuclideanSpace ℝ (Fin N))
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ integerLattice N) : V (x + ξ) = V x := h.1 x ξ hξ
theorem nonneg (h : IsPendulumPotential V) (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ V x := h.2.1 x
theorem eq_zero_iff (h : IsPendulumPotential V) {x : EuclideanSpace ℝ (Fin N)} :
    V x = 0 ↔ x ∈ integerLattice N := h.2.2 x
theorem pos_of_not_mem (h : IsPendulumPotential V) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ integerLattice N) : 0 < V x :=
  lt_of_le_of_ne (h.nonneg x) fun h0 ↦ hx (h.eq_zero_iff.1 h0.symm)
theorem sub_mem (h : IsPendulumPotential V) (x : EuclideanSpace ℝ (Fin N))
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ integerLattice N) : V (x - ξ) = V x := by
  rw [sub_eq_add_neg]; exact h.periodic x ((integerLattice N).neg_mem hξ)

end IsPendulumPotential

/-- Threshold level `c^* := inf {V x | 1 / 2 ≤ dist(x, ℤ^N)}` for pendulum-type potentials. -/
def pendulumThreshold {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  sInf (V '' {x : EuclideanSpace ℝ (Fin N) | 1 / 2 ≤ Metric.infDist x (integerLattice N)})

theorem pendulumThreshold_def {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) :
    pendulumThreshold V =
      sInf (V '' {x : EuclideanSpace ℝ (Fin N) | 1 / 2 ≤ Metric.infDist x (integerLattice N)}) :=
  rfl

theorem pendulumThreshold_le_of_le_infDist {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hpend : IsPendulumPotential V) {x : EuclideanSpace ℝ (Fin N)}
    (hx : 1 / 2 ≤ Metric.infDist x (integerLattice N)) :
    pendulumThreshold V ≤ V x :=
  csInf_le ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ hpend.nonneg z⟩ ⟨x, hx, rfl⟩

private lemma half_single_zero_mem_cube_and_infDist {N : ℕ} [NeZero N] :
    let x₀ : EuclideanSpace ℝ (Fin N) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    (∀ i : Fin N, x₀ i ∈ Set.Icc (0 : ℝ) 1) ∧
      1 / 2 ≤ Metric.infDist x₀ (integerLattice N) := by
  intro x₀
  refine ⟨fun i ↦ ?_, (Metric.le_infDist ⟨0, (integerLattice N).zero_mem⟩).2 fun ξ hξ ↦ ?_⟩
  · by_cases hi : i = 0 <;> simp [x₀, hi]; norm_num
  · obtain ⟨k, hk⟩ := hξ 0
    have h1 : (1 : ℝ) ≤ |(1 : ℝ) - 2 * (k : ℝ)| := by
      exact_mod_cast Int.one_le_abs (by omega : (1 : ℤ) - 2 * k ≠ 0)
    have hdiff : 1 / 2 ≤ |x₀ 0 - ξ 0| := by
      rw [show x₀ 0 = 1 / 2 by simp [x₀], hk,
        show (1 / 2 : ℝ) - (k : ℝ) = ((1 : ℝ) - 2 * (k : ℝ)) / 2 by ring, abs_div, abs_two]
      linarith
    have hle : |x₀ 0 - ξ 0| ≤ ‖x₀ - ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₀ - ξ) 0
    exact hdiff.trans (hle.trans_eq (dist_eq_norm x₀ ξ).symm)

private lemma norm_le_sqrt_of_mem_unitCube {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ i : Fin N, x i ∈ Set.Icc (0 : ℝ) 1) : ‖x‖ ≤ √(N : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.real_norm_sq_eq]
  refine Real.sqrt_le_sqrt ?_
  have hsum : ∑ i : Fin N, x i ^ 2 ≤ ∑ _ : Fin N, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ by have hi := hx i; nlinarith [hi.1, hi.2]
  simpa using hsum

private lemma isCompact_unitCube_Icc (N : ℕ) :
    IsCompact {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ∈ Set.Icc (0 : ℝ) 1} := by
  have heq : {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ∈ Set.Icc (0 : ℝ) 1} =
      ⋂ i : Fin N, (EuclideanSpace.proj i) ⁻¹' Set.Icc (0 : ℝ) 1 := by ext x; simp
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) √(N : ℝ)).of_isClosed_subset
    (heq ▸ isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous) ?_
  intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_sqrt_of_mem_unitCube hx

/-- Strict positivity `0 < pendulumThreshold V` for continuous pendulum potentials on `ℝ^N`,
`N ≥ 1`. -/
theorem pendulumThreshold_pos {N : ℕ} [NeZero N] {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : Continuous V) (hpend : IsPendulumPotential V) : 0 < pendulumThreshold V := by
  let K : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | (∀ i : Fin N, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      1 / 2 ≤ Metric.infDist x (integerLattice N)}
  have hK_compact : IsCompact K :=
    (isCompact_unitCube_Icc N).inter_right
      (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  obtain ⟨hx₀_cube, hx₀_dist⟩ := half_single_zero_mem_cube_and_infDist (N := N)
  let x₀ : EuclideanSpace ℝ (Fin N) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  obtain ⟨y₀, hy₀, hy₀_min⟩ := hK_compact.exists_isMinOn ⟨x₀, hx₀_cube, hx₀_dist⟩ hV.continuousOn
  have hy₀_pos : 0 < V y₀ := hpend.pos_of_not_mem fun hmem ↦ by
    have h0 := Metric.infDist_zero_of_mem (x := y₀) hmem; linarith [hy₀.2]
  refine lt_of_lt_of_le hy₀_pos (le_csInf ⟨V x₀, ⟨x₀, hx₀_dist, rfl⟩⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy_cube, hxy⟩ := sub_unitCube_mem_integerLattice x
  have hx_eq : x = y + (x - y) := by abel
  have hy_mem : y ∈ K :=
    ⟨fun i ↦ Set.Ico_subset_Icc_self (hy_cube i),
      by rw [← infDist_add_integerLattice y hxy, ← hx_eq]; exact hx⟩
  rw [show V x = V y by rw [hx_eq, hpend.periodic y hxy]]
  exact isMinOn_iff.1 hy₀_min y hy_mem

/-- Existence of the gap parameter `δc ∈ (0, 1 / 2)` for `c ∈ [0, c^*)`. -/
theorem exists_pendulum_delta {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : Continuous V) (hpend : IsPendulumPotential V)
    {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V)) :
    ∃ δc ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ x : EuclideanSpace ℝ (Fin N), 1 / 2 - δc < Metric.infDist x (integerLattice N) →
        c + (pendulumThreshold V - c) / 2 ≤ V x := by
  let νc : ℝ := (pendulumThreshold V - c) / 2
  have hνc : 0 < νc := by dsimp [νc]; linarith [hc.2]
  let R : ℝ := √(N : ℝ) + 1
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).uniformContinuousOn_of_continuous
      hV.continuousOn) νc hνc
  let δc : ℝ := min (1 / 4) (η / 2)
  have hδc_mem : δc ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨δc, hδc_mem, fun x hx ↦ ?_⟩
  by_cases hhalf : 1 / 2 ≤ Metric.infDist x (integerLattice N)
  · linarith [pendulumThreshold_le_of_le_infDist hpend hhalf, hc.2]
  push Not at hhalf
  obtain ⟨y, hy_cube, hxy⟩ := sub_unitCube_mem_integerLattice x
  have hx_eq : x = y + (x - y) := by abel
  have hy_dist_eq : Metric.infDist y (integerLattice N) = Metric.infDist x (integerLattice N) := by
    rw [hx_eq, infDist_add_integerLattice y hxy]
  obtain ⟨ξ, hξ_mem, hξ_lt⟩ :=
    (Metric.infDist_lt_iff ⟨0, (integerLattice N).zero_mem⟩).1 (hy_dist_eq ▸ hhalf)
  let d : ℝ := dist y ξ
  have hd_gt : 1 / 2 - δc < d :=
    (hy_dist_eq ▸ hx).trans_le (Metric.infDist_le_dist_of_mem (x := y) hξ_mem)
  have hd_pos : 0 < d := by linarith [min_le_left (1 / 4 : ℝ) (η / 2)]
  let z : EuclideanSpace ℝ (Fin N) := ξ + ((1 / 2 : ℝ) / d) • (y - ξ)
  have hz_ξ : dist z ξ = 1 / 2 := by
    rw [dist_eq_norm, show z - ξ = ((1 / 2 : ℝ) / d) • (y - ξ) by dsimp [z]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm y ξ]
    change (1 / 2 / d) * d = 1 / 2; field_simp [hd_pos.ne']
  have hz_infDist : 1 / 2 ≤ Metric.infDist z (integerLattice N) :=
    (Metric.le_infDist ⟨0, (integerLattice N).zero_mem⟩).2 fun ξ' hξ' ↦ by
      by_cases heq : ξ' = ξ
      · subst heq; exact hz_ξ.ge
      · have h1 := one_le_dist_of_mem_integerLattice_ne hξ_mem hξ' (Ne.symm heq)
        have htri := dist_triangle ξ z ξ'; rw [dist_comm ξ z, hz_ξ] at htri; linarith
  have hyz_dist : dist y z < δc := by
    have hdiff : y - z = (1 - (1 / 2 : ℝ) / d) • (y - ξ) := by
      dsimp [z]; rw [sub_add_eq_sub_sub, sub_smul, one_smul]
    have hneg : 1 - (1 / 2 : ℝ) / d ≤ 0 := by rw [sub_nonpos, one_le_div hd_pos]; exact hξ_lt.le
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonpos hneg, ← dist_eq_norm y ξ]
    change (-(1 - (1 / 2 : ℝ) / d)) * d < δc
    have hsimp : (-(1 - (1 / 2 : ℝ) / d)) * d = 1 / 2 - d := by field_simp [hd_pos.ne']; ring
    rw [hsimp]; linarith
  have hy_norm : ‖y‖ ≤ √(N : ℝ) :=
    norm_le_sqrt_of_mem_unitCube fun i ↦ Set.Ico_subset_Icc_self (hy_cube i)
  have hy_ball : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖z‖ ≤ ‖y‖ + dist y z := by
      rw [dist_comm, dist_eq_norm]
      calc ‖z‖ = ‖(z - y) + y‖ := by congr 1; abel
        _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
        _ = ‖y‖ + ‖z - y‖ := add_comm _ _
    linarith [hδc_mem.2]
  have hclose : |V y - V z| < νc := by
    simpa only [Real.dist_eq] using
      huc y hy_ball z hz_ball (hyz_dist.trans ((min_le_right _ _).trans_lt (by linarith)))
  rw [show V x = V y by rw [hx_eq, hpend.periodic y hxy]]
  dsimp [νc] at hclose
  linarith [pendulumThreshold_le_of_le_infDist hpend hz_infDist, (abs_lt.1 hclose).1]

/-- Localized sublevel cell `V_{c, ξ} = sublevel V c ∩ closedBall ξ (1 / 2 - δ)`. -/
def pendulumCell {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (c δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  sublevel V c ∩ Metric.closedBall ξ (1 / 2 - δ)

theorem pendulumCell_def {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (c δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    pendulumCell V c δ ξ = sublevel V c ∩ Metric.closedBall ξ (1 / 2 - δ) := rfl

@[simp, grind =]
theorem mem_pendulumCell_iff {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ} {c δ : ℝ}
    {ξ x : EuclideanSpace ℝ (Fin N)} :
    x ∈ pendulumCell V c δ ξ ↔ x ∈ sublevel V c ∧ dist x ξ ≤ 1 / 2 - δ := by
  simp only [pendulumCell_def, Set.mem_inter_iff, Metric.mem_closedBall, iff_self]

theorem isClosed_pendulumCell {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : Continuous V)
    (c δ : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) : IsClosed (pendulumCell V c δ ξ) :=
  (isClosed_sublevel hV c).inter Metric.isClosed_closedBall

theorem pendulumCell_subset_sublevel {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (c δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : pendulumCell V c δ ξ ⊆ sublevel V c := Set.inter_subset_left

theorem mem_pendulumCell_self {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hpend : IsPendulumPotential V) {c δ : ℝ} (hc : 0 ≤ c) (hδ : δ ≤ 1 / 2)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ integerLattice N) :
    ξ ∈ pendulumCell V c δ ξ := by
  rw [mem_pendulumCell_iff, mem_sublevel_iff, hpend.eq_zero_iff.2 hξ, dist_self]
  exact ⟨hc, sub_nonneg.2 hδ⟩

theorem pendulumCell_sub {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hpend : IsPendulumPotential V) (c δ : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    {η : EuclideanSpace ℝ (Fin N)} (hη : η ∈ integerLattice N) (x : EuclideanSpace ℝ (Fin N)) :
    x - η ∈ pendulumCell V c δ (ξ - η) ↔ x ∈ pendulumCell V c δ ξ := by
  simp only [mem_pendulumCell_iff, mem_sublevel_iff, hpend.sub_mem x hη, dist_sub_right]

theorem two_mul_delta_le_dist_pendulumCell {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    {c δ : ℝ} {ξ η x y : EuclideanSpace ℝ (Fin N)}
    (hξ : ξ ∈ integerLattice N) (hη : η ∈ integerLattice N) (hne : ξ ≠ η)
    (hx : x ∈ pendulumCell V c δ ξ) (hy : y ∈ pendulumCell V c δ η) :
    2 * δ ≤ dist x y := by
  rw [mem_pendulumCell_iff] at hx hy
  have h1 := one_le_dist_of_mem_integerLattice_ne hξ hη hne
  have htri : dist ξ η ≤ dist ξ x + dist x y + dist y η :=
    (dist_triangle ξ y η).trans (add_le_add (dist_triangle ξ x y) le_rfl)
  rw [dist_comm ξ x] at htri
  linarith [hx.2, hy.2]

private lemma isClosed_left_of_union_eq_sublevel {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : Continuous V) {c : ℝ} {A B : Set (EuclideanSpace ℝ (Fin N))}
    (hunion : A ∪ B = sublevel V c) (hpos : 0 < setDist A B) : IsClosed A := by
  rw [← closure_eq_iff_isClosed]
  refine le_antisymm (fun x hx ↦ ?_) subset_closure
  have hx_sub : x ∈ sublevel V c :=
    (isClosed_sublevel hV c).closure_subset_iff.2 (hunion ▸ Set.subset_union_left) hx
  rw [← hunion] at hx_sub
  refine hx_sub.elim id fun hxB ↦ False.elim ?_
  obtain ⟨y, hyA, hy_dist⟩ := Metric.mem_closure_iff.1 hx (setDist A B) hpos
  linarith [setDist_le_dist hyA hxB, dist_comm x y]

/-- Sublevel separation `(V_c)` for any disjoint nonempty partition `ZMinus ∪ ZPlus = ℤ^N`. -/
theorem isSublevelSeparated_pendulumPartition {N : ℕ}
    {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : Continuous V) (hpend : IsPendulumPotential V)
    {c δc : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V))
    (hδ : δc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hgap : ∀ x, 1 / 2 - δc < Metric.infDist x (integerLattice N) →
      c + (pendulumThreshold V - c) / 2 ≤ V x)
    {ZMinus ZPlus : Set (EuclideanSpace ℝ (Fin N))} (hdisj : Disjoint ZMinus ZPlus)
    (hunion : ZMinus ∪ ZPlus = (integerLattice N : Set (EuclideanSpace ℝ (Fin N))))
    (hZM : ZMinus.Nonempty) (hZP : ZPlus.Nonempty) :
    let VcMinus := ⋃ ξ ∈ ZMinus, pendulumCell V c δc ξ
    let VcPlus := ⋃ ξ ∈ ZPlus, pendulumCell V c δc ξ
    IsSublevelSeparated V c VcMinus VcPlus ∧
      ZMinus ⊆ VcMinus ∧ ZPlus ⊆ VcPlus ∧ 2 * δc ≤ setDist VcMinus VcPlus := by
  intro VcMinus VcPlus
  have hZM_sub : ZMinus ⊆ (integerLattice N : Set _) := hunion ▸ Set.subset_union_left
  have hZP_sub : ZPlus ⊆ (integerLattice N : Set _) := hunion ▸ Set.subset_union_right
  have hZMinus_sub : ZMinus ⊆ VcMinus := fun ξ hξ ↦
    Set.mem_biUnion hξ (mem_pendulumCell_self hpend hc.1 hδ.2.le (hZM_sub hξ))
  have hZPlus_sub : ZPlus ⊆ VcPlus := fun ξ hξ ↦
    Set.mem_biUnion hξ (mem_pendulumCell_self hpend hc.1 hδ.2.le (hZP_sub hξ))
  have hVcM_ne : VcMinus.Nonempty := hZM.mono hZMinus_sub
  have hVcP_ne : VcPlus.Nonempty := hZP.mono hZPlus_sub
  have hdist_ge : 2 * δc ≤ setDist VcMinus VcPlus :=
    (le_setDist_iff hVcM_ne hVcP_ne).2 fun x hx y hy ↦ by
      rcases Set.mem_iUnion₂.1 hx with ⟨ξ, hξ, hxξ⟩
      rcases Set.mem_iUnion₂.1 hy with ⟨η, hη, hyη⟩
      exact two_mul_delta_le_dist_pendulumCell (hZM_sub hξ) (hZP_sub hη)
        (hdisj.ne_of_mem hξ hη) hxξ hyη
  have hdist_pos : 0 < setDist VcMinus VcPlus := lt_of_lt_of_le (by linarith [hδ.1]) hdist_ge
  have hunion_eq : VcMinus ∪ VcPlus = sublevel V c := le_antisymm
    (Set.union_subset (Set.iUnion₂_subset fun ξ _ ↦ pendulumCell_subset_sublevel V c δc ξ)
      (Set.iUnion₂_subset fun ξ _ ↦ pendulumCell_subset_sublevel V c δc ξ)) fun x hx ↦ by
    have hinf_le : Metric.infDist x (integerLattice N) ≤ 1 / 2 - δc := by
      by_contra hgt; push Not at hgt; linarith [hgap x hgt, hc.2, show V x ≤ c from hx]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := (isClosed_integerLattice N).exists_infDist_eq_dist
      ⟨0, (integerLattice N).zero_mem⟩ x
    have hx_cell : x ∈ pendulumCell V c δc ξ := mem_pendulumCell_iff.2 ⟨hx, hξ_eq.symm ▸ hinf_le⟩
    rcases (hunion.symm ▸ hξ_mem : ξ ∈ ZMinus ∪ ZPlus) with hξM | hξP
    · exact Or.inl (Set.mem_biUnion hξM hx_cell)
    · exact Or.inr (Set.mem_biUnion hξP hx_cell)
  exact ⟨⟨isClosed_left_of_union_eq_sublevel hV hunion_eq hdist_pos,
      isClosed_left_of_union_eq_sublevel hV (union_comm VcMinus VcPlus ▸ hunion_eq)
        (setDist_comm VcMinus VcPlus ▸ hdist_pos),
      hVcM_ne, hVcP_ne, hunion_eq, hdist_pos⟩, hZMinus_sub, hZPlus_sub, hdist_ge⟩

end PendulumPotential

/-! ### Displacement bound `\label{R:1}` and uniform bounded minimization `\label{L:decompZpm}` -/

section CoercivityAndBoundedMinimization

private lemma exists_disjoint_crossings_Icc {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℕ → ℝ} (hab : ∀ k, a k < b k) (hba : ∀ k, b k < a (k + 1)) :
    ∀ (m : ℕ) {s t : ℝ}, s < t → g s ≤ a 0 → b m < g t →
      ∃ α β : Fin (m + 1) → ℝ,
        (∀ k : Fin (m + 1), s ≤ α k ∧ α k < β k ∧ β k ≤ t ∧
          g (α k) = a k ∧ g (β k) = b k ∧
          ∀ u ∈ Set.Ioo (α k) (β k), a k < g u ∧ g u < b k) ∧
        (∀ j k : Fin (m + 1), j < k → β j ≤ α k) := by
  intro m
  induction m with
  | zero =>
    intro s t hst hgs hgt
    obtain ⟨α₀, β₀, hsα, hαβ, hβt, hga, hgb, hmid⟩ :=
      exists_crossing_up_Icc hst.le hg.continuousOn hgs hgt.le (hab 0)
    refine ⟨fun _ ↦ α₀, fun _ ↦ β₀, fun k ↦ ?_, fun j k hjk ↦ ?_⟩
    · fin_cases k; exact ⟨hsα, hαβ, hβt, hga, hgb, hmid⟩
    · exact absurd hjk (by omega)
  | succ m ih =>
    intro s t hst hgs hgt
    obtain ⟨α', β', hspec', hmono'⟩ := ih hst hgs (((hba m).trans (hab (m + 1))).trans hgt)
    let s' := β' (Fin.last m)
    have hsb : g s' = b m := (hspec' (Fin.last m)).2.2.2.2.1
    have hs'_lt : s' < t := lt_of_le_of_ne (hspec' (Fin.last m)).2.2.1
      fun heq ↦ by rw [heq] at hsb; linarith [hba m, hab (m + 1)]
    obtain ⟨α_last, β_last, hsα, hαβ, hβt, hga, hgb, hmid⟩ := exists_crossing_up_Icc hs'_lt.le
      hg.continuousOn (hsb.le.trans (hba m).le) hgt.le (hab (m + 1))
    refine ⟨Fin.snoc α' α_last, Fin.snoc β' β_last, fun k ↦ ?_, fun j k hjk ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ by
        simp only [Fin.snoc_castSucc, Fin.val_castSucc]; exact hspec' j) k
      simp only [Fin.snoc_last, Fin.val_last]
      exact ⟨(hspec' (Fin.last m)).1.trans ((hspec' (Fin.last m)).2.1.le.trans hsα),
        hαβ, hβt, hga, hgb, hmid⟩
    · revert j hjk; refine Fin.lastCases ?_ (fun k' j hjk ↦ ?_) k
      · intro j hjk; cases j using Fin.lastCases with
        | last => exact absurd hjk (lt_irrefl _)
        | cast j' =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          by_cases hj' : j' = Fin.last m
          · subst hj'; exact hsα
          · exact (hmono' j' (Fin.last m) (lt_of_le_of_ne (Fin.le_last j') hj')).trans
              ((hspec' (Fin.last m)).2.1.le.trans hsα)
      · cases j using Fin.lastCases with
        | last => exact absurd hjk (not_lt.2 (Fin.castSucc_lt_last k').le)
        | cast j' =>
          simp only [Fin.snoc_castSucc]; exact hmono' j' k' (Fin.castSucc_lt_castSucc_iff.1 hjk)

private lemma infDist_gt_of_slab {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    {i : Fin N} {j : ℤ} {δc : ℝ} (hδ : δc < 1 / 2)
    (hlo : (j : ℝ) + (1 / 2 - δc) < x i) (hhi : x i < (j : ℝ) + (1 / 2 + δc)) :
    1 / 2 - δc < Metric.infDist x (integerLattice N) := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := (isClosed_integerLattice N).exists_infDist_eq_dist
    ⟨0, (integerLattice N).zero_mem⟩ x
  obtain ⟨n, hn⟩ := hξ_mem i
  have hcoord : 1 / 2 - δc < |x i - ξ i| := by
    rw [hn]; rcases le_or_gt n j with hnj | hnj
    · have hnr : (n : ℝ) ≤ (j : ℝ) := Int.cast_le.2 hnj
      rw [abs_of_pos (by linarith : 0 < x i - (n : ℝ))]; linarith
    · have hnr : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnj
      rw [abs_of_neg (by linarith : x i - (n : ℝ) < 0)]; linarith
  have hle : |x i - ξ i| ≤ ‖x - ξ‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - ξ) i
  rw [hξ_eq, dist_eq_norm]; exact hcoord.trans_le hle

private lemma disp_coord_le_of_actionOn_le {N : ℕ} {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : EuclideanSpace ℝ (Fin N) → ℝ}
    {c δc M : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V))
    (hδ : δc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hgap : ∀ x, 1 / 2 - δc < Metric.infDist x (integerLattice N) →
      c + (pendulumThreshold V - c) / 2 ≤ V x) (hM : 0 < M) :
    ∃ K : ℕ, 0 < K ∧ ∀ q : ℝ → EuclideanSpace ℝ (Fin N), IsW1PhiCurve ϕ q →
      ∀ σ τ : ℝ, σ < τ → (∀ t ∈ Set.Ioo σ τ, c ≤ V (q t)) →
      actionOn ϕ V c (Set.Ioo σ τ) q ≤ ENNReal.ofReal M →
      ∀ i : Fin N, q τ i - q σ i ≤ (K : ℝ) + 3 := by
  let νc : ℝ := (pendulumThreshold V - c) / 2
  have hνc : 0 < νc := by dsimp [νc]; linarith [hc.2]
  let η : ℝ := actionCoercivityCoeff ℓ m νc * actionCoercivityFunc ϕ ℓ m (2 * δc)
  have hη : 0 < η :=
    mul_pos (actionCoercivityCoeff_pos hνc) (actionCoercivityFunc_pos hϕ (by linarith [hδ.1]))
  obtain ⟨K, hK⟩ := exists_nat_gt (M / η)
  have hK_pos : 0 < K := by exact_mod_cast (div_pos hM hη).trans hK
  refine ⟨K, hK_pos, fun q hq σ τ hστ hpot hact i ↦ ?_⟩
  by_contra hgt; push Not at hgt
  let j₀ : ℤ := ⌈q σ i⌉
  have hj₀_ge : q σ i ≤ (j₀ : ℝ) := Int.le_ceil (q σ i)
  have hj₀_lt : (j₀ : ℝ) < q σ i + 1 := Int.ceil_lt_add_one (q σ i)
  let a : ℕ → ℝ := fun k ↦ ((j₀ + k : ℤ) : ℝ) + (1 / 2 - δc)
  let b : ℕ → ℝ := fun k ↦ ((j₀ + k : ℤ) : ℝ) + (1 / 2 + δc)
  have hab : ∀ k, a k < b k := fun k ↦ by dsimp [a, b]; linarith [hδ.1]
  have hba : ∀ k, b k < a (k + 1) := fun k ↦ by dsimp [a, b]; push_cast; linarith [hδ.2]
  have hgs : q σ i ≤ a 0 := by dsimp [a]; push_cast; linarith [hδ.2]
  have hgt_top : b (K - 1) < q τ i := by
    dsimp [b]; push_cast
    rw [show ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 by rw [Nat.cast_sub hK_pos, Nat.cast_one]]
    linarith [hδ.2]
  obtain ⟨α, β, hspec, hmono⟩ := exists_disjoint_crossings_Icc
    ((EuclideanSpace.proj i).continuous.comp hq.continuous) hab hba (K - 1) hστ hgs hgt_top
  let seg : Fin K → Set ℝ := fun k ↦ Set.Ioo (α ⟨k.1, by omega⟩) (β ⟨k.1, by omega⟩)
  have hdisj : Pairwise fun k₁ k₂ : Fin K ↦ Disjoint (seg k₁) (seg k₂) := fun k₁ k₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with h | h
    · refine Set.disjoint_left.2 fun _ ht₁ ht₂ ↦ ?_
      linarith [hmono ⟨k₁.1, by omega⟩ ⟨k₂.1, by omega⟩ h, ht₁.2, ht₂.1]
    · refine Set.disjoint_left.2 fun _ ht₁ ht₂ ↦ ?_
      linarith [hmono ⟨k₂.1, by omega⟩ ⟨k₁.1, by omega⟩ h, ht₁.1, ht₂.2]
  have hlower : ∀ k : Fin K, ENNReal.ofReal η ≤ actionOn ϕ V c (seg k) q := fun k ↦ by
    let k' : Fin (K - 1 + 1) := ⟨k.1, by omega⟩
    obtain ⟨_, hαβ, _, hga, hgb, hmid⟩ := hspec k'
    have hpot_k : ∀ t ∈ Set.Ioo (α k') (β k'), νc ≤ V (q t) - c := fun t ht ↦ by
      have hmt : a ↑k' < q t i ∧ q t i < b ↑k' := hmid t ht
      have hinf := infDist_gt_of_slab (x := q t) (i := i) (j := j₀ + k') hδ.2
        (by dsimp [a] at hmt; exact hmt.1) (by dsimp [b] at hmt; exact hmt.2)
      have hv := hgap (q t) hinf; dsimp [νc] at hv ⊢; linarith
    have hdisp_k : 2 * δc ≤ ‖q (β k') - q (α k')‖ := by
      have h1 : |q (β k') i - q (α k') i| ≤ ‖q (β k') - q (α k')‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (q (β k') - q (α k')) i
      have hqβ : q (β k') i = b ↑k' := hgb; have hqα : q (α k') i = a ↑k' := hga
      rw [hqβ, hqα, show b ↑k' - a ↑k' = 2 * δc by dsimp [a, b]; ring,
        abs_of_pos (by linarith [hδ.1])] at h1
      exact h1
    exact le_trans (ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
      ((actionCoercivityFunc_monoOn hϕ) (mul_pos zero_lt_two hδ.1).le (norm_nonneg _) hdisp_k)
      (actionCoercivityCoeff_pos hνc).le)
      (actionOn_Ioo_ge_of_sub_potential_ge hϕ hq hαβ hνc hpot_k).2
  have hsub : (⋃ k : Fin K, seg k) ⊆ Set.Ioo σ τ := Set.iUnion_subset fun k _ ht ↦
    ⟨(hspec ⟨k.1, by omega⟩).1.trans_lt ht.1, ht.2.trans_le (hspec ⟨k.1, by omega⟩).2.2.1⟩
  have hsum_eq : ∑ k : Fin K, actionOn ϕ V c (seg k) q = actionOn ϕ V c (⋃ k : Fin K, seg k) q := by
    simp_rw [show ∀ k : Fin K, actionOn ϕ V c (seg k) q = ∫⁻ t in seg k,
        ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv q t‖ + (V (q t) - c)) ∂volume from
      fun _ ↦ actionOn_def _ _ _ _ _]
    rw [actionOn_def, Measure.restrict_iUnion hdisj (fun _ ↦ measurableSet_Ioo),
      lintegral_sum_measure, tsum_fintype]
  have hmono_act : actionOn ϕ V c (⋃ k : Fin K, seg k) q ≤ actionOn ϕ V c (Set.Ioo σ τ) q := by
    rw [actionOn_eq_add_lintegral_of_measurableSet hϕ.isNFunction
        (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo) hq fun t ht ↦ hpot t (hsub ht),
      actionOn_eq_add_lintegral_of_measurableSet hϕ.isNFunction measurableSet_Ioo hq hpot]
    exact add_le_add (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
      (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
  have hsum_le : (K : ℝ≥0∞) * ENNReal.ofReal η ≤ actionOn ϕ V c (Set.Ioo σ τ) q := calc
    (K : ℝ≥0∞) * ENNReal.ofReal η = ∑ _ : Fin K, ENNReal.ofReal η := by simp
    _ ≤ ∑ k : Fin K, actionOn ϕ V c (seg k) q := Finset.sum_le_sum fun k _ ↦ hlower k
    _ = actionOn ϕ V c (⋃ k : Fin K, seg k) q := hsum_eq
    _ ≤ actionOn ϕ V c (Set.Ioo σ τ) q := hmono_act
  have hbad : ENNReal.ofReal ((K : ℝ) * η) ≤ ENNReal.ofReal M := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]; exact hsum_le.trans hact
  rw [ENNReal.ofReal_le_ofReal_iff hM.le] at hbad; rw [div_lt_iff₀ hη] at hK; linarith

/-- Uniform displacement bound on intervals of bounded action. -/
theorem exists_disp_bound_of_actionOn_le {N : ℕ} [NeZero N] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : Continuous V) (hpend : IsPendulumPotential V)
    {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V)) {M : ℝ} (hM : 0 < M) :
    ∃ R₀ > 0, ∀ q : ℝ → EuclideanSpace ℝ (Fin N), IsW1PhiCurve ϕ q →
      ∀ σ τ : ℝ, σ < τ → (∀ t ∈ Set.Ioo σ τ, c ≤ V (q t)) →
      actionOn ϕ V c (Set.Ioo σ τ) q ≤ ENNReal.ofReal M → ‖q τ - q σ‖ ≤ R₀ := by
  obtain ⟨δc, hδ, hgap⟩ := exists_pendulum_delta hV hpend hc
  obtain ⟨K, _, hcoord⟩ := disp_coord_le_of_actionOn_le hϕ hc hδ hgap hM
  let R₀ : ℝ := √(N : ℝ) * ((K : ℝ) + 3)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hR₀ : 0 < R₀ := mul_pos (Real.sqrt_pos.2 hN_pos) (by positivity)
  refine ⟨R₀, hR₀, fun q hq σ τ hστ hpot hact ↦ ?_⟩
  have habs_le : ∀ i : Fin N, |q τ i - q σ i| ≤ (K : ℝ) + 3 := fun i ↦ by
    rw [abs_le]; refine ⟨?_, hcoord q hq σ τ hστ hpot hact i⟩
    have hact_rev : actionOn ϕ V c (Set.Ioo (-τ) (-σ)) (fun t ↦ q (-t)) ≤ ENNReal.ofReal M := by
      simpa only [actionOn_Ioo_neg_comp] using hact
    have h1 := hcoord (fun t ↦ q (-t)) (hq.neg_comp hϕ) (-τ) (-σ) (by linarith)
      (fun t ht ↦ hpot (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) hact_rev i
    simp only [neg_neg] at h1; linarith
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  have hsq : ∑ i : Fin N, (q τ i - q σ i) ^ 2 ≤ R₀ ^ 2 := by
    have h1 : ∑ i : Fin N, (q τ i - q σ i) ^ 2 ≤ ∑ _ : Fin N, ((K : ℝ) + 3) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa [sq_abs] using sq_le_sq' (abs_le.1 (habs_le i)).1 (abs_le.1 (habs_le i)).2
    have hR₀_sq : R₀ ^ 2 = (N : ℝ) * ((K : ℝ) + 3) ^ 2 := by
      dsimp [R₀]; rw [mul_pow, Real.sq_sqrt hN_pos.le]
    simpa [hR₀_sq] using h1
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hR₀.le)

private lemma exists_unit_lattice_mem_sdiff {N : ℕ}
    {ZMinus : Set (EuclideanSpace ℝ (Fin N))} (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ ZMinus)
    (hsub : ZMinus ⊆ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))))
    (hne : ZMinus ≠ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))))
    (hadd : ∀ ξ ∈ ZMinus, ∀ η ∈ ZMinus, ξ + η ∈ ZMinus) :
    ∃ ξp ∈ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) \ ZMinus, ‖ξp‖ = 1 := by
  by_contra hno; push Not at hno
  have hbasis : ∀ i : Fin N,
      EuclideanSpace.single i (1 : ℝ) ∈ ZMinus ∧ -EuclideanSpace.single i (1 : ℝ) ∈ ZMinus :=
    fun i ↦ ⟨by_contra fun hnot ↦ hno _ ⟨basisVec_mem_integerLattice i, hnot⟩ (by simp),
      by_contra fun hnot ↦ hno _ ⟨(integerLattice N).neg_mem (basisVec_mem_integerLattice i),
        hnot⟩ (by simp)⟩
  let M : AddSubmonoid (EuclideanSpace ℝ (Fin N)) := ⟨⟨ZMinus, fun hx hy ↦ hadd _ hx _ hy⟩, h0⟩
  have hzsmul : ∀ (k : ℤ) (i : Fin N), k • EuclideanSpace.single i (1 : ℝ) ∈ M := fun k i ↦ by
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk; simpa using M.nsmul_mem (hbasis i).1 k
    · have hk' : 0 ≤ -k := by omega
      lift -k to ℕ using hk' with n hn
      rw [show k • EuclideanSpace.single i (1 : ℝ) = n • (-EuclideanSpace.single i (1 : ℝ)) by
        rw [← neg_neg k, ← hn, neg_smul, natCast_zsmul, smul_neg]]
      exact M.nsmul_mem (hbasis i).2 n
  refine hne (Set.Subset.antisymm hsub fun ξ hξ ↦ ?_)
  rw [show ξ = ∑ i : Fin N, ⌊ξ i⌋ • EuclideanSpace.single i (1 : ℝ) from PiLp.ext fun j ↦ by
    obtain ⟨k, hk⟩ := hξ j
    simp [Finset.sum_apply, Pi.single_apply, show (⌊ξ j⌋ : ℝ) = ξ j by simp [hk]]]
  exact M.sum_mem fun i _ ↦ hzsmul ⌊ξ i⌋ i

private lemma exists_preconnected_tail_openInterval {α ω : EReal} (hlt : α < ω) {l : Filter ℝ}
    (hl : l = rightAt α ∨ l = leftAt ω) {P : ℝ → Prop} (hev : ∀ᶠ t in l, P t) :
    ∃ I : Set ℝ, IsPreconnected I ∧ I ⊆ openInterval α ω ∧ I.Nonempty ∧
      (∀ᶠ t in l, t ∈ I) ∧ ∀ t ∈ I, P t := by
  obtain ⟨mid, hmid⟩ := openInterval_nonempty_iff.2 hlt
  rcases hl with rfl | rfl
  · induction α using EReal.rec with
    | bot =>
      rw [rightAt_bot] at hev ⊢
      obtain ⟨T, hT⟩ := eventually_atBot.1 hev
      refine ⟨Set.Iic (min T (mid - 1)), isPreconnected_Iic, fun t ht ↦ ?_,
        ⟨min T (mid - 1), le_rfl⟩, Iic_mem_atBot _, fun t ht ↦ hT t (ht.trans (min_le_left _ _))⟩
      exact ⟨EReal.bot_lt_coe t, (EReal.coe_lt_coe_iff.2
        (by linarith [ht.trans (min_le_right T (mid - 1))])).trans hmid.2⟩
    | coe a =>
      rw [rightAt_coe] at hev ⊢
      obtain ⟨u, hau, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        (hev.and (eventually_mem_openInterval_rightAt hlt))
      exact ⟨Set.Ioo a u, isPreconnected_Ioo, fun t ht ↦ (hu ht).2,
        ⟨(a + u) / 2, by constructor <;> linarith [Set.mem_Ioi.1 hau]⟩,
        Ioo_mem_nhdsGT hau, fun t ht ↦ (hu ht).1⟩
    | top => exact absurd hlt not_top_lt
  · induction ω using EReal.rec with
    | bot => exact absurd hlt not_lt_bot
    | coe b =>
      rw [leftAt_coe] at hev ⊢
      obtain ⟨u, hub, hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
        (hev.and (eventually_mem_openInterval_leftAt hlt))
      exact ⟨Set.Ioo u b, isPreconnected_Ioo, fun t ht ↦ (hu ht).2,
        ⟨(u + b) / 2, by constructor <;> linarith [Set.mem_Iio.1 hub]⟩,
        Ioo_mem_nhdsLT hub, fun t ht ↦ (hu ht).1⟩
    | top =>
      rw [leftAt_top] at hev ⊢
      obtain ⟨T, hT⟩ := eventually_atTop.1 hev
      refine ⟨Set.Ici (max T (mid + 1)), isPreconnected_Ici, fun t ht ↦ ?_,
        ⟨max T (mid + 1), le_rfl⟩, Ici_mem_atTop _, fun t ht ↦ hT t ((le_max_left _ _).trans ht)⟩
      exact ⟨hmid.1.trans (EReal.coe_lt_coe_iff.2
        (by linarith [(le_max_right T (mid + 1)).trans ht])), EReal.coe_lt_top t⟩

private lemma exists_single_cell_tendsto_of_tendsto_biUnion {N : ℕ}
    {V : EuclideanSpace ℝ (Fin N) → ℝ} {c δc : ℝ} (hc : 0 ≤ c) (hδ : δc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hpend : IsPendulumPotential V) {Z : Set (EuclideanSpace ℝ (Fin N))}
    (hZ_ne : Z.Nonempty) (hZ_sub : Z ⊆ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))))
    {α ω : EReal} (hlt : α < ω) {q : ℝ → EuclideanSpace ℝ (Fin N)}
    (hq : ContinuousOn q (openInterval α ω)) {l : Filter ℝ}
    (hl : l = rightAt α ∨ l = leftAt ω)
    (htend : Tendsto (fun t ↦ Metric.infDist (q t) (⋃ ξ ∈ Z, pendulumCell V c δc ξ)) l (𝓝 0)) :
    ∃ ξ₀ ∈ Z, Tendsto (fun t ↦ Metric.infDist (q t) (pendulumCell V c δc ξ₀)) l (𝓝 0) := by
  let U_set := ⋃ ξ ∈ Z, pendulumCell V c δc ξ
  have hcell_ne : ∀ ξ ∈ Z, (pendulumCell V c δc ξ).Nonempty := fun ξ hξ ↦
    ⟨ξ, mem_pendulumCell_self hpend hc hδ.2.le (hZ_sub hξ)⟩
  have hU_ne : U_set.Nonempty := ⟨hZ_ne.some, Set.mem_biUnion hZ_ne.some_mem
    (mem_pendulumCell_self hpend hc hδ.2.le (hZ_sub hZ_ne.some_mem))⟩
  obtain ⟨I, hI_conn, hI_sub, ⟨t₀, ht₀⟩, hI_ev, hI_lt⟩ := exists_preconnected_tail_openInterval
    hlt hl (htend.eventually (Iio_mem_nhds (by linarith [hδ.1] : 0 < δc / 2)))
  obtain ⟨y₀, hy₀_mem, hy₀_dist⟩ := (Metric.infDist_lt_iff hU_ne).1 (hI_lt t₀ ht₀)
  rcases Set.mem_iUnion₂.1 hy₀_mem with ⟨ξ₀, hξ₀, hy₀_cell⟩
  have hfar : ∀ x : EuclideanSpace ℝ (Fin N), ∀ ξ ∈ Z, ξ ≠ ξ₀ →
      ∀ y ∈ pendulumCell V c δc ξ, dist x y < δc / 2 →
        (3 / 2) * δc ≤ Metric.infDist x (pendulumCell V c δc ξ₀) := fun x ξ hξ hne y hy hxy ↦
    (Metric.le_infDist (hcell_ne ξ₀ hξ₀)).2 fun z hz ↦ by
      have hsep := two_mul_delta_le_dist_pendulumCell (hZ_sub hξ₀) (hZ_sub hξ) hne.symm hz hy
      have htri := dist_triangle z x y; rw [dist_comm z x] at htri; linarith
  have hI_cover : I ⊆
      (openInterval α ω ∩ {t | Metric.infDist (q t) (pendulumCell V c δc ξ₀) < δc}) ∪
      (openInterval α ω ∩ {t | δc < Metric.infDist (q t) (pendulumCell V c δc ξ₀)}) :=
    fun t ht ↦ by
      obtain ⟨y, hy_mem, hy_dist⟩ := (Metric.infDist_lt_iff hU_ne).1 (hI_lt t ht)
      rcases Set.mem_iUnion₂.1 hy_mem with ⟨ξ, hξ, hy_cell⟩
      by_cases hξ_eq : ξ = ξ₀
      · exact Or.inl ⟨hI_sub ht, hξ_eq ▸ (Metric.infDist_le_dist_of_mem hy_cell).trans_lt
          (hy_dist.trans (by linarith [hδ.1]))⟩
      · exact Or.inr ⟨hI_sub ht, lt_of_lt_of_le (by linarith [hδ.1] : δc < 3 / 2 * δc)
          (hfar (q t) ξ hξ hξ_eq y hy_cell hy_dist)⟩
  have hI_sub_O₁ : ∀ t ∈ I, Metric.infDist (q t) (pendulumCell V c δc ξ₀) < δc := fun t ht ↦
    (hI_conn.subset_left_of_subset_union
      (((Metric.continuous_infDist_pt _).comp_continuousOn hq).isOpen_inter_preimage
        (isOpen_openInterval α ω) isOpen_Iio)
      (((Metric.continuous_infDist_pt _).comp_continuousOn hq).isOpen_inter_preimage
        (isOpen_openInterval α ω) isOpen_Ioi)
      (Set.disjoint_left.2 fun _ h1 h2 ↦ lt_asymm h1.2 h2.2) hI_cover
      ⟨t₀, ht₀, hI_sub ht₀, (Metric.infDist_le_dist_of_mem hy₀_cell).trans_lt
        (hy₀_dist.trans (by linarith [hδ.1]))⟩ ht).2
  have hcongr : ∀ᶠ t in l,
      Metric.infDist (q t) (pendulumCell V c δc ξ₀) = Metric.infDist (q t) U_set :=
    hI_ev.mono fun t ht ↦ le_antisymm
      ((Metric.le_infDist hU_ne).2 fun y hy ↦ by
        by_cases hy_near : dist (q t) y < δc / 2
        · rcases Set.mem_iUnion₂.1 hy with ⟨ξ, hξ, hy_cell⟩
          by_cases hξ_eq : ξ = ξ₀
          · exact hξ_eq ▸ Metric.infDist_le_dist_of_mem hy_cell
          · exfalso; have := hfar (q t) ξ hξ hξ_eq y hy_cell hy_near
            linarith [hI_sub_O₁ t ht, hδ.1]
        · push Not at hy_near
          obtain ⟨y', hy'_mem, hy'_dist⟩ := (Metric.infDist_lt_iff hU_ne).1 (hI_lt t ht)
          rcases Set.mem_iUnion₂.1 hy'_mem with ⟨ξ', hξ', hy'_cell⟩
          by_cases hξ'_eq : ξ' = ξ₀
          · exact ((Metric.infDist_le_dist_of_mem (hξ'_eq ▸ hy'_cell)).trans hy'_dist.le).trans
              hy_near
          · exfalso; have := hfar (q t) ξ' hξ' hξ'_eq y' hy'_cell hy'_dist
            linarith [hI_sub_O₁ t ht, hδ.1])
      (Metric.infDist_le_infDist_of_subset (Set.subset_biUnion_of_mem hξ₀) (hcell_ne ξ₀ hξ₀))
  exact ⟨ξ₀, hξ₀, htend.congr' (hcongr.mono fun _ h ↦ h.symm)⟩

private lemma actionOn_eq_zero_of_eventuallyEq_const {N : ℕ} {ϕ : ℝ → ℝ}
    (hΦ : IsNFunction (nFunctionOfDensity ϕ)) {V : EuclideanSpace ℝ (Fin N) → ℝ} {c : ℝ}
    {s : Set ℝ} (hs : MeasurableSet s) {η : ℝ → EuclideanSpace ℝ (Fin N)}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hVx₀ : V x₀ = c)
    (hev : ∀ t ∈ s, η =ᶠ[𝓝 t] fun _ ↦ x₀) : actionOn ϕ V c s η = 0 := by
  rw [actionOn_def, ← lintegral_zero (μ := (volume : Measure ℝ).restrict s)]
  refine lintegral_congr_ae ((ae_restrict_mem hs).mono fun t ht ↦ ?_)
  have h1 := hev t ht
  dsimp only
  rw [h1.deriv_eq, deriv_const', norm_zero, hΦ.map_zero, h1.eq_of_nhds, hVx₀, sub_self,
    add_zero, ENNReal.ofReal_zero]

private lemma exists_pendulum_segment_exit {N : ℕ}
    {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : Continuous V) (hpend : IsPendulumPotential V)
    {c δc : ℝ} (hc : 0 ≤ c) (hδ : δc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {ZMinus ZPlus : Set (EuclideanSpace ℝ (Fin N))}
    (hZM_sub : ZMinus ⊆ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))))
    (hZP_sub : ZPlus ⊆ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))))
    (hsep : IsSublevelSeparated V c
      (⋃ ξ ∈ ZMinus, pendulumCell V c δc ξ) (⋃ ξ ∈ ZPlus, pendulumCell V c δc ξ))
    {ξp : EuclideanSpace ℝ (Fin N)} (hξp_lat : ξp ∈ integerLattice N) (hξp_norm : ‖ξp‖ = 1) :
    ∃ σ τ : ℝ, 0 ≤ σ ∧ σ < τ ∧ τ ≤ 1 ∧
      σ • ξp ∈ pendulumCell V c δc 0 ∧ τ • ξp ∈ pendulumCell V c δc ξp ∧
      V (σ • ξp) = c ∧ V (τ • ξp) = c ∧ ∀ t ∈ Set.Ioo σ τ, c < V (t • ξp) := by
  have hξp_ne0 : ξp ≠ 0 := fun h ↦ by simp [h] at hξp_norm
  let S₁ : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | t • ξp ∈ pendulumCell V c δc 0}
  have hS₁_bdd : BddAbove S₁ := ⟨1, fun _ hx ↦ hx.1.2⟩
  let σ := sSup S₁
  have hσ_mem : σ ∈ S₁ := (isClosed_Icc.inter ((isClosed_pendulumCell hV c δc 0).preimage
    (continuous_id.smul continuous_const))).csSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, by
      simpa using mem_pendulumCell_self hpend hc hδ.2.le (integerLattice N).zero_mem⟩ hS₁_bdd
  let S₂ : Set ℝ := {t ∈ Set.Icc σ 1 | t • ξp ∈ pendulumCell V c δc ξp}
  have hS₂_bdd : BddBelow S₂ := ⟨σ, fun _ hx ↦ hx.1.1⟩
  let τ := sInf S₂
  have hτ_mem : τ ∈ S₂ := (isClosed_Icc.inter ((isClosed_pendulumCell hV c δc ξp).preimage
    (continuous_id.smul continuous_const))).csInf_mem ⟨1, ⟨hσ_mem.1.2, le_rfl⟩, by
      simpa using mem_pendulumCell_self hpend hc hδ.2.le hξp_lat⟩ hS₂_bdd
  have hστ : σ < τ := lt_of_le_of_ne hτ_mem.1.1 fun heq ↦ by
    have hsep_pt := two_mul_delta_le_dist_pendulumCell (integerLattice N).zero_mem hξp_lat
      hξp_ne0.symm hσ_mem.2 (heq ▸ hτ_mem.2)
    rw [dist_self] at hsep_pt; linarith [hδ.1]
  have hgt_seg : ∀ t ∈ Set.Ioo σ τ, c < V (t • ξp) := fun t ht ↦ by
    have hnot_lat : ∀ ξ ∈ integerLattice N, t • ξp ∉ pendulumCell V c δc ξ := fun ξ hξ hm ↦ by
      by_cases h0 : ξ = 0
      · exact (le_csSup hS₁_bdd ⟨⟨hσ_mem.1.1.trans ht.1.le, ht.2.le.trans hτ_mem.1.2⟩,
          h0 ▸ hm⟩).not_gt ht.1
      by_cases hp : ξ = ξp
      · exact (csInf_le hS₂_bdd ⟨⟨ht.1.le, ht.2.le.trans hτ_mem.1.2⟩, hp ▸ hm⟩).not_gt ht.2
      rw [mem_pendulumCell_iff] at hm
      rcases le_or_gt t (1 / 2) with ht_half | ht_half
      · have hd0 : dist (t • ξp) 0 ≤ 1 / 2 := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hσ_mem.1.1.trans ht.1.le),
            hξp_norm, mul_one]; exact ht_half
        have h1 := one_le_dist_of_mem_integerLattice_ne (integerLattice N).zero_mem hξ (Ne.symm h0)
        have htri := dist_triangle 0 (t • ξp) ξ; rw [dist_comm 0 (t • ξp)] at htri
        linarith [hm.2, hδ.1]
      · have hdp : dist (t • ξp) ξp ≤ 1 / 2 := by
          rw [dist_eq_norm, show t • ξp - ξp = (t - 1) • ξp by module, norm_smul,
            Real.norm_of_nonpos (by linarith [ht.2, hτ_mem.1.2]), hξp_norm, mul_one]; linarith
        have h1 := one_le_dist_of_mem_integerLattice_ne hξp_lat hξ (Ne.symm hp)
        have htri := dist_triangle ξp (t • ξp) ξ; rw [dist_comm ξp (t • ξp)] at htri
        linarith [hm.2, hδ.1]
    by_contra hle; push Not at hle
    have hsub : t • ξp ∈ sublevel V c := hle
    rw [← hsep.union_eq] at hsub
    rcases hsub with hm | hp
    · rcases Set.mem_iUnion₂.1 hm with ⟨ξ, hξ, hc'⟩; exact hnot_lat ξ (hZM_sub hξ) hc'
    · rcases Set.mem_iUnion₂.1 hp with ⟨ξ, hξ, hc'⟩; exact hnot_lat ξ (hZP_sub hξ) hc'
  have hcont_V : Continuous (fun t : ℝ ↦ V (t • ξp)) :=
    hV.comp (continuous_id.smul continuous_const)
  have hVσ : V (σ • ξp) = c := by
    have hne : (𝓝[Set.Ioo σ τ] σ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo hστ.ne]; exact left_mem_Icc.2 hστ.le
    exact le_antisymm (pendulumCell_subset_sublevel V c δc 0 hσ_mem.2)
      (ge_of_tendsto (hcont_V.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hgt_seg t ht).le))
  have hVτ : V (τ • ξp) = c := by
    have hne : (𝓝[Set.Ioo σ τ] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo hστ.ne]; exact right_mem_Icc.2 hστ.le
    exact le_antisymm (pendulumCell_subset_sublevel V c δc ξp hτ_mem.2)
      (ge_of_tendsto (hcont_V.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hgt_seg t ht).le))
  exact ⟨σ, τ, hσ_mem.1.1, hστ, hτ_mem.1.2, hσ_mem.2, hτ_mem.2, hVσ, hVτ, hgt_seg⟩

private lemma actionFun_pendulum_comparison_le {N : ℕ}
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : Continuous V) (hpend : IsPendulumPotential V)
    {c δc : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V)) (hδ : δc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {ZMinus ZPlus : Set (EuclideanSpace ℝ (Fin N))}
    (hZM_sub : ZMinus ⊆ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))))
    (hZP_sub : ZPlus ⊆ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))))
    (hsep : IsSublevelSeparated V c
      (⋃ ξ ∈ ZMinus, pendulumCell V c δc ξ) (⋃ ξ ∈ ZPlus, pendulumCell V c δc ξ))
    {ξp : EuclideanSpace ℝ (Fin N)} (hξp_lat : ξp ∈ integerLattice N)
    (hξp_norm : ‖ξp‖ = 1) (hξp_plus : ξp ∈ ZPlus)
    (h0_minus : (0 : EuclideanSpace ℝ (Fin N)) ∈ ZMinus) :
    let M_V := sSup (V '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
    minAction ϕ V c (⋃ ξ ∈ ZMinus, pendulumCell V c δc ξ)
        (⋃ ξ ∈ ZPlus, pendulumCell V c δc ξ) ≤
      ENNReal.ofReal (nFunctionOfDensity ϕ 1 + M_V) := by
  intro M_V
  let VcMinus := ⋃ ξ ∈ ZMinus, pendulumCell V c δc ξ
  let VcPlus := ⋃ ξ ∈ ZPlus, pendulumCell V c δc ξ
  obtain ⟨σ, τ, hσ0, hστ, hτ1, hσ_cell, hτ_cell, hVσ, hVτ, hgt_seg⟩ :=
    exists_pendulum_segment_exit hV hpend hc.1 hδ hZM_sub hZP_sub hsep hξp_lat hξp_norm
  let η : ℝ → EuclideanSpace ℝ (Fin N) :=
    fun t ↦ if t ≤ σ then σ • ξp else if t ≤ τ then t • ξp else τ • ξp
  have hη_curve : IsW1PhiCurve ϕ η := by
    have hseg : IsW1PhiCurve ϕ (fun t : ℝ ↦ t • ξp) := by
      have heq : (fun t : ℝ ↦ (1 - t) • (0 : EuclideanSpace ℝ (Fin N)) + t • ξp) =
          fun t : ℝ ↦ t • ξp := by ext t; simp
      exact heq ▸ isW1PhiCurve_segment hϕ 0 ξp
    have heq : (fun t ↦ if t ≤ σ then (if σ ≤ τ then σ • ξp else τ • ξp)
        else if t ≤ τ then t • ξp else τ • ξp) = η := by
      ext t; by_cases h1 : t ≤ σ <;> simp [η, h1, hστ.le]
    exact heq ▸ (hseg.clampRight hϕ τ).clampLeft hϕ σ
  have hη_mem : η ∈ admissibleSet ϕ V c VcMinus VcPlus := by
    refine admissibleSet_tendsto ⟨hη_curve, fun t ↦ by
      dsimp [η]; split_ifs with h1 h2
      · exact hVσ.ge
      · by_cases hlt : t < τ
        · exact (hgt_seg t ⟨lt_of_not_ge h1, hlt⟩).le
        · rw [le_antisymm h2 (le_of_not_gt hlt), hVτ]
      · exact hVτ.ge⟩
      (tendsto_const_nhds.congr' <| Eventually.mono (Iic_mem_atBot σ) fun t (ht : t ≤ σ) ↦ by
        simp [Metric.infDist_zero_of_mem (show η t ∈ VcMinus by
          rw [show η t = σ • ξp by simp [η, ht]]; exact Set.mem_biUnion h0_minus hσ_cell)])
      (tendsto_const_nhds.congr' <| Eventually.mono (Ioi_mem_atTop τ) fun t (ht : τ < t) ↦ by
        simp [Metric.infDist_zero_of_mem (show η t ∈ VcPlus by
          rw [show η t = τ • ξp by simp [η, (by linarith : ¬ t ≤ σ), not_le.2 ht]]
          exact Set.mem_biUnion hξp_plus hτ_cell)])
  have hsplit : actionFun ϕ V c η =
      actionOn ϕ V c (Iio σ) η + (actionOn ϕ V c (Ioo σ τ) η + actionOn ϕ V c (Ioi τ) η) := by
    have hu : Iio σ ∪ Ioi σ =ᵐ[volume] (univ : Set ℝ) := by
      filter_upwards [Measure.ae_ne volume σ] with t ht; simp [ht]
    have hi : Ioo σ τ ∪ Ioi τ =ᵐ[volume] Ioi σ := by
      filter_upwards [Measure.ae_ne volume τ] with t ht
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨by rintro (⟨h1, _⟩ | h2); exacts [h1, hστ.trans h2],
        fun h1 ↦ (lt_or_gt_of_ne ht).imp (fun hlt ↦ ⟨h1, hlt⟩) id⟩
    have hd1 : Disjoint (Iio σ) (Ioi σ) := Set.disjoint_left.2 fun _ h1 h2 ↦ lt_asymm h1 h2
    have hd2 : Disjoint (Ioo σ τ) (Ioi τ) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ (not_lt_of_ge h1.2.le) h2
    rw [← actionOn_univ, ← actionOn_congr_set hu, actionOn_union_of_disjoint hd1 measurableSet_Ioi,
      ← actionOn_congr_set hi, actionOn_union_of_disjoint hd2 measurableSet_Ioi]
  have hzero_left : actionOn ϕ V c (Iio σ) η = 0 :=
    actionOn_eq_zero_of_eventuallyEq_const hϕ.isNFunction measurableSet_Iio hVσ fun _ ht ↦
      Eventually.mono (Iio_mem_nhds ht) fun s (hs : s < σ) ↦ by simp [η, hs.le]
  have hzero_right : actionOn ϕ V c (Ioi τ) η = 0 :=
    actionOn_eq_zero_of_eventuallyEq_const hϕ.isNFunction measurableSet_Ioi hVτ fun _ ht ↦
      Eventually.mono (Ioi_mem_nhds ht) fun s (hs : τ < s) ↦ by
        simp [η, (by linarith : ¬ s ≤ σ), not_le.2 hs]
  have hMV_bdd : BddAbove (V '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).image hV).bddAbove
  have hmid_le : actionOn ϕ V c (Ioo σ τ) η ≤ ENNReal.ofReal (nFunctionOfDensity ϕ 1 + M_V) := by
    have hmono : actionOn ϕ V c (Ioo σ τ) η ≤
        ∫⁻ _ in Ioo σ τ, ENNReal.ofReal (nFunctionOfDensity ϕ 1 + M_V) ∂volume := by
      rw [actionOn_def]
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      have hev : η =ᶠ[𝓝 t] fun s ↦ s • ξp :=
        Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by simp [η, not_le.2 hs.1, hs.2.le]
      have hd1 : HasDerivAt (fun s : ℝ ↦ s • ξp) ξp t := by
        simpa using (hasDerivAt_id t).smul_const ξp
      have hball : η t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
        rw [hev.eq_of_nhds, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (hσ0.trans ht.1.le), hξp_norm, mul_one]; exact ht.2.le.trans hτ1
      rw [hev.deriv_eq, hd1.deriv, hξp_norm]
      linarith [le_csSup hMV_bdd ⟨η t, hball, rfl⟩, hc.1]
    refine hmono.trans ?_; rw [setLIntegral_const, Real.volume_Ioo]
    exact mul_le_of_le_one_right'
      ((ENNReal.ofReal_le_ofReal (by linarith : τ - σ ≤ 1)).trans_eq ENNReal.ofReal_one)
  rw [minAction_def]
  refine (iInf₂_le η hη_mem).trans ?_
  rw [hsplit, hzero_left, hzero_right, zero_add, add_zero]; exact hmid_le

private lemma infDist_sub_pendulumCell_eq {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hpend : IsPendulumPotential V) {c δc : ℝ} (hc : 0 ≤ c) (hδ : δc ≤ 1 / 2)
    {ξ ξm : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ integerLattice N)
    (hξm : ξm ∈ integerLattice N) (x : EuclideanSpace ℝ (Fin N)) :
    Metric.infDist (x - ξm) (pendulumCell V c δc (ξ - ξm)) =
      Metric.infDist x (pendulumCell V c δc ξ) := by
  refine le_antisymm
    ((Metric.le_infDist ⟨ξ, mem_pendulumCell_self hpend hc hδ hξ⟩).2 fun w hw ↦
      (Metric.infDist_le_dist_of_mem ((pendulumCell_sub hpend c δc ξ hξm w).2 hw)).trans_eq
        (dist_sub_right x w ξm))
    ((Metric.le_infDist ⟨ξ - ξm, mem_pendulumCell_self hpend hc hδ
        ((integerLattice N).sub_mem hξ hξm)⟩).2 fun z hz ↦ ?_)
  have hz' : z + ξm ∈ pendulumCell V c δc ξ := by
    simpa [add_sub_cancel_right] using
      (pendulumCell_sub hpend c δc ξ hξm (z + ξm)).1 (by simpa using hz)
  exact (Metric.infDist_le_dist_of_mem hz').trans_eq
    (by rw [← dist_add_right (x - ξm) z ξm, sub_add_cancel])

private lemma actionFun_sub_const_eq {N : ℕ} {ϕ : ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin N) → ℝ} (hpend : IsPendulumPotential V) (c : ℝ)
    {q : ℝ → EuclideanSpace ℝ (Fin N)} (hq : IsW1PhiCurve ϕ q)
    {ξm : EuclideanSpace ℝ (Fin N)} (hξm : ξm ∈ integerLattice N) :
    actionFun ϕ V c (fun t ↦ q t - ξm) = actionFun ϕ V c q := by
  have hderiv_ae : deriv (fun t ↦ q t - ξm) =ᵐ[volume.restrict Set.univ] deriv q := by
    rw [Measure.restrict_univ]; exact hq.ae_hasDerivAt.mono fun _ ht ↦ (ht.sub_const ξm).deriv
  rw [actionFun_def, actionFun_def, actionOn_def, actionOn_def]
  exact lintegral_congr_ae (hderiv_ae.mono fun t ht ↦ by
    dsimp only; rw [ht, hpend.sub_mem (q t) hξm])

private lemma norm_sub_le_of_actionFun_le {N : ℕ} {ϕ : ℝ → ℝ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    {c M₀ R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hR₀_spec : ∀ q : ℝ → EuclideanSpace ℝ (Fin N), IsW1PhiCurve ϕ q →
      ∀ σ τ : ℝ, σ < τ → (∀ t ∈ Set.Ioo σ τ, c ≤ V (q t)) →
      actionOn ϕ V c (Set.Ioo σ τ) q ≤ ENNReal.ofReal M₀ → ‖q τ - q σ‖ ≤ R₀)
    {q : ℝ → EuclideanSpace ℝ (Fin N)} (hq : IsW1PhiCurve ϕ q) (hpot : ∀ t, c ≤ V (q t))
    (hact : actionFun ϕ V c q ≤ ENNReal.ofReal M₀) (t₀ t : ℝ) : ‖q t - q t₀‖ ≤ R₀ := by
  rcases lt_trichotomy t t₀ with ht | rfl | ht
  · simpa [norm_sub_rev] using hR₀_spec q hq t t₀ ht (fun s _ ↦ hpot s)
      ((actionOn_le_actionFun _ q).trans hact)
  · simp [hR₀]
  · exact hR₀_spec q hq t₀ t ht (fun s _ ↦ hpot s) ((actionOn_le_actionFun _ q).trans hact)

/-- Monotonicity of `HasBoundedMinimization` with respect to the uniform radius `R`. -/
theorem HasBoundedMinimization.mono {E : Type*} [SeminormedAddCommGroup E]
    {f : (ℝ → E) → ℝ≥0∞} {Γ : Set (ℝ → E)} {R₁ R₂ : ℝ}
    (h : HasBoundedMinimization f Γ R₁) (hle : R₁ ≤ R₂) : HasBoundedMinimization f Γ R₂ := by
  rw [hasBoundedMinimization_iff_forall_lt] at h ⊢
  refine ⟨h.1.trans_le hle, fun S hS ↦ ?_⟩
  obtain ⟨q, hq, hbdd, hlt⟩ := h.2 S hS
  exact ⟨q, hq, fun t ↦ (hbdd t).trans hle, hlt⟩

/-- Uniform bounded minimization `(J_c)` for all admissible partitions `ZMinus ∪ ZPlus = ℤ^N`. -/
theorem hasBoundedMinimization_pendulum_of_admissible {N : ℕ} [NeZero N]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : Continuous V) (hpend : IsPendulumPotential V)
    {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V)) :
    ∃ R > 0, ∀ {δc : ℝ}, δc ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      (∀ x, 1 / 2 - δc < Metric.infDist x (integerLattice N) →
        c + (pendulumThreshold V - c) / 2 ≤ V x) →
      ∀ ZMinus : Set (EuclideanSpace ℝ (Fin N)),
        (0 : EuclideanSpace ℝ (Fin N)) ∈ ZMinus →
        ZMinus ⊆ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) →
        ZMinus ≠ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) →
        (∀ ξ ∈ ZMinus, ∀ η ∈ ZMinus, ξ + η ∈ ZMinus) →
        let ZPlus : Set (EuclideanSpace ℝ (Fin N)) :=
          (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) \ ZMinus
        let VcMinus := ⋃ ξ ∈ ZMinus, pendulumCell V c δc ξ
        let VcPlus := ⋃ ξ ∈ ZPlus, pendulumCell V c δc ξ
        HasBoundedMinimization (actionFun ϕ V c) (admissibleSet ϕ V c VcMinus VcPlus) R := by
  let M_V : ℝ := sSup (V '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hMV_nn : 0 ≤ M_V := by
    have hbdd := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).image hV).bddAbove
    linarith [le_csSup hbdd ⟨0, by simp, rfl⟩, hpend.nonneg 0]
  let M₀ : ℝ := nFunctionOfDensity ϕ 1 + M_V + 1
  have hM₀ : 0 < M₀ := by linarith [hϕ.isNFunction.nonneg 1]
  obtain ⟨R₀, hR₀, hR₀_spec⟩ := exists_disp_bound_of_actionOn_le hϕ hV hpend hc hM₀
  let R₁ : ℝ := 1 / 2 + R₀
  have hR₁ : 0 < R₁ := by dsimp [R₁]; linarith
  refine ⟨R₁, hR₁, fun {δc} hδ hgap ZMinus h0 hZM_sub hZM_ne hadd ↦ ?_⟩
  intro ZPlus VcMinus VcPlus
  obtain ⟨ξp, ⟨hξp_lat, hξp_nmem⟩, hξp_norm⟩ :=
    exists_unit_lattice_mem_sdiff h0 hZM_sub hZM_ne hadd
  have hξp_plus : ξp ∈ ZPlus := ⟨hξp_lat, hξp_nmem⟩
  have hZP_sub : ZPlus ⊆ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) := Set.sdiff_subset
  obtain ⟨hsep, _, _, _⟩ := isSublevelSeparated_pendulumPartition hV hpend hc hδ hgap
    disjoint_sdiff_self_right (Set.union_sdiff_cancel hZM_sub) ⟨0, h0⟩ ⟨ξp, hξp_plus⟩
  have hmin_lt : minAction ϕ V c VcMinus VcPlus < ENNReal.ofReal M₀ :=
    (actionFun_pendulum_comparison_le hϕ hV hpend hc hδ hZM_sub hZP_sub hsep hξp_lat hξp_norm
      hξp_plus h0).trans_lt (ENNReal.ofReal_lt_ofReal_iff hM₀ |>.2 (by dsimp [M₀]; linarith))
  rw [hasBoundedMinimization_iff_forall_lt]
  refine ⟨hR₁, fun S hS ↦ ?_⟩
  have hS'_gt : ⨅ q ∈ admissibleSet ϕ V c VcMinus VcPlus, actionFun ϕ V c q <
      min S (ENNReal.ofReal M₀) := lt_min hS (minAction_def ϕ V c VcMinus VcPlus ▸ hmin_lt)
  simp_rw [iInf_lt_iff, exists_prop] at hS'_gt
  obtain ⟨q, hq_mem, hq_act⟩ := hS'_gt
  have hq_act_M₀ : actionFun ϕ V c q ≤ ENNReal.ofReal M₀ := (hq_act.trans_le (min_le_right _ _)).le
  have hq_bdd : ∀ t, ‖q t‖ ≤ ‖q 0‖ + R₀ := fun t ↦ by
    have hdiff := norm_sub_le_of_actionFun_le hR₀.le hR₀_spec hq_mem.1.1 hq_mem.1.2 hq_act_M₀ 0 t
    calc ‖q t‖ = ‖(q t - q 0) + q 0‖ := by congr 1; abel
      _ ≤ ‖q t - q 0‖ + ‖q 0‖ := norm_add_le _ _
      _ ≤ ‖q 0‖ + R₀ := by linarith
  obtain ⟨ξm, hξm_mem, hξm_tend⟩ := exists_single_cell_tendsto_of_tendsto_biUnion
    hc.1 hδ hpend ⟨0, h0⟩ hZM_sub (bot_lt_top : (⊥ : EReal) < ⊤)
    hq_mem.1.1.continuous.continuousOn (l := atBot) (Or.inl rfl)
    (tendsto_infDist_atBot_zero hϕ hV hsep hq_mem (hq_act_M₀.trans_lt ENNReal.ofReal_lt_top) hq_bdd)
  obtain ⟨ξp', hξp'_mem, hξp'_tend⟩ := exists_single_cell_tendsto_of_tendsto_biUnion
    hc.1 hδ hpend ⟨ξp, hξp_plus⟩ hZP_sub (bot_lt_top : (⊥ : EReal) < ⊤)
    hq_mem.1.1.continuous.continuousOn (l := atTop) (Or.inr rfl)
    (tendsto_infDist_atTop_zero hϕ hV hsep hq_mem (hq_act_M₀.trans_lt ENNReal.ofReal_lt_top) hq_bdd)
  obtain ⟨t₀, ht₀⟩ := (hξm_tend.eventually (Iio_mem_nhds hδ.1)).exists
  obtain ⟨y, hy_cell, hy_dist⟩ := (Metric.infDist_lt_iff
    ⟨ξm, mem_pendulumCell_self hpend hc.1 hδ.2.le (hZM_sub hξm_mem)⟩).1 ht₀
  have hdist_t₀ : dist (q t₀) ξm ≤ 1 / 2 := ((dist_triangle (q t₀) y ξm).trans
    (add_le_add hy_dist.le (mem_pendulumCell_iff.1 hy_cell).2)).trans_eq (by ring)
  let v : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ q t - ξm
  have hv_curve : IsW1PhiCurve ϕ v := by
    have heq : (q + fun _ : ℝ ↦ -ξm) = v := by ext t; simp [v, sub_eq_add_neg]
    exact heq ▸ hq_mem.1.1.add hϕ (IsW1PhiCurve.const hϕ (-ξm))
  have hv_pot : ∀ t, c ≤ V (v t) := fun t ↦ by
    dsimp [v]; rw [hpend.sub_mem (q t) (hZM_sub hξm_mem)]; exact hq_mem.1.2 t
  have hv_bot : Tendsto (fun t ↦ Metric.infDist (v t) VcMinus) atBot (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun t ↦ Metric.infDist_le_infDist_of_subset (Set.subset_biUnion_of_mem h0)
        ⟨0, mem_pendulumCell_self hpend hc.1 hδ.2.le (integerLattice N).zero_mem⟩)
      (hξm_tend.congr fun t ↦ by simpa [v, sub_self] using (infDist_sub_pendulumCell_eq hpend hc.1
        hδ.2.le (hZM_sub hξm_mem) (hZM_sub hξm_mem) (q t)).symm)
  have hdiff_plus : ξp' - ξm ∈ ZPlus :=
    ⟨(integerLattice N).sub_mem (hZP_sub hξp'_mem) (hZM_sub hξm_mem), fun hm ↦
      hξp'_mem.2 (by simpa using hadd ξm hξm_mem (ξp' - ξm) hm)⟩
  have hv_top : Tendsto (fun t ↦ Metric.infDist (v t) VcPlus) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun t ↦ Metric.infDist_le_infDist_of_subset (Set.subset_biUnion_of_mem hdiff_plus)
        ⟨ξp' - ξm, mem_pendulumCell_self hpend hc.1 hδ.2.le (hZP_sub hdiff_plus)⟩)
      (hξp'_tend.congr fun t ↦ (infDist_sub_pendulumCell_eq hpend hc.1 hδ.2.le
        (hZP_sub hξp'_mem) (hZM_sub hξm_mem) (q t)).symm)
  have hv_act : actionFun ϕ V c v = actionFun ϕ V c q :=
    actionFun_sub_const_eq hpend c hq_mem.1.1 (hZM_sub hξm_mem)
  have hv_bdd : ∀ t, ‖v t‖ ≤ R₁ := fun t ↦ by
    have hvt₀ : ‖v t₀‖ ≤ 1 / 2 := by simpa [v, dist_eq_norm] using hdist_t₀
    have hdiff := norm_sub_le_of_actionFun_le hR₀.le hR₀_spec hv_curve hv_pot
      (hv_act ▸ hq_act_M₀) t₀ t
    calc ‖v t‖ = ‖(v t - v t₀) + v t₀‖ := by congr 1; abel
      _ ≤ ‖v t - v t₀‖ + ‖v t₀‖ := norm_add_le _ _
      _ ≤ R₁ := by dsimp [R₁]; linarith
  exact ⟨v, admissibleSet_tendsto ⟨hv_curve, hv_pot⟩ hv_bot hv_top, hv_bdd,
    hv_act.symm ▸ hq_act.trans_le (min_le_left _ _)⟩

end CoercivityAndBoundedMinimization

/-! ### Minimal `c`-connections and multiplicity -/

section Multiplicity

private lemma gradient_sub_mem_integerLattice {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : ContDiff ℝ 1 V) (hpend : IsPendulumPotential V) {ζ : EuclideanSpace ℝ (Fin N)}
    (hζ : ζ ∈ integerLattice N) (x : EuclideanSpace ℝ (Fin N)) :
    gradient V (x - ζ) = gradient V x := by
  have hg1 := ((hV.differentiable one_ne_zero) (x - ζ)).hasGradientAt
  have hg2 := ((hV.differentiable one_ne_zero) x).hasGradientAt
  have h1 := ((hasGradientAt_iff_hasFDerivAt.1 hg1).comp x ((hasFDerivAt_id x).sub_const ζ)
    ).congr_fderiv (ContinuousLinearMap.comp_id _)
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ V (y - ζ))
    (innerSL ℝ (gradient V (x - ζ))) x at h1
  rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦ V (y - ζ)) = V from
    funext fun y ↦ hpend.sub_mem y hζ] at h1
  exact (hasGradientAt_iff_hasFDerivAt.2 h1).unique hg2

/-- Norm bound on a lattice center `ζ ∈ ℤ^N` approached by a trajectory bounded by `B`. -/
theorem norm_center_le_of_tendsto_pendulumCell {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hpend : IsPendulumPotential V) {c δc B : ℝ} (hc : 0 ≤ c) (hδ : δc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {α ω : EReal} (hlt : α < ω) {l : Filter ℝ} (hl : l = rightAt α ∨ l = leftAt ω)
    {q : ℝ → EuclideanSpace ℝ (Fin N)} (hbdd : ∀ t ∈ openInterval α ω, ‖q t‖ ≤ B)
    {ζ : EuclideanSpace ℝ (Fin N)} (hζ : ζ ∈ integerLattice N)
    (htend : Tendsto (fun t ↦ Metric.infDist (q t) (pendulumCell V c δc ζ)) l (𝓝 0)) :
    ‖ζ‖ ≤ B + 1 / 2 := by
  have hev_I : ∀ᶠ t in l, t ∈ openInterval α ω := by
    rcases hl with rfl | rfl; exacts [eventually_mem_openInterval_rightAt hlt,
      eventually_mem_openInterval_leftAt hlt]
  have hneBot : l.NeBot := by
    rcases hl with rfl | rfl; exacts [rightAt_neBot (hlt.trans_le le_top),
      leftAt_neBot (bot_le.trans_lt hlt)]
  obtain ⟨t, ht_dist, ht_open⟩ :=
    @Filter.Eventually.exists _ _ _ hneBot ((htend.eventually (Iio_mem_nhds hδ.1)).and hev_I)
  obtain ⟨y, hy_cell, hy_dist⟩ := (Metric.infDist_lt_iff
    ⟨ζ, mem_pendulumCell_self hpend hc hδ.2.le hζ⟩).1 ht_dist
  have hdy : dist (q t) ζ ≤ 1 / 2 := ((dist_triangle (q t) y ζ).trans
    (add_le_add hy_dist.le (mem_pendulumCell_iff.1 hy_cell).2)).trans_eq (by ring)
  calc ‖ζ‖ = ‖(ζ - q t) + q t‖ := by congr 1; abel
    _ ≤ ‖ζ - q t‖ + ‖q t‖ := norm_add_le _ _
    _ = dist (q t) ζ + ‖q t‖ := by rw [dist_comm, dist_eq_norm]
    _ ≤ B + 1 / 2 := by linarith [hbdd t ht_open]

/-- Uniform radius `R > 0` satisfying both `(J_c)` and the normalized
minimal `c`-connection bound `‖q t‖ ≤ 2 * R` across all admissible `ZMinus`. -/
theorem exists_pendulum_minimalCConnection {N : ℕ} [NeZero N] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : ContDiff ℝ 1 V)
    (hpend : IsPendulumPotential V) {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V)) :
    ∃ R > 0, ∀ {δc : ℝ}, δc ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      (∀ x, 1 / 2 - δc < Metric.infDist x (integerLattice N) →
        c + (pendulumThreshold V - c) / 2 ≤ V x) →
      ∀ ZMinus : Set (EuclideanSpace ℝ (Fin N)),
        (0 : EuclideanSpace ℝ (Fin N)) ∈ ZMinus →
        ZMinus ⊆ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) →
        ZMinus ≠ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) →
        (∀ ξ ∈ ZMinus, ∀ η ∈ ZMinus, ξ + η ∈ ZMinus) →
        let ZPlus := (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) \ ZMinus
        let VcMinus := ⋃ ξ ∈ ZMinus, pendulumCell V c δc ξ
        let VcPlus := ⋃ ξ ∈ ZPlus, pendulumCell V c δc ξ
        HasBoundedMinimization (actionFun ϕ V c) (admissibleSet ϕ V c VcMinus VcPlus) R ∧
          ∃ ξPlus ∈ ZPlus, ∃ α ω : EReal, ∃ q : ℝ → EuclideanSpace ℝ (Fin N),
            IsMinimalCConnection ϕ V c VcMinus VcPlus α ω q ∧
              Tendsto (fun t ↦ Metric.infDist (q t) (pendulumCell V c δc 0)) (rightAt α) (𝓝 0) ∧
              Tendsto (fun t ↦ Metric.infDist (q t) (pendulumCell V c δc ξPlus))
                (leftAt ω) (𝓝 0) ∧
              ∀ t ∈ closedInterval α ω, ‖q t‖ ≤ 2 * R := by
  obtain ⟨R₁, hR₁, hbm⟩ := hasBoundedMinimization_pendulum_of_admissible hϕ hV.continuous hpend hc
  let R : ℝ := R₁ + 1 / 2
  refine ⟨R, by dsimp [R]; linarith, fun {δc} hδ hgap ZMinus h0 hZM_sub hZM_ne hadd ↦ ?_⟩
  intro ZPlus VcMinus VcPlus
  have hJ₁ := hbm hδ hgap ZMinus h0 hZM_sub hZM_ne hadd
  obtain ⟨ξp, ⟨hξp_lat, hξp_nmem⟩, _⟩ := exists_unit_lattice_mem_sdiff h0 hZM_sub hZM_ne hadd
  have hZP_ne : ZPlus.Nonempty := ⟨ξp, hξp_lat, hξp_nmem⟩
  have hZP_sub : ZPlus ⊆ integerLattice N := Set.sdiff_subset
  obtain ⟨hsep, _, _, _⟩ := isSublevelSeparated_pendulumPartition hV.continuous hpend hc hδ hgap
    disjoint_sdiff_self_right (Set.union_sdiff_cancel hZM_sub) ⟨0, h0⟩ hZP_ne
  obtain ⟨α, ω, q₀, hmin₀, hq₀_bdd⟩ := exists_minimalCConnection_bounded hϕ hV hsep hJ₁
  have hc₀ := hmin₀.1
  obtain ⟨ζm, hζm_mem, hζm_tend⟩ := exists_single_cell_tendsto_of_tendsto_biUnion hc.1 hδ hpend
    ⟨0, h0⟩ hZM_sub hc₀.lt hc₀.contDiffOn_two.continuousOn (Or.inl rfl) hc₀.tendsto_infDist_rightAt
  obtain ⟨ζp, hζp_mem, hζp_tend⟩ := exists_single_cell_tendsto_of_tendsto_biUnion hc.1 hδ hpend
    hZP_ne hZP_sub hc₀.lt hc₀.contDiffOn_two.continuousOn (Or.inr rfl) hc₀.tendsto_infDist_leftAt
  let ξPlus : EuclideanSpace ℝ (Fin N) := ζp - ζm
  have hξPlus_mem : ξPlus ∈ ZPlus :=
    ⟨(integerLattice N).sub_mem (hZP_sub hζp_mem) (hZM_sub hζm_mem), fun hm ↦
      hζp_mem.2 (by simpa [ξPlus] using hadd ζm hζm_mem ξPlus hm)⟩
  let q : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ q₀ t - ζm
  have hq_deriv : ∀ s, deriv q s = deriv q₀ s := fun _ ↦ deriv_sub_const ζm
  have hq_tend_0 : Tendsto (fun t ↦ Metric.infDist (q t) (pendulumCell V c δc 0))
      (rightAt α) (𝓝 0) := hζm_tend.congr fun t ↦ by
    simpa [q, sub_self] using (infDist_sub_pendulumCell_eq hpend hc.1 hδ.2.le
      (hZM_sub hζm_mem) (hZM_sub hζm_mem) (q₀ t)).symm
  have hq_tend_p : Tendsto (fun t ↦ Metric.infDist (q t) (pendulumCell V c δc ξPlus))
      (leftAt ω) (𝓝 0) := hζp_tend.congr fun t ↦
    (infDist_sub_pendulumCell_eq hpend hc.1 hδ.2.le (hZP_sub hζp_mem) (hZM_sub hζm_mem) (q₀ t)).symm
  have hq_min : IsMinimalCConnection ϕ V c VcMinus VcPlus α ω q := by
    refine ⟨⟨hc₀.lt, let ⟨M, hM⟩ := hc₀.bounded; ⟨M + ‖ζm‖, fun t ht ↦
        (norm_sub_le _ _).trans (add_le_add (hM t ht) le_rfl)⟩,
      hc₀.contDiffOn_one.sub contDiffOn_const, hc₀.contDiffOn_two.sub contDiffOn_const,
      fun t ht ↦ ?_, fun t ht ↦ ?_,
      squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ Metric.infDist_le_infDist_of_subset
        (Set.subset_biUnion_of_mem h0) ⟨0, mem_pendulumCell_self hpend hc.1 hδ.2.le
          (integerLattice N).zero_mem⟩) hq_tend_0,
      squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ Metric.infDist_le_infDist_of_subset
        (Set.subset_biUnion_of_mem hξPlus_mem) ⟨ξPlus, mem_pendulumCell_self hpend hc.1 hδ.2.le
          (hZP_sub hξPlus_mem)⟩) hq_tend_p⟩, ?_⟩
    · simp_rw [hq_deriv]; rw [gradient_sub_mem_integerLattice hV hpend (hZM_sub hζm_mem)]
      exact hc₀.hasDerivAt_momentumField t ht
    · refine ⟨by dsimp [q]; rw [hpend.sub_mem _ (hZM_sub hζm_mem)]; exact hc₀.lt_potential t ht, ?_⟩
      simpa [energy_apply, q, hq_deriv t, hpend.sub_mem (q₀ t) (hZM_sub hζm_mem)] using
        hc₀.energy_eq_neg t ht
    · rw [← hmin₀.2, actionOn_def, actionOn_def]
      exact lintegral_congr_ae (Eventually.of_forall fun t ↦ by
        dsimp only [q]; rw [hq_deriv t, hpend.sub_mem (q₀ t) (hZM_sub hζm_mem)])
  have hζm_norm : ‖ζm‖ ≤ R₁ + 1 / 2 := norm_center_le_of_tendsto_pendulumCell hpend hc.1 hδ hc₀.lt
    (Or.inl rfl) (fun t ht ↦ hq₀_bdd t (openInterval_subset_closedInterval α ω ht))
    (hZM_sub hζm_mem) hζm_tend
  exact ⟨hJ₁.mono (by dsimp [R]; linarith), ξPlus, hξPlus_mem, α, ω, q, hq_min, hq_tend_0,
    hq_tend_p, fun t ht ↦ (norm_sub_le (q₀ t) ζm).trans (by dsimp [R]; linarith [hq₀_bdd t ht])⟩

/-- Canonical `δ_c`-independent localized sublevel cell
`V_{c, ξ} = sublevel V c ∩ closedBall ξ (1 / 2)` for `ξ ∈ ℤ^N`. -/
def pendulumUnitCell {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  sublevel V c ∩ Metric.closedBall ξ (1 / 2)

theorem pendulumUnitCell_def {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    pendulumUnitCell V c ξ = sublevel V c ∩ Metric.closedBall ξ (1 / 2) := rfl

@[simp, grind =]
theorem mem_pendulumUnitCell_iff {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ} {c : ℝ}
    {ξ x : EuclideanSpace ℝ (Fin N)} :
    x ∈ pendulumUnitCell V c ξ ↔ x ∈ sublevel V c ∧ dist x ξ ≤ 1 / 2 := by
  simp only [pendulumUnitCell_def, Set.mem_inter_iff, Metric.mem_closedBall, iff_self]

/-- For `c < pendulumThreshold V` and any gap parameter `δc > 0` satisfying `\eqref{eq:deltac}`,
`pendulumCell V c δc ξ` coincides canonically with `pendulumUnitCell V c ξ` for every `ξ ∈ ℤ^N`. -/
theorem pendulumCell_eq_pendulumUnitCell {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    {c δc : ℝ} (hc : c < pendulumThreshold V) (hδ : 0 < δc)
    (hgap : ∀ x, 1 / 2 - δc < Metric.infDist x (integerLattice N) →
      c + (pendulumThreshold V - c) / 2 ≤ V x)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ integerLattice N) :
    pendulumCell V c δc ξ = pendulumUnitCell V c ξ := by
  ext x; simp only [mem_pendulumCell_iff, mem_pendulumUnitCell_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (by linarith)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
  by_contra hgt; push Not at hgt
  obtain ⟨η, hη, hd⟩ := (isClosed_integerLattice N).exists_infDist_eq_dist
    ⟨0, (integerLattice N).zero_mem⟩ x
  have hinf : 1 / 2 - δc < Metric.infDist x (integerLattice N) := by
    rw [hd]
    by_cases heq : η = ξ
    · exact heq ▸ hgt
    · have h1_le := one_le_dist_of_mem_integerLattice_ne hξ hη (Ne.symm heq)
      have htri := dist_triangle_left ξ η x
      linarith
  linarith [hgap x hinf, show V x ≤ c from h1]

/-- Sublevel separation `(V_c)` on canonical `pendulumUnitCell` sets without auxiliary `δc`
binders. -/
theorem isSublevelSeparated_pendulumUnitCell {N : ℕ}
    {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : Continuous V) (hpend : IsPendulumPotential V)
    {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V))
    {ZMinus ZPlus : Set (EuclideanSpace ℝ (Fin N))} (hdisj : Disjoint ZMinus ZPlus)
    (hunion : ZMinus ∪ ZPlus = (integerLattice N : Set (EuclideanSpace ℝ (Fin N))))
    (hZM : ZMinus.Nonempty) (hZP : ZPlus.Nonempty) :
    let VcMinus := ⋃ ξ ∈ ZMinus, pendulumUnitCell V c ξ
    let VcPlus := ⋃ ξ ∈ ZPlus, pendulumUnitCell V c ξ
    IsSublevelSeparated V c VcMinus VcPlus ∧ ZMinus ⊆ VcMinus ∧ ZPlus ⊆ VcPlus ∧
      ∃ δc ∈ Set.Ioo (0 : ℝ) (1 / 2),
        (∀ ξ ∈ integerLattice N, pendulumCell V c δc ξ = pendulumUnitCell V c ξ) ∧
        2 * δc ≤ setDist VcMinus VcPlus := by
  intro VcMinus VcPlus
  obtain ⟨δc, hδ, hgap⟩ := exists_pendulum_delta hV hpend hc
  have hcell : ∀ ξ ∈ integerLattice N, pendulumCell V c δc ξ = pendulumUnitCell V c ξ :=
    fun _ hξ ↦ pendulumCell_eq_pendulumUnitCell hc.2 hδ.1 hgap hξ
  have hZM_sub : ZMinus ⊆ (integerLattice N : Set _) := hunion ▸ Set.subset_union_left
  have hZP_sub : ZPlus ⊆ (integerLattice N : Set _) := hunion ▸ Set.subset_union_right
  have hM_eq : (⋃ ξ ∈ ZMinus, pendulumCell V c δc ξ) = VcMinus :=
    iUnion₂_congr fun ξ hξ ↦ hcell ξ (hZM_sub hξ)
  have hP_eq : (⋃ ξ ∈ ZPlus, pendulumCell V c δc ξ) = VcPlus :=
    iUnion₂_congr fun ξ hξ ↦ hcell ξ (hZP_sub hξ)
  obtain ⟨hsep, hsubM, hsubP, hdist⟩ :=
    isSublevelSeparated_pendulumPartition hV hpend hc hδ hgap hdisj hunion hZM hZP
  rw [hM_eq, hP_eq] at hsep hdist; rw [hM_eq] at hsubM; rw [hP_eq] at hsubP
  exact ⟨hsep, hsubM, hsubP, δc, hδ, hcell, hdist⟩

/-- Uniform bounded minimization `(J_c)` on canonical `pendulumUnitCell` sets across all admissible
partitions. -/
theorem hasBoundedMinimization_pendulumUnitCell {N : ℕ} [NeZero N]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : Continuous V) (hpend : IsPendulumPotential V)
    {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V)) :
    ∃ R > 0, ∀ ZMinus : Set (EuclideanSpace ℝ (Fin N)),
      (0 : EuclideanSpace ℝ (Fin N)) ∈ ZMinus →
      ZMinus ⊆ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) →
      ZMinus ≠ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) →
      (∀ ξ ∈ ZMinus, ∀ η ∈ ZMinus, ξ + η ∈ ZMinus) →
      let ZPlus := (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) \ ZMinus
      HasBoundedMinimization (actionFun ϕ V c)
        (admissibleSet ϕ V c (⋃ ξ ∈ ZMinus, pendulumUnitCell V c ξ)
          (⋃ ξ ∈ ZPlus, pendulumUnitCell V c ξ)) R := by
  obtain ⟨δc, hδ, hgap⟩ := exists_pendulum_delta hV hpend hc
  obtain ⟨R, hR, hbm⟩ := hasBoundedMinimization_pendulum_of_admissible hϕ hV hpend hc
  refine ⟨R, hR, fun ZMinus h0 hZM_sub hZM_ne hadd ↦ ?_⟩
  have hcell : ∀ ξ ∈ integerLattice N, pendulumCell V c δc ξ = pendulumUnitCell V c ξ :=
    fun _ hξ ↦ pendulumCell_eq_pendulumUnitCell hc.2 hδ.1 hgap hξ
  have hM_eq : (⋃ ξ ∈ ZMinus, pendulumCell V c δc ξ) = ⋃ ξ ∈ ZMinus, pendulumUnitCell V c ξ :=
    iUnion₂_congr fun ξ hξ ↦ hcell ξ (hZM_sub hξ)
  have hP_eq : (⋃ ξ ∈ (integerLattice N : Set _) \ ZMinus, pendulumCell V c δc ξ) =
      ⋃ ξ ∈ (integerLattice N : Set _) \ ZMinus, pendulumUnitCell V c ξ :=
    iUnion₂_congr fun ξ hξ ↦ hcell ξ hξ.1
  simpa only [← hM_eq, ← hP_eq] using hbm hδ hgap ZMinus h0 hZM_sub hZM_ne hadd

/-- Normalized minimal `c`-connections on canonical `pendulumUnitCell` sets without auxiliary `δc`
binders. -/
theorem exists_pendulum_minimalCConnection_unitCell {N : ℕ} [NeZero N] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : EuclideanSpace ℝ (Fin N) → ℝ} (hV : ContDiff ℝ 1 V)
    (hpend : IsPendulumPotential V) {c : ℝ} (hc : c ∈ Set.Ico 0 (pendulumThreshold V)) :
    ∃ R > 0, ∀ ZMinus : Set (EuclideanSpace ℝ (Fin N)),
      (0 : EuclideanSpace ℝ (Fin N)) ∈ ZMinus →
      ZMinus ⊆ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) →
      ZMinus ≠ (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) →
      (∀ ξ ∈ ZMinus, ∀ η ∈ ZMinus, ξ + η ∈ ZMinus) →
      let ZPlus := (integerLattice N : Set (EuclideanSpace ℝ (Fin N))) \ ZMinus
      let VcMinus := ⋃ ξ ∈ ZMinus, pendulumUnitCell V c ξ
      let VcPlus := ⋃ ξ ∈ ZPlus, pendulumUnitCell V c ξ
      HasBoundedMinimization (actionFun ϕ V c) (admissibleSet ϕ V c VcMinus VcPlus) R ∧
        ∃ ξPlus ∈ ZPlus, ∃ α ω : EReal, ∃ q : ℝ → EuclideanSpace ℝ (Fin N),
          IsMinimalCConnection ϕ V c VcMinus VcPlus α ω q ∧
            Tendsto (fun t ↦ Metric.infDist (q t) (pendulumUnitCell V c 0)) (rightAt α) (𝓝 0) ∧
            Tendsto (fun t ↦ Metric.infDist (q t) (pendulumUnitCell V c ξPlus)) (leftAt ω) (𝓝 0) ∧
            ∀ t ∈ closedInterval α ω, ‖q t‖ ≤ 2 * R := by
  obtain ⟨δc, hδ, hgap⟩ := exists_pendulum_delta hV.continuous hpend hc
  obtain ⟨R, hR, hconn⟩ := exists_pendulum_minimalCConnection hϕ hV hpend hc
  have hcell : ∀ ξ ∈ integerLattice N, pendulumCell V c δc ξ = pendulumUnitCell V c ξ :=
    fun _ hξ ↦ pendulumCell_eq_pendulumUnitCell hc.2 hδ.1 hgap hξ
  refine ⟨R, hR, fun ZMinus h0 hZM_sub hZM_ne hadd ↦ ?_⟩
  have hM_eq : (⋃ ξ ∈ ZMinus, pendulumCell V c δc ξ) = ⋃ ξ ∈ ZMinus, pendulumUnitCell V c ξ :=
    iUnion₂_congr fun ξ hξ ↦ hcell ξ (hZM_sub hξ)
  have hP_eq : (⋃ ξ ∈ (integerLattice N : Set _) \ ZMinus, pendulumCell V c δc ξ) =
      ⋃ ξ ∈ (integerLattice N : Set _) \ ZMinus, pendulumUnitCell V c ξ :=
    iUnion₂_congr fun ξ hξ ↦ hcell ξ hξ.1
  obtain ⟨hJ, ξPlus, hξP, α, ω, q, hmin, ht0, htp, hbdd⟩ :=
    hconn hδ hgap ZMinus h0 hZM_sub hZM_ne hadd
  rw [hM_eq, hP_eq] at hJ hmin
  rw [hcell 0 (integerLattice N).zero_mem] at ht0
  rw [hcell ξPlus hξP.1] at htp
  exact ⟨hJ, ξPlus, hξP, α, ω, q, hmin, ht0, htp, hbdd⟩

end Multiplicity

end Papers.arxiv_2606_22031
