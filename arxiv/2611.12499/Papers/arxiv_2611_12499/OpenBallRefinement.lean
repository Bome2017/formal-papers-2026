module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fern\'andez-Duque, "Dynamic
   Topological Completeness for $\mathbb R^2$", arXiv:2611.12499,
   https://arxiv.org/abs/2611.12499v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12499.EpsGrid

/-!
# Open Ball Refinements, Openness of $\dot\omega$, and Completeness of $\mathbf{S4}$

Formalization of the remainder of Section 3 of David Fern\'andez-Duque, *Dynamic Topological
Completeness for $\mathbb R^2$* (`arXiv:2611.12499`, `DTLR2.tex` lines 255–385):

- **$\varepsilon$-density and dense sequences**: `IsEpsDense` (literal `d(x, B) < ε`),
  `IsStrongEpsDense` (`B ⊆ B_ε(x)`, matching `DTLR2.tex:360`), `IsDenseSeq`, `IsStrongDenseSeq`,
  and `treeUnion` (the union open ball tree of a dense sequence).
- **$\varepsilon$-refinements**: `IsEpsRefinement` (`(ref1)`–`(ref6)`), the reusable geometric
  packing lemma `exists_disjoint_closedBalls_in_open`, `exists_epsRefinement_avoiding`,
  `exists_epsRefinement`, and `refinement_seq_isStrongDenseSeq`.
- **Openness of $\dot\omega$ and completeness of $\mathbf{S4}$**: `dotOmega_eq_at_ball`,
  `dotOmega_isOpenMap` (`Lemma \ref{old}`), and `s4_complete_for_plane`.
- **Literal-(dns2) counterexample**: `erratum_epsDense_not_open`, showing that the literal
  `d(x, B) < ε` formulation of `(dns2)` without `B ⊆ B_ε(x)` does not imply openness of
  $\dot\omega$.
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

section DensityAndRefinement

/-! ### $\varepsilon$-density, dense sequences, and union trees -/

/-- Literal `ε`-density of `Θ₁` in `Θ₀` (`DTLR2.tex` lines 255–264):
`(dns1)` `Θ₁` is finite;
`(dns2)` for `x ∈ root(Θ₀)` and `R (ω (θ¹(x))) w`, there is `B ∈ Θ₁` with
`ω B = w` and `d(x, B) < ε`;
`(dns3)` every `B ∈ Θ₁ \ Θ₀` has `diam B < ε`. -/
def IsEpsDense {W : Type*} (R : W → W → Prop) (Θ₀ Θ₁ : OpenBallTree)
    (ω : OpenBall → W) (ε : ℝ) : Prop :=
  Θ₁.balls.Finite ∧
  (∀ (hfin : Θ₁.balls.Finite) (x : Plane), x ∈ Θ₀.root.toSet →
    ∀ (hx₁ : x ∈ Θ₁.root.toSet) (w : W),
      R (ω (Θ₁.minBallOfFinite hfin x hx₁)) w →
        ∃ B ∈ Θ₁.balls, ω B = w ∧ Metric.infDist x B.toSet < ε) ∧
  (∀ B ∈ Θ₁.balls \ Θ₀.balls, B.diam < ε)

/-- Strengthened `ε`-density replacing `d(x, B) < ε` with `B ⊆ B_ε(x)`, matching the
usage at `DTLR2.tex:360`. -/
def IsStrongEpsDense {W : Type*} (R : W → W → Prop) (Θ₀ Θ₁ : OpenBallTree)
    (ω : OpenBall → W) (ε : ℝ) : Prop :=
  Θ₁.balls.Finite ∧
  (∀ (hfin : Θ₁.balls.Finite) (x : Plane), x ∈ Θ₀.root.toSet →
    ∀ (hx₁ : x ∈ Θ₁.root.toSet) (w : W),
      R (ω (Θ₁.minBallOfFinite hfin x hx₁)) w →
        ∃ B ∈ Θ₁.balls, ω B = w ∧ B.toSet ⊆ Metric.ball x ε) ∧
  (∀ B ∈ Θ₁.balls \ Θ₀.balls, B.diam < ε)

lemma IsStrongEpsDense.isEpsDense {W : Type*} {R : W → W → Prop} {Θ₀ Θ₁ : OpenBallTree}
    {ω : OpenBall → W} {ε : ℝ} (h : IsStrongEpsDense R Θ₀ Θ₁ ω ε) :
    IsEpsDense R Θ₀ Θ₁ ω ε := by
  refine ⟨h.1, fun hfin x hx₀ hx₁ w hRw ↦ ?_, h.2.2⟩
  obtain ⟨B, hB, hωB, hsub⟩ := h.2.1 hfin x hx₀ hx₁ w hRw
  refine ⟨B, hB, hωB, lt_of_le_of_lt
    (Metric.infDist_le_dist_of_mem B.center_mem_toSet) ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.mp (hsub B.center_mem_toSet)

lemma IsStrongEpsDense.mono_eps {W : Type*} {R : W → W → Prop} {Θ₀ Θ₁ : OpenBallTree}
    {ω : OpenBall → W} {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂)
    (h : IsStrongEpsDense R Θ₀ Θ₁ ω ε₁) :
    IsStrongEpsDense R Θ₀ Θ₁ ω ε₂ := by
  refine ⟨h.1, fun hfin x hx₀ hx₁ w hRw ↦ ?_, fun B hB ↦ (h.2.2 B hB).trans_le hle⟩
  obtain ⟨B, hB, hωB, hsub⟩ := h.2.1 hfin x hx₀ hx₁ w hRw
  exact ⟨B, hB, hωB, hsub.trans (Metric.ball_subset_ball hle)⟩

/-- The union open ball tree `⋃_{m} Θ m` of an increasing sequence of finite open ball trees
satisfying `(dns3)` at rates `(1 / 2) ^ m`. -/
def treeUnion (Θ : ℕ → OpenBallTree)
    (hmono : ∀ m, (Θ m).balls ⊆ (Θ (m + 1)).balls)
    (hroot : ∀ m, (Θ m).root = (Θ 0).root)
    (hfin0 : (Θ 0).balls.Finite)
    (hfinS : ∀ m, (Θ (m + 1)).balls.Finite)
    (hdiam : ∀ m, ∀ B ∈ (Θ (m + 1)).balls \ (Θ m).balls, B.diam < (1 / 2 : ℝ) ^ m) :
    OpenBallTree where
  balls := ⋃ m, (Θ m).balls
  root := (Θ 0).root
  root_mem := Set.mem_iUnion.mpr ⟨0, (Θ 0).root_mem⟩
  subset_root B hB := by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hB
    rw [← hroot m]
    exact (Θ m).subset_root B hm
  disjoint_frontier B₁ h₁ B₂ h₂ hinter := by
    obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp h₁
    obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp h₂
    have hle : ∀ a b : ℕ, a ≤ b → (Θ a).balls ⊆ (Θ b).balls := by
      intro a b hab
      induction hab with
      | refl => exact Set.Subset.rfl
      | step _ ih => exact ih.trans (hmono _)
    exact (Θ (max m₁ m₂)).disjoint_frontier B₁
      (hle _ _ (le_max_left _ _) hm₁) B₂ (hle _ _ (le_max_right _ _) hm₂) hinter
  finite_diam_ge ε hε := by
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow_le : ∀ k m : ℕ, k ≤ m → (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ k :=
      fun k m hkm ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm
    have hsub : {B ∈ ⋃ m, (Θ m).balls | ε ≤ B.diam} ⊆ (Θ M).balls := by
      rintro B ⟨hB, hdiamB⟩
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hB
      induction m using Nat.strongRecOn with
      | ind m ih =>
        by_cases hmM : m ≤ M
        · have hle : ∀ a b : ℕ, a ≤ b → (Θ a).balls ⊆ (Θ b).balls := by
            intro a b hab
            induction hab with
            | refl => exact Set.Subset.rfl
            | step _ ih' => exact ih'.trans (hmono _)
          exact hle m M hmM hm
        · have hgt : M < m := Nat.lt_of_not_le hmM
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          by_cases hk : B ∈ (Θ k).balls
          · exact ih k (Nat.lt_succ_self k) hk
          · exfalso
            have h1 := hdiam k B ⟨hm, hk⟩
            have h2 := hpow_le M k (Nat.le_of_lt_succ hgt)
            linarith
    have hfinM : (Θ M).balls.Finite := match M with
      | 0 => hfin0
      | m + 1 => hfinS m
    exact hfinM.subset hsub

lemma mem_treeUnion_iff {Θ : ℕ → OpenBallTree}
    {hmono : ∀ m, (Θ m).balls ⊆ (Θ (m + 1)).balls}
    {hroot : ∀ m, (Θ m).root = (Θ 0).root}
    {hfin0 : (Θ 0).balls.Finite}
    {hfinS : ∀ m, (Θ (m + 1)).balls.Finite}
    {hdiam : ∀ m, ∀ B ∈ (Θ (m + 1)).balls \ (Θ m).balls, B.diam < (1 / 2 : ℝ) ^ m}
    {B : OpenBall} :
    B ∈ (treeUnion Θ hmono hroot hfin0 hfinS hdiam).balls ↔ ∃ m, B ∈ (Θ m).balls :=
  Set.mem_iUnion

/-- A sequence `(Θ, ω)` is dense (`DTLR2.tex` lines 265–272) if `Θ` increases, `Θ m` is
finite, `(Θ (m + 1))` is `(1 / 2) ^ m`-dense in `Θ m`, and `ω` is continuous on the union. -/
structure IsDenseSeq {W : Type*} (R : W → W → Prop) (Θ : ℕ → OpenBallTree)
    (ω : OpenBall → W) : Prop where
  mono : ∀ m, (Θ m).balls ⊆ (Θ (m + 1)).balls
  root_eq : ∀ m, (Θ m).root = (Θ 0).root
  finite_zero : (Θ 0).balls.Finite
  dense_step : ∀ m, IsEpsDense R (Θ m) (Θ (m + 1)) ω ((1 / 2 : ℝ) ^ m)
  cont_union : IsBallTreeCont R (treeUnion Θ mono root_eq finite_zero
    (fun m ↦ (dense_step m).1) (fun m ↦ (dense_step m).2.2)) ω

/-- Strengthened dense sequence using `IsStrongEpsDense` at every stage. -/
structure IsStrongDenseSeq {W : Type*} (R : W → W → Prop) (Θ : ℕ → OpenBallTree)
    (ω : OpenBall → W) : Prop where
  mono : ∀ m, (Θ m).balls ⊆ (Θ (m + 1)).balls
  root_eq : ∀ m, (Θ m).root = (Θ 0).root
  finite_zero : (Θ 0).balls.Finite
  dense_step : ∀ m, IsStrongEpsDense R (Θ m) (Θ (m + 1)) ω ((1 / 2 : ℝ) ^ m)
  cont_union : IsBallTreeCont R (treeUnion Θ mono root_eq finite_zero
    (fun m ↦ (dense_step m).1) (fun m ↦ (dense_step m).2.2)) ω

lemma IsStrongDenseSeq.isDenseSeq {W : Type*} {R : W → W → Prop} {Θ : ℕ → OpenBallTree}
    {ω : OpenBall → W} (h : IsStrongDenseSeq R Θ ω) : IsDenseSeq R Θ ω where
  mono := h.mono
  root_eq := h.root_eq
  finite_zero := h.finite_zero
  dense_step m := (h.dense_step m).isEpsDense
  cont_union := h.cont_union

/-- The union `OpenBallTree` associated to an `IsStrongDenseSeq`. -/
def IsStrongDenseSeq.union {W : Type*} {R : W → W → Prop} {Θ : ℕ → OpenBallTree}
    {ω : OpenBall → W} (h : IsStrongDenseSeq R Θ ω) : OpenBallTree :=
  treeUnion Θ h.mono h.root_eq h.finite_zero
    (fun m ↦ (h.dense_step m).1) (fun m ↦ (h.dense_step m).2.2)

/-- An `ε`-refinement `(Θ', ω')` of `(Θ, ω)`
(`DTLR2.tex` lines 292–307, `(ref1)`–`(ref6)`). -/
def IsEpsRefinement {W : Type*} (R : W → W → Prop) (lim : (ℕ → W) → W)
    (Θ Θ' : OpenBallTree) (ω ω' : OpenBall → W) (ε : ℝ) : Prop :=
  Θ'.balls.Finite ∧
  Θ.balls ⊆ Θ'.balls ∧
  Θ'.root = Θ.root ∧
  (∀ B ∈ Θ'.balls \ Θ.balls, ∃ C ∈ epsGrid ε Θ.treeInterior, closure B.toSet ⊆ C) ∧
  (∀ B₀ ∈ Θ'.balls \ Θ.balls, ∀ B₁ ∈ Θ'.balls \ Θ.balls, B₀ ≠ B₁ →
    Disjoint (closure B₀.toSet) (closure B₁.toSet)) ∧
  IsBallTreeCont R Θ' ω' ∧
  (∀ B ∈ Θ.balls, ω' B = ω B) ∧
  (∀ C, ∀ hC : C ∈ epsGrid ε Θ.treeInterior, ∀ x : Plane, ∀ hx : x ∈ C, ∀ w : W,
    R (dotOmega lim Θ ω
        ⟨x, Θ.treeInterior_subset_root (mem_epsGrid_subset_left hC hx)⟩) w →
      ∃ B ∈ Θ'.balls, B.toSet ⊆ C ∧ ω' B = w)

end DensityAndRefinement

section RefinementConstruction

/-! ### Packing balls into open sets and constructing $\varepsilon$-refinements -/

/-- Inside any nonempty open set `C ⊆ Plane`, we can pick `M` open balls `B_j` whose doubled
closed balls `closedBall (B_j.center) (2 * B_j.radius)` are pairwise disjoint and contained
in `C`. -/
lemma exists_disjoint_closedBalls_in_open (C : Set Plane) (hCopen : IsOpen C)
    (hCne : C.Nonempty) (M : ℕ) :
    ∃ B : Fin M → OpenBall,
      (∀ j, Metric.closedBall (B j).center (2 * (B j).radius) ⊆ C) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        Disjoint (Metric.closedBall (B j₁).center (2 * (B j₁).radius))
          (Metric.closedBall (B j₂).center (2 * (B j₂).radius))) := by
  obtain ⟨p, hpC⟩ := hCne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hCopen p hpC
  let step : ℝ := r / ((M : ℝ) + 1)
  let rad : ℝ := r / (5 * ((M : ℝ) + 1))
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hrad_pos : 0 < rad := by dsimp [rad]; positivity
  let B : Fin M → OpenBall := fun j ↦
    { center := p + ((j : ℝ) * step) • mkPlane 1 0
      radius := rad
      radius_pos := hrad_pos }
  refine ⟨B, fun j x hx ↦ hr_sub ?_, fun j₁ j₂ hne ↦ ?_⟩
  · have h1 : dist x (B j).center ≤ 2 * rad := Metric.mem_closedBall.mp hx
    have h2 : dist (B j).center p = (j : ℝ) * step := by
      rw [dist_eq_norm]; simp only [B, add_sub_cancel_left, norm_smul, norm_mkPlane_one_zero,
        mul_one, Real.norm_eq_abs]
      exact abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hr_pos.le hM1.le))
    have h3 : (j : ℝ) * step + 2 * rad < r := by
      have hj : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
      have hcalc :
          (j : ℝ) * step + 2 * rad = ((5 * (j : ℝ) + 2) / (5 * ((M : ℝ) + 1))) * r := by
        dsimp [step, rad]; field_simp
      rw [hcalc]
      have hnum : 5 * (j : ℝ) + 2 < 5 * ((M : ℝ) + 1) := by linarith
      have hfrac : (5 * (j : ℝ) + 2) / (5 * ((M : ℝ) + 1)) < 1 :=
        (div_lt_one (by positivity)).mpr hnum
      nlinarith
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle x (B j).center p) (by linarith))
  · rw [Set.disjoint_left]; intro x hx1 hx2
    rw [Metric.mem_closedBall] at hx1 hx2
    have hdist_centers : dist (B j₁).center (B j₂).center =
        |(j₁ : ℝ) - (j₂ : ℝ)| * step := by
      rw [dist_eq_norm]
      have hsub :
          (B j₁).center - (B j₂).center =
            (((j₁ : ℝ) - (j₂ : ℝ)) * step) • mkPlane 1 0 := by
        simp only [B]; module
      rw [hsub, norm_smul, norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (div_pos hr_pos hM1)]
    have hj_ne : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h ↦ hne (Fin.ext h)
    have habs : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hstep_gt : 4 * rad < step := by
      have : 4 * rad = (4 / 5) * step := by dsimp [rad, step]; field_simp
      rw [this]; linarith [div_pos hr_pos hM1]
    have htri := dist_triangle (B j₁).center x (B j₂).center
    rw [dist_comm (B j₁).center x] at htri
    have hle : dist (B j₁).center (B j₂).center ≤ 4 * rad := by
      have h1 : (B j₁).radius = rad := rfl
      have h2 : (B j₂).radius = rad := rfl
      linarith
    nlinarith [div_pos hr_pos hM1]

lemma shrink_disjoint_closedBalls {B : OpenBall} {δ : ℝ} (hδ0 : 0 < δ)
    (hδB : δ ≤ B.radius) :
    let B' : OpenBall := ⟨B.center, δ, hδ0⟩
    Metric.closedBall B'.center (2 * B'.radius) ⊆
      Metric.closedBall B.center (2 * B.radius) :=
  Metric.closedBall_subset_closedBall (by linarith)

/-- Reusable refinement construction avoiding a closed set `E` (for `E = ∅` in Section 3 and
`E = im(Φ^N)` in Section 6). Guarantees `closedBall c (2 * r) ⊆ C` and pairwise disjointness
of doubled closed balls `2B` across all newly added balls. -/
theorem exists_epsRefinement_avoiding {W : Type*} {R : W → W → Prop} [IsPreorder W R]
    (hlf : DTLFormula.IsLocallyFinite R) (lim : (ℕ → W) → W)
    (Θ : OpenBallTree) (hΘ : Θ.balls.Finite)
    (ω : OpenBall → W) (hω : IsBallTreeCont R Θ ω) {ε : ℝ} (_hε : 0 < ε)
    {E : Set Plane} (hE_closed : IsClosed E)
    (hGridFin : (epsGrid ε (Θ.treeInterior \ E)).Finite) :
    ∃ (Θ' : OpenBallTree) (ω' : OpenBall → W),
      Θ'.balls.Finite ∧
      Θ.balls ⊆ Θ'.balls ∧
      Θ'.root = Θ.root ∧
      (∀ B ∈ Θ'.balls \ Θ.balls,
        ∃ C ∈ epsGrid ε (Θ.treeInterior \ E),
          Metric.closedBall B.center (2 * B.radius) ⊆ C) ∧
      (∀ B₀ ∈ Θ'.balls \ Θ.balls, ∀ B₁ ∈ Θ'.balls \ Θ.balls, B₀ ≠ B₁ →
        Disjoint (Metric.closedBall B₀.center (2 * B₀.radius))
          (Metric.closedBall B₁.center (2 * B₁.radius))) ∧
      IsBallTreeCont R Θ' ω' ∧
      (∀ B ∈ Θ.balls, ω' B = ω B) ∧
      (∀ C, ∀ hC : C ∈ epsGrid ε (Θ.treeInterior \ E),
        ∀ x : Plane, ∀ hx : x ∈ C, ∀ w : W,
          R (dotOmega lim Θ ω
              ⟨x, Θ.treeInterior_subset_root (mem_epsGrid_subset_left hC hx).1⟩) w →
            ∃ B ∈ Θ'.balls \ Θ.balls,
              Metric.closedBall B.center (2 * B.radius) ⊆ C ∧ ω' B = w) := by
  classical
  let U : Set Plane := Θ.treeInterior \ E
  have hUopen : IsOpen U := (isOpen_treeInterior hΘ).sdiff hE_closed
  let GridFin : Finset (Set Plane) := hGridFin.toFinset
  have hGrid_disj : ∀ C₁ C₂ : Set Plane, C₁ ∈ epsGrid ε U → C₂ ∈ epsGrid ε U →
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    rintro C₁ C₂ ⟨p₁, _, rfl⟩ ⟨p₂, _, rfl⟩ hne
    rw [Set.disjoint_left]; intro z hz1 hz2
    have e1 := connectedComponentIn_eq hz1
    have e2 := connectedComponentIn_eq hz2
    exact hne (e1.trans e2.symm)
  let compVal (C : {C : Set Plane // C ∈ GridFin}) : W :=
    let hC : C.1 ∈ epsGrid ε U := hGridFin.mem_toFinset.mp C.2
    let x := (isConnected_mem_epsGrid hC).nonempty.some
    have hx : x ∈ C.1 := (isConnected_mem_epsGrid hC).nonempty.some_mem
    dotOmega lim Θ ω ⟨x, Θ.treeInterior_subset_root (mem_epsGrid_subset_left hC hx).1⟩
  have hcompVal_eq : ∀ (C : {C : Set Plane // C ∈ GridFin}) {x : Plane} (hx : x ∈ C.1),
      dotOmega lim Θ ω ⟨x, Θ.treeInterior_subset_root
        (mem_epsGrid_subset_left (hGridFin.mem_toFinset.mp C.2) hx).1⟩ = compVal C := by
    intro C x hx
    have hC : C.1 ∈ epsGrid ε U := hGridFin.mem_toFinset.mp C.2
    have hsub : C.1 ⊆ Θ.treeInterior := (mem_epsGrid_subset_left hC).trans Set.sdiff_subset
    exact dotOmega_const_on_connected lim hΘ ω hsub (isConnected_mem_epsGrid hC).isPreconnected
      hx (isConnected_mem_epsGrid hC).nonempty.some_mem
  let succFin (C : {C : Set Plane // C ∈ GridFin}) : Finset W := (hlf (compVal C)).toFinset
  let succList (C : {C : Set Plane // C ∈ GridFin}) : ℕ → W :=
    fun j ↦ (succFin C).equivFin.symm ⟨j % (succFin C).card, Nat.mod_lt _ (Finset.card_pos.mpr
      ⟨compVal C, (hlf (compVal C)).mem_toFinset.mpr (Std.Refl.refl _)⟩)⟩
  let pack (C : {C : Set Plane // C ∈ GridFin}) :=
    let hC : C.1 ∈ epsGrid ε U := hGridFin.mem_toFinset.mp C.2
    exists_disjoint_closedBalls_in_open C.1 (isOpen_mem_epsGrid hUopen hC)
      (isConnected_mem_epsGrid hC).nonempty (succFin C).card
  let Bnew (C : {C : Set Plane // C ∈ GridFin}) (j : Fin (succFin C).card) : OpenBall :=
    (pack C).choose j
  let wnew (C : {C : Set Plane // C ∈ GridFin}) (j : Fin (succFin C).card) : W :=
    (succFin C).equivFin.symm j
  have hwnew_rel : ∀ C j, R (compVal C) (wnew C j) := fun C j ↦ by
    have hm : wnew C j ∈ succFin C := Finset.coe_mem _
    exact (hlf (compVal C)).mem_toFinset.mp hm
  have hBnew_sub : ∀ C j, Metric.closedBall (Bnew C j).center (2 * (Bnew C j).radius) ⊆ C.1 :=
    fun C j ↦ (pack C).choose_spec.1 j
  have hBnew_disj_same : ∀ C j₁ j₂, j₁ ≠ j₂ →
      Disjoint (Metric.closedBall (Bnew C j₁).center (2 * (Bnew C j₁).radius))
        (Metric.closedBall (Bnew C j₂).center (2 * (Bnew C j₂).radius)) :=
    fun C j₁ j₂ hne ↦ (pack C).choose_spec.2 j₁ j₂ hne
  have hBnew_not_old : ∀ C j, Bnew C j ∉ Θ.balls := by
    intro C j hmem
    obtain ⟨z, hzfr⟩ := (Bnew C j).nonempty_frontier
    have hz_cl : z ∈ closure (Bnew C j).toSet := frontier_subset_closure hzfr
    have hz_cb : z ∈ Metric.closedBall (Bnew C j).center (2 * (Bnew C j).radius) := by
      rw [(Bnew C j).closure_toSet] at hz_cl
      exact Metric.closedBall_subset_closedBall (by linarith [(Bnew C j).radius_pos]) hz_cl
    have hC : C.1 ∈ epsGrid ε U := hGridFin.mem_toFinset.mp C.2
    have hz_int : z ∈ Θ.treeInterior := (mem_epsGrid_subset_left hC (hBnew_sub C j hz_cb)).1
    exact hz_int.2 (Set.mem_biUnion hmem hzfr)
  have hBnew_inj :
      ∀ {C₁ C₂} {j₁ : Fin (succFin C₁).card} {j₂ : Fin (succFin C₂).card},
        Bnew C₁ j₁ = Bnew C₂ j₂ → C₁ = C₂ ∧ HEq j₁ j₂ := by
    intro C₁ C₂ j₁ j₂ hEq
    have hc_in1 : (Bnew C₁ j₁).center ∈ C₁.1 :=
      hBnew_sub C₁ j₁ (Metric.mem_closedBall_self (by linarith [(Bnew C₁ j₁).radius_pos]))
    have hc_in2 : (Bnew C₂ j₂).center ∈ C₂.1 :=
      hBnew_sub C₂ j₂ (Metric.mem_closedBall_self (by linarith [(Bnew C₂ j₂).radius_pos]))
    rw [← hEq] at hc_in2
    have hCeq : C₁ = C₂ := by
      by_contra hne
      have hdisj := hGrid_disj C₁.1 C₂.1 (hGridFin.mem_toFinset.mp C₁.2)
        (hGridFin.mem_toFinset.mp C₂.2) (fun h ↦ hne (Subtype.ext h))
      exact Set.disjoint_left.mp hdisj hc_in1 hc_in2
    subst hCeq
    refine ⟨rfl, heq_of_eq ?_⟩
    by_contra hne
    have hdisj := hBnew_disj_same C₁ j₁ j₂ hne
    have hmem1 : (Bnew C₁ j₁).center ∈
        Metric.closedBall (Bnew C₁ j₁).center (2 * (Bnew C₁ j₁).radius) :=
      Metric.mem_closedBall_self (by linarith [(Bnew C₁ j₁).radius_pos])
    have hmem2 : (Bnew C₁ j₁).center ∈
        Metric.closedBall (Bnew C₁ j₂).center (2 * (Bnew C₁ j₂).radius) := by
      rw [hEq]; exact Metric.mem_closedBall_self (by linarith [(Bnew C₁ j₂).radius_pos])
    exact Set.disjoint_left.mp hdisj hmem1 hmem2
  let newBalls : Finset OpenBall :=
    Finset.univ.image (fun p : Σ C : {C : Set Plane // C ∈ GridFin}, Fin (succFin C).card ↦
      Bnew p.1 p.2)
  have hNewBalls_mem : ∀ B, B ∈ newBalls ↔ ∃ C j, Bnew C j = B := by
    intro B; simp only [newBalls, Finset.mem_image, Finset.mem_univ, true_and, Sigma.exists]
  let Θ' : OpenBallTree :=
    { balls := Θ.balls ∪ (newBalls : Set OpenBall)
      root := Θ.root
      root_mem := Or.inl Θ.root_mem
      subset_root := by
        rintro B (hB | hB)
        · exact Θ.subset_root B hB
        · obtain ⟨C, j, rfl⟩ := (hNewBalls_mem B).mp (Finset.mem_coe.mp hB)
          have hC : C.1 ∈ epsGrid ε U := hGridFin.mem_toFinset.mp C.2
          intro z hz
          have hz_cb : z ∈ Metric.closedBall (Bnew C j).center (2 * (Bnew C j).radius) :=
            Metric.closedBall_subset_closedBall (by linarith [(Bnew C j).radius_pos])
              (Metric.ball_subset_closedBall hz)
          exact Θ.treeInterior_subset_root (mem_epsGrid_subset_left hC (hBnew_sub C j hz_cb)).1
      disjoint_frontier := by
        rintro B₁ (h1 | h1) B₂ (h2 | h2) ⟨z, hz1, hz2⟩
        · exact Θ.disjoint_frontier B₁ h1 B₂ h2 ⟨z, hz1, hz2⟩
        · obtain ⟨C, j, rfl⟩ := (hNewBalls_mem B₂).mp (Finset.mem_coe.mp h2)
          exfalso
          have hz_cb : z ∈ Metric.closedBall (Bnew C j).center (2 * (Bnew C j).radius) :=
            Metric.closedBall_subset_closedBall (by linarith [(Bnew C j).radius_pos])
              ((Bnew C j).closure_toSet ▸ frontier_subset_closure hz2)
          have hC : C.1 ∈ epsGrid ε U := hGridFin.mem_toFinset.mp C.2
          exact (mem_epsGrid_subset_left hC (hBnew_sub C j hz_cb)).1.2 (Set.mem_biUnion h1 hz1)
        · obtain ⟨C, j, rfl⟩ := (hNewBalls_mem B₁).mp (Finset.mem_coe.mp h1)
          exfalso
          have hz_cb : z ∈ Metric.closedBall (Bnew C j).center (2 * (Bnew C j).radius) :=
            Metric.closedBall_subset_closedBall (by linarith [(Bnew C j).radius_pos])
              ((Bnew C j).closure_toSet ▸ frontier_subset_closure hz1)
          have hC : C.1 ∈ epsGrid ε U := hGridFin.mem_toFinset.mp C.2
          exact (mem_epsGrid_subset_left hC (hBnew_sub C j hz_cb)).1.2 (Set.mem_biUnion h2 hz2)
        · obtain ⟨C₁, j₁, rfl⟩ := (hNewBalls_mem B₁).mp (Finset.mem_coe.mp h1)
          obtain ⟨C₂, j₂, rfl⟩ := (hNewBalls_mem B₂).mp (Finset.mem_coe.mp h2)
          have hz1_cb :
              z ∈ Metric.closedBall (Bnew C₁ j₁).center (2 * (Bnew C₁ j₁).radius) :=
            Metric.closedBall_subset_closedBall (by linarith [(Bnew C₁ j₁).radius_pos])
              ((Bnew C₁ j₁).closure_toSet ▸ frontier_subset_closure hz1)
          have hz2_cb :
              z ∈ Metric.closedBall (Bnew C₂ j₂).center (2 * (Bnew C₂ j₂).radius) :=
            Metric.closedBall_subset_closedBall (by linarith [(Bnew C₂ j₂).radius_pos])
              ((Bnew C₂ j₂).closure_toSet ▸ frontier_subset_closure hz2)
          have hC1 : C₁.1 ∈ epsGrid ε U := hGridFin.mem_toFinset.mp C₁.2
          have hC2 : C₂.1 ∈ epsGrid ε U := hGridFin.mem_toFinset.mp C₂.2
          have hCeq : C₁ = C₂ := by
            by_contra hne
            exact Set.disjoint_left.mp (hGrid_disj C₁.1 C₂.1 hC1 hC2
              (fun h ↦ hne (Subtype.ext h)))
              (hBnew_sub C₁ j₁ hz1_cb) (hBnew_sub C₂ j₂ hz2_cb)
          subst hCeq
          by_cases hjeq : j₁ = j₂
          · subst hjeq; rfl
          · exact False.elim
              (Set.disjoint_left.mp (hBnew_disj_same C₁ j₁ j₂ hjeq) hz1_cb hz2_cb)
      finite_diam_ge := fun ε' _ ↦
        (hΘ.union newBalls.finite_toSet).subset (fun _ h ↦ h.1) }
  let ω' : OpenBall → W := fun B ↦
    if hB : B ∈ Θ.balls then ω B
    else if hN : ∃ p : Σ C : {C : Set Plane // C ∈ GridFin}, Fin (succFin C).card,
        Bnew p.1 p.2 = B then wnew hN.choose.1 hN.choose.2
    else ω B
  have hω'_old : ∀ B ∈ Θ.balls, ω' B = ω B := fun B hB ↦ dite_eq_left hB
  have hω'_new : ∀ C j, ω' (Bnew C j) = wnew C j := fun C j ↦ by
    have hnot : Bnew C j ∉ Θ.balls := hBnew_not_old C j
    have hex : ∃ p : Σ C : {C : Set Plane // C ∈ GridFin}, Fin (succFin C).card,
        Bnew p.1 p.2 = Bnew C j := ⟨⟨C, j⟩, rfl⟩
    change (if hB : Bnew C j ∈ Θ.balls then ω (Bnew C j)
      else if hN : ∃ p : Σ C : {C : Set Plane // C ∈ GridFin}, Fin (succFin C).card,
          Bnew p.1 p.2 = Bnew C j then wnew hN.choose.1 hN.choose.2 else ω (Bnew C j)) =
      wnew C j
    rw [dite_eq_right hnot, dite_eq_left hex]
    have hCeq : hex.choose.1 = C := (hBnew_inj hex.choose_spec).1
    have hjeq : HEq hex.choose.2 j := (hBnew_inj hex.choose_spec).2
    rcases hch : hex.choose with ⟨C', j'⟩
    rw [hch] at hCeq hjeq
    dsimp only at hCeq hjeq
    subst hCeq
    cases eq_of_heq hjeq
    rfl
  refine ⟨Θ', ω', hΘ.union newBalls.finite_toSet, Set.subset_union_left, rfl,
    ?_, ?_, ?_, hω'_old, ?_⟩
  · rintro B ⟨(hB | hB), hnot⟩
    · exact absurd hB hnot
    · obtain ⟨C, j, rfl⟩ := (hNewBalls_mem B).mp (Finset.mem_coe.mp hB)
      exact ⟨C.1, hGridFin.mem_toFinset.mp C.2, hBnew_sub C j⟩
  · rintro B₀ ⟨(h0 | h0), hn0⟩ B₁ ⟨(h1 | h1), hn1⟩ hne
    · exact absurd h0 hn0
    · exact absurd h0 hn0
    · exact absurd h1 hn1
    · obtain ⟨C₀, j₀, rfl⟩ := (hNewBalls_mem B₀).mp (Finset.mem_coe.mp h0)
      obtain ⟨C₁, j₁, rfl⟩ := (hNewBalls_mem B₁).mp (Finset.mem_coe.mp h1)
      by_cases hC : C₀ = C₁
      · subst hC
        exact hBnew_disj_same C₀ j₀ j₁ (fun h ↦ hne (by subst h; rfl))
      · refine Set.disjoint_of_subset (hBnew_sub C₀ j₀) (hBnew_sub C₁ j₁) ?_
        exact hGrid_disj C₀.1 C₁.1 (hGridFin.mem_toFinset.mp C₀.2)
          (hGridFin.mem_toFinset.mp C₁.2) (fun h ↦ hC (Subtype.ext h))
  · rintro B₁ (h1 | h1) B₂ (h2 | h2) hsub
    · rw [hω'_old B₁ h1, hω'_old B₂ h2]; exact hω B₁ h1 B₂ h2 hsub
    · obtain ⟨C, j, rfl⟩ := (hNewBalls_mem B₂).mp (Finset.mem_coe.mp h2)
      rw [hω'_old B₁ h1, hω'_new C j]
      have hC : C.1 ∈ epsGrid ε U := hGridFin.mem_toFinset.mp C.2
      have hcb := hBnew_sub C j
        (Metric.mem_closedBall_self (by linarith [(Bnew C j).radius_pos]))
      have hx_in_B1 : (Bnew C j).center ∈ B₁.toSet := hsub (Bnew C j).center_mem_toSet
      have hx_int : (Bnew C j).center ∈ Θ.treeInterior := (mem_epsGrid_subset_left hC hcb).1
      have hcomp := hcompVal_eq C hcb
      rw [dotOmega_of_finite lim Θ hΘ ω (Θ.treeInterior_subset_root hx_int)] at hcomp
      have hR1 : R (ω B₁) (compVal C) := by
        rw [← hcomp]
        exact hω B₁ h1 _ (Θ.minBall_mem_ancestors _).1
          (Θ.minBall_subset_of_mem_ancestors _ ⟨h1, hx_in_B1⟩)
      exact IsTrans.trans _ _ _ hR1 (hwnew_rel C j)
    · obtain ⟨C, j, rfl⟩ := (hNewBalls_mem B₁).mp (Finset.mem_coe.mp h1)
      exfalso
      obtain ⟨z, hzfr⟩ := B₂.nonempty_frontier
      have hz_cb : z ∈ Metric.closedBall (Bnew C j).center (2 * (Bnew C j).radius) :=
        Metric.closedBall_subset_closedBall (by linarith [(Bnew C j).radius_pos])
          ((Bnew C j).closure_toSet ▸ closure_mono hsub (frontier_subset_closure hzfr))
      have hC : C.1 ∈ epsGrid ε U := hGridFin.mem_toFinset.mp C.2
      exact (mem_epsGrid_subset_left hC (hBnew_sub C j hz_cb)).1.2 (Set.mem_biUnion h2 hzfr)
    · obtain ⟨C₁, j₁, rfl⟩ := (hNewBalls_mem B₁).mp (Finset.mem_coe.mp h1)
      obtain ⟨C₂, j₂, rfl⟩ := (hNewBalls_mem B₂).mp (Finset.mem_coe.mp h2)
      have hCeq : C₁ = C₂ := by
        by_contra hne
        have hdisj := hGrid_disj C₁.1 C₂.1 (hGridFin.mem_toFinset.mp C₁.2)
          (hGridFin.mem_toFinset.mp C₂.2) (fun h ↦ hne (Subtype.ext h))
        have hc2 := hBnew_sub C₂ j₂
          (Metric.mem_closedBall_self (ε := 2 * (Bnew C₂ j₂).radius)
            (by linarith [(Bnew C₂ j₂).radius_pos]))
        have hc1 := hBnew_sub C₁ j₁
          (Metric.closedBall_subset_closedBall
            (ε₁ := (Bnew C₁ j₁).radius) (ε₂ := 2 * (Bnew C₁ j₁).radius)
            (by linarith [(Bnew C₁ j₁).radius_pos])
            (Metric.ball_subset_closedBall (hsub (Bnew C₂ j₂).center_mem_toSet)))
        exact Set.disjoint_left.mp hdisj hc1 hc2
      subst hCeq
      have hjeq : j₁ = j₂ := by
        by_contra hne
        have hdisj := hBnew_disj_same C₁ j₁ j₂ hne
        have hc2 : (Bnew C₁ j₂).center ∈
            Metric.closedBall (Bnew C₁ j₂).center (2 * (Bnew C₁ j₂).radius) :=
          Metric.mem_closedBall_self (by linarith [(Bnew C₁ j₂).radius_pos])
        have hc1 : (Bnew C₁ j₂).center ∈
            Metric.closedBall (Bnew C₁ j₁).center (2 * (Bnew C₁ j₁).radius) :=
          Metric.closedBall_subset_closedBall
            (ε₁ := (Bnew C₁ j₁).radius) (ε₂ := 2 * (Bnew C₁ j₁).radius)
            (by linarith [(Bnew C₁ j₁).radius_pos])
            (Metric.ball_subset_closedBall (hsub (Bnew C₁ j₂).center_mem_toSet))
        exact Set.disjoint_left.mp hdisj hc1 hc2
      subst hjeq
      exact Std.Refl.refl _
  · intro C hC x hx w hRw
    let Cs : {C : Set Plane // C ∈ GridFin} := ⟨C, hGridFin.mem_toFinset.mpr hC⟩
    have hRw' : R (compVal Cs) w := by rwa [← hcompVal_eq Cs hx]
    have hw_mem : w ∈ succFin Cs := (hlf (compVal Cs)).mem_toFinset.mpr hRw'
    let j := (succFin Cs).equivFin ⟨w, hw_mem⟩
    refine ⟨Bnew Cs j, ⟨Or.inr (Finset.mem_coe.mpr ((hNewBalls_mem _).mpr ⟨Cs, j, rfl⟩)),
      hBnew_not_old Cs j⟩, hBnew_sub Cs j, ?_⟩
    rw [hω'_new Cs j]
    simp only [wnew]
    exact congrArg Subtype.val (Equiv.symm_apply_apply (succFin Cs).equivFin ⟨w, hw_mem⟩)

/-- Every finite `(Θ, ω)` admits an `ε`-refinement (`DTLR2.tex` lines 309–313). -/
theorem exists_epsRefinement {W : Type*} {R : W → W → Prop} [IsPreorder W R]
    (hlf : DTLFormula.IsLocallyFinite R) (lim : (ℕ → W) → W)
    (Θ : OpenBallTree) (hΘ : Θ.balls.Finite)
    (ω : OpenBall → W) (hω : IsBallTreeCont R Θ ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Θ' : OpenBallTree) (ω' : OpenBall → W), IsEpsRefinement R lim Θ Θ' ω ω' ε := by
  have hGridFin : (epsGrid ε (Θ.treeInterior \ ∅)).Finite := by
    simpa using epsGrid_finite hε Θ hΘ
  obtain ⟨Θ', ω', hfin, hsub, hroot, hcl, hdisj, hcont, hold, hsucc⟩ :=
    exists_epsRefinement_avoiding hlf lim Θ hΘ ω hω hε isClosed_empty hGridFin
  refine ⟨Θ', ω', hfin, hsub, hroot, ?_, ?_, hcont, hold, ?_⟩
  · rintro B hB
    obtain ⟨C, hC, hcb⟩ := hcl B hB
    refine ⟨C, by simpa using hC, ?_⟩
    intro z hz
    rw [B.closure_toSet] at hz
    exact hcb (Metric.closedBall_subset_closedBall (by linarith [B.radius_pos]) hz)
  · rintro B₀ h0 B₁ h1 hne
    refine Set.disjoint_of_subset ?_ ?_ (hdisj B₀ h0 B₁ h1 hne)
    · intro z hz
      rw [B₀.closure_toSet] at hz
      exact Metric.closedBall_subset_closedBall (by linarith [B₀.radius_pos]) hz
    · intro z hz
      rw [B₁.closure_toSet] at hz
      exact Metric.closedBall_subset_closedBall (by linarith [B₁.radius_pos]) hz
  · intro C hC x hx w hRw
    have hC' : C ∈ epsGrid ε (Θ.treeInterior \ ∅) := by simpa using hC
    obtain ⟨B, hB, hcb, hωB⟩ := hsucc C hC' x hx w hRw
    exact ⟨B, hB.1, fun z hz ↦ hcb (Metric.closedBall_subset_closedBall
      (ε₁ := B.radius) (ε₂ := 2 * B.radius)
      (by linarith [B.radius_pos]) (Metric.ball_subset_closedBall hz)), hωB⟩

/-- Each `C ∈ epsGrid ε U` is contained in `Metric.ball x (2 * ε)` whenever
`x ∈ closure C`. -/
lemma epsGrid_subset_ball_two_mul {ε : ℝ} (hε : 0 < ε) {U C : Set Plane}
    (hC : C ∈ epsGrid ε U) {x : Plane} (hx : x ∈ closure C) :
    C ⊆ Metric.ball x (2 * ε) := by
  obtain ⟨p, hp, rfl⟩ := hC
  obtain ⟨n, m, _, hEq⟩ := mem_epsGrid_eq_component_box hε hp
  have hC_sub_box : connectedComponentIn (epsGridOpen ε U) p ⊆ gridBox ε n m := by
    rw [hEq]
    exact (connectedComponentIn_subset (U ∩ gridBox ε n m) p).trans Set.inter_subset_right
  have hcl_sub : closure (connectedComponentIn (epsGridOpen ε U) p) ⊆
      {q : Plane | (n : ℝ) * ε ≤ q 0 ∧ q 0 ≤ ((n : ℝ) + 1) * ε ∧
        (m : ℝ) * ε ≤ q 1 ∧ q 1 ≤ ((m : ℝ) + 1) * ε} := by
    refine closure_minimal (hC_sub_box.trans fun q hq ↦
      ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩) ?_
    have hc0 : Continuous (fun q : Plane ↦ q 0) := PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
    have hc1 : Continuous (fun q : Plane ↦ q 1) := PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
    exact (isClosed_Ici.preimage hc0).inter ((isClosed_Iic.preimage hc0).inter
      ((isClosed_Ici.preimage hc1).inter (isClosed_Iic.preimage hc1)))
  have hx_cl := hcl_sub hx
  intro y hy
  have hy_box := hC_sub_box hy
  have h0 : |y 0 - x 0| < ε := abs_lt.mpr ⟨by linarith [hy_box.1, hx_cl.2.1],
    by linarith [hy_box.2.1, hx_cl.1]⟩
  have h1 : |y 1 - x 1| < ε := abs_lt.mpr ⟨by linarith [hy_box.2.2.1, hx_cl.2.2.2],
    by linarith [hy_box.2.2.2, hx_cl.2.2.1]⟩
  have hsq : dist y x ^ 2 < (2 * ε) ^ 2 := by
    rw [dist_sq_plane]
    have hs0 : (y 0 - x 0) ^ 2 < ε ^ 2 := by nlinarith [abs_lt.mp h0]
    have hs1 : (y 1 - x 1) ^ 2 < ε ^ 2 := by nlinarith [abs_lt.mp h1]
    nlinarith
  rw [Metric.mem_ball]
  nlinarith [dist_nonneg (x := y) (y := x), hε]

/-- For a finite `OpenBallTree` and `x ∈ root(Θ)`, there is a cell
`C ∈ epsGrid ε Θ.treeInterior` whose closure contains `x` and on which `dotOmega` equals
`ω (θ(x))`. -/
lemma exists_epsGrid_closure_mem_of_finite {W : Type*} (lim : (ℕ → W) → W)
    {Θ : OpenBallTree} (hΘ : Θ.balls.Finite) (ω : OpenBall → W) {ε : ℝ} (hε : 0 < ε)
    {x : Plane} (hx : x ∈ Θ.root.toSet) :
    ∃ (C : Set Plane) (hC : C ∈ epsGrid ε Θ.treeInterior), x ∈ closure C ∧
      ∀ y : Plane, ∀ hy : y ∈ C,
        dotOmega lim Θ ω ⟨y, Θ.treeInterior_subset_root (mem_epsGrid_subset_left hC hy)⟩ =
          ω (Θ.minBallOfFinite hΘ x hx) := by
  classical
  let B₀ := Θ.minBallOfFinite hΘ x hx
  let U₀ : Set Plane := {z : Plane | ∃ hz : z ∈ Θ.treeInterior,
    Θ.minBallOfFinite hΘ z (Θ.treeInterior_subset_root hz) = B₀}
  have hU₀_open : IsOpen U₀ := isOpen_treeInterior_fiber hΘ B₀
  have hx_mem_cl : x ∈ closure (U₀ ∩ epsGridOpen ε Θ.treeInterior) := by
    rw [Metric.mem_closure_iff]; intro δ hδ
    let S₁ : Finset OpenBall := hΘ.toFinset.filter (fun B ↦
      B ≠ B₀ ∧ B.toSet ⊂ B₀.toSet ∧ x ∉ closure B.toSet)
    let d₁ : ℝ := if hne : S₁.Nonempty then
      S₁.inf' hne (fun B ↦ dist x B.center - B.radius) else δ
    have hd₁ : 0 < d₁ := by
      dsimp only [d₁]; split_ifs with hne
      · rw [Finset.lt_inf'_iff]; intro B hBS
        have hnotcl : x ∉ closure B.toSet := (Finset.mem_filter.mp hBS).2.2.2
        rw [B.closure_toSet, Metric.mem_closedBall, not_le] at hnotcl
        linarith
      · exact hδ
    let S₂ : Finset OpenBall := hΘ.toFinset.filter (fun B ↦
      B ≠ B₀ ∧ B.toSet ⊂ B₀.toSet ∧ x ∈ closure B.toSet)
    have hS₂_card : S₂.card ≤ 1 := by
      rw [Finset.card_le_one]; intro B₁ hB1 B₂ hB2
      have hb1 := Finset.mem_filter.mp hB1; have hb2 := Finset.mem_filter.mp hB2
      have hx_not1 : x ∉ B₁.toSet := fun hx1 ↦ by
        have hsub := Θ.minBall_subset_of_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)
          ⟨hΘ.mem_toFinset.mp hb1.1, hx1⟩
        exact hb1.2.2.1.2 hsub
      have hx_not2 : x ∉ B₂.toSet := fun hx2 ↦ by
        have hsub := Θ.minBall_subset_of_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)
          ⟨hΘ.mem_toFinset.mp hb2.1, hx2⟩
        exact hb2.2.2.1.2 hsub
      exact Θ.disjoint_frontier B₁ (hΘ.mem_toFinset.mp hb1.1) B₂ (hΘ.mem_toFinset.mp hb2.1)
        ⟨x, ⟨hb1.2.2.2, fun hi ↦ hx_not1 (B₁.isOpen_toSet.interior_eq ▸ hi)⟩,
            ⟨hb2.2.2.2, fun hi ↦ hx_not2 (B₂.isOpen_toSet.interior_eq ▸ hi)⟩⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp B₀.isOpen_toSet x
      (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)).2
    let ρ : ℝ := min (min δ r₀) d₁
    have hρ_pos : 0 < ρ := lt_min (lt_min hδ hr₀_pos) hd₁
    obtain ⟨z, hz_ball, hz_not_S₂⟩ :
        ∃ z ∈ Metric.ball x ρ, ∀ B ∈ S₂, z ∉ closure B.toSet := by
      by_cases hS₂_ne : S₂.Nonempty
      · obtain ⟨B', hB'⟩ := hS₂_ne
        have hS₂_eq : S₂ = {B'} := by
          ext B; constructor
          · intro hB; rw [Finset.mem_singleton]
            exact Finset.card_le_one.mp hS₂_card B hB B' hB'
          · intro hB; rw [Finset.mem_singleton] at hB; exact hB ▸ hB'
        have hb' := Finset.mem_filter.mp hB'
        have hx_cl' : x ∈ closure B'.toSet := hb'.2.2.2
        have hx_not' : x ∉ B'.toSet := fun hx' ↦ hb'.2.2.1.2
          (Θ.minBall_subset_of_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)
            ⟨hΘ.mem_toFinset.mp hb'.1, hx'⟩)
        rw [OpenBall.closure_toSet B', Metric.mem_closedBall] at hx_cl'
        rw [OpenBall.mem_toSet, not_lt] at hx_not'
        have hdist_eq : dist x B'.center = B'.radius := le_antisymm hx_cl' hx_not'
        let u : Plane := (1 / B'.radius) • (x - B'.center)
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr B'.radius_pos),
            ← dist_eq_norm, hdist_eq, one_div_mul_cancel B'.radius_pos.ne']
        refine ⟨x + (ρ / 2) • u, ?_, fun B hB hcl ↦ ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
            Real.norm_eq_abs, abs_of_pos (half_pos hρ_pos)]
          linarith
        · rw [hS₂_eq, Finset.mem_singleton] at hB; subst hB
          rw [OpenBall.closure_toSet B, Metric.mem_closedBall] at hcl
          have hvec : (x + (ρ / 2) • u) - B.center =
              (1 + (ρ / 2) / B.radius) • (x - B.center) := by
            dsimp only [u]; module
          have hpos : 0 < 1 + (ρ / 2) / B.radius :=
            add_pos_of_pos_of_nonneg zero_lt_one
              (div_nonneg (half_pos hρ_pos).le B.radius_pos.le)
          have hdist_z : dist (x + (ρ / 2) • u) B.center = B.radius + ρ / 2 := by
            rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
              ← dist_eq_norm, hdist_eq]
            have hne_r : B.radius ≠ 0 := B.radius_pos.ne'
            field_simp [hne_r]
          linarith
      · exact ⟨x, Metric.mem_ball_self hρ_pos, fun B hB ↦ absurd ⟨B, hB⟩ hS₂_ne⟩
    have hz_U₀ : z ∈ U₀ := by
      have hz_B₀ : z ∈ B₀.toSet := hr₀_sub (Metric.ball_subset_ball
        ((min_le_left _ _).trans (min_le_right _ _)) hz_ball)
      have hz_not_sub :
          ∀ B' ∈ Θ.balls, B'.toSet ⊂ B₀.toSet → z ∉ closure B'.toSet := by
        intro B' hB' hss hcl
        have hne : B' ≠ B₀ := fun h ↦ hss.2 (h ▸ Set.Subset.rfl)
        by_cases hxcl : x ∈ closure B'.toSet
        · exact hz_not_S₂ B' (Finset.mem_filter.mpr
            ⟨hΘ.mem_toFinset.mpr hB', hne, hss, hxcl⟩) hcl
        · have hB'S₁ : B' ∈ S₁ := Finset.mem_filter.mpr
            ⟨hΘ.mem_toFinset.mpr hB', hne, hss, hxcl⟩
          have hle : d₁ ≤ dist x B'.center - B'.radius := by
            have hne_S1 : S₁.Nonempty := ⟨B', hB'S₁⟩
            rw [show d₁ = S₁.inf' hne_S1 (fun B ↦ dist x B.center - B.radius) from
              dite_eq_left hne_S1]
            exact Finset.inf'_le _ hB'S₁
          rw [OpenBall.closure_toSet B', Metric.mem_closedBall] at hcl
          have hz_d : dist z x < ρ := Metric.mem_ball.mp hz_ball
          have htri := dist_triangle x z B'.center
          rw [dist_comm z x] at hz_d
          have : ρ ≤ d₁ := min_le_right _ _
          linarith
      have hz_int : z ∈ Θ.treeInterior := by
        refine ⟨Θ.subset_root B₀
          (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)).1 hz_B₀, fun hfr ↦ ?_⟩
        simp only [Set.mem_iUnion] at hfr; obtain ⟨B', hB', hzB'⟩ := hfr
        by_cases hinter : (B'.toSet ∩ B₀.toSet).Nonempty
        · rcases Θ.nested_or_disjoint hB'
              (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)).1 hinter with hsub | hsub
          · by_cases hEq : B' = B₀
            · rw [hEq] at hzB'
              exact hzB'.2 (by rw [B₀.isOpen_toSet.interior_eq]; exact hz_B₀)
            · have hss : B'.toSet ⊂ B₀.toSet :=
                ⟨hsub, fun h2 ↦ hEq (OpenBall.toSet_inj (Set.Subset.antisymm hsub h2))⟩
              exact hz_not_sub B' hB' hss (frontier_subset_closure hzB')
          · have hcl := Θ.closure_subset_of_ssubset
              (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)).1 hB'
              (fun h ↦ by
                rw [← h] at hzB'
                exact hzB'.2 (by rw [(Θ.minBall x _).isOpen_toSet.interior_eq]; exact hz_B₀))
              hsub
            exact hzB'.2 (by rw [B'.isOpen_toSet.interior_eq]; exact hcl (subset_closure hz_B₀))
        · have hdisj : Disjoint B'.toSet B₀.toSet := Set.disjoint_left.mpr
            fun w hw1 hw2 ↦ hinter ⟨w, hw1, hw2⟩
          have hz_cl : z ∈ closure B'.toSet := frontier_subset_closure hzB'
          obtain ⟨w, hw1, hw2⟩ := Metric.mem_closure_iff.mp hz_cl
            (B₀.radius - dist z B₀.center) (sub_pos.mpr (OpenBall.mem_toSet.mp hz_B₀))
          exact Set.disjoint_left.mp hdisj hw1 (OpenBall.mem_toSet.mpr
            (lt_of_le_of_lt (dist_triangle w z B₀.center) (by rw [dist_comm w z]; linarith)))
      refine ⟨hz_int, Θ.minBall_eq_of_subset_and_mem (Θ.mem_dom_of_finite hΘ
        (Θ.treeInterior_subset_root hz_int))
        ⟨(Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)).1, hz_B₀⟩
        fun B' hB' ↦ ?_⟩
      rcases Θ.nested_or_disjoint hB'.1 (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)).1
        ⟨z, hB'.2, hz_B₀⟩ with hsub | hsub
      · by_cases hEq : B' = B₀
        · rw [hEq]
        · exact False.elim (hz_not_sub B' hB'.1 ⟨hsub, fun h2 ↦
            hEq (OpenBall.toSet_inj (Set.Subset.antisymm hsub h2))⟩ (subset_closure hB'.2))
      · exact hsub
    have hV_open : IsOpen (U₀ ∩ Metric.ball x δ) := hU₀_open.inter Metric.isOpen_ball
    have hz_V : z ∈ U₀ ∩ Metric.ball x δ :=
      ⟨hz_U₀, Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz_ball⟩
    have hbox_dense : Dense (⋃ (n : ℤ) (m : ℤ), gridBox ε n m) := by
      rw [dense_iff_inter_open]; intro S hSopen ⟨s, hs⟩
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hSopen s hs
      have hcoord : ∀ u : ℝ, ∃ v ∈ Set.Ioo (u - η / 2) (u + η / 2), ∃ n : ℤ,
          (n : ℝ) * ε < v ∧ v < ((n : ℝ) + 1) * ε := by
        intro u
        let k : ℤ := Int.floor (u / ε)
        have hk_le : (k : ℝ) * ε ≤ u := (le_div_iff₀ hε).mp (Int.floor_le (u / ε))
        have hk_lt : u < ((k : ℝ) + 1) * ε :=
          (div_lt_iff₀ hε).mp (Int.lt_floor_add_one (u / ε))
        by_cases hlt : (k : ℝ) * ε < u
        · exact ⟨u, ⟨by linarith, by linarith⟩, k, hlt, hk_lt⟩
        · have heq : (k : ℝ) * ε = u := le_antisymm hk_le (not_lt.mp hlt)
          let d := min (η / 4) (ε / 2)
          have hd_pos : 0 < d := lt_min (by positivity) (by positivity)
          exact ⟨u + d, ⟨by linarith, by linarith [min_le_left (η / 4) (ε / 2)]⟩, k,
            by linarith, by linarith [min_le_right (η / 4) (ε / 2)]⟩
      obtain ⟨x₀, hx₀_ball, n, hnx1, hnx2⟩ := hcoord (s 0)
      obtain ⟨y₀, hy₀_ball, m, hmy1, hmy2⟩ := hcoord (s 1)
      let q' : Plane := mkPlane x₀ y₀
      have hq'_S : q' ∈ S := hη_sub (Metric.mem_ball.mpr (by
        have hsq : dist q' s ^ 2 < η ^ 2 := by
          rw [dist_sq_plane]; simp only [q', mkPlane_zero, mkPlane_one]
          have h0 : (x₀ - s 0) ^ 2 < (η / 2) ^ 2 := by nlinarith [hx₀_ball.1, hx₀_ball.2]
          have h1 : (y₀ - s 1) ^ 2 < (η / 2) ^ 2 := by nlinarith [hy₀_ball.1, hy₀_ball.2]
          nlinarith
        nlinarith [dist_nonneg (x := q') (y := s), hη_pos]))
      exact ⟨q', hq'_S, Set.mem_iUnion.mpr
        ⟨n, Set.mem_iUnion.mpr ⟨m, hnx1, hnx2, hmy1, hmy2⟩⟩⟩
    obtain ⟨w', ⟨hw'_U₀, hw'_ball⟩, hw'_grid⟩ :=
      dense_iff_inter_open.mp hbox_dense (U₀ ∩ Metric.ball x δ) hV_open ⟨z, hz_V⟩
    exact ⟨w', ⟨hw'_U₀, hw'_U₀.1, hw'_grid⟩,
      by rw [dist_comm]; exact Metric.mem_ball.mp hw'_ball⟩
  let S : Finset (Set Plane) := (epsGrid_finite hε Θ hΘ).toFinset.filter
    (fun C ↦ (C ∩ U₀).Nonempty)
  have hSub : U₀ ∩ epsGridOpen ε Θ.treeInterior ⊆ ⋃ C ∈ S, C := by
    intro y ⟨hyU₀, hyG⟩
    refine Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨(epsGrid_finite hε Θ hΘ).mem_toFinset.mpr ⟨y, hyG, rfl⟩,
        ⟨y, mem_connectedComponentIn hyG, hyU₀⟩⟩) (mem_connectedComponentIn hyG)
  have hx_biUnion : x ∈ closure (⋃ C ∈ S, C) := closure_mono hSub hx_mem_cl
  simp_rw [← Finset.mem_coe] at hx_biUnion
  rw [S.finite_toSet.closure_biUnion] at hx_biUnion
  obtain ⟨C, hCS, hxC⟩ := Set.mem_iUnion₂.mp hx_biUnion
  have hC_grid : C ∈ epsGrid ε Θ.treeInterior :=
    (epsGrid_finite hε Θ hΘ).mem_toFinset.mp (Finset.mem_filter.mp hCS).1
  obtain ⟨y₀, hy₀C, hy₀U₀⟩ := (Finset.mem_filter.mp hCS).2
  refine ⟨C, hC_grid, hxC, fun y hy ↦ ?_⟩
  have hconst := dotOmega_const_on_connected lim hΘ ω (mem_epsGrid_subset_left hC_grid)
    (isConnected_mem_epsGrid hC_grid).isPreconnected hy hy₀C
  rw [hconst, dotOmega_of_finite lim Θ hΘ ω (Θ.treeInterior_subset_root hy₀U₀.1),
    hy₀U₀.2]

/-- A sequence `(Θ, ω)` where each stage is a `(1 / 2) ^ (m + 1)`-refinement of the previous
stage is a strong dense sequence (`DTLR2.tex` lines 327–344). -/
theorem refinement_seq_isStrongDenseSeq {W : Type*} {R : W → W → Prop} [IsPreorder W R]
    (lim : (ℕ → W) → W) (Θ : ℕ → OpenBallTree) (ω : OpenBall → W)
    (hfin0 : (Θ 0).balls.Finite) (hcont0 : IsBallTreeCont R (Θ 0) ω)
    (href : ∀ m, IsEpsRefinement R lim (Θ m) (Θ (m + 1)) ω ω ((1 / 2 : ℝ) ^ (m + 1))) :
    IsStrongDenseSeq R Θ ω := by
  have hmono : ∀ m, (Θ m).balls ⊆ (Θ (m + 1)).balls := fun m ↦ (href m).2.1
  have hroot : ∀ m, (Θ m).root = (Θ 0).root := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => exact (href m).2.2.1.trans ih
  have hfinS : ∀ m, (Θ (m + 1)).balls.Finite := fun m ↦ (href m).1
  have hfin_all : ∀ m, (Θ m).balls.Finite := fun m ↦ match m with
    | 0 => hfin0
    | m + 1 => hfinS m
  have hcont_all : ∀ m, IsBallTreeCont R (Θ m) ω := fun m ↦ match m with
    | 0 => hcont0
    | m + 1 => (href m).2.2.2.2.2.1
  have hdense : ∀ m, IsStrongEpsDense R (Θ m) (Θ (m + 1)) ω ((1 / 2 : ℝ) ^ m) := by
    intro m
    have hm1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    refine ⟨(href m).1, ?_, ?_⟩
    · intro hfin1 x hx₀ hx₁ w hRw
      have hx_m : x ∈ (Θ m).root.toSet := hx₀
      obtain ⟨C, hC_grid, hxC, hC_const⟩ :=
        exists_epsGrid_closure_mem_of_finite lim (hfin_all m) ω hm1 hx_m
      have hC_ball : C ⊆ Metric.ball x ((1 / 2 : ℝ) ^ m) := by
        have h2 := epsGrid_subset_ball_two_mul hm1 hC_grid hxC
        rwa [show 2 * (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m by ring] at h2
      have hR_C : ∀ z, ∀ hz : z ∈ C, R (dotOmega lim (Θ m) ω
          ⟨z, (Θ m).treeInterior_subset_root (mem_epsGrid_subset_left hC_grid hz)⟩) w := by
        intro z hz
        rw [hC_const z hz]
        have hsub : ((Θ (m + 1)).minBallOfFinite hfin1 x hx₁).toSet ⊆
            ((Θ m).minBallOfFinite (hfin_all m) x hx_m).toSet :=
          (Θ (m + 1)).minBall_subset_of_mem_ancestors
            ((Θ (m + 1)).mem_dom_of_finite hfin1 hx₁)
            ⟨(href m).2.1 ((Θ m).minBall_mem_ancestors _).1,
             ((Θ m).minBall_mem_ancestors _).2⟩
        have hRm := hcont_all (m + 1) _ ((href m).2.1 ((Θ m).minBall_mem_ancestors _).1) _
          ((Θ (m + 1)).minBall_mem_ancestors _).1 hsub
        exact IsTrans.trans _ _ _ hRm hRw
      obtain ⟨z₀, hz₀⟩ := (isConnected_mem_epsGrid hC_grid).nonempty
      obtain ⟨B, hB, hBsub, hωB⟩ :=
        (href m).2.2.2.2.2.2.2 C hC_grid z₀ hz₀ w (hR_C z₀ hz₀)
      exact ⟨B, hB, hωB, hBsub.trans hC_ball⟩
    · intro B hB
      obtain ⟨C, hC_grid, hB_cl⟩ := (href m).2.2.2.1 B hB
      obtain ⟨p, hp, rfl⟩ := hC_grid
      obtain ⟨n, k, _, hEq⟩ := mem_epsGrid_eq_component_box hm1 hp
      have hC_box :
          connectedComponentIn (epsGridOpen ((1 / 2 : ℝ) ^ (m + 1)) (Θ m).treeInterior) p ⊆
            gridBox ((1 / 2 : ℝ) ^ (m + 1)) n k := by
        rw [hEq]; exact (connectedComponentIn_subset _ p).trans Set.inter_subset_right
      have hB_box : B.toSet ⊆ gridBox ((1 / 2 : ℝ) ^ (m + 1)) n k :=
        (subset_closure.trans hB_cl).trans hC_box
      let q₁ := B.center + (B.radius / 2) • mkPlane 1 0
      let q₂ := B.center - (B.radius / 2) • mkPlane 1 0
      have hq1_mem : q₁ ∈ B.toSet := by
        rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul,
          norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos B.radius_pos)]
        linarith [B.radius_pos]
      have hq2_mem : q₂ ∈ B.toSet := by
        rw [OpenBall.mem_toSet, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos B.radius_pos)]
        linarith [B.radius_pos]
      have hq1 := hB_box hq1_mem; have hq2 := hB_box hq2_mem
      have hdiff : q₁ 0 - q₂ 0 = B.radius := by simp [q₁, q₂]
      have hrad_lt : B.radius < (1 / 2 : ℝ) ^ (m + 1) := by
        linarith [hq1.1, hq1.2.1, hq2.1, hq2.2.1, hdiff]
      rw [OpenBall.diam_def]
      calc 2 * B.radius < 2 * (1 / 2 : ℝ) ^ (m + 1) := by linarith
        _ = (1 / 2 : ℝ) ^ m := by ring
  refine ⟨hmono, hroot, hfin0, hdense, ?_⟩
  intro B₁ h1 B₂ h2 hsub
  obtain ⟨m₁, hm₁⟩ := mem_treeUnion_iff.mp h1
  obtain ⟨m₂, hm₂⟩ := mem_treeUnion_iff.mp h2
  have hle : ∀ a b : ℕ, a ≤ b → (Θ a).balls ⊆ (Θ b).balls := fun a b hab ↦ by
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  exact hcont_all (max m₁ m₂) B₁ (hle _ _ (le_max_left _ _) hm₁) B₂
    (hle _ _ (le_max_right _ _) hm₂) hsub

end RefinementConstruction

section OpennessAndS4

/-! ### Openness of $\dot\omega$ (`Lemma \ref{old}`) and $\mathbf{S4}$ completeness -/

/-- Every ball `B ∈ Θ` contains a point `y ∈ B.toSet` where `dotOmega` attains `ω B`
(`DTLR2.tex` lines 349–351). -/
theorem dotOmega_eq_at_ball {W : Type*} (lim : (ℕ → W) → W) (Θ : OpenBallTree)
    (ω : OpenBall → W) {B : OpenBall} (hB : B ∈ Θ.balls) :
    ∃ y : Plane, ∃ hy : y ∈ B.toSet,
      dotOmega lim Θ ω ⟨y, Θ.subset_root B hB hy⟩ = ω B := by
  classical
  by_cases hsub_ne : ∃ B' ∈ Θ.balls, B'.toSet ⊂ B.toSet
  · let P : ℕ → Prop := fun d ↦ ∃ B' ∈ Θ.balls, B'.toSet ⊂ B.toSet ∧ Θ.depth B' = d
    have hP : ∃ d, P d := let ⟨B', hB', hss⟩ := hsub_ne; ⟨Θ.depth B', B', hB', hss, rfl⟩
    obtain ⟨B', hB', hss, hd_min⟩ := Nat.find_spec hP
    obtain ⟨y, hyfr⟩ := B'.nonempty_frontier
    have hyB : y ∈ B.toSet :=
      Θ.closure_subset_of_ssubset hB' hB (fun h ↦ hss.2 (h ▸ Set.Subset.rfl)) hss.1
        (frontier_subset_closure hyfr)
    have hanc : Θ.ancestors y = {B'' ∈ Θ.balls | B.toSet ⊆ B''.toSet} := by
      ext B''
      simp only [OpenBallTree.mem_ancestors, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hB'', hyB''⟩
        rcases Θ.nested_or_disjoint hB'' hB ⟨y, hyB'', hyB⟩ with h1 | h1
        · by_cases hEq : B'' = B
          · exact ⟨hB'', hEq ▸ Set.Subset.rfl⟩
          · exfalso
            have hss'' : B''.toSet ⊂ B.toSet :=
              ⟨h1, fun h2 ↦ hEq (OpenBall.toSet_inj (Set.Subset.antisymm h1 h2))⟩
            by_cases hinter : (B''.toSet ∩ B'.toSet).Nonempty
            · rcases Θ.nested_or_disjoint hB'' hB' hinter with h3 | h3
              · exact hyfr.2 (by rw [B'.isOpen_toSet.interior_eq]; exact h3 hyB'')
              · have h_or : B'.toSet ⊂ B''.toSet ∨ B'.toSet = B''.toSet := by
                  by_cases hEq' : B'.toSet = B''.toSet
                  · exact Or.inr hEq'
                  · exact Or.inl ⟨h3, fun h2 ↦ hEq' (Set.Subset.antisymm h3 h2)⟩
                rcases h_or with h3' | hEq'
                · have hlt := Θ.depth_lt_of_ssubset hB'' h3'
                  have hle := Nat.find_min' hP ⟨B'', hB'', hss'', rfl⟩
                  omega
                · have hyB' : y ∈ B'.toSet := hEq' ▸ hyB''
                  exact hyfr.2 (by rw [B'.isOpen_toSet.interior_eq]; exact hyB')
            · have hdisj : Disjoint B''.toSet B'.toSet := Set.disjoint_left.mpr
                fun w hw1 hw2 ↦ hinter ⟨w, hw1, hw2⟩
              obtain ⟨w, hw1, hw2⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hyfr)
                (B''.radius - dist y B''.center) (sub_pos.mpr (OpenBall.mem_toSet.mp hyB''))
              exact Set.disjoint_left.mp hdisj (OpenBall.mem_toSet.mpr
                (lt_of_le_of_lt (dist_triangle w y B''.center) (by rw [dist_comm w y]; linarith)))
                hw1
        · exact ⟨hB'', h1⟩
      · rintro ⟨hB'', hsub''⟩; exact ⟨hB'', hsub'' hyB⟩
    have hydom : y ∈ Θ.dom := by
      refine ⟨Θ.subset_root B hB hyB, ?_⟩
      rw [hanc]; exact Θ.supersets_finite
    have hmin_eq : Θ.minBall y hydom = B :=
      Θ.minBall_eq_of_subset_and_mem hydom ⟨hB, hyB⟩ fun B'' hB'' ↦ by
        rw [hanc] at hB''; exact hB''.2
    refine ⟨y, hyB, ?_⟩
    rw [dotOmega_of_dom lim Θ ω (x := ⟨y, Θ.subset_root B hB hyB⟩) hydom, hmin_eq]
  · push Not at hsub_ne
    have hanc : Θ.ancestors B.center = {B'' ∈ Θ.balls | B.toSet ⊆ B''.toSet} := by
      ext B''; simp only [OpenBallTree.mem_ancestors, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hB'', hcB''⟩
        rcases Θ.nested_or_disjoint hB'' hB ⟨B.center, hcB'', B.center_mem_toSet⟩ with h1 | h1
        · by_cases hEq : B'' = B
          · exact ⟨hB'', hEq ▸ Set.Subset.rfl⟩
          · exact absurd ⟨h1, fun h2 ↦ hEq (OpenBall.toSet_inj (Set.Subset.antisymm h1 h2))⟩
              (hsub_ne B'' hB'')
        · exact ⟨hB'', h1⟩
      · rintro ⟨hB'', hsub''⟩; exact ⟨hB'', hsub'' B.center_mem_toSet⟩
    have hydom : B.center ∈ Θ.dom := by
      refine ⟨Θ.subset_root B hB B.center_mem_toSet, ?_⟩
      rw [hanc]; exact Θ.supersets_finite
    have hmin_eq : Θ.minBall B.center hydom = B :=
      Θ.minBall_eq_of_subset_and_mem hydom ⟨hB, B.center_mem_toSet⟩ fun B'' hB'' ↦ by
        rw [hanc] at hB''; exact hB''.2
    refine ⟨B.center, B.center_mem_toSet, ?_⟩
    rw [dotOmega_of_dom lim Θ ω
      (x := ⟨B.center, Θ.subset_root B hB B.center_mem_toSet⟩) hydom, hmin_eq]

/-- **`Lemma \ref{old}` (`DTLR2.tex:353`)**: For any strong dense sequence `(Θ, ω)` and limit map
`lim`, `dotOmega lim h.union ω : root(Θ 0) → W` is continuous and open into the Alexandrov
topology of `(W, R)`. -/
theorem dotOmega_isOpenMap {W : Type*} {R : W → W → Prop} [IsPreorder W R]
    {lim : (ℕ → W) → W} (hlim : HasLimitMap R lim)
    {Θ : ℕ → OpenBallTree} {ω : OpenBall → W} (h : IsStrongDenseSeq R Θ ω) :
    @Continuous h.union.root.toSet W _ (KripkeFrame.alexandrovTopology R)
      (dotOmega lim h.union ω) ∧
    @IsOpenMap h.union.root.toSet W _ (KripkeFrame.alexandrovTopology R)
      (dotOmega lim h.union ω) := by
  refine ⟨dotOmega_continuous hlim h.union ω h.cont_union, ?_⟩
  intro S hSopen
  rw [KripkeFrame.isOpen_alexandrovTopology_iff]
  rintro _ w ⟨x, hxS, rfl⟩ hw
  rw [isOpen_induced_iff] at hSopen
  obtain ⟨U, hUopen, hUS⟩ := hSopen
  have hxU : x.1 ∈ U := by rw [← hUS] at hxS; exact hxS
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hUopen x.1 hxU
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  have hx_m : x.1 ∈ (Θ m).root.toSet := (h.root_eq m).symm ▸ x.2
  have hx_m1 : x.1 ∈ (Θ (m + 1)).root.toSet := (h.root_eq (m + 1)).symm ▸ x.2
  let hfin1 := (h.dense_step m).1
  have hmin_anc : (Θ (m + 1)).minBallOfFinite hfin1 x.1 hx_m1 ∈ h.union.ancestors x.1 :=
    ⟨mem_treeUnion_iff.mpr ⟨m + 1, ((Θ (m + 1)).minBall_mem_ancestors _).1⟩,
     ((Θ (m + 1)).minBall_mem_ancestors _).2⟩
  have hRmin_dot : R (ω ((Θ (m + 1)).minBallOfFinite hfin1 x.1 hx_m1))
      (dotOmega lim h.union ω x) :=
    rel_dotOmega_of_mem_ancestors hlim h.cont_union hmin_anc
  have hRmin_w : R (ω ((Θ (m + 1)).minBallOfFinite hfin1 x.1 hx_m1)) w :=
    IsTrans.trans _ _ _ hRmin_dot hw
  obtain ⟨B, hB_m1, hωB, hB_ball⟩ :=
    (h.dense_step m).2.1 hfin1 x.1 hx_m hx_m1 w hRmin_w
  have hB_un : B ∈ h.union.balls := mem_treeUnion_iff.mpr ⟨m + 1, hB_m1⟩
  obtain ⟨y, hyB, hy_eq⟩ := dotOmega_eq_at_ball lim h.union ω hB_un
  have hy_root : y ∈ h.union.root.toSet := h.union.subset_root B hB_un hyB
  have hy_dist : dist y x.1 < δ :=
    lt_trans (Metric.mem_ball.mp (hB_ball hyB)) hm
  have hyS : (⟨y, hy_root⟩ : h.union.root.toSet) ∈ S := by
    rw [← hUS]; exact hδ_sub (Metric.mem_ball.mpr hy_dist)
  exact ⟨⟨y, hy_root⟩, hyS, hy_eq.trans hωB⟩

/-- Every unimodal formula satisfied in a finite preorder Kripke model is topologically
satisfiable on $\mathbb{R}^2$ (`DTLR2.tex` lines 367–385). -/
theorem s4_satisfiable_for_plane {P : Type*} {W : Type*} [Finite W]
    (R : W → W → Prop) [IsPreorder W R] (V : P → Set W) (w₀ : W) (ψ : UnimodalFormula P)
    (hsat : ψ.satisfies R V w₀) :
    ∃ (V_plane : P → Set Plane) (x : Plane),
      (DTLFormula.ofUnimodal ψ).TopSatisfies id V_plane x := by
  classical
  have hlf : DTLFormula.IsLocallyFinite R := DTLFormula.isLocallyFinite_of_finite R
  obtain ⟨lim, hlim⟩ := exists_limitMap_of_isLocallyFinite R hlf
  let B₀ : OpenBall := ⟨mkPlane 0 0, 1, one_pos⟩
  let Θ₀ : OpenBallTree :=
    { balls := {B₀}
      root := B₀
      root_mem := Set.mem_singleton B₀
      subset_root := fun _ hB ↦ by rw [Set.mem_singleton_iff.mp hB]
      disjoint_frontier := fun B₁ h1 B₂ h2 _ ↦ by
        rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2]
      finite_diam_ge := fun _ _ ↦ (Set.finite_singleton B₀).subset (fun _ h ↦ h.1) }
  let ω₀ : OpenBall → W := fun _ ↦ w₀
  have hcont0 : IsBallTreeCont R Θ₀ ω₀ := fun _ _ _ _ _ ↦ Std.Refl.refl w₀
  let State := Σ (Θ : OpenBallTree) (ω : OpenBall → W),
    { _p : Θ.balls.Finite ∧ IsBallTreeCont R Θ ω // True }
  let step (n : ℕ) (s : State) :
      { s' : State // IsEpsRefinement R lim s.1 s'.1 s.2.1 s'.2.1 ((1 / 2 : ℝ) ^ (n + 1)) } :=
    let h := exists_epsRefinement hlf lim s.1 s.2.2.1.1 s.2.1 s.2.2.1.2 (by positivity)
    ⟨⟨h.choose, h.choose_spec.choose, ⟨h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2.2.2.2.2.1⟩, trivial⟩, h.choose_spec.choose_spec⟩
  let seq : ℕ → State :=
    Nat.rec ⟨Θ₀, ω₀, ⟨Set.finite_singleton B₀, hcont0⟩, trivial⟩
      (fun n s ↦ (step n s).1)
  have href_step : ∀ n, IsEpsRefinement R lim (seq n).1 (seq (n + 1)).1
      (seq n).2.1 (seq (n + 1)).2.1 ((1 / 2 : ℝ) ^ (n + 1)) :=
    fun n ↦ (step n (seq n)).2
  let Θ : ℕ → OpenBallTree := fun n ↦ (seq n).1
  let ω : OpenBall → W := fun B ↦
    if h : ∃ n, B ∈ (Θ n).balls then (seq (Nat.find h)).2.1 B else w₀
  have hω_agree : ∀ n B, B ∈ (Θ n).balls → ω B = (seq n).2.1 B := by
    intro n B hBn
    have hex : ∃ m, B ∈ (Θ m).balls := ⟨n, hBn⟩
    dsimp only [ω]; rw [dite_eq_left hex]
    have hle : Nat.find hex ≤ n := Nat.find_min' hex hBn
    have hagree :
        ∀ a b : ℕ, a ≤ b → ∀ B' ∈ (Θ a).balls, (seq b).2.1 B' = (seq a).2.1 B' := by
      intro a b hab B' hBa
      induction hab with
      | refl => rfl
      | @step k hk ih =>
        have hBk : B' ∈ (Θ k).balls := by
          clear ih; induction hk with
          | refl => exact hBa
          | step _ ih' => exact (href_step _).2.1 ih'
        rw [(href_step k).2.2.2.2.2.2.1 B' hBk, ih]
    exact (hagree (Nat.find hex) n hle B (Nat.find_spec hex)).symm
  have href_ω :
      ∀ n, IsEpsRefinement R lim (Θ n) (Θ (n + 1)) ω ω ((1 / 2 : ℝ) ^ (n + 1)) := by
    intro n
    obtain ⟨hfin, hsub, hroot, hcl, hdisj, hcont, _, hsucc⟩ := href_step n
    refine ⟨hfin, hsub, hroot, hcl, hdisj, ?_, fun _ _ ↦ rfl, ?_⟩
    · intro B₁ h1 B₂ h2 hBsub
      rw [hω_agree (n + 1) B₁ h1, hω_agree (n + 1) B₂ h2]
      exact hcont B₁ h1 B₂ h2 hBsub
    · intro C hC x hx w hRw
      have hx_int := mem_epsGrid_subset_left hC hx
      have hdot : dotOmega lim (Θ n) ω ⟨x, (Θ n).treeInterior_subset_root hx_int⟩ =
          dotOmega lim (Θ n) (seq n).2.1 ⟨x, (Θ n).treeInterior_subset_root hx_int⟩ := by
        rw [dotOmega_of_finite lim (Θ n) (seq n).2.2.1.1 ω
              ((Θ n).treeInterior_subset_root hx_int),
          dotOmega_of_finite lim (Θ n) (seq n).2.2.1.1 (seq n).2.1
            ((Θ n).treeInterior_subset_root hx_int)]
        exact hω_agree n _ ((Θ n).minBall_mem_ancestors _).1
      rw [hdot] at hRw
      obtain ⟨B, hB, hBsub, hωB⟩ := hsucc C hC x hx w hRw
      exact ⟨B, hB, hBsub, by rw [hω_agree (n + 1) B hB]; exact hωB⟩
  have hcont_0_ω : IsBallTreeCont R (Θ 0) ω := fun B₁ h1 B₂ h2 hsub ↦ by
    rw [hω_agree 0 B₁ h1, hω_agree 0 B₂ h2]
    exact hcont0 B₁ h1 B₂ h2 hsub
  have hdense :=
    refinement_seq_isStrongDenseSeq lim Θ ω (Set.finite_singleton B₀) hcont_0_ω href_ω
  obtain ⟨hγ_cont, hγ_open⟩ := dotOmega_isOpenMap hlim hdense
  have hB₀_un : B₀ ∈ hdense.union.balls :=
    mem_treeUnion_iff.mpr ⟨0, Set.mem_singleton B₀⟩
  obtain ⟨x, hxB₀, hx_eq⟩ := dotOmega_eq_at_ball lim hdense.union ω hB₀_un
  have hx_val : dotOmega lim hdense.union ω
      ⟨x, hdense.union.subset_root B₀ hB₀_un hxB₀⟩ = w₀ := by
    rw [hx_eq, hω_agree 0 B₀ (Set.mem_singleton B₀)]
    rfl
  let V_plane : P → Set Plane := fun p ↦
    {z : Plane |
      ∃ hz : z ∈ hdense.union.root.toSet, dotOmega lim hdense.union ω ⟨z, hz⟩ ∈ V p}
  have hval : ∀ (p : P) (z : hdense.union.root.toSet),
      z.1 ∈ V_plane p ↔ dotOmega lim hdense.union ω z ∈ V p := fun p z ↦
    ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨z.2, hz⟩⟩
  have hx_int : x ∈ interior hdense.union.root.toSet := by
    rw [hdense.union.root.isOpen_toSet.interior_eq]
    exact hdense.union.subset_root B₀ hB₀_un hxB₀
  refine ⟨V_plane, x, ?_⟩
  rw [@topological_bisimulation_unimodal P Plane W _ (KripkeFrame.alexandrovTopology R)
    V_plane V hdense.union.root.toSet (dotOmega lim hdense.union ω)
    hγ_cont hγ_open hval ψ x hx_int]
  change (dotOmega lim hdense.union ω ⟨x, interior_subset hx_int⟩) ∈
    @DTLFormula.topEval P W (KripkeFrame.alexandrovTopology R) id V (DTLFormula.ofUnimodal ψ)
  rw [hx_val, ← KripkeFrame.kripkeEval_eq_topEval_alexandrov R id V (DTLFormula.ofUnimodal ψ)]
  exact (DTLFormula.kripkeSatisfies_ofUnimodal_iff R id V w₀ ψ).mpr hsat

/-- **Completeness of $\mathbf{S4}$ for $\mathbb{R}^2$ (`DTLR2.tex` lines 367–385)**: every
$\mathbf{S4}$-valid unimodal formula on $\mathbb{R}^2$ is $\mathbf{S4}$-provable. -/
theorem s4_complete_for_plane {P : Type*} (φ : UnimodalFormula P) :
    (DTLFormula.ofUnimodal φ).TopValidOn Plane → UnimodalFormula.S4Provable φ := by
  classical
  intro hvalid
  by_contra hnot
  have hid_bot : UnimodalFormula.S4Provable
      (UnimodalFormula.bot.imp (UnimodalFormula.bot : UnimodalFormula P)) :=
    .mp (.mp (.axK2 UnimodalFormula.bot (UnimodalFormula.bot.imp UnimodalFormula.bot)
      UnimodalFormula.bot) (.axK1 UnimodalFormula.bot
        (UnimodalFormula.bot.imp UnimodalFormula.bot)))
      (.axK1 UnimodalFormula.bot UnimodalFormula.bot)
  have hexf : ∀ ψ : UnimodalFormula P,
      UnimodalFormula.S4Provable (UnimodalFormula.bot.imp ψ) := fun ψ ↦
    .mp (.axK3 ψ UnimodalFormula.bot) (.mp (.axK1 UnimodalFormula.bot.neg ψ.neg) hid_bot)
  have hneg : ¬ UnimodalFormula.S4Provable φ.neg.neg := fun hnn ↦ by
    have hcomp : UnimodalFormula.S4Provable (φ.neg.imp φ.neg.neg.neg) :=
      .mp (.mp (.axK2 φ.neg UnimodalFormula.bot φ.neg.neg.neg)
        (.mp (.axK1 (UnimodalFormula.bot.imp φ.neg.neg.neg) φ.neg) (hexf φ.neg.neg.neg))) hnn
    exact hnot (.mp (.mp (.axK3 φ φ.neg.neg) hcomp) hnn)
  obtain ⟨W, hfin, R, hpre, V, w₀, hsat⟩ :=
    UnimodalFormula.s4_finite_preorder_completeness hneg
  have hsat' : ¬ φ.satisfies R V w₀ := hsat
  obtain ⟨V_plane, x, hxsat⟩ := s4_satisfiable_for_plane R V w₀ φ.neg hsat'
  have hval : (DTLFormula.ofUnimodal φ).TopSatisfies id V_plane x :=
    hvalid (ContinuousMap.id Plane) V_plane x
  rw [DTLFormula.ofUnimodal_neg, DTLFormula.topSatisfies_neg] at hxsat
  exact hxsat hval

/-- **Erratum counterexample for `(dns2)` and `Lemma \ref{old}` (`DTLR2.tex:261–262, 353–365`,
`arXiv:2611.12499`)**: with literal `Metric.infDist x B.toSet < ε` (`IsDenseSeq`) instead of
`B.toSet ⊆ Metric.ball x ε` (`IsStrongDenseSeq`), `dotOmega` can fail to be open. Taking `W = Bool`
with universal preorder `R _ _ := True` and packing small balls only outside `B_{1/2}(0)` gives a
valid `IsDenseSeq` whose map `dotOmega` is constant `true` on `B_{1/2}(0)`, hence not open. -/
theorem erratum_epsDense_not_open :
    ∃ (W : Type) (R : W → W → Prop) (_ : IsPreorder W R) (lim : (ℕ → W) → W)
      (Θ : ℕ → OpenBallTree) (ω : OpenBall → W) (h : IsDenseSeq R Θ ω),
      HasLimitMap R lim ∧
      ¬ @IsOpenMap (treeUnion Θ h.mono h.root_eq h.finite_zero
        (fun m ↦ (h.dense_step m).1) (fun m ↦ (h.dense_step m).2.2)).root.toSet W
        _ (KripkeFrame.alexandrovTopology R)
        (dotOmega lim (treeUnion Θ h.mono h.root_eq h.finite_zero
          (fun m ↦ (h.dense_step m).1) (fun m ↦ (h.dense_step m).2.2)) ω) := by
  classical
  let R : Bool → Bool → Prop := fun _ _ ↦ True
  let hpre : IsPreorder Bool R :=
    { refl := fun _ ↦ trivial, trans := fun _ _ _ _ _ ↦ trivial }
  let lim : (ℕ → Bool) → Bool := fun s ↦ s 0
  have hlim : HasLimitMap R lim :=
    fun _ _ ↦ ⟨⟨0, rfl⟩, fun _ ↦ trivial, 0, fun _ _ ↦ trivial⟩
  let B_root : OpenBall := ⟨mkPlane 0 0, 1, one_pos⟩
  let B_sub : OpenBall := ⟨mkPlane 0 0, 1 / 2, by norm_num⟩
  let ω : OpenBall → Bool := fun B ↦ if B = B_root then false else true
  have hsub_ne_root : B_sub ≠ B_root := fun h ↦ by
    have hr := congrArg OpenBall.radius h
    norm_num [B_sub, B_root] at hr
  have hsub_ss : B_sub.toSet ⊆ B_root.toSet := fun x hx ↦ by
    have hx' : dist x B_sub.center < B_sub.radius := OpenBall.mem_toSet.mp hx
    exact OpenBall.mem_toSet.mpr (lt_trans hx' (by norm_num [B_sub, B_root]))
  let Θ₀ : OpenBallTree :=
    { balls := {B_root, B_sub}
      root := B_root
      root_mem := Set.mem_insert _ _
      subset_root B hB := by
        rcases hB with rfl | hB
        · exact Set.Subset.rfl
        · rw [Set.mem_singleton_iff.mp hB]; exact hsub_ss
      disjoint_frontier B₁ h1 B₂ h2 hinter := by
        obtain ⟨z, hz1, hz2⟩ := hinter
        rw [OpenBall.frontier_toSet, Metric.mem_sphere] at hz1 hz2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · rfl
        · rw [Set.mem_singleton_iff.mp h2] at hz2; norm_num [B_root, B_sub] at hz1 hz2; linarith
        · rw [Set.mem_singleton_iff.mp h1] at hz1; norm_num [B_root, B_sub] at hz1 hz2; linarith
        · rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2]
      finite_diam_ge _ _ := ((Set.finite_singleton B_sub).insert B_root).subset (fun _ h ↦ h.1) }
  let Inv (Θ : OpenBallTree) : Prop :=
    Θ.balls.Finite ∧ Θ.root = B_root ∧ B_sub ∈ Θ.balls ∧
    ∀ B ∈ Θ.balls, B = B_root ∨ B = B_sub ∨ Disjoint B.toSet B_sub.toSet
  have hInv0 : Inv Θ₀ := ⟨(Set.finite_singleton B_sub).insert B_root, rfl,
    Set.mem_insert_of_mem _ rfl, fun B hB ↦ by
      rcases hB with rfl | hB
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Set.mem_singleton_iff.mp hB))⟩
  let step (m : ℕ) (s : {Θ : OpenBallTree // Inv Θ}) :
      { s' : {Θ : OpenBallTree // Inv Θ} //
        s.1.balls ⊆ s'.1.balls ∧ IsEpsDense R s.1 s'.1 ω ((1 / 2 : ℝ) ^ m) } := by
    let ε : ℝ := (1 / 2 : ℝ) ^ (m + 2)
    have hε : 0 < ε := by positivity
    let GridFin : Finset (Set Plane) :=
      (epsGrid_finite hε s.1 s.2.1).toFinset.filter (fun C ↦ Disjoint C B_sub.toSet)
    let pick (C : {C : Set Plane // C ∈ GridFin}) :
        { B : OpenBall // Metric.closedBall B.center (2 * B.radius) ⊆ C.1 } :=
      let hC := (epsGrid_finite hε s.1 s.2.1).mem_toFinset.mp (Finset.mem_filter.mp C.2).1
      let h := exists_disjoint_closedBalls_in_open C.1
        (isOpen_mem_epsGrid (isOpen_treeInterior s.2.1) hC)
        (isConnected_mem_epsGrid hC).nonempty 1
      ⟨h.choose 0, h.choose_spec.1 0⟩
    let newBalls : Finset OpenBall := Finset.univ.image (fun C ↦ (pick C).1)
    have hGrid_disj : ∀ C₁ C₂, C₁ ∈ epsGrid ε s.1.treeInterior →
        C₂ ∈ epsGrid ε s.1.treeInterior → C₁ ≠ C₂ → Disjoint C₁ C₂ := by
      rintro C₁ C₂ ⟨p₁, _, rfl⟩ ⟨p₂, _, rfl⟩ hne
      rw [Set.disjoint_left]; intro z hz1 hz2
      exact hne ((connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm)
    have hB_cb : ∀ C : {C : Set Plane // C ∈ GridFin},
        closure (pick C).1.toSet ⊆ C.1 := fun C ↦ by
      rw [(pick C).1.closure_toSet]
      exact (Metric.closedBall_subset_closedBall (by linarith [(pick C).1.radius_pos])).trans
        (pick C).2
    let Θ' : OpenBallTree :=
      { balls := s.1.balls ∪ (newBalls : Set OpenBall)
        root := s.1.root
        root_mem := Or.inl s.1.root_mem
        subset_root := by
          rintro B (hB | hB)
          · exact s.1.subset_root B hB
          · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
            have hC := (epsGrid_finite hε s.1 s.2.1).mem_toFinset.mp (Finset.mem_filter.mp C.2).1
            exact subset_closure.trans ((hB_cb C).trans ((mem_epsGrid_subset_left hC).trans
              s.1.treeInterior_subset_root))
        disjoint_frontier := by
          rintro B₁ (h1 | h1) B₂ (h2 | h2) ⟨z, hz1, hz2⟩
          · exact s.1.disjoint_frontier B₁ h1 B₂ h2 ⟨z, hz1, hz2⟩
          · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
            have hC := (epsGrid_finite hε s.1 s.2.1).mem_toFinset.mp (Finset.mem_filter.mp C.2).1
            exact False.elim ((mem_epsGrid_subset_left hC (hB_cb C
              (frontier_subset_closure hz2))).2 (Set.mem_biUnion h1 hz1))
          · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
            have hC := (epsGrid_finite hε s.1 s.2.1).mem_toFinset.mp (Finset.mem_filter.mp C.2).1
            exact False.elim ((mem_epsGrid_subset_left hC (hB_cb C
              (frontier_subset_closure hz1))).2 (Set.mem_biUnion h2 hz2))
          · obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
            obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
            have hCeq : C₁ = C₂ := by
              by_contra hne
              have hC₁ := (epsGrid_finite hε s.1 s.2.1).mem_toFinset.mp
                (Finset.mem_filter.mp C₁.2).1
              have hC₂ := (epsGrid_finite hε s.1 s.2.1).mem_toFinset.mp
                (Finset.mem_filter.mp C₂.2).1
              exact Set.disjoint_left.mp (hGrid_disj C₁.1 C₂.1 hC₁ hC₂
                (fun h ↦ hne (Subtype.ext h)))
                (hB_cb C₁ (frontier_subset_closure hz1))
                (hB_cb C₂ (frontier_subset_closure hz2))
            subst hCeq; rfl
        finite_diam_ge _ _ := (s.2.1.union newBalls.finite_toSet).subset (Set.sep_subset _ _) }
    have hInv' : Inv Θ' := by
      refine ⟨s.2.1.union newBalls.finite_toSet, s.2.2.1, Or.inl s.2.2.2.1, ?_⟩
      rintro B (hB | hB)
      · exact s.2.2.2.2 B hB
      · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
        exact Or.inr (Or.inr (Set.disjoint_of_subset_left
          (subset_closure.trans (hB_cb C)) (Finset.mem_filter.mp C.2).2))
    refine ⟨⟨Θ', hInv'⟩, Set.subset_union_left, hInv'.1, fun hfin' x hx _ w _ ↦ ?_, fun B hB ↦ ?_⟩
    · cases w
      · refine ⟨B_root, Or.inl (s.2.2.1 ▸ s.1.root_mem), by simp [ω], ?_⟩
        rw [Metric.infDist_zero_of_mem (s.2.2.1 ▸ hx)]; positivity
      · by_cases hxcl : x ∈ closure B_sub.toSet
        · refine ⟨B_sub, Or.inl s.2.2.2.1, by simp [ω, hsub_ne_root], ?_⟩
          have hzero : Metric.infDist x B_sub.toSet = 0 := by
            refine le_antisymm ?_ Metric.infDist_nonneg
            refine le_of_forall_pos_le_add fun η hη ↦ ?_
            obtain ⟨y, hyB, hyd⟩ := Metric.mem_closure_iff.mp hxcl η hη
            exact (Metric.infDist_le_dist_of_mem hyB).trans (by rw [zero_add]; exact hyd.le)
          rw [hzero]; positivity
        · obtain ⟨C, hC, hxC, _⟩ := exists_epsGrid_closure_mem_of_finite lim s.2.1 ω hε hx
          have hDisjC : Disjoint C B_sub.toSet := by
            by_contra hnot
            obtain ⟨y, hyC, hyB⟩ := Set.not_disjoint_iff.mp hnot
            have hCov : C ⊆ B_sub.toSet ∪ (closure B_sub.toSet)ᶜ := fun z hzC ↦ by
              by_cases hzB : z ∈ B_sub.toSet
              · exact Or.inl hzB
              · exact Or.inr fun hcl ↦ (mem_epsGrid_subset_left hC hzC).2
                  (Set.mem_biUnion s.2.2.2.1 ⟨hcl, fun hi ↦
                    hzB (B_sub.isOpen_toSet.interior_eq ▸ hi)⟩)
            have hC_sub : C ⊆ B_sub.toSet :=
              (isConnected_mem_epsGrid hC).isPreconnected.subset_left_of_subset_union
                B_sub.isOpen_toSet isClosed_closure.isOpen_compl
                (Set.disjoint_left.mpr fun _ hzB hnc ↦ hnc (subset_closure hzB))
                hCov ⟨y, hyC, hyB⟩
            exact hxcl (closure_mono hC_sub hxC)
          let Cs : {C : Set Plane // C ∈ GridFin} :=
            ⟨C, Finset.mem_filter.mpr ⟨(epsGrid_finite hε s.1 s.2.1).mem_toFinset.mpr hC, hDisjC⟩⟩
          have hBmem : (pick Cs).1 ∈ Θ'.balls :=
            Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Cs, Finset.mem_univ _, rfl⟩))
          have hBne : (pick Cs).1 ≠ B_root := fun hEq ↦ by
            have h0 : mkPlane 0 0 ∈ B_sub.toSet := by rw [OpenBall.mem_toSet]; simp [B_sub]
            have h0r : mkPlane 0 0 ∈ (pick Cs).1.toSet := by
              rw [hEq, OpenBall.mem_toSet]; simp [B_root]
            exact Set.disjoint_left.mp hDisjC (hB_cb Cs (subset_closure h0r)) h0
          have hc_mem : (pick Cs).1.center ∈ C :=
            hB_cb Cs (subset_closure (pick Cs).1.center_mem_toSet)
          have hdist_lt : dist x (pick Cs).1.center < (1 / 2 : ℝ) ^ m := by
            have hball := Metric.mem_ball.mp (epsGrid_subset_ball_two_mul hε hC hxC hc_mem)
            rw [dist_comm] at hball
            have h2ε : 2 * ε ≤ (1 / 2 : ℝ) ^ m := by
              dsimp only [ε]; rw [show (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ m * (1 / 4) by ring]
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
            exact lt_of_lt_of_le hball h2ε
          exact ⟨(pick Cs).1, hBmem, by simp [ω, hBne],
            (Metric.infDist_le_dist_of_mem (pick Cs).1.center_mem_toSet).trans_lt hdist_lt⟩
    · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hB.1.resolve_left hB.2))
      have hC := (epsGrid_finite hε s.1 s.2.1).mem_toFinset.mp (Finset.mem_filter.mp C.2).1
      obtain ⟨p, hp, hC_eq⟩ := hC
      obtain ⟨n, k, _, hEq⟩ := mem_epsGrid_eq_component_box hε hp
      have hB_box : (pick C).1.toSet ⊆ gridBox ε n k :=
        (subset_closure.trans (hB_cb C)).trans (by
          rw [← hC_eq, hEq]; exact (connectedComponentIn_subset _ p).trans Set.inter_subset_right)
      let q₁ := (pick C).1.center + ((pick C).1.radius / 2) • mkPlane 1 0
      let q₂ := (pick C).1.center - ((pick C).1.radius / 2) • mkPlane 1 0
      have hq1_mem : q₁ ∈ (pick C).1.toSet := by
        rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mkPlane_one_zero,
          mul_one, Real.norm_eq_abs, abs_of_pos (half_pos (pick C).1.radius_pos)]
        linarith [(pick C).1.radius_pos]
      have hq2_mem : q₂ ∈ (pick C).1.toSet := by
        rw [OpenBall.mem_toSet, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs,
          abs_of_pos (half_pos (pick C).1.radius_pos)]
        linarith [(pick C).1.radius_pos]
      have hq1 := hB_box hq1_mem; have hq2 := hB_box hq2_mem
      have hdiff : q₁ 0 - q₂ 0 = (pick C).1.radius := by simp [q₁, q₂]
      have hrad_lt : (pick C).1.radius < ε := by linarith [hq1.1, hq1.2.1, hq2.1, hq2.2.1, hdiff]
      rw [OpenBall.diam_def]
      calc 2 * (pick C).1.radius < 2 * ε := by linarith
        _ ≤ (1 / 2 : ℝ) ^ m := by
          dsimp only [ε]; rw [show (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ m * (1 / 4) by ring]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  let seq : ℕ → {Θ : OpenBallTree // Inv Θ} := Nat.rec ⟨Θ₀, hInv0⟩ fun m s ↦ (step m s).1
  let Θ : ℕ → OpenBallTree := fun m ↦ (seq m).1
  have hdense : IsDenseSeq R Θ ω :=
    ⟨fun m ↦ (step m (seq m)).2.1, fun m ↦ (seq m).2.2.1, hInv0.1,
      fun m ↦ (step m (seq m)).2.2, fun _ _ _ _ _ ↦ trivial⟩
  refine ⟨Bool, R, hpre, lim, Θ, ω, hdense, hlim, fun hopen ↦ ?_⟩
  let treeU := treeUnion Θ hdense.mono hdense.root_eq hdense.finite_zero
    (fun m ↦ (hdense.dense_step m).1) (fun m ↦ (hdense.dense_step m).2.2)
  let U_sub : Set treeU.root.toSet := {z : treeU.root.toSet | z.1 ∈ B_sub.toSet}
  have hU_open : IsOpen U_sub := B_sub.isOpen_toSet.preimage continuous_subtype_val
  have hU_map := hopen U_sub hU_open
  rw [KripkeFrame.isOpen_alexandrovTopology_iff] at hU_map
  have h0_mem : mkPlane 0 0 ∈ treeU.root.toSet := by
    rw [OpenBall.mem_toSet]
    change dist (mkPlane 0 0) B_root.center < B_root.radius
    simp [B_root]
  have h0_sub : (⟨mkPlane 0 0, h0_mem⟩ : treeU.root.toSet) ∈ U_sub := by
    change mkPlane 0 0 ∈ B_sub.toSet; rw [OpenBall.mem_toSet]; simp [B_sub]
  have h_const : ∀ z ∈ U_sub, dotOmega lim treeU ω z = true := fun z hz ↦ by
    have hanc : treeU.ancestors z.1 = {B_root, B_sub} := by
      ext B; constructor
      · rintro ⟨hB, hzB⟩
        obtain ⟨m, hm⟩ := mem_treeUnion_iff.mp hB
        rcases (seq m).2.2.2.2 B hm with rfl | rfl | hdisj
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl
        · exact absurd hzB (Set.disjoint_right.mp hdisj hz)
      · rintro (rfl | hB)
        · exact ⟨mem_treeUnion_iff.mpr ⟨0, Set.mem_insert _ _⟩, z.2⟩
        · rw [Set.mem_singleton_iff.mp hB]
          exact ⟨mem_treeUnion_iff.mpr ⟨0, Set.mem_insert_of_mem _ rfl⟩, hz⟩
    have hzdom : z.1 ∈ treeU.dom :=
      ⟨z.2, by rw [hanc]; exact (Set.finite_singleton B_sub).insert B_root⟩
    have hmin : treeU.minBall z.1 hzdom = B_sub := by
      refine treeU.minBall_eq_of_subset_and_mem hzdom
        ⟨mem_treeUnion_iff.mpr ⟨0, Set.mem_insert_of_mem _ rfl⟩, hz⟩ fun B' hB' ↦ ?_
      rw [hanc] at hB'
      rcases hB' with rfl | hB'
      · exact hsub_ss
      · rw [Set.mem_singleton_iff.mp hB']
    rw [dotOmega_of_dom lim treeU ω hzdom, hmin]
    simp [ω, hsub_ne_root]
  have htrue_mem : true ∈ dotOmega lim treeU ω '' U_sub :=
    ⟨⟨mkPlane 0 0, h0_mem⟩, h0_sub, h_const _ h0_sub⟩
  obtain ⟨z, hzU, hz_false⟩ := @hU_map true false htrue_mem trivial
  have htf := (h_const z hzU).symm.trans hz_false
  cases htf

end OpennessAndS4

end Papers.arxiv_2611_12499
