module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Harding and Ilya Shapirovsky, "On Modal Logics of Connectedness in Metric Spaces",
arXiv:2606.31880, https://arxiv.org/abs/2606.31880, EPTCS 447 (2026), pp. 484-499,
doi:10.4204/EPTCS.447.27. Original paper copyright (c) 2026 John Harding and Ilya Shapirovsky,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_31880.CpMorphism
public import Papers.arxiv_2606_31880.MetricLogics
public import Papers.arxiv_2606_31880.MetricRealization
public import Papers.arxiv_2606_31880.Quasiparks

/-!
# Connected Compact Metric Realization of Suitable Quasipark Frames (`arXiv:2606.31880`)

Formalization of the connected compact disk-and-handle subspace `X ⊆ ℝ³` and jump-altered metric
`(X, d_J)` for any nonempty suitable quasipark frame `(W, ≤, S)` from John Harding and Ilya
Shapirovsky, *On Modal Logics of Connectedness in Metric Spaces* (`arXiv:2606.31880`):

- **Geometric disks and handles in `EuclideanSpace ℝ (Fin 3)`**: `MetricModalLogic.diskCenter`,
  `MetricModalLogic.disk`, `MetricModalLogic.handle`, with compactness, connectedness,
  density-in-itself, and pairwise disjointness.
- **Disk-handle realization of a nonempty quasipark**: `MetricModalLogic.diskHandleSet`,
  `MetricModalLogic.diskHandleMap`, `MetricModalLogic.disk_handle_connected_compact_cpMorphism`,
  and `MetricModalLogic.neighbours_properties`.
- **Jump-metric alteration**: `MetricModalLogic.deltaPt`, `MetricModalLogic.handleEndpoints`,
  `MetricModalLogic.repPt`, `MetricModalLogic.deltaRep`, `MetricModalLogic.deltaF`,
  `MetricModalLogic.jumpEdge`, `MetricModalLogic.jumpLen`, `MetricModalLogic.jumpMetric`,
  `MetricModalLogic.jumpMetric_connected`, `MetricModalLogic.jumpMetric_compact`,
  `MetricModalLogic.jumpMetric_cpMorphism`, `MetricModalLogic.jumpMetric_pMorphism`, and
  `MetricModalLogic.exists_connected_compact_metricSpace_of_suitableFrame`.

## Main declarations

- `MetricModalLogic.diskCenter`, `MetricModalLogic.disk`, `MetricModalLogic.handle`,
  `MetricModalLogic.quasiparkClusterCount`, `MetricModalLogic.quasiparkClusterRep`,
  `MetricModalLogic.quasiparkBridge`, `MetricModalLogic.quasiparkDecomp_spec`.
- `MetricModalLogic.diskCpMap`, `MetricModalLogic.handleLeftEndpoint`,
  `MetricModalLogic.handleRightEndpoint`, `MetricModalLogic.handleCpMap`,
  `MetricModalLogic.diskHandleSet`, `MetricModalLogic.diskHandleMap`.
- `MetricModalLogic.disk_handle_connected_compact_cpMorphism`,
  `MetricModalLogic.neighbours_properties`.
- `MetricModalLogic.deltaPt`, `MetricModalLogic.handleEndpoints`, `MetricModalLogic.repPt`,
  `MetricModalLogic.deltaRep`, `MetricModalLogic.deltaF`, `MetricModalLogic.jumpEdge`,
  `MetricModalLogic.jumpLen`, `MetricModalLogic.jumpMetric`.
- `MetricModalLogic.jumpMetric_connected`, `MetricModalLogic.jumpMetric_compact`,
  `MetricModalLogic.jumpMetric_cpMorphism`, `MetricModalLogic.jumpMetric_pMorphism`,
  `MetricModalLogic.exists_connected_compact_metricSpace_of_suitableFrame`.

## Source correspondence

- `sections/4-5-MetrComp.tex`:
  - `\label{sub:spaceX}` (lines 338–504): `MetricModalLogic.diskCenter`, `MetricModalLogic.disk`,
    `MetricModalLogic.handle`, `MetricModalLogic.diskHandleSet`, `MetricModalLogic.diskHandleMap`.
  - `\label{prop:cpmorphBasic}` (lines 506–511), `\label{prop:neighbours}` (lines 527–545):
    `MetricModalLogic.disk_handle_connected_compact_cpMorphism`,
    `MetricModalLogic.neighbours_properties`.
  - `\label{sub:spaceJ}` (lines 553–625), `\label{prop:jump-p-morph}` (lines 627–673):
    `MetricModalLogic.deltaPt`, `MetricModalLogic.repPt`, `MetricModalLogic.deltaRep`,
    `MetricModalLogic.deltaF`, `MetricModalLogic.jumpEdge`, `MetricModalLogic.jumpLen`,
    `MetricModalLogic.jumpMetric`, `MetricModalLogic.jumpMetric_connected`,
    `MetricModalLogic.jumpMetric_compact`, `MetricModalLogic.jumpMetric_cpMorphism`,
    `MetricModalLogic.jumpMetric_pMorphism`,
    `MetricModalLogic.exists_connected_compact_metricSpace_of_suitableFrame`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MetricModalLogic

/-! ### Disks and Handles in `ℝ³` -/

section DisksAndHandles

/-- Center `(L * (i + 1), 0, 0)` of the `i`-th closed disk in `ℝ³`. -/
def diskCenter (L : ℝ) (i : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![L * ((i : ℝ) + 1), 0, 0]

/-- Definitional unfolding of `MetricModalLogic.diskCenter`. -/
theorem diskCenter_def (L : ℝ) (i : ℕ) :
    diskCenter L i = WithLp.toLp 2 ![L * ((i : ℝ) + 1), 0, 0] := rfl

/-- Zeroth coordinate of `MetricModalLogic.diskCenter`. -/
@[simp, grind =] theorem diskCenter_apply_zero (L : ℝ) (i : ℕ) :
    diskCenter L i 0 = L * ((i : ℝ) + 1) := rfl

/-- First coordinate of `MetricModalLogic.diskCenter`. -/
@[simp, grind =] theorem diskCenter_apply_one (L : ℝ) (i : ℕ) : diskCenter L i 1 = 0 := rfl

/-- Second coordinate of `MetricModalLogic.diskCenter`. -/
@[simp, grind =] theorem diskCenter_apply_two (L : ℝ) (i : ℕ) : diskCenter L i 2 = 0 := rfl

/-- Closed disk of radius `1 / L` centered at `(L * (i + 1), 0, 0)` in `x₀ = L * (i + 1)`. -/
def disk (L : ℝ) (i : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 = L * ((i : ℝ) + 1) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ (1 / L) ^ 2}

/-- Definitional unfolding of `MetricModalLogic.disk`. -/
theorem disk_def (L : ℝ) (i : ℕ) :
    disk L i = {p | p 0 = L * ((i : ℝ) + 1) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ (1 / L) ^ 2} := rfl

/-- Membership characterization for `MetricModalLogic.disk`. -/
@[simp, grind =]
theorem mem_disk {L : ℝ} {i : ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ disk L i ↔ p 0 = L * ((i : ℝ) + 1) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ (1 / L) ^ 2 :=
  Iff.rfl

/-- Characterization of `MetricModalLogic.disk` as the intersection of a closed ball and a
coordinate hyperplane. -/
theorem disk_eq_closedBall_inter {L : ℝ} (hL : 0 < L) (i : ℕ) :
    disk L i = Metric.closedBall (diskCenter L i) (1 / L) ∩ {p | p 0 = L * ((i : ℝ) + 1)} := by
  ext p
  simp only [mem_disk, Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_ofPred_eq]
  have h1L : 0 ≤ 1 / L := div_nonneg zero_le_one hL.le
  have hsq_eq : ∀ hp0 : p 0 = L * ((i : ℝ) + 1),
      dist p (diskCenter L i) ^ 2 = p 1 ^ 2 + p 2 ^ 2 := fun hp0 ↦ by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs, diskCenter_apply_zero, diskCenter_apply_one,
      diskCenter_apply_two, sub_zero, hp0, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
  refine ⟨fun ⟨hp0, hrad⟩ ↦ ⟨?_, hp0⟩, fun ⟨hball, hp0⟩ ↦ ⟨hp0, ?_⟩⟩
  · rw [← sq_le_sq₀ dist_nonneg h1L, hsq_eq hp0]; exact hrad
  · rw [← hsq_eq hp0]; exact (sq_le_sq₀ dist_nonneg h1L).mpr hball

/-- The center of `MetricModalLogic.disk` belongs to the disk. -/
theorem diskCenter_mem_disk (L : ℝ) (i : ℕ) : diskCenter L i ∈ disk L i := by
  simp only [mem_disk, diskCenter_apply_zero, diskCenter_apply_one, diskCenter_apply_two,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, true_and]
  exact sq_nonneg (1 / L)

/-- Every disk is nonempty. -/
theorem disk_nonempty (L : ℝ) (i : ℕ) : (disk L i).Nonempty :=
  ⟨diskCenter L i, diskCenter_mem_disk L i⟩

/-- Every disk is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_disk (L : ℝ) (i : ℕ) : IsClosed (disk L i) :=
  (isClosed_eq (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0) continuous_const).inter
    (isClosed_le (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).pow 2).add
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).pow 2)) continuous_const)

/-- Every disk with `0 < L` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_disk {L : ℝ} (hL : 0 < L) (i : ℕ) : IsCompact (disk L i) := by
  rw [disk_eq_closedBall_inter hL i]
  exact (isCompact_closedBall (diskCenter L i) (1 / L)).inter_right
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0) continuous_const)

/-- Every disk with `0 < L` is connected. -/
theorem isConnected_disk {L : ℝ} (hL : 0 < L) (i : ℕ) : IsConnected (disk L i) := by
  refine Convex.isConnected ?_ (disk_nonempty L i)
  rw [disk_eq_closedBall_inter hL i]
  refine (convex_closedBall (diskCenter L i) (1 / L)).inter fun p hp q hq a b _ _ hab ↦ ?_
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  rw [hp, hq, ← add_mul, hab, one_mul]

/-- Every disk subtype with `0 < L` is a connected topological space. -/
theorem connectedSpace_disk {L : ℝ} (hL : 0 < L) (i : ℕ) :
    ConnectedSpace {p : EuclideanSpace ℝ (Fin 3) // p ∈ disk L i} :=
  isConnected_iff_connectedSpace.mp (isConnected_disk hL i)

/-- Every disk subtype with `0 < L` is dense-in-itself. -/
theorem isDenseInItself_disk {L : ℝ} (hL : 0 < L) (i : ℕ) :
    IsDenseInItself {p : EuclideanSpace ℝ (Fin 3) // p ∈ disk L i} := by
  have : ConnectedSpace {p : EuclideanSpace ℝ (Fin 3) // p ∈ disk L i} :=
    connectedSpace_disk hL i
  have : Nontrivial {p : EuclideanSpace ℝ (Fin 3) // p ∈ disk L i} := by
    let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![L * ((i : ℝ) + 1), 1 / L, 0]
    have hq : q ∈ disk L i := by
      simp only [mem_disk, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, le_refl, and_self]
    refine ⟨⟨⟨diskCenter L i, diskCenter_mem_disk L i⟩, ⟨q, hq⟩, fun h ↦ ?_⟩⟩
    have h1 : (diskCenter L i) 1 = q 1 := congrArg (fun x : {p // p ∈ disk L i} ↦ x.1 1) h
    simp only [diskCenter_apply_one, q, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact (one_div_pos.mpr hL).ne h1
  exact (isDenseInItself_iff_nontrivial _).mpr inferInstance

/-- Distinct disks with `0 < L` are disjoint. -/
theorem disjoint_disk {L : ℝ} (hL : 0 < L) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (disk L i) (disk L j) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  rw [mem_disk] at hpi hpj
  exact hij (Nat.cast_injective (add_right_cancel
    (mul_left_cancel₀ hL.ne' (hpi.1.symm.trans hpj.1))))

/-- Open line-segment handle connecting two points `y` and `z` in `ℝ³`. -/
def handle (y z : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  openSegment ℝ y z

/-- Definitional unfolding of `MetricModalLogic.handle`. -/
theorem handle_def (y z : EuclideanSpace ℝ (Fin 3)) : handle y z = openSegment ℝ y z := rfl

/-- Membership characterization for `MetricModalLogic.handle`. -/
@[simp, grind =]
theorem mem_handle {y z p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ handle y z ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • y + t • z = p := by
  rw [handle_def, openSegment_eq_image, Set.mem_image]

/-- Every open handle is contained in the corresponding closed segment. -/
theorem handle_subset_segment (y z : EuclideanSpace ℝ (Fin 3)) :
    handle y z ⊆ segment ℝ y z := by
  rw [handle_def]; exact openSegment_subset_segment ℝ y z

private lemma continuous_lineCombo (y z : EuclideanSpace ℝ (Fin 3)) :
    Continuous fun t : ℝ ↦ (1 - t) • y + t • z :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private lemma isCompact_segment (y z : EuclideanSpace ℝ (Fin 3)) : IsCompact (segment ℝ y z) := by
  rw [segment_eq_image]; exact isCompact_Icc.image (continuous_lineCombo y z)

private lemma isClosed_segment (y z : EuclideanSpace ℝ (Fin 3)) : IsClosed (segment ℝ y z) :=
  (isCompact_segment y z).isClosed

private lemma isConnected_segment (y z : EuclideanSpace ℝ (Fin 3)) :
    IsConnected (segment ℝ y z) := by
  rw [segment_eq_image]
  exact (isConnected_Icc zero_le_one).image _ (continuous_lineCombo y z).continuousOn

/-- Every open handle in `ℝ³` is connected. -/
theorem isConnected_handle (y z : EuclideanSpace ℝ (Fin 3)) : IsConnected (handle y z) := by
  rw [handle_def, openSegment_eq_image]
  exact (isConnected_Ioo zero_lt_one).image _ (continuous_lineCombo y z).continuousOn

/-- Every handle subtype is a connected topological space. -/
theorem connectedSpace_handle (y z : EuclideanSpace ℝ (Fin 3)) :
    ConnectedSpace {p : EuclideanSpace ℝ (Fin 3) // p ∈ handle y z} :=
  isConnected_iff_connectedSpace.mp (isConnected_handle y z)

/-- When its endpoints are distinct, a handle subtype is dense-in-itself. -/
theorem isDenseInItself_handle_of_ne {y z : EuclideanSpace ℝ (Fin 3)} (hyz : y ≠ z) :
    IsDenseInItself {p : EuclideanSpace ℝ (Fin 3) // p ∈ handle y z} := by
  have : ConnectedSpace {p : EuclideanSpace ℝ (Fin 3) // p ∈ handle y z} :=
    connectedSpace_handle y z
  have : Nontrivial {p : EuclideanSpace ℝ (Fin 3) // p ∈ handle y z} := by
    let p₁ : EuclideanSpace ℝ (Fin 3) := (1 - (1 / 3 : ℝ)) • y + (1 / 3 : ℝ) • z
    let p₂ : EuclideanSpace ℝ (Fin 3) := (1 - (2 / 3 : ℝ)) • y + (2 / 3 : ℝ) • z
    refine ⟨⟨⟨p₁, mem_handle.mpr ⟨1 / 3, ⟨by norm_num, by norm_num⟩, rfl⟩⟩,
      ⟨p₂, mem_handle.mpr ⟨2 / 3, ⟨by norm_num, by norm_num⟩, rfl⟩⟩, fun h ↦ hyz ?_⟩⟩
    refine PiLp.ext fun i ↦ ?_
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) (congrArg Subtype.val h)
    dsimp only [p₁, p₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    linarith
  exact (isDenseInItself_iff_nontrivial _).mpr inferInstance

/-- Any point on a handle between `disk L k` and `disk L (k + 1)` has zeroth coordinate strictly
between `L * (k + 1)` and `L * (k + 2)`. -/
theorem handle_coord_zero_bounds {L : ℝ} (hL : 0 < L) {k : ℕ}
    {y z p : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ disk L k) (hz : z ∈ disk L (k + 1)) (hp : p ∈ handle y z) :
    L * ((k : ℝ) + 1) < p 0 ∧ p 0 < L * ((k : ℝ) + 2) := by
  rw [mem_disk] at hy hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_handle.mp hp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy.1, hz.1, Nat.cast_add, Nat.cast_one]
  constructor <;> nlinarith

/-- Every disk is disjoint from every handle joining adjacent disks. -/
theorem disjoint_disk_handle {L : ℝ} (hL : 0 < L) {i k : ℕ}
    {y z : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ disk L k) (hz : z ∈ disk L (k + 1)) :
    Disjoint (disk L i) (handle y z) := by
  rw [Set.disjoint_left]
  intro p hpi hph
  obtain ⟨hlt1, hlt2⟩ := handle_coord_zero_bounds hL hy hz hph
  rw [mem_disk] at hpi
  rw [hpi.1] at hlt1 hlt2
  have h1 : k < i := by
    exact_mod_cast (by linarith [lt_of_mul_lt_mul_left hlt1 hL.le] : (k : ℝ) < i)
  have h2 : i < k + 1 := by
    exact_mod_cast (by linarith [lt_of_mul_lt_mul_left hlt2 hL.le] : (i : ℝ) < (k : ℝ) + 1)
  omega

/-- Handles connecting distinct adjacent disk pairs are disjoint. -/
theorem disjoint_handle_handle {L : ℝ} (hL : 0 < L) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂)
    {y₁ z₁ y₂ z₂ : EuclideanSpace ℝ (Fin 3)}
    (hy₁ : y₁ ∈ disk L k₁) (hz₁ : z₁ ∈ disk L (k₁ + 1))
    (hy₂ : y₂ ∈ disk L k₂) (hz₂ : z₂ ∈ disk L (k₂ + 1)) :
    Disjoint (handle y₁ z₁) (handle y₂ z₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨h₁a, h₁b⟩ := handle_coord_zero_bounds hL hy₁ hz₁ hp₁
  obtain ⟨h₂a, h₂b⟩ := handle_coord_zero_bounds hL hy₂ hz₂ hp₂
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hle : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hlt
    linarith [mul_le_mul_of_nonneg_left hle hL.le]
  · have hle : (k₂ : ℝ) + 2 ≤ (k₁ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hgt
    linarith [mul_le_mul_of_nonneg_left hle hL.le]

end DisksAndHandles

private lemma mem_closure_of_continuous_inclusion {X Y W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (ι : Y → X) (hcont : Continuous ι) (f : X → W) (h : Y → W)
    (hcomp : ∀ y : Y, f (ι y) = h y) {y₀ : Y} {a : W} (hy₀ : y₀ ∈ closure (h ⁻¹' {a})) :
    ι y₀ ∈ closure (f ⁻¹' {a}) := by
  rw [mem_closure_iff] at hy₀ ⊢
  intro U hU hιU
  obtain ⟨y, hyU, hya⟩ := hy₀ (ι ⁻¹' U) (hU.preimage hcont) hιU
  exact ⟨ι y, hyU, by rw [Set.mem_preimage, Set.mem_singleton_iff, hcomp y]; exact hya⟩

/-! ### Quasipark Decomposition Extraction and Disk-Handle Maps (`sub:spaceX`) -/

section QuasiparkDecomposition

variable {W : Type*} [Preorder W] [Nonempty W] (hQ : IsQuasipark W)

/-- Number of minimal clusters `n > 0` in the chosen quasipark decomposition of `W`. -/
noncomputable def quasiparkClusterCount : ℕ := hQ.decomposition.choose

/-- Definitional unfolding of `MetricModalLogic.quasiparkClusterCount`. -/
theorem quasiparkClusterCount_def : quasiparkClusterCount hQ = hQ.decomposition.choose := rfl

/-- Minimal cluster representatives `r : Fin n → W` in the quasipark decomposition. -/
noncomputable def quasiparkClusterRep : Fin (quasiparkClusterCount hQ) → W :=
  hQ.decomposition.choose_spec.choose_spec.choose

/-- Definitional unfolding of `MetricModalLogic.quasiparkClusterRep`. -/
theorem quasiparkClusterRep_def :
    quasiparkClusterRep hQ = hQ.decomposition.choose_spec.choose_spec.choose := rfl

/-- Bridge elements `d : Fin (n - 1) → W` generating intersections of adjacent cluster upsets. -/
noncomputable def quasiparkBridge : Fin (quasiparkClusterCount hQ - 1) → W :=
  hQ.decomposition.choose_spec.choose_spec.choose_spec.choose

/-- Definitional unfolding of `MetricModalLogic.quasiparkBridge`. -/
theorem quasiparkBridge_def :
    quasiparkBridge hQ = hQ.decomposition.choose_spec.choose_spec.choose_spec.choose := rfl

/-- Full specification of the chosen quasipark decomposition of `W`. -/
theorem quasiparkDecomp_spec :
    0 < quasiparkClusterCount hQ ∧
      (∀ x : W, ∃ i : Fin (quasiparkClusterCount hQ), x ∈ Set.Ici (quasiparkClusterRep hQ i)) ∧
      (∀ i : Fin (quasiparkClusterCount hQ),
        IsQuasitree {x : W // x ∈ Set.Ici (quasiparkClusterRep hQ i)}) ∧
      (∀ i j : Fin (quasiparkClusterCount hQ),
        (Set.Ici (quasiparkClusterRep hQ i) ∩ Set.Ici (quasiparkClusterRep hQ j)).Nonempty ↔
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 1) ∧
      (∀ k : Fin (quasiparkClusterCount hQ - 1),
        Set.Ici (quasiparkClusterRep hQ ⟨k.val, by
          have := hQ.decomposition.choose_spec.choose; omega⟩) ∩
          Set.Ici (quasiparkClusterRep hQ ⟨k.val + 1, by
          have := hQ.decomposition.choose_spec.choose; omega⟩) =
          Set.Ici (quasiparkBridge hQ k)) ∧
      (∀ k : Fin (quasiparkClusterCount hQ - 1),
        IsQuasitree {x : W // quasiparkBridge hQ k ≤ x}) ∧
      (∀ k : Fin (quasiparkClusterCount hQ - 1),
        quasiparkClusterRep hQ ⟨k.val, by
          have := hQ.decomposition.choose_spec.choose; omega⟩ < quasiparkBridge hQ k ∧
        quasiparkClusterRep hQ ⟨k.val + 1, by
          have := hQ.decomposition.choose_spec.choose; omega⟩ < quasiparkBridge hQ k) :=
  ⟨hQ.decomposition.choose_spec.choose,
    hQ.decomposition.choose_spec.choose_spec.choose_spec.choose_spec⟩

/-- Every bridge element `d k` lies above the left adjacent cluster representative `r k`. -/
theorem quasiparkBridge_mem_left (k : Fin (quasiparkClusterCount hQ - 1)) :
    quasiparkBridge hQ k ∈ Set.Ici (quasiparkClusterRep hQ ⟨k.val, by
      have := (quasiparkDecomp_spec hQ).1; omega⟩) :=
  ((quasiparkDecomp_spec hQ).2.2.2.2.2.2 k).1.le

/-- Every bridge element `d k` lies above the right adjacent cluster representative `r (k + 1)`. -/
theorem quasiparkBridge_mem_right (k : Fin (quasiparkClusterCount hQ - 1)) :
    quasiparkBridge hQ k ∈ Set.Ici (quasiparkClusterRep hQ ⟨k.val + 1, by
      have := (quasiparkDecomp_spec hQ).1; omega⟩) :=
  ((quasiparkDecomp_spec hQ).2.2.2.2.2.2 k).2.le

end QuasiparkDecomposition

section DiskHandleConstruction

variable {W : Type*} [Preorder W] [Nonempty W]

/-- Existence of a cp-morphism from the `i`-th closed disk onto the `i`-th cluster upset. -/
theorem exists_diskCpMap (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (i : Fin (quasiparkClusterCount hQ)) :
    ∃ f_i : {p : EuclideanSpace ℝ (Fin 3) // p ∈ disk L i.val} →
      {x : W // x ∈ Set.Ici (quasiparkClusterRep hQ i)}, IsCpMorphism f_i := by
  have : Finite W := hQ.1
  have : Finite {x : W // x ∈ Set.Ici (quasiparkClusterRep hQ i)} := Subtype.finite
  have : ConnectedSpace {p : EuclideanSpace ℝ (Fin 3) // p ∈ disk L i.val} :=
    connectedSpace_disk (by linarith) i.val
  have : TopologicalSpace.SeparableSpace {p : EuclideanSpace ℝ (Fin 3) // p ∈ disk L i.val} :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨hroot, hchain⟩ := (isQuasitree_iff_of_finite).mp ((quasiparkDecomp_spec hQ).2.2.1 i)
  exact exists_isCpMorphism_of_connected_denseInItself_separable_metric
    {p : EuclideanSpace ℝ (Fin 3) // p ∈ disk L i.val} (isDenseInItself_disk (by linarith) i.val)
    {x : W // x ∈ Set.Ici (quasiparkClusterRep hQ i)} hroot hchain

/-- Chosen cp-morphism from the `i`-th closed disk onto the `i`-th principal-upset quasitree. -/
noncomputable def diskCpMap (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (i : Fin (quasiparkClusterCount hQ)) :
    {p : EuclideanSpace ℝ (Fin 3) // p ∈ disk L i.val} →
      {x : W // x ∈ Set.Ici (quasiparkClusterRep hQ i)} :=
  (exists_diskCpMap hQ L hL i).choose

/-- Definitional unfolding of `MetricModalLogic.diskCpMap`. -/
theorem diskCpMap_def (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (i : Fin (quasiparkClusterCount hQ)) :
    diskCpMap hQ L hL i = (exists_diskCpMap hQ L hL i).choose := rfl

/-- Each `MetricModalLogic.diskCpMap` is a cp-morphism. -/
theorem diskCpMap_spec (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (i : Fin (quasiparkClusterCount hQ)) : IsCpMorphism (diskCpMap hQ L hL i) :=
  (exists_diskCpMap hQ L hL i).choose_spec

/-- Left endpoint `y_k` on the `k`-th disk mapping to `quasiparkBridge hQ k`. -/
noncomputable def handleLeftEndpoint (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) : EuclideanSpace ℝ (Fin 3) :=
  ((diskCpMap_spec hQ L hL ⟨k.val, by have := (quasiparkDecomp_spec hQ).1; omega⟩).surjective
    ⟨quasiparkBridge hQ k, quasiparkBridge_mem_left hQ k⟩).choose.1

/-- Definitional unfolding of `MetricModalLogic.handleLeftEndpoint`. -/
theorem handleLeftEndpoint_def (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    handleLeftEndpoint hQ L hL k =
      ((diskCpMap_spec hQ L hL ⟨k.val, by have := (quasiparkDecomp_spec hQ).1; omega⟩).surjective
        ⟨quasiparkBridge hQ k, quasiparkBridge_mem_left hQ k⟩).choose.1 := rfl

/-- The left endpoint `y_k` lies in `disk L k.val`. -/
theorem handleLeftEndpoint_mem_disk (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    handleLeftEndpoint hQ L hL k ∈ disk L k.val :=
  ((diskCpMap_spec hQ L hL ⟨k.val, by have := (quasiparkDecomp_spec hQ).1; omega⟩).surjective
    ⟨quasiparkBridge hQ k, quasiparkBridge_mem_left hQ k⟩).choose.2

/-- The disk map sends the left endpoint `y_k` to `quasiparkBridge hQ k`. -/
theorem diskCpMap_handleLeftEndpoint (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    (diskCpMap hQ L hL ⟨k.val, by have := (quasiparkDecomp_spec hQ).1; omega⟩
      ⟨handleLeftEndpoint hQ L hL k, handleLeftEndpoint_mem_disk hQ L hL k⟩).1 =
      quasiparkBridge hQ k :=
  congrArg Subtype.val ((diskCpMap_spec hQ L hL
    ⟨k.val, by have := (quasiparkDecomp_spec hQ).1; omega⟩).surjective
    ⟨quasiparkBridge hQ k, quasiparkBridge_mem_left hQ k⟩).choose_spec

/-- Right endpoint `z_k` on the `(k + 1)`-th disk mapping to `quasiparkBridge hQ k`. -/
noncomputable def handleRightEndpoint (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) : EuclideanSpace ℝ (Fin 3) :=
  ((diskCpMap_spec hQ L hL ⟨k.val + 1, by have := (quasiparkDecomp_spec hQ).1; omega⟩).surjective
    ⟨quasiparkBridge hQ k, quasiparkBridge_mem_right hQ k⟩).choose.1

/-- Definitional unfolding of `MetricModalLogic.handleRightEndpoint`. -/
theorem handleRightEndpoint_def (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    handleRightEndpoint hQ L hL k =
      ((diskCpMap_spec hQ L hL
        ⟨k.val + 1, by have := (quasiparkDecomp_spec hQ).1; omega⟩).surjective
        ⟨quasiparkBridge hQ k, quasiparkBridge_mem_right hQ k⟩).choose.1 := rfl

/-- The right endpoint `z_k` lies in `disk L (k.val + 1)`. -/
theorem handleRightEndpoint_mem_disk (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    handleRightEndpoint hQ L hL k ∈ disk L (k.val + 1) :=
  ((diskCpMap_spec hQ L hL ⟨k.val + 1, by have := (quasiparkDecomp_spec hQ).1; omega⟩).surjective
    ⟨quasiparkBridge hQ k, quasiparkBridge_mem_right hQ k⟩).choose.2

/-- The disk map sends the right endpoint `z_k` to `quasiparkBridge hQ k`. -/
theorem diskCpMap_handleRightEndpoint (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    (diskCpMap hQ L hL ⟨k.val + 1, by have := (quasiparkDecomp_spec hQ).1; omega⟩
      ⟨handleRightEndpoint hQ L hL k, handleRightEndpoint_mem_disk hQ L hL k⟩).1 =
      quasiparkBridge hQ k :=
  congrArg Subtype.val ((diskCpMap_spec hQ L hL
    ⟨k.val + 1, by have := (quasiparkDecomp_spec hQ).1; omega⟩).surjective
    ⟨quasiparkBridge hQ k, quasiparkBridge_mem_right hQ k⟩).choose_spec

private lemma handleLeftEndpoint_ne_handleRightEndpoint (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    handleLeftEndpoint hQ L hL k ≠ handleRightEndpoint hQ L hL k := fun heq ↦
  (disjoint_disk (L := L) (by linarith) (Nat.ne_of_lt (Nat.lt_succ_self k.val))).le_bot
    ⟨handleLeftEndpoint_mem_disk hQ L hL k, heq ▸ handleRightEndpoint_mem_disk hQ L hL k⟩

/-- Existence of a cp-morphism from the `k`-th open handle onto the `k`-th bridge upset. -/
theorem exists_handleCpMap (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    ∃ g_k : {p : EuclideanSpace ℝ (Fin 3) //
      p ∈ handle (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k)} →
      {x : W // quasiparkBridge hQ k ≤ x}, IsCpMorphism g_k := by
  have : Finite W := hQ.1
  have : Finite {x : W // quasiparkBridge hQ k ≤ x} := Subtype.finite
  have : ConnectedSpace {p : EuclideanSpace ℝ (Fin 3) //
      p ∈ handle (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k)} :=
    connectedSpace_handle _ _
  have : TopologicalSpace.SeparableSpace {p : EuclideanSpace ℝ (Fin 3) //
      p ∈ handle (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k)} :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨hroot, hchain⟩ := (isQuasitree_iff_of_finite).mp ((quasiparkDecomp_spec hQ).2.2.2.2.2.1 k)
  exact exists_isCpMorphism_of_connected_denseInItself_separable_metric
    {p : EuclideanSpace ℝ (Fin 3) //
      p ∈ handle (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k)}
    (isDenseInItself_handle_of_ne (handleLeftEndpoint_ne_handleRightEndpoint hQ L hL k))
    {x : W // quasiparkBridge hQ k ≤ x} hroot hchain

/-- Chosen cp-morphism from the `k`-th open handle onto the bridge quasitree `↑(d k)`. -/
noncomputable def handleCpMap (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    {p : EuclideanSpace ℝ (Fin 3) //
      p ∈ handle (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k)} →
      {x : W // quasiparkBridge hQ k ≤ x} :=
  (exists_handleCpMap hQ L hL k).choose

/-- Definitional unfolding of `MetricModalLogic.handleCpMap`. -/
theorem handleCpMap_def (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    handleCpMap hQ L hL k = (exists_handleCpMap hQ L hL k).choose := rfl

/-- Each `MetricModalLogic.handleCpMap` is a cp-morphism. -/
theorem handleCpMap_spec (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) : IsCpMorphism (handleCpMap hQ L hL k) :=
  (exists_handleCpMap hQ L hL k).choose_spec

/-- Underlying geometric subset `X ⊆ ℝ³` formed by the disjoint union of disks and handles. -/
noncomputable def diskHandleSet (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ i : Fin (quasiparkClusterCount hQ), disk L i.val) ∪
    (⋃ k : Fin (quasiparkClusterCount hQ - 1),
      handle (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k))

/-- Definitional unfolding of `MetricModalLogic.diskHandleSet`. -/
theorem diskHandleSet_def (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L) :
    diskHandleSet hQ L hL =
      (⋃ i : Fin (quasiparkClusterCount hQ), disk L i.val) ∪
        (⋃ k : Fin (quasiparkClusterCount hQ - 1),
          handle (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k)) := rfl

/-- Every disk `disk L i.val` is contained in `MetricModalLogic.diskHandleSet`. -/
theorem disk_subset_diskHandleSet (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (i : Fin (quasiparkClusterCount hQ)) : disk L i.val ⊆ diskHandleSet hQ L hL :=
  (Set.subset_iUnion (fun j : Fin (quasiparkClusterCount hQ) ↦ disk L j.val) i).trans
    Set.subset_union_left

/-- Every open handle is contained in `MetricModalLogic.diskHandleSet`. -/
theorem handle_subset_diskHandleSet (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    handle (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k) ⊆
      diskHandleSet hQ L hL :=
  (Set.subset_iUnion (fun m : Fin (quasiparkClusterCount hQ - 1) ↦
    handle (handleLeftEndpoint hQ L hL m) (handleRightEndpoint hQ L hL m)) k).trans
    Set.subset_union_right

/-- Every closed segment joining adjacent handle endpoints lies in
`MetricModalLogic.diskHandleSet`. -/
theorem segment_subset_diskHandleSet (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    segment ℝ (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k) ⊆
      diskHandleSet hQ L hL := by
  have hn := (quasiparkDecomp_spec hQ).1
  have hopen : openSegment ℝ (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k) ⊆
      diskHandleSet hQ L hL := by
    rw [← handle_def]; exact handle_subset_diskHandleSet hQ L hL k
  exact (openSegment_subset_iff_segment_subset
    (disk_subset_diskHandleSet hQ L hL ⟨k.val, by omega⟩ (handleLeftEndpoint_mem_disk hQ L hL k))
    (disk_subset_diskHandleSet hQ L hL ⟨k.val + 1, by omega⟩
      (handleRightEndpoint_mem_disk hQ L hL k))).mp hopen

/-- Combined map `f : X → W` glued from the disk maps `f_i` and handle maps `g_k`. -/
noncomputable def diskHandleMap (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) : W :=
  @dite _ (∃ i : Fin (quasiparkClusterCount hQ), x.1 ∈ disk L i.val) (Classical.propDecidable _)
    (fun h ↦ (diskCpMap hQ L hL h.choose ⟨x.1, h.choose_spec⟩).1)
    (fun h ↦
      let hk := Set.mem_iUnion.mp ((Set.mem_union _ _ _).mp x.2 |>.resolve_left
        fun hx ↦ h (Set.mem_iUnion.mp hx))
      (handleCpMap hQ L hL hk.choose ⟨x.1, hk.choose_spec⟩).1)

/-- Definitional unfolding of `MetricModalLogic.diskHandleMap`. -/
theorem diskHandleMap_def (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) :
    diskHandleMap hQ L hL x =
      @dite _ (∃ i : Fin (quasiparkClusterCount hQ), x.1 ∈ disk L i.val) (Classical.propDecidable _)
        (fun h ↦ (diskCpMap hQ L hL h.choose ⟨x.1, h.choose_spec⟩).1)
        (fun h ↦
          let hk := Set.mem_iUnion.mp ((Set.mem_union _ _ _).mp x.2 |>.resolve_left
            fun hx ↦ h (Set.mem_iUnion.mp hx))
          (handleCpMap hQ L hL hk.choose ⟨x.1, hk.choose_spec⟩).1) := rfl

/-- Evaluation of `MetricModalLogic.diskHandleMap` on a disk point. -/
theorem diskHandleMap_eq_disk {hQ : IsQuasipark W} {L : ℝ} {hL : 2 < L}
    {x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}}
    {i : Fin (quasiparkClusterCount hQ)} (hx : x.1 ∈ disk L i.val) :
    diskHandleMap hQ L hL x = (diskCpMap hQ L hL i ⟨x.1, hx⟩).1 := by
  rw [diskHandleMap_def]
  split_ifs with h
  · have heq : h.choose = i := by
      by_contra hne
      exact (disjoint_disk (L := L) (by linarith) (fun hv ↦ hne (Fin.ext hv))).le_bot
        ⟨h.choose_spec, hx⟩
    subst heq; rfl
  · exact False.elim (h ⟨i, hx⟩)

/-- Evaluation of `MetricModalLogic.diskHandleMap` on a handle point. -/
theorem diskHandleMap_eq_handle {hQ : IsQuasipark W} {L : ℝ} {hL : 2 < L}
    {x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}}
    {k : Fin (quasiparkClusterCount hQ - 1)}
    (hx : x.1 ∈ handle (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k)) :
    diskHandleMap hQ L hL x = (handleCpMap hQ L hL k ⟨x.1, hx⟩).1 := by
  have hndisk : ¬ ∃ i : Fin (quasiparkClusterCount hQ), x.1 ∈ disk L i.val := by
    rintro ⟨i, hxi⟩
    exact (disjoint_disk_handle (L := L) (by linarith) (handleLeftEndpoint_mem_disk hQ L hL k)
      (handleRightEndpoint_mem_disk hQ L hL k)).le_bot ⟨hxi, hx⟩
  rw [diskHandleMap_def]
  split_ifs
  let hk := Set.mem_iUnion.mp ((Set.mem_union _ _ _).mp x.2 |>.resolve_left
    fun hx' ↦ hndisk (Set.mem_iUnion.mp hx'))
  have heq : hk.choose = k := by
    by_contra hne
    exact (disjoint_handle_handle (L := L) (by linarith) (fun hv ↦ hne (Fin.ext hv))
      (handleLeftEndpoint_mem_disk hQ L hL hk.choose)
      (handleRightEndpoint_mem_disk hQ L hL hk.choose)
      (handleLeftEndpoint_mem_disk hQ L hL k)
      (handleRightEndpoint_mem_disk hQ L hL k)).le_bot ⟨hk.choose_spec, hx⟩
  have hcast : ∀ {m₁ m₂ : Fin (quasiparkClusterCount hQ - 1)}, m₁ = m₂ →
      ∀ (h₁ : x.1 ∈ handle (handleLeftEndpoint hQ L hL m₁) (handleRightEndpoint hQ L hL m₁))
        (h₂ : x.1 ∈ handle (handleLeftEndpoint hQ L hL m₂) (handleRightEndpoint hQ L hL m₂)),
      (handleCpMap hQ L hL m₁ ⟨x.1, h₁⟩).1 = (handleCpMap hQ L hL m₂ ⟨x.1, h₂⟩).1 := by
    rintro m₁ _ rfl h₁ h₂; rfl
  exact hcast heq hk.choose_spec hx

/-- `MetricModalLogic.diskHandleMap` evaluates to `quasiparkBridge hQ k` at `y_k`. -/
theorem diskHandleMap_handleLeftEndpoint (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1))
    (hx : handleLeftEndpoint hQ L hL k ∈ diskHandleSet hQ L hL) :
    diskHandleMap hQ L hL ⟨handleLeftEndpoint hQ L hL k, hx⟩ = quasiparkBridge hQ k := by
  have hn := (quasiparkDecomp_spec hQ).1
  rw [diskHandleMap_eq_disk (i := ⟨k.val, by omega⟩) (handleLeftEndpoint_mem_disk hQ L hL k)]
  exact diskCpMap_handleLeftEndpoint hQ L hL k

/-- `MetricModalLogic.diskHandleMap` evaluates to `quasiparkBridge hQ k` at `z_k`. -/
theorem diskHandleMap_handleRightEndpoint (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    (k : Fin (quasiparkClusterCount hQ - 1))
    (hx : handleRightEndpoint hQ L hL k ∈ diskHandleSet hQ L hL) :
    diskHandleMap hQ L hL ⟨handleRightEndpoint hQ L hL k, hx⟩ = quasiparkBridge hQ k := by
  have hn := (quasiparkDecomp_spec hQ).1
  rw [diskHandleMap_eq_disk (i := ⟨k.val + 1, by omega⟩) (handleRightEndpoint_mem_disk hQ L hL k)]
  exact diskCpMap_handleRightEndpoint hQ L hL k

private lemma diskHandleMap_eq_bridge_of_eq_left {hQ : IsQuasipark W} {L : ℝ} {hL : 2 < L}
    {x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}}
    {k : Fin (quasiparkClusterCount hQ - 1)} (hx : x.1 = handleLeftEndpoint hQ L hL k) :
    diskHandleMap hQ L hL x = quasiparkBridge hQ k :=
  (congrArg (diskHandleMap hQ L hL) (Subtype.ext hx)).trans
    (diskHandleMap_handleLeftEndpoint hQ L hL k (hx ▸ x.2))

private lemma diskHandleMap_eq_bridge_of_eq_right {hQ : IsQuasipark W} {L : ℝ} {hL : 2 < L}
    {x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}}
    {k : Fin (quasiparkClusterCount hQ - 1)} (hx : x.1 = handleRightEndpoint hQ L hL k) :
    diskHandleMap hQ L hL x = quasiparkBridge hQ k :=
  (congrArg (diskHandleMap hQ L hL) (Subtype.ext hx)).trans
    (diskHandleMap_handleRightEndpoint hQ L hL k (hx ▸ x.2))

private lemma diskHandleSet_eq_union_segments (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L) :
    diskHandleSet hQ L hL =
      (⋃ i : Fin (quasiparkClusterCount hQ), disk L i.val) ∪
        (⋃ k : Fin (quasiparkClusterCount hQ - 1),
          segment ℝ (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k)) := by
  ext p
  refine ⟨fun h ↦ h.elim Or.inl fun hp ↦ ?_, fun h ↦ h.elim Or.inl fun hp ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
    exact Or.inr (Set.mem_iUnion.mpr ⟨k, handle_subset_segment _ _ hk⟩)
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
    exact segment_subset_diskHandleSet hQ L hL k hk

/-- The geometric set `MetricModalLogic.diskHandleSet` is connected. -/
theorem isConnected_diskHandleSet (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L) :
    IsConnected (diskHandleSet hQ L hL) := by
  have hn := (quasiparkDecomp_spec hQ).1
  let seg : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun k ↦
    if hk : k < quasiparkClusterCount hQ - 1 then
      segment ℝ (handleLeftEndpoint hQ L hL ⟨k, hk⟩) (handleRightEndpoint hQ L hL ⟨k, hk⟩)
    else ∅
  let pref : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun m ↦
    (⋃ i ≤ m, disk L i) ∪ (⋃ k < m, seg k)
  have hpref_conn : ∀ m < quasiparkClusterCount hQ, IsConnected (pref m) := by
    intro m
    induction m with
    | zero =>
      intro _; rw [show pref 0 = disk L 0 from by ext p; simp [pref]]
      exact isConnected_disk (by linarith) 0
    | succ m ih =>
      intro hm
      have hm_sub : m < quasiparkClusterCount hQ - 1 := by omega
      let k : Fin (quasiparkClusterCount hQ - 1) := ⟨m, hm_sub⟩
      have hseg_eq : seg m =
          segment ℝ (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k) := by
        simp only [seg, hm_sub, ↓reduceDIte]; rfl
      have hy_in : handleLeftEndpoint hQ L hL k ∈ pref m :=
        Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr
          ⟨le_rfl, handleLeftEndpoint_mem_disk hQ L hL k⟩⟩)
      have hunion1 : IsConnected (pref m ∪ seg m) :=
        (ih (Nat.lt_of_succ_lt hm)).union ⟨handleLeftEndpoint hQ L hL k, hy_in,
          hseg_eq ▸ left_mem_segment ℝ _ _⟩ (hseg_eq ▸ isConnected_segment _ _)
      have hunion2 : IsConnected ((pref m ∪ seg m) ∪ disk L (m + 1)) :=
        hunion1.union ⟨handleRightEndpoint hQ L hL k,
          Set.mem_union_right _ (hseg_eq ▸ right_mem_segment ℝ _ _),
          handleRightEndpoint_mem_disk hQ L hL k⟩ (isConnected_disk (by linarith) (m + 1))
      have heq : pref (m + 1) = (pref m ∪ seg m) ∪ disk L (m + 1) := by
        ext p; simp only [pref, Set.mem_union, Set.mem_iUnion, exists_prop]
        refine ⟨?_, ?_⟩
        · rintro (⟨i, hi, hp⟩ | ⟨j, hj, hp⟩)
          · rcases Nat.lt_or_eq_of_le hi with hlt | rfl
            · exact Or.inl (Or.inl (Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, hp⟩))
            · exact Or.inr hp
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · exact Or.inl (Or.inl (Or.inr ⟨j, hlt, hp⟩))
            · exact Or.inl (Or.inr hp)
        · rintro (((⟨i, hi, hp⟩ | ⟨j, hj, hp⟩) | hp) | hp)
          · exact Or.inl ⟨i, Nat.le_succ_of_le hi, hp⟩
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hp⟩
          · exact Or.inr ⟨m, Nat.lt_succ_self m, hp⟩
          · exact Or.inl ⟨m + 1, le_rfl, hp⟩
      rwa [heq]
  have hfull : pref (quasiparkClusterCount hQ - 1) = diskHandleSet hQ L hL := by
    rw [diskHandleSet_eq_union_segments]; ext p
    simp only [pref, Set.mem_union, Set.mem_iUnion, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, hi, hp⟩ | ⟨k, hk, hp⟩)
      · exact Or.inl ⟨⟨i, by omega⟩, hp⟩
      · simp only [seg, hk, ↓reduceDIte] at hp; exact Or.inr ⟨⟨k, hk⟩, hp⟩
    · rintro (⟨i, hp⟩ | ⟨k, hp⟩)
      · exact Or.inl ⟨i.val, Nat.le_sub_one_of_lt i.isLt, hp⟩
      · refine Or.inr ⟨k.val, k.isLt, ?_⟩; simp only [seg, k.isLt, ↓reduceDIte]; exact hp
  rw [← hfull]; exact hpref_conn (quasiparkClusterCount hQ - 1) (Nat.sub_lt hn Nat.one_pos)

/-- The geometric set `MetricModalLogic.diskHandleSet` is compact. -/
theorem isCompact_diskHandleSet (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L) :
    IsCompact (diskHandleSet hQ L hL) := by
  rw [diskHandleSet_eq_union_segments]
  exact (isCompact_iUnion (f := fun i : Fin (quasiparkClusterCount hQ) ↦ disk L i.val) fun i ↦
    isCompact_disk (L := L) (by linarith) i.val).union
    (isCompact_iUnion fun _ ↦ isCompact_segment _ _)

private lemma isClosed_preimage_disk_slice (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L) (a : W)
    (i : Fin (quasiparkClusterCount hQ)) :
    IsClosed {x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL} |
      x.1 ∈ disk L i.val ∧ diskHandleMap hQ L hL x ≤ a} := by
  have : Finite W := hQ.1
  have : Finite {w : W // w ∈ Set.Ici (quasiparkClusterRep hQ i)} := Subtype.finite
  let Lw : Set {w : W // w ∈ Set.Ici (quasiparkClusterRep hQ i)} := {w | w.1 ≤ a}
  have hB_closed : IsClosed (diskCpMap hQ L hL i ⁻¹' Lw) :=
    (diskCpMap_spec hQ L hL i).isClosed_preimage_of_isLowerSet fun _ _ h₁₂ h₂ ↦ le_trans h₁₂ h₂
  rw [isClosed_induced_iff] at hB_closed
  obtain ⟨F, hF_closed, hF_eq⟩ := hB_closed
  have hpre : {x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL} |
      x.1 ∈ disk L i.val ∧ diskHandleMap hQ L hL x ≤ a} =
      Subtype.val ⁻¹' (F ∩ disk L i.val) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
    refine ⟨fun ⟨hx, hle⟩ ↦ ⟨?_, hx⟩, fun ⟨hxF, hx⟩ ↦ ⟨hx, ?_⟩⟩
    · have hmem : (⟨x.1, hx⟩ : {p // p ∈ disk L i.val}) ∈ diskCpMap hQ L hL i ⁻¹' Lw := by
        change (diskCpMap hQ L hL i ⟨x.1, hx⟩).1 ≤ a; rwa [← diskHandleMap_eq_disk hx]
      rwa [← hF_eq] at hmem
    · have hmem : (⟨x.1, hx⟩ : {p // p ∈ disk L i.val}) ∈ Subtype.val ⁻¹' F := hxF
      rw [hF_eq] at hmem
      change (diskCpMap hQ L hL i ⟨x.1, hx⟩).1 ≤ a at hmem; rwa [diskHandleMap_eq_disk hx]
  rw [hpre]
  exact (hF_closed.inter (isClosed_disk L i.val)).preimage continuous_subtype_val

private lemma isClosed_preimage_segment_slice (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L) (a : W)
    (k : Fin (quasiparkClusterCount hQ - 1)) :
    IsClosed {x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL} |
      x.1 ∈ segment ℝ (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k) ∧
        diskHandleMap hQ L hL x ≤ a} := by
  by_cases hda : quasiparkBridge hQ k ≤ a
  · have : Finite W := hQ.1
    have : Finite {w : W // quasiparkBridge hQ k ≤ w} := Subtype.finite
    let Lw : Set {w : W // quasiparkBridge hQ k ≤ w} := {w | w.1 ≤ a}
    have hD_closed : IsClosed (handleCpMap hQ L hL k ⁻¹' Lw) :=
      (handleCpMap_spec hQ L hL k).isClosed_preimage_of_isLowerSet fun _ _ h₁₂ h₂ ↦ le_trans h₁₂ h₂
    rw [isClosed_induced_iff] at hD_closed
    obtain ⟨F, hF_closed, hF_eq⟩ := hD_closed
    let F' : Set (EuclideanSpace ℝ (Fin 3)) :=
      (F ∩ segment ℝ (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k)) ∪
        {handleLeftEndpoint hQ L hL k, handleRightEndpoint hQ L hL k}
    have hpre : {x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL} |
        x.1 ∈ segment ℝ (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k) ∧
          diskHandleMap hQ L hL x ≤ a} = Subtype.val ⁻¹' F' := by
      ext x
      simp only [F', Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxseg, hle⟩
        rw [← insert_endpoints_openSegment] at hxseg
        rcases hxseg with hyl | hzl | hopen
        · exact Or.inr (Or.inl hyl)
        · exact Or.inr (Or.inr hzl)
        · refine Or.inl ⟨?_, openSegment_subset_segment ℝ _ _ hopen⟩
          have hmem : (⟨x.1, hopen⟩ : {p // p ∈ handle _ _}) ∈ handleCpMap hQ L hL k ⁻¹' Lw := by
            change (handleCpMap hQ L hL k ⟨x.1, hopen⟩).1 ≤ a; rwa [← diskHandleMap_eq_handle hopen]
          rwa [← hF_eq] at hmem
      · rintro (⟨hxF, hxseg⟩ | hyl | hzl)
        · refine ⟨hxseg, ?_⟩
          rw [← insert_endpoints_openSegment] at hxseg
          rcases hxseg with hyl | hzl | hopen
          · rw [diskHandleMap_eq_bridge_of_eq_left hyl]; exact hda
          · rw [diskHandleMap_eq_bridge_of_eq_right hzl]; exact hda
          · have hmem : (⟨x.1, hopen⟩ : {p // p ∈ handle _ _}) ∈ Subtype.val ⁻¹' F := hxF
            rw [hF_eq] at hmem
            change (handleCpMap hQ L hL k ⟨x.1, hopen⟩).1 ≤ a at hmem
            rwa [diskHandleMap_eq_handle hopen]
        · rw [hyl, diskHandleMap_eq_bridge_of_eq_left hyl]; exact ⟨left_mem_segment ℝ _ _, hda⟩
        · rw [hzl, diskHandleMap_eq_bridge_of_eq_right hzl]; exact ⟨right_mem_segment ℝ _ _, hda⟩
    rw [hpre]
    exact ((hF_closed.inter (isClosed_segment _ _)).union (Set.toFinite _).isClosed).preimage
      continuous_subtype_val
  · have hCempty : {x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL} |
        x.1 ∈ segment ℝ (handleLeftEndpoint hQ L hL k) (handleRightEndpoint hQ L hL k) ∧
          diskHandleMap hQ L hL x ≤ a} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxseg hle; apply hda
      rw [← insert_endpoints_openSegment] at hxseg
      rcases hxseg with hyl | hzl | hopen
      · rwa [← diskHandleMap_eq_bridge_of_eq_left hyl]
      · rwa [← diskHandleMap_eq_bridge_of_eq_right hzl]
      · rw [diskHandleMap_eq_handle hopen] at hle
        exact (handleCpMap hQ L hL k ⟨x.1, hopen⟩).2.trans hle
    rw [hCempty]; exact isClosed_empty

/-- The subspace `diskHandleSet` is connected and compact, and `diskHandleMap` is a cp-morphism
onto `W`. -/
theorem disk_handle_connected_compact_cpMorphism (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L) :
    ConnectedSpace {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL} ∧
      CompactSpace {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL} ∧
      IsCpMorphism (diskHandleMap hQ L hL) := by
  refine ⟨isConnected_iff_connectedSpace.mp (isConnected_diskHandleSet hQ L hL),
    isCompact_iff_compactSpace.mp (isCompact_diskHandleSet hQ L hL), ?_⟩
  rw [isCpMorphism_iff]
  refine ⟨?_, fun a ↦ subset_antisymm ?_ ?_⟩
  · intro a
    obtain ⟨i, hi⟩ := (quasiparkDecomp_spec hQ).2.1 a
    obtain ⟨p, hp⟩ := (diskCpMap_spec hQ L hL i).surjective ⟨a, hi⟩
    refine ⟨⟨p.1, disk_subset_diskHandleSet hQ L hL i p.2⟩, ?_⟩
    rw [diskHandleMap_eq_disk p.2]; exact congrArg Subtype.val hp
  · refine closure_minimal (fun x hx ↦ ?_) ?_
    · rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
      rw [Set.mem_preimage, Set.mem_Iic, hx]
    · have hunion : diskHandleMap hQ L hL ⁻¹' Set.Iic a =
          (⋃ i : Fin (quasiparkClusterCount hQ),
            {x | x.1 ∈ disk L i.val ∧ diskHandleMap hQ L hL x ≤ a}) ∪
            (⋃ k : Fin (quasiparkClusterCount hQ - 1),
              {x | x.1 ∈ segment ℝ (handleLeftEndpoint hQ L hL k)
                (handleRightEndpoint hQ L hL k) ∧ diskHandleMap hQ L hL x ≤ a}) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_iUnion,
          Set.mem_ofPred_eq]
        refine ⟨fun hle ↦ ?_, fun h ↦ h.elim (fun ⟨_, _, hle⟩ ↦ hle) (fun ⟨_, _, hle⟩ ↦ hle)⟩
        rcases x.2 with hx | hx
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx; exact Or.inl ⟨i, hi, hle⟩
        · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
          exact Or.inr ⟨k, handle_subset_segment _ _ hk, hle⟩
      rw [hunion]
      exact (isClosed_iUnion_of_finite (isClosed_preimage_disk_slice hQ L hL a)).union
        (isClosed_iUnion_of_finite (isClosed_preimage_segment_slice hQ L hL a))
  · intro x hx
    rw [Set.mem_preimage, Set.mem_Iic] at hx
    rcases x.2 with hxd | hxh
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxd
      have har : a ∈ Set.Ici (quasiparkClusterRep hQ i) := by
        rw [diskHandleMap_eq_disk hi] at hx; exact (diskCpMap hQ L hL i ⟨x.1, hi⟩).2.trans hx
      have hcl : (⟨x.1, hi⟩ : {p // p ∈ disk L i.val}) ∈
          closure (diskCpMap hQ L hL i ⁻¹' {⟨a, har⟩}) := by
        rw [(diskCpMap_spec hQ L hL i).closure_preimage_singleton ⟨a, har⟩]
        change (diskCpMap hQ L hL i ⟨x.1, hi⟩).1 ≤ a; rwa [← diskHandleMap_eq_disk hi]
      have hsub : (fun p ↦ (diskCpMap hQ L hL i p).1) ⁻¹' {a} =
          diskCpMap hQ L hL i ⁻¹' {⟨a, har⟩} := by ext p; simp [Subtype.ext_iff]
      rw [← hsub] at hcl
      exact mem_closure_of_continuous_inclusion
        (fun p : {p // p ∈ disk L i.val} ↦ ⟨p.1, disk_subset_diskHandleSet hQ L hL i p.2⟩)
        (continuous_subtype_val.subtype_mk _) (diskHandleMap hQ L hL)
        (fun p ↦ (diskCpMap hQ L hL i p).1) (fun p ↦ diskHandleMap_eq_disk p.2) hcl
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxh
      have had : quasiparkBridge hQ k ≤ a := by
        rw [diskHandleMap_eq_handle hk] at hx; exact (handleCpMap hQ L hL k ⟨x.1, hk⟩).2.trans hx
      have hcl : (⟨x.1, hk⟩ : {p // p ∈ handle _ _}) ∈
          closure (handleCpMap hQ L hL k ⁻¹' {⟨a, had⟩}) := by
        rw [(handleCpMap_spec hQ L hL k).closure_preimage_singleton ⟨a, had⟩]
        change (handleCpMap hQ L hL k ⟨x.1, hk⟩).1 ≤ a; rwa [← diskHandleMap_eq_handle hk]
      have hsub : (fun p ↦ (handleCpMap hQ L hL k p).1) ⁻¹' {a} =
          handleCpMap hQ L hL k ⁻¹' {⟨a, had⟩} := by ext p; simp [Subtype.ext_iff]
      rw [← hsub] at hcl
      exact mem_closure_of_continuous_inclusion
        (fun p : {p // p ∈ handle (handleLeftEndpoint hQ L hL k)
            (handleRightEndpoint hQ L hL k)} ↦
          ⟨p.1, handle_subset_diskHandleSet hQ L hL k p.2⟩)
        (continuous_subtype_val.subtype_mk _) (diskHandleMap hQ L hL)
        (fun p ↦ (handleCpMap hQ L hL k p).1) (fun p ↦ diskHandleMap_eq_handle p.2) hcl

private lemma abs_coord_zero_sub_le_dist (p q : EuclideanSpace ℝ (Fin 3)) :
    |p 0 - q 0| ≤ dist p q := by
  have hsq : (p 0 - q 0) ^ 2 ≤ dist p q ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; simp only [Real.dist_eq, sq_abs]
    linarith [sq_nonneg (p 1 - q 1), sq_nonneg (p 2 - q 2)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq dist_nonneg)

private lemma clusterRep_le_of_coord_zero_mem {hQ : IsQuasipark W} {L : ℝ} {hL : 2 < L}
    {x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}}
    {i : Fin (quasiparkClusterCount hQ)}
    (hlo : L * (i.val : ℝ) < x.1 0) (hhi : x.1 0 < L * ((i.val : ℝ) + 2)) :
    quasiparkClusterRep hQ i ≤ diskHandleMap hQ L hL x := by
  have hLpos : 0 < L := by linarith
  rcases x.2 with hx | hx
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    rw [(mem_disk.mp hj).1] at hlo hhi
    have hlt1 : i.val < j.val + 1 := by exact_mod_cast lt_of_mul_lt_mul_left hlo hLpos.le
    have hlt2 : j.val + 1 < i.val + 2 := by exact_mod_cast lt_of_mul_lt_mul_left hhi hLpos.le
    obtain rfl : i = j := Fin.ext (by omega)
    rw [diskHandleMap_eq_disk hj]; exact (diskCpMap hQ L hL i ⟨x.1, hj⟩).2
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hx1, hx2⟩ := handle_coord_zero_bounds hLpos
      (handleLeftEndpoint_mem_disk hQ L hL k) (handleRightEndpoint_mem_disk hQ L hL k) hk
    have hik1 : i.val < k.val + 2 := by
      exact_mod_cast lt_of_mul_lt_mul_left (hlo.trans hx2) hLpos.le
    have hik2 : k.val + 1 < i.val + 2 := by
      exact_mod_cast lt_of_mul_lt_mul_left (hx1.trans hhi) hLpos.le
    have hn := (quasiparkDecomp_spec hQ).1
    rw [diskHandleMap_eq_handle hk]
    have hd := (handleCpMap hQ L hL k ⟨x.1, hk⟩).2
    rcases show i.val = k.val ∨ i.val = k.val + 1 by omega with heq | heq
    · rw [show i = ⟨k.val, by omega⟩ from Fin.ext heq]
      exact (quasiparkBridge_mem_left hQ k).trans hd
    · rw [show i = ⟨k.val + 1, by omega⟩ from Fin.ext heq]
      exact (quasiparkBridge_mem_right hQ k).trans hd

private lemma exists_shared_cluster_of_le (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)
    {x y : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}}
    (hle : x.1 0 ≤ y.1 0) (hlt : y.1 0 - x.1 0 < L) :
    ∃ i : Fin (quasiparkClusterCount hQ),
      quasiparkClusterRep hQ i ≤ diskHandleMap hQ L hL x ∧
      quasiparkClusterRep hQ i ≤ diskHandleMap hQ L hL y := by
  have hn := (quasiparkDecomp_spec hQ).1
  rcases x.2 with hx | hx
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hxi := (mem_disk.mp hi).1
    refine ⟨i, ?_, clusterRep_le_of_coord_zero_mem (by linarith) (by linarith)⟩
    rw [diskHandleMap_eq_disk hi]; exact (diskCpMap hQ L hL i ⟨x.1, hi⟩).2
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hx1, hx2⟩ := handle_coord_zero_bounds (by linarith)
      (handleLeftEndpoint_mem_disk hQ L hL k) (handleRightEndpoint_mem_disk hQ L hL k) hk
    by_cases hy : y.1 0 < L * ((k.val : ℝ) + 2)
    · exact ⟨⟨k.val, by omega⟩,
        clusterRep_le_of_coord_zero_mem (by dsimp; nlinarith) (by dsimp; exact hx2),
        clusterRep_le_of_coord_zero_mem (by dsimp; nlinarith) (by dsimp; exact hy)⟩
    · exact ⟨⟨k.val + 1, by omega⟩,
        clusterRep_le_of_coord_zero_mem (by dsimp; exact_mod_cast hx1)
          (by dsimp; push_cast; linarith),
        clusterRep_le_of_coord_zero_mem (by dsimp; exact_mod_cast hx1.trans_le hle)
          (by dsimp; push_cast; linarith)⟩

/-- Neighbours in `diskHandleSet` (points at distance `< L`) have overlapping principal downsets
under `diskHandleMap`, are `S`-related in `W`, and have overlapping fiber closures. -/
theorem neighbours_properties (hQ : IsQuasipark W) (S : W → W → Prop)
    (hSrefl : ∀ a, S a a) (hSsymm : ∀ a b, S a b → S b a)
    (hScomp : ∀ a b c, S a b → b ≤ c → S a c) (L : ℝ) (hL : 2 < L)
    {x y : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}} (hxy : dist x y < L) :
    (Set.Iic (diskHandleMap hQ L hL x) ∩ Set.Iic (diskHandleMap hQ L hL y)).Nonempty ∧
      S (diskHandleMap hQ L hL x) (diskHandleMap hQ L hL y) ∧
      (closure (diskHandleMap hQ L hL ⁻¹' {diskHandleMap hQ L hL x}) ∩
        closure (diskHandleMap hQ L hL ⁻¹' {diskHandleMap hQ L hL y})).Nonempty := by
  have h0b := abs_lt.mp ((abs_coord_zero_sub_le_dist x.1 y.1).trans_lt hxy)
  have hshared : ∃ i : Fin (quasiparkClusterCount hQ),
      quasiparkClusterRep hQ i ≤ diskHandleMap hQ L hL x ∧
      quasiparkClusterRep hQ i ≤ diskHandleMap hQ L hL y := by
    rcases le_total (x.1 0) (y.1 0) with hle | hle
    · exact exists_shared_cluster_of_le hQ L hL hle (by linarith)
    · obtain ⟨i, hiy, hix⟩ := exists_shared_cluster_of_le hQ L hL hle (by linarith)
      exact ⟨i, hix, hiy⟩
  obtain ⟨i, hix, hiy⟩ := hshared
  have hcp := (disk_handle_connected_compact_cpMorphism hQ L hL).2.2
  refine ⟨⟨quasiparkClusterRep hQ i, hix, hiy⟩,
    upset_isClique_of_s4uc1 hSrefl hSsymm hScomp hix hiy, ?_⟩
  obtain ⟨w, hw⟩ := hcp.surjective (quasiparkClusterRep hQ i)
  refine ⟨w, ?_, ?_⟩
  · rw [hcp.closure_preimage_singleton, Set.mem_preimage, Set.mem_Iic, hw]; exact hix
  · rw [hcp.closure_preimage_singleton, Set.mem_preimage, Set.mem_Iic, hw]; exact hiy

end DiskHandleConstruction

/-! ### Jump-Altered Metric (`sub:spaceJ`) -/

section JumpMetricConstruction

variable {W : Type*} [Preorder W] [Nonempty W] (hQ : IsQuasipark W) (L : ℝ) (hL : 2 < L)

/-- Radius `δ(x)` around `x` within `< 1 / L` on which `diskHandleMap` stays above
`diskHandleMap x`. -/
noncomputable def deltaPt (x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) : ℝ :=
  sSup {δ : ℝ | δ < 1 / L ∧
    Metric.ball x δ ⊆ diskHandleMap hQ L hL ⁻¹' Set.Ici (diskHandleMap hQ L hL x)}

/-- Definitional unfolding of `MetricModalLogic.deltaPt`. -/
theorem deltaPt_def (x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) :
    deltaPt hQ L hL x = sSup {δ : ℝ | δ < 1 / L ∧
      Metric.ball x δ ⊆ diskHandleMap hQ L hL ⁻¹' Set.Ici (diskHandleMap hQ L hL x)} := rfl

private lemma deltaPt_witness (x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) :
    ∃ δ₀ > 0, δ₀ ∈ {δ : ℝ | δ < 1 / L ∧
      Metric.ball x δ ⊆ diskHandleMap hQ L hL ⁻¹' Set.Ici (diskHandleMap hQ L hL x)} := by
  have : Finite W := hQ.1
  have hcp := (disk_handle_connected_compact_cpMorphism hQ L hL).2.2
  obtain ⟨ε, hεpos, hball⟩ :=
    Metric.isOpen_iff.mp (hcp.isOpen_preimage_ici (diskHandleMap hQ L hL x)) x le_rfl
  refine ⟨min (ε / 2) (1 / (2 * L)), lt_min (half_pos hεpos) (by positivity), ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt
      (by rw [one_div_lt_one_div (by linarith) (by linarith)]; linarith)
  · exact (Metric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hεpos).le)).trans hball

/-- `MetricModalLogic.deltaPt` is strictly positive at every point. -/
theorem deltaPt_pos (x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) :
    0 < deltaPt hQ L hL x :=
  let ⟨_, hpos, hmem⟩ := deltaPt_witness hQ L hL x
  hpos.trans_le (le_csSup ⟨1 / L, fun _ h ↦ h.1.le⟩ hmem)

/-- `MetricModalLogic.deltaPt` is bounded above by `1 / L`. -/
theorem deltaPt_le (x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) :
    deltaPt hQ L hL x ≤ 1 / L :=
  let ⟨δ₀, _, hmem⟩ := deltaPt_witness hQ L hL x
  csSup_le ⟨δ₀, hmem⟩ fun _ h ↦ h.1.le

/-- Any point within distance `deltaPt hQ L hL x` of `x` maps above `diskHandleMap x`. -/
theorem map_le_of_dist_lt_deltaPt
    {x y : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}}
    (hxy : dist x y < deltaPt hQ L hL x) : diskHandleMap hQ L hL x ≤ diskHandleMap hQ L hL y := by
  obtain ⟨δ₀, _, hmem⟩ := deltaPt_witness hQ L hL x
  obtain ⟨δ, hδ, hlt⟩ := exists_lt_of_lt_csSup ⟨δ₀, hmem⟩ hxy
  exact hδ.2 (by simpa [Metric.mem_ball, dist_comm] using hlt)

/-- Set of all handle endpoints (limit points of handles inside the disks). -/
noncomputable def handleEndpoints :
    Set {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL} :=
  {x | ∃ k : Fin (quasiparkClusterCount hQ - 1),
    x.1 = handleLeftEndpoint hQ L hL k ∨ x.1 = handleRightEndpoint hQ L hL k}

/-- Definitional unfolding of `MetricModalLogic.handleEndpoints`. -/
theorem handleEndpoints_def :
    handleEndpoints hQ L hL =
      {x | ∃ k : Fin (quasiparkClusterCount hQ - 1),
        x.1 = handleLeftEndpoint hQ L hL k ∨ x.1 = handleRightEndpoint hQ L hL k} := rfl

/-- The set of handle endpoints is finite. -/
theorem handleEndpoints_finite : (handleEndpoints hQ L hL).Finite := by
  have himg : Subtype.val '' handleEndpoints hQ L hL ⊆
      Set.range (handleLeftEndpoint hQ L hL) ∪ Set.range (handleRightEndpoint hQ L hL) := by
    rintro _ ⟨x, ⟨k, hx | hx⟩, rfl⟩
    · exact Or.inl ⟨k, hx.symm⟩
    · exact Or.inr ⟨k, hx.symm⟩
  exact (((Set.finite_range _).union (Set.finite_range _)).subset himg).of_finite_image
    Subtype.val_injective.injOn

/-- For each `b : W`, there exists a point in `diskHandleSet` mapping to `b` and avoiding all
handle endpoints. -/
theorem exists_repPt_in_space (b : W) :
    ∃ y : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL},
      diskHandleMap hQ L hL y = b ∧ y ∉ handleEndpoints hQ L hL := by
  have hn := (quasiparkDecomp_spec hQ).1
  obtain ⟨i, hi⟩ := (quasiparkDecomp_spec hQ).2.1 b
  let bad : Set {p : EuclideanSpace ℝ (Fin 3) // p ∈ disk L i.val} :=
    {p | ∃ k : Fin (quasiparkClusterCount hQ - 1),
      p.1 = handleLeftEndpoint hQ L hL k ∨ p.1 = handleRightEndpoint hQ L hL k}
  have hbad_fin : bad.Finite := by
    have himg : (Subtype.val : {p // p ∈ disk L i.val} → _) '' bad ⊆
        Set.range (handleLeftEndpoint hQ L hL) ∪ Set.range (handleRightEndpoint hQ L hL) := by
      rintro _ ⟨p, ⟨k, hp | hp⟩, rfl⟩
      · exact Or.inl ⟨k, hp.symm⟩
      · exact Or.inr ⟨k, hp.symm⟩
    exact (((Set.finite_range _).union (Set.finite_range _)).subset himg).of_finite_image
      Subtype.val_injective.injOn
  let pre : Set {p : EuclideanSpace ℝ (Fin 3) // p ∈ disk L i.val} :=
    diskCpMap hQ L hL i ⁻¹' {⟨b, hi⟩}
  have hpre_ne : pre.Nonempty := by
    obtain ⟨p, hp⟩ := (diskCpMap_spec hQ L hL i).surjective ⟨b, hi⟩; exact ⟨p, hp⟩
  by_cases hdisj : Disjoint pre bad
  · obtain ⟨p, hp⟩ := hpre_ne
    refine ⟨⟨p.1, disk_subset_diskHandleSet hQ L hL i p.2⟩, ?_, fun hbad ↦ hdisj.le_bot ⟨hp, hbad⟩⟩
    rw [diskHandleMap_eq_disk p.2]; exact congrArg Subtype.val hp
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨p₀, hp₀_pre, k, hp₀_end⟩ := hdisj
    have hlt : (⟨quasiparkClusterRep hQ i, le_rfl⟩ :
        {w : W // w ∈ Set.Ici (quasiparkClusterRep hQ i)}) < ⟨b, hi⟩ := by
      have hpb : (diskCpMap hQ L hL i p₀).1 = b := congrArg Subtype.val hp₀_pre
      have hx_mem := disk_subset_diskHandleSet hQ L hL i p₀.2
      change quasiparkClusterRep hQ i < b
      rw [← hpb, ← diskHandleMap_eq_disk (x := ⟨p₀.1, hx_mem⟩) p₀.2]
      rcases hp₀_end with hp₀L | hp₀R
      · have hik : i.val = k.val := by
          by_contra hne
          exact (disjoint_disk (L := L) (by linarith) hne).le_bot
            ⟨p₀.2, hp₀L ▸ handleLeftEndpoint_mem_disk hQ L hL k⟩
        rw [diskHandleMap_eq_bridge_of_eq_left hp₀L,
          show i = ⟨k.val, by omega⟩ from Fin.ext hik]
        exact ((quasiparkDecomp_spec hQ).2.2.2.2.2.2 k).1
      · have hik : i.val = k.val + 1 := by
          by_contra hne
          exact (disjoint_disk (L := L) (by linarith) hne).le_bot
            ⟨p₀.2, hp₀R ▸ handleRightEndpoint_mem_disk hQ L hL k⟩
        rw [diskHandleMap_eq_bridge_of_eq_right hp₀R,
          show i = ⟨k.val + 1, by omega⟩ from Fin.ext hik]
        exact ((quasiparkDecomp_spec hQ).2.2.2.2.2.2 k).2
    have hinf : pre.Infinite :=
      (diskCpMap_spec hQ L hL i).infinite_preimage_of_not_minimal ⟨_, hlt⟩
    obtain ⟨p, hp_pre, hp_nbad⟩ := (hinf.sdiff hbad_fin).nonempty
    refine ⟨⟨p.1, disk_subset_diskHandleSet hQ L hL i p.2⟩, ?_, fun hbad ↦ hp_nbad hbad⟩
    rw [diskHandleMap_eq_disk p.2]; exact congrArg Subtype.val hp_pre

/-- Chosen representative `y_b ∈ X` outside `handleEndpoints` with `diskHandleMap y_b = b`. -/
noncomputable def repPt (b : W) :
    {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL} :=
  (exists_repPt_in_space hQ L hL b).choose

/-- Definitional unfolding of `MetricModalLogic.repPt`. -/
theorem repPt_def (b : W) : repPt hQ L hL b = (exists_repPt_in_space hQ L hL b).choose := rfl

/-- `MetricModalLogic.diskHandleMap` evaluates to `b` at `repPt hQ L hL b`. -/
theorem diskHandleMap_repPt (b : W) : diskHandleMap hQ L hL (repPt hQ L hL b) = b :=
  (exists_repPt_in_space hQ L hL b).choose_spec.1

/-- `MetricModalLogic.repPt` avoids all handle endpoints. -/
theorem repPt_not_mem_handleEndpoints (b : W) : repPt hQ L hL b ∉ handleEndpoints hQ L hL :=
  (exists_repPt_in_space hQ L hL b).choose_spec.2

/-- Radius `δ(b)` around `repPt b` inside `deltaPt (repPt b)` avoiding handle endpoints. -/
noncomputable def deltaRep (b : W) : ℝ :=
  sSup {δ : ℝ | δ < deltaPt hQ L hL (repPt hQ L hL b) ∧
    ∀ p ∈ handleEndpoints hQ L hL, δ ≤ dist (repPt hQ L hL b) p}

/-- Definitional unfolding of `MetricModalLogic.deltaRep`. -/
theorem deltaRep_def (b : W) :
    deltaRep hQ L hL b = sSup {δ : ℝ | δ < deltaPt hQ L hL (repPt hQ L hL b) ∧
      ∀ p ∈ handleEndpoints hQ L hL, δ ≤ dist (repPt hQ L hL b) p} := rfl

private lemma deltaRep_witness (b : W) :
    ∃ δ₀ > 0, δ₀ ∈ {δ : ℝ | δ < deltaPt hQ L hL (repPt hQ L hL b) ∧
      ∀ p ∈ handleEndpoints hQ L hL, δ ≤ dist (repPt hQ L hL b) p} := by
  have hfin : (handleEndpoints hQ L hL).Finite := handleEndpoints_finite hQ L hL
  have hδp : 0 < deltaPt hQ L hL (repPt hQ L hL b) := deltaPt_pos hQ L hL (repPt hQ L hL b)
  by_cases hne : (handleEndpoints hQ L hL).Nonempty
  · obtain ⟨m, ⟨p₀, hp₀, rfl⟩, hmmin⟩ :=
      (hfin.image (fun p ↦ dist (repPt hQ L hL b) p)).exists_minimal (hne.image _)
    have hm_pos : 0 < dist (repPt hQ L hL b) p₀ := dist_pos.mpr fun heq ↦
      repPt_not_mem_handleEndpoints hQ L hL b (heq ▸ hp₀)
    refine ⟨min (deltaPt hQ L hL (repPt hQ L hL b) / 2) (dist (repPt hQ L hL b) p₀),
      lt_min (half_pos hδp) hm_pos, (min_le_left _ _).trans_lt (half_lt_self hδp), fun p hp ↦ ?_⟩
    refine (min_le_right _ _).trans (by_contra fun hlt ↦ ?_)
    exact (not_le.mp hlt).not_ge (hmmin ⟨p, hp, rfl⟩ (not_le.mp hlt).le)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨deltaPt hQ L hL (repPt hQ L hL b) / 2, half_pos hδp, half_lt_self hδp,
      fun p hp ↦ by rw [hne] at hp; exact False.elim hp⟩

/-- `MetricModalLogic.deltaRep` is strictly positive for every `b : W`. -/
theorem deltaRep_pos (b : W) : 0 < deltaRep hQ L hL b :=
  let ⟨_, hpos, hmem⟩ := deltaRep_witness hQ L hL b
  hpos.trans_le (le_csSup ⟨deltaPt hQ L hL (repPt hQ L hL b), fun _ h ↦ h.1.le⟩ hmem)

/-- `MetricModalLogic.deltaRep` is at most `deltaPt` at `repPt`. -/
theorem deltaRep_le_deltaPt (b : W) :
    deltaRep hQ L hL b ≤ deltaPt hQ L hL (repPt hQ L hL b) :=
  let ⟨δ₀, _, hmem⟩ := deltaRep_witness hQ L hL b
  csSup_le ⟨δ₀, hmem⟩ fun _ h ↦ h.1.le

/-- `MetricModalLogic.deltaRep` is bounded above by `1 / L`. -/
theorem deltaRep_le (b : W) : deltaRep hQ L hL b ≤ 1 / L :=
  (deltaRep_le_deltaPt hQ L hL b).trans (deltaPt_le hQ L hL (repPt hQ L hL b))

/-- Global uniform threshold `δ_F = (1 / 2) * inf {δ(b) | b ∈ W}`. -/
noncomputable def deltaF : ℝ := (1 / 2 : ℝ) * sInf (Set.range (deltaRep hQ L hL))

/-- Definitional unfolding of `MetricModalLogic.deltaF`. -/
theorem deltaF_def : deltaF hQ L hL = (1 / 2 : ℝ) * sInf (Set.range (deltaRep hQ L hL)) := rfl

/-- `MetricModalLogic.deltaF` is strictly positive. -/
theorem deltaF_pos : 0 < deltaF hQ L hL := by
  have : Finite W := hQ.1
  obtain ⟨m, ⟨b₀, rfl⟩, hmmin⟩ :=
    (Set.finite_range (deltaRep hQ L hL)).exists_minimal (Set.range_nonempty _)
  have hle : deltaRep hQ L hL b₀ ≤ sInf (Set.range (deltaRep hQ L hL)) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨b, rfl⟩
    by_contra hlt; rw [not_le] at hlt
    exact hlt.not_ge (hmmin ⟨b, rfl⟩ hlt.le)
  rw [deltaF_def]
  exact mul_pos (by norm_num) ((deltaRep_pos hQ L hL b₀).trans_le hle)

/-- `MetricModalLogic.deltaF` is strictly smaller than `deltaRep hQ L hL b` for every `b : W`. -/
theorem deltaF_lt_deltaRep (b : W) : deltaF hQ L hL < deltaRep hQ L hL b := by
  have hbdd : BddBelow (Set.range (deltaRep hQ L hL)) :=
    ⟨0, by rintro _ ⟨c, rfl⟩; exact (deltaRep_pos hQ L hL c).le⟩
  have hinf_pos : 0 < sInf (Set.range (deltaRep hQ L hL)) := by
    have hpos := deltaF_pos hQ L hL; rw [deltaF_def] at hpos; linarith
  have hinf_le := csInf_le hbdd ⟨b, rfl⟩
  rw [deltaF_def]; linarith

/-- `MetricModalLogic.deltaF` is strictly smaller than `deltaPt (repPt b)` for every `b : W`. -/
theorem deltaF_lt_deltaPt_repPt (b : W) :
    deltaF hQ L hL < deltaPt hQ L hL (repPt hQ L hL b) :=
  (deltaF_lt_deltaRep hQ L hL b).trans_le (deltaRep_le_deltaPt hQ L hL b)

/-- `MetricModalLogic.deltaF` is strictly less than `1 / 2`. -/
theorem deltaF_lt_half : deltaF hQ L hL < 1 / 2 := by
  let b : W := Classical.arbitrary W
  have h3 : 1 / L < 1 / 2 := by
    rw [one_div_lt_one_div (by linarith) (by norm_num)]; exact hL
  exact (deltaF_lt_deltaRep hQ L hL b).trans_le ((deltaRep_le hQ L hL b).trans h3.le)

/-- Points within `deltaF` of `repPt b` satisfy `b ≤ diskHandleMap z`. -/
theorem le_map_of_dist_repPt_lt_deltaF (b : W)
    {z : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}}
    (hz : dist (repPt hQ L hL b) z < deltaF hQ L hL) : b ≤ diskHandleMap hQ L hL z := by
  rw [← diskHandleMap_repPt hQ L hL b]
  exact map_le_of_dist_lt_deltaPt hQ L hL (hz.trans (deltaF_lt_deltaPt_repPt hQ L hL b))

/-- Symmetric jump-edge relation between points `u, v ∈ X` with `1 ≤ dist u v` and one endpoint
at a representative `repPt b`. -/
def jumpEdge (S : W → W → Prop)
    (u v : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) : Prop :=
  (∃ b : W, v = repPt hQ L hL b ∧ S (diskHandleMap hQ L hL u) b ∧ 1 ≤ dist u v) ∨
    (∃ a : W, u = repPt hQ L hL a ∧ S (diskHandleMap hQ L hL v) a ∧ 1 ≤ dist u v)

/-- Definitional unfolding of `MetricModalLogic.jumpEdge`. -/
theorem jumpEdge_def (S : W → W → Prop)
    (u v : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) :
    jumpEdge hQ L hL S u v =
      ((∃ b : W, v = repPt hQ L hL b ∧ S (diskHandleMap hQ L hL u) b ∧ 1 ≤ dist u v) ∨
        (∃ a : W, u = repPt hQ L hL a ∧ S (diskHandleMap hQ L hL v) a ∧ 1 ≤ dist u v)) := rfl

/-- `MetricModalLogic.jumpEdge` is symmetric. -/
theorem jumpEdge_symm (S : W → W → Prop)
    (u v : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL})
    (h : jumpEdge hQ L hL S u v) : jumpEdge hQ L hL S v u := by
  rw [jumpEdge_def] at h ⊢
  rcases h with ⟨b, rfl, hS, hdist⟩ | ⟨a, rfl, hS, hdist⟩
  · exact Or.inr ⟨b, rfl, hS, by rwa [dist_comm]⟩
  · exact Or.inl ⟨a, rfl, hS, by rwa [dist_comm]⟩

/-- Symmetric jump length `1 - (1 / 2) * min (min (deltaPt u) (deltaPt v)) deltaF`. -/
noncomputable def jumpLen
    (u v : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) : ℝ :=
  1 - (1 / 2 : ℝ) * min (min (deltaPt hQ L hL u) (deltaPt hQ L hL v)) (deltaF hQ L hL)

/-- Definitional unfolding of `MetricModalLogic.jumpLen`. -/
theorem jumpLen_def (u v : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) :
    jumpLen hQ L hL u v =
      1 - (1 / 2 : ℝ) *
        min (min (deltaPt hQ L hL u) (deltaPt hQ L hL v)) (deltaF hQ L hL) := rfl

/-- `MetricModalLogic.jumpLen` is symmetric in its two point arguments. -/
theorem jumpLen_comm (u v : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) :
    jumpLen hQ L hL u v = jumpLen hQ L hL v u := by
  rw [jumpLen_def, jumpLen_def, min_comm (deltaPt hQ L hL u) (deltaPt hQ L hL v)]

/-- Every jump length strictly exceeds `1 / 2`. -/
theorem jumpLen_gt_half (u v : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) :
    (1 / 2 : ℝ) < jumpLen hQ L hL u v := by
  rw [jumpLen_def]
  have hle : min (min (deltaPt hQ L hL u) (deltaPt hQ L hL v)) (deltaF hQ L hL) ≤
      deltaF hQ L hL := min_le_right _ _
  linarith [deltaF_lt_half hQ L hL]

/-- Every jump length is strictly less than `1`. -/
theorem jumpLen_lt_one (u v : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) :
    jumpLen hQ L hL u v < 1 := by
  rw [jumpLen_def]
  have hmin_pos : 0 < min (min (deltaPt hQ L hL u) (deltaPt hQ L hL v)) (deltaF hQ L hL) :=
    lt_min (lt_min (deltaPt_pos hQ L hL u) (deltaPt_pos hQ L hL v)) (deltaF_pos hQ L hL)
  linarith

/-- On a jump into a representative point `repPt b`, `jumpLen` reduces to
`1 - (1 / 2) * min (deltaPt x) deltaF`. -/
@[simp, grind =]
theorem jumpLen_repPt_right
    (x : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) (b : W) :
    jumpLen hQ L hL x (repPt hQ L hL b) =
      1 - (1 / 2 : ℝ) * min (deltaPt hQ L hL x) (deltaF hQ L hL) := by
  rw [jumpLen_def, min_assoc, min_eq_right (deltaF_lt_deltaPt_repPt hQ L hL b).le]

/-- On a jump out of a representative point `repPt a`, `jumpLen` reduces to
`1 - (1 / 2) * min (deltaPt y) deltaF`. -/
@[simp, grind =]
theorem jumpLen_repPt_left (a : W)
    (y : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) :
    jumpLen hQ L hL (repPt hQ L hL a) y =
      1 - (1 / 2 : ℝ) * min (deltaPt hQ L hL y) (deltaF hQ L hL) := by
  rw [jumpLen_comm, jumpLen_repPt_right]

/-- Jump-altered metric space structure on `diskHandleSet`. -/
@[instance_reducible]
noncomputable def jumpMetric (S : W → W → Prop) :
    MetricSpace {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL} :=
  jumpMetricSpace (jumpEdge hQ L hL S) (jumpLen hQ L hL)
    (jumpEdge_symm hQ L hL S) (fun u v _ ↦ jumpLen_comm hQ L hL u v)
    ⟨1 / 2, by norm_num, fun u v _ ↦ (jumpLen_gt_half hQ L hL u v).le⟩

/-- Definitional unfolding of `MetricModalLogic.jumpMetric`. -/
theorem jumpMetric_def (S : W → W → Prop) :
    jumpMetric hQ L hL S =
      jumpMetricSpace (jumpEdge hQ L hL S) (jumpLen hQ L hL)
        (jumpEdge_symm hQ L hL S) (fun u v _ ↦ jumpLen_comm hQ L hL u v)
        ⟨1 / 2, by norm_num, fun u v _ ↦ (jumpLen_gt_half hQ L hL u v).le⟩ := rfl

/-- The distance function of `MetricModalLogic.jumpMetric` is `jumpDist`. -/
@[simp] theorem jumpMetric_dist (S : W → W → Prop)
    (x y : {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) :
    @dist {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}
      (jumpMetric hQ L hL S).toDist x y =
      jumpDist (jumpEdge hQ L hL S) (jumpLen hQ L hL) x y := rfl

/-- The topology induced by `MetricModalLogic.jumpMetric` equals the Euclidean subspace topology. -/
theorem jumpMetric_toTopologicalSpace (S : W → W → Prop) :
    (jumpMetric hQ L hL S).toUniformSpace.toTopologicalSpace =
      (inferInstance :
        TopologicalSpace {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}) := rfl

/-- The jump-altered metric space `(X, d_J)` is connected. -/
theorem jumpMetric_connected (S : W → W → Prop) :
    @ConnectedSpace {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}
      (jumpMetric hQ L hL S).toUniformSpace.toTopologicalSpace := by
  rw [jumpMetric_toTopologicalSpace]; exact (disk_handle_connected_compact_cpMorphism hQ L hL).1

/-- The jump-altered metric space `(X, d_J)` is compact. -/
theorem jumpMetric_compact (S : W → W → Prop) :
    @CompactSpace {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL}
      (jumpMetric hQ L hL S).toUniformSpace.toTopologicalSpace := by
  rw [jumpMetric_toTopologicalSpace]; exact (disk_handle_connected_compact_cpMorphism hQ L hL).2.1

/-- `MetricModalLogic.diskHandleMap` remains a cp-morphism with respect to the jump metric
`MetricModalLogic.jumpMetric`. -/
theorem jumpMetric_cpMorphism (S : W → W → Prop) :
    @IsCpMorphism {p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ L hL} W
      (jumpMetric hQ L hL S).toUniformSpace.toTopologicalSpace _ (diskHandleMap hQ L hL) :=
  (disk_handle_connected_compact_cpMorphism hQ L hL).2.2.of_topology_eq
    (jumpMetric_toTopologicalSpace hQ L hL S).symm

/-- `MetricModalLogic.diskHandleMap` is a p-morphism from `(X, d_J < 1)` onto `(W, S)`. -/
theorem jumpMetric_pMorphism (S : W → W → Prop)
    (hSrefl : ∀ a, S a a) (hSsymm : ∀ a b, S a b → S b a)
    (hScomp : ∀ a b c, S a b → b ≤ c → S a c) :
    IsPMorphism (fun (_ : Unit) ↦ @metricRel _ (jumpMetric hQ L hL S) 1)
      (fun (_ : Unit) ↦ S) (diskHandleMap hQ L hL) := by
  rw [isPMorphism_iff]
  constructor
  · intro _ x y hxy
    rw [@metricRel_iff _ (jumpMetric hQ L hL S), jumpMetric_dist] at hxy
    rcases jumpDist_lt_one_cases (fun u v _ ↦ jumpLen_gt_half hQ L hL u v) hxy with
      hdist | ⟨u, v, huvE, _, hsum⟩
    · exact (neighbours_properties hQ S hSrefl hSsymm hScomp L hL
        (hdist.trans (by linarith))).2.1
    · have hSuv : S (diskHandleMap hQ L hL u) (diskHandleMap hQ L hL v) := by
        rw [jumpEdge_def] at huvE
        rcases huvE with ⟨b, rfl, hS, _⟩ | ⟨a, rfl, hS, _⟩
        · rwa [diskHandleMap_repPt]
        · rw [diskHandleMap_repPt]; exact hSsymm _ _ hS
      set m := min (min (deltaPt hQ L hL u) (deltaPt hQ L hL v)) (deltaF hQ L hL)
      have hm_u : m ≤ deltaPt hQ L hL u := (min_le_left _ _).trans (min_le_left _ _)
      have hm_v : m ≤ deltaPt hQ L hL v := (min_le_left _ _).trans (min_le_right _ _)
      have hm_pos : 0 < m :=
        lt_min (lt_min (deltaPt_pos hQ L hL u) (deltaPt_pos hQ L hL v)) (deltaF_pos hQ L hL)
      rw [jumpLen_def] at hsum
      have hux_dist : dist u x < deltaPt hQ L hL u := by
        rw [dist_comm]; linarith [show (0 : ℝ) ≤ dist v y from dist_nonneg]
      have hvy_dist : dist v y < deltaPt hQ L hL v := by
        linarith [show (0 : ℝ) ≤ dist x u from dist_nonneg]
      exact rel_mono_of_s4uc1 hSsymm hScomp
        (map_le_of_dist_lt_deltaPt hQ L hL hux_dist)
        (map_le_of_dist_lt_deltaPt hQ L hL hvy_dist) hSuv
  · intro _ x b hSxb
    refine ⟨repPt hQ L hL b, ?_, diskHandleMap_repPt hQ L hL b⟩
    rw [@metricRel_iff _ (jumpMetric hQ L hL S), jumpMetric_dist]
    by_cases hlt : dist x (repPt hQ L hL b) < 1
    · exact (jumpDist_le_dist (jumpEdge hQ L hL S) (jumpLen hQ L hL) x _).trans_lt hlt
    · rw [not_lt] at hlt
      have hE : jumpEdge hQ L hL S x (repPt hQ L hL b) := by
        rw [jumpEdge_def]; exact Or.inl ⟨b, rfl, hSxb, hlt⟩
      have hle := @jumpDist_le_of_edge _ _ (jumpEdge hQ L hL S) (jumpLen hQ L hL)
        x (repPt hQ L hL b) hE (by linarith [jumpLen_gt_half hQ L hL x (repPt hQ L hL b)])
      exact hle.trans_lt (jumpLen_lt_one hQ L hL x (repPt hQ L hL b))

end JumpMetricConstruction

/-- Every nonempty suitable quasipark frame `(W, ≤, S)` admits a connected compact metric space
`(X, m)` and a surjective map `f : X → W` that is simultaneously a cp-morphism for `(X, ≤)`
and a p-morphism from `(X, d < 1)` onto `(W, S)`. -/
theorem exists_connected_compact_metricSpace_of_suitableFrame
    (W : Type*) [Preorder W] [Nonempty W] (hQ : IsQuasipark W)
    (S : W → W → Prop)
    (hSrefl : ∀ a, S a a) (hSsymm : ∀ a b, S a b → S b a)
    (hScomp : ∀ a b c, S a b → b ≤ c → S a c) :
    ∃ (X : Type) (m : MetricSpace X),
      @ConnectedSpace X m.toUniformSpace.toTopologicalSpace ∧
      @CompactSpace X m.toUniformSpace.toTopologicalSpace ∧
      ∃ f : X → W,
        Function.Surjective f ∧
        @IsCpMorphism X W m.toUniformSpace.toTopologicalSpace _ f ∧
        IsPMorphism (fun (_ : Unit) ↦ @metricRel X m 1) (fun (_ : Unit) ↦ S) f := by
  have hL : (2 : ℝ) < 3 := by norm_num
  refine ⟨{p : EuclideanSpace ℝ (Fin 3) // p ∈ diskHandleSet hQ 3 hL},
    jumpMetric hQ 3 hL S, jumpMetric_connected hQ 3 hL S, jumpMetric_compact hQ 3 hL S,
    diskHandleMap hQ 3 hL, (jumpMetric_cpMorphism hQ 3 hL S).surjective,
    jumpMetric_cpMorphism hQ 3 hL S,
    jumpMetric_pMorphism hQ 3 hL S hSrefl hSsymm hScomp⟩

end MetricModalLogic
