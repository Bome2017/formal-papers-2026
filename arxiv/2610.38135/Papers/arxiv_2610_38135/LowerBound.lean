module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Giannitsi and José Madrid,
   "Exponential decay of threshold correlations for symmetric periodic functions",
   arXiv:2610.38135 (v1), https://arxiv.org/abs/2610.38135. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38135.Defs

/-!
# The Universal Exponential Lower Bound for Threshold Correlations

This module formalizes Section 3 (`\label{sec:lower}`) of Christina Giannitsi and José Madrid,
*"Exponential decay of threshold correlations for symmetric periodic functions"*
(`arXiv:2610.38135v1`), establishing the universal exponential lower bound `4 ρ_α^n` for common
threshold correlations of antipodal waves across arbitrary `n`-tuples of nonzero integer
frequencies and `n`-element sets of positive integer frequencies:

1. **Finite unions of open arcs and 1D torus difference-set estimate**:
   `Papers.arxiv_2610_38135.IsFiniteUnionOpenArcs` characterizes finite unions of open arcs on
   `UnitAddCircle` (`𝕋 = ℝ / ℤ`), establishes closure under finite unions, finite intersections,
   negations, open metric balls, and nonzero integer-dilation preimages, proves
   `volume (closure E - closure E) = volume (E - E)`
   (`Papers.arxiv_2610_38135.IsFiniteUnionOpenArcs.volume_closure_sub_closure`), and proves the
   one-dimensional torus difference-set inequality `min 1 (2 * volume.real E) ≤ volume.real (E - E)`
   (`Papers.arxiv_2610_38135.IsFiniteUnionOpenArcs.measureReal_sub_self_ge_min`) via the
   topological boundary translation argument on `𝕋`.
2. **Nonzero integer frequency lists with repetitions**:
   `Papers.arxiv_2610_38135.volume_real_zsmul_threshold_ge` (and its `List ℤ` counterpart
   `volume_real_list_zsmul_threshold_ge`) combines product-torus averaging of
   antipodal open boxes `(0, ρ_α)^n` and `(1 / 2, 1 / 2 + ρ_α)^n` on `UnitAddTorus (Fin n)` with
   the difference-set inequality to obtain `4 * ρ_α^n ≤ m({t | ∀ i, f(a_i t) > α} ∪
   {t | ∀ i, f(a_i t) < -α})` for any tuple of nonzero integers `a_1, ..., a_n`.
3. **Universal lower bound for `P_α(A)` and `F_α(n)`**:
   `Papers.arxiv_2610_38135.four_mul_thresholdRadius_pow_le_thresholdProb` and
   `Papers.arxiv_2610_38135.four_mul_thresholdRadius_pow_le_minThresholdProb` prove
   `P_α(A) ≥ 4 ρ_α^n` for every `n`-element subset `A ⊂ ℕ_{≥ 1}` (`n ≥ 1`) and consequently
   `F_α(n) ≥ 4 ρ_α^n` (hence `F_α(n) > 0`, `Papers.arxiv_2610_38135.minThresholdProb_pos`).

## Main declarations

* `Papers.arxiv_2610_38135.IsFiniteUnionOpenArcs`,
  `Papers.arxiv_2610_38135.IsFiniteUnionOpenArcs.isOpen`,
  `Papers.arxiv_2610_38135.IsFiniteUnionOpenArcs.volume_closure_sub_closure`,
  `Papers.arxiv_2610_38135.IsFiniteUnionOpenArcs.measureReal_sub_self_ge_min`
* `Papers.arxiv_2610_38135.volume_real_zsmul_threshold_ge`,
  `Papers.arxiv_2610_38135.volume_real_list_zsmul_threshold_ge`
* `Papers.arxiv_2610_38135.four_mul_thresholdRadius_pow_le_thresholdProb`,
  `Papers.arxiv_2610_38135.four_mul_thresholdRadius_pow_card_le_thresholdProb`,
  `Papers.arxiv_2610_38135.thresholdProb_pos`
* `Papers.arxiv_2610_38135.four_mul_thresholdRadius_pow_le_minThresholdProb`,
  `Papers.arxiv_2610_38135.minThresholdProb_pos`

## Source correspondence

* Section 3, 1D torus difference-set estimate `m(E - E) ≥ min{1, 2 m(E)}` for finite unions of
  open arcs: `Papers.arxiv_2610_38135.IsFiniteUnionOpenArcs`,
  `Papers.arxiv_2610_38135.IsFiniteUnionOpenArcs.volume_closure_sub_closure`,
  `Papers.arxiv_2610_38135.IsFiniteUnionOpenArcs.measureReal_sub_self_ge_min`.
* Section 3, `\label{prop:lower}` and Section 1.1, `\label{eq:main-lower}`:
  `Papers.arxiv_2610_38135.four_mul_thresholdRadius_pow_le_thresholdProb`,
  `Papers.arxiv_2610_38135.four_mul_thresholdRadius_pow_card_le_thresholdProb`,
  `Papers.arxiv_2610_38135.four_mul_thresholdRadius_pow_le_minThresholdProb`,
  `Papers.arxiv_2610_38135.minThresholdProb_pos`.
* Section 3, Remark 3.2 (nonzero integer frequencies with repetitions):
  `Papers.arxiv_2610_38135.volume_real_zsmul_threshold_ge`,
  `Papers.arxiv_2610_38135.volume_real_list_zsmul_threshold_ge`.
-/

public noncomputable section

open MeasureTheory Set
open scoped Pointwise Topology ENNReal

namespace Papers.arxiv_2610_38135

/-! ### Private real-interval and unit-circle helpers -/

private def IsFiniteUnionIoo (U : Set ℝ) : Prop :=
  ∃ S : Finset (ℝ × ℝ), U = ⋃ p ∈ S, Ioo p.1 p.2

private lemma isFiniteUnionIoo_empty : IsFiniteUnionIoo ∅ :=
  ⟨∅, by simp⟩

private lemma isFiniteUnionIoo_Ioo (a b : ℝ) : IsFiniteUnionIoo (Ioo a b) :=
  ⟨{(a, b)}, by simp⟩

private lemma IsFiniteUnionIoo.union {U₁ U₂ : Set ℝ}
    (h₁ : IsFiniteUnionIoo U₁) (h₂ : IsFiniteUnionIoo U₂) :
    IsFiniteUnionIoo (U₁ ∪ U₂) := by
  classical
  obtain ⟨S₁, rfl⟩ := h₁
  obtain ⟨S₂, rfl⟩ := h₂
  exact ⟨S₁ ∪ S₂, (Finset.set_biUnion_union S₁ S₂ fun p ↦ Ioo p.1 p.2).symm⟩

private lemma IsFiniteUnionIoo.biUnion {ι : Type*} (I : Finset ι) {F : ι → Set ℝ}
    (hF : ∀ i ∈ I, IsFiniteUnionIoo (F i)) :
    IsFiniteUnionIoo (⋃ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isFiniteUnionIoo_empty
  | @insert i₀ J hi₀ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hF i₀ (Finset.mem_insert_self i₀ J)).union
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma IsFiniteUnionIoo.inter {U₁ U₂ : Set ℝ}
    (h₁ : IsFiniteUnionIoo U₁) (h₂ : IsFiniteUnionIoo U₂) :
    IsFiniteUnionIoo (U₁ ∩ U₂) := by
  classical
  obtain ⟨S₁, rfl⟩ := h₁
  obtain ⟨S₂, rfl⟩ := h₂
  refine ⟨(S₁ ×ˢ S₂).image fun pq ↦ (max pq.1.1 pq.2.1, min pq.1.2 pq.2.2), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨p, hp, hx₁⟩, ⟨q, hq, hx₂⟩⟩
    exact ⟨(max p.1 q.1, min p.2 q.2), ⟨(p, q), ⟨hp, hq⟩, rfl⟩,
      ⟨max_lt hx₁.1 hx₂.1, lt_min hx₁.2 hx₂.2⟩⟩
  · rintro ⟨_, ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩, hx₁, hx₂⟩
    rw [max_lt_iff] at hx₁
    rw [lt_min_iff] at hx₂
    exact ⟨⟨p, hp, hx₁.1, hx₂.1⟩, ⟨q, hq, hx₁.2, hx₂.2⟩⟩

private lemma norm_coe_le_abs_unitAddCircle (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  rw [UnitAddCircle.norm_eq]
  have hround : |t - round t| ≤ 1 / 2 := abs_sub_round t
  by_cases h0 : round t = 0
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ |(round t : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have htri : |(round t : ℝ)| - |t - round t| ≤ |t| := by
      have := abs_sub_abs_le_abs_sub (round t : ℝ) (round t - t)
      rwa [sub_sub_cancel, abs_sub_comm] at this
    linarith

private lemma norm_half_unitAddCircle : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
  have h := triangleWaveReal_half
  rw [triangleWaveReal_eq] at h
  linarith

private lemma neg_half_eq_half_unitAddCircle :
    -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [neg_eq_iff_add_eq_zero, ← AddCircle.coe_add]
  norm_num [AddCircle.coe_period]

private lemma image_coe_Ioo_neg_one_two :
    ((↑) : ℝ → UnitAddCircle) '' Ioo (-1 : ℝ) 2 = univ := by
  ext x
  simp only [mem_image, mem_Ioo, mem_univ, iff_true]
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨t - round t, ?_, by simp⟩
  have h := abs_sub_round t
  rw [abs_le] at h
  exact ⟨by linarith, by linarith⟩

private lemma eq_image_preimage_inter_Ioo (E : Set UnitAddCircle) :
    E = ((↑) : ℝ → UnitAddCircle) '' (((↑) : ℝ → UnitAddCircle) ⁻¹' E ∩ Ioo (-1 : ℝ) 2) := by
  ext x
  simp only [mem_image, mem_inter_iff, mem_preimage]
  constructor
  · intro hx
    have hx_univ : x ∈ ((↑) : ℝ → UnitAddCircle) '' Ioo (-1 : ℝ) 2 := by
      rw [image_coe_Ioo_neg_one_two]; trivial
    obtain ⟨s, hs, rfl⟩ := hx_univ
    exact ⟨s, ⟨hx, hs⟩, rfl⟩
  · rintro ⟨s, ⟨hs, -⟩, rfl⟩
    exact hs

private lemma preimage_image_coe_Ioo_inter (a b : ℝ) :
    ((↑) : ℝ → UnitAddCircle) ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Ioo a b) ∩ Ioo (-1 : ℝ) 2 =
      ⋃ k ∈ Finset.Icc (⌊a⌋ - 2) (⌊b⌋ + 1), Ioo (max (-1) (a - k)) (min 2 (b - k)) := by
  ext s
  simp only [mem_inter_iff, mem_preimage, mem_image, mem_Ioo, mem_iUnion, Finset.mem_Icc,
    exists_prop]
  constructor
  · rintro ⟨⟨u, ⟨hu₁, hu₂⟩, hus⟩, hs₁, hs₂⟩
    have hdiff : -u + s ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq.mp hus
    rw [AddSubgroup.mem_zmultiples_iff] at hdiff
    obtain ⟨m, hm⟩ := hdiff
    rw [zsmul_one] at hm
    set k : ℤ := -m
    have hu_eq : u = s + (k : ℝ) := by
      dsimp only [k]
      push_cast
      linarith
    have hk_lo_real : ((⌊a⌋ - 2 : ℤ) : ℝ) < (k : ℝ) := by
      push_cast
      linarith [Int.floor_le a]
    have hk_hi_real : (k : ℝ) < ((⌊b⌋ + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.lt_floor_add_one b]
    have hk_lo : ⌊a⌋ - 2 ≤ k := by
      have : ⌊a⌋ - 2 < k := by exact_mod_cast hk_lo_real
      omega
    have hk_hi : k ≤ ⌊b⌋ + 1 := by
      have : k < ⌊b⌋ + 2 := by exact_mod_cast hk_hi_real
      omega
    exact ⟨k, ⟨hk_lo, hk_hi⟩, max_lt hs₁ (by linarith), lt_min hs₂ (by linarith)⟩
  · rintro ⟨k, -, hlo, hhi⟩
    rw [max_lt_iff] at hlo
    rw [lt_min_iff] at hhi
    refine ⟨⟨s + k, ⟨by linarith, by linarith⟩, ?_⟩, hlo.1, hhi.1⟩
    rw [AddCircle.coe_add, ← zsmul_one k, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero,
      add_zero]

private lemma closure_image_coe_Ioo {a b : ℝ} (hab : a < b) :
    closure (((↑) : ℝ → UnitAddCircle) '' Ioo a b) = ((↑) : ℝ → UnitAddCircle) '' Icc a b := by
  have hcont : Continuous ((↑) : ℝ → UnitAddCircle) := AddCircle.continuous_mk' 1
  apply Subset.antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hcont).isClosed
  · calc
      ((↑) : ℝ → UnitAddCircle) '' Icc a b
        = ((↑) : ℝ → UnitAddCircle) '' closure (Ioo a b) := by rw [closure_Ioo hab.ne]
      _ ⊆ closure (((↑) : ℝ → UnitAddCircle) '' Ioo a b) :=
        image_closure_subset_closure_image hcont

private lemma closure_finset_biUnion {ι : Type*} (S : Finset ι) (F : ι → Set UnitAddCircle) :
    closure (⋃ i ∈ S, F i) = ⋃ i ∈ S, closure (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i₀ J _ ih => simp [closure_union, ih]

private lemma volume_singleton_unitAddCircle (x : UnitAddCircle) :
    volume ({x} : Set UnitAddCircle) = 0 := by
  rw [← Metric.closedBall_zero (x := x), AddCircle.volume_closedBall]
  simp

private lemma volume_eq_zero_of_finite_unitAddCircle {F : Set UnitAddCircle} (hF : F.Finite) :
    volume F = 0 := by
  refine hF.induction_on_subset F (by simp) fun {x s} _ _ _ ih ↦ nonpos_iff_eq_zero.mp ?_
  calc
    volume (insert x s) = volume ({x} ∪ s) := by rw [singleton_union]
    _ ≤ volume ({x} : Set UnitAddCircle) + volume s := measure_union_le _ _
    _ = 0 := by rw [volume_singleton_unitAddCircle, ih, add_zero]

private lemma connectedSpace_unitAddCircle : ConnectedSpace UnitAddCircle :=
  QuotientAddGroup.mk_surjective.connectedSpace (AddCircle.continuous_mk' 1)

/-- Topological boundary translation inequality on `UnitAddCircle`: for any open subset `E ⊆ 𝕋`
satisfying `volume (closure E - closure E) = volume (E - E)`, the difference set `E - E` has
normalized Lebesgue measure at least `min 1 (2 * volume.real E)`. -/
private lemma measureReal_sub_self_ge_min_of_isOpen {E : Set UnitAddCircle}
    (hE_open : IsOpen E) (hvol : volume (closure E - closure E) = volume (E - E)) :
    min 1 (2 * volume.real E) ≤ volume.real (E - E) := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · simp
  set K : Set UnitAddCircle := closure E
  set D : Set UnitAddCircle := K - K
  have hK_compact : IsCompact K := isClosed_closure.isCompact
  have hD_compact : IsCompact D := by
    have hD_eq : D = (fun p : UnitAddCircle × UnitAddCircle ↦ p.1 - p.2) '' (K ×ˢ K) := by
      ext z
      simp [D, mem_sub]
    rw [hD_eq]
    exact (hK_compact.prod hK_compact).image (continuous_fst.sub continuous_snd)
  have hD_closed : IsClosed D := hD_compact.isClosed
  have hD_ne : D.Nonempty := hE_ne.closure.sub hE_ne.closure
  have hvol_real : volume.real D = volume.real (E - E) := by
    simp only [measureReal_def, D, K, hvol]
  by_cases hD_univ : D = univ
  · rw [← hvol_real, hD_univ]
    have huniv : volume.real (univ : Set UnitAddCircle) = 1 := by simp [measureReal_def]
    rw [huniv]
    exact min_le_left _ _
  · have : ConnectedSpace UnitAddCircle := connectedSpace_unitAddCircle
    have hfront : (frontier D).Nonempty := nonempty_frontier_iff.mpr ⟨hD_ne, hD_univ⟩
    obtain ⟨u, hu_front⟩ := hfront
    rw [frontier, hD_closed.closure_eq, mem_sdiff] at hu_front
    obtain ⟨hu_D, hu_not_int⟩ := hu_front
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.mp hu_D
    set E₁ : Set UnitAddCircle := (-a) +ᵥ E
    set E₂ : Set UnitAddCircle := (-b) +ᵥ E
    have hE₁_sub : E₁ ⊆ D := by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hxa : (-a) +ᵥ x = x - a := by rw [vadd_eq_add]; abel
      rw [hxa]
      exact sub_mem_sub (subset_closure hx) ha
    have hE₂_sub : E₂ ⊆ D := by
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      have hyb : (-b) +ᵥ y = y - b := by rw [vadd_eq_add]; abel
      rw [hyb]
      exact sub_mem_sub (subset_closure hy) hb
    have hdisj : Disjoint E₁ E₂ := by
      rw [Set.disjoint_left]
      rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hzy⟩
      change -b + y = -a + x at hzy
      have hxy : x - y = u := by
        rw [← hab]
        calc
          x - y = (-a + x) - (-b + y) + (a - b) := by abel
          _ = (-b + y) - (-b + y) + (a - b) := by rw [hzy]
          _ = a - b := by abel
      have hu_mem : u ∈ E - E := hxy ▸ sub_mem_sub hx hy
      have hint : E - E ⊆ interior D :=
        interior_maximal (sub_subset_sub subset_closure subset_closure) hE_open.sub_left
      exact hu_not_int (hint hu_mem)
    have hE₂_meas : MeasurableSet E₂ := (hE_open.vadd (-b)).measurableSet
    have hvol₁ : volume.real E₁ = volume.real E := by simp [E₁, measureReal_def, measure_vadd]
    have hvol₂ : volume.real E₂ = volume.real E := by simp [E₂, measureReal_def, measure_vadd]
    have hbound : 2 * volume.real E ≤ volume.real D := by
      calc
        2 * volume.real E = volume.real E₁ + volume.real E₂ := by linarith
        _ = volume.real (E₁ ∪ E₂) := (measureReal_union hdisj hE₂_meas).symm
        _ ≤ volume.real D := measureReal_mono (union_subset hE₁_sub hE₂_sub)
    rw [← hvol_real]
    exact (min_le_right 1 (2 * volume.real E)).trans hbound

/-! ### Section 3: Finite unions of open arcs and the 1D torus difference-set estimate -/

/-- A subset `E` of the unit circle `𝕋 = ℝ / ℤ` is a finite union of open arcs if it can be
represented as `⋃ p ∈ S, ((↑) : ℝ → UnitAddCircle) '' Ioo p.1 p.2` for a finite family `S` of real
endpoint pairs. -/
def IsFiniteUnionOpenArcs (E : Set UnitAddCircle) : Prop :=
  ∃ S : Finset (ℝ × ℝ), E = ⋃ p ∈ S, ((↑) : ℝ → UnitAddCircle) '' Ioo p.1 p.2

/-- Definitional unfolding of `IsFiniteUnionOpenArcs`. -/
theorem isFiniteUnionOpenArcs_def (E : Set UnitAddCircle) :
    IsFiniteUnionOpenArcs E =
      (∃ S : Finset (ℝ × ℝ), E = ⋃ p ∈ S, ((↑) : ℝ → UnitAddCircle) '' Ioo p.1 p.2) := by rfl

@[simp, grind =]
theorem isFiniteUnionOpenArcs_iff {E : Set UnitAddCircle} :
    IsFiniteUnionOpenArcs E ↔
      ∃ S : Finset (ℝ × ℝ), E = ⋃ p ∈ S, ((↑) : ℝ → UnitAddCircle) '' Ioo p.1 p.2 := by rfl

namespace IsFiniteUnionOpenArcs

private lemma iff_preimage_inter_Ioo {E : Set UnitAddCircle} :
    IsFiniteUnionOpenArcs E ↔
      IsFiniteUnionIoo (((↑) : ℝ → UnitAddCircle) ⁻¹' E ∩ Ioo (-1 : ℝ) 2) := by
  constructor
  · rintro ⟨S, rfl⟩
    have heq : ((↑) : ℝ → UnitAddCircle) ⁻¹'
        (⋃ p ∈ S, ((↑) : ℝ → UnitAddCircle) '' Ioo p.1 p.2) ∩ Ioo (-1 : ℝ) 2 =
        ⋃ p ∈ S, (((↑) : ℝ → UnitAddCircle) ⁻¹'
          (((↑) : ℝ → UnitAddCircle) '' Ioo p.1 p.2) ∩ Ioo (-1 : ℝ) 2) := by
      ext s
      simp only [mem_inter_iff, mem_preimage, mem_iUnion, exists_prop]
      exact ⟨fun ⟨⟨p, hp, hs₁⟩, hs₂⟩ ↦ ⟨p, hp, hs₁, hs₂⟩,
        fun ⟨p, hp, hs₁, hs₂⟩ ↦ ⟨⟨p, hp, hs₁⟩, hs₂⟩⟩
    rw [heq]
    refine IsFiniteUnionIoo.biUnion S fun p _ ↦ ?_
    rw [preimage_image_coe_Ioo_inter]
    exact IsFiniteUnionIoo.biUnion _ fun k _ ↦ isFiniteUnionIoo_Ioo _ _
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_⟩
    rw [eq_image_preimage_inter_Ioo E, hS, image_iUnion₂]

/-- The empty subset of `UnitAddCircle` is a finite union of open arcs. -/
theorem empty : IsFiniteUnionOpenArcs ∅ :=
  ⟨∅, by simp⟩

/-- The full circle `univ : Set UnitAddCircle` is a finite union of open arcs. -/
theorem univ : IsFiniteUnionOpenArcs univ :=
  ⟨{(-1, 2)}, by simp [image_coe_Ioo_neg_one_two]⟩

/-- The image of any real open interval `Ioo a b` in `UnitAddCircle` is a finite union of open
arcs. -/
theorem image_Ioo (a b : ℝ) : IsFiniteUnionOpenArcs (((↑) : ℝ → UnitAddCircle) '' Ioo a b) :=
  ⟨{(a, b)}, by simp⟩

/-- Every open metric ball on `UnitAddCircle` is a finite union of open arcs. -/
theorem ball (w : UnitAddCircle) (r : ℝ) : IsFiniteUnionOpenArcs (Metric.ball w r) := by
  obtain ⟨w₀, rfl⟩ := QuotientAddGroup.mk_surjective w
  suffices h : Metric.ball (w₀ : UnitAddCircle) r =
      ((↑) : ℝ → UnitAddCircle) '' Ioo (w₀ - r) (w₀ + r) by
    rw [h]
    exact image_Ioo _ _
  ext x
  simp only [Metric.mem_ball, dist_eq_norm, mem_image, mem_Ioo]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x - (w₀ : UnitAddCircle))
    set u : ℝ := y - round y
    have hu_coe : (u : UnitAddCircle) = x - (w₀ : UnitAddCircle) := by simp [u, hy]
    have hu_abs : |u| < r := by
      have hnorm : ‖(y : UnitAddCircle)‖ = |u| := UnitAddCircle.norm_eq (x := y)
      rw [← hnorm, hy]
      exact hx
    rw [abs_lt] at hu_abs
    refine ⟨w₀ + u, ⟨by linarith, by linarith⟩, ?_⟩
    rw [AddCircle.coe_add, hu_coe, add_sub_cancel]
  · rintro ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
    rw [← AddCircle.coe_sub]
    refine (norm_coe_le_abs_unitAddCircle (s - w₀)).trans_lt ?_
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Finite unions of open arcs on `UnitAddCircle` are open sets. -/
theorem isOpen {E : Set UnitAddCircle} (hE : IsFiniteUnionOpenArcs E) : IsOpen E := by
  obtain ⟨S, rfl⟩ := hE
  exact isOpen_biUnion fun p _ ↦ QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

/-- Finite unions of open arcs on `UnitAddCircle` are measurable sets. -/
theorem measurableSet {E : Set UnitAddCircle} (hE : IsFiniteUnionOpenArcs E) : MeasurableSet E :=
  hE.isOpen.measurableSet

/-- Finite unions of open arcs on `UnitAddCircle` are closed under binary union. -/
theorem union {E₁ E₂ : Set UnitAddCircle}
    (h₁ : IsFiniteUnionOpenArcs E₁) (h₂ : IsFiniteUnionOpenArcs E₂) :
    IsFiniteUnionOpenArcs (E₁ ∪ E₂) := by
  classical
  obtain ⟨S₁, rfl⟩ := h₁
  obtain ⟨S₂, rfl⟩ := h₂
  exact ⟨S₁ ∪ S₂,
    (Finset.set_biUnion_union S₁ S₂ fun p ↦ ((↑) : ℝ → UnitAddCircle) '' Ioo p.1 p.2).symm⟩

/-- Finite unions of open arcs on `UnitAddCircle` are closed under finite indexed unions. -/
theorem biUnion {ι : Type*} (I : Finset ι) {F : ι → Set UnitAddCircle}
    (hF : ∀ i ∈ I, IsFiniteUnionOpenArcs (F i)) :
    IsFiniteUnionOpenArcs (⋃ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using empty
  | @insert i₀ J _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hF i₀ (Finset.mem_insert_self i₀ J)).union
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Finite unions of open arcs on `UnitAddCircle` are closed under binary intersection. -/
theorem inter {E₁ E₂ : Set UnitAddCircle}
    (h₁ : IsFiniteUnionOpenArcs E₁) (h₂ : IsFiniteUnionOpenArcs E₂) :
    IsFiniteUnionOpenArcs (E₁ ∩ E₂) := by
  rw [iff_preimage_inter_Ioo] at h₁ h₂ ⊢
  have heq : ((↑) : ℝ → UnitAddCircle) ⁻¹' (E₁ ∩ E₂) ∩ Ioo (-1 : ℝ) 2 =
      (((↑) : ℝ → UnitAddCircle) ⁻¹' E₁ ∩ Ioo (-1 : ℝ) 2) ∩
        (((↑) : ℝ → UnitAddCircle) ⁻¹' E₂ ∩ Ioo (-1 : ℝ) 2) := by
    ext s
    simp [and_left_comm, and_assoc]
  rw [heq]
  exact h₁.inter h₂

/-- Finite unions of open arcs on `UnitAddCircle` are closed under finite indexed intersections. -/
theorem biInter {ι : Type*} (I : Finset ι) {F : ι → Set UnitAddCircle}
    (hF : ∀ i ∈ I, IsFiniteUnionOpenArcs (F i)) :
    IsFiniteUnionOpenArcs (⋂ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using univ
  | @insert i₀ J _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hF i₀ (Finset.mem_insert_self i₀ J)).inter
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Finite unions of open arcs on `UnitAddCircle` are closed under negation. -/
theorem preimage_neg {E : Set UnitAddCircle} (hE : IsFiniteUnionOpenArcs E) :
    IsFiniteUnionOpenArcs (Neg.neg ⁻¹' E) := by
  classical
  obtain ⟨S, rfl⟩ := hE
  refine ⟨S.image fun p ↦ (-p.2, -p.1), ?_⟩
  ext x
  simp only [mem_preimage, mem_iUnion, exists_prop, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, u, ⟨hu₁, hu₂⟩, hux⟩
    refine ⟨(-p.2, -p.1), ⟨p, hp, rfl⟩, -u, ⟨by linarith, by linarith⟩, ?_⟩
    rw [AddCircle.coe_neg, hux, neg_neg]
  · rintro ⟨_, ⟨p, hp, rfl⟩, u, ⟨hu₁, hu₂⟩, hux⟩
    refine ⟨p, hp, -u, ⟨by linarith, by linarith⟩, ?_⟩
    rw [AddCircle.coe_neg, hux]

/-- Finite unions of open arcs on `UnitAddCircle` are closed under preimage by any positive
natural-number dilation `k • ·` (`1 ≤ k`). -/
theorem preimage_nsmul {k : ℕ} (hk : 1 ≤ k) {E : Set UnitAddCircle}
    (hE : IsFiniteUnionOpenArcs E) :
    IsFiniteUnionOpenArcs ((k • ·) ⁻¹' E) := by
  classical
  obtain ⟨S, rfl⟩ := hE
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_int_pos : (0 : ℤ) < (k : ℤ) := by omega
  have hsingle (a b : ℝ) :
      (k • ·) ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Ioo a b) =
        ⋃ j ∈ Finset.range k,
          ((↑) : ℝ → UnitAddCircle) '' Ioo ((a + (j : ℝ)) / k) ((b + (j : ℝ)) / k) := by
    ext t
    simp only [mem_preimage, mem_image, mem_Ioo, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨u, ⟨hu₁, hu₂⟩, hut⟩
      obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at hut
      have hdiff : -u + (k : ℝ) * t₀ ∈ AddSubgroup.zmultiples (1 : ℝ) :=
        QuotientAddGroup.eq.mp hut
      rw [AddSubgroup.mem_zmultiples_iff] at hdiff
      obtain ⟨m, hm⟩ := hdiff
      rw [zsmul_one] at hm
      have hdiv := Int.emod_add_mul_ediv m (k : ℤ)
      have hmod_nonneg : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m hk_int_pos.ne'
      have hmod_lt : m % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos m hk_int_pos
      set j : ℕ := (m % (k : ℤ)).toNat
      have hj_lt : j < k := by omega
      have hj_cast : (j : ℤ) = m % (k : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      set q : ℤ := m / (k : ℤ)
      set s : ℝ := t₀ - (q : ℝ)
      have hks : (k : ℝ) * s = u + (j : ℝ) := by
        have hm_real : (m : ℝ) = (j : ℝ) + (k : ℝ) * (q : ℝ) := by
          have hcast := congrArg (Int.cast (R := ℝ)) hdiv
          rw [← hj_cast] at hcast
          push_cast at hcast
          exact hcast.symm
        dsimp only [s]
        linarith
      refine ⟨j, hj_lt, s, ⟨?_, ?_⟩, ?_⟩
      · rw [div_lt_iff₀ hk_pos]; linarith
      · rw [lt_div_iff₀ hk_pos]; linarith
      · dsimp only [s]
        rw [AddCircle.coe_sub, ← zsmul_one q, AddCircle.coe_zsmul, AddCircle.coe_period,
          zsmul_zero, sub_zero]
    · rintro ⟨j, _, s, ⟨hs₁, hs₂⟩, rfl⟩
      rw [div_lt_iff₀ hk_pos] at hs₁
      rw [lt_div_iff₀ hk_pos] at hs₂
      refine ⟨(k : ℝ) * s - j, ⟨by linarith, by linarith⟩, ?_⟩
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_sub, ← nsmul_one j,
        AddCircle.coe_nsmul, AddCircle.coe_period, nsmul_zero, sub_zero]
  rw [preimage_iUnion₂]
  refine biUnion S fun p _ ↦ ?_
  rw [hsingle]
  exact biUnion (Finset.range k) fun j _ ↦ image_Ioo _ _

/-- Finite unions of open arcs on `UnitAddCircle` are closed under preimage by any nonzero integer
dilation `m • ·` (`m ≠ 0`). -/
theorem preimage_zsmul {m : ℤ} (hm : m ≠ 0) {E : Set UnitAddCircle}
    (hE : IsFiniteUnionOpenArcs E) :
    IsFiniteUnionOpenArcs ((m • ·) ⁻¹' E) := by
  have hk : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · have hm_eq : m = -(m.natAbs : ℤ) := by omega
    have hpre : (m • ·) ⁻¹' E = (m.natAbs • ·) ⁻¹' (Neg.neg ⁻¹' E) := by
      ext t
      change m • t ∈ E ↔ -(m.natAbs • t) ∈ E
      conv_lhs => rw [hm_eq]
      rw [neg_zsmul, natCast_zsmul]
    rw [hpre]
    exact hE.preimage_neg.preimage_nsmul hk
  · have hm_eq : m = (m.natAbs : ℤ) := by omega
    have hpre : (m • ·) ⁻¹' E = (m.natAbs • ·) ⁻¹' E := by
      ext t
      change m • t ∈ E ↔ m.natAbs • t ∈ E
      conv_lhs => rw [hm_eq]
      rw [natCast_zsmul]
    rw [hpre]
    exact hE.preimage_nsmul hk

/-- For every finite union of open arcs `E` on `UnitAddCircle`, the difference set of its closure
has the same Haar measure as `E - E`. -/
theorem volume_closure_sub_closure {E : Set UnitAddCircle} (hE : IsFiniteUnionOpenArcs E) :
    volume (closure E - closure E) = volume (E - E) := by
  classical
  obtain ⟨S, rfl⟩ := hE
  let S' : Finset (ℝ × ℝ) := S.filter fun p ↦ p.1 < p.2
  have hfilter : (⋃ p ∈ S, ((↑) : ℝ → UnitAddCircle) '' Ioo p.1 p.2) =
      ⋃ p ∈ S', ((↑) : ℝ → UnitAddCircle) '' Ioo p.1 p.2 := by
    ext x
    simp only [mem_iUnion, exists_prop, S', Finset.mem_filter]
    constructor
    · rintro ⟨p, hp, u, hu, rfl⟩
      exact ⟨p, ⟨hp, hu.1.trans hu.2⟩, u, hu, rfl⟩
    · rintro ⟨p, ⟨hp, -⟩, hx⟩
      exact ⟨p, hp, hx⟩
  rw [hfilter]
  set E' : Set UnitAddCircle := ⋃ p ∈ S', ((↑) : ℝ → UnitAddCircle) '' Ioo p.1 p.2
  have hclos : closure E' = ⋃ p ∈ S', ((↑) : ℝ → UnitAddCircle) '' Icc p.1 p.2 := by
    rw [closure_finset_biUnion]
    refine iUnion₂_congr fun p hp ↦ closure_image_coe_Ioo (Finset.mem_filter.mp hp).2
  let B : Set UnitAddCircle :=
    ⋃ pq ∈ S' ×ˢ S',
      ({((pq.1.1 - pq.2.2 : ℝ) : UnitAddCircle),
        ((pq.1.2 - pq.2.1 : ℝ) : UnitAddCircle)} : Set UnitAddCircle)
  have hB_fin : B.Finite :=
    (S' ×ˢ S').finite_toSet.biUnion fun _ _ ↦ (finite_singleton _).insert _
  have hdiff_sub : (closure E' - closure E') \ (E' - E') ⊆ B := by
    rintro z ⟨hz_clos, hz_not⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz_clos
    rw [hclos] at hx hy
    simp only [mem_iUnion, exists_prop] at hx hy
    obtain ⟨p, hp, t₁, ht₁, rfl⟩ := hx
    obtain ⟨q, hq, t₂, ht₂, rfl⟩ := hy
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    rw [← AddCircle.coe_sub] at hz_not ⊢
    set s : ℝ := t₁ - t₂
    have hs_lo : p.1 - q.2 ≤ s := by linarith [ht₁.1, ht₂.2]
    have hs_hi : s ≤ p.2 - q.1 := by linarith [ht₁.2, ht₂.1]
    by_cases h_end : s = p.1 - q.2 ∨ s = p.2 - q.1
    · simp only [B, mem_iUnion, exists_prop, Finset.mem_product]
      refine ⟨(p, q), ⟨hp, hq⟩, ?_⟩
      rcases h_end with h1 | h2
      · exact Or.inl (congrArg _ h1)
      · exact Or.inr (congrArg _ h2)
    · push Not at h_end
      have hs_gt : p.1 - q.2 < s := lt_of_le_of_ne hs_lo h_end.1.symm
      have hs_lt : s < p.2 - q.1 := lt_of_le_of_ne hs_hi h_end.2
      set lo : ℝ := max q.1 (p.1 - s)
      set hi : ℝ := min q.2 (p.2 - s)
      set v : ℝ := (lo + hi) / 2
      set u : ℝ := v + s
      have hlo_lt_hi : lo < hi := by
        dsimp only [lo, hi]
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨hq_lt, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hlo1 : q.1 ≤ lo := le_max_left _ _
      have hlo2 : p.1 - s ≤ lo := le_max_right _ _
      have hhi1 : hi ≤ q.2 := min_le_left _ _
      have hhi2 : hi ≤ p.2 - s := min_le_right _ _
      have hv_mem : v ∈ Ioo q.1 q.2 := ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith⟩
      have hu_mem : u ∈ Ioo p.1 p.2 :=
        ⟨by dsimp only [u, v]; linarith, by dsimp only [u, v]; linarith⟩
      have hu_E' : (u : UnitAddCircle) ∈ E' := mem_biUnion hp ⟨u, hu_mem, rfl⟩
      have hv_E' : (v : UnitAddCircle) ∈ E' := mem_biUnion hq ⟨v, hv_mem, rfl⟩
      have huv : (u : UnitAddCircle) - (v : UnitAddCircle) = (s : UnitAddCircle) := by
        rw [← AddCircle.coe_sub]
        congr 1
        dsimp only [u]
        ring
      have hs_mem : (s : UnitAddCircle) ∈ E' - E' := by
        rw [← huv]
        exact sub_mem_sub hu_E' hv_E'
      exact False.elim (hz_not hs_mem)
  have hdiff_zero : volume ((closure E' - closure E') \ (E' - E')) = 0 :=
    measure_mono_null hdiff_sub (volume_eq_zero_of_finite_unitAddCircle hB_fin)
  apply le_antisymm
  · calc
      volume (closure E' - closure E')
        ≤ volume ((E' - E') ∪ ((closure E' - closure E') \ (E' - E'))) :=
          measure_mono fun z hz ↦ by
            by_cases h : z ∈ E' - E'
            · exact Or.inl h
            · exact Or.inr ⟨hz, h⟩
      _ ≤ volume (E' - E') + volume ((closure E' - closure E') \ (E' - E')) :=
          measure_union_le _ _
      _ = volume (E' - E') := by rw [hdiff_zero, add_zero]
  · exact measure_mono (sub_subset_sub subset_closure subset_closure)

/-- Real-valued Haar measure form of `IsFiniteUnionOpenArcs.volume_closure_sub_closure`. -/
theorem measureReal_closure_sub_closure {E : Set UnitAddCircle} (hE : IsFiniteUnionOpenArcs E) :
    volume.real (closure E - closure E) = volume.real (E - E) := by
  simp [measureReal_def, hE.volume_closure_sub_closure]

/-- One-dimensional torus difference-set estimate: every finite union of open arcs `E` on
`UnitAddCircle` satisfies `min 1 (2 * volume.real E) ≤ volume.real (E - E)`. -/
theorem measureReal_sub_self_ge_min {E : Set UnitAddCircle} (hE : IsFiniteUnionOpenArcs E) :
    min 1 (2 * volume.real E) ≤ volume.real (E - E) :=
  measureReal_sub_self_ge_min_of_isOpen hE.isOpen hE.volume_closure_sub_closure

end IsFiniteUnionOpenArcs

/-! ### Section 3: Universal lower bound for nonzero integer frequencies and `n`-sets in `ℕ` -/

private lemma norm_sub_lt_of_mem_ball {u₁ u₂ w : UnitAddCircle} {ρ : ℝ}
    (hu₁ : u₁ ∈ Metric.ball w (ρ / 2)) (hu₂ : u₂ ∈ Metric.ball w (ρ / 2)) :
    ‖u₁ - u₂‖ < ρ := by
  rw [Metric.mem_ball, dist_eq_norm] at hu₁ hu₂
  have hsplit : u₁ - u₂ = (u₁ - w) - (u₂ - w) := by abel
  rw [hsplit]
  linarith [norm_sub_le (u₁ - w) (u₂ - w)]

private lemma norm_sub_half_lt_of_mem_ball_left {u₁ u₂ w : UnitAddCircle} {ρ : ℝ}
    (hu₁ : u₁ ∈ Metric.ball w (ρ / 2))
    (hu₂ : u₂ ∈ Metric.ball (w + ((1 / 2 : ℝ) : UnitAddCircle)) (ρ / 2)) :
    ‖u₁ - u₂ - ((1 / 2 : ℝ) : UnitAddCircle)‖ < ρ := by
  rw [Metric.mem_ball, dist_eq_norm] at hu₁ hu₂
  have hsplit : u₁ - u₂ - ((1 / 2 : ℝ) : UnitAddCircle) =
      (u₁ - w) - (u₂ - (w + ((1 / 2 : ℝ) : UnitAddCircle))) := by
    rw [sub_eq_add_neg _ ((1 / 2 : ℝ) : UnitAddCircle), neg_half_eq_half_unitAddCircle]
    abel
  rw [hsplit]
  linarith [norm_sub_le (u₁ - w) (u₂ - (w + ((1 / 2 : ℝ) : UnitAddCircle)))]

private lemma norm_sub_half_lt_of_mem_ball_right {u₁ u₂ w : UnitAddCircle} {ρ : ℝ}
    (hu₁ : u₁ ∈ Metric.ball (w + ((1 / 2 : ℝ) : UnitAddCircle)) (ρ / 2))
    (hu₂ : u₂ ∈ Metric.ball w (ρ / 2)) :
    ‖u₁ - u₂ - ((1 / 2 : ℝ) : UnitAddCircle)‖ < ρ := by
  rw [Metric.mem_ball, dist_eq_norm] at hu₁ hu₂
  have hsplit : u₁ - u₂ - ((1 / 2 : ℝ) : UnitAddCircle) =
      (u₁ - (w + ((1 / 2 : ℝ) : UnitAddCircle))) - (u₂ - w) := by abel
  rw [hsplit]
  linarith [norm_sub_le (u₁ - (w + ((1 / 2 : ℝ) : UnitAddCircle))) (u₂ - w)]

/-- Product-torus averaging over translates of a disjoint pair of antipodal open boxes in
`UnitAddTorus (Fin n)`. -/
private lemma exists_antipodal_box_translate_measureReal_ge {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → ℤ) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 4) :
    let c₀ : UnitAddCircle := ((ρ / 2 : ℝ) : UnitAddCircle)
    let h : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
    let C₀ : Set (UnitAddTorus (Fin n)) := univ.pi fun _ : Fin n ↦ Metric.ball c₀ (ρ / 2)
    let C₁ : Set (UnitAddTorus (Fin n)) := univ.pi fun _ : Fin n ↦ Metric.ball (c₀ + h) (ρ / 2)
    ∃ v : UnitAddTorus (Fin n),
      2 * ρ ^ n ≤ volume.real {t : UnitAddCircle | (fun i ↦ a i • t) - v ∈ C₀ ∪ C₁} := by
  intro c₀ h C₀ C₁
  set B₀' : Set UnitAddCircle := Metric.ball (-c₀) (ρ / 2)
  set B₁' : Set UnitAddCircle := Metric.ball (-(c₀ + h)) (ρ / 2)
  have hB'_disj : Disjoint B₀' B₁' := by
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    have hsub : -c₀ - -(c₀ + h) = h := by abel
    rw [hsub, norm_half_unitAddCircle]
    linarith
  have hB₀'_vol : volume B₀' = ENNReal.ofReal ρ := by
    rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
      min_eq_right (by linarith)]
    ring_nf
  have hB₁'_vol : volume B₁' = ENNReal.ofReal ρ := by
    rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
      min_eq_right (by linarith)]
    ring_nf
  set U : Set (UnitAddTorus (Fin n)) := C₀ ∪ C₁
  set C₀' : Set (UnitAddTorus (Fin n)) := univ.pi fun _ : Fin n ↦ B₀'
  set C₁' : Set (UnitAddTorus (Fin n)) := univ.pi fun _ : Fin n ↦ B₁'
  set U' : Set (UnitAddTorus (Fin n)) := C₀' ∪ C₁'
  have hU_open : IsOpen U :=
    (isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball).union
      (isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball)
  have hC₀'_open : IsOpen C₀' := isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hC₁'_open : IsOpen C₁' := isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hU'_open : IsOpen U' := hC₀'_open.union hC₁'_open
  have hC'_disj : Disjoint C₀' C₁' := by
    rw [Set.disjoint_left]
    intro z hz₀ hz₁
    exact Set.disjoint_left.mp hB'_disj (hz₀ ⟨0, hn⟩ trivial) (hz₁ ⟨0, hn⟩ trivial)
  have hC₀'_vol : volume C₀' = ENNReal.ofReal ρ ^ n := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    simp [hB₀'_vol]
  have hC₁'_vol : volume C₁' = ENNReal.ofReal ρ ^ n := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    simp [hB₁'_vol]
  have hU'_vol : volume U' = 2 * ENNReal.ofReal ρ ^ n := by
    rw [measure_union hC'_disj hC₁'_open.measurableSet, hC₀'_vol, hC₁'_vol, ← two_mul]
  let Φ : UnitAddCircle → UnitAddTorus (Fin n) := fun t i ↦ a i • t
  have hΦ_cont : Continuous Φ := continuous_pi fun i ↦ continuous_const_smul (a i)
  let E : UnitAddTorus (Fin n) → Set UnitAddCircle := fun v ↦ {t : UnitAddCircle | Φ t - v ∈ U}
  let W : Set (UnitAddTorus (Fin n) × UnitAddCircle) := {p | Φ p.2 - p.1 ∈ U}
  have hW_meas : MeasurableSet W :=
    (hU_open.preimage ((hΦ_cont.comp continuous_snd).sub continuous_fst)).measurableSet
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin n))) := by
    rw [MeasureTheory.volume_pi]
    infer_instance
  have h_lintegral : ∫⁻ v, volume (E v) ∂volume = 2 * ENNReal.ofReal ρ ^ n := by
    have hprod₁ : (volume.prod volume) W = ∫⁻ v, volume (E v) ∂volume :=
      Measure.prod_apply hW_meas
    have hprod₂ : (volume.prod volume) W =
        ∫⁻ t : UnitAddCircle, volume {v : UnitAddTorus (Fin n) | Φ t - v ∈ U} ∂volume :=
      Measure.prod_apply_symm hW_meas
    rw [← hprod₁, hprod₂]
    have hslice (t : UnitAddCircle) :
        volume {v : UnitAddTorus (Fin n) | Φ t - v ∈ U} = 2 * ENNReal.ofReal ρ ^ n := by
      have hset_eq : {v : UnitAddTorus (Fin n) | Φ t - v ∈ U} =
          (fun v : UnitAddTorus (Fin n) ↦ -Φ t + v) ⁻¹' U' := by
        ext v
        simp only [U, U', C₀, C₁, C₀', C₁', B₀', B₁', mem_ofPred_eq, mem_preimage,
          mem_union, mem_univ_pi, Metric.mem_ball, dist_eq_norm, Pi.sub_apply, Pi.add_apply,
          Pi.neg_apply]
        have h1 (i : Fin n) : ‖Φ t i - v i - c₀‖ = ‖-Φ t i + v i - -c₀‖ := by
          rw [← norm_neg (Φ t i - v i - c₀)]; congr 1; abel
        have h2 (i : Fin n) : ‖Φ t i - v i - (c₀ + h)‖ = ‖-Φ t i + v i - -(c₀ + h)‖ := by
          rw [← norm_neg (Φ t i - v i - (c₀ + h))]; congr 1; abel
        simp_rw [h1, h2]
      have hmp : MeasurePreserving (fun v : UnitAddTorus (Fin n) ↦ -Φ t + v) volume volume :=
        volume_preserving_pi fun i ↦ measurePreserving_add_left volume (-Φ t i)
      rw [hset_eq, hmp.measure_preimage hU'_open.measurableSet.nullMeasurableSet, hU'_vol]
    simp [hslice]
  obtain ⟨v, hv_vol⟩ : ∃ v : UnitAddTorus (Fin n), 2 * ENNReal.ofReal ρ ^ n ≤ volume (E v) := by
    set c : ℝ≥0∞ := 2 * ENNReal.ofReal ρ ^ n
    by_cases hle : ∀ v, volume (E v) ≤ c
    · have hc_ne_top : c ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      have hae : (fun v ↦ volume (E v)) =ᵐ[volume] fun _ ↦ c :=
        ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hle)
          (h_lintegral.symm ▸ hc_ne_top) measurable_const.aemeasurable
          (by simp [h_lintegral])
      obtain ⟨v, hv⟩ := hae.exists
      exact ⟨v, hv.ge⟩
    · push Not at hle
      obtain ⟨v, hv⟩ := hle
      exact ⟨v, hv.le⟩
  refine ⟨v, ?_⟩
  have hofReal : ENNReal.ofReal (2 * ρ ^ n) = 2 * ENNReal.ofReal ρ ^ n := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hρ_pos.le]
  rw [measureReal_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ρ ^ n), hofReal]
  exact ENNReal.toReal_mono (measure_ne_top volume (E v)) hv_vol

/-- For any antipodal wave `f ∈ 𝒲`, threshold `0 ≤ α < 1`, integer `n ≥ 1`, and tuple
`a : Fin n → ℤ` of nonzero integer frequencies (allowing repetitions), the measure of torus points
`t ∈ 𝕋` at which the dilates `f(a_i t)` either all exceed `α` or all lie below `-α` is at least
`4 * thresholdRadius f α ^ n`. -/
theorem volume_real_zsmul_threshold_ge {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ} (ha : ∀ i, a i ≠ 0) :
    4 * thresholdRadius f α ^ n ≤
      volume.real ({t : UnitAddCircle | ∀ i : Fin n, α < torusEval f (a i • t)} ∪
        {t : UnitAddCircle | ∀ i : Fin n, torusEval f (a i • t) < -α}) := by
  set ρ : ℝ := thresholdRadius f α
  have hρ_pos : 0 < ρ := thresholdRadius_pos hf hα₀ hα₁
  have hρ_le : ρ ≤ 1 / 4 := thresholdRadius_le_quarter hf hα₀ hα₁
  set c₀ : UnitAddCircle := ((ρ / 2 : ℝ) : UnitAddCircle)
  set h : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  set C₀ : Set (UnitAddTorus (Fin n)) := univ.pi fun _ : Fin n ↦ Metric.ball c₀ (ρ / 2)
  set C₁ : Set (UnitAddTorus (Fin n)) := univ.pi fun _ : Fin n ↦ Metric.ball (c₀ + h) (ρ / 2)
  let Φ : UnitAddCircle → UnitAddTorus (Fin n) := fun t i ↦ a i • t
  obtain ⟨v, hv_real⟩ := exists_antipodal_box_translate_measureReal_ge hn a hρ_pos hρ_le
  set E : Set UnitAddCircle := {t : UnitAddCircle | Φ t - v ∈ C₀ ∪ C₁}
  have hE_arcs : IsFiniteUnionOpenArcs E := by
    have hE_eq : E =
        (⋂ i ∈ (Finset.univ : Finset (Fin n)), (a i • ·) ⁻¹' Metric.ball (v i + c₀) (ρ / 2)) ∪
          (⋂ i ∈ (Finset.univ : Finset (Fin n)),
            (a i • ·) ⁻¹' Metric.ball (v i + (c₀ + h)) (ρ / 2)) := by
      ext t
      simp only [E, C₀, C₁, mem_ofPred_eq, mem_union, mem_univ_pi, mem_iInter, Finset.mem_univ,
        forall_true_left, mem_preimage, Metric.mem_ball, dist_eq_norm, Pi.sub_apply]
      have h1 (i : Fin n) : Φ t i - v i - c₀ = a i • t - (v i + c₀) := by dsimp [Φ]; abel
      have h2 (i : Fin n) : Φ t i - v i - (c₀ + h) = a i • t - (v i + (c₀ + h)) := by
        dsimp [Φ]; abel
      simp_rw [h1, h2]
    rw [hE_eq]
    exact (IsFiniteUnionOpenArcs.biInter _ fun i _ ↦
      (IsFiniteUnionOpenArcs.ball _ _).preimage_zsmul (ha i)).union
        (IsFiniteUnionOpenArcs.biInter _ fun i _ ↦
          (IsFiniteUnionOpenArcs.ball _ _).preimage_zsmul (ha i))
  set S : Set UnitAddCircle :=
    {t : UnitAddCircle | ∀ i : Fin n, α < torusEval f (a i • t)} ∪
      {t : UnitAddCircle | ∀ i : Fin n, torusEval f (a i • t) < -α}
  have hsub_S : E - E ⊆ S := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [E, mem_ofPred_eq, mem_union] at hx hy
    have hdiff_coord (i : Fin n) : (Φ x - v) i - (Φ y - v) i = a i • (x - y) := by
      simp only [Pi.sub_apply, Φ, smul_sub]
      abel
    rcases hx with hx₀ | hx₁ <;> rcases hy with hy₀ | hy₁
    · exact Or.inl fun i ↦ (lt_torusEval_iff_norm_lt hf hα₀ hα₁ _).mpr <|
        hdiff_coord i ▸ norm_sub_lt_of_mem_ball (hx₀ i trivial) (hy₀ i trivial)
    · exact Or.inr fun i ↦ (torusEval_lt_neg_iff_norm_sub_half_lt hf hα₀ hα₁ _).mpr <|
        hdiff_coord i ▸ norm_sub_half_lt_of_mem_ball_left (hx₀ i trivial) (hy₁ i trivial)
    · exact Or.inr fun i ↦ (torusEval_lt_neg_iff_norm_sub_half_lt hf hα₀ hα₁ _).mpr <|
        hdiff_coord i ▸ norm_sub_half_lt_of_mem_ball_right (hx₁ i trivial) (hy₀ i trivial)
    · exact Or.inl fun i ↦ (lt_torusEval_iff_norm_lt hf hα₀ hα₁ _).mpr <|
        hdiff_coord i ▸ norm_sub_lt_of_mem_ball (hx₁ i trivial) (hy₁ i trivial)
  have h4_le_one : 4 * ρ ^ n ≤ 1 := by
    have hpow_q : ρ ^ n ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ hρ_pos.le hρ_le n
    have hq_le : (1 / 4 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    linarith
  calc
    4 * ρ ^ n ≤ min 1 (2 * volume.real E) := le_min h4_le_one (by linarith)
    _ ≤ volume.real (E - E) := hE_arcs.measureReal_sub_self_ge_min
    _ ≤ volume.real S := measureReal_mono hsub_S

/-- `List ℤ` formulation of `volume_real_zsmul_threshold_ge`: for any nonempty list `L` of nonzero
integer frequencies (allowing repetitions), the common threshold set on `UnitAddCircle` has
normalized Lebesgue measure at least `4 * thresholdRadius f α ^ L.length`. -/
theorem volume_real_list_zsmul_threshold_ge {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {L : List ℤ} (hL : L ≠ []) (ha : ∀ a ∈ L, a ≠ 0) :
    4 * thresholdRadius f α ^ L.length ≤
      volume.real ({t : UnitAddCircle | ∀ a ∈ L, α < torusEval f (a • t)} ∪
        {t : UnitAddCircle | ∀ a ∈ L, torusEval f (a • t) < -α}) := by
  have hn : 1 ≤ L.length := List.length_pos_iff.mpr hL
  have htuple := volume_real_zsmul_threshold_ge hf hα₀ hα₁ hn
    (a := fun i : Fin L.length ↦ L[i]) (fun i ↦ ha L[i] (List.getElem_mem _))
  have hpos : {t : UnitAddCircle | ∀ i : Fin L.length, α < torusEval f (L[i] • t)} =
      {t : UnitAddCircle | ∀ a ∈ L, α < torusEval f (a • t)} := by
    ext t
    simp only [mem_ofPred_eq, List.forall_mem_iff_forall_getElem]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩
  have hneg : {t : UnitAddCircle | ∀ i : Fin L.length, torusEval f (L[i] • t) < -α} =
      {t : UnitAddCircle | ∀ a ∈ L, torusEval f (a • t) < -α} := by
    ext t
    simp only [mem_ofPred_eq, List.forall_mem_iff_forall_getElem]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩
  rwa [hpos, hneg] at htuple

/-- Universal lower bound `P_α(A) ≥ 4 ρ_α^n`: for any antipodal wave `f ∈ 𝒲`, threshold
`0 ≤ α < 1`, integer `n ≥ 1`, and `n`-element set `A` of positive integers, the threshold
correlation probability `thresholdProb f α A` is at least `4 * thresholdRadius f α ^ n`. -/
theorem four_mul_thresholdRadius_pow_le_thresholdProb {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a) (hcard : A.card = n) :
    4 * thresholdRadius f α ^ n ≤ thresholdProb f α A := by
  let e : Fin n ≃ A := (A.equivFinOfCardEq hcard).symm
  let a : Fin n → ℤ := fun i ↦ ((e i : ℕ) : ℤ)
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by
    have h1 : 1 ≤ (e i : ℕ) := hA (e i).1 (e i).2
    dsimp only [a]
    omega
  have hpos : {t : UnitAddCircle | ∀ i : Fin n, α < torusEval f (a i • t)} =
      posThresholdSet f α A := by
    ext t
    simp only [mem_ofPred_eq, mem_posThresholdSet_iff, a, natCast_zsmul]
    exact ⟨fun h m hm ↦ by simpa using h (e.symm ⟨m, hm⟩), fun h i ↦ h (e i).1 (e i).2⟩
  have hneg : {t : UnitAddCircle | ∀ i : Fin n, torusEval f (a i • t) < -α} =
      negThresholdSet f α A := by
    ext t
    simp only [mem_ofPred_eq, mem_negThresholdSet_iff, a, natCast_zsmul]
    exact ⟨fun h m hm ↦ by simpa using h (e.symm ⟨m, hm⟩), fun h i ↦ h (e i).1 (e i).2⟩
  rw [thresholdProb_def, thresholdSet_def, ← hpos, ← hneg]
  exact volume_real_zsmul_threshold_ge hf hα₀ hα₁ hn ha

/-- Cardinality-indexed form of `four_mul_thresholdRadius_pow_le_thresholdProb` for any nonempty
finite set `A` of positive integers. -/
theorem four_mul_thresholdRadius_pow_card_le_thresholdProb {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {A : Finset ℕ} (hne : A.Nonempty)
    (hA : ∀ a ∈ A, 1 ≤ a) :
    4 * thresholdRadius f α ^ A.card ≤ thresholdProb f α A :=
  four_mul_thresholdRadius_pow_le_thresholdProb hf hα₀ hα₁ (Finset.one_le_card.mpr hne) hA rfl

/-- For any antipodal wave `f ∈ 𝒲`, threshold `0 ≤ α < 1`, and nonempty finite set `A` of positive
integers, `0 < thresholdProb f α A`. -/
theorem thresholdProb_pos {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {A : Finset ℕ} (hne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a) :
    0 < thresholdProb f α A := by
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  exact (by positivity : 0 < 4 * thresholdRadius f α ^ A.card).trans_le
    (four_mul_thresholdRadius_pow_card_le_thresholdProb hf hα₀ hα₁ hne hA)

/-- Universal extremal lower bound `F_α(n) ≥ 4 ρ_α^n`: for any antipodal wave `f ∈ 𝒲`, threshold
`0 ≤ α < 1`, and integer `n ≥ 1`, the infimum `minThresholdProb f α n` over all `n`-element sets of
positive integer frequencies is at least `4 * thresholdRadius f α ^ n`. -/
theorem four_mul_thresholdRadius_pow_le_minThresholdProb {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    4 * thresholdRadius f α ^ n ≤ minThresholdProb f α n :=
  le_minThresholdProb_iff.mpr fun _ hA hcard ↦
    four_mul_thresholdRadius_pow_le_thresholdProb hf hα₀ hα₁ hn hA hcard

/-- Strict positivity `0 < F_α(n)` of the extremal threshold correlation for any antipodal wave
`f ∈ 𝒲`, threshold `0 ≤ α < 1`, and integer `n ≥ 1`. -/
theorem minThresholdProb_pos {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < minThresholdProb f α n := by
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  exact (by positivity : 0 < 4 * thresholdRadius f α ^ n).trans_le
    (four_mul_thresholdRadius_pow_le_minThresholdProb hf hα₀ hα₁ hn)

end Papers.arxiv_2610_38135
