module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Podvigin, V. V. Ryzhikov, "The full
   diapason of convergence rates of Birkhoff averages for ergodic flows", arXiv:2601.21404v1,
   https://arxiv.org/abs/2601.21404. Original paper copyright (c) 2026 I. V. Podvigin,
   V. V. Ryzhikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2601_21404.GeneralFlowSlow
public import Papers.arxiv_2601_21404.TorusWindingSlow

/-!
# Formalization Notes Counterexamples (`arXiv:2601.21404v1`)

Compiling counterexamples on the canonical carriers of `Papers.arxiv_2601_21404` verifying the
three mathematical discrepancies in the proofs of Sections 4 and 5 of Podvigin and Ryzhikov
(`BirkForArxiv.tex`, `arXiv:2601.21404v1`):

1. **Section 4 set-intersection claim (`L312–324`, Ru. `L718–731`)**:
   `sec4_birkhoff_cap_counterexample` constructs an instance of the Section 4 block series on
   `UnitAddTorus (Fin 2)` under the aperiodic ergodic flow `torusWindingFlow (Real.sqrt 2)` and
   rate `φ(t) = 1 / √(max t 1)` such that the origin lies in `⋂ n, (E_n ∪ D_n)` (the paper's
   set `𝓕`), yet `|A(f, t_0, 0)| = 0` (refuting `L316`) and `|A(f, t_n, 0)| / φ(t_n) → 0` as
   `n → ∞` (refuting `L320`).
2. **Section 5 rational-approximation claim (`L330–334, 345–351, 389`, Ru. `L736–740`)**:
   `sqrt_two_badly_approximable` proves `1/4 < |√2 - p/q| * q^2` for all `p : ℤ`, `q ≥ 1` (and
   `1 - q^2 * (√2 - p/q) < 2/3` whenever `p/q < √2`), refuting the general `o(1/q_n^2)` and
   `Area(R_n) → 1` claims for irrational torus slopes.
3. **Section 5 parallelogram geometry and flow-time parametrization (`L336, 350–360, 380–383`)**:
   - `ox_parallelogram_area_ne_one` and `ox_parallelogram_not_injOn_torus` verify that spanning
     `M_n` by `(q, p)` and an `OX`-parallel vector `(1/q, 0)` gives area `|p|/q` (`7/5 ≠ 1` and
     non-injectivity mod `ℤ²` for the convergent `(7, 5)` of `√2`).
   - `arc_length_time_not_return` and `arc_length_integral_nonzero` verify that under
     `torusWindingFlow (√2)`, flow time `q * √(1 + c^2)` fails to return the first coordinate
     and gives a nonzero orbital integral for a continuous zero-mean parallelogram observable.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_21404

section Section4Erratum

private noncomputable def ceDelta (n : ℕ) : ℝ := 1 / (64 * (2 : ℝ) ^ n)

private noncomputable def ceEta (n : ℕ) : ℝ := 1 / (16 * (2 : ℝ) ^ n)

private noncomputable def ceAmp (n : ℕ) : ℝ := (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) ^ 2))

private lemma ceDelta_pos (n : ℕ) : 0 < ceDelta n := by dsimp [ceDelta]; positivity

private lemma ceDelta_le (n : ℕ) : ceDelta n ≤ 1 / 64 := by
  dsimp [ceDelta]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma ceEta_pos (n : ℕ) : 0 < ceEta n := by dsimp [ceEta]; positivity

private lemma ceEta_le (n : ℕ) : ceEta n ≤ 1 / 16 := by
  dsimp [ceEta]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma ceAmp_pos (n : ℕ) : 0 < ceAmp n := by dsimp [ceAmp]; positivity

private lemma summable_ceAmp : Summable ceAmp := by
  have hcomp : ∀ k : ℕ, ceAmp k ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp [ceAmp]
    have hk : (k : ℤ) ≤ ((k + 1 : ℕ) : ℤ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℤ) k]
    exact (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hk)).trans_eq
      (by rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num)
  exact Summable.of_nonneg_of_le (fun k ↦ (ceAmp_pos k).le) hcomp
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma tsum_ceAmp_tail_ge (n : ℕ) :
    ceAmp (n + 1) ≤ ∑' k : ℕ, ceAmp (n + 1 + k) := by
  have hs : Summable (fun k : ℕ ↦ ceAmp (n + 1 + k)) :=
    summable_ceAmp.comp_injective (fun _ _ h ↦ by omega)
  exact Summable.le_tsum hs 0 fun k _ ↦ (ceAmp_pos _).le

private lemma ceAmp_tail_ratio_le (n : ℕ) :
    (∑' k : ℕ, ceAmp (n + 1 + k)) / ceAmp n ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have hcomp : ∀ k : ℕ,
      ceAmp (n + 1 + k) ≤ ceAmp n * (1 / 2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp [ceAmp]
    have hexp_ge : ((n + 1 : ℕ) : ℤ) ^ 2 + ((n + 2 : ℕ) : ℤ) + (k : ℤ) ≤
        ((n + 1 + k + 1 : ℕ) : ℤ) ^ 2 := by
      push_cast
      have hk_sq : (k : ℤ) ≤ (k : ℤ) ^ 2 := by
        rcases eq_or_lt_of_le (Nat.cast_nonneg k : (0 : ℤ) ≤ k) with hk0 | hkpos
        · rw [← hk0]; norm_num
        · nlinarith
      nlinarith [Nat.cast_nonneg (α := ℤ) n, Nat.cast_nonneg (α := ℤ) k]
    refine (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hexp_ge)).trans_eq ?_
    have h2n : (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (n + 2) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
    have h2k : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
    rw [neg_add, neg_add, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), h2n, h2k]
    push_cast; rfl
  have hgeom : Summable (fun k : ℕ ↦ ceAmp n * (1 / 2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs : Summable (fun k : ℕ ↦ ceAmp (n + 1 + k)) :=
    Summable.of_nonneg_of_le (fun k ↦ (ceAmp_pos _).le) hcomp hgeom
  have hle : ∑' k : ℕ, ceAmp (n + 1 + k) ≤ ceAmp n * (1 / 2 : ℝ) ^ (n + 1) := by
    calc ∑' k : ℕ, ceAmp (n + 1 + k)
        ≤ ∑' k : ℕ, ceAmp n * (1 / 2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ k :=
          Summable.tsum_le_tsum hcomp hs hgeom
      _ = ceAmp n * (1 / 2 : ℝ) ^ (n + 2) * (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := by rw [tsum_mul_left]
      _ = ceAmp n * (1 / 2 : ℝ) ^ (n + 1) := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]; norm_num; ring
  exact (div_le_iff₀ (ceAmp_pos n)).mpr (by linarith)

private lemma ceAmp_tail_ratio_ge (n : ℕ) :
    ((1 / 2 : ℝ) ^ (2 * n + 3)) * ceAmp n ≤ ∑' k : ℕ, ceAmp (n + 1 + k) := by
  refine le_trans ?_ (tsum_ceAmp_tail_ge n)
  dsimp [ceAmp]
  have hsq : ((n + 1 + 1 : ℕ) : ℤ) ^ 2 =
      ((n + 1 : ℕ) : ℤ) ^ 2 + ((2 * n + 3 : ℕ) : ℤ) := by
    push_cast; ring
  have h2k : (2 : ℝ) ^ (-((2 * n + 3 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (2 * n + 3) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
  have h1 : (2 : ℝ) ^ (-(((n + 1 + 1 : ℕ) : ℤ) ^ 2)) =
      (1 / 2 : ℝ) ^ (2 * n + 3) * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) ^ 2)) := by
    rw [hsq, neg_add, zpow_add₀ (by norm_num), h2k]; ring
  exact h1.ge

private lemma towerSlice_translate {X : Type*} [AddCommGroup X] [VAdd ℝ X]
    (hcomm : ∀ (s : ℝ) (x w : X), s +ᵥ (x + w) = (s +ᵥ x) + w)
    (F : Set X) (w : X) (A : Set ℝ) :
    towerSlice ((fun x ↦ x + w) '' F) A = (fun x ↦ x + w) '' towerSlice F A := by
  ext y
  simp only [mem_towerSlice_iff, mem_image]
  constructor
  · rintro ⟨u, hu, z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨u +ᵥ x, ⟨u, hu, x, hx, rfl⟩, (hcomm u x w).symm⟩
  · rintro ⟨_, ⟨u, hu, x, hx, rfl⟩, rfl⟩
    exact ⟨u, hu, x + w, ⟨x, hx, rfl⟩, hcomm u x w⟩

private structure CETowerStep (X : Type*) [MeasurableSpace X] [AddCommGroup X] [VAdd ℝ X]
    (μ : Measure X) (n : ℕ) where
  h : ℝ
  F : Set X
  ν : Measure X
  h_pos : 0 < h
  F_meas : MeasurableSet F
  ν_fin : IsFiniteMeasure ν
  ν_compl : ν Fᶜ = 0
  disj : ∀ t₁ ∈ Ico 0 h, ∀ t₂ ∈ Ico 0 h, t₁ ≠ t₂ →
    Disjoint ((t₁ +ᵥ · : X → X) '' F) ((t₂ +ᵥ · : X → X) '' F)
  tower_meas : MeasurableSet (towerSlice F (Ico 0 h))
  compl_lt : μ (Set.univ \ towerSlice F (Ico 0 h)) < ENNReal.ofReal (ceEta n)
  slice_prop : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ico 0 h →
    MeasurableSet (towerSlice F A) ∧ μ (towerSlice F A) = ν F * volume A
  zero_mid : ∃ z ∈ F, (3 * h / 8) +ᵥ z = 0

private noncomputable def buildCETowerSeq
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    [AddCommGroup X] {μ : Measure X} [IsProbabilityMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    [IsAperiodicVAdd ℝ X μ]
    (hmp : ∀ w : X, MeasurePreserving (fun x : X ↦ x + w) μ μ)
    (hcomm : ∀ (s : ℝ) (x w : X), s +ᵥ (x + w) = (s +ᵥ x) + w) :
    ∀ n : ℕ, {prev : ∀ m < n, CETowerStep X μ m //
      ∀ (k : ℕ) (hk : k < n),
        (k : ℝ) ≤ (prev k hk).h * ceDelta k ∧
        1 ≤ (prev k hk).h * ceDelta k ∧
        (∀ j, (hj : j < k) → (prev j (hj.trans hk)).h ≤ (prev k hk).h) ∧
        (2 * ∑ m ∈ (Finset.range k).attach,
          ceAmp m * (prev m.1 (lt_trans (Finset.mem_range.mp m.2) hk)).h) ≤
          Real.sqrt ((prev k hk).h * ceDelta k) / ((k : ℝ) + 1) ∧
        (2 * ∑ m ∈ (Finset.range k).attach,
          (prev m.1 (lt_trans (Finset.mem_range.mp m.2) hk)).h) ≤
          ((prev k hk).h * ceDelta k) * ceAmp k / ((k : ℝ) + 1) ∧
        ((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k + 3) ≤
          ceAmp k * Real.sqrt ((prev k hk).h * ceDelta k)}
  | 0 => ⟨fun _ hm ↦ (Nat.not_lt_zero _ hm).elim, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | n + 1 =>
    let ih := buildCETowerSeq hmp hcomm n
    let prev := ih.1
    let sumAH : ℝ := ∑ m ∈ (Finset.range n).attach,
      ceAmp m * (prev m.1 (Finset.mem_range.mp m.2)).h
    let sumH : ℝ := ∑ m ∈ (Finset.range n).attach, (prev m.1 (Finset.mem_range.mp m.2)).h
    let maxH : ℝ := ∑ m ∈ (Finset.range n).attach, (prev m.1 (Finset.mem_range.mp m.2)).h
    let B1 : ℝ := max (n : ℝ) 1
    let B2 : ℝ := ((n : ℝ) + 1) * (2 * max 0 sumAH)
    let B3 : ℝ := ((n : ℝ) + 1) * (2 * sumH) / ceAmp n
    let B4 : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (2 * n + 3) / ceAmp n
    let T_req : ℝ := max (max B1 (max maxH B3)) (max (B2 ^ 2) (B4 ^ 2))
    let H : ℝ := T_req / ceDelta n
    have hT_pos : 0 < T_req := lt_of_lt_of_le zero_lt_one
      ((le_max_right (n : ℝ) 1).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have hH_pos : 0 < H := div_pos hT_pos (ceDelta_pos n)
    have ht_eq : H * ceDelta n = T_req := div_mul_cancel₀ T_req (ceDelta_pos n).ne'
    let hex := exists_continuous_rokhlin_tower (μ := μ) hH_pos
      (ENNReal.ofReal_pos.mpr (ceEta_pos n))
    let F₀ : Set X := Classical.choose hex
    let ν₀ : Measure X := Classical.choose (Classical.choose_spec hex)
    let hspec := Classical.choose_spec (Classical.choose_spec hex)
    have h0_lt : μ (Set.univ \ towerSlice F₀ (Ico 0 H)) < ENNReal.ofReal (ceEta n) := by
      simpa only [towerSlice_def] using hspec.2.2.2.2.2.1
    have hF₀_ne : F₀.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hslice_empty : towerSlice F₀ (Ico 0 H) = ∅ := by
        ext y; simp [mem_towerSlice_iff, hne]
      have hvol0 : μ (Set.univ \ towerSlice F₀ (Ico 0 H)) = 1 := by
        rw [hslice_empty, Set.sdiff_empty, measure_univ]
      have hlt1 : μ (Set.univ \ towerSlice F₀ (Ico 0 H)) < ENNReal.ofReal (1 / 16) :=
        h0_lt.trans_le (ENNReal.ofReal_le_ofReal (ceEta_le n))
      rw [hvol0] at hlt1
      have h16 : (1 : ENNReal) ≤ ENNReal.ofReal (1 / 16) := hlt1.le
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h16
      linarith
    let b₀ : X := Classical.choose hF₀_ne
    have hb₀ : b₀ ∈ F₀ := Classical.choose_spec hF₀_ne
    let w : X := -((3 * H / 8) +ᵥ b₀)
    let tw : X ≃ᵐ X :=
      { toFun := fun x ↦ x + w
        invFun := fun x ↦ x - w
        left_inv := fun x ↦ add_sub_cancel_right x w
        right_inv := fun x ↦ sub_add_cancel x w
        measurable_toFun := (hmp w).measurable
        measurable_invFun := by
          change Measurable (fun x : X ↦ x - w)
          rw [show (fun x : X ↦ x - w) = fun x ↦ x + -w from
            funext fun x ↦ sub_eq_add_neg x w]
          exact (hmp (-w)).measurable }
    have htw_mp : MeasurePreserving tw μ μ := hmp w
    let F_n : Set X := tw '' F₀
    let ν_n : Measure X := Measure.map tw ν₀
    have hF_meas : MeasurableSet F_n :=
      tw.measurableEmbedding.measurableSet_image.mpr hspec.1
    have hν_fin : IsFiniteMeasure ν_n := by
      have : IsFiniteMeasure ν₀ := hspec.2.1
      exact Measure.isFiniteMeasure_map ν₀ tw
    have hν_compl : ν_n F_nᶜ = 0 := by
      rw [Measure.map_apply tw.measurable hF_meas.compl]
      have hpre : tw ⁻¹' F_nᶜ = F₀ᶜ := by
        ext z; simp [F_n, tw]
      rw [hpre]; exact hspec.2.2.1
    have hdisj : ∀ t₁ ∈ Ico 0 H, ∀ t₂ ∈ Ico 0 H, t₁ ≠ t₂ →
        Disjoint ((t₁ +ᵥ · : X → X) '' F_n) ((t₂ +ᵥ · : X → X) '' F_n) :=
      fun t₁ ht₁ t₂ ht₂ hne ↦ by
        rw [Set.disjoint_left]
        rintro y ⟨x₁, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨x₂, ⟨z₂, hz₂, rfl⟩, heq⟩
        have heq' : t₁ +ᵥ z₁ = t₂ +ᵥ z₂ := by
          have h1 := hcomm t₁ z₁ w
          have h2 := hcomm t₂ z₂ w
          have htw_eq : (t₂ +ᵥ (z₂ + w)) = t₁ +ᵥ (z₁ + w) := heq
          exact add_right_cancel (h1.symm.trans (htw_eq.symm.trans h2))
        exact Set.disjoint_left.mp (hspec.2.2.2.1 t₁ ht₁ t₂ ht₂ hne)
          ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq'.symm⟩
    have hslice : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ico 0 H →
        MeasurableSet (towerSlice F_n A) ∧ μ (towerSlice F_n A) = ν_n F_n * volume A := by
      intro A hA hA_sub
      obtain ⟨hAm, hAvol⟩ : MeasurableSet (towerSlice F₀ A) ∧
          μ (towerSlice F₀ A) = ν₀ F₀ * volume A := by
        simpa only [towerSlice_def] using hspec.2.2.2.2.2.2.1 A hA hA_sub
      have hslice_eq : towerSlice F_n A = tw '' towerSlice F₀ A :=
        towerSlice_translate hcomm F₀ w A
      rw [hslice_eq]
      have himg_meas : MeasurableSet (tw '' towerSlice F₀ A) :=
        tw.measurableEmbedding.measurableSet_image.mpr hAm
      refine ⟨himg_meas, ?_⟩
      have hν_eq : ν_n F_n = ν₀ F₀ := by
        rw [Measure.map_apply tw.measurable hF_meas]
        have hpre : tw ⁻¹' F_n = F₀ := by ext z; simp [F_n, tw]
        rw [hpre]
      have hvol_img : μ (tw '' towerSlice F₀ A) = μ (towerSlice F₀ A) := by
        have hpre : tw ⁻¹' (tw '' towerSlice F₀ A) = towerSlice F₀ A := by
          ext z; simp [tw]
        rw [← htw_mp.measure_preimage himg_meas.nullMeasurableSet, hpre]
      rw [hvol_img, hν_eq, hAvol]
    have hcompl_lt : μ (Set.univ \ towerSlice F_n (Ico 0 H)) < ENNReal.ofReal (ceEta n) := by
      have h0_meas : MeasurableSet (towerSlice F₀ (Ico 0 H)) := by
        simpa only [towerSlice_def] using hspec.2.2.2.2.1
      have hslice_eq : towerSlice F_n (Ico 0 H) = tw '' towerSlice F₀ (Ico 0 H) :=
        towerSlice_translate hcomm F₀ w (Ico 0 H)
      rw [hslice_eq]
      have hdiff : Set.univ \ (tw '' towerSlice F₀ (Ico 0 H)) =
          tw '' (Set.univ \ towerSlice F₀ (Ico 0 H)) := by
        ext y
        simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_image, not_exists, not_and]
        constructor
        · intro hy
          refine ⟨y - w, fun hmem ↦ hy _ hmem (by dsimp [tw]; exact sub_add_cancel y w), ?_⟩
          change (y - w) + w = y; exact sub_add_cancel y w
        · rintro ⟨x, hx, heq⟩ z hz heqz
          have hxz : x = z := add_right_cancel (heq.trans heqz.symm)
          exact hx (hxz ▸ hz)
      rw [hdiff]
      have himg_meas : MeasurableSet (tw '' (Set.univ \ towerSlice F₀ (Ico 0 H))) :=
        tw.measurableEmbedding.measurableSet_image.mpr (MeasurableSet.univ.diff h0_meas)
      have hpre : tw ⁻¹' (tw '' (Set.univ \ towerSlice F₀ (Ico 0 H))) =
          Set.univ \ towerSlice F₀ (Ico 0 H) := by
        ext z; simp [tw]
      rw [← htw_mp.measure_preimage himg_meas.nullMeasurableSet, hpre]
      exact h0_lt
    have hzero_mid : ∃ z ∈ F_n, (3 * H / 8) +ᵥ z = 0 :=
      ⟨b₀ + w, ⟨b₀, hb₀, rfl⟩, by
        rw [hcomm]; change ((3 * H / 8) +ᵥ b₀) + -((3 * H / 8) +ᵥ b₀) = 0; exact add_neg_cancel _⟩
    let s : CETowerStep X μ n :=
      ⟨H, F_n, ν_n, hH_pos, hF_meas, hν_fin, hν_compl, hdisj,
        (hslice (Ico 0 H) measurableSet_Ico Subset.rfl).1, hcompl_lt, hslice, hzero_mid⟩
    let prev' : ∀ m < n + 1, CETowerStep X μ m := fun m hm ↦
      if hlt : m < n then prev m hlt
      else (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hlt) hm) ▸ s
    ⟨prev', fun k hk ↦ by
      by_cases hkn : k < n
      · have hsumAH : (∑ m ∈ (Finset.range k).attach,
            ceAmp m * (prev' m.1 (lt_trans (Finset.mem_range.mp m.2) hk)).h) =
            ∑ m ∈ (Finset.range k).attach,
              ceAmp m * (prev m.1 (lt_trans (Finset.mem_range.mp m.2) hkn)).h := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [prev']; split_ifs with hlt
          · rfl
          · exact (hlt (lt_trans (Finset.mem_range.mp m.2) hkn)).elim
        have hsumH : (∑ m ∈ (Finset.range k).attach,
            (prev' m.1 (lt_trans (Finset.mem_range.mp m.2) hk)).h) =
            ∑ m ∈ (Finset.range k).attach,
              (prev m.1 (lt_trans (Finset.mem_range.mp m.2) hkn)).h := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [prev']; split_ifs with hlt
          · rfl
          · exact (hlt (lt_trans (Finset.mem_range.mp m.2) hkn)).elim
        have hk_eq : prev' k hk = prev k hkn := by dsimp [prev']; split_ifs; rfl
        have ihk := ih.2 k hkn
        refine ⟨by rw [hk_eq]; exact ihk.1, by rw [hk_eq]; exact ihk.2.1, fun j hj ↦ ?_,
          ?_, ?_, ?_⟩
        · have hj_eq : prev' j (hj.trans hk) = prev j (hj.trans hkn) := by
            dsimp [prev']; split_ifs with hlt
            · rfl
            · exact (hlt (hj.trans hkn)).elim
          rw [hj_eq, hk_eq]; exact ihk.2.2.1 j hj
        · rw [hsumAH, hk_eq]; exact ihk.2.2.2.1
        · rw [hsumH, hk_eq]; exact ihk.2.2.2.2.1
        · rw [hk_eq]; exact ihk.2.2.2.2.2
      · have hkeq : k = n := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hkn) hk
        revert hk; rw [hkeq]; intro hk
        have hk_eq : prev' n hk = s := by
          dsimp [prev']; split_ifs with hlt
          · exact (Nat.lt_irrefl n hlt).elim
          · rfl
        have hsumAH : (∑ m ∈ (Finset.range n).attach,
            ceAmp m * (prev' m.1 (lt_trans (Finset.mem_range.mp m.2) hk)).h) = sumAH := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [prev']; split_ifs with hlt
          · rfl
          · exact (hlt (Finset.mem_range.mp m.2)).elim
        have hsumH : (∑ m ∈ (Finset.range n).attach,
            (prev' m.1 (lt_trans (Finset.mem_range.mp m.2) hk)).h) = sumH := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [prev']; split_ifs with hlt
          · rfl
          · exact (hlt (Finset.mem_range.mp m.2)).elim
        have ht_ge_B1 : B1 ≤ T_req := (le_max_left _ _).trans (le_max_left _ _)
        have ht_ge_maxH : maxH ≤ T_req :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
        have ht_ge_B3 : B3 ≤ T_req :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
        have ht_ge_B2 : B2 ^ 2 ≤ T_req := (le_max_left _ _).trans (le_max_right _ _)
        have ht_ge_B4 : B4 ^ 2 ≤ T_req := (le_max_right _ _).trans (le_max_right _ _)
        have hB2_nn : 0 ≤ B2 :=
          mul_nonneg (by positivity) (mul_nonneg (by norm_num) (le_max_left _ _))
        have hB4_nn : 0 ≤ B4 := by dsimp [B4]; positivity [ceAmp_pos n]
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hk_eq]; change (n : ℝ) ≤ H * ceDelta n; rw [ht_eq]
          exact (le_max_left (n : ℝ) 1).trans ht_ge_B1
        · rw [hk_eq]; change 1 ≤ H * ceDelta n; rw [ht_eq]
          exact (le_max_right (n : ℝ) 1).trans ht_ge_B1
        · intro j hj
          have hj_eq : prev' j (hj.trans hk) = prev j hj := by
            dsimp [prev']; split_ifs; rfl
          rw [hj_eq, hk_eq]
          have hle_sum : (prev j hj).h ≤ maxH := Finset.single_le_sum
            (f := fun m : {x // x ∈ Finset.range n} ↦ (prev m.1 (Finset.mem_range.mp m.2)).h)
            (fun m _ ↦ (prev m.1 _).h_pos.le) (Finset.mem_attach _ ⟨j, Finset.mem_range.mpr hj⟩)
          have hdp := ceDelta_pos n
          have hdl := ceDelta_le n
          have h1 : (1 : ℝ) ≤ 1 / ceDelta n := by rw [le_div_iff₀ hdp]; linarith
          calc (prev j hj).h ≤ T_req := hle_sum.trans ht_ge_maxH
            _ ≤ T_req * (1 / ceDelta n) := le_mul_of_one_le_right hT_pos.le h1
            _ = H := by dsimp [H]; ring
        · rw [hsumAH, hk_eq]; change 2 * sumAH ≤ Real.sqrt (H * ceDelta n) / ((n : ℝ) + 1)
          rw [ht_eq, le_div_iff₀ hn1_pos]
          have hsq : B2 ≤ Real.sqrt T_req := Real.le_sqrt_of_sq_le ht_ge_B2
          have h2le : 2 * sumAH ≤ 2 * max 0 sumAH := by linarith [le_max_right (0 : ℝ) sumAH]
          nlinarith
        · rw [hsumH, hk_eq]; change 2 * sumH ≤ (H * ceDelta n) * ceAmp n / ((n : ℝ) + 1)
          rw [ht_eq, le_div_iff₀ hn1_pos]
          have hmul := (div_le_iff₀ (ceAmp_pos n)).mp ht_ge_B3
          linarith
        · rw [hk_eq]
          change ((n : ℝ) + 1) * (2 : ℝ) ^ (2 * n + 3) ≤ ceAmp n * Real.sqrt (H * ceDelta n)
          rw [ht_eq]
          have hsq : B4 ≤ Real.sqrt T_req := Real.le_sqrt_of_sq_le ht_ge_B4
          have hmul := (div_le_iff₀ (ceAmp_pos n)).mp hsq
          linarith⟩

private lemma buildCETowerSeq_agree
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    [AddCommGroup X] {μ : Measure X} [IsProbabilityMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    [IsAperiodicVAdd ℝ X μ]
    (hmp : ∀ w : X, MeasurePreserving (fun x : X ↦ x + w) μ μ)
    (hcomm : ∀ (s : ℝ) (x w : X), s +ᵥ (x + w) = (s +ᵥ x) + w) :
    ∀ (N n : ℕ) (hnN : n ≤ N) (m : ℕ) (hmn : m < n),
      (buildCETowerSeq hmp hcomm N).1 m (lt_of_lt_of_le hmn hnN) =
        (buildCETowerSeq hmp hcomm n).1 m hmn
  | 0, n, hnN, m, hmn => (Nat.not_lt_zero m (lt_of_lt_of_le hmn hnN)).elim
  | N + 1, n, hnN, m, hmn => by
      rcases eq_or_lt_of_le hnN with rfl | hltN
      · rfl
      · have hmN : m < N := lt_of_lt_of_le hmn (Nat.le_of_lt_succ hltN)
        have hstep : (buildCETowerSeq hmp hcomm (N + 1)).1 m (lt_of_lt_of_le hmn hnN) =
            (buildCETowerSeq hmp hcomm N).1 m hmN := by
          dsimp [buildCETowerSeq]; split_ifs; rfl
        exact hstep.trans (buildCETowerSeq_agree hmp hcomm N n (Nat.le_of_lt_succ hltN) m hmn)

private lemma towerBlockFn_zero_of_gap {X : Type*} [AddAction ℝ X] {F : Set X} {h a u : ℝ}
    (hh : 0 < h)
    (hdisj : ∀ t₁ ∈ Ico 0 h, ∀ t₂ ∈ Ico 0 h, t₁ ≠ t₂ →
      Disjoint ((t₁ +ᵥ · : X → X) '' F) ((t₂ +ᵥ · : X → X) '' F))
    {z : X} (hz : z ∈ F) (hu_in : u ∈ Ico 0 h)
    (hnot1 : u ∉ Ico 0 (h / 4)) (hnot2 : u ∉ Ico (h / 2) (3 * h / 4)) :
    towerBlockFn F h a (u +ᵥ z) = 0 := by
  have hn1 : u +ᵥ z ∉ towerSlice F (Ico 0 (h / 4)) := by
    rw [mem_towerSlice_iff]; rintro ⟨v, hv, z', hz', heq⟩
    have hv_in : v ∈ Ico 0 h := ⟨hv.1, by linarith [hv.2, hh]⟩
    have hne : v ≠ u := fun hvu ↦ hnot1 (hvu ▸ hv)
    exact Set.disjoint_left.mp (hdisj v hv_in u hu_in hne) ⟨z', hz', rfl⟩ ⟨z, hz, heq.symm⟩
  have hn2 : u +ᵥ z ∉ towerSlice F (Ico (h / 2) (3 * h / 4)) := by
    rw [mem_towerSlice_iff]; rintro ⟨v, hv, z', hz', heq⟩
    have hv_in : v ∈ Ico 0 h := ⟨by linarith [hv.1, hh], by linarith [hv.2, hh]⟩
    have hne : v ≠ u := fun hvu ↦ hnot2 (hvu ▸ hv)
    exact Set.disjoint_left.mp (hdisj v hv_in u hu_in hne) ⟨z', hz', rfl⟩ ⟨z, hz, heq.symm⟩
  simp [towerBlockFn_apply, hn1, hn2]

private lemma sec4_birkhoff_cap_counterexample_aux
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    [AddCommGroup X] {μ : Measure X} [IsProbabilityMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    [IsAperiodicVAdd ℝ X μ]
    (hmp : ∀ w : X, MeasurePreserving (fun x : X ↦ x + w) μ μ)
    (hcomm : ∀ (s : ℝ) (x w : X), s +ᵥ (x + w) = (s +ᵥ x) + w)
    {T : ℝ → X → X} (hT_meas : Measurable (Function.uncurry T))
    (hact : ∀ (s : ℝ) (z : X), s +ᵥ z = T s z) :
    let φ : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (max t 1)
    ∃ (h a δ ε : ℕ → ℝ) (D E : ℕ → Set X) (fn : ℕ → X → ℝ) (f : X → ℝ),
      (∀ t > 0, 0 < φ t) ∧ Tendsto φ atTop (𝓝 0) ∧
      (∀ n, 0 < h n ∧ 0 < a n ∧ 0 < δ n ∧ 0 < ε n) ∧
      Tendsto δ atTop (𝓝 0) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∑' n : ℕ, (ε n + 4 * δ n) < 1) ∧
      Summable a ∧
      Tendsto (fun n : ℕ ↦ (∑' k : ℕ, a (n + 1 + k)) / a n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (∑ m ∈ Finset.range n, h m) / (h n * a n * δ n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (∑' k : ℕ, a (n + 1 + k)) / φ (h n * δ n)) atTop atTop ∧
      (∀ n z, |fn n z| ≤ a n) ∧ (∀ n, ∫ z : X, fn n z ∂μ = 0) ∧
      (f = fun z ↦ ∑' n : ℕ, fn n z) ∧
      Integrable f μ ∧ (∫ z : X, f z ∂μ = 0) ∧
      (∀ n, MeasurableSet (D n) ∧ MeasurableSet (E n) ∧
        ENNReal.ofReal (1 / 2 - 2 * δ n - ε n / 2) < μ (D n) ∧
        ENNReal.ofReal (1 / 2 - 2 * δ n - ε n / 2) < μ (E n) ∧
        (∀ x ∈ D n, |flowBirkhoffAverage T (fn n) (h n * δ n) x| = a n) ∧
        (∀ x ∈ E n, flowBirkhoffAverage T (fn n) (h n * δ n) x = 0)) ∧
      (0 : ℝ≥0∞) < μ (⋂ n : ℕ, (E n ∪ D n)) ∧
      (0 : X) ∈ (⋂ n : ℕ, (E n ∪ D n)) ∧
      (|flowBirkhoffAverage T f (h 0 * δ 0) 0| = 0 ∧
        |flowBirkhoffAverage T f (h 0 * δ 0) 0| ≠
          a 0 * (1 + (∑' k : ℕ, a (0 + 1 + k)) / a 0) ∧
        |flowBirkhoffAverage T f (h 0 * δ 0) 0| ≠ (∑' k : ℕ, a (0 + 1 + k))) ∧
      Tendsto (fun n : ℕ ↦ |flowBirkhoffAverage T f (h n * δ n) 0| / φ (h n * δ n))
        atTop (𝓝 0) := by
  intro φ
  have hflow_eq : (fun s (z : X) ↦ s +ᵥ z) = T := funext fun s ↦ funext fun z ↦ hact s z
  let step : ∀ n : ℕ, CETowerStep X μ n :=
    fun n ↦ (buildCETowerSeq hmp hcomm n.succ).1 n (Nat.lt_succ_self n)
  let h : ℕ → ℝ := fun n ↦ (step n).h
  let a : ℕ → ℝ := ceAmp
  let δ : ℕ → ℝ := ceDelta
  let ε : ℕ → ℝ := ceEta
  let t : ℕ → ℝ := fun n ↦ h n * δ n
  have hprop : ∀ n : ℕ,
      (n : ℝ) ≤ t n ∧ 1 ≤ t n ∧ (∀ j ≤ n, h j ≤ h n) ∧
      (2 * ∑ m ∈ Finset.range n, a m * h m) ≤ Real.sqrt (t n) / ((n : ℝ) + 1) ∧
      (2 * ∑ m ∈ Finset.range n, h m) ≤ t n * a n / ((n : ℝ) + 1) ∧
      ((n : ℝ) + 1) * (2 : ℝ) ^ (2 * n + 3) ≤ a n * Real.sqrt (t n) := fun n ↦ by
    have hb := (buildCETowerSeq hmp hcomm (n + 1)).2 n (Nat.lt_succ_self n)
    have heq_ah : (∑ m ∈ (Finset.range n).attach,
        ceAmp m.1 * ((buildCETowerSeq hmp hcomm (n + 1)).1 m.1
          (lt_trans (Finset.mem_range.mp m.2) (Nat.lt_succ_self n))).h) =
        ∑ m ∈ Finset.range n, a m * h m := by
      rw [← Finset.sum_attach (Finset.range n) (fun m ↦ a m * h m)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm1 : m.1 + 1 ≤ n + 1 := Nat.succ_le_succ (Finset.mem_range.mp m.2).le
      dsimp only [a, h, step]
      rw [buildCETowerSeq_agree hmp hcomm (n + 1) (m.1 + 1) hm1 m.1 (Nat.lt_succ_self m.1)]
    have heq_h : (∑ m ∈ (Finset.range n).attach,
        ((buildCETowerSeq hmp hcomm (n + 1)).1 m.1
          (lt_trans (Finset.mem_range.mp m.2) (Nat.lt_succ_self n))).h) =
        ∑ m ∈ Finset.range n, h m := by
      rw [← Finset.sum_attach (Finset.range n) (fun m ↦ h m)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm1 : m.1 + 1 ≤ n + 1 := Nat.succ_le_succ (Finset.mem_range.mp m.2).le
      dsimp only [h, step]
      rw [buildCETowerSeq_agree hmp hcomm (n + 1) (m.1 + 1) hm1 m.1 (Nat.lt_succ_self m.1)]
    refine ⟨hb.1, hb.2.1, fun j hj ↦ ?_, ?_, ?_, hb.2.2.2.2.2⟩
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · have hm1 : j + 1 ≤ n + 1 := Nat.succ_le_succ hlt.le
        have h1 := hb.2.2.1 j hlt
        dsimp only [h, step]
        rwa [← buildCETowerSeq_agree hmp hcomm (n + 1) (j + 1) hm1 j (Nat.lt_succ_self j)]
    · have h4 := hb.2.2.2.1; rw [heq_ah] at h4; exact h4
    · have h5 := hb.2.2.2.2.1; rw [heq_h] at h5; exact h5
  let fn : ℕ → X → ℝ := fun n ↦ towerBlockFn (step n).F (h n) (a n)
  let f : X → ℝ := fun z ↦ ∑' n : ℕ, fn n z
  let D : ℕ → Set X := fun n ↦ towerHighSet (step n).F (h n) (δ n)
  let E : ℕ → Set X := fun n ↦
    towerSlice (step n).F (Ico (h n / 4) ((1 / 2 - δ n) * h n) ∪
      Ico (3 * h n / 4) ((1 - δ n) * h n))
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) := fun n ↦
    measurable_towerBlockFn (step n).h_pos (a n)
      (fun A hA hsub ↦ ((step n).slice_prop A hA hsub).1)
  have hfn_abs : ∀ n z, |fn n z| ≤ a n := fun n z ↦
    abs_towerBlockFn_le (step n).F (h n) (ceAmp_pos n).le z
  have hfn_mean : ∀ n : ℕ, ∫ z : X, fn n z ∂μ = 0 := fun n ↦
    integral_towerBlockFn_eq_zero (step n).h_pos (a n) (step n).slice_prop
  have hf_meas : Measurable f := Measurable.tsum hfn_meas
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable (∑' n : ℕ, a n)
      (Eventually.of_forall fun z ↦ ?_)
    have hs : Summable (fun n ↦ ‖fn n z‖) := summable_ceAmp.of_norm_bounded
      (fun n ↦ by rw [norm_norm, Real.norm_eq_abs]; exact hfn_abs n z)
    rw [Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hs).trans
      (Summable.tsum_le_tsum (fun n ↦ by rw [Real.norm_eq_abs]; exact hfn_abs n z) hs
        summable_ceAmp)
  have hf_mean : ∫ z : X, f z ∂μ = 0 := by
    have hsum_lint : (∑' n : ℕ, ∫⁻ z : X, ‖fn n z‖ₑ ∂μ) ≠ ⊤ := by
      have hle : ∀ n : ℕ, ∫⁻ z : X, ‖fn n z‖ₑ ∂μ ≤ ENNReal.ofReal (a n) :=
        fun n ↦ by
          calc ∫⁻ z : X, ‖fn n z‖ₑ ∂μ
              ≤ ∫⁻ _ : X, ENNReal.ofReal (a n) ∂μ :=
                lintegral_mono fun z ↦ ofReal_norm (fn n z) ▸
                  ENNReal.ofReal_le_ofReal (hfn_abs n z)
            _ = ENNReal.ofReal (a n) := by simp
      have htsum_le := tsum_le_tsum hle
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (ceAmp_pos n).le) summable_ceAmp] at htsum_le
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
    rw [integral_tsum (fun n ↦ (hfn_meas n).aestronglyMeasurable) hsum_lint]
    simp [hfn_mean]
  have hterm_eq : (fun n : ℕ ↦ ε n + 4 * δ n) = fun n : ℕ ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; dsimp [ε, δ, ceEta, ceDelta]
    rw [show (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ by rw [one_div, inv_pow]]; ring
  have hsg : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_I : ∑' n : ℕ, (ε n + 4 * δ n) = 1 / 4 := by
    have hgeom := tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    rw [hterm_eq, tsum_mul_left, hgeom]; norm_num
  have hφ_pos : ∀ s > 0, 0 < φ s := fun s _ ↦ by dsimp [φ]; positivity
  have hφ_lim : Tendsto φ atTop (𝓝 0) := by
    have hmax : Tendsto (fun s : ℝ ↦ max s 1) atTop atTop :=
      tendsto_atTop_mono (fun s ↦ le_max_left s 1) tendsto_id
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hmax)
  have hDE : ∀ n, MeasurableSet (D n) ∧ MeasurableSet (E n) ∧
      ENNReal.ofReal (1 / 2 - 2 * δ n - ε n / 2) < μ (D n) ∧
      ENNReal.ofReal (1 / 2 - 2 * δ n - ε n / 2) < μ (E n) ∧
      (∀ x ∈ D n, |flowBirkhoffAverage T (fn n) (h n * δ n) x| = a n) ∧
      (∀ x ∈ E n, flowBirkhoffAverage T (fn n) (h n * δ n) x = 0) := fun n ↦ by
    have hDn_meas : MeasurableSet (D n) := by
      refine ((step n).slice_prop _ (measurableSet_Ico.union measurableSet_Ico) ?_).1
      rintro u (hu1 | hu2) <;>
        [exact ⟨hu1.1, by nlinarith [ceDelta_pos n, (step n).h_pos, hu1.2]⟩;
         exact ⟨by linarith [(step n).h_pos, hu2.1],
           by nlinarith [ceDelta_pos n, (step n).h_pos, hu2.2]⟩]
    have hEn_sub : (Ico (h n / 4) ((1 / 2 - δ n) * h n) ∪
        Ico (3 * h n / 4) ((1 - δ n) * h n)) ⊆ Ico 0 (h n) := by
      have hh := (step n).h_pos; have hdp : 0 < δ n := ceDelta_pos n
      rintro u (hu1 | hu2)
      · exact ⟨by linarith [hu1.1], by nlinarith [hu1.2]⟩
      · exact ⟨by linarith [hu2.1], by nlinarith [hu2.2]⟩
    have hEn_meas : MeasurableSet (E n) :=
      ((step n).slice_prop _ (measurableSet_Ico.union measurableSet_Ico) hEn_sub).1
    have hμT_gt : ENNReal.ofReal (1 - ε n) < (step n).ν (step n).F * ENNReal.ofReal (h n) := by
      have htot : μ (towerSlice (step n).F (Ico 0 (h n))) +
          μ (Set.univ \ towerSlice (step n).F (Ico 0 (h n))) = 1 := by
        rw [← compl_eq_univ_sdiff]
        exact (measure_add_measure_compl (step n).tower_meas).trans measure_univ
      have hT_eq : μ (towerSlice (step n).F (Ico 0 (h n))) =
          (step n).ν (step n).F * ENNReal.ofReal (h n) := by
        simpa only [Real.volume_Ico, sub_zero] using
          ((step n).slice_prop (Ico 0 (h n)) measurableSet_Ico Subset.rfl).2
      have hlt := (step n).compl_lt
      have hsum_eq : ENNReal.ofReal (1 - ε n) + ENNReal.ofReal (ε n) = 1 := by
        rw [← ENNReal.ofReal_add (by linarith [ceEta_le n]) (ceEta_pos n).le, sub_add_cancel,
          ENNReal.ofReal_one]
      have hadd := ENNReal.add_lt_add_left (ENNReal.ofReal_ne_top (r := 1 - ε n)) hlt
      rw [hsum_eq] at hadd
      rw [← hT_eq]
      by_contra! hle
      have hbad : (1 : ENNReal) ≤ ENNReal.ofReal (1 - ε n) +
          μ (Set.univ \ towerSlice (step n).F (Ico 0 (h n))) := by
        rw [← htot]; gcongr
      exact (lt_of_le_of_lt hbad hadd).false
    have hvol_band : ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Ico 0 (h n) →
        volume A = ENNReal.ofReal ((1 / 2 - 2 * δ n) * h n) →
        ENNReal.ofReal (1 / 2 - 2 * δ n - ε n / 2) < μ (towerSlice (step n).F A) := by
      intro A hA hA_sub hAvol
      have hh := (step n).h_pos; have hdl := ceDelta_le n; have hel := ceEta_le n
      have hhalf_pos : (0 : ℝ) < 1 / 2 - 2 * δ n := by linarith
      have hcoeff : ENNReal.ofReal (1 / 2 - 2 * δ n - ε n / 2) <
          ENNReal.ofReal (1 - ε n) * ENNReal.ofReal (1 / 2 - 2 * δ n) := by
        rw [← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_lt_ofReal_iff (by nlinarith)]
        nlinarith [ceDelta_pos n, ceEta_pos n]
      rw [((step n).slice_prop A hA hA_sub).2, hAvol,
        ENNReal.ofReal_mul hhalf_pos.le,
        mul_comm (ENNReal.ofReal (1 / 2 - 2 * δ n)) (ENNReal.ofReal (h n)), ← mul_assoc]
      have hmul := ENNReal.mul_lt_mul_right
        (ENNReal.ofReal_pos.mpr hhalf_pos).ne' ENNReal.ofReal_ne_top hμT_gt
      exact (lt_of_lt_of_eq hcoeff (mul_comm _ _)).trans_le (hmul.le.trans_eq (mul_comm _ _))
    have hDn_eval : ∀ x ∈ D n, |flowBirkhoffAverage T (fn n) (h n * δ n) x| = a n := by
      intro x hx
      rw [← hflow_eq]
      exact abs_flowBirkhoffAverage_towerBlockFn_eq (step n).h_pos (ceDelta_pos n)
        (ceAmp_pos n).le (step n).disj hx
    have hEn_eval : ∀ x ∈ E n, flowBirkhoffAverage T (fn n) (h n * δ n) x = 0 := by
      intro x hx
      obtain ⟨u, hu, z, hz, rfl⟩ := mem_towerSlice_iff.mp hx
      have htn_pos : 0 < h n * δ n := mul_pos (step n).h_pos (ceDelta_pos n)
      have hh := (step n).h_pos; have hdp : 0 < δ n := ceDelta_pos n
      have hdl : δ n ≤ 1 / 64 := ceDelta_le n
      rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def,
        intervalIntegral.integral_of_le htn_pos.le, smul_eq_mul]
      have hint0 : ∫ s in Ioc 0 (h n * δ n), fn n (T s (u +ᵥ z)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        rw [← hflow_eq]
        change fn n (s +ᵥ (u +ᵥ z)) = 0
        rw [← add_vadd, add_comm s u]
        rcases hu with hu1 | hu2
        · have hin : u + s ∈ Ico 0 (h n) := ⟨by linarith [hu1.1, hs.1], by nlinarith [hu1.2, hs.2]⟩
          have hlo : h n / 4 ≤ u + s := by linarith [hu1.1, hs.1]
          have hhi : u + s < h n / 2 := by nlinarith [hu1.2, hs.2]
          exact towerBlockFn_zero_of_gap hh (step n).disj hz hin
            (fun h1 ↦ by linarith [h1.2]) (fun h2 ↦ by linarith [h2.1])
        · have hin : u + s ∈ Ico 0 (h n) := ⟨by linarith [hu2.1, hs.1], by nlinarith [hu2.2, hs.2]⟩
          have hlo : 3 * h n / 4 ≤ u + s := by linarith [hu2.1, hs.1]
          exact towerBlockFn_zero_of_gap hh (step n).disj hz hin
            (fun h1 ↦ by linarith [h1.2]) (fun h2 ↦ by linarith [h2.2])
      rw [hint0, mul_zero]
    refine ⟨hDn_meas, hEn_meas, ?_, ?_, hDn_eval, hEn_eval⟩
    · refine hvol_band _ (measurableSet_Ico.union measurableSet_Ico) ?_ ?_
      · rintro u (hu1 | hu2) <;>
          [exact ⟨hu1.1, by nlinarith [(step n).h_pos, ceDelta_pos n, hu1.2]⟩;
           exact ⟨by linarith [(step n).h_pos, hu2.1],
             by nlinarith [(step n).h_pos, ceDelta_pos n, hu2.2]⟩]
      · have hh := (step n).h_pos; have hdp : 0 < δ n := ceDelta_pos n
        have hdisjA : Disjoint (Ico 0 ((1 / 4 - δ n) * h n))
            (Ico (h n / 2) ((3 / 4 - δ n) * h n)) :=
          Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
            have := hu1.2; have := hu2.1; nlinarith
        rw [measure_union hdisjA measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
          ← ENNReal.ofReal_add (by nlinarith [(step n).h_pos, ceDelta_le n])
            (by nlinarith [(step n).h_pos, ceDelta_le n])]
        congr 1; ring
    · refine hvol_band _ (measurableSet_Ico.union measurableSet_Ico) hEn_sub ?_
      have hh := (step n).h_pos; have hdp : 0 < δ n := ceDelta_pos n
      have hdisjA : Disjoint (Ico (h n / 4) ((1 / 2 - δ n) * h n))
          (Ico (3 * h n / 4) ((1 - δ n) * h n)) :=
        Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
          have := hu1.2; have := hu2.1; nlinarith
      rw [measure_union hdisjA measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
        ← ENNReal.ofReal_add (by nlinarith [(step n).h_pos, ceDelta_le n])
          (by nlinarith [(step n).h_pos, ceDelta_le n])]
      congr 1; ring
  have h0_mem : ∀ n : ℕ, (0 : X) ∈ E n := fun n ↦ by
    obtain ⟨z, hz, hzeq⟩ := (step n).zero_mid
    have hh := (step n).h_pos; have hdl := ceDelta_le n
    refine mem_towerSlice_iff.mpr ⟨3 * h n / 8, Or.inl ⟨by linarith, by nlinarith⟩, z, hz, hzeq⟩
  have hF_pos : (0 : ENNReal) < μ (⋂ n : ℕ, (E n ∪ D n)) := by
    have hdisj_ED : ∀ n, Disjoint (E n) (D n) := fun n ↦ by
      rw [Set.disjoint_left]; rintro x hxE hxD
      obtain ⟨u₁, hu₁, z₁, hz₁, rfl⟩ := mem_towerSlice_iff.mp hxE
      obtain ⟨u₂, hu₂, z₂, hz₂, heq⟩ := mem_towerSlice_iff.mp hxD
      have hh := (step n).h_pos; have hdp : 0 < δ n := ceDelta_pos n
      have hdl : δ n ≤ 1 / 64 := ceDelta_le n
      have hu1_in : u₁ ∈ Ico 0 (h n) := by
        rcases hu₁ with h1 | h1 <;> [exact ⟨by linarith [h1.1], by nlinarith [h1.2]⟩;
          exact ⟨by linarith [h1.1], by nlinarith [h1.2]⟩]
      have hu2_in : u₂ ∈ Ico 0 (h n) := by
        rcases hu₂ with h2 | h2 <;> [exact ⟨h2.1, by nlinarith [h2.2]⟩;
          exact ⟨by linarith [h2.1], by nlinarith [h2.2]⟩]
      have hne : u₂ ≠ u₁ := by
        rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2
        · have := h1.1; have := h2.2; nlinarith
        · have := h1.2; have := h2.1; nlinarith
        · have := h1.1; have := h2.2; nlinarith
        · have := h1.1; have := h2.2; nlinarith
      exact Set.disjoint_left.mp ((step n).disj u₂ hu2_in u₁ hu1_in hne)
        ⟨z₂, hz₂, rfl⟩ ⟨z₁, hz₁, heq.symm⟩
    have hcompl_le : ∀ n, μ (E n ∪ D n)ᶜ ≤ ENNReal.ofReal (ε n + 4 * δ n) := fun n ↦ by
      have hED := hDE n
      have hunion_gt : ENNReal.ofReal (1 - 4 * δ n - ε n) < μ (E n ∪ D n) := by
        rw [measure_union (hdisj_ED n) hED.1]
        have hpos1 : (0 : ℝ) < 1 / 2 - 2 * δ n - ε n / 2 := by
          linarith [ceDelta_le n, ceEta_le n]
        have hadd := ENNReal.add_lt_add hED.2.2.2.1 hED.2.2.1
        rw [← ENNReal.ofReal_add hpos1.le hpos1.le] at hadd
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hadd
      have htot := measure_add_measure_compl (μ := μ) (hED.2.1.union hED.1)
      rw [measure_univ] at htot
      have h1_eq : ENNReal.ofReal (1 - 4 * δ n - ε n) + ENNReal.ofReal (ε n + 4 * δ n) = 1 := by
        rw [← ENNReal.ofReal_add (by linarith [ceDelta_le n, ceEta_le n])
          (add_nonneg (ceEta_pos n).le (mul_nonneg (by norm_num) (ceDelta_pos n).le)),
          show (1 - 4 * δ n - ε n) + (ε n + 4 * δ n) = 1 by ring, ENNReal.ofReal_one]
      by_contra! hgt
      have hsum := ENNReal.add_lt_add hunion_gt hgt
      rw [htot, h1_eq] at hsum; exact lt_irrefl (1 : ENNReal) hsum
    have hcompl_iInter : μ (⋂ n : ℕ, (E n ∪ D n))ᶜ < 1 := by
      rw [Set.compl_iInter]
      refine lt_of_le_of_lt (measure_iUnion_le _) ?_
      refine lt_of_le_of_lt (tsum_le_tsum hcompl_le) ?_
      have hsum_term : Summable (fun n ↦ ε n + 4 * δ n) := by
        rw [hterm_eq]; exact hsg.mul_left (1 / 8 : ℝ)
      rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun n ↦ add_nonneg (ceEta_pos n).le (mul_nonneg (by norm_num) (ceDelta_pos n).le))
          hsum_term,
        hsum_I, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      norm_num
    have htot := measure_add_measure_compl (μ := μ)
      (MeasurableSet.iInter fun n ↦ (hDE n).2.1.union (hDE n).1)
    rw [measure_univ] at htot
    by_contra! h0
    have hle0 : μ (⋂ n : ℕ, (E n ∪ D n)) = 0 := le_antisymm h0 zero_le
    rw [hle0, zero_add] at htot; rw [htot] at hcompl_iInter; exact lt_irrefl _ hcompl_iInter
  have hvanish : ∀ (n m : ℕ), n ≤ m → ∀ s ∈ Ico 0 (t n), fn m (T s 0) = 0 := by
    intro n m hnm s hs
    obtain ⟨z, hz, hzeq⟩ := (step m).zero_mid
    have hm_pos := (step m).h_pos
    have hhn_le : h n ≤ h m := (hprop m).2.2.1 n hnm
    have hdl : δ n ≤ 1 / 64 := ceDelta_le n
    have hdp : 0 < δ n := ceDelta_pos n
    have hs_lt : s < h m / 16 := lt_of_lt_of_le hs.2 (by dsimp [t]; nlinarith)
    have hvadd : T s 0 = (3 * h m / 8 + s) +ᵥ z := by
      rw [← hflow_eq, ← hzeq]
      change s +ᵥ (3 * h m / 8 +ᵥ z) = (3 * h m / 8 + s) +ᵥ z
      rw [← add_vadd, add_comm s]
    rw [hvadd]
    exact towerBlockFn_zero_of_gap hm_pos (step m).disj hz
      ⟨by linarith [hs.1], by linarith⟩ (fun h1 ↦ by linarith [hs.1, h1.2])
      (fun h2 ↦ by linarith [h2.1])
  have hbound0 : ∀ n : ℕ,
      |flowBirkhoffAverage T f (t n) 0| ≤ (2 * ∑ m ∈ Finset.range n, a m * h m) / t n := by
    intro n
    have htn_pos : 0 < t n := lt_of_lt_of_le zero_lt_one (hprop n).2.1
    have havg_tsum : flowBirkhoffAverage T f (t n) 0 =
        ∑' m : ℕ, flowBirkhoffAverage T (fn m) (t n) 0 := by
      rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def,
        intervalIntegral.integral_of_le htn_pos.le]
      have hsum_l : (∑' m : ℕ, ∫⁻ s in Ioc 0 (t n), ‖fn m (T s 0)‖ₑ) ≠ ⊤ := by
        have hle : ∀ m : ℕ, ∫⁻ s in Ioc 0 (t n), ‖fn m (T s 0)‖ₑ ≤
            ENNReal.ofReal (a m * t n) := fun m ↦ by
          calc ∫⁻ s in Ioc 0 (t n), ‖fn m (T s 0)‖ₑ
              ≤ ∫⁻ _ in Ioc 0 (t n), ENNReal.ofReal (a m) :=
                lintegral_mono fun s ↦ ofReal_norm (fn m (T s 0)) ▸
                  ENNReal.ofReal_le_ofReal (hfn_abs m _)
            _ = ENNReal.ofReal (a m) * volume (Ioc 0 (t n)) := by simp
            _ = ENNReal.ofReal (a m * t n) := by
                rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (ceAmp_pos m).le]
        have htsum_le := tsum_le_tsum hle
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (ceAmp_pos m).le htn_pos.le)
            (summable_ceAmp.mul_right _)] at htsum_le
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
      have hmeas_s : ∀ m : ℕ, AEStronglyMeasurable (fun s ↦ fn m (T s 0))
          (volume.restrict (Ioc 0 (t n))) := fun m ↦
        ((hfn_meas m).comp (hT_meas.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      rw [integral_tsum hmeas_s hsum_l, smul_eq_mul, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def,
        intervalIntegral.integral_of_le htn_pos.le, smul_eq_mul]
    have htail0 : ∀ m : ℕ, n ≤ m → flowBirkhoffAverage T (fn m) (t n) 0 = 0 := fun m hnm ↦ by
      rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def,
        intervalIntegral.integral_of_le htn_pos.le, smul_eq_mul]
      have hint0 : ∫ s in Ioc 0 (t n), fn m (T s 0) = 0 := by
        rw [integral_Ioc_eq_integral_Ioo]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
          hvanish n m hnm s ⟨hs.1.le, hs.2⟩
      rw [hint0, mul_zero]
    have hsum_eq : (∑' m : ℕ, flowBirkhoffAverage T (fn m) (t n) 0) =
        ∑ m ∈ Finset.range n, flowBirkhoffAverage T (fn m) (t n) 0 :=
      tsum_eq_sum fun m hm ↦ htail0 m (Nat.not_lt.mp (Finset.mem_range.not.mp hm))
    rw [havg_tsum, hsum_eq]
    calc |∑ m ∈ Finset.range n, flowBirkhoffAverage T (fn m) (t n) 0|
        ≤ ∑ m ∈ Finset.range n, |flowBirkhoffAverage T (fn m) (t n) 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range n, (2 * a m * h m) / t n := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [flowBirkhoffAverage_def, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr htn_pos),
            ← div_eq_inv_mul, ← hflow_eq]
          exact div_le_div_of_nonneg_right
            (abs_flowOrbitalIntegral_towerBlockFn_le (step m).h_pos (ceAmp_pos m).le
              (step m).disj (fun A hA hsub ↦ ((step m).slice_prop A hA hsub).1) htn_pos 0)
            htn_pos.le
      _ = (2 * ∑ m ∈ Finset.range n, a m * h m) / t n := by
          rw [← Finset.sum_div, Finset.mul_sum]; refine congrArg (· / t n) ?_
          refine Finset.sum_congr rfl fun m _ ↦ by ring
  refine ⟨h, a, δ, ε, D, E, fn, f, hφ_pos, hφ_lim,
    fun n ↦ ⟨(step n).h_pos, ceAmp_pos n, ceDelta_pos n, ceEta_pos n⟩,
    ?_, ?_, by rw [hsum_I]; norm_num, summable_ceAmp, ?_, ?_, ?_,
    hfn_abs, hfn_mean, rfl, hf_int, hf_mean, hDE, hF_pos,
    Set.mem_iInter.mpr fun n ↦ Or.inl (h0_mem n), ?_, ?_⟩
  · have hdt : δ = fun n ↦ (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n; dsimp [δ, ceDelta]
      rw [show (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ by rw [one_div, inv_pow]]; ring
    rw [hdt]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (1 / 64 : ℝ)
  · have het : ε = fun n ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n; dsimp [ε, ceEta]
      rw [show (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ by rw [one_div, inv_pow]]; ring
    rw [het]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (1 / 16 : ℝ)
  · refine tendsto_const_nhds.squeeze
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        |>.comp (tendsto_add_atTop_nat 1))
      (fun n ↦ div_nonneg (tsum_nonneg fun k ↦ (ceAmp_pos _).le) (ceAmp_pos n).le)
      ceAmp_tail_ratio_le
  · refine tendsto_const_nhds.squeeze
      ((tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
      (fun n ↦ div_nonneg (Finset.sum_nonneg fun m _ ↦ (step m).h_pos.le)
        (mul_nonneg (mul_nonneg (step n).h_pos.le (ceAmp_pos n).le) (ceDelta_pos n).le))
      (fun n ↦ ?_)
    have hle := (hprop n).2.2.2.2.1
    have hden : 0 < t n * a n := mul_pos (lt_of_lt_of_le zero_lt_one (hprop n).2.1) (ceAmp_pos n)
    calc (∑ m ∈ Finset.range n, h m) / (h n * a n * δ n)
        = (∑ m ∈ Finset.range n, h m) / (t n * a n) := by dsimp [t]; ring_nf
      _ ≤ (2 * ∑ m ∈ Finset.range n, h m) / (t n * a n) := by
          gcongr; linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) ↦ (step m).h_pos.le]
      _ ≤ (t n * a n / ((n : ℝ) + 1)) / (t n * a n) := div_le_div_of_nonneg_right hle hden.le
      _ = 1 / ((n : ℝ) + 1) := by rw [div_right_comm, div_self hden.ne']
  · refine tendsto_atTop_mono (fun n ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have ht1 : 1 ≤ t n := (hprop n).2.1
    have hφ_eq : φ (t n) = 1 / Real.sqrt (t n) := by dsimp [φ]; rw [max_eq_left ht1]
    have h1 : (∑' k : ℕ, a (n + 1 + k)) / φ (t n) =
        (∑' k : ℕ, a (n + 1 + k)) * Real.sqrt (t n) := by rw [hφ_eq, one_div, div_inv_eq_mul]
    change (n : ℝ) + 1 ≤ (∑' k : ℕ, a (n + 1 + k)) / φ (t n)
    rw [h1]
    calc (n : ℝ) + 1
        = ((n : ℝ) + 1) * (2 : ℝ) ^ (2 * n + 3) * (1 / 2 : ℝ) ^ (2 * n + 3) := by
          rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ (a n * Real.sqrt (t n)) * (1 / 2 : ℝ) ^ (2 * n + 3) :=
          mul_le_mul_of_nonneg_right (hprop n).2.2.2.2.2 (by positivity)
      _ = ((1 / 2 : ℝ) ^ (2 * n + 3) * a n) * Real.sqrt (t n) := by ring
      _ ≤ (∑' k : ℕ, a (n + 1 + k)) * Real.sqrt (t n) :=
          mul_le_mul_of_nonneg_right (ceAmp_tail_ratio_ge n) (Real.sqrt_nonneg _)
  · have h0 := hbound0 0
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_div, abs_nonpos_iff] at h0
    have h0' : |flowBirkhoffAverage T f (t 0) 0| = 0 := by rw [h0, abs_zero]
    have htail_pos : 0 < ∑' k : ℕ, a (0 + 1 + k) :=
      lt_of_lt_of_le (ceAmp_pos 1) (tsum_ceAmp_tail_ge 0)
    have hleft_pos : 0 < a 0 * (1 + (∑' k : ℕ, a (0 + 1 + k)) / a 0) :=
      mul_pos (ceAmp_pos 0) (by linarith [div_pos htail_pos (ceAmp_pos 0)])
    exact ⟨h0', by rw [h0']; exact hleft_pos.ne, by rw [h0']; exact htail_pos.ne⟩
  · refine tendsto_const_nhds.squeeze
      ((tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
      (fun n ↦ div_nonneg (abs_nonneg _)
        (hφ_pos _ (lt_of_lt_of_le zero_lt_one (hprop n).2.1)).le)
      (fun n ↦ ?_)
    have ht1 : 1 ≤ t n := (hprop n).2.1
    have hφ_eq : φ (t n) = 1 / Real.sqrt (t n) := by dsimp [φ]; rw [max_eq_left ht1]
    have hsqrt_pos : 0 < Real.sqrt (t n) := Real.sqrt_pos.mpr (by linarith)
    have hdiv_eq : |flowBirkhoffAverage T f (t n) 0| / φ (t n) =
        |flowBirkhoffAverage T f (t n) 0| * Real.sqrt (t n) := by
      rw [hφ_eq, one_div, div_inv_eq_mul]
    rw [hdiv_eq]
    calc |flowBirkhoffAverage T f (t n) 0| * Real.sqrt (t n)
        ≤ ((2 * ∑ m ∈ Finset.range n, a m * h m) / t n) * Real.sqrt (t n) :=
          mul_le_mul_of_nonneg_right (hbound0 n) hsqrt_pos.le
      _ ≤ (Real.sqrt (t n) / ((n : ℝ) + 1) / t n) * Real.sqrt (t n) := by
          gcongr; exact (hprop n).2.2.2.1
      _ = (Real.sqrt (t n) * Real.sqrt (t n)) / (t n * ((n : ℝ) + 1)) := by
          rw [div_div, mul_comm ((n : ℝ) + 1) _, div_mul_eq_mul_div]
      _ = t n / (t n * ((n : ℝ) + 1)) := by rw [Real.mul_self_sqrt (by linarith)]
      _ = 1 / ((n : ℝ) + 1) := by rw [← div_div, div_self (by linarith)]

/-- **Section 4 proof counterexample (`BirkForArxiv.tex:312–324`, Ru. `718–731`)**:
For the aperiodic ergodic flow `torusWindingFlow (Real.sqrt 2)` on `(UnitAddTorus (Fin 2), volume)`
and rate `φ(t) = 1 / √(max t 1)`, there exists a valid Section 4 series
`f = ∑' n, fn n` (`Integrable`, mean zero, satisfying conditions `(I)–(III)`) together with
sets `E_n` (`A(fn n, t_n, x) = 0`) and `D_n` (`|A(fn n, t_n, x)| = a_n`) of measure
`> 1/2 - 2 δ_n - ε_n / 2` such that `F = ⋂ n, (E_n ∪ D_n)` has positive measure and contains
`0`, yet at `0 ∈ F`:
1. `|A(f, t_0, 0)| = 0`, contradicting `BirkForArxiv.tex:316` (`|A| = a_0(1+α_0) ∨ |A| = α_0 a_0`),
2. `|A(f, t_n, 0)| / φ(t_n) → 0` as `n → ∞`, contradicting `BirkForArxiv.tex:320` (`→ +∞`). -/
theorem sec4_birkhoff_cap_counterexample :
    let T := torusWindingFlow (Real.sqrt 2)
    let φ : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (max t 1)
    ∃ (h a δ ε : ℕ → ℝ) (D E : ℕ → Set (UnitAddTorus (Fin 2)))
      (fn : ℕ → UnitAddTorus (Fin 2) → ℝ) (f : UnitAddTorus (Fin 2) → ℝ),
      (∀ t > 0, 0 < φ t) ∧ Tendsto φ atTop (𝓝 0) ∧
      (∀ n, 0 < h n ∧ 0 < a n ∧ 0 < δ n ∧ 0 < ε n) ∧
      Tendsto δ atTop (𝓝 0) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∑' n : ℕ, (ε n + 4 * δ n) < 1) ∧
      Summable a ∧
      Tendsto (fun n : ℕ ↦ (∑' k : ℕ, a (n + 1 + k)) / a n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (∑ m ∈ Finset.range n, h m) / (h n * a n * δ n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (∑' k : ℕ, a (n + 1 + k)) / φ (h n * δ n)) atTop atTop ∧
      (∀ n z, |fn n z| ≤ a n) ∧ (∀ n, ∫ z : UnitAddTorus (Fin 2), fn n z = 0) ∧
      (f = fun z ↦ ∑' n : ℕ, fn n z) ∧
      Integrable f volume ∧ (∫ z : UnitAddTorus (Fin 2), f z = 0) ∧
      (∀ n, MeasurableSet (D n) ∧ MeasurableSet (E n) ∧
        ENNReal.ofReal (1 / 2 - 2 * δ n - ε n / 2) < volume (D n) ∧
        ENNReal.ofReal (1 / 2 - 2 * δ n - ε n / 2) < volume (E n) ∧
        (∀ x ∈ D n, |flowBirkhoffAverage T (fn n) (h n * δ n) x| = a n) ∧
        (∀ x ∈ E n, flowBirkhoffAverage T (fn n) (h n * δ n) x = 0)) ∧
      (0 : ℝ≥0∞) < volume (⋂ n : ℕ, (E n ∪ D n)) ∧
      (0 : UnitAddTorus (Fin 2)) ∈ (⋂ n : ℕ, (E n ∪ D n)) ∧
      (|flowBirkhoffAverage T f (h 0 * δ 0) 0| = 0 ∧
        |flowBirkhoffAverage T f (h 0 * δ 0) 0| ≠
          a 0 * (1 + (∑' k : ℕ, a (0 + 1 + k)) / a 0) ∧
        |flowBirkhoffAverage T f (h 0 * δ 0) 0| ≠ (∑' k : ℕ, a (0 + 1 + k))) ∧
      Tendsto (fun n : ℕ ↦ |flowBirkhoffAverage T f (h n * δ n) 0| / φ (h n * δ n))
        atTop (𝓝 0) :=
  @sec4_birkhoff_cap_counterexample_aux
    (UnitAddTorus (Fin 2)) _ _ _ volume _
    (torusLinearAddAction ![1, Real.sqrt 2])
    (measurableVAdd₂_torusLinear ![1, Real.sqrt 2])
    (vaddInvariantMeasure_torusLinear ![1, Real.sqrt 2])
    isAperiodicVAdd_torusLinear_one_sqrt_two
    (fun w ↦ measurePreserving_add_right volume w)
    (fun s x w ↦ by
      have h1 := torusLinearAddAction_vadd ![1, Real.sqrt 2] s (x + w)
      have h2 := torusLinearAddAction_vadd ![1, Real.sqrt 2] s x
      ext i
      refine (h1 i).trans ?_
      rw [Pi.add_apply, Pi.add_apply]
      exact (add_assoc _ _ _).symm.trans (congrArg (· + w i) (h2 i).symm))
    (torusWindingFlow (Real.sqrt 2))
    (measurable_torusWindingFlow (Real.sqrt 2))
    (fun s x ↦ (torusWindingFlow_def (Real.sqrt 2) s x).symm)

end Section4Erratum

section Section5Errata

/-- **Section 5 rational-approximation counterexample (`BirkForArxiv.tex:330–334, 345–351, 389`)**:
For the irrational slope `c = √2`, every rational `p / q` (`q ≥ 1`) satisfies
`1/4 < |√2 - p/q| * q^2`, and whenever `p / q < √2`, `1/3 < (√2 - p/q) * q^2` and hence
`1 - q^2 * (√2 - p/q) < 2/3`. In particular, neither `o(1 / q_n^2)` nor `Area(R_n) → 1` holds. -/
theorem sqrt_two_badly_approximable (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (1 / 4 : ℝ) < |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 ∧
      ((p : ℝ) / (q : ℝ) < Real.sqrt 2 →
        (1 / 3 : ℝ) < (Real.sqrt 2 - (p : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 ∧
        1 - (q : ℝ) ^ 2 * (Real.sqrt 2 - (p : ℝ) / (q : ℝ)) < 2 / 3) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdiff_ne : (p : ℤ) ^ 2 - 2 * (q : ℤ) ^ 2 ≠ 0 := by
    intro heq
    have heqR : ((p : ℝ) / (q : ℝ)) ^ 2 = 2 := by
      have : (p : ℝ) ^ 2 = 2 * (q : ℝ) ^ 2 := by exact_mod_cast sub_eq_zero.mp heq
      rw [div_pow, this]; field_simp [hqR.ne']
    have hne := irrational_sqrt_two.ne_rat ((p : ℚ) / (q : ℚ))
    have hcases : (p : ℝ) / (q : ℝ) = Real.sqrt 2 ∨ (p : ℝ) / (q : ℝ) = -Real.sqrt 2 := by
      rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at heqR
      exact sq_eq_sq_iff_eq_or_eq_neg.mp heqR
    rcases hcases with hpos | hneg
    · exact hne (by push_cast; exact hpos.symm)
    · exact irrational_sqrt_two.ne_rat (-(p : ℚ) / (q : ℚ))
        (by push_cast; rw [neg_div, hneg, neg_neg])
  have hdiff_ge : (1 : ℝ) ≤ |((p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2)| := by
    exact_mod_cast Int.one_le_abs hdiff_ne
  have hfac : |((p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2)| =
      (q : ℝ) ^ 2 * |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| * |Real.sqrt 2 + (p : ℝ) / (q : ℝ)| := by
    have h1 : (p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 =
        -((q : ℝ) ^ 2 * (Real.sqrt 2 - (p : ℝ) / (q : ℝ)) * (Real.sqrt 2 + (p : ℝ) / (q : ℝ))) := by
      field_simp [hqR.ne']
      rw [show -(((q : ℝ) * Real.sqrt 2 - (p : ℝ)) * ((q : ℝ) * Real.sqrt 2 + (p : ℝ))) =
          (p : ℝ) ^ 2 - (q : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
      ring
    rw [h1, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hfirst : (1 / 4 : ℝ) < |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 := by
    by_cases hbig : 1 / 4 < |Real.sqrt 2 - (p : ℝ) / (q : ℝ)|
    · have hq_sq : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      nlinarith
    · push Not at hbig
      have hsum_lt : |Real.sqrt 2 + (p : ℝ) / (q : ℝ)| < 4 := by
        have h1 : |Real.sqrt 2 + (p : ℝ) / (q : ℝ)| ≤
            2 * Real.sqrt 2 + |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := by
          calc |Real.sqrt 2 + (p : ℝ) / (q : ℝ)|
              = |2 * Real.sqrt 2 - (Real.sqrt 2 - (p : ℝ) / (q : ℝ))| := by ring_nf
            _ ≤ |2 * Real.sqrt 2| + |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := abs_sub _ _
            _ = 2 * Real.sqrt 2 + |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := by
                rw [abs_of_pos (by positivity)]
        linarith
      rw [hfac] at hdiff_ge
      have hpos_rhs : 0 ≤ (q : ℝ) ^ 2 * |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := by positivity
      have h4 : 1 < ((q : ℝ) ^ 2 * |Real.sqrt 2 - (p : ℝ) / (q : ℝ)|) * 4 := by
        nlinarith [abs_nonneg (Real.sqrt 2 + (p : ℝ) / (q : ℝ))]
      linarith
  refine ⟨hfirst, fun hlt ↦ ?_⟩
  have hlower : (1 / 3 : ℝ) < (Real.sqrt 2 - (p : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 := by
    by_cases hneg : (p : ℝ) / (q : ℝ) ≤ 0
    · have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hq_sq : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      nlinarith
    · push Not at hneg
      have hsum_pos : 0 < Real.sqrt 2 + (p : ℝ) / (q : ℝ) := by linarith
      have hsum_lt3 : Real.sqrt 2 + (p : ℝ) / (q : ℝ) < 3 := by
        have h2sqrt : 2 * Real.sqrt 2 < 3 := by
          have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
            nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          nlinarith [Real.sqrt_nonneg 2]
        linarith
      rw [hfac, abs_of_pos (sub_pos.mpr hlt), abs_of_pos hsum_pos] at hdiff_ge
      nlinarith [mul_pos (sq_pos_of_pos hqR) (sub_pos.mpr hlt)]
  exact ⟨hlower, by linarith⟩

/-- **Section 5 `OX`-parallelogram area counterexample (`BirkForArxiv.tex:336, 350`, Ru. `742`)**:
Spanning the fundamental parallelogram `M_n` by `(q, p)` and an `OX`-parallel vector `(1/q, 0)`
gives signed area determinant `-(p / q)`, which fails to have unit area `1` (e.g. `7/5 ≠ 1` for
the convergent `(7, 5)` of `√2`, and `0 ≠ 1` for `(0, 1)`). -/
theorem ox_parallelogram_area_ne_one (p : ℤ) {q : ℕ} (hq : 0 < q) :
    |Matrix.det !![(q : ℝ), 1 / (q : ℝ); (p : ℝ), 0]| = |(p : ℝ)| / (q : ℝ) ∧
      |Matrix.det !![(5 : ℝ), 1 / (5 : ℝ); (7 : ℝ), 0]| = 7 / 5 ∧
      |Matrix.det !![(5 : ℝ), 1 / (5 : ℝ); (7 : ℝ), 0]| ≠ 1 ∧
      |Matrix.det !![(1 : ℝ), 1 / (1 : ℝ); (0 : ℝ), 0]| = 0 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of, mul_zero, zero_sub, abs_neg, abs_mul, abs_one_div,
      abs_of_pos hqR]; ring
  · rw [Matrix.det_fin_two_of]; norm_num
  · rw [Matrix.det_fin_two_of]; norm_num
  · rw [Matrix.det_fin_two_of]; norm_num

/-- **Section 5 `OX`-parallelogram non-injectivity counterexample (`BirkForArxiv.tex:336, 350`)**:
For `(p, q) = (7, 5)` (a convergent of `√2`), the `OX`-spanned fundamental parallelogram
`(s, t) ↦ (s · 5 + t / 5, s · 7) (mod 1)` fails to inject `[0, 1) × [0, 1)` into
`UnitAddTorus (Fin 2)`: `(3/7, 0)` and `(0, 5/7)` are distinct points in `[0, 1)²` mapping to the
same point on `UnitAddTorus (Fin 2)`. -/
theorem ox_parallelogram_not_injOn_torus :
    let Φ_OX : ℝ × ℝ → UnitAddTorus (Fin 2) := fun st ↦
      ![((st.1 * 5 + st.2 * (1 / 5) : ℝ) : UnitAddCircle),
        ((st.1 * 7 : ℝ) : UnitAddCircle)]
    (3 / 7, (0 : ℝ)) ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧
      ((0 : ℝ), 5 / 7) ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧
      ((3 / 7, (0 : ℝ)) ≠ ((0 : ℝ), 5 / 7)) ∧
      Φ_OX (3 / 7, 0) = Φ_OX (0, 5 / 7) := by
  intro Φ_OX
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    by simp, ?_⟩
  have hz2 : (((2 : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]; exact ⟨2, by simp⟩
  have hz3 : (((3 : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]; exact ⟨3, by simp⟩
  ext i; fin_cases i
  · change (((3 / 7 : ℝ) * 5 + 0 * (1 / 5) : ℝ) : UnitAddCircle) =
      (((0 * 5 + 5 / 7 * (1 / 5) : ℝ) : UnitAddCircle))
    rw [show (3 / 7 : ℝ) * 5 + 0 * (1 / 5) = 0 * 5 + 5 / 7 * (1 / 5) + ((2 : ℤ) : ℝ) by norm_num,
      AddCircle.coe_add, hz2, add_zero]
  · change (((3 / 7 : ℝ) * 7 : ℝ) : UnitAddCircle) = (((0 * 7 : ℝ) : UnitAddCircle))
    rw [show (3 / 7 : ℝ) * 7 = 0 * 7 + ((3 : ℤ) : ℝ) by norm_num,
      AddCircle.coe_add, hz3, add_zero]

private noncomputable def ceBump (L η x : ℝ) : ℝ :=
  max 0 (min 1 (min (x / (η * L)) ((L - x) / (η * L))))

private lemma continuous_ceBump (L η : ℝ) : Continuous (ceBump L η) :=
  continuous_const.max (continuous_const.min
    ((continuous_id.div_const _).min ((continuous_const.sub continuous_id).div_const _)))

private lemma ceBump_nonneg (L η x : ℝ) : 0 ≤ ceBump L η x := le_max_left 0 _

private lemma ceBump_le_one (L η x : ℝ) : ceBump L η x ≤ 1 := max_le zero_le_one (min_le_left 1 _)

private lemma ceBump_eq_zero_of_le_zero {L η x : ℝ} (hηL : 0 < η * L) (hx : x ≤ 0) :
    ceBump L η x = 0 :=
  max_eq_left (le_trans (min_le_right 1 _)
    (le_trans (min_le_left _ _) (div_nonpos_of_nonpos_of_nonneg hx hηL.le)))

private lemma ceBump_eq_zero_of_ge {L η x : ℝ} (hηL : 0 < η * L) (hx : L ≤ x) :
    ceBump L η x = 0 :=
  max_eq_left (le_trans (min_le_right 1 _)
    (le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hηL.le)))

private lemma ceBump_eq_one {L η x : ℝ} (hηL : 0 < η * L)
    (hx1 : η * L ≤ x) (hx2 : x ≤ L - η * L) :
    ceBump L η x = 1 := by
  rw [ceBump, min_eq_left (le_min ((one_le_div hηL).mpr hx1) ((one_le_div hηL).mpr (by linarith))),
    max_eq_right zero_le_one]

private noncomputable def ceChi (s : ℝ) : ℝ :=
  ceBump (1 / 4) (1 / 64) s - ceBump (1 / 4) (1 / 64) (s - 1 / 2)

private lemma continuous_ceChi : Continuous ceChi :=
  (continuous_ceBump (1 / 4) (1 / 64)).sub
    ((continuous_ceBump (1 / 4) (1 / 64)).comp (continuous_id.sub continuous_const))

private lemma ceChi_integral_zero : ∫ s in (0 : ℝ)..1, ceChi s = 0 := by
  let g : ℝ → ℝ := ceBump (1 / 4) (1 / 64)
  have hg : Continuous g := continuous_ceBump (1 / 4) (1 / 64)
  have hηL : (0 : ℝ) < (1 / 64) * (1 / 4) := by norm_num
  have hz : ∀ {a b : ℝ}, a ≤ b → (∀ u ∈ Icc a b, g u = 0) → ∫ u in a..b, g u = 0 :=
    fun hab h ↦ (intervalIntegral.integral_congr (by rwa [uIcc_of_le hab])).trans
      intervalIntegral.integral_zero
  have h1 : ∫ s in (0 : ℝ)..1, g s = ∫ s in (0 : ℝ)..(1 / 4), g s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 (1 / 4)) (hg.intervalIntegrable (1 / 4) 1),
      hz (by norm_num) (fun _ hu ↦ ceBump_eq_zero_of_ge hηL hu.1), add_zero]
  have h2 : ∫ s in (0 : ℝ)..1, g (s - 1 / 2) = ∫ s in (0 : ℝ)..(1 / 4), g s := by
    rw [intervalIntegral.integral_comp_sub_right g (1 / 2),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (0 - 1 / 2) 0) (hg.intervalIntegrable 0 (1 - 1 / 2)),
      hz (by norm_num) (fun _ hu ↦ ceBump_eq_zero_of_le_zero hηL hu.2), zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 (1 / 4)) (hg.intervalIntegrable (1 / 4) (1 - 1 / 2)),
      hz (by norm_num) (fun _ hu ↦ ceBump_eq_zero_of_ge hηL hu.1), add_zero]
  have hg1 : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable 0 1
  have hg2 : IntervalIntegrable (fun s ↦ g (s - 1 / 2)) volume 0 1 :=
    (hg.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 1
  have hsub := intervalIntegral.integral_sub hg1 hg2
  change ∫ s in (0 : ℝ)..1, (g s - g (s - 1 / 2)) = 0
  rw [hsub, h1, h2, sub_self]

private lemma ceIsOpen_parallelogram (c : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    IsOpen (Function.uncurry (torusParallelogramMap c) '' U) := by
  let L : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p ↦ (p.2, p.1 + c * p.2), invFun := fun q ↦ (q.2 - c * q.1, q.1)
      left_inv := fun ⟨v, s⟩ ↦ Prod.ext (by dsimp only; ring) rfl
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (by dsimp only; ring)
      continuous_toFun := continuous_snd.prodMk
        (continuous_fst.add (continuous_const.mul continuous_snd))
      continuous_invFun := (continuous_snd.sub (continuous_const.mul continuous_fst)).prodMk
        continuous_fst }
  have hfun : Function.uncurry (torusParallelogramMap c) =
      Homeomorph.finTwoArrow.symm ∘ Prod.map QuotientAddGroup.mk QuotientAddGroup.mk ∘ L := by
    ext ⟨v, s⟩ i; fin_cases i <;> simp [L, torusParallelogramMap_apply_zero,
      torusParallelogramMap_apply_one]
  rw [hfun]
  exact (Homeomorph.finTwoArrow.symm.isOpenMap.comp ((IsOpenMap.prodMap
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)))
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)))).comp L.isOpenMap))
    U hU

private lemma continuous_ceParallelogramFn {c W : ℝ}
    {gℝ : ℝ × ℝ → ℝ} (hgℝ : Continuous gℝ)
    {g : UnitAddTorus (Fin 2) → ℝ}
    (hg_mem : ∀ {v s : ℝ}, v ∈ Ioo 0 W → s ∈ Ioo 0 1 →
      g (torusParallelogramMap c v s) = gℝ (v, s))
    (hg_not : ∀ {z : UnitAddTorus (Fin 2)},
      z ∉ Function.uncurry (torusParallelogramMap c) '' (Ioo 0 W ×ˢ Ioo 0 1) → g z = 0)
    (hbdry : (∀ s, gℝ (0, s) = 0) ∧ (∀ s, gℝ (W, s) = 0) ∧
      (∀ v, gℝ (v, 0) = 0) ∧ (∀ v, gℝ (v, 1) = 0)) : Continuous g := by
  let Φ : ℝ × ℝ → UnitAddTorus (Fin 2) := Function.uncurry (torusParallelogramMap c)
  let U : Set (ℝ × ℝ) := Ioo 0 W ×ˢ Ioo 0 1
  rw [continuous_iff_continuousAt]; intro z; by_cases hzU : z ∈ Φ '' U
  · obtain ⟨p₀, hp₀, rfl⟩ := hzU
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have himg : IsOpen (Φ '' (U ∩ gℝ ⁻¹' Metric.ball (gℝ p₀) ε)) := ceIsOpen_parallelogram c
      ((isOpen_Ioo.prod isOpen_Ioo).inter (hgℝ.isOpen_preimage _ Metric.isOpen_ball))
    refine Filter.mem_of_superset (himg.mem_nhds ⟨p₀, ⟨hp₀, Metric.mem_ball_self hε⟩, rfl⟩) ?_
    rintro _ ⟨⟨v, s⟩, ⟨⟨hv, hs⟩, hb⟩, rfl⟩
    change dist (g (torusParallelogramMap c v s)) (g (torusParallelogramMap c p₀.1 p₀.2)) < ε
    rw [hg_mem hv hs, hg_mem hp₀.1 hp₀.2]; exact hb
  · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    let Cε : Set (ℝ × ℝ) := (Icc 0 W ×ˢ Icc 0 1) ∩ {p | ε ≤ |gℝ p|}
    have hCε_comp : IsCompact Cε := IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc)
      ((isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_const hgℝ.abs))
      Set.inter_subset_left
    have hCε_sub : Cε ⊆ U := by
      rintro ⟨v, s⟩ ⟨⟨⟨hv0, hvW⟩, ⟨hs0, hs1⟩⟩, hge⟩
      have hne : gℝ (v, s) ≠ 0 := fun h0 ↦ by rw [Set.mem_ofPred_eq, h0, abs_zero] at hge; linarith
      refine ⟨⟨lt_of_le_of_ne hv0 ?_, lt_of_le_of_ne hvW ?_⟩,
        ⟨lt_of_le_of_ne hs0 ?_, lt_of_le_of_ne hs1 ?_⟩⟩
      · rintro rfl; exact hne (hbdry.1 s)
      · rintro rfl; exact hne (hbdry.2.1 s)
      · rintro rfl; exact hne (hbdry.2.2.1 v)
      · rintro rfl; exact hne (hbdry.2.2.2 v)
    have hWε : IsOpen (Φ '' Cε)ᶜ :=
      ((hCε_comp.image (continuous_torusParallelogramMap c)).isClosed).isOpen_compl
    refine Filter.mem_of_superset (hWε.mem_nhds (fun hk ↦ hzU (Set.image_mono hCε_sub hk)))
      fun w hw ↦ ?_
    rw [Set.mem_ofPred_eq, hg_not hzU, Real.dist_eq, sub_zero]
    by_cases hwU : w ∈ Φ '' U
    · obtain ⟨p, hp, rfl⟩ := hwU
      dsimp only [Φ, Function.uncurry_def] at hp ⊢
      rw [hg_mem hp.1 hp.2]; by_contra! hge
      exact hw ⟨p, ⟨⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩, hge⟩, rfl⟩
    · rw [hg_not hwU, abs_zero]; exact hε

/-- **Section 5 flow-time counterexample (part 1: non-return, `BirkForArxiv.tex:350, 360, 381`)**:
For `c = √2` and any positive integer `q ≥ 1`, advancing `torusWindingFlow (√2)` by Euclidean
arc-length time `s = q * √(1 + c^2)` (`= q * √3`) fails to return the first coordinate
(`z 0`) and never returns `z`, whereas true flow traversal time `q` returns the first coordinate. -/
theorem arc_length_time_not_return {q : ℕ} (hq : 0 < q) (z : UnitAddTorus (Fin 2)) :
    let c := Real.sqrt 2
    torusWindingFlow c ((q : ℝ) * Real.sqrt (1 + c ^ 2)) z 0 ≠ z 0 ∧
      torusWindingFlow c ((q : ℝ) * Real.sqrt (1 + c ^ 2)) z ≠ z ∧
      torusWindingFlow c (q : ℝ) z 0 = z 0 := by
  intro c
  have hc2 : 1 + c ^ 2 = 3 := by dsimp [c]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hirr3 : Irrational (Real.sqrt 3) := by
    have hns : ¬ IsSquare (3 : ℕ) := by
      rintro ⟨k, hk⟩
      have : k < 2 := by nlinarith
      interval_cases k <;> omega
    exact irrational_sqrt_natCast_iff.mpr hns
  have h0_ne : torusWindingFlow c ((q : ℝ) * Real.sqrt (1 + c ^ 2)) z 0 ≠ z 0 := by
    intro heq
    rw [torusWindingFlow_apply, Matrix.cons_val_zero, mul_one] at heq
    have hcoe0 : (((q : ℝ) * Real.sqrt (1 + c ^ 2) : ℝ) : UnitAddCircle) = 0 :=
      add_eq_right.mp heq
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hcoe0
    obtain ⟨k, hk⟩ := hcoe0
    simp only [zsmul_eq_mul, mul_one, hc2] at hk
    exact hirr3.ne_rat ((k : ℚ) / (q : ℚ)) (by
      push_cast; have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      rw [eq_div_iff hqR]; linarith)
  refine ⟨h0_ne, fun hzeq ↦ h0_ne (congrFun hzeq 0), ?_⟩
  rw [torusWindingFlow_apply, Matrix.cons_val_zero, mul_one]
  have hq0 : ((q : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]; exact ⟨(q : ℤ), by simp⟩
  rw [hq0, zero_add]

/-- **Section 5 flow-time counterexample (part 2: nonzero integral over `[0, q √(1+c^2)]`,
`BirkForArxiv.tex:355, 381`)**: For `c = √2` and `(p, q) = (1, 1)`, there exists a continuous
zero-mean observable `g : UnitAddTorus (Fin 2) → ℝ` supported inside the open parallelogram
`torusParallelogramMap (√2) ((0, W) × (0, 1))` (`W = 2 - √2`) with zero fiber integrals on
`[0, 1]` such that at `z = torusParallelogramMap (√2) (1/16) 0`, `∫_0^1 g(T_s z) ds = 0`, yet
`0 < ∫_0^{1 * √(1+c^2)} g(T_s z) ds`. -/
theorem arc_length_integral_nonzero :
    let c := Real.sqrt 2
    let W : ℝ := 2 - Real.sqrt 2
    let z : UnitAddTorus (Fin 2) := torusParallelogramMap c (1 / 16) 0
    ∃ g : UnitAddTorus (Fin 2) → ℝ,
      Continuous g ∧ (∫ x : UnitAddTorus (Fin 2), g x = 0) ∧
      (∀ v ∈ Ioo 0 W, ∫ s in (0 : ℝ)..1, g (torusParallelogramMap c v s) = 0) ∧
      (∀ x, x ∉ Function.uncurry (torusParallelogramMap c) '' (Ioo 0 W ×ˢ Ioo 0 1) → g x = 0) ∧
      (∫ s in (0 : ℝ)..1, g (torusWindingFlow c s z) = 0) ∧
      0 < ∫ s in (0 : ℝ)..((1 : ℝ) * Real.sqrt (1 + c ^ 2)), g (torusWindingFlow c s z) := by
  classical
  intro c W z
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hβ_lt : Real.sqrt 2 - 1 < 1 := by linarith
  have happrox : |c - ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)| * ((1 : ℕ) : ℝ) ^ 2 = Real.sqrt 2 - 1 := by
    dsimp [c]; simp only [Int.cast_one, Nat.cast_one, div_one, one_pow, mul_one]
    exact abs_of_pos (by linarith)
  have hW_eq : W = (1 - (Real.sqrt 2 - 1)) / ((1 : ℕ) : ℝ) := by dsimp [W]; ring
  have hW_pos : 0 < W := by dsimp [W]; linarith
  have hinj : Set.InjOn (Function.uncurry (torusParallelogramMap c)) (Ioo 0 W ×ˢ Ioo 0 1) := by
    have hinj0 := torusParallelogramMap_injOn (c := c) (p := 1) (q := 1) one_pos (by decide)
      hβ_lt happrox hW_eq
    simpa only [Nat.cast_one] using
      hinj0.mono (Set.prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self)
  let Φ : ℝ × ℝ → UnitAddTorus (Fin 2) := Function.uncurry (torusParallelogramMap c)
  let U : Set (ℝ × ℝ) := Ioo 0 W ×ˢ Ioo 0 1
  let gℝ : ℝ × ℝ → ℝ := fun p ↦ ceBump W (1 / 64) p.1 * ceChi p.2
  let g : UnitAddTorus (Fin 2) → ℝ := fun x ↦
    if h : ∃ p : ℝ × ℝ, p ∈ U ∧ Φ p = x then gℝ h.choose else 0
  have hg_mem : ∀ {v s : ℝ}, v ∈ Ioo 0 W → s ∈ Ioo 0 1 →
      g (torusParallelogramMap c v s) = gℝ (v, s) := fun {v s} hv hs ↦ by
    dsimp only [g]; split_ifs with h
    · rw [hinj h.choose_spec.1 (Set.mk_mem_prod hv hs) h.choose_spec.2]
    · exact absurd ⟨(v, s), ⟨hv, hs⟩, rfl⟩ h
  have hg_not : ∀ {x : UnitAddTorus (Fin 2)}, x ∉ Φ '' U → g x = 0 := fun hx ↦ by
    dsimp only [g]; split_ifs with h; exacts [absurd ⟨h.choose, h.choose_spec⟩ hx, rfl]
  have hηW : 0 < (1 / 64 : ℝ) * W := by positivity
  have hηC : (0 : ℝ) < (1 / 64 : ℝ) * (1 / 4) := by norm_num
  have hg_cont : Continuous g := continuous_ceParallelogramFn
    (((continuous_ceBump W (1 / 64)).comp continuous_fst).mul
      (continuous_ceChi.comp continuous_snd))
    (fun hv hs ↦ hg_mem hv hs) (fun hx ↦ hg_not hx)
    ⟨fun s ↦ by dsimp [gℝ]; rw [ceBump_eq_zero_of_le_zero hηW le_rfl, zero_mul],
     fun s ↦ by dsimp [gℝ]; rw [ceBump_eq_zero_of_ge hηW le_rfl, zero_mul],
     fun v ↦ by
       dsimp [gℝ, ceChi]; rw [ceBump_eq_zero_of_le_zero hηC le_rfl,
         ceBump_eq_zero_of_le_zero hηC (by norm_num), sub_zero, mul_zero],
     fun v ↦ by
       dsimp [gℝ, ceChi]; rw [ceBump_eq_zero_of_ge hηC (by norm_num),
         ceBump_eq_zero_of_ge hηC (by norm_num), sub_zero, mul_zero]⟩
  have hfib : ∀ v ∈ Ioo 0 W, ∫ s in (0 : ℝ)..1, g (torusParallelogramMap c v s) = 0 := by
    intro v hv
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun s ↦ gℝ (v, s))
        (fun s hs ↦ hg_mem hv hs),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    change ∫ s in (0 : ℝ)..1, (ceBump W (1 / 64) v * ceChi s) = 0
    rw [intervalIntegral.integral_const_mul, ceChi_integral_zero, mul_zero]
  have hg_mean : ∫ x : UnitAddTorus (Fin 2), g x = 0 := by
    rw [integral_torusParallelogramMap hW_pos one_pos (by simpa only [Nat.cast_one] using hinj)
        hg_cont (by simpa only [Φ, U, Nat.cast_one] using fun x hx ↦ hg_not hx),
      Nat.cast_one, intervalIntegral.integral_of_le hW_pos.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero hfib
  have hfirst0 : ∫ s in (0 : ℝ)..1, g (torusWindingFlow c s z) = 0 := by
    have h16_in : (1 / 16 : ℝ) ∈ Ioo 0 W := ⟨by norm_num, by dsimp [W]; linarith⟩
    have hcongr : EqOn (fun s ↦ g (torusWindingFlow c s z))
        (fun s ↦ g (torusParallelogramMap c (1 / 16) s)) (Ioo 0 1) := fun s _ ↦ by
      dsimp only [z]; rw [torusParallelogramMap_vadd, zero_add]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact hfib (1 / 16) h16_in
  refine ⟨g, hg_cont, hg_mean, hfib, fun x hx ↦ hg_not hx, hfirst0, ?_⟩
  have hc2 : (1 : ℝ) * Real.sqrt (1 + c ^ 2) = Real.sqrt 3 := by
    dsimp [c]; rw [one_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have hsqrt3_lo : (3 / 2 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt3_hi : Real.sqrt 3 < 1735 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hg_flow_cont : Continuous (fun s : ℝ ↦ g (torusWindingFlow c s z)) := by
    refine hg_cont.comp (continuous_pi fun i ↦ ?_)
    simp_rw [torusWindingFlow_apply]
    exact ((AddCircle.continuous_mk' 1).comp
      (continuous_id.mul continuous_const)).add continuous_const
  rw [hc2, ← intervalIntegral.integral_add_adjacent_intervals
    (hg_flow_cont.intervalIntegrable 0 1) (hg_flow_cont.intervalIntegrable 1 (Real.sqrt 3)),
    hfirst0, zero_add]
  let v₁ : ℝ := Real.sqrt 2 - 15 / 16
  have hv₁_lo : (1 / 64 : ℝ) * W ≤ v₁ := by dsimp [v₁, W]; linarith
  have hv₁_hi : v₁ ≤ W - (1 / 64 : ℝ) * W := by
    have hsq127 : (127 * Real.sqrt 2) ^ 2 < (186 : ℝ) ^ 2 := by
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h127 : 127 * Real.sqrt 2 < 186 := by nlinarith
    dsimp [v₁, W]; linarith
  have hv₁_in : v₁ ∈ Ioo 0 W := ⟨lt_of_lt_of_le (by positivity) hv₁_lo, by linarith⟩
  have hbump_v₁ : ceBump W (1 / 64) v₁ = 1 := ceBump_eq_one hηW hv₁_lo hv₁_hi
  have hT1 : torusWindingFlow c 1 z = torusParallelogramMap c v₁ 0 := by
    dsimp only [z]; rw [torusParallelogramMap_vadd]
    have hz1 : (((1 : ℤ) : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]; exact ⟨1, by simp⟩
    ext i; fin_cases i
    · simp [torusParallelogramMap_apply_zero]
    · simp only [Fin.mk_one, torusParallelogramMap_apply_one, mul_zero, add_zero, zero_add]
      rw [show (1 / 16 : ℝ) + c * 1 = v₁ + ((1 : ℤ) : ℝ) by dsimp [v₁, c]; ring,
        AddCircle.coe_add, hz1, add_zero]
  have htail_eq : ∫ s in (1 : ℝ)..(Real.sqrt 3), g (torusWindingFlow c s z) =
      ∫ u in (0 : ℝ)..(Real.sqrt 3 - 1), ceChi u := by
    have hcongr : ∫ s in (1 : ℝ)..(Real.sqrt 3), g (torusWindingFlow c s z) =
        ∫ s in (1 : ℝ)..(Real.sqrt 3), ceChi (s - 1) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs1 : s - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [show s = 1 + (s - 1) by ring, torusWindingFlow_add, hT1, torusParallelogramMap_vadd,
        zero_add, hg_mem hv₁_in hs1]
      dsimp [gℝ]; rw [hbump_v₁, one_mul]; congr 1; ring
    rw [hcongr, intervalIntegral.integral_comp_sub_right ceChi 1, sub_self]
  rw [htail_eq]
  let b : ℝ → ℝ := ceBump (1 / 4) (1 / 64)
  have hchi_int : ∀ u v : ℝ, IntervalIntegrable ceChi volume u v :=
    fun u v ↦ continuous_ceChi.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hchi_int 0 (1 / 2)) (hchi_int (1 / 2) (Real.sqrt 3 - 1))]
  have hleft_ge : (31 / 128 : ℝ) ≤ ∫ u in (0 : ℝ)..(1 / 2), ceChi u := by
    have hpos_on : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ceChi u = b u := fun u hu ↦ by
      dsimp [ceChi, b]
      rw [ceBump_eq_zero_of_le_zero hηC (x := u - 1 / 2) (by linarith [hu.2]), sub_zero]
    have hsplit1 : ∫ u in (0 : ℝ)..(1 / 2), ceChi u =
        (∫ u in (0 : ℝ)..(1 / 256), ceChi u) +
          (∫ u in (1 / 256 : ℝ)..(63 / 256), ceChi u) +
          (∫ u in (63 / 256 : ℝ)..(1 / 2), ceChi u) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hchi_int 0 (1 / 256)) (hchi_int (1 / 256) (63 / 256)),
        intervalIntegral.integral_add_adjacent_intervals
          (hchi_int 0 (63 / 256)) (hchi_int (63 / 256) (1 / 2))]
    have hi1 : 0 ≤ ∫ u in (0 : ℝ)..(1 / 256), ceChi u :=
      intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ by
        rw [hpos_on u ⟨hu.1, by linarith [hu.2]⟩]; exact ceBump_nonneg _ _ _
    have hi3 : 0 ≤ ∫ u in (63 / 256 : ℝ)..(1 / 2), ceChi u :=
      intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ by
        rw [hpos_on u ⟨by linarith [hu.1], hu.2⟩]; exact ceBump_nonneg _ _ _
    have hi2 : ∫ u in (1 / 256 : ℝ)..(63 / 256), ceChi u = 31 / 128 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) (by
        rw [uIcc_of_le (by norm_num)]; intro u hu
        rw [hpos_on u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
        exact ceBump_eq_one hηC (by linarith [hu.1]) (by linarith [hu.2])),
        intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [hsplit1, hi2]; linarith
  have hright_ge : -(Real.sqrt 3 - 3 / 2) ≤ ∫ u in (1 / 2 : ℝ)..(Real.sqrt 3 - 1), ceChi u := by
    have hle_neg : -(Real.sqrt 3 - 3 / 2) =
        ∫ _ in (1 / 2 : ℝ)..(Real.sqrt 3 - 1), (-1 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hle_neg]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hchi_int _ _) fun u hu ↦ ?_
    dsimp [ceChi]
    rw [ceBump_eq_zero_of_ge hηC (by linarith [hu.1]), zero_sub]
    linarith [ceBump_le_one (1 / 4) (1 / 64) (u - 1 / 2)]
  linarith

end Section5Errata

end Papers.arxiv_2601_21404
