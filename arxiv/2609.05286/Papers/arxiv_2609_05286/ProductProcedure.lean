module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rianne de Heide, "Statistical reduction
   before the target is known: two boundary results", arXiv:2609.05286,
   https://arxiv.org/abs/2609.05286. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05286.SequentialModels
public import TauCeti.Probability.Kernel.CountableSampler

import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Sequential `m`-Coordinate Product Procedure and Upper Sample Complexity Bound

This module constructs the `m`-coordinate sequential product procedure executing `m` independent
copies of a one-coordinate sequential test across coordinates `0, ..., m - 1` and proves the upper
bound `C_m^{post}(α, Δ) ≤ m * C_1(α, Δ)` in Theorem 3 (`\label{thm:linear-price}`, Section 3) of
Rianne de Heide, *"Statistical reduction before the target is known: two boundary results"*
(`arXiv:2609.05286`).

## Main declarations

- `Papers.«arxiv-2609.05286».histCount`, `Papers.«arxiv-2609.05286».histPriorCount`,
  `Papers.«arxiv-2609.05286».histStream`: finite-prefix coordinate sample counts and extracted
  per-coordinate observation streams.
- `Papers.«arxiv-2609.05286».productMultiCoordProc`: `m`-coordinate procedure running `m`
  independent copies of a finite-expectation one-coordinate test across coordinates `0, ..., m - 1`.
- `Papers.«arxiv-2609.05286».productMultiCoordProc_isUniformAlphaCorrect`,
  `Papers.«arxiv-2609.05286».productMultiCoordProc_symAvgSampleSize`: uniform `α`-correctness and
  additive symmetric average sample size `m * T.symAvgSampleSize` of `productMultiCoordProc`.
- `Papers.«arxiv-2609.05286».exists_uniformAlphaCorrect_multiCoordSeqProc_finite`,
  `Papers.«arxiv-2609.05286».postSampleComplexity_ne_top`: non-vacuity and finiteness of
  `C_m^{post}(α, Δ)` for `Δ > 0` and `α ∈ (0, 1/2)`.
- `Papers.«arxiv-2609.05286».postSampleComplexity_le_mul`: upper bound
  `C_m^{post}(α, Δ) ≤ m * C_1(α, Δ)`.

## Source correspondence

- `statistical_reduction_boundary_results_v4.tex`, Section 3,
  Theorem 3 (`\label{thm:linear-price}`, upper-bound proof, lines 293–309).
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_05286

attribute [local instance]
  OneCoordSeqTest.mΞ OneCoordSeqTest.hρ
  MultiCoordSeqProc.mΞ MultiCoordSeqProc.hρ MultiCoordSeqProc.hSampling MultiCoordSeqProc.mS

universe u

/-! ### Step-disintegration uniqueness of `trajMeasure` and product-update invariance -/

private def prefixSucc {X : ℕ → Type*} (n : ℕ)
    (p : (Π i : Iic n, X i) × X (n + 1)) : Π i : Iic (n + 1), X i :=
  fun i ↦ if hi : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr hi⟩ else
    (show n + 1 = i.1 by have := Finset.mem_Iic.mp i.2; omega) ▸ p.2

@[fun_prop]
private lemma measurable_prefixSucc {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (n : ℕ) :
    Measurable (prefixSucc (X := X) n) := by
  refine Measurable.of_eval fun ⟨k, hk⟩ ↦ ?_; dsimp [prefixSucc]; split_ifs with h
  · exact (measurable_pi_apply _).comp measurable_fst
  · obtain rfl : k = n + 1 := by have := Finset.mem_Iic.mp hk; omega
    exact measurable_snd

private lemma prefixSucc_frestrictLe {X : ℕ → Type*} (n : ℕ) (x : Π k, X k) :
    prefixSucc n (frestrictLe n x, x (n + 1)) = frestrictLe (n + 1) x := by
  ext ⟨k, hk⟩; dsimp [prefixSucc, frestrictLe]; split_ifs with h
  · rfl
  · obtain rfl : k = n + 1 := by have := Finset.mem_Iic.mp hk; omega
    rfl

/-- Step-disintegration uniqueness of `Kernel.trajMeasure`. -/
theorem eq_trajMeasure {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (ν : Measure (Π n, X n))
    (h0 : ν.map (fun x ↦ x 0) = μ₀)
    (hstep : ∀ n : ℕ, ν.map (fun x ↦ (frestrictLe n x, x (n + 1))) =
      (ν.map (frestrictLe n)) ⊗ₘ κ n) :
    ν = ProbabilityTheory.Kernel.trajMeasure μ₀ κ := by
  let τ := ProbabilityTheory.Kernel.trajMeasure μ₀ κ
  have hpref : ∀ n : ℕ, ν.map (frestrictLe n) = τ.map (frestrictLe n) := by
    intro n; induction n with
    | zero =>
      let e₀ := (MeasurableEquiv.piUnique (fun i : Iic 0 ↦ X i)).symm
      have hcomp : (frestrictLe (π := X) 0) = e₀ ∘ fun x : Π k, X k ↦ x 0 := by
        ext x ⟨k, hk⟩; obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hk); rfl
      have hτ0 : τ.map (frestrictLe 0) = μ₀.map e₀ := by
        dsimp [τ]
        rw [ProbabilityTheory.Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
          ProbabilityTheory.Kernel.traj_map_frestrictLe, ProbabilityTheory.Kernel.partialTraj_self]
        change (ProbabilityTheory.Kernel.deterministic id measurable_id) ∘ₘ (μ₀.map e₀) = μ₀.map e₀
        rw [Measure.deterministic_comp_eq_map measurable_id, Measure.map_id]
      nth_rw 1 [hcomp]; rw [← Measure.map_map e₀.measurable (measurable_pi_apply 0), h0, hτ0]
    | succ n ih =>
      have hcomp : (frestrictLe (π := X) (n + 1)) =
          prefixSucc n ∘ fun x : Π k, X k ↦ (frestrictLe n x, x (n + 1)) :=
        funext fun x ↦ (prefixSucc_frestrictLe n x).symm
      rw [hcomp, ← Measure.map_map (measurable_prefixSucc n) (by fun_prop), hstep n, ih,
        ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.map_map (measurable_prefixSucc n) (by fun_prop)]
  let fam : (n : ℕ) → Measure (Π i : Iic n, X i) := fun n ↦ τ.map (frestrictLe n)
  have hfam_proj : IsProjectiveMeasureFamily (inducedFamily fam) :=
    isProjectiveMeasureFamily_inducedFamily fam fun a b hab ↦ by
      dsimp [fam]; rw [Measure.map_map (measurable_frestrictLe₂ hab) (measurable_frestrictLe b),
        frestrictLe₂_comp_frestrictLe]
  exact IsProjectiveLimit.unique
    ((isProjectiveLimit_nat_iff hfam_proj ν).mpr fun n ↦ by rw [inducedFamily_Iic, hpref n])
    ((isProjectiveLimit_nat_iff hfam_proj τ).mpr fun n ↦ by rw [inducedFamily_Iic])

/-- Updating one coordinate of a dependent function `(Π i, α i) × α r → Π i, α i` is measurable.
-/
theorem measurable_update_snd {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (r : ι) :
    Measurable (fun p : (Π i, α i) × α r ↦ Function.update p.1 r p.2) := by
  refine Measurable.of_eval fun n ↦ ?_; by_cases hn : n = r
  · subst hn; simpa only [Function.update_self] using measurable_snd
  · simp only [Function.update, dite_eq_right hn]; exact (measurable_pi_apply n).comp measurable_fst

/-- Updating one coordinate of `Measure.infinitePi` with an independent draw preserves the
product measure. -/
theorem map_update_infinitePi {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) [∀ n, IsProbabilityMeasure (μ n)] (r : ℕ) :
    ((Measure.infinitePi μ).prod (μ r)).map
        (fun p : (ℕ → α) × α ↦ Function.update p.1 r p.2) = Measure.infinitePi μ := by
  have hmeas := measurable_update_snd (α := fun _ : ℕ ↦ α) r
  refine Measure.eq_infinitePi μ fun s t ht ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i),
    Measure.prod_apply ((MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i).preimage hmeas)]
  classical
  have hfib : ∀ z : ℕ → α, μ r (Prod.mk z ⁻¹'
      ((fun p : (ℕ → α) × α ↦ Function.update p.1 r p.2) ⁻¹' ((s : Set ℕ).pi t))) =
      ((s.erase r : Set ℕ).pi t).indicator (fun _ ↦ if r ∈ s then μ r (t r) else 1) z := by
    intro z; by_cases hz : z ∈ (s.erase r : Set ℕ).pi t
    · rw [Set.indicator_of_mem hz, show Prod.mk z ⁻¹'
          ((fun p : (ℕ → α) × α ↦ Function.update p.1 r p.2) ⁻¹' ((s : Set ℕ).pi t)) =
          if r ∈ s then t r else Set.univ from by
        ext y; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe] at hz ⊢
        split_ifs with hr
        · refine ⟨fun h ↦ by simpa using h r hr, fun hy i hi ↦ ?_⟩
          by_cases hir : i = r
          · subst hir; simpa using hy
          · simpa [Function.update, hir] using hz i (Finset.mem_erase.mpr ⟨hir, hi⟩)
        · refine ⟨fun _ ↦ trivial, fun _ i hi ↦ ?_⟩
          have hir : i ≠ r := fun h' ↦ hr (h' ▸ hi)
          simpa [Function.update, hir] using hz i (Finset.mem_erase.mpr ⟨hir, hi⟩)]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hz, show Prod.mk z ⁻¹'
          ((fun p : (ℕ → α) × α ↦ Function.update p.1 r p.2) ⁻¹' ((s : Set ℕ).pi t)) = ∅ from by
        ext y; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
          Set.mem_empty_iff_false, iff_false]
        intro h; apply hz; intro i hi; obtain ⟨hir, his⟩ := Finset.mem_erase.mp hi
        simpa [Function.update, hir] using h i his, measure_empty]
  simp_rw [hfib,
    lintegral_indicator_const (MeasurableSet.pi (s.erase r).countable_toSet fun i _ ↦ ht i),
    Measure.infinitePi_pi _ fun i _ ↦ ht i]
  by_cases hr : r ∈ s
  · rw [ite_eq_left hr, mul_comm]; exact Finset.prod_erase_mul s (fun i ↦ μ i (t i)) hr
  · rw [ite_eq_right hr, one_mul, Finset.erase_eq_of_notMem hr]

/-- Right-marginal measure-preserving update on a product space. -/
theorem map_prod_snd {Ω₁ Ω₂ β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace β]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    (η : Measure β) [IsProbabilityMeasure η]
    (g : Ω₂ × β → Ω₂) (hg : Measurable g) (hmap : (μ₂.prod η).map g = μ₂) :
    ((μ₁.prod μ₂).prod η).map (fun p : (Ω₁ × Ω₂) × β ↦ (p.1.1, g (p.1.2, p.2))) =
      μ₁.prod μ₂ := by
  have hmeas : Measurable (fun p : (Ω₁ × Ω₂) × β ↦ (p.1.1, g (p.1.2, p.2))) :=
    (measurable_fst.comp measurable_fst).prodMk
      (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply ((hs.prod ht).preimage hmeas)]
  have hfib : ∀ ω : Ω₁ × Ω₂, η (Prod.mk ω ⁻¹'
      ((fun p : (Ω₁ × Ω₂) × β ↦ (p.1.1, g (p.1.2, p.2))) ⁻¹' (s ×ˢ t))) =
      s.indicator (1 : Ω₁ → ℝ≥0∞) ω.1 * η (Prod.mk ω.2 ⁻¹' (g ⁻¹' t)) := fun ⟨x, y⟩ ↦ by
    by_cases hx : x ∈ s
    · rw [show Prod.mk (x, y) ⁻¹' ((fun p : (Ω₁ × Ω₂) × β ↦
          (p.1.1, g (p.1.2, p.2))) ⁻¹' (s ×ˢ t)) = Prod.mk y ⁻¹' (g ⁻¹' t) from by
        ext z; simp [hx]]; simp [hx]
    · rw [show Prod.mk (x, y) ⁻¹' ((fun p : (Ω₁ × Ω₂) × β ↦
          (p.1.1, g (p.1.2, p.2))) ⁻¹' (s ×ˢ t)) = ∅ from by ext z; simp [hx]]; simp [hx]
  simp_rw [hfib]
  have h2 : Measurable (fun y : Ω₂ ↦ η (Prod.mk y ⁻¹' (g ⁻¹' t))) :=
    measurable_measure_prodMk_left (ht.preimage hg)
  rw [lintegral_prod_mul (measurable_one.indicator hs).aemeasurable h2.aemeasurable,
    lintegral_indicator_one hs, ← Measure.prod_apply (ht.preimage hg),
    ← Measure.map_apply hg ht, hmap]

/-- Left-marginal measure-preserving update on a product space. -/
theorem map_prod_fst {Ω₁ Ω₂ β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace β]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    (η : Measure β) [IsProbabilityMeasure η]
    (g : Ω₁ × β → Ω₁) (hg : Measurable g) (hmap : (μ₁.prod η).map g = μ₁) :
    ((μ₁.prod μ₂).prod η).map (fun p : (Ω₁ × Ω₂) × β ↦ (g (p.1.1, p.2), p.1.2)) =
      μ₁.prod μ₂ := by
  have hmeas : Measurable (fun p : (Ω₁ × Ω₂) × β ↦ (g (p.1.1, p.2), p.1.2)) :=
    (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply ((hs.prod ht).preimage hmeas)]
  have hfib : ∀ ω : Ω₁ × Ω₂, η (Prod.mk ω ⁻¹'
      ((fun p : (Ω₁ × Ω₂) × β ↦ (g (p.1.1, p.2), p.1.2)) ⁻¹' (s ×ˢ t))) =
      η (Prod.mk ω.1 ⁻¹' (g ⁻¹' s)) * t.indicator (1 : Ω₂ → ℝ≥0∞) ω.2 := fun ⟨x, y⟩ ↦ by
    by_cases hy : y ∈ t
    · rw [show Prod.mk (x, y) ⁻¹' ((fun p : (Ω₁ × Ω₂) × β ↦
          (g (p.1.1, p.2), p.1.2)) ⁻¹' (s ×ˢ t)) = Prod.mk x ⁻¹' (g ⁻¹' s) from by
        ext z; simp [hy]]; simp [hy]
    · rw [show Prod.mk (x, y) ⁻¹' ((fun p : (Ω₁ × Ω₂) × β ↦
          (g (p.1.1, p.2), p.1.2)) ⁻¹' (s ×ˢ t)) = ∅ from by ext z; simp [hy]]; simp [hy]
  simp_rw [hfib]
  have h1 : Measurable (fun x : Ω₁ ↦ η (Prod.mk x ⁻¹' (g ⁻¹' s))) :=
    measurable_measure_prodMk_left (hs.preimage hg)
  rw [lintegral_prod_mul h1.aemeasurable (measurable_one.indicator ht).aemeasurable,
    lintegral_indicator_one ht, ← Measure.prod_apply (hs.preimage hg),
    ← Measure.map_apply hg hs, hmap]

/-! ### Finite-prefix history extraction and step-extension identities -/

/-- Number of past steps `t < n` in prefix `h` that sampled coordinate `k`. -/
@[expose]
def histCount {Ξ : Type u} {m n : ℕ}
    (h : Π i : Iic n, MultiCoordStep Ξ m i) (k : Fin m) : ℕ :=
  ∑ t : Fin n, if histAction h t = k then 1 else 0

/-- Definitional unfolding of `histCount`. -/
lemma histCount_def {Ξ : Type u} {m n : ℕ}
    (h : Π i : Iic n, MultiCoordStep Ξ m i) (k : Fin m) :
    histCount h k = ∑ t : Fin n, if histAction h t = k then 1 else 0 :=
  rfl

/-- Number of past steps `t' < t` in prefix `h` that sampled coordinate `k`. -/
def histPriorCount {Ξ : Type u} {m n : ℕ}
    (h : Π i : Iic n, MultiCoordStep Ξ m i) (k : Fin m) (t : Fin n) : ℕ :=
  ∑ t' : Fin n, if t' < t ∧ histAction h t' = k then 1 else 0

/-- Padded observation stream extracted from prefix `h` for coordinate `k`: the `r`-th
observation drawn from coordinate `k`, or `0` once `r ≥ histCount h k`. -/
def histStream {Ξ : Type u} {m n : ℕ}
    (h : Π i : Iic n, MultiCoordStep Ξ m i) (k : Fin m) (r : ℕ) : ℝ :=
  ∑ t : Fin n, if histAction h t = k ∧ histPriorCount h k t = r then histObs h t else 0

@[fun_prop]
theorem measurable_histCount {Ξ : Type u} [MeasurableSpace Ξ] (m n : ℕ) (k : Fin m) :
    Measurable (fun h : Π i : Iic n, MultiCoordStep Ξ m i ↦ histCount h k) :=
  Finset.measurable_sum Finset.univ fun t _ ↦
    Measurable.ite ((measurable_histAction Ξ m n t) (measurableSet_singleton k))
      measurable_const measurable_const

@[fun_prop]
theorem measurable_histPriorCount {Ξ : Type u} [MeasurableSpace Ξ] (m n : ℕ)
    (k : Fin m) (t : Fin n) :
    Measurable (fun h : Π i : Iic n, MultiCoordStep Ξ m i ↦ histPriorCount h k t) := by
  refine Finset.measurable_sum Finset.univ fun t' _ ↦ ?_; by_cases ht' : t' < t
  · simp only [ht', true_and]
    exact Measurable.ite ((measurable_histAction Ξ m n t') (measurableSet_singleton k))
      measurable_const measurable_const
  · simp [ht']

@[fun_prop]
theorem measurable_histStream {Ξ : Type u} [MeasurableSpace Ξ] (m n : ℕ) (k : Fin m) :
    Measurable (fun h : Π i : Iic n, MultiCoordStep Ξ m i ↦ histStream h k) :=
  Measurable.of_eval fun r ↦ Finset.measurable_sum Finset.univ fun t _ ↦
    Measurable.ite (((measurable_histAction Ξ m n t) (measurableSet_singleton k)).inter
      ((measurable_histPriorCount m n k t) (measurableSet_singleton r)))
      (measurable_histObs Ξ m n t) measurable_const

theorem histCount_le {Ξ : Type u} {m n : ℕ}
    (h : Π i : Iic n, MultiCoordStep Ξ m i) (k : Fin m) : histCount h k ≤ n := by
  calc histCount h k = ∑ t : Fin n, if histAction h t = k then 1 else 0 := rfl
    _ ≤ ∑ _t : Fin n, 1 := Finset.sum_le_sum fun t _ ↦ by split_ifs <;> omega
    _ = n := by simp

theorem histPriorCount_lt {Ξ : Type u} {m n : ℕ}
    (h : Π i : Iic n, MultiCoordStep Ξ m i) {k : Fin m} {t : Fin n}
    (ht : histAction h t = k) : histPriorCount h k t < histCount h k := by
  have hle : histPriorCount h k t ≤
      ∑ t' ∈ Finset.univ.erase t, if histAction h t' = k then 1 else 0 := by
    rw [histPriorCount, ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    simp only [lt_irrefl, false_and, ↓reduceIte, zero_add]
    exact Finset.sum_le_sum fun t' _ ↦ by split_ifs <;> omega
  have hcount : histCount h k =
      1 + ∑ t' ∈ Finset.univ.erase t, if histAction h t' = k then 1 else 0 := by
    rw [histCount, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), ite_eq_left ht]
  omega

/-- Appends one step `(a, y)` to a finite trajectory prefix `h` of length `n`. -/
@[expose]
def snocPrefix {Ξ : Type u} {m n : ℕ}
    (h : Π i : Iic n, MultiCoordStep Ξ m i) (a : Fin m) (y : ℝ) :
    Π i : Iic (n + 1), MultiCoordStep Ξ m i :=
  fun i ↦ if hi : i.1 ≤ n then h ⟨i.1, Finset.mem_Iic.mpr hi⟩ else
    (show n + 1 = i.1 by have := Finset.mem_Iic.mp i.2; omega) ▸ ULift.up (a, y)

/-- Definitional unfolding of `snocPrefix`. -/
lemma snocPrefix_def {Ξ : Type u} {m n : ℕ}
    (h : Π i : Iic n, MultiCoordStep Ξ m i) (a : Fin m) (y : ℝ) :
    snocPrefix h a y = fun i ↦ if hi : i.1 ≤ n then h ⟨i.1, Finset.mem_Iic.mpr hi⟩ else
      (show n + 1 = i.1 by have := Finset.mem_Iic.mp i.2; omega) ▸ ULift.up (a, y) :=
  rfl

section PrefixHelpers
variable {Ξ : Type u} {m n : ℕ} (h : Π i : Iic n, MultiCoordStep Ξ m i) (a k : Fin m) (y : ℝ)

private lemma histAction_snocPrefix_castSucc (t : Fin n) :
    histAction (snocPrefix h a y) t.castSucc = histAction h t := by
  simp only [histAction_def, snocPrefix, Fin.val_castSucc]
  rw [dite_eq_left (Nat.succ_le_of_lt t.isLt)]

private lemma histAction_snocPrefix_last : histAction (snocPrefix h a y) (Fin.last n) = a := by
  simp only [histAction_def, snocPrefix, Fin.val_last]; rw [dite_eq_right (Nat.not_succ_le_self n)]

private lemma histObs_snocPrefix_castSucc (t : Fin n) :
    histObs (snocPrefix h a y) t.castSucc = histObs h t := by
  simp only [histObs_def, snocPrefix, Fin.val_castSucc]
  rw [dite_eq_left (Nat.succ_le_of_lt t.isLt)]

private lemma histObs_snocPrefix_last : histObs (snocPrefix h a y) (Fin.last n) = y := by
  simp only [histObs_def, snocPrefix, Fin.val_last]; rw [dite_eq_right (Nat.not_succ_le_self n)]

/-- Coordinate sample count after appending one step `(a, y)` to prefix `h`. -/
theorem histCount_snocPrefix :
    histCount (snocPrefix h a y) k = histCount h k + if a = k then 1 else 0 := by
  rw [histCount, Fin.sum_univ_castSucc]
  simp only [histAction_snocPrefix_castSucc, histAction_snocPrefix_last, histCount]

private lemma histPriorCount_snocPrefix_castSucc (t : Fin n) :
    histPriorCount (snocPrefix h a y) k t.castSucc = histPriorCount h k t := by
  rw [histPriorCount, Fin.sum_univ_castSucc, histPriorCount]
  have hlast : ¬ (Fin.last n < t.castSucc) := not_lt.mpr (Fin.le_last t.castSucc)
  simp only [histAction_snocPrefix_castSucc, Fin.castSucc_lt_castSucc_iff, hlast, false_and,
    ↓reduceIte, add_zero]

private lemma histPriorCount_snocPrefix_last :
    histPriorCount (snocPrefix h a y) k (Fin.last n) = histCount h k := by
  rw [histPriorCount, Fin.sum_univ_castSucc, histCount]
  simp only [histAction_snocPrefix_castSucc, Fin.castSucc_lt_last, true_and, lt_irrefl, false_and,
    ↓reduceIte, add_zero]

private lemma histStream_snocPrefix (r : ℕ) :
    histStream (snocPrefix h a y) k r =
      histStream h k r + if a = k ∧ histCount h k = r then y else 0 := by
  rw [histStream, Fin.sum_univ_castSucc, histStream]
  simp only [histAction_snocPrefix_castSucc, histPriorCount_snocPrefix_castSucc,
    histObs_snocPrefix_castSucc, histAction_snocPrefix_last, histPriorCount_snocPrefix_last,
    histObs_snocPrefix_last]

private lemma histStream_snocPrefix_lt {r : ℕ} (hr : r < histCount h k) :
    histStream (snocPrefix h a y) k r = histStream h k r := by
  rw [histStream_snocPrefix, ite_eq_right (fun h' ↦ hr.ne h'.2.symm), add_zero]

private lemma histStream_snocPrefix_self :
    histStream (snocPrefix h k y) k (histCount h k) = y := by
  rw [histStream_snocPrefix, ite_eq_left ⟨rfl, rfl⟩, show histStream h k (histCount h k) = 0 from
    Finset.sum_eq_zero fun t _ ↦ ite_eq_right (fun h' ↦ (histPriorCount_lt h h'.1).ne h'.2),
    zero_add]

end PrefixHelpers

/-- Appending the `(n + 1)`-th step of `ω` to `frestrictLe n ω` equals `frestrictLe (n + 1) ω`. -/
theorem snocPrefix_frestrictLe {Ξ : Type u} {m : ℕ}
    (ω : Π i, MultiCoordStep Ξ m i) (n : ℕ) :
    snocPrefix (frestrictLe n ω) (trajAction ω n) (trajObs ω n) = frestrictLe (n + 1) ω := by
  ext ⟨k, hk⟩; dsimp [snocPrefix, frestrictLe]; split_ifs with h
  · rfl
  · obtain rfl : k = n + 1 := by have := Finset.mem_Iic.mp hk; omega
    rfl

/-- On `{τ = n}`, the stopped coordinate sample count equals `histCount (frestrictLe n ω) j`.
-/
theorem coordSampleCount_eq_histCount {Ξ : Type u} {m : ℕ} (j : Fin m)
    (τ : (Π n, MultiCoordStep Ξ m n) → WithTop ℕ)
    (ω : Π n, MultiCoordStep Ξ m n) {n : ℕ} (hτ : τ ω = (n : WithTop ℕ)) :
    coordSampleCount j τ ω = (histCount (frestrictLe n ω) j : WithTop ℕ) := by
  rw [coordSampleCount_def, hτ,
    show {t : ℕ | (t : WithTop ℕ) < (n : WithTop ℕ) ∧ trajAction ω t = j} =
      Fin.val '' {t : Fin n | histAction (frestrictLe n ω) t = j} from by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_image, Fin.exists_iff, histAction_def,
      frestrictLe_apply, trajAction_def]
    exact ⟨fun ⟨ht, rfl⟩ ↦ ⟨t, Nat.cast_lt.mp ht, rfl, rfl⟩,
      fun ⟨t', ht', h, h'⟩ ↦ ⟨Nat.cast_lt.mpr (h' ▸ ht'), h' ▸ h⟩⟩,
    Fin.val_injective.encard_image, show ({t : Fin n | histAction (frestrictLe n ω) t = j} :
      Set (Fin n)) = ((Finset.univ.filter fun t : Fin n ↦
        histAction (frestrictLe n ω) t = j : Finset (Fin n)) : Set (Fin n)) from by
      ext t; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and],
    Set.encard_coe_eq_coe_finsetCard, histCount, Finset.card_filter]; rfl

/-! ### Sequential `m`-coordinate product procedure and upper bound -/

private lemma iSup_piLE {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] :
    (⨆ n : ℕ, Filtration.piLE (X := X) n) = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le (Filtration.piLE (X := X)).le) ?_
  let mSup := ⨆ n : ℕ, Filtration.piLE (X := X) n
  have hid : @Measurable (Π n, X n) (Π n, X n) mSup MeasurableSpace.pi id := by
    refine @Measurable.of_eval (Π n, X n) ℕ X mSup _ id fun k ↦ ?_
    have hcomp : (fun ω : Π n, X n ↦ ω k) =
        (fun h : Π i : Iic k, X i ↦ h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) ∘ frestrictLe k := rfl
    dsimp only [id]; rw [hcomp]; refine (measurable_pi_apply _).comp ?_
    have hm : Measurable[Filtration.piLE (X := X) k] (frestrictLe (π := X) k) := by
      rw [Filtration.piLE_eq_comap_frestrictLe]; exact comap_measurable _
    exact hm.mono (le_iSup _ k) le_rfl
  exact fun s hs ↦ hid hs

private abbrev histRand {Ξ : Type u} {m n : ℕ} (h : Π i : Iic n, MultiCoordStep Ξ m i) : Ξ :=
  h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩

private lemma measurable_histRand (Ξ : Type u) [MeasurableSpace Ξ] (m n : ℕ) :
    Measurable (histRand (Ξ := Ξ) (m := m) (n := n)) :=
  measurable_pi_apply (⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ : Iic n)

private def allStoppedAt {m n : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ)
    (h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i) : Prop :=
  ∀ k : Fin m, T.stoppingTime (histRand h k, histStream h k) ≤ (histCount h k : WithTop ℕ)

private lemma measurable_prefixCoordTraj {m n : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ)
    (k : Fin m) :
    Measurable (fun h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i ↦
      (histRand h k, histStream h k)) :=
  ((measurable_pi_apply k).comp (measurable_histRand (Fin m → T.Ξ) m n)).prodMk
    (measurable_histStream m n k)

private lemma measurableSet_coordStopped {m n : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ)
    (k : Fin m) :
    MeasurableSet {h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i |
      T.stoppingTime (histRand h k, histStream h k) ≤ (histCount h k : WithTop ℕ)} := by
  rw [show {h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i |
      T.stoppingTime (histRand h k, histStream h k) ≤ (histCount h k : WithTop ℕ)} =
      ⋃ c : Fin (n + 1), {h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i | histCount h k = c.1} ∩
        {h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i |
          T.stoppingTime (histRand h k, histStream h k) ≤ (c.1 : WithTop ℕ)} from by
    ext h; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hle ↦ ⟨⟨histCount h k, Nat.lt_succ_of_le (histCount_le h k)⟩, rfl, hle⟩,
      fun ⟨c, hc, hle⟩ ↦ hc ▸ hle⟩]
  exact MeasurableSet.iUnion fun c ↦
    ((measurable_histCount m n k) (measurableSet_singleton c.1)).inter
      (((oneCoordFiltration T.Ξ).le c.1 _ (T.isStoppingTime c.1)).preimage
        (measurable_prefixCoordTraj T k))

private lemma measurableSet_allStoppedAt {m n : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) :
    MeasurableSet {h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i | allStoppedAt T h} := by
  rw [show {h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i | allStoppedAt T h} =
      ⋂ k : Fin m,
        {h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i |
          T.stoppingTime (histRand h k, histStream h k) ≤ (histCount h k : WithTop ℕ)}
    from by ext h; simp [allStoppedAt]]
  exact MeasurableSet.iInter fun k ↦ measurableSet_coordStopped T k

private noncomputable def findFirstNotStopped {m n : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (l : List (Fin m))
    (h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i) : Fin m := by
  classical
  exact match l with
  | [] => ⟨0, hm⟩
  | k :: ks =>
    if T.stoppingTime (histRand h k, histStream h k) ≤ (histCount h k : WithTop ℕ)
    then findFirstNotStopped hm T ks h else k

private lemma measurable_findFirstNotStopped {m n : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (l : List (Fin m)) :
    Measurable (findFirstNotStopped (n := n) hm T l) := by
  induction l with
  | nil => simp [findFirstNotStopped]
  | cons k ks ih =>
    rw [show findFirstNotStopped (n := n) hm T (k :: ks) =
        fun h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i ↦
          if T.stoppingTime (histRand h k, histStream h k) ≤ (histCount h k : WithTop ℕ)
          then findFirstNotStopped hm T ks h else k from by ext h; simp [findFirstNotStopped]]
    exact Measurable.ite (measurableSet_coordStopped T k) ih measurable_const

private lemma findFirstNotStopped_spec {m n : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (l : List (Fin m))
    (h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i)
    (hex : ∃ k ∈ l,
      ¬ (T.stoppingTime (histRand h k, histStream h k) ≤ (histCount h k : WithTop ℕ))) :
    ¬ (T.stoppingTime (histRand h (findFirstNotStopped hm T l h),
        histStream h (findFirstNotStopped hm T l h)) ≤
      (histCount h (findFirstNotStopped hm T l h) : WithTop ℕ)) := by
  induction l with
  | nil => rcases hex with ⟨k, hk, _⟩; simp at hk
  | cons k ks ih =>
    simp only [findFirstNotStopped]; split_ifs with hstop
    · rcases hex with ⟨k', hk', hnot⟩; rcases List.mem_cons.mp hk' with rfl | hk'
      · exact absurd hstop hnot
      · exact ih ⟨k', hk', hnot⟩
    · exact hstop

private noncomputable def nextCoord (m : ℕ) (hm : 1 ≤ m) {n : ℕ} {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i) : Fin m :=
  findFirstNotStopped hm T (List.finRange m) h

@[fun_prop]
private lemma measurable_nextCoord (m : ℕ) (hm : 1 ≤ m) (n : ℕ) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) : Measurable (nextCoord m hm (n := n) T) :=
  measurable_findFirstNotStopped hm T (List.finRange m)

private lemma nextCoord_spec {m n : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ)
    {h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i} (hnot : ¬ allStoppedAt T h) :
    ¬ (T.stoppingTime (histRand h (nextCoord m hm T h), histStream h (nextCoord m hm T h)) ≤
      (histCount h (nextCoord m hm T h) : WithTop ℕ)) := by
  apply findFirstNotStopped_spec hm T (List.finRange m) h
  dsimp [allStoppedAt] at hnot; push Not at hnot; obtain ⟨k, hk⟩ := hnot
  exact ⟨k, List.mem_finRange k, not_le_of_gt hk⟩

private lemma allStoppedAt_step {m n : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ)
    {ω : Π i, MultiCoordStep (Fin m → T.Ξ) m i} (hn : allStoppedAt T (frestrictLe n ω)) :
    allStoppedAt T (frestrictLe (n + 1) ω) := by
  intro k; rw [← snocPrefix_frestrictLe ω n]; have hk := hn k
  have h1 : histRand (snocPrefix (frestrictLe n ω) (trajAction ω n) (trajObs ω n)) k =
      histRand (frestrictLe n ω) k := rfl
  rw [isStoppingTime_oneCoordFiltration_congr T.isStoppingTime hk h1.symm fun r hr ↦
      (histStream_snocPrefix_lt (frestrictLe n ω) (trajAction ω n) k (trajObs ω n) hr).symm]
  exact hk.trans
    (by rw [histCount_snocPrefix]; exact WithTop.coe_le_coe.mpr (Nat.le_add_right _ _))

private lemma allStoppedAt_mono {m a b : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (hab : a ≤ b)
    {ω : Π i, MultiCoordStep (Fin m → T.Ξ) m i} (ha : allStoppedAt T (frestrictLe a ω)) :
    allStoppedAt T (frestrictLe b ω) := by
  induction b, hab using Nat.le_induction with
  | base => exact ha
  | succ k _ ih => exact allStoppedAt_step T ih

private noncomputable def productStoppingTime {m : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ)
    (ω : Π n, MultiCoordStep (Fin m → T.Ξ) m n) : WithTop ℕ :=
  ⨅ (n : ℕ) (_ : allStoppedAt T (frestrictLe n ω)), (n : WithTop ℕ)

private lemma productStoppingTime_le_iff {m : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ)
    (ω : Π n, MultiCoordStep (Fin m → T.Ξ) m n) (n : ℕ) :
    productStoppingTime T ω ≤ (n : WithTop ℕ) ↔ allStoppedAt T (frestrictLe n ω) := by
  refine ⟨fun hle ↦ ?_, fun hn ↦ iInf₂_le n hn⟩; by_contra hnot
  have hge : ∀ k : ℕ, allStoppedAt T (frestrictLe k ω) → ((n + 1 : ℕ) : WithTop ℕ) ≤ k :=
    fun k hk ↦ if hkn : k ≤ n then absurd (allStoppedAt_mono T hkn hk) hnot
      else WithTop.coe_le_coe.mpr (Nat.lt_of_not_ge hkn)
  exact not_le_of_gt (lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)))
    (le_iInf₂ hge)

private lemma isStoppingTime_productStoppingTime {m : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) :
    IsStoppingTime Filtration.piLE (productStoppingTime (m := m) T) := by
  intro n; rw [Filtration.piLE_eq_comap_frestrictLe]
  exact ⟨{h | allStoppedAt T h}, measurableSet_allStoppedAt T,
    by ext ω; exact (productStoppingTime_le_iff T ω n).symm⟩

private noncomputable def statAtPrefix {m n : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ)
    (h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i) : Fin m → Bool :=
  fun k ↦ T.decision (histRand h k, histStream h k)

@[fun_prop]
private lemma measurable_statAtPrefix {m n : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) :
    Measurable (statAtPrefix (m := m) (n := n) T) :=
  Measurable.of_eval fun k ↦
    (T.measurable_decision.mono T.isStoppingTime.measurableSpace_le le_rfl).comp
      (measurable_prefixCoordTraj T k)

private lemma histStream_mono {m a b : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (hab : a ≤ b)
    (ω : Π i, MultiCoordStep (Fin m → T.Ξ) m i) (k : Fin m) :
    histCount (frestrictLe a ω) k ≤ histCount (frestrictLe b ω) k ∧
      ∀ r < histCount (frestrictLe a ω) k,
        histStream (frestrictLe b ω) k r = histStream (frestrictLe a ω) k r := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨le_rfl, fun _ _ ↦ rfl⟩
  | succ n _ ih =>
    rw [← snocPrefix_frestrictLe ω n]
    exact ⟨by rw [histCount_snocPrefix]; exact ih.1.trans (Nat.le_add_right _ _),
      fun r hr ↦ by rw [histStream_snocPrefix_lt _ _ _ _ (lt_of_lt_of_le hr ih.1), ih.2 r hr]⟩

private lemma statAtPrefix_eq_of_le {m a b : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (hab : a ≤ b)
    {ω : Π i, MultiCoordStep (Fin m → T.Ξ) m i} (ha : allStoppedAt T (frestrictLe a ω)) :
    statAtPrefix T (frestrictLe b ω) = statAtPrefix T (frestrictLe a ω) := by
  ext k; dsimp [statAtPrefix]; have hstop := ha k
  obtain ⟨τk, hτk⟩ : ∃ τk : ℕ,
      T.stoppingTime (histRand (frestrictLe a ω) k, histStream (frestrictLe a ω) k) = τk :=
    Option.ne_none_iff_exists'.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hstop)
  rw [hτk] at hstop
  exact measurable_stopped_oneCoordFiltration_congr T.isStoppingTime T.measurable_decision hτk rfl
    fun r hr ↦ ((histStream_mono T hab ω k).2 r
      (lt_of_lt_of_le hr (WithTop.coe_le_coe.mp hstop))).symm

private noncomputable def productStoppedStat {m : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ)
    (ω : Π n, MultiCoordStep (Fin m → T.Ξ) m n) : Fin m → Bool :=
  match productStoppingTime T ω with
  | ⊤ => fun _ ↦ false
  | (n : ℕ) => statAtPrefix T (frestrictLe n ω)

private lemma productStoppedStat_eq_of_le {m n : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ)
    {ω : Π i, MultiCoordStep (Fin m → T.Ξ) m i}
    (hle : productStoppingTime T ω ≤ (n : WithTop ℕ)) :
    productStoppedStat T ω = statAtPrefix T (frestrictLe n ω) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, productStoppingTime T ω = k :=
    Option.ne_none_iff_exists'.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  rw [hk] at hle; dsimp [productStoppedStat]; rw [hk]
  exact (statAtPrefix_eq_of_le T (WithTop.coe_le_coe.mp hle)
    ((productStoppingTime_le_iff T ω k).mp hk.le)).symm

private lemma measurable_productStoppedStat {m : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) :
    Measurable[(isStoppingTime_productStoppingTime (m := m) T).measurableSpace]
      (productStoppedStat (m := m) T) := by
  classical
  have hmeas_full : Measurable (productStoppedStat (m := m) T) := by
    intro B hB
    rw [show productStoppedStat (m := m) T ⁻¹' B =
        ({ω | productStoppingTime T ω = ⊤} ∩ if (fun _ : Fin m ↦ false) ∈ B then .univ else ∅) ∪
        ⋃ n : ℕ, {ω | productStoppingTime T ω = (n : WithTop ℕ)} ∩
          (frestrictLe n ⁻¹' (statAtPrefix T ⁻¹' B)) from by
      ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq]
      cases hτ : productStoppingTime T ω with
      | top => simp only [productStoppedStat, hτ, true_and]; split_ifs with h <;> simp [h]
      | coe n => simp [productStoppedStat, hτ]]
    refine MeasurableSet.union (MeasurableSet.inter
      ((isStoppingTime_productStoppingTime T).measurable' (measurableSet_singleton (⊤ : WithTop ℕ)))
      (by split_ifs <;> simp)) (MeasurableSet.iUnion fun n ↦ MeasurableSet.inter ?_ ?_)
    · exact (Filtration.piLE (X := fun i ↦ MultiCoordStep (Fin m → T.Ξ) m i)).le n _
        ((isStoppingTime_productStoppingTime T).measurableSet_eq n)
    · exact (measurable_statAtPrefix T hB).preimage (measurable_frestrictLe n)
  intro B hB; rw [IsStoppingTime.measurableSet]
  have hpi : @MeasurableSet _ (⨆ n : ℕ, (Filtration.piLE
      (X := fun i ↦ MultiCoordStep (Fin m → T.Ξ) m i) : ℕ → MeasurableSpace _) n)
      (productStoppedStat (m := m) T ⁻¹' B) := by rw [iSup_piLE]; exact hmeas_full hB
  refine ⟨hpi, fun n ↦ ?_⟩
  have hset : (productStoppedStat T ⁻¹' B) ∩ {ω | productStoppingTime T ω ≤ (n : WithTop ℕ)} =
      (frestrictLe n) ⁻¹' ((statAtPrefix T ⁻¹' B) ∩ {h | allStoppedAt T h}) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      productStoppingTime_le_iff]
    refine ⟨fun ⟨hω, hn⟩ ↦ ⟨?_, hn⟩, fun ⟨hω, hn⟩ ↦ ⟨?_, hn⟩⟩
    · rwa [← productStoppedStat_eq_of_le T ((productStoppingTime_le_iff T ω n).mpr hn)]
    · rw [productStoppedStat_eq_of_le T ((productStoppingTime_le_iff T ω n).mpr hn)]; exact hω
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact ⟨(statAtPrefix T ⁻¹' B) ∩ {h | allStoppedAt T h},
    (measurable_statAtPrefix T hB).inter (measurableSet_allStoppedAt T), hset.symm⟩

private lemma map_update_pi_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {β : Type*} [MeasurableSpace β]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (η : Measure β) [IsProbabilityMeasure η] (k : ι)
    (g : α k → β → α k) (hg : Measurable (Function.uncurry g))
    (hmap : ((ν k).prod η).map (Function.uncurry g) = ν k) :
    ((Measure.pi ν).prod η).map (fun q : (Π i, α i) × β ↦ Function.update q.1 k (g (q.1 k) q.2)) =
      Measure.pi ν := by
  let φ : (Π i, α i) × β → Π i, α i := fun q ↦ Function.update q.1 k (g (q.1 k) q.2)
  have hmeas : Measurable φ := by
    refine Measurable.of_eval fun i ↦ ?_; by_cases hik : i = k
    · subst hik; rw [show (fun q : (Π j, α j) × β ↦ φ q i) =
          Function.uncurry g ∘ fun q ↦ (q.1 i, q.2) from by ext q; simp [φ]]
      exact hg.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
    · simp only [φ, Function.update, dite_eq_right hik]
      exact (measurable_pi_apply i).comp measurable_fst
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
    Measure.prod_apply ((MeasurableSet.univ_pi hs).preimage hmeas)]
  let R : Set (Π i, α i) := Set.univ.pi (Function.update s k Set.univ)
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp
    · simpa [Function.update, hik] using hs i
  have hfib : ∀ x : Π i, α i, η (Prod.mk x ⁻¹' (φ ⁻¹' (Set.univ.pi s))) =
      R.indicator (fun x ↦ η (Prod.mk (x k) ⁻¹' (Function.uncurry g ⁻¹' s k))) x := by
    intro x; by_cases hx : x ∈ R
    · rw [Set.indicator_of_mem hx, show Prod.mk x ⁻¹' (φ ⁻¹' (Set.univ.pi s)) =
          Prod.mk (x k) ⁻¹' (Function.uncurry g ⁻¹' s k) from by
        ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
          Function.uncurry_apply_pair, R, φ] at hx ⊢
        refine ⟨fun h ↦ by simpa using h k, fun hy i ↦ ?_⟩
        by_cases hik : i = k
        · subst hik; simpa using hy
        · simpa [Function.update, hik] using hx i]
    · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' (φ ⁻¹' (Set.univ.pi s)) = ∅ from by
        ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
          Set.mem_empty_iff_false, iff_false, R, φ] at hx ⊢
        intro h; apply hx; intro i; by_cases hik : i = k
        · subst hik; simp
        · simpa [Function.update, hik] using h i, measure_empty]
  simp_rw [hfib]
  let hfun : α k → ℝ≥0∞ := fun z ↦ η (Prod.mk z ⁻¹' (Function.uncurry g ⁻¹' s k))
  have hhfun : Measurable hfun := measurable_measure_prodMk_left ((hs k).preimage hg)
  rw [lintegral_indicator hR, Measure.restrict_pi_pi ν (Function.update s k Set.univ),
    ← lintegral_map hhfun (measurable_pi_apply k), Measure.pi_map_eval,
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Measure.restrict_apply_univ],
    lintegral_smul_measure, Function.update_self, Measure.restrict_univ,
    ← Measure.prod_apply ((hs k).preimage hg), ← Measure.map_apply hg (hs k), hmap,
    smul_eq_mul, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun i ↦ ν i (s i)) (Finset.mem_univ k)

/-- Decomposes a Lebesgue integral over a finite measurable index map into fiber integrals.
-/
theorem lintegral_eq_sum_fiber {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [Fintype ι] [MeasurableSingletonClass ι] (μ : Measure Ω)
    (idx : Ω → ι) (hidx : Measurable idx) (g : Ω → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂μ = ∑ i : ι, ∫⁻ x, (idx ⁻¹' {i}).indicator g x ∂μ := by
  have hpt : ∀ x, g x = ∑ i : ι, (idx ⁻¹' {i}).indicator g x := fun x ↦ by
    rw [Finset.sum_eq_single (idx x)]
    · simp
    · intro i _ hi; simp [hi.symm]
    · intro hx; exact absurd (Finset.mem_univ (idx x)) hx
  rw [lintegral_congr hpt]
  exact lintegral_finsetSum Finset.univ fun i _ ↦ hg.indicator (hidx (measurableSet_singleton i))

private lemma measurable_enatToENNReal_stoppingTime {Ω : Type*} [MeasurableSpace Ω]
    {F : Filtration ℕ ‹_›} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime F τ) :
    Measurable (fun ω ↦ ENat.toENNReal (τ ω)) := by
  have h : @Measurable (WithTop ℕ) ℝ≥0∞ WithTop.instMeasurableSpace _ ENat.toENNReal :=
    measurable_of_countable _
  exact h.comp hτ.measurable'

private noncomputable def productSamplingRule (m : ℕ) (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (n : ℕ) :
    Kernel (Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i) (Fin m) :=
  Kernel.deterministic (nextCoord m hm T) (measurable_nextCoord m hm n T)

private instance instIsMarkovKernelProductSamplingRule (m : ℕ) (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (n : ℕ) : IsMarkovKernel (productSamplingRule m hm T n) :=
  ProbabilityTheory.Kernel.isMarkovKernel_deterministic (measurable_nextCoord m hm n T)

private noncomputable def productIdx {m n : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (h : Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i) :
    Fin m × Fin (n + 1) :=
  (nextCoord m hm T h,
    ⟨histCount h (nextCoord m hm T h), Nat.lt_succ_of_le (histCount_le h (nextCoord m hm T h))⟩)

@[fun_prop]
private lemma measurable_productIdx {m n : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) : Measurable (productIdx (n := n) hm T) := by
  intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun ⟨k, r⟩ _ ↦ ?_
  rw [show productIdx (n := n) hm T ⁻¹' {(k, r)} =
      {h | nextCoord m hm T h = k} ∩ {h | histCount h k = r.1} from by
    ext h; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, productIdx, Prod.mk.injEq]
    exact ⟨fun ⟨hk, hr⟩ ↦ ⟨hk, by subst hk; exact Fin.ext_iff.mp hr⟩,
      fun ⟨hk, hr⟩ ↦ ⟨hk, by subst hk; exact Fin.ext hr⟩⟩]
  exact ((measurable_nextCoord m hm n T) (measurableSet_singleton k)).inter
    ((measurable_histCount m n k) (measurableSet_singleton r.1))

private noncomputable def productPrefix {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (x : Fin m → T.Ξ × (ℕ → ℝ)) :
    (n : ℕ) → Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i
  | 0 => fun i ↦ (show 0 = i.1 by have := Finset.mem_Iic.mp i.2; omega) ▸ fun k ↦ (x k).1
  | n + 1 =>
    let h := productPrefix hm T x n; let k := nextCoord m hm T h
    snocPrefix h k ((x k).2 (histCount h k))

@[fun_prop]
private lemma measurable_productPrefix {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (n : ℕ) : Measurable (productPrefix hm T · n) := by
  induction n with
  | zero =>
    refine Measurable.of_eval fun ⟨i, hi⟩ ↦ ?_
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi)
    exact Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  | succ n ih =>
    have hidx : Measurable (fun x ↦ productIdx hm T (productPrefix hm T x n)) :=
      (measurable_productIdx hm T).comp ih
    refine Measurable.of_eval fun ⟨i, hi⟩ ↦ ?_; by_cases hin : i ≤ n
    · rw [show (fun x ↦ productPrefix hm T x (n + 1) ⟨i, hi⟩) =
          fun x ↦ productPrefix hm T x n ⟨i, Finset.mem_Iic.mpr hin⟩ from by
        ext x; dsimp [productPrefix, snocPrefix]; rw [dite_eq_left hin]]
      exact (measurable_pi_apply ⟨i, Finset.mem_Iic.mpr hin⟩).comp ih
    · obtain rfl : i = n + 1 := by have := Finset.mem_Iic.mp hi; omega
      have hlast : ∀ x, productPrefix hm T x (n + 1) ⟨n + 1, hi⟩ =
          ULift.up ((productIdx hm T (productPrefix hm T x n)).1, ∑ p : Fin m × Fin (n + 1),
            if productIdx hm T (productPrefix hm T x n) = p then (x p.1).2 p.2.1 else 0) :=
        fun x ↦ by dsimp [productPrefix, snocPrefix, productIdx]
                   rw [dite_eq_right (Nat.not_succ_le_self n)]; simp [eq_comm]
      simp_rw [hlast]
      exact measurable_up.comp ((measurable_fst.comp hidx).prodMk
        (Finset.measurable_sum Finset.univ fun p _ ↦
          Measurable.ite (hidx (measurableSet_singleton p))
            ((measurable_pi_apply p.2.1).comp (measurable_snd.comp (measurable_pi_apply p.1)))
            measurable_const))

private noncomputable def productTraj {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (x : Fin m → T.Ξ × (ℕ → ℝ)) :
    Π n, MultiCoordStep (Fin m → T.Ξ) m n :=
  fun n ↦ productPrefix hm T x n ⟨n, Finset.mem_Iic.mpr le_rfl⟩

@[fun_prop]
private lemma measurable_productTraj {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) :
    Measurable (productTraj hm T) :=
  Measurable.of_eval fun n ↦ (measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Iic n)).comp
    (measurable_productPrefix hm T n)

private lemma frestrictLe_productTraj {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (x : Fin m → T.Ξ × (ℕ → ℝ)) (n : ℕ) :
    frestrictLe n (productTraj hm T x) = productPrefix hm T x n := by
  induction n with
  | zero => ext ⟨i, hi⟩; obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi); rfl
  | succ n ih =>
    rw [← snocPrefix_frestrictLe (productTraj hm T x) n, ih]
    ext ⟨i, hi⟩; dsimp [snocPrefix, productPrefix, productTraj]
    by_cases hin : i ≤ n <;> [rw [dite_eq_left hin, dite_eq_left hin];
      (obtain rfl : i = n + 1 := by have := Finset.mem_Iic.mp hi; omega
       rw [dite_eq_right (Nat.not_succ_le_self n), dite_eq_right (Nat.not_succ_le_self n)])]

private lemma histRand_productPrefix {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (x : Fin m → T.Ξ × (ℕ → ℝ)) (n : ℕ) (k : Fin m) :
    histRand (productPrefix hm T x n) k = (x k).1 := by
  induction n with | zero => rfl | succ _ ih => exact ih

private lemma histStream_productPrefix {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (x : Fin m → T.Ξ × (ℕ → ℝ)) (n : ℕ) (k : Fin m)
    {r : ℕ} (hr : r < histCount (productPrefix hm T x n) k) :
    histStream (productPrefix hm T x n) k r = (x k).2 r := by
  induction n generalizing r with
  | zero => simp [histCount] at hr
  | succ n ih =>
    dsimp [productPrefix] at hr ⊢; rw [histCount_snocPrefix] at hr
    by_cases hk : nextCoord m hm T (productPrefix hm T x n) = k
    · rw [hk, ite_eq_left rfl] at hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr_lt | rfl
      · rw [hk, histStream_snocPrefix_lt _ _ _ _ hr_lt, ih hr_lt]
      · rw [hk]; exact histStream_snocPrefix_self _ _ _
    · rw [ite_eq_right hk, add_zero] at hr; rw [histStream_snocPrefix_lt _ _ _ _ hr, ih hr]

private lemma stoppingTime_productPrefix_eq {m n : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (x : Fin m → T.Ξ × (ℕ → ℝ)) (k : Fin m) {c : ℕ}
    (hle : T.stoppingTime (x k) ≤ (c : WithTop ℕ) ∨
      T.stoppingTime (histRand (productPrefix hm T x n) k,
        histStream (productPrefix hm T x n) k) ≤ (c : WithTop ℕ))
    (hc : c ≤ histCount (productPrefix hm T x n) k) :
    T.stoppingTime (histRand (productPrefix hm T x n) k,
      histStream (productPrefix hm T x n) k) = T.stoppingTime (x k) := by
  rcases hle with h | h
  · exact isStoppingTime_oneCoordFiltration_congr T.isStoppingTime h
      (histRand_productPrefix hm T x n k).symm
      fun r hr ↦ (histStream_productPrefix hm T x n k (lt_of_lt_of_le hr hc)).symm
  · exact (isStoppingTime_oneCoordFiltration_congr T.isStoppingTime h
      (histRand_productPrefix hm T x n k)
      fun r hr ↦ histStream_productPrefix hm T x n k (lt_of_lt_of_le hr hc)).symm

private lemma sum_histCount_productPrefix {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (x : Fin m → T.Ξ × (ℕ → ℝ)) (n : ℕ) :
    ∑ k : Fin m, histCount (productPrefix hm T x n) k = n := by
  induction n with
  | zero => simp [histCount]
  | succ n ih => dsimp [productPrefix]; simp [histCount_snocPrefix, Finset.sum_add_distrib, ih]

private lemma histCount_productPrefix_le_of_le {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) {x : Fin m → T.Ξ × (ℕ → ℝ)} {τ : Fin m → ℕ}
    (hτ : ∀ k : Fin m, T.stoppingTime (x k) = (τ k : WithTop ℕ))
    {n : ℕ} (hn : n ≤ ∑ k : Fin m, τ k) (k : Fin m) :
    histCount (productPrefix hm T x n) k ≤ τ k := by
  induction n generalizing k with
  | zero => simp [histCount]
  | succ n ih =>
    have ih' := ih (Nat.le_of_succ_le hn)
    have hnot : ¬ allStoppedAt T (productPrefix hm T x n) := fun hall ↦ by
      have hle_sum : ∑ j : Fin m, τ j ≤ ∑ j : Fin m, histCount (productPrefix hm T x n) j :=
        Finset.sum_le_sum fun j _ ↦ by
          have hj := hall j
          rw [stoppingTime_productPrefix_eq hm T x j (Or.inr hj) le_rfl, hτ j] at hj
          exact WithTop.coe_le_coe.mp hj
      rw [sum_histCount_productPrefix hm T x n] at hle_sum; omega
    have hk_not := nextCoord_spec hm T hnot
    dsimp [productPrefix]; rw [histCount_snocPrefix]
    set k_n := nextCoord m hm T (productPrefix hm T x n)
    by_cases hk : k_n = k
    · subst hk; rw [ite_eq_left rfl]
      have hlt : histCount (productPrefix hm T x n) k_n < τ k_n := by
        by_contra hge; push Not at hge
        have hstop_x : T.stoppingTime (x k_n) ≤
            (histCount (productPrefix hm T x n) k_n : WithTop ℕ) :=
          hτ k_n ▸ WithTop.coe_le_coe.mpr hge
        rw [← stoppingTime_productPrefix_eq hm T x k_n (Or.inl hstop_x) le_rfl] at hstop_x
        exact hk_not hstop_x
      omega
    · rw [ite_eq_right hk, add_zero]; exact ih' k

private lemma productStoppingTime_productTraj {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) {x : Fin m → T.Ξ × (ℕ → ℝ)}
    (hfin : ∀ k : Fin m, T.stoppingTime (x k) ≠ ⊤) :
    productStoppingTime T (productTraj hm T x) = ∑ k : Fin m, T.stoppingTime (x k) ∧
      productStoppedStat T (productTraj hm T x) = fun k ↦ T.decision (x k) := by
  choose τ hτ using fun k ↦ Option.ne_none_iff_exists'.mp (hfin k)
  let N : ℕ := ∑ k : Fin m, τ k
  have hsum_τ : ∑ k : Fin m, T.stoppingTime (x k) = (N : WithTop ℕ) := by
    simp_rw [hτ]; exact (map_sum (Nat.castAddMonoidHom (WithTop ℕ)) τ Finset.univ).symm
  have hcount_N : ∀ k : Fin m, histCount (productPrefix hm T x N) k = τ k :=
    fun k ↦ (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ histCount_productPrefix_le_of_le hm T hτ
      le_rfl j)).mp (sum_histCount_productPrefix hm T x N) k (Finset.mem_univ k)
  have hall_N : allStoppedAt T (frestrictLe N (productTraj hm T x)) := fun k ↦ by
    rw [frestrictLe_productTraj]
    have hstop_x : T.stoppingTime (x k) ≤ (histCount (productPrefix hm T x N) k : WithTop ℕ) := by
      rw [hτ k, hcount_N k]; rfl
    rwa [stoppingTime_productPrefix_eq hm T x k (Or.inl hstop_x) le_rfl]
  have hle_N : productStoppingTime T (productTraj hm T x) ≤ (N : WithTop ℕ) :=
    (productStoppingTime_le_iff T (productTraj hm T x) N).mpr hall_N
  have hge_N : (N : WithTop ℕ) ≤ productStoppingTime T (productTraj hm T x) :=
    le_iInf₂ fun n hn ↦ WithTop.coe_le_coe.mpr <| by
      rw [frestrictLe_productTraj] at hn; rw [← sum_histCount_productPrefix hm T x n]
      exact Finset.sum_le_sum fun k _ ↦ by
        have hk := hn k; rw [stoppingTime_productPrefix_eq hm T x k (Or.inr hk) le_rfl, hτ k] at hk
        exact WithTop.coe_le_coe.mp hk
  refine ⟨(le_antisymm hle_N hge_N).trans hsum_τ.symm, ?_⟩
  rw [productStoppedStat_eq_of_le T hle_N, frestrictLe_productTraj]; ext k; dsimp [statAtPrefix]
  exact measurable_stopped_oneCoordFiltration_congr T.isStoppingTime T.measurable_decision
    (hτ k) (histRand_productPrefix hm T x N k).symm
    fun r hr ↦ (histStream_productPrefix hm T x N k (hcount_N k ▸ hr)).symm

private lemma productPrefix_upd_eq {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (x : Fin m → T.Ξ × (ℕ → ℝ)) (k : Fin m) (y : ℝ) (n : ℕ) :
    ∀ t ≤ n, productPrefix hm T (Function.update x k
        ((x k).1, Function.update (x k).2 (histCount (productPrefix hm T x n) k) y)) t =
      productPrefix hm T x t := by
  let r₀ := histCount (productPrefix hm T x n) k
  let x' := Function.update x k ((x k).1, Function.update (x k).2 r₀ y)
  intro t ht; induction t with
  | zero =>
    ext ⟨i, hi⟩; obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi)
    ext j; dsimp [productPrefix, x']; by_cases hjk : j = k <;> simp [hjk]
  | succ t ih =>
    dsimp [productPrefix]; rw [ih (Nat.le_of_lt ht)]
    set h_t := productPrefix hm T x t; set k_t := nextCoord m hm T h_t
    have hobs : (x' k_t).2 (histCount h_t k_t) = (x k_t).2 (histCount h_t k_t) := by
      dsimp [x']; by_cases hkk : k_t = k
      · subst hkk; simp only [Function.update_self]
        have hlt : histCount (productPrefix hm T x t) k_t < r₀ := by
          have hstep : histCount (productPrefix hm T x (t + 1)) k_t =
              histCount (productPrefix hm T x t) k_t + 1 := by
            dsimp [productPrefix]; rw [histCount_snocPrefix, ite_eq_left rfl]
          have hmono : histCount (productPrefix hm T x (t + 1)) k_t ≤ r₀ := by
            dsimp [r₀]
            rw [← frestrictLe_productTraj hm T x (t + 1), ← frestrictLe_productTraj hm T x n]
            exact (histStream_mono T ht (productTraj hm T x) k_t).1
          omega
        rw [Function.update_of_ne hlt.ne]
      · rw [Function.update_of_ne hkk]
    rw [hobs]

private lemma map_pi_oneCoordMeasure_upd {Ξ : Type u} [MeasurableSpace Ξ] {m : ℕ}
    (ρ : Measure Ξ) [IsProbabilityMeasure ρ] (Δ : ℝ) (σ : Fin m → Bool) (k : Fin m) (r : ℕ) :
    ((Measure.pi fun j : Fin m ↦ oneCoordMeasure Ξ ρ Δ (σ j)).prod (gaussianStep Δ (σ k))).map
        (fun q : (Fin m → Ξ × (ℕ → ℝ)) × ℝ ↦
          Function.update q.1 k ((q.1 k).1, Function.update (q.1 k).2 r q.2)) =
      Measure.pi fun j : Fin m ↦ oneCoordMeasure Ξ ρ Δ (σ j) :=
  map_update_pi_comp (fun j ↦ oneCoordMeasure Ξ ρ Δ (σ j)) (gaussianStep Δ (σ k)) k
    (fun ω y ↦ (ω.1, Function.update ω.2 r y))
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_update_snd (α := fun _ : ℕ ↦ ℝ) r).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    (map_prod_snd ρ (Measure.infinitePi fun _ ↦ gaussianStep Δ (σ k)) (gaussianStep Δ (σ k))
      (fun q : (ℕ → ℝ) × ℝ ↦ Function.update q.1 r q.2)
      (measurable_update_snd (α := fun _ : ℕ ↦ ℝ) r)
      (map_update_infinitePi (fun _ ↦ gaussianStep Δ (σ k)) r))

private lemma map_productTraj_eq_measure (m : ℕ) (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (σ : Fin m → Bool) :
    (Measure.pi fun k : Fin m ↦ T.measure (σ k)).map (productTraj hm T) =
      multiCoordMeasure (Fin m → T.Ξ) (Measure.pi fun _ : Fin m ↦ T.ρ)
        (productSamplingRule m hm T) Δ σ := by
  let μ_prod : Measure (Fin m → T.Ξ × (ℕ → ℝ)) := Measure.pi fun k : Fin m ↦ T.measure (σ k)
  have : IsProbabilityMeasure (μ_prod.map (productTraj hm T)) :=
    ⟨by rw [Measure.map_apply (measurable_productTraj hm T) .univ, Set.preimage_univ, measure_univ]⟩
  refine eq_trajMeasure (Measure.pi fun _ : Fin m ↦ T.ρ)
    (multiCoordStepKernel (Fin m → T.Ξ) m (productSamplingRule m hm T) Δ σ)
    (μ_prod.map (productTraj hm T)) ?_ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) (measurable_productTraj hm T),
      show (fun ω : Π n, MultiCoordStep (Fin m → T.Ξ) m n ↦ ω 0) ∘ productTraj hm T =
        fun x k ↦ (x k).1 from rfl, Measure.pi_map_pi fun k ↦ measurable_fst.aemeasurable]
    congr 1; funext k; change (oneCoordMeasure T.Ξ T.ρ Δ (σ k)).map Prod.fst = T.ρ
    rw [oneCoordMeasure_def, Measure.map_fst_prod]; simp
  · intro n
    have : IsProbabilityMeasure ((μ_prod.map (productTraj hm T)).map (frestrictLe n)) :=
      ⟨by rw [Measure.map_apply (measurable_frestrictLe n) .univ, Set.preimage_univ, measure_univ]⟩
    refine Measure.ext fun s hs ↦ ?_
    let f : (Π i : Iic n, MultiCoordStep (Fin m → T.Ξ) m i) ×
        MultiCoordStep (Fin m → T.Ξ) m (n + 1) → ℝ≥0∞ := s.indicator 1
    have hf : Measurable f := measurable_one.indicator hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
    change ∫⁻ p, f p ∂((μ_prod.map (productTraj hm T)).map
        (fun ω ↦ (frestrictLe n ω, ω (n + 1)))) =
      ∫⁻ p, f p ∂(((μ_prod.map (productTraj hm T)).map (frestrictLe n)) ⊗ₘ
        multiCoordStepKernel (Fin m → T.Ξ) m (productSamplingRule m hm T) Δ σ n)
    have hstep_meas : Measurable (fun x : Fin m → T.Ξ × (ℕ → ℝ) ↦ (productPrefix hm T x n,
        productPrefix hm T x (n + 1) ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)) :=
      (measurable_productPrefix hm T n).prodMk
        ((measurable_pi_apply (⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ : Iic (n + 1))).comp
          (measurable_productPrefix hm T (n + 1)))
    rw [Measure.lintegral_compProd hf, Measure.map_map (by fun_prop) (measurable_productTraj hm T),
      show (fun ω ↦ (frestrictLe n ω, ω (n + 1))) ∘ productTraj hm T = fun x ↦
        (productPrefix hm T x n, productPrefix hm T x (n + 1) ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
        from funext fun x ↦ Prod.ext (frestrictLe_productTraj hm T x n) rfl,
      lintegral_map hf hstep_meas, Measure.map_map (measurable_frestrictLe n)
        (measurable_productTraj hm T),
      show (frestrictLe (π := fun i ↦ MultiCoordStep (Fin m → T.Ξ) m i) n) ∘ productTraj hm T =
        fun x ↦ productPrefix hm T x n from funext (frestrictLe_productTraj hm T · n),
      lintegral_map hf.lintegral_kernel_prod_right' (measurable_productPrefix hm T n)]
    let idx := fun x : Fin m → T.Ξ × (ℕ → ℝ) ↦ productIdx hm T (productPrefix hm T x n)
    have hidx : Measurable idx :=
      (measurable_productIdx hm T).comp (measurable_productPrefix hm T n)
    let lhsFn : (Fin m → T.Ξ × (ℕ → ℝ)) → ℝ≥0∞ := fun x ↦
      f (productPrefix hm T x n, productPrefix hm T x (n + 1) ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
    let κn := (multiCoordStepKernel (Fin m → T.Ξ) m (productSamplingRule m hm T) Δ σ n).comap
      (fun x ↦ productPrefix hm T x n) (measurable_productPrefix hm T n)
    have hrhs_kmeas : Measurable (fun x ↦ ∫⁻ z, f (productPrefix hm T x n, z) ∂(κn x)) :=
      (hf.comp (((measurable_productPrefix hm T n).comp measurable_fst).prodMk
        measurable_snd)).lintegral_kernel_prod_right'
    change ∫⁻ x, lhsFn x ∂μ_prod = ∫⁻ x, ∫⁻ z, f (productPrefix hm T x n, z) ∂(κn x) ∂μ_prod
    rw [lintegral_eq_sum_fiber μ_prod idx hidx lhsFn (hf.comp hstep_meas),
      lintegral_eq_sum_fiber μ_prod idx hidx _ hrhs_kmeas]
    refine Finset.sum_congr rfl fun ⟨k, r⟩ _ ↦ ?_
    let upd : (Fin m → T.Ξ × (ℕ → ℝ)) × ℝ → Fin m → T.Ξ × (ℕ → ℝ) := fun q ↦
      Function.update q.1 k ((q.1 k).1, Function.update (q.1 k).2 r.1 q.2)
    have hupd_map : (μ_prod.prod (gaussianStep Δ (σ k))).map upd = μ_prod :=
      map_pi_oneCoordMeasure_upd T.ρ Δ σ k r.1
    have hupd_meas : Measurable upd :=
      (measurable_update_snd (α := fun _ : Fin m ↦ T.Ξ × (ℕ → ℝ)) k).comp (measurable_fst.prodMk
        ((measurable_fst.comp ((measurable_pi_apply k).comp measurable_fst)).prodMk
          ((measurable_update_snd (α := fun _ : ℕ ↦ ℝ) r.1).comp
            ((measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst)).prodMk
              measurable_snd))))
    have hupd_pref : ∀ x y, idx x = (k, r) →
        productPrefix hm T (upd (x, y)) n = productPrefix hm T x n := fun x y hx ↦ by
      dsimp [idx, productIdx] at hx; obtain ⟨hk_eq, hr_eq⟩ := Prod.ext_iff.mp hx; subst hk_eq
      dsimp [upd]; rw [← Fin.ext_iff.mp hr_eq]; exact productPrefix_upd_eq hm T x _ y n n le_rfl
    have hupd_idx : ∀ x y, idx (upd (x, y)) = (k, r) ↔ idx x = (k, r) := fun x y ↦
      ⟨fun hxy ↦ by
        have h0 := hupd_pref (upd (x, y)) ((x k).2 r.1) hxy
        have hid : upd (upd (x, y), (x k).2 r.1) = x := by
          funext j; by_cases hjk : j = k
          · subst hjk; exact Prod.ext (by simp [upd])
              (funext fun t ↦ by by_cases htr : t = r.1 <;> simp [upd, htr])
          · simp [upd, hjk]
        rw [hid] at h0; dsimp [idx] at hxy ⊢; rw [h0, hxy],
       fun hx ↦ by dsimp [idx] at hx ⊢; rw [hupd_pref x y hx, hx]⟩
    nth_rw 1 [← hupd_map]
    rw [lintegral_map (f := (idx ⁻¹' {(k, r)}).indicator lhsFn)
      ((hf.comp hstep_meas).indicator (hidx (measurableSet_singleton (k, r)))) hupd_meas]
    let oneFn : (Fin m → T.Ξ × (ℕ → ℝ)) → ℝ≥0∞ := fun _ ↦ 1
    let g_prod : (Fin m → T.Ξ × (ℕ → ℝ)) × ℝ → ℝ≥0∞ := fun q ↦
      (idx ⁻¹' {(k, r)}).indicator oneFn q.1 * f (productPrefix hm T q.1 n, ULift.up (k, q.2))
    have hpt : (fun q : (Fin m → T.Ξ × (ℕ → ℝ)) × ℝ ↦
        (idx ⁻¹' {(k, r)}).indicator lhsFn (upd q)) = g_prod := by
      ext ⟨x, y⟩; by_cases hx : idx x = (k, r)
      · have hxy : idx (upd (x, y)) = (k, r) := (hupd_idx x y).mpr hx
        have hpref := hupd_pref x y hx
        dsimp [idx, productIdx] at hx; obtain ⟨hk_eq, hr_eq⟩ := Prod.ext_iff.mp hx
        have hk' : nextCoord m hm T (productPrefix hm T x n) = k := hk_eq
        have hr' : histCount (productPrefix hm T x n) k = r.1 := by
          simpa [hk'] using Fin.ext_iff.mp hr_eq
        dsimp [g_prod, oneFn]; rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hx, one_mul]
        dsimp [lhsFn, productPrefix, snocPrefix]
        rw [dite_eq_right (Nat.not_succ_le_self n), hpref]; simp [hk', hr', upd]
      · dsimp [g_prod]; rw [Set.indicator_of_notMem (fun h ↦ hx ((hupd_idx x y).mp h)),
          Set.indicator_of_notMem hx, zero_mul]
    have hg_prod_meas : Measurable g_prod :=
      ((Measurable.indicator measurable_const (hidx (measurableSet_singleton (k, r)))).comp
        measurable_fst).mul (hf.comp (((measurable_productPrefix hm T n).comp measurable_fst).prodMk
          (measurable_up.comp (measurable_const.prodMk measurable_snd))))
    rw [hpt, MeasureTheory.lintegral_prod _ hg_prod_meas.aemeasurable]
    refine lintegral_congr fun x ↦ ?_; by_cases hx : idx x = (k, r)
    · dsimp [idx, productIdx] at hx
      have hk_eq : nextCoord m hm T (productPrefix hm T x n) = k := (Prod.ext_iff.mp hx).1
      dsimp [g_prod, oneFn]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      simp_rw [one_mul]; dsimp [κn]
      rw [lintegral_multiCoordStepKernel (f := fun z ↦ f (productPrefix hm T x n, z)) _ _ _ _ _
        (hf.comp (measurable_const.prodMk measurable_id))]
      dsimp [productSamplingRule]
      have : Measurable (fun j : Fin m ↦
          ∫⁻ y : ℝ, f (productPrefix hm T x n, ULift.up (j, y)) ∂(gaussianStep Δ (σ j))) :=
        fun _ _ ↦ MeasurableSpace.measurableSet_top
      rw [Kernel.lintegral_deterministic (measurable_nextCoord m hm n T), hk_eq]
    · dsimp [g_prod]; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp_rw [zero_mul]; rw [lintegral_zero]

private lemma ae_all_not_top_pi {m : ℕ} {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ)
    (hfin : T.symAvgSampleSize ≠ ⊤) (σ : Fin m → Bool) :
    ∀ᵐ x ∂(Measure.pi fun k : Fin m ↦ T.measure (σ k)),
      ∀ k : Fin m, T.stoppingTime (x k) ≠ ⊤ := by
  have hsum_ne_top : T.expectedSampleSize true + T.expectedSampleSize false ≠ ⊤ := fun htop ↦ by
    rw [OneCoordSeqTest.symAvgSampleSize_def, htop, ENNReal.top_div] at hfin; exact hfin rfl
  have hT_ae : ∀ b : Bool, ∀ᵐ z ∂(T.measure b), T.stoppingTime z ≠ ⊤ := fun b ↦ by
    have hlt_top : T.expectedSampleSize b < ⊤ := by
      cases b
      · exact lt_of_le_of_lt le_add_self (lt_top_iff_ne_top.mpr hsum_ne_top)
      · exact lt_of_le_of_lt le_self_add (lt_top_iff_ne_top.mpr hsum_ne_top)
    exact (ae_lt_top (measurable_enatToENNReal_stoppingTime T.isStoppingTime)
      hlt_top.ne).mono fun z hz htop ↦ by
        have htop' : ENat.toENNReal (T.stoppingTime z) = ⊤ := htop ▸ ENat.toENNReal_top
        rw [htop'] at hz; exact lt_irrefl _ hz
  rw [ae_all_iff]
  exact fun k ↦ (Measure.tendsto_eval_ae_ae (μ := fun k : Fin m ↦ T.measure (σ k))
    (i := k)).eventually (hT_ae (σ k))

private lemma ae_finite_productMultiCoordProc (m : ℕ) (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (hfin : T.symAvgSampleSize ≠ ⊤) (σ : Fin m → Bool) :
    ∀ᵐ ω ∂(multiCoordMeasure (Fin m → T.Ξ) (Measure.pi fun _ : Fin m ↦ T.ρ)
        (productSamplingRule m hm T) Δ σ), productStoppingTime T ω ≠ ⊤ := by
  rw [ae_iff, ← map_productTraj_eq_measure m hm T σ,
    show {ω : Π n, MultiCoordStep (Fin m → T.Ξ) m n | ¬ productStoppingTime T ω ≠ ⊤} =
      productStoppingTime T ⁻¹' {⊤} from by ext ω; simp,
    Measure.map_apply (measurable_productTraj hm T)
      ((isStoppingTime_productStoppingTime T).measurable'
        (measurableSet_singleton (⊤ : WithTop ℕ))),
    show productTraj hm T ⁻¹' (productStoppingTime T ⁻¹' {⊤}) =
      {x | ¬ (productStoppingTime T (productTraj hm T x) ≠ ⊤)} from by ext x; simp, ← ae_iff]
  filter_upwards [ae_all_not_top_pi T hfin σ] with x hx
  exact (productStoppingTime_productTraj hm T hx).1 ▸ (WithTop.sum_ne_top.mpr fun k _ ↦ hx k)

/-- Sequential `m`-coordinate procedure executing `m` independent copies of a finite-expectation
one-coordinate test `T` across coordinates `0, ..., m - 1` and retaining all `m` terminal
decisions. -/
noncomputable def productMultiCoordProc (m : ℕ) (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (hfin : T.symAvgSampleSize ≠ ⊤) :
    MultiCoordSeqProc.{u} m Δ where
  Ξ := Fin m → T.Ξ; ρ := Measure.pi fun _ : Fin m ↦ T.ρ
  samplingRule := productSamplingRule m hm T; stoppingTime := productStoppingTime T
  isStoppingTime := isStoppingTime_productStoppingTime T
  ae_finite := ae_finite_productMultiCoordProc m hm T hfin; S := Fin m → Bool
  stoppedStat := productStoppedStat T; measurable_stoppedStat := measurable_productStoppedStat T
  decoder := fun j s ↦ s j; measurable_decoder := fun j ↦ measurable_pi_apply j

/-- If `T` is `α`-correct with finite symmetric average sample size, then
`productMultiCoordProc m hm T hfin` is uniformly `α`-correct. -/
theorem productMultiCoordProc_isUniformAlphaCorrect {m : ℕ} (hm : 1 ≤ m) {α Δ : ℝ}
    {T : OneCoordSeqTest.{u} Δ} (hT : T.IsAlphaCorrect α) (hfin : T.symAvgSampleSize ≠ ⊤) :
    (productMultiCoordProc m hm T hfin).IsUniformAlphaCorrect α := by
  intro j σ
  let μ_prod : Measure (Fin m → T.Ξ × (ℕ → ℝ)) := Measure.pi fun k : Fin m ↦ T.measure (σ k)
  change (multiCoordMeasure (Fin m → T.Ξ) (Measure.pi fun _ : Fin m ↦ T.ρ)
      (productSamplingRule m hm T) Δ σ) {ω | productStoppedStat T ω j ≠ σ j} ≤ ENNReal.ofReal α
  have hmeas_stat : Measurable (fun ω : Π n, MultiCoordStep (Fin m → T.Ξ) m n ↦
      productStoppedStat T ω j) :=
    (measurable_pi_apply j).comp ((measurable_productStoppedStat T).mono
      (isStoppingTime_productStoppingTime T).measurableSpace_le le_rfl)
  rw [← map_productTraj_eq_measure m hm T σ,
    show {ω : Π n, MultiCoordStep (Fin m → T.Ξ) m n | productStoppedStat T ω j ≠ σ j} =
      (fun ω ↦ productStoppedStat T ω j) ⁻¹' {σ j}ᶜ from rfl,
    Measure.map_apply (measurable_productTraj hm T)
      (hmeas_stat (measurableSet_singleton (σ j)).compl)]
  have hae_set : (productTraj hm T ⁻¹' ((fun ω ↦ productStoppedStat T ω j) ⁻¹' {σ j}ᶜ)) =ᵐ[μ_prod]
      {x : Fin m → T.Ξ × (ℕ → ℝ) | T.decision (x j) ≠ σ j} := by
    filter_upwards [ae_all_not_top_pi T hfin σ] with x hx
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [(productStoppingTime_productTraj hm T hx).2]
  have hdec : Measurable T.decision :=
    T.measurable_decision.mono T.isStoppingTime.measurableSpace_le le_rfl
  rw [measure_congr hae_set,
    show {x : Fin m → T.Ξ × (ℕ → ℝ) | T.decision (x j) ≠ σ j} =
      (fun x : Fin m → T.Ξ × (ℕ → ℝ) ↦ x j) ⁻¹' (T.decision ⁻¹' {σ j}ᶜ) from rfl,
    ← Measure.map_apply (measurable_pi_apply j) (hdec (measurableSet_singleton (σ j)).compl),
    (measurePreserving_eval (fun k : Fin m ↦ T.measure (σ k)) j).map_eq]
  exact (T.isAlphaCorrect_iff_forall α).mp hT (σ j)

private lemma sum_bool_pi_eval {m : ℕ} (hm : 1 ≤ m) (k : Fin m) (f : Bool → ℝ≥0∞) :
    ∑ σ : Fin m → Bool, f (σ k) = (2 ^ (m - 1) : ℝ≥0∞) * (f true + f false) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); rw [Nat.succ_sub_one]
  let e1 := Equiv.arrowCongr (Equiv.swap k 0) (Equiv.refl Bool)
  let e2 : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun τ ↦ (τ 0, Fin.tail τ), invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := Fin.cons_self_tail, right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl }
  rw [Fintype.sum_equiv (e1.trans e2) _ (fun p : Bool × (Fin n → Bool) ↦ f p.1)
      (fun σ ↦ by simp [e1, e2]), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

/-- The symmetric average sample size of `productMultiCoordProc m hm T hfin` equals
`m * T.symAvgSampleSize`. -/
theorem productMultiCoordProc_symAvgSampleSize {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (T : OneCoordSeqTest.{u} Δ) (hfin : T.symAvgSampleSize ≠ ⊤) :
    (productMultiCoordProc m hm T hfin).symAvgSampleSize = (m : ℝ≥0∞) * T.symAvgSampleSize := by
  have hexp : ∀ σ : Fin m → Bool,
      (productMultiCoordProc m hm T hfin).expectedStoppingTime σ =
        ∑ k : Fin m, T.expectedSampleSize (σ k) := by
    intro σ
    let μ_prod : Measure (Fin m → T.Ξ × (ℕ → ℝ)) := Measure.pi fun k : Fin m ↦ T.measure (σ k)
    change ∫⁻ ω, ENat.toENNReal (productStoppingTime T ω)
        ∂(multiCoordMeasure (Fin m → T.Ξ) (Measure.pi fun _ : Fin m ↦ T.ρ)
          (productSamplingRule m hm T) Δ σ) = ∑ k : Fin m, T.expectedSampleSize (σ k)
    rw [← map_productTraj_eq_measure m hm T σ, lintegral_map
      (measurable_enatToENNReal_stoppingTime (isStoppingTime_productStoppingTime T))
      (measurable_productTraj hm T)]
    have hae_eq : (fun x ↦ ENat.toENNReal (productStoppingTime T (productTraj hm T x))) =ᵐ[μ_prod]
        fun x ↦ ∑ k : Fin m, ENat.toENNReal (T.stoppingTime (x k)) := by
      filter_upwards [ae_all_not_top_pi T hfin σ] with x hx
      rw [(productStoppingTime_productTraj hm T hx).1]
      exact map_sum ENat.toENNRealRingHom (fun k ↦ T.stoppingTime (x k)) Finset.univ
    have hmeas_k := measurable_enatToENNReal_stoppingTime T.isStoppingTime
    rw [lintegral_congr_ae hae_eq,
      lintegral_finsetSum Finset.univ
        (f := fun k (x : Fin m → T.Ξ × (ℕ → ℝ)) ↦ ENat.toENNReal (T.stoppingTime (x k)))
        (fun k _ ↦ hmeas_k.comp (measurable_pi_apply k))]
    exact Finset.sum_congr rfl fun k _ ↦
      (measurePreserving_eval (fun j : Fin m ↦ T.measure (σ j)) k).lintegral_comp hmeas_k
  rw [MultiCoordSeqProc.symAvgSampleSize_def]; simp_rw [hexp]; rw [Finset.sum_comm]
  have hsum_k : ∀ k : Fin m, ∑ σ : Fin m → Bool, T.expectedSampleSize (σ k) =
      (2 ^ (m - 1) : ℝ≥0∞) * (T.expectedSampleSize true + T.expectedSampleSize false) :=
    fun k ↦ sum_bool_pi_eval hm k T.expectedSampleSize
  simp_rw [hsum_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one, pow_succ, OneCoordSeqTest.symAvgSampleSize_def]
  have hpow_ne_zero : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hpow_ne_top : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hpow_ne_zero) (Or.inl hpow_ne_top)]
  calc
    (2 ^ n)⁻¹ * 2⁻¹ *
        (↑n.succ * (2 ^ n * (T.expectedSampleSize true + T.expectedSampleSize false))) =
      ((2 ^ n)⁻¹ * 2 ^ n) *
        (↑n.succ * (2⁻¹ * (T.expectedSampleSize true + T.expectedSampleSize false))) := by ring
    _ = ↑n.succ * (2⁻¹ * (T.expectedSampleSize true + T.expectedSampleSize false)) := by
      rw [ENNReal.inv_mul_cancel hpow_ne_zero hpow_ne_top, one_mul]

/-- For every `m ≥ 1`, `Δ > 0`, and `α ∈ (0, 1/2)`, there exists a uniformly `α`-correct
`m`-coordinate sequential procedure with finite symmetric average sample size. -/
theorem exists_uniformAlphaCorrect_multiCoordSeqProc_finite {m : ℕ} (hm : 1 ≤ m) {α Δ : ℝ}
    (hΔ : 0 < Δ) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ P : MultiCoordSeqProc.{u} m Δ, P.IsUniformAlphaCorrect α ∧ P.symAvgSampleSize ≠ ⊤ := by
  obtain ⟨T, hT, hfin⟩ := exists_alphaCorrect_oneCoordSeqTest_finite.{u} hΔ hα
  refine ⟨productMultiCoordProc m hm T hfin,
    productMultiCoordProc_isUniformAlphaCorrect hm hT hfin, ?_⟩
  rw [productMultiCoordProc_symAvgSampleSize hm T hfin]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hfin

/-- For every `m ≥ 1`, `Δ > 0`, and `α ∈ (0, 1/2)`, the post-sampling sample complexity
`C_m^{post}(α, Δ)` is finite (`< ⊤`). -/
theorem postSampleComplexity_ne_top {m : ℕ} (hm : 1 ≤ m) {α Δ : ℝ}
    (hΔ : 0 < Δ) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) : postSampleComplexity m α Δ ≠ ⊤ := by
  obtain ⟨P, hP, hfin⟩ := exists_uniformAlphaCorrect_multiCoordSeqProc_finite.{0} hm hΔ hα
  exact ne_top_of_le_ne_top hfin (postSampleComplexity_le hP)

/-- Upper bound for post-sampling target specification: for every `m ≥ 1`,
`C_m^{post}(α, Δ) ≤ m * C_1(α, Δ)`. -/
theorem postSampleComplexity_le_mul {m : ℕ} (hm : 1 ≤ m) (α Δ : ℝ) :
    postSampleComplexity m α Δ ≤ (m : ℝ≥0∞) * oneCoordSampleComplexity α Δ := by
  have hm_ne_zero : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [mul_comm (m : ℝ≥0∞), ← ENNReal.div_le_iff_le_mul (Or.inl hm_ne_zero) (Or.inl hm_ne_top),
    oneCoordSampleComplexity_def]
  refine le_iInf fun T ↦ le_iInf fun hT ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hm_ne_zero) (Or.inl hm_ne_top), mul_comm]
  by_cases hfin : T.symAvgSampleSize = ⊤
  · rw [hfin, ENNReal.mul_top hm_ne_zero]; exact le_top
  · rw [← productMultiCoordProc_symAvgSampleSize hm T hfin]
    exact postSampleComplexity_le (productMultiCoordProc_isUniformAlphaCorrect hm hT hfin)

end Papers.arxiv_2609_05286
