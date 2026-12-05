module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.Sharpness
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Balanced Two-Part Perturbation Kernels and Edge-Count Modification

Balanced two-part perturbation kernels `W_\varepsilon` / `K_j` (`{+1, -1}` and equipartitions) and
prescribed-edge-count simple-graph adjustment lemmas supporting Proposition `prop:fixeddensity` in
Section 6 of Jun Yue's *"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».bipartiteBlockSign`,
  `Papers.«arxiv-2610.39317».bipartiteBlockGraphon`,
  `Papers.«arxiv-2610.39317».cutNorm_bipartiteBlockGraphon_sub_const`,
  `Papers.«arxiv-2610.39317».rectIntegral_univ_bipartiteBlockGraphon`,
  `Papers.«arxiv-2610.39317».hereditaryDefect_bipartiteBlockGraphon_bounds`,
  `Papers.«arxiv-2610.39317».twoAtomGraphon_properties`: Balanced two-part perturbation kernel
  `W_\varepsilon` on `{+1, -1}` and equipartitions.
* `Papers.«arxiv-2610.39317».two_mul_natCard_edgeSet_eq_edgePairCount`,
  `Papers.«arxiv-2610.39317».exists_simpleGraph_card_edgeSet_eq`: Edge-set modification producing a
  simple graph with `E` edges within cut norm `2 |e(G₀) - E| / n^2`.

## Source correspondence

Two-part perturbation kernel estimates and edge-count modification in Section 6
(`prop:fixeddensity`) of `linear_quasirandomness_clean.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

section TwoPartKernel

/-- Sign function `±1` for a balanced two-part partition `σ : V → Bool`. -/
def bipartiteBlockSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem bipartiteBlockSign_true : bipartiteBlockSign true = 1 := rfl

@[simp] theorem bipartiteBlockSign_false : bipartiteBlockSign false = -1 := rfl

/-- Balanced two-part perturbation graphon `p + ε * sign(σ x) * sign(σ y)` with values `p + ε`
within parts and `p - ε` between parts. -/
noncomputable def bipartiteBlockGraphon {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (μ : Measure V) [IsProbabilityMeasure μ]
    (σ : V → Bool) (p ε : ℝ) (hε0 : 0 < ε) (hε : ε < min p (1 - p)) : Graphon V μ where
  toFun x y := p + ε * bipartiteBlockSign (σ x) * bipartiteBlockSign (σ y)
  symm' x y := by ring
  meas' := measurable_of_finite _
  bdd' := ⟨1, fun x y ↦ by
    have h1 : ε < p := lt_of_lt_of_le hε (min_le_left _ _)
    have h2 : ε < 1 - p := lt_of_lt_of_le hε (min_le_right _ _)
    have hmem :
        p + ε * bipartiteBlockSign (σ x) * bipartiteBlockSign (σ y) ∈ Set.Icc (0 : ℝ) 1 := by
      cases σ x <;> cases σ y <;>
        simp only [bipartiteBlockSign, Bool.false_eq_true, ↓reduceIte] <;>
        constructor <;> linarith
    rw [abs_of_nonneg hmem.1]
    exact hmem.2⟩
  mem01' x y := by
    have h1 : ε < p := lt_of_lt_of_le hε (min_le_left _ _)
    have h2 : ε < 1 - p := lt_of_lt_of_le hε (min_le_right _ _)
    cases σ x <;> cases σ y <;>
      simp only [bipartiteBlockSign, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith

@[simp]
theorem bipartiteBlockGraphon_apply {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (μ : Measure V) [IsProbabilityMeasure μ]
    (σ : V → Bool) (p ε : ℝ) (hε0 : 0 < ε) (hε : ε < min p (1 - p)) (x y : V) :
    bipartiteBlockGraphon μ σ p ε hε0 hε x y =
      p + ε * bipartiteBlockSign (σ x) * bipartiteBlockSign (σ y) :=
  rfl

private lemma card_pos_part_eq_half {V : Type*} [Fintype V] (σ : V → Bool)
    (hbal : ∑ x : V, bipartiteBlockSign (σ x) = 0) :
    ((Finset.univ.filter fun x : V ↦ σ x = true).card : ℝ) = (Fintype.card V : ℝ) / 2 ∧
      ((Finset.univ.filter fun x : V ↦ σ x = false).card : ℝ) = (Fintype.card V : ℝ) / 2 := by
  classical
  let Vpos : Finset V := Finset.univ.filter fun x ↦ σ x = true
  let Vneg : Finset V := Finset.univ.filter fun x ↦ σ x = false
  have hdisj : Disjoint Vpos Vneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1] at h2
  have hunion : Vpos ∪ Vneg = Finset.univ := by
    ext x; cases hx : σ x <;> simp [Vpos, Vneg, hx]
  have hpart : (Vpos.card : ℝ) + (Vneg.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ] :
      Vpos.card + Vneg.card = Fintype.card V)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : V ↦ σ x = true)] at hbal
  have h1 : ∑ x ∈ Vpos, bipartiteBlockSign (σ x) = (Vpos.card : ℝ) := by
    have heq : ∑ x ∈ Vpos, bipartiteBlockSign (σ x) = ∑ _x ∈ Vpos, (1 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2, bipartiteBlockSign]
    simp [heq]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : V ↦ ¬ (σ x = true)),
      bipartiteBlockSign (σ x) = -(Vneg.card : ℝ) := by
    have hf : Finset.univ.filter (fun x : V ↦ ¬ (σ x = true)) = Vneg := by
      ext x; cases hx : σ x <;> simp [Vneg, hx]
    rw [hf]
    have heq : ∑ x ∈ Vneg, bipartiteBlockSign (σ x) = ∑ _x ∈ Vneg, (-1 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2, bipartiteBlockSign]
    simp [heq]
  have h1' : ∑ x ∈ Finset.univ.filter (fun x : V ↦ σ x = true),
      bipartiteBlockSign (σ x) = (Vpos.card : ℝ) := h1
  exact ⟨by linarith, by linarith⟩

/-- On any finite vertex set with a balanced partition `σ : V → Bool`, the cut-norm distance from
`bipartiteBlockGraphon` to the constant graphon `p` equals `ε / 4`. -/
theorem cutNorm_bipartiteBlockGraphon_sub_const {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Nonempty V] (σ : V → Bool)
    (hbal : ∑ x : V, bipartiteBlockSign (σ x) = 0)
    (p ε : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε0 : 0 < ε) (hε : ε < min p (1 - p)) :
    let μ : Measure V := uniformOn Set.univ
    let _prob : IsProbabilityMeasure μ :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    cutNorm μ ((bipartiteBlockGraphon μ σ p ε hε0 hε).toSymmKernel -
        (Graphon.const μ ⟨p, hp.1.le, hp.2.le⟩).toSymmKernel) = ε / 4 := by
  classical
  let μ : Measure V := uniformOn Set.univ
  let _prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hVpos_card, hVneg_card⟩ := card_pos_part_eq_half σ hbal
  let Vpos : Finset V := Finset.univ.filter fun x ↦ σ x = true
  have hrect_eq : ∀ A B : Finset V,
      ((bipartiteBlockGraphon μ σ p ε hε0 hε).toSymmKernel -
          (Graphon.const μ ⟨p, hp.1.le, hp.2.le⟩).toSymmKernel).rectIntegral μ
        (A : Set V) (B : Set V) =
        ε * ((∑ x ∈ A, bipartiteBlockSign (σ x)) / (n : ℝ)) *
          ((∑ y ∈ B, bipartiteBlockSign (σ y)) / (n : ℝ)) := by
    intro A B
    have hrect_u := SymmKernel.rectIntegral_uniformOn_univ (α := V)
      ((bipartiteBlockGraphon μ σ p ε hε0 hε).toSymmKernel -
        (Graphon.const μ ⟨p, hp.1.le, hp.2.le⟩).toSymmKernel) A B
    change ((bipartiteBlockGraphon μ σ p ε hε0 hε).toSymmKernel -
        (Graphon.const μ ⟨p, hp.1.le, hp.2.le⟩).toSymmKernel).rectIntegral μ
      (A : Set V) (B : Set V) = _ at hrect_u
    rw [hrect_u]
    have hsum :
        ∑ x ∈ A, ∑ y ∈ B,
          ((bipartiteBlockGraphon μ σ p ε hε0 hε).toSymmKernel -
            (Graphon.const μ ⟨p, hp.1.le, hp.2.le⟩).toSymmKernel) x y =
          ε * (∑ x ∈ A, bipartiteBlockSign (σ x)) * ∑ y ∈ B, bipartiteBlockSign (σ y) := by
      simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
        bipartiteBlockGraphon_apply, Graphon.const_apply, add_sub_cancel_left]
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hsum]
    change (ε * (∑ x ∈ A, bipartiteBlockSign (σ x)) * ∑ y ∈ B, bipartiteBlockSign (σ y)) /
        (n : ℝ) ^ 2 =
      ε * ((∑ x ∈ A, bipartiteBlockSign (σ x)) / (n : ℝ)) *
        ((∑ y ∈ B, bipartiteBlockSign (σ y)) / (n : ℝ))
    field_simp [hn_pos.ne']
  have hsum_le : ∀ A : Finset V, |∑ x ∈ A, bipartiteBlockSign (σ x)| ≤ (n : ℝ) / 2 := by
    intro A
    rw [← Finset.sum_filter_add_sum_filter_not A (fun x ↦ σ x = true)]
    have h1 : ∑ x ∈ A.filter (fun x ↦ σ x = true), bipartiteBlockSign (σ x) =
        ((A.filter (fun x ↦ σ x = true)).card : ℝ) := by
      have heq : ∑ x ∈ A.filter (fun x ↦ σ x = true), bipartiteBlockSign (σ x) =
          ∑ _x ∈ A.filter (fun x ↦ σ x = true), (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [(Finset.mem_filter.mp hx).2, bipartiteBlockSign]
      simp [heq]
    have h2 : ∑ x ∈ A.filter (fun x ↦ ¬ (σ x = true)), bipartiteBlockSign (σ x) =
        -((A.filter (fun x ↦ σ x = false)).card : ℝ) := by
      have hf : A.filter (fun x ↦ ¬ (σ x = true)) = A.filter (fun x ↦ σ x = false) := by
        ext x; cases σ x <;> simp
      rw [hf]
      have heq : ∑ x ∈ A.filter (fun x ↦ σ x = false), bipartiteBlockSign (σ x) =
          ∑ _x ∈ A.filter (fun x ↦ σ x = false), (-1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [(Finset.mem_filter.mp hx).2, bipartiteBlockSign]
      simp [heq]
    have hle1 : ((A.filter (fun x ↦ σ x = true)).card : ℝ) ≤ (n : ℝ) / 2 := by
      change _ ≤ (Fintype.card V : ℝ) / 2
      rw [← hVpos_card]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))
    have hle2 : ((A.filter (fun x ↦ σ x = false)).card : ℝ) ≤ (n : ℝ) / 2 := by
      change _ ≤ (Fintype.card V : ℝ) / 2
      rw [← hVneg_card]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))
    rw [h1, h2, abs_le]
    constructor <;> linarith
  refine le_antisymm (cutNorm_le _ fun A_set _ B_set _ ↦ ?_) ?_
  · let A : Finset V := A_set.toFinite.toFinset
    let B : Finset V := B_set.toFinite.toFinset
    rw [← A_set.toFinite.coe_toFinset, ← B_set.toFinite.coe_toFinset, hrect_eq A B]
    have hA : |(∑ x ∈ A, bipartiteBlockSign (σ x)) / (n : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hn_pos, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hsum_le A]
    have hB : |(∑ y ∈ B, bipartiteBlockSign (σ y)) / (n : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hn_pos, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hsum_le B]
    rw [abs_mul, abs_mul, abs_of_pos hε0]
    calc ε * |(∑ x ∈ A, bipartiteBlockSign (σ x)) / (n : ℝ)| *
            |(∑ y ∈ B, bipartiteBlockSign (σ y)) / (n : ℝ)|
        ≤ ε * (1 / 2) * (1 / 2) := by gcongr
      _ = ε / 4 := by ring
  · have hpos := abs_rectIntegral_le_cutNorm μ
      ((bipartiteBlockGraphon μ σ p ε hε0 hε).toSymmKernel -
        (Graphon.const μ ⟨p, hp.1.le, hp.2.le⟩).toSymmKernel) (Vpos : Set V) (Vpos : Set V)
    rw [hrect_eq Vpos Vpos] at hpos
    have hsum_Vpos : ∑ x ∈ Vpos, bipartiteBlockSign (σ x) = (n : ℝ) / 2 := by
      have heq : ∑ x ∈ Vpos, bipartiteBlockSign (σ x) = ∑ _x ∈ Vpos, (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [(Finset.mem_filter.mp hx).2, bipartiteBlockSign]
      simp [heq, Vpos, hVpos_card, n]
    rw [hsum_Vpos, show (n : ℝ) / 2 / (n : ℝ) = 1 / 2 by field_simp [hn_pos.ne']] at hpos
    have heq : |ε * (1 / 2) * (1 / 2)| = ε / 4 := by
      rw [abs_of_pos (by positivity)]
      ring
    rwa [heq] at hpos

/-- The overall average of `bipartiteBlockGraphon` over any balanced partition `σ : V → Bool`
equals `p`. -/
theorem rectIntegral_univ_bipartiteBlockGraphon {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Nonempty V] (σ : V → Bool)
    (hbal : ∑ x : V, bipartiteBlockSign (σ x) = 0)
    (p ε : ℝ) (hε0 : 0 < ε) (hε : ε < min p (1 - p)) :
    let μ : Measure V := uniformOn Set.univ
    let _prob : IsProbabilityMeasure μ :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    (bipartiteBlockGraphon μ σ p ε hε0 hε).toSymmKernel.rectIntegral μ Set.univ Set.univ =
      p := by
  let μ : Measure V := uniformOn Set.univ
  let _prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  change (bipartiteBlockGraphon μ σ p ε hε0 hε).toSymmKernel.rectIntegral μ Set.univ Set.univ = p
  have hrect := SymmKernel.rectIntegral_uniformOn_univ (α := V)
    (bipartiteBlockGraphon μ σ p ε hε0 hε).toSymmKernel Finset.univ Finset.univ
  simp only [Finset.coe_univ] at hrect
  change (bipartiteBlockGraphon μ σ p ε hε0 hε).toSymmKernel.rectIntegral μ Set.univ Set.univ = _
    at hrect
  rw [hrect]
  have hsum :
      ∑ x : V, ∑ y : V, (bipartiteBlockGraphon μ σ p ε hε0 hε).toSymmKernel x y =
        (Fintype.card V : ℝ) ^ 2 * p := by
    simp only [Graphon.coe_toSymmKernel, bipartiteBlockGraphon_apply, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hzero : ∑ x : V, ∑ y : V, ε * bipartiteBlockSign (σ x) * bipartiteBlockSign (σ y) = 0 := by
      have hrow : ∀ x : V,
          ∑ y : V, ε * bipartiteBlockSign (σ x) * bipartiteBlockSign (σ y) = 0 := fun x ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum, hbal, mul_zero]
      simp [hrow]
    rw [hzero, add_zero]
    ring
  rw [hsum]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  field_simp [hn_ne]

/-- Hereditary defect bounds for the balanced two-part kernel `bipartiteBlockGraphon`:
`2⁻ʳ m p^(m-1) ε ≤ 2⁻ʳ ((p + ε)^m - p^m) ≤ def_{H,p}(K) ≤ m ε`. -/
theorem hereditaryDefect_bipartiteBlockGraphon_bounds {U V : Type*} [Fintype U] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty V]
    (H : SimpleGraph U) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (σ : V → Bool) (hbal : ∑ x : V, bipartiteBlockSign (σ x) = 0)
    (p ε : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε0 : 0 < ε) (hε : ε < min p (1 - p)) :
    let μ : Measure V := uniformOn Set.univ
    let _prob : IsProbabilityMeasure μ :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let K := bipartiteBlockGraphon μ σ p ε hε0 hε
    (2 : ℝ) ^ (-(Fintype.card U : ℤ)) * (H.edgeFinset.card : ℝ) *
          p ^ (H.edgeFinset.card - 1) * ε ≤
        (2 : ℝ) ^ (-(Fintype.card U : ℤ)) *
          ((p + ε) ^ H.edgeFinset.card - p ^ H.edgeFinset.card) ∧
      (2 : ℝ) ^ (-(Fintype.card U : ℤ)) *
          ((p + ε) ^ H.edgeFinset.card - p ^ H.edgeFinset.card) ≤
        hereditaryDefect μ H K p ∧
      hereditaryDefect μ H K p ≤ (H.edgeFinset.card : ℝ) * ε := by
  classical
  let μ : Measure V := uniformOn Set.univ
  let _prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let K := bipartiteBlockGraphon μ σ p ε hε0 hε
  let Kp := Graphon.const μ ⟨p, hp.1.le, hp.2.le⟩
  let m : ℕ := H.edgeFinset.card
  let r : ℕ := Fintype.card U
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr hH
  have hpow := pow_sub_pow_bounds hp.1.le (by linarith : p ≤ p + ε) hm_pos
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (-(r : ℤ)) := by positivity
  have hlb1 : (2 : ℝ) ^ (-(r : ℤ)) * (m : ℝ) * p ^ (m - 1) * ε ≤
      (2 : ℝ) ^ (-(r : ℤ)) * ((p + ε) ^ m - p ^ m) := by
    have hmul : (m : ℝ) * p ^ (m - 1) * ε ≤ (p + ε) ^ m - p ^ m := by
      simpa [add_sub_cancel_left] using hpow.1
    nlinarith [mul_le_mul_of_nonneg_left hmul h2r_pos.le]
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hVpos_card, _⟩ := card_pos_part_eq_half σ hbal
  let Vpos : Finset V := Finset.univ.filter fun x ↦ σ x = true
  have hind_int : ∫ x, (Vpos : Set V).indicator (1 : V → ℝ) x ∂μ = 1 / 2 := by
    rw [integral_fintype Integrable.of_finite]
    have hsing : ∀ x : V, μ.real {x} = (n : ℝ)⁻¹ := fun x ↦ by
      simp [μ, Measure.real, uniformOn_univ, n]
    simp_rw [smul_eq_mul, hsing, ← Finset.mul_sum]
    have hsum : ∑ x : V, (Vpos : Set V).indicator (1 : V → ℝ) x = (Vpos.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : V ↦ x ∈ Vpos)]
      have ha : ∑ x ∈ Finset.univ.filter (fun x : V ↦ x ∈ Vpos),
          (Vpos : Set V).indicator (1 : V → ℝ) x = (Vpos.card : ℝ) := by
        have hV : Finset.univ.filter (fun x : V ↦ x ∈ Vpos) = Vpos := by ext; simp
        rw [hV]
        have hV1 : ∑ x ∈ Vpos, (Vpos : Set V).indicator (1 : V → ℝ) x = ∑ _x ∈ Vpos, (1 : ℝ) :=
          Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hx) _
        simp [hV1]
      have hb : ∑ x ∈ Finset.univ.filter (fun x : V ↦ x ∉ Vpos),
          (Vpos : Set V).indicator (1 : V → ℝ) x = 0 :=
        Finset.sum_eq_zero fun x hx ↦
          Set.indicator_of_notMem (Finset.mem_coe.not.mpr (Finset.mem_filter.mp hx).2) _
      rw [ha, hb, add_zero]
    rw [hsum]
    change (n : ℝ)⁻¹ * (Vpos.card : ℝ) = 1 / 2
    have hVc : (Vpos.card : ℝ) = (n : ℝ) / 2 := hVpos_card
    rw [hVc]
    field_simp [hn_pos.ne']
  have htest_K : weightedHomDensityConst μ H K ((Vpos : Set V).indicator 1) =
      (p + ε) ^ m * (1 / 2 : ℝ) ^ r := by
    rw [weightedHomDensityConst_def, weightedHomDensity_def]
    have hintegrand : ∀ x : U → V,
        (∏ e ∈ H.edgeFinset, kernelEdgeFactor ⇑K x e) *
            (∏ u : U, (Vpos : Set V).indicator (1 : V → ℝ) (x u)) =
          (p + ε) ^ m * (∏ u : U, (Vpos : Set V).indicator (1 : V → ℝ) (x u)) := by
      intro x
      by_cases hall : ∀ u, x u ∈ Vpos
      · have hKprod : (∏ e ∈ H.edgeFinset, kernelEdgeFactor ⇑K x e) = (p + ε) ^ m := by
          have hfac : ∀ e ∈ H.edgeFinset, kernelEdgeFactor ⇑K x e = p + ε := fun e _ ↦ by
            rcases e with ⟨a, b⟩
            rw [kernelEdgeFactor_mk_of_symm (fun u v ↦ K.symm u v)]
            have ha := (Finset.mem_filter.mp (hall a)).2
            have hb := (Finset.mem_filter.mp (hall b)).2
            simp [K, bipartiteBlockGraphon_apply, ha, hb, bipartiteBlockSign]
          rw [Finset.prod_congr rfl hfac, Finset.prod_const]
        rw [hKprod]
      · push Not at hall
        rcases hall with ⟨u, hu⟩
        have hzero : ∏ w : U, (Vpos : Set V).indicator (1 : V → ℝ) (x w) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ u)
            (Set.indicator_of_notMem (Finset.mem_coe.not.mpr hu) _)
        rw [hzero, mul_zero, mul_zero]
    rw [integral_fintype Integrable.of_finite]
    have hsum_eq :
        ∑ x : U → V, (Measure.pi fun _ : U ↦ μ).real {x} •
            ((∏ e ∈ H.edgeFinset, kernelEdgeFactor ⇑K x e) *
              ∏ u : U, (Vpos : Set V).indicator (1 : V → ℝ) (x u)) =
          (p + ε) ^ m * ∑ x : U → V, (Measure.pi fun _ : U ↦ μ).real {x} •
            ∏ u : U, (Vpos : Set V).indicator (1 : V → ℝ) (x u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hintegrand x, smul_eq_mul, smul_eq_mul]
      ring
    rw [hsum_eq, ← integral_fintype Integrable.of_finite]
    have hpi_ind : (∫ x : U → V, ∏ u : U, (Vpos : Set V).indicator (1 : V → ℝ) (x u)
        ∂(Measure.pi fun _ : U ↦ μ)) = (1 / 2 : ℝ) ^ r := by
      have hconst := weightedHomDensityConst_const_indicator H ⟨1, zero_le_one, le_rfl⟩ Vpos
      rw [weightedHomDensityConst_def, weightedHomDensity_def] at hconst
      have hc1 : (fun x : U → V ↦
          (∏ e ∈ H.edgeFinset, kernelEdgeFactor ⇑(Graphon.const μ ⟨1, zero_le_one, le_rfl⟩) x e) *
            ∏ u : U, (Vpos : Set V).indicator (1 : V → ℝ) (x u)) =
          fun x : U → V ↦ ∏ u : U, (Vpos : Set V).indicator (1 : V → ℝ) (x u) := by
        ext x
        have hfac : ∀ e ∈ H.edgeFinset,
            kernelEdgeFactor ⇑(Graphon.const μ ⟨1, zero_le_one, le_rfl⟩) x e = 1 := fun e _ ↦ by
          rcases e with ⟨a, b⟩
          rw [kernelEdgeFactor_mk_of_symm (fun u v ↦ (Graphon.const μ _).symm u v),
            Graphon.const_apply]
        rw [Finset.prod_congr rfl hfac, Finset.prod_const, one_pow, one_mul]
      change (∫ x : U → V,
          (∏ e ∈ H.edgeFinset, kernelEdgeFactor ⇑(Graphon.const μ ⟨1, zero_le_one, le_rfl⟩) x e) *
            ∏ u : U, (Vpos : Set V).indicator (1 : V → ℝ) (x u)
          ∂(Measure.pi fun _ : U ↦ μ)) =
        (1 : ℝ) ^ m * ((Vpos.card : ℝ) / (n : ℝ)) ^ r at hconst
      rw [hc1, one_pow, one_mul] at hconst
      rw [hconst]
      have hVc : (Vpos.card : ℝ) = (n : ℝ) / 2 := hVpos_card
      rw [hVc, show (n : ℝ) / 2 / (n : ℝ) = 1 / 2 by field_simp [hn_pos.ne']]
    rw [hpi_ind]
  have h2r_eq : (1 / 2 : ℝ) ^ r = (2 : ℝ) ^ (-(r : ℤ)) := by
    rw [one_div, zpow_neg, zpow_natCast, inv_pow]
  have hbdd : ∀ f : V → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      |weightedHomDensityConst μ H K f - p ^ m * (∫ x, f x ∂μ) ^ r| ≤ (m : ℝ) * ε := by
    intro f hf
    have hf_meas : ∀ _u : U, Measurable f := fun _ ↦ measurable_of_finite _
    have hf_abs : ∀ (_u : U) x, |f x| ≤ 1 := fun _ x ↦ by
      rw [abs_of_nonneg (hf x).1]
      exact (hf x).2
    have hcount := lemma_counting H K Kp (fun _ ↦ f) hf_meas hf_abs
    have hcn := cutNorm_bipartiteBlockGraphon_sub_const σ hbal p ε hp hε0 hε
    change cutNorm μ (K.toSymmKernel - Kp.toSymmKernel) = ε / 4 at hcn
    rw [hcn] at hcount
    have hKp_eq : weightedHomDensityConst μ H Kp f = p ^ m * (∫ x, f x ∂μ) ^ r := by
      rw [weightedHomDensityConst_def, weightedHomDensity_def]
      have hfac : ∀ x : U → V,
          (∏ e ∈ H.edgeFinset, kernelEdgeFactor ⇑Kp x e) = p ^ m := fun x ↦ by
        have hf1 : ∀ e ∈ H.edgeFinset, kernelEdgeFactor ⇑Kp x e = p := fun e _ ↦ by
          rcases e with ⟨a, b⟩
          rw [kernelEdgeFactor_mk_of_symm (fun u v ↦ Kp.symm u v), Graphon.const_apply]
        rw [Finset.prod_congr rfl hf1, Finset.prod_const]
      change (∫ x : U → V, (∏ e ∈ H.edgeFinset, kernelEdgeFactor ⇑Kp x e) *
          (∏ u : U, f (x u)) ∂(Measure.pi fun _ : U ↦ μ)) = p ^ m * (∫ x, f x ∂μ) ^ r
      simp_rw [hfac, integral_const_mul]
      congr 1
      rw [integral_fintype Integrable.of_finite]
      have hpi_sing : ∀ x : U → V, (Measure.pi fun _ : U ↦ μ).real {x} =
          ∏ u : U, μ.real {x u} := fun x ↦ by
        rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
        rfl
      simp_rw [smul_eq_mul, hpi_sing, ← Finset.prod_mul_distrib]
      have hprod := Finset.prod_univ_sum (fun _ : U ↦ (Finset.univ : Finset V))
        (fun (_u : U) (v : V) ↦ μ.real {v} * f v)
      change (∏ _u : U, ∑ v : V, μ.real {v} * f v) =
        ∑ x ∈ Fintype.piFinset (fun _ : U ↦ (Finset.univ : Finset V)),
          ∏ u : U, μ.real {x u} * f (x u) at hprod
      rw [Fintype.piFinset_univ] at hprod
      rw [← hprod, Finset.prod_const, Finset.card_univ]
      have hint_f : ∫ x, f x ∂μ = ∑ v : V, μ.real {v} * f v := by
        rw [integral_fintype Integrable.of_finite]
        simp [smul_eq_mul]
      rw [hint_f]
    rw [← hKp_eq]
    rw [weightedHomDensityConst_def, weightedHomDensityConst_def]
    calc |weightedHomDensity μ H K (fun _ ↦ f) - weightedHomDensity μ H Kp (fun _ ↦ f)|
        ≤ 4 * (H.edgeFinset.card : ℝ) * (ε / 4) := hcount
      _ = (m : ℝ) * ε := by dsimp only [m]; ring
  have hdef_bdd : BddAbove {d : ℝ | ∃ (f : V → ℝ) (_ : Measurable f)
      (_ : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1),
      d = |weightedHomDensityConst μ H K f - p ^ m * (∫ x, f x ∂μ) ^ r|} :=
    ⟨(m : ℝ) * ε, by rintro d ⟨f, _, hf, rfl⟩; exact hbdd f hf⟩
  have hlb2 : (2 : ℝ) ^ (-(r : ℤ)) * ((p + ε) ^ m - p ^ m) ≤ hereditaryDefect μ H K p := by
    rw [hereditaryDefect_def]
    refine le_trans ?_ (le_csSup hdef_bdd ⟨(Vpos : Set V).indicator 1, measurable_of_finite _,
      fun x ↦ by by_cases hx : x ∈ Vpos <;> simp [hx], rfl⟩)
    rw [htest_K, hind_int, h2r_eq, ← sub_mul, abs_mul, abs_of_pos h2r_pos]
    have hdiff_nn : 0 ≤ (p + ε) ^ m - p ^ m :=
      sub_nonneg.mpr (pow_le_pow_left₀ hp.1.le (by linarith) m)
    rw [abs_of_nonneg hdiff_nn, mul_comm]
  have hub : hereditaryDefect μ H K p ≤ (m : ℝ) * ε := by
    rw [hereditaryDefect_def]
    refine csSup_le ⟨_, 0, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro d ⟨f, _, hf, rfl⟩
    exact hbdd f hf
  exact ⟨hlb1, hlb2, hub⟩

/-- Two-atom perturbation kernel `W_ε` on `{+1, -1}` (`Bool`):
`cutNorm(W_ε - p) = ε / 4`, average `p`, and
`2⁻ʳ m p^(m-1) ε ≤ 2⁻ʳ ((p + ε)^m - p^m) ≤ def_{H,p}(W_ε) ≤ m ε`. -/
theorem twoAtomGraphon_properties {U : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    {p ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε0 : 0 < ε) (hε : ε < min p (1 - p)) :
    let μ : Measure Bool := uniformOn Set.univ
    let _prob : IsProbabilityMeasure μ :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let W := bipartiteBlockGraphon μ id p ε hε0 hε
    cutNorm μ (W.toSymmKernel - (Graphon.const μ ⟨p, hp.1.le, hp.2.le⟩).toSymmKernel) = ε / 4 ∧
      W.toSymmKernel.rectIntegral μ Set.univ Set.univ = p ∧
      (2 : ℝ) ^ (-(Fintype.card U : ℤ)) * (H.edgeFinset.card : ℝ) *
          p ^ (H.edgeFinset.card - 1) * ε ≤
        (2 : ℝ) ^ (-(Fintype.card U : ℤ)) *
          ((p + ε) ^ H.edgeFinset.card - p ^ H.edgeFinset.card) ∧
      (2 : ℝ) ^ (-(Fintype.card U : ℤ)) *
          ((p + ε) ^ H.edgeFinset.card - p ^ H.edgeFinset.card) ≤
        hereditaryDefect μ H W p ∧
      hereditaryDefect μ H W p ≤ (H.edgeFinset.card : ℝ) * ε := by
  have hbal : ∑ b : Bool, bipartiteBlockSign (id b) = 0 := by simp [bipartiteBlockSign]
  have h1 := cutNorm_bipartiteBlockGraphon_sub_const id hbal p ε hp hε0 hε
  have h2 := rectIntegral_univ_bipartiteBlockGraphon id hbal p ε hε0 hε
  have h3 := hereditaryDefect_bipartiteBlockGraphon_bounds H hH id hbal p ε hp hε0 hε
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2⟩

end TwoPartKernel

section EdgeCountAdjustment

/-- Twice the number of edges `Nat.card G.edgeSet` equals the total ordered adjacent pair count
`edgePairCount G Finset.univ Finset.univ`. -/
theorem two_mul_natCard_edgeSet_eq_edgePairCount {V : Type*} [Fintype V] (G : SimpleGraph V) :
    2 * Nat.card G.edgeSet = edgePairCount G Finset.univ Finset.univ := by
  classical
  let _decG : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, edgePairCount_def]
  have hcard : Nat.card {p : V × V // p.1 ∈ (Finset.univ : Finset V) ∧
      p.2 ∈ (Finset.univ : Finset V) ∧ G.Adj p.1 p.2} =
      ((Finset.univ : Finset (V × V)).filter fun p : V × V ↦ G.Adj p.1 p.2).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2.2⟩⟩
        invFun := fun p ↦ ⟨p.1, Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp p.2).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard]
  have hsum := sum_offDiag_pair_eq (V := V) Finset.univ Finset.univ
    (fun e ↦ if e ∈ G.edgeFinset then (1 : ℝ) else 0)
  have hL : (∑ x : V, ∑ y : V,
        if x = y then (0 : ℝ) else if s(x, y) ∈ G.edgeFinset then 1 else 0) =
      (((Finset.univ : Finset (V × V)).filter fun p : V × V ↦ G.Adj p.1 p.2).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy, SimpleGraph.mem_edgeFinset]
  have hR : (∑ e : {e : Sym2 V // ¬ e.IsDiag},
        pairCoeff (Finset.univ : Finset V) Finset.univ e.1 *
          (if e.1 ∈ G.edgeFinset then (1 : ℝ) else 0)) =
      2 * (G.edgeFinset.card : ℝ) := by
    have hcoeff : ∀ e : Sym2 V,
        pairCoeff (Finset.univ : Finset V) Finset.univ e = 2 := fun e ↦ by
      induction e using Sym2.ind with
      | _ a b => simp [pairCoeff_mk]; norm_num
    simp_rw [hcoeff, ← Finset.mul_sum]
    congr 1
    let T : Finset (Sym2 V) := Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag
    have hsub : G.edgeFinset ⊆ T := fun e he ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.not_isDiag_of_mem_edgeFinset he⟩
    have hT : (∑ e : {e : Sym2 V // ¬ e.IsDiag}, if e.1 ∈ G.edgeFinset then (1 : ℝ) else 0) =
        ∑ e ∈ T, if e ∈ G.edgeFinset then (1 : ℝ) else 0 := by
      rw [← Finset.sum_coe_sort T]
      refine Fintype.sum_equiv
        { toFun := fun e ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
          invFun := fun e ↦ ⟨e.1, (Finset.mem_filter.mp e.2).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
        _ _ fun _ ↦ rfl
    rw [hT, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    simp
  have hreal : 2 * (G.edgeFinset.card : ℝ) =
      (((Finset.univ : Finset (V × V)).filter fun p : V × V ↦ G.Adj p.1 p.2).card : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- Edge-set modification lemma: for any finite simple graph `G₀` on `V` and any target edge count
`E ≤ (Fintype.card V).choose 2`, there exists a simple graph `G` with `Nat.card G.edgeSet = E`
such that `cutNorm(W_G - W_{G₀}) ≤ 2 |e(G₀) - E| / n^2`. -/
theorem exists_simpleGraph_card_edgeSet_eq {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (G₀ : SimpleGraph V) [DecidableRel G₀.Adj]
    {E : ℕ} (hE : E ≤ (Fintype.card V).choose 2) :
    ∃ (G : SimpleGraph V) (dec : DecidableRel G.Adj),
      let _inst : DecidableRel G.Adj := dec
      let μ : Measure V := uniformOn Set.univ
      let _prob : IsProbabilityMeasure μ :=
        isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
      Nat.card G.edgeSet = E ∧
        cutNorm μ ((adjGraphon G).toSymmKernel - (adjGraphon G₀).toSymmKernel) ≤
          2 * |(Nat.card G₀.edgeSet : ℝ) - (E : ℝ)| / (Fintype.card V : ℝ) ^ 2 := by
  classical
  let μ : Measure V := uniformOn Set.univ
  let _prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let U : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset
  have hU_card : U.card = (Fintype.card V).choose 2 :=
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two
  let S₀ : Finset (Sym2 V) := G₀.edgeFinset
  have hS₀_sub : S₀ ⊆ U := SimpleGraph.edgeFinset_mono le_top
  have hS₀_card : Nat.card G₀.edgeSet = S₀.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  have hex_S : ∃ S : Finset (Sym2 V), S ⊆ U ∧ S.card = E ∧
      ((symmDiff S S₀).card : ℝ) = |(S₀.card : ℝ) - (E : ℝ)| := by
    rcases le_or_gt E S₀.card with hle | hgt
    · obtain ⟨S, hSS₀, hScard⟩ := Finset.exists_subset_card_eq hle
      refine ⟨S, hSS₀.trans hS₀_sub, hScard, ?_⟩
      have hsd : symmDiff S S₀ = S₀ \ S := by
        ext e
        simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd (hSS₀ h1.1) h1.2) id, Or.inr⟩
      have hadd := Finset.card_sdiff_add_card_eq_card hSS₀
      rw [hScard] at hadd
      rw [hsd, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
      have hsub_eq : (S₀ \ S).card = S₀.card - E := by omega
      rw [hsub_eq, Nat.cast_sub hle]
    · have hdiff_le : E - S₀.card ≤ (U \ S₀).card := by
        have hu := Finset.card_sdiff_add_card_eq_card hS₀_sub
        omega
      obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hdiff_le
      have hdisj : Disjoint S₀ T :=
        Finset.disjoint_left.mpr fun e he₀ heT ↦ (Finset.mem_sdiff.mp (hTU heT)).2 he₀
      refine ⟨S₀ ∪ T, Finset.union_subset hS₀_sub (hTU.trans (Finset.sdiff_subset)), ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hTcard]
        omega
      · have hsd : symmDiff (S₀ ∪ T) S₀ = T := by
          ext e
          simp only [Finset.mem_symmDiff, Finset.mem_union]
          constructor
          · rintro (⟨he1 | heT, hn0⟩ | ⟨he0, hn⟩)
            · exact absurd he1 hn0
            · exact heT
            · exact absurd he0 (not_or.mp hn).1
          · intro heT
            exact Or.inl ⟨Or.inr heT, (Finset.disjoint_right.mp hdisj heT)⟩
        rw [hsd, hTcard, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le)),
          Nat.cast_sub hgt.le]
  obtain ⟨S, hSU, hScard, hsd_card⟩ := hex_S
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  let decG : DecidableRel G.Adj := inferInstance
  have hdisj_diag : Disjoint (S : Set (Sym2 V)) Sym2.diagSet := by
    rw [Set.disjoint_left]
    intro e he hd
    have he_top : e ∈ (⊤ : SimpleGraph V).edgeFinset := hSU (Finset.mem_coe.mp he)
    exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeFinset he_top (Sym2.mem_diagSet.mp hd)
  have hedge_G : G.edgeSet = (S : Set (Sym2 V)) := by
    simp [G, hdisj_diag]
  have hG_card : Nat.card G.edgeSet = E := by
    rw [hedge_G, Nat.card_coe_set_eq, Set.ncard_coe_finset, hScard]
  refine ⟨G, decG, hG_card, ?_⟩
  let _inst : DecidableRel G.Adj := decG
  refine (cutNorm_le_integral_abs μ _).trans ?_
  rw [integral_fintype Integrable.of_finite]
  have hprod_sing : ∀ p : V × V, (μ.prod μ).real {p} = ((Fintype.card V : ℝ) ^ 2)⁻¹ := fun p ↦ by
    have hsing : ∀ x : V, μ.real {x} = (Fintype.card V : ℝ)⁻¹ := fun x ↦ by
      simp [μ, Measure.real, uniformOn_univ]
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, hsing, hsing, sq, mul_inv]
  simp_rw [smul_eq_mul, hprod_sing, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x y : V,
      |((adjGraphon G).toSymmKernel - (adjGraphon G₀).toSymmKernel) x y| =
        if x = y then 0 else if s(x, y) ∈ symmDiff S S₀ then (1 : ℝ) else 0 := by
    intro x y
    simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel, adjGraphon_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [hxy, ↓reduceIte]
      have hG_mem : G.Adj x y ↔ s(x, y) ∈ S := by
        rw [← SimpleGraph.mem_edgeSet, hedge_G, Finset.mem_coe]
      have hG0_mem : G₀.Adj x y ↔ s(x, y) ∈ S₀ := by
        dsimp only [S₀]
        exact (SimpleGraph.mem_edgeFinset (G := G₀) (e := s(x, y))).symm
      by_cases h1 : s(x, y) ∈ S <;> by_cases h2 : s(x, y) ∈ S₀ <;>
        simp [h1, h2, show G.Adj x y ↔ _ from hG_mem, show G₀.Adj x y ↔ _ from hG0_mem,
          Finset.mem_symmDiff]
  simp_rw [hterm]
  have hpair := sum_offDiag_pair_eq (V := V) Finset.univ Finset.univ
    (fun e ↦ if e ∈ symmDiff S S₀ then (1 : ℝ) else 0)
  have hpair_R : (∑ e : {e : Sym2 V // ¬ e.IsDiag},
        pairCoeff (Finset.univ : Finset V) Finset.univ e.1 *
          (if e.1 ∈ symmDiff S S₀ then (1 : ℝ) else 0)) =
      2 * ((symmDiff S S₀).card : ℝ) := by
    have hcoeff : ∀ e : Sym2 V,
        pairCoeff (Finset.univ : Finset V) Finset.univ e = 2 := fun e ↦ by
      induction e using Sym2.ind with
      | _ a b => simp [pairCoeff_mk]; norm_num
    simp_rw [hcoeff, ← Finset.mul_sum]
    congr 1
    let T : Finset (Sym2 V) := Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag
    have hsd_sub : symmDiff S S₀ ⊆ T := by
      intro e he
      have heU : e ∈ U := by
        rcases Finset.mem_symmDiff.mp he with ⟨h, _⟩ | ⟨h, _⟩
        · exact hSU h
        · exact hS₀_sub h
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeFinset heU⟩
    have hT : (∑ e : {e : Sym2 V // ¬ e.IsDiag},
          if e.1 ∈ symmDiff S S₀ then (1 : ℝ) else 0) =
        ∑ e ∈ T, if e ∈ symmDiff S S₀ then (1 : ℝ) else 0 := by
      rw [← Finset.sum_coe_sort T]
      refine Fintype.sum_equiv
        { toFun := fun e ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
          invFun := fun e ↦ ⟨e.1, (Finset.mem_filter.mp e.2).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
        _ _ fun _ ↦ rfl
    rw [hT, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsd_sub]
    simp
  have hsum_eq : (∑ x : V, ∑ y : V,
        if x = y then (0 : ℝ) else if s(x, y) ∈ symmDiff S S₀ then 1 else 0) =
      2 * |(Nat.card G₀.edgeSet : ℝ) - (E : ℝ)| := by
    rw [hpair, hpair_R, hsd_card, ← hS₀_card]
  rw [hsum_eq, inv_mul_eq_div]

end EdgeCountAdjustment

end Papers.arxiv_2610_39317

end
