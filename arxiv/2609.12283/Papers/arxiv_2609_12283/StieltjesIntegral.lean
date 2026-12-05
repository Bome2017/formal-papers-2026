module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Schachermayer, Josef Teichmann,
   Valentin Tissot-Daguette, "An Elementary Proof of the Hambly-Lyons Uniqueness Theorem",
   arXiv:2609.12283, https://arxiv.org/abs/2609.12283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
public import TauCeti.MeasureTheory.VectorMeasure.RiemannSums
public import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Riemann–Stieltjes Calculus on Continuous Bounded-Variation Paths

This module formalizes continuous paths of bounded variation on closed intervals and on the unit
interval (`IsContBVOn` and `IsContBV`) together with the Riemann–Stieltjes integral
`stieltjesIntegral` built on finite-horizon vector measures (`BoundedVariationOn.vectorMeasureIcc`)
and tagged Riemann–Stieltjes sum convergence (`MeasureTheory.VectorMeasure.tendsto_sum_tagged_Ioc`),
working under standard Lean axioms.

## Main declarations

- `IsContBVOn`, `IsContBV`: predicates for continuous bounded-variation paths on `[a, b]` and
  `[0, 1]`, closed under subintervals, monotone reparametrizations, Lipschitz bounds, real-valued
  algebra, and Euclidean coordinate projections.
- `stieltjesIntegral`: the Riemann–Stieltjes integral `∫_a^b f d g` for continuous `f` and
  continuous bounded-variation `g`.
- `tendsto_stieltjesSum_uniform`, `abs_stieltjesIntegral_le`,
  `tendsto_stieltjesIntegral_of_tendstoUniformlyOn`: uniform partition convergence, total-variation
  upper bound, and convergence under uniform limits of integrands.
- `stieltjesIntegral_add_adjacent`, `continuousOn_stieltjesIntegral`,
  `isContBVOn_stieltjesIntegral`: interval additivity and indefinite-integral regularity.
- `stieltjesIntegral_add_symm`, `stieltjesIntegral_stieltjesIntegral`,
  `stieltjesIntegral_comp_monotoneOn`: integration by parts, associativity of Stieltjes
  differentials, and invariance under monotone reparametrization.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_12283

/-! ### Continuous bounded-variation paths on closed intervals -/

/-- A path `γ : ℝ → E` is continuous of bounded variation on `[a, b]` if it is continuous on
`Set.Icc a b` and has finite total variation on `Set.Icc a b`. -/
def IsContBVOn {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E] (γ : ℝ → E) (a b : ℝ) :
    Prop :=
  ContinuousOn γ (Set.Icc a b) ∧ BoundedVariationOn γ (Set.Icc a b)

@[simp]
theorem isContBVOn_iff {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    (γ : ℝ → E) (a b : ℝ) :
    IsContBVOn γ a b ↔ ContinuousOn γ (Set.Icc a b) ∧ BoundedVariationOn γ (Set.Icc a b) :=
  Iff.rfl

theorem IsContBVOn.continuousOn {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    {γ : ℝ → E} {a b : ℝ} (h : IsContBVOn γ a b) :
    ContinuousOn γ (Set.Icc a b) :=
  h.1

theorem IsContBVOn.boundedVariationOn {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    {γ : ℝ → E} {a b : ℝ} (h : IsContBVOn γ a b) :
    BoundedVariationOn γ (Set.Icc a b) :=
  h.2

theorem IsContBVOn.mono {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    {γ : ℝ → E} {a b c d : ℝ} (h : IsContBVOn γ a b) (hc : a ≤ c) (hd : d ≤ b) :
    IsContBVOn γ c d := by
  have hsub : Set.Icc c d ⊆ Set.Icc a b := Set.Icc_subset_Icc hc hd
  refine ⟨h.1.mono hsub, ne_top_of_le_ne_top h.2 ?_⟩
  exact iSup_le fun ⟨n, u, hu, hus⟩ ↦
    le_iSup_of_le ⟨n, u, hu, fun i ↦ hsub (hus i)⟩ le_rfl

theorem IsContBVOn.congr {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    {γ₁ γ₂ : ℝ → E} {a b : ℝ} (h : IsContBVOn γ₁ a b) (heq : Set.EqOn γ₁ γ₂ (Set.Icc a b)) :
    IsContBVOn γ₂ a b := by
  refine ⟨h.1.congr heq.symm, ne_top_of_le_ne_top h.2 ?_⟩
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  have hsum :
      ∑ i ∈ Finset.range n, edist (γ₂ (u (i + 1))) (γ₂ (u i)) =
        ∑ i ∈ Finset.range n, edist (γ₁ (u (i + 1))) (γ₁ (u i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [heq (hus (i + 1)), heq (hus i)]
  rw [hsum]
  exact le_iSup_of_le ⟨n, u, hu, hus⟩ le_rfl

theorem IsContBVOn.comp_monotoneOn {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    {γ : ℝ → E} {φ : ℝ → ℝ} {a b c d : ℝ}
    (hγ : IsContBVOn γ a b) (hφ_cont : ContinuousOn φ (Set.Icc c d))
    (hφ_mono : MonotoneOn φ (Set.Icc c d)) (hφ_maps : Set.MapsTo φ (Set.Icc c d) (Set.Icc a b)) :
    IsContBVOn (γ ∘ φ) c d := by
  refine ⟨hγ.1.comp hφ_cont hφ_maps, ne_top_of_le_ne_top hγ.2 ?_⟩
  exact iSup_le fun ⟨n, u, hu, hus⟩ ↦
    le_iSup_of_le ⟨n, φ ∘ u, fun i j hij ↦ hφ_mono (hus i) (hus j) (hu hij),
      fun i ↦ hφ_maps (hus i)⟩ le_rfl

theorem IsContBVOn.of_lipschitzOnWith {E : Type*} [PseudoEMetricSpace E]
    {γ : ℝ → E} {K : ℝ≥0} {a b : ℝ} (hγ : LipschitzOnWith K γ (Set.Icc a b)) :
    IsContBVOn γ a b := by
  refine ⟨hγ.continuousOn, ?_⟩
  have hle : eVariationOn γ (Set.Icc a b) ≤ (K : ℝ≥0∞) * eVariationOn id (Set.Icc a b) := by
    apply iSup_le
    rintro ⟨n, u, hu, hus⟩
    calc
      ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
        ≤ ∑ i ∈ Finset.range n, (K : ℝ≥0∞) * edist (u (i + 1)) (u i) :=
          Finset.sum_le_sum fun i _ ↦ hγ (hus (i + 1)) (hus i)
      _ = (K : ℝ≥0∞) * ∑ i ∈ Finset.range n, edist (u (i + 1)) (u i) := by rw [Finset.mul_sum]
      _ ≤ (K : ℝ≥0∞) * eVariationOn id (Set.Icc a b) := by
          gcongr
          exact eVariationOn.sum_le (f := id) hu hus
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_) hle
  rw [eVariationOn_id_Icc]
  exact ENNReal.ofReal_ne_top

/-! #### Algebraic and coordinate closure of `IsContBVOn` -/

theorem IsContBVOn.const (c a b : ℝ) : IsContBVOn (fun _ ↦ c) a b :=
  ⟨continuousOn_const, ne_top_of_le_ne_top ENNReal.zero_ne_top <| iSup_le fun _ ↦ by simp⟩

theorem IsContBVOn.add {f g : ℝ → ℝ} {a b : ℝ} (hf : IsContBVOn f a b) (hg : IsContBVOn g a b) :
    IsContBVOn (fun t ↦ f t + g t) a b :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem IsContBVOn.neg {f : ℝ → ℝ} {a b : ℝ} (hf : IsContBVOn f a b) :
    IsContBVOn (fun t ↦ -f t) a b := by
  refine ⟨hf.1.neg, ?_⟩
  have heq : eVariationOn (fun t ↦ -f t) (Set.Icc a b) = eVariationOn f (Set.Icc a b) := by
    simp [eVariationOn]
  rw [BoundedVariationOn, heq]
  exact hf.2

theorem IsContBVOn.sub {f g : ℝ → ℝ} {a b : ℝ} (hf : IsContBVOn f a b) (hg : IsContBVOn g a b) :
    IsContBVOn (fun t ↦ f t - g t) a b :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem IsContBVOn.smul (c : ℝ) {f : ℝ → ℝ} {a b : ℝ} (hf : IsContBVOn f a b) :
    IsContBVOn (fun t ↦ c * f t) a b := by
  refine ⟨continuousOn_const.mul hf.1, ?_⟩
  have hle : eVariationOn (fun t ↦ c * f t) (Set.Icc a b) ≤
      (‖c‖₊ : ℝ≥0∞) * eVariationOn f (Set.Icc a b) := by
    apply iSup_le
    rintro ⟨n, u, hu, hus⟩
    calc
      ∑ i ∈ Finset.range n, edist (c * f (u (i + 1))) (c * f (u i))
        = ∑ i ∈ Finset.range n, (‖c‖₊ : ℝ≥0∞) * edist (f (u (i + 1))) (f (u i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [eDist_eq_eNorm_sub, ← mul_sub, eNorm_mul, eNorm_eq_nnNorm, eDist_eq_eNorm_sub]
      _ = (‖c‖₊ : ℝ≥0∞) * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
          rw [Finset.mul_sum]
      _ ≤ (‖c‖₊ : ℝ≥0∞) * eVariationOn f (Set.Icc a b) := by
          gcongr
          exact eVariationOn.sum_le (f := f) hu hus
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.2) hle

theorem IsContBVOn.mul {f g : ℝ → ℝ} {a b : ℝ} (hf : IsContBVOn f a b) (hg : IsContBVOn g a b) :
    IsContBVOn (fun t ↦ f t * g t) a b := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.1
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.1
  set Mf' : ℝ≥0 := ⟨max Mf 0, le_max_right Mf 0⟩
  set Mg' : ℝ≥0 := ⟨max Mg 0, le_max_right Mg 0⟩
  have hle : eVariationOn (fun t ↦ f t * g t) (Set.Icc a b) ≤
      (Mg' : ℝ≥0∞) * eVariationOn f (Set.Icc a b) +
        (Mf' : ℝ≥0∞) * eVariationOn g (Set.Icc a b) := by
    apply iSup_le
    rintro ⟨n, u, hu, hus⟩
    calc
      ∑ i ∈ Finset.range n, edist (f (u (i + 1)) * g (u (i + 1))) (f (u i) * g (u i))
        ≤ ∑ i ∈ Finset.range n,
            ((Mg' : ℝ≥0∞) * edist (f (u (i + 1))) (f (u i)) +
              (Mf' : ℝ≥0∞) * edist (g (u (i + 1))) (g (u i))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]
          have hdecomp : f (u (i + 1)) * g (u (i + 1)) - f (u i) * g (u i) =
              g (u (i + 1)) * (f (u (i + 1)) - f (u i)) +
                f (u i) * (g (u (i + 1)) - g (u i)) := by ring
          rw [hdecomp]
          refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [eNorm_mul]
            gcongr
            rw [← ENNReal.ofReal_coe_nnreal, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal ((hMg _ (hus (i + 1))).trans (le_max_left Mg 0))
          · rw [eNorm_mul]
            gcongr
            rw [← ENNReal.ofReal_coe_nnreal, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal ((hMf _ (hus i)).trans (le_max_left Mf 0))
      _ = (Mg' : ℝ≥0∞) * (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
            (Mf' : ℝ≥0∞) * (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (Mg' : ℝ≥0∞) * eVariationOn f (Set.Icc a b) +
            (Mf' : ℝ≥0∞) * eVariationOn g (Set.Icc a b) := by
          gcongr
          · exact eVariationOn.sum_le (f := f) hu hus
          · exact eVariationOn.sum_le (f := g) hu hus
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hf.2, ENNReal.mul_ne_top ENNReal.coe_ne_top hg.2⟩) hle

private lemma edist_euclidean_coord_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    edist (x i) (y i) ≤ edist x y := by
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← PiLp.sub_apply, PiLp.norm_eq_of_L2]
  have hsq : ‖(x - y) i‖ ^ 2 ≤ ∑ j : Fin d, ‖(x - y) j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖(x - y) j‖)) (Finset.mem_univ i)
  calc
    ‖(x - y) i‖ = √(‖(x - y) i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(∑ j : Fin d, ‖(x - y) j‖ ^ 2) := Real.sqrt_le_sqrt hsq

private lemma edist_euclidean_le_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    edist x y ≤ ∑ i : Fin d, edist (x i) (y i) := by
  rw [eDist_eq_eNorm_sub, ← ofReal_norm, PiLp.norm_eq_of_L2]
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, ‖x i - y i‖ :=
    Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hle : √(∑ j : Fin d, ‖(x - y) j‖ ^ 2) ≤ ∑ i : Fin d, ‖x i - y i‖ := by
    rw [Real.sqrt_le_iff]
    refine ⟨hsum_nonneg, ?_⟩
    simp_rw [PiLp.sub_apply]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
  calc
    ENNReal.ofReal √(∑ j : Fin d, ‖(x - y) j‖ ^ 2)
      ≤ ENNReal.ofReal (∑ i : Fin d, ‖x i - y i‖) := ENNReal.ofReal_le_ofReal hle
    _ = ∑ i : Fin d, edist (x i) (y i) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ norm_nonneg _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [eDist_eq_eNorm_sub, ← ofReal_norm]

private lemma continuous_euclidean_coord {d : ℕ} (i : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := by
  refine LipschitzWith.continuous (K := 1) fun x y ↦ ?_
  simpa using edist_euclidean_coord_le x y i

theorem IsContBVOn.coord {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h : IsContBVOn γ a b) (i : Fin d) :
    IsContBVOn (fun t ↦ γ t i) a b := by
  refine ⟨(continuous_euclidean_coord i).comp_continuousOn h.1, ?_⟩
  have hle : eVariationOn (fun t ↦ γ t i) (Set.Icc a b) ≤ eVariationOn γ (Set.Icc a b) := by
    apply iSup_le
    rintro ⟨n, u, hu, hus⟩
    calc
      ∑ k ∈ Finset.range n, edist (γ (u (k + 1)) i) (γ (u k) i)
        ≤ ∑ k ∈ Finset.range n, edist (γ (u (k + 1))) (γ (u k)) :=
          Finset.sum_le_sum fun k _ ↦ edist_euclidean_coord_le (γ (u (k + 1))) (γ (u k)) i
      _ ≤ eVariationOn γ (Set.Icc a b) := eVariationOn.sum_le (f := γ) hu hus
  exact ne_top_of_le_ne_top h.2 hle

theorem isContBVOn_euclidean_iff {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} :
    IsContBVOn γ a b ↔ ∀ i : Fin d, IsContBVOn (fun t ↦ γ t i) a b := by
  refine ⟨fun h i ↦ h.coord i, fun h ↦ ⟨?_, ?_⟩⟩
  · rw [Metric.continuousOn_iff]
    intro x hx ε hε
    by_cases hd : d = 0
    · subst hd
      refine ⟨1, zero_lt_one, fun y _ _ ↦ ?_⟩
      have heq : γ y = γ x := Subsingleton.elim _ _
      simpa [heq] using hε
    · have hne : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      let D : ℝ := (Fintype.card (Fin d) : ℝ) + 1
      have hD : 0 < D := by positivity
      have hcoord : ∀ i : Fin d, ∃ δ > 0, ∀ y ∈ Set.Icc a b, dist y x < δ →
          dist (γ y i) (γ x i) < ε / D := fun i ↦
        Metric.continuousOn_iff.mp (h i).1 x hx (ε / D) (div_pos hε hD)
      choose δ hδ_pos hδ using hcoord
      let δ₀ : ℝ := ⨅ i : Fin d, δ i
      have hδ₀_pos : 0 < δ₀ := Finite.lt_ciInf_iff.mpr hδ_pos
      refine ⟨δ₀, hδ₀_pos, fun y hy hyx ↦ ?_⟩
      have hle_sum : dist (γ y) (γ x) ≤ ∑ i : Fin d, dist (γ y i) (γ x i) := by
        simp_rw [dist_edist]
        rw [← ENNReal.toReal_sum fun i _ ↦ edist_ne_top _ _]
        exact ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun i _ ↦ edist_lt_top _ _).ne
          (edist_euclidean_le_sum (γ y) (γ x))
      calc
        dist (γ y) (γ x) ≤ ∑ i : Fin d, dist (γ y i) (γ x i) := hle_sum
        _ ≤ ∑ _i : Fin d, ε / D := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact (hδ i y hy (hyx.trans_le (ciInf_le (Set.toFinite _).bddBelow i))).le
        _ = (Fintype.card (Fin d) : ℝ) * (ε / D) := by simp
        _ < ε := by
            dsimp [D]
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
  · have hle : eVariationOn γ (Set.Icc a b) ≤
        ∑ i : Fin d, eVariationOn (fun t ↦ γ t i) (Set.Icc a b) := by
      apply iSup_le
      rintro ⟨n, u, hu, hus⟩
      calc
        ∑ k ∈ Finset.range n, edist (γ (u (k + 1))) (γ (u k))
          ≤ ∑ k ∈ Finset.range n, ∑ i : Fin d, edist (γ (u (k + 1)) i) (γ (u k) i) :=
            Finset.sum_le_sum fun k _ ↦ edist_euclidean_le_sum _ _
        _ = ∑ i : Fin d, ∑ k ∈ Finset.range n, edist (γ (u (k + 1)) i) (γ (u k) i) :=
            Finset.sum_comm
        _ ≤ ∑ i : Fin d, eVariationOn (fun t ↦ γ t i) (Set.Icc a b) :=
            Finset.sum_le_sum fun i _ ↦ eVariationOn.sum_le (f := fun t ↦ γ t i) hu hus
    exact ne_top_of_le_ne_top
      (ENNReal.sum_lt_top.mpr fun i _ ↦ lt_top_iff_ne_top.mpr (h i).2).ne hle

/-! ### Continuous bounded-variation paths on the unit interval -/

/-- A path `γ : unitInterval → E` is continuous of bounded variation if it is continuous and has
finite total variation on `Set.univ`. -/
def IsContBV {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E] (γ : I → E) : Prop :=
  Continuous γ ∧ BoundedVariationOn γ Set.univ

@[simp]
theorem isContBV_iff {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E] (γ : I → E) :
    IsContBV γ ↔ Continuous γ ∧ BoundedVariationOn γ Set.univ :=
  Iff.rfl

theorem IsContBV.continuous {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    {γ : I → E} (h : IsContBV γ) :
    Continuous γ :=
  h.1

theorem IsContBV.boundedVariationOn {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    {γ : I → E} (h : IsContBV γ) :
    BoundedVariationOn γ Set.univ :=
  h.2

theorem IsContBV.isContBVOn_extend {E : Type*} [PseudoEMetricSpace E]
    {γ : I → E} (h : IsContBV γ) :
    IsContBVOn (Set.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) γ) 0 1 := by
  refine ⟨h.1.Icc_extend'.continuousOn, ?_⟩
  have hle : eVariationOn (Set.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) γ) (Set.Icc 0 1) ≤
      eVariationOn γ Set.univ := by
    apply iSup_le
    rintro ⟨n, u, hu, hus⟩
    let v : ℕ → I := fun k ↦ ⟨u k, hus k⟩
    have hv : Monotone v := fun i j hij ↦ Subtype.mk_le_mk.mpr (hu hij)
    calc
      ∑ k ∈ Finset.range n,
          edist (Set.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) γ (u (k + 1)))
            (Set.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) γ (u k))
        = ∑ k ∈ Finset.range n, edist (γ (v (k + 1))) (γ (v k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Set.IccExtend_of_mem (zero_le_one : (0 : ℝ) ≤ 1) γ (hus (k + 1)),
            Set.IccExtend_of_mem (zero_le_one : (0 : ℝ) ≤ 1) γ (hus k)]
      _ ≤ eVariationOn γ Set.univ := eVariationOn.sum_le (f := γ) hv fun _ ↦ Set.mem_univ _
  exact ne_top_of_le_ne_top h.2 hle

theorem IsContBV.of_isContBVOn_Icc {E : Type*} [PseudoEMetricSpace E]
    {γ : ℝ → E} (h : IsContBVOn γ 0 1) :
    IsContBV (fun t : I ↦ γ t) := by
  refine ⟨h.1.comp_continuous continuous_subtype_val fun t ↦ t.2, ne_top_of_le_ne_top h.2 ?_⟩
  exact iSup_le fun ⟨n, u, hu, _⟩ ↦
    le_iSup_of_le ⟨n, fun i ↦ (u i : ℝ), fun i j hij ↦ hu hij, fun i ↦ (u i).2⟩ le_rfl

theorem IsContBV.comp_reparam {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    {γ : I → E} {φ : I → I} (hγ : IsContBV γ) (hφ_cont : Continuous φ) (hφ_mono : Monotone φ) :
    IsContBV (γ ∘ φ) := by
  refine ⟨hγ.1.comp hφ_cont, ne_top_of_le_ne_top hγ.2 ?_⟩
  exact iSup_le fun ⟨n, u, hu, _⟩ ↦
    le_iSup_of_le ⟨n, φ ∘ u, fun i j hij ↦ hφ_mono (hu hij), fun _ ↦ Set.mem_univ _⟩ le_rfl

theorem IsContBV.coord {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)}
    (h : IsContBV γ) (i : Fin d) :
    IsContBV (fun t ↦ γ t i) := by
  refine ⟨(continuous_euclidean_coord i).comp h.1, ?_⟩
  have hle : eVariationOn (fun t ↦ γ t i) Set.univ ≤ eVariationOn γ Set.univ := by
    apply iSup_le
    rintro ⟨n, u, hu, hus⟩
    calc
      ∑ k ∈ Finset.range n, edist (γ (u (k + 1)) i) (γ (u k) i)
        ≤ ∑ k ∈ Finset.range n, edist (γ (u (k + 1))) (γ (u k)) :=
          Finset.sum_le_sum fun k _ ↦ edist_euclidean_coord_le (γ (u (k + 1))) (γ (u k)) i
      _ ≤ eVariationOn γ Set.univ := eVariationOn.sum_le (f := γ) hu hus
  exact ne_top_of_le_ne_top h.2 hle

/-! ### Riemann–Stieltjes integral -/

/-- The Riemann–Stieltjes integral `∫_a^b f(t) dg(t)`, defined via the finite-horizon Stieltjes
vector measure `BoundedVariationOn.vectorMeasureIcc` on `(a, b]` when `a ≤ b` and `g` has bounded
variation on `[a, b]`, and `0` otherwise. -/
noncomputable def stieltjesIntegral (f g : ℝ → ℝ) (a b : ℝ) : ℝ := by
  classical
  exact if h : a ≤ b ∧ BoundedVariationOn g (Set.Icc a b) then
    ∫ᵛ x in Set.Ioc a b, f x ∂[ContinuousLinearMap.mul ℝ ℝ; h.2.vectorMeasureIcc h.1]
  else 0

theorem stieltjesIntegral_def {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : BoundedVariationOn g (Set.Icc a b)) :
    stieltjesIntegral f g a b =
      ∫ᵛ x in Set.Ioc a b, f x ∂[ContinuousLinearMap.mul ℝ ℝ; hg.vectorMeasureIcc hab] := by
  classical
  exact dite_eq_left ⟨hab, hg⟩

private lemma stieltjesIntegral_of_not {f g : ℝ → ℝ} {a b : ℝ}
    (h : ¬ (a ≤ b ∧ BoundedVariationOn g (Set.Icc a b))) :
    stieltjesIntegral f g a b = 0 := by
  classical
  exact dite_eq_right h

private lemma integrableOn_vectorMeasureIcc {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (hg : BoundedVariationOn g (Set.Icc a b)) :
    (hg.vectorMeasureIcc hab).IntegrableOn f (Set.Ioc a b) := by
  apply (MeasureTheory.VectorMeasure.integrable_indicator_iff measurableSet_Ioc).1
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
    ((hf.integrableOn_Icc (μ := (hg.vectorMeasureIcc hab).variation)).mono_set
      Set.Ioc_subset_Icc_self)

@[simp]
theorem stieltjesIntegral_self (f g : ℝ → ℝ) (a : ℝ) :
    stieltjesIntegral f g a a = 0 := by
  by_cases hg : BoundedVariationOn g (Set.Icc a a)
  · simp [stieltjesIntegral_def le_rfl hg]
  · exact stieltjesIntegral_of_not fun h ↦ hg h.2

@[simp]
theorem stieltjesIntegral_const_right (f : ℝ → ℝ) (c a b : ℝ) :
    stieltjesIntegral f (fun _ ↦ c) a b = 0 := by
  by_cases hab : a ≤ b
  · have hg : BoundedVariationOn (fun _ : ℝ ↦ c) (Set.Icc a b) :=
      (IsContBVOn.const c a b).boundedVariationOn
    rw [stieltjesIntegral_def hab hg]
    have hμ : hg.vectorMeasureIcc hab = 0 := by
      symm
      apply (hg.eq_vectorMeasureIcc_iff hab (fun _ _ ↦ continuousWithinAt_const) 0).mpr
      simp
    simp [hμ]
  · exact stieltjesIntegral_of_not fun h ↦ hab h.1

theorem stieltjesIntegral_one_left {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : IsContBVOn g a b) :
    stieltjesIntegral (fun _ ↦ 1) g a b = g b - g a := by
  rw [stieltjesIntegral_def hab hg.2, MeasureTheory.VectorMeasure.setIntegral_const,
    hg.2.vectorMeasureIcc_Ioc hab
      ((hg.1 a (Set.left_mem_Icc.mpr hab)).mono (Set.Icc_subset_Icc_left le_rfl))
      ((hg.1 b (Set.right_mem_Icc.mpr hab)).mono (Set.Icc_subset_Icc_left hab))
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab,
    ContinuousLinearMap.mul_apply', one_mul]

theorem stieltjesIntegral_const_left (c : ℝ) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : IsContBVOn g a b) :
    stieltjesIntegral (fun _ ↦ c) g a b = c * (g b - g a) := by
  rw [stieltjesIntegral_def hab hg.2, MeasureTheory.VectorMeasure.setIntegral_const,
    hg.2.vectorMeasureIcc_Ioc hab
      ((hg.1 a (Set.left_mem_Icc.mpr hab)).mono (Set.Icc_subset_Icc_left le_rfl))
      ((hg.1 b (Set.right_mem_Icc.mpr hab)).mono (Set.Icc_subset_Icc_left hab))
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab,
    ContinuousLinearMap.mul_apply']

/-! #### Bilinearity and congruence -/

theorem stieltjesIntegral_add_left {f₁ f₂ g : ℝ → ℝ} {a b : ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Icc a b)) (hf₂ : ContinuousOn f₂ (Set.Icc a b)) :
    stieltjesIntegral (fun t ↦ f₁ t + f₂ t) g a b =
      stieltjesIntegral f₁ g a b + stieltjesIntegral f₂ g a b := by
  by_cases h : a ≤ b ∧ BoundedVariationOn g (Set.Icc a b)
  · rw [stieltjesIntegral_def h.1 h.2, stieltjesIntegral_def h.1 h.2,
      stieltjesIntegral_def h.1 h.2]
    exact MeasureTheory.VectorMeasure.integral_fun_add
      (integrableOn_vectorMeasureIcc h.1 hf₁ h.2) (integrableOn_vectorMeasureIcc h.1 hf₂ h.2)
  · rw [stieltjesIntegral_of_not h, stieltjesIntegral_of_not h, stieltjesIntegral_of_not h,
      add_zero]

theorem stieltjesIntegral_sub_left {f₁ f₂ g : ℝ → ℝ} {a b : ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Icc a b)) (hf₂ : ContinuousOn f₂ (Set.Icc a b)) :
    stieltjesIntegral (fun t ↦ f₁ t - f₂ t) g a b =
      stieltjesIntegral f₁ g a b - stieltjesIntegral f₂ g a b := by
  by_cases h : a ≤ b ∧ BoundedVariationOn g (Set.Icc a b)
  · rw [stieltjesIntegral_def h.1 h.2, stieltjesIntegral_def h.1 h.2,
      stieltjesIntegral_def h.1 h.2]
    exact MeasureTheory.VectorMeasure.integral_fun_sub
      (integrableOn_vectorMeasureIcc h.1 hf₁ h.2) (integrableOn_vectorMeasureIcc h.1 hf₂ h.2)
  · rw [stieltjesIntegral_of_not h, stieltjesIntegral_of_not h, stieltjesIntegral_of_not h,
      sub_zero]

theorem stieltjesIntegral_smul_left (c : ℝ) (f g : ℝ → ℝ) (a b : ℝ) :
    stieltjesIntegral (fun t ↦ c * f t) g a b = c * stieltjesIntegral f g a b := by
  by_cases h : a ≤ b ∧ BoundedVariationOn g (Set.Icc a b)
  · rw [stieltjesIntegral_def h.1 h.2, stieltjesIntegral_def h.1 h.2]
    simpa [smul_eq_mul] using
      MeasureTheory.VectorMeasure.integral_fun_smul
        ((h.2.vectorMeasureIcc h.1).restrict (Set.Ioc a b)) (ContinuousLinearMap.mul ℝ ℝ) c f
  · rw [stieltjesIntegral_of_not h, stieltjesIntegral_of_not h, mul_zero]

private lemma vectorMeasureIcc_add {g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg₁ : IsContBVOn g₁ a b) (hg₂ : IsContBVOn g₂ a b) :
    (hg₁.add hg₂).2.vectorMeasureIcc hab =
      hg₁.2.vectorMeasureIcc hab + hg₂.2.vectorMeasureIcc hab := by
  symm
  apply ((hg₁.add hg₂).2.eq_vectorMeasureIcc_iff hab
    (fun x hx ↦ ((hg₁.add hg₂).1 x hx).mono (Set.Icc_subset_Icc_left hx.1))
    (hg₁.2.vectorMeasureIcc hab + hg₂.2.vectorMeasureIcc hab :
      MeasureTheory.VectorMeasure ℝ ℝ)).mpr
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [MeasureTheory.VectorMeasure.restrict_add, hg₁.2.vectorMeasureIcc_restrict hab,
      hg₂.2.vectorMeasureIcc_restrict hab]
  · simp only [add_apply]
    rw [hg₁.2.vectorMeasureIcc_Ioc hab
        ((hg₁.1 a (Set.left_mem_Icc.mpr hab)).mono (Set.Icc_subset_Icc_left le_rfl))
        ((hg₁.1 x hx).mono (Set.Icc_subset_Icc_left hx.1))
        (Set.left_mem_Icc.mpr hab) hx hx.1,
      hg₂.2.vectorMeasureIcc_Ioc hab
        ((hg₂.1 a (Set.left_mem_Icc.mpr hab)).mono (Set.Icc_subset_Icc_left le_rfl))
        ((hg₂.1 x hx).mono (Set.Icc_subset_Icc_left hx.1))
        (Set.left_mem_Icc.mpr hab) hx hx.1]
    ring

private lemma vectorMeasureIcc_smul (c : ℝ) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : IsContBVOn g a b) :
    (hg.smul c).2.vectorMeasureIcc hab = c • hg.2.vectorMeasureIcc hab := by
  symm
  apply ((hg.smul c).2.eq_vectorMeasureIcc_iff hab
    (fun x hx ↦ ((hg.smul c).1 x hx).mono (Set.Icc_subset_Icc_left hx.1))
    (c • hg.2.vectorMeasureIcc hab : MeasureTheory.VectorMeasure ℝ ℝ)).mpr
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [MeasureTheory.VectorMeasure.restrict_smul, hg.2.vectorMeasureIcc_restrict hab]
  · simp only [smul_apply, smul_eq_mul]
    rw [hg.2.vectorMeasureIcc_Ioc hab
      ((hg.1 a (Set.left_mem_Icc.mpr hab)).mono (Set.Icc_subset_Icc_left le_rfl))
      ((hg.1 x hx).mono (Set.Icc_subset_Icc_left hx.1))
      (Set.left_mem_Icc.mpr hab) hx hx.1]
    ring

theorem stieltjesIntegral_add_right {f g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg₁ : IsContBVOn g₁ a b) (hg₂ : IsContBVOn g₂ a b) :
    stieltjesIntegral f (fun t ↦ g₁ t + g₂ t) a b =
      stieltjesIntegral f g₁ a b + stieltjesIntegral f g₂ a b := by
  by_cases hab : a ≤ b
  · rw [stieltjesIntegral_def hab (hg₁.add hg₂).2, stieltjesIntegral_def hab hg₁.2,
      stieltjesIntegral_def hab hg₂.2, vectorMeasureIcc_add hab hg₁ hg₂,
      MeasureTheory.VectorMeasure.restrict_add]
    exact MeasureTheory.VectorMeasure.integral_add_vectorMeasure
      (integrableOn_vectorMeasureIcc hab hf hg₁.2) (integrableOn_vectorMeasureIcc hab hf hg₂.2)
  · have hnot : ∀ g : ℝ → ℝ, ¬ (a ≤ b ∧ BoundedVariationOn g (Set.Icc a b)) :=
      fun _ h ↦ hab h.1
    rw [stieltjesIntegral_of_not (hnot _), stieltjesIntegral_of_not (hnot _),
      stieltjesIntegral_of_not (hnot _), add_zero]

theorem stieltjesIntegral_smul_right (f : ℝ → ℝ) (c : ℝ) {g : ℝ → ℝ} {a b : ℝ}
    (hg : IsContBVOn g a b) :
    stieltjesIntegral f (fun t ↦ c * g t) a b = c * stieltjesIntegral f g a b := by
  by_cases hab : a ≤ b
  · rw [stieltjesIntegral_def hab (hg.smul c).2, stieltjesIntegral_def hab hg.2,
      vectorMeasureIcc_smul c hab hg, MeasureTheory.VectorMeasure.restrict_smul,
      MeasureTheory.VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
  · have hnot : ∀ h : ℝ → ℝ, ¬ (a ≤ b ∧ BoundedVariationOn h (Set.Icc a b)) :=
      fun _ h ↦ hab h.1
    rw [stieltjesIntegral_of_not (hnot _), stieltjesIntegral_of_not (hnot _), mul_zero]

theorem stieltjesIntegral_sub_right {f g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg₁ : IsContBVOn g₁ a b) (hg₂ : IsContBVOn g₂ a b) :
    stieltjesIntegral f (fun t ↦ g₁ t - g₂ t) a b =
      stieltjesIntegral f g₁ a b - stieltjesIntegral f g₂ a b := by
  have heq : (fun t ↦ g₁ t - g₂ t) = (fun t ↦ g₁ t + (-1) * g₂ t) := by
    ext t; ring
  rw [heq, stieltjesIntegral_add_right hf hg₁ (hg₂.smul (-1)),
    stieltjesIntegral_smul_right f (-1) hg₂]
  ring

theorem stieltjesIntegral_congr_left {f₁ f₂ g : ℝ → ℝ} {a b : ℝ}
    (hf : Set.EqOn f₁ f₂ (Set.Icc a b)) :
    stieltjesIntegral f₁ g a b = stieltjesIntegral f₂ g a b := by
  by_cases h : a ≤ b ∧ BoundedVariationOn g (Set.Icc a b)
  · rw [stieltjesIntegral_def h.1 h.2, stieltjesIntegral_def h.1 h.2]
    exact MeasureTheory.VectorMeasure.setIntegral_congr_fun (hf.mono Set.Ioc_subset_Icc_self)
  · rw [stieltjesIntegral_of_not h, stieltjesIntegral_of_not h]

theorem stieltjesIntegral_congr_right {f g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (hg : Set.EqOn g₁ g₂ (Set.Icc a b)) :
    stieltjesIntegral f g₁ a b = stieltjesIntegral f g₂ a b := by
  by_cases h₁ : a ≤ b ∧ BoundedVariationOn g₁ (Set.Icc a b)
  · have h₂ : BoundedVariationOn g₂ (Set.Icc a b) := h₁.2.congr hg
    rw [stieltjesIntegral_def h₁.1 h₁.2, stieltjesIntegral_def h₁.1 h₂,
      h₁.2.vectorMeasureIcc_congr h₂ h₁.1 hg]
  · have h₂ : ¬ (a ≤ b ∧ BoundedVariationOn g₂ (Set.Icc a b)) :=
      fun h ↦ h₁ ⟨h.1, h.2.congr hg.symm⟩
    rw [stieltjesIntegral_of_not h₁, stieltjesIntegral_of_not h₂]

/-! #### Riemann–Stieltjes sum convergence -/

/-- Tagged Riemann–Stieltjes sums converge to `stieltjesIntegral f g a b` along any family of
partitions of `[a, b]` with vanishing mesh. -/
theorem tendsto_stieltjesSum_tagged {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (hg : IsContBVOn g a b)
    {n : ι → ℕ} {τ ξ : ι → ℕ → ℝ}
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Set.Icc (τ k i) (τ k (i + 1)))
    {δ : ι → ℝ} (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      f (ξ k i) * (g (τ k (i + 1)) - g (τ k i))) l
        (𝓝 (stieltjesIntegral f g a b)) := by
  rw [stieltjesIntegral_def hab hg.2]
  have hcell (k : ι) (i : ℕ) (hi : i ≤ n k) : τ k i ∈ Set.Icc a b :=
    ⟨h₀ k ▸ hτ k (Nat.zero_le i), hn k ▸ hτ k hi⟩
  have heq (k : ι) :
      (∑ i ∈ Finset.range (n k),
        (ContinuousLinearMap.mul ℝ ℝ) (f (ξ k i))
          (hg.2.vectorMeasureIcc hab (Set.Ioc (τ k i) (τ k (i + 1))))) =
      ∑ i ∈ Finset.range (n k), f (ξ k i) * (g (τ k (i + 1)) - g (τ k i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n k := Finset.mem_range.mp hi
    rw [hg.2.vectorMeasureIcc_Ioc hab
        ((hg.1 _ (hcell k i hi'.le)).mono (Set.Icc_subset_Icc_left (hcell k i hi'.le).1))
        ((hg.1 _ (hcell k (i + 1) hi')).mono (Set.Icc_subset_Icc_left (hcell k (i + 1) hi').1))
        (hcell k i hi'.le) (hcell k (i + 1) hi') (hτ k (Nat.le_succ i)),
      ContinuousLinearMap.mul_apply']
  simpa only [heq] using
    (MeasureTheory.VectorMeasure.tendsto_sum_tagged_Ioc
      (μ := hg.2.vectorMeasureIcc hab) (B := ContinuousLinearMap.mul ℝ ℝ)
      hf hτ h₀ hn hξ hmesh hδ)

/-- Uniform left-endpoint Riemann–Stieltjes sums on `t_k = a + k * (b - a) / n` converge to
`stieltjesIntegral f g a b`. -/
theorem tendsto_stieltjesSum_uniform {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (hg : IsContBVOn g a b) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
      f (a + (k : ℝ) * (b - a) / (n : ℝ)) *
        (g (a + ((k + 1 : ℕ) : ℝ) * (b - a) / (n : ℝ)) -
          g (a + (k : ℝ) * (b - a) / (n : ℝ))))
      Filter.atTop (𝓝 (stieltjesIntegral f g a b)) := by
  let m (n : ℕ) : ℕ := max n 1
  let τ (n k : ℕ) : ℝ := a + (k : ℝ) * (b - a) / (m n : ℝ)
  have hm_pos (n : ℕ) : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
    (Nat.le_max_right n 1))
  have hm_ne (n : ℕ) : (m n : ℝ) ≠ 0 := (hm_pos n).ne'
  have hτ_mono (n : ℕ) : Monotone (τ n) := fun i j hij ↦ by
    dsimp [τ]
    gcongr
  have hτ_zero (n : ℕ) : τ n 0 = a := by simp [τ]
  have hτ_end (n : ℕ) : τ n (m n) = b := by
    dsimp [τ]
    rw [mul_div_cancel_left₀ _ (hm_ne n)]
    ring
  have hξ (n k : ℕ) (_ : k < m n) : τ n k ∈ Set.Icc (τ n k) (τ n (k + 1)) :=
    ⟨le_rfl, hτ_mono n (Nat.le_succ k)⟩
  have hmesh (n k : ℕ) (_ : k < m n) : τ n (k + 1) - τ n k ≤ (b - a) / (m n : ℝ) := by
    dsimp [τ]
    push_cast
    have hcalc : (a + ((k : ℝ) + 1) * (b - a) / (m n : ℝ)) -
        (a + (k : ℝ) * (b - a) / (m n : ℝ)) = (b - a) / (m n : ℝ) := by ring
    exact hcalc.le
  have hδ : Tendsto (fun n : ℕ ↦ (b - a) / (m n : ℝ)) Filter.atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n ↦ Nat.le_max_left n 1) tendsto_id)
  have ht := tendsto_stieltjesSum_tagged hab hf hg hτ_mono hτ_zero hτ_end hξ hmesh hδ
  refine ht.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hmn : m n = n := Nat.max_eq_left hn
  simp only [τ, m, hmn]

/-! #### Variation bound, uniform convergence, and interval additivity -/

private lemma variation_vectorMeasureIcc_Ioc {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : IsContBVOn g a b) :
    (hg.2.vectorMeasureIcc hab).variation (Set.Ioc a b) = eVariationOn g (Set.Icc a b) := by
  let gtilde : ℝ → ℝ := Set.IccExtend hab (g ∘ Subtype.val)
  have hgtilde_cont : Continuous gtilde := hg.1.domRestrict.Icc_extend'
  have hrightLim : gtilde.rightLim = gtilde :=
    funext fun x ↦ hgtilde_cont.continuousWithinAt.rightLim_eq
  have heq_Ioc : eVariationOn gtilde.rightLim (Set.Ioc a b) = eVariationOn g (Set.Ioc a b) := by
    rw [hrightLim]
    exact eVariationOn.congr fun x hx ↦
      Set.IccExtend_of_mem hab (g ∘ Subtype.val) (Set.Ioc_subset_Icc_self hx)
  have heq_Icc : eVariationOn gtilde (Set.Icc a b) = eVariationOn g (Set.Icc a b) :=
    eVariationOn.congr fun x hx ↦ Set.IccExtend_of_mem hab (g ∘ Subtype.val) hx
  rw [BoundedVariationOn.vectorMeasureIcc_def,
    MeasureTheory.VectorMeasure.variation_restrict measurableSet_Ioc,
    Measure.restrict_apply_self, BoundedVariationOn.variation_vectorMeasure_Ioc, heq_Ioc,
    ← heq_Icc,
    ← eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt hgtilde_cont.continuousWithinAt,
    ← hrightLim, heq_Ioc]

/-- Total variation bound for the Riemann–Stieltjes integral. -/
theorem abs_stieltjesIntegral_le {f g : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hg : IsContBVOn g a b) (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    |stieltjesIntegral f g a b| ≤ M * (eVariationOn g (Set.Icc a b)).toReal := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg (f a)).trans (hM a (Set.left_mem_Icc.mpr hab))
  rw [stieltjesIntegral_def hab hg.2]
  let μ : MeasureTheory.VectorMeasure ℝ ℝ := (hg.2.vectorMeasureIcc hab).restrict (Set.Ioc a b)
  by_cases hfm : AEStronglyMeasurable f μ.variation
  · have hμ_var : μ.variation = (hg.2.vectorMeasureIcc hab).variation.restrict (Set.Ioc a b) :=
      MeasureTheory.VectorMeasure.variation_restrict measurableSet_Ioc
    have h_ae : ∀ᵐ x ∂μ.variation, ‖f x‖ ≤ M := by
      rw [hμ_var, ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun x hx ↦ hM x (Set.Ioc_subset_Icc_self hx)
    have h_int : Integrable (fun x ↦ ‖f x‖) μ.variation :=
      Integrable.of_mem_Icc 0 M hfm.norm.aemeasurable
        (by filter_upwards [h_ae] with x hx using ⟨norm_nonneg _, hx⟩)
    calc
      |∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ]|
        = ‖∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ]‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ∫ x, ‖f x‖ ∂μ.variation :=
          MeasureTheory.VectorMeasure.norm_integral_le_integral_norm
      _ ≤ 1 * ∫ x, M ∂μ.variation := by
          refine mul_le_mul (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) ?_
            (integral_nonneg fun _ ↦ norm_nonneg _) zero_le_one
          exact integral_mono_ae h_int (integrable_const M) h_ae
      _ = M * (eVariationOn g (Set.Icc a b)).toReal := by
          rw [one_mul, integral_const, smul_eq_mul, mul_comm, Measure.real, hμ_var,
            Measure.restrict_apply_univ, variation_vectorMeasureIcc_Ioc hab hg]
  · rw [MeasureTheory.VectorMeasure.integral_non_aestronglyMeasurable hfm, abs_zero]
    exact mul_nonneg hM_nonneg ENNReal.toReal_nonneg

/-- Convergence of Riemann–Stieltjes integrals under uniform convergence of integrands. -/
theorem tendsto_stieltjesIntegral_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : IsContBVOn g a b)
    (hF : ∀ i, ContinuousOn (F i) (Set.Icc a b)) (hf : ContinuousOn f (Set.Icc a b))
    (hunif : TendstoUniformlyOn F f l (Set.Icc a b)) :
    Tendsto (fun i ↦ stieltjesIntegral (F i) g a b) l (𝓝 (stieltjesIntegral f g a b)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let V : ℝ := (eVariationOn g (Set.Icc a b)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let δ : ℝ := ε / (V + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif δ hδ] with i hi
  rw [Real.dist_eq, ← stieltjesIntegral_sub_left (hF i) hf]
  have hbound : ∀ x ∈ Set.Icc a b, |F i x - f x| ≤ δ := fun x hx ↦ by
    rw [← Real.dist_eq, dist_comm]
    exact (hi x hx).le
  calc
    |stieltjesIntegral (fun t ↦ F i t - f t) g a b|
      ≤ δ * V := abs_stieltjesIntegral_le hab hg hbound
    _ < ε := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith

/-- Additivity of the Riemann–Stieltjes integral over adjacent subintervals. -/
theorem stieltjesIntegral_add_adjacent {f g : ℝ → ℝ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (hg : IsContBVOn g a b) :
    stieltjesIntegral f g a c + stieltjesIntegral f g c b = stieltjesIntegral f g a b := by
  have hab : a ≤ b := hac.trans hcb
  have hgc : IsContBVOn g a c := hg.mono le_rfl hcb
  have hgb : IsContBVOn g c b := hg.mono hac le_rfl
  let μ : MeasureTheory.VectorMeasure ℝ ℝ := hg.2.vectorMeasureIcc hab
  have hμ_ac : μ.restrict (Set.Ioc a c) = hgc.2.vectorMeasureIcc hac :=
    hg.2.vectorMeasureIcc_restrict_Ioc hab
      (fun x hx ↦ (hg.1 x hx).mono (Set.Icc_subset_Icc_left hx.1))
      (Set.left_mem_Icc.mpr hab) ⟨hac, hcb⟩ hac
  have hμ_cb : μ.restrict (Set.Ioc c b) = hgb.2.vectorMeasureIcc hcb :=
    hg.2.vectorMeasureIcc_restrict_Ioc hab
      (fun x hx ↦ (hg.1 x hx).mono (Set.Icc_subset_Icc_left hx.1))
      ⟨hac, hcb⟩ (Set.right_mem_Icc.mpr hab) hcb
  rw [stieltjesIntegral_def hac hgc.2, stieltjesIntegral_def hcb hgb.2,
    stieltjesIntegral_def hab hg.2]
  have h1 :
      ∫ᵛ x in Set.Ioc a c, f x ∂[ContinuousLinearMap.mul ℝ ℝ; hgc.2.vectorMeasureIcc hac] =
        ∫ᵛ x in Set.Ioc a c, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := by
    change ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ;
      (hgc.2.vectorMeasureIcc hac).restrict (Set.Ioc a c)] =
      ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.restrict (Set.Ioc a c)]
    rw [hgc.2.vectorMeasureIcc_restrict hac, hμ_ac]
  have h2 :
      ∫ᵛ x in Set.Ioc c b, f x ∂[ContinuousLinearMap.mul ℝ ℝ; hgb.2.vectorMeasureIcc hcb] =
        ∫ᵛ x in Set.Ioc c b, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := by
    change ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ;
      (hgb.2.vectorMeasureIcc hcb).restrict (Set.Ioc c b)] =
      ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.restrict (Set.Ioc c b)]
    rw [hgb.2.vectorMeasureIcc_restrict hcb, hμ_cb]
  rw [h1, h2,
    ← MeasureTheory.VectorMeasure.setIntegral_union (μ := μ)
      (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc measurableSet_Ioc
      ((integrableOn_vectorMeasureIcc hab hf hg.2).mono measurableSet_Ioc
        (Set.Ioc_subset_Ioc_right hcb))
      ((integrableOn_vectorMeasureIcc hab hf hg.2).mono measurableSet_Ioc
        (Set.Ioc_subset_Ioc_left hac)),
    Set.Ioc_union_Ioc_eq_Ioc hac hcb]

/-! #### Regularity of the indefinite Riemann–Stieltjes integral -/

/-- The indefinite Riemann–Stieltjes integral `t ↦ stieltjesIntegral f g a t` is continuous on
`[a, b]`. -/
theorem continuousOn_stieltjesIntegral {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (hg : IsContBVOn g a b) :
    ContinuousOn (fun t ↦ stieltjesIntegral f g a t) (Set.Icc a b) := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  set M : ℝ := max M0 0
  have hM_nonneg : 0 ≤ M := le_max_right M0 0
  have hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M := fun x hx ↦ (hM0 x hx).trans (le_max_left M0 0)
  let V : ℝ → ℝ := fun x ↦ variationOnFromTo g (Set.Icc a b) a x
  have hV_cont : ContinuousOn V (Set.Icc a b) := fun x hx ↦
    (hg.2.continuousWithinAt_variationOnFromTo_iff (Set.left_mem_Icc.mpr hab) hx).mpr (hg.1 x hx)
  have h_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      dist (stieltjesIntegral f g a x) (stieltjesIntegral f g a y) ≤ M * dist (V x) (V y) := by
    suffices hle : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≤ v →
        dist (stieltjesIntegral f g a u) (stieltjesIntegral f g a v) ≤ M * dist (V u) (V v) by
      intro x hx y hy
      rcases le_total x y with hxy | hyx
      · exact hle x hx y hy hxy
      · rw [dist_comm, dist_comm (V x) (V y)]
        exact hle y hy x hx hyx
    intro u hu v hv huv
    have hsub : stieltjesIntegral f g a v - stieltjesIntegral f g a u =
        stieltjesIntegral f g u v := by
      linarith [stieltjesIntegral_add_adjacent hu.1 huv (hf.mono (Set.Icc_subset_Icc_right hv.2))
        (hg.mono le_rfl hv.2)]
    rw [Real.dist_eq, abs_sub_comm, hsub]
    have hV_diff : V v - V u = (eVariationOn g (Set.Icc u v)).toReal := by
      dsimp [V]
      rw [variationOnFromTo.sub_right hg.2.locallyBoundedVariationOn
        (Set.left_mem_Icc.mpr hab) hv hu,
        variationOnFromTo.eq_of_le g _ huv,
        Set.inter_eq_right.mpr (Set.Icc_subset_Icc hu.1 hv.2)]
    calc
      |stieltjesIntegral f g u v|
        ≤ M * (eVariationOn g (Set.Icc u v)).toReal :=
          abs_stieltjesIntegral_le huv (hg.mono hu.1 hv.2)
            (fun x hx ↦ hM x (Set.Icc_subset_Icc hu.1 hv.2 hx))
      _ = M * (V v - V u) := by rw [hV_diff]
      _ ≤ M * dist (V u) (V v) := by
          gcongr
          rw [Real.dist_eq, abs_sub_comm]
          exact le_abs_self _
  rw [Metric.continuousOn_iff] at hV_cont ⊢
  intro x hx ε hε
  obtain ⟨δ, hδ, hVδ⟩ := hV_cont x hx (ε / (M + 1)) (by positivity)
  refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
  calc
    dist (stieltjesIntegral f g a y) (stieltjesIntegral f g a x)
      ≤ M * dist (V y) (V x) := h_lip y hy x hx
    _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (hVδ y hy hxy).le hM_nonneg
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith

/-- The indefinite Riemann–Stieltjes integral `t ↦ stieltjesIntegral f g a t` is continuous of
bounded variation on `[a, b]`. -/
theorem isContBVOn_stieltjesIntegral {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (hg : IsContBVOn g a b) :
    IsContBVOn (fun t ↦ stieltjesIntegral f g a t) a b := by
  refine ⟨continuousOn_stieltjesIntegral hab hf hg, ?_⟩
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  set M : ℝ := max M0 0
  have hM_nonneg : 0 ≤ M := le_max_right M0 0
  have hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M := fun x hx ↦ (hM0 x hx).trans (le_max_left M0 0)
  have hle : eVariationOn (fun t ↦ stieltjesIntegral f g a t) (Set.Icc a b) ≤
      ENNReal.ofReal M * eVariationOn g (Set.Icc a b) := by
    apply iSup_le
    rintro ⟨n, u, hu, hus⟩
    calc
      ∑ i ∈ Finset.range n,
          edist (stieltjesIntegral f g a (u (i + 1))) (stieltjesIntegral f g a (u i))
        ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal M * eVariationOn g (Set.Icc (u i) (u (i + 1))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hui : u i ≤ u (i + 1) := hu (Nat.le_succ i)
          have hsub : stieltjesIntegral f g a (u (i + 1)) - stieltjesIntegral f g a (u i) =
              stieltjesIntegral f g (u i) (u (i + 1)) := by
            linarith [stieltjesIntegral_add_adjacent (hus i).1 hui
              (hf.mono (Set.Icc_subset_Icc_right (hus (i + 1)).2))
              (hg.mono le_rfl (hus (i + 1)).2)]
          rw [eDist_eq_eNorm_sub, hsub, ← ofReal_norm]
          have hvar_ne : eVariationOn g (Set.Icc (u i) (u (i + 1))) ≠ ⊤ :=
            (hg.mono (hus i).1 (hus (i + 1)).2).2
          calc
            ENNReal.ofReal |stieltjesIntegral f g (u i) (u (i + 1))|
              ≤ ENNReal.ofReal (M * (eVariationOn g (Set.Icc (u i) (u (i + 1)))).toReal) :=
                ENNReal.ofReal_le_ofReal
                  (abs_stieltjesIntegral_le hui (hg.mono (hus i).1 (hus (i + 1)).2)
                    (fun x hx ↦ hM x (Set.Icc_subset_Icc (hus i).1 (hus (i + 1)).2 hx)))
            _ = ENNReal.ofReal M * eVariationOn g (Set.Icc (u i) (u (i + 1))) := by
                rw [ENNReal.ofReal_mul hM_nonneg, ENNReal.ofReal_toReal hvar_ne]
      _ = ENNReal.ofReal M * ∑ i ∈ Finset.range n, eVariationOn g (Set.Icc (u i) (u (i + 1))) := by
          rw [Finset.mul_sum]
      _ = ENNReal.ofReal M * eVariationOn g (Set.Icc (u 0) (u n)) := by
          rw [eVariationOn.sum' g hu]
      _ ≤ ENNReal.ofReal M * eVariationOn g (Set.Icc a b) := by
          gcongr
          exact eVariationOn.mono g (Set.Icc_subset_Icc (hus 0).1 (hus n).2)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2) hle

/-! #### Integration by parts, substitution, and reparametrization -/

/-- Integration by parts (product rule) for continuous bounded-variation paths on `[a, b]`. -/
theorem stieltjesIntegral_add_symm {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : IsContBVOn f a b) (hg : IsContBVOn g a b) :
    stieltjesIntegral f g a b + stieltjesIntegral g f a b = f b * g b - f a * g a := by
  let m (n : ℕ) : ℕ := max n 1
  let t (n k : ℕ) : ℝ := a + (k : ℝ) * (b - a) / (m n : ℝ)
  have hm_pos (n : ℕ) : (0 : ℝ) < (m n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right n 1))
  have hm_ne (n : ℕ) : (m n : ℝ) ≠ 0 := (hm_pos n).ne'
  have ht_mono (n : ℕ) : Monotone (t n) := fun i j hij ↦ by
    dsimp [t]; gcongr
  have ht_zero (n : ℕ) : t n 0 = a := by simp [t]
  have ht_end (n : ℕ) : t n (m n) = b := by
    dsimp [t]; rw [mul_div_cancel_left₀ _ (hm_ne n)]; ring
  have hmesh (n k : ℕ) (_ : k < m n) : t n (k + 1) - t n k ≤ (b - a) / (m n : ℝ) := by
    dsimp [t]; push_cast
    have hcalc : (a + ((k : ℝ) + 1) * (b - a) / (m n : ℝ)) -
        (a + (k : ℝ) * (b - a) / (m n : ℝ)) = (b - a) / (m n : ℝ) := by ring
    exact hcalc.le
  have hδ : Tendsto (fun n : ℕ ↦ (b - a) / (m n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun n ↦ Nat.le_max_left n 1) tendsto_id))
  have hS₁ : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (m n),
      f (t n k) * (g (t n (k + 1)) - g (t n k))) Filter.atTop
        (𝓝 (stieltjesIntegral f g a b)) :=
    tendsto_stieltjesSum_tagged hab hf.1 hg ht_mono ht_zero ht_end
      (fun n k _ ↦ ⟨le_rfl, ht_mono n (Nat.le_succ k)⟩) hmesh hδ
  have hS₂ : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (m n),
      g (t n (k + 1)) * (f (t n (k + 1)) - f (t n k))) Filter.atTop
        (𝓝 (stieltjesIntegral g f a b)) :=
    tendsto_stieltjesSum_tagged hab hg.1 hf ht_mono ht_zero ht_end
      (fun n k _ ↦ ⟨ht_mono n (Nat.le_succ k), le_rfl⟩) hmesh hδ
  have hsum_const (n : ℕ) :
      (∑ k ∈ Finset.range (m n), f (t n k) * (g (t n (k + 1)) - g (t n k))) +
        (∑ k ∈ Finset.range (m n), g (t n (k + 1)) * (f (t n (k + 1)) - f (t n k))) =
      f b * g b - f a * g a := by
    rw [← Finset.sum_add_distrib]
    have hterm : (fun k ↦ f (t n k) * (g (t n (k + 1)) - g (t n k)) +
        g (t n (k + 1)) * (f (t n (k + 1)) - f (t n k))) =
        (fun k ↦ f (t n (k + 1)) * g (t n (k + 1)) - f (t n k) * g (t n k)) := by
      ext k; ring
    rw [hterm, Finset.sum_range_sub (fun k ↦ f (t n k) * g (t n k)), ht_end, ht_zero]
  exact tendsto_nhds_unique ((hS₁.add hS₂).congr fun n ↦ hsum_const n) tendsto_const_nhds

/-- Substitution (associativity of Stieltjes differentials): integrating `f` against the indefinite
Stieltjes integral `H(t) = ∫_a^t h dg` equals integrating `f * h` against `g`. -/
theorem stieltjesIntegral_stieltjesIntegral {f h g H : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (hh : ContinuousOn h (Set.Icc a b))
    (hg : IsContBVOn g a b) (hH : ∀ t ∈ Set.Icc a b, H t = stieltjesIntegral h g a t) :
    stieltjesIntegral f H a b = stieltjesIntegral (fun t ↦ f t * h t) g a b := by
  have hH_bv : IsContBVOn H a b :=
    (isContBVOn_stieltjesIntegral hab hh hg).congr fun t ht ↦ (hH t ht).symm
  obtain ⟨Mf0, hMf0⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  set Mf : ℝ := max Mf0 0
  have hMf_nonneg : 0 ≤ Mf := le_max_right Mf0 0
  have hMf : ∀ x ∈ Set.Icc a b, |f x| ≤ Mf := fun x hx ↦ (hMf0 x hx).trans (le_max_left Mf0 0)
  let V : ℝ := (eVariationOn g (Set.Icc a b)).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  let t (n k : ℕ) : ℝ := a + (k : ℝ) * (b - a) / (n : ℝ)
  have hS₁ := tendsto_stieltjesSum_uniform hab hf hH_bv
  have hS₂ := tendsto_stieltjesSum_uniform hab (hf.mul hh) hg
  have hdiff : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n,
        f (t n k) * (H (t n (k + 1)) - H (t n k))) -
      (∑ k ∈ Finset.range n,
        (f (t n k) * h (t n k)) * (g (t n (k + 1)) - g (t n k)))) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := ε / (Mf * V + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hh) η hη
    filter_upwards [Filter.eventually_ge_atTop 1,
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (b - a) / (n : ℝ)) Filter.atTop (𝓝 0)).eventually
        (gt_mem_nhds hδ)] with n hn hmesh
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have ht_mono : Monotone (t n) := fun i j hij ↦ by
      dsimp [t]; gcongr
    have ht_cell (k : ℕ) (hk : k ≤ n) : t n k ∈ Set.Icc a b := by
      refine ⟨?_, ?_⟩
      · dsimp [t]; have : 0 ≤ (k : ℝ) * (b - a) / (n : ℝ) := by positivity [sub_nonneg.mpr hab]
        linarith
      · dsimp [t]
        have hk' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
        have hle : (k : ℝ) * (b - a) / (n : ℝ) ≤ b - a := by
          rw [div_le_iff₀ hn_pos]
          nlinarith [sub_nonneg.mpr hab]
        linarith
    rw [Real.dist_eq, sub_zero, ← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.range n,
          (f (t n k) * (H (t n (k + 1)) - H (t n k)) -
            (f (t n k) * h (t n k)) * (g (t n (k + 1)) - g (t n k)))|
        ≤ ∑ k ∈ Finset.range n,
            |f (t n k) * (H (t n (k + 1)) - H (t n k)) -
              (f (t n k) * h (t n k)) * (g (t n (k + 1)) - g (t n k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n,
            Mf * (η * (eVariationOn g (Set.Icc (t n k) (t n (k + 1)))).toReal) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' : k < n := Finset.mem_range.mp hk
          have htk_le : t n k ≤ t n (k + 1) := ht_mono (Nat.le_succ k)
          have hsub_H : H (t n (k + 1)) - H (t n k) =
              stieltjesIntegral h g (t n k) (t n (k + 1)) := by
            rw [hH _ (ht_cell (k + 1) hk'), hH _ (ht_cell k hk'.le)]
            linarith [stieltjesIntegral_add_adjacent (ht_cell k hk'.le).1 htk_le
              (hh.mono (Set.Icc_subset_Icc_right (ht_cell (k + 1) hk').2))
              (hg.mono le_rfl (ht_cell (k + 1) hk').2)]
          have hsub_int : stieltjesIntegral h g (t n k) (t n (k + 1)) -
              h (t n k) * (g (t n (k + 1)) - g (t n k)) =
              stieltjesIntegral (fun x ↦ h x - h (t n k)) g (t n k) (t n (k + 1)) := by
            rw [← stieltjesIntegral_const_left (h (t n k)) htk_le
              (hg.mono (ht_cell k hk'.le).1 (ht_cell (k + 1) hk').2),
              ← stieltjesIntegral_sub_left
                (hh.mono (Set.Icc_subset_Icc (ht_cell k hk'.le).1 (ht_cell (k + 1) hk').2))
                continuousOn_const]
          have hrew : f (t n k) * (H (t n (k + 1)) - H (t n k)) -
              (f (t n k) * h (t n k)) * (g (t n (k + 1)) - g (t n k)) =
              f (t n k) * stieltjesIntegral (fun x ↦ h x - h (t n k)) g (t n k) (t n (k + 1)) := by
            rw [hsub_H, ← hsub_int]; ring
          rw [hrew, abs_mul]
          refine mul_le_mul (hMf _ (ht_cell k hk'.le)) ?_ (abs_nonneg _) hMf_nonneg
          refine abs_stieltjesIntegral_le htk_le
            (hg.mono (ht_cell k hk'.le).1 (ht_cell (k + 1) hk').2) fun x hx ↦ ?_
          rw [← Real.dist_eq]
          refine (hunif x (Set.Icc_subset_Icc (ht_cell k hk'.le).1 (ht_cell (k + 1) hk').2 hx)
            (t n k) (ht_cell k hk'.le) ?_).le
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          have hstep : t n (k + 1) - t n k = (b - a) / (n : ℝ) := by
            dsimp [t]; push_cast; ring
          linarith [hx.2]
      _ = Mf * η * V := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
          congr 1
          have hsum_var :
              (∑ k ∈ Finset.range n, (eVariationOn g (Set.Icc (t n k) (t n (k + 1)))).toReal) =
                (eVariationOn g (Set.Icc (t n 0) (t n n))).toReal := by
            rw [← ENNReal.toReal_sum fun k _ ↦
              (hg.mono (ht_cell k (Nat.le_of_lt (Finset.mem_range.mp ‹_›))).1
                (ht_cell (k + 1) (Finset.mem_range.mp ‹_›)).2).2,
              eVariationOn.sum' g ht_mono]
          have ht0 : t n 0 = a := by simp [t]
          have htn : t n n = b := by dsimp [t]; rw [mul_div_cancel_left₀ _ hn_ne]; ring
          rw [hsum_var, ht0, htn]
      _ < ε := by
          dsimp [η]
          rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have hadd :
      (fun n : ℕ ↦ ∑ k ∈ Finset.range n, f (t n k) * (H (t n (k + 1)) - H (t n k))) =
      fun n : ℕ ↦
        ((∑ k ∈ Finset.range n, f (t n k) * (H (t n (k + 1)) - H (t n k))) -
          (∑ k ∈ Finset.range n, (f (t n k) * h (t n k)) * (g (t n (k + 1)) - g (t n k)))) +
        (∑ k ∈ Finset.range n, (f (t n k) * h (t n k)) * (g (t n (k + 1)) - g (t n k))) := by
    ext n; ring
  have hS₁' : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
      f (t n k) * (H (t n (k + 1)) - H (t n k))) Filter.atTop
        (𝓝 (stieltjesIntegral (fun t ↦ f t * h t) g a b)) := by
    rw [hadd]
    have hsum_lim := hdiff.add hS₂
    rw [zero_add] at hsum_lim
    exact hsum_lim
  exact tendsto_nhds_unique hS₁ hS₁'

/-- Invariance of the Riemann–Stieltjes integral under continuous monotone reparametrization. -/
theorem stieltjesIntegral_comp_monotoneOn {f g φ : ℝ → ℝ} {a b c d : ℝ}
    (hcd : c ≤ d) (hφ_cont : ContinuousOn φ (Set.Icc c d))
    (hφ_mono : MonotoneOn φ (Set.Icc c d)) (hφc : φ c = a) (hφd : φ d = b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : IsContBVOn g a b) :
    stieltjesIntegral (f ∘ φ) (g ∘ φ) c d = stieltjesIntegral f g a b := by
  have hab : a ≤ b := by
    rw [← hφc, ← hφd]
    exact hφ_mono (Set.left_mem_Icc.mpr hcd) (Set.right_mem_Icc.mpr hcd) hcd
  have hφ_maps : Set.MapsTo φ (Set.Icc c d) (Set.Icc a b) := fun s hs ↦
    ⟨hφc ▸ hφ_mono (Set.left_mem_Icc.mpr hcd) hs hs.1,
      hφd ▸ hφ_mono hs (Set.right_mem_Icc.mpr hcd) hs.2⟩
  have hS_left := tendsto_stieltjesSum_uniform hcd (hf.comp hφ_cont hφ_maps)
    (hg.comp_monotoneOn hφ_cont hφ_mono hφ_maps)
  let m (n : ℕ) : ℕ := max n 1
  let s (n k : ℕ) : ℝ := c + ((min k (m n) : ℕ) : ℝ) * (d - c) / (m n : ℝ)
  let τ (n k : ℕ) : ℝ := φ (s n k)
  have hm_pos (n : ℕ) : (0 : ℝ) < (m n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right n 1))
  have hm_ne (n : ℕ) : (m n : ℝ) ≠ 0 := (hm_pos n).ne'
  have hs_mono (n : ℕ) : Monotone (s n) := fun i j hij ↦ by
    dsimp [s]
    gcongr
  have hs_cell (n k : ℕ) : s n k ∈ Set.Icc c d := by
    refine ⟨?_, ?_⟩
    · dsimp [s]
      have : 0 ≤ ((min k (m n) : ℕ) : ℝ) * (d - c) / (m n : ℝ) := by
        positivity [sub_nonneg.mpr hcd]
      linarith
    · dsimp [s]
      have hk' : ((min k (m n) : ℕ) : ℝ) ≤ (m n : ℝ) :=
        Nat.cast_le.mpr (Nat.min_le_right k (m n))
      have hle : ((min k (m n) : ℕ) : ℝ) * (d - c) / (m n : ℝ) ≤ d - c := by
        rw [div_le_iff₀ (hm_pos n)]
        nlinarith [sub_nonneg.mpr hcd]
      linarith
  have hτ_mono (n : ℕ) : Monotone (τ n) := fun i j hij ↦
    hφ_mono (hs_cell n i) (hs_cell n j) (hs_mono n hij)
  have hτ_zero (n : ℕ) : τ n 0 = a := by simp [τ, s, hφc]
  have hτ_end (n : ℕ) : τ n (m n) = b := by
    have hsm : s n (m n) = d := by
      dsimp [s]; rw [Nat.min_self, mul_div_cancel_left₀ _ (hm_ne n)]; ring
    simp [τ, hsm, hφd]
  let δ (n : ℕ) : ℝ := ⨆ k : Fin (m n), (τ n (k + 1) - τ n k)
  have hmesh (n k : ℕ) (hk : k < m n) : τ n (k + 1) - τ n k ≤ δ n :=
    le_ciSup (f := fun j : Fin (m n) ↦ τ n (j + 1) - τ n j)
      (Set.toFinite _).bddAbove ⟨k, hk⟩
  have hδ : Tendsto δ Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont) (ε / 2) (half_pos hε)
    filter_upwards [(tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun n ↦ Nat.le_max_left n 1) tendsto_id)) :
      Tendsto (fun n : ℕ ↦ (d - c) / (m n : ℝ)) Filter.atTop (𝓝 0)).eventually
      (gt_mem_nhds hη)] with n hn
    have hδ_nonneg : 0 ≤ δ n := by
      have hk0 : 0 < m n := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right n 1)
      exact (sub_nonneg.mpr (hτ_mono n (Nat.le_succ 0))).trans (hmesh n 0 hk0)
    have hδ_le : δ n ≤ ε / 2 := by
      have : Nonempty (Fin (m n)) :=
        ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right n 1)⟩⟩
      refine ciSup_le fun ⟨k, hk⟩ ↦ ?_
      have hdist : dist (s n (k + 1)) (s n k) < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hs_mono n (Nat.le_succ k)))]
        have hstep : s n (k + 1) - s n k = (d - c) / (m n : ℝ) := by
          dsimp [s]
          rw [Nat.min_eq_left hk, Nat.min_eq_left hk.le]
          push_cast
          ring
        linarith
      have hφ_dist := hunif (s n (k + 1)) (hs_cell n (k + 1)) (s n k) (hs_cell n k) hdist
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτ_mono n (Nat.le_succ k)))] at hφ_dist
      exact hφ_dist.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ_nonneg]
    linarith
  have hS_right := tendsto_stieltjesSum_tagged hab hf hg hτ_mono hτ_zero hτ_end
    (fun n k _ ↦ ⟨le_rfl, hτ_mono n (Nat.le_succ k)⟩) hmesh hδ
  have hS_left' : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (m n),
      f (τ n k) * (g (τ n (k + 1)) - g (τ n k))) Filter.atTop
        (𝓝 (stieltjesIntegral (f ∘ φ) (g ∘ φ) c d)) := by
    refine hS_left.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hmn : m n = n := Nat.max_eq_left hn
    refine Finset.sum_congr (by rw [hmn]) fun k hk ↦ ?_
    have hk' : k < n := by rw [← hmn]; exact Finset.mem_range.mp hk
    have hsk : s n k = c + (k : ℝ) * (d - c) / (n : ℝ) := by
      dsimp [s]; rw [hmn, Nat.min_eq_left hk'.le]
    have hsk1 : s n (k + 1) = c + ((k + 1 : ℕ) : ℝ) * (d - c) / (n : ℝ) := by
      dsimp [s]; rw [hmn, Nat.min_eq_left hk']
    simp [τ, hsk, hsk1]
  exact tendsto_nhds_unique hS_left' hS_right

end Papers.arxiv_2609_12283
