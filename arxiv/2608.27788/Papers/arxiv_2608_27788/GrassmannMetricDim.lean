module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Vazquez, "Default-Distance
   Entropy and Metric Dimension in Finite Geometries", arXiv:2608.27788,
   https://arxiv.org/abs/2608.27788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GrassmannGraph
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2608_27788.EntropyCodes
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection

/-!
# Metric Dimension of Grassmann Graphs

This module formalizes the Grassmann graph metric dimension bounds and asymptotics from
Maximiliano Vazquez, *Default-Distance Entropy and Metric Dimension in Finite Geometries*
(`arXiv:2608.27788`), under standard Lean axioms:

1. **Coordinate Grassmann graphs and vertex transitivity**:
   `grassmannSubspaces`, `grassmannGraphFin`, and `isVertexTransitive_grassmannGraph`, showing via
   complementary subspace decompositions and `LinearEquiv.grassmannGraphIso` that the general
   linear group acts transitively on `k`-dimensional subspaces of any finite-dimensional vector
   space over a division ring.
2. **Bailey--Meagher point--subspace incidence upper bound**:
   `metricDim_grassmannGraph_le_qBinom_one` and `grassmann_metricDim_le_qBinom_one`, proving
   `(SimpleGraph.grassmannGraph F V k).metricDim ≤ qBinom (Fintype.card F) (Module.finrank F V) 1`
   for all `k : ℕ` by extracting a spanning landmark set in the real space of line-incidence
   indicators, together with the asymptotic expansion `tendsto_qBinom_one_div_pow` and
   `grassmann_qBinom_one_asymptotic`.
3. **Intersection union bound and default-distance entropy on Grassmannians**:
   `prob_line_le_uniform_grassmann`, `prob_nontrivial_inf_grassmann_le`,
   `grassmannUnionDelta`, `grassmannConstC`, `tendsto_grassmannUnionDelta_mul_pow`,
   `shannonEntropyBaseTwo_dist_grassmann_pos`, `shannonEntropyBaseTwo_dist_grassmann_le`, and
   `logb_card_grassmann_bounds`.
4. **Main asymptotic theorem for Grassmann graphs**:
   `grassmann_metricDim_lower_asymptotic`, `grassmann_metricDim_eventually_ge`,
   `grassmann_metricDim_isTheta`, and the combined `thm_grassmann`, together with concrete
   non-vacuity witnesses over `ZMod 2`.

## Source correspondence

* `default_distance.tex`:
  * : `grassmannSubspaces`, `grassmannGraphFin`,
    `isVertexTransitive_grassmannGraph`, `metricDim_grassmannGraph_le_qBinom_one`,
    `grassmann_metricDim_le_qBinom_one`, `tendsto_qBinom_one_div_pow`,
    `grassmann_qBinom_one_asymptotic`, `prob_line_le_uniform_grassmann`,
    `prob_nontrivial_inf_grassmann_le`, `tendsto_grassmannUnionDelta_mul_pow`,
    `shannonEntropyBaseTwo_dist_grassmann_pos`, `grassmann_metricDim_lower_asymptotic`,
    `grassmann_metricDim_eventually_ge`, `grassmann_metricDim_isTheta`, `thm_grassmann`.
-/

public section

namespace Papers.arxiv_2608_27788

open scoped BigOperators
open Filter MeasureTheory ProbabilityTheory Asymptotics

/-! ### Grassmann graph on `Fin n → F` and vertex transitivity -/

section VertexTransitivity

/-- Vertex set `Gr_F(V, k)` of `k`-dimensional subspaces of `V`. -/
abbrev grassmannSubspaces (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]
    (k : ℕ) : Type _ :=
  {W : Submodule F V // Module.finrank F W = k}

/-- Definitional expansion of `grassmannSubspaces`. -/
theorem grassmannSubspaces_def (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]
    (k : ℕ) :
    grassmannSubspaces F V k = {W : Submodule F V // Module.finrank F W = k} := by rfl

/-- Grassmann graph `G_q(n, k)` on `k`-dimensional subspaces of `Fin n → F`. -/
abbrev grassmannGraphFin (F : Type*) [Field F] (n k : ℕ) :
    SimpleGraph (grassmannSubspaces F (Fin n → F) k) :=
  SimpleGraph.grassmannGraph F (Fin n → F) k

/-- Definitional expansion of `grassmannGraphFin`. -/
theorem grassmannGraphFin_def (F : Type*) [Field F] (n k : ℕ) :
    grassmannGraphFin F n k = SimpleGraph.grassmannGraph F (Fin n → F) k := by rfl

private lemma exists_linearEquiv_map_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {W₁ W₂ : Submodule F V}
    (hdim : Module.finrank F W₁ = Module.finrank F W₂) :
    ∃ e : V ≃ₗ[F] V, W₁.map e.toLinearMap = W₂ := by
  obtain ⟨C₁, hC₁⟩ := W₁.exists_isCompl
  obtain ⟨C₂, hC₂⟩ := W₂.exists_isCompl
  have hsum₁ := Submodule.finrank_add_eq_of_isCompl hC₁
  have hsum₂ := Submodule.finrank_add_eq_of_isCompl hC₂
  let eW : W₁ ≃ₗ[F] W₂ := LinearEquiv.ofFinrankEq W₁ W₂ hdim
  let eC : C₁ ≃ₗ[F] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ (by omega)
  let e : V ≃ₗ[F] V :=
    (Submodule.prodEquivOfIsCompl W₁ C₁ hC₁).symm.trans
      ((eW.prodCongr eC).trans (Submodule.prodEquivOfIsCompl W₂ C₂ hC₂))
  refine ⟨e, Submodule.ext fun y ↦ ?_⟩
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    simp [e, Submodule.prodEquivOfIsCompl_symm_apply_left W₁ C₁ hC₁ ⟨x, hx⟩]
  · let x : W₁ := eW.symm ⟨y, hy⟩
    exact ⟨x.1, x.2, by simp [e, x, Submodule.prodEquivOfIsCompl_symm_apply_left W₁ C₁ hC₁ x]⟩

/-- For any finite-dimensional vector space `V` over a division ring `F` and any `k : ℕ`, the
Grassmann graph `SimpleGraph.grassmannGraph F V k` is vertex-transitive. -/
theorem isVertexTransitive_grassmannGraph (F V : Type*) [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (k : ℕ) :
    (SimpleGraph.grassmannGraph F V k).IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro W₁ W₂
  obtain ⟨e, he⟩ := exists_linearEquiv_map_eq (W₁.2.trans W₂.2.symm)
  exact ⟨e.grassmannGraphIso k, Subtype.ext ((e.grassmannGraphIso_apply_val k W₁).trans he)⟩

/-- Coordinate Grassmann graphs `grassmannGraphFin F n k` are vertex-transitive. -/
theorem isVertexTransitive_grassmannGraphFin (F : Type*) [Field F] (n k : ℕ) :
    (grassmannGraphFin F n k).IsVertexTransitive :=
  isVertexTransitive_grassmannGraph F (Fin n → F) k

end VertexTransitivity

/-! ### Bailey--Meagher point--subspace incidence upper bound and `[n; 1]_q` asymptotic -/

section UpperBound

private lemma metricDim_eq_zero_of_subsingleton {α : Type*} [Subsingleton α]
    (G : SimpleGraph α) : G.metricDim = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hgen : G.IsMetricGenerator ((∅ : Finset α) : Set α) := fun x y hne ↦
    False.elim (hne (Subsingleton.elim x y))
  simpa using SimpleGraph.metricDim_le_of_isMetricGenerator hgen

private lemma line_indicator_dot {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k : ℕ}
    [Fintype {L : Submodule F V // Module.finrank F L = 1}]
    [DecidableRel (· ≤ · : Submodule F V → Submodule F V → Prop)]
    (U W : {W : Submodule F V // Module.finrank F W = k}) :
    (∑ L : {L : Submodule F V // Module.finrank F L = 1},
        (if L.1 ≤ U.1 then (1 : ℝ) else 0) * (if L.1 ≤ W.1 then (1 : ℝ) else 0)) =
      (qBinom (Fintype.card F) (k - (SimpleGraph.grassmannGraph F V k).dist U W) 1 : ℝ) := by
  have hterm : ∀ L : {L : Submodule F V // Module.finrank F L = 1},
      (if L.1 ≤ U.1 then (1 : ℝ) else 0) * (if L.1 ≤ W.1 then (1 : ℝ) else 0) =
        if L.1 ≤ U.1 ⊓ W.1 then 1 else 0 := by
    intro L; by_cases hU : L.1 ≤ U.1 <;> by_cases hW : L.1 ≤ W.1 <;> simp [hU, hW]
  simp_rw [hterm, Finset.sum_boole]
  have hcard :
      (Finset.univ.filter
          (fun L : {L : Submodule F V // Module.finrank F L = 1} ↦ L.1 ≤ U.1 ⊓ W.1)).card =
        Nat.card {L : Submodule F V // L ≤ U.1 ⊓ W.1 ∧ Module.finrank F L = 1} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hle : Module.finrank F ↥(U.1 ⊓ W.1) ≤ k :=
    (Submodule.finrank_mono inf_le_left).trans_eq U.2
  have hdist : k - (SimpleGraph.grassmannGraph F V k).dist U W =
      Module.finrank F ↥(U.1 ⊓ W.1) := by rw [SimpleGraph.dist_grassmannGraph]; omega
  rw [hcard, Submodule.natCard_le_and_finrank_eq (U.1 ⊓ W.1) 1, Nat.card_eq_fintype_card, hdist,
    qBinom_natCast]

/-- **Bailey--Meagher point--subspace incidence upper bound**: for any finite-dimensional vector
space `V` over a finite field `F` and any `k : ℕ`, the metric dimension of
`SimpleGraph.grassmannGraph F V k` is at most the number of `1`-dimensional subspaces
`qBinom (Fintype.card F) (Module.finrank F V) 1`. -/
theorem metricDim_grassmannGraph_le_qBinom_one (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k : ℕ) :
    (SimpleGraph.grassmannGraph F V k).metricDim ≤
      qBinom (Fintype.card F) (Module.finrank F V) 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have : Subsingleton {W : Submodule F V // Module.finrank F W = 0} :=
      ⟨fun W₁ W₂ ↦ Subtype.ext <|
        (Submodule.finrank_eq_zero.mp W₁.2).trans (Submodule.finrank_eq_zero.mp W₂.2).symm⟩
    rw [metricDim_eq_zero_of_subsingleton]; exact Nat.zero_le _
  · by_cases hkn : k ≤ Module.finrank F V
    · classical
      have : Finite V := Module.finite_of_finite F
      let _ : Fintype V := Fintype.ofFinite V
      let L₀ := {L : Submodule F V // Module.finrank F L = 1}
      let W₀ := {W : Submodule F V // Module.finrank F W = k}
      let G := SimpleGraph.grassmannGraph F V k
      let χ : W₀ → (L₀ → ℝ) := fun W L ↦ if L.1 ≤ W.1 then 1 else 0
      obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (Set.range χ)
      have hb_fin : b.Finite := (Set.finite_range χ).subset hb_sub
      let _ : Fintype b := hb_fin.fintype
      let g : b → W₀ := fun x ↦ (hb_sub x.2).choose
      have hg : ∀ x : b, χ (g x) = x.1 := fun x ↦ (hb_sub x.2).choose_spec
      let S₀ : Finset W₀ := Finset.univ.image g
      have hcard_L₀ : Fintype.card L₀ = qBinom (Fintype.card F) (Module.finrank F V) 1 := by
        rw [← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq 1, Nat.card_eq_fintype_card]
      have hcard_b : Fintype.card b ≤ Fintype.card L₀ := by
        have hb_eq : Module.finrank ℝ (Submodule.span ℝ b) = Fintype.card b := by
          rw [finrank_span_set_eq_card hb_li, Set.toFinset_card]
        have hle_top := Submodule.finrank_le (Submodule.span ℝ b)
        rwa [hb_eq, Module.finrank_pi] at hle_top
      have hcard_S₀ : S₀.card ≤ qBinom (Fintype.card F) (Module.finrank F V) 1 :=
        Finset.card_image_le.trans ((Finset.card_univ.trans_le hcard_b).trans_eq hcard_L₀)
      refine (SimpleGraph.metricDim_le_of_isMetricGenerator (S := S₀) ?_).trans hcard_S₀
      rw [(SimpleGraph.connected_grassmannGraph hkn).isMetricGenerator_iff_dist]
      intro W₁ W₂ hne
      by_contra hall; push Not at hall
      let φ : (L₀ → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun f ↦ ∑ L : L₀, f L * (χ W₁ L - χ W₂ L)
          map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
              ← Finset.mul_sum] }
      have hb_ker : b ⊆ LinearMap.ker φ := by
        intro v hv
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        have hdist_eq : G.dist (g ⟨v, hv⟩) W₁ = G.dist (g ⟨v, hv⟩) W₂ :=
          hall _ (Finset.mem_image_of_mem g (Finset.mem_univ _))
        have hv_eq : v = χ (g ⟨v, hv⟩) := (hg ⟨v, hv⟩).symm
        change ∑ L : L₀, v L * (χ W₁ L - χ W₂ L) = 0
        rw [hv_eq]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h₁ := line_indicator_dot (g ⟨v, hv⟩) W₁
        have h₂ := line_indicator_dot (g ⟨v, hv⟩) W₂
        change (∑ L : L₀, χ (g ⟨v, hv⟩) L * χ W₁ L) - (∑ L : L₀, χ (g ⟨v, hv⟩) L * χ W₂ L) = 0
        rw [h₁, h₂, hdist_eq, sub_self]
      have hspan_ker : Submodule.span ℝ (Set.range χ) ≤ LinearMap.ker φ := by
        rw [← hb_span, Submodule.span_le]; exact hb_ker
      have hzero : ∑ L : L₀, (χ W₁ L - χ W₂ L) * (χ W₁ L - χ W₂ L) = 0 :=
        (LinearMap.ker φ).sub_mem (hspan_ker (Submodule.subset_span ⟨W₁, rfl⟩))
          (hspan_ker (Submodule.subset_span ⟨W₂, rfl⟩))
      have hχ_eq : ∀ L : L₀, χ W₁ L = χ W₂ L := fun L ↦
        sub_eq_zero.mp <| mul_self_eq_zero.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ mul_self_nonneg _).mp hzero L
            (Finset.mem_univ L)
      apply hne; apply Subtype.ext; ext v
      by_cases hv : v = 0
      · subst hv; simp
      · have hLv := hχ_eq ⟨F ∙ v, finrank_span_singleton hv⟩
        dsimp only [χ] at hLv
        rw [← Submodule.span_singleton_le_iff_mem, ← Submodule.span_singleton_le_iff_mem]
        by_cases h1 : (F ∙ v) ≤ W₁.1 <;> by_cases h2 : (F ∙ v) ≤ W₂.1
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte] at hLv; norm_num at hLv
        · simp only [h1, h2, ↓reduceIte] at hLv; norm_num at hLv
        · simp [h1, h2]
    · have : Subsingleton {W : Submodule F V // Module.finrank F W = k} :=
        ⟨fun W _ ↦ False.elim (hkn (W.2 ▸ Submodule.finrank_le W.1))⟩
      rw [metricDim_eq_zero_of_subsingleton]; exact Nat.zero_le _

/-- Coordinate specialization of the Bailey--Meagher upper bound:
`(grassmannGraphFin F n k).metricDim ≤ qBinom (Fintype.card F) n 1` for all `n, k : ℕ`. -/
theorem grassmann_metricDim_le_qBinom_one (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    (grassmannGraphFin F n k).metricDim ≤ qBinom (Fintype.card F) n 1 := by
  simpa [grassmannGraphFin_def, Module.finrank_fin_fun] using
    metricDim_grassmannGraph_le_qBinom_one F (Fin n → F) k

private lemma natCast_qBinom_one_eq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (qBinom q n 1 : ℝ) = ((q : ℝ) ^ n - 1) / ((q : ℝ) - 1) := by
  have hmul : (qBinom q n 1 * (q - 1) : ℕ) = q ^ n - 1 := qBinom_one_right_mul_sub_one q n
  have hq1 : 1 ≤ q := by omega
  have hqn1 : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
  have hcast : (qBinom q n 1 : ℝ) * ((q : ℝ) - 1) = (q : ℝ) ^ n - 1 := by
    have h := congrArg (Nat.cast (R := ℝ)) hmul
    rwa [Nat.cast_mul, qBinom_natCast, Nat.cast_sub hq1, Nat.cast_sub hqn1, Nat.cast_pow,
      Nat.cast_one] at h
  have hqne : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  exact eq_div_of_mul_eq hqne hcast

/-- For any integer `q ≥ 2`, `(qBinom q n 1 : ℝ) / q^n → 1 / (q - 1)` as `n → ∞`. -/
theorem tendsto_qBinom_one_div_pow {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ ↦ (qBinom q n 1 : ℝ) / (q : ℝ) ^ n) atTop (nhds (1 / ((q : ℝ) - 1))) := by
  have hq_gt : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans hq_gt
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq_gt.ne'
  have hrew : (fun n : ℕ ↦ (qBinom q n 1 : ℝ) / (q : ℝ) ^ n) =
      fun n : ℕ ↦ (1 - ((q : ℝ)⁻¹) ^ n) / ((q : ℝ) - 1) := by
    funext n; rw [natCast_qBinom_one_eq hq n, inv_pow]
    have hpow_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq_pos.ne'
    field_simp
  rw [hrew]
  have hpow0 : Tendsto (fun n : ℕ ↦ ((q : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le) (inv_lt_one_of_one_lt₀ hq_gt)
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).div_const ((q : ℝ) - 1)
  rwa [sub_zero] at hlim

/-- Over any finite field `F`, `(qBinom (Fintype.card F) n 1 : ℝ) / (Fintype.card F : ℝ)^n`
converges to `1 / (Fintype.card F - 1)` as `n → ∞`. -/
theorem grassmann_qBinom_one_asymptotic (F : Type*) [Field F] [Fintype F] :
    Tendsto (fun n : ℕ ↦ (qBinom (Fintype.card F) n 1 : ℝ) / (Fintype.card F : ℝ) ^ n)
      atTop (nhds (1 / ((Fintype.card F : ℝ) - 1))) :=
  tendsto_qBinom_one_div_pow Fintype.one_lt_card

/-- Explicit `o(1)` decomposition `qBinom q n 1 = (1 / (q - 1) + o(1)) q^n` over any finite field
`F` (`q = Fintype.card F`). -/
theorem grassmann_qBinom_one_littleO (F : Type*) [Field F] [Fintype F] :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ n : ℕ, (qBinom (Fintype.card F) n 1 : ℝ) =
        (1 / ((Fintype.card F : ℝ) - 1) + o n) * (Fintype.card F : ℝ) ^ n := by
  have hq_pos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  refine ⟨fun n ↦ (qBinom (Fintype.card F) n 1 : ℝ) / (Fintype.card F : ℝ) ^ n -
      1 / ((Fintype.card F : ℝ) - 1), ?_, fun n ↦ ?_⟩
  · have hlim := (grassmann_qBinom_one_asymptotic F).sub
      (tendsto_const_nhds (x := 1 / ((Fintype.card F : ℝ) - 1)))
    rwa [sub_self] at hlim
  · have hpow_ne : (Fintype.card F : ℝ) ^ n ≠ 0 := pow_ne_zero n hq_pos.ne'
    field_simp; ring

end UpperBound

/-! ### Intersection union bound and distance-entropy estimates on Grassmannians -/

section IntersectionAndEntropy

/-- Union-bound upper estimate `δ_n = [k; 1]_q (q^k - 1) / (q^n - 1)` on the probability that a
uniform `k`-dimensional subspace meets a fixed `k`-dimensional subspace nontrivially. -/
noncomputable def grassmannUnionDelta (q n k : ℕ) : ℝ :=
  (qBinom q k 1 : ℝ) * ((q : ℝ) ^ k - 1) / ((q : ℝ) ^ n - 1)

/-- Definitional expansion of `grassmannUnionDelta`. -/
theorem grassmannUnionDelta_def (q n k : ℕ) :
    grassmannUnionDelta q n k =
      (qBinom q k 1 : ℝ) * ((q : ℝ) ^ k - 1) / ((q : ℝ) ^ n - 1) := by rfl

/-- Leading asymptotic constant `C_{q, k} = (q^k - 1)^2 / (q - 1)` in
`grassmannUnionDelta q n k = (C_{q, k} + o(1)) q^{-n}`. -/
noncomputable def grassmannConstC (q k : ℕ) : ℝ :=
  ((q : ℝ) ^ k - 1) ^ 2 / ((q : ℝ) - 1)

/-- Definitional expansion of `grassmannConstC`. -/
theorem grassmannConstC_def (q k : ℕ) :
    grassmannConstC q k = ((q : ℝ) ^ k - 1) ^ 2 / ((q : ℝ) - 1) := by rfl

/-- For `2 ≤ q` and `1 ≤ k`, `grassmannConstC q k` is strictly positive. -/
theorem grassmannConstC_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    0 < grassmannConstC q k := by
  rw [grassmannConstC_def]
  have hq_gt : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqk_gt : (1 : ℝ) < (q : ℝ) ^ k := one_lt_pow₀ hq_gt (by omega)
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hqk_gt)) (sub_pos.mpr hq_gt)

/-- Closed-form rewrite `grassmannUnionDelta q n k = grassmannConstC q k / (q^n - 1)` for
`2 ≤ q`. -/
theorem grassmannUnionDelta_eq_div {q : ℕ} (hq : 2 ≤ q) (n k : ℕ) :
    grassmannUnionDelta q n k = grassmannConstC q k / ((q : ℝ) ^ n - 1) := by
  rw [grassmannUnionDelta_def, grassmannConstC_def, natCast_qBinom_one_eq hq k]
  ring

/-- For `2 ≤ q` and any `k : ℕ`, `grassmannUnionDelta q n k * q^n → grassmannConstC q k` as
`n → ∞`. -/
theorem tendsto_grassmannUnionDelta_mul_pow {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ grassmannUnionDelta q n k * (q : ℝ) ^ n)
      atTop (nhds (grassmannConstC q k)) := by
  have hq_gt : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans hq_gt
  have hpow0 : Tendsto (fun n : ℕ ↦ ((q : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le) (inv_lt_one_of_one_lt₀ hq_gt)
  have hden : Tendsto (fun n : ℕ ↦ 1 - ((q : ℝ)⁻¹) ^ n) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hpow0
    rwa [sub_zero] at h
  have hlim : Tendsto (fun n : ℕ ↦ grassmannConstC q k / (1 - ((q : ℝ)⁻¹) ^ n))
      atTop (nhds (grassmannConstC q k)) := by
    have h := Filter.Tendsto.div (tendsto_const_nhds (x := grassmannConstC q k)) hden one_ne_zero
    rwa [div_one] at h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [grassmannUnionDelta_eq_div hq n k, inv_pow]
  have hpow_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq_pos.ne'
  have hqn_gt : (1 : ℝ) < (q : ℝ) ^ n := one_lt_pow₀ hq_gt (by omega)
  have h1 : (q : ℝ) ^ n - 1 ≠ 0 := sub_ne_zero.mpr hqn_gt.ne'
  have h2 : 1 - ((q : ℝ) ^ n)⁻¹ ≠ 0 := by
    intro h0
    have : ((q : ℝ) ^ n)⁻¹ = 1 := by linarith
    have : (q : ℝ) ^ n = 1 := inv_eq_one.mp this
    linarith
  field_simp

/-- Absorption identity `[n; k]_q = ((q^n - 1) / (q^k - 1)) [n - 1; k - 1]_q` for `2 ≤ q` and
`1 ≤ k ≤ n`. -/
theorem qBinom_eq_div_mul_pred {q n k : ℕ} (hq : 2 ≤ q) (hk₁ : 1 ≤ k) (hkn : k ≤ n) :
    (qBinom q n k : ℝ) =
      ((q : ℝ) ^ n - 1) / ((q : ℝ) ^ k - 1) * (qBinom q (n - 1) (k - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hrm : r ≤ m := by omega
  have hq_gt : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  simp only [Nat.add_sub_cancel]
  rw [qBinom_eq_prod_div_prod hq_gt hkn, qBinom_eq_prod_div_prod hq_gt hrm,
    Finset.prod_range_succ' (fun j ↦ ((q : ℝ) ^ (m + 1 - j) - 1)) r,
    Finset.prod_range_succ (fun j ↦ ((q : ℝ) ^ (j + 1) - 1)) r]
  simp only [Nat.sub_zero, Nat.add_sub_add_right]
  have hden_ne : (∏ x ∈ Finset.range r, ((q : ℝ) ^ (x + 1) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      sub_ne_zero.mpr (one_lt_pow₀ hq_gt (Nat.succ_ne_zero j)).ne'
  have hqr_ne : (q : ℝ) ^ (r + 1) - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hq_gt (Nat.succ_ne_zero r)).ne'
  field_simp

/-- Under the uniform probability measure on the Grassmannian of `k`-dimensional subspaces of `V`
(`1 ≤ k ≤ finrank F V`), any fixed `1`-dimensional subspace `L ≤ V` is contained in a random
`k`-subspace `X` with probability
`qBinom q (n - 1) (k - 1) / qBinom q n k = (q^k - 1) / (q^n - 1)`. -/
theorem prob_line_le_uniform_grassmann {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ}
    (hk₁ : 1 ≤ k) (hkn : k ≤ Module.finrank F V)
    [Fintype (grassmannSubspaces F V k)] [Nonempty (grassmannSubspaces F V k)]
    [MeasurableSpace (grassmannSubspaces F V k)]
    [DiscreteMeasurableSpace (grassmannSubspaces F V k)]
    {L : Submodule F V} (hL : Module.finrank F L = 1) :
    (uniformMeasure (grassmannSubspaces F V k)).real {X | L ≤ X.1} =
        (qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) : ℝ) /
          (qBinom (Fintype.card F) (Module.finrank F V) k : ℝ) ∧
      (uniformMeasure (grassmannSubspaces F V k)).real {X | L ≤ X.1} =
        ((Fintype.card F : ℝ) ^ k - 1) /
          ((Fintype.card F : ℝ) ^ Module.finrank F V - 1) := by
  classical
  let V₀ := grassmannSubspaces F V k
  have hcard_V₀ : Fintype.card V₀ = qBinom (Fintype.card F) (Module.finrank F V) k := by
    rw [← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq k, Nat.card_eq_fintype_card]
  have hcard_num :
      (Finset.univ.filter (fun X : V₀ ↦ X ∈ {X : V₀ | L ≤ X.1})).card =
        qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    let e : {X : V₀ // X ∈ {X : V₀ | L ≤ X.1}} ≃
        {b : Submodule F V //
          L ≤ b ∧ b ≤ (⊤ : Submodule F V) ∧ Module.finrank F b = Module.finrank F L + (k - 1)} :=
      { toFun := fun X ↦ ⟨X.1.1, X.2, le_top, by rw [X.1.2, hL]; omega⟩
        invFun := fun b ↦ ⟨⟨b.1, by rw [b.2.2.2, hL]; omega⟩, b.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq (le_top : L ≤ ⊤) (k - 1),
      finrank_top, hL, Nat.card_eq_fintype_card]
  have hprob₁ :
      (uniformMeasure V₀).real {X : V₀ | L ≤ X.1} =
        (qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) : ℝ) /
          (qBinom (Fintype.card F) (Module.finrank F V) k : ℝ) := by
    rw [uniformMeasure_real_set, hcard_num, hcard_V₀, qBinom_natCast, qBinom_natCast]
  refine ⟨hprob₁, hprob₁.trans ?_⟩
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_gt : (1 : ℝ) < Fintype.card F := by exact_mod_cast (show 1 < Fintype.card F by omega)
  have hqk_ne : (Fintype.card F : ℝ) ^ k - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hq_gt (by omega)).ne'
  have hqn_ne : (Fintype.card F : ℝ) ^ Module.finrank F V - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hq_gt (by omega)).ne'
  have hqb_pos : (0 : ℝ) < (qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) : ℝ) :=
    qBinom_pos (by positivity) (by omega)
  rw [qBinom_eq_div_mul_pred hq hk₁ hkn]
  have hqb_ne : (qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) : ℝ) ≠ 0 := hqb_pos.ne'
  field_simp

/-- In `SimpleGraph.grassmannGraph F V k`, a vertex `X` has distance strictly less than `k`
(`dist U X ≠ k`) from `U` if and only if `U.1 ⊓ X.1 ≠ ⊥`. -/
theorem dist_grassmannGraph_ne_iff_inf_ne_bot {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k : ℕ}
    (U X : grassmannSubspaces F V k) :
    (SimpleGraph.grassmannGraph F V k).dist U X ≠ k ↔ U.1 ⊓ X.1 ≠ ⊥ := by
  simp only [SimpleGraph.dist_grassmannGraph, ne_eq, ← Submodule.finrank_eq_zero (S := U.1 ⊓ X.1)]
  have hle : Module.finrank F ↥(U.1 ⊓ X.1) ≤ k :=
    (Submodule.finrank_mono inf_le_left).trans_eq U.2
  omega

/-- **Grassmann intersection union bound**: for any fixed `k`-dimensional subspace `U` of `V`
(`1 ≤ k ≤ finrank F V`), the probability under `uniformMeasure` that `U ⊓ X ≠ ⊥` is at most
`grassmannUnionDelta (Fintype.card F) (Module.finrank F V) k`. -/
theorem prob_nontrivial_inf_grassmann_le {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ}
    (hk₁ : 1 ≤ k) (hkn : k ≤ Module.finrank F V)
    [Fintype (grassmannSubspaces F V k)] [MeasurableSpace (grassmannSubspaces F V k)]
    [DiscreteMeasurableSpace (grassmannSubspaces F V k)]
    (U : grassmannSubspaces F V k) :
    (@uniformMeasure (grassmannSubspaces F V k) _ ⟨U⟩ _).real {X | U.1 ⊓ X.1 ≠ ⊥} ≤
      grassmannUnionDelta (Fintype.card F) (Module.finrank F V) k := by
  classical
  let V₀ := grassmannSubspaces F V k
  let _ : Nonempty V₀ := ⟨U⟩
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  let L_U := {L : Submodule F V // L ≤ U.1 ∧ Module.finrank F L = 1}
  let _ : Fintype L_U := Fintype.ofFinite L_U
  have hsub : {X : V₀ | U.1 ⊓ X.1 ≠ ⊥} ⊆
      ⋃ L ∈ (Finset.univ : Finset L_U), {X : V₀ | L.1 ≤ X.1} := by
    intro X hX
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff (U.1 ⊓ X.1)).mp hX
    have hfin : Module.finrank F (F ∙ v) = 1 := finrank_span_singleton hv_ne
    have hvU : (F ∙ v) ≤ U.1 := (Submodule.span_singleton_le_iff_mem v U.1).mpr hv_mem.1
    have hvX : (F ∙ v) ≤ X.1 := (Submodule.span_singleton_le_iff_mem v X.1).mpr hv_mem.2
    exact Set.mem_iUnion₂.mpr ⟨⟨F ∙ v, hvU, hfin⟩, Finset.mem_univ _, hvX⟩
  have hmono : (uniformMeasure V₀).real {X : V₀ | U.1 ⊓ X.1 ≠ ⊥} ≤
      (uniformMeasure V₀).real (⋃ L ∈ (Finset.univ : Finset L_U), {X : V₀ | L.1 ≤ X.1}) :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hunion : (uniformMeasure V₀).real
      (⋃ L ∈ (Finset.univ : Finset L_U), {X : V₀ | L.1 ≤ X.1}) ≤
      ∑ L ∈ (Finset.univ : Finset L_U), (uniformMeasure V₀).real {X : V₀ | L.1 ≤ X.1} :=
    measureReal_biUnion_finset_le Finset.univ (fun L : L_U ↦ {X : V₀ | L.1 ≤ X.1})
  have hterm : ∀ L ∈ (Finset.univ : Finset L_U),
      (uniformMeasure V₀).real {X : V₀ | L.1 ≤ X.1} =
        ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ Module.finrank F V - 1) :=
    fun L _ ↦ (prob_line_le_uniform_grassmann hk₁ hkn L.2.2).2
  have hcard_LU : Fintype.card L_U = qBinom (Fintype.card F) k 1 := by
    rw [← Nat.card_eq_fintype_card, Submodule.natCard_le_and_finrank_eq U.1 1, U.2,
      Nat.card_eq_fintype_card]
  calc
    (uniformMeasure V₀).real {X : V₀ | U.1 ⊓ X.1 ≠ ⊥}
        ≤ ∑ L ∈ (Finset.univ : Finset L_U), (uniformMeasure V₀).real {X : V₀ | L.1 ≤ X.1} :=
          hmono.trans hunion
    _ = (Fintype.card L_U : ℝ) *
          (((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ Module.finrank F V - 1)) := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = grassmannUnionDelta (Fintype.card F) (Module.finrank F V) k := by
          rw [hcard_LU, qBinom_natCast, grassmannUnionDelta_def, mul_div_assoc]

private lemma shannonEntropyBaseTwo_uniformMeasure_pos_of_ne {V₀ Y : Type*} [Fintype V₀]
    [Nonempty V₀] [MeasurableSpace V₀] [DiscreteMeasurableSpace V₀] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {R : V₀ → Y} {x₁ x₂ : V₀} (hne : R x₁ ≠ R x₂) :
    0 < shannonEntropyBaseTwo R (uniformMeasure V₀) := by
  classical
  let S_Y : Finset Y := Finset.univ.image R
  let Y' := ↥S_Y
  let R' : V₀ → Y' := fun x ↦ ⟨R x, Finset.mem_image_of_mem R (Finset.mem_univ x)⟩
  have hR'm : Measurable R' := Measurable.of_discrete
  have hent : shannonEntropyBaseTwo R (uniformMeasure V₀) =
      shannonEntropyBaseTwo R' (uniformMeasure V₀) := by
    change shannonEntropyBaseTwo (fun x ↦ (R' x).1) (uniformMeasure V₀) = _
    exact shannonEntropyBaseTwo_comp_inj Subtype.val_injective hR'm
  rw [hent, shannonEntropyBaseTwo_eq_shannonEntropyRVReal_div_log_two]
  refine div_pos ?_ (Real.log_pos one_lt_two)
  rw [InformationTheory.shannonEntropyRVReal_def]
  refine lt_of_le_of_ne
    (InformationTheory.shannonEntropyReal_nonneg ((uniformMeasure V₀).map R')) fun h0 ↦ ?_
  obtain ⟨a, ha⟩ := (InformationTheory.shannonEntropyReal_eq_zero_iff _).mp h0.symm
  have hne' : R' x₁ ≠ R' x₂ := fun h ↦ hne (congrArg Subtype.val h)
  have hex : ∃ x : V₀, R' x ≠ a := by
    by_cases h1 : R' x₁ = a
    · exact ⟨x₂, fun h2 ↦ hne' (h1.trans h2.symm)⟩
    · exact ⟨x₁, h1⟩
  obtain ⟨x, hxa⟩ := hex
  have hlhs_pos : 0 < (((uniformMeasure V₀).map R').real {R' x}) := by
    rw [Measure.real, Measure.map_apply hR'm (measurableSet_singleton (R' x)), ← Measure.real]
    have hmem : ({x} : Set V₀) ⊆ R' ⁻¹' {R' x} := Set.singleton_subset_iff.mpr rfl
    have hsing : 0 < (uniformMeasure V₀).real {x} := by
      rw [uniformMeasure_real_singleton]
      positivity
    exact hsing.trans_le (measureReal_mono hmem (measure_ne_top _ _))
  have hrhs_zero : (Measure.dirac a : Measure Y').real {R' x} = 0 := by
    simp [Measure.real, Measure.dirac_apply' a (measurableSet_singleton (R' x)), hxa]
  have heq := congrArg (fun μ : Measure Y' ↦ μ.real {R' x}) ha
  linarith

/-- Whenever `1 ≤ k` and `k + 1 ≤ Module.finrank F V` (in particular whenever
`2 * k ≤ Module.finrank F V`), the distance random variable `X ↦ G.dist U X` on
`SimpleGraph.grassmannGraph F V k` has strictly positive base-2 Shannon entropy under
`uniformMeasure`. -/
theorem shannonEntropyBaseTwo_dist_grassmann_pos {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ}
    (hk₁ : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F V)
    [Fintype (grassmannSubspaces F V k)] [MeasurableSpace (grassmannSubspaces F V k)]
    [DiscreteMeasurableSpace (grassmannSubspaces F V k)]
    (U : grassmannSubspaces F V k) :
    0 < shannonEntropyBaseTwo (fun X ↦ (SimpleGraph.grassmannGraph F V k).dist U X)
        (@uniformMeasure (grassmannSubspaces F V k) _ ⟨U⟩ _) := by
  let _ : Nonempty (grassmannSubspaces F V k) := ⟨U⟩
  obtain ⟨W, hWk, hWinf⟩ := Submodule.exists_finrank_eq_and_finrank_inf_eq U.1
    (h := k - 1) (k := k) (by rw [U.2]; omega) (by omega) (by rw [U.2]; omega)
  let X₂ : grassmannSubspaces F V k := ⟨W, hWk⟩
  refine shannonEntropyBaseTwo_uniformMeasure_pos_of_ne (x₁ := U) (x₂ := X₂) ?_
  rw [SimpleGraph.dist_self, SimpleGraph.dist_grassmannGraph, inf_comm, hWinf]
  omega

/-- Default-distance entropy upper bound on `SimpleGraph.grassmannGraph F V k`: when
`1 ≤ k ≤ Module.finrank F V` and
`δ = grassmannUnionDelta (Fintype.card F) (Module.finrank F V) k ≤ 1 / 2`, the landmark distance
entropy satisfies `H(dist U X) ≤ δ log₂(1 / δ) + (1 / ln 2 + log₂ k) δ`. -/
theorem shannonEntropyBaseTwo_dist_grassmann_le {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ}
    (hk₁ : 1 ≤ k) (hkn : k ≤ Module.finrank F V)
    [Fintype (grassmannSubspaces F V k)] [MeasurableSpace (grassmannSubspaces F V k)]
    [DiscreteMeasurableSpace (grassmannSubspaces F V k)]
    (U : grassmannSubspaces F V k)
    (hδ : grassmannUnionDelta (Fintype.card F) (Module.finrank F V) k ≤ 1 / 2) :
    let δ := grassmannUnionDelta (Fintype.card F) (Module.finrank F V) k
    shannonEntropyBaseTwo (fun X ↦ (SimpleGraph.grassmannGraph F V k).dist U X)
        (@uniformMeasure (grassmannSubspaces F V k) _ ⟨U⟩ _) ≤
      δ * Real.logb 2 (1 / δ) + (1 / Real.log 2 + Real.logb 2 k) * δ := by
  intro δ
  let V₀ := grassmannSubspaces F V k
  let _ : Nonempty V₀ := ⟨U⟩
  have hRm : Measurable (fun X : V₀ ↦ (SimpleGraph.grassmannGraph F V k).dist U X) :=
    Measurable.of_discrete
  have hbound : ∀ X : V₀, (SimpleGraph.grassmannGraph F V k).dist U X ≤ k := fun X ↦ by
    rw [SimpleGraph.dist_grassmannGraph]; exact Nat.sub_le _ _
  have hev : {X : V₀ | (SimpleGraph.grassmannGraph F V k).dist U X ≠ k} =
      {X : V₀ | U.1 ⊓ X.1 ≠ ⊥} := Set.ext fun X ↦ dist_grassmannGraph_ne_iff_inf_ne_bot U X
  refine default_value_entropy_le_explicit_nat_le (uniformMeasure V₀) hk₁ hRm hbound le_rfl ?_ hδ
  rw [hev]
  exact prob_nontrivial_inf_grassmann_le hk₁ hkn U

/-- Two-sided base-2 logarithmic bounds on the Grassmannian cardinality `[n; k]_q` (`2 ≤ q`,
`k ≤ n`): `k (n - k) log₂ q ≤ log₂ [n; k]_q ≤ k (n - k) log₂ q + log₂ (qBinomConst q)`. -/
theorem logb_card_grassmann_bounds {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n) :
    ((k * (n - k) : ℕ) : ℝ) * Real.logb 2 q ≤ Real.logb 2 (qBinom q n k : ℝ) ∧
      Real.logb 2 (qBinom q n k : ℝ) ≤
        ((k * (n - k) : ℕ) : ℝ) * Real.logb 2 q + Real.logb 2 (qBinomConst (q : ℝ)) := by
  have hq_gt : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans hq_gt
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (k * (n - k)) := pow_pos hq_pos _
  have hlo := natCast_pow_mul_sub_le_qBinom hq hkn
  have hhi := natCast_qBinom_le_qBinomConst_mul_pow hq hkn
  rw [qBinom_natCast] at hlo hhi
  have hqb_pos : (0 : ℝ) < (qBinom q n k : ℝ) := hpow_pos.trans_le hlo
  have hC_pos : 0 < qBinomConst (q : ℝ) := qBinomConst_pos hq_gt
  constructor
  · calc
      ((k * (n - k) : ℕ) : ℝ) * Real.logb 2 q
          = Real.logb 2 ((q : ℝ) ^ (k * (n - k))) :=
            (Real.logb_pow 2 (q : ℝ) (k * (n - k))).symm
      _ ≤ Real.logb 2 (qBinom q n k : ℝ) :=
            Real.logb_le_logb_of_le one_lt_two hpow_pos hlo
  · calc
      Real.logb 2 (qBinom q n k : ℝ)
          ≤ Real.logb 2 (qBinomConst (q : ℝ) * (q : ℝ) ^ (k * (n - k))) :=
            Real.logb_le_logb_of_le one_lt_two hqb_pos hhi
      _ = Real.logb 2 (qBinomConst (q : ℝ)) + Real.logb 2 ((q : ℝ) ^ (k * (n - k))) :=
            Real.logb_mul hC_pos.ne' hpow_pos.ne'
      _ = ((k * (n - k) : ℕ) : ℝ) * Real.logb 2 q + Real.logb 2 (qBinomConst (q : ℝ)) := by
            rw [Real.logb_pow, add_comm]

end IntersectionAndEntropy

/-! ### Main Grassmann metric dimension theorem -/

section MainTheorem

/-- **Asymptotic lower bound for the metric dimension of Grassmann graphs**: for any finite field
`F` (`q = Fintype.card F`) and integer `k ≥ 1`, there exists `o : ℕ → ℝ` with `o(n) → 0` as
`n → ∞` such that eventually
`(k (q - 1) / (q^k - 1)^2 + o(n)) q^n ≤ (grassmannGraphFin F n k).metricDim`. -/
theorem grassmann_metricDim_lower_asymptotic (F : Type*) [Field F] [Fintype F] {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ᶠ n in atTop,
        ((k : ℝ) * ((Fintype.card F : ℝ) - 1) / ((Fintype.card F : ℝ) ^ k - 1) ^ 2 + o n) *
          (Fintype.card F : ℝ) ^ n ≤ ((grassmannGraphFin F n k).metricDim : ℝ) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_gt : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans hq_gt
  have hlogq_pos : 0 < Real.logb 2 q := Real.logb_pos one_lt_two hq_gt
  let δ : ℕ → ℝ := fun n ↦ grassmannUnionDelta q n k
  let C : ℝ := grassmannConstC q k
  have hC_pos : 0 < C := grassmannConstC_pos hq hk
  let u : ℕ → ℝ := fun n ↦ δ n * (q : ℝ) ^ n
  have hu_tendsto : Tendsto u atTop (nhds C) := tendsto_grassmannUnionDelta_mul_pow hq k
  have hpow_inv0 : Tendsto (fun n : ℕ ↦ ((q : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le) (inv_lt_one_of_one_lt₀ hq_gt)
  have hδ_tendsto : Tendsto δ atTop (nhds 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ u n * ((q : ℝ)⁻¹) ^ n) atTop (nhds (C * 0)) :=
      hu_tendsto.mul hpow_inv0
    rw [mul_zero] at hmul
    refine hmul.congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [u, inv_pow]
    have hpow_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq_pos.ne'
    field_simp
  let K : ℝ := 1 / Real.log 2 + Real.logb 2 k
  let D : ℕ → ℝ := fun n ↦ u n + u n * (K - Real.logb 2 (u n)) / ((n : ℝ) * Real.logb 2 q)
  have hlog_u : Tendsto (fun n ↦ Real.logb 2 (u n)) atTop (nhds (Real.logb 2 C)) := by
    simp only [Real.logb]
    exact (Real.continuousAt_log hC_pos.ne').tendsto.comp hu_tendsto |>.div_const (Real.log 2)
  have hinv_n : Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.logb 2 q)⁻¹) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (Real.logb 2 q)⁻¹) atTop
        (nhds (0 * (Real.logb 2 q)⁻¹)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
        (tendsto_const_nhds (x := (Real.logb 2 q)⁻¹))
    rw [zero_mul] at h1
    exact h1.congr' (Eventually.of_forall fun n ↦ by dsimp only; rw [mul_inv_rev, mul_comm])
  have hD_tendsto : Tendsto D atTop (nhds C) := by
    have hrem : Tendsto (fun n : ℕ ↦ (u n * (K - Real.logb 2 (u n))) *
        ((n : ℝ) * Real.logb 2 q)⁻¹) atTop (nhds ((C * (K - Real.logb 2 C)) * 0)) :=
      (hu_tendsto.mul ((tendsto_const_nhds (x := K)).sub hlog_u)).mul hinv_n
    rw [mul_zero] at hrem
    have hsum := hu_tendsto.add hrem; rw [add_zero] at hsum
    exact hsum.congr' (Eventually.of_forall fun n ↦ by simp [D, div_eq_mul_inv])
  let num : ℕ → ℝ := fun n ↦ (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))
  have hnum_tendsto : Tendsto num atTop (nhds (k : ℝ)) := by
    have hkn0 : Tendsto (fun n : ℕ ↦ (k : ℝ) * (n : ℝ)⁻¹) atTop (nhds ((k : ℝ) * 0)) :=
      (tendsto_const_nhds (x := (k : ℝ))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hkn0
    have hm := (tendsto_const_nhds (x := (k : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hkn0)
    rw [sub_zero, mul_one] at hm
    exact hm.congr' (Eventually.of_forall fun n ↦ by simp [num, div_eq_mul_inv])
  let c₀ : ℝ := (k : ℝ) * ((q : ℝ) - 1) / ((q : ℝ) ^ k - 1) ^ 2
  have hc₀_eq : (k : ℝ) / C = c₀ := by simp only [C, grassmannConstC_def, c₀]; field_simp
  let L : ℕ → ℝ := fun n ↦ num n / D n
  have hL_tendsto : Tendsto L atTop (nhds c₀) :=
    hc₀_eq ▸ hnum_tendsto.div hD_tendsto hC_pos.ne'
  refine ⟨fun n ↦ L n - c₀, ?_, ?_⟩
  · have hsub := hL_tendsto.sub (tendsto_const_nhds (x := c₀)); rwa [sub_self] at hsub
  · have hδ_lt : ∀ᶠ n in atTop, δ n < 1 / 2 :=
      (tendsto_order.mp hδ_tendsto).2 (1 / 2) (by norm_num)
    have hD_pos : ∀ᶠ n in atTop, 0 < D n := (tendsto_order.mp hD_tendsto).1 0 hC_pos
    filter_upwards [eventually_ge_atTop (2 * k), hδ_lt, hD_pos] with n hn2k hδn hDn
    classical
    have hkn : k ≤ n := by omega
    have hkn1 : k + 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let V_n := {W : Submodule F (Fin n → F) // Module.finrank F W = k}
    let _ : Fintype V_n := Fintype.ofFinite V_n
    let _ : MeasurableSpace V_n := ⊤
    have : DiscreteMeasurableSpace V_n := ⟨fun _ ↦ trivial⟩
    have hfinV : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
    obtain ⟨U₀, _, hU₀⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin n → F))
      (h := k) (by rw [finrank_top, hfinV]; exact hkn)
    let U : V_n := ⟨U₀, hU₀⟩
    let _ : Nonempty V_n := ⟨U⟩
    let G_n := grassmannGraphFin F n k
    have hconn : G_n.Connected :=
      SimpleGraph.connected_grassmannGraph (by rw [hfinV]; exact hkn)
    have hvt : G_n.IsVertexTransitive := isVertexTransitive_grassmannGraphFin F n k
    have hH_pos : 0 < shannonEntropyBaseTwo (fun X : V_n ↦ G_n.dist U X) (uniformMeasure V_n) :=
      shannonEntropyBaseTwo_dist_grassmann_pos hk (by rw [hfinV]; exact hkn1) U
    have hvt_bound := vt_entropy_metricDim_ge G_n hconn hvt U hH_pos
    have hδ_pos : 0 < δ n := by
      simp only [δ, grassmannUnionDelta_eq_div hq n k]
      exact div_pos hC_pos (sub_pos.mpr (one_lt_pow₀ hq_gt (by omega)))
    have hH_le : shannonEntropyBaseTwo (fun X : V_n ↦ G_n.dist U X) (uniformMeasure V_n) ≤
        δ n * Real.logb 2 (1 / δ n) + K * δ n := by
      have h := shannonEntropyBaseTwo_dist_grassmann_le hk (by rw [hfinV]; exact hkn) U
        (by rw [hfinV]; exact hδn.le)
      dsimp only [δ, q, K, G_n] at h ⊢
      rw [grassmannGraphFin_def]
      rwa [hfinV] at h
    have hu_pos : 0 < u n := mul_pos hδ_pos (pow_pos hq_pos n)
    have hB_eq : δ n * Real.logb 2 (1 / δ n) + K * δ n =
        D n * ((n : ℝ) * Real.logb 2 q) / (q : ℝ) ^ n := by
      have hpow_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hq_pos n
      have hδ_ne : δ n ≠ 0 := hδ_pos.ne'
      have hpow_ne : (q : ℝ) ^ n ≠ 0 := hpow_pos.ne'
      have h1_div : 1 / δ n = (q : ℝ) ^ n / u n := by simp only [u]; field_simp
      have hlog_div : Real.logb 2 (1 / δ n) = (n : ℝ) * Real.logb 2 q - Real.logb 2 (u n) := by
        rw [h1_div, Real.logb_div hpow_ne hu_pos.ne', Real.logb_pow]
      have hδ_u : δ n = u n / (q : ℝ) ^ n := by simp only [u]; field_simp
      rw [hlog_div, hδ_u]; simp only [D]
      have hnlog_ne : (n : ℝ) * Real.logb 2 q ≠ 0 := mul_ne_zero hn_pos.ne' hlogq_pos.ne'
      field_simp; ring
    have hcard_Vn : Fintype.card V_n = qBinom q n k := by
      rw [← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq k, hfinV,
        Nat.card_eq_fintype_card]
    have hlog_lo : (k : ℝ) * ((n : ℝ) - (k : ℝ)) * Real.logb 2 q ≤
        Real.logb 2 (Fintype.card V_n) := by
      rw [hcard_Vn, qBinom_natCast]
      have hlo := (logb_card_grassmann_bounds hq hkn).1
      rwa [Nat.cast_mul, Nat.cast_sub hkn] at hlo
    have hlog_nonneg : 0 ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) * Real.logb 2 q := by
      have hk_le_n : (k : ℝ) ≤ n := by exact_mod_cast hkn
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hk_le_n)) hlogq_pos.le
    have hB_pos : 0 < D n * ((n : ℝ) * Real.logb 2 q) / (q : ℝ) ^ n :=
      div_pos (mul_pos hDn (mul_pos hn_pos hlogq_pos)) (pow_pos hq_pos n)
    have hdiv_le : ((k : ℝ) * ((n : ℝ) - (k : ℝ)) * Real.logb 2 q) /
          (D n * ((n : ℝ) * Real.logb 2 q) / (q : ℝ) ^ n) ≤
        Real.logb 2 (Fintype.card V_n) /
          shannonEntropyBaseTwo (fun X : V_n ↦ G_n.dist U X) (uniformMeasure V_n) := by
      have h1 := div_le_div_of_nonneg_right hlog_lo hB_pos.le
      have h2 := div_le_div_of_nonneg_left (hlog_nonneg.trans hlog_lo) hH_pos (hB_eq ▸ hH_le)
      exact h1.trans h2
    have hsimp_lhs : (c₀ + (L n - c₀)) * (q : ℝ) ^ n =
        ((k : ℝ) * ((n : ℝ) - (k : ℝ)) * Real.logb 2 q) /
          (D n * ((n : ℝ) * Real.logb 2 q) / (q : ℝ) ^ n) := by
      simp only [add_sub_cancel, L, num]
      have hD_ne : D n ≠ 0 := hDn.ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hlogq_ne : Real.logb 2 q ≠ 0 := hlogq_pos.ne'
      have hpow_ne : (q : ℝ) ^ n ≠ 0 := (pow_pos hq_pos n).ne'
      field_simp
    rw [hsimp_lhs]
    exact hdiv_le.trans hvt_bound

/-- Equivalent `ε`-form of the asymptotic Grassmann lower bound: for every `ε > 0`, eventually
`(k (q - 1) / (q^k - 1)^2 - ε) q^n ≤ (grassmannGraphFin F n k).metricDim`. -/
theorem grassmann_metricDim_eventually_ge (F : Type*) [Field F] [Fintype F] {k : ℕ}
    (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ((k : ℝ) * ((Fintype.card F : ℝ) - 1) / ((Fintype.card F : ℝ) ^ k - 1) ^ 2 - ε) *
        (Fintype.card F : ℝ) ^ n ≤ ((grassmannGraphFin F n k).metricDim : ℝ) := by
  obtain ⟨o, ho, hbound⟩ := grassmann_metricDim_lower_asymptotic F hk
  have ho_ge : ∀ᶠ n in atTop, -ε < o n := (tendsto_order.mp ho).1 (-ε) (by linarith)
  have hq_pos : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  filter_upwards [hbound, ho_ge] with n hn hon
  refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_pos n)).trans hn
  linarith

/-- For any finite field `F` and fixed `k ≥ 1`, the metric dimension of `grassmannGraphFin F n k`
grows as `Θ(q^n)` (`q = Fintype.card F`) as `n → ∞`. -/
theorem grassmann_metricDim_isTheta (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ ((grassmannGraphFin F n k).metricDim : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (Fintype.card F : ℝ) ^ n) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_gt : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans hq_gt
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1 / ((q : ℝ) - 1), Eventually.of_forall fun n ↦ ?_⟩
    have hle : ((grassmannGraphFin F n k).metricDim : ℝ) ≤ (qBinom q n 1 : ℝ) := by
      rw [← qBinom_natCast]
      exact_mod_cast grassmann_metricDim_le_qBinom_one F n k
    have hqb : (qBinom q n 1 : ℝ) ≤ (1 / ((q : ℝ) - 1)) * (q : ℝ) ^ n := by
      rw [natCast_qBinom_one_eq hq n, one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq_gt).le
      linarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hq_pos.le n)]
    exact hle.trans hqb
  · rw [Asymptotics.isBigO_iff]
    let c₀ : ℝ := (k : ℝ) * ((q : ℝ) - 1) / ((q : ℝ) ^ k - 1) ^ 2
    have hc₀_pos : 0 < c₀ := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hqk_gt : (1 : ℝ) < (q : ℝ) ^ k := one_lt_pow₀ hq_gt (by omega)
      exact div_pos (mul_pos hk_pos (sub_pos.mpr hq_gt)) (sq_pos_of_pos (sub_pos.mpr hqk_gt))
    refine ⟨2 / c₀, ?_⟩
    filter_upwards [grassmann_metricDim_eventually_ge F hk (ε := c₀ / 2) (half_pos hc₀_pos)]
      with n hn
    change (c₀ - c₀ / 2) * (q : ℝ) ^ n ≤ ((grassmannGraphFin F n k).metricDim : ℝ) at hn
    rw [Real.norm_of_nonneg (pow_nonneg hq_pos.le n), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hc_ne : c₀ ≠ 0 := hc₀_pos.ne'
    have hmul := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 / c₀ by positivity)
    have hlhs : 2 / c₀ * ((c₀ - c₀ / 2) * (q : ℝ) ^ n) = (q : ℝ) ^ n := by field_simp; ring
    linarith

/-- **Metric dimension of Grassmann graphs** (combined theorem): for any finite field `F`
(`q = Fintype.card F`) and fixed subspace dimension `k ≥ 1`:
1. `(grassmannGraphFin F n k).metricDim ≥ (k (q - 1) / (q^k - 1)^2 + o(1)) q^n` as `n → ∞`;
2. `(grassmannGraphFin F n k).metricDim ≤ qBinom q n 1` for all `n : ℕ`, with
   `qBinom q n 1 / q^n → 1 / (q - 1)` as `n → ∞`;
3. `(grassmannGraphFin F n k).metricDim = Θ(q^n)` as `n → ∞`. -/
theorem thm_grassmann (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k) :
    (∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ᶠ n in atTop,
        ((k : ℝ) * ((Fintype.card F : ℝ) - 1) / ((Fintype.card F : ℝ) ^ k - 1) ^ 2 + o n) *
          (Fintype.card F : ℝ) ^ n ≤ ((grassmannGraphFin F n k).metricDim : ℝ)) ∧
    (∀ n : ℕ, (grassmannGraphFin F n k).metricDim ≤ qBinom (Fintype.card F) n 1) ∧
    Tendsto (fun n : ℕ ↦ (qBinom (Fintype.card F) n 1 : ℝ) / (Fintype.card F : ℝ) ^ n)
      atTop (nhds (1 / ((Fintype.card F : ℝ) - 1))) ∧
    ((fun n : ℕ ↦ ((grassmannGraphFin F n k).metricDim : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (Fintype.card F : ℝ) ^ n)) :=
  ⟨grassmann_metricDim_lower_asymptotic F hk,
    fun n ↦ grassmann_metricDim_le_qBinom_one F n k,
    grassmann_qBinom_one_asymptotic F,
    grassmann_metricDim_isTheta F hk⟩

end MainTheorem

/-! ### Concrete non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness over `F = ZMod 2` (`q = 2`) and `k = 2` (`n = 4` and
asymptotic `n → ∞`): `grassmannGraphFin (ZMod 2) 4 2` is connected and vertex-transitive with
`1 ≤ metricDim ≤ 15`, and `thm_grassmann` applies with leading lower-bound coefficient `2 / 9`
and upper-bound coefficient `1`. -/
theorem exists_grassmann_zmod_two_two_witness :
    (grassmannGraphFin (ZMod 2) 4 2).Connected ∧
    (grassmannGraphFin (ZMod 2) 4 2).IsVertexTransitive ∧
    1 ≤ (grassmannGraphFin (ZMod 2) 4 2).metricDim ∧
    (grassmannGraphFin (ZMod 2) 4 2).metricDim ≤ 15 ∧
    ((fun n : ℕ ↦ ((grassmannGraphFin (ZMod 2) n 2).metricDim : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n)) := by
  have hcard : Nat.card (grassmannSubspaces (ZMod 2) (Fin 4 → ZMod 2) 2) = 35 := by
    rw [Submodule.natCard_finrank_eq 2, Module.finrank_fin_fun, Nat.card_eq_fintype_card,
      ZMod.card 2, qBinom_two_four_two]
  have hnt : Nontrivial (grassmannSubspaces (ZMod 2) (Fin 4 → ZMod 2) 2) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  have hle15 : (grassmannGraphFin (ZMod 2) 4 2).metricDim ≤ 15 := by
    have h := grassmann_metricDim_le_qBinom_one (ZMod 2) 4 2
    have hm := qBinom_one_right_mul_sub_one 2 4
    rwa [ZMod.card 2, show qBinom 2 4 1 = 15 by omega] at h
  refine ⟨SimpleGraph.connected_grassmannGraph (by rw [Module.finrank_fin_fun]; decide),
    isVertexTransitive_grassmannGraphFin (ZMod 2) 4 2,
    SimpleGraph.one_le_metricDim_of_nontrivial (grassmannGraphFin (ZMod 2) 4 2), hle15, ?_⟩
  simpa [ZMod.card 2] using grassmann_metricDim_isTheta (ZMod 2) (k := 2) (by decide)

end NonVacuityWitnesses

end Papers.arxiv_2608_27788
