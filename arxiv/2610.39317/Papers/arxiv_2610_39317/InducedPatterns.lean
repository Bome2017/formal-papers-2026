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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2610_39317.PatternConditioning

import Papers.arxiv_2610_39317.WeightedCounting

/-!
# Induced Five-Pattern Classification, Wolk's Lemma, and Density Bounds

Structural characterizations and density bounds for graphs outside stars and cliques with isolated
vertices, from Section 2.2 of Jun Yue's paper *"Linear hereditary quasirandomness"*
(`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».IsStarWithIsolated`,
  `Papers.«arxiv-2610.39317».IsCliqueWithIsolated`: Predicates characterizing graphs whose
  nonisolated part is a nonempty star `K_{1,k}` (`k ≥ 1`) or a clique `K_q` (`q ≥ 2`).
* `Papers.«arxiv-2610.39317».nonstarConst`, `Papers.«arxiv-2610.39317».patternConst`:
  Explicit absolute constants for the triangle-free non-star and general five-pattern bounds.
* `Papers.«arxiv-2610.39317».exists_induced_P4_twoK2_C4_of_cliqueFree_three`,
  `Papers.«arxiv-2610.39317».lemma_nonstar`: Structural pattern trichotomy and weighted/rooted
  density bounds (`lem:nonstar`) for triangle-free graphs that are not stars with isolated vertices.
* `Papers.«arxiv-2610.39317».abs_weightedHomDensity_le_of_hasInducedPaw`,
  `Papers.«arxiv-2610.39317».abs_weightedHomDensity_le_of_hasInducedDiamond`,
  `Papers.«arxiv-2610.39317».lemma_pawdiamond`: Induced paw and diamond weighted density bounds
  (`lem:pawdiamond`).
* `Papers.«arxiv-2610.39317».exists_universal_vertex_of_connected_P4Free_C4Free`: Wolk's
  universal-vertex lemma for finite connected `(P_4, C_4)`-free graphs.
* `Papers.«arxiv-2610.39317».exists_fivePattern_of_not_star_not_clique`,
  `Papers.«arxiv-2610.39317».lemma_fivepatterns`: Five-pattern structural theorem and superlinear
  weighted/two-root density bounds (`lem:fivepatterns`).

## Source correspondence

Lemmas `lem:nonstar`, `lem:pawdiamond`, Wolk's universal-vertex lemma, and `lem:fivepatterns` in
Section 2.2 of `linear_quasirandomness_clean.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

section GraphFamilies

/-- A simple graph `F` is a *star with isolated vertices* if its nonisolated part is `K_{1,k}`
for some `k ≥ 1`, i.e., `F` has at least one edge and every edge shares a common center. -/
def IsStarWithIsolated {V : Type*} (F : SimpleGraph V) : Prop :=
  (∃ u v, F.Adj u v) ∧ ∃ c : V, ∀ u v, F.Adj u v → u = c ∨ v = c

@[simp]
theorem isStarWithIsolated_iff {V : Type*} (F : SimpleGraph V) :
    IsStarWithIsolated F ↔ (∃ u v, F.Adj u v) ∧ ∃ c : V, ∀ u v, F.Adj u v → u = c ∨ v = c :=
  Iff.rfl

/-- For a graph with at least one edge, `IsStarWithIsolated` reduces to having a vertex incident
to every edge. -/
theorem isStarWithIsolated_iff_of_exists_adj {V : Type*} {F : SimpleGraph V}
    (hF : ∃ u v, F.Adj u v) :
    IsStarWithIsolated F ↔ ∃ c : V, ∀ u v, F.Adj u v → u = c ∨ v = c :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hF, h⟩⟩

/-- A simple graph `F` is a *clique with isolated vertices* if its nonisolated part is `K_q` for
some `q ≥ 2`, i.e., some finite vertex set `S` with `S.card ≥ 2` spans the exact edge set of `F`. -/
def IsCliqueWithIsolated {V : Type*} (F : SimpleGraph V) : Prop :=
  ∃ S : Finset V, 2 ≤ S.card ∧ ∀ u v, F.Adj u v ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S

@[simp]
theorem isCliqueWithIsolated_iff {V : Type*} (F : SimpleGraph V) :
    IsCliqueWithIsolated F ↔
      ∃ S : Finset V, 2 ≤ S.card ∧ ∀ u v, F.Adj u v ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S :=
  Iff.rfl

end GraphFamilies

section Constants

/-- Absolute constant `C₀ = max{16, 8 K_G}` for triangle-free nonstar density bounds. -/
noncomputable def nonstarConst : ℝ := max 16 (8 * grothendieckConst)

theorem nonstarConst_def : nonstarConst = max 16 (8 * grothendieckConst) := rfl

theorem nonstarConst_pos : 0 < nonstarConst := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- Absolute constant `C_* = max{16, 8 K_G, 2 √(8 K_G)}` for five-pattern density bounds. -/
noncomputable def patternConst : ℝ :=
  max 16 (max (8 * grothendieckConst) (2 * Real.sqrt (8 * grothendieckConst)))

theorem patternConst_def :
    patternConst = max 16 (max (8 * grothendieckConst) (2 * Real.sqrt (8 * grothendieckConst))) :=
  rfl

theorem patternConst_pos : 0 < patternConst := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

end Constants

section StructuralHelpers

private lemma not_adj_of_cliqueFree_three {V : Type*} {F : SimpleGraph V}
    (hF : F.CliqueFree 3) {a b c : V} (hab : F.Adj a b) (hbc : F.Adj b c) : ¬ F.Adj a c := by
  classical
  exact fun hac ↦ hF {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma p4_or_c4_of_chain {V : Type*} {F : SimpleGraph V} (hF : F.CliqueFree 3)
    {p q r s : V} (hpq : F.Adj p q) (hqr : F.Adj q r) (hrs : F.Adj r s)
    (hpq' : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr' : q ≠ r) (hqs : q ≠ s) (hrs' : r ≠ s) :
    HasInducedP4 F ∨ HasInducedC4 F := by
  have npr := not_adj_of_cliqueFree_three hF hpq hqr
  have nqs := not_adj_of_cliqueFree_three hF hqr hrs
  by_cases hps_adj : F.Adj p s
  · exact Or.inr ⟨p, q, r, s, hpq', hpr, hps, hqr', hqs, hrs', hpq, hqr, hrs, hps_adj.symm,
      npr, nqs⟩
  · exact Or.inl ⟨p, q, r, s, hpq', hpr, hps, hqr', hqs, hrs', hpq, hqr, hrs, npr, hps_adj, nqs⟩

private lemma induced_of_two_disjoint_edges {V : Type*} {F : SimpleGraph V}
    (hF : F.CliqueFree 3) {u v a b : V} (huv : F.Adj u v) (hab : F.Adj a b)
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    HasInducedP4 F ∨ HasInducedTwoK2 F ∨ HasInducedC4 F := by
  have to3 : HasInducedP4 F ∨ HasInducedC4 F →
      HasInducedP4 F ∨ HasInducedTwoK2 F ∨ HasInducedC4 F :=
    fun h ↦ h.elim Or.inl (fun c ↦ Or.inr (Or.inr c))
  by_cases eua : F.Adj u a
  · exact to3 (p4_or_c4_of_chain hF huv.symm eua hab huv.ne.symm hva hvb hua hub hab.ne)
  by_cases eub : F.Adj u b
  · exact to3 (p4_or_c4_of_chain hF huv.symm eub hab.symm huv.ne.symm hvb hva hub hua hab.ne.symm)
  by_cases eva : F.Adj v a
  · exact to3 (p4_or_c4_of_chain hF huv eva hab huv.ne hua hub hva hvb hab.ne)
  by_cases evb : F.Adj v b
  · exact to3 (p4_or_c4_of_chain hF huv evb hab.symm huv.ne hub hua hvb hva hab.ne.symm)
  exact Or.inr (Or.inl ⟨u, v, a, b, huv.ne, hua, hub, hva, hvb, hab.ne, huv, hab,
    eua, eub, eva, evb⟩)

/-- Every triangle-free graph with at least one edge that is not a star with isolated vertices
contains an induced `P_4`, `2K_2`, or `C_4`. -/
theorem exists_induced_P4_twoK2_C4_of_cliqueFree_three {V : Type*} {F : SimpleGraph V}
    (hFtri : F.CliqueFree 3) (hFedge : ∃ u v, F.Adj u v)
    (hFnonstar : ¬ IsStarWithIsolated F) :
    HasInducedP4 F ∨ HasInducedTwoK2 F ∨ HasInducedC4 F := by
  obtain ⟨u, v, huv⟩ := hFedge
  have hnot_u : ¬ ∀ a b, F.Adj a b → a = u ∨ b = u := fun hc ↦ hFnonstar ⟨⟨u, v, huv⟩, ⟨u, hc⟩⟩
  push Not at hnot_u; obtain ⟨a, b, hab, hau, hbu⟩ := hnot_u
  by_cases hav : a = v ∨ b = v
  · obtain ⟨w, hvw, hwu⟩ : ∃ w, F.Adj v w ∧ w ≠ u := by
      rcases hav with rfl | rfl; exacts [⟨b, hab, hbu⟩, ⟨a, hab.symm, hau⟩]
    have hnot_v : ¬ ∀ c d, F.Adj c d → c = v ∨ d = v := fun hc ↦ hFnonstar ⟨⟨u, v, huv⟩, ⟨v, hc⟩⟩
    push Not at hnot_v; obtain ⟨c, d, hcd, hcv, hdv⟩ := hnot_v
    by_cases hcu : c = u ∨ d = u
    · obtain ⟨z, huz, hzv⟩ : ∃ z, F.Adj u z ∧ z ≠ v := by
        rcases hcu with rfl | rfl; exacts [⟨d, hcd, hdv⟩, ⟨c, hcd.symm, hcv⟩]
      have hzw : z ≠ w := fun h ↦ not_adj_of_cliqueFree_three hFtri huv hvw (h ▸ huz)
      exact (p4_or_c4_of_chain hFtri huz.symm huv hvw huz.ne.symm hzv hzw huv.ne hwu.symm
        hvw.ne).elim Or.inl (Or.inr ∘ Or.inr)
    · push Not at hcu
      exact induced_of_two_disjoint_edges hFtri huv hcd hcu.1.symm hcu.2.symm hcv.symm hdv.symm
  · push Not at hav
    exact induced_of_two_disjoint_edges hFtri huv hab hau.symm hbu.symm hav.1.symm hav.2.symm

/-- Every `C_4`-free triangle-free graph with at least one edge that is not a star with isolated
vertices contains an induced `P_4` or `2K_2`. -/
theorem exists_induced_P4_twoK2_of_cliqueFree_three {V : Type*} {F : SimpleGraph V}
    (hFtri : F.CliqueFree 3) (hFedge : ∃ u v, F.Adj u v)
    (hFnonstar : ¬ IsStarWithIsolated F) (hFc4 : ¬ HasInducedC4 F) :
    HasInducedP4 F ∨ HasInducedTwoK2 F := by
  rcases exists_induced_P4_twoK2_C4_of_cliqueFree_three hFtri hFedge hFnonstar with hp | hk | hc
  · exact Or.inl hp
  · exact Or.inr hk
  · exact False.elim (hFc4 hc)

private lemma exists_adj_of_edgeFinset_nonempty {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.edgeFinset.Nonempty) :
    ∃ u v, F.Adj u v := by
  obtain ⟨e, he⟩ := hF; rcases e with ⟨u, v⟩; exact ⟨u, v, SimpleGraph.mem_edgeFinset.mp he⟩

private def finFourMap {V : Type*} (a b c d : V) : Fin 4 → V
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d

private def finFourEmbedding {V : Type*} (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Fin 4 ↪ V :=
  ⟨finFourMap a b c d, fun ⟨i, _⟩ ⟨j, _⟩ hij ↦ by
    interval_cases i <;> interval_cases j <;> first
      | rfl | exact absurd hij hab | exact absurd hij.symm hab
      | exact absurd hij hac | exact absurd hij.symm hac
      | exact absurd hij had | exact absurd hij.symm had
      | exact absurd hij hbc | exact absurd hij.symm hbc
      | exact absurd hij hbd | exact absurd hij.symm hbd
      | exact absurd hij hcd | exact absurd hij.symm hcd⟩

private def finFourEquiv {α : Type*} : (Fin 4 → α) ≃ α × α × α × α where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 :=
  (abs_mul a b).trans_le ((mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma sum_four_swap {α : Type*} [Fintype α] (f : α → α → α → α → ℝ) :
    ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f a b c d =
      ∑ c : α, ∑ d : α, ∑ a : α, ∑ b : α, f a b c d := by
  calc
    ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f a b c d
        = ∑ p : α × α, ∑ q : α × α, f p.1 p.2 q.1 q.2 := by simp only [Fintype.sum_prod_type]
    _ = ∑ q : α × α, ∑ p : α × α, f p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = ∑ c : α, ∑ d : α, ∑ a : α, ∑ b : α, f a b c d := by simp only [Fintype.sum_prod_type]

end StructuralHelpers

section FiniteSumHelpers

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma sum_measureReal_singleton : ∑ x : Ω, μ.real {x} = 1 := by
  simp

private lemma integral_eq_sum (f : Ω → ℝ) : ∫ x, f x ∂μ = ∑ x : Ω, μ.real {x} * f x := by
  rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]

private lemma kernelOp_eq_sum (K : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) :
    kernelOp μ K f x = ∑ y : Ω, μ.real {y} * K x y * f y := by
  rw [kernelOp_def, integral_eq_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma kernelComp_eq_sum (K L : Ω → Ω → ℝ) (x y : Ω) :
    kernelComp μ K L x y = ∑ z : Ω, μ.real {z} * K x z * L z y := by
  rw [kernelComp_def, integral_eq_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring

private lemma kernelRectIntegral_eq_sum (K : Ω → Ω → ℝ) (A B : Set Ω) :
    kernelRectIntegral μ K A B =
      ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} *
        (A.indicator (1 : Ω → ℝ) x * B.indicator (1 : Ω → ℝ) y * K x y) := by
  rw [kernelRectIntegral_def,
    ← integral_indicator (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete),
    integral_prod _ Integrable.of_finite]
  simp only [integral_eq_sum, Finset.mul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy, Set.mem_prod]

omit [Fintype Ω] [MeasurableSingletonClass Ω] in
private lemma measureReal_pi_singleton {ι : Type*} [Fintype ι] (y : ι → Ω) :
    (Measure.pi fun _ : ι ↦ μ).real {y} = ∏ i : ι, μ.real {y i} := by
  rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma weightedHomDensity_eq_sum {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (K : Ω → Ω → ℝ) (f : U → Ω → ℝ) :
    weightedHomDensity μ F K f =
      ∑ x : U → Ω, (∏ u : U, μ.real {x u}) *
        (∏ e ∈ F.edgeFinset, kernelEdgeFactor K x e) * (∏ u : U, f u (x u)) := by
  rw [weightedHomDensity_def, integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [smul_eq_mul, measureReal_pi_singleton μ x, mul_assoc]

private lemma sum_sq_weighted_two_step_le {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x)
    {g : Ω → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    ∑ x₁ : Ω, ∑ x₃ : Ω, μ.real {x₁} * μ.real {x₃} *
        (∑ z : Ω, μ.real {z} * g z * U x₁ z * U z x₃) ^ 2 ≤
      tracePowFour μ U := by
  have heq : ∑ x₁ : Ω, ∑ x₃ : Ω, μ.real {x₁} * μ.real {x₃} *
        (∑ z : Ω, μ.real {z} * g z * U x₁ z * U z x₃) ^ 2 =
      ∑ z : Ω, ∑ z' : Ω, g z * g z' *
        (μ.real {z} * μ.real {z'} * (kernelComp μ U U z z') ^ 2) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]; rw [sum_four_swap]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
    simp only [kernelComp_eq_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
    rw [hUsymm x₁ z, hUsymm z' x₃]; ring
  rw [heq, tracePowFour_eq_integral_comp_sq μ hUsymm]
  simp only [integral_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun z' _ ↦ ?_
  have hnn : 0 ≤ μ.real {z} * μ.real {z'} * (kernelComp μ U U z z') ^ 2 := by positivity
  exact ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_mul_le_one (hg z) (hg z')))
    hnn).trans_eq (one_mul _)).trans_eq (by ring)

end FiniteSumHelpers

section RootedBounds

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma weightedHomDensity_rootedOne [MeasurableSingletonClass Ω]
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (U : Ω → Ω → ℝ) (v : V) (g : Ω → ℝ) :
    weightedHomDensity μ F U (fun u x ↦ if u = v then g x else 1) =
      ∫ x, g x * rootedOneDensity μ F U v x ∂μ := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  let eOne : Ω × ({u : V // u ≠ v} → Ω) ≃ (V → Ω) :=
    { toFun := fun p u ↦ if h : u = v then p.1 else p.2 ⟨u, h⟩
      invFun := fun x ↦ (x v, fun u ↦ x u.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun ⟨_, hu⟩ ↦ by simp [hu])
      right_inv := fun _ ↦ funext fun u ↦ by by_cases h : u = v <;> simp [h] }
  rw [weightedHomDensity_eq_sum, integral_eq_sum,
    ← Fintype.sum_equiv eOne _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [rootedOneDensity_def, integral_fintype Integrable.of_finite]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun (y : {u : V // u ≠ v} → Ω) _ ↦ ?_
  have hμ : (∏ u : V, μ.real {eOne (x₀, y) u}) =
      μ.real {x₀} * ∏ u : {u : V // u ≠ v}, μ.real {y u} := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
      Finset.prod_subtype (p := fun u : V ↦ u ≠ v)
        (Finset.univ.erase v) (by simp) (fun u ↦ μ.real {eOne (x₀, y) u})]
    exact congrArg₂ (· * ·) (by simp [eOne])
      (Finset.prod_congr rfl fun ⟨_, hu⟩ _ ↦ by simp [eOne, hu])
  have hf : (∏ u : V, if u = v then g (eOne (x₀, y) u) else 1) = g x₀ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
      Finset.prod_eq_one (fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1]), mul_one]
    simp [eOne]
  rw [hμ, hf, smul_eq_mul, measureReal_pi_singleton μ y]
  simp only [eOne, Equiv.coe_fn_mk]; ring

private lemma weightedHomDensity_rootedTwo [MeasurableSingletonClass Ω]
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (U : Ω → Ω → ℝ)
    {v w : V} (hvw : v ≠ w) (A B : Set Ω) :
    weightedHomDensity μ F U
        (fun u x ↦ if u = v then A.indicator (1 : Ω → ℝ) x else
          if u = w then B.indicator (1 : Ω → ℝ) x else 1) =
      kernelRectIntegral μ (rootedTwoDensity μ F U v w) A B := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  let f : V → Ω → ℝ := fun u x ↦ if u = v then A.indicator (1 : Ω → ℝ) x else
    if u = w then B.indicator (1 : Ω → ℝ) x else 1
  let eTwo : Ω × Ω × ({u : V // u ≠ v ∧ u ≠ w} → Ω) ≃ (V → Ω) :=
    { toFun := fun p u ↦
        if hv : u = v then p.1 else if hw : u = w then p.2.1 else p.2.2 ⟨u, hv, hw⟩
      invFun := fun x ↦ (x v, x w, fun u ↦ x u.1)
      left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (by simp)
        (Prod.ext (by simp [hvw.symm])
          (funext fun ⟨_, hu⟩ ↦ by simp [hu.1, hu.2]))
      right_inv := fun _ ↦ funext fun u ↦ by
        by_cases hv : u = v; · simp [hv]
        · by_cases hw : u = w; · simp [hw, hvw.symm]
          · simp [hv, hw] }
  rw [weightedHomDensity_eq_sum, kernelRectIntegral_eq_sum,
    ← Fintype.sum_equiv eTwo _ _ (fun _ ↦ rfl)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ ?_
  rw [rootedTwoDensity_def, integral_fintype Integrable.of_finite]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun (z : {u : V // u ≠ v ∧ u ≠ w} → Ω) _ ↦ ?_
  have hw : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩
  have hμ : (∏ u : V, μ.real {eTwo (x₀, y₀, z) u}) =
      μ.real {x₀} * μ.real {y₀} * ∏ u : {u : V // u ≠ v ∧ u ≠ w}, μ.real {z u} := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase (Finset.univ.erase v) _ hw, ← mul_assoc,
      Finset.prod_subtype (p := fun u : V ↦ u ≠ v ∧ u ≠ w)
        ((Finset.univ.erase v).erase w) (fun _ ↦ by simp [and_comm])
        (fun u ↦ μ.real {eTwo (x₀, y₀, z) u})]
    exact congrArg₂ (· * ·) (by simp [eTwo, hvw.symm])
      (Finset.prod_congr rfl fun ⟨_, hu⟩ _ ↦ by simp [eTwo, hu.1, hu.2])
  have hf : (∏ u : V, f u (eTwo (x₀, y₀, z) u)) =
      A.indicator (1 : Ω → ℝ) x₀ * B.indicator (1 : Ω → ℝ) y₀ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase (Finset.univ.erase v) _ hw,
      Finset.prod_eq_one (fun u hu ↦ by
        simp [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1,
          (Finset.mem_erase.mp hu).1]), mul_one]
    simp [f, eTwo, hvw.symm]
  rw [hμ, hf, smul_eq_mul, measureReal_pi_singleton μ z]
  simp only [eTwo, Equiv.coe_fn_mk]; ring

/-- Any uniform bound `B` on `|weightedHomDensity μ F U f|` over `[-1, 1]`-valued weights bounds
the `L^1` norm of every one-root density `t_v(F, U; ·)`. -/
theorem integral_abs_rootedOneDensity_le_of_weightedHomDensity_le [MeasurableSingletonClass Ω]
    {V : Type*} [Fintype V]
    [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj] {U : Ω → Ω → ℝ} {B : ℝ}
    (hB : ∀ f : V → Ω → ℝ, (∀ v x, |f v x| ≤ 1) → |weightedHomDensity μ F U f| ≤ B)
    (v : V) :
    (∫ x, |rootedOneDensity μ F U v x| ∂μ) ≤ B := by
  let g : Ω → ℝ := fun x ↦ if 0 ≤ rootedOneDensity μ F U v x then 1 else -1
  let f : V → Ω → ℝ := fun u x ↦ if u = v then g x else 1
  have hf : ∀ u x, |f u x| ≤ 1 := fun u x ↦ by dsimp only [f, g]; split_ifs <;> norm_num
  have hint : (∫ x, |rootedOneDensity μ F U v x| ∂μ) = weightedHomDensity μ F U f := by
    rw [weightedHomDensity_rootedOne]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [g]; split_ifs with hx
    · rw [one_mul, abs_of_nonneg hx]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hx)]
  exact hint ▸ (le_abs_self _).trans (hB f hf)

/-- Any uniform bound `B` on `|weightedHomDensity μ F U f|` over `[-1, 1]`-valued weights bounds
the cut norm of every two-root density `t_{u,v}(F, U; ·, ·)` with distinct roots `u ≠ v`. -/
theorem kernelCutNorm_rootedTwoDensity_le_of_weightedHomDensity_le [MeasurableSingletonClass Ω]
    {V : Type*} [Fintype V]
    [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj] {U : Ω → Ω → ℝ} {B : ℝ}
    (hB : ∀ f : V → Ω → ℝ, (∀ w x, |f w x| ≤ 1) → |weightedHomDensity μ F U f| ≤ B)
    {u v : V} (huv : u ≠ v) :
    kernelCutNorm μ (rootedTwoDensity μ F U u v) ≤ B := by
  refine kernelCutNorm_le μ fun A Bset ↦ ?_
  let f : V → Ω → ℝ := fun w x ↦
    if w = u then A.indicator (1 : Ω → ℝ) x else
      if w = v then Bset.indicator (1 : Ω → ℝ) x else 1
  have hf : ∀ w x, |f w x| ≤ 1 := fun w x ↦ by
    dsimp only [f]; split_ifs
    · by_cases hx : x ∈ A <;> simp [hx]
    · by_cases hx : x ∈ Bset <;> simp [hx]
    · norm_num
  rw [← weightedHomDensity_rootedTwo μ F U huv A Bset]
  exact hB f hf

end RootedBounds

section Nonstar

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma rpow_le_rpow_of_le_one {x a b : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ha0 : 0 < a) (hab : a ≤ b) : x ^ b ≤ x ^ a := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.zero_rpow (lt_of_lt_of_le ha0 hab).ne', Real.zero_rpow ha0.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hab

/-- Uniform weighted and rooted density bounds for triangle-free graphs that are not stars with
isolated vertices. -/
theorem lemma_nonstar {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hFtri : F.CliqueFree 3)
    (hFedge : F.edgeFinset.Nonempty) (hFnonstar : ¬ IsStarWithIsolated F)
    (U : Ω → Ω → ℝ) (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1) :
    (∀ f : V → Ω → ℝ, (∀ v x, |f v x| ≤ 1) →
      |weightedHomDensity μ F U f| ≤ nonstarConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ)) ∧
    (∀ v : V, (∫ x, |rootedOneDensity μ F U v x| ∂μ) ≤
      nonstarConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ)) ∧
    (∀ u v : V, u ≠ v →
      kernelCutNorm μ (rootedTwoDensity μ F U u v) ≤
        nonstarConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ)) ∧
    (¬ HasInducedC4 F →
      (∀ f : V → Ω → ℝ, (∀ v x, |f v x| ≤ 1) →
        |weightedHomDensity μ F U f| ≤ 16 * (kernelCutNorm μ U) ^ 2) ∧
      (∀ v : V, (∫ x, |rootedOneDensity μ F U v x| ∂μ) ≤ 16 * (kernelCutNorm μ U) ^ 2) ∧
      (∀ u v : V, u ≠ v →
        kernelCutNorm μ (rootedTwoDensity μ F U u v) ≤ 16 * (kernelCutNorm μ U) ^ 2)) := by
  have hex := exists_adj_of_edgeFinset_nonempty hFedge
  set d : ℝ := kernelCutNorm μ U
  have hd0 : 0 ≤ d := kernelCutNorm_nonneg μ U
  have hd1 : d ≤ 1 := kernelCutNorm_le_of_abs_le μ hUbdd
  have hpow : d ^ 2 ≤ d ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast d 2]; exact rpow_le_rpow_of_le_one hd0 hd1 (by norm_num) (by norm_num)
  have hC16 : 16 * d ^ 2 ≤ nonstarConst * d ^ (3 / 2 : ℝ) :=
    (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd0 _))
  have hCKG : 8 * grothendieckConst * d ^ (3 / 2 : ℝ) ≤ nonstarConst * d ^ (3 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd0 _)
  have hmain : ∀ f : V → Ω → ℝ, (∀ v x, |f v x| ≤ 1) →
      |weightedHomDensity μ F U f| ≤ nonstarConst * d ^ (3 / 2 : ℝ) := fun f hf ↦ by
    rcases exists_induced_P4_twoK2_C4_of_cliqueFree_three hFtri hex hFnonstar with hp | hk | hc
    · exact ((lemma_patterns μ F U hUsymm hUbdd f hf).1 (Or.inl hp)).trans hC16
    · exact ((lemma_patterns μ F U hUsymm hUbdd f hf).1 (Or.inr hk)).trans hC16
    · exact ((lemma_patterns μ F U hUsymm hUbdd f hf).2 hc).trans hCKG
  refine ⟨hmain, integral_abs_rootedOneDensity_le_of_weightedHomDensity_le μ hmain,
    fun u v huv ↦ kernelCutNorm_rootedTwoDensity_le_of_weightedHomDensity_le μ hmain huv,
    fun hFc4 ↦ ?_⟩
  have hmain16 : ∀ f : V → Ω → ℝ, (∀ v x, |f v x| ≤ 1) →
      |weightedHomDensity μ F U f| ≤ 16 * d ^ 2 := fun f hf ↦
    (lemma_patterns μ F U hUsymm hUbdd f hf).1
      (exists_induced_P4_twoK2_of_cliqueFree_three hFtri hex hFnonstar hFc4)
  exact ⟨hmain16, integral_abs_rootedOneDensity_le_of_weightedHomDensity_le μ hmain16,
    fun u v huv ↦ kernelCutNorm_rootedTwoDensity_le_of_weightedHomDensity_le μ hmain16 huv⟩

end Nonstar

section PawDiamond

private def pawGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ s(i, j) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2)} : Finset (Sym2 (Fin 4)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by simpa only [Sym2.eq_swap] using h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelPawGraph : DecidableRel pawGraph.Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

private def diamondGraph : SimpleGraph (Fin 4) where
  Adj i j :=
    i ≠ j ∧ s(i, j) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3)} : Finset (Sym2 (Fin 4)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by simpa only [Sym2.eq_swap] using h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelDiamondGraph : DecidableRel diamondGraph.Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma abs_weightedHomDensity_paw_le {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x)
    (hUbdd : ∀ x y, |U x y| ≤ 1) (g : Fin 4 → Ω → ℝ) (hg : ∀ a x, |g a x| ≤ 1) :
    |weightedHomDensity μ pawGraph U g| ≤
      2 * Real.sqrt (8 * grothendieckConst) * (kernelCutNorm μ U) ^ (5 / 4 : ℝ) := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  have hedge : pawGraph.edgeFinset = {s(0, 1), s(0, 2), s(0, 3), s(1, 2)} := by decide
  let h : Ω → ℝ := fun x₀ ↦ g 0 x₀ * kernelOp μ U (g 3) x₀
  have heq : weightedHomDensity μ pawGraph U g =
      ∫ x₀, ∫ x₁, ∫ x₂, h x₀ * U x₀ x₁ * g 1 x₁ * U x₁ x₂ * g 2 x₂ * U x₂ x₀ ∂μ ∂μ ∂μ := by
    rw [weightedHomDensity_eq_sum, Fintype.sum_equiv finFourEquiv _ (fun p : Ω × Ω × Ω × Ω ↦
      μ.real {p.1} * μ.real {p.2.1} * μ.real {p.2.2.1} *
        (g 0 p.1 * (μ.real {p.2.2.2} * U p.1 p.2.2.2 * g 3 p.2.2.2) *
          U p.1 p.2.1 * g 1 p.2.1 * U p.2.1 p.2.2.1 * g 2 p.2.2.1 * U p.2.2.1 p.1))]
    · simp only [Fintype.sum_prod_type, integral_eq_sum, kernelOp_eq_sum, h, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · intro x
      rw [hedge, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton,
        kernelEdgeFactor_mk_of_symm hUsymm, kernelEdgeFactor_mk_of_symm hUsymm,
        kernelEdgeFactor_mk_of_symm hUsymm, kernelEdgeFactor_mk_of_symm hUsymm,
        Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [finFourEquiv, Equiv.coe_fn_mk]; rw [hUsymm (x 0) (x 2)]; ring
  set d : ℝ := kernelCutNorm μ U
  have hd0 : 0 ≤ d := kernelCutNorm_nonneg μ U
  have hg3_sq : (∫ y, g 3 y ^ 2 ∂μ) ≤ 1 := by
    rw [integral_eq_sum]
    exact (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      ((sq_le_one_iff_abs_le_one _).2 (hg 3 y)) measureReal_nonneg).trans_eq
      (by simp only [mul_one, sum_measureReal_singleton])
  have hh_sq : (∫ x, h x ^ 2 ∂μ) ≤ 4 * d := by
    have hpt : (∫ x, h x ^ 2 ∂μ) ≤ ∫ x, (kernelOp μ U (g 3) x) ^ 2 ∂μ := by
      simp only [integral_eq_sum]
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      dsimp only [h]; rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right ((sq_le_one_iff_abs_le_one _).2 (hg 0 x))
        (sq_nonneg _)).trans_eq (one_mul _)
    exact hpt.trans ((integral_kernelOp_sq_le μ hUsymm hUbdd (g 3)).trans
      ((mul_le_mul_of_nonneg_left hg3_sq (by positivity)).trans_eq (mul_one _)))
  have hsqrt_h : Real.sqrt (∫ x, h x ^ 2 ∂μ) ≤ 2 * Real.sqrt d :=
    (Real.sqrt_le_sqrt hh_sq).trans_eq (by
      rw [show (4 : ℝ) * d = 2 ^ 2 * d by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)])
  have hsqrt_tr : Real.sqrt (tracePowFour μ U) ≤
      Real.sqrt (8 * grothendieckConst) * Real.sqrt (d ^ (3 / 2 : ℝ)) :=
    (Real.sqrt_le_sqrt (lemma_fourthtrace μ U hUsymm hUbdd).2).trans_eq
      (Real.sqrt_mul (x := 8 * grothendieckConst)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) grothendieckConst_pos.le) _)
  have hrpow : Real.sqrt d * Real.sqrt (d ^ (3 / 2 : ℝ)) = d ^ (5 / 4 : ℝ) := by
    rcases eq_or_lt_of_le hd0 with hd_eq | hd_pos
    · simp [← hd_eq, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hd0, ← Real.rpow_add hd_pos]
      norm_num
  rw [heq]
  exact (abs_trace_three_weighted_le μ hUsymm hUbdd (h := h) (hg 1) (hg 2)).trans
    ((mul_le_mul hsqrt_h hsqrt_tr (Real.sqrt_nonneg _)
      (mul_nonneg two_pos.le (Real.sqrt_nonneg _))).trans_eq
      (by rw [← hrpow]; ring))

private lemma abs_weightedHomDensity_diamond_le {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x)
    (hUbdd : ∀ x y, |U x y| ≤ 1) (g : Fin 4 → Ω → ℝ) (hg : ∀ a x, |g a x| ≤ 1) :
    |weightedHomDensity μ diamondGraph U g| ≤
      8 * grothendieckConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ) := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  have hedge : diamondGraph.edgeFinset = {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3)} := by
    decide
  let Q : Fin 4 → Ω → Ω → ℝ := fun i x y ↦ ∑ z : Ω, μ.real {z} * g i z * U x z * U z y
  let L : Ω × Ω → ℝ := fun p ↦ Real.sqrt (μ.real {p.1}) * Real.sqrt (μ.real {p.2}) * Q 2 p.1 p.2
  let R : Ω × Ω → ℝ := fun p ↦ Real.sqrt (μ.real {p.1}) * Real.sqrt (μ.real {p.2}) * Q 3 p.1 p.2
  have heq : weightedHomDensity μ diamondGraph U g =
      ∑ p : Ω × Ω, g 0 p.1 * g 1 p.2 * U p.1 p.2 * L p * R p := by
    rw [weightedHomDensity_eq_sum, Fintype.sum_equiv finFourEquiv _ (fun p : Ω × Ω × Ω × Ω ↦
      g 0 p.1 * g 1 p.2.1 * U p.1 p.2.1 *
        (Real.sqrt (μ.real {p.1}) * Real.sqrt (μ.real {p.2.1}) *
          (μ.real {p.2.2.1} * g 2 p.2.2.1 * U p.1 p.2.2.1 * U p.2.2.1 p.2.1)) *
        (Real.sqrt (μ.real {p.1}) * Real.sqrt (μ.real {p.2.1}) *
          (μ.real {p.2.2.2} * g 3 p.2.2.2 * U p.1 p.2.2.2 * U p.2.2.2 p.2.1)))]
    · simp only [Fintype.sum_prod_type, L, R, Q]
      refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
      have hprod : g 0 x₀ * g 1 x₁ * U x₀ x₁ *
            (Real.sqrt (μ.real {x₀}) * Real.sqrt (μ.real {x₁}) *
              ∑ x₂, μ.real {x₂} * g 2 x₂ * U x₀ x₂ * U x₂ x₁) *
            (Real.sqrt (μ.real {x₀}) * Real.sqrt (μ.real {x₁}) *
              ∑ x₃, μ.real {x₃} * g 3 x₃ * U x₀ x₃ * U x₃ x₁) =
          (∑ x₂, g 0 x₀ * g 1 x₁ * U x₀ x₁ *
            (Real.sqrt (μ.real {x₀}) * Real.sqrt (μ.real {x₁}) *
              (μ.real {x₂} * g 2 x₂ * U x₀ x₂ * U x₂ x₁))) *
          (∑ x₃, Real.sqrt (μ.real {x₀}) * Real.sqrt (μ.real {x₁}) *
            (μ.real {x₃} * g 3 x₃ * U x₀ x₃ * U x₃ x₁)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
      rw [hprod, Finset.sum_mul_sum]
    · intro x
      rw [hedge, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        kernelEdgeFactor_mk_of_symm hUsymm, kernelEdgeFactor_mk_of_symm hUsymm,
        kernelEdgeFactor_mk_of_symm hUsymm, kernelEdgeFactor_mk_of_symm hUsymm,
        kernelEdgeFactor_mk_of_symm hUsymm, Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [finFourEquiv, Equiv.coe_fn_mk]
      have h0 := Real.mul_self_sqrt (measureReal_nonneg : 0 ≤ μ.real {x 0})
      have h1 := Real.mul_self_sqrt (measureReal_nonneg : 0 ≤ μ.real {x 1})
      rw [hUsymm (x 1) (x 2), hUsymm (x 1) (x 3)]
      calc μ.real {x 0} * μ.real {x 1} * μ.real {x 2} * μ.real {x 3} *
            (U (x 0) (x 1) * (U (x 0) (x 2) * (U (x 0) (x 3) * (U (x 2) (x 1) * U (x 3) (x 1))))) *
            (g 0 (x 0) * g 1 (x 1) * g 2 (x 2) * g 3 (x 3))
          = g 0 (x 0) * g 1 (x 1) * U (x 0) (x 1) * ((Real.sqrt (μ.real {x 0}) *
              Real.sqrt (μ.real {x 0})) * (Real.sqrt (μ.real {x 1}) * Real.sqrt (μ.real {x 1}))) *
              (μ.real {x 2} * g 2 (x 2) * U (x 0) (x 2) * U (x 2) (x 1)) *
              (μ.real {x 3} * g 3 (x 3) * U (x 0) (x 3) * U (x 3) (x 1)) := by rw [h0, h1]; ring
        _ = _ := by ring
  have hQ_sq : ∀ i : Fin 4, ∑ p : Ω × Ω, |Real.sqrt (μ.real {p.1}) *
      Real.sqrt (μ.real {p.2}) * Q i p.1 p.2| ^ 2 ≤ tracePowFour μ U := fun i ↦ by
    simp only [sq_abs, Fintype.sum_prod_type]
    have hrew : ∑ x : Ω, ∑ y : Ω,
          (Real.sqrt (μ.real {x}) * Real.sqrt (μ.real {y}) * Q i x y) ^ 2 =
        ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} * (Q i x y) ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        rw [mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg]
    exact hrew ▸ sum_sq_weighted_two_step_le μ hUsymm (hg i)
  have habs_le : |∑ p : Ω × Ω, g 0 p.1 * g 1 p.2 * U p.1 p.2 * L p * R p| ≤
      ∑ p : Ω × Ω, |L p| * |R p| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
      rw [abs_mul, abs_mul]
      have hpre := abs_mul_le_one (abs_mul_le_one (hg 0 p.1) (hg 1 p.2)) (hUbdd p.1 p.2)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpre (abs_nonneg _))
        (abs_nonneg _)).trans_eq (by rw [one_mul]))
  have htr0 : 0 ≤ tracePowFour μ U := tracePowFour_nonneg μ hUsymm
  have hsq : (∑ p : Ω × Ω, |L p| * |R p|) ^ 2 ≤ (tracePowFour μ U) ^ 2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p ↦ |L p|) (fun p ↦ |R p|)).trans
      ((mul_le_mul (hQ_sq 2) (hQ_sq 3) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) htr0).trans_eq
        (sq _).symm)
  exact (heq ▸ habs_le.trans (le_of_pow_le_pow_left₀ (by norm_num) htr0 hsq)).trans
    (lemma_fourthtrace μ U hUsymm hUbdd).2

/-- Weighted homomorphism density bound for graphs containing an induced paw. -/
theorem abs_weightedHomDensity_le_of_hasInducedPaw {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {U : Ω → Ω → ℝ}
    (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1)
    (hF : HasInducedPaw F) {f : V → Ω → ℝ} (hf : ∀ v x, |f v x| ≤ 1) :
    |weightedHomDensity μ F U f| ≤
      2 * Real.sqrt (8 * grothendieckConst) * (kernelCutNorm μ U) ^ (5 / 4 : ℝ) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ebc, eac, ead, nbd, ncd⟩ := hF
  let ι : Fin 4 ↪ V := finFourEmbedding a b c d hab hac had hbc hbd hcd
  have hι : ∀ i j : Fin 4, F.Adj (ι i) (ι j) ↔ pawGraph.Adj i j := fun i j ↦ by
    have ndb : ¬ F.Adj d b := fun h ↦ nbd h.symm
    have ndc : ¬ F.Adj d c := fun h ↦ ncd h.symm
    fin_cases i <;> fin_cases j <;>
      dsimp only [ι, finFourEmbedding, finFourMap] <;> first
      | exact iff_of_false F.irrefl (by decide)
      | exact iff_of_true eab (by decide) | exact iff_of_true eab.symm (by decide)
      | exact iff_of_true ebc (by decide) | exact iff_of_true ebc.symm (by decide)
      | exact iff_of_true eac (by decide) | exact iff_of_true eac.symm (by decide)
      | exact iff_of_true ead (by decide) | exact iff_of_true ead.symm (by decide)
      | exact iff_of_false nbd (by decide) | exact iff_of_false ndb (by decide)
      | exact iff_of_false ncd (by decide) | exact iff_of_false ndc (by decide)
  exact abs_weightedHomDensity_le_of_induced μ hUsymm hUbdd ι hι hf
    (abs_weightedHomDensity_paw_le μ hUsymm hUbdd)

/-- Weighted homomorphism density bound for graphs containing an induced diamond. -/
theorem abs_weightedHomDensity_le_of_hasInducedDiamond {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {U : Ω → Ω → ℝ}
    (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1)
    (hF : HasInducedDiamond F) {f : V → Ω → ℝ} (hf : ∀ v x, |f v x| ≤ 1) :
    |weightedHomDensity μ F U f| ≤
      8 * grothendieckConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, eac, ebc, ead, ebd, ncd⟩ := hF
  let ι : Fin 4 ↪ V := finFourEmbedding a b c d hab hac had hbc hbd hcd
  have hι : ∀ i j : Fin 4, F.Adj (ι i) (ι j) ↔ diamondGraph.Adj i j := fun i j ↦ by
    have ndc : ¬ F.Adj d c := fun h ↦ ncd h.symm
    fin_cases i <;> fin_cases j <;>
      dsimp only [ι, finFourEmbedding, finFourMap] <;> first
      | exact iff_of_false F.irrefl (by decide)
      | exact iff_of_true eab (by decide) | exact iff_of_true eab.symm (by decide)
      | exact iff_of_true eac (by decide) | exact iff_of_true eac.symm (by decide)
      | exact iff_of_true ebc (by decide) | exact iff_of_true ebc.symm (by decide)
      | exact iff_of_true ead (by decide) | exact iff_of_true ead.symm (by decide)
      | exact iff_of_true ebd (by decide) | exact iff_of_true ebd.symm (by decide)
      | exact iff_of_false ncd (by decide) | exact iff_of_false ndc (by decide)
  exact abs_weightedHomDensity_le_of_induced μ hUsymm hUbdd ι hι hf
    (abs_weightedHomDensity_diamond_le μ hUsymm hUbdd)

/-- Pattern-density bounds for graphs containing an induced paw or diamond. -/
theorem lemma_pawdiamond {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (U : Ω → Ω → ℝ) (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1)
    (f : V → Ω → ℝ) (hf : ∀ v x, |f v x| ≤ 1) :
    (HasInducedPaw F →
      |weightedHomDensity μ F U f| ≤
        2 * Real.sqrt (8 * grothendieckConst) * (kernelCutNorm μ U) ^ (5 / 4 : ℝ)) ∧
    (HasInducedDiamond F →
      |weightedHomDensity μ F U f| ≤
        8 * grothendieckConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ)) :=
  ⟨fun hp ↦ abs_weightedHomDensity_le_of_hasInducedPaw μ hUsymm hUbdd hp hf,
   fun hd ↦ abs_weightedHomDensity_le_of_hasInducedDiamond μ hUsymm hUbdd hd hf⟩

end PawDiamond

section WolkAndFivePatterns

/-- **Wolk's universal-vertex lemma**: every finite connected `(P_4, C_4)`-free simple graph has
a universal vertex adjacent to all other vertices. -/
theorem exists_universal_vertex_of_connected_P4Free_C4Free {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hp4 : ¬ HasInducedP4 G) (hc4 : ¬ HasInducedC4 G) :
    ∃ v : V, ∀ w : V, w ≠ v → G.Adj v w := by
  classical
  let _instV : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun w ↦ G.degree w) Finset.univ_nonempty
  refine ⟨v, fun w hw ↦ ?_⟩
  by_contra hnv
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w
  have extractTwo : ∀ (q : G.Walk v w), q.length = G.dist v w → 1 < G.dist v w →
      ∃ u x : V, G.Adj v u ∧ G.Adj u x ∧ v ≠ x ∧ ¬ G.Adj v x := fun q hq hq1 ↦
    match q with
    | .nil | .cons _ .nil => by simp [← hq] at hq1
    | .cons (v := u) hvu (.cons (v := x) hux q₂) => by
      have hvx : v ≠ x := fun h ↦ by
        subst h; have := G.dist_le q₂; simp only [SimpleGraph.Walk.length_cons] at hq; lia
      have hnvx : ¬ G.Adj v x := fun hadj ↦ by
        have hle : G.dist v w ≤ q₂.length + 1 := G.dist_le (SimpleGraph.Walk.cons hadj q₂)
        simp only [SimpleGraph.Walk.length_cons] at hq; omega
      exact ⟨u, x, hvu, hux, hvx, hnvx⟩
  obtain ⟨u, x, hvu, hux, hvx, hnvx⟩ :=
    extractTwo p hp (hconn.one_lt_dist_of_ne_of_not_adj hw.symm hnv)
  set Nv : Finset V := G.neighborFinset v
  set Nu : Finset V := G.neighborFinset u
  have hsdiff : (Nu \ Nv).card ≤ (Nv \ Nu).card := by
    have hdeg : Nu.card ≤ Nv.card := by
      simpa [Nv, Nu, SimpleGraph.card_neighborFinset_eq_degree] using hv_max u (Finset.mem_univ u)
    have h1 := Finset.card_sdiff_add_card_inter Nu Nv
    have h2 := Finset.card_sdiff_add_card_inter Nv Nu
    rw [Finset.inter_comm] at h1; omega
  have h2_le : 2 ≤ (Nv \ Nu).card := by
    have hsub : ({v, x} : Finset V) ⊆ Nu \ Nv := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨by simp [Nu, hvu.symm], by simp [Nv]⟩
      · exact Finset.mem_sdiff.mpr ⟨by simp [Nu, hux], by simp [Nv, hnvx]⟩
    exact ((Finset.card_pair hvx) ▸ Finset.card_le_card hsub).trans hsdiff
  have hu_mem : u ∈ Nv \ Nu := Finset.mem_sdiff.mpr ⟨by simp [Nv, hvu], by simp [Nu]⟩
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu_mem]; omega)
  have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
  have hvy : G.Adj v y := by simpa [Nv] using (Finset.mem_sdiff.mp (Finset.mem_erase.mp hy).2).1
  have hnuy : ¬ G.Adj u y := by simpa [Nu] using (Finset.mem_sdiff.mp (Finset.mem_erase.mp hy).2).2
  by_cases hyx_adj : G.Adj y x
  · exact hc4 ⟨y, v, u, x, hvy.ne', hyu, fun h ↦ hnvx (h ▸ hvy), hvu.ne, hvx, hux.ne,
      hvy.symm, hvu, hux, hyx_adj.symm, fun h ↦ hnuy h.symm, hnvx⟩
  · exact hp4 ⟨y, v, u, x, hvy.ne', hyu, fun h ↦ hnvx (h ▸ hvy), hvu.ne, hvx, hux.ne,
      hvy.symm, hvu, hux, fun h ↦ hnuy h.symm, hyx_adj, hnvx⟩

/-- Every finite graph with at least one edge that is neither a star with isolated vertices nor a
clique with isolated vertices contains an induced copy of `P_4`, `2K_2`, `C_4`, the paw, or the
diamond. -/
theorem exists_fivePattern_of_not_star_not_clique {V : Type*} [Finite V] {F : SimpleGraph V}
    (hFedge : ∃ u v, F.Adj u v) (hFnonstar : ¬ IsStarWithIsolated F)
    (hFnonclique : ¬ IsCliqueWithIsolated F) :
    HasInducedP4 F ∨ HasInducedTwoK2 F ∨ HasInducedC4 F ∨
      HasInducedPaw F ∨ HasInducedDiamond F := by
  classical
  by_contra hnone; push Not at hnone
  obtain ⟨hNoP4, hNo2K2, hNoC4, hNoPaw, hNoDiam⟩ := hnone
  obtain ⟨u₀, v₀, huv₀⟩ := hFedge
  let C : F.ConnectedComponent := F.connectedComponentMk u₀
  have hu₀C : u₀ ∈ C.supp := by simp [C]
  have hv₀C : v₀ ∈ C.supp := (C.mem_supp_congr_adj huv₀).mp hu₀C
  have hsupp_of_adj : ∀ a b, F.Adj a b → a ∈ C.supp ∧ b ∈ C.supp := fun a b hab ↦ by
    by_contra hnot
    have ha : a ∉ C.supp := fun h ↦ hnot ⟨h, (C.mem_supp_congr_adj hab).mp h⟩
    have hb : b ∉ C.supp := fun h ↦ hnot ⟨(C.mem_supp_congr_adj hab).mpr h, h⟩
    exact hNo2K2 ⟨u₀, v₀, a, b, huv₀.ne, fun h ↦ ha (h ▸ hu₀C), fun h ↦ hb (h ▸ hu₀C),
      fun h ↦ ha (h ▸ hv₀C), fun h ↦ hb (h ▸ hv₀C), hab.ne, huv₀, hab,
      fun h ↦ ha ((C.mem_supp_congr_adj h).mp hu₀C), fun h ↦ hb ((C.mem_supp_congr_adj h).mp hu₀C),
      fun h ↦ ha ((C.mem_supp_congr_adj h).mp hv₀C), fun h ↦ hb ((C.mem_supp_congr_adj h).mp hv₀C)⟩
  obtain ⟨v, hv_univ⟩ := exists_universal_vertex_of_connected_P4Free_C4Free
    C.connected_toSimpleGraph
    (fun ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7⟩ ↦ hNoP4 ⟨a.1, b.1, c.1, d.1,
      Subtype.coe_ne_coe.mpr h1, Subtype.coe_ne_coe.mpr h2, Subtype.coe_ne_coe.mpr h3,
      Subtype.coe_ne_coe.mpr h4, Subtype.coe_ne_coe.mpr h5, Subtype.coe_ne_coe.mpr h6, h7⟩)
    (fun ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7⟩ ↦ hNoC4 ⟨a.1, b.1, c.1, d.1,
      Subtype.coe_ne_coe.mpr h1, Subtype.coe_ne_coe.mpr h2, Subtype.coe_ne_coe.mpr h3,
      Subtype.coe_ne_coe.mpr h4, Subtype.coe_ne_coe.mpr h5, Subtype.coe_ne_coe.mpr h6, h7⟩)
  by_cases hRest : ∃ a b : C, a ≠ v ∧ b ≠ v ∧ F.Adj a.1 b.1
  · obtain ⟨a, b, hav, hbv, hab⟩ := hRest
    have h_ab : ∀ w : C, w ≠ v → w ≠ a → w ≠ b → F.Adj a.1 w.1 ∧ F.Adj b.1 w.1 :=
      fun w hwv hwa hwb ↦ by
        by_cases haw : F.Adj a.1 w.1 <;> by_cases hbw : F.Adj b.1 w.1
        · exact ⟨haw, hbw⟩
        · exact False.elim (hNoDiam ⟨v.1, a.1, b.1, w.1, Subtype.coe_ne_coe.mpr hav.symm,
            Subtype.coe_ne_coe.mpr hbv.symm, Subtype.coe_ne_coe.mpr hwv.symm, hab.ne,
            Subtype.coe_ne_coe.mpr hwa.symm, Subtype.coe_ne_coe.mpr hwb.symm,
            hv_univ a hav, hv_univ b hbv, hab, hv_univ w hwv, haw, hbw⟩)
        · exact False.elim (hNoDiam ⟨v.1, b.1, a.1, w.1, Subtype.coe_ne_coe.mpr hbv.symm,
            Subtype.coe_ne_coe.mpr hav.symm, Subtype.coe_ne_coe.mpr hwv.symm, hab.ne.symm,
            Subtype.coe_ne_coe.mpr hwb.symm, Subtype.coe_ne_coe.mpr hwa.symm,
            hv_univ b hbv, hv_univ a hav, hab.symm, hv_univ w hwv, hbw, haw⟩)
        · exact False.elim (hNoPaw ⟨v.1, a.1, b.1, w.1, Subtype.coe_ne_coe.mpr hav.symm,
            Subtype.coe_ne_coe.mpr hbv.symm, Subtype.coe_ne_coe.mpr hwv.symm, hab.ne,
            Subtype.coe_ne_coe.mpr hwa.symm, Subtype.coe_ne_coe.mpr hwb.symm,
            hv_univ a hav, hab, hv_univ b hbv, hv_univ w hwv, haw, hbw⟩)
    have hcomplete : ∀ w z : C, w ≠ z → F.Adj w.1 z.1 := by
      intro w z hwz
      by_cases hwv : w = v; · subst hwv; exact hv_univ z hwz.symm
      by_cases hzv : z = v; · subst hzv; exact (hv_univ w hwz).symm
      by_cases hwa : w = a
      · subst hwa; exact by_cases (fun h : z = b ↦ h ▸ hab) (fun h ↦ (h_ab z hzv hwz.symm h).1)
      by_cases hwb : w = b
      · subst hwb; exact by_cases (fun h : z = a ↦ h ▸ hab.symm) (fun h ↦ (h_ab z hzv h hwz.symm).2)
      by_cases hza : z = a; · exact hza ▸ (h_ab w hwv hwa hwb).1.symm
      by_cases hzb : z = b; · exact hzb ▸ (h_ab w hwv hwa hwb).2.symm
      by_contra hnwz
      exact hNoDiam ⟨a.1, b.1, w.1, z.1, hab.ne, Subtype.coe_ne_coe.mpr (Ne.symm hwa),
        Subtype.coe_ne_coe.mpr (Ne.symm hza), Subtype.coe_ne_coe.mpr (Ne.symm hwb),
        Subtype.coe_ne_coe.mpr (Ne.symm hzb), Subtype.coe_ne_coe.mpr hwz, hab,
        (h_ab w hwv hwa hwb).1, (h_ab w hwv hwa hwb).2, (h_ab z hzv hza hzb).1,
        (h_ab z hzv hza hzb).2, hnwz⟩
    let S : Finset V := C.supp.toFinite.toFinset
    have hS : ∀ x, x ∈ S ↔ x ∈ C.supp := fun x ↦ by simp [S]
    have hcard : 2 ≤ S.card := (Finset.card_pair huv₀.ne) ▸ Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact (hS _).2 (by assumption)
    exact hFnonclique ⟨S, hcard, fun x y ↦ ⟨
      fun hxy ↦ ⟨hxy.ne, (hS x).2 (hsupp_of_adj x y hxy).1, (hS y).2 (hsupp_of_adj x y hxy).2⟩,
      fun ⟨hxy, hx, hy⟩ ↦ hcomplete ⟨x, (hS x).1 hx⟩ ⟨y, (hS y).1 hy⟩
        (Subtype.coe_ne_coe.mp hxy)⟩⟩
  · push Not at hRest
    refine hFnonstar ⟨⟨u₀, v₀, huv₀⟩, v.1, fun x y hxy ↦ ?_⟩
    obtain ⟨hx, hy⟩ := hsupp_of_adj x y hxy
    by_contra hnot; push Not at hnot
    exact hRest ⟨x, hx⟩ ⟨y, hy⟩ (Subtype.coe_ne_coe.mp hnot.1) (Subtype.coe_ne_coe.mp hnot.2) hxy

/-- Five-pattern structural theorem and uniform `d^{5/4}` weighted and two-root density bounds
for graphs with at least one edge that are neither stars nor cliques with isolated vertices. -/
theorem lemma_fivepatterns {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hFedge : F.edgeFinset.Nonempty)
    (hFnonstar : ¬ IsStarWithIsolated F) (hFnonclique : ¬ IsCliqueWithIsolated F)
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → Ω → ℝ) (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1) :
    (HasInducedP4 F ∨ HasInducedTwoK2 F ∨ HasInducedC4 F ∨ HasInducedPaw F ∨
      HasInducedDiamond F) ∧
    (∀ f : V → Ω → ℝ, (∀ v x, |f v x| ≤ 1) →
      |weightedHomDensity μ F U f| ≤ patternConst * (kernelCutNorm μ U) ^ (5 / 4 : ℝ)) ∧
    (∀ u v : V, u ≠ v →
      kernelCutNorm μ (rootedTwoDensity μ F U u v) ≤
        patternConst * (kernelCutNorm μ U) ^ (5 / 4 : ℝ)) := by
  have hfive := exists_fivePattern_of_not_star_not_clique
    (exists_adj_of_edgeFinset_nonempty hFedge) hFnonstar hFnonclique
  set d : ℝ := kernelCutNorm μ U
  have hd0 : 0 ≤ d := kernelCutNorm_nonneg μ U
  have hd1 : d ≤ 1 := kernelCutNorm_le_of_abs_le μ hUbdd
  have hC16 : 16 * d ^ 2 ≤ patternConst * d ^ (5 / 4 : ℝ) := by
    have hp : d ^ 2 ≤ d ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_natCast d 2]; exact rpow_le_rpow_of_le_one hd0 hd1 (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd0 _))
  have hCKG : 8 * grothendieckConst * d ^ (3 / 2 : ℝ) ≤ patternConst * d ^ (5 / 4 : ℝ) :=
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le_one hd0 hd1 (by norm_num) (by norm_num))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) grothendieckConst_pos.le)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg hd0 _))
  have hCpaw : 2 * Real.sqrt (8 * grothendieckConst) * d ^ (5 / 4 : ℝ) ≤
      patternConst * d ^ (5 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg hd0 _)
  have hmain : ∀ f : V → Ω → ℝ, (∀ v x, |f v x| ≤ 1) →
      |weightedHomDensity μ F U f| ≤ patternConst * d ^ (5 / 4 : ℝ) := fun f hf ↦ by
    rcases hfive with hp4 | hk2 | hc4 | hpaw | hdiam
    · exact ((lemma_patterns μ F U hUsymm hUbdd f hf).1 (Or.inl hp4)).trans hC16
    · exact ((lemma_patterns μ F U hUsymm hUbdd f hf).1 (Or.inr hk2)).trans hC16
    · exact ((lemma_patterns μ F U hUsymm hUbdd f hf).2 hc4).trans hCKG
    · exact ((lemma_pawdiamond μ F U hUsymm hUbdd f hf).1 hpaw).trans hCpaw
    · exact ((lemma_pawdiamond μ F U hUsymm hUbdd f hf).2 hdiam).trans hCKG
  exact ⟨hfive, hmain,
    fun u v huv ↦ kernelCutNorm_rootedTwoDensity_le_of_weightedHomDensity_le μ hmain huv⟩

end WolkAndFivePatterns

end Papers.arxiv_2610_39317

end
