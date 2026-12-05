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

public import Papers.arxiv_2610_39317.GeneralLocalMaps
public import Papers.arxiv_2610_39317.InducedPatterns

/-!
# Large-Star Bounds and Edge Substitution

Two-root cut-norm bounds for stars with at least three edges (`lem:largestars`), explicit graph
edge substitution replacing an oriented edge of `F₁` by a two-rooted graph `F₂`, Fubini
identification of `selectedEdgeMap` on a two-root density, non-completeness of the nonisolated part
of the substituted graph, and the superlinear-plus-degree-variance bound (`lem:substitution`) from
Jun Yue's *"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».lemma_largestars`: Cut-norm bound `A_2 + 2 √(A_2 d)` for any two-root
  density of a star with at least three edges plus isolated vertices.
* `Papers.«arxiv-2610.39317».substMap`, `Papers.«arxiv-2610.39317».edgeSubstGraph`: Vertex
  identification map and simple graph obtained by deleting `s(i, j)` from `F₁` and identifying
  `(b₂, c₂)` of `F₂` with `(i, j)`.
* `Papers.«arxiv-2610.39317».selectedEdgeMap_rootedTwoDensity_eq`: Exact Fubini identity expressing
  `selectedEdgeMap` applied to `rootedTwoDensity` as a two-root density of `edgeSubstGraph`.
* `Papers.«arxiv-2610.39317».not_isCliqueWithIsolated_edgeSubstGraph`: Non-clique property of the
  nonisolated part of `edgeSubstGraph` when `F₁` and `F₂` each have at least two edges.
* `Papers.«arxiv-2610.39317».substConst`, `Papers.«arxiv-2610.39317».lemma_substitution`: Absolute
  constant `max patternConst 2` and cut-norm bound for composed selected-edge and two-root kernels.

## Source correspondence

Lemmas `lem:largestars` and `lem:substitution` in Section 3.2 of
`linear_quasirandomness_clean.tex`.
-/

public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

section LargeStars

private lemma integral_fintype_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    ∫ x, f x ∂μ = ∑ x : Ω, μ.real {x} * f x := by
  rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]

private lemma integral_pi_fintype_eq_sum {Ω ι : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : (ι → Ω) → ℝ) :
    ∫ x : ι → Ω, F x ∂(Measure.pi fun _ : ι ↦ μ) =
      ∑ x : ι → Ω, (∏ i : ι, μ.real {x i}) * F x := by
  rw [integral_fintype Integrable.of_finite]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private def splitOneEquiv {Ω V : Type*} [DecidableEq V] (v₀ : V) :
    Ω × ({u : V // u ≠ v₀} → Ω) ≃ (V → Ω) where
  toFun p u := if h : u = v₀ then p.1 else p.2 ⟨u, h⟩
  invFun x := (x v₀, fun u ↦ x u.1)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext
    · simp
    · rename_i u; simp [u.2]
  right_inv x := by
    ext u; dsimp only
    by_cases h : u = v₀ <;> simp [h]

private lemma prod_measureReal_splitOneEquiv {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] (μ : Measure Ω) (v₀ : V)
    (z : Ω) (y : {u : V // u ≠ v₀} → Ω) :
    (∏ u : V, μ.real {splitOneEquiv v₀ (z, y) u}) =
      μ.real {z} * ∏ u : {u : V // u ≠ v₀}, μ.real {y u} := by
  set fn := splitOneEquiv v₀ (z, y)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
  have hv₀ : fn v₀ = z := by simp [fn, splitOneEquiv]
  rw [hv₀]; congr 1
  exact Finset.prod_bij (fun u hu ↦ ⟨u, Finset.ne_of_mem_erase hu⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun u _ ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    fun u hu ↦ by simp [fn, splitOneEquiv, Finset.ne_of_mem_erase hu]

private lemma star_edgeFinset_eq_image {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {v₀ : V}
    (hv₀ : ∀ u w, F.Adj u w → u = v₀ ∨ w = v₀) :
    F.edgeFinset = (F.neighborFinset v₀).image (fun u ↦ s(v₀, u)) := by
  ext e; simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, SimpleGraph.mem_neighborFinset]
  refine ⟨fun he ↦ ?_, ?_⟩
  · rcases e with ⟨a, d⟩
    have hadj : F.Adj a d := F.mem_edgeSet.mp he
    rcases hv₀ a d hadj with rfl | rfl
    · exact ⟨d, hadj, rfl⟩
    · exact ⟨a, hadj.symm, Sym2.eq_swap⟩
  · rintro ⟨u, hadj, rfl⟩
    exact F.mem_edgeSet.mpr hadj

private lemma star_injOn_neighborFinset {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (v₀ : V) :
    Set.InjOn (fun u : V ↦ s(v₀, u)) (F.neighborFinset v₀) := fun u₁ _ u₂ hu₂ heq ↦ by
  have hne₂ : u₂ ≠ v₀ := (F.mem_neighborFinset v₀ u₂).mp hu₂ |>.ne'
  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · exact absurd h1.symm hne₂

private lemma star_weightedHomDensity_eq {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj] {v₀ : V}
    (hv₀ : ∀ u w, F.Adj u w → u = v₀ ∨ w = v₀)
    {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x) (w : V → Ω → ℝ) :
    weightedHomDensity μ F U w =
      ∫ z : Ω, w v₀ z *
        (∏ u : {u : V // u ≠ v₀},
          if F.Adj v₀ u.1 then kernelOp μ U (w u.1) z else ∫ y, w u.1 y ∂μ) ∂μ := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let R := {u : V // u ≠ v₀}
  have hstar_img := star_edgeFinset_eq_image F hv₀
  have hinj := star_injOn_neighborFinset F v₀
  rw [weightedHomDensity_def, integral_pi_fintype_eq_sum μ,
    ← (splitOneEquiv (Ω := Ω) v₀).sum_comp, Fintype.sum_prod_type, integral_fintype_eq_sum μ]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hprod_R : (∏ u : R, if F.Adj v₀ u.1 then kernelOp μ U (w u.1) z else ∫ y, w u.1 y ∂μ) =
      ∫ y : R → Ω,
        (∏ u : R, (if F.Adj v₀ u.1 then U z (y u) else 1) * w u.1 (y u))
        ∂(Measure.pi fun _ : R ↦ μ) := by
    rw [integral_pi_prod_eq_prod_integral μ
      (fun (u : R) t ↦ (if F.Adj v₀ u.1 then U z t else 1) * w u.1 t)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hadj : F.Adj v₀ u.1 <;> simp [hadj, kernelOp_def]
  rw [hprod_R, integral_pi_fintype_eq_sum μ, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  let fn := splitOneEquiv v₀ (z, y)
  have hfn_v₀ : fn v₀ = z := by simp [fn, splitOneEquiv]
  have hfn_u : ∀ u : R, fn u.1 = y u := fun u ↦ by simp [fn, splitOneEquiv, u.2]
  have hw_split : (∏ u : V, w u (fn u)) = w v₀ z * ∏ u : R, w u.1 (y u) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀), hfn_v₀]; congr 1
    exact Finset.prod_bij (fun u hu ↦ ⟨u, Finset.ne_of_mem_erase hu⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u _ ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      fun u hu ↦ by simp [fn, splitOneEquiv, Finset.ne_of_mem_erase hu]
  have hedge_split : (∏ e ∈ F.edgeFinset, kernelEdgeFactor U fn e) =
      ∏ u : R, if F.Adj v₀ u.1 then U z (y u) else 1 := by
    rw [hstar_img, Finset.prod_image fun a ha d hd h ↦ hinj ha hd h]
    have hsub : (∏ u ∈ F.neighborFinset v₀, kernelEdgeFactor U fn s(v₀, u)) =
        ∏ u ∈ Finset.univ.filter (fun u : R ↦ F.Adj v₀ u.1), U z (y u) :=
      Finset.prod_bij (fun u hu ↦ ⟨u, ((F.mem_neighborFinset v₀ u).mp hu).ne'⟩)
        (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F.mem_neighborFinset v₀ u).mp hu⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun u hu ↦ ⟨u.1, (F.mem_neighborFinset v₀ u.1).mpr (Finset.mem_filter.mp hu).2,
          Subtype.ext rfl⟩)
        fun u hu ↦ by
          have hne : u ≠ v₀ := ((F.mem_neighborFinset v₀ u).mp hu).ne'
          rw [kernelEdgeFactor_mk_of_symm hUsymm, hfn_v₀]
          simp [fn, splitOneEquiv, hne]
    rw [hsub, Finset.prod_ite, Finset.prod_const_one, mul_one]
  change (∏ u : V, μ.real {fn u}) *
      ((∏ e ∈ F.edgeFinset, kernelEdgeFactor U fn e) * ∏ u : V, w u (fn u)) = _
  rw [prod_measureReal_splitOneEquiv μ v₀, hedge_split, hw_split, Finset.prod_mul_distrib]
  ring

private lemma abs_pow_le_sq_of_le_one {a : ℝ} (ha : |a| ≤ 1) {s : ℕ} (hs : 2 ≤ s) :
    |a| ^ s ≤ a ^ 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, s = 2 + t := ⟨s - 2, by omega⟩
  rw [pow_add, sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg a) (pow_le_one₀ (abs_nonneg a) ha)

/-- Cut-norm bound for two-root densities of a star with at least three edges together with
isolated vertices: for any distinct roots `b ≠ c` and symmetric kernel `U` with `|U| ≤ 1`,
`kernelCutNorm μ (rootedTwoDensity μ F U b c) ≤ A_2 + 2 √(A_2 d)`. -/
theorem lemma_largestars {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hFstar : IsStarWithIsolated F) (hFedges : 3 ≤ F.edgeFinset.card)
    {b c : V} (hbc : b ≠ c) {U : Ω → Ω → ℝ}
    (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1) :
    kernelCutNorm μ (rootedTwoDensity μ F U b c) ≤
      degreeVariance μ U + 2 * Real.sqrt (degreeVariance μ U * kernelCutNorm μ U) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨_, v₀, hv₀⟩ := hFstar
  set a : Ω → ℝ := degreeDeviation μ U
  set A₂ : ℝ := degreeVariance μ U
  set d : ℝ := kernelCutNorm μ U
  have hA2_0 : 0 ≤ A₂ := degreeVariance_nonneg μ U
  have hd_0 : 0 ≤ d := kernelCutNorm_nonneg μ U
  have hsqrt_0 : 0 ≤ 2 * Real.sqrt (A₂ * d) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have ha_le : ∀ z, |a z| ≤ 1 := abs_degreeDeviation_le_one μ hUbdd
  let R := {u : V // u ≠ v₀}
  let L : Finset R := Finset.univ.filter (fun u : R ↦ F.Adj v₀ u.1)
  have hL_card : L.card = F.edgeFinset.card := by
    rw [star_edgeFinset_eq_image F hv₀, Finset.card_image_of_injOn (star_injOn_neighborFinset F v₀)]
    exact Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ (F.mem_neighborFinset v₀ u.1).mpr (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, ((F.mem_neighborFinset v₀ u).mp hu).ne'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F.mem_neighborFinset v₀ u).mp hu⟩, rfl⟩)
  refine kernelCutNorm_le μ fun A B ↦ ?_
  let g : Ω → ℝ := A.indicator 1
  let h : Ω → ℝ := B.indicator 1
  let w : V → Ω → ℝ := Function.update (Function.update (fun _ ↦ 1) b g) c h
  have hw_abs : ∀ u x, |w u x| ≤ 1 := fun u x ↦ by
    dsimp only [w, g, h]
    by_cases huc : u = c
    · subst huc; rw [Function.update_self]; by_cases hx : x ∈ B <;> simp [hx]
    · rw [Function.update_of_ne huc]
      by_cases hub : u = b
      · subst hub; rw [Function.update_self]; by_cases hx : x ∈ A <;> simp [hx]
      · rw [Function.update_of_ne hub]; simp
  have hw_int_abs : ∀ u, |∫ y, w u y ∂μ| ≤ 1 := fun u ↦
    abs_integral_le_integral_abs.trans <|
      (integral_mono Integrable.of_finite Integrable.of_finite (hw_abs u)).trans_eq <| by
        simp [probReal_univ]
  have hw_op_abs : ∀ u z, |kernelOp μ U (w u) z| ≤ 1 := fun u z ↦
    (abs_kernelOp_le_integral_abs μ hUbdd (w u) z).trans <|
      (integral_mono Integrable.of_finite Integrable.of_finite (hw_abs u)).trans_eq <| by
        simp [probReal_univ]
  have hw_nonroot : ∀ u : V, u ≠ b → u ≠ c → w u = fun _ ↦ 1 := fun u hub huc ↦ by
    ext x; dsimp only [w]; rw [Function.update_of_ne huc, Function.update_of_ne hub]; rfl
  rw [kernelRectIntegral_rootedTwoDensity μ F U hbc A B,
    star_weightedHomDensity_eq μ F hv₀ hUsymm w]
  let φ : R → Ω → ℝ := fun u z ↦
    if F.Adj v₀ u.1 then kernelOp μ U (w u.1) z else ∫ y, w u.1 y ∂μ
  have hφ_abs : ∀ u z, |φ u z| ≤ 1 := fun u z ↦ by
    dsimp only [φ]; split_ifs with hadj
    · exact hw_op_abs u.1 z
    · exact hw_int_abs u.1
  have hφ_leaf_nonroot : ∀ u ∈ L, u.1 ≠ b → u.1 ≠ c → ∀ z, φ u z = a z :=
    fun u hu hub huc z ↦ by
      have hadj : F.Adj v₀ u.1 := (Finset.mem_filter.mp hu).2
      dsimp only [φ]; simp only [hadj, ↓reduceIte, hw_nonroot u.1 hub huc, ← degreeDeviation_def]
      rfl
  by_cases hboth : F.Adj v₀ b ∧ F.Adj v₀ c
  · have hbv₀ : b ≠ v₀ := hboth.1.ne'
    have hcv₀ : c ≠ v₀ := hboth.2.ne'
    let rb : R := ⟨b, hbv₀⟩
    let rc : R := ⟨c, hcv₀⟩
    have hrbc : rb ≠ rc := fun heq ↦ hbc (congrArg Subtype.val heq)
    have hrb_L : rb ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩
    have hrc_L : rc ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩
    let L₀ : Finset R := (L.erase rb).erase rc
    have hL₀_card : L₀.card = F.edgeFinset.card - 2 := by
      have hrc_er : rc ∈ L.erase rb := Finset.mem_erase.mpr ⟨hrbc.symm, hrc_L⟩
      rw [Finset.card_erase_of_mem hrc_er, Finset.card_erase_of_mem hrb_L, hL_card]
      omega
    have hint_eq : (∫ z : Ω, w v₀ z * (∏ u : R, φ u z) ∂μ) =
        ∫ z : Ω, (a z) ^ (F.edgeFinset.card - 2) *
          kernelOp μ U g z * kernelOp μ U h z ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
      have hw_v₀ : w v₀ z = 1 := by rw [hw_nonroot v₀ hbv₀.symm hcv₀.symm]
      have hsplit_all : (∏ u : R, φ u z) =
          (∏ u ∈ L, φ u z) * ∏ u ∈ Finset.univ.filter (fun u : R ↦ ¬ F.Adj v₀ u.1), φ u z :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : R ↦ F.Adj v₀ u.1) _).symm
      have hiso_one : (∏ u ∈ Finset.univ.filter (fun u : R ↦ ¬ F.Adj v₀ u.1), φ u z) = 1 :=
        Finset.prod_eq_one fun u hu ↦ by
          have hnadj : ¬ F.Adj v₀ u.1 := (Finset.mem_filter.mp hu).2
          have hub : u.1 ≠ b := fun h ↦ hnadj (h ▸ hboth.1)
          have huc : u.1 ≠ c := fun h ↦ hnadj (h ▸ hboth.2)
          dsimp only [φ]
          simp [hnadj, hw_nonroot u.1 hub huc, probReal_univ]
      have hrc_er : rc ∈ L.erase rb := Finset.mem_erase.mpr ⟨hrbc.symm, hrc_L⟩
      have hL_prod : (∏ u ∈ L, φ u z) =
          φ rb z * (φ rc z * ∏ u ∈ L₀, φ u z) := by
        rw [← Finset.mul_prod_erase L _ hrb_L, ← Finset.mul_prod_erase (L.erase rb) _ hrc_er]
      have hφ_rb : φ rb z = kernelOp μ U g z := by
        dsimp only [φ, rb, w]
        simp only [hboth.1, ↓reduceIte, Function.update_of_ne hbc, Function.update_self]
      have hφ_rc : φ rc z = kernelOp μ U h z := by
        dsimp only [φ, rc, w]; simp only [hboth.2, ↓reduceIte, Function.update_self]
      have hL₀_prod : (∏ u ∈ L₀, φ u z) = (a z) ^ (F.edgeFinset.card - 2) := by
        have hcongr : (∏ u ∈ L₀, φ u z) = ∏ _u ∈ L₀, a z :=
          Finset.prod_congr rfl fun u hu ↦ by
            have hu1 := Finset.mem_erase.mp hu
            have hu2 := Finset.mem_erase.mp hu1.2
            exact hφ_leaf_nonroot u hu2.2 (fun h ↦ hu2.1 (Subtype.ext h))
              (fun h ↦ hu1.1 (Subtype.ext h)) z
        rw [hcongr, Finset.prod_const, hL₀_card]
      rw [hw_v₀, one_mul, hsplit_all, hiso_one, mul_one, hL_prod, hφ_rb, hφ_rc, hL₀_prod]; ring
    rw [hint_eq]
    by_cases hk4 : 4 ≤ F.edgeFinset.card
    · have hle_A2 : |∫ z : Ω, (a z) ^ (F.edgeFinset.card - 2) *
          kernelOp μ U g z * kernelOp μ U h z ∂μ| ≤ A₂ := by
        refine abs_integral_le_integral_abs.trans ?_
        rw [show A₂ = ∫ z, (a z) ^ 2 ∂μ from rfl]
        refine integral_mono Integrable.of_finite Integrable.of_finite fun z ↦ ?_
        have h1 : |(a z) ^ (F.edgeFinset.card - 2) * kernelOp μ U g z * kernelOp μ U h z| ≤
            |a z| ^ (F.edgeFinset.card - 2) := by
          rw [abs_mul, abs_mul, abs_pow]
          have hg1 : |kernelOp μ U g z| ≤ 1 := by
            have := hw_op_abs b z
            dsimp only [w] at this
            rwa [Function.update_of_ne hbc, Function.update_self] at this
          have hh1 : |kernelOp μ U h z| ≤ 1 := by
            have := hw_op_abs c z
            dsimp only [w] at this
            rwa [Function.update_self] at this
          exact (mul_le_of_le_one_right (mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _))
            hh1).trans (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) hg1)
        exact h1.trans (abs_pow_le_sq_of_le_one (ha_le z) (by omega))
      linarith
    · have hk3 : F.edgeFinset.card = 3 := by omega
      simp only [hk3, Nat.reduceSub, pow_one]
      have hh_op_le : ∀ z, |kernelOp μ U h z| ≤ 1 := fun z ↦ by
        have := hw_op_abs c z; dsimp only [w] at this; rwa [Function.update_self] at this
      have hstep1 : |∫ z : Ω, a z * kernelOp μ U g z * kernelOp μ U h z ∂μ| ≤
          ∫ z : Ω, |a z| * |kernelOp μ U g z| ∂μ :=
        abs_integral_le_integral_abs.trans <|
          integral_mono Integrable.of_finite Integrable.of_finite fun z ↦ by
            rw [abs_mul, abs_mul]
            exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hh_op_le z)
      have hcs : (∫ z : Ω, |a z| * |kernelOp μ U g z| ∂μ) ^ 2 ≤
          A₂ * ∫ z : Ω, (kernelOp μ U g z) ^ 2 ∂μ := by
        rw [integral_fintype_eq_sum μ, show A₂ = ∫ z, (a z) ^ 2 ∂μ from rfl,
          integral_fintype_eq_sum μ, integral_fintype_eq_sum μ]
        have hsum_eq : (∑ z : Ω, μ.real {z} * (|a z| * |kernelOp μ U g z|)) =
            ∑ z : Ω, (Real.sqrt (μ.real {z}) * |a z|) *
              (Real.sqrt (μ.real {z}) * |kernelOp μ U g z|) :=
          Finset.sum_congr rfl fun z _ ↦ by
            have hsq := Real.mul_self_sqrt (measureReal_nonneg (μ := μ) (s := {z}))
            calc μ.real {z} * (|a z| * |kernelOp μ U g z|)
                = (Real.sqrt (μ.real {z}) * Real.sqrt (μ.real {z})) *
                    (|a z| * |kernelOp μ U g z|) := by rw [hsq]
              _ = _ := by ring
        rw [hsum_eq]
        refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_
        congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ ?_ <;>
          rw [mul_pow, Real.sq_sqrt measureReal_nonneg, sq_abs]
      have hg_sq : (∫ y : Ω, g y ^ 2 ∂μ) ≤ 1 := by
        calc ∫ y : Ω, g y ^ 2 ∂μ ≤ ∫ _y : Ω, (1 : ℝ) ∂μ :=
              integral_mono Integrable.of_finite Integrable.of_finite fun y ↦ by
                dsimp only [g]; by_cases hy : y ∈ A <;> simp [hy]
          _ = 1 := by simp [probReal_univ]
      have hop_sq : (∫ z : Ω, (kernelOp μ U g z) ^ 2 ∂μ) ≤ 4 * d :=
        (integral_kernelOp_sq_le μ hUsymm hUbdd g).trans
          ((mul_le_mul_of_nonneg_left hg_sq (mul_nonneg (by norm_num) hd_0)).trans_eq (mul_one _))
      have hle_sqrt : ∫ z : Ω, |a z| * |kernelOp μ U g z| ∂μ ≤ 2 * Real.sqrt (A₂ * d) := by
        have h0 : 0 ≤ ∫ z : Ω, |a z| * |kernelOp μ U g z| ∂μ :=
          integral_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hsqrt_0]
        refine Real.sqrt_le_sqrt (hcs.trans ?_)
        calc A₂ * ∫ z : Ω, (kernelOp μ U g z) ^ 2 ∂μ ≤ A₂ * (4 * d) :=
              mul_le_mul_of_nonneg_left hop_sq hA2_0
          _ = (2 * Real.sqrt (A₂ * d)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (mul_nonneg hA2_0 hd_0)]; ring
      linarith [hstep1.trans hle_sqrt]
  · let L₀ : Finset R := L.filter (fun u : R ↦ u.1 ≠ b ∧ u.1 ≠ c)
    have hL₀_ge : 2 ≤ L₀.card := by
      have hsub : (L.filter (fun u : R ↦ u.1 = b ∨ u.1 = c)).card ≤ 1 := by
        rw [Finset.card_le_one_iff]
        intro u₁ u₂ hu₁ hu₂
        have m₁ := Finset.mem_filter.mp hu₁
        have m₂ := Finset.mem_filter.mp hu₂
        have hadj₁ : F.Adj v₀ u₁.1 := (Finset.mem_filter.mp m₁.1).2
        have hadj₂ : F.Adj v₀ u₂.1 := (Finset.mem_filter.mp m₂.1).2
        rcases m₁.2 with h1 | h1 <;> rcases m₂.2 with h2 | h2
        · exact Subtype.ext (h1.trans h2.symm)
        · exact False.elim (hboth ⟨h1 ▸ hadj₁, h2 ▸ hadj₂⟩)
        · exact False.elim (hboth ⟨h2 ▸ hadj₂, h1 ▸ hadj₁⟩)
        · exact Subtype.ext (h1.trans h2.symm)
      have hpart := Finset.sum_filter_add_sum_filter_not L (fun u : R ↦ u.1 = b ∨ u.1 = c)
        (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hpart
      have hL₀_eq : L₀ = L.filter (fun u : R ↦ ¬ (u.1 = b ∨ u.1 = c)) := by
        ext u; simp [L₀, not_or]
      rw [← hL₀_eq, hL_card] at hpart
      omega
    have hle_A2 : |∫ z : Ω, w v₀ z * (∏ u : R, φ u z) ∂μ| ≤ A₂ := by
      refine abs_integral_le_integral_abs.trans ?_
      rw [show A₂ = ∫ z, (a z) ^ 2 ∂μ from rfl]
      refine integral_mono Integrable.of_finite Integrable.of_finite fun z ↦ ?_
      have hsplit_L₀ : (∏ u : R, φ u z) =
          (∏ u ∈ L₀, φ u z) * ∏ u ∈ Finset.univ.filter (fun u : R ↦ u ∉ L₀), φ u z := by
        have h1 := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : R ↦ u ∈ L₀)
          (fun u ↦ φ u z)).symm
        simpa [Finset.filter_mem_eq_inter] using h1
      have hL₀_prod : (∏ u ∈ L₀, φ u z) = (a z) ^ L₀.card := by
        rw [Finset.prod_congr rfl fun u hu ↦
          hφ_leaf_nonroot u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2.1
            (Finset.mem_filter.mp hu).2.2 z,
          Finset.prod_const]
      have hrest_abs : |∏ u ∈ Finset.univ.filter (fun u : R ↦ u ∉ L₀), φ u z| ≤ 1 := by
        clear hsplit_L₀
        induction (Finset.univ.filter (fun u : R ↦ u ∉ L₀)) using Finset.induction_on with
        | empty => simp
        | insert u s hu ih =>
          rw [Finset.prod_insert hu, abs_mul]
          exact (mul_le_mul (hφ_abs u z) ih (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rw [hsplit_L₀, hL₀_prod, abs_mul, abs_mul, abs_pow]
      have hprod_le : |w v₀ z| * (|a z| ^ L₀.card *
          |∏ u ∈ Finset.univ.filter (fun u : R ↦ u ∉ L₀), φ u z|) ≤ |a z| ^ L₀.card := by
        have h1 : |a z| ^ L₀.card * |∏ u ∈ Finset.univ.filter (fun u : R ↦ u ∉ L₀), φ u z| ≤
            |a z| ^ L₀.card :=
          mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) hrest_abs
        exact (mul_le_mul (hw_abs v₀ z) h1 (mul_nonneg (pow_nonneg (abs_nonneg _) _)
          (abs_nonneg _)) zero_le_one).trans_eq (one_mul _)
      exact hprod_le.trans (abs_pow_le_sq_of_le_one (ha_le z) hL₀_ge)
    linarith

end LargeStars

section EdgeSubstitution

/-- Vertex map sending `b₂ ↦ Sum.inl i`, `c₂ ↦ Sum.inl j`, and every non-root `u` of `F₂` to
`Sum.inr ⟨u, ...⟩` in the disjoint union `V₁ ⊕ {u : V₂ // u ≠ b₂ ∧ u ≠ c₂}`. -/
def substMap {V₁ V₂ : Type*} [DecidableEq V₂] (i j : V₁) (b₂ c₂ : V₂) (v : V₂) :
    V₁ ⊕ {u : V₂ // u ≠ b₂ ∧ u ≠ c₂} :=
  if hb : v = b₂ then Sum.inl i
  else if hc : v = c₂ then Sum.inl j
  else Sum.inr ⟨v, hb, hc⟩

theorem substMap_def {V₁ V₂ : Type*} [DecidableEq V₂] (i j : V₁) (b₂ c₂ : V₂) (v : V₂) :
    substMap i j b₂ c₂ v =
      if hb : v = b₂ then Sum.inl i
      else if hc : v = c₂ then Sum.inl j
      else Sum.inr ⟨v, hb, hc⟩ := by rfl

@[simp]
theorem substMap_apply_left {V₁ V₂ : Type*} [DecidableEq V₂] (i j : V₁) (b₂ c₂ : V₂) :
    substMap i j b₂ c₂ b₂ = Sum.inl i := by simp [substMap]

theorem substMap_apply_right {V₁ V₂ : Type*} [DecidableEq V₂] (i j : V₁) {b₂ c₂ : V₂}
    (hb₂c₂ : b₂ ≠ c₂) : substMap i j b₂ c₂ c₂ = Sum.inl j := by
  simp [substMap, hb₂c₂.symm]

@[simp]
theorem substMap_apply_other {V₁ V₂ : Type*} [DecidableEq V₂] (i j : V₁) (b₂ c₂ : V₂)
    (u : {u : V₂ // u ≠ b₂ ∧ u ≠ c₂}) :
    substMap i j b₂ c₂ u.1 = Sum.inr u := by
  simp [substMap, u.2.1, u.2.2]

/-- When `i ≠ j`, `substMap i j b₂ c₂` is injective. -/
theorem substMap_injective {V₁ V₂ : Type*} [DecidableEq V₂] {i j : V₁} (hij : i ≠ j)
    (b₂ c₂ : V₂) : Function.Injective (substMap i j b₂ c₂) := fun v₁ v₂ h ↦ by
  dsimp only [substMap] at h
  by_cases h1b : v₁ = b₂
  · simp only [h1b, ↓reduceDIte] at h
    by_cases h2b : v₂ = b₂
    · exact h1b.trans h2b.symm
    · simp only [h2b, ↓reduceDIte] at h
      by_cases h2c : v₂ = c₂
      · simp only [h2c, ↓reduceDIte, Sum.inl.injEq] at h; exact absurd h hij
      · simp only [h2c, ↓reduceDIte] at h; cases h
  · simp only [h1b, ↓reduceDIte] at h
    by_cases h2b : v₂ = b₂
    · simp only [h2b, ↓reduceDIte] at h
      by_cases h1c : v₁ = c₂
      · simp only [h1c, ↓reduceDIte, Sum.inl.injEq] at h; exact absurd h.symm hij
      · simp only [h1c, ↓reduceDIte] at h; cases h
    · simp only [h2b, ↓reduceDIte] at h
      by_cases h1c : v₁ = c₂
      · simp only [h1c, ↓reduceDIte] at h
        by_cases h2c : v₂ = c₂
        · exact h1c.trans h2c.symm
        · simp only [h2c, ↓reduceDIte] at h; cases h
      · simp only [h1c, ↓reduceDIte] at h
        by_cases h2c : v₂ = c₂
        · simp only [h2c, ↓reduceDIte] at h; cases h
        · simp only [h2c, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at h; exact h

private def substMapEmb {V₁ V₂ : Type*} [DecidableEq V₂] {i j : V₁} (hij : i ≠ j)
    (b₂ c₂ : V₂) : V₂ ↪ V₁ ⊕ {u : V₂ // u ≠ b₂ ∧ u ≠ c₂} :=
  ⟨substMap i j b₂ c₂, substMap_injective hij b₂ c₂⟩

/-- Simple graph obtained by deleting the edge `s(i, j)` from `F₁` and identifying the distinct
roots `(b₂, c₂)` of `F₂` with `(i, j)` via `substMap`. -/
def edgeSubstGraph {V₁ V₂ : Type*} [DecidableEq V₂]
    (F₁ : SimpleGraph V₁) (i j : V₁) (F₂ : SimpleGraph V₂) (b₂ c₂ : V₂) :
    SimpleGraph (V₁ ⊕ {u : V₂ // u ≠ b₂ ∧ u ≠ c₂}) where
  Adj p q :=
    p ≠ q ∧
      ((∃ u v : V₁, p = Sum.inl u ∧ q = Sum.inl v ∧ F₁.Adj u v ∧ s(u, v) ≠ s(i, j)) ∨
        (∃ u v : V₂, p = substMap i j b₂ c₂ u ∧ q = substMap i j b₂ c₂ v ∧ F₂.Adj u v))
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨u, v, rfl, rfl, hadj, hne⟩ | ⟨u, v, rfl, rfl, hadj⟩
    · exact Or.inl ⟨v, u, rfl, rfl, hadj.symm, by rwa [Sym2.eq_swap]⟩
    · exact Or.inr ⟨v, u, rfl, rfl, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelEdgeSubstGraphAdj {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (F₁ : SimpleGraph V₁) [DecidableRel F₁.Adj]
    (i j : V₁) (F₂ : SimpleGraph V₂) [DecidableRel F₂.Adj] (b₂ c₂ : V₂) :
    DecidableRel (edgeSubstGraph F₁ i j F₂ b₂ c₂).Adj := fun p q ↦
  inferInstanceAs <| Decidable <|
    p ≠ q ∧
      ((∃ u v : V₁, p = Sum.inl u ∧ q = Sum.inl v ∧ F₁.Adj u v ∧ s(u, v) ≠ s(i, j)) ∨
        (∃ u v : V₂, p = substMap i j b₂ c₂ u ∧ q = substMap i j b₂ c₂ v ∧ F₂.Adj u v))

private lemma substMap_eq_inl_iff {V₁ V₂ : Type*} [DecidableEq V₂] {i j : V₁} {b₂ c₂ : V₂}
    {v : V₂} {x : V₁} (h : substMap i j b₂ c₂ v = Sum.inl x) :
    (v = b₂ ∧ x = i) ∨ (v ≠ b₂ ∧ v = c₂ ∧ x = j) := by
  dsimp only [substMap] at h
  by_cases hvb : v = b₂
  · simp only [hvb, ↓reduceDIte, Sum.inl.injEq] at h; exact Or.inl ⟨hvb, h.symm⟩
  · simp only [hvb, ↓reduceDIte] at h
    by_cases hvc : v = c₂
    · simp only [hvc, ↓reduceDIte, Sum.inl.injEq] at h; exact Or.inr ⟨hvb, hvc, h.symm⟩
    · simp only [hvc, ↓reduceDIte] at h; cases h

private lemma disjoint_edgeSubst_parts {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (F₁ : SimpleGraph V₁) [DecidableRel F₁.Adj]
    {i j : V₁} (hijn : i ≠ j) (F₂ : SimpleGraph V₂) [DecidableRel F₂.Adj] (b₂ c₂ : V₂) :
    Disjoint
      ((F₁.edgeFinset.erase s(i, j)).map
        (Function.Embedding.inl : V₁ ↪ V₁ ⊕ {u : V₂ // u ≠ b₂ ∧ u ≠ c₂}).sym2Map)
      (F₂.edgeFinset.map (substMapEmb hijn b₂ c₂).sym2Map) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [Finset.mem_map] at he₁ he₂
  rcases he₁ with ⟨⟨a₁, d₁⟩, he₁_mem, rfl⟩
  rcases he₂ with ⟨⟨a₂, d₂⟩, he₂_mem, he₂_eq⟩
  have hadj₂ : F₂.Adj a₂ d₂ := SimpleGraph.mem_edgeFinset.mp he₂_mem
  have ha₂d₂ : a₂ ≠ d₂ := F₂.ne_of_adj hadj₂
  simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Function.Embedding.inl_apply] at he₂_eq
  have hmem_inl : ∀ w : V₂, substMapEmb hijn b₂ c₂ w ∈
      (s(Sum.inl a₁, Sum.inl d₁) : Sym2 (V₁ ⊕ {u : V₂ // u ≠ b₂ ∧ u ≠ c₂})) →
      (w = b₂ ∨ w = c₂) ∧ (substMapEmb hijn b₂ c₂ w = Sum.inl i ∨
        substMapEmb hijn b₂ c₂ w = Sum.inl j) := fun w hw ↦ by
    rcases Sym2.mem_iff.mp hw with h | h <;>
      rcases substMap_eq_inl_iff h with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨Or.inl rfl, Or.inl h⟩
    · exact ⟨Or.inr rfl, Or.inr h⟩
    · exact ⟨Or.inl rfl, Or.inl h⟩
    · exact ⟨Or.inr rfl, Or.inr h⟩
  have ha₂ := hmem_inl a₂ (by rw [← he₂_eq]; simp)
  have hd₂ := hmem_inl d₂ (by rw [← he₂_eq]; simp)
  have hij_eq : s(substMapEmb hijn b₂ c₂ a₂, substMapEmb hijn b₂ c₂ d₂) =
      s(Sum.inl i, Sum.inl j) := by
    rcases ha₂.2 with h1 | h1 <;> rcases hd₂.2 with h2 | h2
    · exact absurd ((substMapEmb hijn b₂ c₂).injective (h1.trans h2.symm)) ha₂d₂
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact absurd ((substMapEmb hijn b₂ c₂).injective (h1.trans h2.symm)) ha₂d₂
  rw [hij_eq] at he₂_eq
  have hpair : (s(a₁, d₁) : Sym2 V₁) = s(i, j) :=
    (Function.Embedding.inl : V₁ ↪ V₁ ⊕ {u : V₂ // u ≠ b₂ ∧ u ≠ c₂}).sym2Map.injective he₂_eq.symm
  exact (Finset.mem_erase.mp he₁_mem).1 hpair

private lemma edgeFinset_edgeSubstGraph_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (F₁ : SimpleGraph V₁) [DecidableRel F₁.Adj]
    {i j : V₁} (hijn : i ≠ j) (F₂ : SimpleGraph V₂) [DecidableRel F₂.Adj] (b₂ c₂ : V₂) :
    (edgeSubstGraph F₁ i j F₂ b₂ c₂).edgeFinset =
      ((F₁.edgeFinset.erase s(i, j)).map
        (Function.Embedding.inl : V₁ ↪ V₁ ⊕ {u : V₂ // u ≠ b₂ ∧ u ≠ c₂}).sym2Map) ∪
      (F₂.edgeFinset.map (substMapEmb hijn b₂ c₂).sym2Map) := by
  ext e
  rcases e with ⟨p, q⟩
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union, Finset.mem_map,
    Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨u, v, rfl, rfl, hadj, hne⟩ | ⟨u, v, rfl, rfl, hadj⟩⟩
    · exact Or.inl ⟨s(u, v), Finset.mem_erase.mpr ⟨hne, SimpleGraph.mem_edgeFinset.mpr hadj⟩, rfl⟩
    · exact Or.inr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
  · rintro (⟨e₁, he₁, heq⟩ | ⟨e₂, he₂, heq⟩)
    · rcases e₁ with ⟨u, v⟩
      obtain ⟨hne, he₁_mem⟩ := Finset.mem_erase.mp he₁
      have hadj : F₁.Adj u v := SimpleGraph.mem_edgeFinset.mp he₁_mem
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Function.Embedding.inl_apply,
        Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Sum.inl_injective.ne hadj.ne, Or.inl ⟨u, v, rfl, rfl, hadj, hne⟩⟩
      · exact ⟨Sum.inl_injective.ne hadj.ne',
          Or.inl ⟨v, u, rfl, rfl, hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
    · rcases e₂ with ⟨u, v⟩
      have hadj : F₂.Adj u v := SimpleGraph.mem_edgeFinset.mp he₂
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(substMapEmb hijn b₂ c₂).injective.ne hadj.ne,
          Or.inr ⟨u, v, rfl, rfl, hadj⟩⟩
      · exact ⟨(substMapEmb hijn b₂ c₂).injective.ne hadj.ne',
          Or.inr ⟨v, u, rfl, rfl, hadj.symm⟩⟩

/-- Exact edge count of `edgeSubstGraph`: deleting `s(i, j)` from `F₁` and substituting `F₂`
yields `(F₁.edgeFinset.card - 1) + F₂.edgeFinset.card` edges. -/
theorem edgeFinset_card_edgeSubstGraph {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (F₁ : SimpleGraph V₁) [DecidableRel F₁.Adj]
    {i j : V₁} (hij : F₁.Adj i j) (F₂ : SimpleGraph V₂) [DecidableRel F₂.Adj] (b₂ c₂ : V₂) :
    (edgeSubstGraph F₁ i j F₂ b₂ c₂).edgeFinset.card =
      (F₁.edgeFinset.card - 1) + F₂.edgeFinset.card := by
  have hijn : i ≠ j := F₁.ne_of_adj hij
  rw [edgeFinset_edgeSubstGraph_eq F₁ hijn F₂ b₂ c₂,
    Finset.card_union_of_disjoint (disjoint_edgeSubst_parts F₁ hijn F₂ b₂ c₂),
    Finset.card_map, Finset.card_map,
    Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr hij)]

private def substRestEquiv {V₁ V₂ : Type*} (b₁ c₁ : V₁) (b₂ c₂ : V₂) :
    {u : V₁ // u ≠ b₁ ∧ u ≠ c₁} ⊕ {u : V₂ // u ≠ b₂ ∧ u ≠ c₂} ≃
      {q : V₁ ⊕ {u : V₂ // u ≠ b₂ ∧ u ≠ c₂} // q ≠ Sum.inl b₁ ∧ q ≠ Sum.inl c₁} where
  toFun
    | Sum.inl u => ⟨Sum.inl u.1, Sum.inl_injective.ne u.2.1, Sum.inl_injective.ne u.2.2⟩
    | Sum.inr w => ⟨Sum.inr w, by simp, by simp⟩
  invFun
    | ⟨Sum.inl u, h1, h2⟩ => Sum.inl ⟨u, fun h ↦ h1 (congrArg Sum.inl h),
        fun h ↦ h2 (congrArg Sum.inl h)⟩
    | ⟨Sum.inr w, _, _⟩ => Sum.inr w
  left_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl
  right_inv := fun | ⟨Sum.inl _, _, _⟩ => rfl | ⟨Sum.inr _, _, _⟩ => rfl

/-- Exact Fubini identity for edge substitution: inserting `rootedTwoDensity μ F₂ U b₂ c₂` into
the oriented edge `(i, j)` of `F₁` via `selectedEdgeMap` produces the two-root density of
`edgeSubstGraph F₁ i j F₂ b₂ c₂` at `(Sum.inl b₁, Sum.inl c₁)`. -/
theorem selectedEdgeMap_rootedTwoDensity_eq {Ω V₁ V₂ : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (F₁ : SimpleGraph V₁) [DecidableRel F₁.Adj]
    (F₂ : SimpleGraph V₂) [DecidableRel F₂.Adj]
    {b₁ c₁ i j : V₁} (hij : F₁.Adj i j)
    {b₂ c₂ : V₂} (hb₂c₂ : b₂ ≠ c₂) (U : Ω → Ω → ℝ) :
    selectedEdgeMap μ F₁ b₁ c₁ i j U (rootedTwoDensity μ F₂ U b₂ c₂) =
      rootedTwoDensity μ (edgeSubstGraph F₁ i j F₂ b₂ c₂) U (Sum.inl b₁) (Sum.inl c₁) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hijn : i ≠ j := F₁.ne_of_adj hij
  let R₁ := {u : V₁ // u ≠ b₁ ∧ u ≠ c₁}
  let R₂ := {u : V₂ // u ≠ b₂ ∧ u ≠ c₂}
  let eIdx := substRestEquiv b₁ c₁ b₂ c₂
  let ePi : (R₁ → Ω) × (R₂ → Ω) ≃
      ({q : V₁ ⊕ R₂ // q ≠ Sum.inl b₁ ∧ q ≠ Sum.inl c₁} → Ω) :=
    (Equiv.sumArrowEquivProdArrow R₁ R₂ Ω).symm.trans (Equiv.arrowCongr eIdx (Equiv.refl Ω))
  ext x₀ y₀
  rw [selectedEdgeMap_def, integral_pi_fintype_eq_sum μ, rootedTwoDensity_def,
    integral_pi_fintype_eq_sum μ, ← ePi.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun (z₁ : R₁ → Ω) _ ↦ ?_
  rw [rootedTwoDensity_def, integral_pi_fintype_eq_sum μ, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun (z₂ : R₂ → Ω) _ ↦ ?_
  have hμ : (∏ q, μ.real {ePi (z₁, z₂) q}) =
      (∏ u : R₁, μ.real {z₁ u}) * ∏ w : R₂, μ.real {z₂ w} := by
    rw [← eIdx.prod_comp, Fintype.prod_sum_type]
    rfl
  let fn₁ : V₁ → Ω := fun u ↦ if hb : u = b₁ then x₀ else if hc : u = c₁ then y₀ else z₁ ⟨u, hb, hc⟩
  let fn : V₁ ⊕ R₂ → Ω := fun q ↦
    if hb : q = Sum.inl b₁ then x₀ else if hc : q = Sum.inl c₁ then y₀ else ePi (z₁, z₂) ⟨q, hb, hc⟩
  let fn₂ : V₂ → Ω := fun w ↦
    if hb : w = b₂ then fn₁ i else if hc : w = c₂ then fn₁ j else z₂ ⟨w, hb, hc⟩
  have hfn_inl : ∀ u : V₁, fn (Sum.inl u) = fn₁ u := fun u ↦ by
    dsimp only [fn, fn₁]
    by_cases hb : u = b₁; · subst hb; simp
    by_cases hc : u = c₁; · subst hc; simp [hb]
    simp [hb, hc, ePi, eIdx, substRestEquiv, Equiv.arrowCongr]
  have hfn_subst : ∀ w : V₂, fn (substMapEmb hijn b₂ c₂ w) = fn₂ w := fun w ↦ by
    change fn (substMap i j b₂ c₂ w) = fn₂ w
    by_cases hb : w = b₂
    · subst hb; rw [substMap_apply_left, hfn_inl]; simp [fn₂]
    · by_cases hc : w = c₂
      · subst hc; rw [substMap_apply_right i j hb₂c₂, hfn_inl]; simp [fn₂, hb]
      · have hsub : substMap i j b₂ c₂ w = Sum.inr ⟨w, hb, hc⟩ := by simp [substMap, hb, hc]
        rw [hsub]
        simp [fn, fn₂, hb, hc, ePi, eIdx, substRestEquiv, Equiv.arrowCongr]
  have hedge_prod : (∏ e ∈ (edgeSubstGraph F₁ i j F₂ b₂ c₂).edgeFinset, kernelEdgeFactor U fn e) =
      (∏ e ∈ F₁.edgeFinset.erase s(i, j), kernelEdgeFactor U fn₁ e) *
        ∏ e ∈ F₂.edgeFinset, kernelEdgeFactor U fn₂ e := by
    rw [edgeFinset_edgeSubstGraph_eq F₁ hijn F₂ b₂ c₂,
      Finset.prod_union (disjoint_edgeSubst_parts F₁ hijn F₂ b₂ c₂),
      Finset.prod_map, Finset.prod_map]
    congr 1
    · refine Finset.prod_congr rfl fun e _ ↦ ?_; rcases e with ⟨a, d⟩
      simp [Function.Embedding.sym2Map_apply, Sym2.map_mk, hfn_inl]
    · refine Finset.prod_congr rfl fun e _ ↦ ?_; rcases e with ⟨a, d⟩
      simp [Function.Embedding.sym2Map_apply, Sym2.map_mk, hfn_subst]
  change (∏ u : R₁, μ.real {z₁ u}) *
      (((∏ w : R₂, μ.real {z₂ w}) * ∏ e ∈ F₂.edgeFinset, kernelEdgeFactor U fn₂ e) *
        ∏ e ∈ F₁.edgeFinset.erase s(i, j), kernelEdgeFactor U fn₁ e) =
    (∏ q, μ.real {ePi (z₁, z₂) q}) *
      ∏ e ∈ (edgeSubstGraph F₁ i j F₂ b₂ c₂).edgeFinset, kernelEdgeFactor U fn e
  rw [hμ, hedge_prod]; ring

/-- When `F₁` and `F₂` each have at least two edges and `(i, j)` is an edge of `F₁`, the edge
substitution `edgeSubstGraph F₁ i j F₂ b₂ c₂` is never a clique with isolated vertices. -/
theorem not_isCliqueWithIsolated_edgeSubstGraph {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₂] (F₁ : SimpleGraph V₁) [DecidableRel F₁.Adj]
    (hF₁ : 2 ≤ F₁.edgeFinset.card) (F₂ : SimpleGraph V₂) [DecidableRel F₂.Adj]
    (hF₂ : 2 ≤ F₂.edgeFinset.card) {i j : V₁} (hij : F₁.Adj i j) (b₂ c₂ : V₂) :
    ¬ IsCliqueWithIsolated (edgeSubstGraph F₁ i j F₂ b₂ c₂) := by
  classical
  have hijn : i ≠ j := F₁.ne_of_adj hij
  have he₁_nonempty : (F₁.edgeFinset.erase s(i, j)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr hij)]
    omega
  obtain ⟨⟨a₁, d₁⟩, he₁_mem⟩ := he₁_nonempty
  have hadj₁ : F₁.Adj a₁ d₁ := SimpleGraph.mem_edgeFinset.mp (Finset.mem_erase.mp he₁_mem).2
  have hne₁ : s(a₁, d₁) ≠ s(i, j) := (Finset.mem_erase.mp he₁_mem).1
  obtain ⟨x, hxi, hxj, x', hadj_xx', hne_xx'⟩ :
      ∃ x : V₁, x ≠ i ∧ x ≠ j ∧ ∃ x' : V₁, F₁.Adj x x' ∧ s(x, x') ≠ s(i, j) := by
    by_cases ha₁ : a₁ ≠ i ∧ a₁ ≠ j
    · exact ⟨a₁, ha₁.1, ha₁.2, d₁, hadj₁, hne₁⟩
    · by_cases hd₁ : d₁ ≠ i ∧ d₁ ≠ j
      · exact ⟨d₁, hd₁.1, hd₁.2, a₁, hadj₁.symm, by rwa [Sym2.eq_swap]⟩
      · exfalso; rw [not_and_or, not_ne_iff, not_ne_iff] at ha₁ hd₁
        have ha₁d₁ : a₁ ≠ d₁ := F₁.ne_of_adj hadj₁
        rcases ha₁ with rfl | rfl <;> rcases hd₁ with rfl | rfl
        · exact ha₁d₁ rfl
        · exact hne₁ rfl
        · exact hne₁ Sym2.eq_swap
        · exact ha₁d₁ rfl
  have he₂_nonempty : (F₂.edgeFinset.erase s(b₂, c₂)).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.card_erase_le (s := F₂.edgeFinset) (a := s(b₂, c₂))
    by_contra h0
    have hcard0 : (F₂.edgeFinset.erase s(b₂, c₂)).card = 0 := by omega
    have hsub : F₂.edgeFinset ⊆ {s(b₂, c₂)} := fun e he ↦ by
      by_cases heq : e = s(b₂, c₂)
      · exact Finset.mem_singleton.mpr heq
      · exfalso
        have hpos : 0 < (F₂.edgeFinset.erase s(b₂, c₂)).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_erase.mpr ⟨heq, he⟩⟩
        omega
    have hcard1 : F₂.edgeFinset.card ≤ 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    omega
  obtain ⟨⟨a₂, d₂⟩, he₂_mem⟩ := he₂_nonempty
  have hadj₂ : F₂.Adj a₂ d₂ := SimpleGraph.mem_edgeFinset.mp (Finset.mem_erase.mp he₂_mem).2
  have hne₂ : s(a₂, d₂) ≠ s(b₂, c₂) := (Finset.mem_erase.mp he₂_mem).1
  obtain ⟨y, hyb, hyc, y', hadj_yy'⟩ :
      ∃ y : V₂, y ≠ b₂ ∧ y ≠ c₂ ∧ ∃ y' : V₂, F₂.Adj y y' := by
    by_cases ha₂ : a₂ ≠ b₂ ∧ a₂ ≠ c₂
    · exact ⟨a₂, ha₂.1, ha₂.2, d₂, hadj₂⟩
    · by_cases hd₂ : d₂ ≠ b₂ ∧ d₂ ≠ c₂
      · exact ⟨d₂, hd₂.1, hd₂.2, a₂, hadj₂.symm⟩
      · exfalso; rw [not_and_or, not_ne_iff, not_ne_iff] at ha₂ hd₂
        have ha₂d₂ : a₂ ≠ d₂ := F₂.ne_of_adj hadj₂
        rcases ha₂ with rfl | rfl <;> rcases hd₂ with rfl | rfl
        · exact ha₂d₂ rfl
        · exact hne₂ rfl
        · exact hne₂ Sym2.eq_swap
        · exact ha₂d₂ rfl
  let F := edgeSubstGraph F₁ i j F₂ b₂ c₂
  let yr : {u : V₂ // u ≠ b₂ ∧ u ≠ c₂} := ⟨y, hyb, hyc⟩
  have hadj_x : F.Adj (Sum.inl x) (Sum.inl x') :=
    ⟨Sum.inl_injective.ne hadj_xx'.ne, Or.inl ⟨x, x', rfl, rfl, hadj_xx', hne_xx'⟩⟩
  have hy_subst : substMap i j b₂ c₂ y = Sum.inr yr := by simp [substMap, hyb, hyc, yr]
  have hadj_y : F.Adj (Sum.inr yr) (substMap i j b₂ c₂ y') := by
    rw [← hy_subst]
    exact ⟨(substMap_injective hijn b₂ c₂).ne hadj_yy'.ne,
      Or.inr ⟨y, y', rfl, rfl, hadj_yy'⟩⟩
  have hnadj_xy : ¬ F.Adj (Sum.inl x) (Sum.inr yr) := by
    rintro ⟨_, ⟨u, v, _, hq, _, _⟩ | ⟨u, v, hp, _, _⟩⟩
    · cases hq
    · rcases substMap_eq_inl_iff hp.symm with ⟨_, hxi'⟩ | ⟨_, _, hxj'⟩
      · exact hxi hxi'
      · exact hxj hxj'
  rintro ⟨S, _, hS⟩
  have hxS : Sum.inl x ∈ S := ((hS _ _).mp hadj_x).2.1
  have hyS : Sum.inr yr ∈ S := ((hS _ _).mp hadj_y).2.1
  exact hnadj_xy ((hS _ _).mpr ⟨by simp, hxS, hyS⟩)

/-- Explicit absolute constant `max patternConst 2` for edge substitution. -/
noncomputable def substConst : ℝ := max patternConst 2

theorem substConst_def : substConst = max patternConst 2 := by rfl

/-- `substConst` is strictly positive. -/
theorem substConst_pos : 0 < substConst := lt_of_lt_of_le (by norm_num) (le_max_right _ _)

/-- Edge-substitution cut-norm bound: for any simple graphs `F₁` and `F₂` each having at least two
edges, distinct roots `b₁ ≠ c₁` and an edge `(i, j)` of `F₁`, distinct roots `b₂ ≠ c₂` of `F₂`,
and any symmetric kernel `U` with `|U| ≤ 1`, inserting `rootedTwoDensity μ F₂ U b₂ c₂` into
`(i, j)` via `selectedEdgeMap` is bounded in cut norm by
`substConst * (d ^ (5 / 4) + A_2 + √(A_2 d))`. -/
theorem lemma_substitution {Ω V₁ V₂ : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (F₁ : SimpleGraph V₁) [DecidableRel F₁.Adj] (hF₁ : 2 ≤ F₁.edgeFinset.card)
    (F₂ : SimpleGraph V₂) [DecidableRel F₂.Adj] (hF₂ : 2 ≤ F₂.edgeFinset.card)
    {b₁ c₁ i j : V₁} (hb₁c₁ : b₁ ≠ c₁) (hij : F₁.Adj i j)
    {b₂ c₂ : V₂} (hb₂c₂ : b₂ ≠ c₂)
    {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1) :
    kernelCutNorm μ (selectedEdgeMap μ F₁ b₁ c₁ i j U (rootedTwoDensity μ F₂ U b₂ c₂)) ≤
      substConst * ((kernelCutNorm μ U) ^ (5 / 4 : ℝ) + degreeVariance μ U +
        Real.sqrt (degreeVariance μ U * kernelCutNorm μ U)) := by
  rw [selectedEdgeMap_rootedTwoDensity_eq μ F₁ F₂ hij hb₂c₂ U]
  set F := edgeSubstGraph F₁ i j F₂ b₂ c₂
  set d : ℝ := kernelCutNorm μ U
  set A₂ : ℝ := degreeVariance μ U
  have hd54_0 : 0 ≤ d ^ (5 / 4 : ℝ) := Real.rpow_nonneg (kernelCutNorm_nonneg μ U) _
  have hA2_0 : 0 ≤ A₂ := degreeVariance_nonneg μ U
  have hsqrt_0 : 0 ≤ Real.sqrt (A₂ * d) := Real.sqrt_nonneg _
  have hF_edges : 3 ≤ F.edgeFinset.card := by
    rw [show F.edgeFinset.card = (F₁.edgeFinset.card - 1) + F₂.edgeFinset.card from
      edgeFinset_card_edgeSubstGraph F₁ hij F₂ b₂ c₂]
    omega
  have hroots_ne : (Sum.inl b₁ : V₁ ⊕ {u : V₂ // u ≠ b₂ ∧ u ≠ c₂}) ≠ Sum.inl c₁ :=
    Sum.inl_injective.ne hb₁c₁
  by_cases hstar : IsStarWithIsolated F
  · have h1 := lemma_largestars μ F hstar hF_edges hroots_ne hUsymm hUbdd
    have h2 : (2 : ℝ) ≤ substConst := le_max_right _ _
    have h1_le : (1 : ℝ) ≤ substConst := by linarith
    nlinarith
  · have hF_ne : F.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    have hnclique := not_isCliqueWithIsolated_edgeSubstGraph F₁ hF₁ F₂ hF₂ hij b₂ c₂
    have h1 := (lemma_fivepatterns F hF_ne hstar hnclique μ U hUsymm hUbdd).2.2
      (Sum.inl b₁) (Sum.inl c₁) hroots_ne
    have hpat_le : patternConst ≤ substConst := le_max_left _ _
    have hpos : 0 ≤ patternConst := patternConst_pos.le
    nlinarith [mul_le_mul_of_nonneg_right hpat_le hd54_0]

end EdgeSubstitution

end Papers.arxiv_2610_39317

end
