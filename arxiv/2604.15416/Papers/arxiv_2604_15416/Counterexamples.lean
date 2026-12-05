module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou,
   Tong Zhang, "StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large
   Language Models", arXiv:2604.15416 (v2), https://arxiv.org/abs/2604.15416. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15416.Defs
public import Papers.arxiv_2604_15416.StochasticSign
public import Papers.arxiv_2604_15416.ConvexUpper
public import Papers.arxiv_2604_15416.ConvexLower
public import Papers.arxiv_2604_15416.Stationarity
public import Papers.arxiv_2604_15416.NonconvexExp
public import Papers.arxiv_2604_15416.NonconvexUnif

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Joint Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Non-vacuity instantiations of the main upper bounds (`thm:convex-upper-bound`, `thm:oco-bound`,
`thm:nonconvex-bound`, `thm:nonconvex-bound-unif`) on genuine convex and smooth non-convex
objectives with causal filtrations and product probability spaces, together with formal disproofs
of the three source discrepancies logged in `Papers/arxiv-2604.15416/README.md#formalization-notes`
for `arXiv:2604.15416v2`.

## Main declarations

- `convex_upper_bound_nonvacuity`: joint instantiation of `thm_convex_upper_bound` and
  `thm_oco_bound` on `d = 2`, `T = 2`, `X = boxBall 1`, `f x = |x 0| + |x 1|`, and canonical
  product filtration on `Fin 2 → EuclideanSpace ℝ (Fin 2)`.
- `nonconvex_exp_nonvacuity`: joint instantiation of `thm_nonconvex_bound` on `d = 2`,
  `f x = Real.exp (-‖x‖ ^ 2 / 100)`, non-stationary initialization `x₀ = (1, 1)`
  (`gradient f x₀ ≠ 0`), and causal product space over `expMeasure 1` and `unifCubeMeasure 2`.
- `nonconvex_unif_nonvacuity`: joint instantiation of `thm_nonconvex_bound_unif` on `d = 2`,
  `f x = Real.exp (-‖x‖ ^ 2 / 100)`, non-stationary initialization `x₀ = (1, 1)`
  (`gradient f x₀ ≠ 0`), and causal product space over `uniformMeasure 0 1` and
  `unifCubeMeasure 2`.
- `erratum_thm_oco_lower_bound_singleton`: singleton domain `X = {0} ⊆ boxAround 0 (1 / 2)`
  disproving the literal domain inclusion phrasing of `thm:oco-lower-bound`.
- `erratum_thm_nonconvex_bound_ceiling`: explicit `1`-dimensional witness with both ceiling
  arguments strictly above `1`, `K = 2`, `N = 2`, and `39326 * ... < K * N` disproving the
  literal complexity constant `39326` of `thm:nonconvex-bound`.
- `erratum_thm_nonconvex_bound_unif_ceiling`: explicit `1`-dimensional witness with
  `K = N_lit = N_rep = 1` and `1323 * ... < K * N` under both `81 / 4` and `441 / 4`, disproving
  the unconditioned `1323` ceiling bound in `thm:nonconvex-bound-unif`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2604.15416v2`):
- Section 2.3 (`arxiv.tex:166-172`) and Appendix C.4 (`arxiv.tex:1366-1371`):
  `\label{thm:oco-lower-bound}`.
- Section 2.4 (`arxiv.tex:216-226`) and Appendix C.5 (`arxiv.tex:1441-1447`):
  `\label{thm:nonconvex-bound}`.
- Appendix D (`arxiv.tex:1507-1517, 1587-1589`): `\label{thm:nonconvex-bound-unif}`.

## Formalization notes

Formalizes the three genuine-carrier counterexamples documented in
`Papers/arxiv-2604.15416/README.md#formalization-notes` under standard Lean axioms only
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2604_15416

open scoped Papers.arxiv_2604_15416

private abbrev RVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma measurable_piLp_eval {d : ℕ} (i : Fin d) : Measurable fun v : RVec d ↦ v i :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

/-! ### Gaussian objective, derivative, and gradient-bound helpers -/

section GaussianHelpers

private lemma abs_mul_exp_neg_sq_le (u : ℝ) : |u| * Real.exp (-(u ^ 2)) ≤ 1 / 2 := by
  have hexp : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
  have hquad : 2 * |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
  have hpos : 0 < Real.exp (u ^ 2) := Real.exp_pos (u ^ 2)
  rw [Real.exp_neg, ← le_div_iff₀ (inv_pos.mpr hpos), div_inv_eq_mul]
  linarith

private lemma gaussianObj_hasGradientAt {d : ℕ} (c R : ℝ) (x : RVec d) :
    HasGradientAt (fun y : RVec d ↦ c * Real.exp (-‖y‖ ^ 2 / R ^ 2))
      (-(2 * c / R ^ 2 * Real.exp (-‖x‖ ^ 2 / R ^ 2)) • x) x := by
  have hsq : HasGradientAt (fun y : RVec d ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : RVec d) x
  have hinner : HasDerivAt (fun u : ℝ ↦ -u / R ^ 2) (-1 / R ^ 2) (‖x‖ ^ 2) := by
    simpa using ((hasDerivAt_id (‖x‖ ^ 2)).neg.div_const (R ^ 2))
  have hexp : HasDerivAt (fun u : ℝ ↦ c * Real.exp (-u / R ^ 2))
      (c * (Real.exp (-‖x‖ ^ 2 / R ^ 2) * (-1 / R ^ 2))) (‖x‖ ^ 2) :=
    (hinner.exp).const_mul c
  have hcomp := hexp.comp_hasGradientAt (g := fun y : RVec d ↦ ‖y‖ ^ 2) hsq
  have hsmul : (c * (Real.exp (-‖x‖ ^ 2 / R ^ 2) * (-1 / R ^ 2))) • ((2 : ℝ) • x) =
      -(2 * c / R ^ 2 * Real.exp (-‖x‖ ^ 2 / R ^ 2)) • x := by
    rw [smul_smul]; congr 1; ring
  simpa [Function.comp_def, hsmul] using hcomp

private lemma gaussianObj_props {d : ℕ} {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    {f : RVec d → ℝ} (hf : f = fun x ↦ c * Real.exp (-‖x‖ ^ 2 / R ^ 2)) :
    BddBelow (Set.range f) ∧
      IsWellBehaved f ∧
      f 0 - sInf (Set.range f) ≤ c ∧
      (∀ (x : RVec d) (i : Fin d), |gradient f x i| ≤ c / R) := by
  subst hf
  let f₀ : RVec d → ℝ := fun x ↦ c * Real.exp (-‖x‖ ^ 2 / R ^ 2)
  let g : RVec d → RVec d :=
    fun x ↦ -(2 * c / R ^ 2 * Real.exp (-‖x‖ ^ 2 / R ^ 2)) • x
  have hg : ∀ x : RVec d, HasGradientAt f₀ (g x) x :=
    fun x ↦ gaussianObj_hasGradientAt c R x
  have hg_cont : Continuous g := by
    have hcoeff : Continuous fun x : RVec d ↦
        -(2 * c / R ^ 2 * Real.exp (-‖x‖ ^ 2 / R ^ 2)) :=
      ((Real.continuous_exp.comp
        ((continuous_norm.pow 2).neg.div_const (R ^ 2))).const_mul (2 * c / R ^ 2)).neg
    exact hcoeff.smul continuous_id
  have hgrad_eq : gradient f₀ = g := funext fun x ↦ (hg x).gradient
  have hdiff : Differentiable ℝ f₀ := fun x ↦ (hg x).differentiableAt
  have hline : NonsmoothOptimization.IsLineIntegralGradient f₀ (gradient f₀) := by
    rw [hgrad_eq]
    exact NonsmoothOptimization.isLineIntegralGradient_of_hasGradientAt_of_continuous hg hg_cont
  have hwb : IsWellBehaved f₀ := isWellBehaved_iff.mpr ⟨hdiff, hline⟩
  have hnonneg : ∀ x : RVec d, 0 ≤ f₀ x := fun x ↦ mul_nonneg hc (Real.exp_pos _).le
  have hbdd : BddBelow (Set.range f₀) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hnonneg x⟩
  have hsInf_nn : 0 ≤ sInf (Set.range f₀) :=
    le_csInf ⟨f₀ 0, 0, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact hnonneg x)
  have hgap : f₀ 0 - sInf (Set.range f₀) ≤ c := by
    have hf0 : f₀ 0 = c := by simp [f₀]
    linarith
  have hbd : ∀ (x : RVec d) (i : Fin d), |gradient f₀ x i| ≤ c / R := by
    intro x i
    rw [hgrad_eq]
    dsimp only [g]
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hc) (sq_nonneg R))
        (Real.exp_pos _).le)]
    have hxi_sq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i) |>.trans_eq' ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hexp_le : Real.exp (-‖x‖ ^ 2 / R ^ 2) ≤ Real.exp (-((|x i| / R) ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, div_pow, sq_abs]
      exact neg_le_neg (div_le_div_of_nonneg_right hxi_sq (sq_nonneg R))
    have hprod_le : (|x i| / R) * Real.exp (-‖x‖ ^ 2 / R ^ 2) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hexp_le (div_nonneg (abs_nonneg _) hR.le)).trans
        ((abs_mul_exp_neg_sq_le (|x i| / R)).trans_eq' <| by
          rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hR.le)])
    calc (2 * c / R ^ 2 * Real.exp (-‖x‖ ^ 2 / R ^ 2)) * |x i|
        = (2 * c / R) * ((|x i| / R) * Real.exp (-‖x‖ ^ 2 / R ^ 2)) := by
            field_simp [hR.ne']
      _ ≤ (2 * c / R) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hprod_le (div_nonneg (mul_nonneg zero_le_two hc) hR.le)
      _ = c / R := by ring
  exact ⟨hbdd, hwb, hgap, hbd⟩

private lemma norm_sq_fin_one (x : RVec 1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

end GaussianHelpers

/-! ### Product probability space, causal filtration, and independence helpers -/

section ProductFiltration

private lemma indepFun_prefix_of_pi {T : ℕ} {β γ δ : Type*}
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Fin T → Measure β} [∀ t, IsProbabilityMeasure (μ t)]
    (t : Fin T) {φ : (Fin t.1 → β) → γ} (hφ : Measurable φ)
    {ψ : β → δ} (hψ : Measurable ψ) :
    IndepFun (fun ω : Fin T → β ↦ φ (fun u : Fin t.1 ↦ ω ⟨u.1, lt_trans u.2 t.2⟩))
      (fun ω : Fin T → β ↦ ψ (ω t)) (Measure.pi μ) := by
  have hind := (iIndepFun_pi (μ := μ) (fun _ ↦ measurable_id.aemeasurable)).indepFun_finset
    (Finset.Iio t) {t} (by simp) (fun i ↦ measurable_pi_apply i)
  let projLeft : (↥(Finset.Iio t) → β) → γ :=
    fun f ↦ φ (fun u : Fin t.1 ↦ f ⟨⟨u.1, lt_trans u.2 t.2⟩, Finset.mem_Iio.mpr u.2⟩)
  have hleft_m : Measurable projLeft := hφ.comp <| measurable_pi_iff.mpr fun u ↦
    measurable_pi_apply (⟨⟨u.1, lt_trans u.2 t.2⟩, Finset.mem_Iio.mpr u.2⟩ : ↥(Finset.Iio t))
  let projRight : (↥({t} : Finset (Fin T)) → β) → δ :=
    fun f ↦ ψ (f ⟨t, Finset.mem_singleton_self t⟩)
  have hright_m : Measurable projRight :=
    hψ.comp (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ↥({t} : Finset (Fin T))))
  exact hind.comp hleft_m hright_m

private lemma indepFun_prefix_prod_fst_snd {T : ℕ} {α E γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace E] [MeasurableSpace γ] [MeasurableSpace δ]
    (νa : Measure α) [IsProbabilityMeasure νa]
    (νe : Measure E) [IsProbabilityMeasure νe]
    (t : Fin T)
    {φ : (Fin t.1 → α × E) × α → γ} (hφ : Measurable φ)
    {ψ : E → δ} (hψ : Measurable ψ) :
    IndepFun (fun ω : Fin T → α × E ↦
        φ (fun u : Fin t.1 ↦ ω ⟨u.1, lt_trans u.2 t.2⟩, (ω t).1))
      (fun ω : Fin T → α × E ↦ ψ (ω t).2)
      (Measure.pi fun _ : Fin T ↦ νa.prod νe) := by
  let P : Measure (Fin T → α × E) := Measure.pi fun _ : Fin T ↦ νa.prod νe
  let X₀ : (Fin T → α × E) → (Fin t.1 → α × E) :=
    fun ω u ↦ ω ⟨u.1, lt_trans u.2 t.2⟩
  let X₁ : (Fin T → α × E) → α := fun ω ↦ (ω t).1
  let X₂ : (Fin T → α × E) → E := fun ω ↦ (ω t).2
  have hX₀_m : Measurable X₀ :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (⟨u.1, lt_trans u.2 t.2⟩ : Fin T)
  have hX₁_m : Measurable X₁ := measurable_fst.comp (measurable_pi_apply t)
  have hX₂_m : Measurable X₂ := measurable_snd.comp (measurable_pi_apply t)
  have hind₀ : IndepFun X₀ (fun ω ↦ ω t) P :=
    indepFun_prefix_of_pi t measurable_id measurable_id
  have hlaw_t : HasLaw (fun ω : Fin T → α × E ↦ ω t) (νa.prod νe) P :=
    (measurePreserving_eval (fun _ : Fin T ↦ νa.prod νe) t).hasLaw
  have hmap_base : Measure.map (fun ω ↦ (X₀ ω, ω t)) P =
      (Measure.map X₀ P).prod (νa.prod νe) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX₀_m.aemeasurable hlaw_t.aemeasurable).mp hind₀,
      hlaw_t.map_eq]
  have hIsProbX₀ : IsProbabilityMeasure (Measure.map X₀ P) :=
    (Measure.isProbabilityMeasure_map_iff hX₀_m.aemeasurable).2 inferInstance
  have hmap_assoc : Measure.map (fun ω ↦ ((X₀ ω, X₁ ω), X₂ ω)) P =
      ((Measure.map X₀ P).prod νa).prod νe := by
    have h1 := congrArg (Measure.map MeasurableEquiv.prodAssoc.symm)
      (Measure.prodAssoc_prod (μ := Measure.map X₀ P) (ν := νa) (τ := νe))
    rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable] at h1
    have hid : (MeasurableEquiv.prodAssoc.symm ∘ MeasurableEquiv.prodAssoc :
        ((Fin t.1 → α × E) × α) × E → ((Fin t.1 → α × E) × α) × E) = id :=
      funext fun p ↦ MeasurableEquiv.prodAssoc.left_inv p
    rw [hid, Measure.map_id] at h1
    rw [h1, ← hmap_base, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (hX₀_m.prodMk (measurable_pi_apply t))]
    congr 1
  have hmap_left : Measure.map (fun ω ↦ (X₀ ω, X₁ ω)) P = (Measure.map X₀ P).prod νa := by
    have h1 := congrArg (Measure.map Prod.fst) hmap_assoc
    rw [Measure.map_map measurable_fst ((hX₀_m.prodMk hX₁_m).prodMk hX₂_m),
      Measure.map_fst_prod] at h1
    simpa [Function.comp_def] using h1
  have hmap_right : Measure.map X₂ P = νe :=
    (measurePreserving_snd.comp (measurePreserving_eval (fun _ : Fin T ↦ νa.prod νe) t)).map_eq
  have hind_pair : IndepFun (fun ω ↦ (X₀ ω, X₁ ω)) X₂ P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map (hX₀_m.prodMk hX₁_m).aemeasurable
      hX₂_m.aemeasurable).mpr ?_
    rw [hmap_assoc, hmap_left, hmap_right]
  exact hind_pair.comp hφ hψ

private def causalPrefix {T : ℕ} {α E : Type*} (t : Fin T) (ω : Fin T → α × E) :
    (Fin (t.1 + 1) → α) × (Fin t.1 → E) :=
  (fun u ↦ (ω ⟨u.1, lt_of_lt_of_le u.2 t.2⟩).1, fun u ↦ (ω ⟨u.1, lt_trans u.2 t.2⟩).2)

private lemma measurable_causalPrefix {T : ℕ} {α E : Type*}
    [MeasurableSpace α] [MeasurableSpace E] (t : Fin T) :
    Measurable (causalPrefix (T := T) (α := α) (E := E) t) :=
  (measurable_pi_iff.mpr fun u ↦ measurable_fst.comp
    (measurable_pi_apply (⟨u.1, lt_of_lt_of_le u.2 t.2⟩ : Fin T))).prodMk
    (measurable_pi_iff.mpr fun u ↦ measurable_snd.comp
      (measurable_pi_apply (⟨u.1, lt_trans u.2 t.2⟩ : Fin T)))

private abbrev causalFiltr {T : ℕ} {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    (t : Fin T) : MeasurableSpace (Fin T → α × E) :=
  MeasurableSpace.comap (causalPrefix t) inferInstance

private lemma causalFiltr_le {T : ℕ} {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    (t : Fin T) : causalFiltr (T := T) (α := α) (E := E) t ≤ MeasurableSpace.pi :=
  (measurable_causalPrefix t).comap_le

private lemma causalFiltr_mono {T : ℕ} {α E : Type*} [MeasurableSpace α] [MeasurableSpace E] :
    Monotone (causalFiltr (T := T) (α := α) (E := E)) := by
  intro t₁ t₂ hle
  let restr : (Fin (t₂.1 + 1) → α) × (Fin t₂.1 → E) →
      (Fin (t₁.1 + 1) → α) × (Fin t₁.1 → E) :=
    fun p ↦ (fun u ↦ p.1 ⟨u.1, lt_of_lt_of_le u.2 (Nat.succ_le_succ hle)⟩,
      fun u ↦ p.2 ⟨u.1, lt_of_lt_of_le u.2 hle⟩)
  have hrestr_m : Measurable restr :=
    (measurable_pi_iff.mpr fun u ↦
      (measurable_pi_apply (⟨u.1, lt_of_lt_of_le u.2 (Nat.succ_le_succ hle)⟩ :
        Fin (t₂.1 + 1))).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun u ↦
        (measurable_pi_apply (⟨u.1, lt_of_lt_of_le u.2 hle⟩ : Fin t₂.1)).comp measurable_snd)
  have hcomp : causalPrefix (T := T) (α := α) (E := E) t₁ = restr ∘ causalPrefix t₂ := by
    ext ω <;> rfl
  have hmeas_t₁ : @Measurable (Fin T → α × E) ((Fin (t₁.1 + 1) → α) × (Fin t₁.1 → E))
      (causalFiltr t₂) inferInstance (causalPrefix t₁) := by
    rw [hcomp]
    exact hrestr_m.comp (@Measurable.of_comap_le _ _ (causalFiltr t₂) inferInstance
      (causalPrefix t₂) le_rfl)
  exact hmeas_t₁.comap_le

private lemma measurable_causalPrefix_at {T : ℕ} {α E : Type*}
    [MeasurableSpace α] [MeasurableSpace E] (t : Fin T) :
    @Measurable (Fin T → α × E) ((Fin (t.1 + 1) → α) × (Fin t.1 → E))
      (causalFiltr t) inferInstance (causalPrefix t) :=
  @Measurable.of_comap_le _ _ (causalFiltr t) inferInstance (causalPrefix t) le_rfl

private lemma measurable_causalTrunc {T : ℕ} {α E : Type*}
    [MeasurableSpace α] [MeasurableSpace E] (t : Fin T) :
    @Measurable (Fin T → α × E) (Fin t.1 → α × E) (causalFiltr t) MeasurableSpace.pi
      (fun ω (u : Fin t.1) ↦ ω ⟨u.1, lt_trans u.2 t.2⟩) := by
  refine @measurable_pi_iff _ _ _ (causalFiltr t) _ _ |>.mpr fun u ↦ ?_
  have heq : (fun ω : Fin T → α × E ↦ ω ⟨u.1, lt_trans u.2 t.2⟩) =
      fun ω ↦ ((causalPrefix t ω).1 ⟨u.1, Nat.lt_succ_of_lt u.2⟩,
        (causalPrefix t ω).2 u) := rfl
  rw [heq]
  exact ((measurable_pi_apply (⟨u.1, Nat.lt_succ_of_lt u.2⟩ : Fin (t.1 + 1))).comp
    (measurable_fst.comp (measurable_causalPrefix_at t))).prodMk
    ((measurable_pi_apply u).comp (measurable_snd.comp (measurable_causalPrefix_at t)))

private lemma measurable_eval_fst_causalFiltr {T : ℕ} {α E : Type*}
    [MeasurableSpace α] [MeasurableSpace E] {u t : Fin T} (hut : u ≤ t) :
    @Measurable (Fin T → α × E) α (causalFiltr t) inferInstance (fun ω ↦ (ω u).1) := by
  have heq : (fun ω : Fin T → α × E ↦ (ω u).1) =
      fun ω ↦ (causalPrefix t ω).1 ⟨u.1, Nat.lt_succ_of_le hut⟩ := rfl
  rw [heq]
  exact (measurable_pi_apply (⟨u.1, Nat.lt_succ_of_le hut⟩ : Fin (t.1 + 1))).comp
    (measurable_fst.comp (measurable_causalPrefix_at t))

private lemma measurable_eval_snd_causalFiltr {T : ℕ} {α E : Type*}
    [MeasurableSpace α] [MeasurableSpace E] {u t : Fin T} (hut : u < t) :
    @Measurable (Fin T → α × E) E (causalFiltr t) inferInstance (fun ω ↦ (ω u).2) := by
  have heq : (fun ω : Fin T → α × E ↦ (ω u).2) =
      fun ω ↦ (causalPrefix t ω).2 ⟨u.1, hut⟩ := rfl
  rw [heq]
  exact (measurable_pi_apply (⟨u.1, hut⟩ : Fin t.1)).comp
    (measurable_snd.comp (measurable_causalPrefix_at t))

end ProductFiltration

/-! ### Joint non-vacuity witness for `thm_convex_upper_bound` and `thm_oco_bound` -/

section ConvexNonvacuity

private def signSubgrad {d : ℕ} (x : RVec d) : RVec d :=
  WithLp.toLp 2 fun i ↦ Real.sign (x i)

private lemma signSubgrad_apply {d : ℕ} (x : RVec d) (i : Fin d) :
    signSubgrad x i = Real.sign (x i) := rfl

private lemma measurable_signSubgrad {d : ℕ} : Measurable (signSubgrad (d := d)) := by
  have hsign : Measurable Real.sign := by
    rw [show Real.sign = fun r : ℝ ↦ if r < 0 then -1 else if 0 < r then 1 else 0 from rfl]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
    (Measurable.of_eval fun i ↦ hsign.comp (measurable_piLp_eval i))

private lemma abs_signSubgrad_le_one {d : ℕ} (x : RVec d) (i : Fin d) :
    |signSubgrad x i| ≤ 1 := by
  rw [signSubgrad_apply]
  rcases Real.sign_apply_eq (x i) with h | h | h <;> norm_num [h]

private lemma isSubgradientAt_l1_two (x : RVec 2) :
    IsSubgradientAt (fun z : RVec 2 ↦ |z 0| + |z 1|) x (signSubgrad x) := by
  rw [isSubgradientAt_iff]
  intro y
  have h1d (a b : ℝ) : |a| + Real.sign a * (b - a) ≤ |b| := by
    rcases lt_trichotomy a 0 with h | rfl | h
    · rw [Real.sign_of_neg h, abs_of_neg h]
      linarith [neg_le_abs b]
    · simp
    · rw [Real.sign_of_pos h, abs_of_pos h]
      linarith [le_abs_self b]
  have hinner : ⟪signSubgrad x, y - x⟫_ℝ =
      Real.sign (x 0) * (y 0 - x 0) + Real.sign (x 1) * (y 1 - x 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Real.inner_apply, PiLp.sub_apply, signSubgrad_apply]
  linarith [h1d (x 0) (y 0), h1d (x 1) (y 1)]

private lemma convexOn_l1_two :
    ConvexOn ℝ Set.univ (fun z : RVec 2 ↦ |z 0| + |z 1|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith

private def convexOracleState (X : Set (RVec 2)) (x₁ : RVec 2) (η : ℕ → ℝ)
    (n : ℕ → RVec 2) : ℕ → RVec 2 × RVec 2
  | 0 => (x₁, 0)
  | k + 1 =>
      let st := convexOracleState X x₁ η n k
      onlineStoSignSGDStep X st (signSubgrad st.1) (η k) (n k)

private lemma convexOracleState_eq_of_prefix (X : Set (RVec 2)) (x₁ : RVec 2) (η : ℕ → ℝ)
    {n₁ n₂ : ℕ → RVec 2} {k : ℕ} (h : ∀ m < k, n₁ m = n₂ m) :
    convexOracleState X x₁ η n₁ k = convexOracleState X x₁ η n₂ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [convexOracleState]
      rw [ih (fun r hr ↦ h r (Nat.lt_succ_of_lt hr)), h m (Nat.lt_succ_self m)]

private lemma measurable_convexOracleState {X : Set (RVec 2)} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) (x₁ : RVec 2) (η : ℕ → ℝ) (k : ℕ) :
    Measurable fun n : ℕ → RVec 2 ↦ convexOracleState X x₁ η n k := by
  induction k with
  | zero => exact measurable_const
  | succ m ih =>
      simp only [convexOracleState]
      exact (measurable_onlineStoSignSGDStep hX (η m)).comp
        (ih.prodMk ((measurable_signSubgrad.comp (measurable_fst.comp ih)).prodMk
          (measurable_pi_apply m)))

private lemma convexOracleState_eq_traj {T : ℕ} (X : Set (RVec 2)) (x₁ : RVec 2) (η : ℕ → ℝ)
    (n : Fin T → RVec 2) (k : ℕ) (hk : k ≤ T) :
    let g : Fin T → RVec 2 := fun s ↦ signSubgrad (convexOracleState X x₁ η (padSeq n) s.1).1
    onlineStoSignSGDTraj X x₁ (padSeq g) η (padSeq n) k =
      convexOracleState X x₁ η (padSeq n) k := by
  intro g
  induction k with
  | zero => simp [convexOracleState]
  | succ m ih =>
      have hm : m < T := hk
      rw [onlineStoSignSGDTraj_succ, ih hm.le]
      simp only [convexOracleState, padSeq_of_lt _ hm, g]

/-- **Joint non-vacuity witness for `thm_convex_upper_bound` and `thm_oco_bound`**:
with `d = 2`, `T = 2`, `X = boxBall 1` (`DInf = 2`), non-smooth convex objective
`f x = |x 0| + |x 1|`, non-minimizer initialization `x₁ = (1, 1) ∈ X`, product uniform noise space
`Ω = Fin 2 → EuclideanSpace ℝ (Fin 2)` with `P = Measure.pi fun _ ↦ unifCubeMeasure 2`, and
canonical prefix filtration `ℱ`, every hypothesis of `thm_convex_upper_bound` and `thm_oco_bound`
holds simultaneously, and both theorems yield their respective bounds. -/
theorem convex_upper_bound_nonvacuity :
    let d : ℕ := 2
    let T : ℕ := 2
    let X : Set (EuclideanSpace ℝ (Fin d)) := boxBall 1
    let DInf : ℝ := 2
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ |x 0| + |x 1|
    let L : Fin d → ℝ := fun _ ↦ 1
    let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1)
    let Ω := Fin T → EuclideanSpace ℝ (Fin d)
    let P : Measure Ω := Measure.pi fun _ ↦ unifCubeMeasure d
    let n : Fin T → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ ω t
    let ℱ : Fin T → MeasurableSpace Ω := fun t ↦
      MeasurableSpace.comap (fun ω (s : Fin t) ↦ ω ⟨s.1, lt_trans s.2 t.2⟩) inferInstance
    ∃ (g : Fin T → Ω → EuclideanSpace ℝ (Fin d)),
      IsConvexDomain X DInf ∧ HasConvexMinimizer f X ∧ x₁ ∈ X ∧
        HasCoordGradHistBound P g L ∧
        (∀ t, ℱ t ≤ (inferInstance : MeasurableSpace Ω)) ∧ Monotone ℱ ∧
        (∀ s : Fin T, (hs : s.1 + 1 < T) → AEStronglyMeasurable[ℱ ⟨s.1 + 1, hs⟩] (g s) P) ∧
        (∀ s : Fin T, (hs : s.1 + 1 < T) → AEStronglyMeasurable[ℱ ⟨s.1 + 1, hs⟩] (n s) P) ∧
        (∀ (t : Fin T) (i : Fin d), P[fun ω ↦ g t ω i | ℱ t] =ᵐ[P] fun ω ↦ g t ω i) ∧
        (∀ (t : Fin T) (ω : Ω),
          IsSubgradientAt f
            ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω)
              (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1)))
              (padSeq fun s ↦ n s ω) t.1).1)
            (g t ω)) ∧
        (∀ t : Fin T, HasLaw (n t) (unifCubeMeasure d) P) ∧
        (∀ t : Fin T, IndepFun (fun ω ↦ (g t ω,
          fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω)))
          (n t) P) ∧
        (∃ xStar ∈ X, IsMinOn f X xStar ∧
          ∫ ω, f ((T : ℝ)⁻¹ • ∑ t : Fin T,
            (onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω)
              (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1)))
              (padSeq fun s ↦ n s ω) t.1).1) - f xStar ∂P ≤
            Real.sqrt 2 * DInf * (∑ i : Fin d, L i) / Real.sqrt T) ∧
        (∫ ω, sSup ((fun u ↦ ∑ t : Fin T,
            (f ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω)
              (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1)))
              (padSeq fun s ↦ n s ω) t.1).1) - f u)) '' X) ∂P ≤
          (2 + Real.sqrt 2) * DInf * (∑ i : Fin d, L i) * Real.sqrt T) := by
  intro d T X DInf f L x₁ Ω P n ℱ
  let η : ℕ → ℝ := fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))
  let g : Fin T → Ω → RVec d :=
    fun t ω ↦ signSubgrad (convexOracleState X x₁ η (padSeq ω) t.1).1
  have hX : IsConvexDomain X DInf := by
    simpa [X, DInf, show (2 : ℝ) / 2 = 1 by norm_num] using
      isConvexDomain_boxBall (d := d) (by norm_num : (0 : ℝ) ≤ DInf)
  have hf_min : HasConvexMinimizer f X := by
    refine hasConvexMinimizer_iff.mpr ⟨convexOn_l1_two, 0, mem_boxBall_iff.2 fun _ ↦ by norm_num,
      fun y _ ↦ ?_⟩
    simp only [f, PiLp.zero_apply, abs_zero, add_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hx₁ : x₁ ∈ X := mem_boxBall_iff.2 fun _ ↦ by norm_num [x₁]
  let prefMap (t : Fin T) (ω : Ω) : Fin t.1 → RVec d :=
    fun s ↦ ω ⟨s.1, lt_trans s.2 t.2⟩
  have hpref_m (t : Fin T) : Measurable (prefMap t) :=
    measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (⟨s.1, lt_trans s.2 t.2⟩ : Fin T)
  have hℱ_le : ∀ t : Fin T, ℱ t ≤ (inferInstance : MeasurableSpace Ω) :=
    fun t ↦ (hpref_m t).comap_le
  have hℱ_mono : Monotone ℱ := by
    intro t₁ t₂ hle
    let restr : (Fin t₂.1 → RVec d) → (Fin t₁.1 → RVec d) :=
      fun h s ↦ h ⟨s.1, lt_of_lt_of_le s.2 hle⟩
    have hrestr_m : Measurable restr := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply _
    have hcomp : prefMap t₁ = restr ∘ prefMap t₂ := rfl
    have hm : @Measurable Ω (Fin t₁.1 → RVec d) (ℱ t₂) inferInstance (prefMap t₁) := by
      rw [hcomp]
      exact hrestr_m.comp (@Measurable.of_comap_le _ _ (ℱ t₂) inferInstance (prefMap t₂) le_rfl)
    exact hm.comap_le
  let gFromPref (t : Fin T) (h : Fin t.1 → RVec d) : RVec d :=
    signSubgrad (convexOracleState X x₁ η (padSeq h) t.1).1
  have hgFromPref_m (t : Fin T) : Measurable (gFromPref t) :=
    measurable_signSubgrad.comp (measurable_fst.comp
      ((measurable_convexOracleState hX x₁ η t.1).comp (measurable_padSeq (T := t.1))))
  have hg_eq (t : Fin T) (ω : Ω) : g t ω = gFromPref t (prefMap t ω) := by
    dsimp only [g, gFromPref, prefMap]
    congr 2
    refine convexOracleState_eq_of_prefix X x₁ η fun m hm ↦ ?_
    rw [padSeq_of_lt _ (lt_trans hm t.2), padSeq_of_lt _ hm]
  have hg_ℱ_m (t : Fin T) : @Measurable Ω (RVec d) (ℱ t) inferInstance (g t) := by
    have hfun : g t = fun ω ↦ gFromPref t (prefMap t ω) := funext (hg_eq t)
    rw [hfun]
    exact (hgFromPref_m t).comp
      (@Measurable.of_comap_le _ _ (ℱ t) inferInstance (prefMap t) le_rfl)
  have hg_m (t : Fin T) : Measurable (g t) := (hg_ℱ_m t).mono (hℱ_le t) le_rfl
  have hL : HasCoordGradHistBound P g L := by
    refine (hasCoordGradHistBound_def P g L).mpr ⟨fun _ ↦ zero_le_one,
      fun t ↦ (hg_m t).aestronglyMeasurable, fun i ↦ ?_⟩
    have hbd : ∀ ω : Ω, coordHistNorm (fun t ↦ g t ω) i ^ 2 ≤ (L i) ^ 2 := fun ω ↦ by
      have h1 : coordHistNorm (fun t ↦ g t ω) i ≤ 1 :=
        (coordHistNorm_le_iff zero_le_one).2 fun t ↦ abs_signSubgrad_le_one _ i
      simpa [L] using pow_le_pow_left₀ (coordHistNorm_nonneg _ i) h1 2
    have hmeas_sq : Measurable fun ω : Ω ↦ coordHistNorm (fun t ↦ g t ω) i ^ 2 := by
      have h1 : ∀ ω : Ω, coordHistNorm (fun t ↦ g t ω) i =
          ‖WithLp.toLp ⊤ (fun t : Fin T ↦ g t ω i)‖ := fun ω ↦ coordHistNorm_def _ i
      simp_rw [h1]
      exact (continuous_norm.measurable.comp ((WithLp.measurable_toLp ⊤ (Fin T → ℝ)).comp
        (measurable_pi_iff.mpr fun t ↦ (measurable_piLp_eval i).comp (hg_m t)))).pow_const 2
    have hint : Integrable (fun ω : Ω ↦ coordHistNorm (fun t ↦ g t ω) i ^ 2) P :=
      Integrable.of_bound hmeas_sq.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa [L] using hbd ω)
    refine ⟨hint, ?_⟩
    calc ∫ ω, coordHistNorm (fun t ↦ g t ω) i ^ 2 ∂P
        ≤ ∫ _ω : Ω, (L i) ^ 2 ∂P := integral_mono hint (integrable_const _) hbd
      _ = (L i) ^ 2 := by simp [P]
  have hg_adapt : ∀ s : Fin T, (hs : s.1 + 1 < T) →
      AEStronglyMeasurable[ℱ ⟨s.1 + 1, hs⟩] (g s) P := fun s hs ↦
    ((hg_ℱ_m s).mono (hℱ_mono (Nat.le_succ s.1)) le_rfl).stronglyMeasurable.aestronglyMeasurable
  have hn_adapt : ∀ s : Fin T, (hs : s.1 + 1 < T) →
      AEStronglyMeasurable[ℱ ⟨s.1 + 1, hs⟩] (n s) P := fun s hs ↦ by
    have heq : n s = fun ω ↦ prefMap ⟨s.1 + 1, hs⟩ ω ⟨s.1, Nat.lt_succ_self s.1⟩ := rfl
    rw [heq]
    have hm : @Measurable Ω (RVec d) (ℱ ⟨s.1 + 1, hs⟩) inferInstance
        (fun ω ↦ prefMap ⟨s.1 + 1, hs⟩ ω ⟨s.1, Nat.lt_succ_self s.1⟩) :=
      (measurable_pi_apply (⟨s.1, Nat.lt_succ_self s.1⟩ : Fin (s.1 + 1))).comp
        (@Measurable.of_comap_le _ _ (ℱ ⟨s.1 + 1, hs⟩) inferInstance
          (prefMap ⟨s.1 + 1, hs⟩) le_rfl)
    exact hm.stronglyMeasurable.aestronglyMeasurable
  have hgExp_cond : ∀ (t : Fin T) (i : Fin d),
      P[fun ω ↦ g t ω i | ℱ t] =ᵐ[P] fun ω ↦ g t ω i := fun t i ↦ by
    have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ g t ω i) :=
      ((measurable_piLp_eval i).comp (hg_ℱ_m t)).stronglyMeasurable
    have hint : Integrable (fun ω ↦ g t ω i) P := (integrable_piLp_iff (q := 2)).1
      (hL.integrable t) i
    exact ae_of_all P (congrFun (condExp_of_stronglyMeasurable (hℱ_le t) hsm hint))
  have htraj_eq (t : Fin T) (ω : Ω) :
      onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω) η (padSeq fun s ↦ n s ω) t.1 =
        convexOracleState X x₁ η (padSeq ω) t.1 :=
    convexOracleState_eq_traj X x₁ η ω t.1 t.2.le
  have hgExp_sub : ∀ (t : Fin T) (ω : Ω),
      IsSubgradientAt f
        ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω) η
          (padSeq fun s ↦ n s ω) t.1).1) (g t ω) := fun t ω ↦ by
    rw [htraj_eq t ω]
    exact isSubgradientAt_l1_two _
  have hn_law : ∀ t : Fin T, HasLaw (n t) (unifCubeMeasure d) P := fun t ↦
    (measurePreserving_eval (fun _ : Fin T ↦ unifCubeMeasure d) t).hasLaw
  have hn_indep : ∀ t : Fin T, IndepFun (fun ω ↦ (g t ω,
      fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) (n t) P := by
    intro t
    let φ : (Fin t.1 → RVec d) → RVec d × (Fin t.1 → RVec d × RVec d) := fun h ↦
      (gFromPref t h, fun s : Fin t.1 ↦
        (gFromPref ⟨s.1, lt_trans s.2 t.2⟩ (fun u ↦ h ⟨u.1, lt_trans u.2 s.2⟩), h s))
    have hφ_m : Measurable φ := (hgFromPref_m t).prodMk (measurable_pi_iff.mpr fun s ↦
      ((hgFromPref_m ⟨s.1, lt_trans s.2 t.2⟩).comp (measurable_pi_iff.mpr fun u ↦
        measurable_pi_apply (⟨u.1, lt_trans u.2 s.2⟩ : Fin t.1))).prodMk (measurable_pi_apply s))
    have hcomp : (fun ω ↦ (g t ω,
        fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) =
        fun ω ↦ φ (prefMap t ω) := by
      ext ω : 1
      refine Prod.ext (hg_eq t ω) (funext fun s ↦ Prod.ext (hg_eq _ ω) rfl)
    rw [hcomp]
    exact indepFun_prefix_of_pi t hφ_m measurable_id
  have hf_int : Integrable (fun ω ↦ sSup ((fun u ↦ ∑ t : Fin T,
      (f ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω) η
        (padSeq fun s ↦ n s ω) t.1).1) - f u)) '' X)) P := by
    have h0_mem : (0 : RVec d) ∈ X := mem_boxBall_iff.2 fun _ ↦ by norm_num
    have hsSup_eq (ω : Ω) : sSup ((fun u ↦ ∑ t : Fin T,
        (f ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω) η
          (padSeq fun s ↦ n s ω) t.1).1) - f u)) '' X) =
        ∑ t : Fin T, f ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω) η
          (padSeq fun s ↦ n s ω) t.1).1) := by
      refine le_antisymm (csSup_le ⟨_, 0, h0_mem, rfl⟩ ?_) ?_
      · rintro _ ⟨u, _, rfl⟩
        refine Finset.sum_le_sum fun t _ ↦ ?_
        linarith [add_nonneg (abs_nonneg (u 0)) (abs_nonneg (u 1))]
      · refine le_csSup ?_ ⟨0, h0_mem, by simp [f]⟩
        refine ⟨∑ t : Fin T, f ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω) η
          (padSeq fun s ↦ n s ω) t.1).1), ?_⟩
        rintro _ ⟨u, _, rfl⟩
        refine Finset.sum_le_sum fun t _ ↦ ?_
        linarith [add_nonneg (abs_nonneg (u 0)) (abs_nonneg (u 1))]
    simp_rw [hsSup_eq]
    refine integrable_finsetSum Finset.univ fun t _ ↦ ?_
    have hmeas_t : Measurable fun ω : Ω ↦ f ((onlineStoSignSGDTraj X x₁
        (padSeq fun s ↦ g s ω) η (padSeq fun s ↦ n s ω) t.1).1) := by
      simp_rw [htraj_eq t]
      have hf_cont : Continuous f :=
        (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).add
          (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))
      exact hf_cont.measurable.comp (measurable_fst.comp
        ((measurable_convexOracleState hX x₁ η t.1).comp (measurable_padSeq (T := T))))
    refine Integrable.of_bound hmeas_t.aestronglyMeasurable 2 (ae_of_all P fun ω ↦ ?_)
    have hmem : (onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω) η
        (padSeq fun s ↦ n s ω) t.1).1 ∈ X := by
      rw [onlineStoSignSGDTraj_def]
      exact onlineStoSignSGDTrajFrom_mem hX hx₁ _ η _ t.1
    rw [mem_boxBall_iff] at hmem
    rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact (add_le_add (hmem 0) (hmem 1)).trans_eq (by norm_num)
  have hconv := thm_convex_upper_bound (by decide : 1 ≤ T) hX hf_min hx₁ hL ℱ hℱ_le hℱ_mono
    hg_adapt hn_adapt hgExp_cond hgExp_sub hn_law hn_indep
  have hoco := thm_oco_bound hX hx₁ (fun _ _ ↦ f) hL hn_law hn_indep hgExp_sub hf_int
  exact ⟨g, hX, hf_min, hx₁, hL, hℱ_le, hℱ_mono, hg_adapt, hn_adapt, hgExp_cond, hgExp_sub,
    hn_law, hn_indep, hconv, hoco⟩

end ConvexNonvacuity

/-! ### Shared causal product oracle and non-vacuity witnesses (`thm:nonconvex-bound`, `-unif`) -/

section NonconvexNonvacuity

private def causalOracleStep {d : ℕ} (nextX : RVec d → RVec d → ℝ → RVec d) (η : ℕ → ℝ)
    (DInf : ℝ) (f : RVec d → ℝ) (k : ℕ) (st : RVec d × RVec d × RVec d) (sn : ℝ × RVec d) :
    RVec d × RVec d × RVec d :=
  let g := gradient f (st.1 + sn.1 • st.2.1)
  let dNext := onlineStoSignSGDStep (boxBall DInf) st.2 g (η k) sn.2
  (nextX st.1 st.2.1 sn.1, dNext.1, dNext.2)

private lemma measurable_causalOracleStep {d : ℕ}
    {nextX : RVec d → RVec d → ℝ → RVec d}
    (hnextX : Measurable fun p : (RVec d × RVec d) × ℝ ↦ nextX p.1.1 p.1.2 p.2)
    (η : ℕ → ℝ) {DInf : ℝ} (hD : 0 ≤ DInf) {f : RVec d → ℝ}
    (hgrad_m : Measurable (gradient f)) (k : ℕ) :
    Measurable fun p : (RVec d × RVec d × RVec d) × (ℝ × RVec d) ↦
      causalOracleStep nextX η DInf f k p.1 p.2 := by
  have hX : IsConvexDomain (boxBall (d := d) DInf) (2 * DInf) := by
    simpa using isConvexDomain_boxBall (d := d) (mul_nonneg zero_le_two hD)
  have hx' : Measurable fun p : (RVec d × RVec d × RVec d) × (ℝ × RVec d) ↦
      nextX p.1.1 p.1.2.1 p.2.1 :=
    hnextX.comp ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd.fst)
  have hw : Measurable fun p : (RVec d × RVec d × RVec d) × (ℝ × RVec d) ↦
      p.1.1 + p.2.1 • p.1.2.1 :=
    measurable_fst.fst.add (measurable_snd.fst.smul measurable_fst.snd.fst)
  have hdNext : Measurable fun p : (RVec d × RVec d × RVec d) × (ℝ × RVec d) ↦
      onlineStoSignSGDStep (boxBall DInf) p.1.2 (gradient f (p.1.1 + p.2.1 • p.1.2.1))
        (η k) p.2.2 :=
    (measurable_onlineStoSignSGDStep hX (η k)).comp
      (measurable_fst.snd.prodMk ((hgrad_m.comp hw).prodMk measurable_snd.snd))
  exact hx'.prodMk ((measurable_fst.comp hdNext).prodMk (measurable_snd.comp hdNext))

private def causalOracleState {d : ℕ} (nextX : RVec d → RVec d → ℝ → RVec d) (η : ℕ → ℝ)
    (DInf : ℝ) (x₀ Δ₀ : RVec d) (f : RVec d → ℝ) (sn : ℕ → ℝ × RVec d) :
    ℕ → RVec d × RVec d × RVec d
  | 0 => (x₀, Δ₀, 0)
  | k + 1 =>
      causalOracleStep nextX η DInf f k (causalOracleState nextX η DInf x₀ Δ₀ f sn k) (sn k)

private lemma causalOracleState_eq_of_prefix {d : ℕ} (nextX : RVec d → RVec d → ℝ → RVec d)
    (η : ℕ → ℝ) (DInf : ℝ) (x₀ Δ₀ : RVec d) (f : RVec d → ℝ) {sn₁ sn₂ : ℕ → ℝ × RVec d}
    {k : ℕ} (h : ∀ m < k, sn₁ m = sn₂ m) :
    causalOracleState nextX η DInf x₀ Δ₀ f sn₁ k =
      causalOracleState nextX η DInf x₀ Δ₀ f sn₂ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [causalOracleState]
      rw [ih (fun r hr ↦ h r (Nat.lt_succ_of_lt hr)), h m (Nat.lt_succ_self m)]

private lemma measurable_causalOracleState {d : ℕ}
    {nextX : RVec d → RVec d → ℝ → RVec d}
    (hnextX : Measurable fun p : (RVec d × RVec d) × ℝ ↦ nextX p.1.1 p.1.2 p.2)
    (η : ℕ → ℝ) {DInf : ℝ} (hD : 0 ≤ DInf) (x₀ Δ₀ : RVec d) {f : RVec d → ℝ}
    (hgrad_m : Measurable (gradient f)) (k : ℕ) :
    Measurable fun sn : ℕ → ℝ × RVec d ↦ causalOracleState nextX η DInf x₀ Δ₀ f sn k := by
  induction k with
  | zero => exact measurable_const
  | succ m ih =>
      simp only [causalOracleState]
      exact (measurable_causalOracleStep hnextX η hD hgrad_m m).comp
        (ih.prodMk (measurable_pi_apply m))

private def causalOracleGrad {d T : ℕ} (nextX : RVec d → RVec d → ℝ → RVec d) (η : ℕ → ℝ)
    (DInf : ℝ) (x₀ Δ₀ : RVec d) (f : RVec d → ℝ) (t : Fin T) (ω : Fin T → ℝ × RVec d) :
    RVec d :=
  let st := causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1
  gradient f (st.1 + (ω t).1 • st.2.1)

private lemma causalOracle_props {d T : ℕ}
    (nextX : RVec d → RVec d → ℝ → RVec d)
    (hnextX : Measurable fun p : (RVec d × RVec d) × ℝ ↦ nextX p.1.1 p.1.2 p.2)
    (η : ℕ → ℝ) {DInf : ℝ} (hD : 0 ≤ DInf) (x₀ Δ₀ : RVec d) {f : RVec d → ℝ}
    (hgrad_m : Measurable (gradient f)) {L : Fin d → ℝ} (hL_nn : ∀ i, 0 ≤ L i)
    (hgrad_bd : ∀ (x : RVec d) (i : Fin d), |gradient f x i| ≤ L i)
    (νs : Measure ℝ) [IsProbabilityMeasure νs]
    (νn : Measure (RVec d)) [IsProbabilityMeasure νn]
    (𝒢 : Fin T → MeasurableSpace (Fin T → ℝ × RVec d)) (h𝒢 : 𝒢 = causalFiltr) :
    let Ω := Fin T → ℝ × RVec d
    let P : Measure Ω := Measure.pi fun _ ↦ νs.prod νn
    let g : Fin T → Ω → RVec d := causalOracleGrad nextX η DInf x₀ Δ₀ f
    HasCoordGradHistBound P g L ∧
      (∀ t, HasLaw (fun ω : Ω ↦ (ω t).1) νs P) ∧
      (∀ t, HasLaw (fun ω : Ω ↦ (ω t).2) νn P) ∧
      (∀ t, 𝒢 t ≤ MeasurableSpace.pi) ∧
      Monotone 𝒢 ∧
      (∀ u t : Fin T, u < t → AEStronglyMeasurable[𝒢 t] (g u) P) ∧
      (∀ u t : Fin T, u < t → AEStronglyMeasurable[𝒢 t] (fun ω : Ω ↦ (ω u).2) P) ∧
      (∀ t : Fin T, AEStronglyMeasurable[𝒢 t] (fun ω : Ω ↦ (ω t).1) P) ∧
      (∀ t : Fin T, AEStronglyMeasurable[𝒢 t]
        (fun ω : Ω ↦ (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) (t.1 + 1)).1) P) ∧
      (∀ t : Fin T, AEStronglyMeasurable[𝒢 t]
        (fun ω : Ω ↦ (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).2.1) P) ∧
      (∀ t : Fin T, IndepFun (fun ω : Ω ↦
        ((causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).1,
         (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).2.1))
        (fun ω : Ω ↦ (ω t).1) P) ∧
      (∀ t : Fin T, IndepFun (fun ω : Ω ↦ (g t ω,
        fun r : Fin t ↦ (g ⟨r.1, lt_trans r.2 t.2⟩ ω, (ω ⟨r.1, lt_trans r.2 t.2⟩).2)))
        (fun ω : Ω ↦ (ω t).2) P) ∧
      (∀ (t : Fin T) (i : Fin d), P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦ g t ω i) := by
  subst h𝒢
  intro Ω P g
  let stOfPref (k : ℕ) (p : Fin k → ℝ × RVec d) : RVec d × RVec d × RVec d :=
    causalOracleState nextX η DInf x₀ Δ₀ f (padSeq p) k
  have hstOfPref_eq (k : ℕ) (hk : k ≤ T) (ω : Ω) :
      causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) k =
        stOfPref k (fun u : Fin k ↦ ω ⟨u.1, lt_of_lt_of_le u.2 hk⟩) := by
    refine causalOracleState_eq_of_prefix nextX η DInf x₀ Δ₀ f fun m hm ↦ ?_
    rw [padSeq_of_lt _ (lt_of_lt_of_le hm hk), padSeq_of_lt _ hm]
  have hstOfPref_m (k : ℕ) : Measurable (stOfPref k) :=
    (measurable_causalOracleState hnextX η hD x₀ Δ₀ hgrad_m k).comp (measurable_padSeq (T := k))
  have hst_𝒢_m (t : Fin T) : @Measurable Ω (RVec d × RVec d × RVec d) (causalFiltr t) inferInstance
      (fun ω ↦ causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1) := by
    have heq : (fun ω : Ω ↦ causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1) =
        fun ω ↦ stOfPref t.1 (fun u : Fin t.1 ↦ ω ⟨u.1, lt_trans u.2 t.2⟩) :=
      funext fun ω ↦ hstOfPref_eq t.1 t.2.le ω
    rw [heq]
    exact (hstOfPref_m t.1).comp (measurable_causalTrunc t)
  have hg_𝒢_m (t : Fin T) : @Measurable Ω (RVec d) (causalFiltr t) inferInstance (g t) :=
    hgrad_m.comp ((measurable_fst.comp (hst_𝒢_m t)).add
      ((measurable_eval_fst_causalFiltr le_rfl).smul
        (measurable_fst.comp (measurable_snd.comp (hst_𝒢_m t)))))
  have hg_m (t : Fin T) : Measurable (g t) := (hg_𝒢_m t).mono (causalFiltr_le t) le_rfl
  have hL : HasCoordGradHistBound P g L := by
    refine (hasCoordGradHistBound_def P g L).mpr ⟨hL_nn, fun t ↦ (hg_m t).aestronglyMeasurable,
      fun i ↦ ?_⟩
    have hbd : ∀ ω : Ω, coordHistNorm (fun t ↦ g t ω) i ^ 2 ≤ (L i) ^ 2 := fun ω ↦
      pow_le_pow_left₀ (coordHistNorm_nonneg _ i)
        ((coordHistNorm_le_iff (hL_nn i)).2 fun t ↦ hgrad_bd _ i) 2
    have hmeas_sq : Measurable fun ω : Ω ↦ coordHistNorm (fun t ↦ g t ω) i ^ 2 := by
      have h1 : ∀ ω : Ω, coordHistNorm (fun t ↦ g t ω) i =
          ‖WithLp.toLp ⊤ (fun t : Fin T ↦ g t ω i)‖ := fun ω ↦ coordHistNorm_def _ i
      simp_rw [h1]
      exact (continuous_norm.measurable.comp ((WithLp.measurable_toLp ⊤ (Fin T → ℝ)).comp
        (measurable_pi_iff.mpr fun t ↦ (measurable_piLp_eval i).comp (hg_m t)))).pow_const 2
    have hint : Integrable (fun ω : Ω ↦ coordHistNorm (fun t ↦ g t ω) i ^ 2) P :=
      Integrable.of_bound hmeas_sq.aestronglyMeasurable ((L i) ^ 2) (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hbd ω)
    exact ⟨hint, (integral_mono hint (integrable_const _) hbd).trans_eq (by simp [P])⟩
  have hs_law : ∀ t, HasLaw (fun ω : Ω ↦ (ω t).1) νs P := fun t ↦
    (measurePreserving_fst.comp (measurePreserving_eval _ t)).hasLaw
  have hn_law : ∀ t, HasLaw (fun ω : Ω ↦ (ω t).2) νn P := fun t ↦
    (measurePreserving_snd.comp (measurePreserving_eval _ t)).hasLaw
  have hx_succ_adapt : ∀ t : Fin T, AEStronglyMeasurable[causalFiltr t]
      (fun ω ↦ (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) (t.1 + 1)).1) P := by
    intro t
    have heq : (fun ω : Ω ↦ (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) (t.1 + 1)).1) =
        fun ω ↦ nextX (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).1
          (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).2.1 (ω t).1 := by
      ext ω
      simp only [causalOracleState, causalOracleStep, padSeq_of_lt _ t.2]
    rw [heq]
    have hm : @Measurable Ω (RVec d) (causalFiltr t) inferInstance
        (fun ω ↦ nextX (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).1
          (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).2.1 (ω t).1) :=
      hnextX.comp (((measurable_fst.comp (hst_𝒢_m t)).prodMk
        (measurable_fst.comp (measurable_snd.comp (hst_𝒢_m t)))).prodMk
        (measurable_eval_fst_causalFiltr le_rfl))
    exact hm.stronglyMeasurable.aestronglyMeasurable
  have hs_indep : ∀ t : Fin T, IndepFun (fun ω : Ω ↦
      ((causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).1,
       (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).2.1))
      (fun ω : Ω ↦ (ω t).1) P := by
    intro t
    let φ : (Fin t.1 → ℝ × RVec d) → RVec d × RVec d := fun p ↦
      ((stOfPref t.1 p).1, (stOfPref t.1 p).2.1)
    have hφ_m : Measurable φ :=
      (measurable_fst.comp (hstOfPref_m t.1)).prodMk
        (measurable_fst.comp (measurable_snd.comp (hstOfPref_m t.1)))
    have hcomp : (fun ω : Ω ↦
        ((causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).1,
         (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).2.1)) =
        fun ω ↦ φ (fun u : Fin t.1 ↦ ω ⟨u.1, lt_trans u.2 t.2⟩) := by
      ext ω : 1
      exact congrArg (fun q ↦ (q.1, q.2.1)) (hstOfPref_eq t.1 t.2.le ω)
    rw [hcomp]
    exact indepFun_prefix_of_pi t hφ_m measurable_fst
  have hn_indep : ∀ t : Fin T, IndepFun (fun ω : Ω ↦ (g t ω,
      fun r : Fin t ↦ (g ⟨r.1, lt_trans r.2 t.2⟩ ω, (ω ⟨r.1, lt_trans r.2 t.2⟩).2)))
      (fun ω : Ω ↦ (ω t).2) P := by
    intro t
    let gFrom (r : Fin T) (hr : r ≤ t) (q : (Fin t.1 → ℝ × RVec d) × ℝ) : RVec d :=
      if hlt : r < t then
        let st := stOfPref r.1 (fun u : Fin r.1 ↦ q.1 ⟨u.1, lt_trans u.2 hlt⟩)
        gradient f (st.1 + (q.1 ⟨r.1, hlt⟩).1 • st.2.1)
      else
        let st := stOfPref t.1 q.1
        gradient f (st.1 + q.2 • st.2.1)
    have hgFrom_m (r : Fin T) (hr : r ≤ t) : Measurable (gFrom r hr) := by
      by_cases hlt : r < t
      · simp only [gFrom, dite_eq_left hlt]
        have hsub_m : Measurable fun q : (Fin t.1 → ℝ × RVec d) × ℝ ↦
            stOfPref r.1 (fun u : Fin r.1 ↦ q.1 ⟨u.1, lt_trans u.2 hlt⟩) :=
          (hstOfPref_m r.1).comp ((measurable_pi_iff.mpr fun u : Fin r.1 ↦
            measurable_pi_apply (⟨u.1, lt_trans u.2 hlt⟩ : Fin t.1)).comp measurable_fst)
        exact hgrad_m.comp ((measurable_fst.comp hsub_m).add
          ((measurable_fst.comp ((measurable_pi_apply (⟨r.1, hlt⟩ : Fin t.1)).comp
            measurable_fst)).smul (measurable_fst.comp (measurable_snd.comp hsub_m))))
      · simp only [gFrom, dite_eq_right hlt]
        have hsub_m : Measurable fun q : (Fin t.1 → ℝ × RVec d) × ℝ ↦ stOfPref t.1 q.1 :=
          (hstOfPref_m t.1).comp measurable_fst
        exact hgrad_m.comp ((measurable_fst.comp hsub_m).add
          (measurable_snd.smul (measurable_fst.comp (measurable_snd.comp hsub_m))))
    let φ : (Fin t.1 → ℝ × RVec d) × ℝ → RVec d × (Fin t.1 → RVec d × RVec d) := fun q ↦
      (gFrom t le_rfl q, fun r : Fin t.1 ↦
        (gFrom ⟨r.1, lt_trans r.2 t.2⟩ r.2.le q, (q.1 r).2))
    have hφ_m : Measurable φ := (hgFrom_m t le_rfl).prodMk (measurable_pi_iff.mpr fun r ↦
      (hgFrom_m ⟨r.1, lt_trans r.2 t.2⟩ r.2.le).prodMk
        (measurable_snd.comp ((measurable_pi_apply r).comp measurable_fst)))
    have hgFrom_eq (r : Fin T) (hr : r ≤ t) (ω : Ω) :
        g r ω = gFrom r hr (fun u : Fin t.1 ↦ ω ⟨u.1, lt_trans u.2 t.2⟩, (ω t).1) := by
      by_cases hlt : r < t
      · simp only [gFrom, dite_eq_left hlt, g, causalOracleGrad]
        rw [← hstOfPref_eq r.1 r.2.le ω]
      · have r_eq : r = t := le_antisymm hr (not_lt.mp hlt)
        subst r_eq
        simp only [gFrom, dite_eq_right hlt, g, causalOracleGrad]
        rw [← hstOfPref_eq r.1 r.2.le ω]
    have hcomp : (fun ω : Ω ↦ (g t ω,
        fun r : Fin t ↦ (g ⟨r.1, lt_trans r.2 t.2⟩ ω, (ω ⟨r.1, lt_trans r.2 t.2⟩).2))) =
        fun ω ↦ φ (fun u : Fin t.1 ↦ ω ⟨u.1, lt_trans u.2 t.2⟩, (ω t).1) := by
      ext ω : 1
      exact Prod.ext (hgFrom_eq t le_rfl ω)
        (funext fun r ↦ Prod.ext (hgFrom_eq ⟨r.1, lt_trans r.2 t.2⟩ r.2.le ω) rfl)
    rw [hcomp]
    exact indepFun_prefix_prod_fst_snd νs νn t hφ_m measurable_id
  have hg_cond : ∀ (t : Fin T) (i : Fin d), P[fun ω ↦ g t ω i | causalFiltr t] =ᵐ[P]
      fun ω ↦ g t ω i := fun t i ↦ by
    have hsm : StronglyMeasurable[causalFiltr t] (fun ω ↦ g t ω i) :=
      ((measurable_piLp_eval i).comp (hg_𝒢_m t)).stronglyMeasurable
    have hint : Integrable (fun ω ↦ g t ω i) P := (integrable_piLp_iff (q := 2)).1
      (hL.integrable t) i
    exact ae_of_all P (congrFun (condExp_of_stronglyMeasurable (causalFiltr_le t) hsm hint))
  exact ⟨hL, hs_law, hn_law, causalFiltr_le, causalFiltr_mono,
    fun u t hut ↦ ((hg_𝒢_m u).mono (causalFiltr_mono hut.le)
      le_rfl).stronglyMeasurable.aestronglyMeasurable,
    fun u t hut ↦ (measurable_eval_snd_causalFiltr hut).stronglyMeasurable.aestronglyMeasurable,
    fun t ↦ (measurable_eval_fst_causalFiltr le_rfl).stronglyMeasurable.aestronglyMeasurable,
    hx_succ_adapt,
    fun t ↦ (measurable_fst.comp (measurable_snd.comp
      (hst_𝒢_m t))).stronglyMeasurable.aestronglyMeasurable,
    hs_indep, hn_indep, hg_cond⟩

private lemma expOracle_state_eq_trajs {d T : ℕ} (DInf : ℝ) (N : ℕ) (x₀ Δ₀ : RVec d)
    (f : RVec d → ℝ) (sn : Fin T → ℝ × RVec d) (k : ℕ) (hk : k ≤ T) :
    let nextX : RVec d → RVec d → ℝ → RVec d := fun x δ s ↦ x + s • δ
    let g : Fin T → RVec d := fun t ↦ causalOracleGrad nextX (nonconvexEta N DInf) DInf x₀ Δ₀ f t sn
    let δ := fun r ↦
      (nonconvexDeltaTraj DInf N Δ₀ (padSeq g) (padSeq fun t ↦ (sn t).2) r).1
    (causalOracleState nextX (nonconvexEta N DInf) DInf x₀ Δ₀ f (padSeq sn) k).2 =
      nonconvexDeltaTraj DInf N Δ₀ (padSeq g) (padSeq fun t ↦ (sn t).2) k ∧
    (causalOracleState nextX (nonconvexEta N DInf) DInf x₀ Δ₀ f (padSeq sn) k).1 =
      nonconvexIterTraj x₀ δ (padSeq fun t ↦ (sn t).1) k := by
  intro nextX g δ
  induction k with
  | zero => simp [causalOracleState, δ]
  | succ m ih =>
      have hm : m < T := hk
      obtain ⟨ih_d, ih_x⟩ := ih hm.le
      simp only [causalOracleState, causalOracleStep]
      constructor
      · rw [nonconvexDeltaTraj_succ, ← ih_d]
        simp only [padSeq_of_lt _ hm, g, causalOracleGrad, nextX]
      · rw [nonconvexIterTraj_succ, ← ih_x]
        simp only [padSeq_of_lt _ hm, nextX, δ]
        rw [← ih_d]

private lemma unifOracle_state_eq_trajs {d T : ℕ} (DInf : ℝ) (N : ℕ) (x₀ Δ₀ : RVec d)
    (f : RVec d → ℝ) (sn : Fin T → ℝ × RVec d) (k : ℕ) (hk : k ≤ T) :
    let nextX : RVec d → RVec d → ℝ → RVec d := fun x δ _ ↦ x + δ
    let η : ℕ → ℝ := fun _ ↦ 2 * DInf / Real.sqrt N
    let g : Fin T → RVec d := fun t ↦ causalOracleGrad nextX η DInf x₀ Δ₀ f t sn
    let δ := fun r ↦
      (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq g) (padSeq fun t ↦ (sn t).2) r).1
    (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq sn) k).2 =
      nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq g) (padSeq fun t ↦ (sn t).2) k ∧
    (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq sn) k).1 =
      nonconvexUnifIterTraj x₀ δ k := by
  intro nextX η g δ
  induction k with
  | zero => simp [causalOracleState, δ]
  | succ m ih =>
      have hm : m < T := hk
      obtain ⟨ih_d, ih_x⟩ := ih hm.le
      simp only [causalOracleState, causalOracleStep]
      constructor
      · rw [nonconvexUnifDeltaTraj_succ, ← ih_d]
        simp only [padSeq_of_lt _ hm, g, causalOracleGrad, nextX, η]
      · rw [nonconvexUnifIterTraj_succ, ← ih_x]
        simp only [padSeq_of_lt _ hm, nextX, δ]
        rw [← ih_d]

/-- **Joint non-vacuity witness for `thm_nonconvex_bound`**:
on `d = 2` with the non-constant smooth bounded-below objective `f x = Real.exp (-‖x‖ ^ 2 / 100)`,
non-stationary initialization `x₀ = (1, 1)` (`gradient f x₀ ≠ 0`), `Δf = 1`, `L = fun _ ↦ 1`,
`δ_stat = 1`, `eps = 1`, product space `Ω = Fin (K * N) → ℝ × EuclideanSpace ℝ (Fin 2)` equipped
with `Measure.pi fun _ ↦ (expMeasure 1).prod (unifCubeMeasure 2)`, and causal filtration `𝒢 t`
generated by `(s_{≤ t}, n_{< t})`, every hypothesis of `thm_nonconvex_bound` holds simultaneously
with `1 ≤ K`, `1 ≤ N`, and `thm_nonconvex_bound` produces all stationarity and complexity
guarantees. -/
theorem nonconvex_exp_nonvacuity :
    let d : ℕ := 2
    let Δf : ℝ := 1
    let L : Fin d → ℝ := fun _ ↦ 1
    let δ_stat : ℝ := 1
    let eps : ℝ := 1
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2 / 100)
    let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1)
    let Δ₀ : EuclideanSpace ℝ (Fin d) := 0
    let K : ℕ :=
      Nat.ceil (7 * Real.sqrt 14 * Δf * δ_stat ^ (1 / 2 : ℝ) / (2 * eps ^ (3 / 2 : ℝ)))
    let N : ℕ := Nat.ceil (751 * (∑ i : Fin d, L i) ^ 2 / eps ^ 2)
    let DInf : ℝ := Real.sqrt eps / (Real.sqrt (14 * δ_stat) * (N : ℝ))
    let Ω := Fin (K * N) → ℝ × EuclideanSpace ℝ (Fin d)
    let P : Measure Ω := Measure.pi fun _ ↦ (expMeasure 1).prod (unifCubeMeasure d)
    let s : Fin (K * N) → Ω → ℝ := fun t ω ↦ (ω t).1
    let n : Fin (K * N) → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ (ω t).2
    let 𝒢 : Fin (K * N) → MeasurableSpace Ω := fun t ↦
      MeasurableSpace.comap
        (fun ω ↦ (fun u : Fin (t.1 + 1) ↦ (ω ⟨u.1, lt_of_lt_of_le u.2 t.2⟩).1,
          fun u : Fin t.1 ↦ (ω ⟨u.1, lt_trans u.2 t.2⟩).2)) inferInstance
    1 ≤ K ∧ 1 ≤ N ∧ (∃ x : EuclideanSpace ℝ (Fin d), f x ≠ f x₀) ∧ gradient f x₀ ≠ 0 ∧
      IsWellBehaved f ∧ BddBelow (Set.range f) ∧ f x₀ - sInf (Set.range f) ≤ Δf ∧
      Δ₀ ∈ boxBall DInf ∧
      ∃ g : Fin (K * N) → Ω → EuclideanSpace ℝ (Fin d),
        HasCoordGradHistBound P g L ∧ (∀ t, HasLaw (s t) (expMeasure 1) P) ∧
        (∀ t, IndepFun (fun ω ↦
          (nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
            (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1) (padSeq fun m ↦ s m ω) t.1,
           (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t.1).1))
          (s t) P) ∧
        (∀ t, 𝒢 t ≤ (inferInstance : MeasurableSpace Ω)) ∧ Monotone 𝒢 ∧
        (∀ u t : Fin (K * N), u < t → AEStronglyMeasurable[𝒢 t] (g u) P) ∧
        (∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (fun ω ↦
          nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
            (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1)
            (padSeq fun m ↦ s m ω) (t.1 + 1)) P) ∧
        (∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (fun ω ↦
          (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t.1).1) P) ∧
        (∀ (t : Fin (K * N)) (i : Fin d), P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦
          gradient f (nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
            (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1)
            (padSeq fun m ↦ s m ω) (t.1 + 1)) i) ∧
        (∀ t, HasLaw (n t) (unifCubeMeasure d) P) ∧
        (∀ t : Fin (K * N), IndepFun (fun ω ↦ (g t ω,
          fun r : Fin t ↦ (g ⟨r.1, lt_trans r.2 t.2⟩ ω, n ⟨r.1, lt_trans r.2 t.2⟩ ω)))
          (n t) P) ∧
        let δ := fun t ω ↦
          (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t).1
        let x := fun t ω ↦ nonconvexIterTraj x₀ (fun r ↦ δ r ω) (padSeq fun m ↦ s m ω) t
        let xbar := fun k ω ↦ nonconvexBlockAvg (fun r ↦ x r ω) N k.1
        (∃ (ω : Ω) (k : Fin K), IsLpStationaryPoint f 1 ⊤ δ_stat eps (xbar k ω)) ∧
        ((K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
          ∫⁻ ω, ENNReal.ofReal (lpStationarityMeasure f 1 ⊤ δ_stat (xbar k ω)) ∂P ≤
            ENNReal.ofReal eps) ∧
        ((K * N : ℝ) ≤ (7 * Real.sqrt 14 * Δf * δ_stat ^ (1 / 2 : ℝ) /
          (2 * eps ^ (3 / 2 : ℝ)) + 1) * (751 * (∑ i : Fin d, L i) ^ 2 / eps ^ 2 + 1)) := by
  intro d Δf L δ_stat eps f x₀ Δ₀ K N DInf Ω P s n 𝒢
  have hΔf : 0 < Δf := zero_lt_one
  have hL_pos : 0 < ∑ i : Fin d, L i := by simp [L, d]
  have hδ : 0 < δ_stat := zero_lt_one
  have heps : 0 < eps := zero_lt_one
  have hK : 1 ≤ K := Nat.one_le_ceil_iff.mpr (by positivity)
  have hN : 1 ≤ N := Nat.one_le_ceil_iff.mpr (by positivity)
  have hD : 0 ≤ DInf := by positivity
  have hΔ₀ : Δ₀ ∈ boxBall DInf := mem_boxBall_iff.2 fun _ ↦ by simpa [Δ₀] using hD
  have hf_eq : f = fun x : RVec d ↦ 1 * Real.exp (-‖x‖ ^ 2 / (10 : ℝ) ^ 2) := by
    ext x; norm_num [f]
  obtain ⟨hf_bdd, hf_wb, hf_gap0, hgrad_bd⟩ :=
    gaussianObj_props (d := d) (c := 1) (R := 10) zero_le_one (by norm_num) hf_eq
  have hx₀_sq : ‖x₀‖ ^ 2 = 2 := by rw [PiLp.norm_sq_eq_of_L2]; norm_num [x₀]
  have hfx₀_le : f x₀ ≤ f 0 := by
    simp only [f, hx₀_sq, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hf_gap : f x₀ - sInf (Set.range f) ≤ Δf := by linarith
  have hf_nonconst : ∃ x : RVec d, f x ≠ f x₀ := by
    refine ⟨EuclideanSpace.single 0 10, ?_⟩
    have hnorm : ‖(EuclideanSpace.single 0 (10 : ℝ) : RVec d)‖ ^ 2 = 100 := by simp; norm_num
    have hlt : f (EuclideanSpace.single 0 10) < f x₀ := by
      simp only [f, hnorm, hx₀_sq, Real.exp_lt_exp]
      norm_num
    exact hlt.ne
  have hgrad_x₀ : gradient f x₀ ≠ 0 := by
    have hg0 : gradient f x₀ =
        -(2 * 1 / (10 : ℝ) ^ 2 * Real.exp (-‖x₀‖ ^ 2 / (10 : ℝ) ^ 2)) • x₀ := by
      rw [hf_eq]
      exact (gaussianObj_hasGradientAt (d := d) 1 10 x₀).gradient
    intro hzero
    have h0 := congrArg (fun v : RVec d ↦ v 0) hzero
    rw [hg0, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0
    have hx₀0 : x₀ 0 = 1 := rfl
    have hexp_pos : 0 < 2 * 1 / (10 : ℝ) ^ 2 * Real.exp (-‖x₀‖ ^ 2 / (10 : ℝ) ^ 2) := by
      positivity
    rw [hx₀0, mul_one, neg_eq_zero] at h0
    linarith
  have hgrad_m : Measurable (gradient f) := TauCeti.measurable_gradient f
  have hprob_exp : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  let nextX : RVec d → RVec d → ℝ → RVec d := fun x δ r ↦ x + r • δ
  have hnextX : Measurable fun p : (RVec d × RVec d) × ℝ ↦ nextX p.1.1 p.1.2 p.2 :=
    measurable_fst.fst.add (measurable_snd.smul measurable_fst.snd)
  obtain ⟨hL, hs_law, hn_law, h𝒢_le, h𝒢_mono, hg_adapt, _, _, hx_succ_m, hδ_m,
    hs_indep_st, hn_indep, hg_cond_g⟩ :=
    causalOracle_props nextX hnextX (nonconvexEta N DInf) hD x₀ Δ₀ hgrad_m
      (fun _ ↦ zero_le_one) (fun x i ↦ (hgrad_bd x i).trans (by norm_num [L]))
      (expMeasure 1) (unifCubeMeasure d) 𝒢 rfl
  let g : Fin (K * N) → Ω → RVec d := causalOracleGrad nextX (nonconvexEta N DInf) DInf x₀ Δ₀ f
  have htraj_eq (t : Fin (K * N)) (ω : Ω) :
      (causalOracleState nextX (nonconvexEta N DInf) DInf x₀ Δ₀ f (padSeq ω) t.1).2 =
        nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t.1 ∧
      (causalOracleState nextX (nonconvexEta N DInf) DInf x₀ Δ₀ f (padSeq ω) t.1).1 =
        nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
          (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1)
          (padSeq fun m ↦ s m ω) t.1 :=
    expOracle_state_eq_trajs DInf N x₀ Δ₀ f ω t.1 t.2.le
  have htraj_succ_eq (t : Fin (K * N)) (ω : Ω) :
      (causalOracleState nextX (nonconvexEta N DInf) DInf x₀ Δ₀ f (padSeq ω) (t.1 + 1)).1 =
        nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
          (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1)
          (padSeq fun m ↦ s m ω) (t.1 + 1) :=
    (expOracle_state_eq_trajs DInf N x₀ Δ₀ f ω (t.1 + 1) t.2).2
  have hs_indep : ∀ t : Fin (K * N), IndepFun (fun ω ↦
      (nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
        (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1) (padSeq fun m ↦ s m ω) t.1,
       (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t.1).1))
      (s t) P := fun t ↦ by
    have heq : (fun ω ↦ (nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
          (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1) (padSeq fun m ↦ s m ω) t.1,
         (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω)
          (padSeq fun m ↦ n m ω) t.1).1)) =
        fun ω ↦ ((causalOracleState nextX (nonconvexEta N DInf) DInf x₀ Δ₀ f
          (padSeq ω) t.1).1,
         (causalOracleState nextX (nonconvexEta N DInf) DInf x₀ Δ₀ f (padSeq ω) t.1).2.1) :=
      funext fun ω ↦ Prod.ext (htraj_eq t ω).2.symm (congrArg Prod.fst (htraj_eq t ω).1).symm
    rw [heq]
    exact hs_indep_st t
  have hx_adapt : ∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (fun ω ↦
      nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
        (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1)
        (padSeq fun m ↦ s m ω) (t.1 + 1)) P := fun t ↦ by
    have heq : (fun ω ↦ nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
          (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1)
          (padSeq fun m ↦ s m ω) (t.1 + 1)) =
        fun ω ↦ (causalOracleState nextX (nonconvexEta N DInf) DInf x₀ Δ₀ f
          (padSeq ω) (t.1 + 1)).1 :=
      funext fun ω ↦ (htraj_succ_eq t ω).symm
    rw [heq]
    exact hx_succ_m t
  have hδ_adapt : ∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (fun ω ↦
      (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t.1).1) P :=
    fun t ↦ by
      have heq : (fun ω ↦ (nonconvexDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω)
            (padSeq fun m ↦ n m ω) t.1).1) =
          fun ω ↦ (causalOracleState nextX (nonconvexEta N DInf) DInf x₀ Δ₀ f
            (padSeq ω) t.1).2.1 :=
        funext fun ω ↦ (congrArg Prod.fst (htraj_eq t ω).1).symm
      rw [heq]
      exact hδ_m t
  have hg_cond : ∀ (t : Fin (K * N)) (i : Fin d), P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦
      gradient f (nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
        (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1)
        (padSeq fun m ↦ s m ω) (t.1 + 1)) i := fun t i ↦ by
    have heq : (fun ω ↦ g t ω i) = fun ω ↦
        gradient f (nonconvexIterTraj x₀ (fun r ↦ (nonconvexDeltaTraj DInf N Δ₀
          (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1)
          (padSeq fun m ↦ s m ω) (t.1 + 1)) i := by
      ext ω
      rw [← htraj_succ_eq t ω]
      dsimp only [g, causalOracleGrad]
      simp [causalOracleState, causalOracleStep, nextX]
    rw [← heq]
    exact hg_cond_g t i
  have hthm := thm_nonconvex_bound hf_wb hf_bdd hΔf hf_gap hL_pos hδ heps hΔ₀ hL hs_law
    hs_indep 𝒢 h𝒢_le h𝒢_mono hg_adapt hx_adapt hδ_adapt hg_cond hn_law hn_indep
  exact ⟨hK, hN, hf_nonconst, hgrad_x₀, hf_wb, hf_bdd, hf_gap, hΔ₀, g, hL, hs_law, hs_indep,
    h𝒢_le, h𝒢_mono, hg_adapt, hx_adapt, hδ_adapt, hg_cond, hn_law, hn_indep,
    hthm.2.2.2.2.1, hthm.2.2.2.1, hthm.2.2.2.2.2.2.1⟩

/-- **Joint non-vacuity witness for `thm_nonconvex_bound_unif`**:
on `d = 2` with the non-constant smooth bounded-below objective `f x = Real.exp (-‖x‖ ^ 2 / 100)`,
non-stationary initialization `x₀ = (1, 1)` (`gradient f x₀ ≠ 0`), `Δf = 1`, `L = fun _ ↦ 1`,
`δ_stat = 1`, `eps = 1`, product space `Ω = Fin (K * N) → ℝ × EuclideanSpace ℝ (Fin 2)` equipped
with `Measure.pi fun _ ↦ (uniformMeasure 0 1).prod (unifCubeMeasure 2)`, and causal filtration
`𝒢 t` generated by `(s_{≤ t}, n_{< t})`, every hypothesis of `thm_nonconvex_bound_unif` holds
simultaneously with `1 ≤ K`, `1 ≤ N`, and `thm_nonconvex_bound_unif` produces all stationarity
and complexity guarantees. -/
theorem nonconvex_unif_nonvacuity :
    let d : ℕ := 2
    let Δf : ℝ := 1
    let L : Fin d → ℝ := fun _ ↦ 1
    let δ_stat : ℝ := 1
    let eps : ℝ := 1
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2 / 100)
    let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1)
    let Δ₀ : EuclideanSpace ℝ (Fin d) := 0
    let K : ℕ := Nat.ceil (3 * Δf / (eps * δ_stat))
    let N : ℕ := Nat.ceil (441 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2))
    let DInf : ℝ := δ_stat / N
    let Ω := Fin (K * N) → ℝ × EuclideanSpace ℝ (Fin d)
    let P : Measure Ω := Measure.pi fun _ ↦ (uniformMeasure 0 1).prod (unifCubeMeasure d)
    let s : Fin (K * N) → Ω → ℝ := fun t ω ↦ (ω t).1
    let n : Fin (K * N) → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ (ω t).2
    let 𝒢 : Fin (K * N) → MeasurableSpace Ω := fun t ↦
      MeasurableSpace.comap
        (fun ω ↦ (fun u : Fin (t.1 + 1) ↦ (ω ⟨u.1, lt_of_lt_of_le u.2 t.2⟩).1,
          fun u : Fin t.1 ↦ (ω ⟨u.1, lt_trans u.2 t.2⟩).2)) inferInstance
    1 ≤ K ∧ 1 ≤ N ∧ (∃ x : EuclideanSpace ℝ (Fin d), f x ≠ f x₀) ∧ gradient f x₀ ≠ 0 ∧
      IsWellBehaved f ∧ BddBelow (Set.range f) ∧ f x₀ - sInf (Set.range f) ≤ Δf ∧
      Δ₀ ∈ boxBall DInf ∧
      ∃ g : Fin (K * N) → Ω → EuclideanSpace ℝ (Fin d),
        HasCoordGradHistBound P g L ∧ (∀ t, HasLaw (s t) (uniformMeasure 0 1) P) ∧
        (∀ t, HasLaw (n t) (unifCubeMeasure d) P) ∧
        (∀ t, 𝒢 t ≤ (inferInstance : MeasurableSpace Ω)) ∧ Monotone 𝒢 ∧
        (∀ u t : Fin (K * N), u < t → AEStronglyMeasurable[𝒢 t] (g u) P) ∧
        (∀ u t : Fin (K * N), u < t → AEStronglyMeasurable[𝒢 t] (n u) P) ∧
        (∀ t : Fin (K * N), AEStronglyMeasurable[𝒢 t] (s t) P) ∧
        (∀ t : Fin (K * N), IndepFun (fun ω ↦ (g t ω, fun u : Fin t ↦
          (g ⟨u.1, lt_trans u.2 t.2⟩ ω, n ⟨u.1, lt_trans u.2 t.2⟩ ω))) (n t) P) ∧
        (∀ t : Fin (K * N), IndepFun (fun ω ↦
          (nonconvexUnifIterTraj x₀ (fun m ↦ (nonconvexUnifDeltaTraj DInf N Δ₀
            (padSeq fun r ↦ g r ω) (padSeq fun r ↦ n r ω) m).1) t.1,
           (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) t.1).1)) (s t) P) ∧
        (∀ (t : Fin (K * N)) (i : Fin d), P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦
          gradient f (nonconvexUnifEvalPoint
            (nonconvexUnifIterTraj x₀ (fun m ↦
              (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
                (padSeq fun r ↦ n r ω) m).1))
            (fun m ↦ (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
              (padSeq fun r ↦ n r ω) m.1).1)
            (fun m ↦ s m ω) t) i) ∧
        let δ := fun m ω ↦ (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
          (padSeq fun r ↦ n r ω) m).1
        let x := fun m ω ↦ nonconvexUnifIterTraj x₀ (fun r ↦ δ r ω) m
        let w := fun t ω ↦
          nonconvexUnifEvalPoint (fun m ↦ x m ω) (fun m ↦ δ m.1 ω) (fun m ↦ s m ω) t
        let wbar := fun k ω ↦ nonconvexUnifBlockAvg K N (fun t ↦ w t ω) k
        (∃ (ω : Ω) (k : Fin K), IsGoldsteinStationaryPoint f 1 ⊤ δ_stat eps (wbar k ω)) ∧
        ((K : ℝ≥0∞)⁻¹ * ∑ k : Fin K,
          ∫⁻ ω, ENNReal.ofReal (goldsteinMeasure f 1 ⊤ δ_stat (wbar k ω)) ∂P ≤
            ENNReal.ofReal eps) ∧
        ((K * N : ℝ) ≤ (3 * Δf / (eps * δ_stat) + 1) *
          (441 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2) + 1)) := by
  intro d Δf L δ_stat eps f x₀ Δ₀ K N DInf Ω P s n 𝒢
  have hΔf_pos : 0 < Δf := zero_lt_one
  have hL_pos : 0 < ∑ i : Fin d, L i := by simp [L, d]
  have hδ : 0 < δ_stat := zero_lt_one
  have heps : 0 < eps := zero_lt_one
  have hK : 1 ≤ K := Nat.one_le_ceil_iff.mpr (by positivity)
  have hN : 1 ≤ N := Nat.one_le_ceil_iff.mpr (by positivity)
  have hD : 0 ≤ DInf := by positivity
  have hΔ₀ : Δ₀ ∈ boxBall DInf := mem_boxBall_iff.2 fun _ ↦ by simpa [Δ₀] using hD
  have hf_eq : f = fun x : RVec d ↦ 1 * Real.exp (-‖x‖ ^ 2 / (10 : ℝ) ^ 2) := by
    ext x; norm_num [f]
  obtain ⟨hf_bdd, hf_wb, hf_gap0, hgrad_bd⟩ :=
    gaussianObj_props (d := d) (c := 1) (R := 10) zero_le_one (by norm_num) hf_eq
  have hx₀_sq : ‖x₀‖ ^ 2 = 2 := by rw [PiLp.norm_sq_eq_of_L2]; norm_num [x₀]
  have hfx₀_le : f x₀ ≤ f 0 := by
    simp only [f, hx₀_sq, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hf_gap : f x₀ - sInf (Set.range f) ≤ Δf := by linarith
  have hf_nonconst : ∃ x : RVec d, f x ≠ f x₀ := by
    refine ⟨EuclideanSpace.single 0 10, ?_⟩
    have hnorm : ‖(EuclideanSpace.single 0 (10 : ℝ) : RVec d)‖ ^ 2 = 100 := by simp; norm_num
    have hlt : f (EuclideanSpace.single 0 10) < f x₀ := by
      simp only [f, hnorm, hx₀_sq, Real.exp_lt_exp]
      norm_num
    exact hlt.ne
  have hgrad_x₀ : gradient f x₀ ≠ 0 := by
    have hg0 : gradient f x₀ =
        -(2 * 1 / (10 : ℝ) ^ 2 * Real.exp (-‖x₀‖ ^ 2 / (10 : ℝ) ^ 2)) • x₀ := by
      rw [hf_eq]
      exact (gaussianObj_hasGradientAt (d := d) 1 10 x₀).gradient
    intro hzero
    have h0 := congrArg (fun v : RVec d ↦ v 0) hzero
    rw [hg0, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0
    have hx₀0 : x₀ 0 = 1 := rfl
    have hexp_pos : 0 < 2 * 1 / (10 : ℝ) ^ 2 * Real.exp (-‖x₀‖ ^ 2 / (10 : ℝ) ^ 2) := by
      positivity
    rw [hx₀0, mul_one, neg_eq_zero] at h0
    linarith
  have hgrad_m : Measurable (gradient f) := TauCeti.measurable_gradient f
  have hprob_unif : IsProbabilityMeasure (uniformMeasure (0 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  let nextX : RVec d → RVec d → ℝ → RVec d := fun x δ _ ↦ x + δ
  have hnextX : Measurable fun p : (RVec d × RVec d) × ℝ ↦ nextX p.1.1 p.1.2 p.2 :=
    measurable_fst.fst.add measurable_fst.snd
  let η : ℕ → ℝ := fun _ ↦ 2 * DInf / Real.sqrt N
  obtain ⟨hL, hs_law, hn_law, h𝒢_le, h𝒢_mono, hg_adapt, hn_adapt, hs_adapt, _, _,
    hs_indep_st, hn_indep, hg_cond_g⟩ :=
    causalOracle_props nextX hnextX η hD x₀ Δ₀ hgrad_m
      (fun _ ↦ zero_le_one) (fun x i ↦ (hgrad_bd x i).trans (by norm_num [L]))
      (uniformMeasure 0 1) (unifCubeMeasure d) 𝒢 rfl
  let g : Fin (K * N) → Ω → RVec d := causalOracleGrad nextX η DInf x₀ Δ₀ f
  have htraj_eq (t : Fin (K * N)) (ω : Ω) :
      (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).2 =
        nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) t.1 ∧
      (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).1 =
        nonconvexUnifIterTraj x₀ (fun r ↦ (nonconvexUnifDeltaTraj DInf N Δ₀
          (padSeq fun m ↦ g m ω) (padSeq fun m ↦ n m ω) r).1) t.1 :=
    unifOracle_state_eq_trajs DInf N x₀ Δ₀ f ω t.1 t.2.le
  have hs_indep : ∀ t : Fin (K * N), IndepFun (fun ω ↦
      (nonconvexUnifIterTraj x₀ (fun m ↦
        (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
          (padSeq fun r ↦ n r ω) m).1) t.1,
       (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
          (padSeq fun r ↦ n r ω) t.1).1)) (s t) P := fun t ↦ by
    have heq : (fun ω ↦ (nonconvexUnifIterTraj x₀ (fun m ↦
          (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) m).1) t.1,
         (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) t.1).1)) =
        fun ω ↦ ((causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).1,
         (causalOracleState nextX η DInf x₀ Δ₀ f (padSeq ω) t.1).2.1) :=
      funext fun ω ↦ Prod.ext (htraj_eq t ω).2.symm (congrArg Prod.fst (htraj_eq t ω).1).symm
    rw [heq]
    exact hs_indep_st t
  have hg_cond : ∀ (t : Fin (K * N)) (i : Fin d), P[fun ω ↦ g t ω i | 𝒢 t] =ᵐ[P] fun ω ↦
      gradient f (nonconvexUnifEvalPoint
        (nonconvexUnifIterTraj x₀ (fun m ↦
          (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) m).1))
        (fun m ↦ (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
          (padSeq fun r ↦ n r ω) m.1).1)
        (fun m ↦ s m ω) t) i := fun t i ↦ by
    have heq : (fun ω ↦ g t ω i) = fun ω ↦ gradient f (nonconvexUnifEvalPoint
        (nonconvexUnifIterTraj x₀ (fun m ↦
          (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
            (padSeq fun r ↦ n r ω) m).1))
        (fun m ↦ (nonconvexUnifDeltaTraj DInf N Δ₀ (padSeq fun r ↦ g r ω)
          (padSeq fun r ↦ n r ω) m.1).1)
        (fun m ↦ s m ω) t) i := by
      ext ω
      rw [nonconvexUnifEvalPoint_def, ← (htraj_eq t ω).2, ← congrArg Prod.fst (htraj_eq t ω).1]
      rfl
    rw [← heq]
    exact hg_cond_g t i
  have hthm := thm_nonconvex_bound_unif hf_wb hf_bdd hδ hΔf_pos heps hf_gap hL_pos K N rfl rfl
    hΔ₀ hL 𝒢 h𝒢_le h𝒢_mono hg_adapt hn_adapt hs_adapt hn_law hn_indep hs_law hs_indep hg_cond
  exact ⟨hK, hN, hf_nonconst, hgrad_x₀, hf_wb, hf_bdd, hf_gap, hΔ₀, g, hL, hs_law, hn_law,
    h𝒢_le, h𝒢_mono, hg_adapt, hn_adapt, hs_adapt, hn_indep, hs_indep, hg_cond,
    hthm.2.2.1, hthm.2.1, hthm.2.2.2.2.1⟩

end NonconvexNonvacuity

/-! ### Genuine-carrier disproofs (`standard Lean axioms` only) -/

section ErrataCounterexamples

/-- **Disproof of literal `thm:oco-lower-bound` (`arxiv.tex:1366-1371`)**:
with `d = 1`, `T = 1`, `DInf = 1`, `L = fun _ ↦ 1`, and `X = {(0 : EuclideanSpace ℝ (Fin 1))}`,
`X` satisfies `IsConvexDomain X 1` and `X ⊆ boxAround 0 (1 / 2)` (contained inside a hypercube of
side length `DInf = 1`), and deterministic play `play _ _ := 0` always lies in `X`, yet no
bounded subgradient sequence `g` and comparator `xStar ∈ X` can attain regret
`≥ DInf * (∑ i, L i) * √(2 * T) / 4 = √2 / 4 > 0`. -/
theorem erratum_thm_oco_lower_bound_singleton :
    let d : ℕ := 1
    let T : ℕ := 1
    let DInf : ℝ := 1
    let L : Fin d → ℝ := fun _ ↦ 1
    let X : Set (EuclideanSpace ℝ (Fin d)) := {0}
    let play : (t : Fin T) → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun _ _ ↦ 0
    IsConvexDomain X DInf ∧
      X ⊆ boxAround 0 (1 / 2) ∧
      (∀ t hist, play t hist ∈ X) ∧
      ¬ ∃ (g : Fin T → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)),
        (∀ t i, |g t i| ≤ L i) ∧ xStar ∈ X ∧
          DInf * (∑ i : Fin d, L i) * Real.sqrt (2 * (T : ℝ)) / 4 ≤
            ∑ t : Fin T, ⟪g t, play t (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩) - xStar⟫_ℝ := by
  intro d T DInf L X play
  refine ⟨?_, ?_, fun _ _ ↦ Set.mem_singleton 0, ?_⟩
  · rw [isConvexDomain_iff]
    refine ⟨⟨0, Set.mem_singleton 0⟩, isClosed_singleton, convex_singleton 0, zero_le_one, ?_⟩
    rintro x rfl x' rfl
    simp [DInf]
  · rintro x rfl
    rw [mem_boxAround_iff]
    intro i
    simp
  · rintro ⟨g, xStar, _, hxStar, hreg⟩
    rw [Set.mem_singleton_iff] at hxStar
    subst hxStar
    have hzero : (∑ t : Fin T,
        ⟪g t, play t (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩) - 0⟫_ℝ) = 0 := by
      simp [play]
    rw [hzero] at hreg
    have hpos : 0 < DInf * (∑ i : Fin d, L i) * Real.sqrt (2 * (T : ℝ)) / 4 := by
      dsimp only [DInf, L, d, T]
      positivity
    linarith

/-- **Disproof of literal complexity constant `39326` in `thm:nonconvex-bound`
(`arxiv.tex:216-226`)**:
with `d = 1`, `Δf = 76361 / 1000000`, `L = fun _ ↦ 1000 / 27404`, `δ_stat = 1`, `eps = 1`, and
`f x = Δf * Real.exp (-((x 0) / 100) ^ 2)`, all problem-assumption hypotheses of
`thm:nonconvex-bound` hold, BOTH ceiling arguments satisfy `1 < aK` and `1 < aN`, and yet
`K = 2`, `N = 2`, and `39326 * Δf * (∑ i, L i) ^ 2 * δ_stat ^ (1 / 2) * eps ^ (-7 / 2) < K * N`.
-/
theorem erratum_thm_nonconvex_bound_ceiling :
    let d : ℕ := 1
    let Δf : ℝ := 76361 / 1000000
    let L : Fin d → ℝ := fun _ ↦ (1000 / 27404 : ℝ)
    let δ_stat : ℝ := 1
    let eps : ℝ := 1
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Δf * Real.exp (-((x 0) / 100) ^ 2)
    let aK : ℝ := 7 * Real.sqrt 14 * Δf * δ_stat ^ (1 / 2 : ℝ) / (2 * eps ^ (3 / 2 : ℝ))
    let aN : ℝ := 751 * (∑ i : Fin d, L i) ^ 2 / eps ^ 2
    let K : ℕ := Nat.ceil aK
    let N : ℕ := Nat.ceil aN
    0 < Δf ∧ 0 < ∑ i : Fin d, L i ∧ 0 < δ_stat ∧ 0 < eps ∧
      BddBelow (Set.range f) ∧ IsWellBehaved f ∧ f 0 - sInf (Set.range f) ≤ Δf ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), |gradient f x i| ≤ L i) ∧
      1 < aK ∧ 1 < aN ∧ K = 2 ∧ N = 2 ∧
      39326 * Δf * (∑ i : Fin d, L i) ^ 2 * δ_stat ^ (1 / 2 : ℝ) * eps ^ (-7 / 2 : ℝ) <
        (K * N : ℝ) := by
  intro d Δf L δ_stat eps f aK aN K N
  have hf_eq : f = fun x : RVec d ↦ Δf * Real.exp (-‖x‖ ^ 2 / (100 : ℝ) ^ 2) := by
    ext x
    dsimp only [f]
    rw [norm_sq_fin_one x]
    congr 2
    ring
  obtain ⟨hbdd, hwb, hgap, hbd⟩ :=
    gaussianObj_props (d := d) (c := Δf) (R := 100) (by norm_num [Δf]) (by norm_num) hf_eq
  have hgrad_le : ∀ (x : RVec d) (i : Fin d), |gradient f x i| ≤ L i := fun x i ↦
    (hbd x i).trans (by norm_num [Δf, L])
  have haK_eq : aK = (534527 : ℝ) / 2000000 * Real.sqrt 14 := by
    dsimp only [aK, Δf, δ_stat, eps]
    norm_num
    ring
  have hsqrt_gt : (2000000 : ℝ) < 534527 * Real.sqrt 14 := by
    have hsq : (2000000 : ℝ) ^ 2 < (534527 * Real.sqrt 14) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 14]
  have hsqrt_le : 534527 * Real.sqrt 14 ≤ (4000000 : ℝ) := by
    have hsq : (534527 * Real.sqrt 14) ^ 2 ≤ (4000000 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 14]
  have haK_gt : 1 < aK := by rw [haK_eq]; linarith
  have haK_le : aK ≤ 2 := by rw [haK_eq]; linarith
  have haN_gt : 1 < aN := by dsimp only [aN, L, eps]; norm_num
  have haN_le : aN ≤ 2 := by dsimp only [aN, L, eps]; norm_num
  have hK_eq : K = 2 := by
    rw [show K = Nat.ceil aK from rfl, Nat.ceil_eq_iff (by norm_num)]
    refine ⟨?_, haK_le⟩
    rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num]
    exact haK_gt
  have hN_eq : N = 2 := by
    rw [show N = Nat.ceil aN from rfl, Nat.ceil_eq_iff (by norm_num)]
    refine ⟨?_, haN_le⟩
    rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num]
    exact haN_gt
  refine ⟨by norm_num [Δf], by norm_num [L], by norm_num [δ_stat], by norm_num [eps],
    hbdd, hwb, hgap, hgrad_le, haK_gt, haN_gt, hK_eq, hN_eq, ?_⟩
  rw [hK_eq, hN_eq]
  dsimp only [Δf, L, δ_stat, eps]
  norm_num

/-- **Disproof of unconditioned `1323` complexity bound in `thm:nonconvex-bound-unif`
(`arxiv.tex:1507-1517`)**:
with `d = 1`, `Δf = 1`, `L = fun _ ↦ 1`, `δ_stat = 1`, `eps = 20`, and
`f x = Real.exp (-((x 0) / 10) ^ 2)`, all problem-assumption hypotheses of
`thm:nonconvex-bound-unif` hold, yet `K = 1`, `N_lit = 1`, `N_rep = 1`, and
`1323 * Δf * (∑ i, L i) ^ 2 * δ_stat⁻¹ * eps ^ (-3) < K * N` for both `N = N_lit` (`81 / 4`) and
`N = N_rep` (`441 / 4`) — no `1 ≤ aK` / `1 ≤ aN` regime hypothesis was stated in the preprint. -/
theorem erratum_thm_nonconvex_bound_unif_ceiling :
    let d : ℕ := 1
    let Δf : ℝ := 1
    let L : Fin d → ℝ := fun _ ↦ 1
    let δ_stat : ℝ := 1
    let eps : ℝ := 20
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-((x 0) / 10) ^ 2)
    let K : ℕ := Nat.ceil (3 * Δf / (eps * δ_stat))
    let N_lit : ℕ := Nat.ceil (81 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2))
    let N_rep : ℕ := Nat.ceil (441 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2))
    0 < Δf ∧ 0 < ∑ i : Fin d, L i ∧ 0 < δ_stat ∧ 0 < eps ∧
      BddBelow (Set.range f) ∧ IsWellBehaved f ∧ f 0 - sInf (Set.range f) ≤ Δf ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), |gradient f x i| ≤ L i) ∧
      K = 1 ∧ N_lit = 1 ∧ N_rep = 1 ∧
      1323 * Δf * (∑ i : Fin d, L i) ^ 2 * δ_stat⁻¹ * eps ^ (-3 : ℝ) < (K * N_lit : ℝ) ∧
      1323 * Δf * (∑ i : Fin d, L i) ^ 2 * δ_stat⁻¹ * eps ^ (-3 : ℝ) < (K * N_rep : ℝ) := by
  intro d Δf L δ_stat eps f K N_lit N_rep
  have hf_eq : f = fun x : RVec d ↦ 1 * Real.exp (-‖x‖ ^ 2 / (10 : ℝ) ^ 2) := by
    ext x
    dsimp only [f]
    rw [norm_sq_fin_one x, one_mul]
    congr 2
    ring
  obtain ⟨hbdd, hwb, hgap, hbd⟩ :=
    gaussianObj_props (d := d) (c := 1) (R := 10) zero_le_one (by norm_num) hf_eq
  have hgrad_le : ∀ (x : RVec d) (i : Fin d), |gradient f x i| ≤ L i := fun x i ↦
    (hbd x i).trans (by norm_num [L])
  have hK_eq : K = 1 := by
    rw [show K = Nat.ceil (3 * Δf / (eps * δ_stat)) from rfl, Nat.ceil_eq_iff (by norm_num)]
    dsimp only [Δf, eps, δ_stat]; norm_num
  have hN_lit_eq : N_lit = 1 := by
    rw [show N_lit = Nat.ceil (81 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2)) from rfl,
      Nat.ceil_eq_iff (by norm_num)]
    dsimp only [L, eps]; norm_num
  have hN_rep_eq : N_rep = 1 := by
    rw [show N_rep = Nat.ceil (441 * (∑ i : Fin d, L i) ^ 2 / (4 * eps ^ 2)) from rfl,
      Nat.ceil_eq_iff (by norm_num)]
    dsimp only [L, eps]; norm_num
  have heps_pow : eps ^ (-3 : ℝ) = (1 / 8000 : ℝ) := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num [eps]),
      Real.rpow_natCast]
    dsimp only [eps]
    norm_num
  refine ⟨zero_lt_one, by norm_num [L], zero_lt_one, by norm_num [eps],
    hbdd, hwb, hgap, hgrad_le, hK_eq, hN_lit_eq, hN_rep_eq, ?_, ?_⟩
  · rw [hK_eq, hN_lit_eq, heps_pow]
    dsimp only [Δf, L, δ_stat]
    norm_num
  · rw [hK_eq, hN_rep_eq, heps_pow]
    dsimp only [Δf, L, δ_stat]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2604_15416

end
