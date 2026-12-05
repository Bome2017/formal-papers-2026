module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2604_00714.BoundedDomainCore
public import Papers.arxiv_2604_00714.MultidimBoxKernel
public import Papers.arxiv_2604_00714.MultidimRLCont
public import Papers.arxiv_2604_00714.MultidimRLLp
public import Papers.arxiv_2604_00714.RiemannLiouville1D

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2604_00714.BoxConvPowerRoot

/-!
# Bounded-Domain Cartwright–McMullen Characterizations in One and Several Variables

Formalization of Theorem 2.1, Theorem 2.2 (`\label{t2}` with conditions `1'–4'` and
`4''`), Remark 3.2 (arbitrary compact boxes), Corollary 4.7, Remark 4.9
(rational orders without continuity), Corollary 4.10, Corollary 5.5, Corollary 5.6, and the
general-box single-point
continuity characterizations `boundedBox_singlePointCont_Lp` and `boundedBox_singlePointCont_cont`
of *Characterizations of fractional operators via integral transforms* (`arXiv:2604.00714v2`) by
Daniel Cao Labora and Marc Jornet, proved under standard Lean axioms.

We deduce all bounded-domain characterizations intrinsically from the zero-box uniqueness engine in
`BoundedDomainCore` via isometric shift conjugation, 1D-to-box identification, and real-part
restriction (avoiding piecewise gluing of $J^\alpha$ on $(0, T)$ with $I^\alpha$ on $(T, \infty)$,
which fails the index law for $t > T$, and complementing `v2`'s scalar-factor extension
$G^\alpha f = c_\alpha I^\alpha f$ via Lemma 4.6 `\label{auxiliar}`).

## Source correspondence

* Section 2, Theorem 2.1 & Theorem 2.2 (`\label{t2}`, conditions `1'–4'` and `4''`)
  (`formato_plano_sin_color.tex` lines 168–190): `theorem_2_1_cartwrightMcMullen_real`,
  `theorem_2_2_cartwrightMcMullen_complex_realPreserving`,
  `theorem_2_2_cartwrightMcMullen_complex`.
* Section 3, Remark 3.2 (`formato_plano_sin_color.tex` lines 278–280):
  `remark_3_2_cartwrightMcMullen_several_Lp_box`,
  `remark_3_2_cartwrightMcMullen_several_cont_box`.
* Section 4.2, Corollary 4.7, Remark 4.9, & Corollary 4.10
  (`formato_plano_sin_color.tex` lines 382–430): `corollary_4_7_L1_zero_Ioo`,
  `remark_4_9_L1_zero_Ioo_rat`, `corollary_4_10_L1_Ioo`.
* Section 5.2, Corollary 5.5 & Corollary 5.6
  (`formato_plano_sin_color.tex` lines 496–522): `corollary_5_5_L1_zero_box`,
  `corollary_5_6_L1_box`; general-box single-point continuity strengthenings of Remark 3.2
  (appeared as Remark 5.6 in `v1`, omitted in `v2`): `boundedBox_singlePointCont_Lp`,
  `boundedBox_singlePointCont_cont`.
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2604_00714

/-! ### 1. Shift Equivalences and Conjugation Engines -/

private lemma clampToClosedBox_eq_mk_box {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ j, a j < T j) {x : Fin n → ℝ} (hx : x ∈ closedBox a T) :
    clampToClosedBox (fun j ↦ (haT j).le) x = ⟨x, hx⟩ :=
  Subtype.ext (clampToClosedBox_eq_self (fun j ↦ (haT j).le) hx)

private lemma sub_mem_closedBox_zero {n : ℕ} {a T : Fin n → ℝ} (x : closedBox a T) :
    x.1 - a ∈ closedBox 0 (T - a) := mem_closedBox_iff.mpr fun j ↦ by
  have hx := mem_closedBox_iff.mp x.2 j
  simp only [Pi.zero_apply, Pi.sub_apply] at hx ⊢; exact ⟨by linarith, by linarith⟩

private lemma add_mem_closedBox {n : ℕ} {a T : Fin n → ℝ} (y : closedBox 0 (T - a)) :
    y.1 + a ∈ closedBox a T := mem_closedBox_iff.mpr fun j ↦ by
  have hy := mem_closedBox_iff.mp y.2 j
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply] at hy ⊢; exact ⟨by linarith, by linarith⟩

/-- Isometric linear equivalence $C([0, T - a], \mathbb{R}) \simeq_{\mathrm{li}}
C([a, T], \mathbb{R})$ induced by translation $(\mathcal{S} g)(x) = g(x - a)$. -/
noncomputable def shiftBoxContEquiv {n : ℕ} (a T : Fin n → ℝ) (_haT : ∀ j, a j < T j) :
    C(closedBox 0 (T - a), ℝ) ≃ₗᵢ[ℝ] C(closedBox a T, ℝ) where
  toFun g :=
    { toFun := fun x ↦ g ⟨x.1 - a, sub_mem_closedBox_zero x⟩
      continuous_toFun := g.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    { toFun := fun y ↦ f ⟨y.1 + a, add_mem_closedBox y⟩
      continuous_toFun := f.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _) }
  left_inv g := by ext y; congr 1; ext j; simp
  right_inv f := by ext x; congr 1; ext j; simp
  norm_map' g := le_antisymm
    (ContinuousMap.norm_le _ (norm_nonneg g) |>.mpr fun _ ↦ g.norm_coe_le_norm _)
    (ContinuousMap.norm_le g (norm_nonneg _) |>.mpr fun y ↦ by
      have h := ContinuousMap.norm_coe_le_norm
        ({ toFun := fun x : closedBox a T ↦ g ⟨x.1 - a, sub_mem_closedBox_zero x⟩
           continuous_toFun := g.continuous.comp
             (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _) } :
          C(closedBox a T, ℝ)) ⟨y.1 + a, add_mem_closedBox y⟩
      simpa [add_sub_cancel_right] using h)

@[simp] theorem shiftBoxContEquiv_one {n : ℕ} (a T : Fin n → ℝ) (haT : ∀ j, a j < T j) :
    shiftBoxContEquiv a T haT 1 = 1 := by ext _; rfl

@[simp] theorem shiftBoxContEquiv_symm_one {n : ℕ} (a T : Fin n → ℝ) (haT : ∀ j, a j < T j) :
    (shiftBoxContEquiv a T haT).symm 1 = 1 := by ext _; rfl

/-- Translation intertwining for `multidimRLCont` on boxes:
$\mathcal{S} (I_0^\alpha g) = I_a^\alpha (\mathcal{S} g)$. -/
theorem shiftBoxContEquiv_multidimRLCont {n : ℕ} (a T : Fin n → ℝ) (haT : ∀ j, a j < T j)
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (g : C(closedBox 0 (T - a), ℝ)) :
    shiftBoxContEquiv a T haT (multidimRLCont (fun j ↦ sub_pos.mpr (haT j)) α hα g) =
      multidimRLCont haT α hα (shiftBoxContEquiv a T haT g) := by
  have haT0 : ∀ j, (0 : Fin n → ℝ) j < (T - a) j := fun j ↦ sub_pos.mpr (haT j)
  have hcoord : ∀ (i : Fin n) (f : C(closedBox 0 (T - a), ℝ)),
      shiftBoxContEquiv a T haT (coordRLCont haT0 i (α i) (hα i) f) =
        coordRLCont haT i (α i) (hα i) (shiftBoxContEquiv a T haT f) := by
    intro i f
    rcases eq_or_lt_of_le (hα i) with h0 | hpos
    · have h0' : α i = 0 := h0.symm; ext x
      simp only [coordRLCont_zero, h0', ContinuousLinearMap.id_apply]
    · ext x
      change coordRLCont haT0 i (α i) (hα i) f ⟨x.1 - a, sub_mem_closedBox_zero x⟩ = _
      rw [coordRLCont_apply_of_pos haT0 i hpos, coordRLCont_apply_of_pos haT i hpos]
      simp only [Pi.zero_apply, Pi.sub_apply]
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [(mem_closedBox_iff.mp x.2 i).1]),
        ← intervalIntegral.integral_of_le (mem_closedBox_iff.mp x.2 i).1]
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun w ↦ ((x.1 i - a i - w) ^ (α i - 1) / Real.Gamma (α i)) *
          f ⟨Function.update (x.1 - a) i (clampCoord (a := 0) (b := T i - a i) w),
            clampBox_mem_closedBox (fun j ↦ (haT0 j).le) ⟨x.1 - a, sub_mem_closedBox_zero x⟩ i w⟩)
        (a i) (a := a i) (b := x.1 i)
      rw [sub_self] at hsub; rw [← hsub]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show x.1 i - a i - (u - a i) = x.1 i - u by ring]
      congr 1
      change f _ = f _
      congr 1; ext j
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, Pi.sub_apply]
        change max (0 : ℝ) (min (T j - a j) (u - a j)) = max (a j) (min (T j) u) - a j
        rcases le_total (T j) u with h1 | h1 <;> rcases le_total (a j) u with h2 | h2
        · rw [min_eq_left (by linarith), min_eq_left h1, max_eq_right (by linarith [(haT j).le]),
            max_eq_right (haT j).le]
        · have : u < T j := lt_of_le_of_lt h2 (haT j)
          rw [min_eq_right (by linarith), min_eq_right this.le, max_eq_left (by linarith),
            max_eq_left h2, sub_self]
        · rw [min_eq_right (by linarith), min_eq_right h1, max_eq_right (by linarith),
            max_eq_right h2]
        · rw [min_eq_right (by linarith), min_eq_right h1, max_eq_left (by linarith),
            max_eq_left h2, sub_self]
      · simp [hji]
  have hlist : ∀ l : List (Fin n),
      shiftBoxContEquiv a T haT (coordRLContList haT0 α hα l g) =
        coordRLContList haT α hα l (shiftBoxContEquiv a T haT g) := fun l ↦ by
    induction l with
    | nil => simp only [coordRLContList_nil, ContinuousLinearMap.id_apply]
    | cons i l ih => simp only [coordRLContList_cons, ContinuousLinearMap.comp_apply, ih, hcoord]
  exact hlist (List.finRange n)

private noncomputable def lpIsoOfMeasEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (e : α ≃ᵐ β) (hmp : MeasurePreserving e μ ν) :
    Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν where
  toLinearMap := Lp.compMeasurePreservingₗ ℝ e.symm hmp.symm
  invFun := Lp.compMeasurePreservingₗ ℝ e hmp
  left_inv g := by
    rw [Lp.ext_iff]
    filter_upwards
      [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm hmp.symm g) hmp,
       hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g hmp.symm)]
      with x h1 h2
    exact h1.trans (by dsimp only [Function.comp_apply] at h2 ⊢; rw [h2, e.symm_apply_apply])
  right_inv h := by
    rw [Lp.ext_iff]
    filter_upwards
      [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e hmp h) hmp.symm,
       hmp.symm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving h hmp)]
      with y h1 h2
    exact h1.trans (by dsimp only [Function.comp_apply] at h2 ⊢; rw [h2, e.apply_symm_apply])
  norm_map' g := Lp.norm_compMeasurePreserving g hmp.symm

private lemma measurePreserving_add_box {n : ℕ} (a T : Fin n → ℝ) :
    MeasurePreserving (MeasurableEquiv.addRight a)
      (volume.restrict (openBox 0 (T - a))) (volume.restrict (openBox a T)) := by
  have hpre : (MeasurableEquiv.addRight a) ⁻¹' openBox a T = openBox 0 (T - a) := by
    ext y; simp only [MeasurableEquiv.coe_addRight, mem_preimage, mem_openBox_iff,
      Pi.add_apply, Pi.zero_apply, Pi.sub_apply]
    exact ⟨fun h j ↦ ⟨by linarith [(h j).1], by linarith [(h j).2]⟩,
      fun h j ↦ ⟨by linarith [(h j).1], by linarith [(h j).2]⟩⟩
  rw [← hpre]
  exact (measurePreserving_add_right volume a).restrict_preimage_emb
    (Homeomorph.addRight a).measurableEmbedding (openBox a T)

/-- Isometric linear equivalence $L^p(\text{openBox } 0\ (T - a)) \simeq_{\mathrm{li}}
L^p(\text{openBox } a\ T)$ induced by translation $(\mathcal{S} g)(x) = g(x - a)$. -/
noncomputable def shiftBoxLpEquiv {n : ℕ} (a T : Fin n → ℝ) (_haT : ∀ j, a j < T j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume.restrict (openBox 0 (T - a))) ≃ₗᵢ[ℝ]
      Lp ℝ p (volume.restrict (openBox a T)) :=
  lpIsoOfMeasEquiv p (MeasurableEquiv.addRight a) (measurePreserving_add_box a T)

/-- Translation compatibility between `shiftBoxLpEquiv` and `shiftBoxContEquiv` on continuous
functions embedded into $L^p$. -/
theorem shiftBoxLpEquiv_contToLp {n : ℕ} (a T : Fin n → ℝ) (haT : ∀ j, a j < T j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : C(closedBox 0 (T - a), ℝ)) :
    shiftBoxLpEquiv a T haT p (contToLp (fun j ↦ sub_pos.mpr (haT j)) p g) =
      contToLp haT p (shiftBoxContEquiv a T haT g) := by
  rw [Lp.ext_iff]
  let haT0 : ∀ j, (0 : Fin n → ℝ) j < (T - a) j := fun j ↦ sub_pos.mpr (haT j)
  have hmp := measurePreserving_add_box a T
  filter_upwards [Lp.coeFn_compMeasurePreserving (contToLp haT0 p g) hmp.symm,
    hmp.symm.quasiMeasurePreserving.ae_eq_comp (coeFn_contToLp haT0 p g),
    coeFn_contToLp haT p (shiftBoxContEquiv a T haT g),
    ae_restrict_mem (measurableSet_openBox a T)] with x hx1 hx2 hx3 hx
  change (Lp.compMeasurePreserving (MeasurableEquiv.addRight a).symm hmp.symm
    (contToLp haT0 p g) : (Fin n → ℝ) → ℝ) x = _
  rw [hx1]; dsimp only [Function.comp_apply] at hx2 ⊢; rw [hx2, hx3]
  have hx_cl : x ∈ closedBox a T := mem_closedBox_iff.mpr fun j ↦
    ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩
  have hxa_cl : x - a ∈ closedBox 0 (T - a) :=
    mem_closedBox_iff.mpr fun j ↦ by
      have hj := mem_openBox_iff.mp hx j
      simp only [Pi.zero_apply, Pi.sub_apply] at hj ⊢; exact ⟨by linarith, by linarith⟩
  have hsymm : (MeasurableEquiv.addRight a).symm x = x - a := by
    ext j; simp [sub_eq_add_neg]
  rw [hsymm, clampToClosedBox_eq_mk_box haT0 hxa_cl, clampToClosedBox_eq_mk_box haT hx_cl]; rfl

@[simp] theorem shiftBoxLpEquiv_one {n : ℕ} (a T : Fin n → ℝ) (haT : ∀ j, a j < T j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    shiftBoxLpEquiv a T haT p (contToLp (fun j ↦ sub_pos.mpr (haT j)) p 1) = contToLp haT p 1 :=
  shiftBoxLpEquiv_contToLp a T haT p 1

@[simp] theorem shiftBoxLpEquiv_symm_one {n : ℕ} (a T : Fin n → ℝ) (haT : ∀ j, a j < T j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (shiftBoxLpEquiv a T haT p).symm (contToLp haT p 1) =
      contToLp (fun j ↦ sub_pos.mpr (haT j)) p 1 := by
  apply (shiftBoxLpEquiv a T haT p).injective; simp

/-- Translation intertwining for `multidimRLLp` on boxes ($1 \le p < \infty$):
$\mathcal{S} (I_0^\alpha g) = I_a^\alpha (\mathcal{S} g)$. -/
theorem shiftBoxLpEquiv_multidimRLLp {n : ℕ} (a T : Fin n → ℝ) (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j)
    (g : Lp ℝ p (volume.restrict (openBox 0 (T - a)))) :
    shiftBoxLpEquiv a T haT p (multidimRLLp (fun j ↦ sub_pos.mpr (haT j)) hp α hα g) =
      multidimRLLp haT hp α hα (shiftBoxLpEquiv a T haT p g) := by
  let haT0 : ∀ j, (0 : Fin n → ℝ) j < (T - a) j := fun j ↦ sub_pos.mpr (haT j)
  refine (denseRange_contToLp haT0 hp).induction_on g
    (isClosed_eq ((shiftBoxLpEquiv a T haT p).continuous.comp
      (multidimRLLp haT0 hp α hα).continuous)
      ((multidimRLLp haT hp α hα).continuous.comp (shiftBoxLpEquiv a T haT p).continuous))
    fun f ↦ ?_
  rw [multidimRLLp_contToLp, shiftBoxLpEquiv_contToLp, shiftBoxContEquiv_multidimRLCont,
    shiftBoxLpEquiv_contToLp, multidimRLLp_contToLp]

private lemma conj_zero_box_characterization {n : ℕ} {E₀ E₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (S : E₀ ≃ₗᵢ[ℝ] E₁) (u₀ : E₀) (u₁ : E₁) (hSu : S u₀ = u₁)
    (I₀ : ∀ α : Fin n → ℝ, (∀ j, 0 ≤ α j) → (E₀ →L[ℝ] E₀))
    (I₁ : ∀ α : Fin n → ℝ, (∀ j, 0 ≤ α j) → (E₁ →L[ℝ] E₁))
    (hSI : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (g : E₀), S (I₀ α hα g) = I₁ α hα (S g))
    (hchar₀ : ∀ J₀ : (Fin n → ℝ) → (E₀ →L[ℝ] E₀),
      (∀ i : Fin n, J₀ (stdBasisVec i) = I₀ (stdBasisVec i) (stdBasisVec_nonneg i)) →
      (∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J₀ (α + β) = (J₀ α).comp (J₀ β)) →
      (∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ : Fin n → ℝ ↦ J₀ γ u₀) α₀) →
      ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n), J₀ α = I₀ α (mem_nonnegOrthant_iff.mp hα))
    (J : (Fin n → ℝ) → (E₁ →L[ℝ] E₁))
    (h_basis : ∀ i : Fin n, J (stdBasisVec i) = I₁ (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ : Fin n → ℝ ↦ J γ u₁) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n), J α = I₁ α (mem_nonnegOrthant_iff.mp hα) := by
  let J₀ : (Fin n → ℝ) → (E₀ →L[ℝ] E₀) := fun α ↦
    S.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((J α).comp S.toContinuousLinearEquiv.toContinuousLinearMap)
  have h0_eq : ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J₀ α = I₀ α (mem_nonnegOrthant_iff.mp hα) := by
    refine hchar₀ J₀
      (fun i ↦ ContinuousLinearMap.ext fun g ↦ by
        change S.symm (J (stdBasisVec i) (S g)) = _
        rw [h_basis i, ← hSI (stdBasisVec_nonneg i) g, S.symm_apply_apply])
      (fun α hα β hβ ↦ ContinuousLinearMap.ext fun g ↦ by
        change S.symm (J (α + β) (S g)) = S.symm (J α (S (S.symm (J β (S g)))))
        rw [h_add α hα β hβ, ContinuousLinearMap.comp_apply, S.apply_symm_apply]) ?_
    obtain ⟨α₀, hα₀, hcont₀⟩ := h_cont
    refine ⟨α₀, hα₀, ?_⟩
    rw [show (fun γ : Fin n → ℝ ↦ J₀ γ u₀) = fun γ ↦ S.symm (J γ u₁) by
      funext γ; change S.symm (J γ (S u₀)) = _; rw [hSu]]
    exact S.symm.continuous.continuousAt.comp hcont₀
  intro α hα; refine ContinuousLinearMap.ext fun h ↦ ?_
  have h1 := congrArg (fun L ↦ S (L (S.symm h))) (h0_eq α hα)
  change S (S.symm (J α (S (S.symm h)))) = _ at h1
  rw [S.apply_symm_apply, S.apply_symm_apply,
    hSI (mem_nonnegOrthant_iff.mp hα), S.apply_symm_apply] at h1
  exact h1

private noncomputable def conjCLM {E₀ E₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (S : E₀ ≃ₗᵢ[ℝ] E₁) : (E₀ →L[ℝ] E₀) →L[ℝ] (E₁ →L[ℝ] E₁) :=
  LinearMap.mkContinuous
    { toFun := fun L ↦
        S.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (L.comp S.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      map_add' := fun L₁ L₂ ↦ ContinuousLinearMap.ext fun x ↦ by
        change S ((L₁ + L₂) (S.symm x)) = S (L₁ (S.symm x)) + S (L₂ (S.symm x))
        simp [map_add]
      map_smul' := fun c L ↦ ContinuousLinearMap.ext fun x ↦ by
        change S ((c • L) (S.symm x)) = c • S (L (S.symm x))
        simp [map_smul] }
    1 fun L ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      change ‖S (L (S.symm x))‖ ≤ 1 * ‖L‖ * ‖x‖
      rw [S.norm_map, one_mul, ← S.symm.norm_map x]
      exact ContinuousLinearMap.le_opNorm L (S.symm x)

private lemma conjCLM_continuous {E₀ E₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (S : E₀ ≃ₗᵢ[ℝ] E₁) :
    @Continuous _ _ ContinuousLinearMap.topologicalSpace ContinuousLinearMap.topologicalSpace
      (conjCLM S) :=
  (conjCLM S).continuous

private lemma conj_zero_box_weak_hausdorff {n : ℕ} {E₀ E₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (S : E₀ ≃ₗᵢ[ℝ] E₁)
    (I₀ : ∀ α : Fin n → ℝ, (∀ j, 0 ≤ α j) → (E₀ →L[ℝ] E₀))
    (I₁ : ∀ α : Fin n → ℝ, (∀ j, 0 ≤ α j) → (E₁ →L[ℝ] E₁))
    (hSI : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (g : E₀), S (I₀ α hα g) = I₁ α hα (S g))
    (hchar₀ : ∀ (J₀ : (Fin n → ℝ) → (E₀ →L[ℝ] E₀)),
      (∀ i : Fin n, J₀ (stdBasisVec i) = I₀ (stdBasisVec i) (stdBasisVec_nonneg i)) →
      (∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J₀ (α + β) = (J₀ α).comp (J₀ β)) →
      ∀ {τ₀ : TopologicalSpace (E₀ →L[ℝ] E₀)},
        ContinuousLinearMap.topologicalSpace ≤ τ₀ →
        @T2Space (E₀ →L[ℝ] E₀) τ₀ →
        @ContinuousOn (Fin n → ℝ) (E₀ →L[ℝ] E₀) _ τ₀ J₀ (posOrthant n) →
      ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n), J₀ α = I₀ α (mem_nonnegOrthant_iff.mp hα))
    (J : (Fin n → ℝ) → (E₁ →L[ℝ] E₁))
    (h_basis : ∀ i : Fin n, J (stdBasisVec i) = I₁ (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    {τ : TopologicalSpace (E₁ →L[ℝ] E₁)}
    (hτ_le : ContinuousLinearMap.topologicalSpace ≤ τ)
    (hτ_t2 : @T2Space (E₁ →L[ℝ] E₁) τ)
    (h_cont : @ContinuousOn (Fin n → ℝ) (E₁ →L[ℝ] E₁) _ τ J (posOrthant n)) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n), J α = I₁ α (mem_nonnegOrthant_iff.mp hα) := by
  let φ : (E₀ →L[ℝ] E₀) → (E₁ →L[ℝ] E₁) := conjCLM S
  let J₀ : (Fin n → ℝ) → (E₀ →L[ℝ] E₀) := fun α ↦
    S.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((J α).comp S.toContinuousLinearEquiv.toContinuousLinearMap)
  let τ₀ : TopologicalSpace (E₀ →L[ℝ] E₀) := TopologicalSpace.induced φ τ
  have hφ_inj : Function.Injective φ := fun L₁ L₂ hL ↦ ContinuousLinearMap.ext fun g ↦ by
    have h1 := congrArg (fun M : E₁ →L[ℝ] E₁ ↦ S.symm (M (S g))) hL
    change S.symm (S (L₁ (S.symm (S g)))) = S.symm (S (L₂ (S.symm (S g)))) at h1
    simpa [S.symm_apply_apply] using h1
  have hτ₀_le : ContinuousLinearMap.topologicalSpace ≤ τ₀ := by
    rw [← @continuous_iff_le_induced _ _ φ ContinuousLinearMap.topologicalSpace τ]
    exact @Continuous.comp _ _ _ ContinuousLinearMap.topologicalSpace
      ContinuousLinearMap.topologicalSpace τ φ id
      (@continuous_id_of_le _ ContinuousLinearMap.topologicalSpace τ hτ_le) (conjCLM_continuous S)
  have hτ₀_t2 : @T2Space (E₀ →L[ℝ] E₀) τ₀ :=
    { t2 := fun L₁ L₂ hne ↦ by
        obtain ⟨u, v, hu, hv, h1u, h2v, hdisj⟩ :=
          @t2_separation (E₁ →L[ℝ] E₁) τ hτ_t2 (φ L₁) (φ L₂) (hφ_inj.ne hne)
        exact ⟨φ ⁻¹' u, φ ⁻¹' v, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, h1u, h2v, hdisj.preimage φ⟩ }
  have hφ_J₀ : (fun α ↦ φ (J₀ α)) = J := funext fun α ↦ ContinuousLinearMap.ext fun x ↦ by
    change S (S.symm (J α (S (S.symm x)))) = J α x
    rw [S.apply_symm_apply, S.apply_symm_apply]
  have hJ₀_cont : @ContinuousOn (Fin n → ℝ) (E₀ →L[ℝ] E₀) _ τ₀ J₀ (posOrthant n) := by
    rw [@continuousOn_iff_continuous_domRestrict (Fin n → ℝ) (E₀ →L[ℝ] E₀) _ τ₀,
      @continuous_induced_rng _ _ _ φ _ τ _]
    have hcomp : φ ∘ (posOrthant n).domRestrict J₀ = (posOrthant n).domRestrict J := by
      funext x; exact congrFun hφ_J₀ x.1
    rw [hcomp]
    exact (@continuousOn_iff_continuous_domRestrict (Fin n → ℝ) (E₁ →L[ℝ] E₁) _ τ).mp h_cont
  have h0_eq : ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J₀ α = I₀ α (mem_nonnegOrthant_iff.mp hα) :=
    hchar₀ J₀
      (fun i ↦ ContinuousLinearMap.ext fun g ↦ by
        change S.symm (J (stdBasisVec i) (S g)) = _
        rw [h_basis i, ← hSI (stdBasisVec_nonneg i) g, S.symm_apply_apply])
      (fun α hα β hβ ↦ ContinuousLinearMap.ext fun g ↦ by
        change S.symm (J (α + β) (S g)) = S.symm (J α (S (S.symm (J β (S g)))))
        rw [h_add α hα β hβ, ContinuousLinearMap.comp_apply, S.apply_symm_apply])
      hτ₀_le hτ₀_t2 hJ₀_cont
  intro α hα; refine ContinuousLinearMap.ext fun h ↦ ?_
  have h1 := congrArg (fun L ↦ S (L (S.symm h))) (h0_eq α hα)
  change S (S.symm (J α (S (S.symm h)))) = _ at h1
  rw [S.apply_symm_apply, S.apply_symm_apply,
    hSI (mem_nonnegOrthant_iff.mp hα), S.apply_symm_apply] at h1
  exact h1

/-! ### 2. Remark 3.2 (Arbitrary Compact Boxes, Weak Hausdorff Topology) -/

/-- **Remark 3.2 ($L^p$ version)** of Cao Labora–Jornet (`arXiv:2604.00714v2`):
multidimensional Cartwright–McMullen characterization on $L^p((a, T))$ ($1 \le p < \infty$) for
an arbitrary product of compact intervals $\prod_j [a_j, T_j]$ ($a_j < T_j$) and any Hausdorff
topology $\tau$ on $\mathcal{B}(L^p((a, T)))$ weaker than the operator-norm topology. -/
theorem remark_3_2_cartwrightMcMullen_several_Lp_box {n : ℕ} (hn : 1 ≤ n)
    {a T : Fin n → ℝ} (haT : ∀ j, a j < T j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : (Fin n → ℝ) →
      (Lp ℝ p (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox a T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLLp haT hp (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    {τ : TopologicalSpace
      (Lp ℝ p (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox a T)))}
    (hτ_le : ContinuousLinearMap.topologicalSpace ≤ τ)
    (hτ_t2 : @T2Space
      (Lp ℝ p (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox a T))) τ)
    (h_cont : @ContinuousOn (Fin n → ℝ)
      (Lp ℝ p (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox a T)))
      _ τ J (posOrthant n)) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLLp haT hp α (mem_nonnegOrthant_iff.mp hα) :=
  conj_zero_box_weak_hausdorff (shiftBoxLpEquiv a T haT p)
    (multidimRLLp (fun j ↦ sub_pos.mpr (haT j)) hp) (multidimRLLp haT hp)
    (fun hα g ↦ shiftBoxLpEquiv_multidimRLLp a T haT hp hα g)
    (fun J₀ hb ha {_} hle ht2 hc ↦
      multidimRLLp_weak_hausdorff_zero_box hn (fun j ↦ sub_pos.mpr (haT j)) hp J₀ hb ha hle ht2 hc)
    J h_basis h_add hτ_le hτ_t2 h_cont

/-- **Remark 3.2 ($C([a, T], \mathbb{R})$ version)** of Cao Labora–Jornet (`arXiv:2604.00714v2`):
multidimensional Cartwright–McMullen characterization on $C([a, T], \mathbb{R})$ for an arbitrary
product of compact intervals $\prod_j [a_j, T_j]$ ($a_j < T_j$) and any Hausdorff topology $\tau$
on $\mathcal{B}(C([a, T], \mathbb{R}))$ weaker than the operator-norm topology. -/
theorem remark_3_2_cartwrightMcMullen_several_cont_box {n : ℕ} (hn : 1 ≤ n)
    {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (J : (Fin n → ℝ) → (C(closedBox a T, ℝ) →L[ℝ] C(closedBox a T, ℝ)))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLCont haT (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    {τ : TopologicalSpace (C(closedBox a T, ℝ) →L[ℝ] C(closedBox a T, ℝ))}
    (hτ_le : ContinuousLinearMap.topologicalSpace ≤ τ)
    (hτ_t2 : @T2Space (C(closedBox a T, ℝ) →L[ℝ] C(closedBox a T, ℝ)) τ)
    (h_cont : @ContinuousOn (Fin n → ℝ) (C(closedBox a T, ℝ) →L[ℝ] C(closedBox a T, ℝ))
      _ τ J (posOrthant n)) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLCont haT α (mem_nonnegOrthant_iff.mp hα) :=
  conj_zero_box_weak_hausdorff (shiftBoxContEquiv a T haT)
    (multidimRLCont (fun j ↦ sub_pos.mpr (haT j))) (multidimRLCont haT)
    (fun hα g ↦ shiftBoxContEquiv_multidimRLCont a T haT hα g)
    (fun J₀ hb ha {_} hle ht2 hc ↦
      multidimRLCont_weak_hausdorff_zero_box hn (fun j ↦ sub_pos.mpr (haT j)) J₀ hb ha hle ht2 hc)
    J h_basis h_add hτ_le hτ_t2 h_cont

/-! ### 3. Section 5.2 Corollaries (Multidimensional Bounded Boxes, Single-Point Continuity) -/

/-- **Corollary 5.5** of Cao Labora–Jornet (`arXiv:2604.00714v2`):
if $J^\alpha \in \mathcal{L}(\mathrm{L}^1((0, T)))$ ($1 \le n$, $T_j > 0$) satisfies
$J^{e_i} = I_{0^+}^{e_i}$ for $i = 1, \dots, n$, the index law $J^{\alpha + \beta} = J^\alpha \circ
J^\beta$ on $[0, \infty)^n$, and continuity of $\alpha \mapsto J^\alpha \mathbf{1}$ at at least one
point $\alpha_0 \in (0, \infty)^n$, then $J^\alpha = I_{0^+}^\alpha$ for all
$\alpha \in [0, \infty)^n$. -/
theorem corollary_5_5_L1_zero_box {n : ℕ} (hn : 1 ≤ n) {T : Fin n → ℝ} (hT : ∀ j, 0 < T j)
    (J : (Fin n → ℝ) →
      (Lp ℝ 1 (volume.restrict (openBox 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (openBox 0 T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLLp hT ENNReal.one_ne_top (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ : Fin n → ℝ ↦ J γ (contToLp hT 1 1)) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLLp hT ENNReal.one_ne_top α (mem_nonnegOrthant_iff.mp hα) :=
  multidimRLLp_characterization_zero_box hn hT ENNReal.one_ne_top J h_basis h_add h_cont

/-- **Corollary 5.6** of Cao Labora–Jornet (`arXiv:2604.00714v2`):
bounded-domain multidimensional Cartwright–McMullen characterization on
$\mathrm{L}^1((a, T))$ for arbitrary $a, T \in \mathbb{R}^n$ with $a_j < T_j$, deduced from
Corollary 5.5 via isometric shift conjugation $\mathcal{S}^{-1} J_a^\alpha \mathcal{S}$. -/
theorem corollary_5_6_L1_box {n : ℕ} (hn : 1 ≤ n) {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (J : (Fin n → ℝ) →
      (Lp ℝ 1 (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ 1 (volume.restrict (openBox a T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) =
        multidimRLLp haT ENNReal.one_ne_top (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ : Fin n → ℝ ↦ J γ (contToLp haT 1 1)) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLLp haT ENNReal.one_ne_top α (mem_nonnegOrthant_iff.mp hα) :=
  conj_zero_box_characterization (shiftBoxLpEquiv a T haT 1)
    (contToLp (fun j ↦ sub_pos.mpr (haT j)) 1 1) (contToLp haT 1 1)
    (shiftBoxLpEquiv_one a T haT 1)
    (multidimRLLp (fun j ↦ sub_pos.mpr (haT j)) ENNReal.one_ne_top)
    (multidimRLLp haT ENNReal.one_ne_top)
    (fun hα g ↦ shiftBoxLpEquiv_multidimRLLp a T haT ENNReal.one_ne_top hα g)
    (corollary_5_5_L1_zero_box hn (fun j ↦ sub_pos.mpr (haT j))) J h_basis h_add h_cont

/-- Bounded-box multidimensional Cartwright–McMullen characterization on
$\mathrm{L}^p(\text{openBox } a\ T)$ ($1 \le p < \infty$), strengthening Remark 3.2 to
single-point continuity of $\alpha \mapsto J^\alpha \mathbf{1}$ (appeared as Remark 5.6 in `v1`
and omitted in `v2`). -/
theorem boundedBox_singlePointCont_Lp {n : ℕ} (hn : 1 ≤ n) {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : (Fin n → ℝ) →
      (Lp ℝ p (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox a T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLLp haT hp (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ : Fin n → ℝ ↦ J γ (contToLp haT p 1)) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLLp haT hp α (mem_nonnegOrthant_iff.mp hα) :=
  conj_zero_box_characterization (shiftBoxLpEquiv a T haT p)
    (contToLp (fun j ↦ sub_pos.mpr (haT j)) p 1) (contToLp haT p 1)
    (shiftBoxLpEquiv_one a T haT p)
    (multidimRLLp (fun j ↦ sub_pos.mpr (haT j)) hp) (multidimRLLp haT hp)
    (fun hα g ↦ shiftBoxLpEquiv_multidimRLLp a T haT hp hα g)
    (multidimRLLp_characterization_zero_box hn (fun j ↦ sub_pos.mpr (haT j)) hp)
    J h_basis h_add h_cont

/-- Bounded-box multidimensional Cartwright–McMullen characterization on
$C(\text{closedBox } a\ T, \mathbb{R})$, strengthening Remark 3.2 to single-point continuity of
$\alpha \mapsto J^\alpha \mathbf{1}$ (appeared as Remark 5.6 in `v1` and omitted in `v2`). -/
theorem boundedBox_singlePointCont_cont {n : ℕ} (hn : 1 ≤ n) {a T : Fin n →
    ℝ} (haT : ∀ j, a j < T j)
    (J : (Fin n → ℝ) → (C(closedBox a T, ℝ) →L[ℝ] C(closedBox a T, ℝ)))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLCont haT (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ : Fin n → ℝ ↦ J γ 1) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLCont haT α (mem_nonnegOrthant_iff.mp hα) :=
  conj_zero_box_characterization (shiftBoxContEquiv a T haT) 1 1
    (shiftBoxContEquiv_one a T haT)
    (multidimRLCont (fun j ↦ sub_pos.mpr (haT j))) (multidimRLCont haT)
    (fun hα g ↦ shiftBoxContEquiv_multidimRLCont a T haT hα g)
    (multidimRLCont_characterization_zero_box hn (fun j ↦ sub_pos.mpr (haT j)))
    J h_basis h_add h_cont

/-! ### 4. One-Dimensional Identification, Corollaries 4.7 & 4.10, Remark 4.9, & Theorems 2.1–2.2 -/

private lemma measurePreserving_funUnique_openBox (a T : ℝ) :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (volume.restrict (openBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ T)))
      (volume.restrict (Ioo a T)) := by
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ioo a T =
      openBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ T) := by
    ext x; simp [openBox_def, MeasurableEquiv.funUnique]
  rw [← hpre]
  exact (volume_preserving_piUnique fun _ : Fin 1 ↦ ℝ).restrict_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (Ioo a T)

/-- Isometric identification between $L^1(\text{openBox } (\text{const } a)\ (\text{const } T))$
and $L^1(a, T)$. -/
noncomputable def lp1FinOneEquiv (a T : ℝ) :
    Lp ℝ 1 (volume.restrict (openBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ T))) ≃ₗᵢ[ℝ]
      Lp ℝ 1 (volume.restrict (Ioo a T)) :=
  lpIsoOfMeasEquiv 1 (MeasurableEquiv.funUnique (Fin 1) ℝ)
    (measurePreserving_funUnique_openBox a T)

/-- Compatibility of `lp1FinOneEquiv` with the constant-one function. -/
theorem lp1FinOneEquiv_l1ConstOne {a T : ℝ} (haT : a < T) :
    lp1FinOneEquiv a T (contToLp (fun _ : Fin 1 ↦ haT) 1 1) = l1ConstOne a T := by
  rw [Lp.ext_iff]
  have hmp := (measurePreserving_funUnique_openBox a T).symm
  filter_upwards [Lp.coeFn_compMeasurePreserving (contToLp (fun _ : Fin 1 ↦ haT) 1 1) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp
      ((coeFn_contToLp (fun _ : Fin 1 ↦ haT) 1 1).mono fun _ hx ↦ by simpa using hx),
    coeFn_l1ConstOne a T] with t ht1 ht2 ht3
  change (Lp.compMeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm hmp
    (contToLp (fun _ : Fin 1 ↦ haT) 1 1) : ℝ → ℝ) t = _
  rw [ht1]; dsimp only [Function.comp_apply] at ht2 ⊢; rw [ht2, ht3]

/-- Intertwining of `lp1FinOneEquiv` with 1D and multidimensional Riemann–Liouville integrals. -/
theorem lp1FinOneEquiv_unitalRLOp1D {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 ≤ α)
    (g : Lp ℝ 1 (volume.restrict (openBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ T)))) :
    lp1FinOneEquiv a T
        (multidimRLLp (fun _ : Fin 1 ↦ haT) ENNReal.one_ne_top (fun _ : Fin 1 ↦ α) (fun _ ↦ hα) g) =
      unitalRLOp1D a T haT α (lp1FinOneEquiv a T g) := by
  have haT1 : ∀ _ : Fin 1, a < T := fun _ ↦ haT
  refine (denseRange_contToLp haT1 ENNReal.one_ne_top).induction_on g
    (isClosed_eq ((lp1FinOneEquiv a T).continuous.comp
      (multidimRLLp haT1 ENNReal.one_ne_top (fun _ : Fin 1 ↦ α) (fun _ ↦ hα)).continuous)
      ((unitalRLOp1D a T haT α).continuous.comp (lp1FinOneEquiv a T).continuous)) fun f ↦ ?_
  rw [multidimRLLp_contToLp, Lp.ext_iff]
  let hmp := (measurePreserving_funUnique_openBox a T).symm
  let gf := contToLp haT1 1 f
  have h_lhs1 := Lp.coeFn_compMeasurePreserving
    (contToLp haT1 1 (multidimRLCont haT1 (fun _ ↦ α) (fun _ ↦ hα) f)) hmp
  have h_lhs2 := hmp.quasiMeasurePreserving.ae_eq_comp
    (coeFn_contToLp haT1 1 (multidimRLCont haT1 (fun _ ↦ α) (fun _ ↦ hα) f))
  have h_gf1 := Lp.coeFn_compMeasurePreserving gf hmp
  have h_gf2 := hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_contToLp haT1 1 f)
  rcases eq_or_lt_of_le hα with rfl | hpos
  · filter_upwards [h_lhs1, h_lhs2, h_gf1, h_gf2] with t hl1 hl2 hg1 hg2
    rw [unitalRLOp1D_zero, ContinuousLinearMap.id_apply]
    change (Lp.compMeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm hmp _ : ℝ → ℝ) t =
      (Lp.compMeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm hmp gf : ℝ → ℝ) t
    have hz : (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := rfl
    rw [hl1, hg1]; dsimp only [Function.comp_apply] at hl2 hg2 ⊢
    rw [hl2, hg2]; simp only [hz, multidimRLCont_zero, ContinuousLinearMap.id_apply]
  · filter_upwards [h_lhs1, h_lhs2, coeFn_unitalRLOp1D_of_pos haT hpos (lp1FinOneEquiv a T gf),
      ae_restrict_mem measurableSet_Ioo] with t hl1 hl2 hr1 ht
    change (Lp.compMeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm hmp _ : ℝ → ℝ) t =
      (unitalRLOp1D a T haT α (lp1FinOneEquiv a T gf) : ℝ → ℝ) t
    rw [hl1]; dsimp only [Function.comp_apply] at hl2 ⊢
    rw [hl2, hr1, riemannLiouvilleIntegral_def]
    have hae_sub : (lp1FinOneEquiv a T gf : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a t)]
        fun s ↦ f (clampToClosedBox (fun _ ↦ haT.le)
          ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm s)) :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) (h_gf1.trans h_gf2)
    let y : closedBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ T) :=
      ⟨(MeasurableEquiv.funUnique (Fin 1) ℝ).symm t,
        mem_closedBox_iff.mpr fun _ ↦ ⟨ht.1.le, ht.2.le⟩⟩
    have h_rhs : ∫ s in Ioo a t, ((t - s) ^ (α - 1) / Real.Gamma α) •
          (lp1FinOneEquiv a T gf : ℝ → ℝ) s =
        ∫ s in Ioo a t, ((t - s) ^ (α - 1) / Real.Gamma α) •
          f (clampToClosedBox (fun _ ↦ haT.le)
            ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm s)) :=
      integral_congr_ae (hae_sub.mono fun s hs ↦ by dsimp only; rw [hs])
    rw [h_rhs, clampToClosedBox_eq_mk_box haT1 y.2,
      multidimRLCont_apply_eq_boxConv haT1 (fun _ ↦ hpos) f
        (clampExtendBounded haT1 f) (clampExtendBounded_eq_on_closedBox haT1 f) y, boxConv_apply,
      show openBox (fun _ : Fin 1 ↦ a) y.1 = openBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ t)
        from rfl,
      ← (measurePreserving_funUnique_openBox a t).symm.integral_comp
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_cl : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm s ∈
        closedBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ T) :=
      mem_closedBox_iff.mpr fun _ ↦ ⟨hs.1.le, (hs.2.trans ht.2).le⟩
    rw [clampToClosedBox_eq_mk_box haT1 hs_cl,
      clampExtendBounded_eq_on_closedBox haT1 f ⟨_, hs_cl⟩]
    simp [multidimRLKernel_apply, MeasurableEquiv.funUnique, y, smul_eq_mul]

private noncomputable def lift1DZeroBox {T : ℝ}
    (J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))) :
    (Fin 1 → ℝ) →
      (Lp ℝ 1 (volume.restrict (openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ T))) →L[ℝ]
        Lp ℝ 1 (volume.restrict (openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ T)))) :=
  let E₁ := lp1FinOneEquiv 0 T
  fun v ↦
    let op := if v 0 = 0 then ContinuousLinearMap.id ℝ _ else J (v 0)
    E₁.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (op.comp E₁.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma lift1DZeroBox_props {T : ℝ} (hT : 0 < T)
    (J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))))
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β)) :
    (∀ i : Fin 1, lift1DZeroBox J (stdBasisVec i) =
      multidimRLLp (fun _ : Fin 1 ↦ hT) ENNReal.one_ne_top
        (stdBasisVec i) (stdBasisVec_nonneg i)) ∧
    (∀ u ∈ nonnegOrthant 1, ∀ v ∈ nonnegOrthant 1,
      lift1DZeroBox J (u + v) = (lift1DZeroBox J u).comp (lift1DZeroBox J v)) ∧
    (∀ {α : ℝ} (hα : 0 < α),
      lift1DZeroBox J (fun _ : Fin 1 ↦ α) =
        multidimRLLp (fun _ : Fin 1 ↦ hT) ENNReal.one_ne_top (fun _ : Fin 1 ↦ α) (fun _ ↦ hα.le) →
      J α = unitalRLOp1D 0 T hT α) := by
  let E₁ := lp1FinOneEquiv 0 T
  have hpos_apply : ∀ {v : Fin 1 → ℝ}, 0 < v 0 → ∀ g,
      lift1DZeroBox J v g = E₁.symm (J (v 0) (E₁ g)) := fun {v} hv g ↦ by
    change E₁.symm ((if v 0 = 0 then ContinuousLinearMap.id ℝ _ else J (v 0)) (E₁ g)) = _
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hv.ne')]
  have hzero_apply : ∀ {v : Fin 1 → ℝ}, v 0 = 0 → ∀ g, lift1DZeroBox J v g = g := fun {v} hv g ↦ by
    change E₁.symm ((if v 0 = 0 then ContinuousLinearMap.id ℝ _ else J (v 0)) (E₁ g)) = _
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hv hne), ContinuousLinearMap.id_apply,
      E₁.symm_apply_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    have hstd : stdBasisVec (0 : Fin 1) 0 = 1 := by simp [stdBasisVec_apply]
    have h1eq : (fun _ : Fin 1 ↦ (1 : ℝ)) = stdBasisVec (0 : Fin 1) :=
      funext fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; exact hstd.symm
    refine ContinuousLinearMap.ext fun g ↦ ?_
    rw [hpos_apply (by rw [hstd]; exact zero_lt_one), hstd, h_one,
      ← lp1FinOneEquiv_unitalRLOp1D hT zero_le_one g, E₁.symm_apply_apply]
    exact congrArg (fun L ↦ L g) (multidimRLLp_congr_order (fun _ : Fin 1 ↦ hT)
      ENNReal.one_ne_top (fun _ ↦ zero_le_one) (stdBasisVec_nonneg 0) h1eq)
  · intro u hu v hv; refine ContinuousLinearMap.ext fun g ↦ ?_
    have hu0 : 0 ≤ u 0 := mem_nonnegOrthant_iff.mp hu 0
    have hv0 : 0 ≤ v 0 := mem_nonnegOrthant_iff.mp hv 0
    rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
    · have h0 : u 0 = 0 := hu_eq.symm
      rw [ContinuousLinearMap.comp_apply, hzero_apply h0]
      have huv : u + v = v := funext fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0; simp [h0]
      rw [huv]
    · rcases eq_or_lt_of_le hv0 with hv_eq | hv_pos
      · have h0 : v 0 = 0 := hv_eq.symm
        rw [ContinuousLinearMap.comp_apply, hzero_apply h0]
        have huv : u + v = u := funext fun j ↦ by
          obtain rfl : j = 0 := Subsingleton.elim j 0; simp [h0]
        rw [huv]
      · rw [ContinuousLinearMap.comp_apply, hpos_apply hv_pos, hpos_apply hu_pos,
          hpos_apply (show 0 < (u + v) 0 from add_pos hu_pos hv_pos),
          E₁.apply_symm_apply, Pi.add_apply, h_add (u 0) hu_pos (v 0) hv_pos,
          ContinuousLinearMap.comp_apply]
  · intro α hα heq; refine ContinuousLinearMap.ext fun h ↦ ?_
    have h1 := congrArg (fun L ↦ E₁ (L (E₁.symm h))) heq
    rw [hpos_apply (show 0 < (fun _ : Fin 1 ↦ α) 0 from hα), E₁.apply_symm_apply,
      E₁.apply_symm_apply, lp1FinOneEquiv_unitalRLOp1D hT hα.le (E₁.symm h),
      E₁.apply_symm_apply] at h1
    exact h1

/-- **Corollary 4.7** of Cao Labora–Jornet (`arXiv:2604.00714v2`):
if $J^\alpha \in \mathcal{L}(L^1(0, T))$ ($0 < T$) satisfies $J^1 = I_{0^+}^1$, the index law
$J^{\alpha + \beta} = J^\alpha \circ J^\beta$ for $\alpha, \beta > 0$, and continuity of
$\alpha \mapsto J^\alpha 1$ at at least one point $\alpha_0 > 0$, then $J^\alpha = I_{0^+}^\alpha$
for every $\alpha > 0$. -/
theorem corollary_4_7_L1_zero_Ioo {T : ℝ} (hT : 0 < T)
    (J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))))
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ : ℝ, 0 < α₀ ∧ ContinuousAt (fun γ : ℝ ↦ J γ (l1ConstOne 0 T)) α₀) :
    ∀ α : ℝ, 0 < α → J α = unitalRLOp1D 0 T hT α := by
  obtain ⟨h_basis, h_add_box, h_descend⟩ := lift1DZeroBox_props hT J h_one h_add
  have h_box_eq : ∀ (v : Fin 1 → ℝ) (hv : v ∈ nonnegOrthant 1),
      lift1DZeroBox J v =
        multidimRLLp (fun _ : Fin 1 ↦ hT) ENNReal.one_ne_top v (mem_nonnegOrthant_iff.mp hv) := by
    refine corollary_5_5_L1_zero_box le_rfl (fun _ : Fin 1 ↦ hT) (lift1DZeroBox J)
      h_basis h_add_box ?_
    obtain ⟨α₀, hα₀, hcont₀⟩ := h_cont
    refine ⟨fun _ : Fin 1 ↦ α₀, mem_posOrthant_iff.mpr fun _ ↦ hα₀, ?_⟩
    have h_ev : (fun γ : Fin 1 → ℝ ↦ lift1DZeroBox J γ (contToLp (fun _ : Fin 1 ↦ hT) 1 1))
        =ᶠ[𝓝 (fun _ : Fin 1 ↦ α₀)]
        fun γ ↦ (lp1FinOneEquiv 0 T).symm (J (γ 0) (l1ConstOne 0 T)) := by
      filter_upwards [(isOpen_posOrthant 1).mem_nhds (mem_posOrthant_iff.mpr fun _ ↦ hα₀)]
        with γ hγ
      have hγ0 : 0 < γ 0 := mem_posOrthant_iff.mp hγ 0
      change (lp1FinOneEquiv 0 T).symm
        ((if γ 0 = 0 then ContinuousLinearMap.id ℝ _ else J (γ 0))
          (lp1FinOneEquiv 0 T (contToLp (fun _ : Fin 1 ↦ hT) 1 1))) = _
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hγ0.ne'), lp1FinOneEquiv_l1ConstOne hT]
    rw [continuousAt_congr h_ev]
    have h_inner : ContinuousAt (fun γ : Fin 1 → ℝ ↦ J (γ 0) (l1ConstOne 0 T)) (fun _ ↦ α₀) :=
      ContinuousAt.comp (g := fun γ : ℝ ↦ J γ (l1ConstOne 0 T))
        (f := fun γ : Fin 1 → ℝ ↦ γ 0) hcont₀ (continuous_apply 0).continuousAt
    exact (lp1FinOneEquiv 0 T).symm.continuous.continuousAt.comp h_inner
  intro α hα
  exact h_descend hα (h_box_eq (fun _ : Fin 1 ↦ α) (mem_nonnegOrthant_iff.mpr fun _ ↦ hα.le))

/-- **Remark 4.9** (`formato_plano_sin_color.tex` lines 413–415) of Cao Labora–Jornet
(`arXiv:2604.00714v2`): without any continuity hypothesis, any semigroup
$J^\alpha \in \mathcal{L}(L^1(0, T))$ ($0 < T$) on $(0, \infty)$ with $J^1 = I_{0^+}^1$ coincides
with $I_{0^+}^q$ for every positive rational order $q \in \mathbb{Q}$, $q > 0$. -/
theorem remark_4_9_L1_zero_Ioo_rat {T : ℝ} (hT : 0 < T)
    (J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))))
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    (q : ℚ) (hq : 0 < q) :
    J (q : ℝ) = unitalRLOp1D 0 T hT (q : ℝ) := by
  obtain ⟨h_basis, h_add_box, h_descend⟩ := lift1DZeroBox_props hT J h_one h_add
  let D : ℕ := 2 * q.den
  let m : Fin 1 → ℕ := fun _ ↦ q.num.natAbs
  have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq
  have hm : ∀ i : Fin 1, 0 < m i := fun _ ↦ Int.natAbs_pos.mpr hnum_pos.ne'
  have hD2 : 2 ≤ D := by have := q.den_pos; omega
  have hDeven : Even D := ⟨q.den, by dsimp [D]; ring⟩
  obtain ⟨hpow, hsq⟩ := multidimRLLp_boxConvPow0_of_nat_div_zero_box le_rfl (fun _ : Fin 1 ↦ hT)
    ENNReal.one_ne_top (lift1DZeroBox J) h_basis h_add_box D m hD2 hm
  let β : Fin 1 → ℝ := fun i ↦ (m i : ℝ) / (D : ℝ)
  have hβ₁_pos : ∀ i : Fin 1, 0 < (onesVec 1 + β) i := fun i ↦ by
    simp only [Pi.add_apply, onesVec_apply, β]
    have : (0 : ℝ) ≤ (m i : ℝ) / (D : ℝ) := by positivity
    linarith
  have hsim_eq : openBox (0 : Fin 1 → ℝ) (fun _ : Fin 1 ↦ T) ∩
      {s : Fin 1 → ℝ | ∑ j : Fin 1, s j / T < 1} =
      openBox (0 : Fin 1 → ℝ) (fun _ : Fin 1 ↦ T) := by
    refine inter_eq_left.mpr fun s hs ↦ ?_
    change ∑ j : Fin 1, s j / T < 1
    rw [Fin.sum_univ_one]
    exact (div_lt_one hT).mpr (mem_openBox_iff.mp hs 0).2
  have h_pm := ae_eq_pm_on_simplex_of_boxConvPow0_eq (n := 1) le_rfl (fun _ : Fin 1 ↦ hT)
    (by omega : 1 ≤ D) hDeven hβ₁_pos
    (L1.integrable_coeFn (lift1DZeroBox J β (contToLp (fun _ : Fin 1 ↦ hT) 1 1))) hpow
  rw [hsim_eq] at h_pm
  have h2β_eq : β + β = fun _ : Fin 1 ↦ (q : ℝ) := by
    ext _; simp only [Pi.add_apply, β, m, D, Rat.cast_def]
    have hnum_cast : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
    rw [hnum_cast]; push_cast
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    field_simp [hden_ne]; ring
  have hq_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  have hbox_q : lift1DZeroBox J (fun _ : Fin 1 ↦ (q : ℝ)) =
      multidimRLLp (fun _ : Fin 1 ↦ hT) ENNReal.one_ne_top
        (fun _ : Fin 1 ↦ (q : ℝ)) (fun _ ↦ hq_pos.le) :=
    (congrArg (lift1DZeroBox J) h2β_eq.symm).trans
      ((hsq h_pm).trans (multidimRLLp_congr_order (fun _ : Fin 1 ↦ hT) ENNReal.one_ne_top
        _ _ h2β_eq))
  exact h_descend hq_pos hbox_q

/-- **Corollary 4.10** of Cao Labora–Jornet (`arXiv:2604.00714v2`):
bounded-domain 1D Cartwright–McMullen characterization on $L^1(a, T)$ for arbitrary $a < T$,
assuming $J_a^1 = I_{a^+}^1$, the index law on $(0, \infty)$, and continuity of
$\alpha \mapsto J_a^\alpha 1$ at at least one point $\alpha_0 > 0$. -/
theorem corollary_4_10_L1_Ioo {a T : ℝ} (haT : a < T)
    (J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo a T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo a T))))
    (h_one : J 1 = unitalRLOp1D a T haT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ : ℝ, 0 < α₀ ∧ ContinuousAt (fun γ : ℝ ↦ J γ (l1ConstOne a T)) α₀) :
    ∀ α : ℝ, 0 < α → J α = unitalRLOp1D a T haT α := by
  let S := shiftL1Equiv a T haT
  let J₀ : ℝ →
      (Lp ℝ 1 (volume.restrict (Ioo 0 (T - a))) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 (T - a)))) :=
    fun α ↦ S.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((J α).comp S.toContinuousLinearEquiv.toContinuousLinearMap)
  have h0_eq : ∀ α : ℝ, 0 < α → J₀ α = unitalRLOp1D 0 (T - a) (sub_pos.mpr haT) α := by
    refine corollary_4_7_L1_zero_Ioo (sub_pos.mpr haT) J₀
      (ContinuousLinearMap.ext fun g ↦ by
        change S.symm (J 1 (S g)) = _
        rw [h_one, ← shiftL1Equiv_unitalRLOp1D a T haT 1 g, S.symm_apply_apply])
      (fun α hα β hβ ↦ ContinuousLinearMap.ext fun g ↦ by
        change S.symm (J (α + β) (S g)) = S.symm (J α (S (S.symm (J β (S g)))))
        rw [h_add α hα β hβ, ContinuousLinearMap.comp_apply, S.apply_symm_apply]) ?_
    obtain ⟨α₀, hα₀, hcont₀⟩ := h_cont
    refine ⟨α₀, hα₀, ?_⟩
    rw [show (fun γ : ℝ ↦ J₀ γ (l1ConstOne 0 (T - a))) = fun γ ↦ S.symm (J γ (l1ConstOne a T)) by
      funext γ; change S.symm (J γ (S (l1ConstOne 0 (T - a)))) = _; rw [shiftL1Equiv_l1ConstOne]]
    exact S.symm.continuous.continuousAt.comp hcont₀
  intro α hα; refine ContinuousLinearMap.ext fun h ↦ ?_
  have h1 := congrArg (fun L ↦ S (L (S.symm h))) (h0_eq α hα)
  change S (S.symm (J α (S (S.symm h)))) = _ at h1
  rw [S.apply_symm_apply, S.apply_symm_apply,
    shiftL1Equiv_unitalRLOp1D a T haT α, S.apply_symm_apply] at h1
  exact h1

/-- **Theorem 2.1** of Cao Labora–Jornet (`arXiv:2604.00714v2`):
original Cartwright–McMullen theorem (1978) on $L^1(a, T)$ ($a < T$): if
$J_a : (0, \infty) \to \mathcal{B}(L^1(a, T))$ satisfies $J_a^1 = I_{a^+}^1$ (condition $1$),
$J_a^{\alpha + \beta} = J_a^\alpha \circ J_a^\beta$ for $\alpha, \beta > 0$ (condition $2$), and
operator-norm continuity on $(0, \infty)$ (condition $3$), then $J_a^\alpha = I_{a^+}^\alpha$ for
every $\alpha > 0$. -/
theorem theorem_2_1_cartwrightMcMullen_real {a T : ℝ} (haT : a < T)
    (J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo a T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo a T))))
    (h_one : J 1 = unitalRLOp1D a T haT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    (h_cont : ContinuousOn J (Ioi 0)) :
    ∀ α : ℝ, 0 < α → J α = unitalRLOp1D a T haT α :=
  corollary_4_10_L1_Ioo haT J h_one h_add
    ⟨1, zero_lt_one,
      (h_cont.continuousAt (Ioi_mem_nhds zero_lt_one)).clm_apply continuousAt_const⟩

/-- **Theorem 2.2 with condition $4''$** of Cao Labora–Jornet (`arXiv:2604.00714v2`):
complex Cartwright–McMullen characterization on $L^1((a, T), \mathbb{C})$ under conditions
$1'$–$3'$ and the real-invariance condition $4''$ (`IsL1ComplexReal f → IsL1ComplexReal (J α f)`),
deduced directly from Theorem 2.1 by restricting $J^\alpha$ to real-valued $L^1$ functions. -/
theorem theorem_2_2_cartwrightMcMullen_complex_realPreserving {a T : ℝ} (haT : a < T)
    (J : ℝ → (Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ] Lp ℂ 1 (volume.restrict (Ioo a T))))
    (h_one : J 1 = complexRLOp1D a T haT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    (h_cont : ContinuousOn J (Ioi 0))
    (hD' : ∀ α : ℝ, 0 < α → ∀ f : Lp ℂ 1 (volume.restrict (Ioo a T)),
      IsL1ComplexReal f → IsL1ComplexReal (J α f)) :
    ∀ α : ℝ, 0 < α → J α = complexRLOp1D a T haT α := by
  let μ := volume.restrict (Ioo a T)
  let R : ℝ → (Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) := fun α ↦ l1RealRestriction μ (J α)
  let resCLM : (Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) →L[ℝ] (Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) :=
    LinearMap.mkContinuous
      { toFun := l1RealRestriction μ
        map_add' := fun L₁ L₂ ↦ ContinuousLinearMap.ext fun g ↦ by
          simp [l1RealRestriction_apply]
        map_smul' := fun c L ↦ ContinuousLinearMap.ext fun g ↦ by
          simp [l1RealRestriction_apply] }
      (‖l1ComplexRe μ‖ * ‖l1RealToComplex μ‖) fun L ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ by
          change ‖l1RealRestriction μ L g‖ ≤ _
          rw [l1RealRestriction_apply]
          calc ‖l1ComplexRe μ (L (l1RealToComplex μ g))‖
              ≤ ‖l1ComplexRe μ‖ * ‖L (l1RealToComplex μ g)‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖l1ComplexRe μ‖ * (‖L‖ * (‖l1RealToComplex μ‖ * ‖g‖)) :=
                mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
                  (norm_nonneg _)
            _ = ‖l1ComplexRe μ‖ * ‖l1RealToComplex μ‖ * ‖L‖ * ‖g‖ := by ring
  have hR_eq : ∀ α : ℝ, 0 < α → R α = unitalRLOp1D a T haT α :=
    theorem_2_1_cartwrightMcMullen_real haT R
      (by dsimp [R]; rw [h_one, l1RealRestriction_complexRLOp1D])
      (fun α hα β hβ ↦ ContinuousLinearMap.ext fun g ↦ by
        simp only [R, ContinuousLinearMap.comp_apply]
        rw [h_add α hα β hβ, l1RealRestriction_apply, ContinuousLinearMap.comp_apply,
          (eq_complexify_of_preserves_real μ (J β) (hD' β hβ)).1 g, l1RealRestriction_apply,
          ← l1RealRestriction_apply])
      (resCLM.continuous.comp_continuousOn h_cont)
  intro α hα; ext f
  rw [(eq_complexify_of_preserves_real μ (J α) (hD' α hα)).2 f,
    show l1RealRestriction μ (J α) = R α from rfl, hR_eq α hα, complexRLOp1D_apply]

/-- **Theorem 2.2** of Cao Labora–Jornet (`arXiv:2604.00714v2`):
complex Cartwright–McMullen theorem (1978) on $L^1((a, T), \mathbb{C})$ under conditions
$1'$–$4'$ (with positivity preservation $4'$: `IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f)`),
deduced from condition $4''$ via Jordan decomposition of real-valued $L^1$ functions. -/
theorem theorem_2_2_cartwrightMcMullen_complex {a T : ℝ} (haT : a < T)
    (J : ℝ → (Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ] Lp ℂ 1 (volume.restrict (Ioo a T))))
    (h_one : J 1 = complexRLOp1D a T haT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    (h_cont : ContinuousOn J (Ioi 0))
    (hD : ∀ α : ℝ, 0 < α → ∀ f : Lp ℂ 1 (volume.restrict (Ioo a T)),
      IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f)) :
    ∀ α : ℝ, 0 < α → J α = complexRLOp1D a T haT α :=
  theorem_2_2_cartwrightMcMullen_complex_realPreserving haT J h_one h_add h_cont
    fun α hα _ hf ↦ preserves_real_of_preserves_nonneg _ (J α) (hD α hα) hf

/-- Joint non-vacuity witness showing that all hypotheses of
`remark_3_2_cartwrightMcMullen_several_Lp_box`, `corollary_5_6_L1_box`, `corollary_4_10_L1_Ioo`,
`theorem_2_1_cartwrightMcMullen_real`, and `theorem_2_2_cartwrightMcMullen_complex` hold jointly
on the canonical Riemann–Liouville operator families `multidimRLLp`, `unitalRLOp1D`, and
`complexRLOp1D` over non-degenerate bounded domains. -/
theorem boundedDomain_characterization_hypotheses_jointly_satisfied :
    ∃ (n : ℕ) (a T : Fin n → ℝ) (haT : ∀ j, a j < T j)
      (J_box : (Fin n → ℝ) →
        (Lp ℝ 1 (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ 1 (volume.restrict (openBox a T))))
      (J_real : ℝ →
        (Lp ℝ 1 (volume.restrict (Ioo 1 3)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 1 3))))
      (J_cplx : ℝ →
        (Lp ℂ 1 (volume.restrict (Ioo 1 3)) →L[ℂ] Lp ℂ 1 (volume.restrict (Ioo 1 3)))),
      1 ≤ n ∧
      (∀ i : Fin n,
        J_box (stdBasisVec i) =
          multidimRLLp haT ENNReal.one_ne_top (stdBasisVec i) (stdBasisVec_nonneg i)) ∧
      (∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J_box (α + β) = (J_box α).comp (J_box β)) ∧
      ContinuousOn J_box (posOrthant n) ∧
      (∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ : Fin n → ℝ ↦ J_box γ (contToLp haT 1 1)) α₀) ∧
      (J_real 1 = unitalRLOp1D 1 3 (by norm_num) 1) ∧
      (∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J_real (α + β) = (J_real α).comp (J_real β)) ∧
      ContinuousOn J_real (Ioi 0) ∧
      (J_cplx 1 = complexRLOp1D 1 3 (by norm_num) 1) ∧
      (∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J_cplx (α + β) = (J_cplx α).comp (J_cplx β)) ∧
      ContinuousOn J_cplx (Ioi 0) ∧
      (∀ α : ℝ, 0 < α → ∀ f : Lp ℂ 1 (volume.restrict (Ioo 1 3)),
        IsL1ComplexNonneg f → IsL1ComplexNonneg (J_cplx α f)) := by
  let a : Fin 2 → ℝ := ![1, 2]
  let T : Fin 2 → ℝ := ![3, 5]
  have haT : ∀ j : Fin 2, a j < T j := fun j ↦ by fin_cases j <;> norm_num [a, T]
  let J_box : (Fin 2 → ℝ) →
      (Lp ℝ 1 (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ 1 (volume.restrict (openBox a T))) :=
    fun α ↦ multidimRLLp haT ENNReal.one_ne_top (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _)
  refine ⟨2, a, T, haT, J_box, unitalRLOp1D 1 3 (by norm_num), complexRLOp1D 1 3 (by norm_num),
    by norm_num,
    fun i ↦ multidimRLLp_congr_order haT ENNReal.one_ne_top _ _
      (funext fun j ↦ max_eq_left (stdBasisVec_nonneg i j)),
    fun α hα β hβ ↦ by
      dsimp only [J_box]; rw [multidimRLLp_comp]
      refine multidimRLLp_congr_order haT ENNReal.one_ne_top _ _ (funext fun j ↦ ?_)
      have hαj := mem_nonnegOrthant_iff.mp hα j; have hβj := mem_nonnegOrthant_iff.mp hβ j
      simp [max_eq_left hαj, max_eq_left hβj, max_eq_left (add_nonneg hαj hβj)],
    continuousOn_multidimRLLp_posOrthant haT ENNReal.one_ne_top,
    ⟨onesVec 2, onesVec_mem_posOrthant 2,
      ((continuousOn_multidimRLLp_posOrthant haT ENNReal.one_ne_top).continuousAt
        ((isOpen_posOrthant 2).mem_nhds (onesVec_mem_posOrthant 2))).clm_apply continuousAt_const⟩,
    rfl, fun _ hα _ hβ ↦ unitalRLOp1D_add _ hα.le hβ.le,
    continuousOn_unitalRLOp1D 1 3 (by norm_num),
    rfl, fun _ hα _ hβ ↦ complexRLOp1D_add _ hα.le hβ.le,
    continuousOn_complexRLOp1D 1 3 (by norm_num),
    fun _ hα _ hf ↦ complexRLOp1D_preserves_nonneg _ hα.le hf⟩

end Papers.arxiv_2604_00714
