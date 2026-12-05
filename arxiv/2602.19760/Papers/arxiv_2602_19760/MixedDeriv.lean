module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erich Novak, Friedrich Pillichshammer,
   "Extreme $L_p$ discrepancy, numerical integration and the curse of dimensionality",
   arXiv:2602.19760, https://arxiv.org/abs/2602.19760. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19760.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fiber Operators and Mixed Partial Derivatives on $F_{d,q}$

Defines coordinate splitting (`spliceVec`), fiber integration boxes (`fiberCube`), the
measure-preserving involution `swapCoordPairs`, fiber operators $T_u$, and mixed partial
derivatives $Df$ from box representers $c \in L_q(\mathbb{D}_d)$ ($1 \le q \le \infty$).

## Main declarations

- `spliceVec`, `fiberCube`, `swapCoordPairs`, `fiberRegion`, `fiberOperator`, `mixedDerivFromRep`.
- `eLpNorm_fiberOperator_le`, `hasDerivAt_boxRepOperator_one`.
- `setIntegral_fiberCube_univ_mixedDerivFromRep`,
  `ae_eq_zero_of_setIntegral_fiberCube_univ_eq_zero`, `mixedDerivFromRep_ae_eq_of_eqOn`.

## Source correspondence

- `tractvscurse_v7.tex` (`arXiv:2602.19760`), Appendix A.
-/

public section

namespace Papers.arxiv_2602_19760

open MeasureTheory Set
open scoped ENNReal Topology

/-! ### Coordinate-splitting notation and fiber sets -/

/-- Coordinate-wise vector splice $(\boldsymbol{x}_u, \boldsymbol{y}_{u^c})$ taking $x_j$ for
$j \in u$ and $y_j$ for $j \notin u$. -/
def spliceVec {d : ℕ} (u : Finset (Fin d)) (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ if j ∈ u then x j else y j

/-- Coordinate evaluation of `spliceVec`. -/
@[simp] lemma spliceVec_apply {d : ℕ} (u : Finset (Fin d)) (x y : Fin d → ℝ) (j : Fin d) :
    spliceVec u x y j = if j ∈ u then x j else y j := by unfold spliceVec; rfl

/-- Splicing a vector with itself yields the same vector. -/
@[simp] lemma spliceVec_self {d : ℕ} (u : Finset (Fin d)) (x : Fin d → ℝ) :
    spliceVec u x x = x := by ext j; simp

/-- Splicing over the empty coordinate set returns the second vector. -/
@[simp] lemma spliceVec_empty {d : ℕ} (x y : Fin d → ℝ) :
    spliceVec ∅ x y = y := by ext j; simp

/-- Splicing over all coordinates returns the first vector. -/
@[simp] lemma spliceVec_univ {d : ℕ} (x y : Fin d → ℝ) :
    spliceVec Finset.univ x y = x := by ext j; simp

/-- Left idempotence of `spliceVec` on the same coordinate set. -/
lemma spliceVec_spliceVec_left {d : ℕ} (u : Finset (Fin d)) (x y z : Fin d → ℝ) :
    spliceVec u (spliceVec u x y) z = spliceVec u x z := by
  ext j; by_cases hj : j ∈ u <;> simp [hj]

/-- Right idempotence of `spliceVec` on the same coordinate set. -/
lemma spliceVec_spliceVec_right {d : ℕ} (u : Finset (Fin d)) (x y z : Fin d → ℝ) :
    spliceVec u x (spliceVec u y z) = spliceVec u x z := by
  ext j; by_cases hj : j ∈ u <;> simp [hj]

/-- Splicing over the complement swaps the two argument vectors. -/
lemma spliceVec_compl {d : ℕ} (u : Finset (Fin d)) (x y : Fin d → ℝ) :
    spliceVec uᶜ x y = spliceVec u y x := by
  ext j; by_cases hj : j ∈ u <;> simp [hj]

/-- Splicing two points in $[0,1]^d$ yields a point in $[0,1]^d$. -/
lemma spliceVec_mem_unitCube {d : ℕ} (u : Finset (Fin d)) {x y : Fin d → ℝ}
    (hx : x ∈ QMC.unitCube d) (hy : y ∈ QMC.unitCube d) :
    spliceVec u x y ∈ QMC.unitCube d := by
  rw [QMC.unitCube_def] at hx hy ⊢; intro j _
  by_cases hj : j ∈ u <;> simp [hj, hx j (mem_univ j), hy j (mem_univ j)]

/-- `spliceVec u` is jointly continuous in its two vector arguments. -/
lemma continuous_spliceVec {d : ℕ} (u : Finset (Fin d)) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ spliceVec u p.1 p.2) :=
  continuous_pi fun j ↦ by
    by_cases hj : j ∈ u <;> (simp only [spliceVec_apply, hj, ↓reduceIte]; fun_prop)

/-- Fiber integration box $B_u(\boldsymbol{x}) = \prod_{j=1}^d B_j$ with $B_j = [0, x_j]$ for
$j \in u$ and $B_j = [x_j, 1]$ for $j \notin u$. -/
def fiberCube {d : ℕ} (u : Finset (Fin d)) (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {z | ∀ j, if j ∈ u then z j ∈ Icc 0 (x j) else z j ∈ Icc (x j) 1}

/-- Membership characterization for `fiberCube`. -/
@[simp] lemma mem_fiberCube {d : ℕ} {u : Finset (Fin d)} {x z : Fin d → ℝ} :
    z ∈ fiberCube u x ↔ ∀ j, if j ∈ u then z j ∈ Icc 0 (x j) else z j ∈ Icc (x j) 1 := by
  unfold fiberCube; rfl

/-- `fiberCube u x` is measurable. -/
lemma measurableSet_fiberCube {d : ℕ} (u : Finset (Fin d)) (x : Fin d → ℝ) :
    MeasurableSet (fiberCube u x) := by
  rw [show fiberCube u x = ⋂ j : Fin d, {z : Fin d → ℝ |
      if j ∈ u then z j ∈ Icc 0 (x j) else z j ∈ Icc (x j) 1} from by ext z; simp]
  exact MeasurableSet.iInter fun j ↦ by
    by_cases hj : j ∈ u <;> simp only [hj, ↓reduceIte] <;>
      exact measurableSet_Icc.preimage (measurable_pi_apply j)

/-- For $x \in [0,1]^d$, the fiber box $B_u(\boldsymbol{x})$ is a subset of $[0,1]^d$. -/
lemma fiberCube_subset_unitCube {d : ℕ} (u : Finset (Fin d)) {x : Fin d → ℝ}
    (hx : x ∈ QMC.unitCube d) : fiberCube u x ⊆ QMC.unitCube d := by
  rw [QMC.unitCube_def] at hx ⊢; intro z hz j _
  have hxj := hx j (mem_univ j); have hzj := hz j; simp only [mem_Icc] at hxj
  by_cases hj : j ∈ u <;> simp only [hj, ↓reduceIte, mem_Icc] at hzj ⊢ <;> constructor <;> linarith

/-- For $x \in [0,1]^d$, the fiber box $B_u(\boldsymbol{x})$ has Lebesgue measure at most $1$. -/
lemma volume_fiberCube_le_one {d : ℕ} (u : Finset (Fin d)) {x : Fin d → ℝ}
    (hx : x ∈ QMC.unitCube d) : (volume : Measure (Fin d → ℝ)) (fiberCube u x) ≤ 1 :=
  le_trans (measure_mono (fiberCube_subset_unitCube u hx)) (by simp [QMC.volume_unitCube])

/-- Characterization of simplex membership for spliced coordinate pairs. -/
lemma spliceVec_mem_simplexDomain_iff {d : ℕ} (u : Finset (Fin d)) {x : Fin d → ℝ}
    (hx : x ∈ QMC.unitCube d) (z : Fin d → ℝ) :
    (spliceVec u z x, spliceVec u x z) ∈ simplexDomain d ↔ z ∈ fiberCube u x := by
  rw [QMC.unitCube_def] at hx
  simp only [mem_simplexDomain, QMC.unitCube_def, mem_pi, mem_univ, forall_true_left,
    spliceVec_apply, mem_fiberCube, mem_Icc]
  refine ⟨fun ⟨hzx1, hzx2, hle⟩ j ↦ ?_, fun hz ↦ ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩⟩ <;>
    (have hxj := hx j (mem_univ j); simp only [mem_Icc] at hxj)
  · have h1 := hzx1 j; have h2 := hzx2 j; have h3 := hle j
    by_cases hj : j ∈ u <;>
      simp only [hj, ↓reduceIte] at h1 h2 h3 ⊢ <;> constructor <;> linarith
  all_goals have hzj := hz j; by_cases hj : j ∈ u <;> simp only [hj, ↓reduceIte] at hzj ⊢ <;>
    first | constructor <;> linarith | linarith

/-! ### Measure-preserving coordinate-swap involution -/

/-- Measurable involution swapping coordinates outside $u$ between two $d$-vectors. -/
def swapCoordPairs {d : ℕ} (u : Finset (Fin d)) :
    (Fin d → ℝ) × (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) × (Fin d → ℝ) where
  toFun p := (spliceVec u p.1 p.2, spliceVec u p.2 p.1)
  invFun p := (spliceVec u p.1 p.2, spliceVec u p.2 p.1)
  left_inv p := by ext j <;> by_cases hj : j ∈ u <;> simp [hj]
  right_inv p := by ext j <;> by_cases hj : j ∈ u <;> simp [hj]
  measurable_toFun := (continuous_spliceVec u).measurable.prodMk
    ((continuous_spliceVec u).comp continuous_swap).measurable
  measurable_invFun := (continuous_spliceVec u).measurable.prodMk
    ((continuous_spliceVec u).comp continuous_swap).measurable

/-- Evaluation lemma for `swapCoordPairs`. -/
@[simp] lemma swapCoordPairs_apply {d : ℕ} (u : Finset (Fin d))
    (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    swapCoordPairs u p = (spliceVec u p.1 p.2, spliceVec u p.2 p.1) := by
  unfold swapCoordPairs; rfl

private def prodRearrange (α β γ δ : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] : (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) :=
  MeasurableEquiv.prodAssoc.trans (((MeasurableEquiv.refl α).prodCongr
    (MeasurableEquiv.prodAssoc.symm.trans ((MeasurableEquiv.prodComm.prodCongr
      (MeasurableEquiv.refl δ)).trans MeasurableEquiv.prodAssoc))).trans
    MeasurableEquiv.prodAssoc.symm)

/-- `swapCoordPairs u` preserves Lebesgue measure on $\mathbb{R}^d \times \mathbb{R}^d$. -/
lemma measurePreserving_swapCoordPairs :
    ∀ {d : ℕ} (u : Finset (Fin d)), MeasurePreserving (swapCoordPairs u) volume volume
  | 0, u => by
    rw [show (swapCoordPairs u : (Fin 0 → ℝ) × (Fin 0 → ℝ) → _) = id by
      ext p j <;> exact Fin.elim0 j]
    exact MeasurePreserving.id volume
  | d + 1, u => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    let e2 := (e.prodCongr e).trans (prodRearrange ℝ (Fin d → ℝ) ℝ (Fin d → ℝ))
    have he2 : MeasurePreserving e2 volume ((volume.prod volume).prod (volume.prod volume)) :=
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).prod
        (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0)).trans <|
      (measurePreserving_prodAssoc volume volume (volume.prod volume)).trans <|
        ((MeasurePreserving.id volume).prod
          ((measurePreserving_prodAssoc volume volume volume).symm.trans
            ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).trans
              (measurePreserving_prodAssoc volume volume volume)))).trans
          (measurePreserving_prodAssoc volume volume (volume.prod volume)).symm
    let u' : Finset (Fin d) := u.preimage Fin.succ (Fin.succ_injective d).injOn
    let f0 : ℝ × ℝ → ℝ × ℝ := if (0 : Fin (d + 1)) ∈ u then id else Prod.swap
    have hf0 : MeasurePreserving f0 (volume.prod volume) (volume.prod volume) := by
      dsimp only [f0]; split_ifs; exacts [MeasurePreserving.id _, Measure.measurePreserving_swap]
    have hcomp : (swapCoordPairs u : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) → _) =
        e2.symm ∘ Prod.map f0 (swapCoordPairs u') ∘ e2 := by
      ext p i <;> refine Fin.cases ?_ (fun j ↦ ?_) i <;>
        (dsimp only [Function.comp_apply, e2, e, f0, u', swapCoordPairs, prodRearrange,
          MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr,
          MeasurableEquiv.symm, MeasurableEquiv.prodAssoc, MeasurableEquiv.prodComm,
          MeasurableEquiv.refl, Prod.map_apply, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
         by_cases h0 : (0 : Fin (d + 1)) ∈ u <;> simp [h0, MeasurableEquiv.piFinSuccAbove_apply,
           MeasurableEquiv.piFinSuccAbove_symm_apply] <;> rfl)
    rw [hcomp]; exact he2.symm.comp ((hf0.prod (measurePreserving_swapCoordPairs u')).comp he2)

/-- Fiber region $\{(\boldsymbol{z}, \boldsymbol{x}) : \boldsymbol{x} \in [0,1]^d,\,
\boldsymbol{z} \in B_u(\boldsymbol{x})\}$. -/
def fiberRegion {d : ℕ} (u : Finset (Fin d)) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  {p | p.2 ∈ QMC.unitCube d ∧ p.1 ∈ fiberCube u p.2}

/-- Unapplied definition lemma for `fiberRegion`. -/
lemma fiberRegion_def {d : ℕ} (u : Finset (Fin d)) :
    fiberRegion u = {p | p.2 ∈ QMC.unitCube d ∧ p.1 ∈ fiberCube u p.2} := by
  unfold fiberRegion; rfl

/-- Membership characterization for `fiberRegion`. -/
@[simp] lemma mem_fiberRegion {d : ℕ} {u : Finset (Fin d)}
    {p : (Fin d → ℝ) × (Fin d → ℝ)} :
    p ∈ fiberRegion u ↔ p.2 ∈ QMC.unitCube d ∧ p.1 ∈ fiberCube u p.2 := by
  unfold fiberRegion; rfl

/-- `fiberRegion u` is contained in $[0,1]^d \times [0,1]^d$. -/
lemma fiberRegion_subset_prod {d : ℕ} (u : Finset (Fin d)) :
    fiberRegion u ⊆ QMC.unitCube d ×ˢ QMC.unitCube d :=
  fun _ hp ↦ ⟨fiberCube_subset_unitCube u hp.1 hp.2, hp.1⟩

/-- The preimage of $\mathbb{D}_d$ under `swapCoordPairs u` is `fiberRegion u`. -/
lemma preimage_swapCoordPairs_simplexDomain {d : ℕ} (u : Finset (Fin d)) :
    (swapCoordPairs u) ⁻¹' (simplexDomain d) = fiberRegion u := by
  ext p; simp only [mem_preimage, swapCoordPairs_apply, mem_fiberRegion]
  refine ⟨fun h ↦ ?_, fun ⟨hp2, hp1⟩ ↦ (spliceVec_mem_simplexDomain_iff u hp2 p.1).2 hp1⟩
  have hp2 : p.2 ∈ QMC.unitCube d := fun j _ ↦ by
    by_cases hj : j ∈ u
    · simpa [hj] using h.2.1 j (mem_univ j)
    · simpa [hj] using h.1 j (mem_univ j)
  exact ⟨hp2, (spliceVec_mem_simplexDomain_iff u hp2 p.1).1 h⟩

/-- `fiberRegion u` is measurable. -/
lemma measurableSet_fiberRegion {d : ℕ} (u : Finset (Fin d)) :
    MeasurableSet (fiberRegion u) := by
  rw [← preimage_swapCoordPairs_simplexDomain u]
  exact (measurableSet_simplexDomain d).preimage (swapCoordPairs u).measurable

private lemma indicator_fiberRegion_apply {d : ℕ} {α : Type*} [Zero α] (u : Finset (Fin d))
    (G : (Fin d → ℝ) × (Fin d → ℝ) → α) {x : Fin d → ℝ} (hx : x ∈ QMC.unitCube d) :
    (fun z ↦ (fiberRegion u).indicator G (z, x)) =
      (fiberCube u x).indicator (fun z ↦ G (z, x)) := by
  ext z; by_cases hz : z ∈ fiberCube u x
  · simp [show (z, x) ∈ fiberRegion u from ⟨hx, hz⟩, hz]
  · simp [show (z, x) ∉ fiberRegion u from fun h ↦ hz h.2, hz]

private lemma integrable_indicator_fiberRegion_comp {d : ℕ} (u : Finset (Fin d))
    {F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hF : IntegrableOn F (simplexDomain d) volume) :
    Integrable ((fiberRegion u).indicator (F ∘ swapCoordPairs u)) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  refine IntegrableOn.integrable_indicator ?_ (measurableSet_fiberRegion u)
  rw [← preimage_swapCoordPairs_simplexDomain u]
  exact ((measurePreserving_swapCoordPairs u).integrableOn_comp_preimage
    (swapCoordPairs u).measurableEmbedding).2 hF

private lemma integrableOn_fiber_outer {d : ℕ} (u : Finset (Fin d))
    {F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hF : IntegrableOn F (simplexDomain d) volume) :
    IntegrableOn (fun x ↦ ∫ z in fiberCube u x, F (spliceVec u z x, spliceVec u x z))
      (QMC.unitCube d) volume := by
  refine ((integrable_indicator_fiberRegion_comp u hF).swap.integral_prod_left.integrableOn
    (s := QMC.unitCube d)).congr
    (ae_restrict_of_forall_mem (QMC.measurableSet_unitCube d) fun x hx ↦ ?_)
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  rw [indicator_fiberRegion_apply u (F ∘ swapCoordPairs u) hx,
    integral_indicator (measurableSet_fiberCube u x)]; rfl

/-- Fubini change of variables between $\int_{[0,1]^d} \int_{B_u(\boldsymbol{x})} \cdots$ and
$\int_{\mathbb{D}_d} \cdots$. -/
lemma setIntegral_unitCube_fiberCube {d : ℕ} (u : Finset (Fin d))
    {F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hF : IntegrableOn F (simplexDomain d) volume) :
    ∫ x in QMC.unitCube d, ∫ z in fiberCube u x, F (spliceVec u z x, spliceVec u x z) =
      ∫ w in simplexDomain d, F w := by
  have hF_emb := (measurePreserving_swapCoordPairs u).setIntegral_preimage_emb
    (swapCoordPairs u).measurableEmbedding F (simplexDomain d)
  rw [preimage_swapCoordPairs_simplexDomain u] at hF_emb
  rw [← hF_emb, ← integral_indicator (measurableSet_fiberRegion u), Measure.volume_eq_prod,
    show (fun w ↦ F (swapCoordPairs u w)) = F ∘ swapCoordPairs u from rfl,
    integral_prod_symm _ (integrable_indicator_fiberRegion_comp u hF)]
  rw [show (fun x : Fin d → ℝ ↦ ∫ z : Fin d → ℝ,
        (fiberRegion u).indicator (F ∘ swapCoordPairs u) (z, x)) =
      (QMC.unitCube d).indicator (fun x : Fin d → ℝ ↦ ∫ z : Fin d → ℝ,
        (fiberRegion u).indicator (F ∘ swapCoordPairs u) (z, x)) from funext fun x ↦ by
    by_cases hx : x ∈ QMC.unitCube d
    · simp [hx]
    · simp [hx, show ∀ z, (z, x) ∉ fiberRegion u from fun z h ↦ hx h.1],
    integral_indicator (QMC.measurableSet_unitCube d)]
  refine setIntegral_congr_fun (QMC.measurableSet_unitCube d) fun x hx ↦ ?_
  rw [indicator_fiberRegion_apply u (F ∘ swapCoordPairs u) hx,
    integral_indicator (measurableSet_fiberCube u x)]; rfl

/-! ### Fiber operators $T_u$, mixed derivative $Df$, and $L_q$ boundedness -/

/-- Fiber integral operator $(T_u c)(\boldsymbol{x}) =
\int_{B_u(\boldsymbol{x})} c((\boldsymbol{a}_u,\boldsymbol{x}_{u^c}),
(\boldsymbol{x}_u,\boldsymbol{b}_{u^c})) \, d(\boldsymbol{a}_u,\boldsymbol{b}_{u^c})$. -/
noncomputable def fiberOperator {d : ℕ} (u : Finset (Fin d))
    (c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ z in fiberCube u x, c (spliceVec u z x, spliceVec u x z)

/-- Unapplied definition lemma for `fiberOperator`. -/
lemma fiberOperator_def {d : ℕ} (u : Finset (Fin d))
    (c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    fiberOperator u c x = ∫ z in fiberCube u x, c (spliceVec u z x, spliceVec u x z) := by
  unfold fiberOperator; rfl

/-- Mixed partial derivative $Df(\boldsymbol{x}) =
\sum_{u \subseteq [d]} (-1)^{|u|} (T_u c)(\boldsymbol{x})$
computed from a representer $c$ of $f = T_d c$. -/
noncomputable def mixedDerivFromRep (d : ℕ) (c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card * fiberOperator u c x

/-- Unapplied definition lemma for `mixedDerivFromRep`. -/
lemma mixedDerivFromRep_def (d : ℕ) (c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    mixedDerivFromRep d c x =
      ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card * fiberOperator u c x := by
  unfold mixedDerivFromRep; rfl

private lemma aeStronglyMeasurable_fiberOperator {d : ℕ} (u : Finset (Fin d))
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : IntegrableOn c (simplexDomain d) volume) :
    AEStronglyMeasurable (fiberOperator u c) (volume.restrict (QMC.unitCube d)) := by
  have h1 := (integrable_indicator_fiberRegion_comp u hc).swap.integral_prod_left
  refine h1.aestronglyMeasurable.restrict.congr
    (ae_restrict_of_forall_mem (QMC.measurableSet_unitCube d) fun x hx ↦ ?_)
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  rw [indicator_fiberRegion_apply u (c ∘ swapCoordPairs u) hx,
    integral_indicator (measurableSet_fiberCube u x), fiberOperator_def]; rfl

private lemma ae_integrableOn_fiberCube {d : ℕ} (u : Finset (Fin d))
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc1 : IntegrableOn c (simplexDomain d) volume) :
    ∀ᵐ x ∂(volume.restrict (QMC.unitCube d)),
      IntegrableOn (fun z ↦ c (spliceVec u z x, spliceVec u x z)) (fiberCube u x) volume := by
  filter_upwards [ae_restrict_of_ae (integrable_indicator_fiberRegion_comp u hc1).prod_left_ae,
    ae_restrict_mem (QMC.measurableSet_unitCube d)] with x hx hx_mem
  rwa [indicator_fiberRegion_apply u (c ∘ swapCoordPairs u) hx_mem,
    integrable_indicator_iff (measurableSet_fiberCube u x)] at hx

private lemma volume_fiberCube_lt_top {d : ℕ} (u : Finset (Fin d))
    {x : Fin d → ℝ} (hx : x ∈ QMC.unitCube d) : volume (fiberCube u x) < ⊤ :=
  (volume_fiberCube_le_one u hx).trans_lt ENNReal.one_lt_top

private lemma ae_fiber_zero_of_setIntegral_zero {d : ℕ} (u : Finset (Fin d))
    {F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hF : IntegrableOn F (simplexDomain d) volume)
    (hF_nn : ∀ w, 0 ≤ F w) (hF0 : ∫ w in simplexDomain d, F w = 0) :
    ∀ᵐ x ∂(volume.restrict (QMC.unitCube d)),
      ∀ᵐ z ∂(volume.restrict (fiberCube u x)), F (spliceVec u z x, spliceVec u x z) = 0 := by
  have hae_outer := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem (QMC.measurableSet_unitCube d) fun x _ ↦
      setIntegral_nonneg (measurableSet_fiberCube u x) fun _ _ ↦ hF_nn _)
    (integrableOn_fiber_outer u hF)).1 ((setIntegral_unitCube_fiberCube u hF).trans hF0)
  filter_upwards [hae_outer, ae_integrableOn_fiberCube u hF] with x hx0 hint_x
  exact (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ hF_nn _) hint_x).1 hx0

private lemma ofReal_setIntegral_norm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {f : α → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ r) s μ) :
    ENNReal.ofReal (∫ x in s, ‖f x‖ ^ r ∂μ) = ∫⁻ x in s, ‖f x‖ₑ ^ r ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hf
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r)]
  exact setLIntegral_congr_fun hs fun x _ ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0]

private lemma eLpNorm_fiberOperator_le_ennreal {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (u : Finset (Fin d)) {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hc : MemLp c q (volume.restrict (simplexDomain d))) :
    eLpNorm (fiberOperator u c) q (volume.restrict (QMC.unitCube d)) ≤
      eLpNorm c q (volume.restrict (simplexDomain d)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hc1 := memLp_one_iff_integrable.1 (hc.mono_exponent hq)
  let c' := hc.aestronglyMeasurable.mk c
  have hc'_meas : Measurable c' := hc.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hcc' : c =ᵐ[volume.restrict (simplexDomain d)] c' := hc.aestronglyMeasurable.ae_eq_mk
  have hfiber_congr :
      fiberOperator u c =ᵐ[volume.restrict (QMC.unitCube d)] fiberOperator u c' := by
    have h1 : IntegrableOn (fun w ↦ ‖c w - c' w‖) (simplexDomain d) volume :=
      integrableOn_zero.congr_fun_ae (hcc'.mono fun w hw ↦ by simp [hw])
    filter_upwards [ae_fiber_zero_of_setIntegral_zero u h1 (fun _ ↦ norm_nonneg _)
      (integral_eq_zero_of_ae (hcc'.mono fun w hw ↦ by simp [hw]))] with x hx
    exact integral_congr_ae (hx.mono fun z hz ↦ sub_eq_zero.1 (norm_eq_zero.1 hz))
  have hmeas_fib : AEStronglyMeasurable (fiberOperator u c') (volume.restrict (QMC.unitCube d)) :=
    (aeStronglyMeasurable_fiberOperator u hc1).congr hfiber_congr
  rw [eLpNorm_congr_ae hfiber_congr, eLpNorm_congr_ae hcc']
  by_cases htop : q = ⊤
  · subst htop; set M := (eLpNorm c' ⊤ (volume.restrict (simplexDomain d))).toReal
    have hc'_mem := hc.ae_eq hcc'
    have hM_eq : ENNReal.ofReal M = eLpNorm c' ⊤ (volume.restrict (simplexDomain d)) :=
      ENNReal.ofReal_toReal hc'_mem.eLpNorm_lt_top.ne
    have hc'_bd : ∀ᵐ w ∂(volume.restrict (simplexDomain d)), ‖c' w‖ ≤ M :=
      (ae_le_eLpNormEssSup (f := c') (μ := volume.restrict (simplexDomain d))).mono fun w hw ↦ by
        have hw' : ‖c' w‖ₑ ≤ ENNReal.ofReal M :=
          hw.trans_eq ((eLpNorm_exponent_top hc'_mem.aestronglyMeasurable).symm.trans hM_eq.symm)
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hw'
        simpa [Real.norm_eq_abs] using hw'
    have hbad_ae0 : (fun w ↦ max (‖c' w‖ - M) 0) =ᵐ[volume.restrict (simplexDomain d)] 0 :=
      hc'_bd.mono fun w hw ↦ max_eq_right (sub_nonpos.2 hw)
    rw [← hM_eq, eLpNorm_exponent_top hmeas_fib]; refine essSup_le_of_ae_le (ENNReal.ofReal M) ?_
    filter_upwards [ae_fiber_zero_of_setIntegral_zero u
      (integrableOn_zero.congr_fun_ae hbad_ae0.symm) (fun _ ↦ le_max_right _ _)
      (integral_eq_zero_of_ae hbad_ae0),
      ae_restrict_mem (QMC.measurableSet_unitCube d)] with x hx0 hx_mem
    have hae_z : ∀ᵐ z ∂(volume.restrict (fiberCube u x)),
        ‖c' (spliceVec u z x, spliceVec u x z)‖ ≤ M :=
      hx0.mono fun z hz ↦ sub_nonpos.1 ((le_max_left _ 0).trans_eq hz)
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, fiberOperator_def]
    have hfin_c := integrableOn_const (hs := (volume_fiberCube_lt_top u hx_mem).ne) (C := M)
    calc ‖∫ z in fiberCube u x, c' (spliceVec u z x, spliceVec u x z)‖
        ≤ ∫ z in fiberCube u x, ‖c' (spliceVec u z x, spliceVec u x z)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in fiberCube u x, M := integral_mono_ae
          ⟨(hc'_meas.comp ((swapCoordPairs u).measurable.comp
            measurable_prodMk_right)).norm.aestronglyMeasurable,
          hfin_c.hasFiniteIntegral.mono' (hae_z.mono fun z hz ↦ by
            simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hz)⟩ hfin_c hae_z
      _ ≤ M := by
          simpa [Measure.real_def] using mul_le_of_le_one_left ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top (volume_fiberCube_le_one u hx_mem))
  · set r := q.toReal; have hr1 : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono htop hq
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 htop hmeas_fib,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 htop hc'_meas.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    by_cases hc'_top : ∫⁻ w in simplexDomain d, ‖c' w‖ₑ ^ r = ⊤
    · rw [hc'_top]; exact le_top
    have hcr_int : IntegrableOn (fun w ↦ ‖c' w‖ ^ r) (simplexDomain d) volume :=
      ⟨(hc'_meas.norm.pow_const r).aestronglyMeasurable, by
        rw [HasFiniteIntegral, show (fun w ↦ ‖‖c' w‖ ^ r‖ₑ) = (fun w ↦ ‖c' w‖ₑ ^ r) from by
          ext w; rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm]]
        exact Ne.lt_top hc'_top⟩
    have hc_fib := ae_integrableOn_fiberCube u hcr_int
    have hae_le : ∀ᵐ x ∂(volume.restrict (QMC.unitCube d)),
        ‖fiberOperator u c' x‖ₑ ^ r ≤ ∫⁻ z in fiberCube u x,
          ‖c' (spliceVec u z x, spliceVec u x z)‖ₑ ^ r := by
      filter_upwards [hc_fib, ae_restrict_mem (QMC.measurableSet_unitCube d)] with x hint_r hx
      let g : (Fin d → ℝ) → ℝ := fun z ↦ ‖c' (spliceVec u z x, spliceVec u x z)‖
      set v := (volume (fiberCube u x)).toReal
      have hv_le : v ≤ 1 := by
        simpa [v] using ENNReal.toReal_mono ENNReal.one_ne_top (volume_fiberCube_le_one u hx)
      by_cases hv0 : v = 0
      · have hvol0 : volume (fiberCube u x) = 0 :=
          (ENNReal.toReal_eq_zero_iff _).1 hv0 |>.resolve_right (volume_fiberCube_lt_top u hx).ne
        simp [fiberOperator_def, Measure.restrict_eq_zero.2 hvol0, ENNReal.zero_rpow_of_pos hr0]
      · have hv_pos : 0 < v := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv0)
        have hint_1 : IntegrableOn g (fiberCube u x) volume := by
          refine ((integrableOn_const (hs := (volume_fiberCube_lt_top u hx).ne) (C := 1)).add
            hint_r).mono' ((hc'_meas.comp ((swapCoordPairs u).measurable.comp
              measurable_prodMk_right)).norm.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; dsimp only [Pi.add_apply]
          rcases le_or_gt (g z) 1 with hle1 | hgt1
          · linarith [Real.rpow_nonneg (norm_nonneg (c' (spliceVec u z x, spliceVec u x z))) r]
          · linarith [show g z ≤ g z ^ r by
              simpa using Real.rpow_le_rpow_of_exponent_le hgt1.le hr1]
        let μx := (ENNReal.ofReal v)⁻¹ • volume.restrict (fiberCube u x)
        have : IsProbabilityMeasure μx := ⟨by
          simp only [μx, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
          rw [← ENNReal.ofReal_toReal (volume_fiberCube_lt_top u hx).ne,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hv_pos).ne' ENNReal.ofReal_ne_top]⟩
        have hinv := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hv_pos).ne'
        have hjensen := (convexOn_rpow hr1).map_integral_le
          (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr hr0.le)) isClosed_Ici
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint_1.smul_measure hinv) (hint_r.smul_measure hinv)
        simp only [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hv_pos.le,
          smul_eq_mul] at hjensen
        have hpow_le : ‖fiberOperator u c' x‖ ^ r ≤ ∫ z in fiberCube u x, g z ^ r := by
          have hint_g : 0 ≤ ∫ z in fiberCube u x, g z :=
            setIntegral_nonneg (measurableSet_fiberCube u x) fun _ _ ↦ norm_nonneg _
          calc ‖fiberOperator u c' x‖ ^ r
              ≤ (∫ z in fiberCube u x, g z) ^ r := Real.rpow_le_rpow (norm_nonneg _)
                  (by rw [fiberOperator_def]; exact norm_integral_le_integral_norm _) hr0.le
            _ = v ^ r * (v⁻¹ * ∫ z in fiberCube u x, g z) ^ r := by
                rw [← Real.mul_rpow hv_pos.le (mul_nonneg (inv_nonneg.2 hv_pos.le) hint_g),
                  ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
            _ ≤ v ^ r * (v⁻¹ * ∫ z in fiberCube u x, g z ^ r) :=
                mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hv_pos.le r)
            _ = v ^ (r - 1) * ∫ z in fiberCube u x, g z ^ r := by
                rw [← mul_assoc, Real.rpow_sub hv_pos, Real.rpow_one, div_eq_mul_inv]
            _ ≤ ∫ z in fiberCube u x, g z ^ r := by
                simpa using mul_le_mul_of_nonneg_right
                  (Real.rpow_le_one hv_pos.le hv_le (sub_nonneg.2 hr1)) (setIntegral_nonneg
                    (measurableSet_fiberCube u x) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
        exact (ENNReal.ofReal_le_ofReal hpow_le).trans_eq
          (ofReal_setIntegral_norm_rpow (measurableSet_fiberCube u x) hr0.le hint_r)
    refine (lintegral_mono_ae hae_le).trans_eq ?_
    rw [lintegral_congr_ae (hc_fib.mono fun x hx_int ↦
        (ofReal_setIntegral_norm_rpow (measurableSet_fiberCube u x) hr0.le hx_int).symm),
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_fiber_outer u hcr_int)
        (ae_restrict_of_forall_mem (QMC.measurableSet_unitCube d) fun _ _ ↦
          setIntegral_nonneg (measurableSet_fiberCube u _) fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) r),
      setIntegral_unitCube_fiberCube u hcr_int,
      ofReal_setIntegral_norm_rpow (measurableSet_simplexDomain d) hr0.le hcr_int]

/-- For $c \in L_q(\mathbb{D}_d)$ ($1 \le q$), `fiberOperator u c` is in $L_q([0,1]^d)$. -/
lemma memLp_fiberOperator {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (u : Finset (Fin d))
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c q (volume.restrict (simplexDomain d))) :
    MemLp (fiberOperator u c) q (volume.restrict (QMC.unitCube d)) :=
  memLp_iff.2 ((eLpNorm_fiberOperator_le_ennreal hq u hc).trans_lt hc.eLpNorm_lt_top)

/-- Each fiber operator $T_u : L_q(\mathbb{D}_d) \to L_q([0,1]^d)$ is bounded with
operator norm at most $1$ (Appendix A). -/
theorem eLpNorm_fiberOperator_le {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (u : Finset (Fin d))
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c q (volume.restrict (simplexDomain d))) :
    (eLpNorm (fiberOperator u c) q (volume.restrict (QMC.unitCube d))).toReal ≤
      (eLpNorm c q (volume.restrict (simplexDomain d))).toReal :=
  ENNReal.toReal_mono hc.eLpNorm_lt_top.ne (eLpNorm_fiberOperator_le_ennreal hq u hc)

/-- A signed sum $\sum_{u \subseteq [d]} (-1)^{k(u)} F_u$ of $L_q$-functions is in $L_q$. -/
lemma memLp_signed_sum {d : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} (k : Finset (Fin d) → ℕ) {F : Finset (Fin d) → α → ℝ} (hF : ∀ u, MemLp (F u) q μ) :
    MemLp (∑ u : Finset (Fin d), ((-1 : ℝ) ^ k u) • F u) q μ :=
  memLp_finsetSum' Finset.univ fun u _ ↦ (hF u).const_smul _

/-- Triangle-inequality $L_q$ bound $2^d B$ for a signed sum over $u \subseteq [d]$. -/
lemma eLpNorm_signed_sum_le {d : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (k : Finset (Fin d) → ℕ) {F : Finset (Fin d) → α → ℝ}
    (hF : ∀ u, MemLp (F u) q μ) {B : ℝ} (hB : ∀ u, (eLpNorm (F u) q μ).toReal ≤ B) :
    (eLpNorm (∑ u : Finset (Fin d), ((-1 : ℝ) ^ k u) • F u) q μ).toReal ≤ (2 : ℝ) ^ d * B := by
  have hfin : ∑ u : Finset (Fin d), eLpNorm (((-1 : ℝ) ^ k u) • F u) q μ ≠ ⊤ :=
    ne_of_lt (ENNReal.sum_lt_top.2 fun u _ ↦ ((hF u).const_smul _).eLpNorm_lt_top)
  calc (eLpNorm (∑ u : Finset (Fin d), ((-1 : ℝ) ^ k u) • F u) q μ).toReal
      ≤ (∑ u : Finset (Fin d), eLpNorm (((-1 : ℝ) ^ k u) • F u) q μ).toReal :=
        ENNReal.toReal_mono hfin (eLpNorm_sum_le hq)
    _ = ∑ u : Finset (Fin d), (eLpNorm (((-1 : ℝ) ^ k u) • F u) q μ).toReal :=
        ENNReal.toReal_sum fun u _ ↦ ((hF u).const_smul _).eLpNorm_lt_top.ne
    _ = ∑ u : Finset (Fin d), (eLpNorm (F u) q μ).toReal :=
        Finset.sum_congr rfl fun u _ ↦ by rw [eLpNorm_const_smul, ENNReal.toReal_mul]; simp
    _ ≤ ∑ _ : Finset (Fin d), B := Finset.sum_le_sum fun u _ ↦ hB u
    _ = (2 : ℝ) ^ d * B := by simp [Finset.card_univ, Fintype.card_fin]

/-- For $c \in L_q(\mathbb{D}_d)$ ($1 \le q$), `mixedDerivFromRep d c` is in $L_q([0,1]^d)$. -/
lemma memLp_mixedDerivFromRep {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c q (volume.restrict (simplexDomain d))) :
    MemLp (mixedDerivFromRep d c) q (volume.restrict (QMC.unitCube d)) :=
  (show mixedDerivFromRep d c = ∑ u : Finset (Fin d), ((-1 : ℝ) ^ u.card) • fiberOperator u c
    from funext fun _ ↦ by simp [mixedDerivFromRep_def, smul_eq_mul]) ▸
    memLp_signed_sum (fun u ↦ u.card) fun u ↦ memLp_fiberOperator hq u hc

/-- $L_q$-bound $\|Df\|_{L_q([0,1]^d)} \le 2^d \|c\|_{L_q(\mathbb{D}_d)}$ for
`mixedDerivFromRep`. -/
lemma eLpNorm_mixedDerivFromRep_le {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c q (volume.restrict (simplexDomain d))) :
    (eLpNorm (mixedDerivFromRep d c) q (volume.restrict (QMC.unitCube d))).toReal ≤
      (2 : ℝ) ^ d * (eLpNorm c q (volume.restrict (simplexDomain d))).toReal :=
  (show mixedDerivFromRep d c = ∑ u : Finset (Fin d), ((-1 : ℝ) ^ u.card) • fiberOperator u c
    from funext fun _ ↦ by simp [mixedDerivFromRep_def, smul_eq_mul]) ▸
    eLpNorm_signed_sum_le hq (fun u ↦ u.card) (fun u ↦ memLp_fiberOperator hq u hc)
      (fun u ↦ eLpNorm_fiberOperator_le hq u hc)

/-! ### Univariate derivative and finite-set integral helpers -/

private lemma continuous_intervalIntegral_left {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous (Function.uncurry φ)) (a b : ℝ) :
    Continuous (fun x : ℝ ↦ ∫ y in a..b, φ x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hφ a b

private lemma hasDerivAt_diag_double_integral {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous (Function.uncurry φ)) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ a in (0 : ℝ)..t, ∫ b in (0 : ℝ)..t, φ a b)
      ((∫ b in (0 : ℝ)..x, φ x b) + (∫ a in (0 : ℝ)..x, φ a x)) x := by
  let F1 : ℝ → ℝ := fun a ↦ ∫ b in (0 : ℝ)..x, φ a b
  let F2 : ℝ → ℝ := fun b ↦ ∫ a in (0 : ℝ)..x, φ a b
  have hF1 : Continuous F1 := continuous_intervalIntegral_left hφ 0 x
  have hF2 : Continuous F2 := continuous_intervalIntegral_left
    (show Continuous (Function.uncurry fun b a ↦ φ a b) from hφ.comp continuous_swap) 0 x
  have hd1 := intervalIntegral.integral_hasDerivAt_right (hF1.intervalIntegrable x x)
    (hF1.stronglyMeasurableAtFilter _ _) hF1.continuousAt
  have hd2 := intervalIntegral.integral_hasDerivAt_right (hF2.intervalIntegrable x x)
    (hF2.stronglyMeasurableAtFilter _ _) hF2.continuousAt
  let R : ℝ → ℝ := fun t ↦ ∫ a in x..t, ∫ b in x..t, φ a b
  have hdR : HasDerivAt R 0 x := by
    rw [hasDerivAt_iff_tendsto_slope]
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (x - 1) (x + 1) ×ˢ Icc (x - 1) (x + 1))).exists_bound_of_continuousOn
      hφ.continuousOn
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero_norm' ?_ (by
      simpa [sub_self, abs_zero, mul_zero] using ((by fun_prop :
        Continuous fun t : ℝ ↦ M * |t - x|).tendsto x).mono_left nhdsWithin_le_nhds))
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (sub_lt_self x zero_lt_one)
      (lt_add_of_pos_right x zero_lt_one)), self_mem_nhdsWithin] with t ht htx
    have hsub : uIcc x t ⊆ Icc (x - 1) (x + 1) := uIcc_subset_Icc
      ⟨sub_le_self x zero_le_one, le_add_of_nonneg_right zero_le_one⟩ (Ioo_subset_Icc_self ht)
    have hR_bd : ‖R t‖ ≤ (M * |t - x|) * |t - x| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun a ha ↦
        intervalIntegral.norm_integral_le_of_norm_le_const fun b hb ↦
          hM (a, b) ⟨hsub (uIoc_subset_uIcc ha), hsub (uIoc_subset_uIcc hb)⟩
    simp only [slope_def_field, R, intervalIntegral.integral_same, sub_zero, norm_div,
      Real.norm_eq_abs, abs_abs]
    rwa [div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 (Set.mem_compl_singleton_iff.1 htx)))]
  have hsum := ((hasDerivAt_const x (∫ a in (0 : ℝ)..x, ∫ b in (0 : ℝ)..x, φ a b)).add
    (hd1.add hd2)).add hdR
  simp only [zero_add, add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [F1, F2, R, Pi.add_apply]
  have hint_φ : ∀ a u v, IntervalIntegrable (φ a) volume u v := fun a u v ↦
    (hφ.comp ((continuous_const (y := a)).prodMk continuous_id)).intervalIntegrable u v
  have hHxt : Continuous (fun a : ℝ ↦ ∫ b in x..t, φ a b) := continuous_intervalIntegral_left hφ x t
  have hswap : (∫ a in (0 : ℝ)..x, ∫ b in x..t, φ a b) = ∫ b in x..t, ∫ a in (0 : ℝ)..x, φ a b :=
    intervalIntegral_intervalIntegral_swap (hφ.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  simp_rw [fun a : ℝ ↦ (intervalIntegral.integral_add_adjacent_intervals
    (hint_φ a 0 x) (hint_φ a x t)).symm]
  rw [intervalIntegral.integral_add (hF1.intervalIntegrable 0 t) (hHxt.intervalIntegrable 0 t),
    ← intervalIntegral.integral_add_adjacent_intervals (hF1.intervalIntegrable 0 x)
      (hF1.intervalIntegrable x t),
    ← intervalIntegral.integral_add_adjacent_intervals (hHxt.intervalIntegrable 0 x)
      (hHxt.intervalIntegrable x t), hswap]; ring

/-- For $d = 1$ and continuous $c$, $(T_1 c)(x) = \int_0^x \int_x^1 c(a,b)\,db\,da$ is
differentiable on $(0, 1)$ with derivative $(D T_1 c)(x) =
\int_x^1 c(x,b)\,db - \int_0^x c(a,x)\,da$ (Appendix A, line 561). -/
theorem hasDerivAt_boxRepOperator_one {c : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ}
    (hc : Continuous c) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ boxRepOperator 1 c (fun _ ↦ t))
      (mixedDerivFromRep 1 c (fun _ ↦ x)) x := by
  let φ : ℝ → ℝ → ℝ := fun a b ↦ c (fun _ ↦ a, fun _ ↦ b)
  have hφ : Continuous (Function.uncurry φ) :=
    hc.comp ((continuous_pi fun _ ↦ continuous_fst).prodMk (continuous_pi fun _ ↦ continuous_snd))
  have hint_φ : ∀ a u v, IntervalIntegrable (φ a) volume u v := fun a u v ↦
    (hφ.comp ((continuous_const (y := a)).prodMk continuous_id)).intervalIntegrable u v
  let G : ℝ → ℝ := fun a ↦ ∫ b in (0 : ℝ)..1, φ a b
  have hG_cont : Continuous G := continuous_intervalIntegral_left hφ 0 1
  have hdG := intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 x)
    (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt
  set e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he1 : MeasurePreserving e1 volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hfib1 : ∀ u : Finset (Fin 1), fiberOperator u c (fun _ ↦ x) =
      ∫ r in (if (0 : Fin 1) ∈ u then Icc 0 x else Icc x 1),
        if (0 : Fin 1) ∈ u then φ r x else φ x r := fun u ↦ by
    have hemp := he1.symm.setIntegral_preimage_emb e1.symm.measurableEmbedding (fun z : Fin 1 → ℝ ↦
      c (spliceVec u z (fun _ ↦ x), spliceVec u (fun _ ↦ x) z)) (fiberCube u (fun _ ↦ x))
    have h0r : ∀ r : ℝ, e1.symm r 0 = r := fun _ ↦ rfl
    rw [show e1.symm ⁻¹' (fiberCube u (fun _ ↦ x)) =
        (if (0 : Fin 1) ∈ u then Icc 0 x else Icc x 1) by
      ext r; change (∀ i : Fin 1, _) ↔ _; rw [Fin.forall_fin_one]
      by_cases h0 : (0 : Fin 1) ∈ u <;> simp [h0, h0r]] at hemp
    rw [fiberOperator_def, ← hemp]
    refine setIntegral_congr_fun (by split_ifs <;> exact measurableSet_Icc) fun r _ ↦ ?_
    by_cases h0 : (0 : Fin 1) ∈ u <;>
      (simp only [h0, ↓reduceIte, φ]; congr 2 <;> ext i <;> simp [Fin.eq_zero i, h0, h0r])
  have hval : G x - ((∫ b in (0 : ℝ)..x, φ x b) + (∫ a in (0 : ℝ)..x, φ a x)) =
      mixedDerivFromRep 1 c (fun _ ↦ x) := by
    have hsplit : G x = (∫ b in (0 : ℝ)..x, φ x b) + ∫ b in x..1, φ x b :=
      (intervalIntegral.integral_add_adjacent_intervals (hint_φ x 0 x) (hint_φ x x 1)).symm
    have huniv1 : (Finset.univ : Finset (Finset (Fin 1))) = {∅, ({0} : Finset (Fin 1))} := by decide
    rw [show G x - ((∫ b in (0 : ℝ)..x, φ x b) + (∫ a in (0 : ℝ)..x, φ a x)) =
        (∫ b in x..1, φ x b) - ∫ a in (0 : ℝ)..x, φ a x by rw [hsplit]; ring,
      mixedDerivFromRep_def, huniv1, Finset.sum_pair (by decide), hfib1 ∅, hfib1 {0}]
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.card_singleton, pow_one, neg_one_mul,
      ← sub_eq_add_neg, Finset.notMem_empty, Finset.mem_singleton, ↓reduceIte,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2.le,
      ← intervalIntegral.integral_of_le hx.1.le]
  rw [← hval]; refine (hdG.sub (hasDerivAt_diag_double_integral hφ x)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht; dsimp only [G]
  let e2 := e1.symm.prodCongr e1.symm
  have hemp := (he1.symm.prod he1.symm).setIntegral_preimage_emb e2.measurableEmbedding
    (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) (fun _ ↦ t)) (simplexDomain 1)
  change ∫ x : ℝ × ℝ in e2 ⁻¹' (simplexDomain 1), c (e2 x) *
    (halfOpenBox (e2 x).1 (e2 x).2).indicator (fun _ ↦ (1 : ℝ)) (fun _ ↦ t)
      ∂volume.prod volume = _ at hemp
  rw [boxRepOperator_def, Measure.volume_eq_prod, ← hemp,
    ← integral_indicator ((measurableSet_simplexDomain 1).preimage e2.measurable)]
  have hind_eq : (e2 ⁻¹' simplexDomain 1).indicator (fun p : ℝ × ℝ ↦
      c (e2 p) * (halfOpenBox (e2 p).1 (e2 p).2).indicator (fun _ ↦ (1 : ℝ)) (fun _ ↦ t)) =
      (Icc (0 : ℝ) t ×ˢ Ioc t 1).indicator (fun p : ℝ × ℝ ↦ φ p.1 p.2) := by
    ext p
    have hpre : p ∈ e2 ⁻¹' simplexDomain 1 ↔ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 := by
      simp only [mem_preimage, mem_simplexDomain, QMC.unitCube_def, mem_pi, mem_univ,
        forall_true_left, Fin.forall_fin_one, mem_Icc]
      change (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) ∧ p.1 ≤ p.2 ↔ _
      exact ⟨fun ⟨⟨a, _⟩, ⟨_, b⟩, ab⟩ ↦ ⟨a, ab, b⟩,
        fun ⟨a, ab, b⟩ ↦ ⟨⟨a, ab.trans b⟩, ⟨a.trans ab, b⟩, ab⟩⟩
    have hbox : (fun _ : Fin 1 ↦ t) ∈ halfOpenBox (e2 p).1 (e2 p).2 ↔ p.1 ≤ t ∧ t < p.2 :=
      ⟨fun h ↦ h 0, fun hp i ↦ by fin_cases i; exact hp⟩
    by_cases hp : p ∈ Icc (0 : ℝ) t ×ˢ Ioc t 1
    · have hpS : p ∈ e2 ⁻¹' simplexDomain 1 := hpre.2 ⟨hp.1.1, hp.1.2.trans hp.2.1.le, hp.2.2⟩
      simp only [hp, hpS, indicator_of_mem, hbox.2 ⟨hp.1.2, hp.2.1⟩, mul_one]; rfl
    · rw [indicator_of_notMem hp]; by_cases hpS : p ∈ e2 ⁻¹' simplexDomain 1
      · have hS := hpre.1 hpS
        rw [indicator_of_mem hpS, indicator_of_notMem (mt hbox.1 fun h ↦
          hp ⟨⟨hS.1, h.1⟩, ⟨h.2, hS.2.2⟩⟩), mul_zero]
      · rw [indicator_of_notMem hpS]
  rw [hind_eq,
    integral_indicator (isClosed_Icc.measurableSet.prod measurableSet_Ioc), setIntegral_prod
      (fun p : ℝ × ℝ ↦ φ p.1 p.2) ((hφ.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Subset.rfl Ioc_subset_Icc_self))]
  simp_rw [fun a : ℝ ↦ show (∫ b in Ioc t 1, φ a b) =
      (∫ b in (0 : ℝ)..1, φ a b) - ∫ b in (0 : ℝ)..t, φ a b by
    rw [← intervalIntegral.integral_of_le ht.2.le]
    exact eq_sub_of_add_eq'
      (intervalIntegral.integral_add_adjacent_intervals (hint_φ a 0 t) (hint_φ a t 1))]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1.le]
  exact intervalIntegral.integral_sub (hG_cont.intervalIntegrable 0 t)
    ((continuous_intervalIntegral_left hφ 0 t).intervalIntegrable 0 t)

private instance instIsFiniteMeasureUnitCube (d : ℕ) :
    IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict (QMC.unitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, QMC.volume_unitCube]; exact ENNReal.one_lt_top⟩

/-- Finite-sum linearity for set integrals. -/
lemma setIntegral_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {ι : Type*} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    (∫ x in s, ∑ i ∈ t, f i x ∂μ) = ∑ i ∈ t, ∫ x in s, f i x ∂μ :=
  integral_finsetSum t hf

/-- Multiplication by a bounded measurable function preserves `IntegrableOn`. -/
lemma integrableOn_mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f g : α → ℝ} (hf : IntegrableOn f s μ)
    (hg_meas : AEStronglyMeasurable g (μ.restrict s)) {C : ℝ} (hg_bd : ∀ x, ‖g x‖ ≤ C) :
    IntegrableOn (fun x ↦ f x * g x) s μ :=
  (Integrable.bdd_mul hf hg_meas (Filter.Eventually.of_forall hg_bd)).congr
    (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- Product factorization of $(-1)^{|u|}$ over coordinates $j \in [d]$. -/
lemma neg_one_pow_card_eq_prod {d : ℕ} (u : Finset (Fin d)) :
    (-1 : ℝ) ^ u.card = ∏ j : Fin d, if decide (j ∈ u) then (-1 : ℝ) else 1 := by
  simp only [decide_eq_true_eq, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.prod_const]

/-- Distributive law exchanging sums over $u \subseteq [d]$ and products over $j \in [d]$. -/
lemma sum_finset_prod_eq_prod_sum {d : ℕ} (ψ : Fin d → Bool → ℝ) :
    (∑ u : Finset (Fin d), ∏ j : Fin d, ψ j (decide (j ∈ u))) =
      ∏ j : Fin d, (ψ j true + ψ j false) := by
  let e : (Fin d → Bool) ≃ Finset (Fin d) :=
    ⟨fun p ↦ Finset.univ.filter fun j ↦ p j, fun u j ↦ decide (j ∈ u),
     fun p ↦ by ext j; simp, fun u ↦ by ext j; simp⟩
  rw [← Equiv.sum_comp e _, show (∑ p : Fin d → Bool, ∏ j : Fin d, ψ j (decide (j ∈ e p))) =
      ∑ p : Fin d → Bool, ∏ j : Fin d, ψ j (p j) from
    Finset.sum_congr rfl fun p _ ↦ by simp [e], ← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun j _ ↦ Fintype.sum_bool _

/-- Multiplying an integrable function on $\mathbb{D}_d$ by $\mathbf{1}_{[\boldsymbol{a},
\boldsymbol{b})}(\boldsymbol{x})$ preserves integrability. -/
lemma integrableOn_halfOpenBox_mul {d : ℕ} {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hc : IntegrableOn c (simplexDomain d) volume) (x : Fin d → ℝ) :
    IntegrableOn (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x) (simplexDomain d) volume := by
  have hmeas : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x) := by
    rw [show (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x) =
        (⋂ j : Fin d, {z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 j ≤ x j ∧ x j < z.2 j}).indicator
          (fun _ ↦ (1 : ℝ)) from funext fun z ↦ by
      by_cases hz : x ∈ halfOpenBox z.1 z.2
      · rw [indicator_of_mem hz,
          indicator_of_mem (by simp only [mem_iInter, mem_ofPred_eq]; exact hz)]
      · rw [indicator_of_notMem hz,
          indicator_of_notMem (by simp only [mem_iInter, mem_ofPred_eq]; exact hz)]]
    exact measurable_const.indicator (MeasurableSet.iInter fun j ↦
      (measurableSet_le ((measurable_pi_apply j).comp measurable_fst) measurable_const).inter
        (measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)))
  exact integrableOn_mul_bdd hc hmeas.aestronglyMeasurable
    (C := 1) fun z ↦ by by_cases hz : x ∈ halfOpenBox z.1 z.2 <;> simp [hz]

/-- Adjoint identity $\int_{[0,1]^d} (T_v c)(\boldsymbol{t}) G(\boldsymbol{t})\,d\boldsymbol{t} =
\int_{\mathbb{D}_d} c(\boldsymbol{a},\boldsymbol{b}) G(\boldsymbol{b}_v, \boldsymbol{a}_{v^c})
\,d(\boldsymbol{a},\boldsymbol{b})$. -/
lemma setIntegral_unitCube_fiberOperator_mul {d : ℕ} (v : Finset (Fin d))
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : IntegrableOn c (simplexDomain d) volume)
    {G : (Fin d → ℝ) → ℝ} (hG_meas : Measurable G) {C : ℝ} (hG_bd : ∀ t, ‖G t‖ ≤ C) :
    (∫ t in QMC.unitCube d, fiberOperator v c t * G t) =
      ∫ w in simplexDomain d, c w * G (spliceVec v w.2 w.1) := by
  have hint : IntegrableOn (fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦ c w * G (spliceVec v w.2 w.1))
      (simplexDomain d) volume := integrableOn_mul_bdd hc ((hG_meas.comp
    ((continuous_spliceVec v).measurable.comp measurable_swap)).aestronglyMeasurable)
    (C := C) fun _ ↦ hG_bd _
  rw [← setIntegral_unitCube_fiberCube v hint]
  refine setIntegral_congr_fun (QMC.measurableSet_unitCube d) fun t _ ↦ ?_
  rw [fiberOperator_def, ← integral_mul_const]
  refine setIntegral_congr_fun (measurableSet_fiberCube v t) fun z _ ↦ ?_
  rw [show spliceVec v (spliceVec v t z) (spliceVec v z t) = t by
    ext j; by_cases hj : j ∈ v <;> simp [hj]]

/-! ### Integral inversion and almost-everywhere uniqueness of $Df$ -/

/-- Integrating `mixedDerivFromRep d c` over $[\boldsymbol{0}, \boldsymbol{x}]$ recovers
$(T_d c)(\boldsymbol{x})$ for every $c \in L_q(\mathbb{D}_d)$ ($1 \le q \le \infty$) and
$\boldsymbol{x} \in [0,1]^d$. -/
theorem setIntegral_fiberCube_univ_mixedDerivFromRep {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c q (volume.restrict (simplexDomain d)))
    {x : Fin d → ℝ} (hx : x ∈ QMC.unitCube d) :
    (∫ y in fiberCube Finset.univ x, mixedDerivFromRep d c y) = boxRepOperator d c x := by
  have hc1 := memLp_one_iff_integrable.1 (hc.mono_exponent hq)
  let B := fiberCube Finset.univ x; have hB_meas : MeasurableSet B := measurableSet_fiberCube _ x
  let indB : (Fin d → ℝ) → ℝ := B.indicator (fun _ ↦ 1)
  have hint_w : ∀ u : Finset (Fin d), IntegrableOn (fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦
      c w * ((-1 : ℝ) ^ u.card * indB (spliceVec u w.2 w.1))) (simplexDomain d) volume := fun u ↦
    integrableOn_mul_bdd hc1 (((measurable_const.indicator hB_meas).comp
      ((continuous_spliceVec u).measurable.comp measurable_swap)).const_mul _).aestronglyMeasurable
      (C := 1) fun w ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        dsimp only [indB]; by_cases hw : spliceVec u w.2 w.1 ∈ B <;> simp [hw]
  simp_rw [mixedDerivFromRep_def]
  rw [setIntegral_finset_sum Finset.univ fun u _ ↦ IntegrableOn.mono_set
    ((memLp_one_iff_integrable.1 ((memLp_fiberOperator hq u hc).mono_exponent
      hq)).const_mul _) (fiberCube_subset_unitCube Finset.univ hx), boxRepOperator_def]
  have hstep : ∀ u : Finset (Fin d), (∫ y in B, (-1 : ℝ) ^ u.card * fiberOperator u c y) =
      ∫ w in simplexDomain d, c w * ((-1 : ℝ) ^ u.card * indB (spliceVec u w.2 w.1)) := fun u ↦ by
    rw [integral_const_mul, show (∫ y in B, fiberOperator u c y) =
        ∫ y in QMC.unitCube d, fiberOperator u c y * indB y by
      rw [← inter_eq_right.2 (show B ⊆ QMC.unitCube d from fiberCube_subset_unitCube _ hx),
        ← setIntegral_indicator hB_meas]
      exact setIntegral_congr_fun (QMC.measurableSet_unitCube d) fun y _ ↦ by
        by_cases hy : y ∈ B <;> simp [indB, hy],
      setIntegral_unitCube_fiberOperator_mul u hc1 (measurable_const.indicator hB_meas)
        (C := 1) (fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]), ← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_simplexDomain d) fun w _ ↦ by ring
  rw [Finset.sum_congr rfl fun u _ ↦ hstep u,
    ← setIntegral_finset_sum Finset.univ fun u _ ↦ hint_w u]
  refine setIntegral_congr_fun (measurableSet_simplexDomain d) fun w hw ↦ ?_
  rw [← Finset.mul_sum, indicator_halfOpenBox_eq_prod]; congr 1
  let ψ : Fin d → Bool → ℝ := fun j bu ↦
    (if bu then (-1 : ℝ) else 1) * (if (if bu then w.2 j else w.1 j) ≤ x j then 1 else 0)
  have hterm : ∀ u : Finset (Fin d),
      (-1 : ℝ) ^ u.card * indB (spliceVec u w.2 w.1) = ∏ j : Fin d, ψ j (decide (j ∈ u)) := by
    intro u
    have hind : indB (spliceVec u w.2 w.1) = ∏ j : Fin d,
        (if (if decide (j ∈ u) then w.2 j else w.1 j) ≤ x j then (1 : ℝ) else 0) := by
      dsimp only [indB]; by_cases hm : spliceVec u w.2 w.1 ∈ B
      · rw [indicator_of_mem hm]; symm; refine Finset.prod_eq_one fun j _ ↦ ?_
        have hmj := hm j; simp only [Finset.mem_univ, ↓reduceIte, mem_Icc, spliceVec_apply] at hmj
        by_cases hj : j ∈ u <;> simp only [hj, ↓reduceIte] at hmj ⊢ <;> simp [hmj.2]
      · rw [indicator_of_notMem hm]; symm
        simp only [B, mem_fiberCube, Finset.mem_univ, ↓reduceIte, mem_Icc, not_forall,
          not_and_or] at hm
        obtain ⟨j₀, hj₀⟩ := hm; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have h0 : 0 ≤ spliceVec u w.2 w.1 j₀ := by
          by_cases hj : j₀ ∈ u <;>
            simp [hj, (hw.1 j₀ (mem_univ j₀)).1, (hw.2.1 j₀ (mem_univ j₀)).1]
        have hnot := hj₀.resolve_left (not_not.2 h0)
        by_cases hj : j₀ ∈ u <;>
          simp only [hj, spliceVec_apply, ↓reduceIte] at hnot <;> simp [hj, hnot]
    rw [neg_one_pow_card_eq_prod u, hind, ← Finset.prod_mul_distrib]
  simp_rw [hterm, sum_finset_prod_eq_prod_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; have hwj := hw.2.2 j
  by_cases h1 : w.1 j ≤ x j <;> by_cases h2 : x j < w.2 j
  · simp [ψ, show x j ∈ Ico (w.1 j) (w.2 j) from ⟨h1, h2⟩, h1, not_le.2 h2]
  · simp [ψ, h1, not_lt.1 h2]
  · have ha_lt : x j < w.1 j := not_le.1 h1; simp [ψ, h1, not_le.2 (ha_lt.trans_le hwj)]
  · exfalso; linarith [not_lt.1 h2, not_le.1 h1]

/-- An integrable function on $[0,1]^d$ whose integral vanishes on every corner box
$[\boldsymbol{0}, \boldsymbol{x}]$ for $\boldsymbol{x} \in [0,1]^d$ vanishes almost everywhere on
$[0,1]^d$. -/
theorem ae_eq_zero_of_setIntegral_fiberCube_univ_eq_zero :
    ∀ {d : ℕ} {h : (Fin d → ℝ) → ℝ},
      IntegrableOn h (QMC.unitCube d) volume →
      (∀ x ∈ QMC.unitCube d, ∫ y in fiberCube Finset.univ x, h y = 0) →
      h =ᵐ[volume.restrict (QMC.unitCube d)] 0
  | 0, h, _, hzero => by
    have hu : QMC.unitCube 0 = Set.univ := by ext x; simp [QMC.unitCube_def]
    have h0 := hzero 0 (by rw [hu]; trivial)
    rw [show fiberCube Finset.univ (0 : Fin 0 → ℝ) = Set.univ from by ext y; simp [mem_fiberCube],
      setIntegral_univ, show h = fun _ ↦ h 0 from funext fun x ↦ congrArg h
        (Subsingleton.elim _ _), integral_const, smul_eq_mul, Measure.real_def, ← hu,
      QMC.volume_unitCube, ENNReal.toReal_one, one_mul] at h0
    exact Filter.Eventually.of_forall fun x ↦ Subsingleton.elim x (0 : Fin 0 → ℝ) ▸ h0
  | d + 1, h, hh, hzero => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    let g : ℝ → (Fin d → ℝ) → ℝ := fun s y' ↦ h (e.symm (s, y'))
    let I01 : Set ℝ := Icc 0 1; let Fq : (Fin d → ℝ) → Set (Fin d → ℝ) := fiberCube Finset.univ
    have hpre_cube : e.symm ⁻¹' (QMC.unitCube (d + 1)) = I01 ×ˢ QMC.unitCube d := by
      ext ⟨s, y'⟩; simp only [mem_preimage, QMC.unitCube_def, mem_pi, mem_univ, forall_true_left,
        mem_prod, I01, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact ⟨fun h0 ↦ ⟨by simpa using h0 0, fun j ↦ by simpa using h0 j.succ⟩,
        fun ⟨hs, hy⟩ i ↦ Fin.cases (by simpa using hs) (fun j ↦ by simpa using hy j) i⟩
    have hg_int : IntegrableOn (Function.uncurry g) (I01 ×ˢ QMC.unitCube d)
        (volume.prod volume) := by
      have hemp := (he.symm.integrableOn_comp_preimage e.symm.measurableEmbedding
        (s := QMC.unitCube (d + 1)) (f := h)).2 hh; rwa [hpre_cube] at hemp
    have hg_prod : Integrable (Function.uncurry g)
        ((volume.restrict I01).prod (volume.restrict (QMC.unitCube d))) := by
      rw [Measure.prod_restrict]; exact hg_int
    let ratCube : Set (Fin d → ℝ) :=
      Set.range fun r : {r : Fin d → ℚ // ∀ j, r j ∈ Icc (0 : ℚ) 1} ↦ fun j ↦ (r.1 j : ℝ)
    have hrat_sub : ratCube ⊆ QMC.unitCube d := fun _ ⟨r, hr⟩ j _ ↦ by
      rw [← hr]; dsimp only
      exact ⟨Rat.cast_nonneg.2 (r.2 j).1, by exact_mod_cast (r.2 j).2⟩
    have hae_rat : ∀ q ∈ ratCube, ∀ᵐ s ∂(volume.restrict I01), ∫ y' in Fq q, g s y' = 0 := by
      intro q hq; let Φ : ℝ → ℝ := fun s ↦ ∫ y' in Fq q, g s y'
      have hΦ_int : IntegrableOn Φ I01 volume := by
        have h_prod : Integrable (Function.uncurry g)
            ((volume.restrict I01).prod (volume.restrict (Fq q))) := by
          rw [Measure.prod_restrict]
          exact hg_int.mono_set (prod_mono Subset.rfl (fiberCube_subset_unitCube _ (hrat_sub hq)))
        exact h_prod.integral_prod_left
      have hΦ_zero_int : ∀ t ∈ I01, ∫ s in (0 : ℝ)..t, Φ s = 0 := fun t ht ↦ by
        have h_ioc : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ g p.1 p.2)
            (Ioc 0 t ×ˢ Fq q) (volume.prod volume) :=
          hg_int.mono_set (prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
            (fiberCube_subset_unitCube _ (hrat_sub hq)))
        rw [intervalIntegral.integral_of_le ht.1, show Φ = fun s ↦ ∫ y' in Fq q, g s y' from rfl,
          ← setIntegral_prod (fun p : ℝ × (Fin d → ℝ) ↦ g p.1 p.2) h_ioc]
        have hae_set : Ioc 0 t ×ˢ Fq q =ᵐ[volume.prod volume] Icc 0 t ×ˢ Fq q :=
          ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (prod_mono Ioc_subset_Icc_self Subset.rfl),
              measure_empty],
            measure_mono_null (t := ({0} : Set ℝ) ×ˢ Fq q) (fun ⟨s, y'⟩ ⟨⟨⟨h0, ht1⟩, hy⟩, hn⟩ ↦
              ⟨mem_singleton_iff.2 (by_contra fun hs0 ↦ hn ⟨⟨lt_of_le_of_ne h0 (Ne.symm hs0),
                ht1⟩, hy⟩), hy⟩) (by rw [Measure.prod_prod, Real.volume_singleton, zero_mul])⟩
        have hemp_box := he.symm.setIntegral_preimage_emb e.symm.measurableEmbedding h
          (fiberCube Finset.univ (e.symm (t, q)))
        have hpre_box : e.symm ⁻¹' (fiberCube Finset.univ (e.symm (t, q))) = Icc 0 t ×ˢ Fq q := by
          ext ⟨s, y'⟩; simp only [mem_preimage, mem_fiberCube, Finset.mem_univ, ↓reduceIte, mem_Icc,
            mem_prod, Fq, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          exact ⟨fun h0 ↦ ⟨by simpa using h0 0, fun j ↦ by simpa using h0 j.succ⟩,
            fun ⟨hs0, hy0⟩ i ↦ Fin.cases (by simpa using hs0) (fun j ↦ by simpa using hy0 j) i⟩
        rw [hpre_box] at hemp_box; rw [setIntegral_congr_set hae_set, ← Measure.volume_eq_prod]
        exact hemp_box.trans (hzero (e.symm (t, q)) fun i _ ↦ Fin.cases
          (by simpa [e, I01] using ht) (fun j ↦ by simpa [e] using hrat_sub hq j (mem_univ j)) i)
      have hae_der : ∀ᵐ s ∂volume, s ∈ uIcc (0 : ℝ) 1 →
          ∀ c ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u ↦ ∫ r in c..u, Φ r) (Φ s) s :=
        ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hΦ_int :
          IntegrableOn Φ (uIcc 0 1) volume)).intervalIntegrable.ae_hasDerivAt_integral
      rw [ae_restrict_iff' isClosed_Icc.measurableSet]
      filter_upwards [hae_der, (ae_iff.2 (by simp) : ∀ᵐ s : ℝ ∂volume, s ≠ 0),
        (ae_iff.2 (by simp) : ∀ᵐ s : ℝ ∂volume, s ≠ 1)] with s hs hs0 hs1 hs_mem
      have hs_ioo : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hs_mem.1 (Ne.symm hs0), lt_of_le_of_ne hs_mem.2 hs1⟩
      exact (hs ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ Ioo_subset_Icc_self hs_ioo) 0
        left_mem_uIcc).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.mono (Ioo_mem_nhds hs_ioo.1 hs_ioo.2) fun u hu ↦
            hΦ_zero_int u (Ioo_subset_Icc_self hu)))
    have hae_all_rat : ∀ᵐ s ∂(volume.restrict I01), ∀ q ∈ ratCube, ∫ y' in Fq q, g s y' = 0 :=
      (ae_ball_iff (Set.countable_range _)).2 hae_rat
    have hex_rat : ∀ (t : ℝ) (n : ℕ), t ∈ I01 →
        ∃ q : ℚ, q ∈ Icc (0 : ℚ) 1 ∧ t ≤ (q : ℝ) ∧ |(q : ℝ) - t| ≤ 1 / ((n : ℝ) + 1) := by
      intro t n ht; by_cases ht1 : t = 1
      · subst ht1
        exact ⟨1, ⟨by norm_num, by norm_num⟩, by norm_num,
          by rw [Rat.cast_one, sub_self, abs_zero]; positivity⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_of_le_of_ne ht.2 ht1)
          (lt_add_of_pos_right t (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
        refine ⟨q, ⟨by exact_mod_cast (ht.1.trans hq1.le),
          by exact_mod_cast (hq2.trans_le (min_le_left _ _)).le⟩, hq1.le, ?_⟩
        rw [abs_of_nonneg (sub_nonneg.2 hq1.le)]; linarith [hq2.trans_le (min_le_right _ _)]
    have hae_slice : ∀ᵐ s ∂(volume.restrict I01), g s =ᵐ[volume.restrict (QMC.unitCube d)] 0 := by
      filter_upwards [hae_all_rat, hg_prod.prod_right_ae] with s hs_rat hs_int0
      have hs_int : IntegrableOn (g s) (QMC.unitCube d) volume := ⟨hs_int0.1, hs_int0.2⟩
      refine ae_eq_zero_of_setIntegral_fiberCube_univ_eq_zero hs_int fun x' hx' ↦ ?_
      let r_seq := fun n j ↦ Classical.choose (hex_rat (x' j) n (hx' j (mem_univ j)))
      let q_seq : ℕ → Fin d → ℝ := fun n j ↦ (r_seq n j : ℝ)
      have hspec := fun n j ↦ Classical.choose_spec (hex_rat (x' j) n (hx' j (mem_univ j)))
      have hq_mem : ∀ n, q_seq n ∈ ratCube := fun n ↦ ⟨⟨r_seq n, fun j ↦ (hspec n j).1⟩, rfl⟩
      have hq_lim : ∀ j, Filter.Tendsto (fun n ↦ q_seq n j) Filter.atTop (𝓝 (x' j)) := fun j ↦
        tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ (hspec n j).2.2) (by simpa only [one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0)))
      have hlim_int : Filter.Tendsto (fun n ↦ ∫ y' : Fin d → ℝ, (Fq (q_seq n)).indicator (g s) y')
          Filter.atTop (𝓝 (∫ y' : Fin d → ℝ, (Fq x').indicator (g s) y')) := by
        refine tendsto_integral_of_dominated_convergence
          (fun y' ↦ ‖(QMC.unitCube d).indicator (g s) y'‖)
          (fun n ↦ ((hs_int.mono_set (fiberCube_subset_unitCube _
            (hrat_sub (hq_mem n)))).integrable_indicator
            (measurableSet_fiberCube _ (q_seq n))).aestronglyMeasurable)
          (hs_int.integrable_indicator (QMC.measurableSet_unitCube d)).norm
          (fun n ↦ Filter.Eventually.of_forall fun y' ↦ by
            by_cases hy' : y' ∈ Fq (q_seq n)
            · rw [indicator_of_mem hy', indicator_of_mem (fiberCube_subset_unitCube _
                (hrat_sub (hq_mem n)) hy')]
            · simp [hy']) (Filter.Eventually.of_forall fun y' ↦ ?_)
        by_cases hy' : y' ∈ Fq x'
        · have hall : ∀ n, y' ∈ Fq (q_seq n) := fun n j ↦ by
            have hmj := hy' j; simp only [Finset.mem_univ, ↓reduceIte, mem_Icc] at hmj ⊢
            exact ⟨hmj.1, hmj.2.trans (hspec n j).2.1⟩
          simp_rw [indicator_of_mem (hall _), indicator_of_mem hy']; exact tendsto_const_nhds
        · rw [indicator_of_notMem hy']; refine tendsto_const_nhds.congr' ?_
          simp only [Fq, mem_fiberCube, Finset.mem_univ, ↓reduceIte, mem_Icc, not_forall,
            not_and_or] at hy'
          have hnot : ∀ (n : ℕ) (j₀ : Fin d), ¬ y' j₀ ∈ Icc 0 (q_seq n j₀) →
              (0 : ℝ) = (Fq (q_seq n)).indicator (g s) y' := fun n j₀ hn ↦
            (indicator_of_notMem (fun hm ↦ hn (by simpa [Fq] using hm j₀)) _).symm
          obtain ⟨j₀, hlt0 | hgt⟩ := hy'
          · exact Filter.Eventually.of_forall fun n ↦ hnot n j₀ fun h ↦ hlt0 h.1
          · filter_upwards [(tendsto_order.1 (hq_lim j₀)).2 (y' j₀) (not_le.1 hgt)] with n hn
            exact hnot n j₀ fun h ↦ absurd h.2 (not_le.2 hn)
      rw [show (fun n ↦ ∫ y' : Fin d → ℝ, (Fq (q_seq n)).indicator (g s) y') = fun _ ↦ 0 from
          funext fun n ↦ (integral_indicator (measurableSet_fiberCube _ (q_seq n))).trans
            (hs_rat (q_seq n) (hq_mem n))] at hlim_int
      rw [← integral_indicator (measurableSet_fiberCube _ x')]
      exact tendsto_nhds_unique hlim_int tendsto_const_nhds
    have hae_prod :
        Function.uncurry g =ᵐ[(volume.prod volume).restrict (I01 ×ˢ QMC.unitCube d)] 0 :=
      ((integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        hg_int.norm).1 (by
          rw [setIntegral_prod _ hg_int.norm]
          exact integral_eq_zero_of_ae (hae_slice.mono fun s hs ↦
            integral_eq_zero_of_ae (hs.mono fun y' hy' ↦ by simp [hy'])))).mono
        fun _ hp ↦ norm_eq_zero.1 hp
    have he_res : MeasurePreserving e (volume.restrict (QMC.unitCube (d + 1)))
        (volume.restrict (I01 ×ˢ QMC.unitCube d)) :=
      (show e ⁻¹' (I01 ×ˢ QMC.unitCube d) = QMC.unitCube (d + 1) by
        rw [← hpre_cube, preimage_preimage]; ext x; simp) ▸
      he.restrict_preimage_emb e.measurableEmbedding (I01 ×ˢ QMC.unitCube d)
    rw [← Measure.volume_eq_prod] at hae_prod
    filter_upwards [he_res.quasiMeasurePreserving.ae_eq_comp hae_prod] with x hx
    simpa [Function.comp_apply, Function.uncurry, g] using hx

/-- Linearity of `mixedDerivFromRep` under subtraction almost everywhere on $[0,1]^d$. -/
lemma ae_mixedDerivFromRep_sub {d : ℕ} {c₁ c₂ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hc₁ : IntegrableOn c₁ (simplexDomain d) volume)
    (hc₂ : IntegrableOn c₂ (simplexDomain d) volume) :
    mixedDerivFromRep d (fun w ↦ c₁ w - c₂ w) =ᵐ[volume.restrict (QMC.unitCube d)]
      fun x ↦ mixedDerivFromRep d c₁ x - mixedDerivFromRep d c₂ x := by
  have hall := (ae_ball_iff (Finset.countable_toSet (Finset.univ : Finset (Finset (Fin d))))).2
    fun u _ ↦ (ae_integrableOn_fiberCube u hc₁).and (ae_integrableOn_fiberCube u hc₂)
  filter_upwards [hall] with x hx
  simp only [mixedDerivFromRep_def, fiberOperator_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [integral_sub (hx u (Finset.mem_univ u)).1 (hx u (Finset.mem_univ u)).2, mul_sub]

/-- Any two $L_q(\mathbb{D}_d)$ representers ($1 \le q \le \infty$) with the same image under
$T_d$ on $[0,1]^d$ yield almost everywhere equal mixed derivatives `mixedDerivFromRep` on
$[0,1]^d$. -/
theorem mixedDerivFromRep_ae_eq_of_eqOn {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {c₁ c₂ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hc₁ : MemLp c₁ q (volume.restrict (simplexDomain d)))
    (hc₂ : MemLp c₂ q (volume.restrict (simplexDomain d)))
    (heq : EqOn (boxRepOperator d c₁) (boxRepOperator d c₂) (QMC.unitCube d)) :
    mixedDerivFromRep d c₁ =ᵐ[volume.restrict (QMC.unitCube d)] mixedDerivFromRep d c₂ := by
  have hc₁_int : IntegrableOn c₁ (simplexDomain d) volume :=
    memLp_one_iff_integrable.1 (hc₁.mono_exponent hq)
  have hc₂_int : IntegrableOn c₂ (simplexDomain d) volume :=
    memLp_one_iff_integrable.1 (hc₂.mono_exponent hq)
  have hae0 := ae_eq_zero_of_setIntegral_fiberCube_univ_eq_zero
    (memLp_one_iff_integrable.1 ((memLp_mixedDerivFromRep hq (hc₁.sub hc₂)).mono_exponent hq))
    fun x hx ↦ by
      rw [setIntegral_fiberCube_univ_mixedDerivFromRep hq (hc₁.sub hc₂) hx, boxRepOperator_def]
      simp_rw [Pi.sub_apply, sub_mul]
      rw [integral_sub (integrableOn_halfOpenBox_mul hc₁_int x)
        (integrableOn_halfOpenBox_mul hc₂_int x), ← boxRepOperator_def, ← boxRepOperator_def,
        heq hx, sub_self]
  filter_upwards [hae0, ae_mixedDerivFromRep_sub hc₁_int hc₂_int] with x hx hsub
  exact sub_eq_zero.1 (hsub ▸ hx)

end Papers.arxiv_2602_19760
