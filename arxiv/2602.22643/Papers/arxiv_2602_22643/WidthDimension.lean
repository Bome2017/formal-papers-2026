module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Amenable.Widim

import PaperLib.Topology.Dimension.NobelingPontryagin
import PaperLib.Topology.Dimension.OstrandColoring

/-!
# Non-Strict Width Dimension and Cube Evaluation

This module formalizes the non-strict $\varepsilon$-width dimension
$\mathrm{Widim}_\varepsilon(X, d)$ on compact metrizable spaces, its sandwich comparison with the
strict width dimension `Dynamics.widimWith`, polyhedral attainment, small-scale convergence to
topological covering dimension `coveringDim X`, finite $\ell^\infty$-product subadditivity, and
exact evaluation on Euclidean cubes $[0, \tau]^n$ and $[0, 1]^n$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.22643».IsEpsWidimMap`, `Papers.«arxiv-2602.22643».isEpsWidimMap_def`,
  `Papers.«arxiv-2602.22643».isEpsWidimMap_iff`: non-strict $(d, \varepsilon)$-width maps into
  topological spaces.
- `Papers.«arxiv-2602.22643».widimEps`, `Papers.«arxiv-2602.22643».widimEps_def`,
  `Papers.«arxiv-2602.22643».widimEps_of_isEmpty`, `Papers.«arxiv-2602.22643».widimEps_anti`,
  `Papers.«arxiv-2602.22643».widimEps_le_of_imp_le`: non-strict $\varepsilon$-width dimension
  and its basic monotonicity properties.
- `Papers.«arxiv-2602.22643».widimEps_le_widimWith`,
  `Papers.«arxiv-2602.22643».widimWith_le_widimEps_of_lt`,
  `Papers.«arxiv-2602.22643».widimWith_le_widimEps`,
  `Papers.«arxiv-2602.22643».widimEps_le_widimWith_of_lt`,
  `Papers.«arxiv-2602.22643».widimEps_lt_top`: sharp sandwich between `widimEps` and
  `Dynamics.widimWith`, plus finiteness on compact metric spaces.
- `Papers.«arxiv-2602.22643».widimEps_le_coveringDim_of_isEpsWidimMap`,
  `Papers.«arxiv-2602.22643».exists_compact_metrizable_isEpsWidimMap_coveringDim_eq`,
  `Papers.«arxiv-2602.22643».widimEps_le_coveringDim`,
  `Papers.«arxiv-2602.22643».tendsto_widimEps_nhdsGT_zero`: universe-polymorphic
  covering-dimension lower bound, attainment by compact metrizable targets, upper bound by
  `coveringDim X`, and $\varepsilon \to 0^+$ convergence to `coveringDim X`.
- `Papers.«arxiv-2602.22643».widimEps_prod_le`, `Papers.«arxiv-2602.22643».widimEps_pi_le`,
  `Papers.«arxiv-2602.22643».widimEps_pi_Icc_const`,
  `Papers.«arxiv-2602.22643».widimEps_unitCube`,
  `Papers.«arxiv-2602.22643».widimEps_pi_Icc_const_le`: binary and finite $\ell^\infty$-product
  subadditivity and exact/upper-bound cube lemmas on $[0, \tau]^n$ and $[0, 1]^n$.

## Source correspondence

Corresponds to Section 3.5 (width dimension review) of Lei Jin and Yixiao Qiao, *Topological
entropy, mean dimension, and weakly equivalent flows*, `arXiv:2602.22643v1`.

-/

public section

open Filter Function Set Topology
open scoped ENNReal

namespace Papers.arxiv_2602_22643

universe u v w

/-! ### Non-strict $\varepsilon$-width dimension -/

/-- A continuous map $f : X \to P$ is a non-strict $(d, \varepsilon)$-width map if
$f(x) = f(x') \implies d(x, x') \le \varepsilon$. -/
def IsEpsWidimMap {X : Type u} {P : Type v} [TopologicalSpace X] [TopologicalSpace P]
    (d : X → X → ℝ) (ε : ℝ) (f : X → P) : Prop :=
  Continuous f ∧ ∀ x x' : X, f x = f x' → d x x' ≤ ε

/-- Definitional formula for `IsEpsWidimMap`. -/
theorem isEpsWidimMap_def {X : Type u} {P : Type v} [TopologicalSpace X] [TopologicalSpace P]
    (d : X → X → ℝ) (ε : ℝ) (f : X → P) :
    IsEpsWidimMap d ε f = (Continuous f ∧ ∀ x x' : X, f x = f x' → d x x' ≤ ε) := by rfl

/-- Equivalence characterization of `IsEpsWidimMap`. -/
@[simp, grind =] theorem isEpsWidimMap_iff {X : Type u} {P : Type v} [TopologicalSpace X]
    [TopologicalSpace P] {d : X → X → ℝ} {ε : ℝ} {f : X → P} :
    IsEpsWidimMap d ε f ↔ Continuous f ∧ ∀ x x' : X, f x = f x' → d x x' ≤ ε := Iff.rfl

/-- Non-strict $\varepsilon$-width dimension $\mathrm{Widim}_\varepsilon(X, d) \in
\mathbb{N}_\infty$, defined over nonempty compact metrizable targets $P$. -/
noncomputable def widimEps {X : Type u} [TopologicalSpace X] (d : X → X → ℝ) (ε : ℝ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
    (_ : TopologicalSpace.MetrizableSpace P) (_ : Nonempty P) (f : X → P),
    IsEpsWidimMap d ε f ∧ coveringDim P ≤ (k : WithBot ℕ∞)}

/-- Definitional formula for `widimEps`. -/
theorem widimEps_def {X : Type u} [TopologicalSpace X] (d : X → X → ℝ) (ε : ℝ) :
    widimEps d ε = sInf {k : ℕ∞ | ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
      (_ : TopologicalSpace.MetrizableSpace P) (_ : Nonempty P) (f : X → P),
      IsEpsWidimMap d ε f ∧ coveringDim P ≤ (k : WithBot ℕ∞)} := by rfl

/-- On an empty space, `widimEps d ε = 0`. -/
@[simp, grind =] theorem widimEps_of_isEmpty {X : Type u} [TopologicalSpace X] [IsEmpty X]
    (d : X → X → ℝ) (ε : ℝ) : widimEps d ε = 0 := by
  refine nonpos_iff_eq_zero.mp (sInf_le ⟨PUnit, inferInstance, inferInstance, inferInstance,
    inferInstance, IsEmpty.elim ‹IsEmpty X›,
    ⟨continuous_of_discreteTopology, fun x ↦ isEmptyElim x⟩, ?_⟩)
  exact coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_subsingleton PUnit)

/-- Scale antitonicity of `widimEps d` in $\varepsilon$. -/
theorem widimEps_anti {X : Type u} [TopologicalSpace X] {d : X → X → ℝ} {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) : widimEps d ε₂ ≤ widimEps d ε₁ :=
  sInf_le_sInf fun _ ⟨P, tP, cP, mP, neP, f, hf, hdim⟩ ↦
    ⟨P, tP, cP, mP, neP, f, ⟨hf.1, fun x x' h ↦ (hf.2 x x' h).trans hε⟩, hdim⟩

/-- Pullback monotonicity of `widimEps` along a continuous map $g : X \to Y$ with
$d_Y(g x, g x') \le \delta \implies d_X(x, x') \le \varepsilon$. -/
theorem widimEps_le_of_imp_le {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {dX : X → X → ℝ} {dY : Y → Y → ℝ} {g : X → Y}
    (hg_cont : Continuous g) {ε δ : ℝ}
    (himp : ∀ x x' : X, dY (g x) (g x') ≤ δ → dX x x' ≤ ε) :
    widimEps dX ε ≤ widimEps dY δ :=
  sInf_le_sInf fun _ ⟨P, tP, cP, mP, neP, f, hf, hdim⟩ ↦
    ⟨P, tP, cP, mP, neP, f ∘ g,
      ⟨hf.1.comp hg_cont, fun x x' h ↦ himp x x' (hf.2 _ _ h)⟩, hdim⟩

/-- Every strict $(\rho, \varepsilon)$-embedding is a non-strict $(\rho, \varepsilon)$-width map,
giving `widimEps d ε ≤ Dynamics.widimWith d ε`. -/
theorem widimEps_le_widimWith {X : Type u} [TopologicalSpace X] (d : X → X → ℝ) (ε : ℝ) :
    widimEps d ε ≤ Dynamics.widimWith d ε :=
  sInf_le_sInf fun _ ⟨P, tP, cP, mP, neP, f, hf, hdim⟩ ↦
    ⟨P, tP, cP, mP, neP, f, ⟨hf.1, fun x x' h ↦ (hf.2 x x' h).le⟩, hdim⟩

/-- Every non-strict $(d, \varepsilon)$-width map is a strict $(d, \varepsilon')$-embedding for
$\varepsilon < \varepsilon'$, giving `Dynamics.widimWith d ε' ≤ widimEps d ε`. -/
theorem widimWith_le_widimEps_of_lt {X : Type u} [TopologicalSpace X] (d : X → X → ℝ)
    {ε ε' : ℝ} (hε' : ε < ε') : Dynamics.widimWith d ε' ≤ widimEps d ε :=
  sInf_le_sInf fun _ ⟨P, tP, cP, mP, neP, f, hf, hdim⟩ ↦
    ⟨P, tP, cP, mP, neP, f, ⟨hf.1, fun x x' h ↦ (hf.2 x x' h).trans_lt hε'⟩, hdim⟩

/-- Sandwich `widimWith d ε' ≤ widimEps d ε ≤ widimWith d ε` for $\varepsilon < \varepsilon'$. -/
theorem widimWith_le_widimEps {X : Type u} [TopologicalSpace X] (d : X → X → ℝ)
    {ε ε' : ℝ} (hε' : ε < ε') :
    Dynamics.widimWith d ε' ≤ widimEps d ε ∧ widimEps d ε ≤ Dynamics.widimWith d ε :=
  ⟨widimWith_le_widimEps_of_lt d hε', widimEps_le_widimWith d ε⟩

/-- Dual sandwich `widimEps d ε' ≤ widimWith d ε` for $\varepsilon < \varepsilon'$. -/
theorem widimEps_le_widimWith_of_lt {X : Type u} [TopologicalSpace X] (d : X → X → ℝ)
    {ε ε' : ℝ} (hε' : ε < ε') : widimEps d ε' ≤ Dynamics.widimWith d ε :=
  (widimEps_le_widimWith d ε').trans (Dynamics.widimWith_anti hε'.le)

/-- Finiteness of `widimEps d ε` on any compact space with compatible metric $d$ for
$\varepsilon > 0$. -/
theorem widimEps_lt_top {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε : ℝ} (hε : 0 < ε) :
    widimEps d ε < ⊤ :=
  (widimEps_le_widimWith d ε).trans_lt (Dynamics.widimWith_lt_top hd hε)

/-! ### Covering dimension bounds, polyhedral attainment, and small-scale limit -/

/-- Universe-polymorphic lower bound: any non-strict $(d, \varepsilon)$-width map into a compact
metrizable space $P : \mathrm{Type}\,v$ bounds `widimEps d ε` by `coveringDim P`. -/
theorem widimEps_le_coveringDim_of_isEpsWidimMap {X : Type u} {P : Type v}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace P] [CompactSpace P] [TopologicalSpace.MetrizableSpace P]
    {d : X → X → ℝ} (_hd : TopologicalSpace.IsCompatibleMetric d) {ε : ℝ}
    {f : X → P} (hf : IsEpsWidimMap d ε f) :
    (widimEps d ε : WithBot ℕ∞) ≤ coveringDim P := by
  have hneP : Nonempty P := Nonempty.map f ‹Nonempty X›
  rcases hdim : coveringDim P with _ | _ | k
  · exact False.elim (coveringDim_eq_bot_iff.mp hdim |>.false hneP.some)
  · exact le_top
  · obtain ⟨g, hg⟩ := (coveringDim_le_iff.mp hdim.le).exists_isClosedEmbedding_euclideanSpace
    let R := range (g ∘ f)
    have hR_comp : IsCompact R := isCompact_range (hg.continuous.comp hf.1)
    have : CompactSpace R := isCompact_iff_compactSpace.mp hR_comp
    have hR_ne : Nonempty R := ⟨⟨g (f ‹Nonempty X›.some), mem_range_self _⟩⟩
    have hfR_cont : Continuous (rangeFactorization (g ∘ f)) :=
      (hg.continuous.comp hf.1).rangeFactorization
    let eR : R ≃ₜ range f :=
      { toFun := fun z ↦ ⟨f z.2.choose, mem_range_self _⟩
        invFun := fun y ↦ ⟨g y.1, let ⟨x, hx⟩ := y.2; ⟨x, by dsimp; rw [hx]⟩⟩
        left_inv := fun z ↦ Subtype.ext (by dsimp; exact z.2.choose_spec)
        right_inv := fun y ↦ Subtype.ext (hg.injective (by
          obtain ⟨x, hx⟩ := y.2
          have hspec : g (f (⟨g y.1, ⟨x, by dsimp; rw [hx]⟩⟩ : R).2.choose) = g y.1 :=
            (⟨g y.1, ⟨x, by dsimp; rw [hx]⟩⟩ : R).2.choose_spec
          exact hspec))
        continuous_toFun := by
          have : CompactSpace (range f) :=
            isCompact_iff_compactSpace.mp (isCompact_range hf.1)
          have hinv_cont : Continuous (fun y : range f ↦
              (⟨g y.1, let ⟨x, hx⟩ := y.2; ⟨x, by dsimp; rw [hx]⟩⟩ : R)) :=
            (hg.continuous.comp continuous_subtype_val).subtype_mk _
          have hbij : Bijective (fun y : range f ↦
              (⟨g y.1, let ⟨x, hx⟩ := y.2; ⟨x, by dsimp; rw [hx]⟩⟩ : R)) :=
            ⟨fun y₁ y₂ h ↦ Subtype.ext (hg.injective (congr_arg Subtype.val h)),
              fun z ↦ ⟨⟨f z.2.choose, mem_range_self _⟩, Subtype.ext z.2.choose_spec⟩⟩
          let hbij_eq := Equiv.ofBijective _ hbij
          let hbij_homeo := Continuous.homeoOfEquivCompactToT2 (f := hbij_eq) hinv_cont
          exact hbij_homeo.symm.continuous.congr fun z ↦ by
            apply hbij_eq.injective
            change hbij_homeo (hbij_homeo.symm z) = _
            rw [hbij_homeo.apply_symm_apply z]
            exact (Subtype.ext z.2.choose_spec).symm
        continuous_invFun := (hg.continuous.comp continuous_subtype_val).subtype_mk _ }
    have hR_dim : coveringDim R ≤ (k : WithBot ℕ∞) := by
      rw [eR.coveringDim_congr]
      exact coveringDim_le_iff.mpr
        ((isCompact_range hf.1).isClosed.isClosedEmbedding_subtypeVal.hasCoveringDimLE
          (coveringDim_le_iff.mp hdim.le))
    refine WithBot.coe_le_coe.mpr (sInf_le ⟨R, inferInstance, inferInstance, inferInstance,
      hR_ne, rangeFactorization (g ∘ f), ⟨hfR_cont, fun x x' heq ↦
        hf.2 x x' (hg.injective (congr_arg Subtype.val heq))⟩, hR_dim⟩)

/-- **Polyhedral attainment of `widimEps d ε`**: on a nonempty compact space $X$ with compatible
metric $d$ and $\varepsilon > 0$, there exist a nonempty compact metrizable space $P$ and a
non-strict $(d, \varepsilon)$-width map $f : X \to P$ with
`coveringDim P = (widimEps d ε : WithBot ℕ∞)`. -/
theorem exists_compact_metrizable_isEpsWidimMap_coveringDim_eq {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Type v) (_ : TopologicalSpace P) (_ : CompactSpace P)
      (_ : TopologicalSpace.MetrizableSpace P) (_ : Nonempty P) (f : X → P),
      IsEpsWidimMap d ε f ∧ coveringDim P = (widimEps d ε : WithBot ℕ∞) := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (widimEps_lt_top hd hε).ne
  have hex : ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : CompactSpace Q)
      (_ : TopologicalSpace.MetrizableSpace Q) (_ : Nonempty Q) (g : X → Q),
      IsEpsWidimMap d ε g ∧ coveringDim Q ≤ (k : WithBot ℕ∞) := by
    by_contra hno; push Not at hno
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ widimEps d ε :=
      le_sInf fun m ⟨Q, tQ, cQ, mQ, neQ, g, hg, hm⟩ ↦ by
        by_cases hmk : m ≤ (k : ℕ∞)
        · exact False.elim ((hno Q tQ cQ mQ neQ g hg).not_ge
            (hm.trans (WithBot.coe_le_coe.mpr hmk)))
        · exact Order.add_one_le_of_lt (not_le.mp hmk)
    exact (Nat.cast_lt.mpr (Nat.lt_succ_self k)).not_ge (hge.trans_eq hk.symm)
  obtain ⟨Q, tQ, cQ, mQ, neQ, g, hg, hQ_le⟩ := hex
  let _ := tQ; let _ := cQ; let _ := mQ
  let P : Type v := ULift.{v} Q
  have : CompactSpace P := Homeomorph.ulift.symm.compactSpace
  have : TopologicalSpace.MetrizableSpace P :=
    (Homeomorph.ulift : P ≃ₜ Q).isEmbedding.metrizableSpace
  have hneP : Nonempty P := Nonempty.map ULift.up neQ
  let f : X → P := ULift.up ∘ g
  have hf : IsEpsWidimMap d ε f :=
    ⟨continuous_uliftUp.comp hg.1, fun x x' h ↦ hg.2 x x' (ULift.up_injective h)⟩
  have hP_le : coveringDim P ≤ (widimEps d ε : WithBot ℕ∞) := by
    rw [Homeomorph.ulift.coveringDim_congr, ← hk]
    exact hQ_le
  exact ⟨P, inferInstance, inferInstance, inferInstance, hneP, f, hf,
    le_antisymm hP_le (widimEps_le_coveringDim_of_isEpsWidimMap hd hf)⟩

/-- Upper bound `(widimEps d ε : WithBot ℕ∞) ≤ coveringDim X` on a nonempty compact space with
compatible metric $d$ and $\varepsilon > 0$. -/
theorem widimEps_le_coveringDim {X : Type u} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε : ℝ} (hε : 0 < ε) :
    (widimEps d ε : WithBot ℕ∞) ≤ coveringDim X :=
  (WithBot.coe_le_coe.mpr (widimEps_le_widimWith d ε)).trans
    (Dynamics.widimWith_le_coveringDim hd hε)

/-- **Small-scale convergence of `widimEps d ε` to `coveringDim X`** as $\varepsilon \to 0^+$. -/
theorem tendsto_widimEps_nhdsGT_zero {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) :
    Tendsto (fun ε : ℝ ↦ (widimEps d ε : WithBot ℕ∞)) (𝓝[>] 0) (𝓝 (coveringDim X)) := by
  have hc : Continuous (fun ε : ℝ ↦ 2 * ε) := continuous_const.mul continuous_id
  have hmul2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds,
        Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ mul_pos two_pos hε⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((Dynamics.tendsto_widimWith_nhdsGT_zero hd).comp hmul2)
    (Dynamics.tendsto_widimWith_nhdsGT_zero hd)
    (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦
      WithBot.coe_le_coe.mpr (widimWith_le_widimEps_of_lt d (lt_two_mul_self hε)))
    (Eventually.of_forall fun ε ↦ WithBot.coe_le_coe.mpr (widimEps_le_widimWith d ε))

/-! ### Product subadditivity and cube evaluation -/

private lemma hasCoveringDimLE_prod_compact_metric {P Q : Type*} [PseudoMetricSpace P]
    [CompactSpace P] [PseudoMetricSpace Q] [CompactSpace Q] {m n : ℕ}
    (hP : HasCoveringDimLE P m) (hQ : HasCoveringDimLE Q n) :
    HasCoveringDimLE (P × Q) (m + n) := by
  rw [Metric.hasCoveringDimLE_iff_hasOstrandColoring] at hP hQ ⊢
  intro ε hε k
  obtain ⟨C₁, hC₁fin, hC₁disj, hC₁prop, hC₁cov⟩ := hP ε hε (n + k)
  obtain ⟨C₂, hC₂fin, hC₂disj, hC₂prop, hC₂cov⟩ := hQ ε hε (m + k)
  have hlen : m + n + 1 + k = m + 1 + (n + k) := by omega
  have hlen₂ : n + 1 + (m + k) = m + 1 + (n + k) := by omega
  let e₁ : Fin (m + n + 1 + k) ≃ Fin (m + 1 + (n + k)) := finCongr hlen
  let e₂ : Fin (m + n + 1 + k) ≃ Fin (n + 1 + (m + k)) := finCongr (hlen.trans hlen₂.symm)
  let C : Fin (m + n + 1 + k) → Set (Set (P × Q)) := fun c ↦
    Set.image2 (· ×ˢ ·) (C₁ (e₁ c)) (C₂ (e₂ c))
  refine ⟨C, fun c ↦ (hC₁fin (e₁ c)).image2 _ (hC₂fin (e₂ c)), fun c _ h₁ _ h₂ hne ↦ ?_,
    fun c _ hF ↦ ?_, fun ⟨p, q⟩ ↦ ?_⟩
  · rcases h₁ with ⟨F₁, hF₁, G₁, hG₁, rfl⟩; rcases h₂ with ⟨F₂, hF₂, G₂, hG₂, rfl⟩
    by_cases hFG : F₁ = F₂
    · subst hFG
      have hGne : G₁ ≠ G₂ := fun h ↦ hne (congr_arg (F₁ ×ˢ ·) h)
      exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
        Set.disjoint_left.mp (hC₂disj (e₂ c) hG₁ hG₂ hGne) hz₁.2 hz₂.2
    · exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
        Set.disjoint_left.mp (hC₁disj (e₁ c) hF₁ hF₂ hFG) hz₁.1 hz₂.1
  · rcases hF with ⟨F, hF, G, hG, rfl⟩
    obtain ⟨hFcl, _, hFd⟩ := hC₁prop (e₁ c) F hF
    obtain ⟨hGcl, _, hGd⟩ := hC₂prop (e₂ c) G hG
    refine ⟨hFcl.prod hGcl, isCompact_univ.isBounded.subset (subset_univ _),
      Metric.diam_le_of_forall_dist_le hε.le fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    rw [Prod.dist_eq]
    exact max_le ((Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _))
      hz₁.1 hz₂.1).trans hFd)
      ((Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _))
      hz₁.2 hz₂.2).trans hGd)
  · let S₁ : Set (Fin (m + n + 1 + k)) := {c | ∃ F ∈ C₁ (e₁ c), p ∈ F}
    let S₂ : Set (Fin (m + n + 1 + k)) := {c | ∃ G ∈ C₂ (e₂ c), q ∈ G}
    have hS₁ : n + k + 1 ≤ S₁.ncard := by
      have himg : e₁ '' S₁ = {c | ∃ F ∈ C₁ c, p ∈ F} := by
        ext c; simp only [mem_image, S₁, mem_ofPred_eq]
        refine ⟨?_, fun hc ↦ ⟨e₁.symm c, by simpa using hc, e₁.apply_symm_apply c⟩⟩
        rintro ⟨a, ha, rfl⟩; exact ha
      rw [← Set.ncard_image_of_injective S₁ e₁.injective, himg]; exact hC₁cov p
    have hS₂ : m + k + 1 ≤ S₂.ncard := by
      have himg : e₂ '' S₂ = {c | ∃ G ∈ C₂ c, q ∈ G} := by
        ext c; simp only [mem_image, S₂, mem_ofPred_eq]
        refine ⟨?_, fun hc ↦ ⟨e₂.symm c, by simpa using hc, e₂.apply_symm_apply c⟩⟩
        rintro ⟨a, ha, rfl⟩; exact ha
      rw [← Set.ncard_image_of_injective S₂ e₂.injective, himg]; exact hC₂cov q
    have hunion : (S₁ ∪ S₂).ncard ≤ m + n + 1 + k :=
      (Set.ncard_le_ncard (subset_univ _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
    have hinter := Set.ncard_inter_add_ncard_union S₁ S₂
    have hsub : S₁ ∩ S₂ ⊆ {c | ∃ H ∈ C c, (p, q) ∈ H} := fun c ⟨⟨F, hF, hp⟩, ⟨G, hG, hq⟩⟩ ↦
      ⟨F ×ˢ G, ⟨F, hF, G, hG, rfl⟩, hp, hq⟩
    have hle := Set.ncard_le_ncard hsub
    omega

/-- **Binary $\ell^\infty$-product subadditivity of `widimEps`** on nonempty compact spaces. -/
theorem widimEps_prod_le {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    (hdX : TopologicalSpace.IsCompatibleMetric dX) (hdY : TopologicalSpace.IsCompatibleMetric dY)
    {ε : ℝ} (hε : 0 < ε) :
    widimEps (fun p q : X × Y ↦ max (dX p.1 q.1) (dY p.2 q.2)) ε ≤
      widimEps dX ε + widimEps dY ε := by
  obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp (widimEps_lt_top hdX hε).ne
  obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.mp (widimEps_lt_top hdY hε).ne
  obtain ⟨P₁, t₁, c₁, m₁, ne₁, f₁, hf₁, hdim₁⟩ :=
    exists_compact_metrizable_isEpsWidimMap_coveringDim_eq.{u, 0} hdX hε
  obtain ⟨P₂, t₂, c₂, m₂, ne₂, f₂, hf₂, hdim₂⟩ :=
    exists_compact_metrizable_isEpsWidimMap_coveringDim_eq.{v, 0} hdY hε
  let _ := t₁; let _ := c₁; let _ := m₁; let _ := t₂; let _ := c₂; let _ := m₂
  let _ : MetricSpace P₁ := TopologicalSpace.metrizableSpaceMetric P₁
  let _ : MetricSpace P₂ := TopologicalSpace.metrizableSpaceMetric P₂
  rw [← hk₁] at hdim₁ ⊢; rw [← hk₂] at hdim₂ ⊢; rw [← Nat.cast_add]
  have hne : Nonempty (P₁ × P₂) := @instNonemptyProd _ _ ne₁ ne₂
  have hprod_dim : coveringDim (P₁ × P₂) ≤ ((k₁ + k₂ : ℕ) : WithBot ℕ∞) :=
    coveringDim_le_iff.mpr (hasCoveringDimLE_prod_compact_metric
      (coveringDim_le_iff.mp hdim₁.le) (coveringDim_le_iff.mp hdim₂.le))
  exact sInf_le ⟨P₁ × P₂, inferInstance, inferInstance, inferInstance, hne, Prod.map f₁ f₂,
    ⟨hf₁.1.prodMap hf₂.1, fun p q h ↦ max_le (hf₁.2 p.1 q.1 (congr_arg Prod.fst h))
      (hf₂.2 p.2 q.2 (congr_arg Prod.snd h))⟩, hprod_dim⟩

private lemma widimEps_pi_fin_le :
    ∀ (n : ℕ) {B : Fin (n + 1) → Type u} [∀ k, TopologicalSpace (B k)]
      [∀ k, CompactSpace (B k)] [∀ k, Nonempty (B k)] {d : ∀ k, B k → B k → ℝ}
      (_ : ∀ k, TopologicalSpace.IsCompatibleMetric (d k)) {ε : ℝ} (_ : 0 < ε),
      widimEps (fun x y : (∀ k : Fin (n + 1), B k) ↦
        Finset.univ.sup' Finset.univ_nonempty fun k ↦ d k (x k) (y k)) ε ≤
        ∑ k : Fin (n + 1), widimEps (d k) ε
  | 0, B, _, _, _, d, _, ε, _ => by
    have hle : widimEps (fun x y : (∀ k : Fin 1, B k) ↦
          Finset.univ.sup' Finset.univ_nonempty fun k ↦ d k (x k) (y k)) ε ≤
        widimEps (d 0) ε :=
      widimEps_le_of_imp_le (g := fun x : (∀ k : Fin 1, B k) ↦ x 0)
        (continuous_apply 0) (ε := ε) (δ := ε) fun x x' h ↦
          Finset.sup'_le _ _ fun k _ ↦ by rw [Fin.eq_zero k]; exact h
    simpa using hle
  | n + 1, B, _, _, _, d, hd, ε, hε => by
    let dInit : (∀ k : Fin (n + 1), B k.castSucc) →
        (∀ k : Fin (n + 1), B k.castSucc) → ℝ :=
      fun x y ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ d k.castSucc (x k) (y k)
    have hdInit : TopologicalSpace.IsCompatibleMetric dInit :=
      TopologicalSpace.IsCompatibleMetric.pi fun k ↦ hd k.castSucc
    let g : (∀ k : Fin (n + 2), B k) →
        (∀ k : Fin (n + 1), B k.castSucc) × B (Fin.last (n + 1)) :=
      fun x ↦ (fun k ↦ x k.castSucc, x (Fin.last (n + 1)))
    have hg_cont : Continuous g :=
      (continuous_pi fun k ↦ continuous_apply k.castSucc).prodMk
        (continuous_apply (Fin.last (n + 1)))
    calc widimEps (fun x y : (∀ k : Fin (n + 2), B k) ↦
          Finset.univ.sup' Finset.univ_nonempty fun k ↦ d k (x k) (y k)) ε
        ≤ widimEps (fun p q ↦ max (dInit p.1 q.1) (d (Fin.last (n + 1)) p.2 q.2)) ε :=
          widimEps_le_of_imp_le hg_cont fun x y h ↦ Finset.sup'_le _ _ fun k _ ↦
            Fin.lastCases ((le_max_right _ _).trans h) (fun j ↦
              ((Finset.le_sup' (fun i : Fin (n + 1) ↦
                d i.castSucc (x i.castSucc) (y i.castSucc))
                (Finset.mem_univ j)).trans (le_max_left _ _)).trans h) k
      _ ≤ widimEps dInit ε + widimEps (d (Fin.last (n + 1))) ε :=
          widimEps_prod_le hdInit (hd (Fin.last (n + 1))) hε
      _ ≤ (∑ k : Fin (n + 1), widimEps (d k.castSucc) ε) + widimEps (d (Fin.last (n + 1))) ε :=
          add_le_add (widimEps_pi_fin_le n (fun k ↦ hd k.castSucc) hε) le_rfl
      _ = ∑ k : Fin (n + 2), widimEps (d k) ε :=
          (Fin.sum_univ_castSucc fun k : Fin (n + 2) ↦ widimEps (d k) ε).symm

/-- **Finite $\ell^\infty$-product subadditivity of `widimEps`** on nonempty compact spaces. -/
theorem widimEps_pi_le {ι : Type w} [Fintype ι] [Nonempty ι] {A : ι → Type u}
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, Nonempty (A i)]
    {d : ∀ i, A i → A i → ℝ} (hd : ∀ i, TopologicalSpace.IsCompatibleMetric (d i))
    {ε : ℝ} (hε : 0 < ε) :
    widimEps (fun x y : (∀ i, A i) ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i (x i) (y i)) ε ≤
      ∑ i : ι, widimEps (d i) ε := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  let n : ℕ := Fintype.card ι - 1
  let e : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq (by omega)).symm
  let g : (∀ i : ι, A i) → (∀ k : Fin (n + 1), A (e k)) := fun x k ↦ x (e k)
  calc widimEps (fun x y : (∀ i, A i) ↦
        Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i (x i) (y i)) ε
      ≤ widimEps (fun x y : (∀ k : Fin (n + 1), A (e k)) ↦
          Finset.univ.sup' Finset.univ_nonempty fun k ↦ d (e k) (x k) (y k)) ε :=
        widimEps_le_of_imp_le (g := g) (continuous_pi fun k ↦ continuous_apply (e k))
          fun x y h ↦ Finset.sup'_le _ _ fun i _ ↦ by
            have hi : d i (x i) (y i) =
                d (e (e.symm i)) (g x (e.symm i)) (g y (e.symm i)) := by
              change d i (x i) (y i) = d (e (e.symm i)) (x (e (e.symm i))) (y (e (e.symm i)))
              rw [e.apply_symm_apply]
            exact hi ▸ (Finset.le_sup' (fun k : Fin (n + 1) ↦ d (e k) (g x k) (g y k))
              (Finset.mem_univ (e.symm i))).trans h
    _ ≤ ∑ k : Fin (n + 1), widimEps (d (e k)) ε := widimEps_pi_fin_le n (fun k ↦ hd (e k)) hε
    _ = ∑ i : ι, widimEps (d i) ε := e.sum_comp (fun i ↦ widimEps (d i) ε)

/-- **Lebesgue cube lemma for non-strict width dimension**: for $0 < \varepsilon < \tau$ and
$n \in \mathbb{N}$, $\mathrm{Widim}_\varepsilon([0, \tau]^n, d_{\ell^\infty}) = n$. -/
theorem widimEps_pi_Icc_const {ε τ : ℝ} (hε : 0 < ε) (hετ : ε < τ) (n : ℕ) :
    widimEps (dist : (Fin n → Icc (0 : ℝ) τ) → (Fin n → Icc (0 : ℝ) τ) → ℝ) ε = (n : ℕ∞) := by
  let ε' : ℝ := (ε + τ) / 2
  have hlt1 : ε < ε' := by dsimp [ε']; linarith
  have hlt2 : ε' < τ := by dsimp [ε']; linarith
  have h1 : (n : ℕ∞) ≤ widimEps dist ε :=
    (Metric.widim_pi_Icc_const (hε.trans hlt1) hlt2 n).symm.trans_le
      (widimWith_le_widimEps_of_lt dist hlt1)
  have h2 : widimEps dist ε ≤ (n : ℕ∞) :=
    (widimEps_le_widimWith dist ε).trans_eq (Metric.widim_pi_Icc_const hε hετ n)
  exact le_antisymm h2 h1

/-- **Unit-cube specialization of `widimEps_pi_Icc_const`**: for $0 < \varepsilon < 1$ and
$n \in \mathbb{N}$, $\mathrm{Widim}_\varepsilon([0, 1]^n, d_{\ell^\infty}) = n$. -/
theorem widimEps_unitCube {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    widimEps (dist : (Fin n → Icc (0 : ℝ) 1) → (Fin n → Icc (0 : ℝ) 1) → ℝ) ε = (n : ℕ∞) :=
  widimEps_pi_Icc_const hε hε1 n

/-- Upper bound $\mathrm{Widim}_\varepsilon([0, \tau]^n, d_{\ell^\infty}) \le n$ for all
$\varepsilon > 0$ and $\tau \ge 0$. -/
theorem widimEps_pi_Icc_const_le {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 ≤ τ) (n : ℕ) :
    widimEps (dist : (Fin n → Icc (0 : ℝ) τ) → (Fin n → Icc (0 : ℝ) τ) → ℝ) ε ≤ (n : ℕ∞) :=
  (widimEps_le_widimWith dist ε).trans (Metric.widim_pi_Icc_le (fun _ ↦ hτ) hε)

end Papers.arxiv_2602_22643
