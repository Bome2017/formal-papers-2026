module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Well-posed by Design: Learning Constitutive Laws from Velocity Data using Convex Neural
   Network Potentials", arXiv:2610.07236 (v1), https://arxiv.org/abs/2610.07236v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.Sobolev.Duality.Basic
public import PaperLib.Analysis.Sobolev.WkpReflexive
public import PaperLib.Analysis.Variational.DirectMethod
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Well-Posedness of Convex Coercive Energy Functionals on Sobolev Subspaces

Formalization of Section 2.2 (`thm:well-posed`, lines 263–276) of arXiv:2610.07236v1 on canonical
`TauCeti.W1p` Sobolev spaces and closed vector-valued subspaces thereof:
- Reflexivity (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ·)`) of finite `PiLp`
  products of reflexive spaces, and in particular of the vector-valued Sobolev space
  $W^{1,r}(\Omega; \mathbb{R}^d)$ (`VectorSobolev d Ω r`) and every closed subspace `V`.
- Equivalence between sequential norm-coercivity ($\|\mathbf{u}_n\|_V \to \infty \implies
  \mathcal{F}(\mathbf{u}_n) \to \infty$) and `TauCeti.IsNormCoercive`.
- Existence and uniqueness of minimizers for convex, lower semicontinuous, coercive energy
  functionals $\mathcal{F} : V \to \mathbb{R}$ (`exists_minimizer_of_convex_coercive`,
  `existsUnique_minimizer_of_strictConvex_coercive`), plus corollaries for continuous and
  Fréchet-differentiable functionals and unconditional uniqueness under strict convexity.

## Main declarations

- `Papers.arxiv_2610_07236.VectorSobolev`: $W^{1,r}(\Omega; \mathbb{R}^d)$ over
  `TauCeti.W1p volume Ω (ENNReal.ofReal r)`.
- `Papers.arxiv_2610_07236.IsSeqCoercive`: sequential coercivity predicate
  $\|\mathbf{u}_n\|_V \to \infty \implies \mathcal{F}(\mathbf{u}_n) \to \infty$.
- `Papers.arxiv_2610_07236.surjective_inclusionInDoubleDual_vectorSobolev`: reflexivity of
  $W^{1,r}(\Omega; \mathbb{R}^d)$ for $r > 1$.
- `Papers.arxiv_2610_07236.exists_minimizer_of_convex_coercive`,
  `Papers.arxiv_2610_07236.unique_minimizer_of_strictConvex`,
  `Papers.arxiv_2610_07236.existsUnique_minimizer_of_strictConvex_coercive`,
  `Papers.arxiv_2610_07236.exists_minimizer_of_convex_continuous_coercive`,
  `Papers.arxiv_2610_07236.exists_minimizer_of_convex_differentiable_coercive`:
  Theorem 2.1 (`thm:well-posed`) and smooth/continuous specializations.

## Source correspondence

- `main.tex` (`arXiv:2610.07236v1`), `L263-276`.

## Formalization notes

- Theorem 2.1 (`thm:well-posed`, `L263-265`) states existence of a minimizer assuming only
  convexity and coercivity of $\mathcal{F} : V \to \mathbb{R}$ on a closed subspace
  $V \subseteq W^{1,r}(\Omega)$ ($r > 1$), omitting lower semicontinuity (or continuity /
  differentiability, cf. `L228` and Evans §8.2). Without lower semicontinuity, an unbounded
  linear functional $\ell$ on $W^{1,2}(B(0,1))$ produces a strictly convex, coercive functional
  $\mathcal{F}(u) = \|u\|^2 + |\ell(u) - 1|$ with no minimizer (formalized in
  `SharpnessCounterexamples.lean`). Here `exists_minimizer_of_convex_coercive` supplies the sharp
  `LowerSemicontinuous` hypothesis (together with `Continuous` and `Differentiable` corollaries).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07236

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

/-! ### Reflexivity of Finite Products and Vector Sobolev Spaces -/

section ReflexiveProducts

/-- Finite dependent product `Fin d → X` of a reflexive real normed space is reflexive. -/
theorem surjective_inclusionInDoubleDual_finPi {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (d : ℕ) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Fin d → X)) := by
  induction d with
  | zero =>
    exact TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  | succ n ih =>
    let e : (Fin (n + 1) → X) ≃L[ℝ] X × (Fin n → X) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun (p : X × (Fin n → X)) ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ by
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        right_inv := fun ⟨x, g⟩ ↦ Prod.ext rfl rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun :=
          (continuous_apply (0 : Fin (n + 1))).prodMk
            (continuous_pi fun i ↦ continuous_apply i.succ)
        continuous_invFun := continuous_pi fun i ↦ by
          cases i using Fin.cases with
          | zero => exact continuous_fst
          | succ j =>
            change Continuous fun p : X × (Fin n → X) ↦ p.2 j
            exact (continuous_apply j).comp continuous_snd }
    exact e.surjective_inclusionInDoubleDual_iff.mpr (Prod.surjective_inclusionInDoubleDual hX ih)

/-- Any finite `PiLp q` space over a reflexive real Banach space `X` (`1 ≤ q ≤ ∞`) is reflexive. -/
theorem surjective_inclusionInDoubleDual_piLp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (PiLp q (fun _ : Fin d ↦ X))) :=
  (PiLp.continuousLinearEquiv q ℝ (fun _ : Fin d ↦ X)).surjective_inclusionInDoubleDual_iff.mpr
    (surjective_inclusionInDoubleDual_finPi hX d)

/-- Canonical vector-valued first-order Sobolev space $W^{1,r}(\Omega; \mathbb{R}^d)$ for
finite $r \ge 1$ (`Fact (1 ≤ ENNReal.ofReal r)`). -/
abbrev VectorSobolev (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    [Fact (1 ≤ ENNReal.ofReal r)] :=
  PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ TauCeti.W1p volume Ω (ENNReal.ofReal r))

/-- Reflexivity of $W^{1,r}(\Omega; \mathbb{R}^d)$ for every $r > 1$ and every open set
$\Omega \subseteq \mathbb{R}^d$. -/
theorem surjective_inclusionInDoubleDual_vectorSobolev {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (VectorSobolev d Ω r)) := by
  have hp_lt : 1 < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr
  have hW1p : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (TauCeti.W1p volume Ω (ENNReal.ofReal r))) :=
    TauCeti.W1p.surjective_inclusionInDoubleDual hp_lt ENNReal.ofReal_ne_top
  exact surjective_inclusionInDoubleDual_piLp hW1p d (ENNReal.ofReal r)

/-- Every closed linear subspace `V` of $W^{1,r}(\Omega; \mathbb{R}^d)$ ($r > 1$) is reflexive. -/
theorem surjective_inclusionInDoubleDual_closedSubspace {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)]
    (V : Submodule ℝ (VectorSobolev d Ω r)) (hV : IsClosed (V : Set (VectorSobolev d Ω r))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) :=
  V.surjective_inclusionInDoubleDual hV
    (surjective_inclusionInDoubleDual_vectorSobolev Ω hr)

end ReflexiveProducts

/-! ### Sequential Coercivity and Theorem 2.1 (`thm:well-posed`) -/

section CoercivityAndWellPosedness

/-- Sequential coercivity as stated in Theorem 2.1 (`L264`): for every sequence `u` with
`‖u n‖ → ∞`, `F (u n) → ∞`. -/
def IsSeqCoercive {X : Type*} [Norm X] (F : X → ℝ) : Prop :=
  ∀ u : ℕ → X, Tendsto (fun n ↦ ‖u n‖) atTop atTop → Tendsto (F ∘ u) atTop atTop

theorem isSeqCoercive_def {X : Type*} [Norm X] (F : X → ℝ) :
    IsSeqCoercive F =
      (∀ u : ℕ → X, Tendsto (fun n ↦ ‖u n‖) atTop atTop → Tendsto (F ∘ u) atTop atTop) := by
  rfl

@[simp, grind =]
theorem isSeqCoercive_iff {X : Type*} [Norm X] {F : X → ℝ} :
    IsSeqCoercive F ↔
      ∀ u : ℕ → X, Tendsto (fun n ↦ ‖u n‖) atTop atTop → Tendsto (F ∘ u) atTop atTop := Iff.rfl

/-- Sequential coercivity is equivalent to `TauCeti.IsNormCoercive` (boundedness of all real
sublevel sets). -/
theorem isSeqCoercive_iff_isNormCoercive {X : Type*} [SeminormedAddCommGroup X] {F : X → ℝ} :
    IsSeqCoercive F ↔ TauCeti.IsNormCoercive (fun x : X ↦ (F x : EReal)) := by
  rw [isSeqCoercive_def, TauCeti.isNormCoercive_def]
  constructor
  · intro hF t
    by_contra hnot
    rw [isBounded_iff_forall_norm_le] at hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ x : X, F x ≤ t ∧ (n : ℝ) < ‖x‖ := fun n ↦ by
      obtain ⟨x, hx, hnx⟩ := hnot (n : ℝ)
      exact ⟨x, EReal.coe_le_coe_iff.mp hx, hnx⟩
    choose u huF huNorm using hex
    have hnorm_top : Tendsto (fun n : ℕ ↦ ‖u n‖) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (huNorm n).le) tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hF u hnorm_top).eventually_gt_atTop t)
    linarith [show t < F (u N) from hN N le_rfl, huF N]
  · intro hF u hnorm
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hF b)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hnorm.eventually_gt_atTop R)
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra! hlt
    have hle := hR (u n) (EReal.coe_le_coe_iff.mpr hlt.le)
    linarith [hN n hn]

theorem IsSeqCoercive.isNormCoercive {X : Type*} [SeminormedAddCommGroup X] {F : X → ℝ}
    (hF : IsSeqCoercive F) : TauCeti.IsNormCoercive (fun x : X ↦ (F x : EReal)) :=
  isSeqCoercive_iff_isNormCoercive.mp hF

/-- Unconditional uniqueness of minimizers for any strictly convex functional (`L268-276`), with
no topology or reflexivity assumption required. -/
theorem unique_minimizer_of_strictConvex {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {F : X → ℝ} (hF : StrictConvexOn ℝ Set.univ F)
    {u₁ u₂ : X} (h₁ : IsMinOn F Set.univ u₁) (h₂ : IsMinOn F Set.univ u₂) : u₁ = u₂ :=
  hF.eq_of_isMinOn h₁ h₂ (mem_univ u₁) (mem_univ u₂)

/-- Existence of a minimizer on any reflexive real normed space for a convex, lower
semicontinuous, sequentially coercive functional. -/
theorem exists_minimizer_of_reflexive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hV_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {F : V → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_lsc : LowerSemicontinuous F)
    (hF_coer : IsSeqCoercive F) :
    ∃ u₀ : V, IsMinOn F Set.univ u₀ := by
  let φ : V → EReal := fun u ↦ (F u : EReal)
  have hφ_conv : Convex ℝ {p : V × ℝ | φ p.1 ≤ p.2} := by
    simpa only [mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hF_conv
  have hφ_lsc : LowerSemicontinuous φ :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hF_lsc fun _ _ hab ↦
      EReal.coe_le_coe_iff.mpr hab
  obtain ⟨u₀, -, hu₀, -⟩ := TauCeti.exists_isMinOn_of_convex_epigraph hV_refl
    Set.univ_nonempty isClosed_univ convex_univ hφ_conv hφ_lsc
    (Or.inr (hF_coer.isNormCoercive.isNormCoerciveOn Set.univ))
  exact ⟨u₀, isMinOn_iff.mpr fun u _ ↦ EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hu₀ u (mem_univ u))⟩

/-- **Theorem 2.1 (`thm:well-posed`, vector-valued existence)**: for any open domain
$\Omega \subseteq \mathbb{R}^d$, $r > 1$, and closed subspace $V \subseteq W^{1,r}(\Omega;
\mathbb{R}^d)$, every convex, lower semicontinuous, sequentially coercive functional
$\mathcal{F} : V \to \mathbb{R}$ attains a minimizer in $V$. -/
theorem exists_minimizer_of_convex_coercive {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)]
    (V : Submodule ℝ (VectorSobolev d Ω r)) (hV : IsClosed (V : Set (VectorSobolev d Ω r)))
    {F : V → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_lsc : LowerSemicontinuous F)
    (hF_coer : IsSeqCoercive F) :
    ∃ u₀ : V, IsMinOn F Set.univ u₀ :=
  exists_minimizer_of_reflexive
    (surjective_inclusionInDoubleDual_closedSubspace Ω hr V hV) hF_conv hF_lsc hF_coer

/-- Every closed linear subspace `V` of scalar $W^{1,r}(\Omega)$ ($r > 1$) is reflexive. -/
theorem surjective_inclusionInDoubleDual_scalarClosedSubspace {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)]
    (V : Submodule ℝ (TauCeti.W1p volume Ω (ENNReal.ofReal r)))
    (hV : IsClosed (V : Set (TauCeti.W1p volume Ω (ENNReal.ofReal r)))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) := by
  have hp_lt : 1 < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr
  exact V.surjective_inclusionInDoubleDual hV
    (TauCeti.W1p.surjective_inclusionInDoubleDual hp_lt ENNReal.ofReal_ne_top)

/-- **Theorem 2.1 (`thm:well-posed`, scalar Sobolev version)**: existence of a minimizer on any
closed subspace $V \subseteq W^{1,r}(\Omega)$ ($r > 1$). -/
theorem exists_minimizer_scalarSobolev {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)]
    (V : Submodule ℝ (TauCeti.W1p volume Ω (ENNReal.ofReal r)))
    (hV : IsClosed (V : Set (TauCeti.W1p volume Ω (ENNReal.ofReal r))))
    {F : V → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_lsc : LowerSemicontinuous F)
    (hF_coer : IsSeqCoercive F) :
    ∃ u₀ : V, IsMinOn F Set.univ u₀ :=
  exists_minimizer_of_reflexive
    (surjective_inclusionInDoubleDual_scalarClosedSubspace Ω hr V hV) hF_conv hF_lsc hF_coer

/-- **Theorem 2.1 (`thm:well-posed`, existence and uniqueness)**: under strict convexity, lower
semicontinuity, and sequential coercivity on a closed subspace $V \subseteq W^{1,r}(\Omega;
\mathbb{R}^d)$ ($r > 1$), $\mathcal{F}$ admits a unique minimizer in $V$. -/
theorem existsUnique_minimizer_of_strictConvex_coercive {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)]
    (V : Submodule ℝ (VectorSobolev d Ω r)) (hV : IsClosed (V : Set (VectorSobolev d Ω r)))
    {F : V → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_lsc : LowerSemicontinuous F)
    (hF_coer : IsSeqCoercive F) :
    ∃! u₀ : V, IsMinOn F Set.univ u₀ := by
  obtain ⟨u₀, hu₀⟩ := exists_minimizer_of_convex_coercive Ω hr V hV hF_strict.convexOn
    hF_lsc hF_coer
  exact ⟨u₀, hu₀, fun u hu ↦ unique_minimizer_of_strictConvex hF_strict hu hu₀⟩

/-- **Continuous specialization of Theorem 2.1**: any convex, continuous, sequentially coercive
functional on a closed subspace $V \subseteq W^{1,r}(\Omega; \mathbb{R}^d)$ ($r > 1$) attains a
minimizer in $V$. -/
theorem exists_minimizer_of_convex_continuous_coercive {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)]
    (V : Submodule ℝ (VectorSobolev d Ω r)) (hV : IsClosed (V : Set (VectorSobolev d Ω r)))
    {F : V → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_cont : Continuous F)
    (hF_coer : IsSeqCoercive F) :
    ∃ u₀ : V, IsMinOn F Set.univ u₀ :=
  exists_minimizer_of_convex_coercive Ω hr V hV hF_conv hF_cont.lowerSemicontinuous hF_coer

/-- **Smooth specialization of Theorem 2.1** (cf. `L228`): any convex, Fréchet-differentiable,
sequentially coercive functional on a closed subspace $V \subseteq W^{1,r}(\Omega; \mathbb{R}^d)$
($r > 1$) attains a minimizer in $V$ (and uniquely if strictly convex). -/
theorem exists_minimizer_of_convex_differentiable_coercive {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)]
    (V : Submodule ℝ (VectorSobolev d Ω r)) (hV : IsClosed (V : Set (VectorSobolev d Ω r)))
    {F : V → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F)
    (hF_coer : IsSeqCoercive F) :
    ∃ u₀ : V, IsMinOn F Set.univ u₀ :=
  exists_minimizer_of_convex_coercive Ω hr V hV hF_conv hF_diff.continuous.lowerSemicontinuous
    hF_coer

end CoercivityAndWellPosedness

end Papers.arxiv_2610_07236

