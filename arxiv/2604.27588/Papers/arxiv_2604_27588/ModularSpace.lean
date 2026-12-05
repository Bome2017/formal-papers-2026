module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   César López-Pastor, Tatiana Pedraza, and Jesús Rodríguez-López,
   "Quasi-pseudometric modular spaces as Q-categories", arXiv:2604.27588 (v1),
   https://arxiv.org/abs/2604.27588 (Filomat 39, no. 19 (2025), 6693-6710,
   DOI: 10.2298/FIL2519693L). Original paper copyright (c) 2025 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Topology.UniformSpace.QuasiMetrizable
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Topology.Order.LeftRightNhds

/-!
# Quasi-Pseudometric Modular Spaces

Formalization of Section 2 of *Quasi-pseudometric modular spaces as
$\mathscr{Q}$-categories* by César López-Pastor, Tatiana Pedraza, and Jesús Rodríguez-López
(`arXiv:2604.27588v1`).

We define quasi-pseudometric, quasi-metric, pseudometric, metric, and left-continuous modulars over
`Set.Ioi (0 : ℝ)` and `ℝ≥0∞`; establish canonical and standard modulars; prove time monotonicity;
construct the modular quasi-uniformity $\mathcal{W}_w$, its countable base $\{W_{1/n, 1/n}\}$,
and induced topology $\mathcal{T}(w)$; verify Chistyakov–Sebogodi's $d_w$ and the equivalence of
quasi-pseudomodulability and quasi-pseudometrizability; give the non-open ball example and
left-continuous openness; analyze Lipschitz, nonexpansive, and strongly uniformly continuous maps;
and build $\mathsf{QPMod}$, $\mathsf{QPMod}_n$, $\mathsf{LQPMod}$, $\mathsf{LQPMod}_n$,
$\mathscr{L} \dashv \mathscr{I}$, and the Remark `\label{rem:functor}` counterexample.

## Main declarations

- `IsQuasiPseudometricModular`, `IsQuasiMetricModular`, `IsPseudometricModular`, `IsMetricModular`,
  `IsLeftContinuousModular`, `isLeftContinuousModular_iff_iInf`,
  `IsQuasiPseudometricModular.antitone`: modular predicates, left-continuity infimum equivalence,
  and time monotonicity.
- `scaledModular`, `standardModular`: canonical and standard modulars induced by metrics.
- `modularEntourage`, `modularEntourageBase`, `modularCountableBase`, `modularQuasiUniformity`,
  `modularTopology`, `modularBall`: modular quasi-uniformity, countable base, and topology.
- `chistyakovExtDist`, `IsQuasiPseudomodulable`,
  `isQuasiPseudomodulable_iff_isQuasiPseudometrizable`: induced extended quasi-pseudometric and
  quasi-pseudomodulability characterization.
- `NonOpenBallPt`, `nonOpenBallModular`, `not_isOpen_nonOpenBallModular`,
  `isOpen_modularBall_of_isLeftContinuousModular`: non-open ball witness and openness under
  left-continuity.
- `IsModularLipschitz`, `IsModularNonexpansive`, `IsStronglyUniformContinuous`,
  `IsQuasiPseudometricLipschitz`, `standardModular_lipschitz_tfae`: morphism hierarchy.
- `QPModSpace`, `LQPModSpace`, `QPModN`, `LQPModN`, `leftRegularization`,
  `leftRegularizationFunctor`, `leftRegularizationAdjunction`, `instReflectiveLqpmodInclusion`,
  `leftRegularizationFunctorN`, `stepModular`: modular categories, reflector, and counterexample.

## Source correspondence

Corresponds to Section 2 of `ModularQPM.tex` (`arXiv:2604.27588v1`):
- `\label{def:qpmm}`: `IsQuasiPseudometricModular`, `IsQuasiMetricModular`,
  `IsPseudometricModular`, `IsMetricModular`, `IsLeftContinuousModular`,
  `isLeftContinuousModular_iff_iInf`.
- `\label{ex: canonical modular}`: `scaledModular`, `standardModular`, and their modular theorems.
- `\label{prop:isotone}`: `IsQuasiPseudometricModular.antitone`.
- `\label{prop: W base uniformity}`: `modularEntourage`, `modularEntourageBase`,
  `modularQuasiUniformity`, `modularCountableBase`, `isQuasiUniformity_modularQuasiUniformity`,
  `isQuasiUniformityBase_modularCountableBase`, `isSymmetricUniformity_modularQuasiUniformity`.
- Induced topology & `\label{ex:topology_sqpmm}`: `modularTopology`, `modularBall`,
  `mem_nhds_modularTopology_iff`, `modularBall_standardModular`, `modularTopology_standardModular`.
- Chistyakov–Sebogodi remark & `\label{thm:qpm}`: `chistyakovExtDist`,
  `isExtQuasiPseudometric_chistyakovExtDist`, `extQuasiPseudometricUniformity_chistyakovExtDist`,
  `extQuasiPseudometricTopology_chistyakovExtDist`, `IsQuasiPseudomodulable`,
  `isQuasiPseudomodulable_iff_isQuasiPseudometrizable`.
- Non-open ball example & left-continuous open balls: `NonOpenBallPt`, `nonOpenBallModular`,
  `isMetricModular_nonOpenBallModular`, `not_isOpen_nonOpenBallModular`,
  `isOpen_modularBall_of_isLeftContinuousModular`.
- Morphism definitions & propositions: `IsModularLipschitz`, `IsModularNonexpansive`,
  `IsStronglyUniformContinuous`, `IsQuasiPseudometricLipschitz`, `standardModular_lipschitz_tfae`.
- Reflective subcategory & `\label{rem:functor}`: `QPModSpace`, `LQPModSpace`, `QPModN`,
  `LQPModN`, `lqpmodInclusion`, `leftRegularization`, `leftRegularizationFunctor`,
  `leftRegularizationAdjunction`, `instReflectiveLqpmodInclusion`, `leftRegularizationFunctorN`,
  `stepModular`, `isMetricModular_stepModular`, `leftRegularization_stepModular`,
  `isModularNonexpansive_id_stepModular`,
  `not_isModularNonexpansive_id_stepModular_to_leftRegularization`.

## Formalization Notes

- **Remark `\label{rem:functor}` (`arXiv:2604.27588v1`)**: The remark writes that
  $i : (X, \widetilde{w}) \to (X, w)$ is not nonexpansive; in fact $w \le \widetilde{w}$ makes
  it nonexpansive, whereas $i : (X, w) \to (X, \widetilde{w})$ fails on `stepModular`
  (`not_isModularNonexpansive_id_stepModular_to_leftRegularization`).
-/

@[expose] public section

namespace Papers.arxiv_2604_27588

open CategoryTheory
open scoped ENNReal Topology

universe u

/-! ### Positive Real Time Operations -/

section PosRealHelpers

/-- Addition on the open positive real ray `Set.Ioi (0 : ℝ)`. -/
def posAdd (t s : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) := ⟨t.1 + s.1, add_pos t.2 s.2⟩
lemma posAdd_def (t s : Set.Ioi (0 : ℝ)) : posAdd t s = ⟨t.1 + s.1, add_pos t.2 s.2⟩ := rfl
@[simp, grind =] lemma val_posAdd (t s : Set.Ioi (0 : ℝ)) : (posAdd t s).1 = t.1 + s.1 := rfl
lemma posAdd_comm (t s : Set.Ioi (0 : ℝ)) : posAdd t s = posAdd s t := Subtype.ext (add_comm _ _)
lemma lt_posAdd_left (t s : Set.Ioi (0 : ℝ)) : t < posAdd t s :=
  Subtype.mk_lt_mk.mpr (lt_add_of_pos_right t.1 s.2)
lemma lt_posAdd_right (t s : Set.Ioi (0 : ℝ)) : s < posAdd t s :=
  Subtype.mk_lt_mk.mpr (lt_add_of_pos_left s.1 t.2)

/-- Halving on `Set.Ioi (0 : ℝ)`. -/
noncomputable def posHalf (t : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) := ⟨t.1 / 2, half_pos t.2⟩
@[simp, grind =] lemma val_posHalf (t : Set.Ioi (0 : ℝ)) : (posHalf t).1 = t.1 / 2 := rfl
@[simp, grind =] lemma posAdd_posHalf_self (t : Set.Ioi (0 : ℝ)) :
    posAdd (posHalf t) (posHalf t) = t := Subtype.ext (add_halves t.1)
lemma posHalf_lt (t : Set.Ioi (0 : ℝ)) : posHalf t < t := Subtype.mk_lt_mk.mpr (half_lt_self t.2)

/-- Positive scaling on `Set.Ioi (0 : ℝ)`. -/
def posMul (k t : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) := ⟨k.1 * t.1, mul_pos k.2 t.2⟩
@[simp, grind =] lemma val_posMul (k t : Set.Ioi (0 : ℝ)) : (posMul k t).1 = k.1 * t.1 := rfl

/-- Reciprocal positive real `1 / n` associated to a positive integer `n : ℕ+`. -/
noncomputable def posInvPNat (n : ℕ+) : Set.Ioi (0 : ℝ) :=
  ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr n.pos)⟩
@[simp, grind =] lemma val_posInvPNat (n : ℕ+) : (posInvPNat n).1 = 1 / (n : ℝ) := rfl

end PosRealHelpers

/-! ### Modular Predicates and Left-Continuity -/

section ModularDefs

variable {X : Type*}

/-- A function $w : (0, +\infty) \times X \times X \to [0, +\infty]$ is a *quasi-pseudometric
modular* on $X$ if $w(t, x, x) = 0$ for all $t > 0$ and $x \in X$, and
$w(t + s, x, y) \le w(t, x, z) + w(s, z, y)$ for all $t, s > 0$ and $x, y, z \in X$. -/
def IsQuasiPseudometricModular (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) : Prop :=
  (∀ t x, w t x x = 0) ∧ ∀ t s x y z, w (posAdd t s) x y ≤ w t x z + w s z y

lemma isQuasiPseudometricModular_def (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) :
    IsQuasiPseudometricModular w =
      ((∀ t x, w t x x = 0) ∧ ∀ t s x y z, w (posAdd t s) x y ≤ w t x z + w s z y) := rfl
@[simp, grind =] lemma isQuasiPseudometricModular_iff {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} :
    IsQuasiPseudometricModular w ↔
      (∀ t x, w t x x = 0) ∧ ∀ t s x y z, w (posAdd t s) x y ≤ w t x z + w s z y := Iff.rfl
lemma IsQuasiPseudometricModular.self {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) (t : Set.Ioi (0 : ℝ)) (x : X) : w t x x = 0 := hw.1 t x
lemma IsQuasiPseudometricModular.triangle {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) (t s : Set.Ioi (0 : ℝ)) (x y z : X) :
    w (posAdd t s) x y ≤ w t x z + w s z y := hw.2 t s x y z

/-- A quasi-pseudometric modular $w$ on $X$ is a *quasi-metric modular* if
$(\forall t > 0,\ w(t, x, y) = 0 \wedge w(t, y, x) = 0) \iff x = y$ for all $x, y \in X$. -/
def IsQuasiMetricModular (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) : Prop :=
  IsQuasiPseudometricModular w ∧ ∀ x y : X, (∀ t, w t x y = 0 ∧ w t y x = 0) ↔ x = y

lemma isQuasiMetricModular_def (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) :
    IsQuasiMetricModular w =
      (IsQuasiPseudometricModular w ∧ ∀ x y : X, (∀ t, w t x y = 0 ∧ w t y x = 0) ↔ x = y) := rfl
@[simp, grind =] lemma isQuasiMetricModular_iff {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} :
    IsQuasiMetricModular w ↔
      IsQuasiPseudometricModular w ∧ ∀ x y : X, (∀ t, w t x y = 0 ∧ w t y x = 0) ↔ x = y :=
  Iff.rfl
lemma IsQuasiMetricModular.isQuasiPseudometricModular {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiMetricModular w) : IsQuasiPseudometricModular w := hw.1
lemma IsQuasiMetricModular.eq_of_forall_zero {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiMetricModular w) {x y : X} (h : ∀ t, w t x y = 0 ∧ w t y x = 0) : x = y :=
  (hw.2 x y).mp h

/-- Equivalence for building `IsQuasiMetricModular` from the forward separation implication. -/
theorem isQuasiMetricModular_of_eq {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w)
    (hsep : ∀ x y : X, (∀ t, w t x y = 0 ∧ w t y x = 0) → x = y) :
    IsQuasiMetricModular w :=
  ⟨hw, fun x y ↦ ⟨hsep x y, fun hxy t ↦ hxy ▸ ⟨hw.self t x, hw.self t x⟩⟩⟩

/-- A *pseudometric modular* on $X$ is a symmetric quasi-pseudometric modular:
$w(t, x, y) = w(t, y, x)$ for all $t > 0$ and $x, y \in X$. -/
def IsPseudometricModular (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) : Prop :=
  IsQuasiPseudometricModular w ∧ ∀ t x y, w t x y = w t y x

lemma isPseudometricModular_def (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) :
    IsPseudometricModular w = (IsQuasiPseudometricModular w ∧ ∀ t x y, w t x y = w t y x) := rfl
@[simp, grind =] lemma isPseudometricModular_iff {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} :
    IsPseudometricModular w ↔ IsQuasiPseudometricModular w ∧ ∀ t x y, w t x y = w t y x := Iff.rfl
lemma IsPseudometricModular.isQuasiPseudometricModular {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsPseudometricModular w) : IsQuasiPseudometricModular w := hw.1
lemma IsPseudometricModular.symm {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsPseudometricModular w) (t : Set.Ioi (0 : ℝ)) (x y : X) : w t x y = w t y x :=
  hw.2 t x y

/-- A *metric modular* on $X$ is a symmetric quasi-metric modular. -/
def IsMetricModular (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) : Prop :=
  IsQuasiMetricModular w ∧ ∀ t x y, w t x y = w t y x

lemma isMetricModular_def (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) :
    IsMetricModular w = (IsQuasiMetricModular w ∧ ∀ t x y, w t x y = w t y x) := rfl
@[simp, grind =] lemma isMetricModular_iff {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} :
    IsMetricModular w ↔ IsQuasiMetricModular w ∧ ∀ t x y, w t x y = w t y x := Iff.rfl
lemma IsMetricModular.isQuasiMetricModular {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsMetricModular w) : IsQuasiMetricModular w := hw.1
lemma IsMetricModular.isPseudometricModular {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsMetricModular w) : IsPseudometricModular w := ⟨hw.1.1, hw.2⟩
lemma IsMetricModular.symm {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsMetricModular w) (t : Set.Ioi (0 : ℝ)) (x y : X) : w t x y = w t y x := hw.2 t x y

/-- A function $w : (0, +\infty) \times X \times X \to [0, +\infty]$ is *left-continuous* if
$s \mapsto w(s, x, y)$ is left-continuous at every $t \in (0, +\infty)$ for all $x, y \in X$. -/
def IsLeftContinuousModular (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) : Prop :=
  ∀ x y : X, ∀ t : Set.Ioi (0 : ℝ),
    ContinuousWithinAt (fun s : Set.Ioi (0 : ℝ) ↦ w s x y) (Set.Iio t) t

lemma isLeftContinuousModular_def (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) :
    IsLeftContinuousModular w =
      ∀ x y : X, ∀ t : Set.Ioi (0 : ℝ),
        ContinuousWithinAt (fun s : Set.Ioi (0 : ℝ) ↦ w s x y) (Set.Iio t) t := rfl
@[simp, grind =] lemma isLeftContinuousModular_iff {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} :
    IsLeftContinuousModular w ↔
      ∀ x y : X, ∀ t : Set.Ioi (0 : ℝ),
        ContinuousWithinAt (fun s : Set.Ioi (0 : ℝ) ↦ w s x y) (Set.Iio t) t := Iff.rfl

/-- Monotonicity in the time parameter: for every quasi-pseudometric modular $w$ and all
$x, y \in X$, the function $t \mapsto w(t, x, y)$ is non-increasing (`Antitone`). -/
theorem IsQuasiPseudometricModular.antitone {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) (x y : X) :
    Antitone (fun t : Set.Ioi (0 : ℝ) ↦ w t x y) := by
  intro t₁ t₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · let s : Set.Ioi (0 : ℝ) := ⟨t₂.1 - t₁.1, sub_pos.mpr hlt⟩
    have hadd : posAdd t₁ s = t₂ := Subtype.ext (add_sub_cancel t₁.1 t₂.1)
    calc
      w t₂ x y = w (posAdd t₁ s) x y := by rw [hadd]
      _ ≤ w t₁ x y + w s y y := hw.triangle t₁ s x y y
      _ = w t₁ x y := by rw [hw.self s y, add_zero]

/-- An antitone function $f : (0, +\infty) \to [0, +\infty]$ is left-continuous at $t > 0$ if and
only if $f(t) = \inf_{0 < s < t} f(s)$. -/
theorem antitone_continuousWithinAt_Iio_iff_eq_iInf {f : Set.Ioi (0 : ℝ) → ℝ≥0∞}
    (hf : Antitone f) (t : Set.Ioi (0 : ℝ)) :
    ContinuousWithinAt f (Set.Iio t) t ↔ f t = ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, f s.1 := by
  have hle : f t ≤ ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, f s.1 := le_iInf fun s ↦ hf s.2.le
  constructor
  · intro hcont
    refine le_antisymm hle (le_of_forall_gt fun b hb ↦ ?_)
    have hev : ∀ᶠ s in 𝓝[<] t, f s < b := hcont.tendsto (Iio_mem_nhds hb)
    obtain ⟨u, hut, hu⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (posHalf_lt t)).mp hev
    obtain ⟨m, hum, hmt⟩ := exists_between (show u < t from hut)
    exact (iInf_le (fun s : {s : Set.Ioi (0 : ℝ) // s < t} ↦ f s.1) ⟨m, hmt⟩).trans_lt
      (hu ⟨hum, hmt⟩)
  · intro heq
    rw [ContinuousWithinAt, tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ha.trans_le (hf (Set.mem_Iio.mp hs).le)
    · have hlt : (⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, f s.1) < b := heq ▸ hb
      obtain ⟨⟨u, hut⟩, hfu⟩ := iInf_lt_iff.mp hlt
      filter_upwards [Ioo_mem_nhdsLT hut] with s hs
      exact (hf hs.1.le).trans_lt hfu

/-- For a quasi-pseudometric modular $w$, left-continuity is equivalent to
$w(t, x, y) = \inf_{0 < s < t} w(s, x, y)$ for all $x, y \in X$ and $t > 0$. -/
theorem isLeftContinuousModular_iff_iInf {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) :
    IsLeftContinuousModular w ↔
      ∀ x y : X, ∀ t : Set.Ioi (0 : ℝ),
        w t x y = ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, w s.1 x y :=
  forall₃_congr fun x y t ↦ antitone_continuousWithinAt_Iio_iff_eq_iInf (hw.antitone x y) t

end ModularDefs

/-! ### Canonical and Standard Modulars Induced by Quasi-Pseudometrics -/

section CanonicalModulars

variable {X : Type*}

/-- The scaled modular $w_g(t, x, y) = g(t) \cdot d(x, y)$ constructed from a real-valued binary
function $d : X \to X \to \mathbb{R}$ and a weight function $g : (0, +\infty) \to [0, +\infty]$. -/
noncomputable def scaledModular (g : Set.Ioi (0 : ℝ) → ℝ≥0∞) (d : X → X → ℝ)
    (t : Set.Ioi (0 : ℝ)) (x y : X) : ℝ≥0∞ :=
  g t * ENNReal.ofReal (d x y)

lemma scaledModular_def (g : Set.Ioi (0 : ℝ) → ℝ≥0∞) (d : X → X → ℝ)
    (t : Set.Ioi (0 : ℝ)) (x y : X) :
    scaledModular g d t x y = g t * ENNReal.ofReal (d x y) := rfl

/-- Given a quasi-pseudometric $d$ and an antitone weight $g : (0, +\infty) \to [0, +\infty]$,
$w_g(t, x, y) = g(t) \cdot d(x, y)$ is a quasi-pseudometric modular on $X$. -/
theorem isQuasiPseudometricModular_scaledModular {g : Set.Ioi (0 : ℝ) → ℝ≥0∞} {d : X → X → ℝ}
    (hg : Antitone g) (hd : QuasiUniformity.IsQuasiPseudometric d) :
    IsQuasiPseudometricModular (scaledModular g d) := by
  refine ⟨fun t x ↦ by simp [scaledModular, hd.isPremetric.self x], fun t s x y z ↦ ?_⟩
  calc
    scaledModular g d (posAdd t s) x y = g (posAdd t s) * ENNReal.ofReal (d x y) := rfl
    _ ≤ g (posAdd t s) * ENNReal.ofReal (d x z + d z y) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal (hd.triangle x z y)) _
    _ = g (posAdd t s) * (ENNReal.ofReal (d x z) + ENNReal.ofReal (d z y)) := by
        rw [ENNReal.ofReal_add (hd.isPremetric.nonneg x z) (hd.isPremetric.nonneg z y)]
    _ = g (posAdd t s) * ENNReal.ofReal (d x z) + g (posAdd t s) * ENNReal.ofReal (d z y) :=
        left_distrib _ _ _
    _ ≤ g t * ENNReal.ofReal (d x z) + g s * ENNReal.ofReal (d z y) :=
        add_le_add (mul_le_mul_left (hg (lt_posAdd_left t s).le) _)
          (mul_le_mul_left (hg (lt_posAdd_right t s).le) _)

/-- If $d$ is a quasi-metric (a quasi-pseudometric with $d(x, y) = d(y, x) = 0 \implies x = y$)
and $g$ is non-increasing and not identically zero, then `scaledModular g d` is a quasi-metric
modular on $X$. -/
theorem isQuasiMetricModular_scaledModular {g : Set.Ioi (0 : ℝ) → ℝ≥0∞} {d : X → X → ℝ}
    (hg : Antitone g) (hg0 : ∃ t : Set.Ioi (0 : ℝ), g t ≠ 0)
    (hd : QuasiUniformity.IsQuasiPseudometric d)
    (hsep : ∀ x y : X, d x y = 0 → d y x = 0 → x = y) :
    IsQuasiMetricModular (scaledModular g d) := by
  refine isQuasiMetricModular_of_eq (isQuasiPseudometricModular_scaledModular hg hd) fun x y h ↦ ?_
  obtain ⟨t₀, ht₀⟩ := hg0
  have hxy0 : ENNReal.ofReal (d x y) = 0 := (mul_eq_zero.mp (h t₀).1).resolve_left ht₀
  have hyx0 : ENNReal.ofReal (d y x) = 0 := (mul_eq_zero.mp (h t₀).2).resolve_left ht₀
  exact hsep x y
    (le_antisymm (ENNReal.ofReal_eq_zero.mp hxy0) (hd.isPremetric.nonneg x y))
    (le_antisymm (ENNReal.ofReal_eq_zero.mp hyx0) (hd.isPremetric.nonneg y x))

/-- If $d$ is a pseudometric and $g$ is non-increasing, then `scaledModular g d` is a pseudometric
modular on $X$. -/
theorem isPseudometricModular_scaledModular {g : Set.Ioi (0 : ℝ) → ℝ≥0∞} {d : X → X → ℝ}
    (hg : Antitone g) (hd : QuasiUniformity.IsPseudometric d) :
    IsPseudometricModular (scaledModular g d) :=
  ⟨isQuasiPseudometricModular_scaledModular hg hd.isQuasiPseudometric,
    fun t x y ↦ by simp [scaledModular, hd.symm x y]⟩

/-- If $d$ is a metric distance function and $g$ is non-increasing and not identically zero, then
`scaledModular g d` is a metric modular on $X$. -/
theorem isMetricModular_scaledModular {g : Set.Ioi (0 : ℝ) → ℝ≥0∞} {d : X → X → ℝ}
    (hg : Antitone g) (hg0 : ∃ t : Set.Ioi (0 : ℝ), g t ≠ 0)
    (hd : QuasiUniformity.IsMetricDist d) :
    IsMetricModular (scaledModular g d) :=
  ⟨isQuasiMetricModular_scaledModular hg hg0 hd.isPseudometric.isQuasiPseudometric
      (fun _ _ h _ ↦ hd.eq_of_eq_zero h),
    fun t x y ↦ by simp [scaledModular, hd.isPseudometric.symm x y]⟩

/-- The *standard modular* $w_d(t, x, y) = \frac{d(x, y)}{t}$ induced by a binary function
$d : X \to X \to \mathbb{R}$, obtained by specializing `scaledModular` to $g(t) = 1 / t$. -/
noncomputable def standardModular (d : X → X → ℝ) (t : Set.Ioi (0 : ℝ)) (x y : X) : ℝ≥0∞ :=
  scaledModular (fun s ↦ (ENNReal.ofReal s.1)⁻¹) d t x y

lemma standardModular_def (d : X → X → ℝ) (t : Set.Ioi (0 : ℝ)) (x y : X) :
    standardModular d t x y = (ENNReal.ofReal t.1)⁻¹ * ENNReal.ofReal (d x y) := rfl

lemma standardModular_eq_div (d : X → X → ℝ) (t : Set.Ioi (0 : ℝ)) (x y : X) :
    standardModular d t x y = ENNReal.ofReal (d x y) / ENNReal.ofReal t.1 := by
  rw [standardModular_def, div_eq_mul_inv, mul_comm]

lemma standardModular_eq_ofReal_div (d : X → X → ℝ) (t : Set.Ioi (0 : ℝ)) (x y : X) :
    standardModular d t x y = ENNReal.ofReal (d x y / t.1) := by
  rw [standardModular_eq_div, ENNReal.ofReal_div_of_pos t.2]

private lemma antitone_inv_ofReal : Antitone (fun s : Set.Ioi (0 : ℝ) ↦ (ENNReal.ofReal s.1)⁻¹) :=
  fun _ _ h ↦ ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal h)

private lemma exists_inv_ofReal_ne_zero :
    ∃ t : Set.Ioi (0 : ℝ), (ENNReal.ofReal t.1)⁻¹ ≠ 0 := ⟨⟨1, zero_lt_one⟩, by simp⟩

/-- The standard modular of a quasi-pseudometric $d$ is a quasi-pseudometric modular. -/
theorem isQuasiPseudometricModular_standardModular {d : X → X → ℝ}
    (hd : QuasiUniformity.IsQuasiPseudometric d) :
    IsQuasiPseudometricModular (standardModular d) :=
  isQuasiPseudometricModular_scaledModular antitone_inv_ofReal hd

/-- The standard modular of a quasi-metric $d$ is a quasi-metric modular. -/
theorem isQuasiMetricModular_standardModular {d : X → X → ℝ}
    (hd : QuasiUniformity.IsQuasiPseudometric d)
    (hsep : ∀ x y : X, d x y = 0 → d y x = 0 → x = y) :
    IsQuasiMetricModular (standardModular d) :=
  isQuasiMetricModular_scaledModular antitone_inv_ofReal exists_inv_ofReal_ne_zero hd hsep

/-- The standard modular of a pseudometric $d$ is a pseudometric modular. -/
theorem isPseudometricModular_standardModular {d : X → X → ℝ}
    (hd : QuasiUniformity.IsPseudometric d) :
    IsPseudometricModular (standardModular d) :=
  isPseudometricModular_scaledModular antitone_inv_ofReal hd

/-- The standard modular of a metric distance function $d$ is a metric modular. -/
theorem isMetricModular_standardModular {d : X → X → ℝ}
    (hd : QuasiUniformity.IsMetricDist d) :
    IsMetricModular (standardModular d) :=
  isMetricModular_scaledModular antitone_inv_ofReal exists_inv_ofReal_ne_zero hd

end CanonicalModulars

/-! ### Modular Quasi-Uniformity and Induced Topology -/

section ModularUniformityAndTopology

variable {X : Type*}

/-- The *modular entourage* $W^w_{t, \varepsilon} = \{(x, y) \in X \times X \mid w(t, x, y) <
\varepsilon\}$ for $t, \varepsilon > 0$. -/
def modularEntourage (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) (t ε : Set.Ioi (0 : ℝ)) :
    Set (X × X) :=
  {p : X × X | w t p.1 p.2 < ENNReal.ofReal ε.1}

lemma modularEntourage_def (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) (t ε : Set.Ioi (0 : ℝ)) :
    modularEntourage w t ε = {p : X × X | w t p.1 p.2 < ENNReal.ofReal ε.1} := rfl
@[simp, grind =] lemma mem_modularEntourage {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    {t ε : Set.Ioi (0 : ℝ)} {p : X × X} :
    p ∈ modularEntourage w t ε ↔ w t p.1 p.2 < ENNReal.ofReal ε.1 := Iff.rfl

/-- Monotonicity of `modularEntourage` in both parameters for a quasi-pseudometric modular. -/
theorem modularEntourage_mono {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) {t₁ t₂ ε₁ ε₂ : Set.Ioi (0 : ℝ)}
    (ht : t₁ ≤ t₂) (hε : ε₁ ≤ ε₂) :
    modularEntourage w t₁ ε₁ ⊆ modularEntourage w t₂ ε₂ := fun p hp ↦
  (hw.antitone p.1 p.2 ht).trans_lt
    ((mem_modularEntourage.mp hp).trans_le (ENNReal.ofReal_le_ofReal hε))

/-- Modular entourage base $\mathcal{B}_w = \{W^w_{t, \varepsilon} \mid t, \varepsilon > 0\}$. -/
def modularEntourageBase (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) : Set (Set (X × X)) :=
  {U : Set (X × X) | ∃ t ε : Set.Ioi (0 : ℝ), U = modularEntourage w t ε}

lemma modularEntourageBase_def (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) :
    modularEntourageBase w =
      {U : Set (X × X) | ∃ t ε : Set.Ioi (0 : ℝ), U = modularEntourage w t ε} := rfl
@[simp, grind =] lemma mem_modularEntourageBase {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    {U : Set (X × X)} :
    U ∈ modularEntourageBase w ↔ ∃ t ε : Set.Ioi (0 : ℝ), U = modularEntourage w t ε := Iff.rfl

/-- The quasi-uniformity $\mathcal{W}_w$ generated by the modular entourages of $w$. -/
def modularQuasiUniformity (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) : Set (Set (X × X)) :=
  QuasiUniformity.preUniformityOfBase (modularEntourageBase w)

lemma modularQuasiUniformity_def (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) :
    modularQuasiUniformity w = QuasiUniformity.preUniformityOfBase (modularEntourageBase w) := rfl

@[grind =] lemma mem_modularQuasiUniformity_iff {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    {U : Set (X × X)} :
    U ∈ modularQuasiUniformity w ↔
      ∃ t ε : Set.Ioi (0 : ℝ), modularEntourage w t ε ⊆ U := by
  rw [modularQuasiUniformity_def, QuasiUniformity.mem_preUniformityOfBase_iff]
  refine ⟨fun ⟨B, hB, hBU⟩ ↦ ?_,
    fun ⟨t, ε, hsub⟩ ↦ ⟨modularEntourage w t ε, ⟨t, ε, rfl⟩, hsub⟩⟩
  obtain ⟨t, ε, rfl⟩ := hB
  exact ⟨t, ε, hBU⟩

/-- Every modular entourage of a quasi-pseudometric modular is an entourage on $X$. -/
theorem isEntourage_modularEntourage {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) (t ε : Set.Ioi (0 : ℝ)) :
    IsEntourage (modularEntourage w t ε) :=
  isEntourage_of_forall_refl fun x ↦ by
    rw [mem_modularEntourage, hw.self t x]
    exact ENNReal.ofReal_pos.mpr ε.2

/-- For every quasi-pseudometric modular $w$, `modularEntourageBase w` is a pre-uniformity base. -/
theorem isPreUniformityBase_modularEntourageBase {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) :
    QuasiUniformity.IsPreUniformityBase (modularEntourageBase w) := by
  refine QuasiUniformity.isPreUniformityBase_iff.mpr
    ⟨⟨modularEntourage w ⟨1, zero_lt_one⟩ ⟨1, zero_lt_one⟩,
      ⟨⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩, rfl⟩⟩, ?_, ?_⟩
  · rintro _ ⟨t, ε, rfl⟩
    exact isEntourage_modularEntourage hw t ε
  · rintro _ ⟨t₁, ε₁, rfl⟩ _ ⟨t₂, ε₂, rfl⟩
    refine ⟨modularEntourage w (min t₁ t₂) (min ε₁ ε₂), ⟨min t₁ t₂, min ε₁ ε₂, rfl⟩,
      Set.subset_inter
        (modularEntourage_mono hw (min_le_left t₁ t₂) (min_le_left ε₁ ε₂))
        (modularEntourage_mono hw (min_le_right t₁ t₂) (min_le_right ε₁ ε₂))⟩

/-- Relational composition halving for modular entourages:
$W^w_{t/2, \varepsilon/2} \circ W^w_{t/2, \varepsilon/2} \subseteq W^w_{t, \varepsilon}$. -/
theorem entourageComp_modularEntourage_half_subset {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) (t ε : Set.Ioi (0 : ℝ)) :
    entourageComp (modularEntourage w (posHalf t) (posHalf ε))
      (modularEntourage w (posHalf t) (posHalf ε)) ⊆ modularEntourage w t ε := by
  rintro ⟨x, y⟩ hcomp
  obtain ⟨z, hxz, hzy⟩ := mem_entourageComp.mp hcomp
  rw [mem_modularEntourage] at hxz hzy ⊢
  calc
    w t x y = w (posAdd (posHalf t) (posHalf t)) x y := by rw [posAdd_posHalf_self]
    _ ≤ w (posHalf t) x z + w (posHalf t) z y := hw.triangle (posHalf t) (posHalf t) x y z
    _ < ENNReal.ofReal (ε.1 / 2) + ENNReal.ofReal (ε.1 / 2) := ENNReal.add_lt_add hxz hzy
    _ = ENNReal.ofReal ε.1 := by
      rw [← ENNReal.ofReal_add (half_pos ε.2).le (half_pos ε.2).le, add_halves]

/-- For every quasi-pseudometric modular $w$, `modularQuasiUniformity w` is a quasi-uniformity on
$X$. -/
theorem isQuasiUniformity_modularQuasiUniformity {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) :
    IsQuasiUniformity (modularQuasiUniformity w) := by
  refine QuasiUniformity.isQuasiUniformity_preUniformityOfBase
    (isPreUniformityBase_modularEntourageBase hw) ?_
  rintro _ ⟨t, ε, rfl⟩
  exact ⟨modularEntourage w (posHalf t) (posHalf ε), ⟨posHalf t, posHalf ε, rfl⟩,
    entourageComp_modularEntourage_half_subset hw t ε⟩

/-- `modularEntourageBase w` is a base for `modularQuasiUniformity w`. -/
theorem isQuasiUniformityBase_modularEntourageBase (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) :
    QuasiUniformity.IsQuasiUniformityBase (modularQuasiUniformity w) (modularEntourageBase w) :=
  QuasiUniformity.isQuasiUniformityBase_preUniformityOfBase (modularEntourageBase w)

/-- The countable modular entourage family $\{W^w_{1/n, 1/n} \mid n \in \mathbb{N}_+\}$. -/
noncomputable def modularCountableBase (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) : Set (Set (X × X)) :=
  Set.range fun n : ℕ+ ↦ modularEntourage w (posInvPNat n) (posInvPNat n)

lemma modularCountableBase_def (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) :
    modularCountableBase w =
      Set.range fun n : ℕ+ ↦ modularEntourage w (posInvPNat n) (posInvPNat n) := rfl

/-- `modularCountableBase w` is countable. -/
theorem countable_modularCountableBase (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) :
    (modularCountableBase w).Countable := Set.countable_range _

/-- For every quasi-pseudometric modular $w$, $\{W^w_{1/n, 1/n} \mid n \in \mathbb{N}_+\}$ is a
base for `modularQuasiUniformity w`. -/
theorem isQuasiUniformityBase_modularCountableBase {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) :
    QuasiUniformity.IsQuasiUniformityBase (modularQuasiUniformity w) (modularCountableBase w) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact mem_modularQuasiUniformity_iff.mpr ⟨posInvPNat n, posInvPNat n, Set.Subset.rfl⟩
  · intro U hU
    obtain ⟨t, ε, hsub⟩ := mem_modularQuasiUniformity_iff.mp hU
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min t.2 ε.2)
    let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hn_lt : (posInvPNat n).1 < min t.1 ε.1 := by
      simpa [posInvPNat, n, Nat.cast_add, Nat.cast_one] using hk
    have ht_le : posInvPNat n ≤ t :=
      Subtype.mk_le_mk.mpr (hn_lt.le.trans (min_le_left t.1 ε.1))
    have hε_le : posInvPNat n ≤ ε :=
      Subtype.mk_le_mk.mpr (hn_lt.le.trans (min_le_right t.1 ε.1))
    exact ⟨_, ⟨n, rfl⟩, (modularEntourage_mono hw ht_le hε_le).trans hsub⟩

/-- If $w$ is a pseudometric modular, then every modular entourage is symmetric and
`modularQuasiUniformity w` is a symmetric uniformity on $X$. -/
theorem isSymmetricUniformity_modularQuasiUniformity {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsPseudometricModular w) :
    IsSymmetricUniformity (modularQuasiUniformity w) := by
  refine QuasiUniformity.isSymmetricUniformity_preUniformityOfBase
    (isPreUniformityBase_modularEntourageBase hw.isQuasiPseudometricModular) ?_ ?_
  · rintro _ ⟨t, ε, rfl⟩
    exact ⟨modularEntourage w (posHalf t) (posHalf ε), ⟨posHalf t, posHalf ε, rfl⟩,
      entourageComp_modularEntourage_half_subset hw.isQuasiPseudometricModular t ε⟩
  · rintro _ ⟨t, ε, rfl⟩
    refine ⟨modularEntourage w t ε, ⟨t, ε, rfl⟩, fun p hp ↦ ?_⟩
    rw [mem_entourageSymm, mem_modularEntourage, hw.symm t p.2 p.1] at hp
    exact hp

/-- The *modular ball* $W^w_{t, \varepsilon}(x) = \{y \in X \mid w(t, x, y) < \varepsilon\}$. -/
def modularBall (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) (t ε : Set.Ioi (0 : ℝ)) (x : X) : Set X :=
  {y : X | w t x y < ENNReal.ofReal ε.1}

lemma modularBall_def (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) (t ε : Set.Ioi (0 : ℝ)) (x : X) :
    modularBall w t ε x = {y : X | w t x y < ENNReal.ofReal ε.1} := rfl
@[simp, grind =] lemma mem_modularBall {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    {t ε : Set.Ioi (0 : ℝ)} {x y : X} :
    y ∈ modularBall w t ε x ↔ w t x y < ENNReal.ofReal ε.1 := Iff.rfl
@[simp, grind =] lemma entouragePointBall_modularEntourage (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞)
    (t ε : Set.Ioi (0 : ℝ)) (x : X) :
    entouragePointBall (modularEntourage w t ε) x = modularBall w t ε x := rfl

/-- The topology $\mathcal{T}(w) = \mathcal{T}(\mathcal{W}_w)$ associated to a quasi-pseudometric
modular $w$ on $X$. -/
@[instance_reducible]
def modularTopology {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) : TopologicalSpace X :=
  QuasiUniformity.inducedTopology (isQuasiUniformity_modularQuasiUniformity hw).isPreUniformity

/-- Characterization of open sets in `modularTopology hw`. -/
theorem isOpen_modularTopology_iff {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) {s : Set X} :
    @IsOpen X (modularTopology hw) s ↔
      ∀ x ∈ s, ∃ t ε : Set.Ioi (0 : ℝ), modularBall w t ε x ⊆ s := by
  rw [modularTopology, QuasiUniformity.isOpen_inducedTopology_iff]
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨U, hU, hsub⟩ ↦ ?_, fun ⟨t, ε, hsub⟩ ↦ ?_⟩
  · obtain ⟨t, ε, htε⟩ := mem_modularQuasiUniformity_iff.mp hU
    exact ⟨t, ε, (entouragePointBall_mono htε x).trans hsub⟩
  · exact ⟨modularEntourage w t ε,
      mem_modularQuasiUniformity_iff.mpr ⟨t, ε, Set.Subset.rfl⟩, hsub⟩

/-- Neighborhood base characterization for `modularTopology hw`: the family
$\{W^w_{t, \varepsilon}(x) \mid t, \varepsilon > 0\}$ is a neighborhood base at $x$. -/
theorem mem_nhds_modularTopology_iff {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) {x : X} {N : Set X} :
    N ∈ @nhds X (modularTopology hw) x ↔
      ∃ t ε : Set.Ioi (0 : ℝ), modularBall w t ε x ⊆ N := by
  rw [modularTopology, (isQuasiUniformity_modularQuasiUniformity hw).mem_nhds_inducedTopology_iff]
  refine ⟨fun ⟨U, hU, hsub⟩ ↦ ?_, fun ⟨t, ε, hsub⟩ ↦ ?_⟩
  · obtain ⟨t, ε, htε⟩ := mem_modularQuasiUniformity_iff.mp hU
    exact ⟨t, ε, (entouragePointBall_mono htε x).trans hsub⟩
  · exact ⟨modularEntourage w t ε,
      mem_modularQuasiUniformity_iff.mpr ⟨t, ε, Set.Subset.rfl⟩, hsub⟩

/-- For the standard modular $w_d$ of a binary function $d : X \to X \to \mathbb{R}$, the modular
ball $W^{w_d}_{t, \varepsilon}(x)$ equals the forward open ball $B^+_d(x, t\varepsilon)$. -/
theorem modularBall_standardModular (d : X → X → ℝ) (t ε : Set.Ioi (0 : ℝ)) (x : X) :
    modularBall (standardModular d) t ε x = QuasiUniformity.forwardOpenBall d x (t.1 * ε.1) := by
  ext y
  rw [mem_modularBall, standardModular_eq_ofReal_div, QuasiUniformity.mem_forwardOpenBall,
    ENNReal.ofReal_lt_ofReal_iff ε.2, div_lt_iff₀ t.2, mul_comm ε.1 t.1]

/-- For every quasi-pseudometric $d$ on $X$, the topology associated to the standard modular $w_d$
coincides with the forward-ball topology $\mathcal{T}(d)$. -/
theorem modularTopology_standardModular {d : X → X → ℝ}
    (hd : QuasiUniformity.IsQuasiPseudometric d) :
    modularTopology (isQuasiPseudometricModular_standardModular hd) =
      Metric.weakMetricTopology d := by
  ext s
  rw [isOpen_modularTopology_iff, Metric.isOpen_weakMetricTopology_iff]
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨t, ε, hsub⟩ ↦ ?_, fun ⟨r, hr, hsub⟩ ↦ ?_⟩
  · refine ⟨t.1 * ε.1, mul_pos t.2 ε.2, ?_⟩
    rwa [← modularBall_standardModular d t ε x]
  · refine ⟨⟨1, zero_lt_one⟩, ⟨r, hr⟩, ?_⟩
    rw [modularBall_standardModular d ⟨1, zero_lt_one⟩ ⟨r, hr⟩ x, one_mul]
    exact hsub

end ModularUniformityAndTopology

/-! ### Chistyakov–Sebogodi Extended Quasi-Pseudometric and Quasi-Pseudomodulability -/

section ChistyakovAndQuasiPseudomodulability

variable {X : Type*}

/-- Chistyakov–Sebogodi's induced extended distance function
$d_w(x, y) = \inf \{t > 0 \mid w(t, x, y) \le t\}$ valued in $[0, +\infty]$. -/
noncomputable def chistyakovExtDist (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  ⨅ (t : Set.Ioi (0 : ℝ)) (_ : w t x y ≤ ENNReal.ofReal t.1), ENNReal.ofReal t.1

lemma chistyakovExtDist_def (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) (x y : X) :
    chistyakovExtDist w x y =
      ⨅ (t : Set.Ioi (0 : ℝ)) (_ : w t x y ≤ ENNReal.ofReal t.1), ENNReal.ofReal t.1 := rfl

lemma chistyakovExtDist_le_of_le {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} {t : Set.Ioi (0 : ℝ)}
    {x y : X} (h : w t x y ≤ ENNReal.ofReal t.1) :
    chistyakovExtDist w x y ≤ ENNReal.ofReal t.1 := iInf₂_le t h

lemma chistyakovExtDist_lt_iff {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} {x y : X} {b : ℝ≥0∞} :
    chistyakovExtDist w x y < b ↔
      ∃ t : Set.Ioi (0 : ℝ), w t x y ≤ ENNReal.ofReal t.1 ∧ ENNReal.ofReal t.1 < b := by
  rw [chistyakovExtDist_def]
  simp only [iInf_lt_iff, exists_prop]

/-- For a quasi-pseudometric modular $w$, `chistyakovExtDist w` is an extended quasi-pseudometric
on $X$. -/
theorem isExtQuasiPseudometric_chistyakovExtDist {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) :
    QuasiUniformity.IsExtQuasiPseudometric (chistyakovExtDist w) := by
  refine ⟨fun x ↦ le_antisymm ?_ zero_le, fun x y z ↦ ?_⟩
  · refine le_of_forall_gt fun b hb ↦ ?_
    rcases eq_or_ne b (⊤ : ℝ≥0∞) with rfl | hbt
    · exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (chistyakovExtDist_le_of_le (t := ⟨1, zero_lt_one⟩) (by rw [hw.self]; exact zero_le)))
    · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hbt
      let t : Set.Ioi (0 : ℝ) := ⟨b.toReal / 2, half_pos hb_pos⟩
      have hself : w t x x ≤ ENNReal.ofReal t.1 := by rw [hw.self]; exact zero_le
      have hlt : ENNReal.ofReal t.1 < b := by
        rw [← ENNReal.ofReal_toReal hbt]
        exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr (half_lt_self hb_pos)
      exact (chistyakovExtDist_le_of_le hself).trans_lt hlt
  · refine le_of_forall_gt fun b hb ↦ ?_
    rcases eq_or_ne (chistyakovExtDist w x y) ⊤ with hxy | hxy
    · rw [hxy, top_add] at hb; exact absurd hb not_top_lt
    rcases eq_or_ne (chistyakovExtDist w y z) ⊤ with hyz | hyz
    · rw [hyz, add_top] at hb; exact absurd hb not_top_lt
    set δ : ℝ≥0∞ := (b - (chistyakovExtDist w x y + chistyakovExtDist w y z)) / 2
    have hδ_pos : 0 < δ := ENNReal.div_pos (tsub_pos_of_lt hb).ne' (by norm_num)
    obtain ⟨t, ht, ht_lt⟩ := chistyakovExtDist_lt_iff.mp (ENNReal.lt_add_right hxy hδ_pos.ne')
    obtain ⟨s, hs, hs_lt⟩ := chistyakovExtDist_lt_iff.mp (ENNReal.lt_add_right hyz hδ_pos.ne')
    have hts_w : w (posAdd t s) x z ≤ ENNReal.ofReal (posAdd t s).1 := by
      calc
        w (posAdd t s) x z ≤ w t x y + w s y z := hw.triangle t s x z y
        _ ≤ ENNReal.ofReal t.1 + ENNReal.ofReal s.1 := add_le_add ht hs
        _ = ENNReal.ofReal (posAdd t s).1 := (ENNReal.ofReal_add t.2.le s.2.le).symm
    have hsum_lt : ENNReal.ofReal (posAdd t s).1 < b := by
      rw [val_posAdd, ENNReal.ofReal_add t.2.le s.2.le]
      calc
        ENNReal.ofReal t.1 + ENNReal.ofReal s.1
          < (chistyakovExtDist w x y + δ) + (chistyakovExtDist w y z + δ) :=
            ENNReal.add_lt_add ht_lt hs_lt
        _ = (chistyakovExtDist w x y + chistyakovExtDist w y z) + (δ + δ) := by ac_rfl
        _ = (chistyakovExtDist w x y + chistyakovExtDist w y z) +
              (b - (chistyakovExtDist w x y + chistyakovExtDist w y z)) := by
            rw [ENNReal.add_halves]
        _ = b := add_tsub_cancel_of_le hb.le
    exact (chistyakovExtDist_le_of_le hts_w).trans_lt hsum_lt

/-- Inclusion $\{(x, y) \mid d_w(x, y) < \min(t, \varepsilon)\} \subseteq W^w_{t, \varepsilon}$. -/
theorem extQuasiPseudometricLtEntourage_subset_modularEntourage
    {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} (hw : IsQuasiPseudometricModular w)
    (t ε : Set.Ioi (0 : ℝ)) :
    QuasiUniformity.extQuasiPseudometricLtEntourage (chistyakovExtDist w) (min t.1 ε.1) ⊆
      modularEntourage w t ε := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨s, hs, hslt⟩ :=
    chistyakovExtDist_lt_iff.mp (QuasiUniformity.mem_extQuasiPseudometricLtEntourage.mp hxy)
  rw [mem_modularEntourage]
  have hs_lt_min : s.1 < min t.1 ε.1 :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_min t.2 ε.2)).mp hslt
  have hst : s ≤ t := Subtype.mk_le_mk.mpr (hs_lt_min.le.trans (min_le_left t.1 ε.1))
  have hsε : ENNReal.ofReal s.1 < ENNReal.ofReal ε.1 :=
    (ENNReal.ofReal_lt_ofReal_iff ε.2).mpr (lt_of_lt_of_le hs_lt_min (min_le_right t.1 ε.1))
  exact ((hw.antitone x y hst).trans hs).trans_lt hsε

/-- Inclusion $W^w_{\varepsilon, \varepsilon} \subseteq
\{(x, y) \mid d_w(x, y) \le \varepsilon\}$. -/
theorem modularEntourage_subset_chistyakovExtDist_le
    (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) (ε : Set.Ioi (0 : ℝ)) :
    modularEntourage w ε ε ⊆
      {p : X × X | chistyakovExtDist w p.1 p.2 ≤ ENNReal.ofReal ε.1} :=
  fun _ hp ↦ chistyakovExtDist_le_of_le (mem_modularEntourage.mp hp).le

/-- The quasi-uniformity generated by `chistyakovExtDist w` coincides with
`modularQuasiUniformity w`. -/
theorem extQuasiPseudometricUniformity_chistyakovExtDist
    {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} (hw : IsQuasiPseudometricModular w) :
    QuasiUniformity.extQuasiPseudometricUniformity (chistyakovExtDist w) =
      modularQuasiUniformity w := by
  ext U
  rw [QuasiUniformity.mem_extQuasiPseudometricUniformity_iff, mem_modularQuasiUniformity_iff]
  constructor
  · rintro ⟨r, hr, hsub⟩
    let ε : Set.Ioi (0 : ℝ) := ⟨r / 2, half_pos hr⟩
    refine ⟨ε, ε, fun p hp ↦ hsub ?_⟩
    rw [QuasiUniformity.mem_extQuasiPseudometricLtEntourage]
    exact (modularEntourage_subset_chistyakovExtDist_le w ε hp).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr))
  · rintro ⟨t, ε, hsub⟩
    exact ⟨min t.1 ε.1, lt_min t.2 ε.2,
      (extQuasiPseudometricLtEntourage_subset_modularEntourage hw t ε).trans hsub⟩

/-- The topology induced by `chistyakovExtDist w` coincides with `modularTopology hw`. -/
theorem extQuasiPseudometricTopology_chistyakovExtDist
    {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} (hw : IsQuasiPseudometricModular w) :
    QuasiUniformity.extQuasiPseudometricTopology (isExtQuasiPseudometric_chistyakovExtDist hw) =
      modularTopology hw := by
  ext s
  rw [QuasiUniformity.isOpen_extQuasiPseudometricTopology_iff, isOpen_modularTopology_iff]
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨r, hr, hsub⟩ ↦ ?_, fun ⟨t, ε, hsub⟩ ↦ ?_⟩
  · let ε : Set.Ioi (0 : ℝ) := ⟨r / 2, half_pos hr⟩
    refine ⟨ε, ε, fun y hy ↦ hsub ?_⟩
    have hle : chistyakovExtDist w x y ≤ ENNReal.ofReal ε.1 :=
      modularEntourage_subset_chistyakovExtDist_le w ε
        (show (x, y) ∈ modularEntourage w ε ε from hy)
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr))
  · refine ⟨min t.1 ε.1, lt_min t.2 ε.2, fun y hy ↦ hsub ?_⟩
    exact extQuasiPseudometricLtEntourage_subset_modularEntourage hw t ε
      (show (x, y) ∈ QuasiUniformity.extQuasiPseudometricLtEntourage (chistyakovExtDist w)
        (min t.1 ε.1) from hy)

/-- A topological space $(X, \tau)$ is *quasi-pseudomodulable* if $\tau = \mathcal{T}(w)$ for some
quasi-pseudometric modular $w$ on $X$. -/
def IsQuasiPseudomodulable [t : TopologicalSpace X] : Prop :=
  ∃ (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) (hw : IsQuasiPseudometricModular w),
    t = modularTopology hw

lemma isQuasiPseudomodulable_def [t : TopologicalSpace X] :
    IsQuasiPseudomodulable (X := X) =
      (∃ (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) (hw : IsQuasiPseudometricModular w),
        t = modularTopology hw) := rfl
@[simp, grind =] lemma isQuasiPseudomodulable_iff [t : TopologicalSpace X] :
    IsQuasiPseudomodulable (X := X) ↔
      ∃ (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞) (hw : IsQuasiPseudometricModular w),
        t = modularTopology hw := Iff.rfl

/-- A topological space is quasi-pseudomodulable if and only if it is quasi-pseudometrizable. -/
theorem isQuasiPseudomodulable_iff_isQuasiPseudometrizable [t : TopologicalSpace X] :
    IsQuasiPseudomodulable (X := X) ↔ QuasiUniformity.IsQuasiPseudometrizable (X := X) := by
  constructor
  · rintro ⟨w, hw, ht⟩
    rw [QuasiUniformity.isQuasiPseudometrizable_iff_exists_countable_base_quasiUniformity]
    exact ⟨modularQuasiUniformity w, isQuasiUniformity_modularQuasiUniformity hw,
      modularCountableBase w, isQuasiUniformityBase_modularCountableBase hw,
      countable_modularCountableBase w, ht⟩
  · rintro ⟨d, hd, ht⟩
    exact ⟨standardModular d, isQuasiPseudometricModular_standardModular hd,
      ht.trans (modularTopology_standardModular hd).symm⟩

end ChistyakovAndQuasiPseudomodulability

/-! ### Non-Open Modular Ball Example and Openness under Left-Continuity -/

section ModularBallOpenness

/-- The countable carrier $\{x, y\} \cup \{z_n \mid n \in \mathbb{N}_+\}$ used to exhibit a metric
modular whose modular ball $W_{1, 1/2}(x)$ is not open. -/
inductive NonOpenBallPt : Type
  | x : NonOpenBallPt
  | y : NonOpenBallPt
  | z : ℕ+ → NonOpenBallPt
  deriving DecidableEq

/-- Explicit metric modular on `NonOpenBallPt` whose modular ball $W_{1, 1/2}(x)$ is not open in
the associated topology. -/
noncomputable def nonOpenBallModular (t : Set.Ioi (0 : ℝ)) :
    NonOpenBallPt → NonOpenBallPt → ℝ≥0∞
  | .x, .x | .y, .y => 0
  | .z n, .z m =>
      if n = m then 0
      else if t.1 < 1 then ENNReal.ofReal (1 / (min (n : ℝ) (m : ℝ))) else 0
  | .x, .y | .y, .x => if t.1 < 1 then 1 else 0
  | .x, .z _ | .z _, .x => if t.1 ≤ 1 then 1 else 0
  | .y, .z n | .z n, .y => if t.1 < 1 then ENNReal.ofReal (1 / (n : ℝ)) else 0

lemma nonOpenBallModular_def (t : Set.Ioi (0 : ℝ)) (a b : NonOpenBallPt) :
    nonOpenBallModular t a b =
      match a, b with
      | .x, .x | .y, .y => 0
      | .z n, .z m =>
          if n = m then 0
          else if t.1 < 1 then ENNReal.ofReal (1 / (min (n : ℝ) (m : ℝ))) else 0
      | .x, .y | .y, .x => if t.1 < 1 then 1 else 0
      | .x, .z _ | .z _, .x => if t.1 ≤ 1 then 1 else 0
      | .y, .z n | .z n, .y => if t.1 < 1 then ENNReal.ofReal (1 / (n : ℝ)) else 0 := rfl

private lemma nonOpenBallModular_symm (t : Set.Ioi (0 : ℝ)) (a b : NonOpenBallPt) :
    nonOpenBallModular t a b = nonOpenBallModular t b a := by
  cases a <;> cases b <;> simp only [nonOpenBallModular]
  rename_i n m
  by_cases h : n = m
  · subst h; simp
  · simp [h, Ne.symm h, min_comm]

private lemma inv_pnat_le_one (n : ℕ+) : ENNReal.ofReal (1 / (n : ℝ)) ≤ 1 := by
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
  simpa using ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ hn (by positivity))

private lemma inv_min_pnat_le_one (n m : ℕ+) :
    ENNReal.ofReal (1 / min (n : ℝ) (m : ℝ)) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ min (n : ℝ) (m : ℝ) :=
    le_min (by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos))
      (by exact_mod_cast (show 1 ≤ (m : ℕ) from m.pos))
  simpa using ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ h1 (by linarith))

private lemma inv_min_le_inv_left (n m : ℕ+) :
    ENNReal.ofReal (1 / (n : ℝ)) ≤ ENNReal.ofReal (1 / min (n : ℝ) (m : ℝ)) :=
  ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le
    (lt_min (Nat.cast_pos.mpr n.pos) (Nat.cast_pos.mpr m.pos)) (min_le_left _ _))

private lemma inv_min_le_inv_right (n m : ℕ+) :
    ENNReal.ofReal (1 / (m : ℝ)) ≤ ENNReal.ofReal (1 / min (n : ℝ) (m : ℝ)) := by
  rw [min_comm]; exact inv_min_le_inv_left m n

private lemma nonOpenBallModular_base_triangle (a b c : NonOpenBallPt) (t : Set.Ioi (0 : ℝ))
    (ht : t.1 < 1) :
    nonOpenBallModular t a b ≤ nonOpenBallModular t a c + nonOpenBallModular t c b := by
  have hle : t.1 ≤ 1 := ht.le
  cases a <;> cases b <;> cases c <;>
    simp only [nonOpenBallModular, ht, hle, ↓reduceIte]
  all_goals try exact zero_le
  all_goals try exact le_self_add
  all_goals try exact le_add_self
  · exact (inv_pnat_le_one _).trans le_self_add
  · rename_i n k
    by_cases hkn : k = n
    · subst hkn; simp
    · simp only [hkn, ↓reduceIte]
      exact (inv_min_le_inv_right k n).trans le_add_self
  · exact (inv_pnat_le_one _).trans le_self_add
  · rename_i n k
    by_cases hnk : n = k
    · subst hnk; simp
    · simp only [hnk, ↓reduceIte]
      exact (inv_min_le_inv_left n k).trans le_self_add
  · rename_i n m
    by_cases hnm : n = m
    · simp [hnm]
    · simp only [hnm, ↓reduceIte]
      exact (inv_min_pnat_le_one n m).trans le_self_add
  · rename_i n m
    by_cases hnm : n = m
    · simp [hnm]
    · simp only [hnm, ↓reduceIte]
      rcases le_total (n : ℝ) (m : ℝ) with h | h
      · rw [min_eq_left h]; exact le_self_add
      · rw [min_eq_right h]; exact le_add_self
  · rename_i n m k
    by_cases hnm : n = m
    · simp [hnm]
    · simp only [hnm, ↓reduceIte]
      by_cases hnk : n = k
      · subst hnk; simp [hnm]
      · by_cases hkm : k = m
        · subst hkm; simp [hnm]
        · simp only [hnk, hkm, ↓reduceIte]
          rcases le_total (n : ℝ) (m : ℝ) with h | h
          · rw [min_eq_left h]; exact (inv_min_le_inv_left n k).trans le_self_add
          · rw [min_eq_right h]; exact (inv_min_le_inv_right k m).trans le_add_self

private lemma nonOpenBallModular_eq_of_lt_one {t₁ t₂ : Set.Ioi (0 : ℝ)} (h₁ : t₁.1 < 1)
    (h₂ : t₂.1 < 1) (a b : NonOpenBallPt) :
    nonOpenBallModular t₁ a b = nonOpenBallModular t₂ a b := by
  cases a <;> cases b <;> simp [nonOpenBallModular, h₁, h₂, h₁.le, h₂.le]

private lemma nonOpenBallModular_triangle (t s : Set.Ioi (0 : ℝ)) (a b c : NonOpenBallPt) :
    nonOpenBallModular (posAdd t s) a b ≤
      nonOpenBallModular t a c + nonOpenBallModular s c b := by
  have ht_lt : t.1 < t.1 + s.1 := lt_add_of_pos_right t.1 s.2
  have hs_lt : s.1 < t.1 + s.1 := lt_add_of_pos_left s.1 t.2
  rcases lt_or_ge (posAdd t s).1 1 with hlt | hge
  · have ht1 : t.1 < 1 := ht_lt.trans hlt
    have hs1 : s.1 < 1 := hs_lt.trans hlt
    rw [nonOpenBallModular_eq_of_lt_one ht1 hlt, nonOpenBallModular_eq_of_lt_one hs1 hlt]
    exact nonOpenBallModular_base_triangle a b c (posAdd t s) hlt
  · rcases hge.eq_or_lt with heq | hgt
    · have ht1 : t.1 < 1 := ht_lt.trans_eq heq.symm
      have hs1 : s.1 < 1 := hs_lt.trans_eq heq.symm
      have hnotlt : ¬ (posAdd t s).1 < 1 := not_lt.mpr hge
      have hle : (posAdd t s).1 ≤ 1 := heq.ge
      cases a <;> cases b <;> cases c <;>
        simp only [nonOpenBallModular, hnotlt, hle, ht1, hs1, ht1.le, hs1.le, ↓reduceIte, ite_self]
      all_goals first | exact zero_le | exact le_self_add | exact le_add_self
    · have hnotlt : ¬ (posAdd t s).1 < 1 := not_lt.mpr hgt.le
      have hnotle : ¬ (posAdd t s).1 ≤ 1 := not_le.mpr hgt
      cases a <;> cases b <;>
        simp only [nonOpenBallModular, hnotlt, hnotle, ↓reduceIte, ite_self]
      all_goals exact zero_le

/-- `nonOpenBallModular` is a metric modular on `NonOpenBallPt`. -/
theorem isMetricModular_nonOpenBallModular : IsMetricModular nonOpenBallModular := by
  have hqpm : IsQuasiPseudometricModular nonOpenBallModular :=
    ⟨fun t a ↦ by cases a <;> simp [nonOpenBallModular], nonOpenBallModular_triangle⟩
  refine ⟨isQuasiMetricModular_of_eq hqpm fun a b h ↦ ?_, nonOpenBallModular_symm⟩
  have hhalf := (h ⟨1 / 2, by norm_num⟩).1
  have hlt1 : ((⟨1 / 2, by norm_num⟩ : Set.Ioi (0 : ℝ))).1 < 1 := by norm_num
  have hle1 : ((⟨1 / 2, by norm_num⟩ : Set.Ioi (0 : ℝ))).1 ≤ 1 := by norm_num
  cases a <;> cases b <;> simp only [nonOpenBallModular, hlt1, hle1, ↓reduceIte] at hhalf ⊢
  all_goals try exact absurd hhalf one_ne_zero
  · rename_i n
    rw [ENNReal.ofReal_eq_zero] at hhalf
    have hpos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr n.pos)
    linarith
  · rename_i n
    rw [ENNReal.ofReal_eq_zero] at hhalf
    have hpos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr n.pos)
    linarith
  · rename_i n m
    by_contra hne
    have hnm : n ≠ m := fun heq ↦ hne (congrArg NonOpenBallPt.z heq)
    simp only [hnm, ↓reduceIte, ENNReal.ofReal_eq_zero] at hhalf
    have hpos : (0 : ℝ) < 1 / min (n : ℝ) (m : ℝ) :=
      one_div_pos.mpr (lt_min (Nat.cast_pos.mpr n.pos) (Nat.cast_pos.mpr m.pos))
    linarith

/-- In the topology of `nonOpenBallModular`, the modular ball $W_{1, 1/2}(x)$ is not open. -/
theorem not_isOpen_nonOpenBallModular :
    ¬ @IsOpen NonOpenBallPt
        (modularTopology
          isMetricModular_nonOpenBallModular.isQuasiMetricModular.isQuasiPseudometricModular)
        (modularBall nonOpenBallModular ⟨1, zero_lt_one⟩ ⟨1 / 2, by norm_num⟩ .x) := by
  intro hopen
  rw [isOpen_modularTopology_iff] at hopen
  have hy : NonOpenBallPt.y ∈
      modularBall nonOpenBallModular ⟨1, zero_lt_one⟩ ⟨1 / 2, by norm_num⟩ .x := by
    simp [mem_modularBall, nonOpenBallModular]
  obtain ⟨t, ε, hsub⟩ := hopen .y hy
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ε.2
  let n₀ : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  have hn₀_lt : (1 : ℝ) / (n₀ : ℝ) < ε.1 := by
    simpa [n₀, Nat.cast_add, Nat.cast_one] using hk
  have hz_mem : NonOpenBallPt.z n₀ ∈ modularBall nonOpenBallModular t ε .y := by
    rw [mem_modularBall, nonOpenBallModular]
    split_ifs
    · exact (ENNReal.ofReal_lt_ofReal_iff ε.2).mpr hn₀_lt
    · exact ENNReal.ofReal_pos.mpr ε.2
  have hz_in := hsub hz_mem
  rw [mem_modularBall, nonOpenBallModular, ite_eq_left le_rfl] at hz_in
  have hhalf_lt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact not_lt_of_ge hhalf_lt.le hz_in

/-- For every left-continuous quasi-pseudometric modular $w$, every modular ball
$W^w_{t, \varepsilon}(x)$ is open in $\mathcal{T}(w)$. -/
theorem isOpen_modularBall_of_isLeftContinuousModular {X : Type*}
    {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} (hw : IsQuasiPseudometricModular w)
    (hlc : IsLeftContinuousModular w) (t ε : Set.Ioi (0 : ℝ)) (x : X) :
    @IsOpen X (modularTopology hw) (modularBall w t ε x) := by
  rw [isOpen_modularTopology_iff]
  intro y hy
  rw [mem_modularBall] at hy
  have hiInf := (isLeftContinuousModular_iff_iInf hw).mp hlc x y t
  rw [hiInf, iInf_lt_iff] at hy
  obtain ⟨⟨s, hst⟩, hs_lt⟩ := hy
  have hfin : w s x y ≠ ⊤ := ne_top_of_lt hs_lt
  have htoReal_lt : (w s x y).toReal < ε.1 := by
    rw [← ENNReal.toReal_ofReal ε.2.le]
    exact (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hs_lt
  let t' : Set.Ioi (0 : ℝ) := ⟨t.1 - s.1, sub_pos.mpr hst⟩
  let δ : Set.Ioi (0 : ℝ) := ⟨ε.1 - (w s x y).toReal, sub_pos.mpr htoReal_lt⟩
  refine ⟨t', δ, fun z hz ↦ ?_⟩
  rw [mem_modularBall] at hz ⊢
  have hadd : posAdd s t' = t := Subtype.ext (add_sub_cancel s.1 t.1)
  have hofReal : w s x y = ENNReal.ofReal (w s x y).toReal := (ENNReal.ofReal_toReal hfin).symm
  calc
    w t x z = w (posAdd s t') x z := by rw [hadd]
    _ ≤ w s x y + w t' y z := hw.triangle s t' x z y
    _ < w s x y + ENNReal.ofReal δ.1 := ENNReal.add_lt_add_left hfin hz
    _ = ENNReal.ofReal (w s x y).toReal + ENNReal.ofReal (ε.1 - (w s x y).toReal) := by
      rw [← hofReal]
    _ = ENNReal.ofReal ε.1 := by
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg δ.2.le, add_sub_cancel]

end ModularBallOpenness

/-! ### Morphisms Between Quasi-Pseudometric Modular Spaces -/

section ModularMorphisms

variable {X Y : Type*}

/-- A map $f : (X, w_1) \to (Y, w_2)$ is *Lipschitz* if there exists $k > 0$ such that
$w_2(k \cdot t, f(x), f(y)) \le w_1(t, x, y)$ for all $t > 0$ and $x, y \in X$. -/
def IsModularLipschitz (w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞)
    (w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  ∃ k : Set.Ioi (0 : ℝ), ∀ t : Set.Ioi (0 : ℝ), ∀ x y : X,
    w₂ (posMul k t) (f x) (f y) ≤ w₁ t x y

lemma isModularLipschitz_def (w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞)
    (w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞) (f : X → Y) :
    IsModularLipschitz w₁ w₂ f =
      ∃ k : Set.Ioi (0 : ℝ), ∀ t : Set.Ioi (0 : ℝ), ∀ x y : X,
        w₂ (posMul k t) (f x) (f y) ≤ w₁ t x y := rfl
@[simp, grind =] lemma isModularLipschitz_iff {w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    {w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞} {f : X → Y} :
    IsModularLipschitz w₁ w₂ f ↔
      ∃ k : Set.Ioi (0 : ℝ), ∀ t : Set.Ioi (0 : ℝ), ∀ x y : X,
        w₂ (posMul k t) (f x) (f y) ≤ w₁ t x y := Iff.rfl

/-- A map $f : (X, w_1) \to (Y, w_2)$ is *nonexpansive* if
$w_2(t, f(x), f(y)) \le w_1(t, x, y)$ for all $t > 0$ and $x, y \in X$. -/
def IsModularNonexpansive (w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞)
    (w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  ∀ t : Set.Ioi (0 : ℝ), ∀ x y : X, w₂ t (f x) (f y) ≤ w₁ t x y

lemma isModularNonexpansive_def (w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞)
    (w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞) (f : X → Y) :
    IsModularNonexpansive w₁ w₂ f =
      ∀ t : Set.Ioi (0 : ℝ), ∀ x y : X, w₂ t (f x) (f y) ≤ w₁ t x y := rfl
@[simp, grind =] lemma isModularNonexpansive_iff {w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    {w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞} {f : X → Y} :
    IsModularNonexpansive w₁ w₂ f ↔
      ∀ t : Set.Ioi (0 : ℝ), ∀ x y : X, w₂ t (f x) (f y) ≤ w₁ t x y := Iff.rfl

/-- Every nonexpansive map is Lipschitz (with constant $k = 1$). -/
theorem IsModularNonexpansive.isModularLipschitz {w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    {w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞} {f : X → Y}
    (hf : IsModularNonexpansive w₁ w₂ f) : IsModularLipschitz w₁ w₂ f :=
  ⟨⟨1, zero_lt_one⟩, fun t x y ↦ by
    have h1 : posMul ⟨1, zero_lt_one⟩ t = t := Subtype.ext (one_mul t.1)
    simpa only [h1] using hf t x y⟩

/-- A map $f : (X, w_1) \to (Y, w_2)$ is *strongly uniformly continuous* if for every $t > 0$ there
exists $s > 0$ such that $w_2(t, f(x), f(y)) \le w_1(s, x, y)$ for all $x, y \in X$. -/
def IsStronglyUniformContinuous (w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞)
    (w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  ∀ t : Set.Ioi (0 : ℝ), ∃ s : Set.Ioi (0 : ℝ), ∀ x y : X, w₂ t (f x) (f y) ≤ w₁ s x y

lemma isStronglyUniformContinuous_def (w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞)
    (w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞) (f : X → Y) :
    IsStronglyUniformContinuous w₁ w₂ f =
      ∀ t : Set.Ioi (0 : ℝ), ∃ s : Set.Ioi (0 : ℝ), ∀ x y : X,
        w₂ t (f x) (f y) ≤ w₁ s x y := rfl
@[simp, grind =] lemma isStronglyUniformContinuous_iff {w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    {w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞} {f : X → Y} :
    IsStronglyUniformContinuous w₁ w₂ f ↔
      ∀ t : Set.Ioi (0 : ℝ), ∃ s : Set.Ioi (0 : ℝ), ∀ x y : X,
        w₂ t (f x) (f y) ≤ w₁ s x y := Iff.rfl

/-- Every modular Lipschitz map is strongly uniformly continuous. -/
theorem IsModularLipschitz.isStronglyUniformContinuous {w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    {w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞} {f : X → Y}
    (hf : IsModularLipschitz w₁ w₂ f) : IsStronglyUniformContinuous w₁ w₂ f := by
  obtain ⟨k, hk⟩ := hf
  intro t
  let s : Set.Ioi (0 : ℝ) := ⟨t.1 / k.1, div_pos t.2 k.2⟩
  refine ⟨s, fun x y ↦ ?_⟩
  have hmul : posMul k s = t := Subtype.ext (mul_div_cancel₀ t.1 k.2.ne')
  simpa only [hmul] using hk s x y

/-- Every strongly uniformly continuous map is uniformly continuous between the associated
modular quasi-uniformities $\mathcal{W}_{w_1}$ and $\mathcal{W}_{w_2}$. -/
theorem IsStronglyUniformContinuous.isEntourageUniformContinuous
    {w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} {w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞} {f : X → Y}
    (hf : IsStronglyUniformContinuous w₁ w₂ f) :
    IsEntourageUniformContinuous (modularQuasiUniformity w₁) (modularQuasiUniformity w₂) f := by
  refine isEntourageUniformContinuous_iff.mpr fun V hV ↦ ?_
  obtain ⟨t, ε, htε⟩ := mem_modularQuasiUniformity_iff.mp hV
  obtain ⟨s, hs⟩ := hf t
  refine mem_modularQuasiUniformity_iff.mpr ⟨s, ε, fun p hp ↦ ?_⟩
  exact mem_entouragePreimage.mpr (htε ((hs p.1 p.2).trans_lt (mem_modularEntourage.mp hp)))

/-- A map $f : (X, d) \to (Y, q)$ between quasi-pseudometric spaces is *Lipschitz* if there exists
$k > 0$ such that $q(f(x), f(y)) \le k \cdot d(x, y)$ for all $x, y \in X$. -/
def IsQuasiPseudometricLipschitz (d : X → X → ℝ) (q : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ x y : X, q (f x) (f y) ≤ k * d x y

lemma isQuasiPseudometricLipschitz_def (d : X → X → ℝ) (q : Y → Y → ℝ) (f : X → Y) :
    IsQuasiPseudometricLipschitz d q f =
      ∃ k : ℝ, 0 < k ∧ ∀ x y : X, q (f x) (f y) ≤ k * d x y := rfl
@[simp, grind =] lemma isQuasiPseudometricLipschitz_iff {d : X → X → ℝ} {q : Y → Y → ℝ}
    {f : X → Y} :
    IsQuasiPseudometricLipschitz d q f ↔
      ∃ k : ℝ, 0 < k ∧ ∀ x y : X, q (f x) (f y) ≤ k * d x y := Iff.rfl

/-- For standard modulars $w_d, w_q$ of a quasi-pseudometric $d$ and any binary function $q$ (in
particular any quasi-pseudometric $q$), Lipschitz continuity of $f : (X, d) \to (Y, q)$, modular
Lipschitz continuity of $f : (X, w_d) \to (Y, w_q)$, and strong uniform continuity of
$f : (X, w_d) \to (Y, w_q)$ are equivalent. -/
theorem standardModular_lipschitz_tfae {d : X → X → ℝ} {q : Y → Y → ℝ}
    (hd : QuasiUniformity.IsQuasiPseudometric d) (f : X → Y) :
    [IsQuasiPseudometricLipschitz d q f,
      IsModularLipschitz (standardModular d) (standardModular q) f,
      IsStronglyUniformContinuous (standardModular d) (standardModular q) f].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨k, hk, hlip⟩
    refine ⟨⟨k, hk⟩, fun t x y ↦ ?_⟩
    rw [standardModular_eq_ofReal_div, standardModular_eq_ofReal_div, val_posMul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff₀ (mul_pos hk t.2) t.2]
    have hmul := mul_le_mul_of_nonneg_right (hlip x y) t.2.le
    linarith
  tfae_have 2 → 3 := IsModularLipschitz.isStronglyUniformContinuous
  tfae_have 3 → 1 := by
    intro hsu
    obtain ⟨s, hs⟩ := hsu ⟨1, zero_lt_one⟩
    refine ⟨1 / s.1, div_pos zero_lt_one s.2, fun x y ↦ ?_⟩
    have hxy := hs x y
    rw [standardModular_eq_ofReal_div, standardModular_eq_ofReal_div, div_one] at hxy
    have hle : q (f x) (f y) ≤ d x y / s.1 :=
      (ENNReal.ofReal_le_ofReal_iff (div_nonneg (hd.isPremetric.nonneg x y) s.2.le)).mp hxy
    simpa only [one_div, inv_mul_eq_div] using hle
  tfae_finish

end ModularMorphisms

/-! ### Left Regularization and Modular Categories -/

section LeftRegularization

variable {X Y : Type*}

/-- The *left regularization* $\widetilde{w}(t, x, y) = \bigwedge_{0 < s < t} w(s, x, y)$ of a
function $w : (0, +\infty) \times X \times X \to [0, +\infty]$. -/
noncomputable def leftRegularization (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞)
    (t : Set.Ioi (0 : ℝ)) (x y : X) : ℝ≥0∞ :=
  ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, w s.1 x y

lemma leftRegularization_def (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞)
    (t : Set.Ioi (0 : ℝ)) (x y : X) :
    leftRegularization w t x y = ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, w s.1 x y := rfl

/-- For every quasi-pseudometric modular $w$, $w(t, x, y) \le \widetilde{w}(t, x, y)$. -/
theorem le_leftRegularization {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) (t : Set.Ioi (0 : ℝ)) (x y : X) :
    w t x y ≤ leftRegularization w t x y := le_iInf fun s ↦ hw.antitone x y s.2.le

/-- Upper bound $\widetilde{w}(t, x, y) \le w(s, x, y)$ whenever $0 < s < t$. -/
theorem leftRegularization_le_of_lt (w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞)
    {s t : Set.Ioi (0 : ℝ)} (hst : s < t) (x y : X) :
    leftRegularization w t x y ≤ w s x y :=
  iInf_le (fun r : {r : Set.Ioi (0 : ℝ) // r < t} ↦ w r.1 x y) ⟨s, hst⟩

/-- The left regularization $\widetilde{w}$ of a quasi-pseudometric modular $w$ is a
quasi-pseudometric modular on $X$. -/
theorem isQuasiPseudometricModular_leftRegularization {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) :
    IsQuasiPseudometricModular (leftRegularization w) := by
  refine ⟨fun t x ↦ le_antisymm ?_ zero_le, fun t s x y z ↦ ?_⟩
  · exact (leftRegularization_le_of_lt w (posHalf_lt t) x x).trans_eq (hw.self _ x)
  · have : Nonempty {t' : Set.Ioi (0 : ℝ) // t' < t} := ⟨⟨posHalf t, posHalf_lt t⟩⟩
    have : Nonempty {s' : Set.Ioi (0 : ℝ) // s' < s} := ⟨⟨posHalf s, posHalf_lt s⟩⟩
    rw [leftRegularization_def w t x z, leftRegularization_def w s z y, ENNReal.iInf_add]
    refine le_iInf fun t' ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun s' ↦ ?_
    have hlt : posAdd t'.1 s'.1 < posAdd t s := Subtype.mk_lt_mk.mpr (add_lt_add t'.2 s'.2)
    exact (leftRegularization_le_of_lt w hlt x y).trans (hw.triangle t'.1 s'.1 x y z)

/-- The left regularization $\widetilde{w}$ of a quasi-pseudometric modular $w$ is
left-continuous. -/
theorem isLeftContinuousModular_leftRegularization {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) :
    IsLeftContinuousModular (leftRegularization w) := by
  rw [isLeftContinuousModular_iff_iInf (isQuasiPseudometricModular_leftRegularization hw)]
  intro x y t
  refine le_antisymm
    (le_iInf fun r ↦ (isQuasiPseudometricModular_leftRegularization hw).antitone x y r.2.le)
    (le_iInf fun s ↦ ?_)
  obtain ⟨r, hsr, hrt⟩ := exists_between s.2
  exact (iInf_le (fun u : {u : Set.Ioi (0 : ℝ) // u < t} ↦ leftRegularization w u.1 x y)
    ⟨r, hrt⟩).trans (leftRegularization_le_of_lt w hsr x y)

/-- A quasi-pseudometric modular $w$ is left-continuous if and only if $\widetilde{w} = w$. -/
theorem isLeftContinuousModular_iff_leftRegularization_eq {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) :
    IsLeftContinuousModular w ↔ leftRegularization w = w := by
  rw [isLeftContinuousModular_iff_iInf hw]
  exact ⟨fun h ↦ by funext t x y; exact (h x y t).symm,
    fun h x y t ↦ (congrFun (congrFun (congrFun h t) x) y).symm⟩

/-- Left regularization preserves strong uniform continuity. -/
theorem IsStronglyUniformContinuous.leftRegularization {w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    {w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞} (hw₁ : IsQuasiPseudometricModular w₁) {f : X → Y}
    (hf : IsStronglyUniformContinuous w₁ w₂ f) :
    IsStronglyUniformContinuous (leftRegularization w₁) (leftRegularization w₂) f := by
  intro t
  obtain ⟨s, hs⟩ := hf (posHalf t)
  exact ⟨s, fun x y ↦ ((leftRegularization_le_of_lt w₂ (posHalf_lt t) (f x) (f y)).trans
    (hs x y)).trans (le_leftRegularization hw₁ s x y)⟩

/-- Left regularization preserves nonexpansiveness. -/
theorem IsModularNonexpansive.leftRegularization {w₁ : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    {w₂ : Set.Ioi (0 : ℝ) → Y → Y → ℝ≥0∞} {f : X → Y}
    (hf : IsModularNonexpansive w₁ w₂ f) :
    IsModularNonexpansive (leftRegularization w₁) (leftRegularization w₂) f :=
  fun _ x y ↦ iInf_mono fun s ↦ hf s.1 x y

end LeftRegularization

section ModularCategories

/-- A bundled quasi-pseudometric modular space $(X, w)$, forming the objects of $\mathsf{QPMod}$. -/
structure QPModSpace : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The quasi-pseudometric modular on `carrier`. -/
  modular : Set.Ioi (0 : ℝ) → carrier → carrier → ℝ≥0∞
  /-- Proof that `modular` is a quasi-pseudometric modular. -/
  isModular : IsQuasiPseudometricModular modular

/-- Coercion from `QPModSpace` to its carrier type. -/
instance : CoeSort QPModSpace.{u} (Type u) := ⟨QPModSpace.carrier⟩

/-- A bundled left-continuous quasi-pseudometric modular space, forming the objects of
$\mathsf{LQPMod}$. -/
structure LQPModSpace : Type (u + 1) extends QPModSpace.{u} where
  /-- Proof that `modular` is left-continuous. -/
  isLeftContinuous : IsLeftContinuousModular modular

/-- Coercion from `LQPModSpace` to its carrier type. -/
instance : CoeSort LQPModSpace.{u} (Type u) := ⟨fun X ↦ X.carrier⟩

/-- A strongly uniformly continuous morphism between quasi-pseudometric modular spaces. -/
structure StronglyUniformHom (X Y : QPModSpace.{u}) : Type u where
  /-- The underlying function. -/
  toFun : X → Y
  /-- Proof of strong uniform continuity. -/
  stronglyUniform : IsStronglyUniformContinuous X.modular Y.modular toFun

namespace StronglyUniformHom

variable {X Y Z : QPModSpace.{u}}

/-- `FunLike` instance for `StronglyUniformHom`. -/
instance : FunLike (StronglyUniformHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : StronglyUniformHom X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem coe_mk (f : X → Y)
    (hf : IsStronglyUniformContinuous X.modular Y.modular f) : ⇑(mk f hf) = f := rfl
@[simp, grind =] theorem toFun_eq_coe (f : StronglyUniformHom X Y) : f.toFun = f := rfl

/-- Identity strongly uniformly continuous morphism. -/
def id (X : QPModSpace.{u}) : StronglyUniformHom X X := ⟨fun x ↦ x, fun t ↦ ⟨t, fun _ _ ↦ le_rfl⟩⟩

/-- Composition of strongly uniformly continuous morphisms. -/
def comp (g : StronglyUniformHom Y Z) (f : StronglyUniformHom X Y) : StronglyUniformHom X Z :=
  ⟨fun x ↦ g (f x), fun t ↦ by
    obtain ⟨s, hs⟩ := g.stronglyUniform t
    obtain ⟨r, hr⟩ := f.stronglyUniform s
    exact ⟨r, fun x y ↦ (hs (f x) (f y)).trans (hr x y)⟩⟩

end StronglyUniformHom

/-- Category $\mathsf{QPMod}$ of quasi-pseudometric modular spaces and strongly uniformly continuous
maps. -/
instance instCategoryQPModSpace : Category.{u} QPModSpace.{u} where
  Hom X Y := StronglyUniformHom X Y; id := StronglyUniformHom.id
  comp f g := g.comp f; id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

/-- Category $\mathsf{LQPMod}$ of left-continuous quasi-pseudometric modular spaces and strongly
uniformly continuous maps. -/
instance instCategoryLQPModSpace : Category.{u} LQPModSpace.{u} where
  Hom X Y := StronglyUniformHom X.toQPModSpace Y.toQPModSpace
  id X := StronglyUniformHom.id X.toQPModSpace
  comp f g := g.comp f; id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

/-- Full inclusion functor $\mathscr{I} : \mathsf{LQPMod} \hookrightarrow \mathsf{QPMod}$. -/
def lqpmodInclusion : LQPModSpace.{u} ⥤ QPModSpace.{u} where
  obj X := X.toQPModSpace; map f := f

/-- `lqpmodInclusion` is faithful. -/
instance instFaithfulLqpmodInclusion : lqpmodInclusion.{u}.Faithful where map_injective h := h

/-- `lqpmodInclusion` is full. -/
instance instFullLqpmodInclusion : lqpmodInclusion.{u}.Full where map_surjective f := ⟨f, rfl⟩

/-- Left-regularization functor $\mathscr{L} : \mathsf{QPMod} \to \mathsf{LQPMod}$ sending
$(X, w)$ to $(X, \widetilde{w})$ and leaving underlying maps unchanged. -/
noncomputable def leftRegularizationFunctor : QPModSpace.{u} ⥤ LQPModSpace.{u} where
  obj X := ⟨⟨X.carrier, leftRegularization X.modular,
    isQuasiPseudometricModular_leftRegularization X.isModular⟩,
    isLeftContinuousModular_leftRegularization X.isModular⟩
  map {X _} f := ⟨f.toFun, f.stronglyUniform.leftRegularization X.isModular⟩

/-- Explicit adjunction $\mathscr{L} \dashv \mathscr{I}$ between left regularization and the
inclusion $\mathsf{LQPMod} \hookrightarrow \mathsf{QPMod}$. -/
noncomputable def leftRegularizationAdjunction :
    leftRegularizationFunctor.{u} ⊣ lqpmodInclusion.{u} where
  unit := { app := fun X ↦ ⟨fun x ↦ x, fun t ↦
    ⟨posHalf t, fun x y ↦ leftRegularization_le_of_lt X.modular (posHalf_lt t) x y⟩⟩ }
  counit := { app := fun Y ↦ ⟨fun y ↦ y, fun t ↦
    ⟨t, fun x y ↦ le_leftRegularization Y.isModular t x y⟩⟩ }

/-- $\mathsf{LQPMod}$ is a reflective full subcategory of $\mathsf{QPMod}$ with reflector
`leftRegularizationFunctor`. -/
noncomputable instance instReflectiveLqpmodInclusion : Reflective lqpmodInclusion.{u} where
  L := leftRegularizationFunctor.{u}; adj := leftRegularizationAdjunction.{u}

/-- A nonexpansive morphism between quasi-pseudometric modular spaces. -/
structure NonexpansiveHom (X Y : QPModSpace.{u}) : Type u where
  /-- The underlying function. -/
  toFun : X → Y
  /-- Proof of nonexpansiveness. -/
  nonexpansive : IsModularNonexpansive X.modular Y.modular toFun

namespace NonexpansiveHom

variable {X Y Z : QPModSpace.{u}}

/-- `FunLike` instance for `NonexpansiveHom`. -/
instance : FunLike (NonexpansiveHom X Y) X Y where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : NonexpansiveHom X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem coe_mk (f : X → Y)
    (hf : IsModularNonexpansive X.modular Y.modular f) : ⇑(mk f hf) = f := rfl
@[simp, grind =] theorem toFun_eq_coe (f : NonexpansiveHom X Y) : f.toFun = f := rfl

/-- Identity nonexpansive morphism. -/
def id (X : QPModSpace.{u}) : NonexpansiveHom X X := ⟨fun x ↦ x, fun _ _ _ ↦ le_rfl⟩

/-- Composition of nonexpansive morphisms. -/
def comp (g : NonexpansiveHom Y Z) (f : NonexpansiveHom X Y) : NonexpansiveHom X Z :=
  ⟨fun x ↦ g (f x), fun t x y ↦ (g.nonexpansive t (f x) (f y)).trans (f.nonexpansive t x y)⟩

/-- Every nonexpansive morphism underlies a strongly uniformly continuous morphism. -/
def toStronglyUniformHom (f : NonexpansiveHom X Y) : StronglyUniformHom X Y :=
  ⟨f.toFun, f.nonexpansive.isModularLipschitz.isStronglyUniformContinuous⟩

end NonexpansiveHom

/-- Objects of the category $\mathsf{QPMod}_n$ of quasi-pseudometric modular spaces with
nonexpansive maps. -/
structure QPModN : Type (u + 1) where
  /-- The underlying quasi-pseudometric modular space. -/
  space : QPModSpace.{u}

/-- Coercion from `QPModN` to its underlying carrier type. -/
instance : CoeSort QPModN.{u} (Type u) := ⟨fun X ↦ X.space.carrier⟩

/-- Category $\mathsf{QPMod}_n$ of quasi-pseudometric modular spaces and nonexpansive maps. -/
instance instCategoryQPModN : Category.{u} QPModN.{u} where
  Hom X Y := NonexpansiveHom X.space Y.space; id X := NonexpansiveHom.id X.space
  comp f g := g.comp f; id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

/-- Faithful subcategory inclusion $\mathsf{QPMod}_n \to \mathsf{QPMod}$. -/
def qpmodNToQPMod : QPModN.{u} ⥤ QPModSpace.{u} where
  obj X := X.space; map f := f.toStronglyUniformHom

/-- `qpmodNToQPMod` is faithful. -/
instance instFaithfulQpmodNToQPMod : qpmodNToQPMod.{u}.Faithful where
  map_injective {X Y} _ _ h := NonexpansiveHom.ext fun x ↦
    congrArg (fun k : StronglyUniformHom X.space Y.space ↦ k x) h

/-- Objects of the category $\mathsf{LQPMod}_n$ of left-continuous quasi-pseudometric modular
spaces with nonexpansive maps. -/
structure LQPModN : Type (u + 1) where
  /-- The underlying left-continuous quasi-pseudometric modular space. -/
  space : LQPModSpace.{u}

/-- Coercion from `LQPModN` to its underlying carrier type. -/
instance : CoeSort LQPModN.{u} (Type u) := ⟨fun X ↦ X.space.carrier⟩

/-- Category $\mathsf{LQPMod}_n$ of left-continuous quasi-pseudometric modular spaces and
nonexpansive maps. -/
instance instCategoryLQPModN : Category.{u} LQPModN.{u} where
  Hom X Y := NonexpansiveHom X.space.toQPModSpace Y.space.toQPModSpace
  id X := NonexpansiveHom.id X.space.toQPModSpace
  comp f g := g.comp f; id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

/-- Full inclusion functor $\mathsf{LQPMod}_n \hookrightarrow \mathsf{QPMod}_n$. -/
def lqpmodNInclusion : LQPModN.{u} ⥤ QPModN.{u} where
  obj X := ⟨X.space.toQPModSpace⟩; map f := f

/-- `lqpmodNInclusion` is faithful. -/
instance instFaithfulLqpmodNInclusion : lqpmodNInclusion.{u}.Faithful where map_injective h := h

/-- `lqpmodNInclusion` is full. -/
instance instFullLqpmodNInclusion : lqpmodNInclusion.{u}.Full where map_surjective f := ⟨f, rfl⟩

/-- Left-regularization functor $\mathscr{L} : \mathsf{QPMod}_n \to \mathsf{LQPMod}_n$ on
nonexpansive morphisms. -/
noncomputable def leftRegularizationFunctorN : QPModN.{u} ⥤ LQPModN.{u} where
  obj X := ⟨⟨⟨X.space.carrier, leftRegularization X.space.modular,
    isQuasiPseudometricModular_leftRegularization X.space.isModular⟩,
    isLeftContinuousModular_leftRegularization X.space.isModular⟩⟩
  map f := ⟨f.toFun, f.nonexpansive.leftRegularization⟩

/-- The step metric modular on a type $X$: $w(t, x, y) = 0$ if $x = y$ or $t \ge 1$, and
$w(t, x, y) = 1$ if $x \ne y$ and $0 < t < 1$. -/
noncomputable def stepModular (X : Type*) (t : Set.Ioi (0 : ℝ)) (x y : X) : ℝ≥0∞ := by
  classical
  exact if x = y then 0 else if t.1 < 1 then 1 else 0

lemma stepModular_def (X : Type*) (t : Set.Ioi (0 : ℝ)) (x y : X) :
    stepModular X t x y = by classical exact if x = y then 0 else if t.1 < 1 then 1 else 0 := rfl

/-- `stepModular X` is a metric modular on any type $X$. -/
theorem isMetricModular_stepModular (X : Type*) : IsMetricModular (stepModular X) := by
  classical
  have hqpm : IsQuasiPseudometricModular (stepModular X) := by
    refine ⟨fun t x ↦ by simp [stepModular], fun t s x y z ↦ ?_⟩
    simp only [stepModular, val_posAdd]
    by_cases hxy : x = y
    · simp [hxy]
    · by_cases hts : t.1 + s.1 < 1
      · have ht : t.1 < 1 := (lt_add_of_pos_right t.1 s.2).trans hts
        have hs : s.1 < 1 := (lt_add_of_pos_left s.1 t.2).trans hts
        by_cases hxz : x = z
        · subst hxz; simp [hxy, hts, hs]
        · simp [hxy, hts, hxz, ht]
      · simp [hxy, hts]
  refine ⟨isQuasiMetricModular_of_eq hqpm fun x y h ↦ ?_, fun t x y ↦ ?_⟩
  · have hhalf := (h ⟨1 / 2, by norm_num⟩).1
    by_contra hne
    have hlt1 : (1 / 2 : ℝ) < 1 := by norm_num
    simp only [stepModular, hne, hlt1, ↓reduceIte] at hhalf
    exact one_ne_zero hhalf
  · simp only [stepModular]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]

/-- Explicit formula for the left regularization of `stepModular X`: $0$ when $x = y$ or $t > 1$,
and $1$ when $x \ne y$ and $0 < t \le 1$. -/
theorem leftRegularization_stepModular (X : Type*) (t : Set.Ioi (0 : ℝ)) (x y : X) :
    leftRegularization (stepModular X) t x y =
      by classical exact if x = y then 0 else if t.1 ≤ 1 then 1 else 0 := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simp [leftRegularization_def, stepModular]
  · simp only [ite_eq_right hxy]
    by_cases ht : t.1 ≤ 1
    · rw [ite_eq_left ht]
      have hhalf_lt : t.1 / 2 < 1 := (half_lt_self t.2).trans_le ht
      refine le_antisymm ?_ ?_
      · exact (leftRegularization_le_of_lt (stepModular X) (posHalf_lt t) x y).trans_eq
          (by simp only [stepModular, val_posHalf, hxy, hhalf_lt, ↓reduceIte])
      · refine le_iInf fun s ↦ ?_
        have hs : s.1.1 < 1 := lt_of_lt_of_le s.2 ht
        simp only [stepModular, hxy, hs, ↓reduceIte, le_refl]
    · rw [ite_eq_right ht]
      push Not at ht
      refine le_antisymm ?_ zero_le
      obtain ⟨s, hs1, hst⟩ := exists_between (show (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ)) < t from ht)
      have hs_notlt : ¬ s.1 < 1 := not_lt.mpr (Subtype.mk_lt_mk.mp hs1).le
      exact (leftRegularization_le_of_lt (stepModular X) hst x y).trans_eq
        (by simp only [stepModular, hxy, hs_notlt, ↓reduceIte])

/-- The identity map $(X, \mathrm{stepModular}\,X) \to (X, \mathrm{stepModular}\,X)$ is
nonexpansive. -/
theorem isModularNonexpansive_id_stepModular (X : Type*) :
    IsModularNonexpansive (stepModular X) (stepModular X) id := fun _ _ _ ↦ le_rfl

/-- On any nontrivial type $X$, the identity map $(X, w) \to (X, \widetilde{w})$ for
$w = \mathrm{stepModular}\,X$ fails to be nonexpansive at $t = 1$ (since
$\widetilde{w}(1, x, y) = 1 \not\le 0 = w(1, x, y)$ for $x \ne y$). -/
theorem not_isModularNonexpansive_id_stepModular_to_leftRegularization (X : Type*) [Nontrivial X] :
    ¬ IsModularNonexpansive (stepModular X) (leftRegularization (stepModular X)) id := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have h1 := h ⟨1, zero_lt_one⟩ x y
  rw [leftRegularization_stepModular] at h1
  classical
  simp [stepModular, hxy] at h1

end ModularCategories

end Papers.arxiv_2604_27588
