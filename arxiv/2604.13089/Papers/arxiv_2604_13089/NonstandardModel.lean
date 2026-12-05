module

public import Mathlib.Algebra.Order.Ring.StandardPart
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Nonstandard Superstructure Models, Asymptotic Spaces, and Introductory Examples

This module formalizes the foundational definitions and first two examples of Section 1 of
Alexander Shnirelman's paper *On the Structure of Asymptotic Space of the Lobachevsky Plane*
(`arXiv:2604.13089v1`):
- The nonstandard real superstructure interface `NonstandardRealExt` (recording the ordered-field
  embedding $\mathbb{R} \hookrightarrow {}^*\mathbb{R}$ together with transferred elementary
  functions ${}^*\exp$, ${}^*\log$, ${}^*\cos$, ${}^*\cosh$, ${}^*\sinh$) and its canonical
  ultraproduct realization on `Filter.Germ (U : Filter ι) ℝ` and `Hyperreal`.
- Definition 1.1 (`AsymptoticSpace`): for a metric space $(X, d)$, basepoint $O \in X$,
  ultrafilter $\mathcal{U}$, and positive infinitesimal $\varepsilon \in {}^*\mathbb{R}$, the
  finite galaxy $Y = \{y \in {}^*X \mid \varepsilon \cdot {}^*d({}^*O, y) \text{ is finite}\}$ and
  the standard metric quotient $\mathcal{X}_0 = \mathrm{st}({}^*\mathcal{X}_\varepsilon) =
  Y / {\approx}$.
- Examples 1 and 2 (`main.tex:200–216`): explicit isometric identifications of $\mathcal{X}_0$ for
  Euclidean space $\mathbb{R}^n$ and the integers $\mathbb{Z}$.

## Main declarations

- `Papers.«arxiv-2604.13089».NonstandardRealExt`,
  `Papers.«arxiv-2604.13089».instNonstandardRealExtGerm`: nonstandard real field extension with
  transferred analytic functions and its ultraproduct instance.
- `Papers.«arxiv-2604.13089».starDist`, `Papers.«arxiv-2604.13089».rescaledStarDist`,
  `Papers.«arxiv-2604.13089».FiniteGalaxy`, `Papers.«arxiv-2604.13089».AsymptoticSpace`:
  Definition 1.1 (`st(*X_ε)`).
- `Papers.«arxiv-2604.13089».example1_euclideanSpace_isometryEquiv`,
  `Papers.«arxiv-2604.13089».example2_int_isometryEquiv`: Examples 1 and 2 of Section 1.

## Source correspondence

- `main.tex`, Section 1 (`Introduction`, lines 51–216):
  Definition 1.1 (`main.tex:183–184`) and Examples 1–2 (`main.tex:200–216`).
-/

@[expose] public section

open Filter ArchimedeanClass
open scoped Topology

namespace Papers.arxiv_2604_13089

/-! ### Nonstandard Real Superstructure Extension -/

/-- Canonical ordered-ring embedding $\mathbb{R} \hookrightarrow {}^*\mathbb{R}$ on an
ultrafilter germ field `Filter.Germ (U : Filter ι) ℝ`. -/
def germRealOrderRingHom {ι : Type*} (U : Ultrafilter ι) :
    ℝ →+*o Filter.Germ (U : Filter ι) ℝ where
  toFun r := (r : Filter.Germ (U : Filter ι) ℝ)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' _ _ h := Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ h)

/-- A nonstandard real superstructure model $K = {}^*\mathbb{R}$ equipped with an ordered-field
embedding `toReal : ℝ →+*o K` and nonstandard extensions of $\exp$, $\log$, $\cos$, $\cosh$, and
$\sinh$ satisfying the first-order identities and inequalities transferred from $\mathbb{R}$. -/
class NonstandardRealExt (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K] where
  /-- Standard real embedding $\mathbb{R} \hookrightarrow {}^*\mathbb{R}$. -/
  toReal : ℝ →+*o K
  /-- Nonstandard exponential ${}^*\exp : {}^*\mathbb{R} \to {}^*\mathbb{R}$. -/
  starExp : K → K
  /-- Nonstandard natural logarithm ${}^*\log : {}^*\mathbb{R} \to {}^*\mathbb{R}$. -/
  starLog : K → K
  /-- Nonstandard cosine ${}^*\cos : {}^*\mathbb{R} \to {}^*\mathbb{R}$. -/
  starCos : K → K
  /-- Nonstandard hyperbolic cosine ${}^*\cosh : {}^*\mathbb{R} \to {}^*\mathbb{R}$. -/
  starCosh : K → K
  /-- Nonstandard hyperbolic sine ${}^*\sinh : {}^*\mathbb{R} \to {}^*\mathbb{R}$. -/
  starSinh : K → K
  starExp_toReal : ∀ x : ℝ, starExp (toReal x) = toReal (Real.exp x)
  starLog_toReal : ∀ x : ℝ, starLog (toReal x) = toReal (Real.log x)
  starCos_toReal : ∀ x : ℝ, starCos (toReal x) = toReal (Real.cos x)
  starExp_pos : ∀ x : K, 0 < starExp x
  starExp_add : ∀ x y : K, starExp (x + y) = starExp x * starExp y
  starExp_neg : ∀ x : K, starExp (-x) = (starExp x)⁻¹
  starExp_zero : starExp 0 = 1
  starExp_strictMono : StrictMono starExp
  starLog_starExp : ∀ x : K, starLog (starExp x) = x
  starExp_starLog : ∀ {x : K}, 0 < x → starExp (starLog x) = x
  starLog_mul : ∀ {x y : K}, 0 < x → 0 < y → starLog (x * y) = starLog x + starLog y
  starLog_inv : ∀ x : K, starLog x⁻¹ = -starLog x
  starLog_one : starLog 1 = 0
  starLog_le_starLog : ∀ {x y : K}, 0 < x → x ≤ y → starLog x ≤ starLog y
  starCos_zero : starCos 0 = 1
  starCos_le_one : ∀ x : K, starCos x ≤ 1
  neg_one_le_starCos : ∀ x : K, -1 ≤ starCos x
  starCos_neg : ∀ x : K, starCos (-x) = starCos x
  starCos_sub_starCos_le : ∀ x y : K, |starCos x - starCos y| ≤ |x - y|
  one_sub_sq_div_two_le_starCos : ∀ x : K, 1 - x ^ 2 / 2 ≤ starCos x
  quarter_sq_le_one_sub_starCos : ∀ {x : K}, 0 ≤ x → x ≤ 1 → x ^ 2 / 4 ≤ 1 - starCos x
  starCos_sub_two_pi_mul_int :
    ∀ (x : K) (k : ℤ), starCos (x - (k : K) * toReal (2 * Real.pi)) = starCos x
  starCosh_eq : ∀ x : K, starCosh x = (starExp x + starExp (-x)) / 2
  starSinh_eq : ∀ x : K, starSinh x = (starExp x - starExp (-x)) / 2

namespace NonstandardRealExt

variable {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-- Every standard real $r \in \mathbb{R}$ lies in the finite subring of $K$. -/
theorem archimedeanClassMk_toReal_nonneg (r : ℝ) : 0 ≤ ArchimedeanClass.mk (toReal (K := K) r) :=
  mk_map_nonneg_of_archimedean (toReal (K := K)) r

/-- Every nonzero standard real $r \in \mathbb{R}$ has Archimedean class $0$ in $K$. -/
theorem archimedeanClassMk_toReal {r : ℝ} (hr : r ≠ 0) :
    ArchimedeanClass.mk (toReal (K := K) r) = 0 :=
  mk_map_of_archimedean' (toReal (K := K)) hr

/-- The standard part of `toReal r` equals $r$. -/
theorem stdPart_toReal (r : ℝ) : stdPart (toReal (K := K) r) = r :=
  stdPart_map_real (toReal (K := K)) r

/-- If $x \in K$ is finite and $r = \mathrm{st}(x)$, then $x - \mathrm{toReal}(r)$ is
infinitesimal (`0 < ArchimedeanClass.mk (x - toReal r)`). -/
theorem archimedeanClassMk_sub_toReal_stdPart_pos {x : K} (hx : 0 ≤ ArchimedeanClass.mk x) :
    0 < ArchimedeanClass.mk (x - toReal (stdPart x)) :=
  mk_sub_stdPart_pos (toReal (K := K)) hx

/-- If $u \in K$ is positive and belongs to Archimedean class $0$ (finite and non-infinitesimal),
then ${}^*\log u$ is finite. -/
theorem starLog_finite_of_archimedeanClass_eq_zero {u : K} (hu : 0 < u)
    (hmk : ArchimedeanClass.mk u = 0) :
    0 ≤ ArchimedeanClass.mk (starLog u) := by
  have hfin : 0 ≤ ArchimedeanClass.mk u := hmk.ge
  have hst_ne : stdPart u ≠ 0 := mt stdPart_eq_zero.mp (not_not.mpr hmk)
  have hst_nonneg : 0 ≤ stdPart u := stdPart_nonneg hu.le
  have hst_pos : 0 < stdPart u := lt_of_le_of_ne hst_nonneg hst_ne.symm
  have hlb : toReal (stdPart u / 2) ≤ u := by
    by_contra hnot
    push Not at hnot
    have hle := stdPart_monotoneOn hfin (archimedeanClassMk_toReal_nonneg _) hnot.le
    rw [stdPart_toReal] at hle
    linarith
  have hub : u ≤ toReal (stdPart u + 1) := by
    by_contra hnot
    push Not at hnot
    have hle := stdPart_monotoneOn (archimedeanClassMk_toReal_nonneg _) hfin hnot.le
    rw [stdPart_toReal] at hle
    linarith
  have htoReal_mono : StrictMono (toReal (K := K)) :=
    (toReal).monotone'.strictMono_of_injective (toReal).injective
  have hlog_lb : toReal (Real.log (stdPart u / 2)) ≤ starLog u := by
    rw [← starLog_toReal]
    have hpos_div : (0 : K) < toReal (stdPart u / 2) := by
      rw [← map_zero (toReal (K := K))]
      exact htoReal_mono (by linarith)
    exact starLog_le_starLog hpos_div hlb
  have hlog_ub : starLog u ≤ toReal (Real.log (stdPart u + 1)) := by
    rw [← starLog_toReal]
    exact starLog_le_starLog hu hub
  exact mk_nonneg_of_le_of_le_of_archimedean (toReal (K := K)) hlog_lb hlog_ub

/-- For positive $x, y \in K$ in the same Archimedean class, $\log x - \log y$ is finite. -/
theorem archimedeanClassMk_starLog_sub_nonneg {x y : K} (hx : 0 < x) (hy : 0 < y)
    (hmk : ArchimedeanClass.mk x = ArchimedeanClass.mk y) :
    0 ≤ ArchimedeanClass.mk (starLog x - starLog y) := by
  have hdiv_pos : 0 < x / y := div_pos hx hy
  have hdiv_mk : ArchimedeanClass.mk (x / y) = 0 := by
    simp [mk_div, hmk, hy.ne']
  have hlog_div : starLog (x / y) = starLog x - starLog y := by
    rw [div_eq_mul_inv, starLog_mul hx (inv_pos.mpr hy), starLog_inv, sub_eq_add_neg]
  rw [← hlog_div]
  exact starLog_finite_of_archimedeanClass_eq_zero hdiv_pos hdiv_mk

end NonstandardRealExt

/-- Elementary real bound $x^2 / 4 \le 1 - \cos x$ for $0 \le x \le 1$. -/
theorem quarter_sq_le_one_sub_cos_real {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 / 4 ≤ 1 - Real.cos x := by
  have hsin : (3 : ℝ) / 8 * x ≤ Real.sin (x / 2) := by
    rcases eq_or_lt_of_le hx0 with rfl | hxp
    · simp
    · have hgt : x / 2 - (x / 2) ^ 3 / 6 < Real.sin (x / 2) :=
        Real.sin_gt_sub_cube (by linarith)
      nlinarith [sq_nonneg x]
  have h1c : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    have hsq := Real.sin_sq_add_cos_sq (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at this
    linarith
  rw [h1c]
  nlinarith

/-- Canonical `NonstandardRealExt` instance on any ultrafilter germ field
`Filter.Germ (U : Filter ι) ℝ` (in particular on `Hyperreal`). -/
noncomputable instance instNonstandardRealExtGerm {ι : Type*} (U : Ultrafilter ι) :
    NonstandardRealExt (Filter.Germ (U : Filter ι) ℝ) where
  toReal := germRealOrderRingHom U
  starExp := Filter.Germ.map Real.exp
  starLog := Filter.Germ.map Real.log
  starCos := Filter.Germ.map Real.cos
  starCosh := Filter.Germ.map Real.cosh
  starSinh := Filter.Germ.map Real.sinh
  starExp_toReal _ := rfl
  starLog_toReal _ := rfl
  starCos_toReal _ := rfl
  starExp_pos x := Filter.Germ.inductionOn x fun _ ↦
    Filter.Germ.coe_lt.mpr (Eventually.of_forall fun _ ↦ Real.exp_pos _)
  starExp_add x y := Filter.Germ.inductionOn₂ x y fun _ _ ↦
    Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ Real.exp_add _ _)
  starExp_neg x := Filter.Germ.inductionOn x fun _ ↦
    Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ Real.exp_neg _)
  starExp_zero := Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ Real.exp_zero)
  starExp_strictMono x y := Filter.Germ.inductionOn₂ x y fun _ _ h ↦
    Filter.Germ.coe_lt.mpr ((Filter.Germ.coe_lt.mp h).mono fun _ hi ↦ Real.exp_lt_exp.mpr hi)
  starLog_starExp x := Filter.Germ.inductionOn x fun _ ↦
    Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ Real.log_exp _)
  starExp_starLog {x} hx := Filter.Germ.inductionOn x (fun _ h ↦
    Filter.Germ.coe_eq.mpr ((Filter.Germ.coe_lt.mp h).mono fun _ hi ↦ Real.exp_log hi)) hx
  starLog_mul {x y} hx hy := Filter.Germ.inductionOn₂ x y (fun _ _ hx' hy' ↦
    Filter.Germ.coe_eq.mpr (((Filter.Germ.coe_lt.mp hx').and (Filter.Germ.coe_lt.mp hy')).mono
      fun _ ⟨h1, h2⟩ ↦ Real.log_mul h1.ne' h2.ne')) hx hy
  starLog_inv x := Filter.Germ.inductionOn x fun _ ↦
    Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ Real.log_inv _)
  starLog_one := Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ Real.log_one)
  starLog_le_starLog {x y} hx hxy := Filter.Germ.inductionOn₂ x y (fun _ _ hx' hxy' ↦
    Filter.Germ.coe_le.mpr (((Filter.Germ.coe_lt.mp hx').and (Filter.Germ.coe_le.mp hxy')).mono
      fun _ ⟨h1, h2⟩ ↦ Real.log_le_log h1 h2)) hx hxy
  starCos_zero := Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ Real.cos_zero)
  starCos_le_one x := Filter.Germ.inductionOn x fun _ ↦
    Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ Real.cos_le_one _)
  neg_one_le_starCos x := Filter.Germ.inductionOn x fun _ ↦
    Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ Real.neg_one_le_cos _)
  starCos_neg x := Filter.Germ.inductionOn x fun _ ↦
    Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ Real.cos_neg _)
  starCos_sub_starCos_le x y := Filter.Germ.inductionOn₂ x y fun _ _ ↦
    Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ Real.abs_cos_sub_cos_le _ _)
  one_sub_sq_div_two_le_starCos x := Filter.Germ.inductionOn x fun _ ↦
    Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ Real.one_sub_sq_div_two_le_cos)
  quarter_sq_le_one_sub_starCos {x} hx0 hx1 := Filter.Germ.inductionOn x (fun _ h0 h1 ↦
    Filter.Germ.coe_le.mpr (((Filter.Germ.coe_le.mp h0).and (Filter.Germ.coe_le.mp h1)).mono
      fun _ ⟨h0', h1'⟩ ↦ quarter_sq_le_one_sub_cos_real h0' h1')) hx0 hx1
  starCos_sub_two_pi_mul_int x k := Filter.Germ.inductionOn x fun fx ↦
    Filter.Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ by
      change Real.cos (fx i - (k : ℝ) * (2 * Real.pi)) = Real.cos (fx i)
      have h := Real.cos_sub_int_mul_two_pi (fx i) k
      convert h using 2)
  starCosh_eq x := Filter.Germ.inductionOn x fun _ ↦
    Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ Real.cosh_eq _)
  starSinh_eq x := Filter.Germ.inductionOn x fun _ ↦
    Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ Real.sinh_eq _)

/-! ### Definition 1.1: Nonstandard Asymptotic Space `st(*X_ε)` -/

section AsymptoticSpaceDef

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*} (U : Ultrafilter ι)

/-- Nonstandard distance ${}^*d(x, y) \in {}^*\mathbb{R}$ on the ultrapower
`Filter.Germ (U : Filter ι) X`. -/
noncomputable def starDist (x y : Filter.Germ (U : Filter ι) X) :
    Filter.Germ (U : Filter ι) ℝ :=
  Filter.Germ.map₂ dist x y

/-- Definitional unfolding of `starDist`. -/
theorem starDist_def (x y : Filter.Germ (U : Filter ι) X) :
    starDist U x y = Filter.Germ.map₂ dist x y := rfl

/-- Rescaled nonstandard distance ${}^*d_\varepsilon(x, y) = \varepsilon \cdot {}^*d(x, y)$
(`main.tex:163`). -/
noncomputable def rescaledStarDist (ε : Filter.Germ (U : Filter ι) ℝ)
    (x y : Filter.Germ (U : Filter ι) X) : Filter.Germ (U : Filter ι) ℝ :=
  ε * starDist U x y

/-- Definitional unfolding of `rescaledStarDist`. -/
theorem rescaledStarDist_def (ε : Filter.Germ (U : Filter ι) ℝ)
    (x y : Filter.Germ (U : Filter ι) X) :
    rescaledStarDist U ε x y = ε * starDist U x y := rfl

theorem starDist_nonneg (x y : Filter.Germ (U : Filter ι) X) : 0 ≤ starDist U x y :=
  Filter.Germ.inductionOn₂ x y fun _ _ ↦
    Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ dist_nonneg)

theorem starDist_self (x : Filter.Germ (U : Filter ι) X) : starDist U x x = 0 :=
  Filter.Germ.inductionOn x fun _ ↦
    Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ dist_self _)

theorem starDist_comm (x y : Filter.Germ (U : Filter ι) X) : starDist U x y = starDist U y x :=
  Filter.Germ.inductionOn₂ x y fun _ _ ↦
    Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ dist_comm _ _)

theorem starDist_triangle (x y z : Filter.Germ (U : Filter ι) X) :
    starDist U x z ≤ starDist U x y + starDist U y z :=
  Filter.Germ.inductionOn₃ x y z fun _ _ _ ↦
    Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ dist_triangle _ _ _)

/-- The finite part (galaxy) $Y \subset {}^*X$ consisting of points at finite
${}^*d_\varepsilon$-distance from the standard basepoint ${}^*O$ (`main.tex:171–173`). -/
abbrev FiniteGalaxy (O : X) (ε : Filter.Germ (U : Filter ι) ℝ) : Type _ :=
  { y : Filter.Germ (U : Filter ι) X //
      0 ≤ ArchimedeanClass.mk (rescaledStarDist U ε (↑O) y) }

/-- Every pair of points in `FiniteGalaxy U O ε` has finite rescaled nonstandard distance
when $0 \le \varepsilon$. -/
theorem finite_rescaledStarDist_of_mem_galaxy {O : X} {ε : Filter.Germ (U : Filter ι) ℝ}
    (hε : 0 ≤ ε) (x y : FiniteGalaxy U O ε) :
    0 ≤ ArchimedeanClass.mk (rescaledStarDist U ε x.1 y.1) := by
  have hnonneg : 0 ≤ rescaledStarDist U ε x.1 y.1 :=
    mul_nonneg hε (starDist_nonneg U x.1 y.1)
  have hsum_nonneg : 0 ≤ rescaledStarDist U ε (↑O) x.1 + rescaledStarDist U ε (↑O) y.1 :=
    add_nonneg (mul_nonneg hε (starDist_nonneg U _ _)) (mul_nonneg hε (starDist_nonneg U _ _))
  have htri : rescaledStarDist U ε x.1 y.1 ≤
      rescaledStarDist U ε (↑O) x.1 + rescaledStarDist U ε (↑O) y.1 := by
    change ε * starDist U x.1 y.1 ≤ ε * starDist U (↑O) x.1 + ε * starDist U (↑O) y.1
    rw [← mul_add, starDist_comm U (↑O) x.1]
    exact mul_le_mul_of_nonneg_left (starDist_triangle U x.1 (↑O) y.1) hε
  have hsum : 0 ≤ ArchimedeanClass.mk
      (rescaledStarDist U ε (↑O) x.1 + rescaledStarDist U ε (↑O) y.1) :=
    le_trans (le_min x.2 y.2) (min_le_mk_add _ _)
  exact hsum.trans (mk_antitoneOn hnonneg hsum_nonneg htri)

/-- Pseudometric space structure on `FiniteGalaxy U O ε` with distance
$\delta(x, y) = \mathrm{st}({}^*d_\varepsilon(x, y))$ for $0 \le \varepsilon$. -/
@[instance_reducible]
noncomputable def pseudoMetricSpaceFiniteGalaxy {O : X} {ε : Filter.Germ (U : Filter ι) ℝ}
    (hε : 0 ≤ ε) : PseudoMetricSpace (FiniteGalaxy U O ε) where
  dist x y := stdPart (rescaledStarDist U ε x.1 y.1)
  dist_self x := by
    simp [rescaledStarDist, starDist_self]
  dist_comm x y := by
    simp [rescaledStarDist, starDist_comm]
  dist_triangle x y z := by
    have hxy := finite_rescaledStarDist_of_mem_galaxy U hε x y
    have hyz := finite_rescaledStarDist_of_mem_galaxy U hε y z
    have hsum : 0 ≤ ArchimedeanClass.mk
        (rescaledStarDist U ε x.1 y.1 + rescaledStarDist U ε y.1 z.1) :=
      le_trans (le_min hxy hyz) (min_le_mk_add _ _)
    have htri : rescaledStarDist U ε x.1 z.1 ≤
        rescaledStarDist U ε x.1 y.1 + rescaledStarDist U ε y.1 z.1 := by
      change ε * starDist U x.1 z.1 ≤ ε * starDist U x.1 y.1 + ε * starDist U y.1 z.1
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (starDist_triangle U x.1 y.1 z.1) hε
    calc
      stdPart (rescaledStarDist U ε x.1 z.1)
        ≤ stdPart (rescaledStarDist U ε x.1 y.1 + rescaledStarDist U ε y.1 z.1) :=
          stdPart_monotoneOn (finite_rescaledStarDist_of_mem_galaxy U hε x z) hsum htri
      _ = stdPart (rescaledStarDist U ε x.1 y.1) + stdPart (rescaledStarDist U ε y.1 z.1) :=
          stdPart_add hxy hyz

/-- Definition 1.1 (`main.tex:183–184`): the asymptotic space
$\mathcal{X}_0 = \mathrm{st}({}^*\mathcal{X}_\varepsilon) = Y / {\approx}$ obtained as the metric
separation quotient of `FiniteGalaxy U O ε`. -/
abbrev AsymptoticSpace (O : X) {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 ≤ ε) : Type _ :=
  @SeparationQuotient (FiniteGalaxy U O ε)
    (pseudoMetricSpaceFiniteGalaxy U hε).toUniformSpace.toTopologicalSpace

/-- Canonical `MetricSpace` instance on `AsymptoticSpace U O hε`. -/
noncomputable instance instMetricSpaceAsymptoticSpace (O : X)
    {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 ≤ ε) :
    MetricSpace (AsymptoticSpace U O hε) :=
  @SeparationQuotient.instMetricSpace (FiniteGalaxy U O ε) (pseudoMetricSpaceFiniteGalaxy U hε)

/-- Quotient projection from `FiniteGalaxy U O ε` to `AsymptoticSpace U O hε`. -/
noncomputable def AsymptoticSpace.mk {O : X} {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 ≤ ε)
    (y : FiniteGalaxy U O ε) : AsymptoticSpace U O hε :=
  @SeparationQuotient.mk (FiniteGalaxy U O ε)
    (pseudoMetricSpaceFiniteGalaxy U hε).toUniformSpace.toTopologicalSpace y

/-- Distance between two classes in `AsymptoticSpace U O hε`. -/
theorem AsymptoticSpace.dist_mk {O : X} {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 ≤ ε)
    (x y : FiniteGalaxy U O ε) :
    dist (AsymptoticSpace.mk U hε x) (AsymptoticSpace.mk U hε y) =
      stdPart (rescaledStarDist U ε x.1 y.1) :=
  @SeparationQuotient.dist_mk (FiniteGalaxy U O ε) (pseudoMetricSpaceFiniteGalaxy U hε) x y

/-- Induction principle on `AsymptoticSpace U O hε`. -/
theorem AsymptoticSpace.ind {O : X} {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 ≤ ε)
    {motive : AsymptoticSpace U O hε → Prop}
    (mk : ∀ y : FiniteGalaxy U O ε, motive (AsymptoticSpace.mk U hε y)) :
    ∀ a : AsymptoticSpace U O hε, motive a :=
  Quotient.ind mk

/-- Lift a pseudometric-preserving map from `FiniteGalaxy U O ε` to `AsymptoticSpace U O hε`. -/
noncomputable def AsymptoticSpace.lift {O : X} {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 ≤ ε)
    {β : Type*} (f : FiniteGalaxy U O ε → β)
    (hf : ∀ x y : FiniteGalaxy U O ε, stdPart (rescaledStarDist U ε x.1 y.1) = 0 → f x = f y) :
    AsymptoticSpace U O hε → β :=
  @SeparationQuotient.lift (FiniteGalaxy U O ε) β
    (pseudoMetricSpaceFiniteGalaxy U hε).toUniformSpace.toTopologicalSpace f
    (fun x y hxy ↦ hf x y (by
      have hd : @dist (FiniteGalaxy U O ε) (pseudoMetricSpaceFiniteGalaxy U hε).toDist x y = 0 := by
        rw [← @SeparationQuotient.dist_mk (FiniteGalaxy U O ε) (pseudoMetricSpaceFiniteGalaxy U hε),
          @SeparationQuotient.mk_eq_mk (FiniteGalaxy U O ε)
            (pseudoMetricSpaceFiniteGalaxy U hε).toUniformSpace.toTopologicalSpace x y |>.mpr hxy,
          dist_self]
      exact hd))

/-- Evaluation of `AsymptoticSpace.lift` on a quotient representative. -/
theorem AsymptoticSpace.lift_mk {O : X} {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 ≤ ε)
    {β : Type*} (f : FiniteGalaxy U O ε → β)
    (hf : ∀ x y : FiniteGalaxy U O ε, stdPart (rescaledStarDist U ε x.1 y.1) = 0 → f x = f y)
    (y : FiniteGalaxy U O ε) :
    AsymptoticSpace.lift U hε f hf (AsymptoticSpace.mk U hε y) = f y :=
  rfl

end AsymptoticSpaceDef

/-! ### Examples 1 and 2 (`main.tex:200–216`) -/

/-- Standard part distributes over finite sums of finite elements. -/
theorem stdPart_sum {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, 0 ≤ ArchimedeanClass.mk (f i)) :
    stdPart (∑ i ∈ s, f i) = ∑ i ∈ s, stdPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, stdPart_add, ih]
    · intro i hi; exact hf i (Finset.mem_insert_of_mem hi)
    · exact hf a (Finset.mem_insert_self a s)
    · refine Finset.sum_induction f (fun x ↦ 0 ≤ ArchimedeanClass.mk x) ?_ ?_ ?_
      · intro x y hx hy; exact le_trans (le_min hx hy) (min_le_mk_add x y)
      · rw [mk_zero]; exact le_top
      · intro i hi; exact hf i (Finset.mem_insert_of_mem hi)

/-- Standard part commutes with absolute value. -/
theorem stdPart_abs_of_fin {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    {x : K} : stdPart |x| = |stdPart x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (stdPart_nonneg hx)]
  · rw [abs_of_nonpos hx, stdPart_neg, abs_of_nonpos (stdPart_nonpos hx)]

/-- **Example 1** (`main.tex:200`): For $\mathcal{X} = \mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`), the asymptotic space $\mathcal{X}_0$ at basepoint $0$ is canonically
isometric to $\mathbb{R}^n$ for every ultrafilter $\mathcal{U}$ and every positive
$\varepsilon \in {}^*\mathbb{R}$. -/
noncomputable def example1_euclideanSpace_isometryEquiv (n : ℕ) {ι : Type*} (U : Ultrafilter ι)
    {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 < ε) :
    AsymptoticSpace U (0 : EuclideanSpace ℝ (Fin n)) hε.le ≃ᵢ EuclideanSpace ℝ (Fin n) := by
  have hcoord_fin (y : FiniteGalaxy U (0 : EuclideanSpace ℝ (Fin n)) ε) (i : Fin n) :
      0 ≤ ArchimedeanClass.mk
        (ε * Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) y.1) := by
    have hle : |ε * Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) y.1| ≤
        rescaledStarDist U ε (↑(0 : EuclideanSpace ℝ (Fin n))) y.1 := by
      rw [abs_mul, abs_of_pos hε]
      dsimp [rescaledStarDist, starDist]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      refine Filter.Germ.inductionOn y.1 fun f ↦
        Filter.Germ.coe_le.mpr (Eventually.of_forall fun k ↦ ?_)
      change |(f k).ofLp i| ≤ dist 0 (f k)
      rw [dist_zero_left]
      exact PiLp.norm_apply_le (f k) i
    have hrhs_nn : 0 ≤ rescaledStarDist U ε (↑(0 : EuclideanSpace ℝ (Fin n))) y.1 :=
      mul_nonneg hε.le (starDist_nonneg U _ _)
    rw [← mk_abs (ε * Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) y.1)]
    exact y.2.trans (mk_antitoneOn (abs_nonneg _) hrhs_nn hle)
  let toEuc : FiniteGalaxy U (0 : EuclideanSpace ℝ (Fin n)) ε → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ WithLp.toLp 2 fun i ↦
      stdPart (ε * Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) y.1)
  have hdist_toEuc (x y : FiniteGalaxy U (0 : EuclideanSpace ℝ (Fin n)) ε) :
      dist (toEuc x) (toEuc y) = stdPart (rescaledStarDist U ε x.1 y.1) := by
    have hsub_fin (i : Fin n) :
        0 ≤ ArchimedeanClass.mk
          (ε * Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) x.1 -
            ε * Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) y.1) :=
      le_trans (le_min (hcoord_fin x i) (hcoord_fin y i)) (min_le_mk_sub _ _)
    have hsq_eq :
        dist (toEuc x) (toEuc y) ^ 2 = stdPart (rescaledStarDist U ε x.1 y.1) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hterm (i : Fin n) :
          dist ((toEuc x).ofLp i) ((toEuc y).ofLp i) ^ 2 =
            stdPart ((ε * Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) x.1 -
              ε * Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) y.1) ^ 2) := by
        rw [Real.dist_eq, ← stdPart_sub (hcoord_fin x i) (hcoord_fin y i), sq, sq,
          abs_mul_abs_self, stdPart_mul (hsub_fin i) (hsub_fin i)]
      simp_rw [hterm]
      rw [← stdPart_sum Finset.univ
        (fun i ↦ (ε * Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) x.1 -
          ε * Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) y.1) ^ 2)
        (fun i _ ↦ by rw [sq, mk_mul]; exact add_nonneg (hsub_fin i) (hsub_fin i))]
      have hsum_eq :
          (∑ i : Fin n, (ε * Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) x.1 -
            ε * Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) y.1) ^ 2) =
          rescaledStarDist U ε x.1 y.1 ^ 2 := by
        dsimp [rescaledStarDist, starDist]
        refine Filter.Germ.inductionOn₃ ε x.1 y.1 fun fe fx fy ↦ ?_
        simp only [Filter.Germ.map_coe, Filter.Germ.map₂_coe]
        have hgerm_sum : ∀ s : Finset (Fin n),
            (∑ i ∈ s, ((fun k ↦ (fe k * (fx k).ofLp i - fe k * (fy k).ofLp i) ^ 2) :
              Filter.Germ (U : Filter ι) ℝ)) =
            ((fun k ↦ ∑ i ∈ s, (fe k * (fx k).ofLp i - fe k * (fy k).ofLp i) ^ 2) :
              Filter.Germ (U : Filter ι) ℝ) := by
          intro s
          induction s using Finset.induction_on with
          | empty => rfl
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, ih]
            exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun k ↦
              (Finset.sum_insert
                (f := fun i ↦ (fe k * (fx k).ofLp i - fe k * (fy k).ofLp i) ^ 2) ha).symm)
        have hlhs_eq :
            (∑ i : Fin n, (↑fe * ↑((fun v ↦ v.ofLp i) ∘ fx) -
              ↑fe * ↑((fun v ↦ v.ofLp i) ∘ fy)) ^ 2 : Filter.Germ (U : Filter ι) ℝ) =
            ∑ i ∈ Finset.univ,
              ((fun k ↦ (fe k * (fx k).ofLp i - fe k * (fy k).ofLp i) ^ 2) :
                Filter.Germ (U : Filter ι) ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hlhs_eq, hgerm_sum]
        refine Filter.Germ.coe_eq.mpr (Eventually.of_forall fun k ↦ ?_)
        change ∑ i : Fin n, (fe k * (fx k).ofLp i - fe k * (fy k).ofLp i) ^ 2 =
          (fe k * dist (fx k) (fy k)) ^ 2
        rw [EuclideanSpace.dist_eq, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.dist_eq, sq_abs]
        ring
      rw [hsum_eq, sq, stdPart_mul (finite_rescaledStarDist_of_mem_galaxy U hε.le x y)
        (finite_rescaledStarDist_of_mem_galaxy U hε.le x y), ← sq]
    have h1 : 0 ≤ dist (toEuc x) (toEuc y) := dist_nonneg
    have h2 : 0 ≤ stdPart (rescaledStarDist U ε x.1 y.1) :=
      stdPart_nonneg (mul_nonneg hε.le (starDist_nonneg U x.1 y.1))
    nlinarith [sq_nonneg (dist (toEuc x) (toEuc y) - stdPart (rescaledStarDist U ε x.1 y.1))]
  let fwd : AsymptoticSpace U (0 : EuclideanSpace ℝ (Fin n)) hε.le → EuclideanSpace ℝ (Fin n) :=
    AsymptoticSpace.lift U hε.le toEuc fun x y hxy ↦ by
      rw [← dist_eq_zero, hdist_toEuc, hxy]
  have hfwd_isom : Isometry fwd := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    induction a using AsymptoticSpace.ind U hε.le with | mk x =>
    induction b using AsymptoticSpace.ind U hε.le with | mk y =>
    dsimp [fwd]
    rw [AsymptoticSpace.lift_mk, AsymptoticSpace.lift_mk, AsymptoticSpace.dist_mk]
    exact hdist_toEuc x y
  let invGal (v : EuclideanSpace ℝ (Fin n)) : FiniteGalaxy U (0 : EuclideanSpace ℝ (Fin n)) ε :=
    ⟨Filter.Germ.map₂ (fun (e : ℝ) (w : EuclideanSpace ℝ (Fin n)) ↦ e⁻¹ • w) ε ↑v, by
      have hdist_eq :
          rescaledStarDist U ε (↑(0 : EuclideanSpace ℝ (Fin n)))
            (Filter.Germ.map₂ (fun (e : ℝ) (w : EuclideanSpace ℝ (Fin n)) ↦ e⁻¹ • w) ε ↑v) =
          ↑(‖v‖ : ℝ) := by
        dsimp [rescaledStarDist, starDist]
        refine Filter.Germ.inductionOn ε (fun fe hpos ↦ Filter.Germ.coe_eq.mpr ?_) hε
        refine (Filter.Germ.coe_lt.mp hpos).mono fun k hk ↦ ?_
        change fe k * dist 0 ((fe k)⁻¹ • v) = ‖v‖
        rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk, ← mul_assoc,
          mul_inv_cancel₀ hk.ne', one_mul]
      rw [hdist_eq]
      exact mk_map_nonneg_of_archimedean (germRealOrderRingHom U) ‖v‖⟩
  let inv : EuclideanSpace ℝ (Fin n) → AsymptoticSpace U (0 : EuclideanSpace ℝ (Fin n)) hε.le :=
    fun v ↦ AsymptoticSpace.mk U hε.le (invGal v)
  have hright : Function.RightInverse inv fwd := by
    intro v
    change AsymptoticSpace.lift U hε.le toEuc _ (AsymptoticSpace.mk U hε.le (invGal v)) = v
    rw [AsymptoticSpace.lift_mk]
    ext i
    dsimp [toEuc, invGal]
    have hcoord_eq :
        ε * Filter.Germ.map (fun w : EuclideanSpace ℝ (Fin n) ↦ w i)
          (Filter.Germ.map₂ (fun (e : ℝ) (w : EuclideanSpace ℝ (Fin n)) ↦ e⁻¹ • w) ε ↑v) =
        ↑(v i) := by
      refine Filter.Germ.inductionOn ε (fun fe hpos ↦ Filter.Germ.coe_eq.mpr ?_) hε
      refine (Filter.Germ.coe_lt.mp hpos).mono fun k hk ↦ ?_
      change fe k * ((fe k)⁻¹ • v).ofLp i = v.ofLp i
      rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
    rw [hcoord_eq]
    exact stdPart_map_real (germRealOrderRingHom U) (v i)
  exact
    { toFun := fwd
      invFun := inv
      left_inv := fun a ↦ hfwd_isom.injective (hright (fwd a))
      right_inv := hright
      isometry_toFun := hfwd_isom }

/-- **Example 2** (`main.tex:202–216`): For $\mathcal{X} = (\mathbb{Z}, d)$ with
$d(x, y) = |x - y|$, the asymptotic space $\mathcal{X}_0$ at basepoint $0$ is isometric to
$\mathbb{R}$ for every positive infinitesimal $\varepsilon \in {}^*\mathbb{R}$. -/
noncomputable def example2_int_isometryEquiv {ι : Type*} (U : Ultrafilter ι)
    {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε) :
    AsymptoticSpace U (0 : ℤ) hε.le ≃ᵢ ℝ := by
  have hval_fin (y : FiniteGalaxy U (0 : ℤ) ε) :
      0 ≤ ArchimedeanClass.mk (ε * Filter.Germ.map (fun k : ℤ ↦ (k : ℝ)) y.1) := by
    have hle : |ε * Filter.Germ.map (fun k : ℤ ↦ (k : ℝ)) y.1| ≤
        rescaledStarDist U ε (↑(0 : ℤ)) y.1 := by
      rw [abs_mul, abs_of_pos hε]
      dsimp [rescaledStarDist, starDist]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      refine Filter.Germ.inductionOn y.1 fun f ↦
        Filter.Germ.coe_le.mpr (Eventually.of_forall fun k ↦ ?_)
      change |(f k : ℝ)| ≤ dist (0 : ℤ) (f k)
      rw [Int.dist_eq, Int.cast_zero, zero_sub, abs_neg]
    have hrhs_nn : 0 ≤ rescaledStarDist U ε (↑(0 : ℤ)) y.1 :=
      mul_nonneg hε.le (starDist_nonneg U _ _)
    rw [← mk_abs (ε * Filter.Germ.map (fun k : ℤ ↦ (k : ℝ)) y.1)]
    exact y.2.trans (mk_antitoneOn (abs_nonneg _) hrhs_nn hle)
  let toR : FiniteGalaxy U (0 : ℤ) ε → ℝ :=
    fun y ↦ stdPart (ε * Filter.Germ.map (fun k : ℤ ↦ (k : ℝ)) y.1)
  have hdist_toR (x y : FiniteGalaxy U (0 : ℤ) ε) :
      dist (toR x) (toR y) = stdPart (rescaledStarDist U ε x.1 y.1) := by
    rw [Real.dist_eq, ← stdPart_sub (hval_fin x) (hval_fin y)]
    have habs :
        |ε * Filter.Germ.map (fun k : ℤ ↦ (k : ℝ)) x.1 -
          ε * Filter.Germ.map (fun k : ℤ ↦ (k : ℝ)) y.1| =
        rescaledStarDist U ε x.1 y.1 := by
      rw [← mul_sub, abs_mul, abs_of_pos hε]
      dsimp [rescaledStarDist, starDist]
      congr 1
      refine Filter.Germ.inductionOn₂ x.1 y.1 fun fx fy ↦
        Filter.Germ.coe_eq.mpr (Eventually.of_forall fun k ↦ ?_)
      change |(fx k : ℝ) - (fy k : ℝ)| = dist (fx k) (fy k)
      rw [Int.dist_eq]
    rw [← stdPart_abs_of_fin, habs]
  let fwd : AsymptoticSpace U (0 : ℤ) hε.le → ℝ :=
    AsymptoticSpace.lift U hε.le toR fun x y hxy ↦ by
      rw [← dist_eq_zero, hdist_toR, hxy]
  have hfwd_isom : Isometry fwd := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    induction a using AsymptoticSpace.ind U hε.le with | mk x =>
    induction b using AsymptoticSpace.ind U hε.le with | mk y =>
    dsimp [fwd]
    rw [AsymptoticSpace.lift_mk, AsymptoticSpace.lift_mk, AsymptoticSpace.dist_mk]
    exact hdist_toR x y
  let invGal (r : ℝ) : FiniteGalaxy U (0 : ℤ) ε :=
    ⟨Filter.Germ.map (fun e : ℝ ↦ ⌊r / e⌋) ε, by
      have hbound : rescaledStarDist U ε (↑(0 : ℤ)) (Filter.Germ.map (fun e : ℝ ↦ ⌊r / e⌋) ε) ≤
          ↑(|r| + 1) := by
        dsimp [rescaledStarDist, starDist]
        have hlt1 : ε < ↑(1 : ℝ) :=
          lt_of_pos_of_archimedean (germRealOrderRingHom U) hε_inf zero_lt_one
        refine Filter.Germ.inductionOn ε (fun fe hpos hlt ↦ Filter.Germ.coe_le.mpr ?_) hε hlt1
        refine ((Filter.Germ.coe_lt.mp hpos).and (Filter.Germ.coe_lt.mp hlt)).mono
          fun k ⟨hk0, hk1⟩ ↦ ?_
        change fe k * dist (0 : ℤ) ⌊r / fe k⌋ ≤ |r| + 1
        rw [Int.dist_eq, Int.cast_zero, zero_sub, abs_neg]
        have hfloor_le : (⌊r / fe k⌋ : ℝ) ≤ r / fe k := Int.floor_le _
        have hlt_floor : r / fe k - 1 < (⌊r / fe k⌋ : ℝ) := Int.sub_one_lt_floor _
        have habs_floor : |(⌊r / fe k⌋ : ℝ)| ≤ |r / fe k| + 1 := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le (r / fe k)]
          · linarith [le_abs_self (r / fe k)]
        calc
          fe k * |(⌊r / fe k⌋ : ℝ)|
            ≤ fe k * (|r / fe k| + 1) := mul_le_mul_of_nonneg_left habs_floor hk0.le
          _ = fe k * (|r| / fe k) + fe k := by
              rw [abs_div, abs_of_pos hk0]; ring
          _ = |r| + fe k := by rw [mul_div_cancel₀ _ hk0.ne']
          _ ≤ |r| + 1 := by linarith
      have hr_nn : 0 ≤ (↑(|r| + 1) : Filter.Germ (U : Filter ι) ℝ) :=
        Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ by positivity)
      exact (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) (|r| + 1)).trans
        (mk_antitoneOn (mul_nonneg hε.le (starDist_nonneg U _ _)) hr_nn hbound)⟩
  let inv : ℝ → AsymptoticSpace U (0 : ℤ) hε.le :=
    fun r ↦ AsymptoticSpace.mk U hε.le (invGal r)
  have hright : Function.RightInverse inv fwd := by
    intro r
    change AsymptoticSpace.lift U hε.le toR _ (AsymptoticSpace.mk U hε.le (invGal r)) = r
    rw [AsymptoticSpace.lift_mk]
    dsimp [toR, invGal]
    have hclose :
        |ε * Filter.Germ.map (fun k : ℤ ↦ (k : ℝ))
          (Filter.Germ.map (fun e : ℝ ↦ ⌊r / e⌋) ε) - ↑r| ≤ ε := by
      refine Filter.Germ.inductionOn ε (fun fe hpos ↦ Filter.Germ.coe_le.mpr ?_) hε
      refine (Filter.Germ.coe_lt.mp hpos).mono fun k hk ↦ ?_
      change |fe k * (⌊r / fe k⌋ : ℝ) - r| ≤ fe k
      have hfloor_le : (⌊r / fe k⌋ : ℝ) ≤ r / fe k := Int.floor_le _
      have hlt_floor : r / fe k - 1 < (⌊r / fe k⌋ : ℝ) := Int.sub_one_lt_floor _
      rw [abs_le]
      constructor
      · have : r - fe k < fe k * (⌊r / fe k⌋ : ℝ) := by
          calc
            r - fe k = fe k * (r / fe k - 1) := by field_simp [hk.ne']
            _ < fe k * (⌊r / fe k⌋ : ℝ) := mul_lt_mul_of_pos_left hlt_floor hk
        linarith
      · have : fe k * (⌊r / fe k⌋ : ℝ) ≤ r := by
          calc
            fe k * (⌊r / fe k⌋ : ℝ) ≤ fe k * (r / fe k) :=
              mul_le_mul_of_nonneg_left hfloor_le hk.le
            _ = r := mul_div_cancel₀ _ hk.ne'
        linarith
    have hdiff_inf :
        0 < ArchimedeanClass.mk (ε * Filter.Germ.map (fun k : ℤ ↦ (k : ℝ))
          (Filter.Germ.map (fun e : ℝ ↦ ⌊r / e⌋) ε) - ↑r) := by
      rw [← mk_abs]
      exact hε_inf.trans_le (mk_antitoneOn (abs_nonneg _) hε.le hclose)
    have hfin_r : 0 ≤ ArchimedeanClass.mk (↑r : Filter.Germ (U : Filter ι) ℝ) :=
      mk_map_nonneg_of_archimedean (germRealOrderRingHom U) r
    have hfin_lhs : 0 ≤ ArchimedeanClass.mk
        (ε * Filter.Germ.map (fun k : ℤ ↦ (k : ℝ))
          (Filter.Germ.map (fun e : ℝ ↦ ⌊r / e⌋) ε)) := by
      have heq : ε * Filter.Germ.map (fun k : ℤ ↦ (k : ℝ))
          (Filter.Germ.map (fun e : ℝ ↦ ⌊r / e⌋) ε) =
          (ε * Filter.Germ.map (fun k : ℤ ↦ (k : ℝ))
            (Filter.Germ.map (fun e : ℝ ↦ ⌊r / e⌋) ε) - ↑r) + ↑r := by ring
      rw [heq]
      exact le_trans (le_min hdiff_inf.le hfin_r) (min_le_mk_add _ _)
    have hst_diff : stdPart (ε * Filter.Germ.map (fun k : ℤ ↦ (k : ℝ))
        (Filter.Germ.map (fun e : ℝ ↦ ⌊r / e⌋) ε) - ↑r) = 0 :=
      stdPart_eq_zero.mpr hdiff_inf.ne'
    rw [stdPart_sub hfin_lhs hfin_r] at hst_diff
    change stdPart _ - stdPart ((germRealOrderRingHom U) r) = 0 at hst_diff
    rw [stdPart_map_real] at hst_diff
    linarith
  exact
    { toFun := fwd
      invFun := inv
      left_inv := fun a ↦ hfwd_isom.injective (hright (fwd a))
      right_inv := hright
      isometry_toFun := hfwd_isom }

end Papers.arxiv_2604_13089
