module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Li, Yi Liu, Lin Wang, "Persistence of
   invariant graphs for twist maps under analytic perturbations", arXiv:2608.05239,
   https://arxiv.org/abs/2608.05239v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2608_05239.Defs
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Complex Strip Banach Algebra $\mathcal{A}_r$

Open horizontal strips `stripC`, periodic bounded holomorphic functions `MemStripAlg`, supremum
norms `stripNorm`, reality on $\mathbb{R}$ `IsRealOnCircleC`, averages `stripAvg`, Fourier
coefficients `stripFourier`, and the bundled Banach algebra `StripAlg r` ($\mathcal{A}_r$) for
Qi Li, Yi Liu, and Lin Wang, *Persistence of invariant graphs for twist maps under analytic
perturbations* (`arXiv:2608.05239`), proved under standard Lean axioms.

## Main declarations

- `stripC`: open horizontal strip $\{z \in \mathbb{C} : |\mathrm{Im}(z)| < r\}$.
- `MemStripAlg`, `stripNorm`: predicate for $1$-periodic bounded holomorphic functions on
  `stripC r` and supremum norm $|g|_r$.
- `IsRealOnCircleC`, `stripAvg`, `stripFourier`: reality along $\mathbb{R}$, unit-period mean
  $\langle g \rangle$, and Fourier coefficients $\widehat{g}(k)$.
- `StripAlg`: bundled Banach algebra $\mathcal{A}_r$ with `CommRing`, `Algebra ℂ`,
  `NormedCommRing`, `NormedAlgebra ℂ`, `CompleteSpace`, `StripAlg.fourierMode`, and
  `StripAlg.restrict`.

## Source correspondence

From `Persistence_Analytic_IG_10.14.tex`
(`\label{sec:analytic-newton}`, lines 738–750):
- `stripC`, `MemStripAlg`, `stripNorm`, `IsRealOnCircleC`, `stripAvg`, `stripFourier`,
  `StripAlg`, `StripAlg.fourierMode`, `StripAlg.restrict`, `StripAlg.norm_restrict_le`.

## Formalization Notes

None.
-/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology
namespace Papers.arxiv_2608_05239

/-! ### 1. Open horizontal strips in $\mathbb{C}$ -/

/-- Open horizontal strip $\{z \in \mathbb{C} : |\mathrm{Im}(z)| < r\}$ of half-width $r$. -/
def stripC (r : ℝ) : Set ℂ := {z : ℂ | |z.im| < r}

/-- Definitional formula for `stripC`. -/
theorem stripC_def (r : ℝ) : stripC r = {z : ℂ | |z.im| < r} := rfl

/-- Membership characterization for `stripC`. -/
@[simp, grind =]
theorem mem_stripC_iff {r : ℝ} {z : ℂ} : z ∈ stripC r ↔ |z.im| < r := Iff.rfl

/-- For $r \le 0$, the open strip `stripC r` is empty. -/
theorem stripC_eq_empty_of_nonpos {r : ℝ} (hr : r ≤ 0) : stripC r = ∅ := by
  ext z
  simp only [mem_stripC_iff, mem_empty_iff_false, iff_false, not_lt]
  exact hr.trans (abs_nonneg z.im)

/-- Every strip `stripC r` is open in $\mathbb{C}$. -/
theorem isOpen_stripC (r : ℝ) : IsOpen (stripC r) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-- Every strip `stripC r` is $\mathbb{R}$-convex. -/
theorem convex_stripC (r : ℝ) : Convex ℝ (stripC r) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_stripC_iff] at hz₁ hz₂ ⊢
  have him : (a • z₁ + b • z₂ : ℂ).im = a * z₁.im + b * z₂.im := by simp [Complex.real_smul]
  rw [him]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hz₂
  · rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hz₁
    · calc
        |a * z₁.im + b * z₂.im| ≤ |a * z₁.im| + |b * z₂.im| := abs_add_le _ _
        _ = a * |z₁.im| + b * |z₂.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * r + b * r := add_lt_add (mul_lt_mul_of_pos_left hz₁ ha')
            (mul_lt_mul_of_pos_left hz₂ hb')
        _ = (a + b) * r := by ring
        _ = r := by rw [hab, one_mul]

/-- Every strip `stripC r` is preconnected. -/
theorem isPreconnected_stripC (r : ℝ) : IsPreconnected (stripC r) :=
  (convex_stripC r).isPreconnected

/-- Every real point $x \in \mathbb{R}$ belongs to `stripC r` when $r > 0$. -/
theorem ofReal_mem_stripC {r : ℝ} (hr : 0 < r) (x : ℝ) : (x : ℂ) ∈ stripC r := by
  simpa [mem_stripC_iff] using hr

/-- The origin belongs to `stripC r` when $r > 0$. -/
theorem zero_mem_stripC {r : ℝ} (hr : 0 < r) : (0 : ℂ) ∈ stripC r := by
  simpa using ofReal_mem_stripC hr 0

/-- The strip `stripC r` is nonempty when $r > 0$. -/
theorem stripC_nonempty {r : ℝ} (hr : 0 < r) : (stripC r).Nonempty := ⟨0, zero_mem_stripC hr⟩

/-- Monotonicity of `stripC` in the strip width. -/
theorem stripC_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : stripC r₁ ⊆ stripC r₂ :=
  fun _ hz ↦ hz.trans_le h

/-- Invariance of `stripC r` under real translations $z \mapsto z + c$. -/
theorem add_ofReal_mem_stripC {r : ℝ} {z : ℂ} (hz : z ∈ stripC r) (c : ℝ) :
    z + (c : ℂ) ∈ stripC r := by
  simpa [mem_stripC_iff] using hz

/-- Invariance of `stripC r` under real subtractions $z \mapsto z - c$. -/
theorem sub_ofReal_mem_stripC {r : ℝ} {z : ℂ} (hz : z ∈ stripC r) (c : ℝ) :
    z - (c : ℂ) ∈ stripC r := by
  simpa [mem_stripC_iff] using hz

/-- Unit-shift equivalence `(z + 1) ∈ stripC r ↔ z ∈ stripC r`. -/
theorem add_one_mem_stripC_iff {r : ℝ} {z : ℂ} : z + 1 ∈ stripC r ↔ z ∈ stripC r := by
  simp only [mem_stripC_iff, Complex.add_im, Complex.one_im, add_zero]

/-- Unit-shift invariance of `stripC r`. -/
theorem add_one_mem_stripC {r : ℝ} {z : ℂ} (hz : z ∈ stripC r) : z + 1 ∈ stripC r :=
  add_one_mem_stripC_iff.mpr hz

/-- Integer-shift invariance of `stripC r`. -/
theorem add_intCast_mem_stripC {r : ℝ} {z : ℂ} (hz : z ∈ stripC r) (k : ℤ) :
    z + (k : ℂ) ∈ stripC r := by
  simpa [mem_stripC_iff] using hz

/-- Open-disc inclusion $B(z, t) \subseteq \mathrm{stripC}(R)$ for $z \in \mathrm{stripC}(R-t)$. -/
theorem ball_subset_stripC {R t : ℝ} {z : ℂ} (hz : z ∈ stripC (R - t)) :
    Metric.ball z t ⊆ stripC R := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  rw [mem_stripC_iff] at hz ⊢
  have him : |w.im - z.im| < t := by
    have hle : |w.im - z.im| ≤ ‖w - z‖ := by
      simpa using Complex.abs_im_le_norm (w - z)
    exact hle.trans_lt hw
  have htri : |w.im| ≤ |z.im| + |w.im - z.im| := by
    simpa [add_sub_cancel] using abs_add_le z.im (w.im - z.im)
  linarith

/-- Closed-disc inclusion $\overline{B}(z, r') \subseteq \mathrm{stripC}(R)$ whenever
$z \in \mathrm{stripC}(R - t)$ and $r' < t$. -/
theorem closedBall_subset_stripC {R t r' : ℝ} {z : ℂ} (hz : z ∈ stripC (R - t)) (hr' : r' < t) :
    Metric.closedBall z r' ⊆ stripC R :=
  (Metric.closedBall_subset_ball hr').trans (ball_subset_stripC hz)

/-! ### 2. `MemStripAlg` and the supremum norm `stripNorm` -/

/-- Predicate stating that $g : \mathbb{C} \to \mathbb{C}$ is $1$-periodic, holomorphic on
`stripC r`, and bounded in norm on `stripC r`. -/
def MemStripAlg (r : ℝ) (g : ℂ → ℂ) : Prop :=
  Function.Periodic g 1 ∧ DifferentiableOn ℂ g (stripC r) ∧
    BddAbove ((fun z ↦ ‖g z‖) '' stripC r)

/-- Definitional formula for `MemStripAlg`. -/
theorem memStripAlg_def (r : ℝ) (g : ℂ → ℂ) :
    MemStripAlg r g = (Function.Periodic g 1 ∧ DifferentiableOn ℂ g (stripC r) ∧
      BddAbove ((fun z ↦ ‖g z‖) '' stripC r)) := rfl

/-- Unfolding characterization of `MemStripAlg`. -/
@[simp, grind =]
theorem memStripAlg_iff {r : ℝ} {g : ℂ → ℂ} :
    MemStripAlg r g ↔ Function.Periodic g 1 ∧ DifferentiableOn ℂ g (stripC r) ∧
      BddAbove ((fun z ↦ ‖g z‖) '' stripC r) := Iff.rfl

/-- Periodicity projection from `MemStripAlg`. -/
theorem MemStripAlg.periodic {r : ℝ} {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    Function.Periodic g 1 := hg.1

/-- Holomorphicity projection from `MemStripAlg`. -/
theorem MemStripAlg.differentiableOn {r : ℝ} {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    DifferentiableOn ℂ g (stripC r) := hg.2.1

/-- Norm boundedness projection from `MemStripAlg`. -/
theorem MemStripAlg.bddAbove {r : ℝ} {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    BddAbove ((fun z ↦ ‖g z‖) '' stripC r) := hg.2.2

/-- Every function satisfying `MemStripAlg r g` is complex analytic on `stripC r`. -/
theorem MemStripAlg.analyticOnNhd {r : ℝ} {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    AnalyticOnNhd ℂ g (stripC r) :=
  hg.differentiableOn.analyticOnNhd (isOpen_stripC r)

/-- Pointwise complex differentiability of $g$ at every point of `stripC r`. -/
theorem MemStripAlg.differentiableAt {r : ℝ} {g : ℂ → ℂ} (hg : MemStripAlg r g) {z : ℂ}
    (hz : z ∈ stripC r) : DifferentiableAt ℂ g z :=
  hg.differentiableOn.differentiableAt ((isOpen_stripC r).mem_nhds hz)

/-- Continuity of $g$ on `stripC r`. -/
theorem MemStripAlg.continuousOn {r : ℝ} {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    ContinuousOn g (stripC r) :=
  hg.differentiableOn.continuousOn

/-- Continuity of the real-line restriction $x \mapsto g(x)$ when $r > 0$. -/
theorem MemStripAlg.continuous_ofReal {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    Continuous (fun x : ℝ ↦ g x) :=
  hg.continuousOn.comp_continuous Complex.continuous_ofReal (ofReal_mem_stripC hr)

/-- Interval integrability of $x \mapsto g(x)$ on any real interval when $r > 0$. -/
theorem MemStripAlg.intervalIntegrable {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} (hg : MemStripAlg r g)
    (a b : ℝ) : IntervalIntegrable (fun x : ℝ ↦ g x) volume a b :=
  (hg.continuous_ofReal hr).intervalIntegrable a b

/-- Constructor for `MemStripAlg` from an explicit pointwise norm bound on `stripC r`. -/
theorem MemStripAlg.of_bound {r M : ℝ} {g : ℂ → ℂ} (hper : Function.Periodic g 1)
    (hdiff : DifferentiableOn ℂ g (stripC r)) (hbd : ∀ z ∈ stripC r, ‖g z‖ ≤ M) :
    MemStripAlg r g :=
  ⟨hper, hdiff, ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hbd z hz⟩⟩

/-- Supremum norm $|g|_r = \sup_{z \in \mathrm{stripC}(r)} \|g(z)\|$ on `stripC r`. -/
noncomputable def stripNorm (r : ℝ) (g : ℂ → ℂ) : ℝ :=
  sSup ((fun z ↦ ‖g z‖) '' stripC r)

/-- Definitional formula for `stripNorm`. -/
theorem stripNorm_def (r : ℝ) (g : ℂ → ℂ) :
    stripNorm r g = sSup ((fun z ↦ ‖g z‖) '' stripC r) := rfl

/-- Nonnegativity $0 \le |g|_r$ of `stripNorm`. -/
theorem stripNorm_nonneg (r : ℝ) (g : ℂ → ℂ) : 0 ≤ stripNorm r g := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, -, rfl⟩
  exact norm_nonneg _

/-- Pointwise bound $\|g(z)\| \le |g|_r$ for $z \in \mathrm{stripC}(r)$ and `MemStripAlg r g`. -/
theorem norm_le_stripNorm {r : ℝ} {g : ℂ → ℂ} (hg : MemStripAlg r g) {z : ℂ}
    (hz : z ∈ stripC r) : ‖g z‖ ≤ stripNorm r g :=
  le_csSup hg.bddAbove ⟨z, hz, rfl⟩

/-- Real-line bound $\|g(x)\| \le |g|_r$ for $r > 0$ and `MemStripAlg r g`. -/
theorem norm_ofReal_le_stripNorm {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} (hg : MemStripAlg r g)
    (x : ℝ) : ‖g x‖ ≤ stripNorm r g :=
  norm_le_stripNorm hg (ofReal_mem_stripC hr x)

/-- Upper bound $|g|_r \le M$ from a nonnegative pointwise bound on `stripC r`. -/
theorem stripNorm_le_of_forall_le {r M : ℝ} {g : ℂ → ℂ} (hM : 0 ≤ M)
    (h : ∀ z ∈ stripC r, ‖g z‖ ≤ M) : stripNorm r g ≤ M := by
  refine Real.sSup_le ?_ hM
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

/-- Equivalence $|g|_r \le M \iff \forall z \in \mathrm{stripC}(r),\, \|g(z)\| \le M$ for $r > 0$
and `MemStripAlg r g`. -/
theorem stripNorm_le_iff {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} (hg : MemStripAlg r g) {M : ℝ} :
    stripNorm r g ≤ M ↔ ∀ z ∈ stripC r, ‖g z‖ ≤ M := by
  rw [stripNorm_def, csSup_le_iff hg.bddAbove ((stripC_nonempty hr).image _)]
  simp

/-- Congruence of `stripNorm` for functions agreeing on `stripC r`. -/
theorem stripNorm_congr {r : ℝ} {f g : ℂ → ℂ} (h : ∀ z ∈ stripC r, f z = g z) :
    stripNorm r f = stripNorm r g := by
  rw [stripNorm_def, stripNorm_def]
  congr 1
  ext y
  constructor <;> rintro ⟨z, hz, rfl⟩
  · exact ⟨z, hz, by dsimp only; rw [h z hz]⟩
  · exact ⟨z, hz, by dsimp only; rw [h z hz]⟩

/-- Monotonicity of `MemStripAlg` when restricting to a narrower strip $r_1 \le r_2$. -/
theorem MemStripAlg.mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {g : ℂ → ℂ} (hg : MemStripAlg r₂ g) :
    MemStripAlg r₁ g :=
  ⟨hg.periodic, hg.differentiableOn.mono (stripC_mono hr),
    hg.bddAbove.mono (Set.image_mono (stripC_mono hr))⟩

/-- Monotonicity $|g|_{r_1} \le |g|_{r_2}$ when restricting to a narrower strip $r_1 \le r_2$. -/
theorem stripNorm_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {g : ℂ → ℂ} (hg : MemStripAlg r₂ g) :
    stripNorm r₁ g ≤ stripNorm r₂ g :=
  stripNorm_le_of_forall_le (stripNorm_nonneg r₂ g) fun _ hz ↦
    norm_le_stripNorm hg (stripC_mono hr hz)

/-- Every constant function belongs to `MemStripAlg r`. -/
theorem MemStripAlg.const (r : ℝ) (c : ℂ) : MemStripAlg r (fun _ ↦ c) :=
  MemStripAlg.of_bound (fun _ ↦ rfl) (differentiableOn_const c) fun _ _ ↦ le_rfl

/-- For $r > 0$, the strip norm of a constant function $c$ equals $\|c\|$. -/
theorem stripNorm_const {r : ℝ} (hr : 0 < r) (c : ℂ) : stripNorm r (fun _ ↦ c) = ‖c‖ :=
  le_antisymm (stripNorm_le_of_forall_le (norm_nonneg c) fun _ _ ↦ le_rfl)
    (norm_le_stripNorm (MemStripAlg.const r c) (zero_mem_stripC hr))

/-- The zero function belongs to `MemStripAlg r`. -/
theorem MemStripAlg.zero (r : ℝ) : MemStripAlg r 0 := MemStripAlg.const r 0

/-- The strip norm of the zero function vanishes. -/
@[simp, grind =]
theorem stripNorm_zero (r : ℝ) : stripNorm r 0 = 0 :=
  le_antisymm (stripNorm_le_of_forall_le le_rfl fun _ _ ↦ by simp) (stripNorm_nonneg r 0)

/-- The strip norm of `fun _ ↦ 0` vanishes. -/
@[simp]
theorem stripNorm_zero_fun (r : ℝ) : stripNorm r (fun _ ↦ 0) = 0 := stripNorm_zero r

/-- The constant function $1$ belongs to `MemStripAlg r`. -/
theorem MemStripAlg.one (r : ℝ) : MemStripAlg r 1 := MemStripAlg.const r 1

/-- For $r > 0$, the strip norm of the constant function $1$ equals $1$. -/
theorem stripNorm_one {r : ℝ} (hr : 0 < r) : stripNorm r 1 = 1 :=
  (stripNorm_const hr 1).trans (by simp)

/-- Closure of `MemStripAlg r` under pointwise addition. -/
theorem MemStripAlg.add {r : ℝ} {g h : ℂ → ℂ} (hg : MemStripAlg r g) (hh : MemStripAlg r h) :
    MemStripAlg r (fun z ↦ g z + h z) :=
  MemStripAlg.of_bound (hg.periodic.add hh.periodic) (hg.differentiableOn.add hh.differentiableOn)
    fun _ hz ↦ (norm_add_le _ _).trans (add_le_add (norm_le_stripNorm hg hz)
      (norm_le_stripNorm hh hz))

/-- Triangle inequality $|g + h|_r \le |g|_r + |h|_r$. -/
theorem stripNorm_add_le {r : ℝ} {g h : ℂ → ℂ} (hg : MemStripAlg r g) (hh : MemStripAlg r h) :
    stripNorm r (fun z ↦ g z + h z) ≤ stripNorm r g + stripNorm r h :=
  stripNorm_le_of_forall_le (add_nonneg (stripNorm_nonneg r g) (stripNorm_nonneg r h)) fun _ hz ↦
    (norm_add_le _ _).trans (add_le_add (norm_le_stripNorm hg hz) (norm_le_stripNorm hh hz))

/-- Closure of `MemStripAlg r` under negation. -/
theorem MemStripAlg.neg {r : ℝ} {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    MemStripAlg r (fun z ↦ -g z) :=
  MemStripAlg.of_bound (fun z ↦ by simp [hg.periodic z]) hg.differentiableOn.neg fun z hz ↦ by
    simpa using norm_le_stripNorm hg hz

/-- Negation invariance $|-g|_r = |g|_r$ of `stripNorm`. -/
theorem stripNorm_neg (r : ℝ) (g : ℂ → ℂ) : stripNorm r (fun z ↦ -g z) = stripNorm r g := by
  simp [stripNorm_def]

/-- Negation invariance for `-g` in `stripNorm`. -/
@[simp]
theorem stripNorm_neg' (r : ℝ) (g : ℂ → ℂ) : stripNorm r (-g) = stripNorm r g :=
  stripNorm_neg r g

/-- Closure of `MemStripAlg r` under subtraction. -/
theorem MemStripAlg.sub {r : ℝ} {g h : ℂ → ℂ} (hg : MemStripAlg r g) (hh : MemStripAlg r h) :
    MemStripAlg r (fun z ↦ g z - h z) :=
  MemStripAlg.of_bound (hg.periodic.sub hh.periodic) (hg.differentiableOn.sub hh.differentiableOn)
    fun _ hz ↦ (norm_sub_le _ _).trans (add_le_add (norm_le_stripNorm hg hz)
      (norm_le_stripNorm hh hz))

/-- Subadditivity $|g - h|_r \le |g|_r + |h|_r$. -/
theorem stripNorm_sub_le {r : ℝ} {g h : ℂ → ℂ} (hg : MemStripAlg r g) (hh : MemStripAlg r h) :
    stripNorm r (fun z ↦ g z - h z) ≤ stripNorm r g + stripNorm r h :=
  stripNorm_le_of_forall_le (add_nonneg (stripNorm_nonneg r g) (stripNorm_nonneg r h)) fun _ hz ↦
    (norm_sub_le _ _).trans (add_le_add (norm_le_stripNorm hg hz) (norm_le_stripNorm hh hz))

/-- Closure of `MemStripAlg r` under pointwise multiplication. -/
theorem MemStripAlg.mul {r : ℝ} {g h : ℂ → ℂ} (hg : MemStripAlg r g) (hh : MemStripAlg r h) :
    MemStripAlg r (fun z ↦ g z * h z) :=
  MemStripAlg.of_bound (hg.periodic.mul hh.periodic) (hg.differentiableOn.mul hh.differentiableOn)
    fun z hz ↦ by
      rw [norm_mul]
      exact mul_le_mul (norm_le_stripNorm hg hz) (norm_le_stripNorm hh hz) (norm_nonneg _)
        (stripNorm_nonneg r g)

/-- Submultiplicativity $|g h|_r \le |g|_r |h|_r$ of `stripNorm`. -/
theorem stripNorm_mul_le {r : ℝ} {g h : ℂ → ℂ} (hg : MemStripAlg r g) (hh : MemStripAlg r h) :
    stripNorm r (fun z ↦ g z * h z) ≤ stripNorm r g * stripNorm r h :=
  stripNorm_le_of_forall_le (mul_nonneg (stripNorm_nonneg r g) (stripNorm_nonneg r h)) fun z hz ↦ by
    rw [norm_mul]
    exact mul_le_mul (norm_le_stripNorm hg hz) (norm_le_stripNorm hh hz) (norm_nonneg _)
      (stripNorm_nonneg r g)

/-- Closure of `MemStripAlg r` under complex scalar multiplication. -/
theorem MemStripAlg.smul {r : ℝ} (c : ℂ) {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    MemStripAlg r (fun z ↦ c * g z) :=
  (MemStripAlg.const r c).mul hg

/-- Closure of `MemStripAlg r` under real scalar multiplication. -/
theorem MemStripAlg.real_smul {r : ℝ} (c : ℝ) {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    MemStripAlg r (fun z ↦ (c : ℂ) * g z) :=
  hg.smul (c : ℂ)

private theorem stripNorm_const_mul_le (r : ℝ) (c : ℂ) (g : ℂ → ℂ) :
    stripNorm r (fun z ↦ c * g z) ≤ ‖c‖ * stripNorm r g := by
  let S : Set ℝ := (fun z ↦ ‖g z‖) '' stripC r
  let S' : Set ℝ := (fun z ↦ ‖c * g z‖) '' stripC r
  change sSup S' ≤ ‖c‖ * sSup S
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, norm_zero, S']
    exact Real.sSup_le (by rintro _ ⟨_, _, rfl⟩; rfl) le_rfl
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    by_cases hne : (stripC r).Nonempty
    · by_cases hbdd : BddAbove S
      · obtain ⟨B, hB⟩ := hbdd
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨z, hz, rfl⟩
        dsimp only
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (le_csSup ⟨B, hB⟩ ⟨z, hz, rfl⟩) hpos.le
      · have hbdd' : ¬BddAbove S' := fun ⟨B, hB⟩ ↦ hbdd ⟨‖c‖⁻¹ * B, by
          rintro _ ⟨z, hz, rfl⟩
          exact (le_inv_mul_iff₀ hpos).mpr (by
            simpa [norm_mul] using hB ⟨z, hz, rfl⟩)⟩
        rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd', mul_zero]
    · have hempty : stripC r = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [S, S', hempty]

/-- Positive homogeneity $|c \cdot g|_r = \|c\| |g|_r$ of `stripNorm`. -/
theorem stripNorm_smul (r : ℝ) (c : ℂ) (g : ℂ → ℂ) :
    stripNorm r (fun z ↦ c * g z) = ‖c‖ * stripNorm r g := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, norm_zero, zero_mul]
    exact stripNorm_zero_fun r
  · refine le_antisymm (stripNorm_const_mul_le r c g) ?_
    have hinv := stripNorm_const_mul_le r c⁻¹ (fun z ↦ c * g z)
    have heq : (fun z ↦ c⁻¹ * (c * g z)) = g := by ext z; simp [inv_mul_cancel_left₀ hc]
    rw [heq, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Positive homogeneity $|c \cdot g|_r = \|c\| |g|_r$ for `c • g`. -/
@[simp]
theorem stripNorm_smul' (r : ℝ) (c : ℂ) (g : ℂ → ℂ) :
    stripNorm r (c • g) = ‖c‖ * stripNorm r g :=
  stripNorm_smul r c g

/-- Real scalar homogeneity $|c \cdot g|_r = |c| |g|_r$ of `stripNorm`. -/
theorem stripNorm_real_smul (r c : ℝ) (g : ℂ → ℂ) :
    stripNorm r (fun z ↦ (c : ℂ) * g z) = |c| * stripNorm r g := by
  rw [stripNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Closure of `MemStripAlg r` under pointwise inversion when $\|g(z)\| \ge \delta > 0$ on
`stripC r`. -/
theorem MemStripAlg.inv_of_norm_ge {r δ : ℝ} (hδ : 0 < δ) {g : ℂ → ℂ} (hg : MemStripAlg r g)
    (hge : ∀ z ∈ stripC r, δ ≤ ‖g z‖) : MemStripAlg r (fun z ↦ (g z)⁻¹) := by
  refine MemStripAlg.of_bound (fun z ↦ by simp [hg.periodic z]) ?_ (M := δ⁻¹) ?_
  · exact hg.differentiableOn.inv fun z hz ↦ norm_ne_zero_iff.mp (hδ.trans_le (hge z hz)).ne'
  · intro z hz
    rw [norm_inv]
    exact inv_anti₀ hδ (hge z hz)

/-- Norm bound $|g^{-1}|_r \le \delta^{-1}$ when $\|g(z)\| \ge \delta > 0$ on `stripC r`. -/
theorem stripNorm_inv_le {r δ : ℝ} (hδ : 0 < δ) {g : ℂ → ℂ}
    (hge : ∀ z ∈ stripC r, δ ≤ ‖g z‖) : stripNorm r (fun z ↦ (g z)⁻¹) ≤ δ⁻¹ :=
  stripNorm_le_of_forall_le (inv_nonneg.mpr hδ.le) fun z hz ↦ by
    rw [norm_inv]; exact inv_anti₀ hδ (hge z hz)

/-- Closure of `MemStripAlg r` under real translations $z \mapsto g(z + c)$. -/
theorem MemStripAlg.comp_shift {r : ℝ} {g : ℂ → ℂ} (hg : MemStripAlg r g) (c : ℝ) :
    MemStripAlg r (fun z ↦ g (z + (c : ℂ))) := by
  refine MemStripAlg.of_bound (M := stripNorm r g) ?_ ?_ ?_
  · intro z; simpa [add_right_comm] using hg.periodic (z + (c : ℂ))
  · intro z hz
    exact ((hg.differentiableAt (add_ofReal_mem_stripC hz c)).comp z
      (differentiableAt_id.add_const (c : ℂ))).differentiableWithinAt
  · intro z hz
    exact norm_le_stripNorm hg (add_ofReal_mem_stripC hz c)

/-- Translation invariance $|g(\cdot + c)|_r = |g|_r$ for real $c \in \mathbb{R}$. -/
theorem stripNorm_comp_shift {r : ℝ} {g : ℂ → ℂ} (c : ℝ) :
    stripNorm r (fun z ↦ g (z + (c : ℂ))) = stripNorm r g := by
  rw [stripNorm_def, stripNorm_def]
  congr 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z + (c : ℂ), add_ofReal_mem_stripC hz c, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w - (c : ℂ), sub_ofReal_mem_stripC hw c, ?_⟩
    simp

/-- Translation invariance $|g(\cdot - c)|_r = |g|_r$ for real $c \in \mathbb{R}$. -/
@[simp]
theorem stripNorm_comp_sub_shift {r : ℝ} {g : ℂ → ℂ} (c : ℝ) :
    stripNorm r (fun z ↦ g (z - (c : ℂ))) = stripNorm r g := by
  simpa [sub_eq_add_neg, Complex.ofReal_neg] using stripNorm_comp_shift (-c) (r := r) (g := g)

/-- Closure of `MemStripAlg r` under uniform limits on `stripC r`. -/
theorem memStripAlg_of_tendstoUniformlyOn {ι : Type*} {p : Filter ι} [p.NeBot] {r : ℝ}
    {gn : ι → ℂ → ℂ} {g : ℂ → ℂ} (hgn : ∀ᶠ n in p, MemStripAlg r (gn n))
    (hunif : TendstoUniformlyOn gn g p (stripC r)) (hper : Function.Periodic g 1) :
    MemStripAlg r g := by
  have hdiff : DifferentiableOn ℂ g (stripC r) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (hgn.mono fun _ h ↦ h.differentiableOn) (isOpen_stripC r)
  have hbdd : BddAbove ((fun z ↦ ‖g z‖) '' stripC r) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨n, hn_unif, hn_mem⟩ := ((hunif 1 zero_lt_one).and hgn).exists
    refine ⟨stripNorm r (gn n) + 1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hdist : ‖g z - gn n z‖ < 1 := by
      simpa [dist_eq_norm, norm_sub_rev] using hn_unif z hz
    have htri : ‖g z‖ ≤ ‖gn n z‖ + ‖g z - gn n z‖ := by
      have := norm_add_le (gn n z) (g z - gn n z)
      simpa [add_sub_cancel] using this
    linarith [norm_le_stripNorm hn_mem hz]
  exact ⟨hper, hdiff, hbdd⟩

/-! ### 3. Reality on $\mathbb{T}$, averages, and Fourier coefficients -/

/-- Reality predicate on $\mathbb{T}$: $g$ takes real values along $\mathbb{R} \subset \mathbb{C}$.
-/
def IsRealOnCircleC (g : ℂ → ℂ) : Prop := ∀ x : ℝ, (g x).im = 0

/-- Definitional formula for `IsRealOnCircleC`. -/
theorem isRealOnCircleC_def (g : ℂ → ℂ) :
    IsRealOnCircleC g = (∀ x : ℝ, (g x).im = 0) := rfl

/-- Unfolding characterization of `IsRealOnCircleC`. -/
@[simp, grind =]
theorem isRealOnCircleC_iff {g : ℂ → ℂ} : IsRealOnCircleC g ↔ ∀ x : ℝ, (g x).im = 0 := Iff.rfl

/-- Real evaluation identity $g(x) = (\mathrm{Re}(g(x)) : \mathbb{C})$ under `IsRealOnCircleC`.
-/
theorem IsRealOnCircleC.ofReal_re {g : ℂ → ℂ} (hg : IsRealOnCircleC g) (x : ℝ) :
    ((g x).re : ℂ) = g x :=
  Complex.ext rfl (hg x).symm

/-- Every real constant satisfies `IsRealOnCircleC`. -/
theorem IsRealOnCircleC.const_ofReal (c : ℝ) : IsRealOnCircleC (fun _ ↦ (c : ℂ)) :=
  fun _ ↦ Complex.ofReal_im c

/-- The zero function satisfies `IsRealOnCircleC`. -/
theorem IsRealOnCircleC.zero : IsRealOnCircleC 0 := fun _ ↦ rfl

/-- Closure of `IsRealOnCircleC` under addition. -/
theorem IsRealOnCircleC.add {g h : ℂ → ℂ} (hg : IsRealOnCircleC g) (hh : IsRealOnCircleC h) :
    IsRealOnCircleC (fun z ↦ g z + h z) := fun x ↦ by
  simp [hg x, hh x]

/-- Closure of `IsRealOnCircleC` under negation. -/
theorem IsRealOnCircleC.neg {g : ℂ → ℂ} (hg : IsRealOnCircleC g) :
    IsRealOnCircleC (fun z ↦ -g z) := fun x ↦ by
  simp [hg x]

/-- Closure of `IsRealOnCircleC` under subtraction. -/
theorem IsRealOnCircleC.sub {g h : ℂ → ℂ} (hg : IsRealOnCircleC g) (hh : IsRealOnCircleC h) :
    IsRealOnCircleC (fun z ↦ g z - h z) := fun x ↦ by
  simp [hg x, hh x]

/-- Closure of `IsRealOnCircleC` under multiplication. -/
theorem IsRealOnCircleC.mul {g h : ℂ → ℂ} (hg : IsRealOnCircleC g) (hh : IsRealOnCircleC h) :
    IsRealOnCircleC (fun z ↦ g z * h z) := fun x ↦ by
  simp [Complex.mul_im, hg x, hh x]

/-- Closure of `IsRealOnCircleC` under real scalar multiplication. -/
theorem IsRealOnCircleC.real_smul (c : ℝ) {g : ℂ → ℂ} (hg : IsRealOnCircleC g) :
    IsRealOnCircleC (fun z ↦ (c : ℂ) * g z) :=
  (IsRealOnCircleC.const_ofReal c).mul hg

/-- Closure of `IsRealOnCircleC` under pointwise inversion. -/
theorem IsRealOnCircleC.inv {g : ℂ → ℂ} (hg : IsRealOnCircleC g) :
    IsRealOnCircleC (fun z ↦ (g z)⁻¹) := fun x ↦ by
  simp [Complex.inv_im, hg x]

/-- Closure of `IsRealOnCircleC` under real translations $z \mapsto g(z + c)$. -/
theorem IsRealOnCircleC.comp_shift {g : ℂ → ℂ} (hg : IsRealOnCircleC g) (c : ℝ) :
    IsRealOnCircleC (fun z ↦ g (z + (c : ℂ))) := fun x ↦ by
  simpa [Complex.ofReal_add] using hg (x + c)

/-- Closure of `IsRealOnCircleC` under pointwise limits on $\mathbb{R}$. -/
theorem isRealOnCircleC_of_tendsto {ι : Type*} {p : Filter ι} [p.NeBot] {gn : ι → ℂ → ℂ}
    {g : ℂ → ℂ} (hgn : ∀ᶠ n in p, IsRealOnCircleC (gn n))
    (htend : ∀ x : ℝ, Tendsto (fun n ↦ gn n (x : ℂ)) p (𝓝 (g x))) :
    IsRealOnCircleC g := fun x ↦ by
  have him : Tendsto (fun n ↦ (gn n (x : ℂ)).im) p (𝓝 (g x).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp (htend x)
  have hev : ∀ᶠ n in p, (gn n (x : ℂ)).im = 0 := hgn.mono fun _ hn ↦ hn x
  exact tendsto_nhds_unique him (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Complex derivative preserves `IsRealOnCircleC` for holomorphic functions on `stripC r`
($r > 0$). -/
theorem IsRealOnCircleC.deriv {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ g (stripC r)) (hreal : IsRealOnCircleC g) :
    IsRealOnCircleC (_root_.deriv g) := by
  intro x
  have hAt : DifferentiableAt ℂ g (x : ℂ) :=
    hdiff.differentiableAt ((isOpen_stripC r).mem_nhds (ofReal_mem_stripC hr x))
  have hreal_deriv : HasDerivAt (fun y : ℝ ↦ (g y).re) (_root_.deriv g x).re x := by
    have hcomp := hAt.hasDerivAt.comp_ofReal
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcomp
    simpa [Function.comp_def, Complex.reCLM_apply] using h1
  have hofReal : HasDerivAt (fun y : ℝ ↦ g y) (((_root_.deriv g x).re : ℝ) : ℂ) x := by
    refine hreal_deriv.ofReal_comp.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y ↦ (hreal.ofReal_re y).symm
  have huniq := hofReal.unique hAt.hasDerivAt.comp_ofReal
  simpa using (congrArg Complex.im huniq).symm

/-- Mean value $\langle g \rangle = \int_0^1 g(x)\,dx$ over the unit period. -/
noncomputable def stripAvg (g : ℂ → ℂ) : ℂ := ∫ x in (0 : ℝ)..1, g x

/-- Definitional formula for `stripAvg`. -/
theorem stripAvg_def (g : ℂ → ℂ) : stripAvg g = ∫ x in (0 : ℝ)..1, g x := rfl

/-- Mean value of a constant function $c$. -/
@[simp]
theorem stripAvg_const (c : ℂ) : stripAvg (fun _ ↦ c) = c := by simp [stripAvg]

/-- Mean value of the zero function vanishes. -/
@[simp, grind =]
theorem stripAvg_zero : stripAvg 0 = 0 := by simp [stripAvg]

/-- Mean value of `fun _ ↦ 0` vanishes. -/
theorem stripAvg_zero_fun : stripAvg (fun _ ↦ 0) = 0 := stripAvg_zero

/-- Additivity of `stripAvg` for functions satisfying `MemStripAlg r` ($r > 0$). -/
theorem stripAvg_add {r : ℝ} (hr : 0 < r) {g h : ℂ → ℂ} (hg : MemStripAlg r g)
    (hh : MemStripAlg r h) : stripAvg (fun z ↦ g z + h z) = stripAvg g + stripAvg h :=
  intervalIntegral.integral_add (hg.intervalIntegrable hr 0 1) (hh.intervalIntegrable hr 0 1)

/-- Linearity of `stripAvg` under subtraction for `MemStripAlg r` ($r > 0$). -/
theorem stripAvg_sub {r : ℝ} (hr : 0 < r) {g h : ℂ → ℂ} (hg : MemStripAlg r g)
    (hh : MemStripAlg r h) : stripAvg (fun z ↦ g z - h z) = stripAvg g - stripAvg h :=
  intervalIntegral.integral_sub (hg.intervalIntegrable hr 0 1) (hh.intervalIntegrable hr 0 1)

/-- Negation equivariance of `stripAvg`. -/
theorem stripAvg_neg (g : ℂ → ℂ) : stripAvg (fun z ↦ -g z) = -stripAvg g := by
  simp [stripAvg]

/-- Negation equivariance for `-g` in `stripAvg`. -/
@[simp]
theorem stripAvg_neg' (g : ℂ → ℂ) : stripAvg (-g) = -stripAvg g :=
  stripAvg_neg g

/-- Scalar homogeneity of `stripAvg`. -/
theorem stripAvg_smul (c : ℂ) (g : ℂ → ℂ) :
    stripAvg (fun z ↦ c * g z) = c * stripAvg g := by
  simp [stripAvg, intervalIntegral.integral_const_mul]

/-- Scalar homogeneity of `stripAvg` for `c • g`. -/
@[simp]
theorem stripAvg_smul' (c : ℂ) (g : ℂ → ℂ) : stripAvg (c • g) = c * stripAvg g :=
  stripAvg_smul c g

/-- The mean value of a function satisfying `IsRealOnCircleC` is real. -/
theorem IsRealOnCircleC.stripAvg_im {g : ℂ → ℂ} (hg : IsRealOnCircleC g) :
    (stripAvg g).im = 0 := by
  have heq : (fun x : ℝ ↦ g x) = fun x : ℝ ↦ ((g x).re : ℂ) :=
    funext fun x ↦ (hg.ofReal_re x).symm
  rw [stripAvg_def, heq, intervalIntegral.integral_ofReal]
  simp

/-- Translation invariance of `stripAvg` for periodic integrable functions. -/
theorem stripAvg_comp_shift {r : ℝ} (_hr : 0 < r) {g : ℂ → ℂ} (hg : MemStripAlg r g) (c : ℝ) :
    stripAvg (fun z ↦ g (z + (c : ℂ))) = stripAvg g := by
  have hper : Function.Periodic (fun x : ℝ ↦ g x) 1 := fun x ↦ by
    simpa [Complex.ofReal_add] using hg.periodic (x : ℂ)
  have hcomp : (fun x : ℝ ↦ g ((x : ℂ) + (c : ℂ))) = fun x : ℝ ↦ g ((x + c : ℝ) : ℂ) := by
    ext x; simp [Complex.ofReal_add]
  rw [stripAvg_def, hcomp]
  have hshift := intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ g x) c (a := 0) (b := 1)
  have hper_int := hper.intervalIntegral_add_eq c 0
  simp only [zero_add] at hshift hper_int
  rw [hshift, show (1 + c : ℝ) = c + 1 by ring, hper_int, stripAvg_def]

/-- The $k$-th Fourier coefficient $\widehat{g}(k) = \int_0^1 g(x) e^{-2\pi i k x}\,dx$. -/
noncomputable def stripFourier (g : ℂ → ℂ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, g x * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * x)

/-- Definitional formula for `stripFourier`. -/
theorem stripFourier_def (g : ℂ → ℂ) (k : ℤ) : stripFourier g k =
    ∫ x in (0 : ℝ)..1, g x * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * x) := rfl

/-- The zeroth Fourier coefficient $\widehat{g}(0)$ equals the average $\langle g \rangle$. -/
@[simp, grind =]
theorem stripFourier_zero (g : ℂ → ℂ) : stripFourier g 0 = stripAvg g := by
  simp [stripFourier, stripAvg]

/-- All Fourier coefficients of the zero function vanish. -/
@[simp, grind =]
theorem stripFourier_zero_fun (k : ℤ) : stripFourier 0 k = 0 := by simp [stripFourier]

/-- Reality symmetry $\widehat{g}(-k) = \overline{\widehat{g}(k)}$ for `IsRealOnCircleC g`. -/
theorem IsRealOnCircleC.stripFourier_neg {g : ℂ → ℂ} (hg : IsRealOnCircleC g) (k : ℤ) :
    stripFourier g (-k) = star (stripFourier g k) := by
  rw [stripFourier_def, stripFourier_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, Complex.star_def, ← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  have hgx : star (g (x : ℂ)) = g (x : ℂ) := Complex.conj_eq_iff_im.mpr (hg x)
  have hexp : star (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * x)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * x) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [Int.cast_neg, map_neg, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_intCast]
    ring
  rw [map_mul, ← Complex.star_def, hgx, hexp]

/-- Linearity of `stripFourier` under addition on `MemStripAlg r` ($r > 0$). -/
theorem stripFourier_add {r : ℝ} (hr : 0 < r) {g h : ℂ → ℂ} (hg : MemStripAlg r g)
    (hh : MemStripAlg r h) (k : ℤ) :
    stripFourier (fun z ↦ g z + h z) k = stripFourier g k + stripFourier h k := by
  have he : Continuous fun x : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * x) := by fun_prop
  have hi₁ : IntervalIntegrable (fun x : ℝ ↦
      g x * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * x)) volume 0 1 :=
    ((hg.continuous_ofReal hr).mul he).intervalIntegrable 0 1
  have hi₂ : IntervalIntegrable (fun x : ℝ ↦
      h x * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * x)) volume 0 1 :=
    ((hh.continuous_ofReal hr).mul he).intervalIntegrable 0 1
  simpa [stripFourier_def, add_mul] using intervalIntegral.integral_add hi₁ hi₂

/-- Homogeneity of `stripFourier` under complex scalar multiplication. -/
theorem stripFourier_smul (c : ℂ) (g : ℂ → ℂ) (k : ℤ) :
    stripFourier (fun z ↦ c * g z) k = c * stripFourier g k := by
  simp [stripFourier_def, mul_assoc, intervalIntegral.integral_const_mul]

/-- Homogeneity of `stripFourier` for `c • g`. -/
@[simp]
theorem stripFourier_smul' (c : ℂ) (g : ℂ → ℂ) (k : ℤ) :
    stripFourier (c • g) k = c * stripFourier g k :=
  stripFourier_smul c g k

/-! ### 4. Bundled Banach algebra `StripAlg` ($\mathcal{A}_r$) -/

/-- The bundled Banach algebra $\mathcal{A}_r$ of $1$-periodic bounded holomorphic functions on
`stripC r`, canonically extended by zero outside `stripC r`. -/
@[ext]
structure StripAlg (r : ℝ) where
  /-- Underlying complex-valued function, canonically `0` outside `stripC r`. -/
  toFun : ℂ → ℂ
  /-- Underlying function satisfies `MemStripAlg r`. -/
  mem_alg : MemStripAlg r toFun
  /-- Vanishing outside `stripC r` ensures uniqueness of extensions by pointwise values. -/
  zero_off : ∀ z, z ∉ stripC r → toFun z = 0

namespace StripAlg

instance {r : ℝ} : CoeFun (StripAlg r) (fun _ ↦ ℂ → ℂ) where coe := toFun

@[simp]
theorem coe_mk {r : ℝ} (f : ℂ → ℂ) (hf : MemStripAlg r f) (hoff : ∀ z, z ∉ stripC r → f z = 0) :
    ((⟨f, hf, hoff⟩ : StripAlg r) : ℂ → ℂ) = f := rfl

/-- Construct an element of `StripAlg r` from a function satisfying `MemStripAlg r` by extending
with `0` outside `stripC r`. -/
noncomputable def ofFun (r : ℝ) (f : ℂ → ℂ) (hf : MemStripAlg r f) : StripAlg r := by
  classical
  refine
    { toFun := fun z ↦ if z ∈ stripC r then f z else 0
      mem_alg := ?_
      zero_off := fun z hz ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hz }
  refine ⟨?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ stripC r
    · have hz1 : z + 1 ∈ stripC r := add_one_mem_stripC hz
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hz1 h, ite_eq_left_iff.mpr fun h ↦ absurd hz h,
        hf.periodic z]
    · have hz1 : z + 1 ∉ stripC r := fun h ↦ hz (add_one_mem_stripC_iff.mp h)
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz1, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
  · exact hf.differentiableOn.congr fun z hz ↦ ite_eq_left_iff.mpr fun h ↦ absurd hz h
  · obtain ⟨M, hM⟩ := hf.bddAbove
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
    exact hM ⟨z, hz, rfl⟩

theorem ofFun_apply_of_mem {r : ℝ} {f : ℂ → ℂ} (hf : MemStripAlg r f) {z : ℂ}
    (hz : z ∈ stripC r) : ofFun r f hf z = f z := by
  classical
  change (if z ∈ stripC r then f z else 0) = f z
  exact ite_eq_left_iff.mpr fun h ↦ absurd hz h

theorem apply_eq_of_mem_eq {r : ℝ} {f g : StripAlg r}
    (h : ∀ z ∈ stripC r, f z = g z) : f = g := by
  ext z
  by_cases hz : z ∈ stripC r
  · exact h z hz
  · rw [f.zero_off z hz, g.zero_off z hz]

/-- Constant element in $\mathcal{A}_r$, zero outside `stripC r`. -/
noncomputable def const (r : ℝ) (c : ℂ) : StripAlg r :=
  ofFun r (fun _ ↦ c) (MemStripAlg.const r c)

@[simp]
theorem const_apply_of_mem {r : ℝ} (c : ℂ) {z : ℂ} (hz : z ∈ stripC r) :
    const r c z = c :=
  ofFun_apply_of_mem (MemStripAlg.const r c) hz

/-- Fourier mode $z \mapsto e^{2\pi i k z}$ as an element of $\mathcal{A}_r$ ($k \in \mathbb{Z}$).
-/
noncomputable def fourierMode (r : ℝ) (k : ℤ) : StripAlg r :=
  ofFun r (fun z ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)) (by
    refine MemStripAlg.of_bound (fun z ↦ ?_) ?_ (M := Real.exp (2 * Real.pi * r * |(k : ℝ)|))
      fun z hz ↦ ?_
    · have heq : 2 * Real.pi * Complex.I * (k : ℂ) * (z + 1) =
          2 * Real.pi * Complex.I * (k : ℂ) * z + (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · exact ((differentiable_id.const_mul _).cexp).differentiableOn
    · rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : (2 * Real.pi * Complex.I * (k : ℂ) * z).re = -2 * Real.pi * (k : ℝ) * z.im := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      calc
        -2 * Real.pi * (k : ℝ) * z.im ≤ |2 * Real.pi * (k : ℝ) * z.im| := by
          rw [show -2 * Real.pi * (k : ℝ) * z.im = -(2 * Real.pi * (k : ℝ) * z.im) by ring]
          exact neg_le_abs _
        _ = 2 * Real.pi * |z.im| * |(k : ℝ)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]; ring
        _ ≤ 2 * Real.pi * r * |(k : ℝ)| := by gcongr; exact hz.le)

@[simp]
theorem fourierMode_apply_of_mem {r : ℝ} (k : ℤ) {z : ℂ} (hz : z ∈ stripC r) :
    fourierMode r k z = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) :=
  ofFun_apply_of_mem _ hz

noncomputable instance {r : ℝ} : Zero (StripAlg r) where
  zero := ⟨0, MemStripAlg.zero r, fun _ _ ↦ rfl⟩

noncomputable instance {r : ℝ} : One (StripAlg r) where
  one := const r 1

noncomputable instance {r : ℝ} : Add (StripAlg r) where
  add f g := ⟨fun z ↦ f z + g z, f.mem_alg.add g.mem_alg,
    fun z hz ↦ by simp [f.zero_off z hz, g.zero_off z hz]⟩

noncomputable instance {r : ℝ} : Neg (StripAlg r) where
  neg f := ⟨fun z ↦ -f z, f.mem_alg.neg, fun z hz ↦ by simp [f.zero_off z hz]⟩

noncomputable instance {r : ℝ} : Sub (StripAlg r) where
  sub f g := ⟨fun z ↦ f z - g z, f.mem_alg.sub g.mem_alg,
    fun z hz ↦ by simp [f.zero_off z hz, g.zero_off z hz]⟩

noncomputable instance {r : ℝ} : Mul (StripAlg r) where
  mul f g := ⟨fun z ↦ f z * g z, f.mem_alg.mul g.mem_alg,
    fun z hz ↦ by simp [f.zero_off z hz, g.zero_off z hz]⟩

noncomputable instance {r : ℝ} : SMul ℂ (StripAlg r) where
  smul c f := ⟨fun z ↦ c * f z, f.mem_alg.smul c, fun z hz ↦ by simp [f.zero_off z hz]⟩

noncomputable instance {r : ℝ} : SMul ℝ (StripAlg r) where
  smul c f := ⟨fun z ↦ (c : ℂ) * f z, f.mem_alg.real_smul c, fun z hz ↦ by simp [f.zero_off z hz]⟩

noncomputable instance {r : ℝ} : SMul ℕ (StripAlg r) where
  smul n f := (n : ℂ) • f

noncomputable instance {r : ℝ} : SMul ℤ (StripAlg r) where
  smul n f := (n : ℂ) • f

noncomputable instance {r : ℝ} : NatCast (StripAlg r) where
  natCast n := const r n

noncomputable instance {r : ℝ} : IntCast (StripAlg r) where
  intCast n := const r n

@[simp] theorem coe_zero {r : ℝ} : ((0 : StripAlg r) : ℂ → ℂ) = 0 := rfl
@[simp] theorem coe_add {r : ℝ} (f g : StripAlg r) : ⇑(f + g) = fun z ↦ f z + g z := rfl
@[simp] theorem coe_neg {r : ℝ} (f : StripAlg r) : ⇑(-f) = fun z ↦ -f z := rfl
@[simp] theorem coe_sub {r : ℝ} (f g : StripAlg r) : ⇑(f - g) = fun z ↦ f z - g z := rfl
@[simp] theorem coe_mul {r : ℝ} (f g : StripAlg r) : ⇑(f * g) = fun z ↦ f z * g z := rfl
@[simp] theorem coe_smul {r : ℝ} (c : ℂ) (f : StripAlg r) : ⇑(c • f) = fun z ↦ c * f z := rfl
@[simp] theorem coe_real_smul {r : ℝ} (c : ℝ) (f : StripAlg r) :
    ⇑(c • f) = fun z ↦ (c : ℂ) * f z := rfl

@[simp]
theorem one_apply_of_mem {r : ℝ} {z : ℂ} (hz : z ∈ stripC r) : (1 : StripAlg r) z = 1 :=
  const_apply_of_mem 1 hz

@[simp]
theorem natCast_apply_of_mem {r : ℝ} (n : ℕ) {z : ℂ} (hz : z ∈ stripC r) :
    (n : StripAlg r) z = (n : ℂ) :=
  const_apply_of_mem (n : ℂ) hz

@[simp]
theorem intCast_apply_of_mem {r : ℝ} (n : ℤ) {z : ℂ} (hz : z ∈ stripC r) :
    (n : StripAlg r) z = (n : ℂ) :=
  const_apply_of_mem (n : ℂ) hz

noncomputable instance {r : ℝ} : CommRing (StripAlg r) where
  add_assoc f g h := by ext z; dsimp; ring
  zero_add f := by ext z; dsimp; ring
  add_zero f := by ext z; dsimp; ring
  nsmul := (· • ·)
  nsmul_zero f := by ext z; change ((0 : ℕ) : ℂ) * f z = 0; simp
  nsmul_succ n f := by
    ext z
    change (((n + 1 : ℕ) : ℂ) * f z) = ((n : ℕ) : ℂ) * f z + f z
    push_cast; ring
  zsmul := (· • ·)
  zsmul_zero' f := by ext z; change ((0 : ℤ) : ℂ) * f z = 0; simp
  zsmul_succ' n f := by
    ext z
    change (((n.succ : ℤ) : ℂ) * f z) = ((n : ℤ) : ℂ) * f z + f z
    push_cast; ring
  zsmul_neg' n f := by
    ext z
    change ((Int.negSucc n : ℂ) * f z) = -(((n.succ : ℤ) : ℂ) * f z)
    rw [Int.cast_negSucc]; push_cast; ring
  neg_add_cancel f := by ext z; dsimp; ring
  add_comm f g := by ext z; dsimp; ring
  mul_assoc f g h := by ext z; dsimp; ring
  one_mul f := apply_eq_of_mem_eq fun z hz ↦ by simp [hz]
  mul_one f := apply_eq_of_mem_eq fun z hz ↦ by simp [hz]
  zero_mul f := by ext z; dsimp; ring
  mul_zero f := by ext z; dsimp; ring
  left_distrib f g h := by ext z; dsimp; ring
  right_distrib f g h := by ext z; dsimp; ring
  mul_comm f g := by ext z; dsimp; ring
  natCast n := const r n
  natCast_zero := apply_eq_of_mem_eq fun z hz ↦ by simp [hz]
  natCast_succ n := apply_eq_of_mem_eq fun z hz ↦ by simp [hz]
  intCast n := const r n
  intCast_ofNat n := apply_eq_of_mem_eq fun z hz ↦ by simp [hz]
  intCast_negSucc n := apply_eq_of_mem_eq fun z hz ↦ by
    simp [hz, Int.cast_negSucc]

noncomputable instance {r : ℝ} : Algebra ℂ (StripAlg r) where
  algebraMap :=
    { toFun := const r
      map_one' := rfl
      map_mul' := fun a b ↦ apply_eq_of_mem_eq fun z hz ↦ by simp [hz]
      map_zero' := apply_eq_of_mem_eq fun z hz ↦ by simp [hz]
      map_add' := fun a b ↦ apply_eq_of_mem_eq fun z hz ↦ by simp [hz] }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := apply_eq_of_mem_eq fun z hz ↦ by simp [hz]

noncomputable instance {r : ℝ} : Norm (StripAlg r) where
  norm f := stripNorm r f.toFun

@[simp]
theorem norm_def {r : ℝ} (f : StripAlg r) : ‖f‖ = stripNorm r f.toFun := rfl

theorem norm_eq_zero_iff {r : ℝ} (f : StripAlg r) : ‖f‖ = 0 ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ by simp [hf]⟩
  ext z
  by_cases hz : z ∈ stripC r
  · have hle : ‖f z‖ ≤ ‖f‖ := norm_le_stripNorm f.mem_alg hz
    rw [hf] at hle
    exact norm_le_zero_iff.mp hle
  · simp [f.zero_off z hz]

theorem normedSpaceCore (r : ℝ) : NormedSpace.Core ℂ (StripAlg r) where
  norm_nonneg f := stripNorm_nonneg r f.toFun
  norm_smul c f := by
    change stripNorm r (c • f).toFun = ‖c‖ * stripNorm r f.toFun
    rw [coe_smul, stripNorm_smul]
  norm_triangle f g := stripNorm_add_le f.mem_alg g.mem_alg
  norm_eq_zero_iff := norm_eq_zero_iff

noncomputable instance {r : ℝ} : NormedAddCommGroup (StripAlg r) :=
  NormedAddCommGroup.ofCore (normedSpaceCore r)

noncomputable instance {r : ℝ} : NormedCommRing (StripAlg r) :=
  { NormedRing.mk (by intro f g; rw [dist_eq_norm_neg_add])
      (fun f g ↦ stripNorm_mul_le f.mem_alg g.mem_alg) with
    mul_comm := mul_comm }

noncomputable instance {r : ℝ} : NormedAlgebra ℂ (StripAlg r) :=
  { norm_smul_le := fun c f ↦ ((normedSpaceCore r).norm_smul c f).le }

/-- For $r > 0$, `StripAlg r` is nontrivial, witnessed by $1 \ne 0$. -/
theorem nontrivial_of_pos {r : ℝ} (hr : 0 < r) : Nontrivial (StripAlg r) :=
  ⟨⟨1, 0, fun h ↦ by
    have h0 := congrArg (fun f : StripAlg r ↦ f 0) h
    simp [one_apply_of_mem (zero_mem_stripC hr)] at h0⟩⟩

/-- Every $f \in \mathcal{A}_r$ has norm $\|1\| = 1$ when $r > 0$. -/
theorem norm_one_of_pos {r : ℝ} (hr : 0 < r) : ‖(1 : StripAlg r)‖ = 1 := by
  rw [norm_def]
  exact (stripNorm_congr fun z hz ↦ one_apply_of_mem hz).trans (stripNorm_one hr)

/-- Completeness of the Banach algebra $\mathcal{A}_r$: every uniformly Cauchy sequence converges
in $\mathcal{A}_r$ to a bounded periodic holomorphic function on `stripC r`. -/
noncomputable instance {r : ℝ} : CompleteSpace (StripAlg r) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ z : ℂ, CauchySeq (fun n ↦ u n z) := by
    intro z
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [dist_eq_norm, norm_def] at hlt
    rw [dist_eq_norm]
    by_cases hz : z ∈ stripC r
    · exact (norm_le_stripNorm (u m - u n).mem_alg hz).trans_lt hlt
    · simp [(u m).zero_off z hz, (u n).zero_off z hz, hε]
  choose g hg_lim using fun z ↦ cauchySeq_tendsto_of_complete (hpt z)
  have hunif_all : TendstoUniformly (fun n z ↦ u n z) g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn z ↦ ?_⟩
    by_cases hz : z ∈ stripC r
    · have hle : ∀ m ≥ N, dist (u n z) (u m z) < ε / 2 := fun m hm ↦ by
        have h1 : dist (u m) (u n) < ε / 2 := hN m hm n hn
        rw [dist_comm, dist_eq_norm, norm_def] at h1
        rw [dist_eq_norm]
        exact (norm_le_stripNorm (u n - u m).mem_alg hz).trans_lt h1
      have htend : Tendsto (fun m ↦ dist (u n z) (u m z)) atTop (𝓝 (dist (u n z) (g z))) :=
        (continuous_const.dist continuous_id).continuousAt.tendsto.comp (hg_lim z)
      have hdist_le : dist (u n z) (g z) ≤ ε / 2 :=
        le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ (hle m hm).le⟩)
      rw [dist_comm] at hdist_le
      linarith
    · have hg_zero : g z = 0 := by
        have ht : Tendsto (fun m ↦ u m z) atTop (𝓝 (0 : ℂ)) :=
          tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m ↦ ((u m).zero_off z hz).symm)
        exact tendsto_nhds_unique (hg_lim z) ht
      rw [hg_zero, (u n).zero_off z hz, dist_self]
      exact hε
  have hper : Function.Periodic g 1 := fun z ↦ by
    have ht1 := hg_lim (z + 1)
    have ht2 := (hg_lim z).congr fun n ↦ ((u n).mem_alg.periodic z).symm
    exact tendsto_nhds_unique ht1 ht2
  have hzero_off : ∀ z, z ∉ stripC r → g z = 0 := fun z hz ↦ by
    have ht : Tendsto (fun m ↦ u m z) atTop (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m ↦ ((u m).zero_off z hz).symm)
    exact tendsto_nhds_unique (hg_lim z) ht
  have hg_alg : MemStripAlg r g :=
    memStripAlg_of_tendstoUniformlyOn (Filter.Eventually.of_forall fun n ↦ (u n).mem_alg)
      (hunif_all.tendstoUniformlyOn) hper
  let glim : StripAlg r := ⟨g, hg_alg, hzero_off⟩
  refine ⟨glim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendstoUniformly_iff] at hunif_all
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif_all (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u n - glim‖ ≤ ε / 2 := by
    refine stripNorm_le_of_forall_le (half_pos hε).le fun z _ ↦ ?_
    have hdz := hN n hn z
    simpa [dist_eq_norm, norm_sub_rev, glim] using hdz.le
  linarith

/-- Restriction map $\mathcal{A}_{r_2} \to \mathcal{A}_{r_1}$ for $r_1 \le r_2$. -/
noncomputable def restrict {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (f : StripAlg r₂) : StripAlg r₁ :=
  ofFun r₁ f (f.mem_alg.mono hr)

@[simp]
theorem restrict_apply_of_mem {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (f : StripAlg r₂) {z : ℂ}
    (hz : z ∈ stripC r₁) : restrict hr f z = f z :=
  ofFun_apply_of_mem (f.mem_alg.mono hr) hz

/-- Restriction to a narrower strip has operator norm at most $1$: $\|f|_{r_1}\| \le \|f\|_{r_2}$.
-/
theorem norm_restrict_le {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (f : StripAlg r₂) :
    ‖restrict hr f‖ ≤ ‖f‖ := by
  change stripNorm r₁ (restrict hr f) ≤ stripNorm r₂ f
  rw [stripNorm_congr fun z hz ↦ restrict_apply_of_mem hr f hz]
  exact stripNorm_mono hr f.mem_alg

end StripAlg

end Papers.arxiv_2608_05239
