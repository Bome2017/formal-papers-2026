module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Akame Mfoumou, David Holcman,
   "Accelerated Simulation Algorithms for Extreme First-Passage Problems with General Emission
   Profiles", arXiv:2605.25295, https://arxiv.org/abs/2605.25295v1, DOI:
   https://doi.org/10.1098/rspa.2025.0990. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2605_25295.LambertWLower
public import Papers.arxiv_2605_25295.ShortTimeSurvival
public import Papers.arxiv_2605_25295.OrderStatisticRecursion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Quantile

/-!
# Lambert W Survival Inversion, Recursive Arrival Sampling, and Logarithmic Scaling

Lambert $W_0$ / $W_{-1}$ survival inversions (§2.3, eq. 312–318), Algorithm 2 arrival recursion
and target selection (§3.2, eq. 368–375, lines 427–446), order-statistic joint laws, large-$n$
logarithmic scaling (§5.3 line 676, Discussion line 878), and §3.2 errata counterexamples (eq.
411–419, see `README.md#formalization-notes`) for `arXiv:2605.25295`, under standard Lean
axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_25295

open Asymptotics Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open Real (lambertW)
open scoped ENNReal

/-! ### 1. Explicit Fastest-Arrival Survival Inversion (Section 2.3) -/

/-- Asymptotic $n$-particle fastest-arrival survival probability in dimension 1. -/
def fastestSurvival1D (n : ℕ) (D δ t : ℝ) : ℝ := Real.exp (-((n : ℝ) * shortTimeExit1D D δ t))
theorem fastestSurvival1D_def (n : ℕ) (D δ : ℝ) : fastestSurvival1D n D δ =
    fun t ↦ Real.exp (-((n : ℝ) * shortTimeExit1D D δ t)) := (rfl)
@[simp] theorem fastestSurvival1D_apply (n : ℕ) (D δ t : ℝ) :
    fastestSurvival1D n D δ t = Real.exp (-((n : ℝ) * shortTimeExit1D D δ t)) := (rfl)
/-- Asymptotic $n$-particle fastest-arrival survival probability in dimension 2. -/
def fastestSurvival2D (n : ℕ) (D ε δ t : ℝ) : ℝ := Real.exp (-((n : ℝ) * shortTimeExit2D D ε δ t))
theorem fastestSurvival2D_def (n : ℕ) (D ε δ : ℝ) : fastestSurvival2D n D ε δ =
    fun t ↦ Real.exp (-((n : ℝ) * shortTimeExit2D D ε δ t)) := (rfl)
@[simp] theorem fastestSurvival2D_apply (n : ℕ) (D ε δ t : ℝ) :
    fastestSurvival2D n D ε δ t = Real.exp (-((n : ℝ) * shortTimeExit2D D ε δ t)) := (rfl)
/-- Asymptotic $n$-particle fastest-arrival survival probability in dimension 3. -/
def fastestSurvival3D (n : ℕ) (D a δ t : ℝ) : ℝ := Real.exp (-((n : ℝ) * shortTimeExit3D D a δ t))
theorem fastestSurvival3D_def (n : ℕ) (D a δ : ℝ) : fastestSurvival3D n D a δ =
    fun t ↦ Real.exp (-((n : ℝ) * shortTimeExit3D D a δ t)) := (rfl)
@[simp] theorem fastestSurvival3D_apply (n : ℕ) (D a δ t : ℝ) :
    fastestSurvival3D n D a δ t = Real.exp (-((n : ℝ) * shortTimeExit3D D a δ t)) := (rfl)
/-- Global maximum `2 a² / (δ² √(2 π e))` of `shortTimeExit3D D a δ`. -/
def exitMax3D (a δ : ℝ) : ℝ := 2 * a ^ 2 / (δ ^ 2 * Real.sqrt (2 * Real.pi * Real.exp 1))
theorem exitMax3D_def (a : ℝ) :
    exitMax3D a = fun δ ↦ 2 * a ^ 2 / (δ ^ 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) := (rfl)
@[simp] theorem exitMax3D_apply (a δ : ℝ) :
    exitMax3D a δ = 2 * a ^ 2 / (δ ^ 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) := (rfl)
/-- Explicit inverse of `shortTimeExit1D D δ` on `(0, ∞)` via `Real.lambertW`. -/
def invShortTimeExit1D (D δ c : ℝ) : ℝ := δ ^ 2 / (2 * D * lambertW (2 / (Real.pi * c ^ 2)))
theorem invShortTimeExit1D_def (D δ : ℝ) : invShortTimeExit1D D δ =
    fun c ↦ δ ^ 2 / (2 * D * lambertW (2 / (Real.pi * c ^ 2))) := (rfl)
@[simp] theorem invShortTimeExit1D_apply (D δ c : ℝ) :
    invShortTimeExit1D D δ c = δ ^ 2 / (2 * D * lambertW (2 / (Real.pi * c ^ 2))) := (rfl)
/-- Explicit inverse of `shortTimeExit2D D ε δ` on `(0, ∞)` via `Real.lambertW`. -/
def invShortTimeExit2D (D ε δ c : ℝ) : ℝ :=
  δ ^ 2 / (4 * D * lambertW (Real.sqrt 2 * Real.pi / (8 * Real.log (1 / ε) * c)))
theorem invShortTimeExit2D_def (D ε δ : ℝ) : invShortTimeExit2D D ε δ = fun c ↦
    δ ^ 2 / (4 * D * lambertW (Real.sqrt 2 * Real.pi / (8 * Real.log (1 / ε) * c))) := (rfl)
@[simp] theorem invShortTimeExit2D_apply (D ε δ c : ℝ) : invShortTimeExit2D D ε δ c =
    δ ^ 2 / (4 * D * lambertW (Real.sqrt 2 * Real.pi / (8 * Real.log (1 / ε) * c))) := (rfl)
/-- Short-time branch inverse of `shortTimeExit3D D a δ` on `(0, δ² / (2 D)]` via `W_{-1}`. -/
def invShortTimeExit3D (D a δ c : ℝ) : ℝ :=
  -(δ ^ 2) / (2 * D * lambertWLower (-(Real.pi * δ ^ 4 * c ^ 2 / (2 * a ^ 4))))
theorem invShortTimeExit3D_def (D a δ : ℝ) : invShortTimeExit3D D a δ = fun c ↦
    -(δ ^ 2) / (2 * D * lambertWLower (-(Real.pi * δ ^ 4 * c ^ 2 / (2 * a ^ 4)))) := (rfl)
@[simp] theorem invShortTimeExit3D_apply (D a δ c : ℝ) : invShortTimeExit3D D a δ c =
    -(δ ^ 2) / (2 * D * lambertWLower (-(Real.pi * δ ^ 4 * c ^ 2 / (2 * a ^ 4)))) := (rfl)
/-- Explicit inverse of `fastestSurvival1D n D δ` via `Real.lambertW` (eq. 314). -/
def invFastestSurvival1D (n : ℕ) (D δ u : ℝ) : ℝ :=
  δ ^ 2 / (2 * D * lambertW (2 * (n : ℝ) ^ 2 / (Real.pi * (Real.log u) ^ 2)))
theorem invFastestSurvival1D_def (n : ℕ) (D δ : ℝ) : invFastestSurvival1D n D δ = fun u ↦
    δ ^ 2 / (2 * D * lambertW (2 * (n : ℝ) ^ 2 / (Real.pi * (Real.log u) ^ 2))) := (rfl)
@[simp] theorem invFastestSurvival1D_apply (n : ℕ) (D δ u : ℝ) : invFastestSurvival1D n D δ u =
    δ ^ 2 / (2 * D * lambertW (2 * (n : ℝ) ^ 2 / (Real.pi * (Real.log u) ^ 2))) := (rfl)
/-- Explicit inverse of `fastestSurvival2D n D ε δ` via `Real.lambertW` (eq. 315). -/
def invFastestSurvival2D (n : ℕ) (D ε δ u : ℝ) : ℝ := δ ^ 2 /
  (4 * D * lambertW (Real.sqrt 2 * Real.pi * (n : ℝ) / (8 * Real.log (1 / ε) * Real.log (1 / u))))
theorem invFastestSurvival2D_def (n : ℕ) (D ε δ : ℝ) : invFastestSurvival2D n D ε δ = fun u ↦
    δ ^ 2 / (4 * D * lambertW (Real.sqrt 2 * Real.pi * (n : ℝ) /
      (8 * Real.log (1 / ε) * Real.log (1 / u)))) := (rfl)
@[simp] theorem invFastestSurvival2D_apply (n : ℕ) (D ε δ u : ℝ) :
    invFastestSurvival2D n D ε δ u = δ ^ 2 / (4 * D * lambertW (Real.sqrt 2 * Real.pi * (n : ℝ) /
      (8 * Real.log (1 / ε) * Real.log (1 / u)))) := (rfl)
/-- Short-time branch inverse of `fastestSurvival3D n D a δ` via `W_{-1}` (eq. 316). -/
def invFastestSurvival3D (n : ℕ) (D a δ u : ℝ) : ℝ := -(δ ^ 2) / (2 * D *
  lambertWLower (-(Real.pi * δ ^ 4 * (Real.log (1 / u)) ^ 2 / (2 * (n : ℝ) ^ 2 * a ^ 4))))
theorem invFastestSurvival3D_def (n : ℕ) (D a δ : ℝ) : invFastestSurvival3D n D a δ = fun u ↦
    -(δ ^ 2) / (2 * D * lambertWLower (-(Real.pi * δ ^ 4 * (Real.log (1 / u)) ^ 2 /
      (2 * (n : ℝ) ^ 2 * a ^ 4)))) := (rfl)
@[simp] theorem invFastestSurvival3D_apply (n : ℕ) (D a δ u : ℝ) :
    invFastestSurvival3D n D a δ u = -(δ ^ 2) / (2 * D * lambertWLower
      (-(Real.pi * δ ^ 4 * (Real.log (1 / u)) ^ 2 / (2 * (n : ℝ) ^ 2 * a ^ 4)))) := (rfl)
/-- Large-time branch inverse of `fastestSurvival3D n D a δ` via `Real.lambertW`. -/
def invFastestSurvival3D_W0 (n : ℕ) (D a δ u : ℝ) : ℝ := -(δ ^ 2) / (2 * D *
  lambertW (-(Real.pi * δ ^ 4 * (Real.log (1 / u)) ^ 2 / (2 * (n : ℝ) ^ 2 * a ^ 4))))
theorem invFastestSurvival3D_W0_def (n : ℕ) (D a δ : ℝ) : invFastestSurvival3D_W0 n D a δ =
    fun u ↦ -(δ ^ 2) / (2 * D * lambertW (-(Real.pi * δ ^ 4 * (Real.log (1 / u)) ^ 2 /
      (2 * (n : ℝ) ^ 2 * a ^ 4)))) := (rfl)
@[simp] theorem invFastestSurvival3D_W0_apply (n : ℕ) (D a δ u : ℝ) :
    invFastestSurvival3D_W0 n D a δ u = -(δ ^ 2) / (2 * D * lambertW
      (-(Real.pi * δ ^ 4 * (Real.log (1 / u)) ^ 2 / (2 * (n : ℝ) ^ 2 * a ^ 4)))) := (rfl)

private lemma log_one_div_pos {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) : 0 < Real.log (1 / ε) :=
  Real.log_pos ((one_lt_div hε.1).mpr hε.2)
private lemma invFastest_eq_invExit1D (n : ℕ) (D δ u : ℝ) :
    invFastestSurvival1D n D δ u = invShortTimeExit1D D δ (Real.log (1 / u) / (n : ℝ)) := by
  simp only [invFastestSurvival1D_apply, invShortTimeExit1D_apply, one_div, Real.log_inv, neg_div,
    neg_sq, div_pow]
  rcases eq_or_ne (n : ℝ) 0 with h | h <;> [simp [h]; (congr 3; field_simp [h])]
private lemma invFastest_eq_invExit2D (n : ℕ) (D ε δ u : ℝ) :
    invFastestSurvival2D n D ε δ u = invShortTimeExit2D D ε δ (Real.log (1 / u) / (n : ℝ)) := by
  simp only [invFastestSurvival2D_apply, invShortTimeExit2D_apply]
  rcases eq_or_ne (n : ℝ) 0 with h | h <;> [simp [h]; (congr 3; field_simp [h])]
private lemma invFastest_eq_invExit3D (n : ℕ) (D a δ u : ℝ) :
    invFastestSurvival3D n D a δ u = invShortTimeExit3D D a δ (Real.log (1 / u) / (n : ℝ)) := by
  simp only [invFastestSurvival3D_apply, invShortTimeExit3D_apply]
  rcases eq_or_ne (n : ℝ) 0 with h | h <;> [simp [h]; (congr 3; field_simp [h])]
private lemma measurable_piecewise_const {s : Set ℝ} (hs : MeasurableSet s) {g : ℝ → ℝ}
    (hg : ContinuousOn g s) (c : ℝ) (hxc : ∀ x ∉ s, g x = c) : Measurable g := by
  classical
  have hm : Measurable (s.piecewise g fun _ ↦ c) := hg.measurable_piecewise continuousOn_const hs
  rwa [show s.piecewise g (fun _ ↦ c) = g from funext fun x ↦ by
    by_cases hx : x ∈ s <;> simp [Set.piecewise, hx, hxc]] at hm
private lemma measurable_lambertW : Measurable lambertW :=
  measurable_piecewise_const measurableSet_Ici Real.continuousOn_lambertW
    (lambertW (-Real.exp (-1) - 1)) fun x hx ↦ by
      have h : ∀ z < -Real.exp (-1), ¬∃ w ∈ Ici (-1 : ℝ), w * Real.exp w = z :=
        fun z hz ⟨w, _, hw⟩ ↦ not_exists_mul_exp_eq_of_lt_neg_exp_neg_one hz ⟨w, hw⟩
      simp only [Real.lambertW_def, Function.invFunOn, dite_eq_right (h x (not_le.mp hx)),
        dite_eq_right (h _ (sub_lt_self _ zero_lt_one))]
private lemma measurable_lambertWLower : Measurable lambertWLower :=
  measurable_piecewise_const measurableSet_Ico continuousOn_lambertWLower
    (lambertWLower 0) fun x hx ↦ by
      have h : ∀ z ∉ Ico (-Real.exp (-1)) 0, ¬∃ w ∈ Iic (-1 : ℝ), w * Real.exp w = z := by
        rintro z hz ⟨w, hw, hwz⟩; rcases not_and_or.mp hz with h | h
        · exact not_exists_mul_exp_eq_of_lt_neg_exp_neg_one (not_le.mp h) ⟨w, hwz⟩
        · nlinarith [mem_Iic.mp hw, Real.exp_pos w, not_lt.mp h]
      simp only [lambertWLower_def, Function.invFunOn, dite_eq_right (h x hx),
        dite_eq_right (h 0 fun h0 ↦ lt_irrefl 0 h0.2)]
private lemma mW {α : Type*} [MeasurableSpace α] {a b : ℝ} {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ a / (b * lambertW (f x))) :=
  measurable_const.div (measurable_const.mul (measurable_lambertW.comp hf))
private lemma mWL {α : Type*} [MeasurableSpace α] {a b : ℝ} {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ a / (b * lambertWLower (f x))) :=
  measurable_const.div (measurable_const.mul (measurable_lambertWLower.comp hf))
@[fun_prop] theorem measurable_invShortTimeExit1D (D δ : ℝ) :
    Measurable (invShortTimeExit1D D δ) := (invShortTimeExit1D_def D δ) ▸ mW (by fun_prop)
@[fun_prop] theorem measurable_invShortTimeExit2D (D ε δ : ℝ) :
    Measurable (invShortTimeExit2D D ε δ) := (invShortTimeExit2D_def D ε δ) ▸ mW (by fun_prop)
@[fun_prop] theorem measurable_invShortTimeExit3D (D a δ : ℝ) :
    Measurable (invShortTimeExit3D D a δ) := (invShortTimeExit3D_def D a δ) ▸ mWL (by fun_prop)
@[fun_prop] theorem measurable_invFastestSurvival1D (n : ℕ) (D δ : ℝ) :
    Measurable (invFastestSurvival1D n D δ) := (funext (invFastest_eq_invExit1D n D δ)) ▸
  (measurable_invShortTimeExit1D D δ).comp (by fun_prop)
@[fun_prop] theorem measurable_invFastestSurvival2D (n : ℕ) (D ε δ : ℝ) :
    Measurable (invFastestSurvival2D n D ε δ) := (funext (invFastest_eq_invExit2D n D ε δ)) ▸
  (measurable_invShortTimeExit2D D ε δ).comp (by fun_prop)
@[fun_prop] theorem measurable_invFastestSurvival3D (n : ℕ) (D a δ : ℝ) :
    Measurable (invFastestSurvival3D n D a δ) := (funext (invFastest_eq_invExit3D n D a δ)) ▸
  (measurable_invShortTimeExit3D D a δ).comp (by fun_prop)

private lemma exp_neg_nat_mul_eq_iff {n : ℕ} (hn : 0 < n) {x u : ℝ} (hu : 0 < u) :
    Real.exp (-((n : ℝ) * x)) = u ↔ x = Real.log (1 / u) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [one_div, Real.log_inv]; refine ⟨fun h ↦ eq_div_of_mul_eq hnR.ne' ?_, fun h ↦ by
    rw [h, mul_div_cancel₀ _ hnR.ne', neg_neg, Real.exp_log hu]⟩
  have := congrArg Real.log h; rw [Real.log_exp] at this; linarith

theorem invShortTimeExit1D_pos {D δ c : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hc : 0 < c) :
    0 < invShortTimeExit1D D δ c := invShortTimeExit1D_apply D δ c ▸ div_pos (sq_pos_of_pos hδ)
  (mul_pos (by positivity) (Real.lambertW_pos (by positivity)))
theorem invShortTimeExit2D_pos {D ε δ c : ℝ} (hD : 0 < D) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (hc : 0 < c) : 0 < invShortTimeExit2D D ε δ c :=
  invShortTimeExit2D_apply D ε δ c ▸ have := log_one_div_pos hε
  div_pos (sq_pos_of_pos hδ) (mul_pos (by positivity) (Real.lambertW_pos (by positivity)))
private lemma ratio_3D_mul_sqrt (c δ : ℝ) : c * (δ ^ 2 * Real.sqrt Real.pi) *
    Real.sqrt (2 * Real.exp 1) = c * (δ ^ 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) := by
  have h := Real.sqrt_mul Real.pi_pos.le (2 * Real.exp 1)
  rw [mul_left_comm, ← mul_assoc] at h; linear_combination c * δ ^ 2 * h.symm
private lemma ratio_3D_mem_Ioc {a δ c : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hc : 0 < c)
    (hcmax : c ≤ exitMax3D a δ) :
    c * (δ ^ 2 * Real.sqrt Real.pi) / (2 * a ^ 2) ∈ Ioc 0 (1 / Real.sqrt (2 * Real.exp 1)) := by
  refine ⟨by positivity, ?_⟩; rw [exitMax3D_apply, le_div_iff₀ (by positivity)] at hcmax
  rw [div_le_div_iff₀ (by positivity) (by positivity), ratio_3D_mul_sqrt]; linarith
private lemma neg_two_mul_sq_ratio_3D (a δ c : ℝ) (ha : 0 < a) :
    -2 * (c * (δ ^ 2 * Real.sqrt Real.pi) / (2 * a ^ 2)) ^ 2 =
      -(Real.pi * δ ^ 4 * c ^ 2 / (2 * a ^ 4)) := by
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp [ha.ne']
theorem invShortTimeExit3D_mem_Ioc {D a δ c : ℝ} (hD : 0 < D) (ha : 0 < a) (hδ : 0 < δ)
    (hc : 0 < c) (hcmax : c ≤ exitMax3D a δ) :
    invShortTimeExit3D D a δ c ∈ Ioc 0 (δ ^ 2 / (2 * D)) := by
  have hle := half_le_neg_half_mul_lambertWLower_neg_two_mul_sq
    (ratio_3D_mem_Ioc ha hδ hc hcmax)
  rw [neg_two_mul_sq_ratio_3D a δ c ha] at hle
  set W := lambertWLower (-(Real.pi * δ ^ 4 * c ^ 2 / (2 * a ^ 4)))
  rw [invShortTimeExit3D_apply, show -(δ ^ 2) / (2 * D * W) = δ ^ 2 / (2 * D * (-W)) by ring]
  exact ⟨div_pos (sq_pos_of_pos hδ) (mul_pos (by positivity) (by linarith)),
    div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by nlinarith)⟩
theorem invShortTimeExit3D_pos {D a δ c : ℝ} (hD : 0 < D) (ha : 0 < a) (hδ : 0 < δ) (hc : 0 < c)
    (hcmax : c ≤ exitMax3D a δ) : 0 < invShortTimeExit3D D a δ c :=
  (invShortTimeExit3D_mem_Ioc hD ha hδ hc hcmax).1

private lemma one_div_sqrt_pi_mul_exp_eq_iff {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    1 / Real.sqrt (Real.pi * y) * Real.exp (-y) = c ↔
      (2 * y) * Real.exp (2 * y) = 2 / (Real.pi * c ^ 2) := by
  have hsq : 0 < Real.sqrt (Real.pi * y) := Real.sqrt_pos.mpr (by positivity)
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff hsq.ne', ← sq_eq_sq₀ (Real.exp_pos _).le
    (by positivity), ← Real.exp_nat_mul, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_two,
    show (2 : ℝ) * -y = -(2 * y) by ring, Real.exp_neg]
  field_simp [Real.pi_pos.ne', hc.ne', (Real.exp_pos (2 * y)).ne', hy.ne']
  constructor <;> intro h <;> linarith
private lemma div_mul_eq_iff_div {a b c d : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    a / (b * c) = d ↔ c = a / (b * d) := by
  rw [div_eq_iff (mul_ne_zero hb hc), eq_div_iff (mul_ne_zero hb hd)]
  constructor <;> intro h <;> linear_combination -h

theorem shortTimeExit1D_eq_iff {D δ c t : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hc : 0 < c)
    (ht : 0 < t) : shortTimeExit1D D δ t = c ↔ t = invShortTimeExit1D D δ c := by
  rw [shortTimeExit1D_of_pos ht, invShortTimeExit1D_apply]; let y : ℝ := δ ^ 2 / (4 * D * t)
  have hex : Real.sqrt (4 * D * t) / (δ * Real.sqrt Real.pi) * Real.exp (-δ ^ 2 / (4 * D * t)) =
      1 / Real.sqrt (Real.pi * y) * Real.exp (-y) := by
    dsimp [y]; rw [neg_div, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div (sq_nonneg δ),
      Real.sqrt_sq hδ.le]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 4 * D * t)).ne', hδ.ne']
  rw [hex, one_div_sqrt_pi_mul_exp_eq_iff (by positivity : 0 < y) hc,
    mul_exp_eq_iff_eq_lambertW_of_nonneg (by positivity), show 2 * y = δ ^ 2 / (2 * D * t) by
      dsimp [y]; field_simp [hD.ne', ht.ne']; ring]
  exact div_mul_eq_iff_div (mul_ne_zero two_ne_zero hD.ne') ht.ne'
    (Real.lambertW_pos (by positivity)).ne'
theorem shortTimeExit1D_invShortTimeExit1D {D δ c : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hc : 0 < c) :
    shortTimeExit1D D δ (invShortTimeExit1D D δ c) = c :=
  (shortTimeExit1D_eq_iff hD hδ hc (invShortTimeExit1D_pos hD hδ hc)).mpr rfl
theorem fastestSurvival1D_eq_iff {n : ℕ} (hn : 0 < n) {D δ u t : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (hu : u ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    fastestSurvival1D n D δ t = u ↔ t = invFastestSurvival1D n D δ u := by
  rw [fastestSurvival1D_apply, invFastest_eq_invExit1D, exp_neg_nat_mul_eq_iff hn hu.1,
    shortTimeExit1D_eq_iff hD hδ (div_pos (log_one_div_pos hu) (Nat.cast_pos.mpr hn)) ht]

theorem shortTimeExit2D_eq_iff {D ε δ c t : ℝ} (hD : 0 < D) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (hc : 0 < c) (ht : 0 < t) : shortTimeExit2D D ε δ t = c ↔ t = invShortTimeExit2D D ε δ c := by
  have hlog := log_one_div_pos hε
  rw [shortTimeExit2D_of_pos ht, invShortTimeExit2D_apply]; let w : ℝ := δ ^ 2 / (4 * D * t)
  have hw : (Real.sqrt 2 * Real.pi * D * t / (2 * Real.log (1 / ε) * δ ^ 2) *
      Real.exp (-δ ^ 2 / (4 * D * t)) = c) ↔
      w * Real.exp w = Real.sqrt 2 * Real.pi / (8 * Real.log (1 / ε) * c) := by
    dsimp [w]; rw [neg_div, Real.exp_neg]; field_simp [hD.ne', ht.ne', hδ.ne', hlog.ne', hc.ne',
      (Real.exp_pos (δ ^ 2 / (4 * D * t))).ne']; constructor <;> intro h <;> linarith
  rw [hw, mul_exp_eq_iff_eq_lambertW_of_nonneg (by positivity)]
  exact div_mul_eq_iff_div (mul_ne_zero (by norm_num) hD.ne') ht.ne'
    (Real.lambertW_pos (by positivity)).ne'
theorem shortTimeExit2D_invShortTimeExit2D {D ε δ c : ℝ} (hD : 0 < D) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (hc : 0 < c) : shortTimeExit2D D ε δ (invShortTimeExit2D D ε δ c) = c :=
  (shortTimeExit2D_eq_iff hD hε hδ hc (invShortTimeExit2D_pos hD hε hδ hc)).mpr rfl
theorem fastestSurvival2D_eq_iff {n : ℕ} (hn : 0 < n) {D ε δ u t : ℝ} (hD : 0 < D)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hu : u ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    fastestSurvival2D n D ε δ t = u ↔ t = invFastestSurvival2D n D ε δ u := by
  rw [fastestSurvival2D_apply, invFastest_eq_invExit2D, exp_neg_nat_mul_eq_iff hn hu.1,
    shortTimeExit2D_eq_iff hD hε hδ (div_pos (log_one_div_pos hu) (Nat.cast_pos.mpr hn)) ht]

private lemma shortTimeExit3D_eq_const_mul {D a δ t : ℝ} (hD : 0 < D) (hδ : 0 < δ) (ht : 0 < t) :
    shortTimeExit3D D a δ t = (2 * a ^ 2 / (δ ^ 2 * Real.sqrt Real.pi)) *
      (Real.sqrt (δ ^ 2 / (4 * D * t)) * Real.exp (-(δ ^ 2 / (4 * D * t)))) := by
  rw [shortTimeExit3D_of_pos ht, Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ.le, show (4 : ℝ) *
    D * t = 2 ^ 2 * (D * t) by ring, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq zero_le_two, mul_assoc Real.pi D t, Real.sqrt_mul Real.pi_pos.le, neg_div]
  field_simp [hδ.ne', (Real.sqrt_pos.mpr (mul_pos hD ht)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']
private lemma inv_3D_algebra {D δ t W : ℝ} (hD : D ≠ 0) (ht : t ≠ 0) (hW : W ≠ 0) :
    δ ^ 2 / (4 * D * t) = -(1 / 2) * W ↔ t = -(δ ^ 2) / (2 * D * W) := by
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hD) ht),
    eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hD) hW)]
  constructor <;> intro h <;> linear_combination h
private lemma mul_ratio_3D_eq_iff {a δ c x : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    (2 * a ^ 2 / (δ ^ 2 * Real.sqrt Real.pi)) * x = c ↔
      x = c * (δ ^ 2 * Real.sqrt Real.pi) / (2 * a ^ 2) := by
  field_simp [ha.ne', hδ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

theorem shortTimeExit3D_eq_iff {D a δ c t : ℝ} (hD : 0 < D) (ha : 0 < a) (hδ : 0 < δ)
    (hc : 0 < c) (hcmax : c ≤ exitMax3D a δ) (ht : t ∈ Ioc 0 (δ ^ 2 / (2 * D))) :
    shortTimeExit3D D a δ t = c ↔ t = invShortTimeExit3D D a δ c := by
  have hy_ge : 1 / 2 ≤ δ ^ 2 / (4 * D * t) := by
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hD) ht.1)]
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * D)).mp ht.2]
  have hb := ratio_3D_mem_Ioc ha hδ hc hcmax
  have hW_ge := half_le_neg_half_mul_lambertWLower_neg_two_mul_sq hb
  rw [neg_two_mul_sq_ratio_3D a δ c ha] at hW_ge
  rw [shortTimeExit3D_eq_const_mul hD hδ ht.1, mul_ratio_3D_eq_iff ha hδ,
    sqrt_mul_exp_neg_eq_iff hy_ge hb, neg_two_mul_sq_ratio_3D a δ c ha,
    invShortTimeExit3D_apply]; exact inv_3D_algebra hD.ne' ht.1.ne' (by linarith)
theorem shortTimeExit3D_invShortTimeExit3D {D a δ c : ℝ} (hD : 0 < D) (ha : 0 < a) (hδ : 0 < δ)
    (hc : 0 < c) (hcmax : c ≤ exitMax3D a δ) :
    shortTimeExit3D D a δ (invShortTimeExit3D D a δ c) = c :=
  (shortTimeExit3D_eq_iff hD ha hδ hc hcmax
    (invShortTimeExit3D_mem_Ioc hD ha hδ hc hcmax)).mpr rfl
private lemma shortTimeExit3D_eq_iff_or {D a δ c t : ℝ} (hD : 0 < D) (ha : 0 < a) (hδ : 0 < δ)
    (hc : 0 < c) (hcmax : c < exitMax3D a δ) (ht : 0 < t) : shortTimeExit3D D a δ t = c ↔
      t = -(δ ^ 2) / (2 * D * lambertW (-(Real.pi * δ ^ 4 * c ^ 2 / (2 * a ^ 4)))) ∨
        t = invShortTimeExit3D D a δ c := by
  have hb : c * (δ ^ 2 * Real.sqrt Real.pi) / (2 * a ^ 2) ∈
      Ioo 0 (1 / Real.sqrt (2 * Real.exp 1)) := ⟨by positivity, by
    rw [exitMax3D_apply, lt_div_iff₀ (by positivity)] at hcmax
    rw [div_lt_div_iff₀ (by positivity) (by positivity), ratio_3D_mul_sqrt]; linarith⟩
  have hsq : -Real.exp (-1) < -(Real.pi * δ ^ 4 * c ^ 2 / (2 * a ^ 4)) := by
    have hlt := pow_lt_pow_left₀ hb.2 (by positivity) two_ne_zero
    simp only [div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.exp 1)] at hlt
    rw [← neg_two_mul_sq_ratio_3D a δ c ha, div_pow]
    linarith [show 1 / (2 * Real.exp 1) = Real.exp (-1) / 2 by rw [Real.exp_neg]; ring]
  have hW0 : lambertW (-(Real.pi * δ ^ 4 * c ^ 2 / (2 * a ^ 4))) < 0 := not_le.mp fun h ↦ by
    linarith [(Real.lambertW_nonneg_iff hsq.le).mp h,
      show 0 < Real.pi * δ ^ 4 * c ^ 2 / (2 * a ^ 4) by positivity]
  have hWm1 := lambertWLower_neg ⟨hsq.le,
    neg_lt_zero.mpr (by positivity : 0 < Real.pi * δ ^ 4 * c ^ 2 / (2 * a ^ 4))⟩
  rw [shortTimeExit3D_eq_const_mul hD hδ ht, mul_ratio_3D_eq_iff ha hδ,
    sqrt_mul_exp_neg_eq_iff_or (by positivity) hb, neg_two_mul_sq_ratio_3D a δ c ha,
    invShortTimeExit3D_apply, inv_3D_algebra hD.ne' ht.ne' hW0.ne,
    inv_3D_algebra hD.ne' ht.ne' hWm1.ne]

theorem fastestSurvival3D_eq_iff {n : ℕ} (hn : 0 < n) {D a δ u t : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hδ : 0 < δ) (hu : u ∈ Ioo (0 : ℝ) 1) (humax : Real.log (1 / u) ≤ (n : ℝ) * exitMax3D a δ)
    (ht : t ∈ Ioc 0 (δ ^ 2 / (2 * D))) :
    fastestSurvival3D n D a δ t = u ↔ t = invFastestSurvival3D n D a δ u := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [fastestSurvival3D_apply, invFastest_eq_invExit3D, exp_neg_nat_mul_eq_iff hn hu.1,
    shortTimeExit3D_eq_iff hD ha hδ (div_pos (log_one_div_pos hu) hnR)
      ((div_le_iff₀' hnR).mpr humax) ht]
theorem invFastestSurvival3D_mem_Ioc {n : ℕ} (hn : 0 < n) {D a δ u : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hδ : 0 < δ) (hu : u ∈ Ioo (0 : ℝ) 1) (humax : Real.log (1 / u) ≤ (n : ℝ) * exitMax3D a δ) :
    invFastestSurvival3D n D a δ u ∈ Ioc 0 (δ ^ 2 / (2 * D)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [invFastest_eq_invExit3D]; exact invShortTimeExit3D_mem_Ioc hD ha hδ
    (div_pos (log_one_div_pos hu) hnR) ((div_le_iff₀' hnR).mpr humax)
theorem invFastestSurvival3D_pos {n : ℕ} (hn : 0 < n) {D a δ u : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hδ : 0 < δ) (hu : u ∈ Ioo (0 : ℝ) 1) (humax : Real.log (1 / u) ≤ (n : ℝ) * exitMax3D a δ) :
    0 < invFastestSurvival3D n D a δ u := (invFastestSurvival3D_mem_Ioc hn hD ha hδ hu humax).1
theorem fastestSurvival3D_eq_iff_or {n : ℕ} (hn : 0 < n) {D a δ u t : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hδ : 0 < δ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (humax : Real.log (1 / u) < (n : ℝ) * exitMax3D a δ) (ht : 0 < t) :
    fastestSurvival3D n D a δ t = u ↔
      t = invFastestSurvival3D_W0 n D a δ u ∨ t = invFastestSurvival3D n D a δ u := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hW0 : invFastestSurvival3D_W0 n D a δ u = -(δ ^ 2) / (2 * D * lambertW
      (-(Real.pi * δ ^ 4 * (Real.log (1 / u) / (n : ℝ)) ^ 2 / (2 * a ^ 4)))) := by
    simp only [invFastestSurvival3D_W0_apply]; congr 3; field_simp [hnR.ne']
  rw [fastestSurvival3D_apply, hW0, invFastest_eq_invExit3D, exp_neg_nat_mul_eq_iff hn hu.1,
    shortTimeExit3D_eq_iff_or hD ha hδ (div_pos (log_one_div_pos hu) hnR)
      ((div_lt_iff₀' hnR).mpr humax) ht]

private lemma strictMonoOn_inv_of_strictMonoOn {E I : ℝ → ℝ} {s t : Set ℝ}
    (hE : StrictMonoOn E s) (hmaps : MapsTo I t s) (hEI : ∀ c ∈ t, E (I c) = c) :
    StrictMonoOn I t := fun c₁ hc₁ c₂ hc₂ hlt ↦ by
  by_contra! hle; have hm := hE.monotoneOn (hmaps hc₂) (hmaps hc₁) hle
  rw [hEI c₁ hc₁, hEI c₂ hc₂] at hm; linarith
theorem strictMonoOn_invShortTimeExit1D {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    StrictMonoOn (invShortTimeExit1D D δ) (Ioi 0) :=
  strictMonoOn_inv_of_strictMonoOn (strictMonoOn_shortTimeExit1D hD hδ)
    (fun _ hc ↦ (invShortTimeExit1D_pos hD hδ hc).le)
    fun _ hc ↦ shortTimeExit1D_invShortTimeExit1D hD hδ hc
theorem strictMonoOn_invShortTimeExit2D {D ε δ : ℝ} (hD : 0 < D) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) : StrictMonoOn (invShortTimeExit2D D ε δ) (Ioi 0) :=
  strictMonoOn_inv_of_strictMonoOn (strictMonoOn_shortTimeExit2D hD hε hδ)
    (fun _ hc ↦ (invShortTimeExit2D_pos hD hε hδ hc).le)
    fun _ hc ↦ shortTimeExit2D_invShortTimeExit2D hD hε hδ hc
theorem strictMonoOn_invShortTimeExit3D {D a δ : ℝ} (hD : 0 < D) (ha : 0 < a) (hδ : 0 < δ) :
    StrictMonoOn (invShortTimeExit3D D a δ) (Ioc 0 (exitMax3D a δ)) :=
  strictMonoOn_inv_of_strictMonoOn (strictMonoOn_shortTimeExit3D hD ha hδ)
    (fun _ hc ↦ let h := invShortTimeExit3D_mem_Ioc hD ha hδ hc.1 hc.2; ⟨h.1.le, h.2⟩)
    fun _ hc ↦ shortTimeExit3D_invShortTimeExit3D hD ha hδ hc.1 hc.2

/-! ### 2. Recursive Step, Algorithm 2, and Order-Statistic Joint Laws (Section 3.2) -/

/-- Recursive arrival-time update step in 1D (eq. 371). -/
def recursiveTimeStep1D (n k : ℕ) (D δ prevLevel u : ℝ) : ℝ := δ ^ 2 / (2 * D * lambertW (2 *
  ((n - k : ℕ) : ℝ) ^ 2 / (Real.pi * (((n - k : ℕ) : ℝ) * prevLevel + Real.log (1 / u)) ^ 2)))
theorem recursiveTimeStep1D_def (n k : ℕ) (D δ : ℝ) : recursiveTimeStep1D n k D δ =
    fun l u ↦ δ ^ 2 / (2 * D * lambertW (2 * ((n - k : ℕ) : ℝ) ^ 2 /
      (Real.pi * (((n - k : ℕ) : ℝ) * l + Real.log (1 / u)) ^ 2))) := (rfl)
@[simp] theorem recursiveTimeStep1D_apply (n k : ℕ) (D δ prevLevel u : ℝ) :
    recursiveTimeStep1D n k D δ prevLevel u = δ ^ 2 / (2 * D * lambertW (2 *
      ((n - k : ℕ) : ℝ) ^ 2 /
      (Real.pi * (((n - k : ℕ) : ℝ) * prevLevel + Real.log (1 / u)) ^ 2))) := (rfl)
/-- Recursive arrival-time update step in 2D (eq. 372). -/
def recursiveTimeStep2D (n k : ℕ) (D ε δ prevLevel u : ℝ) : ℝ :=
  δ ^ 2 / (4 * D * lambertW (Real.sqrt 2 * Real.pi * ((n - k : ℕ) : ℝ) /
    (8 * Real.log (1 / ε) * (Real.log (1 / u) + ((n - k : ℕ) : ℝ) * prevLevel))))
theorem recursiveTimeStep2D_def (n k : ℕ) (D ε δ : ℝ) : recursiveTimeStep2D n k D ε δ =
    fun l u ↦ δ ^ 2 / (4 * D * lambertW (Real.sqrt 2 * Real.pi * ((n - k : ℕ) : ℝ) /
      (8 * Real.log (1 / ε) * (Real.log (1 / u) + ((n - k : ℕ) : ℝ) * l)))) := (rfl)
@[simp] theorem recursiveTimeStep2D_apply (n k : ℕ) (D ε δ prevLevel u : ℝ) :
    recursiveTimeStep2D n k D ε δ prevLevel u = δ ^ 2 / (4 * D * lambertW
      (Real.sqrt 2 * Real.pi * ((n - k : ℕ) : ℝ) /
        (8 * Real.log (1 / ε) * (Real.log (1 / u) + ((n - k : ℕ) : ℝ) * prevLevel)))) := (rfl)
/-- Recursive arrival-time update step in 3D via `W_{-1}` (eq. 373). -/
def recursiveTimeStep3D (n k : ℕ) (D a δ prevLevel u : ℝ) : ℝ :=
  -(δ ^ 2) / (2 * D * lambertWLower (-(Real.pi * δ ^ 4 * (Real.log (1 / u) +
    ((n - k : ℕ) : ℝ) * prevLevel) ^ 2 / (2 * ((n - k : ℕ) : ℝ) ^ 2 * a ^ 4))))
theorem recursiveTimeStep3D_def (n k : ℕ) (D a δ : ℝ) : recursiveTimeStep3D n k D a δ =
    fun l u ↦ -(δ ^ 2) / (2 * D * lambertWLower (-(Real.pi * δ ^ 4 * (Real.log (1 / u) +
      ((n - k : ℕ) : ℝ) * l) ^ 2 / (2 * ((n - k : ℕ) : ℝ) ^ 2 * a ^ 4)))) := (rfl)
@[simp] theorem recursiveTimeStep3D_apply (n k : ℕ) (D a δ prevLevel u : ℝ) :
    recursiveTimeStep3D n k D a δ prevLevel u = -(δ ^ 2) / (2 * D * lambertWLower (-(Real.pi *
      δ ^ 4 * (Real.log (1 / u) + ((n - k : ℕ) : ℝ) * prevLevel) ^ 2 /
        (2 * ((n - k : ℕ) : ℝ) ^ 2 * a ^ 4)))) := (rfl)
/-- Full Algorithm 2 arrival-time recursion in 1D (`t 0 = 0`). -/
def algo2Arrival1D (n : ℕ) (D δ : ℝ) (u : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 0 fun k tₖ ↦ recursiveTimeStep1D n k D δ (shortTimeExit1D D δ tₖ) (u k)
theorem algo2Arrival1D_def (n : ℕ) (D δ : ℝ) (u : ℕ → ℝ) : algo2Arrival1D n D δ u =
    Nat.rec 0 fun k tₖ ↦ recursiveTimeStep1D n k D δ (shortTimeExit1D D δ tₖ) (u k) := (rfl)
@[simp] theorem algo2Arrival1D_apply (n : ℕ) (D δ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    algo2Arrival1D n D δ u k = Nat.rec 0
      (fun k tₖ ↦ recursiveTimeStep1D n k D δ (shortTimeExit1D D δ tₖ) (u k)) k := (rfl)
theorem algo2Arrival1D_zero (n : ℕ) (D δ : ℝ) (u : ℕ → ℝ) :
    algo2Arrival1D n D δ u 0 = 0 := (rfl)
theorem algo2Arrival1D_succ (n : ℕ) (D δ : ℝ) (u : ℕ → ℝ) (k : ℕ) : algo2Arrival1D n D δ u (k + 1)
    = recursiveTimeStep1D n k D δ (shortTimeExit1D D δ (algo2Arrival1D n D δ u k)) (u k) := (rfl)
/-- Full Algorithm 2 arrival-time recursion in 2D (`t 0 = 0`). -/
def algo2Arrival2D (n : ℕ) (D ε δ : ℝ) (u : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 0 fun k tₖ ↦ recursiveTimeStep2D n k D ε δ (shortTimeExit2D D ε δ tₖ) (u k)
theorem algo2Arrival2D_def (n : ℕ) (D ε δ : ℝ) (u : ℕ → ℝ) : algo2Arrival2D n D ε δ u =
    Nat.rec 0 fun k tₖ ↦ recursiveTimeStep2D n k D ε δ (shortTimeExit2D D ε δ tₖ) (u k) := (rfl)
@[simp] theorem algo2Arrival2D_apply (n : ℕ) (D ε δ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    algo2Arrival2D n D ε δ u k = Nat.rec 0
      (fun k tₖ ↦ recursiveTimeStep2D n k D ε δ (shortTimeExit2D D ε δ tₖ) (u k)) k := (rfl)
theorem algo2Arrival2D_zero (n : ℕ) (D ε δ : ℝ) (u : ℕ → ℝ) :
    algo2Arrival2D n D ε δ u 0 = 0 := (rfl)
theorem algo2Arrival2D_succ (n : ℕ) (D ε δ : ℝ) (u : ℕ → ℝ) (k : ℕ) : algo2Arrival2D n D ε δ u
    (k + 1) = recursiveTimeStep2D n k D ε δ (shortTimeExit2D D ε δ (algo2Arrival2D n D ε δ u k))
      (u k) := (rfl)
/-- Full Algorithm 2 arrival-time recursion in 3D (`t 0 = 0`). -/
def algo2Arrival3D (n : ℕ) (D a δ : ℝ) (u : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 0 fun k tₖ ↦ recursiveTimeStep3D n k D a δ (shortTimeExit3D D a δ tₖ) (u k)
theorem algo2Arrival3D_def (n : ℕ) (D a δ : ℝ) (u : ℕ → ℝ) : algo2Arrival3D n D a δ u =
    Nat.rec 0 fun k tₖ ↦ recursiveTimeStep3D n k D a δ (shortTimeExit3D D a δ tₖ) (u k) := (rfl)
@[simp] theorem algo2Arrival3D_apply (n : ℕ) (D a δ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    algo2Arrival3D n D a δ u k = Nat.rec 0
      (fun k tₖ ↦ recursiveTimeStep3D n k D a δ (shortTimeExit3D D a δ tₖ) (u k)) k := (rfl)
theorem algo2Arrival3D_zero (n : ℕ) (D a δ : ℝ) (u : ℕ → ℝ) :
    algo2Arrival3D n D a δ u 0 = 0 := (rfl)
theorem algo2Arrival3D_succ (n : ℕ) (D a δ : ℝ) (u : ℕ → ℝ) (k : ℕ) : algo2Arrival3D n D a δ u
    (k + 1) = recursiveTimeStep3D n k D a δ (shortTimeExit3D D a δ (algo2Arrival3D n D a δ u k))
      (u k) := (rfl)
/-- Paired Algorithm 2 output `(arrival time, selected target)` at step `k + 1` in 1D. -/
def algo2Step1D {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (n : ℕ) (D δ : ℝ) (u v : ℕ → ℝ) (k : ℕ) :
    ℝ × Fin M := (algo2Arrival1D n D δ u (k + 1), selectTargetIndex hM p (v k))
theorem algo2Step1D_def {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (n : ℕ) (D δ : ℝ) (u v : ℕ → ℝ) :
    algo2Step1D hM p n D δ u v =
      fun k ↦ (algo2Arrival1D n D δ u (k + 1), selectTargetIndex hM p (v k)) := (rfl)
@[simp] theorem algo2Step1D_apply {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (n : ℕ) (D δ : ℝ)
    (u v : ℕ → ℝ) (k : ℕ) : algo2Step1D hM p n D δ u v k =
      (algo2Arrival1D n D δ u (k + 1), selectTargetIndex hM p (v k)) := (rfl)
/-- Paired Algorithm 2 output `(arrival time, selected target)` at step `k + 1` in 2D. -/
def algo2Step2D {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (n : ℕ) (D ε δ : ℝ) (u v : ℕ → ℝ) (k : ℕ) :
    ℝ × Fin M := (algo2Arrival2D n D ε δ u (k + 1), selectTargetIndex hM p (v k))
theorem algo2Step2D_def {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (n : ℕ) (D ε δ : ℝ) (u v : ℕ → ℝ) :
    algo2Step2D hM p n D ε δ u v =
      fun k ↦ (algo2Arrival2D n D ε δ u (k + 1), selectTargetIndex hM p (v k)) := (rfl)
@[simp] theorem algo2Step2D_apply {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (n : ℕ) (D ε δ : ℝ)
    (u v : ℕ → ℝ) (k : ℕ) : algo2Step2D hM p n D ε δ u v k =
      (algo2Arrival2D n D ε δ u (k + 1), selectTargetIndex hM p (v k)) := (rfl)
/-- Paired Algorithm 2 output `(arrival time, selected target)` at step `k + 1` in 3D. -/
def algo2Step3D {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (n : ℕ) (D a δ : ℝ) (u v : ℕ → ℝ) (k : ℕ) :
    ℝ × Fin M := (algo2Arrival3D n D a δ u (k + 1), selectTargetIndex hM p (v k))
theorem algo2Step3D_def {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (n : ℕ) (D a δ : ℝ) (u v : ℕ → ℝ) :
    algo2Step3D hM p n D a δ u v =
      fun k ↦ (algo2Arrival3D n D a δ u (k + 1), selectTargetIndex hM p (v k)) := (rfl)
@[simp] theorem algo2Step3D_apply {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (n : ℕ) (D a δ : ℝ)
    (u v : ℕ → ℝ) (k : ℕ) : algo2Step3D hM p n D a δ u v k =
      (algo2Arrival3D n D a δ u (k + 1), selectTargetIndex hM p (v k)) := (rfl)

private lemma recursiveTimeStep1D_eq_inv {n k : ℕ} (hk : k < n) (D δ prev u : ℝ) :
    recursiveTimeStep1D n k D δ prev u =
      invShortTimeExit1D D δ (prev + Real.log (1 / u) / ((n - k : ℕ) : ℝ)) := by
  simp only [recursiveTimeStep1D_apply, invShortTimeExit1D_apply]; congr 3
  field_simp [(Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)).ne']
private lemma recursiveTimeStep2D_eq_inv {n k : ℕ} (hk : k < n) (D ε δ prev u : ℝ) :
    recursiveTimeStep2D n k D ε δ prev u =
      invShortTimeExit2D D ε δ (prev + Real.log (1 / u) / ((n - k : ℕ) : ℝ)) := by
  simp only [recursiveTimeStep2D_apply, invShortTimeExit2D_apply]; congr 3
  field_simp [(Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)).ne']; ring
private lemma recursiveTimeStep3D_eq_inv {n k : ℕ} (hk : k < n) (D a δ prev u : ℝ) :
    recursiveTimeStep3D n k D a δ prev u =
      invShortTimeExit3D D a δ (prev + Real.log (1 / u) / ((n - k : ℕ) : ℝ)) := by
  simp only [recursiveTimeStep3D_apply, invShortTimeExit3D_apply]; congr 3
  field_simp [(Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)).ne']; ring
private lemma prev_add_log_pos {n k : ℕ} (hk : k < n) {prev u : ℝ} (hp : 0 ≤ prev)
    (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < prev + Real.log (1 / u) / ((n - k : ℕ) : ℝ) :=
  add_pos_of_nonneg_of_pos hp (div_pos (log_one_div_pos hu) (Nat.cast_pos.mpr (by omega)))

theorem shortTimeExit1D_recursiveTimeStep1D {n k : ℕ} (hk : k < n) {D δ prevLevel u : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hprev : 0 ≤ prevLevel) (hu : u ∈ Ioo (0 : ℝ) 1) :
    shortTimeExit1D D δ (recursiveTimeStep1D n k D δ prevLevel u) =
      prevLevel + Real.log (1 / u) / ((n - k : ℕ) : ℝ) :=
  (recursiveTimeStep1D_eq_inv hk D δ prevLevel u).symm ▸
    shortTimeExit1D_invShortTimeExit1D hD hδ (prev_add_log_pos hk hprev hu)
theorem shortTimeExit2D_recursiveTimeStep2D {n k : ℕ} (hk : k < n) {D ε δ prevLevel u : ℝ}
    (hD : 0 < D) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hprev : 0 ≤ prevLevel)
    (hu : u ∈ Ioo (0 : ℝ) 1) : shortTimeExit2D D ε δ (recursiveTimeStep2D n k D ε δ prevLevel u) =
      prevLevel + Real.log (1 / u) / ((n - k : ℕ) : ℝ) :=
  (recursiveTimeStep2D_eq_inv hk D ε δ prevLevel u).symm ▸
    shortTimeExit2D_invShortTimeExit2D hD hε hδ (prev_add_log_pos hk hprev hu)
theorem shortTimeExit3D_recursiveTimeStep3D {n k : ℕ} (hk : k < n) {D a δ prevLevel u : ℝ}
    (hD : 0 < D) (ha : 0 < a) (hδ : 0 < δ) (hprev : 0 ≤ prevLevel) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hmax : prevLevel + Real.log (1 / u) / ((n - k : ℕ) : ℝ) ≤ exitMax3D a δ) :
    shortTimeExit3D D a δ (recursiveTimeStep3D n k D a δ prevLevel u) =
      prevLevel + Real.log (1 / u) / ((n - k : ℕ) : ℝ) :=
  (recursiveTimeStep3D_eq_inv hk D a δ prevLevel u).symm ▸
    shortTimeExit3D_invShortTimeExit3D hD ha hδ (prev_add_log_pos hk hprev hu) hmax

private lemma recursiveExitLevel_mono {n : ℕ} {u : ℕ → ℝ} {j k : ℕ} (hjk : j ≤ k)
    (hu : ∀ m < k, u m ∈ Ioo 0 1) : recursiveExitLevel n u j ≤ recursiveExitLevel n u k := by
  induction hjk with | refl => rfl | @step m _ ih =>
    rw [recursiveExitLevel_succ]; exact (ih fun r hr ↦ hu r (by omega)).trans
      (le_add_of_nonneg_right (div_nonneg (log_one_div_pos (hu m (by omega))).le (by positivity)))
private lemma algo2_exit_inv {n k : ℕ} (hkn : k ≤ n) {E I : ℝ → ℝ} {S : ℕ → ℝ → ℝ → ℝ}
    {A : ℕ → ℝ} {u : ℕ → ℝ} (t : Set ℝ) (hE0 : E 0 = 0) (hA0 : A 0 = 0)
    (hAsucc : ∀ m, A (m + 1) = S m (E (A m)) (u m))
    (hS : ∀ m < n, ∀ prev v, S m prev v = I (prev + Real.log (1 / v) / ((n - m : ℕ) : ℝ)))
    (hEI : ∀ c ∈ t, E (I c) = c) (ht : ∀ {m}, 0 < m → m ≤ k → recursiveExitLevel n u m ∈ t) :
    E (A k) = recursiveExitLevel n u k ∧ (0 < k → A k = I (recursiveExitLevel n u k)) := by
  induction k with
  | zero => exact ⟨by rw [hA0, hE0, recursiveExitLevel_zero], fun h ↦ absurd h (lt_irrefl 0)⟩
  | succ m ih =>
    have ⟨ihE, _⟩ := ih (by omega) fun hm0 hmk ↦ ht hm0 (hmk.trans (Nat.le_succ m))
    have hA : A (m + 1) = I (recursiveExitLevel n u (m + 1)) := by
      rw [hAsucc, ihE, hS m (by omega) _ _, ← recursiveExitLevel_succ]
    exact ⟨hA ▸ hEI _ (ht (Nat.succ_pos m) le_rfl), fun _ ↦ hA⟩
private lemma algo2_lt_succ_helper {n k : ℕ} (hk : k < n) {I : ℝ → ℝ} {A : ℕ → ℝ} {u : ℕ → ℝ}
    {t : Set ℝ} (hA0 : A 0 = 0)
    (hAI : ∀ {m}, 0 < m → m ≤ k + 1 → A m = I (recursiveExitLevel n u m))
    (hIpos : 0 < I (recursiveExitLevel n u 1)) (hmono : StrictMonoOn I t)
    (ht : ∀ {m}, 0 < m → m ≤ k + 1 → recursiveExitLevel n u m ∈ t)
    (hu : ∀ j ≤ k, u j ∈ Ioo 0 1) : A k < A (k + 1) := by
  cases k with
  | zero => rw [hA0, Nat.zero_add, hAI zero_lt_one le_rfl]; exact hIpos
  | succ m =>
    rw [hAI (Nat.succ_pos m) (Nat.le_succ _), hAI (Nat.succ_pos _) le_rfl]
    exact hmono (ht (Nat.succ_pos m) (Nat.le_succ _)) (ht (Nat.succ_pos _) le_rfl)
      (recursiveExitLevel_lt_succ hk (hu (m + 1) le_rfl))

theorem shortTimeExit1D_algo2Arrival1D {n k : ℕ} (hkn : k ≤ n) {D δ : ℝ} (hD : 0 < D)
    (hδ : 0 < δ) {u : ℕ → ℝ} (hu : ∀ j < k, u j ∈ Ioo 0 1) :
    shortTimeExit1D D δ (algo2Arrival1D n D δ u k) = recursiveExitLevel n u k :=
  (algo2_exit_inv hkn (Ioi 0) (shortTimeExit1D_zero D δ) (algo2Arrival1D_zero n D δ u)
    (algo2Arrival1D_succ n D δ u) (fun _ hm ↦ recursiveTimeStep1D_eq_inv hm D δ)
    (fun _ hc ↦ shortTimeExit1D_invShortTimeExit1D hD hδ hc) fun h0 hm ↦
      recursiveExitLevel_pos h0 (hm.trans hkn) fun j hj ↦ hu j (by omega)).1
theorem algo2Arrival1D_eq_invShortTimeExit1D {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) {D δ : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) {u : ℕ → ℝ} (hu : ∀ j < k, u j ∈ Ioo 0 1) :
    algo2Arrival1D n D δ u k = invShortTimeExit1D D δ (recursiveExitLevel n u k) :=
  (algo2_exit_inv hkn (Ioi 0) (shortTimeExit1D_zero D δ) (algo2Arrival1D_zero n D δ u)
    (algo2Arrival1D_succ n D δ u) (fun _ hm ↦ recursiveTimeStep1D_eq_inv hm D δ)
    (fun _ hc ↦ shortTimeExit1D_invShortTimeExit1D hD hδ hc) fun h0 hm ↦
      recursiveExitLevel_pos h0 (hm.trans hkn) fun j hj ↦ hu j (by omega)).2 hk0
theorem algo2Arrival1D_lt_succ {n k : ℕ} (hk : k < n) {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    {u : ℕ → ℝ} (hu : ∀ j ≤ k, u j ∈ Ioo 0 1) :
    algo2Arrival1D n D δ u k < algo2Arrival1D n D δ u (k + 1) :=
  algo2_lt_succ_helper hk (algo2Arrival1D_zero n D δ u) (fun h0 hm ↦
    algo2Arrival1D_eq_invShortTimeExit1D h0 (hm.trans hk) hD hδ fun j hj ↦ hu j (by omega))
    (invShortTimeExit1D_pos hD hδ (recursiveExitLevel_pos zero_lt_one (by omega) fun j hj ↦
      hu j (by omega))) (strictMonoOn_invShortTimeExit1D hD hδ)
    (fun h0 hm ↦ recursiveExitLevel_pos h0 (hm.trans hk) fun j hj ↦ hu j (by omega)) hu

theorem shortTimeExit2D_algo2Arrival2D {n k : ℕ} (hkn : k ≤ n) {D ε δ : ℝ} (hD : 0 < D)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) {u : ℕ → ℝ} (hu : ∀ j < k, u j ∈ Ioo 0 1) :
    shortTimeExit2D D ε δ (algo2Arrival2D n D ε δ u k) = recursiveExitLevel n u k :=
  (algo2_exit_inv hkn (Ioi 0) (shortTimeExit2D_zero D ε δ) (algo2Arrival2D_zero n D ε δ u)
    (algo2Arrival2D_succ n D ε δ u) (fun _ hm ↦ recursiveTimeStep2D_eq_inv hm D ε δ)
    (fun _ hc ↦ shortTimeExit2D_invShortTimeExit2D hD hε hδ hc) fun h0 hm ↦
      recursiveExitLevel_pos h0 (hm.trans hkn) fun j hj ↦ hu j (by omega)).1
theorem algo2Arrival2D_eq_invShortTimeExit2D {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) {D ε δ : ℝ}
    (hD : 0 < D) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) {u : ℕ → ℝ} (hu : ∀ j < k, u j ∈ Ioo 0 1) :
    algo2Arrival2D n D ε δ u k = invShortTimeExit2D D ε δ (recursiveExitLevel n u k) :=
  (algo2_exit_inv hkn (Ioi 0) (shortTimeExit2D_zero D ε δ) (algo2Arrival2D_zero n D ε δ u)
    (algo2Arrival2D_succ n D ε δ u) (fun _ hm ↦ recursiveTimeStep2D_eq_inv hm D ε δ)
    (fun _ hc ↦ shortTimeExit2D_invShortTimeExit2D hD hε hδ hc) fun h0 hm ↦
      recursiveExitLevel_pos h0 (hm.trans hkn) fun j hj ↦ hu j (by omega)).2 hk0
theorem algo2Arrival2D_lt_succ {n k : ℕ} (hk : k < n) {D ε δ : ℝ} (hD : 0 < D)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) {u : ℕ → ℝ} (hu : ∀ j ≤ k, u j ∈ Ioo 0 1) :
    algo2Arrival2D n D ε δ u k < algo2Arrival2D n D ε δ u (k + 1) :=
  algo2_lt_succ_helper hk (algo2Arrival2D_zero n D ε δ u) (fun h0 hm ↦
    algo2Arrival2D_eq_invShortTimeExit2D h0 (hm.trans hk) hD hε hδ fun j hj ↦ hu j (by omega))
    (invShortTimeExit2D_pos hD hε hδ (recursiveExitLevel_pos zero_lt_one (by omega) fun j hj ↦
      hu j (by omega))) (strictMonoOn_invShortTimeExit2D hD hε hδ)
    (fun h0 hm ↦ recursiveExitLevel_pos h0 (hm.trans hk) fun j hj ↦ hu j (by omega)) hu

theorem shortTimeExit3D_algo2Arrival3D {n k : ℕ} (hkn : k ≤ n) {D a δ : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hδ : 0 < δ) {u : ℕ → ℝ} (hu : ∀ j < k, u j ∈ Ioo 0 1)
    (hmax : recursiveExitLevel n u k ≤ exitMax3D a δ) :
    shortTimeExit3D D a δ (algo2Arrival3D n D a δ u k) = recursiveExitLevel n u k :=
  (algo2_exit_inv hkn (Ioc 0 (exitMax3D a δ)) (shortTimeExit3D_zero D a δ)
    (algo2Arrival3D_zero n D a δ u) (algo2Arrival3D_succ n D a δ u)
    (fun _ hm ↦ recursiveTimeStep3D_eq_inv hm D a δ)
    (fun _ hc ↦ shortTimeExit3D_invShortTimeExit3D hD ha hδ hc.1 hc.2) fun h0 hm ↦
      ⟨recursiveExitLevel_pos h0 (hm.trans hkn) fun j hj ↦ hu j (by omega),
        (recursiveExitLevel_mono hm hu).trans hmax⟩).1
theorem algo2Arrival3D_eq_invShortTimeExit3D {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) {D a δ : ℝ}
    (hD : 0 < D) (ha : 0 < a) (hδ : 0 < δ) {u : ℕ → ℝ} (hu : ∀ j < k, u j ∈ Ioo 0 1)
    (hmax : recursiveExitLevel n u k ≤ exitMax3D a δ) :
    algo2Arrival3D n D a δ u k = invShortTimeExit3D D a δ (recursiveExitLevel n u k) :=
  (algo2_exit_inv hkn (Ioc 0 (exitMax3D a δ)) (shortTimeExit3D_zero D a δ)
    (algo2Arrival3D_zero n D a δ u) (algo2Arrival3D_succ n D a δ u)
    (fun _ hm ↦ recursiveTimeStep3D_eq_inv hm D a δ)
    (fun _ hc ↦ shortTimeExit3D_invShortTimeExit3D hD ha hδ hc.1 hc.2) fun h0 hm ↦
      ⟨recursiveExitLevel_pos h0 (hm.trans hkn) fun j hj ↦ hu j (by omega),
        (recursiveExitLevel_mono hm hu).trans hmax⟩).2 hk0
theorem algo2Arrival3D_mem_Ioc {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) {D a δ : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hδ : 0 < δ) {u : ℕ → ℝ} (hu : ∀ j < k, u j ∈ Ioo 0 1)
    (hmax : recursiveExitLevel n u k ≤ exitMax3D a δ) :
    algo2Arrival3D n D a δ u k ∈ Ioc 0 (δ ^ 2 / (2 * D)) :=
  (algo2Arrival3D_eq_invShortTimeExit3D hk0 hkn hD ha hδ hu hmax).symm ▸
    invShortTimeExit3D_mem_Ioc hD ha hδ (recursiveExitLevel_pos hk0 hkn hu) hmax
theorem algo2Arrival3D_lt_succ {n k : ℕ} (hk : k < n) {D a δ : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hδ : 0 < δ) {u : ℕ → ℝ} (hu : ∀ j ≤ k, u j ∈ Ioo 0 1)
    (hmax : recursiveExitLevel n u (k + 1) ≤ exitMax3D a δ) :
    algo2Arrival3D n D a δ u k < algo2Arrival3D n D a δ u (k + 1) :=
  have hmaxm : ∀ {m}, m ≤ k + 1 → recursiveExitLevel n u m ≤ exitMax3D a δ := fun hm ↦
    (recursiveExitLevel_mono hm fun j hj ↦ hu j (by omega)).trans hmax
  algo2_lt_succ_helper hk (algo2Arrival3D_zero n D a δ u) (fun h0 hm ↦
    algo2Arrival3D_eq_invShortTimeExit3D h0 (hm.trans hk) hD ha hδ (fun j hj ↦ hu j (by omega))
      (hmaxm hm)) (invShortTimeExit3D_pos hD ha hδ (recursiveExitLevel_pos zero_lt_one (by omega)
      fun j hj ↦ hu j (by omega)) (hmaxm (by omega))) (strictMonoOn_invShortTimeExit3D hD ha hδ)
    (fun h0 hm ↦ ⟨recursiveExitLevel_pos h0 (hm.trans hk) fun j hj ↦ hu j (by omega), hmaxm hm⟩)
    hu

/-- Probability distribution on `ℝ` induced by 1D short-time survival `exp (-shortTimeExit1D)`. -/
def shortTimeSurvivalLaw1D (D δ : ℝ) : Measure ℝ :=
  (uniformMeasure 0 1).map (fun u ↦ invShortTimeExit1D D δ (Real.log (1 / (1 - u))))
theorem shortTimeSurvivalLaw1D_def (D δ : ℝ) : shortTimeSurvivalLaw1D D δ =
    (uniformMeasure 0 1).map (fun u ↦ invShortTimeExit1D D δ (Real.log (1 / (1 - u)))) := (rfl)
@[simp] theorem shortTimeSurvivalLaw1D_apply (D δ : ℝ) (s : Set ℝ) :
    shortTimeSurvivalLaw1D D δ s =
      (uniformMeasure 0 1).map (fun u ↦ invShortTimeExit1D D δ (Real.log (1 / (1 - u)))) s := (rfl)
/-- Probability distribution on `ℝ` induced by 2D short-time survival `exp (-shortTimeExit2D)`. -/
def shortTimeSurvivalLaw2D (D ε δ : ℝ) : Measure ℝ :=
  (uniformMeasure 0 1).map (fun u ↦ invShortTimeExit2D D ε δ (Real.log (1 / (1 - u))))
theorem shortTimeSurvivalLaw2D_def (D ε δ : ℝ) : shortTimeSurvivalLaw2D D ε δ =
    (uniformMeasure 0 1).map (fun u ↦ invShortTimeExit2D D ε δ (Real.log (1 / (1 - u)))) := (rfl)
@[simp] theorem shortTimeSurvivalLaw2D_apply (D ε δ : ℝ) (s : Set ℝ) :
    shortTimeSurvivalLaw2D D ε δ s =
      (uniformMeasure 0 1).map (fun u ↦ invShortTimeExit2D D ε δ (Real.log (1 / (1 - u)))) s :=
  (rfl)

private lemma uniformMeasure_zero_one_eq_restrict :
    uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
private lemma cdf_shortTimeLaw {E I : ℝ → ℝ} (hE0 : ∀ t ≤ 0, E t = 0)
    (hEp : ∀ {t}, 0 < t → 0 < E t) (hEm : StrictMonoOn E (Ici 0)) (hIm : Measurable I)
    (hIp : ∀ {c}, 0 < c → 0 < I c) (hEI : ∀ {c}, 0 < c → E (I c) = c) (t : ℝ) :
    cdf ((uniformMeasure 0 1).map (fun u ↦ I (Real.log (1 / (1 - u))))) t =
      1 - Real.exp (-E t) := by
  let φ : ℝ → ℝ := fun u ↦ I (Real.log (1 / (1 - u)))
  have hφ : Measurable φ := hIm.comp (by fun_prop)
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hφ measurableSet_Iic,
    uniformMeasure_zero_one_eq_restrict, Measure.restrict_apply (hφ measurableSet_Iic)]
  rcases le_or_gt t 0 with ht | ht
  · have he : (φ ⁻¹' Iic t) ∩ Ioo 0 1 = ∅ := eq_empty_of_forall_notMem fun u hu ↦
      (ht.trans_lt (hIp (log_one_div_pos ⟨sub_pos.mpr hu.2.2, sub_lt_self 1 hu.2.1⟩))).not_ge hu.1
    rw [he, measure_empty, ENNReal.toReal_zero, hE0 t ht, neg_zero, Real.exp_zero, sub_self]
  · have hp : 0 < 1 - Real.exp (-E t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hEp ht)))
    have heq : (φ ⁻¹' Iic t) ∩ Ioo 0 1 = Ioc 0 (1 - Real.exp (-E t)) := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc]
      refine ⟨fun ⟨h1, h0, h1'⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hup⟩ ↦ ?_⟩
      · have hc := log_one_div_pos ⟨sub_pos.mpr h1', sub_lt_self 1 h0⟩
        have hE := hEI hc ▸ hEm.monotoneOn (hIp hc).le ht.le h1; rw [one_div, Real.log_inv] at hE
        linarith [(Real.le_log_iff_exp_le (sub_pos.mpr h1')).mp (by linarith : -E t ≤ Real.log _)]
      · have h1' : u < 1 := hup.trans_lt (sub_lt_self 1 (Real.exp_pos _))
        have hc := log_one_div_pos ⟨sub_pos.mpr h1', sub_lt_self 1 h0⟩
        have hle := (Real.le_log_iff_exp_le (sub_pos.mpr h1')).mpr
          (by linarith : Real.exp _ ≤ 1 - u)
        exact ⟨(hEm.le_iff_le (hIp hc).le ht.le).mp
          (by rw [hEI hc, one_div, Real.log_inv]; linarith), h0, h1'⟩
    rw [heq, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hp.le]
private lemma quantile_shortTimeLaw {E I : ℝ → ℝ} (hE0 : ∀ t ≤ 0, E t = 0)
    (hEm : StrictMonoOn E (Ici 0)) (hEI : ∀ {c}, 0 < c → E (I c) = c)
    (hcdf : ∀ t : ℝ, cdf ((uniformMeasure 0 1).map (fun u ↦ I (Real.log (1 / (1 - u))))) t =
      1 - Real.exp (-E t)) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ((uniformMeasure 0 1).map (fun u ↦ I (Real.log (1 / (1 - u))))).quantile y =
      I (Real.log (1 / (1 - y))) :=
  Measure.quantile_eq_of_cdf_eq _ (fun x hx y _ hxy ↦ by
    have hx0 : 0 < x := by
      by_contra! h; have h0 := hcdf x; rw [hE0 x h, neg_zero, Real.exp_zero, sub_self] at h0
      linarith [hx.1]
    rw [hcdf x, hcdf y]
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg (hEm hx0.le (hx0.trans hxy).le hxy))])
    (by rw [hcdf, hEI (log_one_div_pos ⟨sub_pos.mpr hy.2, sub_lt_self 1 hy.1⟩), one_div,
      Real.log_inv, neg_neg, Real.exp_log (sub_pos.mpr hy.2), sub_sub_cancel]) hy

/-- `shortTimeSurvivalLaw1D D δ` is a probability measure for all `D δ : ℝ`. -/
instance isProbabilityMeasure_shortTimeSurvivalLaw1D (D δ : ℝ) :
    IsProbabilityMeasure (shortTimeSurvivalLaw1D D δ) :=
  ⟨by rw [shortTimeSurvivalLaw1D_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩
/-- `shortTimeSurvivalLaw2D D ε δ` is a probability measure for all `D ε δ : ℝ`. -/
instance isProbabilityMeasure_shortTimeSurvivalLaw2D (D ε δ : ℝ) :
    IsProbabilityMeasure (shortTimeSurvivalLaw2D D ε δ) :=
  ⟨by rw [shortTimeSurvivalLaw2D_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem cdf_shortTimeSurvivalLaw1D {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (t : ℝ) :
    cdf (shortTimeSurvivalLaw1D D δ) t = 1 - Real.exp (-shortTimeExit1D D δ t) :=
  cdf_shortTimeLaw (fun _ ↦ shortTimeExit1D_of_nonpos) (shortTimeExit1D_pos hD hδ)
    (strictMonoOn_shortTimeExit1D hD hδ) (measurable_invShortTimeExit1D D δ)
    (invShortTimeExit1D_pos hD hδ) (shortTimeExit1D_invShortTimeExit1D hD hδ) t
theorem cdf_shortTimeSurvivalLaw2D {D ε δ : ℝ} (hD : 0 < D) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (t : ℝ) : cdf (shortTimeSurvivalLaw2D D ε δ) t = 1 - Real.exp (-shortTimeExit2D D ε δ t) :=
  cdf_shortTimeLaw (fun _ ↦ shortTimeExit2D_of_nonpos) (shortTimeExit2D_pos hD hε hδ)
    (strictMonoOn_shortTimeExit2D hD hε hδ) (measurable_invShortTimeExit2D D ε δ)
    (invShortTimeExit2D_pos hD hε hδ) (shortTimeExit2D_invShortTimeExit2D hD hε hδ) t
theorem fastestSurvival1D_eq_one_sub_cdf_pow (n : ℕ) {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (t : ℝ) : fastestSurvival1D n D δ t = (1 - cdf (shortTimeSurvivalLaw1D D δ) t) ^ n := by
  rw [cdf_shortTimeSurvivalLaw1D hD hδ t, sub_sub_cancel, ← Real.exp_nat_mul,
    fastestSurvival1D_apply]; congr 1; ring
theorem fastestSurvival2D_eq_one_sub_cdf_pow (n : ℕ) {D ε δ : ℝ} (hD : 0 < D)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) (t : ℝ) :
    fastestSurvival2D n D ε δ t = (1 - cdf (shortTimeSurvivalLaw2D D ε δ) t) ^ n := by
  rw [cdf_shortTimeSurvivalLaw2D hD hε hδ t, sub_sub_cancel, ← Real.exp_nat_mul,
    fastestSurvival2D_apply]; congr 1; ring
theorem quantile_shortTimeSurvivalLaw1D {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    (shortTimeSurvivalLaw1D D δ).quantile y = invShortTimeExit1D D δ (Real.log (1 / (1 - y))) :=
  quantile_shortTimeLaw (fun _ ↦ shortTimeExit1D_of_nonpos) (strictMonoOn_shortTimeExit1D hD hδ)
    (shortTimeExit1D_invShortTimeExit1D hD hδ) (cdf_shortTimeSurvivalLaw1D hD hδ) hy
theorem quantile_shortTimeSurvivalLaw2D {D ε δ : ℝ} (hD : 0 < D) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : (shortTimeSurvivalLaw2D D ε δ).quantile y =
      invShortTimeExit2D D ε δ (Real.log (1 / (1 - y))) :=
  quantile_shortTimeLaw (fun _ ↦ shortTimeExit2D_of_nonpos)
    (strictMonoOn_shortTimeExit2D hD hε hδ) (shortTimeExit2D_invShortTimeExit2D hD hε hδ)
    (cdf_shortTimeSurvivalLaw2D hD hε hδ) hy

private lemma measurable_algo2_helper {E : ℝ → ℝ} (hE : Measurable E)
    {S : ℕ → ℝ → ℝ → ℝ} (hS : ∀ m, Measurable (fun p : ℝ × ℝ ↦ S m p.1 p.2))
    {A : (ℕ → ℝ) → ℕ → ℝ} (hA0 : ∀ u, A u 0 = 0)
    (hAsucc : ∀ u m, A u (m + 1) = S m (E (A u m)) (u m)) (k : ℕ) :
    Measurable (fun u : ℕ → ℝ ↦ A u k) := by
  induction k with | zero => simp [hA0] | succ m ih =>
    rw [show (fun u ↦ A u (m + 1)) = (fun p : ℝ × ℝ ↦ S m p.1 p.2) ∘ fun u ↦ (E (A u m), u m)
      from funext fun u ↦ hAsucc u m]
    exact (hS m).comp ((hE.comp ih).prodMk (measurable_pi_apply m))
@[fun_prop] theorem measurable_algo2Arrival1D (n k : ℕ) (D δ : ℝ) :
    Measurable (fun u : ℕ → ℝ ↦ algo2Arrival1D n D δ u k) :=
  measurable_algo2_helper ((funext (shortTimeExit1D_def D δ)).symm ▸
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const) (fun _ ↦ by
    simp only [recursiveTimeStep1D_apply]; exact mW (by fun_prop))
    (algo2Arrival1D_zero n D δ) (algo2Arrival1D_succ n D δ) k
@[fun_prop] theorem measurable_algo2Arrival2D (n k : ℕ) (D ε δ : ℝ) :
    Measurable (fun u : ℕ → ℝ ↦ algo2Arrival2D n D ε δ u k) :=
  measurable_algo2_helper ((funext (shortTimeExit2D_def D ε δ)).symm ▸
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const) (fun _ ↦ by
    simp only [recursiveTimeStep2D_apply]; exact mW (by fun_prop))
    (algo2Arrival2D_zero n D ε δ) (algo2Arrival2D_succ n D ε δ) k
@[fun_prop] theorem measurable_algo2Arrival3D (n k : ℕ) (D a δ : ℝ) :
    Measurable (fun u : ℕ → ℝ ↦ algo2Arrival3D n D a δ u k) :=
  measurable_algo2_helper ((funext (shortTimeExit3D_def D a δ)).symm ▸
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const) (fun _ ↦ by
    simp only [recursiveTimeStep3D_apply]; exact mWL (by fun_prop))
    (algo2Arrival3D_zero n D a δ) (algo2Arrival3D_succ n D a δ) k
@[fun_prop] theorem measurable_algo2Step1D {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (n k : ℕ)
    (D δ : ℝ) : Measurable (fun uv : (ℕ → ℝ) × (ℕ → ℝ) ↦ algo2Step1D hM p n D δ uv.1 uv.2 k) := by
  simp only [algo2Step1D_apply]; fun_prop
@[fun_prop] theorem measurable_algo2Step2D {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (n k : ℕ)
    (D ε δ : ℝ) :
    Measurable (fun uv : (ℕ → ℝ) × (ℕ → ℝ) ↦ algo2Step2D hM p n D ε δ uv.1 uv.2 k) := by
  simp only [algo2Step2D_apply]; fun_prop
@[fun_prop] theorem measurable_algo2Step3D {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (n k : ℕ)
    (D a δ : ℝ) :
    Measurable (fun uv : (ℕ → ℝ) × (ℕ → ℝ) ↦ algo2Step3D hM p n D a δ uv.1 uv.2 k) := by
  simp only [algo2Step3D_apply]; fun_prop

section Stochastic
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma hasLaw_algo2_helper {μ : Measure ℝ} [IsProbabilityMeasure μ] {I : ℝ → ℝ}
    {A : (ℕ → ℝ) → ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hQ : ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 → μ.quantile y = I (Real.log (1 / (1 - y))))
    (hAI : ∀ {u : ℕ → ℝ} {m : ℕ}, 0 < m → m ≤ n → (∀ j < m, u j ∈ Ioo 0 1) →
      A u m = I (recursiveExitLevel n u m))
    {U : ℕ → Ω → ℝ} (hindep : iIndepFun U P) (hlaw : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) :
    HasLaw (fun ω (j : Fin k) ↦ A (fun m ↦ U m ω) (j.val + 1)) ((Measure.pi fun _ : Fin n ↦ μ).map
      (fun x (j : Fin k) ↦ orderStatistic ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩ x)) P := by
  have hae : ∀ᵐ ω ∂P, ∀ j : Fin k, U j.val ω ∈ Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun j ↦ by
    rw [ae_iff]; change P (U j.val ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable (hlaw j.val).aemeasurable measurableSet_Ioo.compl,
      (hlaw j.val).map_eq, uniformMeasure_zero_one_eq_restrict,
      Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  refine (hasLaw_quantile_one_sub_exactRecursiveSurvival (μ := μ) hkn hindep hlaw).congr
    (hae.mono fun ω hω ↦ funext fun j ↦ ?_)
  have hj := lt_of_lt_of_le j.isLt hkn
  have hmem : ∀ m < j.val + 1, U m ω ∈ Ioo 0 1 := fun m hm ↦ hω ⟨m, lt_of_lt_of_le hm j.isLt⟩
  have hpos := recursiveExitLevel_pos (Nat.succ_pos j.val) hj hmem
  have hex := exactRecursiveSurvival_eq_exp_neg_recursiveExitLevel hj hmem
  dsimp only; rw [hQ (hex ▸ ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)),
    sub_lt_self 1 (Real.exp_pos _)⟩), hex, sub_sub_cancel, one_div, Real.log_inv, Real.log_exp,
    neg_neg, ← hAI (Nat.succ_pos j.val) hj hmem]

theorem hasLaw_algo2Arrival1D_orderStatistics {n k : ℕ} (hkn : k ≤ n) {D δ : ℝ} (hD : 0 < D)
    (hδ : 0 < δ) {U : ℕ → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) :
    HasLaw (fun ω (j : Fin k) ↦ algo2Arrival1D n D δ (fun m ↦ U m ω) (j.val + 1))
      ((Measure.pi fun _ : Fin n ↦ shortTimeSurvivalLaw1D D δ).map
        (fun x (j : Fin k) ↦ orderStatistic ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩ x)) P :=
  hasLaw_algo2_helper hkn (quantile_shortTimeSurvivalLaw1D hD hδ)
    (fun h0 hm ↦ algo2Arrival1D_eq_invShortTimeExit1D h0 hm hD hδ) hindep hlaw
theorem hasLaw_algo2Arrival2D_orderStatistics {n k : ℕ} (hkn : k ≤ n) {D ε δ : ℝ} (hD : 0 < D)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) {U : ℕ → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) :
    HasLaw (fun ω (j : Fin k) ↦ algo2Arrival2D n D ε δ (fun m ↦ U m ω) (j.val + 1))
      ((Measure.pi fun _ : Fin n ↦ shortTimeSurvivalLaw2D D ε δ).map
        (fun x (j : Fin k) ↦ orderStatistic ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩ x)) P :=
  hasLaw_algo2_helper hkn (quantile_shortTimeSurvivalLaw2D hD hε hδ)
    (fun h0 hm ↦ algo2Arrival2D_eq_invShortTimeExit2D h0 hm hD hε hδ) hindep hlaw

private lemma indepFun_algo2_step_helper {n k : ℕ} (hk : k < n) {M : ℕ} (hM : 0 < M)
    {p : Fin M → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) {μ : Measure ℝ}
    {A : (ℕ → ℝ) → ℕ → ℝ} (hAm : Measurable (fun u ↦ A u (k + 1))) {U V : ℕ → Ω → ℝ}
    (hTup : HasLaw (fun ω (j : Fin (k + 1)) ↦ A (fun m ↦ U m ω) (j.val + 1))
      ((Measure.pi fun _ : Fin n ↦ μ).map
        (fun x (j : Fin (k + 1)) ↦ orderStatistic ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ x)) P)
    (hVk : HasLaw (V k) (uniformMeasure 0 1) P) (hindepUV : IndepFun (fun ω m ↦ U m ω) (V k) P) :
    IndepFun (fun ω ↦ A (fun m ↦ U m ω) (k + 1)) (fun ω ↦ selectTargetIndex hM p (V k ω)) P ∧
      HasLaw (fun ω ↦ A (fun m ↦ U m ω) (k + 1))
        ((Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic ⟨k, hk⟩)) P ∧
      (∀ i₀ : Fin M, P.real {ω | selectTargetIndex hM p (V k ω) = i₀} = p i₀) ∧
      (∀ s : Set ℝ, MeasurableSet s → ∀ i₀ : Fin M,
        P.real {ω | A (fun m ↦ U m ω) (k + 1) ∈ s ∧ selectTargetIndex hM p (V k ω) = i₀} =
          ((Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic ⟨k, hk⟩)).real s * p i₀) := by
  let k' : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have hAlaw := (hasLaw_map (measurable_pi_apply k').aemeasurable).fun_comp hTup
  rw [Measure.map_map (measurable_pi_apply k')
    (measurable_pi_iff.mpr fun _ ↦ measurable_orderStatistic _)] at hAlaw
  have hind := hindepUV.comp hAm (measurable_selectTargetIndex hM p)
  have hmarg : ∀ i₀ : Fin M, P.real {ω | selectTargetIndex hM p (V k ω) = i₀} = p i₀ :=
    fun i₀ ↦ measureReal_selectTargetIndex_eq hM hp0 hpsum hVk i₀
  refine ⟨hind, hAlaw, hmarg, fun s hs i₀ ↦ ?_⟩
  rw [show {ω | A (fun m ↦ U m ω) (k + 1) ∈ s ∧ selectTargetIndex hM p (V k ω) = i₀} =
      (((fun u ↦ A u (k + 1)) ∘ fun ω m ↦ U m ω) ⁻¹' s) ∩
        ((selectTargetIndex hM p ∘ V k) ⁻¹' {i₀}) from rfl, measureReal_def,
    hind.measure_inter_preimage_eq_mul s {i₀} hs (MeasurableSet.singleton i₀),
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  change P.real {ω | A (fun m ↦ U m ω) (k + 1) ∈ s} *
    P.real {ω | selectTargetIndex hM p (V k ω) = i₀} = _
  rw [hAlaw.measureReal_eq (p := fun x ↦ x ∈ s) hs, hmarg i₀]; rfl

theorem indepFun_algo2Arrival1D_selectTargetIndex {n k : ℕ} (hk : k < n) {M : ℕ} (hM : 0 < M)
    {p : Fin M → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) {D δ : ℝ} (hD : 0 < D)
    (hδ : 0 < δ) {U V : ℕ → Ω → ℝ} (hindepU : iIndepFun U P)
    (hlawU : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) (hVk : HasLaw (V k) (uniformMeasure 0 1) P)
    (hindepUV : IndepFun (fun ω m ↦ U m ω) (V k) P) :
    IndepFun (fun ω ↦ algo2Arrival1D n D δ (fun m ↦ U m ω) (k + 1))
      (fun ω ↦ selectTargetIndex hM p (V k ω)) P ∧
      HasLaw (fun ω ↦ algo2Arrival1D n D δ (fun m ↦ U m ω) (k + 1))
        ((Measure.pi fun _ : Fin n ↦ shortTimeSurvivalLaw1D D δ).map
          (orderStatistic ⟨k, hk⟩)) P ∧
      (∀ i₀ : Fin M, P.real {ω | selectTargetIndex hM p (V k ω) = i₀} = p i₀) ∧
      (∀ A : Set ℝ, MeasurableSet A → ∀ i₀ : Fin M, P.real {ω | algo2Arrival1D n D δ
        (fun m ↦ U m ω) (k + 1) ∈ A ∧ selectTargetIndex hM p (V k ω) = i₀} = ((Measure.pi fun _ :
          Fin n ↦ shortTimeSurvivalLaw1D D δ).map (orderStatistic ⟨k, hk⟩)).real A * p i₀) :=
  indepFun_algo2_step_helper hk hM hp0 hpsum (measurable_algo2Arrival1D n (k + 1) D δ)
    (hasLaw_algo2Arrival1D_orderStatistics hk hD hδ hindepU hlawU) hVk hindepUV

theorem indepFun_algo2Arrival2D_selectTargetIndex {n k : ℕ} (hk : k < n) {M : ℕ} (hM : 0 < M)
    {p : Fin M → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) {D ε δ : ℝ} (hD : 0 < D)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) {U V : ℕ → Ω → ℝ} (hindepU : iIndepFun U P)
    (hlawU : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) (hVk : HasLaw (V k) (uniformMeasure 0 1) P)
    (hindepUV : IndepFun (fun ω m ↦ U m ω) (V k) P) :
    IndepFun (fun ω ↦ algo2Arrival2D n D ε δ (fun m ↦ U m ω) (k + 1))
      (fun ω ↦ selectTargetIndex hM p (V k ω)) P ∧
      HasLaw (fun ω ↦ algo2Arrival2D n D ε δ (fun m ↦ U m ω) (k + 1))
        ((Measure.pi fun _ : Fin n ↦ shortTimeSurvivalLaw2D D ε δ).map
          (orderStatistic ⟨k, hk⟩)) P ∧
      (∀ i₀ : Fin M, P.real {ω | selectTargetIndex hM p (V k ω) = i₀} = p i₀) ∧
      (∀ A : Set ℝ, MeasurableSet A → ∀ i₀ : Fin M, P.real {ω | algo2Arrival2D n D ε δ
        (fun m ↦ U m ω) (k + 1) ∈ A ∧ selectTargetIndex hM p (V k ω) = i₀} = ((Measure.pi fun _ :
          Fin n ↦ shortTimeSurvivalLaw2D D ε δ).map (orderStatistic ⟨k, hk⟩)).real A * p i₀) :=
  indepFun_algo2_step_helper hk hM hp0 hpsum (measurable_algo2Arrival2D n (k + 1) D ε δ)
    (hasLaw_algo2Arrival2D_orderStatistics hk hD hε hδ hindepU hlawU) hVk hindepUV
end Stochastic

/-! ### 3. Large-$n$ Logarithmic Scaling (Section 5.3 & Discussion) -/

private lemma tendsto_inv_lambertW_div_log {D δ a c : ℝ} (hD : 0 < D) (hδ : 0 < δ) (ha : 0 < a)
    (hc : 0 < c) {p : ℕ} (hp : 0 < p) (hap : a * (p : ℝ) = 4) :
    Tendsto (fun n : ℕ ↦ (δ ^ 2 / (a * D * lambertW (c * (n : ℝ) ^ p))) /
      (δ ^ 2 / (4 * D * Real.log n))) atTop (𝓝 1) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hX : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ p) atTop atTop :=
    ((tendsto_pow_atTop hp.ne').comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (c * (n : ℝ) ^ p) / ((p : ℝ) * Real.log n))
      atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ Real.log c / ((p : ℝ) * Real.log n) + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop ((Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hpR)).add tendsto_const_nhds
    rw [zero_add] at hdiv; refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    rw [Real.log_mul hc.ne' (pow_ne_zero p (zero_lt_one.trans hn1).ne'), Real.log_pow]
    field_simp [hpR.ne', (Real.log_pos hn1).ne']
  have hW := ((Real.tendsto_lambertW_div_log_atTop.comp hX).mul hlog).inv₀ (by norm_num)
  rw [mul_one, inv_one] at hW; refine hW.congr' ?_
  filter_upwards [hX.eventually (Ioi_mem_atTop 1), eventually_ge_atTop 2] with n hx hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hWn := (Real.lambertW_pos (zero_lt_one.trans hx)).ne'
  dsimp only [Function.comp_apply]; rw [← hap]
  field_simp [hD.ne', hδ.ne', ha.ne', hpR.ne', (Real.log_pos hx).ne', (Real.log_pos hn1).ne', hWn]

theorem tendsto_invFastestSurvival1D_div_log {D δ u : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (hu : u ∈ Ioo (0 : ℝ) 1) : Tendsto (fun n : ℕ ↦
      invFastestSurvival1D n D δ u / (δ ^ 2 / (4 * D * Real.log n))) atTop (𝓝 1) := by
  have hlog_ne : Real.log u ≠ 0 := (Real.log_neg hu.1 hu.2).ne
  refine (tendsto_inv_lambertW_div_log hD hδ two_pos (by positivity :
    0 < 2 / (Real.pi * (Real.log u) ^ 2)) two_pos (by norm_num)).congr fun n ↦ ?_
  rw [invFastestSurvival1D_apply]; congr 4; ring
theorem tendsto_invFastestSurvival2D_div_log {D ε δ u : ℝ} (hD : 0 < D) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (hu : u ∈ Ioo (0 : ℝ) 1) : Tendsto (fun n : ℕ ↦
      invFastestSurvival2D n D ε δ u / (δ ^ 2 / (4 * D * Real.log n))) atTop (𝓝 1) := by
  have hlog_ε := log_one_div_pos hε; have hlog_u := log_one_div_pos hu
  refine (tendsto_inv_lambertW_div_log hD hδ (by norm_num : (0 : ℝ) < 4) (by positivity :
    0 < Real.sqrt 2 * Real.pi / (8 * Real.log (1 / ε) * Real.log (1 / u))) one_pos
    (by norm_num)).congr fun n ↦ ?_
  rw [invFastestSurvival2D_apply, pow_one]; congr 4; ring
theorem tendsto_invFastestSurvival3D_div_log {D a δ u : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hδ : 0 < δ) (hu : u ∈ Ioo (0 : ℝ) 1) : Tendsto (fun n : ℕ ↦
      invFastestSurvival3D n D a δ u / (δ ^ 2 / (4 * D * Real.log n))) atTop (𝓝 1) := by
  have hlog_u := log_one_div_pos hu
  let c : ℝ := Real.sqrt Real.pi * δ ^ 2 * Real.log (1 / u) / (2 * a ^ 2)
  have hc : 0 < c := by positivity
  let b : ℕ → ℝ := fun n ↦ c / (n : ℝ)
  have hb : Tendsto b atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      eventually_ge_atTop 1 |>.mono fun n hn ↦ div_pos hc (Nat.cast_pos.mpr hn)⟩
  have hlog : Tendsto (fun n : ℕ ↦ -Real.log (b n) / Real.log n) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - Real.log c / Real.log n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    rw [sub_zero] at hsub; refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    rw [show b n = c / n from rfl, Real.log_div hc.ne' (zero_lt_one.trans hn1).ne']
    field_simp [(Real.log_pos hn1).ne']; ring
  have hmul :=
    (tendsto_neg_half_mul_lambertWLower_neg_two_mul_sq_div_neg_log.comp hb).mul hlog
  rw [mul_one] at hmul; have hinv := hmul.inv₀ one_ne_zero; rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [hb.eventually (Ioo_mem_nhdsGT one_pos), eventually_ge_atTop 2,
    hmul.eventually_ne one_ne_zero] with n hb1 hn hne
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hLb : Real.log (b n) ≠ 0 := (Real.log_neg hb1.1 hb1.2).ne
  have hWn : lambertWLower (-2 * (b n) ^ 2) ≠ 0 := fun hz ↦ by
    dsimp only [Function.comp_apply] at hne; rw [hz, mul_zero, zero_div, zero_mul] at hne
    exact hne rfl
  have heq : -(Real.pi * δ ^ 4 * (Real.log (1 / u)) ^ 2 / (2 * (n : ℝ) ^ 2 * a ^ 4)) =
      -2 * (b n) ^ 2 := by
    dsimp [b, c]; rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    field_simp [ha.ne', (zero_lt_one.trans hn1).ne']
  dsimp only [Function.comp_apply]; rw [invFastestSurvival3D_apply, heq]
  field_simp [hD.ne', hδ.ne', (Real.log_pos hn1).ne', hWn, hLb]; ring

/-! ### 4. Source Discrepancies in §3.2 (Lines 411, 415, 419) -/

/-- Exact Lambert $W_0$ inversion of `Δ = (π y)^{-1/2} exp (-y)` (correcting eq. 411–419). -/
theorem lambertW_eq_of_one_div_sqrt_pi_mul_exp {y Δ : ℝ} (hy : 0 < y) (hΔ : 0 < Δ)
    (h : Δ = 1 / Real.sqrt (Real.pi * y) * Real.exp (-y)) :
    (2 * y) * Real.exp (2 * y) = 2 / (Real.pi * Δ ^ 2) ∧
      y = (1 / 2) * lambertW (2 / (Real.pi * Δ ^ 2)) := by
  have h1 := (one_div_sqrt_pi_mul_exp_eq_iff hy hΔ).mp h.symm
  exact ⟨h1, by linarith [(mul_exp_eq_iff_eq_lambertW_of_nonneg (by positivity)).mp h1]⟩

/-- Concrete counterexample refuting equations (411), (415), and (419) in §3.2. -/
theorem erratum_eq_411_419_counterexample :
    let y : ℝ := 1; let Δ : ℝ := Real.exp (-1) / Real.sqrt Real.pi
    let δ : ℝ := 2; let D : ℝ := 1; let u : ℝ := Real.exp (-Δ)
    let t₄₁₉ : ℝ := δ ^ 2 / (4 * D * lambertW (1 / (Real.pi * Δ ^ 2)))
    0 < y ∧ 0 < Δ ∧ u ∈ Ioo (0 : ℝ) 1 ∧ 0 < t₄₁₉ ∧
      Δ = 1 / Real.sqrt (Real.pi * y) * Real.exp (-y) ∧ y * Real.exp y ≠ 1 / (Real.pi * Δ ^ 2) ∧
      y ≠ lambertW (1 / (Real.pi * Δ ^ 2)) ∧ shortTimeExit1D D δ t₄₁₉ ≠ Δ ∧
      t₄₁₉ ≠ recursiveTimeStep1D 1 0 D δ 0 u := by
  intro y Δ δ D u t₄₁₉
  have hΔ : 0 < Δ := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos)
  have harg : 1 / (Real.pi * Δ ^ 2) = Real.exp 2 := by
    dsimp [Δ]; rw [div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul, Nat.cast_two]
    field_simp [Real.pi_pos.ne']; rw [← Real.exp_add]; simp
  have hW_pos : 0 < lambertW (1 / (Real.pi * Δ ^ 2)) :=
    Real.lambertW_pos (harg ▸ Real.exp_pos 2)
  have ht_pos : 0 < t₄₁₉ := div_pos (by norm_num) (by positivity)
  have hne1 : y * Real.exp y ≠ 1 / (Real.pi * Δ ^ 2) := by
    rw [harg]; dsimp [y]; rw [one_mul]; exact (Real.exp_strictMono (by norm_num)).ne
  have hneW : y ≠ lambertW (1 / (Real.pi * Δ ^ 2)) := fun h ↦ hne1 <|
    (Real.lambertW_eq_iff (le_trans (neg_nonpos.mpr (Real.exp_pos _).le) (by positivity))
      (by norm_num : (-1 : ℝ) ≤ y)).mp h.symm
  have hne_t : t₄₁₉ ≠ 1 := fun h ↦ hneW ((div_eq_one_iff_eq hW_pos.ne').mp (by
    dsimp [t₄₁₉, δ, D] at h; rw [show (2 : ℝ) ^ 2 / (4 * 1 * lambertW (1 / (Real.pi * Δ ^ 2))) =
      1 / lambertW (1 / (Real.pi * Δ ^ 2)) by ring] at h; exact h))
  have hinv : invShortTimeExit1D D δ Δ = 1 := by
    rw [invShortTimeExit1D_apply, show 2 / (Real.pi * Δ ^ 2) = 2 * Real.exp 2 by
      linear_combination 2 * harg, Real.lambertW_mul_exp_self (by norm_num)]
    dsimp [δ, D]; norm_num
  have hstep : recursiveTimeStep1D 1 0 D δ 0 u = 1 := by
    rw [recursiveTimeStep1D_eq_inv zero_lt_one]; simpa [u] using hinv
  exact ⟨zero_lt_one, hΔ, ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hΔ)⟩, ht_pos,
    by dsimp [y, Δ]; rw [mul_one, one_div, mul_comm, div_eq_mul_inv], hne1, hneW,
    by rw [ne_eq, shortTimeExit1D_eq_iff (by norm_num : (0 : ℝ) < D) (by norm_num : (0 : ℝ) < δ)
      hΔ ht_pos]; exact hinv ▸ hne_t, hstep.symm ▸ hne_t⟩

end Papers.arxiv_2605_25295
