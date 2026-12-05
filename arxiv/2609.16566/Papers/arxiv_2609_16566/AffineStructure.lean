module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.CompletionTime
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Uniform Affine PGF Structure and Smooth Affine-Ratio Recursion

This module formalizes uniform affine PGF structure (`Definition 2.4`), normalization coefficient
matching (`Proposition 2.5`), and the general smooth affine-ratio derivative recursion and
`(k - 1)`-jet invariance (`Lemma 2.7`) under standard Lean axioms (`arXiv:2609.16566`, §2.2).

## Main declarations

* `Papers.arxiv_2609_16566.affineLinearShift`, `affineNum`, `affineDen`, `affineRatio`,
  `affineDrpDelta` — affine generating-function ratio and numerator-denominator jet difference.
* `Papers.arxiv_2609_16566.HasUniformAffinePGF`,
  `hasUniformAffinePGF_memorylessCompletionLaw`, `affinePGF_coeff_match_at_one` — Definition 2.4
  and Proposition 2.5.
* `Papers.arxiv_2609_16566.iteratedDeriv_affineRatio_recursion`,
  `affineDrpDelta_eq_of_jet_eq`, `iteratedDeriv_affineRatio_eq_of_jet_eq` — Lemma 2.7.

## Source correspondence

* `arXiv:2609.16566`, §2.2 Definition 2.4,
  Proposition 2.5, Lemma 2.7.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Uniform Affine PGF Structure, Coefficient Matching, and Smooth Affine-Ratio Recursion -/

/-- Linear shift `u(z) = u₀ + κ * (z - z₀)` appearing in affine generating-function ratios. -/
def affineLinearShift (u₀ κ z₀ z : ℝ) : ℝ :=
  u₀ + κ * (z - z₀)

/-- Unapplied defining equation for `affineLinearShift`. -/
theorem affineLinearShift_def :
    affineLinearShift = fun u₀ κ z₀ z : ℝ ↦ u₀ + κ * (z - z₀) := by
  rfl

@[simp]
theorem affineLinearShift_apply (u₀ κ z₀ z : ℝ) :
    affineLinearShift u₀ κ z₀ z = u₀ + κ * (z - z₀) := by
  rfl

/-- Numerator `N(z) = a(z) * h(u₀ + κ * (z - z₀)) + b(z)` of an affine ratio. -/
def affineNum (a b h : ℝ → ℝ) (u₀ κ z₀ z : ℝ) : ℝ :=
  a z * h (u₀ + κ * (z - z₀)) + b z

/-- Unapplied defining equation for `affineNum`. -/
theorem affineNum_def :
    affineNum = fun (a b h : ℝ → ℝ) (u₀ κ z₀ z : ℝ) ↦ a z * h (u₀ + κ * (z - z₀)) + b z := by
  rfl

@[simp]
theorem affineNum_apply (a b h : ℝ → ℝ) (u₀ κ z₀ z : ℝ) :
    affineNum a b h u₀ κ z₀ z = a z * h (u₀ + κ * (z - z₀)) + b z := by
  rfl

/-- Denominator `D(z) = c(z) * h(u₀ + κ * (z - z₀)) + d(z)` of an affine ratio. -/
def affineDen (c d h : ℝ → ℝ) (u₀ κ z₀ z : ℝ) : ℝ :=
  c z * h (u₀ + κ * (z - z₀)) + d z

/-- Unapplied defining equation for `affineDen`. -/
theorem affineDen_def :
    affineDen = fun (c d h : ℝ → ℝ) (u₀ κ z₀ z : ℝ) ↦ c z * h (u₀ + κ * (z - z₀)) + d z := by
  rfl

@[simp]
theorem affineDen_apply (c d h : ℝ → ℝ) (u₀ κ z₀ z : ℝ) :
    affineDen c d h u₀ κ z₀ z = c z * h (u₀ + κ * (z - z₀)) + d z := by
  rfl

/-- Affine-ratio functional `R(z) = N(z) / D(z)`. -/
def affineRatio (a b c d h : ℝ → ℝ) (u₀ κ z₀ z : ℝ) : ℝ :=
  affineNum a b h u₀ κ z₀ z / affineDen c d h u₀ κ z₀ z

/-- Unapplied defining equation for `affineRatio`. -/
theorem affineRatio_def :
    affineRatio = fun (a b c d h : ℝ → ℝ) (u₀ κ z₀ z : ℝ) ↦
      affineNum a b h u₀ κ z₀ z / affineDen c d h u₀ κ z₀ z := by
  rfl

@[simp]
theorem affineRatio_apply (a b c d h : ℝ → ℝ) (u₀ κ z₀ z : ℝ) :
    affineRatio a b c d h u₀ κ z₀ z =
      (a z * h (u₀ + κ * (z - z₀)) + b z) / (c z * h (u₀ + κ * (z - z₀)) + d z) := by
  rfl

/-- Derivative difference `Δ_k = N^{(k)}(z₀) - D^{(k)}(z₀)` of an affine ratio at `z₀`. -/
def affineDrpDelta (a b c d h : ℝ → ℝ) (u₀ κ z₀ : ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k (affineNum a b h u₀ κ z₀) z₀ - iteratedDeriv k (affineDen c d h u₀ κ z₀) z₀

/-- Unapplied defining equation for `affineDrpDelta`. -/
theorem affineDrpDelta_def :
    affineDrpDelta = fun (a b c d h : ℝ → ℝ) (u₀ κ z₀ : ℝ) (k : ℕ) ↦
      iteratedDeriv k (affineNum a b h u₀ κ z₀) z₀ -
        iteratedDeriv k (affineDen c d h u₀ κ z₀) z₀ := by
  rfl

@[simp]
theorem affineDrpDelta_apply (a b c d h : ℝ → ℝ) (u₀ κ z₀ : ℝ) (k : ℕ) :
    affineDrpDelta a b c d h u₀ κ z₀ k =
      iteratedDeriv k (affineNum a b h u₀ κ z₀) z₀ -
        iteratedDeriv k (affineDen c d h u₀ κ z₀) z₀ := by
  rfl

/-- Definition 2.4: a completion-law operator
`M : Measure ℕ → Measure ℕ` has *uniform affine PGF structure* if there exist functions
`a, b, c, d` analytic in a neighborhood of `1` (with `a` and `c` not identically zero near `1`)
and linear shift parameters `u₀ ∈ (0, 1)` and `κ : ℝ` such that for every positive-integer
probability law `π`, `c 1 * g(u₀) + d 1 ≠ 0` and `G_{M π}` agrees in a neighborhood of `1` with
`(a w * g(u₀ + κ * (w - 1)) + b w) / (c w * g(u₀ + κ * (w - 1)) + d w)`. -/
def HasUniformAffinePGF (M : Measure ℕ → Measure ℕ) : Prop :=
  ∃ (a b c d : ℝ → ℝ) (u₀ κ : ℝ),
    u₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
    AnalyticAt ℝ a 1 ∧ AnalyticAt ℝ b 1 ∧ AnalyticAt ℝ c 1 ∧ AnalyticAt ℝ d 1 ∧
    ¬ (a =ᶠ[𝓝 1] 0) ∧ ¬ (c =ᶠ[𝓝 1] 0) ∧
    ∀ π : Measure ℕ, IsProbabilityMeasure π → π {0} = 0 →
      c 1 * pgf id π u₀ + d 1 ≠ 0 ∧
      pgf id (M π) =ᶠ[𝓝 1] affineRatio a b c d (pgf id π) u₀ κ 1

/-- Unapplied defining equation for `HasUniformAffinePGF`. -/
theorem hasUniformAffinePGF_def :
    HasUniformAffinePGF = fun M : Measure ℕ → Measure ℕ ↦
      ∃ (a b c d : ℝ → ℝ) (u₀ κ : ℝ),
        u₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
        AnalyticAt ℝ a 1 ∧ AnalyticAt ℝ b 1 ∧ AnalyticAt ℝ c 1 ∧ AnalyticAt ℝ d 1 ∧
        ¬ (a =ᶠ[𝓝 1] 0) ∧ ¬ (c =ᶠ[𝓝 1] 0) ∧
        ∀ π : Measure ℕ, IsProbabilityMeasure π → π {0} = 0 →
          c 1 * pgf id π u₀ + d 1 ≠ 0 ∧
          pgf id (M π) =ᶠ[𝓝 1] affineRatio a b c d (pgf id π) u₀ κ 1 := by
  rfl

@[simp]
theorem hasUniformAffinePGF_iff (M : Measure ℕ → Measure ℕ) :
    HasUniformAffinePGF M ↔
      ∃ (a b c d : ℝ → ℝ) (u₀ κ : ℝ),
        u₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
        AnalyticAt ℝ a 1 ∧ AnalyticAt ℝ b 1 ∧ AnalyticAt ℝ c 1 ∧ AnalyticAt ℝ d 1 ∧
        ¬ (a =ᶠ[𝓝 1] 0) ∧ ¬ (c =ᶠ[𝓝 1] 0) ∧
        ∀ π : Measure ℕ, IsProbabilityMeasure π → π {0} = 0 →
          c 1 * pgf id π u₀ + d 1 ≠ 0 ∧
          pgf id (M π) =ᶠ[𝓝 1] affineRatio a b c d (pgf id π) u₀ κ 1 := by
  rfl

/-- Proposition 2.5: `memorylessCompletionLaw`
exhibits uniform affine PGF structure with `a(w) = 1 - w * (1 - q)`, `b(w) = 0`, `c(w) = q * w`,
`d(w) = 1 - w`, `u₀ = 1 - q`, `κ = 1 - q`, and normalization coefficient equality
`a(1) = q = c(1)`. -/
theorem hasUniformAffinePGF_memorylessCompletionLaw {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasUniformAffinePGF (fun π ↦ memorylessCompletionLaw π q) ∧
    ((fun w : ℝ ↦ 1 - w * (1 - q)) 1 = q ∧ (fun w : ℝ ↦ q * w) 1 = q) := by
  refine ⟨⟨fun w ↦ 1 - w * (1 - q), fun _ ↦ 0, fun w ↦ q * w, fun w ↦ 1 - w,
    1 - q, 1 - q, ⟨by linarith [hq.2], by linarith [hq.1]⟩,
    analyticAt_const.sub (analyticAt_id.mul analyticAt_const),
    analyticAt_const,
    analyticAt_const.mul analyticAt_id,
    analyticAt_const.sub analyticAt_id, ?_, ?_, ?_⟩, ⟨by ring, by ring⟩⟩
  · intro ha
    have h1 : (1 : ℝ) - 1 * (1 - q) = 0 := ha.eq_of_nhds
    linarith [hq.1]
  · intro hc
    have h1 : q * (1 : ℝ) = 0 := hc.eq_of_nhds
    linarith [hq.1]
  · intro π hπ hπ0
    have hp : 0 < memSuccessProb π q := memSuccessProb_pos hπ0 hq
    obtain ⟨r₀, hr₀_gt, _, hr₀⟩ := exists_radius_pgf_memorylessCompletionLaw hπ0 hq
    refine ⟨?_, ?_⟩
    · rw [← memSuccessProb_apply]; nlinarith [hq.1, hp]
    · filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds
        (show |(1 : ℝ)| < r₀ by simpa using hr₀_gt)] with w hw
      rw [(hr₀ w hw).2.2, affineRatio_apply]
      have hu : (1 - q) + (1 - q) * (w - 1) = w * (1 - q) := by ring
      rw [hu]; ring

/-- General normalization coefficient matching (`\label{eq:coeff-match}`, used in Theorem 3.6):
if an affine PGF representation evaluates to `1` at `w = 1` for all Dirac base laws `δ_{n + 1}`,
then `b 1 = d 1` and `a 1 = c 1`. -/
theorem affinePGF_coeff_match_at_one {a b c d : ℝ → ℝ} {u₀ κ : ℝ}
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hnondeg : ∀ n : ℕ, c 1 * pgf id (Measure.dirac (n + 1)) u₀ + d 1 ≠ 0)
    (hnorm : ∀ n : ℕ, affineRatio a b c d (pgf id (Measure.dirac (n + 1))) u₀ κ 1 1 = 1) :
    b 1 = d 1 ∧ a 1 = c 1 := by
  have hpgf_dirac : ∀ n : ℕ, pgf id (Measure.dirac (n + 1)) u₀ = u₀ ^ (n + 1) := fun n ↦ by
    simp [pgf_def]
  have hlin : ∀ n : ℕ, (a 1 - c 1) * u₀ ^ (n + 1) + (b 1 - d 1) = 0 := by
    intro n
    have h1 := hnorm n
    have hden := hnondeg n
    simp only [affineRatio_apply, sub_self, mul_zero, add_zero] at h1
    rw [div_eq_one_iff_eq hden, hpgf_dirac n] at h1
    linarith
  have hbd : b 1 = d 1 := by
    have hlim : Tendsto (fun n : ℕ ↦ (a 1 - c 1) * u₀ ^ (n + 1) + (b 1 - d 1))
        atTop (𝓝 (b 1 - d 1)) := by
      have hp : Tendsto (fun n : ℕ ↦ u₀ ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hu₀.1.le hu₀.2).comp
          (tendsto_add_atTop_nat 1)
      simpa using (hp.const_mul (a 1 - c 1)).add tendsto_const_nhds
    have hzero : Tendsto (fun n : ℕ ↦ (a 1 - c 1) * u₀ ^ (n + 1) + (b 1 - d 1))
        atTop (𝓝 0) := by simp_rw [hlin]; exact tendsto_const_nhds
    linarith [tendsto_nhds_unique hlim hzero]
  refine ⟨hbd, ?_⟩
  have h0 := hlin 0
  rw [hbd, sub_self, add_zero, pow_one, mul_eq_zero] at h0
  rcases h0 with hac | hu0
  · exact sub_eq_zero.mp hac
  · linarith [hu₀.1]

/-- Iterated derivative of composition with a linear shift `z ↦ h(u₀ + κ * (z - z₀))` has no
Faà di Bruno correction terms: `(h ∘ u)^{(j)}(z) = κ ^ j * h^{(j)}(u(z))`. -/
theorem iteratedDeriv_comp_affineLinearShift (h : ℝ → ℝ) (u₀ κ z₀ : ℝ) (j : ℕ) (z : ℝ) :
    iteratedDeriv j (fun w : ℝ ↦ h (u₀ + κ * (w - z₀))) z =
      κ ^ j * iteratedDeriv j h (u₀ + κ * (z - z₀)) := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih]
    let φ : ℝ → ℝ := iteratedDeriv j h
    have hfun : (fun w : ℝ ↦ κ ^ j * iteratedDeriv j h (u₀ + κ * (w - z₀))) =
        fun w : ℝ ↦ κ ^ j * (fun t : ℝ ↦ φ (t + (u₀ - κ * z₀))) (κ * w) := by
      ext w; dsimp [φ]; congr 2; ring
    rw [hfun, deriv_const_mul_field,
      deriv_comp_mul_left (f := fun t : ℝ ↦ φ (t + (u₀ - κ * z₀))),
      deriv_comp_add_const (f := φ)]
    have hpt : κ * z + (u₀ - κ * z₀) = u₀ + κ * (z - z₀) := by ring
    rw [hpt]
    dsimp [φ]
    rw [← iteratedDeriv_succ]
    ring

/-- Evaluation of `(h ∘ u)^{(j)}` at the base point `z₀` equals `κ ^ j * h^{(j)}(u₀)`. -/
@[simp]
theorem iteratedDeriv_comp_affineLinearShift_self (h : ℝ → ℝ) (u₀ κ z₀ : ℝ) (j : ℕ) :
    iteratedDeriv j (fun w : ℝ ↦ h (u₀ + κ * (w - z₀))) z₀ =
      κ ^ j * iteratedDeriv j h u₀ := by
  simpa using iteratedDeriv_comp_affineLinearShift h u₀ κ z₀ j z₀

private lemma contDiffAt_comp_affineLinearShift {h : ℝ → ℝ} {u₀ : ℝ} {k : ℕ}
    (hh : ContDiffAt ℝ k h u₀) (κ z₀ : ℝ) :
    ContDiffAt ℝ k (fun w : ℝ ↦ h (u₀ + κ * (w - z₀))) z₀ := by
  have hu : ContDiffAt ℝ k (fun w : ℝ ↦ u₀ + κ * (w - z₀)) z₀ :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
  have h0 : u₀ + κ * (z₀ - z₀) = u₀ := by ring
  rw [← h0] at hh
  exact hh.comp z₀ hu

/-- Under coefficient matching `a z₀ = c z₀` and `b z₀ = d z₀` with `D(z₀) ≠ 0`, the affine ratio
evaluates to `1` at `z₀`. -/
theorem affineRatio_eval_base {a b c d h : ℝ → ℝ} {u₀ κ z₀ : ℝ}
    (hac : a z₀ = c z₀) (hbd : b z₀ = d z₀)
    (hD0 : affineDen c d h u₀ κ z₀ z₀ ≠ 0) :
    affineRatio a b c d h u₀ κ z₀ z₀ = 1 := by
  have hN : affineNum a b h u₀ κ z₀ z₀ = affineDen c d h u₀ κ z₀ z₀ := by
    simp [hac, hbd]
  rw [affineRatio, hN, div_self hD0]

/-- Lemma 2.7(i): derivative recursion for any smooth affine
ratio `R(z) = (a(z) h(u(z)) + b(z)) / (c(z) h(u(z)) + d(z))` with linear shift
`u(z) = u₀ + κ * (z - z₀)` and normalization matching `a(z₀) = c(z₀)`, `b(z₀) = d(z₀)`. -/
theorem iteratedDeriv_affineRatio_recursion {a b c d h : ℝ → ℝ} {u₀ κ z₀ : ℝ} {k : ℕ}
    (hk : 1 ≤ k)
    (ha : ContDiffAt ℝ k a z₀) (hb : ContDiffAt ℝ k b z₀)
    (hc : ContDiffAt ℝ k c z₀) (hd : ContDiffAt ℝ k d z₀)
    (hh : ContDiffAt ℝ k h u₀)
    (hac : a z₀ = c z₀) (hbd : b z₀ = d z₀)
    (hD0 : affineDen c d h u₀ κ z₀ z₀ ≠ 0) :
    iteratedDeriv k (affineRatio a b c d h u₀ κ z₀) z₀ =
      (1 / affineDen c d h u₀ κ z₀ z₀) *
        (affineDrpDelta a b c d h u₀ κ z₀ k -
          ∑ j ∈ Finset.Icc 1 (k - 1),
            (Nat.choose k j : ℝ) * iteratedDeriv j (affineDen c d h u₀ κ z₀) z₀ *
              iteratedDeriv (k - j) (affineRatio a b c d h u₀ κ z₀) z₀) := by
  have hhu := contDiffAt_comp_affineLinearShift hh κ z₀
  have hN_cd : ContDiffAt ℝ k (affineNum a b h u₀ κ z₀) z₀ := (ha.mul hhu).add hb
  have hD_cd : ContDiffAt ℝ k (affineDen c d h u₀ κ z₀) z₀ := (hc.mul hhu).add hd
  have hR_cd : ContDiffAt ℝ k (affineRatio a b c d h u₀ κ z₀) z₀ := hN_cd.div hD_cd hD0
  have hD_nhds : ∀ᶠ z in 𝓝 z₀, affineDen c d h u₀ κ z₀ z ≠ 0 :=
    hD_cd.continuousAt.eventually_ne hD0
  have hmul_eq : (affineDen c d h u₀ κ z₀ * affineRatio a b c d h u₀ κ z₀) =ᶠ[𝓝 z₀]
      affineNum a b h u₀ κ z₀ := by
    filter_upwards [hD_nhds] with z hz
    simp only [Pi.mul_apply, affineRatio]
    exact mul_div_cancel₀ _ hz
  have hleib := (hmul_eq.iteratedDeriv_eq k).symm.trans (iteratedDeriv_mul hD_cd hR_cd)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsplit : (∑ i ∈ Finset.range (m + 1 + 1),
      ((m + 1).choose i : ℝ) * iteratedDeriv i (affineDen c d h u₀ κ z₀) z₀ *
        iteratedDeriv (m + 1 - i) (affineRatio a b c d h u₀ κ z₀) z₀) =
      affineDen c d h u₀ κ z₀ z₀ * iteratedDeriv (m + 1) (affineRatio a b c d h u₀ κ z₀) z₀ +
      iteratedDeriv (m + 1) (affineDen c d h u₀ κ z₀) z₀ +
      ∑ j ∈ Finset.Icc 1 m,
        ((m + 1).choose j : ℝ) * iteratedDeriv j (affineDen c d h u₀ κ z₀) z₀ *
          iteratedDeriv (m + 1 - j) (affineRatio a b c d h u₀ κ z₀) z₀ := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, iteratedDeriv_zero,
      affineRatio_eval_base hac hbd hD0, Nat.cast_one, mul_one, one_mul, Finset.sum_range_succ',
      Nat.choose_zero_right, Nat.sub_zero, iteratedDeriv_zero, Nat.cast_one, one_mul]
    have hIcc : (∑ x ∈ Finset.range m,
        ((m + 1).choose (x + 1) : ℝ) * iteratedDeriv (x + 1) (affineDen c d h u₀ κ z₀) z₀ *
          iteratedDeriv (m + 1 - (x + 1)) (affineRatio a b c d h u₀ κ z₀) z₀) =
        ∑ j ∈ Finset.Icc 1 m,
          ((m + 1).choose j : ℝ) * iteratedDeriv j (affineDen c d h u₀ κ z₀) z₀ *
            iteratedDeriv (m + 1 - j) (affineRatio a b c d h u₀ κ z₀) z₀ := by
      refine Finset.sum_bij (fun x _ ↦ x + 1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, ?_, by have := Finset.mem_Icc.mp hj; omega⟩) (fun _ _ ↦ rfl)
      · exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩
      · have hj' := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
    rw [hIcc]
    ring
  rw [hsplit] at hleib
  simp only [Nat.add_sub_cancel, affineDrpDelta_apply]
  have hlin_solve : affineDen c d h u₀ κ z₀ z₀ *
      iteratedDeriv (m + 1) (affineRatio a b c d h u₀ κ z₀) z₀ =
      (iteratedDeriv (m + 1) (affineNum a b h u₀ κ z₀) z₀ -
        iteratedDeriv (m + 1) (affineDen c d h u₀ κ z₀) z₀) -
      ∑ j ∈ Finset.Icc 1 m,
        ((m + 1).choose j : ℝ) * iteratedDeriv j (affineDen c d h u₀ κ z₀) z₀ *
          iteratedDeriv (m + 1 - j) (affineRatio a b c d h u₀ κ z₀) z₀ := by
    linarith
  rw [← hlin_solve]
  field_simp [hD0]

/-- Lemma 2.7(ii): under `a z₀ = c z₀`, `Δ_k` depends on `h`
only through `{h(u₀), h'(u₀), ..., h^{(k - 1)}(u₀)}` and never on `h^{(k)}(u₀)`. -/
theorem affineDrpDelta_eq_of_jet_eq {a b c d h₁ h₂ : ℝ → ℝ} {u₀ κ z₀ : ℝ} {k : ℕ}
    (hk : 1 ≤ k)
    (ha : ContDiffAt ℝ k a z₀) (hb : ContDiffAt ℝ k b z₀)
    (hc : ContDiffAt ℝ k c z₀) (hd : ContDiffAt ℝ k d z₀)
    (hh₁ : ContDiffAt ℝ k h₁ u₀) (hh₂ : ContDiffAt ℝ k h₂ u₀)
    (hac : a z₀ = c z₀)
    (hjet : ∀ j < k, iteratedDeriv j h₁ u₀ = iteratedDeriv j h₂ u₀) :
    affineDrpDelta a b c d h₁ u₀ κ z₀ k = affineDrpDelta a b c d h₂ u₀ κ z₀ k := by
  have hcalc : ∀ h : ℝ → ℝ, ContDiffAt ℝ k h u₀ →
      affineDrpDelta a b c d h u₀ κ z₀ k =
        (iteratedDeriv k b z₀ - iteratedDeriv k d z₀) +
        ∑ i ∈ Finset.Icc 1 k, (k.choose i : ℝ) *
          (iteratedDeriv i a z₀ - iteratedDeriv i c z₀) *
          (κ ^ (k - i) * iteratedDeriv (k - i) h u₀) := by
    intro h hh
    have hhu := contDiffAt_comp_affineLinearShift hh κ z₀
    rw [affineDrpDelta_apply, affineNum_def, affineDen_def]
    have hN : iteratedDeriv k (fun z ↦ a z * h (u₀ + κ * (z - z₀)) + b z) z₀ =
        iteratedDeriv k (a * fun z ↦ h (u₀ + κ * (z - z₀))) z₀ + iteratedDeriv k b z₀ :=
      iteratedDeriv_add (ha.mul hhu) hb
    have hD : iteratedDeriv k (fun z ↦ c z * h (u₀ + κ * (z - z₀)) + d z) z₀ =
        iteratedDeriv k (c * fun z ↦ h (u₀ + κ * (z - z₀))) z₀ + iteratedDeriv k d z₀ :=
      iteratedDeriv_add (hc.mul hhu) hd
    rw [hN, hD, iteratedDeriv_mul ha hhu, iteratedDeriv_mul hc hhu]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hIcc : ∀ f : ℕ → ℝ, (∑ i ∈ Finset.range (m + 1 + 1), f i) =
        f 0 + ∑ i ∈ Finset.Icc 1 (m + 1), f i := by
      intro f
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_bij (fun x _ ↦ x + 1)
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr
          (by have := Finset.mem_Icc.mp hi; omega), by have := Finset.mem_Icc.mp hi; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hIcc, hIcc]
    simp only [Nat.choose_zero_right, Nat.sub_zero, iteratedDeriv_zero, Nat.cast_one, one_mul,
      iteratedDeriv_comp_affineLinearShift_self, hac]
    have hsub : (c z₀ * (κ ^ (m + 1) * iteratedDeriv (m + 1) h u₀) +
        ∑ i ∈ Finset.Icc 1 (m + 1),
          ((m + 1).choose i : ℝ) * iteratedDeriv i a z₀ *
            (κ ^ (m + 1 - i) * iteratedDeriv (m + 1 - i) h u₀)) + iteratedDeriv (m + 1) b z₀ -
        (c z₀ * (κ ^ (m + 1) * iteratedDeriv (m + 1) h u₀) +
          ∑ i ∈ Finset.Icc 1 (m + 1),
            ((m + 1).choose i : ℝ) * iteratedDeriv i c z₀ *
              (κ ^ (m + 1 - i) * iteratedDeriv (m + 1 - i) h u₀) +
          iteratedDeriv (m + 1) d z₀) =
        (iteratedDeriv (m + 1) b z₀ - iteratedDeriv (m + 1) d z₀) +
        ((∑ i ∈ Finset.Icc 1 (m + 1),
          ((m + 1).choose i : ℝ) * iteratedDeriv i a z₀ *
            (κ ^ (m + 1 - i) * iteratedDeriv (m + 1 - i) h u₀)) -
        ∑ i ∈ Finset.Icc 1 (m + 1),
          ((m + 1).choose i : ℝ) * iteratedDeriv i c z₀ *
            (κ ^ (m + 1 - i) * iteratedDeriv (m + 1 - i) h u₀)) := by ring
    rw [hsub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hcalc h₁ hh₁, hcalc h₂ hh₂]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlt : k - i < k := by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    omega
  rw [hjet (k - i) hlt]

private lemma iteratedDeriv_affineDen_eq_of_jet_le {c d h₁ h₂ : ℝ → ℝ} {u₀ κ z₀ : ℝ} {j : ℕ}
    (hc : ContDiffAt ℝ j c z₀) (hd : ContDiffAt ℝ j d z₀)
    (hh₁ : ContDiffAt ℝ j h₁ u₀) (hh₂ : ContDiffAt ℝ j h₂ u₀)
    (hjet : ∀ i ≤ j, iteratedDeriv i h₁ u₀ = iteratedDeriv i h₂ u₀) :
    iteratedDeriv j (affineDen c d h₁ u₀ κ z₀) z₀ =
      iteratedDeriv j (affineDen c d h₂ u₀ κ z₀) z₀ := by
  have hhu₁ := contDiffAt_comp_affineLinearShift hh₁ κ z₀
  have hhu₂ := contDiffAt_comp_affineLinearShift hh₂ κ z₀
  have hden₁ : affineDen c d h₁ u₀ κ z₀ =
      (fun x ↦ c x * h₁ (u₀ + κ * (x - z₀))) + d := by ext x; simp
  have hden₂ : affineDen c d h₂ u₀ κ z₀ =
      (fun x ↦ c x * h₂ (u₀ + κ * (x - z₀))) + d := by ext x; simp
  rw [hden₁, hden₂,
    iteratedDeriv_add (hc.mul hhu₁) hd, iteratedDeriv_add (hc.mul hhu₂) hd,
    show (fun x ↦ c x * h₁ (u₀ + κ * (x - z₀))) = c * fun z ↦ h₁ (u₀ + κ * (z - z₀)) from rfl,
    show (fun x ↦ c x * h₂ (u₀ + κ * (x - z₀))) = c * fun z ↦ h₂ (u₀ + κ * (z - z₀)) from rfl,
    iteratedDeriv_mul hc hhu₁, iteratedDeriv_mul hc hhu₂]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [iteratedDeriv_comp_affineLinearShift_self]
  rw [hjet (j - i) (Nat.sub_le j i)]

/-- Lemma 2.7(iii): `(k - 1)`-jet invariance of `R^{(k)}(z₀)` for
every `k ≥ 1`. -/
theorem iteratedDeriv_affineRatio_eq_of_jet_eq {a b c d h₁ h₂ : ℝ → ℝ} {u₀ κ z₀ : ℝ} {k : ℕ}
    (hk : 1 ≤ k)
    (ha : ContDiffAt ℝ k a z₀) (hb : ContDiffAt ℝ k b z₀)
    (hc : ContDiffAt ℝ k c z₀) (hd : ContDiffAt ℝ k d z₀)
    (hh₁ : ContDiffAt ℝ k h₁ u₀) (hh₂ : ContDiffAt ℝ k h₂ u₀)
    (hac : a z₀ = c z₀) (hbd : b z₀ = d z₀)
    (hD0 : affineDen c d h₁ u₀ κ z₀ z₀ ≠ 0)
    (hjet : ∀ j < k, iteratedDeriv j h₁ u₀ = iteratedDeriv j h₂ u₀) :
    iteratedDeriv k (affineRatio a b c d h₁ u₀ κ z₀) z₀ =
      iteratedDeriv k (affineRatio a b c d h₂ u₀ κ z₀) z₀ := by
  have hD0_eq : affineDen c d h₁ u₀ κ z₀ z₀ = affineDen c d h₂ u₀ κ z₀ z₀ := by
    have h0 := hjet 0 (Nat.pos_of_ne_zero (by omega))
    simp only [iteratedDeriv_zero] at h0
    simp [h0]
  have hD0₂ : affineDen c d h₂ u₀ κ z₀ z₀ ≠ 0 := hD0_eq ▸ hD0
  have hall : ∀ m ≤ k, 1 ≤ m →
      iteratedDeriv m (affineRatio a b c d h₁ u₀ κ z₀) z₀ =
        iteratedDeriv m (affineRatio a b c d h₂ u₀ κ z₀) z₀ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmk hm1
      have hle_m : (m : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hmk
      have ha_m := ha.of_le hle_m
      have hb_m := hb.of_le hle_m
      have hc_m := hc.of_le hle_m
      have hd_m := hd.of_le hle_m
      have hh₁_m := hh₁.of_le hle_m
      have hh₂_m := hh₂.of_le hle_m
      rw [iteratedDeriv_affineRatio_recursion hm1 ha_m hb_m hc_m hd_m hh₁_m hac hbd hD0,
        iteratedDeriv_affineRatio_recursion hm1 ha_m hb_m hc_m hd_m hh₂_m hac hbd hD0₂,
        hD0_eq,
        affineDrpDelta_eq_of_jet_eq hm1 ha_m hb_m hc_m hd_m hh₁_m hh₂_m hac
          (fun j hj ↦ hjet j (lt_of_lt_of_le hj hmk))]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm1⟩
      have hjk : (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast (by omega : j ≤ k)
      have hD_j := iteratedDeriv_affineDen_eq_of_jet_le (κ := κ) (hc.of_le hjk) (hd.of_le hjk)
        (hh₁.of_le hjk) (hh₂.of_le hjk) (fun i hi ↦ hjet i (by omega))
      have hR_sub := ih (m - j) (by omega) (by omega) (by omega)
      rw [hD_j, hR_sub]
  exact hall k le_rfl hk

end Papers.arxiv_2609_16566
