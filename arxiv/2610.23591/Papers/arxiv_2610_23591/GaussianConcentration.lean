module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.GaussianVariance
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Full-Measure Gaussian Concentration Event $\mathscr{G}_t$

Formalizes the Gaussian regularity and nonlinearity-size events $\mathscr{G}^{(1)}_{t;\vec M,j}$,
$\mathscr{G}^{(2)}_{t;j}$, $\mathscr{G}_{t;\vec M,k_0}$, and $\mathscr{G}_t$,
Borel measurability `(M1)` in both $\dot{H}^\sigma(\mathbb{T}^d)$ and
$\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$, and Proposition 3.1 (`\label{prop:Gaussian}`:
$\mu_t(\mathscr{G}_t) = 1$ for $t > 0$ and $1 < \lambda < 2$) from Niko Nikov and Leonardo
Tolomeo, *"Gaussian measures under the Navier--Stokes and heat flows are mutually singular"*,
`arXiv:2610.23591`, under standard Lean axioms.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 3 (`\label{subsec:pf prob}`, Proposition `\label{prop:Gaussian}`, lines 634–702),
  Section 5.1 (`\label{eqn:GMk0 defn}`, lines 1071–1077), and Section 5.2 (`\label{item:M1}`,
  line 1207).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Real InnerProductSpace Topology ENNReal

/-! ### 1. Gaussian Events $\mathscr{G}^{(1)}$, $\mathscr{G}^{(2)}$, and $\mathscr{G}_t$ -/

/-- Shell-level Gaussian regularity event $\mathscr{G}^{(1)}_{t;\vec M, j} \subseteq
\dot{H}^\sigma(\mathbb{T}^d)$. -/
def goodSet1 (d : ℕ) (σ s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (lam η₀ η₁ t : ℝ) (M₀ M₁ j : ℕ) : Set (Hdot d σ) :=
  {u |
    Real.exp (lam * t * (j : ℝ)) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 ≤
      (M₀ : ℝ) ^ 2 * (freqShell d j).card * Real.exp ((lam - 2 + η₀) * t * (j : ℝ)) ∧
    Real.exp (lam * t * (j : ℝ)) *
        |lam * (j : ℝ) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 -
          2 * ‖projShell j (Hdot.embed hsσ u)‖ ^ 2 +
          2 * ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) u),
            nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)⟫_ℝ| ≤
      (M₁ : ℝ) ^ 2 * (freqShell d j).card * Real.exp ((lam - 3 / 2 + η₁) * t * (j : ℝ))}

theorem mem_goodSet1_iff {d : ℕ} {σ s : ℝ} {hs : (d : ℝ) / 2 < s} {hsσ : s + 1 ≤ σ}
    {lam η₀ η₁ t : ℝ} {M₀ M₁ j : ℕ} {u : Hdot d σ} :
    u ∈ goodSet1 d σ s hs hsσ lam η₀ η₁ t M₀ M₁ j ↔
      Real.exp (lam * t * (j : ℝ)) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 ≤
        (M₀ : ℝ) ^ 2 * (freqShell d j).card * Real.exp ((lam - 2 + η₀) * t * (j : ℝ)) ∧
      Real.exp (lam * t * (j : ℝ)) *
          |lam * (j : ℝ) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 -
            2 * ‖projShell j (Hdot.embed hsσ u)‖ ^ 2 +
            2 * ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) u),
              nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)⟫_ℝ| ≤
        (M₁ : ℝ) ^ 2 * (freqShell d j).card * Real.exp ((lam - 3 / 2 + η₁) * t * (j : ℝ)) :=
  Iff.rfl

theorem goodSet1_mono {d : ℕ} {σ s : ℝ} {hs : (d : ℝ) / 2 < s} {hsσ : s + 1 ≤ σ}
    {lam η₀ η₁ t : ℝ} {M₀ M₀' M₁ M₁' j : ℕ} (h0 : M₀ ≤ M₀') (h1 : M₁ ≤ M₁') :
    goodSet1 d σ s hs hsσ lam η₀ η₁ t M₀ M₁ j ⊆
      goodSet1 d σ s hs hsσ lam η₀ η₁ t M₀' M₁' j := by
  intro u hu
  refine ⟨hu.1.trans ?_, hu.2.trans ?_⟩ <;> gcongr

theorem mem_goodSet1_zero {d : ℕ} {σ s : ℝ} (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (lam η₀ η₁ t : ℝ) (M₀ M₁ : ℕ) (u : Hdot d σ) :
    u ∈ goodSet1 d σ s hs hsσ lam η₀ η₁ t M₀ M₁ 0 := by
  simp only [mem_goodSet1_iff, projShell_zero_eq_zero, norm_zero, sq, mul_zero, sub_zero,
    inner_zero_left, add_zero, abs_zero, Nat.cast_zero]
  constructor <;> positivity

/-- Shell-level Gaussian nonlinearity lower-bound event $\mathscr{G}^{(2)}_{t; j} \subseteq
\dot{H}^\sigma(\mathbb{T}^d)$. -/
def goodSet2 (d : ℕ) (σ s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (lam η₂ t : ℝ) (j : ℕ) : Set (Hdot d σ) :=
  {u |
    (freqShell d j).card * Real.exp ((lam - 1 - η₂) * t * (j : ℝ)) ≤
      Real.exp (lam * t * (j : ℝ)) *
        ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u))‖ ^ 2}

theorem mem_goodSet2_iff {d : ℕ} {σ s : ℝ} {hs : (d : ℝ) / 2 < s} {hsσ : s + 1 ≤ σ}
    {lam η₂ t : ℝ} {j : ℕ} {u : Hdot d σ} :
    u ∈ goodSet2 d σ s hs hsσ lam η₂ t j ↔
      (freqShell d j).card * Real.exp ((lam - 1 - η₂) * t * (j : ℝ)) ≤
        Real.exp (lam * t * (j : ℝ)) *
          ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u))‖ ^ 2 :=
  Iff.rfl

/-- Parameterized Gaussian event $\mathscr{G}_{t;\vec M, k_0} \subseteq
\dot{H}^\sigma(\mathbb{T}^d)$. -/
def goodSetMk0 (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (lam η₀ η₁ η₂ t : ℝ) (M₀ M₁ k₀ : ℕ) : Set (Hdot d σ) :=
  (⋂ (j : ℕ) (_ : 1 ≤ j), goodSet1 d σ s hs hsσ lam η₀ η₁ t M₀ M₁ j) ∩
    (⋂ (k : ℕ) (_ : k₀ ≤ k), goodSet2 d σ s hs hsσ lam η₂ t (goodShellSeq d hd k))

theorem mem_goodSetMk0_iff {d : ℕ} {hd : 2 ≤ d} {σ s : ℝ} {hs : (d : ℝ) / 2 < s}
    {hsσ : s + 1 ≤ σ} {lam η₀ η₁ η₂ t : ℝ} {M₀ M₁ k₀ : ℕ} {u : Hdot d σ} :
    u ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀ M₁ k₀ ↔
      (∀ j : ℕ, 1 ≤ j → u ∈ goodSet1 d σ s hs hsσ lam η₀ η₁ t M₀ M₁ j) ∧
      (∀ k : ℕ, k₀ ≤ k → u ∈ goodSet2 d σ s hs hsσ lam η₂ t (goodShellSeq d hd k)) := by
  simp [goodSetMk0]

theorem goodSetMk0_mono {d : ℕ} {hd : 2 ≤ d} {σ s : ℝ} {hs : (d : ℝ) / 2 < s}
    {hsσ : s + 1 ≤ σ} {lam η₀ η₁ η₂ t : ℝ} {M₀ M₀' M₁ M₁' k₀ k₀' : ℕ}
    (h0 : M₀ ≤ M₀') (h1 : M₁ ≤ M₁') (hk : k₀ ≤ k₀') :
    goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀ M₁ k₀ ⊆
      goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀' M₁' k₀' := by
  intro u hu
  rw [mem_goodSetMk0_iff] at hu ⊢
  exact ⟨fun j hj ↦ goodSet1_mono h0 h1 (hu.1 j hj), fun k hkk ↦ hu.2 k (hk.trans hkk)⟩

/-- Full Gaussian typicality event $\mathscr{G}_t \subseteq \dot{H}^\sigma(\mathbb{T}^d)$. -/
def goodSet (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (lam η₀ η₁ η₂ t : ℝ) : Set (Hdot d σ) :=
  (⋃ (M₀ : ℕ) (M₁ : ℕ), ⋂ (j : ℕ) (_ : 1 ≤ j), goodSet1 d σ s hs hsσ lam η₀ η₁ t M₀ M₁ j) ∩
    (⋃ k₀ : ℕ, ⋂ (k : ℕ) (_ : k₀ ≤ k), goodSet2 d σ s hs hsσ lam η₂ t (goodShellSeq d hd k))

theorem goodSet_def (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (lam η₀ η₁ η₂ t : ℝ) :
    goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ t =
      (⋃ (M₀ : ℕ) (M₁ : ℕ), ⋂ (j : ℕ) (_ : 1 ≤ j), goodSet1 d σ s hs hsσ lam η₀ η₁ t M₀ M₁ j) ∩
        (⋃ k₀ : ℕ, ⋂ (k : ℕ) (_ : k₀ ≤ k),
          goodSet2 d σ s hs hsσ lam η₂ t (goodShellSeq d hd k)) := by
  rfl

theorem goodSet_eq_iUnion_goodSetMk0 (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s)
    (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ t : ℝ) :
    goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ t =
      ⋃ (M₀ : ℕ) (_ : 1 ≤ M₀) (M₁ : ℕ) (k₀ : ℕ) (_ : 1 ≤ k₀),
        goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀ M₁ k₀ := by
  ext u
  simp only [goodSet, goodSetMk0, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, exists_prop]
  constructor
  · rintro ⟨⟨M₀, M₁, h1⟩, ⟨k₀, h2⟩⟩
    exact ⟨max M₀ 1, le_max_right _ _, M₁, max k₀ 1, le_max_right _ _,
      fun j hj ↦ goodSet1_mono (le_max_left _ _) le_rfl (h1 j hj),
      fun k hk ↦ h2 k ((le_max_left _ _).trans hk)⟩
  · rintro ⟨M₀, _, M₁, k₀, _, h1, h2⟩
    exact ⟨⟨M₀, M₁, h1⟩, ⟨k₀, h2⟩⟩

/-- Distributional image $\mathscr{G}_{t;\vec M, k_0} \subseteq \mathscr{D}'(\mathbb{T}^d)$. -/
def goodSetMk0Dist (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (lam η₀ η₁ η₂ t : ℝ) (M₀ M₁ k₀ : ℕ) : Set (PeriodicVecDist d) :=
  Hdot.toDist '' goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀ M₁ k₀

/-- Distributional image $\mathscr{G}_t \subseteq \mathscr{D}'(\mathbb{T}^d)$. -/
def goodSetDist (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (lam η₀ η₁ η₂ t : ℝ) : Set (PeriodicVecDist d) :=
  Hdot.toDist '' goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ t

@[simp]
theorem toDist_mem_goodSetMk0Dist_iff {d : ℕ} {hd : 2 ≤ d} {σ s : ℝ} {hs : (d : ℝ) / 2 < s}
    {hsσ : s + 1 ≤ σ} {lam η₀ η₁ η₂ t : ℝ} {M₀ M₁ k₀ : ℕ} {u : Hdot d σ} :
    Hdot.toDist u ∈ goodSetMk0Dist d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀ M₁ k₀ ↔
      u ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀ M₁ k₀ :=
  Hdot.toDist_injective.mem_set_image

@[simp]
theorem toDist_mem_goodSetDist_iff {d : ℕ} {hd : 2 ≤ d} {σ s : ℝ} {hs : (d : ℝ) / 2 < s}
    {hsσ : s + 1 ≤ σ} {lam η₀ η₁ η₂ t : ℝ} {u : Hdot d σ} :
    Hdot.toDist u ∈ goodSetDist d hd σ s hs hsσ lam η₀ η₁ η₂ t ↔
      u ∈ goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ t :=
  Hdot.toDist_injective.mem_set_image

theorem goodSetDist_eq_iUnion_goodSetMk0Dist (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ)
    (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ t : ℝ) :
    goodSetDist d hd σ s hs hsσ lam η₀ η₁ η₂ t =
      ⋃ (M₀ : ℕ) (_ : 1 ≤ M₀) (M₁ : ℕ) (k₀ : ℕ) (_ : 1 ≤ k₀),
        goodSetMk0Dist d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀ M₁ k₀ := by
  simp [goodSetDist, goodSetMk0Dist, goodSet_eq_iUnion_goodSetMk0, Set.image_iUnion]

/-! ### 2. Borel Measurability `(M1)` -/

private theorem continuous_goodSet_shellNormSq {d : ℕ} {σ s : ℝ} (hsσ : s ≤ σ) (lam t : ℝ)
    (j : ℕ) :
    Continuous (fun u : Hdot d σ ↦
      Real.exp (lam * t * (j : ℝ)) * ‖projShell j (Hdot.embed hsσ u)‖ ^ 2) :=
  continuous_const.mul
    (((projShell j).continuous.comp (Hdot.embed hsσ).continuous).norm.pow 2)

private theorem continuous_goodSet_derivAbs {d : ℕ} {σ s : ℝ} (hs : (d : ℝ) / 2 < s)
    (hsσ : s + 1 ≤ σ) (lam t : ℝ) (j : ℕ) :
    Continuous (fun u : Hdot d σ ↦
      Real.exp (lam * t * (j : ℝ)) *
        |lam * (j : ℝ) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 -
          2 * ‖projShell j (Hdot.embed hsσ u)‖ ^ 2 +
          2 * ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) u),
            nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)⟫_ℝ|) := by
  have hp : Continuous (fun u : Hdot d σ ↦ projShell j (Hdot.embed (by linarith : s ≤ σ) u)) :=
    (projShell j).continuous.comp (Hdot.embed (by linarith : s ≤ σ)).continuous
  have hp1 : Continuous (fun u : Hdot d σ ↦ projShell j (Hdot.embed hsσ u)) :=
    (projShell j).continuous.comp (Hdot.embed hsσ).continuous
  have hb : Continuous (fun u : Hdot d σ ↦
      nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)) :=
    continuous_nseB_on_sigma hs hsσ
  exact continuous_const.mul (continuous_abs.comp (((continuous_const.mul (hp.norm.pow 2)).sub
    (continuous_const.mul (hp1.norm.pow 2))).add (continuous_const.mul (hp.inner hb))))

private theorem continuous_goodSet_nseBSq {d : ℕ} {σ s : ℝ} (hs : (d : ℝ) / 2 < s)
    (hsσ : s + 1 ≤ σ) (lam t : ℝ) (j : ℕ) :
    Continuous (fun u : Hdot d σ ↦
      Real.exp (lam * t * (j : ℝ)) *
        ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u))‖ ^ 2) :=
  continuous_const.mul
    (((projShell j).continuous.comp (continuous_nseB_on_sigma hs hsσ)).norm.pow 2)

theorem measurableSet_goodSet1 (d : ℕ) (σ s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (lam η₀ η₁ t : ℝ) (M₀ M₁ j : ℕ) :
    MeasurableSet (goodSet1 d σ s hs hsσ lam η₀ η₁ t M₀ M₁ j) :=
  (isClosed_le (continuous_goodSet_shellNormSq (by linarith : s ≤ σ) lam t j)
    continuous_const).measurableSet.inter
    (isClosed_le (continuous_goodSet_derivAbs hs hsσ lam t j) continuous_const).measurableSet

theorem measurableSet_goodSet2 (d : ℕ) (σ s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (lam η₂ t : ℝ) (j : ℕ) :
    MeasurableSet (goodSet2 d σ s hs hsσ lam η₂ t j) :=
  (isClosed_le continuous_const (continuous_goodSet_nseBSq hs hsσ lam t j)).measurableSet

/-- Property `(M1)` on $\dot{H}^\sigma(\mathbb{T}^d)$ for
$\mathscr{G}_{t;\vec M, k_0}$. -/
theorem measurableSet_goodSetMk0 (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s)
    (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ t : ℝ) (M₀ M₁ k₀ : ℕ) :
    MeasurableSet (goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀ M₁ k₀) :=
  (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_goodSet1 d σ s hs hsσ lam η₀ η₁ t M₀ M₁ j).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_goodSet2 d σ s hs hsσ lam η₂ t (goodShellSeq d hd k))

/-- Property `(M1)` on $\dot{H}^\sigma(\mathbb{T}^d)$ for $\mathscr{G}_t$. -/
theorem measurableSet_goodSet (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s)
    (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ t : ℝ) :
    MeasurableSet (goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ t) :=
  (MeasurableSet.iUnion fun M₀ ↦ MeasurableSet.iUnion fun M₁ ↦
    MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_goodSet1 d σ s hs hsσ lam η₀ η₁ t M₀ M₁ j).inter
    (MeasurableSet.iUnion fun _k₀ ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_goodSet2 d σ s hs hsσ lam η₂ t (goodShellSeq d hd k))

/-- Property `(M1)` on $\mathscr{D}'(\mathbb{T}^d)$ for
$\mathscr{G}_{t;\vec M, k_0}$. -/
theorem measurableSet_goodSetMk0Dist (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s)
    (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ t : ℝ) (M₀ M₁ k₀ : ℕ) :
    MeasurableSet (goodSetMk0Dist d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀ M₁ k₀) :=
  Hdot.measurableEmbedding_toDist.measurableSet_image.mpr
    (measurableSet_goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀ M₁ k₀)

/-- Property `(M1)` on $\mathscr{D}'(\mathbb{T}^d)$ for $\mathscr{G}_t$. -/
theorem measurableSet_goodSetDist (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s)
    (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ t : ℝ) :
    MeasurableSet (goodSetDist d hd σ s hs hsσ lam η₀ η₁ η₂ t) :=
  Hdot.measurableEmbedding_toDist.measurableSet_image.mpr
    (measurableSet_goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ t)

/-! ### 3. Full-Measure Gaussian Concentration -/

private theorem tsum_ofReal_le_of_summable {f : ℕ → ℝ} (hnn : ∀ k, 0 ≤ f k)
    (hf : Summable f) : ∑' k : ℕ, ENNReal.ofReal (f k) ≤ ENNReal.ofReal (∑' k : ℕ, f k) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn k]
  exact ENNReal.ofReal_le_ofReal (hf.sum_le_tsum s fun k _ ↦ hnn k)

private theorem tsum_ofReal_ne_top_of_summable {f : ℕ → ℝ} (hnn : ∀ k, 0 ≤ f k)
    (hf : Summable f) : ∑' k : ℕ, ENNReal.ofReal (f k) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tsum_ofReal_le_of_summable hnn hf)

private theorem integrable_and_integral_projShell_embed {d : ℕ} (hd : 1 ≤ d) (α : ℝ)
    {σ s : ℝ} (hsσ : s ≤ σ) (lam : ℝ) {t : ℝ} (ht : 0 < t) {j : ℕ} (hj : 1 ≤ j) :
    let F : Hdot d σ → ℝ :=
      fun u ↦ Real.exp (lam * t * (j : ℝ)) * ‖projShell j (Hdot.embed hsσ u)‖ ^ 2
    Integrable F (heatGaussianMeasureHdot d α σ t ht) ∧
    ∫ u, F u ∂(heatGaussianMeasureHdot d α σ t ht) =
      ((d : ℝ) - 1) * (freqShell d j).card * Real.exp ((lam - 2) * t * (j : ℝ)) *
        (j : ℝ) ^ (s - α) := by
  intro F
  let G : Hdot d s → ℝ := fun v ↦ Real.exp (lam * t * (j : ℝ)) * ‖projShell j v‖ ^ 2
  have hG_cont : Continuous G := continuous_const.mul ((projShell j).continuous.norm.pow 2)
  have hF_eq : F = fun u ↦ G (Hdot.embed hsσ u) := rfl
  have hG_int_eq : ∫ v, G v ∂(heatGaussianMeasureHdot d α s t ht) =
      ((d : ℝ) - 1) * (freqShell d j).card * Real.exp ((lam - 2) * t * (j : ℝ)) *
        (j : ℝ) ^ (s - α) :=
    integral_exp_mul_norm_projShell_sq_heatGaussianMeasure hd α s lam t ht hj
  have hG_int : Integrable G (heatGaussianMeasureHdot d α s t ht) := by
    rw [heatGaussianMeasureHdot_def, integrable_map_measure hG_cont.aestronglyMeasurable
      (measurable_heatGaussianSample d α s t ht).aemeasurable]
    let c : ℝ := Real.exp (lam * t * (j : ℝ)) * (j : ℝ) ^ (s - α) * Real.exp (-2 * t * (j : ℝ))
    have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have hae : (fun ω ↦ G (heatGaussianSample d α s t ht ω))
        =ᵐ[vecHermitianGaussianMeasure d]
        fun ω ↦ ∑ n ∈ freqShell d j, c * ‖projGaussianMode (canonVecGaussianModes d) n ω‖ ^ 2 := by
      filter_upwards [heatGaussianConvergent_ae α s ht] with ω hω
      dsimp only [G]
      rw [norm_projShell_sq_eq_sum hj, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hfs : freqSq n = j := mem_freqShell_iff.mp hn
      have hn0 : n ≠ 0 := one_le_freqSq_iff.mp (hfs ▸ hj)
      rw [fourierCoeff_heatGaussianSample_of_mem ht hω n]
      simp only [hn0, ↓reduceIte, hfs, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.rpow_nonneg hjpos.le _), mul_pow,
        ← Real.exp_nat_mul (-t * (j : ℝ)) 2,
        ← Real.rpow_natCast ((j : ℝ) ^ (-α / 2)) 2, ← Real.rpow_mul hjpos.le]
      have hrpow : (j : ℝ) ^ s * (j : ℝ) ^ (-α / 2 * (2 : ℕ)) = (j : ℝ) ^ (s - α) := by
        rw [← Real.rpow_add hjpos]; congr 1; push_cast; ring
      rw [show ((2 : ℕ) : ℝ) * (-t * (j : ℝ)) = -2 * t * (j : ℝ) by push_cast; ring]
      dsimp only [c]; rw [← hrpow]; ring
    exact (integrable_finsetSum _ fun n _ ↦ (integrable_norm_sq_projGaussianMode
      (P := vecHermitianGaussianMeasure d) n).const_mul c).congr hae.symm
  rw [← map_embed_heatGaussianMeasureHdot hsσ ht] at hG_int hG_int_eq
  refine ⟨(integrable_map_measure hG_cont.aestronglyMeasurable
    (Hdot.embed hsσ).continuous.measurable.aemeasurable).mp hG_int, ?_⟩
  rw [hF_eq, ← integral_map (Hdot.embed hsσ).continuous.measurable.aemeasurable
    hG_cont.aestronglyMeasurable, hG_int_eq]

private theorem norm_projShell_add_one_sq {d : ℕ} {σ s : ℝ} (hsσ : s + 1 ≤ σ) (j : ℕ)
    (u : Hdot d σ) :
    ‖projShell j (Hdot.embed hsσ u)‖ ^ 2 =
      (j : ℝ) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [projShell_zero_eq_zero]
  · have he : Hdot.embed (by linarith : s ≤ s + 1) (Hdot.embed hsσ u) =
        Hdot.embed (by linarith : s ≤ σ) u := Hdot.ext_fourierCoeff fun _ ↦ by simp
    rw [norm_projShell_shift_sq (by linarith : s ≤ s + 1) hj (Hdot.embed hsσ u), he,
      show s + 1 - s = (1 : ℝ) by ring, Real.rpow_one]

private theorem measure_goodSet1_cond1_eq_one {d : ℕ} (hd : 1 ≤ d) (α σ s : ℝ)
    (hsσ : s ≤ σ) (lam η₀ : ℝ) (hη₀ : 0 < η₀) {t : ℝ} (ht : 0 < t) :
    let μ := heatGaussianMeasureHdot d α σ t ht
    μ (⋃ M₀ : ℕ, ⋂ (j : ℕ) (_ : 1 ≤ j), {u : Hdot d σ |
      Real.exp (lam * t * (j : ℝ)) * ‖projShell j (Hdot.embed hsσ u)‖ ^ 2 ≤
        (M₀ : ℝ) ^ 2 * (freqShell d j).card * Real.exp ((lam - 2 + η₀) * t * (j : ℝ))}) = 1 := by
  intro μ
  let F (j : ℕ) (u : Hdot d σ) : ℝ :=
    Real.exp (lam * t * (j : ℝ)) * ‖projShell j (Hdot.embed hsσ u)‖ ^ 2
  let bad (M₀ j : ℕ) : Set (Hdot d σ) := {u : Hdot d σ |
    (M₀ : ℝ) ^ 2 * (freqShell d j).card * Real.exp ((lam - 2 + η₀) * t * (j : ℝ)) < F j u}
  have hcompl : (⋃ M₀ : ℕ, ⋂ (j : ℕ) (_ : 1 ≤ j), {u : Hdot d σ |
      F j u ≤ (M₀ : ℝ) ^ 2 * (freqShell d j).card *
        Real.exp ((lam - 2 + η₀) * t * (j : ℝ))})ᶜ =
      ⋂ M₀ : ℕ, ⋃ (j : ℕ) (_ : 1 ≤ j), bad M₀ j := by
    ext u; simp [bad]
  rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦
      (isClosed_le (continuous_goodSet_shellNormSq hsσ lam t j) continuous_const).measurableSet),
    hcompl]
  obtain ⟨Cr, hCr, hr⟩ := rpow_mul_exp_neg_le (s - α) (c := η₀ * t / 2) (by positivity)
  have hsum_exp : Summable (fun j : ℕ ↦ Real.exp (-(η₀ * t / 2) * (j : ℝ))) := by
    convert summable_geometric_of_lt_one (Real.exp_pos (-(η₀ * t / 2))).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (show 0 < η₀ * t / 2 by positivity))) using 1
    ext j; rw [← Real.exp_nat_mul]; congr 1; ring
  let C₀ : ℝ := ((d : ℝ) - 1) * Cr * ∑' j : ℕ, Real.exp (-(η₀ * t / 2) * (j : ℝ))
  have hbad_le (M₀ : ℕ) (hM₀ : 1 ≤ M₀) (j : ℕ) (hj : 1 ≤ j) :
      μ (bad M₀ j) ≤ ENNReal.ofReal ((((d : ℝ) - 1) * Cr / (M₀ : ℝ) ^ 2) *
        Real.exp (-(η₀ * t / 2) * (j : ℝ))) := by
    by_cases hc : (freqShell d j).card = 0
    · have hempty : bad M₀ j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
        simp only [bad, Set.mem_ofPred_eq, F, projShell_eq_zero_of_card_eq_zero hc, norm_zero,
          sq, mul_zero, hc, Nat.cast_zero, zero_mul, lt_self_iff_false] at hu
      rw [hempty, measure_empty]; exact zero_le
    · have hc_pos : (0 : ℝ) < (freqShell d j).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
      set ε : ℝ := (M₀ : ℝ) ^ 2 * (freqShell d j).card * Real.exp ((lam - 2 + η₀) * t * (j : ℝ))
      have hε : 0 < ε := by positivity
      obtain ⟨hF_int, hF_eq⟩ := integrable_and_integral_projShell_embed hd α hsσ lam ht hj
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun u ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hF_int ε
      have hreal : μ.real (bad M₀ j) ≤
          (((d : ℝ) - 1) * Cr / (M₀ : ℝ) ^ 2) * Real.exp (-(η₀ * t / 2) * (j : ℝ)) := by
        have hsub : bad M₀ j ⊆ {u | ε ≤ F j u} := fun _ hu ↦ by
          dsimp only [bad, Set.mem_ofPred_eq] at hu ⊢; exact le_of_lt hu
        refine (measureReal_mono hsub).trans (((le_div_iff₀' hε).mpr hmk).trans ?_)
        rw [hF_eq]
        have h_exp : Real.exp ((lam - 2) * t * (j : ℝ)) / Real.exp ((lam - 2 + η₀) * t * (j : ℝ)) =
            Real.exp (-(η₀ * t / 2) * (j : ℝ)) * Real.exp (-(η₀ * t / 2) * (j : ℝ)) := by
          rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
        have hsplit : (((d : ℝ) - 1) * (freqShell d j).card * Real.exp ((lam - 2) * t * (j : ℝ)) *
            (j : ℝ) ^ (s - α)) / ε =
            (((d : ℝ) - 1) / (M₀ : ℝ) ^ 2) *
              ((j : ℝ) ^ (s - α) * Real.exp (-(η₀ * t / 2) * (j : ℝ))) *
              Real.exp (-(η₀ * t / 2) * (j : ℝ)) := by
          dsimp only [ε]
          rw [show (((d : ℝ) - 1) * (freqShell d j).card * Real.exp ((lam - 2) * t * (j : ℝ)) *
              (j : ℝ) ^ (s - α)) /
              ((M₀ : ℝ) ^ 2 * (freqShell d j).card * Real.exp ((lam - 2 + η₀) * t * (j : ℝ))) =
              (((d : ℝ) - 1) / (M₀ : ℝ) ^ 2) * ((freqShell d j).card / (freqShell d j).card) *
              (Real.exp ((lam - 2) * t * (j : ℝ)) / Real.exp ((lam - 2 + η₀) * t * (j : ℝ))) *
              (j : ℝ) ^ (s - α) by ring, div_self hc_pos.ne', h_exp]
          ring
        rw [hsplit]
        have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
        have hrj := hr (j : ℝ) (Nat.one_le_cast.mpr hj)
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrj (by positivity))
          (Real.exp_pos _).le).trans_eq (by ring)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (bad M₀ j))]
      exact ENNReal.ofReal_le_ofReal hreal
  have hM_le (M₀ : ℕ) (hM₀ : 1 ≤ M₀) :
      μ (⋂ M : ℕ, ⋃ (j : ℕ) (_ : 1 ≤ j), bad M j) ≤
        ENNReal.ofReal (C₀ / (M₀ : ℝ) ^ 2) := by
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
    refine (measure_mono (Set.iInter_subset _ M₀)).trans ((measure_iUnion_le _).trans ?_)
    have hts : ∑' j : ℕ, μ (⋃ (_ : 1 ≤ j), bad M₀ j) ≤
        ∑' j : ℕ, ENNReal.ofReal ((((d : ℝ) - 1) * Cr / (M₀ : ℝ) ^ 2) *
          Real.exp (-(η₀ * t / 2) * (j : ℝ))) := by
      refine tsum_le_tsum fun j ↦ ?_
      by_cases hj : 1 ≤ j
      · simpa [hj] using hbad_le M₀ hM₀ j hj
      · simp [hj]
    refine hts.trans ((tsum_ofReal_le_of_summable (fun _ ↦ by positivity)
      (hsum_exp.mul_left _)).trans_eq ?_)
    rw [tsum_mul_left]; congr 1; dsimp only [C₀]; ring
  have htend : Filter.Tendsto (fun M₀ : ℕ ↦ ENNReal.ofReal (C₀ / (M₀ : ℝ) ^ 2))
      Filter.atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa [div_eq_mul_inv, mul_zero] using ((tendsto_const_nhds (x := C₀)).mul
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop)))
  exact le_antisymm (ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hM_le⟩)) zero_le

private theorem measure_goodSet1_cond2_eq_one {d : ℕ} (hd : 2 ≤ d) (α σ s : ℝ)
    (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₁ : ℝ) (hη₁ : 0 < η₁) {t : ℝ} (ht : 0 < t) :
    let μ := heatGaussianMeasureHdot d α σ t ht
    μ (⋃ M₁ : ℕ, ⋂ (j : ℕ) (_ : 1 ≤ j), {u : Hdot d σ |
      Real.exp (lam * t * (j : ℝ)) *
          |lam * (j : ℝ) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 -
            2 * ‖projShell j (Hdot.embed hsσ u)‖ ^ 2 +
            2 * ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) u),
              nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)⟫_ℝ| ≤
        (M₁ : ℝ) ^ 2 * (freqShell d j).card *
          Real.exp ((lam - 3 / 2 + η₁) * t * (j : ℝ))}) = 1 := by
  intro μ
  let F (j : ℕ) (u : Hdot d σ) : ℝ :=
    Real.exp (lam * t * (j : ℝ)) *
      |lam * (j : ℝ) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 -
        2 * ‖projShell j (Hdot.embed hsσ u)‖ ^ 2 +
        2 * ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) u),
          nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)⟫_ℝ|
  let bad (M₁ j : ℕ) : Set (Hdot d σ) := {u : Hdot d σ |
    (M₁ : ℝ) ^ 2 * (freqShell d j).card * Real.exp ((lam - 3 / 2 + η₁) * t * (j : ℝ)) < F j u}
  have hcompl : (⋃ M₁ : ℕ, ⋂ (j : ℕ) (_ : 1 ≤ j), {u : Hdot d σ |
      F j u ≤ (M₁ : ℝ) ^ 2 * (freqShell d j).card *
        Real.exp ((lam - 3 / 2 + η₁) * t * (j : ℝ))})ᶜ =
      ⋂ M₁ : ℕ, ⋃ (j : ℕ) (_ : 1 ≤ j), bad M₁ j := by
    ext u; simp [bad]
  rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦
      (isClosed_le (continuous_goodSet_derivAbs hs hsσ lam t j) continuous_const).measurableSet),
    hcompl]
  obtain ⟨CB, hCB, hBbd⟩ := integral_abs_inner_projShell_nseB_le hd α hs hsσ ht
  obtain ⟨Cr1, hCr1, hr1⟩ := rpow_mul_exp_neg_le (s - α + 1) (c := η₁ * t / 2) (by positivity)
  obtain ⟨Cr2, hCr2, hr2⟩ := rpow_mul_exp_neg_le (s - 3 / 2 * α) (c := η₁ * t / 2) (by positivity)
  have hsum_exp : Summable (fun j : ℕ ↦ Real.exp (-(η₁ * t / 2) * (j : ℝ))) := by
    convert summable_geometric_of_lt_one (Real.exp_pos (-(η₁ * t / 2))).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (show 0 < η₁ * t / 2 by positivity))) using 1
    ext j; rw [← Real.exp_nat_mul]; congr 1; ring
  let C_pre : ℝ := |lam - 2| * ((d : ℝ) - 1) * Cr1 + 2 * CB * Cr2
  let C₁ : ℝ := C_pre * ∑' j : ℕ, Real.exp (-(η₁ * t / 2) * (j : ℝ))
  have hbad_le (M₁ : ℕ) (hM₁ : 1 ≤ M₁) (j : ℕ) (hj : 1 ≤ j) :
      μ (bad M₁ j) ≤ ENNReal.ofReal ((C_pre / (M₁ : ℝ) ^ 2) *
        Real.exp (-(η₁ * t / 2) * (j : ℝ))) := by
    by_cases hc : (freqShell d j).card = 0
    · have hempty : bad M₁ j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
        have hp0 : projShell j (Hdot.embed (by linarith : s ≤ σ) u) = 0 :=
          projShell_eq_zero_of_card_eq_zero hc _
        have hp10 : projShell j (Hdot.embed hsσ u) = 0 :=
          projShell_eq_zero_of_card_eq_zero hc _
        simp only [bad, Set.mem_ofPred_eq, F, hp0, hp10, norm_zero, sq, mul_zero, sub_zero,
          inner_zero_left, add_zero, abs_zero, hc, Nat.cast_zero, zero_mul,
          lt_self_iff_false] at hu
      rw [hempty, measure_empty]; exact zero_le
    · have hc_pos : (0 : ℝ) < (freqShell d j).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
      set ε : ℝ :=
        (M₁ : ℝ) ^ 2 * (freqShell d j).card * Real.exp ((lam - 3 / 2 + η₁) * t * (j : ℝ))
      have hε : 0 < ε := by positivity
      obtain ⟨hG1_int, hG1_eq⟩ := integrable_and_integral_projShell_embed (by omega : 1 ≤ d) α
        (by linarith : s ≤ σ) lam ht hj
      obtain ⟨hG2_int, hG2_le⟩ := hBbd lam hj
      let G₁ (u : Hdot d σ) : ℝ := Real.exp (lam * t * (j : ℝ)) *
        ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2
      let G₂ (u : Hdot d σ) : ℝ := |Real.exp (lam * t * (j : ℝ)) *
        ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) u),
          nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)⟫_ℝ|
      have hF_le (u : Hdot d σ) : F j u ≤ |lam - 2| * (j : ℝ) * G₁ u + 2 * G₂ u := by
        dsimp only [F, G₁, G₂]
        rw [norm_projShell_add_one_sq hsσ j u]
        have hrew : Real.exp (lam * t * (j : ℝ)) * |lam * (j : ℝ) * ‖projShell j
            (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 - 2 * ((j : ℝ) * ‖projShell j
            (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2) + 2 * ⟪projShell j
            (Hdot.embed (by linarith : s ≤ σ) u), nseB hs (Hdot.embed (by linarith : s ≤ σ) u)
            (Hdot.embed hsσ u)⟫_ℝ| =
            |Real.exp (lam * t * (j : ℝ)) * ((lam - 2) * (j : ℝ) * ‖projShell j
              (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2) +
              2 * (Real.exp (lam * t * (j : ℝ)) * ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) u),
                nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)⟫_ℝ)| := by
          nth_rw 1 [← abs_of_pos (Real.exp_pos (lam * t * (j : ℝ)))]
          rw [← abs_mul]
          congr 1; ring
        rw [hrew]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · simp_rw [abs_mul]
          rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),
            abs_of_nonneg (sq_nonneg ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖)]
          exact le_of_eq (by ring)
        · rw [abs_mul, abs_of_pos zero_lt_two]
      have hF_nn (u : Hdot d σ) : 0 ≤ F j u := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
      have hF_int : Integrable (F j) μ :=
        ((hG1_int.const_mul (|lam - 2| * (j : ℝ))).add (hG2_int.const_mul 2)).mono'
          (continuous_goodSet_derivAbs hs hsσ lam t j).aestronglyMeasurable
          (Eventually.of_forall fun u ↦ by rw [Real.norm_of_nonneg (hF_nn u)]; exact hF_le u)
      have hint_le : ∫ u, F j u ∂μ ≤ |lam - 2| * (j : ℝ) * (∫ u, G₁ u ∂μ) + 2 * (∫ u, G₂ u ∂μ) :=
        (integral_mono hF_int ((hG1_int.const_mul _).add (hG2_int.const_mul _)) hF_le).trans_eq
          ((integral_add (hG1_int.const_mul _) (hG2_int.const_mul _)).trans (by
            rw [integral_const_mul (|lam - 2| * (j : ℝ)) G₁, integral_const_mul (2 : ℝ) G₂]))
      have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hF_nn) hF_int ε
      have hreal : μ.real (bad M₁ j) ≤
          (C_pre / (M₁ : ℝ) ^ 2) * Real.exp (-(η₁ * t / 2) * (j : ℝ)) := by
        have hsub : bad M₁ j ⊆ {u | ε ≤ F j u} := fun _ hu ↦ by
          dsimp only [bad, Set.mem_ofPred_eq] at hu ⊢; exact le_of_lt hu
        refine (measureReal_mono hsub).trans (((le_div_iff₀' hε).mpr hmk).trans ?_)
        refine (div_le_div_of_nonneg_right (hint_le.trans (add_le_add
          (mul_le_mul_of_nonneg_left hG1_eq.le (by positivity))
          (mul_le_mul_of_nonneg_left hG2_le zero_le_two))) hε.le).trans ?_
        have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
        have hjpow : (j : ℝ) * (j : ℝ) ^ (s - α) = (j : ℝ) ^ (s - α + 1) := by
          nth_rw 1 [← Real.rpow_one (j : ℝ)]; rw [← Real.rpow_add hjpos]; congr 1; ring
        have hexp1 : Real.exp ((lam - 2) * t * (j : ℝ)) /
            Real.exp ((lam - 3 / 2 + η₁) * t * (j : ℝ)) ≤
            Real.exp (-(η₁ * t / 2) * (j : ℝ)) * Real.exp (-(η₁ * t / 2) * (j : ℝ)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [ht, hjpos])
        have hexp2 : Real.exp ((lam - 3 / 2) * t * (j : ℝ)) /
            Real.exp ((lam - 3 / 2 + η₁) * t * (j : ℝ)) =
            Real.exp (-(η₁ * t / 2) * (j : ℝ)) * Real.exp (-(η₁ * t / 2) * (j : ℝ)) := by
          rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
        have hterm1 : |lam - 2| * (j : ℝ) * (((d : ℝ) - 1) * (freqShell d j).card *
            Real.exp ((lam - 2) * t * (j : ℝ)) * (j : ℝ) ^ (s - α)) / ε ≤
            (|lam - 2| * ((d : ℝ) - 1) * Cr1 / (M₁ : ℝ) ^ 2) *
              Real.exp (-(η₁ * t / 2) * (j : ℝ)) := by
          have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))
          have hcoeff : 0 ≤ |lam - 2| * ((d : ℝ) - 1) / (M₁ : ℝ) ^ 2 :=
            div_nonneg (mul_nonneg (abs_nonneg _) hd1) (sq_nonneg _)
          have h1 := hr1 (j : ℝ) hj1
          calc |lam - 2| * (j : ℝ) * (((d : ℝ) - 1) * (freqShell d j).card *
                Real.exp ((lam - 2) * t * (j : ℝ)) * (j : ℝ) ^ (s - α)) / ε
              = (|lam - 2| * ((d : ℝ) - 1) / (M₁ : ℝ) ^ 2) *
                  ((freqShell d j).card / (freqShell d j).card) *
                  (Real.exp ((lam - 2) * t * (j : ℝ)) /
                    Real.exp ((lam - 3 / 2 + η₁) * t * (j : ℝ))) * (j : ℝ) ^ (s - α + 1) := by
                dsimp only [ε]; rw [← hjpow]; ring
            _ ≤ (|lam - 2| * ((d : ℝ) - 1) / (M₁ : ℝ) ^ 2) * 1 *
                  (Real.exp (-(η₁ * t / 2) * (j : ℝ)) * Real.exp (-(η₁ * t / 2) * (j : ℝ))) *
                  (j : ℝ) ^ (s - α + 1) := by
                rw [div_self hc_pos.ne']; gcongr
            _ = (|lam - 2| * ((d : ℝ) - 1) / (M₁ : ℝ) ^ 2) *
                  ((j : ℝ) ^ (s - α + 1) * Real.exp (-(η₁ * t / 2) * (j : ℝ))) *
                  Real.exp (-(η₁ * t / 2) * (j : ℝ)) := by ring
            _ ≤ (|lam - 2| * ((d : ℝ) - 1) / (M₁ : ℝ) ^ 2) * Cr1 *
                  Real.exp (-(η₁ * t / 2) * (j : ℝ)) := by gcongr
            _ = _ := by ring
        have hterm2 : 2 * (CB * (freqShell d j).card * Real.exp ((lam - 3 / 2) * t * (j : ℝ)) *
            (j : ℝ) ^ (s - 3 / 2 * α)) / ε ≤
            (2 * CB * Cr2 / (M₁ : ℝ) ^ 2) * Real.exp (-(η₁ * t / 2) * (j : ℝ)) := by
          have h2 := hr2 (j : ℝ) hj1
          calc 2 * (CB * (freqShell d j).card * Real.exp ((lam - 3 / 2) * t * (j : ℝ)) *
                (j : ℝ) ^ (s - 3 / 2 * α)) / ε
              = (2 * CB / (M₁ : ℝ) ^ 2) * ((freqShell d j).card / (freqShell d j).card) *
                  (Real.exp ((lam - 3 / 2) * t * (j : ℝ)) /
                    Real.exp ((lam - 3 / 2 + η₁) * t * (j : ℝ))) *
                  (j : ℝ) ^ (s - 3 / 2 * α) := by dsimp only [ε]; ring
            _ = (2 * CB / (M₁ : ℝ) ^ 2) *
                  ((j : ℝ) ^ (s - 3 / 2 * α) * Real.exp (-(η₁ * t / 2) * (j : ℝ))) *
                  Real.exp (-(η₁ * t / 2) * (j : ℝ)) := by
                rw [div_self hc_pos.ne', mul_one, hexp2]; ring
            _ ≤ (2 * CB / (M₁ : ℝ) ^ 2) * Cr2 * Real.exp (-(η₁ * t / 2) * (j : ℝ)) := by gcongr
            _ = _ := by ring
        rw [add_div]
        exact (add_le_add hterm1 hterm2).trans_eq (by dsimp only [C_pre]; ring)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (bad M₁ j))]
      exact ENNReal.ofReal_le_ofReal hreal
  have hM_le (M₁ : ℕ) (hM₁ : 1 ≤ M₁) :
      μ (⋂ M : ℕ, ⋃ (j : ℕ) (_ : 1 ≤ j), bad M j) ≤
        ENNReal.ofReal (C₁ / (M₁ : ℝ) ^ 2) := by
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))
    have hCpre : 0 ≤ C_pre := by dsimp only [C_pre]; positivity
    refine (measure_mono (Set.iInter_subset _ M₁)).trans ((measure_iUnion_le _).trans ?_)
    have hts : ∑' j : ℕ, μ (⋃ (_ : 1 ≤ j), bad M₁ j) ≤
        ∑' j : ℕ, ENNReal.ofReal ((C_pre / (M₁ : ℝ) ^ 2) *
          Real.exp (-(η₁ * t / 2) * (j : ℝ))) := by
      refine tsum_le_tsum fun j ↦ ?_
      by_cases hj : 1 ≤ j
      · simpa [hj] using hbad_le M₁ hM₁ j hj
      · simp [hj]
    refine hts.trans ((tsum_ofReal_le_of_summable (fun _ ↦ by positivity)
      (hsum_exp.mul_left _)).trans_eq ?_)
    rw [tsum_mul_left]; congr 1; dsimp only [C₁]; ring
  have htend : Filter.Tendsto (fun M₁ : ℕ ↦ ENNReal.ofReal (C₁ / (M₁ : ℝ) ^ 2))
      Filter.atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa [div_eq_mul_inv, mul_zero] using ((tendsto_const_nhds (x := C₁)).mul
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop)))
  exact le_antisymm (ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hM_le⟩)) zero_le

private theorem measure_goodSet2_iUnion_eq_one {d : ℕ} (hd : 2 ≤ d) (α σ s : ℝ)
    (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₂ : ℝ) (hη₂ : 0 < η₂)
    {t : ℝ} (ht : 0 < t) :
    let μ := heatGaussianMeasureHdot d α σ t ht
    μ (⋃ k₀ : ℕ, ⋂ (k : ℕ) (_ : k₀ ≤ k),
      goodSet2 d σ s hs hsσ lam η₂ t (goodShellSeq d hd k)) = 1 := by
  intro μ
  let bad (k : ℕ) : Set (Hdot d σ) := (goodSet2 d σ s hs hsσ lam η₂ t (goodShellSeq d hd k))ᶜ
  have hcompl : (⋃ k₀ : ℕ, ⋂ (k : ℕ) (_ : k₀ ≤ k),
      goodSet2 d σ s hs hsσ lam η₂ t (goodShellSeq d hd k))ᶜ =
      Filter.limsup bad Filter.atTop := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    ext u
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter, not_exists, not_forall,
      Set.iInf_eq_iInter, Set.iSup_eq_iUnion, ge_iff_le, bad]
  rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦
      measurableSet_goodSet2 d σ s hs hsσ lam η₂ t (goodShellSeq d hd k)), hcompl]
  obtain ⟨j₀, _, hlo_all⟩ := exists_le_integral_exp_mul_norm_projShell_nseB_sq hd
  obtain ⟨c, hc, hlo⟩ := hlo_all α hs hsσ ht
  obtain ⟨CV, hCV, hvar⟩ := variance_exp_mul_norm_projShell_nseB_sq_le hd α hs hsσ ht
  obtain ⟨Cr, hCr, hr⟩ :=
    rpow_mul_exp_neg_le (-(s - 2 * α - (betaDim d : ℝ))) (c := η₂ * t / 2) (by positivity)
  have htend_exp : Filter.Tendsto (fun x : ℝ ↦ Cr * Real.exp (-(η₂ * t / 2) * x))
      Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-(η₂ * t / 2) * x)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < η₂ * t / 2))).congr
          fun x ↦ (neg_mul (η₂ * t / 2) x).symm)
    simpa using tendsto_const_nhds.mul h0
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (htend_exp.eventually (Iic_mem_nhds (half_pos hc)))
  let k₀ : ℕ := max j₀ (⌈X₀⌉₊ + 1)
  have hbad_le (k : ℕ) (hk : k₀ ≤ k) :
      μ (bad k) ≤ ENNReal.ofReal ((4 * CV / c ^ 2) *
        ((freqShell d (goodShellSeq d hd k)).card : ℝ)⁻¹) := by
    let j := goodShellSeq d hd k
    have hj1 : 1 ≤ j := one_le_goodShellSeq hd k
    have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hkj : k ≤ j := (strictMono_goodShellSeq hd).id_le k
    have hj_j₀ : j₀ ≤ j := le_trans (le_trans (le_max_left _ _) hk) hkj
    have hj_X₀ : X₀ ≤ (j : ℝ) := by
      have hk1 : ⌈X₀⌉₊ + 1 ≤ k := le_trans (le_max_right _ _) hk
      exact (Nat.le_ceil X₀).trans (by exact_mod_cast le_trans (Nat.le_succ _) (hk1.trans hkj))
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
    have hcard1 : 1 ≤ (freqShell d j).card := one_le_card_goodShellSeq hd k
    have hcard_pos : (0 : ℝ) < (freqShell d j).card := Nat.cast_pos.mpr hcard1
    have hlo_j := hlo lam hj_j₀
    have hvar_j := hvar lam hj1
    let Z (u : Hdot d σ) : ℝ := Real.exp (lam * t * (j : ℝ)) *
      ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u))‖ ^ 2
    have hZ_mem : MemLp Z 2 μ := (memLp_and_integral_projShell_nseB_sq hd α hs hsσ ht lam hj1).1
    have hexp_le : Real.exp (-η₂ * t * (j : ℝ)) ≤
        (c / 2) * (j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ)) := by
      have hrj := hr (j : ℝ) hj_ge1
      have hCr_le := hX₀ (j : ℝ) hj_X₀
      have h1 : Real.exp (-η₂ * t * (j : ℝ)) =
          (j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ)) *
            (((j : ℝ) ^ (-(s - 2 * α - (betaDim d : ℝ))) * Real.exp (-(η₂ * t / 2) * (j : ℝ))) *
              Real.exp (-(η₂ * t / 2) * (j : ℝ))) := by
        rw [← mul_assoc ((j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ))),
          ← mul_assoc ((j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ))), ← Real.rpow_add hjpos,
          add_neg_cancel, Real.rpow_zero, one_mul, ← Real.exp_add]
        congr 1; ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hrj (Real.exp_pos _).le).trans hCr_le)
        (Real.rpow_nonneg hjpos.le _)).trans_eq (mul_comm _ _)
    have hthr_le : (freqShell d j).card * Real.exp ((lam - 1 - η₂) * t * (j : ℝ)) ≤
        (1 / 2 : ℝ) * (∫ u, Z u ∂μ) := by
      have heq : (freqShell d j).card * Real.exp ((lam - 1 - η₂) * t * (j : ℝ)) =
          (freqShell d j).card * Real.exp ((lam - 1) * t * (j : ℝ)) *
            Real.exp (-η₂ * t * (j : ℝ)) := by
        calc (freqShell d j).card * Real.exp ((lam - 1 - η₂) * t * (j : ℝ))
            = (freqShell d j).card *
                (Real.exp ((lam - 1) * t * (j : ℝ)) * Real.exp (-η₂ * t * (j : ℝ))) := by
              rw [← Real.exp_add]; congr 2; ring
          _ = _ := by ring
      rw [heq]
      refine (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans ?_
      have h3 : (freqShell d j).card * Real.exp ((lam - 1) * t * (j : ℝ)) *
          ((c / 2) * (j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ))) =
          (1 / 2 : ℝ) * (c * (freqShell d j).card * Real.exp ((lam - 1) * t * (j : ℝ)) *
            (j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ))) := by ring
      rw [h3]; exact mul_le_mul_of_nonneg_left hlo_j (by positivity)
    have hEZ_pos : 0 < (1 / 2 : ℝ) * (∫ u, Z u ∂μ) :=
      lt_of_lt_of_le (by positivity) hthr_le
    have hsub : bad k ⊆ {u | (1 / 2 : ℝ) * (∫ v, Z v ∂μ) ≤ |Z u - ∫ v, Z v ∂μ|} := by
      intro u hu
      simp only [bad, Set.mem_compl_iff, mem_goodSet2_iff, not_le] at hu
      have hlt : Z u < (1 / 2 : ℝ) * (∫ v, Z v ∂μ) := hu.trans_le hthr_le
      have hdiff : (1 / 2 : ℝ) * (∫ v, Z v ∂μ) ≤ (∫ v, Z v ∂μ) - Z u := by linarith
      exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hZ_mem hEZ_pos
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    have hden_lb : (1 / 4 : ℝ) * (c * (freqShell d j).card *
        Real.exp ((lam - 1) * t * (j : ℝ)) * (j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ))) ^ 2 ≤
        ((1 / 2 : ℝ) * (∫ v, Z v ∂μ)) ^ 2 := by
      rw [mul_pow (1 / 2 : ℝ), show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo_j 2) (by positivity)
    have hden_pos : 0 < (1 / 4 : ℝ) * (c * (freqShell d j).card *
        Real.exp ((lam - 1) * t * (j : ℝ)) * (j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ))) ^ 2 := by
      positivity
    change Var[Z; μ] ≤ _ at hvar_j
    refine (div_le_div₀ (by positivity) hvar_j hden_pos hden_lb).trans_eq ?_
    have hexp2 : Real.exp (2 * (lam - 1) * t * (j : ℝ)) =
        (Real.exp ((lam - 1) * t * (j : ℝ))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hrpow2 : (j : ℝ) ^ (2 * s - 4 * α - 2 * (betaDim d : ℝ)) =
        ((j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hjpos.le]; congr 1; push_cast; ring
    rw [hexp2, hrpow2]
    change _ = (4 * CV / c ^ 2) * ((freqShell d j).card : ℝ)⁻¹
    field_simp [hc.ne', hcard_pos.ne', (Real.exp_pos _).ne',
      (Real.rpow_pos_of_pos hjpos _).ne']
  let g : ℕ → ℝ := fun k ↦ (if k < k₀ then 1 else 0) +
    (4 * CV / c ^ 2) * ((freqShell d (goodShellSeq d hd k)).card : ℝ)⁻¹
  have hg_sum : Summable g :=
    (summable_of_ne_finset_zero (s := Finset.range k₀) fun k hk ↦ by
      simp [Finset.mem_range.not.mp hk]).add
      ((summable_inv_card_goodShellSeq hd).mul_left (4 * CV / c ^ 2))
  have hsum_ne_top : ∑' k, μ (bad k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (tsum_ofReal_ne_top_of_summable (fun k ↦ ?_) hg_sum) ?_
    · dsimp only [g]; split_ifs <;> positivity
    · refine tsum_le_tsum fun k ↦ ?_
      by_cases hk : k < k₀
      · have h1 : μ (bad k) ≤ 1 := prob_le_one
        have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (g k) := by
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
          linarith [show 0 ≤ (4 * CV / c ^ 2) *
            ((freqShell d (goodShellSeq d hd k)).card : ℝ)⁻¹ by positivity]
        exact h1.trans h2
      · have hgk : g k = (4 * CV / c ^ 2) *
            ((freqShell d (goodShellSeq d hd k)).card : ℝ)⁻¹ := by
          dsimp only [g]; simp [hk]
        rw [hgk]
        exact hbad_le k (not_lt.mp hk)
  exact measure_limsup_atTop_eq_zero hsum_ne_top

/-- Proposition 3.1: for every $t > 0$ and $1 < \lambda < 2$,
$\mu_t(\mathscr{G}_t) = 1$ on $\dot{H}^\sigma(\mathbb{T}^d)$. -/
theorem prop_gaussian {d : ℕ} (hd : 2 ≤ d) (α σ s lam η₀ η₁ η₂ t : ℝ)
    (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (_hlam1 : 1 < lam) (_hlam2 : lam < 2)
    (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (ht : 0 < t) :
    heatGaussianMeasureHdot d α σ t ht (goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ t) = 1 := by
  let μ := heatGaussianMeasureHdot d α σ t ht
  let A₁ := ⋃ M₀ : ℕ, ⋂ (j : ℕ) (_ : 1 ≤ j), {u : Hdot d σ |
    Real.exp (lam * t * (j : ℝ)) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 ≤
      (M₀ : ℝ) ^ 2 * (freqShell d j).card * Real.exp ((lam - 2 + η₀) * t * (j : ℝ))}
  let A₂ := ⋃ M₁ : ℕ, ⋂ (j : ℕ) (_ : 1 ≤ j), {u : Hdot d σ |
    Real.exp (lam * t * (j : ℝ)) *
        |lam * (j : ℝ) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 -
          2 * ‖projShell j (Hdot.embed hsσ u)‖ ^ 2 +
          2 * ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) u),
            nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)⟫_ℝ| ≤
      (M₁ : ℝ) ^ 2 * (freqShell d j).card * Real.exp ((lam - 3 / 2 + η₁) * t * (j : ℝ))}
  let B := ⋃ k₀ : ℕ, ⋂ (k : ℕ) (_ : k₀ ≤ k),
    goodSet2 d σ s hs hsσ lam η₂ t (goodShellSeq d hd k)
  have hA₁ : μ A₁ = 1 := measure_goodSet1_cond1_eq_one (by omega) α σ s (by linarith) lam η₀ hη₀ ht
  have hA₂ : μ A₂ = 1 := measure_goodSet1_cond2_eq_one hd α σ s hs hsσ lam η₁ hη₁ ht
  have hB : μ B = 1 := measure_goodSet2_iUnion_eq_one hd α σ s hs hsσ lam η₂ hη₂ ht
  have hA₁_m : MeasurableSet A₁ := MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦
      (isClosed_le (continuous_goodSet_shellNormSq (by linarith : s ≤ σ) lam t j)
        continuous_const).measurableSet
  have hA₂_m : MeasurableSet A₂ := MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦
      (isClosed_le (continuous_goodSet_derivAbs hs hsσ lam t j) continuous_const).measurableSet
  have hB_m : MeasurableSet B := MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦
      measurableSet_goodSet2 d σ s hs hsσ lam η₂ t (goodShellSeq d hd k)
  have hsub : A₁ ∩ A₂ ∩ B ⊆ goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ t := by
    intro u hu
    simp only [A₁, A₂, B, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq] at hu
    obtain ⟨⟨⟨M₀, h1⟩, ⟨M₁, h2⟩⟩, ⟨k₀, h3⟩⟩ := hu
    exact ⟨Set.mem_iUnion.mpr ⟨M₀, Set.mem_iUnion.mpr ⟨M₁, Set.mem_iInter₂.mpr fun j hj ↦
      ⟨h1 j hj, h2 j hj⟩⟩⟩, Set.mem_iUnion.mpr ⟨k₀, Set.mem_iInter₂.mpr h3⟩⟩
  have h_inter1 : μ (A₁ ∩ A₂) = 1 := by
    rw [← prob_compl_eq_zero_iff (hA₁_m.inter hA₂_m), Set.compl_inter]
    exact le_antisymm ((measure_union_le _ _).trans (by
      rw [prob_compl_eq_zero_iff hA₁_m |>.mpr hA₁, prob_compl_eq_zero_iff hA₂_m |>.mpr hA₂,
        add_zero])) zero_le
  have h_inter2 : μ (A₁ ∩ A₂ ∩ B) = 1 := by
    rw [← prob_compl_eq_zero_iff ((hA₁_m.inter hA₂_m).inter hB_m), Set.compl_inter]
    exact le_antisymm ((measure_union_le _ _).trans (by
      rw [prob_compl_eq_zero_iff (hA₁_m.inter hA₂_m) |>.mpr h_inter1,
        prob_compl_eq_zero_iff hB_m |>.mpr hB, add_zero])) zero_le
  exact le_antisymm prob_le_one (h_inter2.symm.trans_le (measure_mono hsub))

/-- Proposition 3.1, distributional version on
$\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$: $\mu_t(\mathscr{G}_t) = 1$. -/
theorem prop_gaussian_dist {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : (d : ℝ) / 2 < α)
    (σ s lam η₀ η₁ η₂ t : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (hlam1 : 1 < lam) (hlam2 : lam < 2) (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (ht : 0 < t) :
    heatGaussianMeasureDist d α hα t (goodSetDist d hd σ s hs hsσ lam η₀ η₁ η₂ t) = 1 := by
  rw [goodSetDist, heatGaussianMeasureDist_image_toDist hα ht]
  exact prop_gaussian hd α σ s lam η₀ η₁ η₂ t hs hsσ hlam1 hlam2 hη₀ hη₁ hη₂ ht

end Papers.arxiv_2610_23591
