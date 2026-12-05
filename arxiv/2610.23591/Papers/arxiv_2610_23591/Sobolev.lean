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

public import Papers.arxiv_2610_23591.TorusCalculus
public import PaperLib.Analysis.Fourier.TorusMultiplier
public import TauCeti.Analysis.Normed.Lp.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Homogeneous Periodic Sobolev Spaces and Parseval Equivalence

This module formalizes the mean-zero homogeneous periodic Sobolev Hilbert spaces
$\dot{H}^s(\mathbb{T}^d)$ (`Hdot` and matrix analog `HdotMat`) for all $s \in \mathbb{R}$,
continuous Sobolev embeddings, smooth periodic vector/matrix embeddings, and the isometric
$L^2(\mathbb{T}^d)$ Parseval equivalence at $s = 0$ from Section 1.2 of
Niko Nikov and Leonardo Tolomeo, *"Gaussian measures under the Navier-Stokes and heat flows are
mutually singular"*, `arXiv:2610.23591`.

## Main declarations

* `cmatConj`: coordinatewise complex conjugation on `CMat d`.
* `Hdot`, `HdotMat`: mean-zero homogeneous Sobolev Hilbert spaces $\dot{H}^s(\mathbb{T}^d;
  \mathbb{R}^d)$ and $\dot{H}^s(\mathbb{T}^d; (\mathbb{R}^d)^{\otimes 2})$ for all $s \in
  \mathbb{R}$, equipped with complete separable inner-product and Borel measurable structures.
* `Hdot.embed`, `HdotMat.embed`, `Hdot.ofSmooth`, `HdotMat.ofSmooth`, `Hdot.toL2`,
  `Hdot.ofL2ZeroMean`: continuous Sobolev embeddings, smooth field embeddings, and the isometric
  $L^2(\mathbb{T}^d)$ Parseval identification at $s = 0$.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 1.2 (`\label{subsec:notation}`, lines 250–320).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped Real InnerProductSpace ComplexConjugate Topology ENNReal ContDiff

/-! ### 1. Matrix Conjugation & Weighted Hermitian $\ell^2$ Core -/

/-- Coordinatewise complex conjugation $\bar{F}$ on $(\mathbb{C}^d)^{\otimes 2}$. -/
def cmatConj {d : ℕ} (F : CMat d) : CMat d :=
  WithLp.toLp 2 fun p ↦ conj (F p)

theorem cmatConj_def {d : ℕ} (F : CMat d) :
    cmatConj F = WithLp.toLp 2 fun p ↦ conj (F p) := by rfl

@[simp]
theorem cmatConj_apply {d : ℕ} (F : CMat d) (p : Fin d × Fin d) :
    cmatConj F p = conj (F p) := by rfl

@[simp]
theorem cmatConj_conj {d : ℕ} (F : CMat d) : cmatConj (cmatConj F) = F := by
  ext p; simp

@[simp]
theorem cmatConj_zero {d : ℕ} : cmatConj (0 : CMat d) = 0 := by
  ext p; simp

@[simp]
theorem cmatConj_neg {d : ℕ} (F : CMat d) : cmatConj (-F) = -cmatConj F := by
  ext p; simp

@[simp]
theorem cmatConj_add {d : ℕ} (F G : CMat d) :
    cmatConj (F + G) = cmatConj F + cmatConj G := by
  ext p; simp

@[simp]
theorem cmatConj_sub {d : ℕ} (F G : CMat d) :
    cmatConj (F - G) = cmatConj F - cmatConj G := by
  ext p; simp

@[simp]
theorem cmatConj_smul {d : ℕ} (c : ℂ) (F : CMat d) :
    cmatConj (c • F) = conj c • cmatConj F := by
  ext p; simp

@[simp]
theorem cmatConj_real_smul {d : ℕ} (r : ℝ) (F : CMat d) :
    cmatConj (r • F) = r • cmatConj F := by
  ext p; simp [Complex.real_smul]

@[simp]
theorem norm_cmatConj {d : ℕ} (F : CMat d) : ‖cmatConj F‖ = ‖F‖ := by
  simp [EuclideanSpace.norm_eq]

theorem cmatConj_matFourierCoeff {d : ℕ} (F : Torus d → Mat d) (n : Fin d → ℤ) :
    cmatConj (matFourierCoeff F n) = matFourierCoeff F (-n) := by
  ext p
  simp only [cmatConj_apply, matFourierCoeff_apply, mFourierCoeff, smul_eq_mul]
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [UnitAddTorus.mFourier_neg]

/-- Real-pair Euclidean fiber $\mathbb{R}^{\iota \times 2}$ isometrically representing
$\mathbb{C}^\iota$ as a real Hilbert space. -/
abbrev RealPairFiber (ι : Type) : Type :=
  EuclideanSpace ℝ (ι × Fin 2)

/-- Coordinatewise conjugation $(x_0, x_1) \mapsto (x_0, -x_1)$ on `RealPairFiber ι`. -/
def realPairConj {ι : Type} (v : RealPairFiber ι) : RealPairFiber ι :=
  WithLp.toLp 2 fun p ↦ if p.2 = 0 then v p else -v p

private def cToPair {ι : Type} (z : EuclideanSpace ℂ ι) : RealPairFiber ι :=
  WithLp.toLp 2 fun p ↦ if p.2 = 0 then (z p.1).re else (z p.1).im

private def pairToC {ι : Type} (v : RealPairFiber ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ (v (i, 0) : ℂ) + I * (v (i, 1) : ℂ)

private theorem pairToC_cToPair {ι : Type} (z : EuclideanSpace ℂ ι) :
    pairToC (cToPair z) = z := by
  ext i
  simp only [pairToC, cToPair, PiLp.toLp_apply, ↓reduceIte, Fin.one_eq_zero_iff]
  rw [mul_comm I]
  exact Complex.re_add_im (z i)

private theorem cToPair_pairToC {ι : Type} (v : RealPairFiber ι) :
    cToPair (pairToC v) = v := by
  ext ⟨i, k⟩
  fin_cases k <;> simp [cToPair, pairToC]

private theorem cToPair_add {ι : Type} (z w : EuclideanSpace ℂ ι) :
    cToPair (z + w) = cToPair z + cToPair w := by
  ext ⟨i, k⟩; fin_cases k <;> simp [cToPair]

private theorem cToPair_smul {ι : Type} (r : ℝ) (z : EuclideanSpace ℂ ι) :
    cToPair (r • z) = r • cToPair z := by
  ext ⟨i, k⟩; fin_cases k <;> simp [cToPair, Complex.real_smul]

private theorem pairToC_zero {ι : Type} : pairToC (0 : RealPairFiber ι) = 0 := by
  ext i; simp [pairToC]

private theorem pairToC_add {ι : Type} (u v : RealPairFiber ι) :
    pairToC (u + v) = pairToC u + pairToC v := by
  ext i; simp [pairToC]; ring

private theorem pairToC_neg {ι : Type} (u : RealPairFiber ι) :
    pairToC (-u) = -pairToC u := by
  ext i; simp [pairToC]; ring

private theorem pairToC_sub {ι : Type} (u v : RealPairFiber ι) :
    pairToC (u - v) = pairToC u - pairToC v := by
  ext i; simp [pairToC]; ring

private theorem pairToC_smul {ι : Type} (r : ℝ) (v : RealPairFiber ι) :
    pairToC (r • v) = r • pairToC v := by
  ext i; simp [pairToC, Complex.real_smul]; ring

private theorem inner_cToPair {ι : Type} [Fintype ι] (z w : EuclideanSpace ℂ ι) :
    ⟪cToPair z, cToPair w⟫_ℝ = (⟪z, w⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp [cToPair, Complex.mul_re]

private theorem norm_cToPair {ι : Type} [Fintype ι] (z : EuclideanSpace ℂ ι) :
    ‖cToPair z‖ = ‖z‖ := by
  have hsq : ‖cToPair z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_cToPair, inner_self_eq_norm_sq_to_K]
    norm_cast
  nlinarith [norm_nonneg (cToPair z), norm_nonneg z]

private theorem norm_pairToC {ι : Type} [Fintype ι] (v : RealPairFiber ι) :
    ‖pairToC v‖ = ‖v‖ := by
  conv_rhs => rw [← cToPair_pairToC v]
  exact (norm_cToPair (pairToC v)).symm

private def pairToCCLM (ι : Type) [Fintype ι] : RealPairFiber ι →L[ℝ] EuclideanSpace ℂ ι :=
  LinearMap.mkContinuous
    { toFun := pairToC
      map_add' := pairToC_add
      map_smul' := pairToC_smul }
    1 fun v ↦ by simp [norm_pairToC]

private def realPairConjCLM (ι : Type) [Fintype ι] : RealPairFiber ι →L[ℝ] RealPairFiber ι :=
  LinearMap.mkContinuous
    { toFun := realPairConj
      map_add' := fun u v ↦ by ext ⟨i, k⟩; fin_cases k <;> simp [realPairConj]; ring
      map_smul' := fun r v ↦ by ext ⟨i, k⟩; fin_cases k <;> simp [realPairConj] }
    1 fun v ↦ by
      have h : ‖realPairConj v‖ = ‖v‖ := by
        simp only [EuclideanSpace.norm_eq, realPairConj]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp
      simp [h]

/-- Closed submodule of $\ell^2(\mathbb{Z}^d; \mathbb{R}^{\iota \times 2})$ consisting of mean-zero
Hermitian-symmetric mode sequences. -/
def hermLpSubmodule (d : ℕ) (ι : Type) [Fintype ι] :
    Submodule ℝ (lp (fun _ : Fin d → ℤ ↦ RealPairFiber ι) 2) where
  carrier := { w | w 0 = 0 ∧ ∀ n : Fin d → ℤ, realPairConj (w n) = w (-n) }
  zero_mem' := ⟨rfl, fun _ ↦ by ext ⟨i, k⟩; fin_cases k <;> simp [realPairConj]⟩
  add_mem' {u v} hu hv :=
    ⟨by simp [hu.1, hv.1], fun n ↦ by
      have h := (realPairConjCLM ι).map_add (u n) (v n)
      change realPairConj (u n + v n) = realPairConj (u n) + realPairConj (v n) at h
      simp [h, hu.2 n, hv.2 n]⟩
  smul_mem' r u hu :=
    ⟨by simp [hu.1], fun n ↦ by
      have h := (realPairConjCLM ι).map_smul r (u n)
      change realPairConj (r • u n) = r • realPairConj (u n) at h
      simp [h, hu.2 n]⟩

theorem isClosed_hermLpSubmodule (d : ℕ) (ι : Type) [Fintype ι] :
    IsClosed (hermLpSubmodule d ι : Set (lp (fun _ : Fin d → ℤ ↦ RealPairFiber ι) 2)) := by
  let ev (n : Fin d → ℤ) := lp.evalCLM ℝ (fun _ : Fin d → ℤ ↦ RealPairFiber ι) 2 n
  have heq : (hermLpSubmodule d ι : Set (lp (fun _ : Fin d → ℤ ↦ RealPairFiber ι) 2)) =
      { w | ev 0 w = 0 } ∩ ⋂ n : Fin d → ℤ, { w | realPairConjCLM ι (ev n w) = ev (-n) w } := by
    ext w; simp [hermLpSubmodule, ev, realPairConjCLM]
  rw [heq]
  refine IsClosed.inter (isClosed_eq (ev 0).continuous continuous_const)
    (isClosed_iInter fun n ↦ isClosed_eq ?_ (ev (-n)).continuous)
  exact (realPairConjCLM ι).continuous.comp (ev n).continuous

instance instCompleteSpaceHermLpSubmodule (d : ℕ) (ι : Type) [Fintype ι] :
    CompleteSpace ↥(hermLpSubmodule d ι) :=
  (isClosed_hermLpSubmodule d ι).completeSpace_coe

instance instSecondCountableHermLpSubmodule (d : ℕ) (ι : Type) [Fintype ι] :
    SecondCountableTopology ↥(hermLpSubmodule d ι) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : Fin d → ℤ ↦ RealPairFiber ι) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have : SecondCountableTopology (lp (fun _ : Fin d → ℤ ↦ RealPairFiber ι) 2) :=
    UniformSpace.secondCountable_of_separable _
  infer_instance

instance instSeparableSpaceHermLpSubmodule (d : ℕ) (ι : Type) [Fintype ι] :
    TopologicalSpace.SeparableSpace ↥(hermLpSubmodule d ι) :=
  TopologicalSpace.SecondCountableTopology.to_separableSpace

private def subMode {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    (w : ↥(hermLpSubmodule d ι)) (n : Fin d → ℤ) : EuclideanSpace ℂ ι :=
  if n = 0 then 0 else ((freqSq n : ℝ) ^ (-s / 2)) • pairToC (w.1 n)

private theorem subMode_zero {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    (w : ↥(hermLpSubmodule d ι)) : subMode s w 0 = 0 := by
  simp [subMode]

private theorem subMode_zero_elem {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ) (n : Fin d → ℤ) :
    subMode s (0 : ↥(hermLpSubmodule d ι)) n = 0 := by
  by_cases hn : n = 0 <;> simp [subMode, hn, pairToC_zero]

private theorem subMode_add {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    (u v : ↥(hermLpSubmodule d ι)) (n : Fin d → ℤ) :
    subMode s (u + v) n = subMode s u n + subMode s v n := by
  by_cases hn : n = 0 <;> simp [subMode, hn, pairToC_add, smul_add]

private theorem subMode_neg {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    (u : ↥(hermLpSubmodule d ι)) (n : Fin d → ℤ) :
    subMode s (-u) n = -subMode s u n := by
  by_cases hn : n = 0 <;> simp [subMode, hn, pairToC_neg]

private theorem subMode_sub {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    (u v : ↥(hermLpSubmodule d ι)) (n : Fin d → ℤ) :
    subMode s (u - v) n = subMode s u n - subMode s v n := by
  by_cases hn : n = 0 <;> simp [subMode, hn, pairToC_sub, smul_sub]

private theorem subMode_smul {d : ℕ} {ι : Type} [Fintype ι] (s r : ℝ)
    (u : ↥(hermLpSubmodule d ι)) (n : Fin d → ℤ) :
    subMode s (r • u) n = r • subMode s u n := by
  by_cases hn : n = 0
  · simp [subMode, hn]
  · simp only [subMode, hn, ↓reduceIte, Submodule.coe_smul_of_tower, lp.coeFn_smul, Pi.smul_apply,
      pairToC_smul]
    exact smul_comm ((freqSq n : ℝ) ^ (-s / 2)) r (pairToC (u.1 n))

private theorem conj_subMode_apply {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    (w : ↥(hermLpSubmodule d ι)) (n : Fin d → ℤ) (i : ι) :
    conj (subMode s w n i) = subMode s w (-n) i := by
  by_cases hn : n = 0
  · subst hn; simp [subMode]
  · have hneg : -n ≠ 0 := neg_ne_zero.mpr hn
    have hw := w.2.2 n
    have hi0 : w.1 n (i, 0) = w.1 (-n) (i, 0) := by
      simpa [realPairConj] using congrArg (fun x : RealPairFiber ι ↦ x (i, 0)) hw
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    have hi1 : -w.1 n (i, 1) = w.1 (-n) (i, 1) := by
      simpa [realPairConj, h10] using congrArg (fun x : RealPairFiber ι ↦ x (i, 1)) hw
    simp only [subMode, hn, hneg, ↓reduceIte, freqSq_neg, PiLp.smul_apply, Complex.real_smul,
      pairToC, map_mul, Complex.conj_ofReal, map_add, conj_I, ← hi0, ← hi1, Complex.ofReal_neg]
    ring

private theorem weight_subMode {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    (w : ↥(hermLpSubmodule d ι)) (n : Fin d → ℤ) :
    w.1 n = if n = 0 then 0 else ((freqSq n : ℝ) ^ (s / 2)) • cToPair (subMode s w n) := by
  by_cases hn : n = 0
  · subst hn; simpa using w.2.1
  · have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    simp only [subMode, hn, ↓reduceIte, cToPair_smul, cToPair_pairToC, smul_smul,
      ← Real.rpow_add hpos]
    have hexp : s / 2 + -s / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, one_smul]

private theorem ext_subMode {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    {u v : ↥(hermLpSubmodule d ι)} (h : ∀ n : Fin d → ℤ, subMode s u n = subMode s v n) :
    u = v := by
  apply Subtype.ext; ext n
  rw [weight_subMode s u n, weight_subMode s v n, h n]

private theorem inner_subMode {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    (u v : ↥(hermLpSubmodule d ι)) (n : Fin d → ℤ) :
    ⟪u.1 n, v.1 n⟫_ℝ = (freqSq n : ℝ) ^ s * (⟪subMode s u n, subMode s v n⟫_ℂ).re := by
  rw [weight_subMode s u n, weight_subMode s v n]
  by_cases hn : n = 0
  · subst hn; simp [subMode]
  · have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    simp only [hn, ↓reduceIte, real_inner_smul_left, real_inner_smul_right, inner_cToPair]
    rw [← mul_assoc, ← Real.rpow_add hpos, add_halves]

private theorem hasSum_inner_subMode {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    (u v : ↥(hermLpSubmodule d ι)) :
    HasSum (fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * (⟪subMode s u n, subMode s v n⟫_ℂ).re)
      ⟪u, v⟫_ℝ :=
  (lp.hasSum_inner (𝕜 := ℝ) u.1 v.1).congr_fun fun n ↦ (inner_subMode s u v n).symm

private theorem hasSum_norm_sq_subMode {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    (u : ↥(hermLpSubmodule d ι)) :
    HasSum (fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖subMode s u n‖ ^ 2) (‖u‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  refine (hasSum_inner_subMode s u u).congr_fun fun n ↦ ?_
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private theorem norm_subMode_sq_le {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    {n : Fin d → ℤ} (hn : n ≠ 0) (u : ↥(hermLpSubmodule d ι)) :
    (freqSq n : ℝ) ^ s * ‖subMode s u n‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hsum := hasSum_norm_sq_subMode s u
  have _hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
  rw [← hsum.tsum_eq]
  exact hsum.summable.le_tsum n fun m _ ↦ by positivity

private theorem continuous_subMode {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ) (n : Fin d → ℤ) :
    Continuous (fun u : ↥(hermLpSubmodule d ι) ↦ subMode s u n) := by
  by_cases hn : n = 0
  · subst hn
    have heq : (fun u : ↥(hermLpSubmodule d ι) ↦ subMode s u 0) = fun _ ↦ 0 :=
      funext fun u ↦ subMode_zero s u
    rw [heq]; exact continuous_const
  · let ev := lp.evalCLM ℝ (fun _ : Fin d → ℤ ↦ RealPairFiber ι) 2 n
    have heq : (fun u : ↥(hermLpSubmodule d ι) ↦ subMode s u n) =
        fun u ↦ ((freqSq n : ℝ) ^ (-s / 2) : ℝ) • pairToCCLM ι (ev u.1) := by
      funext u; simp [subMode, hn, pairToCCLM, ev]
    rw [heq]
    exact ((pairToCCLM ι).continuous.comp (ev.continuous.comp continuous_subtype_val)).const_smul
      ((freqSq n : ℝ) ^ (-s / 2) : ℝ)

private def mkSubOfModes {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    (c : (Fin d → ℤ) → EuclideanSpace ℂ ι) (hc0 : c 0 = 0)
    (hherm : ∀ (n : Fin d → ℤ) (i : ι), conj (c n i) = c (-n) i)
    (hsum : Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖c n‖ ^ 2) :
    ↥(hermLpSubmodule d ι) :=
  let seq : (Fin d → ℤ) → RealPairFiber ι :=
    fun n ↦ if n = 0 then 0 else ((freqSq n : ℝ) ^ (s / 2)) • cToPair (c n)
  have hmem : Memℓp seq 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine hsum.congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [seq, hc0]
    · have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
      simp only [seq, hn, ↓reduceIte, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), norm_cToPair]
      norm_num
      rw [mul_pow, ← Real.rpow_natCast ((freqSq n : ℝ) ^ (s / 2)) 2, ← Real.rpow_mul hpos.le]
      ring_nf
  ⟨⟨seq, hmem⟩, ⟨by simp [seq], fun n ↦ by
    by_cases hn : n = 0
    · subst hn; ext ⟨i, k⟩; fin_cases k <;> simp [seq, realPairConj]
    · have hneg : -n ≠ 0 := neg_ne_zero.mpr hn
      ext ⟨i, k⟩
      have hhi := hherm n i
      have hre := congrArg Complex.re hhi
      have him := congrArg Complex.im hhi
      simp only [Complex.conj_re, Complex.conj_im] at hre him
      fin_cases k
      · simp [seq, hn, hneg, realPairConj, cToPair, ← hre]
      · simp [seq, hn, hneg, realPairConj, cToPair, ← him]⟩⟩

private theorem subMode_mkSubOfModes {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    (c : (Fin d → ℤ) → EuclideanSpace ℂ ι) (hc0 : c 0 = 0)
    (hherm : ∀ (n : Fin d → ℤ) (i : ι), conj (c n i) = c (-n) i)
    (hsum : Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖c n‖ ^ 2) (n : Fin d → ℤ) :
    subMode s (mkSubOfModes s c hc0 hherm hsum) n = c n := by
  by_cases hn : n = 0
  · subst hn; simp [subMode, hc0]
  · have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    simp only [subMode, mkSubOfModes, hn, ↓reduceIte, pairToC_smul, pairToC_cToPair, smul_smul,
      ← Real.rpow_add hpos]
    have hexp : -s / 2 + s / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, one_smul]

/-! ### 2. Homogeneous Periodic Sobolev Spaces `Hdot` and `HdotMat` -/

/-- Mean-zero periodic homogeneous Sobolev Hilbert space $\dot{H}^s(\mathbb{T}^d; \mathbb{R}^d)$
for $s \in \mathbb{R}$, realized via weighted Hermitian Fourier modes $w_n = |n|^s \hat{u}(n)$. -/
structure Hdot (d : ℕ) (s : ℝ) where
  /-- Underlying weighted Hermitian $\ell^2$ sequence. -/
  toSub : ↥(hermLpSubmodule d (Fin d))

/-- Mean-zero periodic homogeneous matrix Sobolev Hilbert space
$\dot{H}^s(\mathbb{T}^d; (\mathbb{R}^d)^{\otimes 2})$ for $s \in \mathbb{R}$. -/
structure HdotMat (d : ℕ) (s : ℝ) where
  /-- Underlying weighted Hermitian $\ell^2$ sequence. -/
  toSub : ↥(hermLpSubmodule d (Fin d × Fin d))

namespace Hdot

instance instNormedAddCommGroup {d : ℕ} {s : ℝ} : NormedAddCommGroup (Hdot d s) where
  norm u := ‖u.toSub‖
  dist u v := dist u.toSub v.toSub
  zero := ⟨0⟩
  add u v := ⟨u.toSub + v.toSub⟩
  neg u := ⟨-u.toSub⟩
  sub u v := ⟨u.toSub - v.toSub⟩
  nsmul k u := ⟨k • u.toSub⟩
  zsmul k u := ⟨k • u.toSub⟩
  add_assoc _ _ _ := congrArg Hdot.mk (add_assoc _ _ _)
  zero_add _ := congrArg Hdot.mk (zero_add _)
  add_zero _ := congrArg Hdot.mk (add_zero _)
  neg_add_cancel _ := congrArg Hdot.mk (neg_add_cancel _)
  add_comm _ _ := congrArg Hdot.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg Hdot.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg Hdot.mk (zero_smul ℕ _)
  nsmul_succ _ _ := congrArg Hdot.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg Hdot.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg Hdot.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg Hdot.mk (SubNegMonoid.zsmul_neg' _ _)
  dist_self u := dist_self u.toSub
  dist_comm u v := dist_comm u.toSub v.toSub
  dist_triangle u v w := dist_triangle u.toSub v.toSub w.toSub
  dist_eq u v := dist_eq_norm_neg_add u.toSub v.toSub
  eq_of_dist_eq_zero {u v} h := by
    cases u; cases v; exact congrArg Hdot.mk (eq_of_dist_eq_zero h)

instance instNormedSpace {d : ℕ} {s : ℝ} : NormedSpace ℝ (Hdot d s) where
  smul r u := ⟨r • u.toSub⟩
  one_smul _ := congrArg Hdot.mk (one_smul ℝ _)
  mul_smul _ _ _ := congrArg Hdot.mk (mul_smul _ _ _)
  smul_zero _ := congrArg Hdot.mk (smul_zero _)
  smul_add _ _ _ := congrArg Hdot.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg Hdot.mk (add_smul _ _ _)
  zero_smul _ := congrArg Hdot.mk (zero_smul ℝ _)
  norm_smul_le r u := norm_smul_le r u.toSub

instance instInnerProductSpace {d : ℕ} {s : ℝ} : InnerProductSpace ℝ (Hdot d s) where
  inner u v := ⟪u.toSub, v.toSub⟫_ℝ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.toSub
  conj_inner_symm u v := inner_conj_symm u.toSub v.toSub
  add_left u v w := inner_add_left u.toSub v.toSub w.toSub
  smul_left u v r := inner_smul_left u.toSub v.toSub r

/-- Isometric linear equivalence between `Hdot d s` and `hermLpSubmodule d (Fin d)`. -/
def toSubIso {d : ℕ} {s : ℝ} : Hdot d s ≃ₗᵢ[ℝ] ↥(hermLpSubmodule d (Fin d)) where
  toFun := Hdot.toSub
  invFun := Hdot.mk
  left_inv u := by cases u; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace {d : ℕ} {s : ℝ} : CompleteSpace (Hdot d s) :=
  (completeSpace_congr (e := toSubIso.toEquiv) toSubIso.isometry.isUniformEmbedding).mpr
    inferInstance

instance instSecondCountableTopology {d : ℕ} {s : ℝ} : SecondCountableTopology (Hdot d s) :=
  toSubIso.toHomeomorph.isEmbedding.secondCountableTopology

instance instSeparableSpace {d : ℕ} {s : ℝ} : TopologicalSpace.SeparableSpace (Hdot d s) :=
  TopologicalSpace.SecondCountableTopology.to_separableSpace

instance instMeasurableSpace {d : ℕ} {s : ℝ} : MeasurableSpace (Hdot d s) :=
  borel (Hdot d s)

instance instBorelSpace {d : ℕ} {s : ℝ} : BorelSpace (Hdot d s) := ⟨rfl⟩

/-- Complex Fourier coefficient $\hat{u}(n) \in \mathbb{C}^d$ of $u \in \dot{H}^s(\mathbb{T}^d)$. -/
def fourierCoeff {d : ℕ} {s : ℝ} (u : Hdot d s) (n : Fin d → ℤ) : CVec d :=
  subMode s u.toSub n

@[simp]
theorem fourierCoeff_zero {d : ℕ} {s : ℝ} (u : Hdot d s) :
    Hdot.fourierCoeff u 0 = 0 :=
  subMode_zero s u.toSub

@[simp]
theorem fourierCoeff_zero_elem {d : ℕ} {s : ℝ} (n : Fin d → ℤ) :
    Hdot.fourierCoeff (0 : Hdot d s) n = 0 :=
  subMode_zero_elem s n

@[simp]
theorem fourierCoeff_add {d : ℕ} {s : ℝ} (u v : Hdot d s) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (u + v) n = Hdot.fourierCoeff u n + Hdot.fourierCoeff v n :=
  subMode_add s u.toSub v.toSub n

@[simp]
theorem fourierCoeff_sub {d : ℕ} {s : ℝ} (u v : Hdot d s) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (u - v) n = Hdot.fourierCoeff u n - Hdot.fourierCoeff v n :=
  subMode_sub s u.toSub v.toSub n

@[simp]
theorem fourierCoeff_neg {d : ℕ} {s : ℝ} (u : Hdot d s) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (-u) n = -Hdot.fourierCoeff u n :=
  subMode_neg s u.toSub n

@[simp]
theorem fourierCoeff_smul {d : ℕ} {s : ℝ} (r : ℝ) (u : Hdot d s) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (r • u) n = r • Hdot.fourierCoeff u n :=
  subMode_smul s r u.toSub n

theorem cvecConj_fourierCoeff {d : ℕ} {s : ℝ} (u : Hdot d s) (n : Fin d → ℤ) :
    cvecConj (Hdot.fourierCoeff u n) = Hdot.fourierCoeff u (-n) := by
  ext i
  rw [cvecConj_apply]
  exact conj_subMode_apply s u.toSub n i

@[ext]
theorem ext_fourierCoeff {d : ℕ} {s : ℝ} {u v : Hdot d s}
    (h : ∀ n : Fin d → ℤ, Hdot.fourierCoeff u n = Hdot.fourierCoeff v n) : u = v := by
  cases u; cases v; exact congrArg Hdot.mk (ext_subMode s h)

theorem summable_fourierCoeff {d : ℕ} {s : ℝ} (u : Hdot d s) :
    Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff u n‖ ^ 2 :=
  (hasSum_norm_sq_subMode s u.toSub).summable

theorem hasSum_inner {d : ℕ} {s : ℝ} (u v : Hdot d s) :
    HasSum (fun n : Fin d → ℤ ↦
      (freqSq n : ℝ) ^ s * (⟪Hdot.fourierCoeff u n, Hdot.fourierCoeff v n⟫_ℂ).re) ⟪u, v⟫_ℝ :=
  hasSum_inner_subMode s u.toSub v.toSub

theorem inner_eq_tsum {d : ℕ} {s : ℝ} (u v : Hdot d s) :
    ⟪u, v⟫_ℝ = ∑' n : Fin d → ℤ,
      (freqSq n : ℝ) ^ s * (⟪Hdot.fourierCoeff u n, Hdot.fourierCoeff v n⟫_ℂ).re :=
  (Hdot.hasSum_inner u v).tsum_eq.symm

theorem hasSum_norm_sq {d : ℕ} {s : ℝ} (u : Hdot d s) :
    HasSum (fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff u n‖ ^ 2) (‖u‖ ^ 2) :=
  hasSum_norm_sq_subMode s u.toSub

theorem norm_sq_eq_tsum {d : ℕ} {s : ℝ} (u : Hdot d s) :
    ‖u‖ ^ 2 = ∑' n : Fin d → ℤ, (freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff u n‖ ^ 2 :=
  (Hdot.hasSum_norm_sq u).tsum_eq.symm

theorem norm_fourierCoeff_sq_le {d : ℕ} {s : ℝ} {n : Fin d → ℤ} (hn : n ≠ 0) (u : Hdot d s) :
    (freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff u n‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  norm_subMode_sq_le s hn u.toSub

theorem continuous_fourierCoeff {d : ℕ} {s : ℝ} (n : Fin d → ℤ) :
    Continuous (fun u : Hdot d s ↦ Hdot.fourierCoeff u n) :=
  (continuous_subMode s n).comp toSubIso.continuous

/-- Construct an element of $\dot{H}^s(\mathbb{T}^d)$ from a mean-zero Hermitian Fourier mode
sequence with summable $\dot{H}^s$ energy. -/
def ofFourierModes {d : ℕ} {s : ℝ} (c : (Fin d → ℤ) → CVec d)
    (hc0 : c 0 = 0) (hherm : ∀ n : Fin d → ℤ, cvecConj (c n) = c (-n))
    (hsum : Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖c n‖ ^ 2) : Hdot d s :=
  ⟨mkSubOfModes s c hc0
    (fun n i ↦ by simpa [cvecConj_apply] using congrArg (fun v : CVec d ↦ v i) (hherm n)) hsum⟩

@[simp]
theorem fourierCoeff_ofFourierModes {d : ℕ} {s : ℝ} (c : (Fin d → ℤ) → CVec d)
    (hc0 : c 0 = 0) (hherm : ∀ n : Fin d → ℤ, cvecConj (c n) = c (-n))
    (hsum : Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖c n‖ ^ 2) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (Hdot.ofFourierModes c hc0 hherm hsum) n = c n :=
  subMode_mkSubOfModes s c hc0
    (fun m i ↦ by simpa [cvecConj_apply] using congrArg (fun v : CVec d ↦ v i) (hherm m)) hsum n

end Hdot

namespace HdotMat

instance instNormedAddCommGroup {d : ℕ} {s : ℝ} : NormedAddCommGroup (HdotMat d s) where
  norm F := ‖F.toSub‖
  dist F G := dist F.toSub G.toSub
  zero := ⟨0⟩
  add F G := ⟨F.toSub + G.toSub⟩
  neg F := ⟨-F.toSub⟩
  sub F G := ⟨F.toSub - G.toSub⟩
  nsmul k F := ⟨k • F.toSub⟩
  zsmul k F := ⟨k • F.toSub⟩
  add_assoc _ _ _ := congrArg HdotMat.mk (add_assoc _ _ _)
  zero_add _ := congrArg HdotMat.mk (zero_add _)
  add_zero _ := congrArg HdotMat.mk (add_zero _)
  neg_add_cancel _ := congrArg HdotMat.mk (neg_add_cancel _)
  add_comm _ _ := congrArg HdotMat.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg HdotMat.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg HdotMat.mk (zero_smul ℕ _)
  nsmul_succ _ _ := congrArg HdotMat.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg HdotMat.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg HdotMat.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg HdotMat.mk (SubNegMonoid.zsmul_neg' _ _)
  dist_self F := dist_self F.toSub
  dist_comm F G := dist_comm F.toSub G.toSub
  dist_triangle F G H := dist_triangle F.toSub G.toSub H.toSub
  dist_eq F G := dist_eq_norm_neg_add F.toSub G.toSub
  eq_of_dist_eq_zero {F G} h := by
    cases F; cases G; exact congrArg HdotMat.mk (eq_of_dist_eq_zero h)

instance instNormedSpace {d : ℕ} {s : ℝ} : NormedSpace ℝ (HdotMat d s) where
  smul r F := ⟨r • F.toSub⟩
  one_smul _ := congrArg HdotMat.mk (one_smul ℝ _)
  mul_smul _ _ _ := congrArg HdotMat.mk (mul_smul _ _ _)
  smul_zero _ := congrArg HdotMat.mk (smul_zero _)
  smul_add _ _ _ := congrArg HdotMat.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg HdotMat.mk (add_smul _ _ _)
  zero_smul _ := congrArg HdotMat.mk (zero_smul ℝ _)
  norm_smul_le r F := norm_smul_le r F.toSub

instance instInnerProductSpace {d : ℕ} {s : ℝ} : InnerProductSpace ℝ (HdotMat d s) where
  inner F G := ⟪F.toSub, G.toSub⟫_ℝ
  norm_sq_eq_re_inner F := norm_sq_eq_re_inner F.toSub
  conj_inner_symm F G := inner_conj_symm F.toSub G.toSub
  add_left F G H := inner_add_left F.toSub G.toSub H.toSub
  smul_left F G r := inner_smul_left F.toSub G.toSub r

/-- Isometric linear equivalence between `HdotMat d s` and `hermLpSubmodule d (Fin d × Fin d)`. -/
def toSubIso {d : ℕ} {s : ℝ} : HdotMat d s ≃ₗᵢ[ℝ] ↥(hermLpSubmodule d (Fin d × Fin d)) where
  toFun := HdotMat.toSub
  invFun := HdotMat.mk
  left_inv F := by cases F; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace {d : ℕ} {s : ℝ} : CompleteSpace (HdotMat d s) :=
  (completeSpace_congr (e := toSubIso.toEquiv) toSubIso.isometry.isUniformEmbedding).mpr
    inferInstance

instance instSecondCountableTopology {d : ℕ} {s : ℝ} : SecondCountableTopology (HdotMat d s) :=
  toSubIso.toHomeomorph.isEmbedding.secondCountableTopology

instance instSeparableSpace {d : ℕ} {s : ℝ} : TopologicalSpace.SeparableSpace (HdotMat d s) :=
  TopologicalSpace.SecondCountableTopology.to_separableSpace

instance instMeasurableSpace {d : ℕ} {s : ℝ} : MeasurableSpace (HdotMat d s) :=
  borel (HdotMat d s)

instance instBorelSpace {d : ℕ} {s : ℝ} : BorelSpace (HdotMat d s) := ⟨rfl⟩

/-- Complex Fourier coefficient $\hat{F}(n) \in (\mathbb{C}^d)^{\otimes 2}$ of
$F \in \dot{H}^s(\mathbb{T}^d; (\mathbb{R}^d)^{\otimes 2})$. -/
def fourierCoeff {d : ℕ} {s : ℝ} (F : HdotMat d s) (n : Fin d → ℤ) : CMat d :=
  subMode s F.toSub n

@[simp]
theorem fourierCoeff_zero {d : ℕ} {s : ℝ} (F : HdotMat d s) :
    HdotMat.fourierCoeff F 0 = 0 :=
  subMode_zero s F.toSub

@[simp]
theorem fourierCoeff_zero_elem {d : ℕ} {s : ℝ} (n : Fin d → ℤ) :
    HdotMat.fourierCoeff (0 : HdotMat d s) n = 0 :=
  subMode_zero_elem s n

@[simp]
theorem fourierCoeff_add {d : ℕ} {s : ℝ} (F G : HdotMat d s) (n : Fin d → ℤ) :
    HdotMat.fourierCoeff (F + G) n = HdotMat.fourierCoeff F n + HdotMat.fourierCoeff G n :=
  subMode_add s F.toSub G.toSub n

@[simp]
theorem fourierCoeff_sub {d : ℕ} {s : ℝ} (F G : HdotMat d s) (n : Fin d → ℤ) :
    HdotMat.fourierCoeff (F - G) n = HdotMat.fourierCoeff F n - HdotMat.fourierCoeff G n :=
  subMode_sub s F.toSub G.toSub n

@[simp]
theorem fourierCoeff_neg {d : ℕ} {s : ℝ} (F : HdotMat d s) (n : Fin d → ℤ) :
    HdotMat.fourierCoeff (-F) n = -HdotMat.fourierCoeff F n :=
  subMode_neg s F.toSub n

@[simp]
theorem fourierCoeff_smul {d : ℕ} {s : ℝ} (r : ℝ) (F : HdotMat d s) (n : Fin d → ℤ) :
    HdotMat.fourierCoeff (r • F) n = r • HdotMat.fourierCoeff F n :=
  subMode_smul s r F.toSub n

theorem cmatConj_fourierCoeff {d : ℕ} {s : ℝ} (F : HdotMat d s) (n : Fin d → ℤ) :
    cmatConj (HdotMat.fourierCoeff F n) = HdotMat.fourierCoeff F (-n) := by
  ext p; exact conj_subMode_apply s F.toSub n p

@[ext]
theorem ext_fourierCoeff {d : ℕ} {s : ℝ} {F G : HdotMat d s}
    (h : ∀ n : Fin d → ℤ, HdotMat.fourierCoeff F n = HdotMat.fourierCoeff G n) : F = G := by
  cases F; cases G; exact congrArg HdotMat.mk (ext_subMode s h)

theorem summable_fourierCoeff {d : ℕ} {s : ℝ} (F : HdotMat d s) :
    Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖HdotMat.fourierCoeff F n‖ ^ 2 :=
  (hasSum_norm_sq_subMode s F.toSub).summable

theorem hasSum_inner {d : ℕ} {s : ℝ} (F G : HdotMat d s) :
    HasSum (fun n : Fin d → ℤ ↦
      (freqSq n : ℝ) ^ s * (⟪HdotMat.fourierCoeff F n, HdotMat.fourierCoeff G n⟫_ℂ).re)
      ⟪F, G⟫_ℝ :=
  hasSum_inner_subMode s F.toSub G.toSub

theorem inner_eq_tsum {d : ℕ} {s : ℝ} (F G : HdotMat d s) :
    ⟪F, G⟫_ℝ = ∑' n : Fin d → ℤ,
      (freqSq n : ℝ) ^ s * (⟪HdotMat.fourierCoeff F n, HdotMat.fourierCoeff G n⟫_ℂ).re :=
  (HdotMat.hasSum_inner F G).tsum_eq.symm

theorem hasSum_norm_sq {d : ℕ} {s : ℝ} (F : HdotMat d s) :
    HasSum (fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖HdotMat.fourierCoeff F n‖ ^ 2) (‖F‖ ^ 2) :=
  hasSum_norm_sq_subMode s F.toSub

theorem norm_sq_eq_tsum {d : ℕ} {s : ℝ} (F : HdotMat d s) :
    ‖F‖ ^ 2 = ∑' n : Fin d → ℤ, (freqSq n : ℝ) ^ s * ‖HdotMat.fourierCoeff F n‖ ^ 2 :=
  (HdotMat.hasSum_norm_sq F).tsum_eq.symm

theorem norm_fourierCoeff_sq_le {d : ℕ} {s : ℝ} {n : Fin d → ℤ} (hn : n ≠ 0) (F : HdotMat d s) :
    (freqSq n : ℝ) ^ s * ‖HdotMat.fourierCoeff F n‖ ^ 2 ≤ ‖F‖ ^ 2 :=
  norm_subMode_sq_le s hn F.toSub

theorem continuous_fourierCoeff {d : ℕ} {s : ℝ} (n : Fin d → ℤ) :
    Continuous (fun F : HdotMat d s ↦ HdotMat.fourierCoeff F n) :=
  (continuous_subMode s n).comp toSubIso.continuous

/-- Construct an element of $\dot{H}^s(\mathbb{T}^d; (\mathbb{R}^d)^{\otimes 2})$ from a mean-zero
Hermitian matrix Fourier mode sequence with summable $\dot{H}^s$ energy. -/
def ofFourierModes {d : ℕ} {s : ℝ} (c : (Fin d → ℤ) → CMat d)
    (hc0 : c 0 = 0) (hherm : ∀ n : Fin d → ℤ, cmatConj (c n) = c (-n))
    (hsum : Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖c n‖ ^ 2) : HdotMat d s :=
  ⟨mkSubOfModes s c hc0
    (fun n p ↦ by simpa [cmatConj_apply] using congrArg (fun M : CMat d ↦ M p) (hherm n)) hsum⟩

@[simp]
theorem fourierCoeff_ofFourierModes {d : ℕ} {s : ℝ} (c : (Fin d → ℤ) → CMat d)
    (hc0 : c 0 = 0) (hherm : ∀ n : Fin d → ℤ, cmatConj (c n) = c (-n))
    (hsum : Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖c n‖ ^ 2) (n : Fin d → ℤ) :
    HdotMat.fourierCoeff (HdotMat.ofFourierModes c hc0 hherm hsum) n = c n :=
  subMode_mkSubOfModes s c hc0
    (fun m p ↦ by simpa [cmatConj_apply] using congrArg (fun M : CMat d ↦ M p) (hherm m)) hsum n

end HdotMat

/-! ### 3. Embeddings, Smooth Fields, and $L^2(\mathbb{T}^d)$ Parseval Equivalence -/

private theorem weight_mono_mul_sq {d : ℕ} {ι : Type} [Fintype ι] {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    {c : (Fin d → ℤ) → EuclideanSpace ℂ ι} (hc0 : c 0 = 0) (n : Fin d → ℤ) :
    (freqSq n : ℝ) ^ s₁ * ‖c n‖ ^ 2 ≤ (freqSq n : ℝ) ^ s₂ * ‖c n‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [hc0]
  · have h1 : (1 : ℝ) ≤ (freqSq n : ℝ) := Nat.one_le_cast.mpr (one_le_freqSq_iff.mpr hn)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 h) (sq_nonneg _)

/-- Continuous homogeneous Sobolev embedding $\dot{H}^{s_2}(\mathbb{T}^d) \hookrightarrow
\dot{H}^{s_1}(\mathbb{T}^d)$ for $s_1 \le s_2$. -/
def Hdot.embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) : Hdot d s₂ →L[ℝ] Hdot d s₁ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ Hdot.ofFourierModes (Hdot.fourierCoeff u) (Hdot.fourierCoeff_zero u)
        (Hdot.cvecConj_fourierCoeff u)
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (weight_mono_mul_sq h (Hdot.fourierCoeff_zero u)) (Hdot.summable_fourierCoeff u))
      map_add' := fun u v ↦ by ext n; simp
      map_smul' := fun r u ↦ by ext n; simp }
    1 fun u ↦ by
      let v : Hdot d s₁ := Hdot.ofFourierModes (Hdot.fourierCoeff u) (Hdot.fourierCoeff_zero u)
        (Hdot.cvecConj_fourierCoeff u)
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (weight_mono_mul_sq h (Hdot.fourierCoeff_zero u)) (Hdot.summable_fourierCoeff u))
      change ‖v‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [Hdot.norm_sq_eq_tsum, Hdot.norm_sq_eq_tsum u]
        simp only [v, Hdot.fourierCoeff_ofFourierModes]
        exact Summable.tsum_le_tsum (weight_mono_mul_sq h (Hdot.fourierCoeff_zero u))
          (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
            (weight_mono_mul_sq h (Hdot.fourierCoeff_zero u)) (Hdot.summable_fourierCoeff u))
          (Hdot.summable_fourierCoeff u)
      nlinarith [norm_nonneg v, norm_nonneg u]

@[simp]
theorem Hdot.fourierCoeff_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : Hdot d s₂)
    (n : Fin d → ℤ) : Hdot.fourierCoeff (Hdot.embed h u) n = Hdot.fourierCoeff u n :=
  Hdot.fourierCoeff_ofFourierModes (Hdot.fourierCoeff u) (Hdot.fourierCoeff_zero u)
    (Hdot.cvecConj_fourierCoeff u) _ n

theorem Hdot.norm_embed_le {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : Hdot d s₂) :
    ‖Hdot.embed h u‖ ≤ ‖u‖ := by
  simpa using (Hdot.embed h).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u

/-- Continuous homogeneous matrix Sobolev embedding $\dot{H}^{s_2}(\mathbb{T}^d;
(\mathbb{R}^d)^{\otimes 2}) \hookrightarrow \dot{H}^{s_1}(\mathbb{T}^d;
(\mathbb{R}^d)^{\otimes 2})$ for $s_1 \le s_2$. -/
def HdotMat.embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) : HdotMat d s₂ →L[ℝ] HdotMat d s₁ :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ HdotMat.ofFourierModes (HdotMat.fourierCoeff F) (HdotMat.fourierCoeff_zero F)
        (HdotMat.cmatConj_fourierCoeff F)
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (weight_mono_mul_sq h (HdotMat.fourierCoeff_zero F)) (HdotMat.summable_fourierCoeff F))
      map_add' := fun F G ↦ by ext n; simp
      map_smul' := fun r F ↦ by ext n; simp }
    1 fun F ↦ by
      let G : HdotMat d s₁ := HdotMat.ofFourierModes (HdotMat.fourierCoeff F)
        (HdotMat.fourierCoeff_zero F) (HdotMat.cmatConj_fourierCoeff F)
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (weight_mono_mul_sq h (HdotMat.fourierCoeff_zero F)) (HdotMat.summable_fourierCoeff F))
      change ‖G‖ ≤ 1 * ‖F‖
      rw [one_mul]
      have hsq : ‖G‖ ^ 2 ≤ ‖F‖ ^ 2 := by
        rw [HdotMat.norm_sq_eq_tsum, HdotMat.norm_sq_eq_tsum F]
        simp only [G, HdotMat.fourierCoeff_ofFourierModes]
        exact Summable.tsum_le_tsum (weight_mono_mul_sq h (HdotMat.fourierCoeff_zero F))
          (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
            (weight_mono_mul_sq h (HdotMat.fourierCoeff_zero F)) (HdotMat.summable_fourierCoeff F))
          (HdotMat.summable_fourierCoeff F)
      nlinarith [norm_nonneg G, norm_nonneg F]

@[simp]
theorem HdotMat.fourierCoeff_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (F : HdotMat d s₂)
    (n : Fin d → ℤ) : HdotMat.fourierCoeff (HdotMat.embed h F) n = HdotMat.fourierCoeff F n :=
  HdotMat.fourierCoeff_ofFourierModes (HdotMat.fourierCoeff F) (HdotMat.fourierCoeff_zero F)
    (HdotMat.cmatConj_fourierCoeff F) _ n

theorem HdotMat.norm_embed_le {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (F : HdotMat d s₂) :
    ‖HdotMat.embed h F‖ ≤ ‖F‖ := by
  simpa using (HdotMat.embed h).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) F

private theorem summable_smooth_modes {d : ℕ} {ι : Type} [Fintype ι] (s : ℝ)
    {g : Torus d → EuclideanSpace ℝ ι} (hg : ∀ i : ι, IsSmoothScalar (fun z ↦ g z i))
    {c : (Fin d → ℤ) → EuclideanSpace ℂ ι}
    (hc : ∀ n i, c n i = mFourierCoeff (fun z ↦ (g z i : ℂ)) n) (hc0 : c 0 = 0) :
    Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖c n‖ ^ 2 := by
  let k : ℕ := ⌈max s 0⌉₊
  have hcoord : ∀ i : ι, Summable fun n : Fin d → ℤ ↦
      (1 + (freqSq n : ℝ)) ^ k * ‖mFourierCoeff (fun z ↦ (g z i : ℂ)) n‖ ^ 2 := by
    intro i
    obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
      (hg i).continuous.continuousOn
    have hbd : ∀ n : Fin d → ℤ, ‖mFourierCoeff (fun z ↦ (g z i : ℂ)) n‖ ≤ max M 0 := fun n ↦
      TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ by
        rw [Complex.norm_real]
        exact (hM z (Set.mem_univ z)).trans (le_max_left _ _)) n
    have hdec := (TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
      ((isSmoothScalar_def _).mp (hg i)) zero_le_one (2 * k)).mul_left (max M 0 * (2 + (d : ℝ)) ^ k)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdec
    have hfreq : 1 + (freqSq n : ℝ) ≤ (2 + (d : ℝ)) * (1 + 1 * ‖n‖) ^ 2 := by
      have h1 := freqSq_le_card_mul_norm_pi_sq n
      nlinarith [norm_nonneg n, sq_nonneg ‖n‖]
    have hpow : (1 + (freqSq n : ℝ)) ^ k ≤ (2 + (d : ℝ)) ^ k * (1 + 1 * ‖n‖) ^ (2 * k) := by
      calc (1 + (freqSq n : ℝ)) ^ k ≤ ((2 + (d : ℝ)) * (1 + 1 * ‖n‖) ^ 2) ^ k :=
            pow_le_pow_left₀ (by positivity) hfreq k
        _ = (2 + (d : ℝ)) ^ k * (1 + 1 * ‖n‖) ^ (2 * k) := by rw [mul_pow, ← pow_mul]
    have hsq : ‖mFourierCoeff (fun z ↦ (g z i : ℂ)) n‖ ^ 2 ≤
        max M 0 * ‖mFourierCoeff (fun z ↦ (g z i : ℂ)) n‖ := by
      have h := hbd n; nlinarith [norm_nonneg (mFourierCoeff (fun z ↦ (g z i : ℂ)) n)]
    calc (1 + (freqSq n : ℝ)) ^ k * ‖mFourierCoeff (fun z ↦ (g z i : ℂ)) n‖ ^ 2
        ≤ ((2 + (d : ℝ)) ^ k * (1 + 1 * ‖n‖) ^ (2 * k)) *
            (max M 0 * ‖mFourierCoeff (fun z ↦ (g z i : ℂ)) n‖) :=
          mul_le_mul hpow hsq (by positivity) (by positivity)
      _ = max M 0 * (2 + (d : ℝ)) ^ k *
            (‖mFourierCoeff (fun z ↦ (g z i : ℂ)) n‖ * (1 + 1 * ‖n‖) ^ (2 * k)) := by ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i)
  by_cases hn : n = 0
  · subst hn
    rw [hc0, norm_zero, sq, mul_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · have h1 : (1 : ℝ) ≤ (freqSq n : ℝ) := Nat.one_le_cast.mpr (one_le_freqSq_iff.mpr hn)
    have hs : s ≤ (k : ℝ) := (le_max_left s 0).trans (Nat.le_ceil _)
    have hw : (freqSq n : ℝ) ^ s ≤ (1 + (freqSq n : ℝ)) ^ k := by
      calc (freqSq n : ℝ) ^ s ≤ (freqSq n : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hs
        _ = (freqSq n : ℝ) ^ k := Real.rpow_natCast _ k
        _ ≤ (1 + (freqSq n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    have hcn : ‖c n‖ ^ 2 = ∑ i : ι, ‖mFourierCoeff (fun z ↦ (g z i : ℂ)) n‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hc n i]
    calc (freqSq n : ℝ) ^ s * ‖c n‖ ^ 2
        ≤ (1 + (freqSq n : ℝ)) ^ k * ‖c n‖ ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = ∑ i : ι, (1 + (freqSq n : ℝ)) ^ k * ‖mFourierCoeff (fun z ↦ (g z i : ℂ)) n‖ ^ 2 := by
          rw [hcn, Finset.mul_sum]

/-- Embed a smooth mean-zero periodic vector field $f \in C^\infty(\mathbb{T}^d; \mathbb{R}^d)$
into $\dot{H}^s(\mathbb{T}^d)$. -/
def Hdot.ofSmooth {d : ℕ} (s : ℝ) (f : Torus d → Vec d) (hf : IsSmoothVec f)
    (h0 : vecFourierCoeff f 0 = 0) : Hdot d s :=
  Hdot.ofFourierModes (vecFourierCoeff f) h0 (cvecConj_vecFourierCoeff f)
    (summable_smooth_modes s ((isSmoothVec_def f).mp hf)
      (fun n i ↦ vecFourierCoeff_apply f n i) h0)

@[simp]
theorem Hdot.fourierCoeff_ofSmooth {d : ℕ} (s : ℝ) (f : Torus d → Vec d) (hf : IsSmoothVec f)
    (h0 : vecFourierCoeff f 0 = 0) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (Hdot.ofSmooth s f hf h0) n = vecFourierCoeff f n :=
  Hdot.fourierCoeff_ofFourierModes (vecFourierCoeff f) h0 (cvecConj_vecFourierCoeff f) _ n

/-- Embed a smooth mean-zero periodic matrix field $F \in C^\infty(\mathbb{T}^d;
(\mathbb{R}^d)^{\otimes 2})$ into $\dot{H}^s(\mathbb{T}^d; (\mathbb{R}^d)^{\otimes 2})$. -/
def HdotMat.ofSmooth {d : ℕ} (s : ℝ) (F : Torus d → Mat d) (hF : IsSmoothMat F)
    (h0 : matFourierCoeff F 0 = 0) : HdotMat d s :=
  HdotMat.ofFourierModes (matFourierCoeff F) h0 (cmatConj_matFourierCoeff F)
    (summable_smooth_modes s ((isSmoothMat_def F).mp hF)
      (fun n p ↦ matFourierCoeff_apply F n p) h0)

@[simp]
theorem HdotMat.fourierCoeff_ofSmooth {d : ℕ} (s : ℝ) (F : Torus d → Mat d) (hF : IsSmoothMat F)
    (h0 : matFourierCoeff F 0 = 0) (n : Fin d → ℤ) :
    HdotMat.fourierCoeff (HdotMat.ofSmooth s F hF h0) n = matFourierCoeff F n :=
  HdotMat.fourierCoeff_ofFourierModes (matFourierCoeff F) h0 (cmatConj_matFourierCoeff F) _ n

private theorem norm_mFourier_le_one {d : ℕ} (n : Fin d → ℤ) (z : Torus d) :
    ‖mFourier n z‖ ≤ 1 := by
  calc ‖mFourier n z‖ ≤ ‖mFourier n‖ := ContinuousMap.norm_coe_le_norm (mFourier n) z
    _ = 1 := UnitAddTorus.mFourier_norm

private theorem re_vecFourierCoeff_eq_torusCosCoeff {d : ℕ} {f : Torus d → Vec d}
    (hf : Integrable f) (n : Fin d → ℤ) (i : Fin d) :
    (vecFourierCoeff f n i).re = UnitAddTorus.torusCosCoeff f n i := by
  let proj : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hfi : Integrable (fun z : Torus d ↦ f z i) := proj.integrable_comp hf
  have hint : Integrable (fun z : Torus d ↦ mFourier (-n) z • (f z i : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hfi).bdd_smul 1
      (mFourier (-n)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ norm_mFourier_le_one (-n) z)
  have hproj := UnitAddTorus.torusCosCoeff_comp_clm proj hf n
  change UnitAddTorus.torusCosCoeff (fun z ↦ f z i) n = UnitAddTorus.torusCosCoeff f n i at hproj
  rw [← hproj, vecFourierCoeff_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    show (∫ z, mFourier (-n) z • (f z i : ℂ)).re =
      Complex.reCLM (∫ z, mFourier (-n) z • (f z i : ℂ)) from rfl,
    ← Complex.reCLM.integral_comp_comm hint, UnitAddTorus.torusCosCoeff_def]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Complex.mul_re, smul_eq_mul])

private theorem im_vecFourierCoeff_eq_torusSinCoeff {d : ℕ} {f : Torus d → Vec d}
    (hf : Integrable f) (n : Fin d → ℤ) (i : Fin d) :
    (vecFourierCoeff f n i).im = UnitAddTorus.torusSinCoeff f n i := by
  let proj : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hfi : Integrable (fun z : Torus d ↦ f z i) := proj.integrable_comp hf
  have hint : Integrable (fun z : Torus d ↦ mFourier (-n) z • (f z i : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hfi).bdd_smul 1
      (mFourier (-n)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ norm_mFourier_le_one (-n) z)
  have hproj := UnitAddTorus.torusSinCoeff_comp_clm proj hf n
  change UnitAddTorus.torusSinCoeff (fun z ↦ f z i) n = UnitAddTorus.torusSinCoeff f n i at hproj
  rw [← hproj, vecFourierCoeff_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    show (∫ z, mFourier (-n) z • (f z i : ℂ)).im =
      Complex.imCLM (∫ z, mFourier (-n) z • (f z i : ℂ)) from rfl,
    ← Complex.imCLM.integral_comp_comm hint, UnitAddTorus.torusSinCoeff_def]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Complex.mul_im, smul_eq_mul])

private theorem inner_vecFourierCoeff_re_eq_torusCoeff {d : ℕ} {f g : Torus d → Vec d}
    (hf : Integrable f) (hg : Integrable g) (n : Fin d → ℤ) :
    (⟪vecFourierCoeff f n, vecFourierCoeff g n⟫_ℂ).re =
      ⟪UnitAddTorus.torusCosCoeff f n, UnitAddTorus.torusCosCoeff g n⟫_ℝ +
        ⟪UnitAddTorus.torusSinCoeff f n, UnitAddTorus.torusSinCoeff g n⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
    re_vecFourierCoeff_eq_torusCosCoeff hf n i, re_vecFourierCoeff_eq_torusCosCoeff hg n i,
    im_vecFourierCoeff_eq_torusSinCoeff hf n i, im_vecFourierCoeff_eq_torusSinCoeff hg n i,
    RCLike.inner_apply, conj_trivial]
  ring

private theorem norm_vecFourierCoeff_sq_eq_torusCoeff {d : ℕ} {f : Torus d → Vec d}
    (hf : Integrable f) (n : Fin d → ℤ) :
    ‖vecFourierCoeff f n‖ ^ 2 =
      ‖UnitAddTorus.torusCosCoeff f n‖ ^ 2 + ‖UnitAddTorus.torusSinCoeff f n‖ ^ 2 := by
  have h := inner_vecFourierCoeff_re_eq_torusCoeff hf hf n
  rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact_mod_cast h

/-- Parseval identity at $s = 0$ on smooth mean-zero vector fields:
$\langle f, g \rangle_{\dot{H}^0} = \int_{\mathbb{T}^d} \langle f(z), g(z) \rangle_{\mathbb{R}}
\,\mathrm{d}z$. -/
theorem Hdot.inner_ofSmooth_zero {d : ℕ} {f g : Torus d → Vec d}
    (hf : IsSmoothVec f) (hf0 : vecFourierCoeff f 0 = 0)
    (hg : IsSmoothVec g) (hg0 : vecFourierCoeff g 0 = 0) :
    ⟪Hdot.ofSmooth 0 f hf hf0, Hdot.ofSmooth 0 g hg hg0⟫_ℝ =
      ∫ z : Torus d, ⟪f z, g z⟫_ℝ := by
  have hflp : MemLp f 2 (volume : Measure (Torus d)) :=
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hglp : MemLp g 2 (volume : Measure (Torus d)) :=
    hg.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  let fL := hflp.toLp f
  let gL := hglp.toLp g
  have hparseval := UnitAddTorus.hasSum_inner_torusCoeff fL gL
  have hterm : (fun n : Fin d → ℤ ↦
        (freqSq n : ℝ) ^ (0 : ℝ) *
          (⟪Hdot.fourierCoeff (Hdot.ofSmooth 0 f hf hf0) n,
            Hdot.fourierCoeff (Hdot.ofSmooth 0 g hg hg0) n⟫_ℂ).re) =
      fun n ↦ ⟪UnitAddTorus.torusCosCoeff fL n, UnitAddTorus.torusCosCoeff gL n⟫_ℝ +
        ⟪UnitAddTorus.torusSinCoeff fL n, UnitAddTorus.torusSinCoeff gL n⟫_ℝ := by
    funext n
    rw [Real.rpow_zero, one_mul, Hdot.fourierCoeff_ofSmooth, Hdot.fourierCoeff_ofSmooth,
      inner_vecFourierCoeff_re_eq_torusCoeff hf.integrable hg.integrable n,
      UnitAddTorus.torusCosCoeff_congr_ae (hflp.coeFn_toLp),
      UnitAddTorus.torusCosCoeff_congr_ae (hglp.coeFn_toLp),
      UnitAddTorus.torusSinCoeff_congr_ae (hflp.coeFn_toLp),
      UnitAddTorus.torusSinCoeff_congr_ae (hglp.coeFn_toLp)]
  have hint : ⟪fL, gL⟫_ℝ = ∫ z : Torus d, ⟪f z, g z⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hflp.coeFn_toLp, hglp.coeFn_toLp] with z hfz hgz
    rw [hfz, hgz]
  exact (Hdot.hasSum_inner _ _).unique (hterm ▸ hint ▸ hparseval)

/-- Plancherel identity at $s = 0$ on smooth mean-zero vector fields:
$\|f\|_{\dot{H}^0}^2 = \int_{\mathbb{T}^d} \|f(z)\|^2 \,\mathrm{d}z$. -/
theorem Hdot.norm_ofSmooth_zero_sq {d : ℕ} {f : Torus d → Vec d}
    (hf : IsSmoothVec f) (hf0 : vecFourierCoeff f 0 = 0) :
    ‖Hdot.ofSmooth 0 f hf hf0‖ ^ 2 = ∫ z : Torus d, ‖f z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Hdot.inner_ofSmooth_zero hf hf0 hf hf0]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ real_inner_self_eq_norm_sq (f z))

private def lpCastMeasure {d : ℕ} {μ₁ μ₂ : Measure (Torus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {d : ℕ} {μ₁ μ₂ : Measure (Torus d)} (h : μ₁ = μ₂)
    (g : Lp ℂ 2 μ₁) (n : Fin d → ℤ) :
    mFourierCoeff (lpCastMeasure h g) n = mFourierCoeff g n := by
  subst h; rfl

private def mFourierReprTorus {d : ℕ} :
    Lp ℂ 2 (volume : Measure (Torus d)) ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))).trans
    mFourierBasis.repr

private theorem mFourierCoeff_mFourierReprTorus_symm {d : ℕ}
    (c : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    mFourierCoeff (mFourierReprTorus.symm c) n = c n := by
  have h1 := mFourierBasis_repr
    (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))
      (mFourierReprTorus.symm c)) n
  rw [mFourierCoeff_lpCastMeasure] at h1
  simpa [mFourierReprTorus] using h1.symm

private def coordSeqZero {d : ℕ} (u : Hdot d 0) (i : Fin d) : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  let seq : (Fin d → ℤ) → ℂ := fun n ↦ Hdot.fourierCoeff u n i
  have hmem : Memℓp seq 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (Hdot.summable_fourierCoeff u)
    have hi : ‖Hdot.fourierCoeff u n i‖ ≤ ‖Hdot.fourierCoeff u n‖ :=
      PiLp.norm_apply_le (Hdot.fourierCoeff u n) i
    have hsq : ‖Hdot.fourierCoeff u n i‖ ^ 2 ≤ ‖Hdot.fourierCoeff u n‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hi 2
    simpa [seq] using hsq
  ⟨seq, hmem⟩

private theorem coeFn_finset_sum_lp {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Lp (Vec d) 2 (volume : Measure (Torus d))) :
    ((∑ j ∈ s, g j : Lp (Vec d) 2 (volume : Measure (Torus d))) : Torus d → Vec d) =ᵐ[volume]
      fun z ↦ ∑ j ∈ s, g j z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume : Measure (Torus d))] with _ hz
    simpa only [Finset.sum_empty, Pi.zero_apply] using hz
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (g a) (∑ j ∈ s, g j), ih] with _ hadd hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hadd.trans (by rw [Pi.add_apply, hih])

private def toL2Raw {d : ℕ} (u : Hdot d 0) : Lp (Vec d) 2 (volume : Measure (Torus d)) :=
  ∑ i : Fin d,
    (Complex.reCLM.smulRight (EuclideanSpace.single i (1 : ℝ))).compLpL 2 volume
      (mFourierReprTorus.symm (coordSeqZero u i))

private theorem vecFourierCoeff_toL2Raw {d : ℕ} (u : Hdot d 0) (n : Fin d → ℤ) :
    vecFourierCoeff (toL2Raw u) n = Hdot.fourierCoeff u n := by
  ext i
  let g (j : Fin d) := mFourierReprTorus.symm (coordSeqZero u j)
  have hg_im : ∀ᵐ z : Torus d, (g i z).im = 0 := by
    let gConj := (Complex.conjCLE.toContinuousLinearMap).compLpL 2 volume (g i)
    have hEq : gConj = g i := UnitAddTorus.eq_of_mFourierCoeff_eq fun m ↦ by
      have h1 : mFourierCoeff gConj m = conj (mFourierCoeff (g i) (-m)) := by
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
        refine integral_congr_ae (((Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL (g i)).mono
          fun z hz ↦ ?_)
        dsimp only at hz ⊢
        rw [hz, neg_neg]
        simp [smul_eq_mul, UnitAddTorus.mFourier_neg]
      rw [h1, mFourierCoeff_mFourierReprTorus_symm, mFourierCoeff_mFourierReprTorus_symm]
      have hhm := congrArg (fun v : CVec d ↦ conj (v i)) (Hdot.cvecConj_fourierCoeff u m)
      simpa [coordSeqZero, cvecConj_apply] using hhm.symm
    have hae : (gConj : Torus d → ℂ) =ᵐ[volume] g i := by rw [hEq]
    filter_upwards [hae, (Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL (g i)] with z h1 h2
    have him : -(g i z).im = (g i z).im := by simpa using congrArg Complex.im (h2.symm.trans h1)
    linarith
  have hsum_ae := coeFn_finset_sum_lp Finset.univ fun j : Fin d ↦
    (Complex.reCLM.smulRight (EuclideanSpace.single j (1 : ℝ))).compLpL 2 volume (g j)
  have hterm_ae : ∀ j : Fin d, ∀ᵐ z : Torus d,
      (((Complex.reCLM.smulRight (EuclideanSpace.single j (1 : ℝ))).compLpL 2 volume (g j)) z) =
        (g j z).re • EuclideanSpace.single j (1 : ℝ) := fun j ↦
    (Complex.reCLM.smulRight (EuclideanSpace.single j (1 : ℝ))).coeFn_compLpL (g j)
  have hcoord_ae : (fun z : Torus d ↦ ((toL2Raw u z i : ℝ) : ℂ)) =ᵐ[volume] g i := by
    filter_upwards [hsum_ae, ae_all_iff.mpr hterm_ae, hg_im] with z hz htz him
    have hz' : toL2Raw u z = ∑ j : Fin d,
        ((Complex.reCLM.smulRight (EuclideanSpace.single j (1 : ℝ))).compLpL 2 volume (g j)) z := hz
    have hsum_eval (v : Fin d → Vec d) : (∑ j : Fin d, v j) i = ∑ j : Fin d, v j i := by simp
    rw [hz', hsum_eval, Finset.sum_congr rfl fun j _ ↦ by rw [htz j], Finset.sum_eq_single i]
    · simp only [PiLp.smul_apply, EuclideanSpace.single, smul_eq_mul]
      exact Complex.ext (by simp) (by simp [him])
    · intro j _ hji; simp [EuclideanSpace.single, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  calc vecFourierCoeff (toL2Raw u) n i
      = mFourierCoeff (fun z : Torus d ↦ ((toL2Raw u z i : ℝ) : ℂ)) n :=
          vecFourierCoeff_apply (toL2Raw u) n i
    _ = mFourierCoeff (g i) n := by
          rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
            TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
          exact integral_congr_ae (hcoord_ae.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
    _ = Hdot.fourierCoeff u n i := mFourierCoeff_mFourierReprTorus_symm (coordSeqZero u i) n

/-- Isometric linear embedding $\dot{H}^0(\mathbb{T}^d) \hookrightarrow L^2(\mathbb{T}^d;
\mathbb{R}^d)$ onto mean-zero $L^2$ periodic vector fields. -/
def Hdot.toL2 {d : ℕ} : Hdot d 0 →ₗᵢ[ℝ] Lp (Vec d) 2 (volume : Measure (Torus d)) where
  toFun := toL2Raw
  map_add' u v := by
    have hadd_int := ((Lp.memLp (toL2Raw u)).integrable one_le_two).add
      ((Lp.memLp (toL2Raw v)).integrable one_le_two)
    apply UnitAddTorus.eq_of_torusCoeff_eq <;> intro n <;> ext i
    · rw [← re_vecFourierCoeff_eq_torusCosCoeff ((Lp.memLp _).integrable one_le_two),
        UnitAddTorus.torusCosCoeff_congr_ae (Lp.coeFn_add _ _),
        ← re_vecFourierCoeff_eq_torusCosCoeff hadd_int,
        vecFourierCoeff_add ((Lp.memLp _).integrable one_le_two)
          ((Lp.memLp _).integrable one_le_two)]
      simp [vecFourierCoeff_toL2Raw]
    · rw [← im_vecFourierCoeff_eq_torusSinCoeff ((Lp.memLp _).integrable one_le_two),
        UnitAddTorus.torusSinCoeff_congr_ae (Lp.coeFn_add _ _),
        ← im_vecFourierCoeff_eq_torusSinCoeff hadd_int,
        vecFourierCoeff_add ((Lp.memLp _).integrable one_le_two)
          ((Lp.memLp _).integrable one_le_two)]
      simp [vecFourierCoeff_toL2Raw]
  map_smul' r u := by
    have hsmul_int := ((Lp.memLp (toL2Raw u)).integrable one_le_two).smul r
    apply UnitAddTorus.eq_of_torusCoeff_eq <;> intro n <;> ext i
    · simp only [RingHom.id_apply]
      rw [← re_vecFourierCoeff_eq_torusCosCoeff ((Lp.memLp _).integrable one_le_two),
        UnitAddTorus.torusCosCoeff_congr_ae (Lp.coeFn_smul r (toL2Raw u)),
        ← re_vecFourierCoeff_eq_torusCosCoeff hsmul_int, vecFourierCoeff_smul]
      simp [vecFourierCoeff_toL2Raw, Complex.real_smul]
    · simp only [RingHom.id_apply]
      rw [← im_vecFourierCoeff_eq_torusSinCoeff ((Lp.memLp _).integrable one_le_two),
        UnitAddTorus.torusSinCoeff_congr_ae (Lp.coeFn_smul r (toL2Raw u)),
        ← im_vecFourierCoeff_eq_torusSinCoeff hsmul_int, vecFourierCoeff_smul]
      simp [vecFourierCoeff_toL2Raw, Complex.real_smul]
  norm_map' u := by
    change ‖toL2Raw u‖ = ‖u‖
    have h1 := UnitAddTorus.hasSum_norm_sq_torusCoeff (toL2Raw u)
    have h2 := Hdot.hasSum_norm_sq u
    have hterm : (fun n : Fin d → ℤ ↦
          ‖UnitAddTorus.torusCosCoeff (toL2Raw u) n‖ ^ 2 +
            ‖UnitAddTorus.torusSinCoeff (toL2Raw u) n‖ ^ 2) =
        fun n ↦ (freqSq n : ℝ) ^ (0 : ℝ) * ‖Hdot.fourierCoeff u n‖ ^ 2 := by
      funext n
      rw [← norm_vecFourierCoeff_sq_eq_torusCoeff ((Lp.memLp _).integrable one_le_two),
        vecFourierCoeff_toL2Raw, Real.rpow_zero, one_mul]
    have hsq : ‖toL2Raw u‖ ^ 2 = ‖u‖ ^ 2 := (hterm ▸ h1).unique h2
    nlinarith [norm_nonneg (toL2Raw u), norm_nonneg u]

@[simp]
theorem Hdot.vecFourierCoeff_toL2 {d : ℕ} (u : Hdot d 0) (n : Fin d → ℤ) :
    vecFourierCoeff (Hdot.toL2 u) n = Hdot.fourierCoeff u n :=
  vecFourierCoeff_toL2Raw u n

@[simp]
theorem Hdot.torusMean_toL2 {d : ℕ} (u : Hdot d 0) :
    UnitAddTorus.torusMean (Hdot.toL2 u) = 0 := by
  rw [UnitAddTorus.torusMean_eq_torusCosCoeff_zero]
  ext i
  rw [← re_vecFourierCoeff_eq_torusCosCoeff ((Lp.memLp _).integrable one_le_two),
    Hdot.vecFourierCoeff_toL2, Hdot.fourierCoeff_zero]
  simp

/-- Inverse isometric identification from mean-zero $L^2(\mathbb{T}^d; \mathbb{R}^d)$ fields onto
$\dot{H}^0(\mathbb{T}^d)$. -/
def Hdot.ofL2ZeroMean {d : ℕ}
    (f : {f : Lp (Vec d) 2 (volume : Measure (Torus d)) // UnitAddTorus.torusMean f = 0}) :
    Hdot d 0 :=
  Hdot.ofFourierModes (vecFourierCoeff f.1)
    (by
      ext i
      have hre : (vecFourierCoeff f.1 0 i).re = 0 := by
        rw [re_vecFourierCoeff_eq_torusCosCoeff ((Lp.memLp f.1).integrable one_le_two),
          ← UnitAddTorus.torusMean_eq_torusCosCoeff_zero, f.2]
        simp
      have him : (vecFourierCoeff f.1 0 i).im = 0 := by
        rw [im_vecFourierCoeff_eq_torusSinCoeff ((Lp.memLp f.1).integrable one_le_two),
          UnitAddTorus.torusSinCoeff_zero]
        simp
      exact Complex.ext (by simpa using hre) (by simpa using him))
    (cvecConj_vecFourierCoeff f.1)
    (by
      refine (UnitAddTorus.hasSum_norm_sq_torusCoeff f.1).summable.congr fun n ↦ ?_
      rw [Real.rpow_zero, one_mul,
        norm_vecFourierCoeff_sq_eq_torusCoeff ((Lp.memLp f.1).integrable one_le_two)])

@[simp]
theorem Hdot.fourierCoeff_ofL2ZeroMean {d : ℕ}
    (f : {f : Lp (Vec d) 2 (volume : Measure (Torus d)) // UnitAddTorus.torusMean f = 0})
    (n : Fin d → ℤ) :
    Hdot.fourierCoeff (Hdot.ofL2ZeroMean f) n = vecFourierCoeff f.1 n :=
  Hdot.fourierCoeff_ofFourierModes (vecFourierCoeff f.1) _ (cvecConj_vecFourierCoeff f.1) _ n

@[simp]
theorem Hdot.norm_ofL2ZeroMean {d : ℕ}
    (f : {f : Lp (Vec d) 2 (volume : Measure (Torus d)) // UnitAddTorus.torusMean f = 0}) :
    ‖Hdot.ofL2ZeroMean f‖ = ‖f.1‖ := by
  have h1 := Hdot.hasSum_norm_sq (Hdot.ofL2ZeroMean f)
  have h2 := UnitAddTorus.hasSum_norm_sq_torusCoeff f.1
  have hterm : (fun n : Fin d → ℤ ↦
        (freqSq n : ℝ) ^ (0 : ℝ) * ‖Hdot.fourierCoeff (Hdot.ofL2ZeroMean f) n‖ ^ 2) =
      fun n ↦ ‖UnitAddTorus.torusCosCoeff f.1 n‖ ^ 2 +
        ‖UnitAddTorus.torusSinCoeff f.1 n‖ ^ 2 := by
    funext n
    rw [Real.rpow_zero, one_mul, Hdot.fourierCoeff_ofL2ZeroMean,
      norm_vecFourierCoeff_sq_eq_torusCoeff ((Lp.memLp f.1).integrable one_le_two)]
  have hsq : ‖Hdot.ofL2ZeroMean f‖ ^ 2 = ‖f.1‖ ^ 2 := (hterm ▸ h1).unique h2
  nlinarith [norm_nonneg (Hdot.ofL2ZeroMean f), norm_nonneg f.1]

@[simp]
theorem Hdot.ofL2ZeroMean_toL2 {d : ℕ} (u : Hdot d 0) :
    Hdot.ofL2ZeroMean ⟨Hdot.toL2 u, Hdot.torusMean_toL2 u⟩ = u := by
  ext n; simp

@[simp]
theorem Hdot.toL2_ofL2ZeroMean {d : ℕ}
    (f : {f : Lp (Vec d) 2 (volume : Measure (Torus d)) // UnitAddTorus.torusMean f = 0}) :
    Hdot.toL2 (Hdot.ofL2ZeroMean f) = f.1 := by
  apply UnitAddTorus.eq_of_torusCoeff_eq <;> intro n <;> ext i
  · rw [← re_vecFourierCoeff_eq_torusCosCoeff ((Lp.memLp _).integrable one_le_two),
      ← re_vecFourierCoeff_eq_torusCosCoeff ((Lp.memLp f.1).integrable one_le_two),
      Hdot.vecFourierCoeff_toL2, Hdot.fourierCoeff_ofL2ZeroMean]
  · rw [← im_vecFourierCoeff_eq_torusSinCoeff ((Lp.memLp _).integrable one_le_two),
      ← im_vecFourierCoeff_eq_torusSinCoeff ((Lp.memLp f.1).integrable one_le_two),
      Hdot.vecFourierCoeff_toL2, Hdot.fourierCoeff_ofL2ZeroMean]

end Papers.arxiv_2610_23591
