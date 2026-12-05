module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Cacchiò, "Local Bifurcations from
   Single-Mode Traveling Waves in the Filamentation Equation", arXiv:2609.23145 (v1),
   https://arxiv.org/abs/2609.23145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SemiclassicalNLS.Propagator
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Laurent
public import TauCeti.Analysis.Sobolev.Circle.Lp

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Functional Setting and Spectral Symbols for the Filamentation Equation

This module sets up the canonical Sobolev carrier spaces, Fourier operators, local cubic operator,
and spectral threshold symbols for *"Local Bifurcations from Single-Mode Traveling Waves in the
Filamentation Equation"* (`arXiv:2609.23145`).

## Main declarations

- `Papers.arxiv_2609_23145.HPlus`, `Papers.arxiv_2609_23145.Xs`: the positive-frequency
  Sobolev space $H^s_+(\mathbb{T})$ and its closed real-coefficient subspace $X^s$ inside
  `TauCeti.CircleSobolev s ℂ`.
- `Papers.arxiv_2609_23145.homogNormSq`, `Papers.arxiv_2609_23145.homogNorm`: the homogeneous
  positive-frequency Sobolev norm $\bigl(\sum_{m \ge 1} m^{2s} |a_m|^2\bigr)^{1/2}$ and its
  equivalence with the `TauCeti.CircleSobolev` norm on $H^s_+(\mathbb{T})$.
- `Papers.arxiv_2609_23145.realL2Inner`, `Papers.arxiv_2609_23145.realL2InnerXs`: the real
  $L^2(\mathbb{T})$ pairing $\langle u, v \rangle_{\mathbb{R}}$ and its continuous-map /
  Fourier-series identities.
- `Papers.arxiv_2609_23145.projPlus`, `Papers.arxiv_2609_23145.lambdaOp`,
  `Papers.arxiv_2609_23145.lambdaInvOp`, `Papers.arxiv_2609_23145.lambdaInvXs`:
  the Fourier operators $\mathbb{P}_+$, $\Lambda = |\partial_x|$, and $\Lambda^{-1}$.
- `Papers.arxiv_2609_23145.waveSpeed`, `Papers.arxiv_2609_23145.trivialWave`,
  `Papers.arxiv_2609_23145.nullPartLocal`, `Papers.arxiv_2609_23145.localCubicOp`:
  the single-mode traveling-wave curve $\Phi_0(\lambda) = \sqrt{\lambda}\,e^{ikx}$, speed
  $c(\lambda)$, and local-in-$\Lambda$ cubic operator in $H^{s-1}(\mathbb{T})$ for $s > 3/2$.
- `Papers.arxiv_2609_23145.OmegaSymbol`, `Papers.arxiv_2609_23145.kinematicSymbol`,
  `Papers.arxiv_2609_23145.blockMatrix`, `Papers.arxiv_2609_23145.tailSymbol`,
  `Papers.arxiv_2609_23145.tailLimitSymbol`, `Papers.arxiv_2609_23145.polyDetQInt`,
  `Papers.arxiv_2609_23145.polyDetQ`, `Papers.arxiv_2609_23145.quadPn`,
  `Papers.arxiv_2609_23145.lambdaMinus`, `Papers.arxiv_2609_23145.lambdaPlus`,
  `Papers.arxiv_2609_23145.lambdaTail`, `Papers.arxiv_2609_23145.lambdaInf`.

## Source correspondence (`arXiv:2609.23145`, `filamentation.tex`)

- , , ,
  : `HPlus`, `Xs`, `realL2Inner`, `projPlus`, `lambdaOp`, `lambdaInvOp`,
  `waveSpeed`, `trivialWave`, `nullPartLocal`, `localCubicOp`.
- , : `OmegaSymbol`, `kinematicSymbol`,
  `blockMatrix`, `tailSymbol`, `tailLimitSymbol`, `polyDetQInt`, `polyDetQ`, `quadPn`,
  `lambdaMinus`, `lambdaPlus`, `lambdaTail`, `lambdaInf`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open TauCeti

namespace Papers.arxiv_2609_23145

noncomputable section

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Positive-Frequency and Real-Coefficient Sobolev Spaces -/

/-- The set `{n : ℤ | 1 ≤ n}` of strictly positive Fourier frequencies. -/
def posFreqSet : Set ℤ := {n : ℤ | 1 ≤ n}

theorem posFreqSet_def : posFreqSet = {n : ℤ | 1 ≤ n} := (rfl)

@[simp, grind =]
theorem mem_posFreqSet_iff {n : ℤ} : n ∈ posFreqSet ↔ 1 ≤ n := Iff.rfl

/-- The complex positive-frequency Sobolev space $H^s_+(\mathbb{T})$ inside
`TauCeti.CircleSobolev s ℂ`. -/
@[expose] def HPlus (s : ℝ) : Submodule ℂ (CircleSobolev s ℂ) :=
  CircleSobolev.supported s ℂ posFreqSet

theorem HPlus_def (s : ℝ) : HPlus s = CircleSobolev.supported s ℂ posFreqSet := (rfl)

@[simp, grind =]
theorem mem_HPlus_iff {s : ℝ} {u : CircleSobolev s ℂ} :
    u ∈ HPlus s ↔ ∀ n : ℤ, n ≤ 0 → u.coeff n = 0 := by
  rw [HPlus_def, CircleSobolev.mem_supported']
  refine forall_congr' fun n ↦ ?_
  rw [mem_posFreqSet_iff]
  exact ⟨fun h hn ↦ h (by omega), fun h hn ↦ h (by omega)⟩

/-- The closed real subspace $X^s$ of positive-frequency Sobolev functions with real Fourier
coefficients. -/
@[expose] def Xs (s : ℝ) : Submodule ℝ (CircleSobolev s ℂ) where
  carrier := {u : CircleSobolev s ℂ | (∀ n ≤ 0, u.coeff n = 0) ∧ (∀ n ≥ 1, (u.coeff n).im = 0)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' {u v} hu hv :=
    ⟨fun n hn ↦ by simp [hu.1 n hn, hv.1 n hn],
     fun n hn ↦ by simp [hu.2 n hn, hv.2 n hn]⟩
  smul_mem' c {u} hu :=
    ⟨fun n hn ↦ by simp [hu.1 n hn],
     fun n hn ↦ by simp [hu.2 n hn]⟩

@[simp, grind =]
theorem mem_Xs_iff {s : ℝ} {u : CircleSobolev s ℂ} :
    u ∈ Xs s ↔ (∀ n ≤ 0, u.coeff n = 0) ∧ (∀ n ≥ 1, (u.coeff n).im = 0) := Iff.rfl

theorem mem_HPlus_of_mem_Xs {s : ℝ} {u : CircleSobolev s ℂ} (hu : u ∈ Xs s) :
    u ∈ HPlus s :=
  mem_HPlus_iff.mpr hu.1

theorem coeff_im_eq_zero_of_mem_Xs {s : ℝ} {u : CircleSobolev s ℂ} (hu : u ∈ Xs s) (n : ℤ) :
    (u.coeff n).im = 0 := by
  by_cases hn : 1 ≤ n
  · exact hu.2 n hn
  · have hn' : n ≤ 0 := by omega
    simp [hu.1 n hn']

theorem coeff_eq_ofReal_re_of_mem_Xs {s : ℝ} {u : CircleSobolev s ℂ} (hu : u ∈ Xs s) (n : ℤ) :
    u.coeff n = ((u.coeff n).re : ℂ) :=
  Complex.ext rfl (coeff_im_eq_zero_of_mem_Xs hu n)

theorem isClosed_Xs (s : ℝ) : IsClosed (Xs s : Set (CircleSobolev s ℂ)) := by
  have heq : (Xs s : Set (CircleSobolev s ℂ)) =
      (⋂ n : ℤ, ⋂ (_ : n ≤ 0), {u : CircleSobolev s ℂ | CircleSobolev.coeffCLM n u = 0}) ∩
      (⋂ n : ℤ, ⋂ (_ : 1 ≤ n),
        {u : CircleSobolev s ℂ | (CircleSobolev.coeffCLM n u).im = 0}) := by
    ext u
    simp [mem_Xs_iff]
  rw [heq]
  refine IsClosed.inter
    (isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_eq (CircleSobolev.coeffCLM n).continuous continuous_const)
    (isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_eq (Complex.continuous_im.comp (CircleSobolev.coeffCLM n).continuous)
        continuous_const)

instance instCompleteSpaceXs (s : ℝ) : CompleteSpace (Xs s) :=
  (isClosed_Xs s).completeSpace_coe

private lemma toContinuousMap_reflect {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ)
    (x : AddCircle (2 * Real.pi)) :
    CircleSobolev.toContinuousMap (2 * Real.pi) hs (CircleSobolev.reflect u) x =
      CircleSobolev.toContinuousMap (2 * Real.pi) hs u (-x) := by
  rw [CircleSobolev.toContinuousMap_apply, CircleSobolev.toContinuousMap_apply,
    ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, CircleSobolev.coeff_reflect, neg_neg, smul_eq_mul,
    fourier_apply, neg_smul, smul_neg]

/-- For $s > 1/2$ and $u \in H^s_+(\mathbb{T})$, reality of all Fourier coefficients is equivalent
to the conjugate-reversal symmetry $\Phi(-x) = \overline{\Phi(x)}$ on $\mathbb{T}$. -/
theorem mem_Xs_iff_toContinuousMap_neg_eq_star {s : ℝ} (hs : 1 / 2 < s) {u : CircleSobolev s ℂ}
    (hu : u ∈ HPlus s) :
    u ∈ Xs s ↔
      ∀ x : AddCircle (2 * Real.pi),
        CircleSobolev.toContinuousMap (2 * Real.pi) hs u (-x) =
          star (CircleSobolev.toContinuousMap (2 * Real.pi) hs u x) := by
  constructor
  · intro hxs x
    have hconj : TauCeti.PDE.circleConj u = CircleSobolev.reflect u := by
      ext n
      rw [TauCeti.PDE.coeff_circleConj, CircleSobolev.coeff_reflect,
        coeff_eq_ofReal_re_of_mem_Xs hxs (-n), Complex.star_def, Complex.conj_ofReal]
    rw [← toContinuousMap_reflect hs u x, ← hconj, TauCeti.PDE.toContinuousMap_circleConj]
  · intro hsymm
    refine ⟨mem_HPlus_iff.mp hu, fun n hn ↦ ?_⟩
    have heq_map : CircleSobolev.toContinuousMap (2 * Real.pi) hs (CircleSobolev.reflect u) =
        CircleSobolev.toContinuousMap (2 * Real.pi) hs (TauCeti.PDE.circleConj u) := by
      ext x
      rw [TauCeti.PDE.toContinuousMap_circleConj, toContinuousMap_reflect hs u x, hsymm x]
    have hinj := CircleSobolev.toContinuousMap_injective (2 * Real.pi) hs heq_map
    have hc := congr_arg (fun a : CircleSobolev s ℂ ↦ a.coeff (-n)) hinj
    simp only [CircleSobolev.coeff_reflect, neg_neg, TauCeti.PDE.coeff_circleConj,
      Complex.star_def] at hc
    have him := congr_arg Complex.im hc
    simp only [Complex.conj_im] at him
    linarith

/-- Continuous inclusion $X^s \hookrightarrow X^t$ for $t \le s$. -/
def inclusionXs {s t : ℝ} (h : t ≤ s) : Xs s →L[ℝ] Xs t :=
  (((CircleSobolev.inclusion h).restrictScalars ℝ).comp (Xs s).subtypeL).codRestrict (Xs t)
    fun u ↦ ⟨fun n hn ↦ by simpa using u.2.1 n hn, fun n hn ↦ by simpa using u.2.2 n hn⟩

@[simp]
theorem coe_inclusionXs {s t : ℝ} (h : t ≤ s) (u : Xs s) :
    ((inclusionXs h u : Xs t) : CircleSobolev t ℂ) =
      CircleSobolev.inclusion h (u : CircleSobolev s ℂ) :=
  (rfl)

theorem norm_inclusionXs_le {s t : ℝ} (h : t ≤ s) (u : Xs s) :
    ‖inclusionXs h u‖ ≤ ‖u‖ := by
  change ‖((inclusionXs h u : Xs t) : CircleSobolev t ℂ)‖ ≤ ‖(u : CircleSobolev s ℂ)‖
  rw [coe_inclusionXs]
  exact CircleSobolev.norm_inclusion_le h (u : CircleSobolev s ℂ)

theorem inclusionXs_injective {s t : ℝ} (h : t ≤ s) :
    Function.Injective (inclusionXs h) := fun _ _ hab ↦ by
  apply Subtype.ext
  apply CircleSobolev.inclusion_injective h
  simpa [coe_inclusionXs] using congr_arg Subtype.val hab

/-- Squared homogeneous Sobolev norm $\sum_{m \ge 1} m^{2s} |a_m|^2$ on $H^s_+(\mathbb{T})$. -/
def homogNormSq (s : ℝ) (u : CircleSobolev s ℂ) : ℝ :=
  ∑' n : ℤ, if 1 ≤ n then (n : ℝ) ^ (2 * s) * ‖u.coeff n‖ ^ 2 else 0

theorem homogNormSq_def (s : ℝ) (u : CircleSobolev s ℂ) :
    homogNormSq s u = ∑' n : ℤ, if 1 ≤ n then (n : ℝ) ^ (2 * s) * ‖u.coeff n‖ ^ 2 else 0 := (rfl)

/-- Homogeneous Sobolev norm $\bigl(\sum_{m \ge 1} m^{2s} |a_m|^2\bigr)^{1/2}$. -/
def homogNorm (s : ℝ) (u : CircleSobolev s ℂ) : ℝ :=
  Real.sqrt (homogNormSq s u)

theorem homogNorm_def (s : ℝ) (u : CircleSobolev s ℂ) :
    homogNorm s u = Real.sqrt (homogNormSq s u) := (rfl)

theorem homogNormSq_nonneg (s : ℝ) (u : CircleSobolev s ℂ) : 0 ≤ homogNormSq s u := by
  refine tsum_nonneg fun n ↦ ?_
  split_ifs with hn
  · have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
    exact mul_nonneg (Real.rpow_nonneg hn0 _) (sq_nonneg _)
  · exact le_rfl

/-- Equivalence between the homogeneous norm and `CircleSobolev` norm on $H^s_+(\mathbb{T})$
for $s \ge 0$: $\|u\|_{\mathrm{homog}} \le \|u\|_{H^s} \le 2^s \|u\|_{\mathrm{homog}}$. -/
theorem homogNorm_le_and_norm_le_of_mem_HPlus {s : ℝ} (hs : 0 ≤ s) {u : CircleSobolev s ℂ}
    (hu : u ∈ HPlus s) :
    homogNorm s u ≤ ‖u‖ ∧ ‖u‖ ≤ (2 : ℝ) ^ s * homogNorm s u := by
  have hsum : HasSum (fun n : ℤ ↦ CircleSobolev.weight (2 * s) n * ‖u.coeff n‖ ^ 2) (‖u‖ ^ 2) :=
    CircleSobolev.hasSum_norm_sq u
  have hterm_le (n : ℤ) :
      (if 1 ≤ n then (n : ℝ) ^ (2 * s) * ‖u.coeff n‖ ^ 2 else 0) ≤
        CircleSobolev.weight (2 * s) n * ‖u.coeff n‖ ^ 2 := by
    split_ifs with hn
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hw : (n : ℝ) ^ (2 * s) ≤ CircleSobolev.weight (2 * s) n := by
        rw [CircleSobolev.weight_def, abs_of_nonneg (by linarith)]
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    · exact mul_nonneg (CircleSobolev.weight_nonneg _ _) (sq_nonneg _)
  have hterm_ge (n : ℤ) :
      CircleSobolev.weight (2 * s) n * ‖u.coeff n‖ ^ 2 ≤
        (2 : ℝ) ^ (2 * s) * (if 1 ≤ n then (n : ℝ) ^ (2 * s) * ‖u.coeff n‖ ^ 2 else 0) := by
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hw : CircleSobolev.weight (2 * s) n ≤ (2 : ℝ) ^ (2 * s) * (n : ℝ) ^ (2 * s) := by
        rw [CircleSobolev.weight_def, abs_of_nonneg (by linarith),
          ← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      calc CircleSobolev.weight (2 * s) n * ‖u.coeff n‖ ^ 2
          ≤ ((2 : ℝ) ^ (2 * s) * (n : ℝ) ^ (2 * s)) * ‖u.coeff n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ = (2 : ℝ) ^ (2 * s) * ((n : ℝ) ^ (2 * s) * ‖u.coeff n‖ ^ 2) := by ring
    · have hn0 : n ≤ 0 := by omega
      have hc0 : u.coeff n = 0 := mem_HPlus_iff.mp hu n hn0
      simp [hn, hc0]
  have hs_homog : Summable fun n : ℤ ↦
      if 1 ≤ n then (n : ℝ) ^ (2 * s) * ‖u.coeff n‖ ^ 2 else 0 := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) hterm_le hsum.summable
    split_ifs with hn
    · exact mul_nonneg (Real.rpow_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ n)) _)
        (sq_nonneg _)
    · exact le_rfl
  have h1 : homogNormSq s u ≤ ‖u‖ ^ 2 := by
    rw [homogNormSq_def]
    exact hs_homog.tsum_le_tsum hterm_le hsum.summable |>.trans_eq hsum.tsum_eq
  have h2 : ‖u‖ ^ 2 ≤ (2 : ℝ) ^ (2 * s) * homogNormSq s u := by
    rw [← hsum.tsum_eq, homogNormSq_def, ← tsum_mul_left]
    exact hsum.summable.tsum_le_tsum hterm_ge (hs_homog.mul_left _)
  constructor
  · rw [homogNorm_def, Real.sqrt_le_iff]
    exact ⟨norm_nonneg u, h1⟩
  · have hr2 : (2 : ℝ) ^ (2 * s) = ((2 : ℝ) ^ s) ^ 2 := by
      rw [two_mul, Real.rpow_add zero_lt_two, sq]
    rw [hr2] at h2
    have hsq : ‖u‖ ^ 2 ≤ ((2 : ℝ) ^ s * homogNorm s u) ^ 2 := by
      rw [mul_pow, homogNorm_def, Real.sq_sqrt (homogNormSq_nonneg s u)]
      exact h2
    exact (pow_le_pow_iff_left₀ (norm_nonneg u)
      (mul_nonneg (Real.rpow_nonneg zero_le_two s) (Real.sqrt_nonneg _)) two_ne_zero).1 hsq

/-! ### 2. Fourier Modes and the Real $L^2(\mathbb{T})$ Pairing -/

/-- The complex Fourier mode $e^{imx}$ in `CircleSobolev s ℂ`. -/
def modeVec (s : ℝ) (m : ℤ) : CircleSobolev s ℂ :=
  CircleSobolev.single (s := s) m (1 : ℂ)

theorem modeVec_def (s : ℝ) (m : ℤ) :
    modeVec s m = CircleSobolev.single (s := s) m (1 : ℂ) := (rfl)

@[simp]
theorem coeff_modeVec (s : ℝ) (m n : ℤ) :
    (modeVec s m).coeff n = if n = m then 1 else 0 := by
  rw [modeVec_def, CircleSobolev.coeff_single]
  simp [Pi.single_apply]

theorem modeVec_mem_Xs {s : ℝ} {m : ℤ} (hm : 1 ≤ m) : modeVec s m ∈ Xs s := by
  refine ⟨fun n hn ↦ ?_, fun n _ ↦ ?_⟩
  · have hne : n ≠ m := by omega
    simp [hne]
  · by_cases hnm : n = m <;> simp [hnm]

/-- The real Fourier mode $e^{imx}$ as an element of $X^s$ for $m \ge 1$. -/
def modeXs (s : ℝ) (m : ℤ) (hm : 1 ≤ m) : Xs s :=
  ⟨modeVec s m, modeVec_mem_Xs hm⟩

@[simp]
theorem coe_modeXs (s : ℝ) (m : ℤ) (hm : 1 ≤ m) :
    ((modeXs s m hm : Xs s) : CircleSobolev s ℂ) = modeVec s m := (rfl)

theorem modeXs_ne_zero (s : ℝ) (m : ℤ) (hm : 1 ≤ m) : modeXs s m hm ≠ 0 := by
  intro h
  have hc := congr_arg (fun u : Xs s ↦ (u : CircleSobolev s ℂ).coeff m) h
  simp only [coe_modeXs, coeff_modeVec, ↓reduceIte, ZeroMemClass.coe_zero,
    CircleSobolev.coeff_zero] at hc
  exact one_ne_zero hc

/-- The real $L^2(\mathbb{T})$ pairing
$\langle u, v \rangle_{\mathbb{R}} =
\mathrm{Re}\bigl(\frac{1}{2\pi}\int_{\mathbb{T}} u(x)\overline{v(x)}\,dx\bigr)$. -/
def realL2Inner {s : ℝ} (hs : 0 ≤ s) (u v : CircleSobolev s ℂ) : ℝ :=
  (inner ℂ (CircleSobolev.inclusion hs u) (CircleSobolev.inclusion hs v)).re

theorem realL2Inner_def {s : ℝ} (hs : 0 ≤ s) (u v : CircleSobolev s ℂ) :
    realL2Inner hs u v =
      (inner ℂ (CircleSobolev.inclusion hs u) (CircleSobolev.inclusion hs v)).re := (rfl)

theorem realL2Inner_eq_tsum {s : ℝ} (hs : 0 ≤ s) (u v : CircleSobolev s ℂ) :
    realL2Inner hs u v = ∑' n : ℤ, (star (u.coeff n) * v.coeff n).re := by
  have hsum := CircleSobolev.hasSum_inner
    (CircleSobolev.inclusion hs u) (CircleSobolev.inclusion hs v)
  have hre := hsum.mapL Complex.reCLM
  simp only [Complex.reCLM_apply, RCLike.inner_apply',
    CircleSobolev.weight_zero_left, mul_zero, Complex.ofReal_one, one_mul,
    CircleSobolev.coeff_inclusion] at hre
  exact hre.tsum_eq.symm

theorem realL2Inner_eq_tsum_Xs {s : ℝ} (hs : 0 ≤ s) {u v : CircleSobolev s ℂ}
    (hu : u ∈ Xs s) (hv : v ∈ Xs s) :
    realL2Inner hs u v = ∑' n : ℤ, (u.coeff n).re * (v.coeff n).re := by
  rw [realL2Inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_eq_ofReal_re_of_mem_Xs hu n, coeff_eq_ofReal_re_of_mem_Xs hv n]
  simp

theorem realL2Inner_symm {s : ℝ} (hs : 0 ≤ s) (u v : CircleSobolev s ℂ) :
    realL2Inner hs u v = realL2Inner hs v u := by
  rw [realL2Inner_def, realL2Inner_def, ← inner_conj_symm, Complex.conj_re]

theorem realL2Inner_self_nonneg {s : ℝ} (hs : 0 ≤ s) (u : CircleSobolev s ℂ) :
    0 ≤ realL2Inner hs u u := by
  rw [realL2Inner_def, inner_self_eq_norm_sq_to_K]
  norm_cast
  exact sq_nonneg _

theorem realL2Inner_self_eq_zero_iff {s : ℝ} (hs : 0 ≤ s) {u : CircleSobolev s ℂ} :
    realL2Inner hs u u = 0 ↔ u = 0 := by
  rw [realL2Inner_def, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
    sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ CircleSobolev.inclusion_injective hs (by simpa using h), fun h ↦ by simp [h]⟩

@[simp]
theorem realL2Inner_modeVec {s : ℝ} (hs : 0 ≤ s) (m n : ℤ) :
    realL2Inner hs (modeVec s m) (modeVec s n) = if m = n then 1 else 0 := by
  rw [realL2Inner_eq_tsum]
  by_cases hmn : m = n
  · subst hmn
    rw [tsum_eq_single m]
    · simp
    · intro k hk
      simp [hk]
  · simp only [hmn, ↓reduceIte]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    by_cases hkm : k = m <;> by_cases hkn : k = n <;> simp [hkm, hkn, hmn, Ne.symm hmn]

/-- The real $L^2$ pairing as a continuous `ℝ`-bilinear form on `CircleSobolev s ℂ`. -/
def realL2InnerCLM {s : ℝ} (hs : 0 ≤ s) :
    CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ realL2Inner hs u v
          map_add' := fun v₁ v₂ ↦ by simp [realL2Inner_def, inner_add_right]
          map_smul' := fun c v ↦ by
            simp only [realL2Inner_def, map_smul, ← algebraMap_smul ℂ c, inner_smul_right,
              Complex.coe_algebraMap, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp [realL2Inner_def, inner_add_left]
      map_smul' := fun c u ↦ by
        ext v
        change realL2Inner hs (c • u) v = c * realL2Inner hs u v
        rw [realL2Inner_def, realL2Inner_def, ← algebraMap_smul ℂ c, map_smul, inner_smul_left]
        simp [Complex.conj_ofReal] }
    1
    fun u v ↦ by
      rw [one_mul, Real.norm_eq_abs]
      change |realL2Inner hs u v| ≤ ‖u‖ * ‖v‖
      rw [realL2Inner_def]
      calc |(inner ℂ (CircleSobolev.inclusion hs u) (CircleSobolev.inclusion hs v)).re|
          ≤ ‖inner ℂ (CircleSobolev.inclusion hs u) (CircleSobolev.inclusion hs v)‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ‖CircleSobolev.inclusion hs u‖ * ‖CircleSobolev.inclusion hs v‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖u‖ * ‖v‖ :=
            mul_le_mul (CircleSobolev.norm_inclusion_le hs u)
              (CircleSobolev.norm_inclusion_le hs v) (norm_nonneg _) (norm_nonneg _)

@[simp]
theorem realL2InnerCLM_apply {s : ℝ} (hs : 0 ≤ s) (u v : CircleSobolev s ℂ) :
    realL2InnerCLM hs u v = realL2Inner hs u v := (rfl)

/-- The real $L^2$ pairing on $X^s$ as a continuous bilinear form $X^s \to X^s \to \mathbb{R}$. -/
def realL2InnerXs {s : ℝ} (hs : 0 ≤ s) : Xs s →L[ℝ] Xs s →L[ℝ] ℝ :=
  (realL2InnerCLM hs).bilinearComp (Xs s).subtypeL (Xs s).subtypeL

@[simp]
theorem realL2InnerXs_apply {s : ℝ} (hs : 0 ≤ s) (u v : Xs s) :
    realL2InnerXs hs u v = realL2Inner hs (u : CircleSobolev s ℂ) (v : CircleSobolev s ℂ) := (rfl)

/-- The integral formula \eqref{eq:real-pairing} via `CircleSobolev.toLpₗᵢ`:
$\langle u, v \rangle_{\mathbb{R}} =
\mathrm{Re}\bigl(\int_{\mathbb{T}} u(x)\overline{v(x)}\,d\mu_{\mathbb{T}}(x)\bigr)$
for normalized Haar measure on $\mathbb{T} = \mathbb{R}/(2\pi\mathbbZ)$. -/
theorem realL2Inner_eq_integral_toLp {s : ℝ} (hs : 0 ≤ s) (u v : CircleSobolev s ℂ) :
    realL2Inner hs u v =
      (∫ x : AddCircle (2 * Real.pi),
        CircleSobolev.toLpₗᵢ (2 * Real.pi) (CircleSobolev.inclusion hs u) x *
          star (CircleSobolev.toLpₗᵢ (2 * Real.pi) (CircleSobolev.inclusion hs v) x)
        ∂AddCircle.haarAddCircle).re := by
  have hli := (CircleSobolev.toLpₗᵢ (2 * Real.pi)).inner_map_map
    (CircleSobolev.inclusion hs v) (CircleSobolev.inclusion hs u)
  rw [realL2Inner_symm hs u v, realL2Inner_def, ← hli, MeasureTheory.L2.inner_def]
  congr 2

/-! ### 3. The Fourier Operators $\mathbb{P}_+$, $\Lambda$, and $\Lambda^{-1}$ -/

/-- The Riesz projector $\mathbb{P}_+$ onto strictly positive frequencies $\{m \ge 1\}$. -/
def projPlus (s : ℝ) : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  CircleSobolev.indicator posFreqSet

theorem projPlus_def (s : ℝ) : projPlus s = CircleSobolev.indicator posFreqSet := (rfl)

@[simp]
theorem coeff_projPlus (s : ℝ) (u : CircleSobolev s ℂ) (n : ℤ) :
    (projPlus s u).coeff n = if 1 ≤ n then u.coeff n else 0 := by
  rw [projPlus_def, CircleSobolev.coeff_indicator]
  by_cases hn : 1 ≤ n
  · simp [Set.indicator_of_mem, hn]
  · simp [Set.indicator_of_notMem, hn]

theorem projPlus_mem_HPlus (s : ℝ) (u : CircleSobolev s ℂ) : projPlus s u ∈ HPlus s :=
  CircleSobolev.indicator_mem_supported posFreqSet u

theorem projPlus_eq_self_of_mem_HPlus {s : ℝ} {u : CircleSobolev s ℂ} (hu : u ∈ HPlus s) :
    projPlus s u = u :=
  CircleSobolev.indicator_eq_self_iff.mpr hu

private lemma weight_mul_abs_coeff_le {s t : ℝ} (h : s + 1 ≤ t) (n : ℤ) (z : ℂ) :
    CircleSobolev.weight s n * ‖((|(n : ℝ)| : ℝ) : ℂ) * z‖ ≤
      1 * (CircleSobolev.weight t n * ‖z‖) := by
  rw [one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
  have hw : CircleSobolev.weight s n * |(n : ℝ)| ≤ CircleSobolev.weight t n := by
    calc CircleSobolev.weight s n * |(n : ℝ)|
        ≤ CircleSobolev.weight s n * (1 + |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
            (CircleSobolev.weight_nonneg s n)
      _ = CircleSobolev.weight (s + 1) n := by
          rw [CircleSobolev.weight_add, CircleSobolev.weight_def 1, Real.rpow_one]
      _ ≤ CircleSobolev.weight t n := CircleSobolev.weight_le_weight h n
  calc CircleSobolev.weight s n * (|(n : ℝ)| * ‖z‖)
      = (CircleSobolev.weight s n * |(n : ℝ)|) * ‖z‖ := by ring
    _ ≤ CircleSobolev.weight t n * ‖z‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg z)

/-- The fractional derivative operator
$\Lambda = |\partial_x| : H^t(\mathbb{T}) \to H^s(\mathbb{T})$ for $s + 1 \le t$,
acting on Fourier coefficients by multiplication by $|n|$. -/
def lambdaOp {s t : ℝ} (h : s + 1 ≤ t) : CircleSobolev t ℂ →L[ℂ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦ ((|(n : ℝ)| : ℝ) : ℂ) * u.coeff n,
        CircleSobolev.memℓp_of_forall_le fun n ↦ weight_mul_abs_coeff_le h n (u.coeff n)⟩
      map_add' := fun u v ↦ CircleSobolev.ext (funext fun n ↦ mul_add _ _ _)
      map_smul' := fun c u ↦ CircleSobolev.ext (funext fun n ↦ by
        simp only [CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring) }
    1 fun u ↦ CircleSobolev.norm_le_of_forall_le fun n ↦
      weight_mul_abs_coeff_le h n (u.coeff n)

@[simp]
theorem coeff_lambdaOp {s t : ℝ} (h : s + 1 ≤ t) (u : CircleSobolev t ℂ) (n : ℤ) :
    (lambdaOp h u).coeff n = ((|(n : ℝ)| : ℝ) : ℂ) * u.coeff n := (rfl)

theorem norm_lambdaOp_le {s t : ℝ} (h : s + 1 ≤ t) (u : CircleSobolev t ℂ) :
    ‖lambdaOp h u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using CircleSobolev.norm_le_of_forall_le
    (a := u) (b := lambdaOp h u) (C := 1) fun n ↦ by
      rw [coeff_lambdaOp]
      exact weight_mul_abs_coeff_le h n (u.coeff n)

/-- On positive-frequency functions $u \in H^t_+(\mathbb{T})$, $\Lambda u = -i\,\partial_x u$. -/
theorem lambdaOp_eq_neg_I_smul_derivative {s t : ℝ} (h : s + 1 ≤ t) {u : CircleSobolev t ℂ}
    (hu : u ∈ HPlus t) :
    lambdaOp h u = (-Complex.I) • CircleSobolev.derivative (2 * Real.pi) h u := by
  ext n
  simp only [coeff_lambdaOp, CircleSobolev.coeff_smul, Pi.smul_apply,
    CircleSobolev.coeff_derivative, smul_eq_mul]
  by_cases hn : 1 ≤ n
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have habs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ n))
    rw [habs]
    push_cast
    field_simp [hpi]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · have hn0 : n ≤ 0 := by omega
    simp [mem_HPlus_iff.mp hu n hn0]

private lemma weight_mul_inv_abs_coeff_le (s : ℝ) (n : ℤ) (z : ℂ) :
    CircleSobolev.weight s n * ‖(if n = 0 then (0 : ℂ) else ((|(n : ℝ)|⁻¹ : ℝ) : ℂ)) * z‖ ≤
      1 * (CircleSobolev.weight s n * ‖z‖) := by
  rw [one_mul, norm_mul]
  by_cases hn : n = 0
  · simp [hn, mul_nonneg (CircleSobolev.weight_nonneg s 0) (norm_nonneg z)]
  · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn
    have hinv : ‖((|(n : ℝ)|⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ hn1
    simp only [hn, ↓reduceIte]
    calc CircleSobolev.weight s n * (‖((|(n : ℝ)|⁻¹ : ℝ) : ℂ)‖ * ‖z‖)
        = CircleSobolev.weight s n * ‖z‖ * ‖((|(n : ℝ)|⁻¹ : ℝ) : ℂ)‖ := by ring
      _ ≤ CircleSobolev.weight s n * ‖z‖ * 1 :=
          mul_le_mul_of_nonneg_left hinv
            (mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg z))
      _ = CircleSobolev.weight s n * ‖z‖ := mul_one _

/-- The operator $\Lambda^{-1}$ on `CircleSobolev s ℂ`, dividing nonzero Fourier modes by $|n|$
and annihilating mode $0$. -/
def lambdaInvOp (s : ℝ) : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦
          (if n = 0 then (0 : ℂ) else ((|(n : ℝ)|⁻¹ : ℝ) : ℂ)) * u.coeff n,
        CircleSobolev.memℓp_of_forall_le fun n ↦ weight_mul_inv_abs_coeff_le s n (u.coeff n)⟩
      map_add' := fun u v ↦ CircleSobolev.ext (funext fun n ↦ mul_add _ _ _)
      map_smul' := fun c u ↦ CircleSobolev.ext (funext fun n ↦ by
        simp only [CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring) }
    1 fun u ↦ CircleSobolev.norm_le_of_forall_le fun n ↦
      weight_mul_inv_abs_coeff_le s n (u.coeff n)

@[simp]
theorem coeff_lambdaInvOp (s : ℝ) (u : CircleSobolev s ℂ) (n : ℤ) :
    (lambdaInvOp s u).coeff n =
      (if n = 0 then (0 : ℂ) else ((|(n : ℝ)|⁻¹ : ℝ) : ℂ)) * u.coeff n := (rfl)

theorem norm_lambdaInvOp_le (s : ℝ) (u : CircleSobolev s ℂ) : ‖lambdaInvOp s u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using CircleSobolev.norm_le_of_forall_le
    (a := u) (b := lambdaInvOp s u) (C := 1) fun n ↦ by
      rw [coeff_lambdaInvOp]
      exact weight_mul_inv_abs_coeff_le s n (u.coeff n)

theorem lambdaInvOp_mem_Xs {s : ℝ} {u : CircleSobolev s ℂ} (hu : u ∈ Xs s) :
    lambdaInvOp s u ∈ Xs s := by
  refine ⟨fun n hn ↦ by simp [hu.1 n hn], fun n hn ↦ ?_⟩
  have hne : n ≠ 0 := by omega
  simp only [coeff_lambdaInvOp, hne, ↓reduceIte, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hu.2 n hn, mul_zero, zero_mul, add_zero]

/-- The operator $\Lambda^{-1}$ restricted to $X^s$. -/
def lambdaInvXs (s : ℝ) : Xs s →L[ℝ] Xs s :=
  (((lambdaInvOp s).restrictScalars ℝ).comp (Xs s).subtypeL).codRestrict (Xs s)
    fun u ↦ lambdaInvOp_mem_Xs u.2

@[simp]
theorem coe_lambdaInvXs (s : ℝ) (u : Xs s) :
    ((lambdaInvXs s u : Xs s) : CircleSobolev s ℂ) = lambdaInvOp s (u : CircleSobolev s ℂ) := (rfl)

theorem norm_lambdaInvXs_le (s : ℝ) (u : Xs s) : ‖lambdaInvXs s u‖ ≤ ‖u‖ :=
  norm_lambdaInvOp_le s (u : CircleSobolev s ℂ)

@[simp]
theorem lambdaInvXs_modeXs (s : ℝ) (m : ℤ) (hm : 1 ≤ m) :
    lambdaInvXs s (modeXs s m hm) = ((m : ℝ)⁻¹) • modeXs s m hm := by
  apply Subtype.ext
  ext n
  have hm0 : m ≠ 0 := by omega
  have habs : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ m))
  by_cases hnm : n = m
  · subst hnm
    simp [Complex.real_smul, hm0, habs]
  · simp [hnm]

/-! ### 4. Traveling-Wave Speed, Trivial Branch, and Local Cubic Operator -/

/-- The wave speed $c(\lambda) = \frac{\omega}{k} - \lambda(k - \sigma)$ along the single-mode
trivial branch \eqref{eq:dispersion}. -/
def waveSpeed (ω σ : ℝ) (k : ℕ) (lam : ℝ) : ℝ :=
  ω / (k : ℝ) - lam * ((k : ℝ) - σ)

theorem waveSpeed_def (ω σ : ℝ) (k : ℕ) (lam : ℝ) :
    waveSpeed ω σ k lam = ω / (k : ℝ) - lam * ((k : ℝ) - σ) := (rfl)

/-- The single-mode trivial profile $\Phi_0(\lambda) = \sqrt{\lambda}\,e^{ikx} \in X^s$. -/
def trivialWave (s : ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) : Xs s :=
  Real.sqrt lam • modeXs s k (by exact_mod_cast hk)

theorem trivialWave_def (s : ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) :
    trivialWave s k hk lam = Real.sqrt lam • modeXs s k (by exact_mod_cast hk) := (rfl)

@[simp]
theorem coeff_trivialWave (s : ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (n : ℤ) :
    ((trivialWave s k hk lam : Xs s) : CircleSobolev s ℂ).coeff n =
      if n = (k : ℤ) then (Real.sqrt lam : ℂ) else 0 := by
  rw [trivialWave_def]
  by_cases hnk : n = (k : ℤ) <;> simp [Complex.real_smul, hnk]

private lemma analyticAt_real_sqrt {c : ℝ} (hc : 0 < c) : AnalyticAt ℝ Real.sqrt c := by
  let r : ℝ := Real.sqrt c
  have hr : 0 < r := Real.sqrt_pos.mpr hc
  have hr2 : r ^ 2 = c := Real.sq_sqrt hc.le
  let sqFn : ℝ → ℝ := fun t ↦ t ^ 2
  have hsq_an : AnalyticAt ℝ sqFn r := analyticAt_id.pow 2
  have hder : deriv sqFn r = 2 * r := by simp [sqFn, pow_one]
  have hne : deriv sqFn r ≠ 0 := by rw [hder]; exact mul_ne_zero two_ne_zero hr.ne'
  have hinv_an : AnalyticAt ℝ (hsq_an.hasStrictDerivAt.localInverse _ _ _ hne) c := by
    simpa [sqFn, hr2] using hsq_an.analyticAt_localInverse hne
  have hev : Real.sqrt =ᶠ[𝓝 c] hsq_an.hasStrictDerivAt.localInverse _ _ _ hne := by
    have hcont : ContinuousAt Real.sqrt c := Real.continuous_sqrt.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (hsq_an.hasStrictDerivAt.eventually_left_inverse hne),
      Ioi_mem_nhds hc] with y hy hy_pos
    simpa [sqFn, Real.sq_sqrt hy_pos.le] using hy.symm
  exact hinv_an.congr hev.symm

theorem analyticAt_trivialWave (s : ℝ) (k : ℕ) (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    AnalyticAt ℝ (trivialWave s k hk) lam := by
  rw [funext (trivialWave_def s k hk)]
  exact (analyticAt_real_sqrt hlam).smul analyticAt_const

/-- The derivative-containing local part
$G[u] := \mathbb{P}_+\bigl[|u|^2 \Lambda u - u \Lambda |u|^2\bigr]$
viewed in $H^{s-1}(\mathbb{T})$ for $s > 3/2$. -/
def nullPartLocal {s : ℝ} (hs : 3 / 2 < s) (u : CircleSobolev s ℂ) :
    CircleSobolev (s - 1) ℂ :=
  have : Fact (1 / 2 < s) := ⟨by linarith⟩
  have : Fact (1 / 2 < s - 1) := ⟨by linarith⟩
  let u' : CircleSobolev (s - 1) ℂ := CircleSobolev.inclusion (by linarith) u
  let absSq : CircleSobolev s ℂ := u * TauCeti.PDE.circleConj u
  let absSq' : CircleSobolev (s - 1) ℂ := CircleSobolev.inclusion (by linarith) absSq
  projPlus (s - 1)
    (absSq' * lambdaOp (s := s - 1) (t := s) (by linarith) u -
      u' * lambdaOp (s := s - 1) (t := s) (by linarith) absSq)

theorem nullPartLocal_def {s : ℝ} (hs : 3 / 2 < s) (u : CircleSobolev s ℂ) :
    nullPartLocal hs u =
      have : Fact (1 / 2 < s) := ⟨by linarith⟩
      have : Fact (1 / 2 < s - 1) := ⟨by linarith⟩
      let u' : CircleSobolev (s - 1) ℂ := CircleSobolev.inclusion (by linarith) u
      let absSq : CircleSobolev s ℂ := u * TauCeti.PDE.circleConj u
      let absSq' : CircleSobolev (s - 1) ℂ := CircleSobolev.inclusion (by linarith) absSq
      projPlus (s - 1)
        (absSq' * lambdaOp (s := s - 1) (t := s) (by linarith) u -
          u' * lambdaOp (s := s - 1) (t := s) (by linarith) absSq) :=
  (rfl)

/-- The full local-in-$\Lambda$ cubic operator
$\mathcal{C}_\sigma[u] := \mathbb{P}_+\bigl[|u|^2 \Lambda u - u \Lambda |u|^2 -
\sigma |u|^2 u\bigr]$ in $H^{s-1}(\mathbb{T})$ for $s > 3/2$. -/
def localCubicOp {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (u : CircleSobolev s ℂ) :
    CircleSobolev (s - 1) ℂ :=
  have : Fact (1 / 2 < s - 1) := ⟨by linarith⟩
  let u' : CircleSobolev (s - 1) ℂ := CircleSobolev.inclusion (by linarith) u
  nullPartLocal hs u - (σ : ℂ) • projPlus (s - 1) (u' * TauCeti.PDE.circleConj u' * u')

theorem localCubicOp_def {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (u : CircleSobolev s ℂ) :
    localCubicOp hs σ u =
      have : Fact (1 / 2 < s - 1) := ⟨by linarith⟩
      let u' : CircleSobolev (s - 1) ℂ := CircleSobolev.inclusion (by linarith) u
      nullPartLocal hs u - (σ : ℂ) • projPlus (s - 1) (u' * TauCeti.PDE.circleConj u' * u') :=
  (rfl)

/-! ### 5. Spectral Block Matrices, Tail Symbols, and Critical Parameter Formulae -/

/-- The dispersive offset $\Omega_r := \omega\bigl(\frac{1}{r} - \frac{1}{k}\bigr)$ for $r \neq 0$
(and $0$ at $r = 0$). -/
def OmegaSymbol (ω : ℝ) (k : ℕ) (r : ℤ) : ℝ :=
  if r = 0 then 0 else ω * ((r : ℝ)⁻¹ - (k : ℝ)⁻¹)

theorem OmegaSymbol_def (ω : ℝ) (k : ℕ) (r : ℤ) :
    OmegaSymbol ω k r = if r = 0 then 0 else ω * ((r : ℝ)⁻¹ - (k : ℝ)⁻¹) := (rfl)

theorem OmegaSymbol_apply {ω : ℝ} {k : ℕ} {r : ℤ} (hr : r ≠ 0) :
    OmegaSymbol ω k r = ω * ((r : ℝ)⁻¹ - (k : ℝ)⁻¹) := by
  simp [OmegaSymbol_def, hr]

/-- The kinematic diagonal symbol $\mathcal{K}_r(\lambda) := \Omega_r + \lambda(k - \sigma)$. -/
def kinematicSymbol (ω σ : ℝ) (k : ℕ) (r : ℤ) (lam : ℝ) : ℝ :=
  OmegaSymbol ω k r + lam * ((k : ℝ) - σ)

theorem kinematicSymbol_def (ω σ : ℝ) (k : ℕ) (r : ℤ) (lam : ℝ) :
    kinematicSymbol ω σ k r lam = OmegaSymbol ω k r + lam * ((k : ℝ) - σ) := (rfl)

/-- The $2 \times 2$ real symmetric matrix block $M^{(q)}(\lambda)$ on
$\mathrm{span}_{\mathbb{R}}\{e^{iqx}, e^{i(2k-q)x}\}$ for $1 \le q < k$. -/
def blockMatrix (ω σ : ℝ) (k q : ℕ) (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => OmegaSymbol ω k q + lam * ((k : ℝ) - 2 * q + σ)
  | 0, 1 => -lam * ((q : ℝ) - σ)
  | 1, 0 => -lam * ((q : ℝ) - σ)
  | 1, 1 => OmegaSymbol ω k (2 * k - q : ℕ) - lam * ((k : ℝ) - σ)

@[simp]
theorem blockMatrix_00 (ω σ : ℝ) (k q : ℕ) (lam : ℝ) :
    blockMatrix ω σ k q lam 0 0 = OmegaSymbol ω k q + lam * ((k : ℝ) - 2 * q + σ) := (rfl)

@[simp]
theorem blockMatrix_01 (ω σ : ℝ) (k q : ℕ) (lam : ℝ) :
    blockMatrix ω σ k q lam 0 1 = -lam * ((q : ℝ) - σ) := (rfl)

@[simp]
theorem blockMatrix_10 (ω σ : ℝ) (k q : ℕ) (lam : ℝ) :
    blockMatrix ω σ k q lam 1 0 = -lam * ((q : ℝ) - σ) := (rfl)

@[simp]
theorem blockMatrix_11 (ω σ : ℝ) (k q : ℕ) (lam : ℝ) :
    blockMatrix ω σ k q lam 1 1 = OmegaSymbol ω k (2 * k - q : ℕ) - lam * ((k : ℝ) - σ) := (rfl)

theorem isSymm_blockMatrix (ω σ : ℝ) (k q : ℕ) (lam : ℝ) :
    (blockMatrix ω σ k q lam).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The high-frequency tail symbol $\mathcal{D}_r(\lambda) := \Omega_r - \lambda(k - \sigma)$
for $r \ge 2k$. -/
def tailSymbol (ω σ : ℝ) (k : ℕ) (r : ℤ) (lam : ℝ) : ℝ :=
  OmegaSymbol ω k r - lam * ((k : ℝ) - σ)

theorem tailSymbol_def (ω σ : ℝ) (k : ℕ) (r : ℤ) (lam : ℝ) :
    tailSymbol ω σ k r lam = OmegaSymbol ω k r - lam * ((k : ℝ) - σ) := (rfl)

/-- The limiting tail symbol
$\mathcal{D}_\infty(\lambda) := -\frac{\omega}{k} - \lambda(k - \sigma)$. -/
def tailLimitSymbol (ω σ : ℝ) (k : ℕ) (lam : ℝ) : ℝ :=
  -ω / (k : ℝ) - lam * ((k : ℝ) - σ)

theorem tailLimitSymbol_def (ω σ : ℝ) (k : ℕ) (lam : ℝ) :
    tailLimitSymbol ω σ k lam = -ω / (k : ℝ) - lam * ((k : ℝ) - σ) := (rfl)

/-- The integer discriminant expression $Q(k, n, \sigma) := (k + n - \sigma)^2 - n(2k - n)$. -/
def polyDetQInt (k n σ : ℤ) : ℤ :=
  (k + n - σ) ^ 2 - n * (2 * k - n)

theorem polyDetQInt_def (k n σ : ℤ) :
    polyDetQInt k n σ = (k + n - σ) ^ 2 - n * (2 * k - n) := (rfl)

/-- The real discriminant expression $Q(k, n, \sigma) := (k + n - \sigma)^2 - n(2k - n)$. -/
def polyDetQ (k n : ℕ) (σ : ℝ) : ℝ :=
  ((k : ℝ) + n - σ) ^ 2 - (n : ℝ) * (2 * k - n)

theorem polyDetQ_def (k n : ℕ) (σ : ℝ) :
    polyDetQ k n σ = ((k : ℝ) + n - σ) ^ 2 - (n : ℝ) * (2 * k - n) := (rfl)

/-- The monic quadratic polynomial $P_n(\lambda)$ governing
$\det M^{(n)}(\lambda) = -(k - n)^2 P_n(\lambda)$. -/
def quadPn (ω σ : ℝ) (k n : ℕ) (lam : ℝ) : ℝ :=
  lam ^ 2 - (2 * ω * (σ - k - n) / ((k : ℝ) * n * (2 * k - n))) * lam +
    ω ^ 2 / ((k : ℝ) ^ 2 * n * (2 * k - n))

theorem quadPn_def (ω σ : ℝ) (k n : ℕ) (lam : ℝ) :
    quadPn ω σ k n lam =
      lam ^ 2 - (2 * ω * (σ - k - n) / ((k : ℝ) * n * (2 * k - n))) * lam +
        ω ^ 2 / ((k : ℝ) ^ 2 * n * (2 * k - n)) := (rfl)

/-- The lower critical root $\lambda_-^{(n)}$ of $\det M^{(n)}(\lambda)$. -/
def lambdaMinus (ω σ : ℝ) (k n : ℕ) : ℝ :=
  (-ω / ((k : ℝ) * n * (2 * k - n))) * ((k : ℝ) + n - σ - Real.sqrt (polyDetQ k n σ))

theorem lambdaMinus_def (ω σ : ℝ) (k n : ℕ) :
    lambdaMinus ω σ k n =
      (-ω / ((k : ℝ) * n * (2 * k - n))) * ((k : ℝ) + n - σ - Real.sqrt (polyDetQ k n σ)) :=
  (rfl)

/-- The upper critical root $\lambda_+^{(n)}$ of $\det M^{(n)}(\lambda)$. -/
def lambdaPlus (ω σ : ℝ) (k n : ℕ) : ℝ :=
  (-ω / ((k : ℝ) * n * (2 * k - n))) * ((k : ℝ) + n - σ + Real.sqrt (polyDetQ k n σ))

theorem lambdaPlus_def (ω σ : ℝ) (k n : ℕ) :
    lambdaPlus ω σ k n =
      (-ω / ((k : ℝ) * n * (2 * k - n))) * ((k : ℝ) + n - σ + Real.sqrt (polyDetQ k n σ)) :=
  (rfl)

/-- The tail critical value $\lambda_r^{\mathrm{tail}} := -\omega \frac{r - k}{k r (k - \sigma)}$
for $r \ge 2k$. -/
def lambdaTail (ω σ : ℝ) (k r : ℕ) : ℝ :=
  -ω * ((r : ℝ) - k) / ((k : ℝ) * r * ((k : ℝ) - σ))

theorem lambdaTail_def (ω σ : ℝ) (k r : ℕ) :
    lambdaTail ω σ k r = -ω * ((r : ℝ) - k) / ((k : ℝ) * r * ((k : ℝ) - σ)) := (rfl)

/-- The tail accumulation threshold $\lambda_\infty := -\frac{\omega}{k(k - \sigma)}$. -/
def lambdaInf (ω σ : ℝ) (k : ℕ) : ℝ :=
  -ω / ((k : ℝ) * ((k : ℝ) - σ))

theorem lambdaInf_def (ω σ : ℝ) (k : ℕ) :
    lambdaInf ω σ k = -ω / ((k : ℝ) * ((k : ℝ) - σ)) := (rfl)

end

end Papers.arxiv_2609_23145
end
