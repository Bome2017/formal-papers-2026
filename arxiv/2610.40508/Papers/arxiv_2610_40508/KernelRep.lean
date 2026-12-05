module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lakshmi Lavanya, "Differentiation and
   Shift Property Characterisations of the Group Fourier Transform on the Heisenberg Group",
   arXiv:2610.40508, https://arxiv.org/abs/2610.40508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2610_40508.PrelimsDeriv

import PaperLib.MeasureTheory.Function.Lp.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.NhdsWithin
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Basis
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Parseval
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Dirac Delta Property, Weak $L^\infty$ Representatives, and Kernel Representation

Formalizes Section 3 (`\label{sec:ddhn}`) of R. Lakshmi Lavanya, *Differentiation and Shift
Property Characterisations of the Group Fourier Transform on the Heisenberg Group*
(`arXiv:2610.40508`), together with the definitions of the Heisenberg differentiation and shift
properties and the simultaneous conull specialization (`\label{rem:fixed-lambda}`).

## Main declarations

- `hermiteBasis`, `hermiteBasis_apply`, `l2Pairing_ext`, `l2Pairing_ext_schwartz`: orthonormal
  Hermite basis of $L^2(\mathbb{R}^n)$ and inner-product extensionality.
- `IdentityNhdsHn`, `IsHeisenbergDiracDeltaFamily`, `exists_isHeisenbergDiracDeltaFamily`:
  Heisenberg Dirac delta families (`\label{def:ddf}`) and their $L^1$ embeddings.
- `plancherelMeasure`, `WeakBoundedOp`, `WeakLInftyOp`, `groupFourierTransformWeak`:
  Plancherel measure, the weak $L^\infty$ operator space (`\label{def:clt}`), and the group
  Fourier transform as a bounded linear map into `WeakLInftyOp n`.
- `IsNormalizedRep`, `exists_normalizedRep`, `isNormalizedRep_ae_eq`,
  `HasHeisenbergDiracDeltaProp`, `tendsto_groupFourierTransformHn_diracDelta`,
  `groupFourierTransformWeak_hasHeisenbergDiracDeltaProp`: normalized operator representatives
  (`\label{rem:reps}`), the Dirac delta property (`\label{def:ddp}`), and Proposition 3.3
  (`\label{prop:pi-ddp}`).
- `exists_kernelRep`: kernel representation (`\label{lemE}`) of continuous linear maps on
  $L^1(\mathbb{H}^n)$ into $\mathcal{B}(L^2(\mathbb{R}^n))$.
- `continuous_rightTrans`, `exists_countable_dense_schwartzHn`, `HasHeisenbergDiffProp`,
  `HasHeisenbergShiftProp`, `HasHeisenbergDiffProp.ae_forall`,
  `HasHeisenbergShiftProp.ae_forall`: differentiation (`\label{def:hdp}`) and shift
  (`\label{def:hsp}`) properties, their simultaneous fixed-$\lambda$ specialization
  (`\label{rem:fixed-lambda}`), and verification for `groupFourierTransformWeak`.

## Source correspondence

- `Diiferentiation_and_Shift_Characterisations.tex`, Section 3 (lines 282--474),
  Definition `\label{def:hdp}` (lines 482--491), and Definition `\label{def:hsp}` (lines 805--814).

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2610_40508

/-! ### Hermite Hilbert Basis of $L^2(\mathbb{R}^n)$ and Pairing Helpers -/

section HermiteBasis

variable {n : ℕ}

private def lpOfLpEquiv (n : ℕ) :
    Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) ≃ₗᵢ[ℂ] L2Rn n where
  toLinearMap := (Lp.compMeasurePreservingₗᵢ ℂ (@WithLp.ofLp 2 (Fin n → ℝ))
    (PiLp.volume_preserving_ofLp (Fin n))).toLinearMap
  invFun := Lp.compMeasurePreservingₗᵢ ℂ (@WithLp.toLp 2 (Fin n → ℝ))
    (PiLp.volume_preserving_toLp (Fin n))
  left_inv u := Lp.ext <| by
    filter_upwards [Lp.coeFn_compMeasurePreserving ((Lp.compMeasurePreservingₗᵢ ℂ
        (@WithLp.ofLp 2 (Fin n → ℝ)) (PiLp.volume_preserving_ofLp (Fin n))) u)
        (PiLp.volume_preserving_toLp (Fin n)),
      (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving u (PiLp.volume_preserving_ofLp (Fin n)))] with x h1 h2
    exact h1.trans h2
  right_inv u := Lp.ext <| by
    filter_upwards [Lp.coeFn_compMeasurePreserving ((Lp.compMeasurePreservingₗᵢ ℂ
        (@WithLp.toLp 2 (Fin n → ℝ)) (PiLp.volume_preserving_toLp (Fin n))) u)
        (PiLp.volume_preserving_ofLp (Fin n)),
      (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving u (PiLp.volume_preserving_toLp (Fin n)))] with x h1 h2
    exact h1.trans h2
  norm_map' u := (Lp.compMeasurePreservingₗᵢ ℂ (@WithLp.ofLp 2 (Fin n → ℝ))
    (PiLp.volume_preserving_ofLp (Fin n))).norm_map u

private lemma lpOfLpEquiv_hermitePi (α : Fin n → ℕ) :
    lpOfLpEquiv n (TauCeti.hermiteFunctionPiBasis ℂ (Fin n) α) =
      schwartzToL2 n (SchwartzMap.hermitePiSchwartz n α) := Lp.ext <| by
  filter_upwards [Lp.coeFn_compMeasurePreserving (TauCeti.hermiteFunctionPiBasis ℂ (Fin n) α)
      (PiLp.volume_preserving_ofLp (Fin n)),
    (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae_eq_comp
      (TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin n) α),
    coeFn_schwartzToL2 (SchwartzMap.hermitePiSchwartz n α)] with ξ hx1 hx2 hx3
  change ((Lp.compMeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ)) (PiLp.volume_preserving_ofLp
    (Fin n)) (TauCeti.hermiteFunctionPiBasis ℂ (Fin n) α) : _ → ℂ) ξ) = _
  rw [hx1, hx2, hx3, SchwartzMap.hermitePiSchwartz_apply]; rfl

/-- The multi-index Hermite orthonormal basis of $L^2(\mathbb{R}^n)$. -/
def hermiteBasis (n : ℕ) : HilbertBasis (Fin n → ℕ) ℂ (L2Rn n) :=
  HilbertBasis.mk (v := fun α ↦ schwartzToL2 n (SchwartzMap.hermitePiSchwartz n α))
    (by
      rw [show (fun α ↦ schwartzToL2 n (SchwartzMap.hermitePiSchwartz n α)) =
          fun α ↦ lpOfLpEquiv n (TauCeti.hermiteFunctionPiBasis ℂ (Fin n) α) from
        funext fun α ↦ (lpOfLpEquiv_hermitePi (n := n) α).symm]
      exact (TauCeti.hermiteFunctionPiBasis ℂ (Fin n)).orthonormal.comp_linearIsometry
        (lpOfLpEquiv n).toLinearIsometry)
    (fun x _ ↦ by
      rw [show Submodule.span ℂ (Set.range (fun α ↦ schwartzToL2 n
          (SchwartzMap.hermitePiSchwartz n α))) = (Submodule.span ℂ (Set.range
          (TauCeti.hermiteFunctionPiBasis ℂ (Fin n)))).map (lpOfLpEquiv n).toLinearMap from by
        rw [Submodule.map_span, ← Set.range_comp]
        exact congrArg (Submodule.span ℂ) (congrArg Set.range (funext fun α ↦
          (lpOfLpEquiv_hermitePi (n := n) α).symm))]
      have hmem : (lpOfLpEquiv n).symm x ∈ (Submodule.span ℂ
          (Set.range (TauCeti.hermiteFunctionPiBasis ℂ (Fin n)))).topologicalClosure := by
        rw [(TauCeti.hermiteFunctionPiBasis ℂ (Fin n)).dense_span]; trivial
      have himg : x ∈ (lpOfLpEquiv n) '' ((Submodule.span ℂ
          (Set.range (TauCeti.hermiteFunctionPiBasis ℂ (Fin n)))).topologicalClosure : Set _) :=
        ⟨(lpOfLpEquiv n).symm x, hmem, (lpOfLpEquiv n).apply_symm_apply x⟩
      change x ∈ closure (⇑(lpOfLpEquiv n).toHomeomorph '' (Submodule.span ℂ
        (Set.range (TauCeti.hermiteFunctionPiBasis ℂ (Fin n))) : Set _))
      rwa [← (lpOfLpEquiv n).toHomeomorph.image_closure])

@[simp] theorem hermiteBasis_apply (α : Fin n → ℕ) :
    hermiteBasis n α = schwartzToL2 n (SchwartzMap.hermitePiSchwartz n α) := by
  dsimp only [hermiteBasis]; rw [HilbertBasis.coe_mk]

theorem l2Pairing_ext {A B : L2Rn n →L[ℂ] L2Rn n}
    (h : ∀ φ ψ : L2Rn n, l2Pairing (A φ) ψ = l2Pairing (B φ) ψ) : A = B := by
  ext1 φ; refine ext_inner_left ℂ fun ψ ↦ ?_; rw [← l2Pairing_def, ← l2Pairing_def, h φ ψ]

theorem l2Pairing_ext_schwartz {A B : L2Rn n →L[ℂ] L2Rn n}
    (h : ∀ (φ : SchwartzRn n) (ψ : L2Rn n),
      l2Pairing (A (schwartzToL2 n φ)) ψ = l2Pairing (B (schwartzToL2 n φ)) ψ) : A = B :=
  l2Pairing_ext fun φ ψ ↦ (denseRange_schwartzToL2 n).induction_on φ
    (isClosed_eq ((continuous_const.inner (A.continuous)).comp continuous_id)
      ((continuous_const.inner (B.continuous)).comp continuous_id)) fun u ↦ h u ψ

end HermiteBasis

/-! ### Countable $\mathbb{Q}[i]$-Span Helpers -/

section QiSpan

private def qiRat (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩
private lemma qiRat_one : qiRat (1, 0) = 1 := Complex.ext (by simp [qiRat]) (by simp [qiRat])
private lemma qiRat_mul (q₁ q₂ : ℚ × ℚ) :
    qiRat (q₁.1 * q₂.1 - q₁.2 * q₂.2, q₁.1 * q₂.2 + q₁.2 * q₂.1) = qiRat q₁ * qiRat q₂ :=
  Complex.ext (by simp [qiRat, Complex.mul_re]) (by simp [qiRat, Complex.mul_im])

private lemma denseRange_qiRat : DenseRange qiRat := by
  rw [Metric.denseRange_iff]; intro z r hr
  obtain ⟨q₁, hq₁⟩ := Rat.denseRange_cast.exists_dist_lt z.re (half_pos hr)
  obtain ⟨q₂, hq₂⟩ := Rat.denseRange_cast.exists_dist_lt z.im (half_pos hr)
  refine ⟨(q₁, q₂), ?_⟩; rw [Complex.dist_eq]
  have hnorm : ‖z - qiRat (q₁, q₂)‖ ≤ |z.re - q₁| + |z.im - q₂| := by
    calc ‖z - qiRat (q₁, q₂)‖ ≤ ‖((z.re - q₁ : ℝ) : ℂ)‖ + ‖((z.im - q₂ : ℝ) : ℂ) * Complex.I‖ := by
          convert norm_add_le _ _ using 2; exact Complex.ext (by simp [qiRat]) (by simp [qiRat])
      _ = |z.re - q₁| + |z.im - q₂| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [Real.dist_eq z.re q₁ ▸ hq₁, Real.dist_eq z.im q₂ ▸ hq₂]

private def qiComb {κ E : Type*} [AddCommMonoid E] [Module ℂ E]
    (v : κ → E) (l : List (κ × (ℚ × ℚ))) : E := (l.map fun p ↦ qiRat p.2 • v p.1).sum
private lemma qiComb_nil {κ E : Type*} [AddCommMonoid E] [Module ℂ E] (v : κ → E) :
    qiComb v [] = 0 := rfl
private lemma qiComb_singleton_one {κ E : Type*} [AddCommMonoid E] [Module ℂ E]
    (v : κ → E) (k : κ) : qiComb v [(k, (1, 0))] = v k := by simp [qiComb, qiRat_one]
private lemma qiComb_append {κ E : Type*} [AddCommMonoid E] [Module ℂ E]
    (v : κ → E) (l₁ l₂ : List (κ × (ℚ × ℚ))) :
    qiComb v (l₁ ++ l₂) = qiComb v l₁ + qiComb v l₂ := by simp [qiComb]

private lemma qiComb_smul {κ E : Type*} [AddCommMonoid E] [Module ℂ E]
    (v : κ → E) (q : ℚ × ℚ) (l : List (κ × (ℚ × ℚ))) : qiRat q • qiComb v l = qiComb v
      (l.map fun p ↦ (p.1, (q.1 * p.2.1 - q.2 * p.2.2, q.1 * p.2.2 + q.2 * p.2.1))) := by
  induction l with
  | nil => simp [qiComb]
  | cons p t ih =>
    simp only [qiComb, List.map_cons, List.sum_cons, smul_add]
    change qiRat q • (qiRat p.2 • v p.1) + qiRat q • qiComb v t = _
    rw [ih, ← smul_assoc, smul_eq_mul, qiRat_mul]; rfl

private lemma qiComb_sub {κ E : Type*} [AddCommGroup E] [Module ℂ E]
    (v : κ → E) (l₁ l₂ : List (κ × (ℚ × ℚ))) : qiComb v l₁ - qiComb v l₂ =
      qiComb v (l₁ ++ l₂.map fun p ↦ (p.1, (-p.2.1, -p.2.2))) := by
  rw [sub_eq_add_neg, qiComb_append]; congr 1
  rw [show -qiComb v l₂ = qiRat (-1, 0) • qiComb v l₂ from by
    rw [show qiRat (-1, 0) = -1 from Complex.ext (by simp [qiRat]) (by simp [qiRat]), neg_one_smul],
    qiComb_smul]
  congr 1; exact List.map_congr_left fun p _ ↦ by ext <;> simp

end QiSpan

/-! ### Heisenberg Dirac Delta Family (`\label{def:ddf}`) -/

/-- Open neighborhoods of the identity $1 \in \mathbb{H}^n$, ordered by inclusion. -/
abbrev IdentityNhdsHn (n : ℕ) :=
  {U : Set (HeisenbergHn n) // IsOpen U ∧ (1 : HeisenbergHn n) ∈ U}

local instance (n : ℕ) : Nonempty (IdentityNhdsHn n) := ⟨⟨Set.univ, isOpen_univ, mem_univ _⟩⟩
local instance (n : ℕ) : IsCodirectedOrder (IdentityNhdsHn n) where
  directed U V := ⟨⟨U.1 ∩ V.1, U.2.1.inter V.2.1, ⟨U.2.2, V.2.2⟩⟩,
    Set.inter_subset_left, Set.inter_subset_right⟩

section DiracDelta

/-- A Heisenberg Dirac delta family: a net $(\delta_U)_{U \in N_0}$ in
$C_c(\mathbb{H}^n)$ of nonnegative functions supported in $U$ with unit Haar integral. -/
structure IsHeisenbergDiracDeltaFamily (n : ℕ)
    (δ : IdentityNhdsHn n → HeisenbergHn n → ℝ) : Prop where
  continuous : ∀ U, Continuous (δ U)
  hasCompactSupport : ∀ U, HasCompactSupport (δ U)
  tsupport_subset : ∀ U, tsupport (δ U) ⊆ U.1
  nonneg : ∀ U g, 0 ≤ δ U g
  integral_eq_one : ∀ U, ∫ g, δ U g ∂(haarMeasure n) = 1

theorem isHeisenbergDiracDeltaFamily_iff (n : ℕ)
    (δ : IdentityNhdsHn n → HeisenbergHn n → ℝ) : IsHeisenbergDiracDeltaFamily n δ ↔
      (∀ U, Continuous (δ U)) ∧ (∀ U, HasCompactSupport (δ U)) ∧ (∀ U, tsupport (δ U) ⊆ U.1) ∧
        (∀ U g, 0 ≤ δ U g) ∧ (∀ U, ∫ g, δ U g ∂(haarMeasure n) = 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsHeisenbergDiracDeltaFamily
variable {n : ℕ} {δ : IdentityNhdsHn n → HeisenbergHn n → ℝ}

theorem integrable (hδ : IsHeisenbergDiracDeltaFamily n δ) (U : IdentityNhdsHn n) :
    Integrable (δ U) (haarMeasure n) :=
  (hδ.continuous U).integrable_of_hasCompactSupport (hδ.hasCompactSupport U)
theorem integrable_ofReal (hδ : IsHeisenbergDiracDeltaFamily n δ) (U : IdentityNhdsHn n) :
    Integrable (fun g ↦ (δ U g : ℂ)) (haarMeasure n) :=
  Complex.ofRealCLM.integrable_comp (hδ.integrable U)
/-- Embedding of $\delta_U$ into $L^1(\mathbb{H}^n)$. -/
def toL1 (hδ : IsHeisenbergDiracDeltaFamily n δ) (U : IdentityNhdsHn n) : L1Hn n :=
  (hδ.integrable_ofReal U).toL1 (fun g ↦ (δ U g : ℂ))
theorem coeFn_toL1 (hδ : IsHeisenbergDiracDeltaFamily n δ) (U : IdentityNhdsHn n) :
    (⇑(hδ.toL1 U) : HeisenbergHn n → ℂ) =ᵐ[haarMeasure n] fun g ↦ (δ U g : ℂ) :=
  (hδ.integrable_ofReal U).coeFn_toL1
theorem integral_toL1_eq_one (hδ : IsHeisenbergDiracDeltaFamily n δ) (U : IdentityNhdsHn n) :
    ∫ g, (hδ.toL1 U : HeisenbergHn n → ℂ) g ∂(haarMeasure n) = 1 := by
  rw [integral_congr_ae (hδ.coeFn_toL1 U), integral_complex_ofReal, hδ.integral_eq_one U,
    Complex.ofReal_one]
theorem norm_toL1_eq_one (hδ : IsHeisenbergDiracDeltaFamily n δ) (U : IdentityNhdsHn n) :
    ‖hδ.toL1 U‖ = 1 := by
  rw [L1.norm_eq_integral_norm, integral_congr_ae ((hδ.coeFn_toL1 U).mono fun g hg ↦ by
    rw [hg, Complex.norm_real, Real.norm_of_nonneg (hδ.nonneg U g)]), hδ.integral_eq_one U]

end IsHeisenbergDiracDeltaFamily

/-- Existence of a Heisenberg Dirac delta family on $\mathbb{H}^n$. -/
theorem exists_isHeisenbergDiracDeltaFamily (n : ℕ) :
    ∃ δ : IdentityNhdsHn n → HeisenbergHn n → ℝ, IsHeisenbergDiracDeltaFamily n δ := by
  choose φ hφ0 hφU hφint using fun U : IdentityNhdsHn n ↦
    TauCeti.exists_nonneg_tsupport_subset_integral_eq_one (haarMeasure n) (U.2.1.mem_nhds U.2.2)
  exact ⟨fun U g ↦ φ U g, fun U ↦ (φ U).continuous, fun U ↦ (φ U).hasCompactSupport,
    hφU, fun U g ↦ hφ0 U g, hφint⟩

end DiracDelta

/-! ### Plancherel Measure and Weak $L^\infty$ Operator Space (`\label{def:clt}`) -/

section WeakLInfty

variable {n : ℕ}

/-- Plancherel measure $d\mu(\lambda) = (2\pi)^{-n-1} |\lambda|^n\, d\lambda$ on $\mathbb{R}$. -/
def plancherelMeasure (n : ℕ) : Measure ℝ := volume.withDensity
  (fun lam : ℝ ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-((n : ℝ) + 1)) * |lam| ^ n))

theorem plancherelMeasure_ae_eq_volume (n : ℕ) :
    ae (plancherelMeasure n) = ae (volume : Measure ℝ) := by
  refine le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    ((withDensity_absolutelyContinuous' (by fun_prop) ?_).ae_le)
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with lam hlam
  exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (pow_pos (abs_pos.mpr hlam) n))

theorem ae_ne_zero_plancherelMeasure (n : ℕ) : ∀ᵐ lam ∂(plancherelMeasure n), lam ≠ 0 := by
  rw [plancherelMeasure_ae_eq_volume]; exact (volume : Measure ℝ).ae_ne 0

/-- Weakly measurable, essentially norm-bounded family $\lambda \mapsto T(\lambda)$ in
$\mathcal{B}(L^2(\mathbb{R}^n))$ with respect to the Plancherel measure. -/
structure WeakBoundedOp (n : ℕ) where
  /-- Underlying operator-valued function $\lambda \mapsto T(\lambda)$. -/
  toFun : ℝ → (L2Rn n →L[ℂ] L2Rn n)
  weaklyMeasurable : ∀ φ ψ : L2Rn n,
    AEStronglyMeasurable (fun lam ↦ l2Pairing (toFun lam φ) ψ) (plancherelMeasure n)
  essBounded : ∃ M : ℝ, ∀ᵐ lam ∂(plancherelMeasure n), ‖toFun lam‖ ≤ M

namespace WeakBoundedOp

instance instZero : Zero (WeakBoundedOp n) := ⟨⟨fun _ ↦ 0,
  fun _ _ ↦ by simpa [l2Pairing_def] using aestronglyMeasurable_const,
  ⟨0, .of_forall fun _ ↦ (norm_zero (E := L2Rn n →L[ℂ] L2Rn n)).le⟩⟩⟩
instance instAdd : Add (WeakBoundedOp n) := ⟨fun A B ↦ ⟨A.toFun + B.toFun,
  fun φ ψ ↦ ((A.weaklyMeasurable φ ψ).add (B.weaklyMeasurable φ ψ)).congr
    (.of_forall fun lam ↦ by simp [l2Pairing_add_left]),
  let ⟨M₁, h₁⟩ := A.essBounded; let ⟨M₂, h₂⟩ := B.essBounded
  ⟨M₁ + M₂, by filter_upwards [h₁, h₂] with lam hl₁ hl₂
               exact (norm_add_le (A.toFun lam) (B.toFun lam)).trans (add_le_add hl₁ hl₂)⟩⟩⟩
instance instNeg : Neg (WeakBoundedOp n) := ⟨fun A ↦ ⟨-A.toFun,
  fun φ ψ ↦ (A.weaklyMeasurable φ ψ).neg.congr (.of_forall fun lam ↦ by simp [l2Pairing_def]),
  let ⟨M, hM⟩ := A.essBounded; ⟨M, hM.mono fun lam h ↦ (norm_neg (A.toFun lam)).le.trans h⟩⟩⟩
instance instSub : Sub (WeakBoundedOp n) := ⟨fun A B ↦ A + (-B)⟩
instance instSMul : SMul ℂ (WeakBoundedOp n) := ⟨fun c A ↦ ⟨c • A.toFun,
  fun φ ψ ↦ ((A.weaklyMeasurable φ ψ).const_mul c).congr
    (.of_forall fun lam ↦ by simp [l2Pairing_smul_left]),
  let ⟨M, hM⟩ := A.essBounded; ⟨‖c‖ * M, hM.mono fun lam h ↦
    (norm_smul c (A.toFun lam)).le.trans (mul_le_mul_of_nonneg_left h (norm_nonneg c))⟩⟩⟩

/-- Essential supremum operator norm with respect to `plancherelMeasure n`. -/
def essSupNorm (A : WeakBoundedOp n) : ℝ :=
  sInf {M : ℝ | 0 ≤ M ∧ ∀ᵐ lam ∂(plancherelMeasure n), ‖A.toFun lam‖ ≤ M}
private lemma essSupNorm_set_nonempty (A : WeakBoundedOp n) :
    {M : ℝ | 0 ≤ M ∧ ∀ᵐ lam ∂(plancherelMeasure n), ‖A.toFun lam‖ ≤ M}.Nonempty :=
  let ⟨M, hM⟩ := A.essBounded
  ⟨max M 0, le_max_right _ _, hM.mono fun _ h ↦ h.trans (le_max_left _ _)⟩
lemma essSupNorm_nonneg (A : WeakBoundedOp n) : 0 ≤ A.essSupNorm :=
  Real.sInf_nonneg fun _ h ↦ h.1

lemma ae_norm_le_essSupNorm (A : WeakBoundedOp n) :
    ∀ᵐ lam ∂(plancherelMeasure n), ‖A.toFun lam‖ ≤ A.essSupNorm := by
  have hmem : ∀ k : ℕ, ∃ M : ℝ,
      (0 ≤ M ∧ ∀ᵐ lam ∂(plancherelMeasure n), ‖A.toFun lam‖ ≤ M) ∧
        M < A.essSupNorm + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    obtain ⟨M, hM, hMlt⟩ := (csInf_lt_iff (⟨0, fun _ (h : 0 ≤ _ ∧ _) ↦ h.1⟩ :
      BddBelow {M : ℝ | 0 ≤ M ∧ ∀ᵐ lam ∂(plancherelMeasure n), ‖A.toFun lam‖ ≤ M})
      (essSupNorm_set_nonempty A)).mp
      (lt_add_of_pos_right A.essSupNorm (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))
    change 0 ≤ M ∧ ∀ᵐ lam ∂(plancherelMeasure n), ‖A.toFun lam‖ ≤ M at hM
    exact ⟨M, hM, hMlt⟩
  choose M hM_mem hM_lt using hmem
  have hM2 : ∀ k : ℕ, ∀ᵐ lam ∂(plancherelMeasure n), ‖A.toFun lam‖ ≤ M k := fun k ↦ (hM_mem k).2
  have htend : Tendsto (fun k : ℕ ↦ A.essSupNorm + ((k : ℝ) + 1)⁻¹) atTop (𝓝 A.essSupNorm) := by
    simpa using (tendsto_const_nhds (x := A.essSupNorm)).add
      (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
  filter_upwards [ae_all_iff.mpr hM2] with lam hlam
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ (hlam k).trans (hM_lt k).le

lemma essSupNorm_le_of_ae {A : WeakBoundedOp n} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ lam ∂(plancherelMeasure n), ‖A.toFun lam‖ ≤ M) : A.essSupNorm ≤ M :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hM0, hM⟩

lemma essSupNorm_congr_ae {A B : WeakBoundedOp n}
    (h : WeakBoundedOp.toFun A =ᵐ[plancherelMeasure n] B.toFun) : A.essSupNorm = B.essSupNorm := by
  refine le_antisymm (essSupNorm_le_of_ae (essSupNorm_nonneg B) ?_)
    (essSupNorm_le_of_ae (essSupNorm_nonneg A) ?_)
  · filter_upwards [B.ae_norm_le_essSupNorm, h] with lam hB hAB; rw [hAB]; exact hB
  · filter_upwards [A.ae_norm_le_essSupNorm, h] with lam hA hAB; rw [← hAB]; exact hA

lemma essSupNorm_zero : (0 : WeakBoundedOp n).essSupNorm = 0 :=
  le_antisymm (essSupNorm_le_of_ae (A := (0 : WeakBoundedOp n)) (M := (0 : ℝ)) (le_refl 0)
    (.of_forall fun _ ↦ (norm_zero (E := L2Rn n →L[ℂ] L2Rn n)).le)) (essSupNorm_nonneg _)

lemma essSupNorm_eq_zero_iff (A : WeakBoundedOp n) :
    A.essSupNorm = 0 ↔ A.toFun =ᵐ[plancherelMeasure n] 0 := by
  refine ⟨fun h ↦ A.ae_norm_le_essSupNorm.mono fun _ hlam ↦ ?_, fun h ↦
    le_antisymm (essSupNorm_le_of_ae (M := 0) (le_refl 0)
      (h.mono fun _ hl ↦ by rw [hl, Pi.zero_apply, norm_zero])) (essSupNorm_nonneg A)⟩
  rw [h] at hlam; exact norm_le_zero_iff.mp hlam

lemma essSupNorm_add_le (A B : WeakBoundedOp n) :
    (A + B).essSupNorm ≤ A.essSupNorm + B.essSupNorm :=
  essSupNorm_le_of_ae (add_nonneg A.essSupNorm_nonneg B.essSupNorm_nonneg) <| by
    filter_upwards [A.ae_norm_le_essSupNorm, B.ae_norm_le_essSupNorm] with lam hA hB
    exact (norm_add_le (A.toFun lam) (B.toFun lam)).trans (add_le_add hA hB)

lemma essSupNorm_neg (A : WeakBoundedOp n) : (-A).essSupNorm = A.essSupNorm := by
  refine le_antisymm (essSupNorm_le_of_ae A.essSupNorm_nonneg ?_)
    (essSupNorm_le_of_ae (essSupNorm_nonneg _) ?_)
  · exact A.ae_norm_le_essSupNorm.mono fun lam h ↦ by change ‖-A.toFun lam‖ ≤ _; rwa [norm_neg]
  · exact (-A).ae_norm_le_essSupNorm.mono fun lam h ↦ by
      change ‖-A.toFun lam‖ ≤ _ at h; rwa [norm_neg] at h

lemma essSupNorm_smul_le (c : ℂ) (A : WeakBoundedOp n) :
    (c • A).essSupNorm ≤ ‖c‖ * A.essSupNorm :=
  essSupNorm_le_of_ae (mul_nonneg (norm_nonneg c) A.essSupNorm_nonneg) <|
    A.ae_norm_le_essSupNorm.mono fun lam hA ↦
      (norm_smul c (A.toFun lam)).symm ▸ mul_le_mul_of_nonneg_left hA (norm_nonneg c)

/-- Equivalence relation on `WeakBoundedOp n` by a.e. equality w.r.t. `plancherelMeasure n`. -/
def setoid (n : ℕ) : Setoid (WeakBoundedOp n) where
  r A B := A.toFun =ᵐ[plancherelMeasure n] B.toFun
  iseqv := ⟨fun _ ↦ .rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

end WeakBoundedOp

/-- The weak $L^\infty$ operator space
$L^\infty(\mathbb{R}^*, \mathcal{B}(L^2(\mathbb{R}^n)), d\mu)$. -/
def WeakLInftyOp (n : ℕ) := Quotient (WeakBoundedOp.setoid n)

namespace WeakLInftyOp

/-- Quotient constructor for `WeakLInftyOp n`. -/
def mk (A : WeakBoundedOp n) : WeakLInftyOp n := Quotient.mk _ A

private lemma ind {p : WeakLInftyOp n → Prop} (h : ∀ A, p (mk A)) (x : WeakLInftyOp n) : p x :=
  Quotient.ind h x

lemma mk_eq_iff {A B : WeakBoundedOp n} :
    mk A = mk B ↔ A.toFun =ᵐ[plancherelMeasure n] B.toFun := Quotient.eq

/-- Addition on `WeakLInftyOp n`. -/
def addFn : WeakLInftyOp n → WeakLInftyOp n → WeakLInftyOp n :=
  Quotient.lift₂ (fun A B ↦ mk (A + B)) fun _ _ _ _ h₁ h₂ ↦ mk_eq_iff.mpr <| h₁.add h₂

/-- Negation on `WeakLInftyOp n`. -/
def negFn : WeakLInftyOp n → WeakLInftyOp n :=
  Quotient.lift (fun A ↦ mk (-A)) fun _ _ h ↦ mk_eq_iff.mpr <| h.neg

/-- Essential supremum norm on `WeakLInftyOp n`. -/
def normFn : WeakLInftyOp n → ℝ :=
  Quotient.lift WeakBoundedOp.essSupNorm fun _ _ h ↦ WeakBoundedOp.essSupNorm_congr_ae h

instance instAddCommGroup : AddCommGroup (WeakLInftyOp n) :=
  { zero := mk 0, add := addFn, neg := negFn, sub := fun x y ↦ addFn x (negFn y)
    add_assoc := Quotient.ind fun a ↦ Quotient.ind fun b ↦ Quotient.ind fun c ↦
      show mk ((a + b) + c) = mk (a + (b + c)) from
        mk_eq_iff.mpr <| .of_forall fun lam ↦ add_assoc (a.toFun lam) (b.toFun lam) (c.toFun lam)
    zero_add := Quotient.ind fun a ↦ show mk (0 + a) = mk a from
      mk_eq_iff.mpr <| .of_forall fun lam ↦ zero_add (a.toFun lam)
    add_zero := Quotient.ind fun a ↦ show mk (a + 0) = mk a from
      mk_eq_iff.mpr <| .of_forall fun lam ↦ add_zero (a.toFun lam)
    neg_add_cancel := Quotient.ind fun a ↦ show mk (-a + a) = mk 0 from
      mk_eq_iff.mpr <| .of_forall fun lam ↦ neg_add_cancel (a.toFun lam)
    add_comm := Quotient.ind fun a ↦ Quotient.ind fun b ↦ show mk (a + b) = mk (b + a) from
      mk_eq_iff.mpr <| .of_forall fun lam ↦ add_comm (a.toFun lam) (b.toFun lam)
    nsmul := @nsmulRec (WeakLInftyOp n) ⟨mk 0⟩ ⟨addFn⟩
    zsmul := @zsmulRec (WeakLInftyOp n) ⟨mk 0⟩ ⟨addFn⟩ ⟨negFn⟩
      (@nsmulRec (WeakLInftyOp n) ⟨mk 0⟩ ⟨addFn⟩)
    sub_eq_add_neg := fun _ _ ↦ rfl }

instance instNormedAddCommGroup : NormedAddCommGroup (WeakLInftyOp n) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := normFn
      map_zero' := show (0 : WeakBoundedOp n).essSupNorm = 0 from WeakBoundedOp.essSupNorm_zero
      neg' := Quotient.ind fun a ↦
        show (-a).essSupNorm = a.essSupNorm from WeakBoundedOp.essSupNorm_neg a
      add_le' := Quotient.ind fun a ↦ Quotient.ind fun b ↦
        show (a + b).essSupNorm ≤ a.essSupNorm + b.essSupNorm from
          WeakBoundedOp.essSupNorm_add_le a b
      eq_zero_of_map_eq_zero' := Quotient.ind fun A (hA : A.essSupNorm = 0) ↦
        mk_eq_iff.mpr ((WeakBoundedOp.essSupNorm_eq_zero_iff A).mp hA) }

instance instSMulComplex : SMul ℂ (WeakLInftyOp n) :=
  ⟨fun c ↦ Quotient.lift (fun A ↦ mk (c • A)) fun _ _ h ↦ mk_eq_iff.mpr <| h.mono fun _ hl ↦
    congrArg (c • ·) hl⟩

instance instModule : Module ℂ (WeakLInftyOp n) where
  one_smul := Quotient.ind fun a ↦ show mk ((1 : ℂ) • a) = mk a from
    mk_eq_iff.mpr <| .of_forall fun lam ↦ one_smul ℂ (a.toFun lam)
  mul_smul c₁ c₂ := Quotient.ind fun a ↦ show mk ((c₁ * c₂) • a) = mk (c₁ • (c₂ • a)) from
    mk_eq_iff.mpr <| .of_forall fun lam ↦ mul_smul c₁ c₂ (a.toFun lam)
  smul_zero c := show mk (c • (0 : WeakBoundedOp n)) = mk 0 from
    mk_eq_iff.mpr <| .of_forall fun _ ↦ smul_zero c
  smul_add c := Quotient.ind fun a ↦ Quotient.ind fun b ↦ show mk (c • (a + b)) =
    mk (c • a + c • b) from mk_eq_iff.mpr <| .of_forall fun lam ↦
      smul_add c (a.toFun lam) (b.toFun lam)
  add_smul c₁ c₂ := Quotient.ind fun a ↦ show mk ((c₁ + c₂) • a) = mk (c₁ • a + c₂ • a) from
    mk_eq_iff.mpr <| .of_forall fun lam ↦ add_smul c₁ c₂ (a.toFun lam)
  zero_smul := Quotient.ind fun a ↦ show mk ((0 : ℂ) • a) = mk 0 from
    mk_eq_iff.mpr <| .of_forall fun lam ↦ zero_smul ℂ (a.toFun lam)

instance instNormedSpace : NormedSpace ℂ (WeakLInftyOp n) where
  norm_smul_le c := Quotient.ind fun a ↦
    show (c • a).essSupNorm ≤ ‖c‖ * a.essSupNorm from WeakBoundedOp.essSupNorm_smul_le c a

private lemma mk_zero : (0 : WeakLInftyOp n) = mk 0 := rfl
private lemma mk_add (A B : WeakBoundedOp n) : mk A + mk B = mk (A + B) := rfl
private lemma mk_neg (A : WeakBoundedOp n) : -mk A = mk (-A) := rfl
private lemma mk_smul (c : ℂ) (A : WeakBoundedOp n) : c • mk A = mk (c • A) := rfl

/-- A chosen representative function $\mathbb{R} \to \mathcal{B}(L^2(\mathbb{R}^n))$ for a class
in `WeakLInftyOp n`. -/
def aeFun (x : WeakLInftyOp n) : ℝ → (L2Rn n →L[ℂ] L2Rn n) := (Quotient.out x).toFun

lemma norm_mk (A : WeakBoundedOp n) : ‖mk A‖ = A.essSupNorm := rfl
lemma aeFun_mk (A : WeakBoundedOp n) : (mk A).aeFun =ᵐ[plancherelMeasure n] A.toFun :=
  Quotient.exact (Quotient.out_eq (mk A))
lemma eq_iff_aeFun_ae_eq {x y : WeakLInftyOp n} :
    x = y ↔ x.aeFun =ᵐ[plancherelMeasure n] y.aeFun := by
  induction x using ind with | h A => induction y using ind with | h B =>
    exact ⟨fun h ↦ by rw [h], fun h ↦
      mk_eq_iff.mpr ((aeFun_mk A).symm.trans (h.trans (aeFun_mk B)))⟩
lemma norm_aeFun_le (x : WeakLInftyOp n) : ∀ᵐ lam ∂(plancherelMeasure n), ‖x.aeFun lam‖ ≤ ‖x‖ := by
  induction x using ind with | h A =>
    filter_upwards [aeFun_mk A, A.ae_norm_le_essSupNorm] with lam h1 h2; rw [h1, norm_mk]; exact h2
lemma norm_le_iff {x : WeakLInftyOp n} {M : ℝ} (hM : 0 ≤ M) :
    ‖x‖ ≤ M ↔ ∀ᵐ lam ∂(plancherelMeasure n), ‖x.aeFun lam‖ ≤ M := by
  induction x using ind with | h A =>
    refine ⟨fun h ↦ (norm_aeFun_le (mk A)).mono fun _ h1 ↦ h1.trans h, fun h ↦ ?_⟩
    rw [norm_mk]; exact WeakBoundedOp.essSupNorm_le_of_ae hM <| by
      filter_upwards [aeFun_mk A, h] with lam h1 h2; rw [← h1]; exact h2
lemma aeFun_zero : (0 : WeakLInftyOp n).aeFun =ᵐ[plancherelMeasure n] 0 := by
  rw [mk_zero]; filter_upwards [aeFun_mk (0 : WeakBoundedOp n)] with lam h; rw [h]; rfl
lemma aeFun_add (x y : WeakLInftyOp n) :
    (x + y).aeFun =ᵐ[plancherelMeasure n] fun lam ↦ x.aeFun lam + y.aeFun lam := by
  induction x using ind with | h A => induction y using ind with | h B =>
    rw [mk_add]; filter_upwards [aeFun_mk (A + B), aeFun_mk A, aeFun_mk B] with lam hAB hA hB
    rw [hAB]; change A.toFun lam + B.toFun lam = _; rw [hA, hB]
lemma aeFun_neg (x : WeakLInftyOp n) :
    (-x).aeFun =ᵐ[plancherelMeasure n] fun lam ↦ -x.aeFun lam := by
  induction x using ind with | h A =>
    rw [mk_neg]; filter_upwards [aeFun_mk (-A), aeFun_mk A] with lam hnA hA
    rw [hnA]; change -A.toFun lam = _; rw [hA]
lemma aeFun_smul (c : ℂ) (x : WeakLInftyOp n) :
    (c • x).aeFun =ᵐ[plancherelMeasure n] fun lam ↦ c • x.aeFun lam := by
  induction x using ind with | h A =>
    rw [mk_smul]; filter_upwards [aeFun_mk (c • A), aeFun_mk A] with lam hcA hA
    rw [hcA]; change c • A.toFun lam = _; rw [hA]
lemma aeFun_sub (x y : WeakLInftyOp n) :
    (x - y).aeFun =ᵐ[plancherelMeasure n] fun lam ↦ x.aeFun lam - y.aeFun lam := by
  rw [sub_eq_add_neg]; filter_upwards [aeFun_add x (-y), aeFun_neg y] with lam h1 h2
  rw [h1, h2, sub_eq_add_neg]

end WeakLInftyOp

private lemma continuous_schrodingerRep_lam (g : HeisenbergHn n) (φ : L2Rn n) :
    Continuous (fun lam : ℝ ↦ schrodingerRep n lam g φ) := by
  refine SeqContinuous.continuous fun u lam hu ↦ tendsto_sub_nhds_zero_iff.mp ?_
  have hint_φ : Integrable (fun ξ ↦ ‖(φ : _ → ℂ) (ξ + horizImVec n g.horiz)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (horizImVec n g.horiz)).quasiMeasurePreserving)).mp
      ((Lp.memLp φ).comp_measurePreserving
        (measurePreserving_add_right volume (horizImVec n g.horiz)))
  refine l2_tendsto_zero_of_dominated
    (fun k ↦ schrodingerRep n (u k) g φ - schrodingerRep n lam g φ)
    (fun k ξ ↦ (schrodingerPhase n (u k) g ξ - schrodingerPhase n lam g ξ) *
      φ (ξ + horizImVec n g.horiz))
    (fun ξ ↦ 4 * ‖(φ : _ → ℂ) (ξ + horizImVec n g.horiz)‖ ^ 2)
    (fun k ↦ by
      filter_upwards [Lp.coeFn_sub (schrodingerRep n (u k) g φ) (schrodingerRep n lam g φ),
        coeFn_schrodingerRep (u k) g φ, coeFn_schrodingerRep lam g φ] with ξ hsub h1 h2
      simp only [Pi.sub_apply] at hsub; rw [hsub, h1, h2, schrodingerFun_def, schrodingerFun_def,
        sub_mul])
    (fun k ↦ by
      simp_rw [norm_mul, mul_pow]
      exact (((continuous_schrodingerPhase (u k) g).sub
        (continuous_schrodingerPhase lam g)).norm.pow 2).aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
          (measurePreserving_add_right volume
            (horizImVec n g.horiz)).quasiMeasurePreserving).norm.pow 2))
    (hint_φ.const_mul 4) (fun k ↦ .of_forall fun ξ ↦ by
      have hbd : ‖schrodingerPhase n (u k) g ξ - schrodingerPhase n lam g ξ‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_schrodingerPhase, norm_schrodingerPhase]; norm_num)
      rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans_eq (by norm_num)) (sq_nonneg _))
    (.of_forall fun ξ ↦ by
      have hc : Continuous fun r : ℝ ↦ schrodingerPhase n r g ξ := by
        simp_rw [schrodingerPhase_def]; fun_prop
      simp_rw [norm_mul, mul_pow]; simpa using ((((hc.tendsto lam).comp hu).sub
        (tendsto_const_nhds (x := schrodingerPhase n lam g ξ))).norm.pow 2).mul_const _)

lemma continuous_groupFourierTransformHn_lam (f : L1Hn n) (φ : L2Rn n) :
    Continuous (fun lam : ℝ ↦ groupFourierTransformHn n lam f φ) := by
  simp_rw [groupFourierTransformHn_apply]
  exact continuous_of_dominated
    (fun _ ↦ (integrable_smul_schrodingerRep _ f φ).aestronglyMeasurable)
    (bound := fun g ↦ ‖(f : HeisenbergHn n → ℂ) g‖ * ‖φ‖)
    (fun _ ↦ .of_forall fun _ ↦ by rw [norm_smul, norm_schrodingerRep_apply])
    ((L1.integrable_coeFn f).norm.mul_const ‖φ‖) (.of_forall fun g ↦
      (continuous_const (y := (f : HeisenbergHn n → ℂ) g)).smul (continuous_schrodingerRep_lam g φ))

/-- Weak bounded operator representative of $\lambda \mapsto \pi_\lambda(f)$. -/
def gftWeakOp (n : ℕ) (f : L1Hn n) : WeakBoundedOp n where
  toFun lam := groupFourierTransformHn n lam f
  weaklyMeasurable φ ψ := by
    simp_rw [l2Pairing_def]
    exact ((continuous_const (y := ψ)).inner
      (continuous_groupFourierTransformHn_lam f φ)).aestronglyMeasurable.mono_ac
      (withDensity_absolutelyContinuous volume _)
  essBounded := ⟨‖f‖, .of_forall fun lam ↦ norm_groupFourierTransformHn_le lam f⟩

/-- The group Fourier transform as a continuous linear map
$L^1(\mathbb{H}^n) \to L^\infty(\mathbb{R}^*, \mathcal{B}(L^2(\mathbb{R}^n)), d\mu)$. -/
def groupFourierTransformWeak (n : ℕ) : L1Hn n →L[ℂ] WeakLInftyOp n :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ WeakLInftyOp.mk (gftWeakOp n f)
       map_add' := fun f₁ f₂ ↦ WeakLInftyOp.mk_eq_iff.mpr (.of_forall fun lam ↦
         groupFourierTransformHn_add lam f₁ f₂)
       map_smul' := fun c f ↦ WeakLInftyOp.mk_eq_iff.mpr (.of_forall fun lam ↦
         groupFourierTransformHn_smul lam c f) } : L1Hn n →ₗ[ℂ] WeakLInftyOp n)
    1 fun f ↦ by
      change ‖WeakLInftyOp.mk (gftWeakOp n f)‖ ≤ 1 * ‖f‖
      rw [one_mul, WeakLInftyOp.norm_mk]
      exact WeakBoundedOp.essSupNorm_le_of_ae (norm_nonneg f)
        (.of_forall fun lam ↦ norm_groupFourierTransformHn_le lam f)

theorem groupFourierTransformWeak_apply_aeFun (n : ℕ) (f : L1Hn n) :
    (groupFourierTransformWeak n f).aeFun =ᵐ[plancherelMeasure n]
      fun lam ↦ groupFourierTransformHn n lam f := by
  change (WeakLInftyOp.mk (gftWeakOp n f)).aeFun =ᵐ[plancherelMeasure n] _
  exact WeakLInftyOp.aeFun_mk (gftWeakOp n f)

theorem norm_groupFourierTransformWeak_le (n : ℕ) : ‖groupFourierTransformWeak n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end WeakLInfty

/-! ### Normalized Representatives (`\label{rem:reps}`) and Dirac Delta Property
(`\label{def:ddp}`) -/

section NormalizedReps

variable {n : ℕ}

/-- A normalized representative $B_{\mathrm{norm}}$ of
$B : L^1(\mathbb{H}^n) \to L^\infty_{\mathrm{weak}}$ on a conull set
$\Lambda \subseteq \mathbb{R}^*$. -/
structure IsNormalizedRep (B : L1Hn n →L[ℂ] WeakLInftyOp n) (Λ : Set ℝ)
    (B_norm : ℝ → L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)) : Prop where
  subset_ne_zero : Λ ⊆ {lam : ℝ | lam ≠ 0}
  ae_mem : ∀ᵐ lam ∂(plancherelMeasure n), lam ∈ Λ
  bound : ∃ C : ℝ, ∀ lam ∈ Λ, ‖B_norm lam‖ ≤ C
  ae_eq : ∀ f : L1Hn n, ∀ᵐ lam ∂(plancherelMeasure n), B_norm lam f = (B f).aeFun lam

private lemma exists_countable_dense_l1Hn (n : ℕ) :
    ∃ D : Set (L1Hn n), D.Countable ∧ Dense D :=
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  TopologicalSpace.exists_countable_dense (L1Hn n)

private lemma exists_countable_dense_qi_l1Hn (n : ℕ) :
    ∃ D₀ : Set (L1Hn n), D₀.Countable ∧ Dense D₀ ∧ (0 : L1Hn n) ∈ D₀ ∧
      (∀ x ∈ D₀, ∀ y ∈ D₀, x + y ∈ D₀) ∧ (∀ x ∈ D₀, ∀ y ∈ D₀, x - y ∈ D₀) ∧
      (∀ q : ℚ × ℚ, ∀ x ∈ D₀, qiRat q • x ∈ D₀) := by
  obtain ⟨S, hSc, hSd⟩ := exists_countable_dense_l1Hn n
  have : Countable S := hSc.to_subtype
  let v : S → L1Hn n := fun s ↦ s.1
  refine ⟨Set.range (qiComb v), Set.countable_range _,
    hSd.mono fun s hs ↦ ⟨[(⟨s, hs⟩, (1, 0))], qiComb_singleton_one v ⟨s, hs⟩⟩,
    ⟨[], qiComb_nil v⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, qiComb_append v l₁ l₂⟩
  · rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩; exact ⟨_, (qiComb_sub v l₁ l₂).symm⟩
  · rintro q _ ⟨l, rfl⟩; exact ⟨_, (qiComb_smul v q l).symm⟩

/-- Existence of a normalized representative with operator norm bounded by `‖B‖`. -/
theorem exists_normalizedRep (B : L1Hn n →L[ℂ] WeakLInftyOp n) :
    ∃ (Λ : Set ℝ) (B_norm : ℝ → L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)),
      IsNormalizedRep B Λ B_norm ∧ ∀ lam ∈ Λ, ‖B_norm lam‖ ≤ ‖B‖ := by
  classical
  obtain ⟨D₀, hD₀c, hD₀d, _, hD₀add, hD₀sub, hD₀smul⟩ := exists_countable_dense_qi_l1Hn n
  have : Countable D₀ := hD₀c.to_subtype
  have h_add : ∀ᵐ lam ∂(plancherelMeasure n), ∀ x y : D₀,
      (B (x.1 + y.1)).aeFun lam = (B x.1).aeFun lam + (B y.1).aeFun lam :=
    ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun y ↦ (WeakLInftyOp.aeFun_add (B x.1) (B y.1)).mono
      fun lam hlam ↦ by rw [B.map_add, hlam]
  have h_smul : ∀ᵐ lam ∂(plancherelMeasure n), ∀ (q : ℚ × ℚ) (x : D₀),
      (B (qiRat q • x.1)).aeFun lam = qiRat q • (B x.1).aeFun lam :=
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun x ↦
      (WeakLInftyOp.aeFun_smul (qiRat q) (B x.1)).mono fun lam hlam ↦ by rw [B.map_smul, hlam]
  have h_norm : ∀ᵐ lam ∂(plancherelMeasure n), ∀ x : D₀, ‖(B x.1).aeFun lam‖ ≤ ‖B‖ * ‖x.1‖ :=
    ae_all_iff.mpr fun x ↦ (WeakLInftyOp.norm_aeFun_le (B x.1)).mono fun lam hlam ↦
      hlam.trans (B.le_opNorm x.1)
  let Λ : Set ℝ := {lam : ℝ | lam ≠ 0 ∧
    (∀ x y : D₀, (B (x.1 + y.1)).aeFun lam = (B x.1).aeFun lam + (B y.1).aeFun lam) ∧
    (∀ (q : ℚ × ℚ) (x : D₀), (B (qiRat q • x.1)).aeFun lam = qiRat q • (B x.1).aeFun lam) ∧
    (∀ x : D₀, ‖(B x.1).aeFun lam‖ ≤ ‖B‖ * ‖x.1‖)}
  have hΛ_ae : ∀ᵐ lam ∂(plancherelMeasure n), lam ∈ Λ := by
    filter_upwards [ae_ne_zero_plancherelMeasure n, h_add, h_smul, h_norm] with lam h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  let extendLam : ℝ → L1Hn n → (L2Rn n →L[ℂ] L2Rn n) := fun lam ↦
    hD₀d.extend (fun x : D₀ ↦ (B x.1).aeFun lam)
  have huc : ∀ lam ∈ Λ, UniformContinuous (fun x : D₀ ↦ (B x.1).aeFun lam) := fun lam hlam ↦ by
    rw [Metric.uniformContinuous_iff]; intro ε hε
    refine ⟨ε / (‖B‖ + 1), div_pos hε (by positivity), fun {x y} hxy ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm] at hxy; rw [dist_eq_norm]
    have hdiff : (B x.1).aeFun lam - (B y.1).aeFun lam = (B (x.1 - y.1)).aeFun lam := by
      have h1 := hlam.2.1 ⟨x.1 - y.1, hD₀sub x.1 x.2 y.1 y.2⟩ y
      rw [show x.1 - y.1 + y.1 = x.1 by abel] at h1; exact sub_eq_of_eq_add h1
    rw [hdiff]
    calc ‖(B (x.1 - y.1)).aeFun lam‖ ≤ ‖B‖ * ‖x.1 - y.1‖ :=
          hlam.2.2.2 ⟨x.1 - y.1, hD₀sub x.1 x.2 y.1 y.2⟩
      _ ≤ ‖B‖ * (ε / (‖B‖ + 1)) := mul_le_mul_of_nonneg_left hxy.le (norm_nonneg B)
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg B]
  have hcont : ∀ lam ∈ Λ, Continuous (extendLam lam) := fun lam hlam ↦
    (hD₀d.uniformContinuous_extend (huc lam hlam)).continuous
  have heq_D₀ : ∀ lam ∈ Λ, ∀ x : D₀, extendLam lam x.1 = (B x.1).aeFun lam :=
    fun lam hlam x ↦ hD₀d.extend_of_ind (huc lam hlam) x
  have hadd_ext : ∀ lam ∈ Λ, ∀ f g : L1Hn n,
      extendLam lam (f + g) = extendLam lam f + extendLam lam g := fun lam hlam f g ↦
    hD₀d.denseRange_val.induction_on f (isClosed_eq
      ((hcont lam hlam).comp (continuous_id.add continuous_const))
      ((hcont lam hlam).add continuous_const)) fun ⟨x, hx⟩ ↦
      hD₀d.denseRange_val.induction_on g (isClosed_eq
        ((hcont lam hlam).comp (continuous_const.add continuous_id))
        (continuous_const.add (hcont lam hlam))) fun ⟨y, hy⟩ ↦ by
        rw [heq_D₀ lam hlam ⟨x + y, hD₀add x hx y hy⟩, heq_D₀ lam hlam ⟨x, hx⟩,
          heq_D₀ lam hlam ⟨y, hy⟩]; exact hlam.2.1 ⟨x, hx⟩ ⟨y, hy⟩
  have hsmul_ext : ∀ lam ∈ Λ, ∀ (c : ℂ) (f : L1Hn n),
      extendLam lam (c • f) = c • extendLam lam f := fun lam hlam c f ↦
    denseRange_qiRat.induction_on c (isClosed_eq
      ((hcont lam hlam).comp (continuous_id.smul continuous_const))
      (continuous_id.smul continuous_const)) fun q ↦
      hD₀d.denseRange_val.induction_on f (isClosed_eq
        ((hcont lam hlam).comp (continuous_const_smul _))
        ((continuous_const_smul _).comp (hcont lam hlam))) fun ⟨x, hx⟩ ↦ by
        rw [heq_D₀ lam hlam ⟨qiRat q • x, hD₀smul q x hx⟩, heq_D₀ lam hlam ⟨x, hx⟩]
        exact hlam.2.2.1 q ⟨x, hx⟩
  have hbd_ext : ∀ lam ∈ Λ, ∀ f : L1Hn n, ‖extendLam lam f‖ ≤ ‖B‖ * ‖f‖ := fun lam hlam f ↦
    hD₀d.denseRange_val.induction_on f (isClosed_le (hcont lam hlam).norm (by fun_prop))
      fun ⟨x, hx⟩ ↦ by rw [heq_D₀ lam hlam ⟨x, hx⟩]; exact hlam.2.2.2 ⟨x, hx⟩
  let B_norm : ℝ → L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n) := fun lam ↦ if h : lam ∈ Λ then
    LinearMap.mkContinuous ({ toFun := extendLam lam, map_add' := hadd_ext lam h,
                              map_smul' := hsmul_ext lam h } : L1Hn n →ₗ[ℂ] _)
      ‖B‖ (hbd_ext lam h) else 0
  have hB_norm_bd : ∀ lam ∈ Λ, ‖B_norm lam‖ ≤ ‖B‖ := fun lam hlam ↦ by
    simp only [B_norm, hlam, ↓reduceDIte]; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _
  refine ⟨Λ, B_norm, ⟨fun _ h ↦ h.1, hΛ_ae, ⟨‖B‖, hB_norm_bd⟩, fun f ↦ ?_⟩, hB_norm_bd⟩
  have hd_ex : ∀ k : ℕ, ∃ d : D₀, ‖f - d.1‖ < ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    obtain ⟨d, hdist, hd⟩ := Metric.dense_iff.mp hD₀d f ((k : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨⟨d, hd⟩, by rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hdist⟩
  choose d hd using hd_ex
  have hae_sub : ∀ᵐ lam ∂(plancherelMeasure n), ∀ k : ℕ,
      (B f).aeFun lam - (B (d k).1).aeFun lam = (B (f - (d k).1)).aeFun lam :=
    ae_all_iff.mpr fun k ↦ (WeakLInftyOp.aeFun_sub (B f) (B (d k).1)).mono fun lam hlam ↦ by
      dsimp only at hlam; rw [← hlam, B.map_sub]
  have hae_bd : ∀ᵐ lam ∂(plancherelMeasure n), ∀ k : ℕ,
      ‖(B (f - (d k).1)).aeFun lam‖ ≤ ‖B‖ * ‖f - (d k).1‖ := ae_all_iff.mpr fun k ↦
    (WeakLInftyOp.norm_aeFun_le (B (f - (d k).1))).mono fun _ hl ↦ hl.trans (B.le_opNorm _)
  filter_upwards [hΛ_ae, hae_sub, hae_bd] with lam hlam hsub hbd
  rw [← norm_sub_eq_zero_iff]; refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using
    (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul (2 * ‖B‖)) fun k ↦ ?_
  have hd_eq : B_norm lam (d k).1 = (B (d k).1).aeFun lam := by
    simp only [B_norm, hlam, ↓reduceDIte]; exact heq_D₀ lam hlam (d k)
  calc ‖B_norm lam f - (B f).aeFun lam‖
      ≤ ‖B_norm lam (f - (d k).1)‖ + ‖(B (d k).1).aeFun lam - (B f).aeFun lam‖ := by
        rw [map_sub, hd_eq]; simpa [sub_sub_sub_cancel_right] using norm_add_le
          (B_norm lam f - (B (d k).1).aeFun lam) ((B (d k).1).aeFun lam - (B f).aeFun lam)
    _ = ‖B_norm lam (f - (d k).1)‖ + ‖(B (f - (d k).1)).aeFun lam‖ := by rw [← hsub, norm_sub_rev]
    _ ≤ ‖B‖ * ‖f - (d k).1‖ + ‖B‖ * ‖f - (d k).1‖ := add_le_add ((B_norm lam).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (hB_norm_bd lam hlam) (norm_nonneg _))) (hbd k)
    _ ≤ 2 * ‖B‖ * ((k : ℝ) + 1)⁻¹ := by nlinarith [(hd k).le, norm_nonneg B]

/-- Uniqueness of normalized representatives up to a Plancherel-null set, simultaneously for all
$f \in L^1(\mathbb{H}^n)$. -/
theorem isNormalizedRep_ae_eq {B : L1Hn n →L[ℂ] WeakLInftyOp n} {Λ₁ Λ₂ : Set ℝ}
    {B₁ B₂ : ℝ → L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)}
    (h₁ : IsNormalizedRep B Λ₁ B₁) (h₂ : IsNormalizedRep B Λ₂ B₂) :
    ∀ᵐ lam ∂(plancherelMeasure n), B₁ lam = B₂ lam := by
  obtain ⟨S, hSc, hSd⟩ := exists_countable_dense_l1Hn n; have : Countable S := hSc.to_subtype
  have hae : ∀ᵐ lam ∂(plancherelMeasure n), ∀ s : S, B₁ lam s.1 = B₂ lam s.1 :=
    ae_all_iff.mpr fun s ↦ by
      filter_upwards [h₁.ae_eq s.1, h₂.ae_eq s.1] with lam hl₁ hl₂; exact hl₁.trans hl₂.symm
  filter_upwards [hae] with lam hlam
  ext1 f; exact hSd.denseRange_val.induction_on f
    (isClosed_eq (B₁ lam).continuous (B₂ lam).continuous) fun ⟨s, hs⟩ ↦ hlam ⟨s, hs⟩

theorem isNormalizedRep_norm_le {B : L1Hn n →L[ℂ] WeakLInftyOp n} {Λ : Set ℝ}
    {B_norm : ℝ → L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)} (h : IsNormalizedRep B Λ B_norm) :
    ∀ᵐ lam ∂(plancherelMeasure n), ‖B_norm lam‖ ≤ ‖B‖ := by
  obtain ⟨Λ₀, B₀, h₀, h₀_bd⟩ := exists_normalizedRep B
  filter_upwards [isNormalizedRep_ae_eq h h₀, h₀.ae_mem] with lam heq hmem
  rw [heq]; exact h₀_bd lam hmem

theorem groupFourierTransformWeak_isNormalizedRep (n : ℕ) :
    IsNormalizedRep (groupFourierTransformWeak n) {lam : ℝ | lam ≠ 0}
      (fun lam ↦ groupFourierTransformHnCLM n lam) :=
  ⟨Subset.rfl, ae_ne_zero_plancherelMeasure n, ⟨1, fun _ _ ↦
    LinearMap.mkContinuous_norm_le _ zero_le_one _⟩,
    fun f ↦ (groupFourierTransformWeak_apply_aeFun n f).symm⟩

/-- The Heisenberg Dirac delta property: there exists a Heisenberg Dirac delta family
$(\delta_U)$ such that $B_{\mathrm{norm}}(\lambda)(\delta_U) \to I$ strongly on
$L^2(\mathbb{R}^n)$ for a.e. $\lambda \in \mathbb{R}^*$. -/
def HasHeisenbergDiracDeltaProp {n : ℕ} (B : L1Hn n →L[ℂ] WeakLInftyOp n) : Prop :=
  ∃ (δ : IdentityNhdsHn n → HeisenbergHn n → ℝ), ∃ hδ : IsHeisenbergDiracDeltaFamily n δ,
    ∀ (Λ : Set ℝ) (B_norm : ℝ → L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)),
      IsNormalizedRep B Λ B_norm →
        ∀ᵐ lam ∂(plancherelMeasure n), ∀ φ : L2Rn n,
          Tendsto (fun U ↦ B_norm lam (hδ.toL1 U) φ) atBot (𝓝 φ)

theorem hasHeisenbergDiracDeltaProp_iff_exists {B : L1Hn n →L[ℂ] WeakLInftyOp n} :
    HasHeisenbergDiracDeltaProp B ↔
      ∃ (δ : IdentityNhdsHn n → HeisenbergHn n → ℝ), ∃ hδ : IsHeisenbergDiracDeltaFamily n δ,
        ∃ (Λ : Set ℝ) (B_norm : ℝ → L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)),
          IsNormalizedRep B Λ B_norm ∧ ∀ᵐ lam ∂(plancherelMeasure n), ∀ φ : L2Rn n,
            Tendsto (fun U ↦ B_norm lam (hδ.toL1 U) φ) atBot (𝓝 φ) := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    obtain ⟨Λ, B_norm, hrep, _⟩ := exists_normalizedRep B
    exact ⟨δ, hδ, Λ, B_norm, hrep, h Λ B_norm hrep⟩
  · rintro ⟨δ, hδ, Λ₀, B₀, h₀, h⟩
    refine ⟨δ, hδ, fun Λ B_norm hrep ↦ ?_⟩
    filter_upwards [isNormalizedRep_ae_eq hrep h₀, h] with lam heq hlim φ
    exact (hlim φ).congr fun U ↦ by rw [heq]

/-- Pointwise Dirac delta convergence: for every $\lambda \in \mathbb{R}$ and every
Heisenberg Dirac delta family $(\delta_U)$, $\pi_\lambda(\delta_U) \to I$ strongly on
$L^2(\mathbb{R}^n)$. -/
theorem tendsto_groupFourierTransformHn_diracDelta (lam : ℝ)
    {δ : IdentityNhdsHn n → HeisenbergHn n → ℝ} (hδ : IsHeisenbergDiracDeltaFamily n δ)
    (φ : L2Rn n) :
    Tendsto (fun U ↦ groupFourierTransformHn n lam (hδ.toL1 U) φ) atBot (𝓝 φ) := by
  simp_rw [groupFourierTransformHn_apply]
  refine TauCeti.tendsto_integral_smul_of_tendsto
    (.of_forall fun U ↦ hδ.integral_toL1_eq_one U)
    (.of_forall fun U ↦ (hδ.norm_toL1_eq_one U).le) ?_
    (.of_forall fun U ↦ (integrable_smul_schrodingerRep lam (hδ.toL1 U) φ).aestronglyMeasurable)
    (by simpa using (continuous_schrodingerRep lam φ).tendsto (1 : HeisenbergHn n))
  intro W hW
  let U₀ : IdentityNhdsHn n := ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.2 hW⟩
  refine eventually_atBot.2 ⟨U₀, fun U hU ↦ ?_⟩
  filter_upwards [hδ.coeFn_toL1 U] with g hg hgW
  rw [hg]; simp only [Complex.ofReal_eq_zero]
  exact image_eq_zero_of_notMem_tsupport
    fun hts ↦ hgW (interior_subset (hU (hδ.tsupport_subset U hts)))

/-- The group Fourier transform satisfies the Heisenberg Dirac delta property. -/
theorem groupFourierTransformWeak_hasHeisenbergDiracDeltaProp (n : ℕ) :
    HasHeisenbergDiracDeltaProp (groupFourierTransformWeak n) := by
  obtain ⟨δ, hδ⟩ := exists_isHeisenbergDiracDeltaFamily n
  exact hasHeisenbergDiracDeltaProp_iff_exists.mpr ⟨δ, hδ, {lam : ℝ | lam ≠ 0},
    fun lam ↦ groupFourierTransformHnCLM n lam, groupFourierTransformWeak_isNormalizedRep n,
    .of_forall fun lam φ ↦ tendsto_groupFourierTransformHn_diracDelta lam hδ φ⟩

end NormalizedReps

/-! ### Kernel Representation (`\label{lemE}`) -/

section KernelRep

variable {n : ℕ}

private lemma l2Pairing_kernel_integrable (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    {C : ℝ} (hk_norm : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (f : L1Hn n) (φ ψ : L2Rn n) :
    Integrable (fun g ↦ (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ) (haarMeasure n) :=
  ((L1.integrable_coeFn f).norm.mul_const (C * ‖φ‖ * ‖ψ‖)).mono'
    ((Lp.aestronglyMeasurable f).mul (hk_meas φ ψ)) (.of_forall fun g ↦ by
      rw [norm_mul, l2Pairing_def]
      exact (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((k g).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hk_norm g) (norm_nonneg _)))
        (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))

private lemma l2Pairing_kernel_norm_le (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    {C : ℝ} (hk_norm : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (f : L1Hn n) (φ ψ : L2Rn n) :
    ‖∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ ∂(haarMeasure n)‖ ≤
      C * ‖f‖ * ‖φ‖ * ‖ψ‖ := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (l2Pairing_kernel_integrable k hk_norm hk_meas f φ ψ).norm
    ((L1.integrable_coeFn f).norm.const_mul (C * ‖φ‖ * ‖ψ‖)) fun g ↦ by
      rw [norm_mul, l2Pairing_def]
      exact (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((k g).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hk_norm g) (norm_nonneg _)))
        (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)).trans_eq ?_)
  rw [integral_const_mul, ← L1.norm_eq_integral_norm]; ring

private lemma l2Pairing_integral_continuous (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    {C : ℝ} (hk_norm : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (f : L1Hn n) (ψ : L2Rn n) : Continuous fun φ : L2Rn n ↦
      ∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ ∂(haarMeasure n) :=
  (LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ g, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ ∂(haarMeasure n)
      map_add' := fun φ₁ φ₂ ↦ by
        rw [show (fun g ↦ (f : HeisenbergHn n → ℂ) g * l2Pairing (k g (φ₁ + φ₂)) ψ) = fun g ↦
            (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ₁) ψ +
              (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ₂) ψ from
          funext fun g ↦ by rw [map_add (k g), l2Pairing_add_left, mul_add]]
        exact integral_add (l2Pairing_kernel_integrable k hk_norm hk_meas f φ₁ ψ)
          (l2Pairing_kernel_integrable k hk_norm hk_meas f φ₂ ψ)
      map_smul' := fun c φ ↦ by
        rw [show (fun g ↦ (f : HeisenbergHn n → ℂ) g * l2Pairing (k g (c • φ)) ψ) = fun g ↦
            c * ((f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ) from
          funext fun g ↦ by rw [map_smul (k g), l2Pairing_smul_left]; ring]
        rw [integral_const_mul, smul_eq_mul, RingHom.id_apply] }
    (C * ‖f‖ * ‖ψ‖) fun φ ↦
      (l2Pairing_kernel_norm_le k hk_norm hk_meas f φ ψ).trans_eq (by ring)).continuous

private lemma l2Pairing_integral_conj_continuous (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    {C : ℝ} (hk_norm : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (f : L1Hn n) (φ : L2Rn n) : Continuous fun ψ : L2Rn n ↦ starRingEnd ℂ
      (∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ
        ∂(haarMeasure n)) :=
  (LinearMap.mkContinuous
    ({ toFun := fun ψ ↦ starRingEnd ℂ
         (∫ g, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ ∂(haarMeasure n))
       map_add' := fun ψ₁ ψ₂ ↦ by
         rw [show (fun g ↦ (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) (ψ₁ + ψ₂)) = fun g ↦
             (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ₁ +
               (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ₂ from
           funext fun g ↦ by rw [l2Pairing_add_right, mul_add]]
         rw [integral_add (l2Pairing_kernel_integrable k hk_norm hk_meas f φ ψ₁)
           (l2Pairing_kernel_integrable k hk_norm hk_meas f φ ψ₂), map_add]
       map_smul' := fun c ψ ↦ by
         rw [show (fun g ↦ (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) (c • ψ)) = fun g ↦
             starRingEnd ℂ c * ((f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ) from
           funext fun g ↦ by rw [l2Pairing_smul_right]; ring]
         rw [integral_const_mul, map_mul, Complex.conj_conj, RingHom.id_apply, smul_eq_mul] } :
      L2Rn n →ₗ[ℂ] ℂ)
    (C * ‖f‖ * ‖φ‖) fun ψ ↦ (Complex.norm_conj _).trans_le
      ((l2Pairing_kernel_norm_le k hk_norm hk_meas f φ ψ).trans_eq (by ring))).continuous

private lemma continuous_finset_sum_local {α M ι : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i t hi ih =>
    rw [show (fun a ↦ ∑ j ∈ insert i t, f j a) = fun a ↦ f i a + ∑ j ∈ t, f j a from
      funext fun a ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private def l2PairingOp (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)) (φ ψ : L2Rn n) :
    StrongDual ℂ (L1Hn n) :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ l2Pairing (B_lam f φ) ψ
       map_add' := fun _ _ ↦ by simp [l2Pairing_add_left]
       map_smul' := fun _ _ ↦ by simp [l2Pairing_smul_left] } : L1Hn n →ₗ[ℂ] ℂ)
    (‖B_lam‖ * ‖φ‖ * ‖ψ‖) fun f ↦ by
      change ‖l2Pairing (B_lam f φ) ψ‖ ≤ ‖B_lam‖ * ‖φ‖ * ‖ψ‖ * ‖f‖
      rw [l2Pairing_def]; exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((B_lam f).le_opNorm φ).trans (mul_le_mul_of_nonneg_right (B_lam.le_opNorm f)
          (norm_nonneg _))) (norm_nonneg _))).trans_eq (by ring)

private def kernelS {n : ℕ} {E : Submodule ℂ (L2Rn n)}
    (F : L2Rn n → L2Rn n → Lp ℂ ∞ (haarMeasure n))
    (bSpan : Module.Basis (Fin n → ℕ) ℂ E) (g : HeisenbergHn n) (v u : E) : ℂ :=
  (bSpan.repr u).sum fun α a ↦ (bSpan.repr v).sum fun β d ↦
    a * starRingEnd ℂ d * (F (bSpan α).1 (bSpan β).1 : HeisenbergHn n → ℂ) g
private lemma kernelS_add_u {n : ℕ} {E : Submodule ℂ (L2Rn n)}
    (F : L2Rn n → L2Rn n → Lp ℂ ∞ (haarMeasure n)) (bSpan : Module.Basis (Fin n → ℕ) ℂ E)
    (g : HeisenbergHn n) (v u₁ u₂ : E) :
    kernelS F bSpan g v (u₁ + u₂) = kernelS F bSpan g v u₁ + kernelS F bSpan g v u₂ := by
  simp only [kernelS, map_add]; rw [Finsupp.sum_add_index (by simp) fun α _ a₁ a₂ ↦ by
    rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun β _ ↦ by ring]
private lemma kernelS_smul_u {n : ℕ} {E : Submodule ℂ (L2Rn n)}
    (F : L2Rn n → L2Rn n → Lp ℂ ∞ (haarMeasure n)) (bSpan : Module.Basis (Fin n → ℕ) ℂ E)
    (g : HeisenbergHn n) (v : E) (c : ℂ) (u : E) :
    kernelS F bSpan g v (c • u) = c * kernelS F bSpan g v u := by
  simp only [kernelS, map_smul]; rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun α _ ↦ by
    rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun β _ ↦ by simp [mul_assoc]
private lemma kernelS_add_v {n : ℕ} {E : Submodule ℂ (L2Rn n)}
    (F : L2Rn n → L2Rn n → Lp ℂ ∞ (haarMeasure n)) (bSpan : Module.Basis (Fin n → ℕ) ℂ E)
    (g : HeisenbergHn n) (v₁ v₂ u : E) :
    kernelS F bSpan g (v₁ + v₂) u = kernelS F bSpan g v₁ u + kernelS F bSpan g v₂ u := by
  simp only [kernelS, map_add, ← Finsupp.sum_add]
  exact Finsupp.sum_congr fun α _ ↦ Finsupp.sum_add_index (by simp) fun β _ d₁ d₂ ↦ by
    simp [map_add]; ring
private lemma kernelS_smul_v {n : ℕ} {E : Submodule ℂ (L2Rn n)}
    (F : L2Rn n → L2Rn n → Lp ℂ ∞ (haarMeasure n)) (bSpan : Module.Basis (Fin n → ℕ) ℂ E)
    (g : HeisenbergHn n) (c : ℂ) (v u : E) :
    kernelS F bSpan g (c • v) u = starRingEnd ℂ c * kernelS F bSpan g v u := by
  simp only [kernelS, map_smul, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun α _ ↦ ?_; rw [Finsupp.sum_smul_index (by simp)]
  exact Finsupp.sum_congr fun β _ ↦ by simp only [map_mul]; ring
private lemma lp_coeFn_finset_sum {ι G : Type*} [MeasurableSpace G] {μ : Measure G}
    (s : Finset ι) (f : ι → Lp ℂ ∞ μ) :
    (⇑(∑ i ∈ s, f i) : G → ℂ) =ᵐ[μ] fun g ↦ ∑ i ∈ s, (f i : G → ℂ) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using (Lp.coeFn_zero ℂ ∞ μ)
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ t, f j), ih] with g hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert hi]

private lemma kernelS_ae {n : ℕ} {E : Submodule ℂ (L2Rn n)}
    (F : L2Rn n → L2Rn n → Lp ℂ ∞ (haarMeasure n))
    (hF_add_left : ∀ φ₁ φ₂ ψ, F (φ₁ + φ₂) ψ = F φ₁ ψ + F φ₂ ψ)
    (hF_smul_left : ∀ (c : ℂ) φ ψ, F (c • φ) ψ = c • F φ ψ)
    (hF_add_right : ∀ φ ψ₁ ψ₂, F φ (ψ₁ + ψ₂) = F φ ψ₁ + F φ ψ₂)
    (hF_smul_right : ∀ (c : ℂ) φ ψ, F φ (c • ψ) = starRingEnd ℂ c • F φ ψ)
    (bSpan : Module.Basis (Fin n → ℕ) ℂ E) (u v : E) :
    (fun g ↦ kernelS F bSpan g v u) =ᵐ[haarMeasure n] (F u.1 v.1 : HeisenbergHn n → ℂ) := by
  classical
  have hF_sum_l : ∀ (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ) (φ : (Fin n → ℕ) → L2Rn n) ψ,
      F (∑ α ∈ s, c α • φ α) ψ = ∑ α ∈ s, c α • F (φ α) ψ := fun s c φ ψ ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hF_smul_left 0 0 ψ
    | @insert α t hα ih =>
      rw [Finset.sum_insert hα, Finset.sum_insert hα, hF_add_left, hF_smul_left, ih]
  have hF_sum_r : ∀ (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ) (φ : L2Rn n)
      (ψ : (Fin n → ℕ) → L2Rn n),
      F φ (∑ β ∈ s, c β • ψ β) = ∑ β ∈ s, starRingEnd ℂ (c β) • F φ (ψ β) := fun s c φ ψ ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hF_smul_right 0 φ 0
    | @insert β t hβ ih =>
      rw [Finset.sum_insert hβ, Finset.sum_insert hβ, hF_add_right, hF_smul_right, ih]
  have hu_eq : u.1 = ∑ α ∈ (bSpan.repr u).support, bSpan.repr u α • (bSpan α).1 := by
    conv_lhs => rw [← bSpan.linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Submodule.coe_sum]; simp [SetLike.val_smul]
  have hv_eq : v.1 = ∑ β ∈ (bSpan.repr v).support, bSpan.repr v β • (bSpan β).1 := by
    conv_lhs => rw [← bSpan.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Submodule.coe_sum]; simp [SetLike.val_smul]
  have hF_uv : F u.1 v.1 = ∑ α ∈ (bSpan.repr u).support, bSpan.repr u α •
      ∑ β ∈ (bSpan.repr v).support, starRingEnd ℂ (bSpan.repr v β) •
        F (bSpan α).1 (bSpan β).1 := by
    rw [hu_eq, hF_sum_l]; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [hv_eq, hF_sum_r]
  have hae_β : ∀ α : Fin n → ℕ, ∀ᵐ g ∂(haarMeasure n),
      (⇑(∑ β ∈ (bSpan.repr v).support, starRingEnd ℂ (bSpan.repr v β) •
        F (bSpan α).1 (bSpan β).1) : HeisenbergHn n → ℂ) g =
      ∑ β ∈ (bSpan.repr v).support,
        starRingEnd ℂ (bSpan.repr v β) * (F (bSpan α).1 (bSpan β).1 : HeisenbergHn n → ℂ) g :=
    fun α ↦ by
      have hsm : ∀ β : Fin n → ℕ, ∀ᵐ g ∂(haarMeasure n),
          (⇑(starRingEnd ℂ (bSpan.repr v β) • F (bSpan α).1 (bSpan β).1) :
            HeisenbergHn n → ℂ) g =
          starRingEnd ℂ (bSpan.repr v β) *
            (F (bSpan α).1 (bSpan β).1 : HeisenbergHn n → ℂ) g := fun β ↦
        (Lp.coeFn_smul (starRingEnd ℂ (bSpan.repr v β)) (F (bSpan α).1 (bSpan β).1)).mono
          fun g hg ↦ by rw [hg, Pi.smul_apply, smul_eq_mul]
      filter_upwards [lp_coeFn_finset_sum (bSpan.repr v).support
        (fun β ↦ starRingEnd ℂ (bSpan.repr v β) • F (bSpan α).1 (bSpan β).1),
        ae_all_iff.mpr hsm] with g hsum hβ
      rw [hsum]; exact Finset.sum_congr rfl fun β _ ↦ hβ β
  have hsm_α : ∀ α : Fin n → ℕ, ∀ᵐ g ∂(haarMeasure n),
      (⇑(bSpan.repr u α • ∑ β ∈ (bSpan.repr v).support,
        starRingEnd ℂ (bSpan.repr v β) • F (bSpan α).1 (bSpan β).1) :
          HeisenbergHn n → ℂ) g =
      bSpan.repr u α * (⇑(∑ β ∈ (bSpan.repr v).support,
        starRingEnd ℂ (bSpan.repr v β) • F (bSpan α).1 (bSpan β).1) :
          HeisenbergHn n → ℂ) g := fun α ↦
    (Lp.coeFn_smul (bSpan.repr u α) _).mono fun g hg ↦ by rw [hg, Pi.smul_apply, smul_eq_mul]
  rw [hF_uv]
  filter_upwards [lp_coeFn_finset_sum (bSpan.repr u).support (fun α ↦ bSpan.repr u α •
      ∑ β ∈ (bSpan.repr v).support, starRingEnd ℂ (bSpan.repr v β) •
        F (bSpan α).1 (bSpan β).1),
    ae_all_iff.mpr hsm_α, ae_all_iff.mpr hae_β] with g hsum hsm hβ
  rw [hsum]; simp only [kernelS, Finsupp.sum]
  refine (Finset.sum_congr rfl fun α _ ↦ ?_).symm
  rw [hsm α, hβ α, Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring

private lemma kernelS_bound_of_rat_list {n : ℕ} {E : Submodule ℂ (L2Rn n)}
    (F : L2Rn n → L2Rn n → Lp ℂ ∞ (haarMeasure n))
    (bSpan : Module.Basis (Fin n → ℕ) ℂ E) {C : ℝ} (g : HeisenbergHn n)
    (hg : ∀ l₁ l₂ : List ((Fin n → ℕ) × (ℚ × ℚ)),
      ‖kernelS F bSpan g ((l₂.map fun p ↦ qiRat p.2 • bSpan p.1).sum)
        ((l₁.map fun p ↦ qiRat p.2 • bSpan p.1).sum)‖ ≤
      C * ‖((l₁.map fun p ↦ qiRat p.2 • bSpan p.1).sum : E).1‖ *
        ‖((l₂.map fun p ↦ qiRat p.2 • bSpan p.1).sum : E).1‖)
    (u v : E) : ‖kernelS F bSpan g v u‖ ≤ C * ‖u.1‖ * ‖v.1‖ := by
  classical
  let toℰ : List ((Fin n → ℕ) × (ℚ × ℚ)) → E := fun l ↦ (l.map fun p ↦ qiRat p.2 • bSpan p.1).sum
  have happrox : ∀ w : E, ∃ s : ℕ → List ((Fin n → ℕ) × (ℚ × ℚ)),
      Tendsto (fun m ↦ (toℰ (s m) : L2Rn n)) atTop (𝓝 w.1) ∧ ∀ w' : E,
        Tendsto (fun m ↦ kernelS F bSpan g w' (toℰ (s m))) atTop (𝓝 (kernelS F bSpan g w' w)) ∧
        Tendsto (fun m ↦ kernelS F bSpan g (toℰ (s m)) w') atTop
          (𝓝 (kernelS F bSpan g w w')) := fun w ↦ by
    let S_w := (bSpan.repr w).support
    have hq : ∀ (m : ℕ) (α : S_w), ∃ q : ℚ × ℚ, ‖bSpan.repr w α.1 - qiRat q‖ < ((m : ℝ) + 1)⁻¹ :=
      fun m α ↦ by
        obtain ⟨q, hq⟩ := denseRange_qiRat.exists_dist_lt (bSpan.repr w α.1)
          (ε := ((m : ℝ) + 1)⁻¹) (by positivity)
        exact ⟨q, by simpa [Complex.dist_eq] using hq⟩
    choose q hqm using hq
    let G : (S_w → ℂ) → E := fun c ↦ ∑ α : S_w, c α • bSpan α.1
    have hG_list : ∀ (c : S_w → ℚ × ℚ),
        toℰ (S_w.attach.toList.map fun α ↦ (α.1, c α)) = G (fun α ↦ qiRat (c α)) := fun c ↦ by
      change ((S_w.attach.toList.map fun α ↦ (α.1, c α)).map
        fun p ↦ qiRat p.2 • bSpan p.1).sum = _; rw [List.map_map, Finset.sum_map_toList]; rfl
    have hGc_val : Continuous fun c : S_w → ℂ ↦ (G c : L2Rn n) := by
      rw [show (fun c : S_w → ℂ ↦ (G c : L2Rn n)) = fun c ↦ ∑ α : S_w, c α • (bSpan α.1 : L2Rn n)
        from funext fun c ↦ by dsimp only [G]; rw [Submodule.coe_sum]; simp [SetLike.val_smul]]
      exact continuous_finset_sum_local Finset.univ fun α _ ↦
        (continuous_apply α).smul continuous_const
    have hG_add_u : ∀ w' (s : Finset S_w) (c : S_w → ℂ),
        kernelS F bSpan g w' (∑ α ∈ s, c α • bSpan α.1) =
          ∑ α ∈ s, c α * kernelS F bSpan g w' (bSpan α.1) := fun w' s c ↦ by
      induction s using Finset.induction_on with | empty => simp [kernelS] | @insert α t hα ih =>
        rw [Finset.sum_insert hα, Finset.sum_insert hα, kernelS_add_u, kernelS_smul_u, ih]
    have hG_add_v : ∀ w' (s : Finset S_w) (c : S_w → ℂ),
        kernelS F bSpan g (∑ α ∈ s, c α • bSpan α.1) w' =
          ∑ α ∈ s, starRingEnd ℂ (c α) * kernelS F bSpan g (bSpan α.1) w' := fun w' s c ↦ by
      induction s using Finset.induction_on with | empty => simp [kernelS] | @insert α t hα ih =>
        rw [Finset.sum_insert hα, Finset.sum_insert hα, kernelS_add_v, kernelS_smul_v, ih]
    have hGc_u : ∀ w', Continuous fun c : S_w → ℂ ↦ kernelS F bSpan g w' (G c) := fun w' ↦ by
      simp_rw [G, hG_add_u]; exact continuous_finset_sum_local Finset.univ fun α _ ↦
        (continuous_apply α).mul continuous_const
    have hGc_v : ∀ w', Continuous fun c : S_w → ℂ ↦ kernelS F bSpan g (G c) w' := fun w' ↦ by
      simp_rw [G, hG_add_v]; exact continuous_finset_sum_local Finset.univ fun α _ ↦
        (Complex.continuous_conj.comp (continuous_apply α)).mul continuous_const
    let c₀ : S_w → ℂ := fun α ↦ bSpan.repr w α.1
    have hGc₀ : G c₀ = w := by
      dsimp only [G, c₀]; rw [Finset.sum_coe_sort S_w (fun α ↦ bSpan.repr w α • bSpan α)]
      conv_rhs => rw [← bSpan.linearCombination_repr w, Finsupp.linearCombination_apply,
        Finsupp.sum]
    have hqt : Tendsto (fun m : ℕ ↦ fun α : S_w ↦ qiRat (q m α)) atTop (𝓝 c₀) := by
      rw [tendsto_pi_nhds]; intro α; rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
        (fun _ ↦ norm_nonneg _) fun m ↦ by
          dsimp only [c₀]; rw [norm_sub_rev]; simpa [Function.comp_def] using (hqm m α).le
    refine ⟨fun m ↦ S_w.attach.toList.map fun α ↦ (α.1, q m α), ?_, fun w' ↦ ⟨?_, ?_⟩⟩
    · simp_rw [hG_list]; rw [← hGc₀]; exact (hGc_val.tendsto c₀).comp hqt
    · simp_rw [hG_list]; rw [← hGc₀]; exact ((hGc_u w').tendsto c₀).comp hqt
    · simp_rw [hG_list]; rw [← hGc₀]; exact ((hGc_v w').tendsto c₀).comp hqt
  obtain ⟨s_u, hu_norm, hu_S⟩ := happrox u; obtain ⟨s_v, hv_norm, hv_S⟩ := happrox v
  exact le_of_tendsto_of_tendsto (hu_S v).1.norm
    ((tendsto_const_nhds.mul hu_norm.norm).mul_const _) (.of_forall fun m ↦
      le_of_tendsto_of_tendsto (hv_S (toℰ (s_u m))).2.norm (tendsto_const_nhds.mul hv_norm.norm)
        (.of_forall fun k ↦ hg (s_u m) (s_v k)))

private lemma exists_kernelRep_of_F (C : ℝ) (hC0 : 0 ≤ C)
    (F : L2Rn n → L2Rn n → Lp ℂ ∞ (haarMeasure n))
    (hF_ae_bd : ∀ φ ψ : L2Rn n,
      ∀ᵐ g ∂(haarMeasure n), ‖(F φ ψ : HeisenbergHn n → ℂ) g‖ ≤ C * ‖φ‖ * ‖ψ‖)
    (hF_add_left : ∀ φ₁ φ₂ ψ, F (φ₁ + φ₂) ψ = F φ₁ ψ + F φ₂ ψ)
    (hF_smul_left : ∀ (c : ℂ) φ ψ, F (c • φ) ψ = c • F φ ψ)
    (hF_add_right : ∀ φ ψ₁ ψ₂, F φ (ψ₁ + ψ₂) = F φ ψ₁ + F φ ψ₂)
    (hF_smul_right : ∀ (c : ℂ) φ ψ, F φ (c • ψ) = starRingEnd ℂ c • F φ ψ) :
    ∃ k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n), (∀ g, ‖k g‖ ≤ C) ∧
      (∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n)) ∧
      (∀ u v : Submodule.span ℂ (Set.range (hermiteBasis n)),
        (fun g ↦ l2Pairing (k g u.1) v.1) =ᵐ[haarMeasure n] (F u.1 v.1 : HeisenbergHn n → ℂ)) := by
  classical
  let b := hermiteBasis n
  let ℰ : Submodule ℂ (L2Rn n) := Submodule.span ℂ (Set.range b)
  let bSpan : Module.Basis (Fin n → ℕ) ℂ ℰ := Module.Basis.span b.orthonormal.linearIndependent
  have hℰ_dense : DenseRange ℰ.subtype := by
    change DenseRange (Subtype.val : ℰ → L2Rn n); rw [denseRange_subtype_val]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  let S_raw : HeisenbergHn n → ℰ → ℰ → ℂ := kernelS F bSpan
  have hS_ae_F : ∀ u v : ℰ,
      (fun g ↦ S_raw g v u) =ᵐ[haarMeasure n] (F u.1 v.1 : HeisenbergHn n → ℂ) :=
    kernelS_ae F hF_add_left hF_smul_left hF_add_right hF_smul_right bSpan
  let toℰ : List ((Fin n → ℕ) × (ℚ × ℚ)) → ℰ := fun l ↦ (l.map fun p ↦ qiRat p.2 • bSpan p.1).sum
  let E : Set (HeisenbergHn n) := {g : HeisenbergHn n |
    ∀ l₁ l₂ : List ((Fin n → ℕ) × (ℚ × ℚ)),
      S_raw g (toℰ l₂) (toℰ l₁) = (F (toℰ l₁).1 (toℰ l₂).1 : HeisenbergHn n → ℂ) g ∧
        ‖S_raw g (toℰ l₂) (toℰ l₁)‖ ≤ C * ‖(toℰ l₁).1‖ * ‖(toℰ l₂).1‖}
  have hE_ae : ∀ᵐ g ∂(haarMeasure n), g ∈ E :=
    ae_all_iff.mpr fun l₁ ↦ ae_all_iff.mpr fun l₂ ↦ by
      filter_upwards [hS_ae_F (toℰ l₁) (toℰ l₂), hF_ae_bd (toℰ l₁).1 (toℰ l₂).1] with g h1 h2
      exact ⟨h1, h1 ▸ h2⟩
  have hS_bd_E : ∀ g ∈ E, ∀ u v : ℰ, ‖S_raw g v u‖ ≤ C * ‖u.1‖ * ‖v.1‖ := fun g hg u v ↦
    kernelS_bound_of_rat_list F bSpan g (fun l₁ l₂ ↦ (hg l₁ l₂).2) u v
  let S₁ : HeisenbergHn n → ℰ → (L2Rn n →L[ℂ] ℂ) := fun g v ↦
    ({ toFun := S_raw g v, map_add' := kernelS_add_u F bSpan g v,
       map_smul' := kernelS_smul_u F bSpan g v } : ℰ →ₗ[ℂ] ℂ).extendOfNorm ℰ.subtype
  have hS₁_bd : ∀ g ∈ E, ∀ v w : ℰ, ‖S_raw g v w‖ ≤ C * ‖v.1‖ * ‖ℰ.subtype w‖ := fun g hg v w ↦ by
    simpa only [Submodule.coe_subtype, mul_comm, mul_left_comm, mul_assoc] using hS_bd_E g hg w v
  have hS₁_eq : ∀ g ∈ E, ∀ v u : ℰ, S₁ g v u.1 = S_raw g v u := fun g hg v u ↦
    LinearMap.extendOfNorm_eq hℰ_dense ⟨C * ‖v.1‖, hS₁_bd g hg v⟩ u
  have hS₁_norm : ∀ g ∈ E, ∀ v : ℰ, ‖S₁ g v‖ ≤ C * ‖v.1‖ := fun g hg v ↦
    LinearMap.opNorm_extendOfNorm_le hℰ_dense (mul_nonneg hC0 (norm_nonneg v.1)) (hS₁_bd g hg v)
  let S₂_fun : ∀ g ∈ E, ℰ →ₛₗ[starRingEnd ℂ] (L2Rn n →L[ℂ] ℂ) := fun g hg ↦
    { toFun := S₁ g
      map_add' := fun v₁ v₂ ↦ by
        ext1 φ; refine hℰ_dense.induction_on φ (isClosed_eq (S₁ g _).continuous
          ((S₁ g v₁).continuous.add (S₁ g v₂).continuous)) fun u ↦ by
          simp only [add_apply, Submodule.coe_subtype, hS₁_eq g hg]
          exact kernelS_add_v F bSpan g v₁ v₂ u
      map_smul' := fun c v ↦ by
        ext1 φ; refine hℰ_dense.induction_on φ (isClosed_eq (S₁ g _).continuous
          ((continuous_const_smul (starRingEnd ℂ c)).comp (S₁ g v).continuous)) fun u ↦ by
          simp only [smul_apply, Submodule.coe_subtype, hS₁_eq g hg, smul_eq_mul]
          exact kernelS_smul_v F bSpan g c v u }
  let S₂ : HeisenbergHn n → (L2Rn n →L⋆[ℂ] (L2Rn n →L[ℂ] ℂ)) := fun g ↦
    if hg : g ∈ E then (S₂_fun g hg).extendOfNorm ℰ.subtype else 0
  have hS₂_eq : ∀ g ∈ E, ∀ v u : ℰ, S₂ g v.1 u.1 = S_raw g v u := fun g hg v u ↦ by
    simp only [S₂, hg, ↓reduceDIte]
    change (((S₂_fun g hg).extendOfNorm ℰ.subtype) (ℰ.subtype v)) u.1 = _
    rw [LinearMap.extendOfNorm_eq hℰ_dense ⟨C, fun w ↦ hS₁_norm g hg w⟩ v]; exact hS₁_eq g hg v u
  have hS₂_norm : ∀ g, ‖S₂ g‖ ≤ C := fun g ↦ by
    by_cases hg : g ∈ E
    · simp only [S₂, hg, ↓reduceDIte]
      exact LinearMap.opNorm_extendOfNorm_le hℰ_dense hC0 fun w ↦ hS₁_norm g hg w
    · simp [S₂, hg, hC0]
  let k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n) := fun g ↦
    ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin (S₂ g))
  have hk_pair : ∀ g (φ ψ : L2Rn n), l2Pairing (k g φ) ψ = S₂ g ψ φ := fun g φ ψ ↦ by
    dsimp only [k]; rw [l2Pairing_def, ContinuousLinearMap.adjoint_inner_right,
      InnerProductSpace.continuousLinearMapOfBilin_apply]
  have hk_norm : ∀ g, ‖k g‖ ≤ C := fun g ↦ by
    dsimp [k]; rw [ContinuousLinearMap.adjoint.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun ψ ↦ ?_
    change ‖(InnerProductSpace.toDual ℂ (L2Rn n)).symm (S₂ g ψ)‖ ≤ C * ‖ψ‖
    rw [LinearIsometryEquiv.norm_map]
    exact (S₂ g).le_opNorm ψ |>.trans (mul_le_mul_of_nonneg_right (hS₂_norm g) (norm_nonneg ψ))
  have hk_meas : ∀ φ ψ : L2Rn n,
      AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n) := by
    have hℰ_meas : ∀ u v : ℰ,
        AEStronglyMeasurable (fun g ↦ l2Pairing (k g u.1) v.1) (haarMeasure n) := fun u v ↦
      (Lp.aestronglyMeasurable (F u.1 v.1)).congr <| by
        filter_upwards [hE_ae, hS_ae_F u v] with g hg hSF; rw [← hSF, hk_pair, hS₂_eq g hg v u]
    have hk_bd : ∀ g (x y : L2Rn n), ‖l2Pairing (k g x) y‖ ≤ C * ‖x‖ * ‖y‖ := fun g x y ↦ by
      rw [l2Pairing_def]; exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((k g).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hk_norm g) (norm_nonneg _)))
        (norm_nonneg _))).trans_eq (by ring)
    intro φ ψ
    have hseq : ∀ (x : L2Rn n), ∃ s : ℕ → ℰ, Tendsto (fun m ↦ (s m).1) atTop (𝓝 x) := fun x ↦ by
      choose s hs using fun m : ℕ ↦
        Metric.denseRange_iff.mp hℰ_dense x ((m : ℝ) + 1)⁻¹ (by positivity)
      exact ⟨s, tendsto_iff_norm_sub_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
        (fun _ ↦ norm_nonneg _) fun m ↦ by
          rw [← dist_eq_norm, dist_comm]; simpa [Function.comp_def] using (hs m).le⟩
    obtain ⟨φ_m, hφ_m⟩ := hseq φ; obtain ⟨ψ_m, hψ_m⟩ := hseq ψ
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ hℰ_meas (φ_m m) (ψ_m m))
      (.of_forall fun g ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (((tendsto_iff_norm_sub_tendsto_zero.mp hφ_m).mul hψ_m.norm).add
            ((tendsto_const_nhds (x := ‖φ‖)).mul
              (tendsto_iff_norm_sub_tendsto_zero.mp hψ_m))).const_mul C)
          (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
    rw [show l2Pairing (k g (φ_m m).1) (ψ_m m).1 - l2Pairing (k g φ) ψ =
        l2Pairing (k g ((φ_m m).1 - φ)) (ψ_m m).1 + l2Pairing (k g φ) ((ψ_m m).1 - ψ) from by
      rw [map_sub, l2Pairing_def, l2Pairing_def, l2Pairing_def, l2Pairing_def,
        inner_sub_left, inner_sub_right]; ring]
    exact (norm_add_le _ _).trans ((add_le_add (hk_bd g _ _) (hk_bd g _ _)).trans_eq (by ring))
  refine ⟨k, hk_norm, hk_meas, fun u v ↦ ?_⟩
  filter_upwards [hE_ae, hS_ae_F u v] with g hg hSF; rw [← hSF, hk_pair, hS₂_eq g hg v u]

/-- Kernel representation of continuous linear maps
$B_\lambda : L^1(\mathbb{H}^n) \to \mathcal{B}(L^2(\mathbb{R}^n))$: there exists a weakly
measurable, norm-bounded operator kernel $k : \mathbb{H}^n \to \mathcal{B}(L^2(\mathbb{R}^n))$
with $\|k(g)\| \le \|B_\lambda\|$ everywhere and
$(B_\lambda(f)\varphi, \psi) = \int_{\mathbb{H}^n} f(g)\,(k(g)\varphi, \psi)\,dg$. -/
theorem exists_kernelRep (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)) :
    ∃ k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n),
      (∀ g, ‖k g‖ ≤ ‖B_lam‖) ∧
      (∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n)) ∧
      (∀ (f : L1Hn n) (φ ψ : L2Rn n),
        l2Pairing (B_lam f φ) ψ =
          ∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ
            ∂(haarMeasure n)) := by
  classical
  let C : ℝ := ‖B_lam‖
  let F : L2Rn n → L2Rn n → Lp ℂ ∞ (haarMeasure n) := fun φ ψ ↦
    (MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ (haarMeasure n)).symm (l2PairingOp B_lam φ ψ)
  have hF_norm : ∀ φ ψ : L2Rn n, ‖F φ ψ‖ ≤ C * ‖φ‖ * ‖ψ‖ := fun φ ψ ↦ by
    rw [LinearIsometryEquiv.norm_map]; exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hF_ae_bd : ∀ φ ψ : L2Rn n,
      ∀ᵐ g ∂(haarMeasure n), ‖(F φ ψ : HeisenbergHn n → ℂ) g‖ ≤ C * ‖φ‖ * ‖ψ‖ := fun φ ψ ↦ by
    have htop : eLpNormEssSup (F φ ψ : HeisenbergHn n → ℂ) (haarMeasure n) ≠ ⊤ :=
      eLpNorm_exponent_top (Lp.aestronglyMeasurable (F φ ψ)) ▸ Lp.eLpNorm_ne_top (F φ ψ)
    filter_upwards [ae_le_eLpNormEssSup (f := (F φ ψ : HeisenbergHn n → ℂ))
      (μ := haarMeasure n)] with g hg
    refine le_trans ?_ (hF_norm φ ψ)
    rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm, Lp.norm_def,
      eLpNorm_exponent_top (Lp.aestronglyMeasurable (F φ ψ))]
    exact ENNReal.toReal_mono htop hg
  have hF_int : ∀ (f : L1Hn n) (φ ψ : L2Rn n), l2Pairing (B_lam f φ) ψ =
      ∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g * (F φ ψ : HeisenbergHn n → ℂ) g
        ∂(haarMeasure n) := fun f φ ψ ↦ by
    have h1 := MeasureTheory.Lp.integral_dualOneEquivSigmaFinite_symm_mul (𝕜 := ℂ)
      (μ := haarMeasure n) (l2PairingOp B_lam φ ψ) f
    change ∫ g, (F φ ψ : HeisenbergHn n → ℂ) g * (f : HeisenbergHn n → ℂ) g ∂(haarMeasure n) =
      l2Pairing (B_lam f φ) ψ at h1
    rw [← h1]; exact integral_congr_ae (.of_forall fun g ↦ mul_comm _ _)
  obtain ⟨k, hk_norm, hk_meas, hℰ_ae⟩ := exists_kernelRep_of_F C (norm_nonneg B_lam) F hF_ae_bd
    (fun φ₁ φ₂ ψ ↦ by dsimp only [F]; rw [show l2PairingOp B_lam (φ₁ + φ₂) ψ = l2PairingOp B_lam
      φ₁ ψ + l2PairingOp B_lam φ₂ ψ from by ext1 f; simp [l2PairingOp, l2Pairing_add_left],
      map_add])
    (fun c φ ψ ↦ by dsimp only [F]; rw [show l2PairingOp B_lam (c • φ) ψ = c • l2PairingOp B_lam
      φ ψ from by ext1 f; simp [l2PairingOp, l2Pairing_smul_left], map_smul])
    (fun φ ψ₁ ψ₂ ↦ by dsimp only [F]; rw [show l2PairingOp B_lam φ (ψ₁ + ψ₂) = l2PairingOp B_lam
      φ ψ₁ + l2PairingOp B_lam φ ψ₂ from by ext1 f; simp [l2PairingOp, l2Pairing_add_right],
      map_add])
    (fun c φ ψ ↦ by dsimp only [F]; rw [show l2PairingOp B_lam φ (c • ψ) = starRingEnd ℂ c •
      l2PairingOp B_lam φ ψ from by ext1 f; simp [l2PairingOp, l2Pairing_smul_right], map_smul])
  have hℰ_dense : DenseRange (Submodule.span ℂ (Set.range (hermiteBasis n))).subtype := by
    change DenseRange (Subtype.val : Submodule.span ℂ (Set.range (hermiteBasis n)) → L2Rn n)
    rw [denseRange_subtype_val]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (hermiteBasis n).dense_span
  refine ⟨k, hk_norm, hk_meas, fun f φ ψ ↦ ?_⟩
  have hℰ_int : ∀ u v : Submodule.span ℂ (Set.range (hermiteBasis n)), l2Pairing (B_lam f u.1) v.1 =
      ∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g u.1) v.1
        ∂(haarMeasure n) := fun u v ↦ by
    rw [hF_int f u.1 v.1]
    exact integral_congr_ae <| (hℰ_ae u v).mono fun g hg ↦ by dsimp only at hg ⊢; rw [hg]
  exact hℰ_dense.induction_on φ (isClosed_eq (continuous_const.inner (B_lam f).continuous)
    (l2Pairing_integral_continuous k hk_norm hk_meas f ψ)) fun u ↦
      (starRingEnd ℂ).injective <| hℰ_dense.induction_on ψ (isClosed_eq
        (Complex.continuous_conj.comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const)))
        (l2Pairing_integral_conj_continuous k hk_norm hk_meas f u.1)) fun v ↦ by simp [hℰ_int u v]

end KernelRep

/-! ### Differentiation (`\label{def:hdp}`) and Shift (`\label{def:hsp}`) Properties and
Fixed-$\lambda$ Specialization (`\label{rem:fixed-lambda}`) -/

section DiffShiftProps

variable {n : ℕ}

theorem continuous_rightTrans (f : L1Hn n) : Continuous (fun h : HeisenbergHn n ↦ rightTrans h f) :=
  (continuous_const (y := f)).compMeasurePreservingLp
    (ContinuousMap.continuous_of_continuous_uncurry (fun h ↦ ⟨(· * h), continuous_mul_const h⟩)
      (continuous_snd.mul continuous_fst))
    (fun h ↦ measurePreserving_mul_right n h) ENNReal.one_ne_top

private lemma exists_countable_dense_schwartzRn_qi (d : ℕ) :
    ∃ D : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ), D.Countable ∧ Dense D := by
  refine ⟨Set.range (qiComb (SchwartzMap.hermitePiSchwartz d)), Set.countable_range _, ?_⟩
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro f; rw [mem_closure_iff_nhds]; intro U hU
  obtain ⟨V, hVU, hVo, hfV⟩ := mem_nhds_iff.mp hU
  obtain ⟨s, hs⟩ := eventually_atTop.mp
    ((SchwartzMap.hasSum_hermite_expansion f).eventually (hVo.mem_nhds hfV))
  let F : (s → ℂ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun c ↦ ∑ α : s, c α • SchwartzMap.hermitePiSchwartz d α.1
  have hFc : Continuous F :=
    continuous_finset_sum_local Finset.univ fun α _ ↦ (continuous_apply α).smul continuous_const
  let c₀ : s → ℂ := fun α ↦ SchwartzMap.hermiteCoeffCLM d α.1 f
  have hc₀V : F c₀ ∈ V := by
    dsimp only [F, c₀]; rw [Finset.sum_coe_sort s (fun α ↦
      SchwartzMap.hermiteCoeffCLM d α f • SchwartzMap.hermitePiSchwartz d α)]; exact hs s le_rfl
  obtain ⟨q, hqV⟩ := (DenseRange.piMap fun _ ↦ denseRange_qiRat).exists_mem_open
    (hVo.preimage hFc) ⟨c₀, hc₀V⟩
  refine ⟨F (fun α ↦ qiRat (q α)), hVU hqV, s.attach.toList.map fun α ↦ (α.1, q α), ?_⟩
  change ((s.attach.toList.map fun α ↦ (α.1, q α)).map
    fun p ↦ qiRat p.2 • SchwartzMap.hermitePiSchwartz d p.1).sum = _
  rw [List.map_map, Finset.sum_map_toList]; rfl

theorem exists_countable_dense_schwartzHn (n : ℕ) :
    ∃ D : Set (SchwartzHn n), D.Countable ∧ Dense D := by
  let e : (EuclideanSpace ℂ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin n)) ℝ).symm.trans
      (HeisenbergHn.prodToEuclidL2 n).toContinuousLinearEquiv
  let T : 𝓢(EuclideanSpace ℝ (Fin (2 * n + 1)), ℂ) →L[ℂ] SchwartzHn n :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
  have hT_surj : Function.Surjective T := fun f ↦
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f, by
      ext x; simp [T, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]⟩
  obtain ⟨D₀, hD₀c, hD₀d⟩ := exists_countable_dense_schwartzRn_qi (2 * n + 1)
  exact ⟨T '' D₀, hD₀c.image T, by
    simpa only [DenseRange, Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
      hT_surj.denseRange.comp hD₀d.denseRange_val T.continuous⟩

/-- The Heisenberg differentiation property: for every $j$ and
$f \in \mathcal{S}(\mathbb{H}^n)$, for a.e. $\lambda \in \mathbb{R}^*$ and every
$\varphi \in \mathcal{S}(\mathbb{R}^n)$,
$B(i X_j f)(\lambda)\varphi = \lambda B(f)(\lambda) Q_j \varphi$ and
$B(-Y_j f)(\lambda)\varphi = B(f)(\lambda) P_j \varphi$. -/
def HasHeisenbergDiffProp {n : ℕ} (B : L1Hn n →L[ℂ] WeakLInftyOp n) : Prop :=
  ∀ (j : Fin n) (f : SchwartzHn n), ∀ᵐ lam ∂(plancherelMeasure n), ∀ φ : SchwartzRn n,
    (B (schwartzToL1 n (Complex.I • vecX j f))).aeFun lam (schwartzToL2 n φ) =
      (lam : ℂ) • (B (schwartzToL1 n f)).aeFun lam (schwartzToL2 n (opQ j φ)) ∧
    (B (schwartzToL1 n (-vecY j f))).aeFun lam (schwartzToL2 n φ) =
      (B (schwartzToL1 n f)).aeFun lam (schwartzToL2 n (opP j φ))

/-- The Heisenberg shift property: for every $j$, $s \in \mathbb{R}$, and
$f \in L^1(\mathbb{H}^n)$, for a.e. $\lambda \in \mathbb{R}^*$,
$B(R_{(se_j, 0)}f)(\lambda) = B(f)(\lambda) e^{-is\lambda Q_j}$ and
$B(R_{(ise_j, 0)}f)(\lambda) = B(f)(\lambda) e^{-s P_j}$. -/
def HasHeisenbergShiftProp {n : ℕ} (B : L1Hn n →L[ℂ] WeakLInftyOp n) : Prop :=
  ∀ (j : Fin n) (s : ℝ) (f : L1Hn n), ∀ᵐ lam ∂(plancherelMeasure n),
    (B (rightTrans (HeisenbergHn.horizRe j s) f)).aeFun lam =
      (B f).aeFun lam ∘L expIQ j (-lam * s) ∧
    (B (rightTrans (HeisenbergHn.horizIm j s) f)).aeFun lam =
      (B f).aeFun lam ∘L expSP j (-s)

/-- Simultaneous differentiation property for a normalized representative $B_{\mathrm{norm}}$: the
differentiation identities hold for all $j$, $f \in \mathcal{S}(\mathbb{H}^n)$, and
$\varphi \in \mathcal{S}(\mathbb{R}^n)$ at a.e. $\lambda \in \mathbb{R}^*$. -/
theorem HasHeisenbergDiffProp.ae_forall {B : L1Hn n →L[ℂ] WeakLInftyOp n} {Λ : Set ℝ}
    {B_norm : ℝ → L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)}
    (hrep : IsNormalizedRep B Λ B_norm) (hdiff : HasHeisenbergDiffProp B) :
    ∀ᵐ lam ∂(plancherelMeasure n), ∀ (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n),
      B_norm lam (schwartzToL1 n (Complex.I • vecX j f)) (schwartzToL2 n φ) =
        (lam : ℂ) • B_norm lam (schwartzToL1 n f) (schwartzToL2 n (opQ j φ)) ∧
      B_norm lam (schwartzToL1 n (-vecY j f)) (schwartzToL2 n φ) =
        B_norm lam (schwartzToL1 n f) (schwartzToL2 n (opP j φ)) := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense_schwartzHn n; have : Countable D := hDc.to_subtype
  have hae : ∀ᵐ lam ∂(plancherelMeasure n), ∀ (j : Fin n) (f : D),
      B_norm lam (schwartzToL1 n (Complex.I • vecX j f.1)) =
        (B (schwartzToL1 n (Complex.I • vecX j f.1))).aeFun lam ∧
      B_norm lam (schwartzToL1 n (-vecY j f.1)) =
        (B (schwartzToL1 n (-vecY j f.1))).aeFun lam ∧
      B_norm lam (schwartzToL1 n f.1) = (B (schwartzToL1 n f.1)).aeFun lam ∧
      (∀ φ : SchwartzRn n, (B (schwartzToL1 n (Complex.I • vecX j f.1))).aeFun lam
          (schwartzToL2 n φ) = (lam : ℂ) • (B (schwartzToL1 n f.1)).aeFun lam
          (schwartzToL2 n (opQ j φ)) ∧ (B (schwartzToL1 n (-vecY j f.1))).aeFun lam
          (schwartzToL2 n φ) = (B (schwartzToL1 n f.1)).aeFun lam
          (schwartzToL2 n (opP j φ))) := ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun f ↦ by
    filter_upwards [hrep.ae_eq (schwartzToL1 n (Complex.I • vecX j f.1)),
      hrep.ae_eq (schwartzToL1 n (-vecY j f.1)), hrep.ae_eq (schwartzToL1 n f.1),
      hdiff j f.1] with lam h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  filter_upwards [hae] with lam hlam j f φ
  have hcl : ∀ ψ : L2Rn n, Continuous fun T : L2Rn n →L[ℂ] L2Rn n ↦ T ψ :=
    fun ψ ↦ (ContinuousLinearMap.apply ℂ (L2Rn n) ψ).continuous
  refine ⟨hDd.denseRange_val.induction_on f (isClosed_eq
      ((hcl _).comp ((B_norm lam).continuous.comp ((schwartzToL1 n).continuous.comp
        ((continuous_const_smul Complex.I).comp (vecX j).continuous))))
      ((continuous_const_smul (lam : ℂ)).comp ((hcl _).comp
        ((B_norm lam).continuous.comp (schwartzToL1 n).continuous))))
      fun u ↦ by rcases hlam j u with ⟨h1, _, h3, h4⟩; rw [h1, h3]; exact (h4 φ).1,
    hDd.denseRange_val.induction_on f (isClosed_eq ((hcl _).comp ((B_norm lam).continuous.comp
        ((schwartzToL1 n).continuous.comp (vecY j).continuous.neg)))
      ((hcl _).comp ((B_norm lam).continuous.comp (schwartzToL1 n).continuous)))
      fun u ↦ by rcases hlam j u with ⟨_, h2, h3, h4⟩; rw [h2, h3]; exact (h4 φ).2⟩

/-- Simultaneous shift property for a normalized representative $B_{\mathrm{norm}}$: the shift
identities hold for all $j$, $s \in \mathbb{R}$, and $f \in L^1(\mathbb{H}^n)$ at a.e.
$\lambda \in \mathbb{R}^*$. -/
theorem HasHeisenbergShiftProp.ae_forall {B : L1Hn n →L[ℂ] WeakLInftyOp n} {Λ : Set ℝ}
    {B_norm : ℝ → L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)}
    (hrep : IsNormalizedRep B Λ B_norm) (hshift : HasHeisenbergShiftProp B) :
    ∀ᵐ lam ∂(plancherelMeasure n), ∀ (j : Fin n) (s : ℝ) (f : L1Hn n),
      B_norm lam (rightTrans (HeisenbergHn.horizRe j s) f) = B_norm lam f ∘L expIQ j (-lam * s) ∧
      B_norm lam (rightTrans (HeisenbergHn.horizIm j s) f) = B_norm lam f ∘L expSP j (-s) := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense_l1Hn n; have : Countable D := hDc.to_subtype
  have hae : ∀ᵐ lam ∂(plancherelMeasure n), ∀ (j : Fin n) (q : ℚ) (f : D),
      B_norm lam (rightTrans (HeisenbergHn.horizRe j q) f.1) =
        (B (rightTrans (HeisenbergHn.horizRe j q) f.1)).aeFun lam ∧
      B_norm lam (rightTrans (HeisenbergHn.horizIm j q) f.1) =
        (B (rightTrans (HeisenbergHn.horizIm j q) f.1)).aeFun lam ∧
      B_norm lam f.1 = (B f.1).aeFun lam ∧
      (B (rightTrans (HeisenbergHn.horizRe j q) f.1)).aeFun lam =
        (B f.1).aeFun lam ∘L expIQ j (-lam * q) ∧
      (B (rightTrans (HeisenbergHn.horizIm j q) f.1)).aeFun lam =
        (B f.1).aeFun lam ∘L expSP j (-(q : ℝ)) :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun f ↦ by
      filter_upwards [hrep.ae_eq (rightTrans (HeisenbergHn.horizRe j q) f.1),
        hrep.ae_eq (rightTrans (HeisenbergHn.horizIm j q) f.1), hrep.ae_eq f.1,
        hshift j q f.1] with lam h1 h2 h3 h4; exact ⟨h1, h2, h3, h4.1, h4.2⟩
  filter_upwards [hae] with lam hlam j s f
  have hcomp : ∀ R : L2Rn n →L[ℂ] L2Rn n, Continuous fun T : L2Rn n →L[ℂ] L2Rn n ↦ T ∘L R :=
    fun R ↦ ((ContinuousLinearMap.compL ℂ (L2Rn n) (L2Rn n) (L2Rn n)).flip R).continuous
  have hrat : ∀ q : ℚ,
      B_norm lam (rightTrans (HeisenbergHn.horizRe j q) f) = B_norm lam f ∘L expIQ j (-lam * q) ∧
      B_norm lam (rightTrans (HeisenbergHn.horizIm j q) f) = B_norm lam f ∘L expSP j (-(q : ℝ)) :=
    fun q ↦ ⟨hDd.denseRange_val.induction_on f (isClosed_eq
        ((B_norm lam).continuous.comp (rightTrans (HeisenbergHn.horizRe j q)).continuous)
        ((hcomp (expIQ j (-lam * q))).comp (B_norm lam).continuous))
        fun u ↦ by rcases hlam j q u with ⟨h1, _, h3, h4, _⟩; rw [h1, h3, h4],
      hDd.denseRange_val.induction_on f (isClosed_eq
        ((B_norm lam).continuous.comp (rightTrans (HeisenbergHn.horizIm j q)).continuous)
        ((hcomp (expSP j (-(q : ℝ)))).comp (B_norm lam).continuous))
        fun u ↦ by rcases hlam j q u with ⟨_, h2, h3, _, h5⟩; rw [h2, h3, h5]⟩
  have hcont_line : ∀ (v : EuclideanSpace ℂ (Fin n)) (φ : L2Rn n), Continuous fun r : ℝ ↦
      B_norm lam (rightTrans ((HeisenbergHn.toProd n).symm (r • v, 0)) f) φ := fun v φ ↦
    (ContinuousLinearMap.apply ℂ (L2Rn n) φ).continuous.comp ((B_norm lam).continuous.comp
      ((continuous_rightTrans f).comp ((HeisenbergHn.toProd n).symm.continuous.comp
        ((continuous_id.smul continuous_const).prodMk continuous_const))))
  refine ⟨ContinuousLinearMap.ext_iff.mpr fun φ ↦ ?_, ContinuousLinearMap.ext_iff.mpr fun φ ↦ ?_⟩
  · exact Rat.denseRange_cast.induction_on s (isClosed_eq (hcont_line (EuclideanSpace.single j 1) φ)
      ((B_norm lam f).continuous.comp (continuous_expIQ (-lam) j φ)))
      fun q ↦ by simpa using congrArg (fun T : L2Rn n →L[ℂ] L2Rn n ↦ T φ) (hrat q).1
  · exact Rat.denseRange_cast.induction_on s (isClosed_eq
      (hcont_line (EuclideanSpace.single j Complex.I) φ)
      ((B_norm lam f).continuous.comp ((continuous_expSP j φ).comp continuous_neg)))
      fun q ↦ by simpa using congrArg (fun T : L2Rn n →L[ℂ] L2Rn n ↦ T φ) (hrat q).2
theorem groupFourierTransformWeak_hasHeisenbergDiffProp (n : ℕ) :
    HasHeisenbergDiffProp (groupFourierTransformWeak n) := fun j f ↦ by
  filter_upwards [groupFourierTransformWeak_apply_aeFun n (schwartzToL1 n (Complex.I • vecX j f)),
    groupFourierTransformWeak_apply_aeFun n (schwartzToL1 n (-vecY j f)),
    groupFourierTransformWeak_apply_aeFun n (schwartzToL1 n f)] with lam h1 h2 h3 φ
  rw [h1, h2, h3]
  exact ⟨groupFourierTransformHn_i_vecX lam j f φ, groupFourierTransformHn_neg_vecY lam j f φ⟩
theorem groupFourierTransformWeak_hasHeisenbergShiftProp (n : ℕ) :
    HasHeisenbergShiftProp (groupFourierTransformWeak n) := fun j s f ↦ by
  filter_upwards [groupFourierTransformWeak_apply_aeFun n (rightTrans (HeisenbergHn.horizRe j s) f),
    groupFourierTransformWeak_apply_aeFun n (rightTrans (HeisenbergHn.horizIm j s) f),
    groupFourierTransformWeak_apply_aeFun n f] with lam h1 h2 h3
  rw [h1, h2, h3, groupFourierTransformHn_rightTrans, groupFourierTransformHn_rightTrans,
    adjoint_schrodingerRep, adjoint_schrodingerRep,
    show (HeisenbergHn.horizRe (n := n) j s)⁻¹ = HeisenbergHn.horizRe j (-s) by
      ext k <;> simp [neg_smul],
    show (HeisenbergHn.horizIm (n := n) j s)⁻¹ = HeisenbergHn.horizIm j (-s) by
      ext k <;> simp [neg_smul],
    schrodingerRep_horizRe, schrodingerRep_horizIm]
  exact ⟨by simp [mul_neg, neg_mul], rfl⟩
end DiffShiftProps
end Papers.arxiv_2610_40508
