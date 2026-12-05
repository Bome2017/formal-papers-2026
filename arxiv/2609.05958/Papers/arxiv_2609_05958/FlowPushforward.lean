/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zeng, "Single Lie Brackets on Closed
   Manifolds", arXiv:2609.05958, https://arxiv.org/abs/2609.05958. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Analysis.Calculus.ParametricPullback
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Flow Pushforward, Differentiation Formula, and Transport Integral Primitive

This module develops the pushforward of a vector field along the global flow of a complete smooth
vector field, its time-differentiation formula, and the transport integral primitive.

## Main declarations

- `VectorField.flowPushforward`: pushforward `(φ_t)_* W` of a vector field `W` along the global
  flow `φ_t` of a complete `C¹` vector field `S`.
- `VectorField.flowPushforward_def`, `VectorField.flowPushforward_apply`: definitional equations.
- `VectorField.flowPushforward_eq_mpullback_globalFlowDiffeomorph`: identification with pullback
  along the inverse flow diffeomorphism.
- `VectorField.flowPushforward_zero`, `VectorField.flowPushforward_add_time`,
  `VectorField.flowPushforward_self`: flow group action and invariance of `S`.
- `VectorField.contMDiff_flowPushforward`, `VectorField.contMDiff_flowPushforward_of_le`: joint
  smoothness in `(t, x)` into the tangent bundle.
- `VectorField.mlieBracket_flowPushforward`: naturality of the Lie bracket under `flowPushforward`.
- `VectorField.hasDerivAt_flowPushforward_zero`, `VectorField.hasDerivAt_flowPushforward`,
  `VectorField.hasDerivAt_flowPushforward_eq_mlieBracket`: flow differentiation formula
  `d/dt (φ_t)_* W = (φ_t)_* [W, S] = [(φ_t)_* W, S]`.
- `VectorField.flowTransportIntegral`, `VectorField.flowTransportIntegral_def`,
  `VectorField.flowTransportIntegral_apply`: transport integral primitive
  `A_δ W = -∫_0^δ (φ_t)_* W dt`.
- `VectorField.contMDiff_flowTransportIntegral`,
  `VectorField.contMDiff_flowTransportIntegral_of_le`: smoothness of `A_δ W`.
- `VectorField.mlieBracket_flowTransportIntegral`: transport identity `[A_δ W, S] = W - P_δ W`.
- `VectorField.flowTransportIntegral_eq_zero_of_forall_eq_zero`: support-vanishing helper.

## Source correspondence

- `main.tex`, Section 2.1, Equation (2.1) (`\label{eq:transport}`,
  lines 120–133): `VectorField.flowPushforward`, `VectorField.hasDerivAt_flowPushforward`,
  `VectorField.hasDerivAt_flowPushforward_eq_mlieBracket`, `VectorField.flowTransportIntegral`,
  `VectorField.mlieBracket_flowTransportIntegral`.
-/

public section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Interval Manifold Topology

namespace Papers.arxiv_2609_05958

open _root_.AddCircle _root_.Manifold _root_.VectorField

namespace VectorField

section FlowPushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [BoundarylessManifold I M]

omit [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] in
private lemma totalSpace_mk_eq_of_eq {x y : M} {v : TangentSpace I x} {w : TangentSpace I y}
    (hxy : x = y) (hvw : tangentSpaceCastModel I x v = tangentSpaceCastModel I y w) :
    (⟨x, v⟩ : TangentBundle I M) = ⟨y, w⟩ := by
  subst hxy
  exact TotalSpace.ext rfl (heq_of_eq ((tangentSpaceCastModel I x).injective hvw))

section Basic

variable [IsManifold I 1 M]
  (S : Π x : M, TangentSpace I x)
  (hS : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
  (hc : TauCeti.IsCompleteVectorField S)

/-- The pushforward `(φ_t)_* W` of a vector field `W` along the global flow `φ_t` of a complete
`C¹` vector field `S`. -/
noncomputable def flowPushforward
    (t : ℝ) (W : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mfderiv I I (TauCeti.globalFlow S hS hc t) (TauCeti.globalFlow S hS hc (-t) x)
    (W (TauCeti.globalFlow S hS hc (-t) x))

include hS hc

/-- Function-level unfolding of `flowPushforward`. -/
theorem flowPushforward_def (t : ℝ) (W : Π x : M, TangentSpace I x) :
    flowPushforward S hS hc t W = fun x ↦
      mfderiv I I (TauCeti.globalFlow S hS hc t) (TauCeti.globalFlow S hS hc (-t) x)
        (W (TauCeti.globalFlow S hS hc (-t) x)) := by
  funext x
  rw [flowPushforward]

/-- Pointwise evaluation formula for `flowPushforward`. -/
@[simp, grind =]
theorem flowPushforward_apply (t : ℝ) (W : Π x : M, TangentSpace I x) (x : M) :
    flowPushforward S hS hc t W x =
      mfderiv I I (TauCeti.globalFlow S hS hc t) (TauCeti.globalFlow S hS hc (-t) x)
        (W (TauCeti.globalFlow S hS hc (-t) x)) := by
  rw [flowPushforward]

/-- Pushing forward at time `0` is the identity on vector fields. -/
@[simp]
theorem flowPushforward_zero (W : Π x : M, TangentSpace I x) :
    flowPushforward S hS hc 0 W = W := by
  ext x
  have h0 : TauCeti.globalFlow S hS hc 0 = id := funext (Flow.map_zero_apply _)
  have hn0 : TauCeti.globalFlow S hS hc (-0) x = x := by rw [neg_zero, Flow.map_zero_apply]
  rw [flowPushforward_apply, h0, mfderiv_id]
  simp only [ContinuousLinearMap.coe_id', id_eq]
  exact congrArg W hn0

/-- Composition law in time for `flowPushforward`: `P_{t+s} W = P_t (P_s W)`. -/
theorem flowPushforward_add_time (t s : ℝ) (W : Π x : M, TangentSpace I x) :
    flowPushforward S hS hc (t + s) W =
      flowPushforward S hS hc t (flowPushforward S hS hc s W) := by
  ext x
  let φ := TauCeti.globalFlow S hS hc
  have hφ : ∀ u, MDifferentiable I I (φ u) := fun u ↦
    (TauCeti.contMDiff_globalFlow_apply hc le_rfl hS u).mdifferentiable one_ne_zero
  have hcomp : φ (t + s) = φ t ∘ φ s := funext fun y ↦ Flow.map_add φ t s y
  have hneg : φ (-(t + s)) x = φ (-s) (φ (-t) x) := by rw [neg_add, add_comm, Flow.map_add]
  have hmid : φ s (φ (-s) (φ (-t) x)) = φ (-t) x := by
    rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  rw [flowPushforward_apply, flowPushforward_apply, flowPushforward_apply]
  change mfderiv I I (φ (t + s)) (φ (-(t + s)) x) (W (φ (-(t + s)) x)) =
    mfderiv I I (φ t) (φ (-t) x)
      (mfderiv I I (φ s) (φ (-s) (φ (-t) x)) (W (φ (-s) (φ (-t) x))))
  rw [hcomp, hneg]
  exact mfderiv_comp_apply_of_eq (φ (-s) (φ (-t) x)) (hφ t (φ (-t) x))
    (hφ s (φ (-s) (φ (-t) x))) hmid (W (φ (-s) (φ (-t) x)))

/-- Pushing forward at `-t` inverts pushing forward at `t`. -/
@[simp]
theorem flowPushforward_neg_time_flowPushforward (t : ℝ) (W : Π x : M, TangentSpace I x) :
    flowPushforward S hS hc (-t) (flowPushforward S hS hc t W) = W := by
  rw [← flowPushforward_add_time, neg_add_cancel, flowPushforward_zero]

/-- Pushing forward at `t` inverts pushing forward at `-t`. -/
@[simp]
theorem flowPushforward_flowPushforward_neg_time (t : ℝ) (W : Π x : M, TangentSpace I x) :
    flowPushforward S hS hc t (flowPushforward S hS hc (-t) W) = W := by
  rw [← flowPushforward_add_time, add_neg_cancel, flowPushforward_zero]

/-- Pushing forward the zero vector field gives zero. -/
@[simp]
theorem flowPushforward_zero_vf (t : ℝ) : flowPushforward S hS hc t 0 = 0 := by
  ext x
  rw [flowPushforward_apply, Pi.zero_apply, map_zero, Pi.zero_apply]
  rfl

/-- Additivity of `flowPushforward` in the vector field. -/
@[simp]
theorem flowPushforward_add (t : ℝ) (Y Z : Π x : M, TangentSpace I x) :
    flowPushforward S hS hc t (Y + Z) =
      flowPushforward S hS hc t Y + flowPushforward S hS hc t Z := by
  ext x
  rw [flowPushforward_apply, Pi.add_apply, Pi.add_apply, map_add, flowPushforward_apply,
    flowPushforward_apply]
  rfl

/-- Negation of `flowPushforward` in the vector field. -/
@[simp]
theorem flowPushforward_neg (t : ℝ) (W : Π x : M, TangentSpace I x) :
    flowPushforward S hS hc t (-W) = -flowPushforward S hS hc t W := by
  ext x
  rw [flowPushforward_apply, Pi.neg_apply, Pi.neg_apply, map_neg, flowPushforward_apply]
  rfl

/-- Subtraction of `flowPushforward` in the vector field. -/
@[simp]
theorem flowPushforward_sub (t : ℝ) (Y Z : Π x : M, TangentSpace I x) :
    flowPushforward S hS hc t (Y - Z) =
      flowPushforward S hS hc t Y - flowPushforward S hS hc t Z := by
  ext x
  rw [flowPushforward_apply, Pi.sub_apply, Pi.sub_apply, map_sub, flowPushforward_apply,
    flowPushforward_apply]
  rfl

/-- Real scalar homogeneity of `flowPushforward` in the vector field. -/
@[simp]
theorem flowPushforward_smul (t c : ℝ) (W : Π x : M, TangentSpace I x) :
    flowPushforward S hS hc t (c • W) = c • flowPushforward S hS hc t W := by
  ext x
  rw [flowPushforward_apply, Pi.smul_apply, Pi.smul_apply, map_smul, flowPushforward_apply]
  rfl

/-- Function-scalar multiplication law for `flowPushforward`:
`P_t (f • W)(x) = f(φ_{-t} x) • P_t W(x)`. -/
theorem flowPushforward_fun_smul (t : ℝ) (f : M → ℝ) (W : Π x : M, TangentSpace I x) (x : M) :
    flowPushforward S hS hc t (f • W) x =
      f (TauCeti.globalFlow S hS hc (-t) x) • flowPushforward S hS hc t W x := by
  rw [flowPushforward_apply, flowPushforward_apply]
  change mfderiv I I (TauCeti.globalFlow S hS hc t) (TauCeti.globalFlow S hS hc (-t) x)
      (f (TauCeti.globalFlow S hS hc (-t) x) • W (TauCeti.globalFlow S hS hc (-t) x)) =
    f (TauCeti.globalFlow S hS hc (-t) x) •
      mfderiv I I (TauCeti.globalFlow S hS hc t) (TauCeti.globalFlow S hS hc (-t) x)
        (W (TauCeti.globalFlow S hS hc (-t) x))
  exact map_smul _ _ _

/-- Finite-sum linearity of `flowPushforward`. -/
theorem flowPushforward_sum {ι : Type*} (s : Finset ι) (t : ℝ)
    (W : ι → Π x : M, TangentSpace I x) :
    flowPushforward S hS hc t (∑ i ∈ s, W i) = ∑ i ∈ s, flowPushforward S hS hc t (W i) := by
  ext x
  rw [flowPushforward_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [flowPushforward_apply]

/-- If `W` vanishes at `φ_{-t} x`, then `(P_t W)(x) = 0`. -/
theorem flowPushforward_eq_zero_of_apply_eq_zero {t : ℝ} {W : Π x : M, TangentSpace I x} {x : M}
    (hW : W (TauCeti.globalFlow S hS hc (-t) x) = 0) :
    flowPushforward S hS hc t W x = 0 := by
  rw [flowPushforward_apply, hW, map_zero]
  rfl

/-- **Invariance of the generating field**: `P_t S = S`. -/
@[simp]
theorem flowPushforward_self (t : ℝ) : flowPushforward S hS hc t S = S := by
  ext x
  rw [flowPushforward_apply, TauCeti.mfderiv_globalFlow_apply_self, ← Flow.map_add,
    add_neg_cancel, Flow.map_zero_apply]

end Basic

/-- Pushing forward along the global flow at time `t` equals pulling back along the
time-`(-t)` flow diffeomorphism. -/
theorem flowPushforward_eq_mpullback_globalFlowDiffeomorph
    {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I 1 M] [IsManifold I n M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent n (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S) (t : ℝ) (W : Π x : M, TangentSpace I x) :
    flowPushforward S (hS.of_le (by exact_mod_cast hn)) hc t W =
      VectorField.mpullback I I (TauCeti.globalFlowDiffeomorph hc hn hS (-t)) W := by
  ext x
  let Φ : M ≃ₘ^n⟮I, I⟯ M := TauCeti.globalFlowDiffeomorph hc hn hS (-t)
  have hΦ : (mfderiv I I Φ x).inverse = mfderiv I I Φ.symm (Φ x) := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_
    · ext v
      exact Φ.mfderiv_apply_mfderiv_symm_apply
        (by exact_mod_cast (zero_lt_one.trans_le hn).ne') x v
    · ext v
      exact Φ.mfderiv_symm_apply_mfderiv_apply
        (by exact_mod_cast (zero_lt_one.trans_le hn).ne') x v
  have hcoe :
      (⇑Φ : M → M) = TauCeti.globalFlow S (hS.of_le (by exact_mod_cast hn)) hc (-t) :=
    TauCeti.coe_globalFlowDiffeomorph hc hn hS (-t)
  have hsymm :
      (⇑Φ.symm : M → M) = TauCeti.globalFlow S (hS.of_le (by exact_mod_cast hn)) hc t := by
    funext y
    rw [TauCeti.globalFlowDiffeomorph_symm_apply, neg_neg]
  rw [VectorField.mpullback_apply, hΦ, flowPushforward_apply]
  change (mfderiv I I (TauCeti.globalFlow S (hS.of_le (by exact_mod_cast hn)) hc t)
      (TauCeti.globalFlow S (hS.of_le (by exact_mod_cast hn)) hc (-t) x))
      (W (TauCeti.globalFlow S (hS.of_le (by exact_mod_cast hn)) hc (-t) x)) =
    (mfderiv I I (⇑Φ.symm) (Φ x)) (W (Φ x))
  rw [hcoe, hsymm]

section Regularity

/-- **Joint regularity of `flowPushforward`**, general `C^m` version: if `S` is `C^n` (`1 ≤ n`,
`m + 1 ≤ n`) and `W` is `C^m`, then `(t, x) ↦ ⟨x, P_t W x⟩` is jointly `C^m` into
`TangentBundle I M`. -/
theorem contMDiff_flowPushforward_of_le
    {m n : ℕ∞} (hn : 1 ≤ n) (hmn : m + 1 ≤ n) [IsManifold I 1 M] [IsManifold I n M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent n (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    {W : Π x : M, TangentSpace I x}
    (hW : ContMDiff I I.tangent m (fun y ↦ (⟨y, W y⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent m
      (fun p : ℝ × M ↦
        (⟨p.2, flowPushforward S (hS.of_le (by exact_mod_cast hn)) hc p.1 W p.2⟩ :
          TangentBundle I M)) := by
  let hS1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)) :=
    hS.of_le (by exact_mod_cast hn)
  let φ := TauCeti.globalFlow S hS1 hc
  let Ψ : ℝ × M → M := fun p ↦ φ p.1 p.2
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I n Ψ :=
    TauCeti.contMDiff_globalFlow_uncurry hc hn hS
  have hmn' : ((m : ℕ∞ω) + 1) ≤ (n : ℕ∞ω) := by exact_mod_cast hmn
  have hTΨ : ContMDiff (𝓘(ℝ, ℝ).prod I).tangent I.tangent m
      (tangentMap (𝓘(ℝ, ℝ).prod I) I Ψ) :=
    hΨ.contMDiff_tangentMap hmn'
  let Φ' : ℝ × M → M := fun p ↦ φ (-p.1) p.2
  have hneg : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) m (fun p : ℝ × M ↦ (-p.1, p.2)) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hΦ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I m Φ' :=
    (hΨ.of_le (le_self_add.trans hmn')).comp hneg
  have hclock : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ).tangent m
      (fun p : ℝ × M ↦ (⟨p.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp contMDiff_fst
  have hWΦ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent m
      (fun p : ℝ × M ↦ (⟨Φ' p, W (Φ' p)⟩ : TangentBundle I M)) :=
    hW.comp hΦ'
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent m
      (fun p : ℝ × M ↦ (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I M).symm
        ((⟨p.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ),
         (⟨Φ' p, W (Φ' p)⟩ : TangentBundle I M))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I) (M' := M)).comp
      (hclock.prodMk hWΦ')
  refine (hTΨ.comp hg).congr fun p ↦ ?_
  have hbase : Ψ (p.1, Φ' p) = p.2 := by
    simp only [Ψ, Φ', φ, ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have hderiv : mfderiv (𝓘(ℝ, ℝ).prod I) I Ψ (p.1, Φ' p)
      (((0 : ℝ), W (Φ' p)) : TangentSpace (𝓘(ℝ, ℝ).prod I) (p.1, Φ' p)) =
      mfderiv I I (φ p.1) (Φ' p) (W (Φ' p)) := by
    have hΨdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I Ψ (p.1, Φ' p) :=
      (hΨ.mdifferentiable (by exact_mod_cast (zero_lt_one.trans_le hn).ne')) _
    have hadd := mfderiv_prod_eq_add_apply hΨdiff
      (v := (((0 : ℝ), W (Φ' p)) : TangentSpace (𝓘(ℝ, ℝ).prod I) (p.1, Φ' p)))
    have hzero : mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ Ψ (t, Φ' p)) p.1 (0 : ℝ) = 0 := map_zero _
    rw [hadd, hzero, zero_add]
  have hvw : tangentSpaceCastModel I (Ψ (p.1, Φ' p))
      (mfderiv (𝓘(ℝ, ℝ).prod I) I Ψ (p.1, Φ' p)
        (((0 : ℝ), W (Φ' p)) : TangentSpace (𝓘(ℝ, ℝ).prod I) (p.1, Φ' p))) =
      tangentSpaceCastModel I p.2
        (flowPushforward S (hS.of_le (by exact_mod_cast hn)) hc p.1 W p.2) := by
    rw [flowPushforward_apply, ← hderiv]
    rfl
  exact (totalSpace_mk_eq_of_eq hbase hvw).symm

/-- **Joint smoothness of `flowPushforward`**: if `S` and `W` are `C^∞`, then
`(t, x) ↦ ⟨x, P_t W x⟩` is jointly `C^∞` into `TangentBundle I M`. -/
theorem contMDiff_flowPushforward [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    {W : Π x : M, TangentSpace I x}
    (hW : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, W y⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦
        (⟨p.2, flowPushforward S (hS.of_le (by simp)) hc p.1 W p.2⟩ : TangentBundle I M)) :=
  contMDiff_flowPushforward_of_le (m := ⊤) (n := ⊤) le_top (by simp) S hS hc hW

/-- For fixed `t`, `x ↦ ⟨x, P_t W x⟩` is `C^m` when `S` is `C^n` (`m + 1 ≤ n`, `1 ≤ n`) and `W`
is `C^m`. -/
theorem contMDiff_flowPushforward_slice_of_le
    {m n : ℕ∞} (hn : 1 ≤ n) (hmn : m + 1 ≤ n) [IsManifold I 1 M] [IsManifold I n M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent n (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S) (t : ℝ)
    {W : Π x : M, TangentSpace I x}
    (hW : ContMDiff I I.tangent m (fun y ↦ (⟨y, W y⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent m
      (fun x : M ↦
        (⟨x, flowPushforward S (hS.of_le (by exact_mod_cast hn)) hc t W x⟩ :
          TangentBundle I M)) :=
  (contMDiff_flowPushforward_of_le hn hmn S hS hc hW).comp (contMDiff_const.prodMk contMDiff_id)

/-- For fixed `t`, `x ↦ ⟨x, P_t W x⟩` is `C^∞` when `S` and `W` are `C^∞`. -/
theorem contMDiff_flowPushforward_slice [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S) (t : ℝ)
    {W : Π x : M, TangentSpace I x}
    (hW : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, W y⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent ∞
      (fun x : M ↦
        (⟨x, flowPushforward S (hS.of_le (by simp)) hc t W x⟩ : TangentBundle I M)) :=
  (contMDiff_flowPushforward S hS hc hW).comp (contMDiff_const.prodMk contMDiff_id)

end Regularity

section BracketAndDerivative

omit [CompleteSpace E] [T2Space M] in
private lemma hasDerivAt_clm_comp {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁]
    [TopologicalSpace F₁] [ContinuousSMul ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    [TopologicalSpace F₂] [ContinuousSMul ℝ F₂]
    (L : F₁ →L[ℝ] F₂) {f : ℝ → F₁} {f' : F₁} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ L (f s)) (L f') t := by
  refine ⟨(L.isBigOTVS_comp.trans_isLittleOTVS hf.isLittleOTVS).congr_left fun p ↦ ?_⟩
  simp [map_sub, map_smul]

omit [CompleteSpace E] [T2Space M] in
private lemma mlieBracket_eq_lieBracket_chart
    (V W : Π y : M, TangentSpace I y) (x : M) :
    tangentSpaceCastModel I x (VectorField.mlieBracket I V W x) =
      VectorField.lieBracket ℝ
        (fun z ↦ NormedSpace.fromTangentSpace z
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm V (Set.range I) z))
        (fun z ↦ NormedSpace.fromTangentSpace z
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm W (Set.range I) z))
        (extChartAt I x x) := by
  have hrange : Set.range I ∈ 𝓝 (extChartAt I x x) :=
    mem_of_superset (isOpen_interior.mem_nhds
      (I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint))
      (interior_subset.trans (extChartAt_target_subset_range x))
  have h4 := VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm V W Set.univ x
  rw [VectorField.mlieBracketWithin_univ, Set.preimage_univ, Set.univ_inter] at h4
  have h5 := VectorField.lieBracketWithin_of_mem_nhds (𝕜 := ℝ)
    (V := fun z ↦ NormedSpace.fromTangentSpace z
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm V (Set.range I) z))
    (W := fun z ↦ NormedSpace.fromTangentSpace z
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm W (Set.range I) z))
    hrange
  exact (congrArg (tangentSpaceCastModel I x) h4.symm).trans h5

variable [IsManifold I 2 M]
  (S : Π x : M, TangentSpace I x)
  (hS : ContMDiff I I.tangent 2 (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
  (hc : TauCeti.IsCompleteVectorField S)

include hS hc

/-- **Naturality of the Lie bracket under `flowPushforward`**, pointwise form:
`[P_t Y, P_t Z] x = P_t [Y, Z] x`. -/
theorem mlieBracket_flowPushforward_apply (t : ℝ)
    {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) (TauCeti.globalFlow S (hS.of_le one_le_two) hc (-t) x))
    (hZ : MDiffAt (T% Z) (TauCeti.globalFlow S (hS.of_le one_le_two) hc (-t) x)) :
    VectorField.mlieBracket I
        (flowPushforward S (hS.of_le one_le_two) hc t Y)
        (flowPushforward S (hS.of_le one_le_two) hc t Z) x =
      flowPushforward S (hS.of_le one_le_two) hc t (VectorField.mlieBracket I Y Z) x := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  let Φ : M ≃ₘ^((2 : ℕ∞))⟮I, I⟯ M := TauCeti.globalFlowDiffeomorph hc one_le_two hS (-t)
  have hΦ : ∀ W : Π y : M, TangentSpace I y,
      flowPushforward S (hS.of_le one_le_two) hc t W = VectorField.mpullback I I Φ W := fun W ↦
    flowPushforward_eq_mpullback_globalFlowDiffeomorph one_le_two S hS hc t W
  have hΦx : Φ x = TauCeti.globalFlow S (hS.of_le one_le_two) hc (-t) x :=
    TauCeti.globalFlowDiffeomorph_apply hc one_le_two hS (-t) x
  rw [hΦ Y, hΦ Z, hΦ (VectorField.mlieBracket I Y Z)]
  have hΦsm : CMDiffAt (minSmoothness ℝ 2) Φ x := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact Φ.contMDiff.contMDiffAt
  exact (VectorField.mpullback_mlieBracket (I := I) (I' := I) (f := Φ) (x₀ := x)
    (hΦx ▸ hY) (hΦx ▸ hZ) hΦsm le_rfl).symm

/-- **Naturality of the Lie bracket under `flowPushforward`**: `[P_t Y, P_t Z] = P_t [Y, Z]`. -/
theorem mlieBracket_flowPushforward (t : ℝ)
    {Y Z : Π x : M, TangentSpace I x} (hY : MDiff (T% Y)) (hZ : MDiff (T% Z)) :
    VectorField.mlieBracket I
        (flowPushforward S (hS.of_le one_le_two) hc t Y)
        (flowPushforward S (hS.of_le one_le_two) hc t Z) =
      flowPushforward S (hS.of_le one_le_two) hc t (VectorField.mlieBracket I Y Z) := by
  ext x
  exact mlieBracket_flowPushforward_apply S hS hc t (hY _) (hZ _)

/-- Commutation of `flowPushforward` with `[·, S]`: `P_t [W, S] x = [P_t W, S] x`. -/
theorem flowPushforward_mlieBracket_self_apply (t : ℝ)
    {W : Π x : M, TangentSpace I x} {x : M}
    (hW : MDiffAt (T% W) (TauCeti.globalFlow S (hS.of_le one_le_two) hc (-t) x)) :
    flowPushforward S (hS.of_le one_le_two) hc t (VectorField.mlieBracket I W S) x =
      VectorField.mlieBracket I (flowPushforward S (hS.of_le one_le_two) hc t W) S x := by
  have hSdiff : MDiffAt (T% S) (TauCeti.globalFlow S (hS.of_le one_le_two) hc (-t) x) :=
    (hS.of_le one_le_two).mdifferentiable one_ne_zero _
  rw [← mlieBracket_flowPushforward_apply S hS hc t hW hSdiff, flowPushforward_self]

omit [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] hS hc in
private lemma isManifold_minSmoothness_two : IsManifold I (minSmoothness ℝ 2) M := by
  rw [minSmoothness_of_isRCLikeNormedField]
  infer_instance

omit [CompleteSpace E] [T2Space M] [IsManifold I 2 M] hS hc in
private lemma extChartAt_target_mem_nhds_of_boundaryless (x : M) :
    (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
  mem_of_superset (isOpen_interior.mem_nhds
    (I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)) interior_subset

omit [CompleteSpace E] [T2Space M] [IsManifold I 2 M] hS hc in
private lemma range_mem_nhds_extChartAt (x : M) :
    Set.range I ∈ 𝓝 (extChartAt I x x) :=
  mem_of_superset (extChartAt_target_mem_nhds_of_boundaryless x)
    (extChartAt_target_subset_range x)

omit [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] hS hc in
private lemma mpullbackWithin_extChartAt_symm_eq_mfderiv
    (V : Π y : M, TangentSpace I y) {x y : M} (hy : y ∈ (extChartAt I x).source) :
    NormedSpace.fromTangentSpace (extChartAt I x y)
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm V (Set.range I)
        (extChartAt I x y)) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) y (V y) := by
  have hinv := isInvertible_mfderivWithin_extChartAt_symm ((extChartAt I x).map_source hy)
  have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hy
  have hts : VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm V (Set.range I)
      (extChartAt I x y) = mfderiv I 𝓘(ℝ, E) (extChartAt I x) y (V y) := by
    rw [VectorField.mpullbackWithin_apply, hinv.inverse_apply_eq, (extChartAt I x).left_inv hy]
    exact (DFunLike.congr_fun hcomp (V y)).symm
  exact congrArg (NormedSpace.fromTangentSpace (extChartAt I x y)) hts

private lemma isInvertible_mfderiv_globalFlow (t : ℝ) (x : M) :
    (mfderiv I I (TauCeti.globalFlow S (hS.of_le one_le_two) hc (-t)) x).IsInvertible ∧
      (mfderiv I I (TauCeti.globalFlow S (hS.of_le one_le_two) hc (-t)) x).inverse =
        mfderiv I I (TauCeti.globalFlow S (hS.of_le one_le_two) hc t)
          (TauCeti.globalFlow S (hS.of_le one_le_two) hc (-t) x) := by
  have : IsManifold I (1 : ℕ∞) M := IsManifold.of_le (n := 2) one_le_two
  let φ := TauCeti.globalFlow S (hS.of_le one_le_two) hc
  let y := φ (-t) x
  have h1 : MDifferentiableAt I I (φ (-t)) x :=
    (TauCeti.contMDiff_globalFlow_apply hc one_le_two hS (-t) x).mdifferentiableAt (by norm_num)
  have h2 : MDifferentiableAt I I (φ t) y :=
    (TauCeti.contMDiff_globalFlow_apply hc one_le_two hS t y).mdifferentiableAt (by norm_num)
  have hcomp1 : φ t ∘ φ (-t) = id := funext fun w ↦ by
    simp only [Function.comp_apply, id_eq, ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have hcomp2 : φ (-t) ∘ φ t = id := funext fun w ↦ by
    simp only [Function.comp_apply, id_eq, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  have hleft : (mfderiv I I (φ t) y).comp (mfderiv I I (φ (-t)) x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    have hm := mfderiv_comp x h2 h1
    rw [hcomp1, mfderiv_id] at hm
    exact hm.symm
  have hright : (mfderiv I I (φ (-t)) x).comp (mfderiv I I (φ t) y) =
      ContinuousLinearMap.id ℝ (TangentSpace I y) := by
    have hyx : φ t y = x := by
      simp only [y, ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
    ext v
    have hcomp := mfderiv_comp_apply_of_eq y h1 h2 hyx v
    rw [hcomp2, mfderiv_id] at hcomp
    exact hcomp.symm
  let e : TangentSpace I x ≃L[ℝ] TangentSpace I y :=
    { toFun := mfderiv I I (φ (-t)) x
      invFun := mfderiv I I (φ t) y
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun v ↦ DFunLike.congr_fun hleft v
      right_inv := fun v ↦ DFunLike.congr_fun hright v
      continuous_toFun := (mfderiv I I (φ (-t)) x).continuous
      continuous_invFun := (mfderiv I I (φ t) y).continuous }
  exact ⟨⟨e, rfl⟩, ContinuousLinearMap.inverse_eq hright hleft⟩

private lemma contDiffAt_flow_chart (x : M) :
    ContDiffAt ℝ (minSmoothness ℝ 2)
      (fun p : ℝ × E ↦ extChartAt I x
        (TauCeti.globalFlow S (hS.of_le one_le_two) hc (-p.1) ((extChartAt I x).symm p.2)))
      (0, extChartAt I x x) := by
  let φ := TauCeti.globalFlow S (hS.of_le one_le_two) hc
  let c := extChartAt I x
  let z₀ := c x
  have hrange : Set.range I ∈ 𝓝 z₀ :=
    mem_of_superset (isOpen_interior.mem_nhds
      (I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint))
      (interior_subset.trans (extChartAt_target_subset_range x))
  have hc_symm : ContMDiffAt 𝓘(ℝ, E) I 2 c.symm z₀ :=
    (contMDiffWithinAt_extChartAt_symm_range_self x).contMDiffAt hrange
  have hφ_uncurry : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ φ p.1 p.2) :=
    TauCeti.contMDiff_globalFlow_uncurry hc one_le_two hS
  have hneg : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) 2 (fun p : ℝ × E ↦ -p.1) (0, z₀) :=
    contDiff_neg.contMDiff.contMDiffAt.comp (0, z₀) contMDiffAt_fst
  have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) 2
      (fun p : ℝ × E ↦ (-p.1, c.symm p.2)) (0, z₀) :=
    hneg.prodMk (hc_symm.comp (0, z₀) contMDiffAt_snd)
  have hcomp1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I 2
      (fun p : ℝ × E ↦ φ (-p.1) (c.symm p.2)) (0, z₀) :=
    (hφ_uncurry (0, x)).comp_of_eq hpair (by simp [z₀, c])
  have hcomp2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 2
      (fun p : ℝ × E ↦ c (φ (-p.1) (c.symm p.2))) (0, z₀) :=
    (contMDiffAt_extChartAt' (mem_chart_source H x)).comp_of_eq hcomp1 (by simp [φ, z₀, c])
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hcomp2
  rw [minSmoothness_of_isRCLikeNormedField]
  exact hcomp2

private lemma pullback_flow_chart_eventuallyEq
    (W : Π y : M, TangentSpace I y) (x : M) :
    (fun t ↦ VectorField.pullback ℝ
      (fun z ↦ extChartAt I x
        (TauCeti.globalFlow S (hS.of_le one_le_two) hc (-t) ((extChartAt I x).symm z)))
      (fun z ↦ NormedSpace.fromTangentSpace z
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm W (Set.range I) z))
      (extChartAt I x x)) =ᶠ[𝓝 0]
      fun t ↦ tangentSpaceCastModel I x (flowPushforward S (hS.of_le one_le_two) hc t W x) := by
  let φ := TauCeti.globalFlow S (hS.of_le one_le_two) hc
  let c := extChartAt I x
  let z₀ := c x
  have hc_symm : ContMDiffAt 𝓘(ℝ, E) I 2 c.symm z₀ :=
    (contMDiffWithinAt_extChartAt_symm_range_self x).contMDiffAt (range_mem_nhds_extChartAt x)
  have hcont_t : ContinuousAt (fun t : ℝ ↦ φ (-t) x) 0 :=
    ((TauCeti.contMDiff_globalFlow_uncurry hc one_le_two hS).continuous.comp
      (continuous_neg.prodMk continuous_const)).continuousAt
  have hsrc : c.source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  have hmem_src : ∀ᶠ t : ℝ in 𝓝 0, φ (-t) x ∈ c.source :=
    hcont_t.preimage_mem_nhds (by simpa [φ] using hsrc)
  filter_upwards [hmem_src] with t ht
  let y := φ (-t) x
  have hFtz₀ : c (φ (-t) (c.symm z₀)) = c y := by simp [y, z₀, c]
  have hW'_cy : NormedSpace.fromTangentSpace (c y)
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm W (Set.range I) (c y)) =
      mfderiv I 𝓘(ℝ, E) c y (W y) :=
    mpullbackWithin_extChartAt_symm_eq_mfderiv W ht
  have hcsymm_diff : MDifferentiableAt 𝓘(ℝ, E) I c.symm z₀ :=
    hc_symm.mdifferentiableAt (by norm_num)
  have hg_diff : MDifferentiableAt I I (φ (-t)) x :=
    (TauCeti.contMDiff_globalFlow_apply hc one_le_two hS (-t) x).mdifferentiableAt (by norm_num)
  have hc_diff : MDifferentiableAt I 𝓘(ℝ, E) c y :=
    mdifferentiableAt_extChartAt (by simpa [c, extChartAt_source] using ht)
  have h12 : MDiffAt (c ∘ φ (-t)) (c.symm z₀) := by
    rw [extChartAt_to_inv x]
    exact hc_diff.comp x hg_diff
  have hderiv_F : ∀ v : E, fderiv ℝ (fun z ↦ c (φ (-t) (c.symm z))) z₀ v =
      tangentSpaceCastModel 𝓘(ℝ, E) (c y) (mfderiv I 𝓘(ℝ, E) c y
        (mfderiv I I (φ (-t)) x ((tangentSpaceCastModel I x).symm v))) := by
    intro v
    have hm : fderiv ℝ (fun z ↦ c (φ (-t) (c.symm z))) z₀ =
        (mfderiv I 𝓘(ℝ, E) (c ∘ φ (-t)) (c.symm z₀)).comp (mfderiv 𝓘(ℝ, E) I c.symm z₀) := by
      have hcomp : fderiv ℝ (fun z ↦ c (φ (-t) (c.symm z))) z₀ =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((c ∘ φ (-t)) ∘ c.symm) z₀ :=
        (mfderiv_eq_fderiv (f := fun z ↦ c (φ (-t) (c.symm z))) (x := z₀)).symm
      rw [hcomp, mfderiv_comp z₀ h12 hcsymm_diff]
    have hmem : z₀ ∈ Set.range I := by
      dsimp only [z₀, c]
      exact ⟨chartAt H x x, rfl⟩
    have hc_id : tangentSpaceCastModel I (c.symm z₀) (mfderiv 𝓘(ℝ, E) I c.symm z₀ v) = v := by
      have h1 : mfderiv 𝓘(ℝ, E) I c.symm z₀ = mfderiv[Set.range I] c.symm z₀ :=
        (mfderivWithin_eq_mfderiv
          (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (I.uniqueDiffOn z₀ hmem))
          hcsymm_diff).symm
      rw [h1]
      change tangentSpaceCastModel I ((extChartAt I x).symm (extChartAt I x x))
        (mfderiv[Set.range I] (extChartAt I x).symm (extChartAt I x x) v) = v
      rw [mfderivWithin_range_extChartAt_symm]
      rfl
    have hcast : ∀ {a b : M} (hab : a = b) (f : M → E) (u : TangentSpace I a)
        (w : TangentSpace I b), tangentSpaceCastModel I a u = tangentSpaceCastModel I b w →
        tangentSpaceCastModel 𝓘(ℝ, E) (f a) (mfderiv I 𝓘(ℝ, E) f a u) =
          tangentSpaceCastModel 𝓘(ℝ, E) (f b) (mfderiv I 𝓘(ℝ, E) f b w) := by
      intro a b hab f u w huw
      subst hab
      rw [(tangentSpaceCastModel I a).injective huw]
    have h3 := hcast (extChartAt_to_inv x) (c ∘ φ (-t))
      (mfderiv 𝓘(ℝ, E) I c.symm z₀ v) ((tangentSpaceCastModel I x).symm v)
      (by rw [hc_id, ContinuousLinearEquiv.apply_symm_apply])
    have hm_comp := mfderiv_comp x hc_diff hg_diff
    refine (congrArg (fun L : E →L[ℝ] E ↦ L v) hm).trans (h3.trans ?_)
    exact congrArg (tangentSpaceCastModel 𝓘(ℝ, E) (c y))
      (congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, E) (c y) ↦
        L ((tangentSpaceCastModel I x).symm v)) hm_comp)
  obtain ⟨e₁, he₁⟩ := isInvertible_mfderiv_extChartAt ht
  obtain ⟨⟨e₂, he₂⟩, he₂_inv⟩ := isInvertible_mfderiv_globalFlow S hS hc t x
  let eF : E ≃L[ℝ] E :=
    (tangentSpaceCastModel I x).symm.trans
      (e₂.trans (e₁.trans (tangentSpaceCastModel 𝓘(ℝ, E) (c y))))
  have heF : (eF : E →L[ℝ] E) = fderiv ℝ (fun z ↦ c (φ (-t) (c.symm z))) z₀ := by
    ext v
    simp only [eF, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply]
    change (tangentSpaceCastModel 𝓘(ℝ, E) (c y))
      ((e₁ : TangentSpace I y →L[ℝ] TangentSpace 𝓘(ℝ, E) (c y))
        ((e₂ : TangentSpace I x →L[ℝ] TangentSpace I y)
          ((tangentSpaceCastModel I x).symm v))) = _
    rw [he₁, he₂]
    exact (hderiv_F v).symm
  have hF_inv : (fderiv ℝ (fun z ↦ c (φ (-t) (c.symm z))) z₀).inverse = eF.symm := by
    rw [← heF]
    exact ContinuousLinearMap.inverse_equiv eF
  rw [VectorField.pullback, hFtz₀, hW'_cy, hF_inv]
  change eF.symm (tangentSpaceCastModel 𝓘(ℝ, E) (c y) ((mfderiv I 𝓘(ℝ, E) c y) (W y))) = _
  simp only [eF, ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hwy : e₁.symm ((mfderiv I 𝓘(ℝ, E) c y) (W y)) = W y := by
    rw [← he₁]
    exact e₁.symm_apply_apply (W y)
  rw [hwy]
  have hL₂ : (e₂.symm (W y) : TangentSpace I x) = mfderiv I I (φ t) y (W y) := by
    have h := congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I x ↦ L (W y))
      (ContinuousLinearMap.inverse_equiv e₂)
    rw [he₂, he₂_inv] at h
    exact h.symm
  rw [hL₂, flowPushforward_apply]
  rfl

private lemma timeFDeriv_flow_chart (x : M) :
    timeFDeriv (fun p : ℝ × E ↦ extChartAt I x
      (TauCeti.globalFlow S (hS.of_le one_le_two) hc (-p.1) ((extChartAt I x).symm p.2))) 0 =ᶠ[𝓝
      (extChartAt I x x)]
      -(fun z ↦ NormedSpace.fromTangentSpace z
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm S (Set.range I) z)) := by
  let hS1 := hS.of_le one_le_two
  let φ := TauCeti.globalFlow S hS1 hc
  let c := extChartAt I x
  let z₀ := c x
  have hc_target_nhds : c.target ∈ 𝓝 z₀ := extChartAt_target_mem_nhds_of_boundaryless x
  have hF : ContDiffAt ℝ (minSmoothness ℝ 2)
      (fun p : ℝ × E ↦ c (φ (-p.1) (c.symm p.2))) (0, z₀) :=
    contDiffAt_flow_chart S hS hc x
  have hFdiff_nhds : ∀ᶠ p : ℝ × E in 𝓝 (0, z₀),
      DifferentiableAt ℝ (fun p : ℝ × E ↦ c (φ (-p.1) (c.symm p.2))) p :=
    ((hF.of_le le_minSmoothness).eventually (by simp)).mono fun p hp ↦
      hp.differentiableAt (by norm_num)
  have hFz_nhds : ∀ᶠ z : E in 𝓝 z₀,
      DifferentiableAt ℝ (fun p : ℝ × E ↦ c (φ (-p.1) (c.symm p.2))) (0, z) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hFdiff_nhds
  filter_upwards [hc_target_nhds, hFz_nhds] with z hz hFz
  have hw : c.symm z ∈ c.source := c.map_target hz
  have hc_at : MDifferentiableAt I 𝓘(ℝ, E) c (φ 0 (c.symm z)) := by
    rw [Flow.map_zero_apply]
    exact mdifferentiableAt_extChartAt (by simpa [c, extChartAt_source] using hw)
  have h0 := TauCeti.isMIntegralCurve_globalFlow hS1 hc (c.symm z) 0
  have hpos : HasDerivAt (fun s : ℝ ↦ c (φ s (c.symm z)))
      (mfderiv I 𝓘(ℝ, E) c (c.symm z) (S (c.symm z))) 0 := by
    have hm := TauCeti.Manifold.hasDerivAt_comp_curve hc_at h0
    have h0z : φ 0 (c.symm z) = c.symm z := Flow.map_zero_apply _ _
    rw [mvfderiv_apply_eq_mfderiv_apply] at hm
    have heq_d : mfderiv I 𝓘(ℝ, E) c (φ 0 (c.symm z)) (S (φ 0 (c.symm z))) =
        mfderiv I 𝓘(ℝ, E) c (c.symm z) (S (c.symm z)) := by
      rw [h0z]
    exact hm.congr_deriv (congrArg (tangentSpaceCastModel 𝓘(ℝ, E) (c (c.symm z))) heq_d)
  have hderiv1 : HasDerivAt (fun s : ℝ ↦ c (φ (-s) (c.symm z)))
      (-(mfderiv I 𝓘(ℝ, E) c (c.symm z) (S (c.symm z)))) 0 := by
    have hneg_d : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hpos' : HasDerivAt (fun s : ℝ ↦ c (φ s (c.symm z)))
        (mfderiv I 𝓘(ℝ, E) c (c.symm z) (S (c.symm z))) (-0) := by
      simpa only [neg_zero] using hpos
    exact (HasDerivAt.scomp (0 : ℝ) hpos' hneg_d).congr_deriv (neg_one_smul ℝ _)
  have heq := (hasDerivAt_parameterCurve hFz).unique hderiv1
  have hS'_eq := mpullbackWithin_extChartAt_symm_eq_mfderiv S hw
  rw [c.right_inv hz] at hS'_eq
  exact heq.trans (congrArg Neg.neg hS'_eq.symm)

/-- **Flow differentiation formula at `t = 0`**:
`d/dt|_{t=0} (φ_t)_* W(x) = [W, S](x)`. -/
theorem hasDerivAt_flowPushforward_zero
    {W : Π y : M, TangentSpace I y} {x : M} (hW : MDiffAt (T% W) x) :
    HasDerivAt (fun t ↦ flowPushforward S (hS.of_le one_le_two) hc t W x)
      (VectorField.mlieBracket I W S x) 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := isManifold_minSmoothness_two
  let hS1 := hS.of_le one_le_two
  let φ := TauCeti.globalFlow S hS1 hc
  let c := extChartAt I x
  let z₀ := c x
  have hc_target_nhds : c.target ∈ 𝓝 z₀ := extChartAt_target_mem_nhds_of_boundaryless x
  let F : ℝ × E → E := fun p ↦ c (φ (-p.1) (c.symm p.2))
  let W' : E → E := fun z ↦ NormedSpace.fromTangentSpace z
    (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm W (Set.range I) z)
  let S' : E → E := fun z ↦ NormedSpace.fromTangentSpace z
    (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm S (Set.range I) z)
  have hF : ContDiffAt ℝ (minSmoothness ℝ 2) F (0, z₀) := contDiffAt_flow_chart S hS hc x
  have hF0 : F (0, z₀) = z₀ := by simp [F, φ, c, z₀]
  have hF_slice_nhds : (fun z ↦ F (0, z)) =ᶠ[𝓝 z₀] id := by
    filter_upwards [hc_target_nhds] with z hz
    simp only [F, neg_zero, Flow.map_zero_apply, id_eq]
    exact c.right_inv hz
  have hA0 : spatialFDeriv (𝕜 := ℝ) F z₀ 0 = ContinuousLinearMap.id ℝ E := by
    have hFdiff : DifferentiableAt ℝ F (0, z₀) :=
      (hF.of_le le_minSmoothness).differentiableAt (by norm_num)
    rw [← fderiv_timeSlice hFdiff, hF_slice_nhds.fderiv_eq, fderiv_id]
  have hW' : DifferentiableAt ℝ W' z₀ := by
    have hW0 : DifferentiableWithinAt ℝ
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm W (Set.range I)) (Set.range I) z₀ := by
      simpa only [Set.preimage_univ, Set.univ_inter] using
        (hW.mdifferentiableWithinAt (s := Set.univ))
          |>.differentiableWithinAt_mpullbackWithin_vectorField
    have hW1 : DifferentiableWithinAt ℝ W' (Set.range I) z₀ := hW0
    exact hW1.differentiableAt (range_mem_nhds_extChartAt x)
  have hpar := VectorField.hasDerivAt_parametric_pullback_of_completeSpace hF hF0 hA0 hW'
  have hpull_eq := pullback_flow_chart_eventuallyEq S hS hc W x
  have htime : timeFDeriv F 0 =ᶠ[𝓝 z₀] -S' := timeFDeriv_flow_chart S hS hc x
  have hlie : VectorField.lieBracket ℝ (timeFDeriv F 0) W' z₀ =
      tangentSpaceCastModel I x (VectorField.mlieBracket I W S x) := by
    have h1 : VectorField.lieBracket ℝ (timeFDeriv F 0) W' z₀ =
        VectorField.lieBracket ℝ (-S') W' z₀ := by
      rw [← VectorField.lieBracketWithin_univ, ← VectorField.lieBracketWithin_univ]
      exact (htime.filter_mono nhdsWithin_le_nhds).lieBracketWithin_vectorField_eq
        htime.self_of_nhds EventuallyEq.rfl rfl
    have h2 : VectorField.lieBracket ℝ (-S') W' z₀ = VectorField.lieBracket ℝ W' S' z₀ := by
      rw [VectorField.lieBracket_swap, ← VectorField.lieBracketWithin_univ,
        VectorField.lieBracketWithin_neg_right uniqueDiffWithinAt_univ, neg_neg,
        VectorField.lieBracketWithin_univ]
    exact h1.trans (h2.trans (mlieBracket_eq_lieBracket_chart W S x).symm)
  have hderivE := (hpar.congr_of_eventuallyEq hpull_eq.symm).congr_deriv hlie
  have hderivT := hasDerivAt_clm_comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap hderivE
  rwa [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hderivT

/-- **Flow differentiation formula at any time `t`**:
`d/ds|_{s=t} (φ_s)_* W(x) = (φ_t)_* [W, S](x)`. -/
theorem hasDerivAt_flowPushforward
    {W : Π y : M, TangentSpace I y} {t : ℝ} {x : M}
    (hW : MDiffAt (T% W) (TauCeti.globalFlow S (hS.of_le one_le_two) hc (-t) x)) :
    HasDerivAt (fun s ↦ flowPushforward S (hS.of_le one_le_two) hc s W x)
      (flowPushforward S (hS.of_le one_le_two) hc t (VectorField.mlieBracket I W S) x) t := by
  let hS1 := hS.of_le one_le_two
  let φ := TauCeti.globalFlow S hS1 hc
  let y := φ (-t) x
  let L : TangentSpace I y →L[ℝ] TangentSpace I x := mfderiv I I (φ t) y
  have h0 := hasDerivAt_clm_comp (tangentSpaceCastModel I y).toContinuousLinearMap
    (hasDerivAt_flowPushforward_zero S hS hc hW)
  have h0' : HasDerivAt (fun u ↦ tangentSpaceCastModel I y (flowPushforward S hS1 hc u W y))
      (tangentSpaceCastModel I y (VectorField.mlieBracket I W S y)) (t - t) := by
    rwa [sub_self]
  let LE : E →L[ℝ] E :=
    (tangentSpaceCastModel I x).toContinuousLinearMap.comp
      (L.comp (tangentSpaceCastModel I y).symm.toContinuousLinearMap)
  have hLE_eq : (fun s ↦ tangentSpaceCastModel I x (flowPushforward S hS1 hc s W x)) =ᶠ[𝓝 t]
      fun s ↦ LE (tangentSpaceCastModel I y (flowPushforward S hS1 hc (s - t) W y)) := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hadd : flowPushforward S hS1 hc s W x =
        flowPushforward S hS1 hc t (flowPushforward S hS1 hc (s - t) W) x := by
      rw [← flowPushforward_add_time, add_sub_cancel]
    simp only [LE, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [hadd, flowPushforward_apply]
    rfl
  have hLE := (hasDerivAt_clm_comp LE (h0'.comp_sub_const t t)).congr_of_eventuallyEq hLE_eq
  have hT := hasDerivAt_clm_comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap hLE
  simp only [LE, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] at hT
  have hT' : HasDerivAt (fun s ↦ flowPushforward S hS1 hc s W x)
      (L (VectorField.mlieBracket I W S y)) t := hT
  exact hT'

/-- **Flow differentiation formula at any time `t`** in Eulerian form:
`d/ds|_{s=t} (φ_s)_* W(x) = [(φ_t)_* W, S](x)`. -/
theorem hasDerivAt_flowPushforward_eq_mlieBracket
    {W : Π y : M, TangentSpace I y} {t : ℝ} {x : M}
    (hW : MDiffAt (T% W) (TauCeti.globalFlow S (hS.of_le one_le_two) hc (-t) x)) :
    HasDerivAt (fun s ↦ flowPushforward S (hS.of_le one_le_two) hc s W x)
      (VectorField.mlieBracket I (flowPushforward S (hS.of_le one_le_two) hc t W) S x) t := by
  rw [← flowPushforward_mlieBracket_self_apply S hS hc t hW]
  exact hasDerivAt_flowPushforward S hS hc hW

end BracketAndDerivative

section TransportIntegral

section DefAndBasic

variable [IsManifold I 1 M]
  (S : Π x : M, TangentSpace I x)
  (hS : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
  (hc : TauCeti.IsCompleteVectorField S)

/-- The transport integral primitive `A_δ W = -∫_0^δ (φ_t)_* W dt`, defined via the Bochner
interval integral in the tangent space (identified via the model/canonical trivialization). -/
noncomputable def flowTransportIntegral
    (δ : ℝ) (W : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  -((tangentSpaceCastModel I x).symm
    (∫ t in (0 : ℝ)..δ, tangentSpaceCastModel I x (flowPushforward S hS hc t W x)))

include hS hc

/-- Function-level unfolding of `flowTransportIntegral`. -/
theorem flowTransportIntegral_def (δ : ℝ) (W : Π x : M, TangentSpace I x) :
    flowTransportIntegral S hS hc δ W = fun x ↦
      -((tangentSpaceCastModel I x).symm
        (∫ t in (0 : ℝ)..δ, tangentSpaceCastModel I x (flowPushforward S hS hc t W x))) := by
  funext x
  rw [flowTransportIntegral]

/-- Pointwise evaluation formula for `flowTransportIntegral`. -/
@[simp, grind =]
theorem flowTransportIntegral_apply (δ : ℝ) (W : Π x : M, TangentSpace I x) (x : M) :
    flowTransportIntegral S hS hc δ W x =
      -((tangentSpaceCastModel I x).symm
        (∫ t in (0 : ℝ)..δ, tangentSpaceCastModel I x (flowPushforward S hS hc t W x))) := by
  rw [flowTransportIntegral]

/-- Coordinate independence of `flowTransportIntegral`: any continuous linear equivalence from
`TangentSpace I x` to a Banach space `F` commutes with the integral defining `A_δ W`. -/
theorem continuousLinearEquiv_flowTransportIntegral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : M} (L : TangentSpace I x ≃L[ℝ] F) (δ : ℝ) (W : Π y : M, TangentSpace I y) :
    L (flowTransportIntegral S hS hc δ W x) =
      -∫ t in (0 : ℝ)..δ, L (flowPushforward S hS hc t W x) := by
  let T : E ≃L[ℝ] F := (tangentSpaceCastModel I x).symm.trans L
  rw [flowTransportIntegral_apply, map_neg]
  change -(T (∫ t in (0 : ℝ)..δ, tangentSpaceCastModel I x (flowPushforward S hS hc t W x))) = _
  rw [← T.intervalIntegral_comp_comm]
  rfl

/-- Local-trivialization formula for `flowTransportIntegral`: in the canonical tangent-bundle
trivialization at `x₀`, `(A_δ W)(x)` is the negative interval integral of the coordinate
expression of `(φ_t)_* W(x)`. -/
theorem trivializationAt_snd_flowTransportIntegral
    {x₀ x : M} (hx : x ∈ (chartAt H x₀).source) (δ : ℝ) (W : Π y : M, TangentSpace I y) :
    (trivializationAt E (TangentSpace I) x₀ ⟨x, flowTransportIntegral S hS hc δ W x⟩).2 =
      -∫ t in (0 : ℝ)..δ,
        (trivializationAt E (TangentSpace I) x₀ ⟨x, flowPushforward S hS hc t W x⟩).2 := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  let L := (trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x hx'
  have hL : ∀ v : TangentSpace I x, L v = (trivializationAt E (TangentSpace I) x₀ ⟨x, v⟩).2 := by
    intro v
    dsimp only [L]
    change ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x hx' :
        TangentSpace I x →L[ℝ] E) v = _
    rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq']
    exact (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt_apply_of_mem
      (R := ℝ) hx' v
  have heq := continuousLinearEquiv_flowTransportIntegral S hS hc L δ W
  rwa [hL, show (fun t ↦ L (flowPushforward S hS hc t W x)) =
    fun t ↦ (trivializationAt E (TangentSpace I) x₀ ⟨x, flowPushforward S hS hc t W x⟩).2 from
      funext fun t ↦ hL _] at heq

/-- Support-vanishing helper: if `(P_t W)(x) = 0` for all `t ∈ Set.uIcc 0 δ`, then
`(A_δ W)(x) = 0`. -/
theorem flowTransportIntegral_eq_zero_of_forall_flowPushforward_eq_zero
    {δ : ℝ} {W : Π y : M, TangentSpace I y} {x : M}
    (h : ∀ t ∈ Set.uIcc 0 δ, flowPushforward S hS hc t W x = 0) :
    flowTransportIntegral S hS hc δ W x = 0 := by
  rw [flowTransportIntegral_apply]
  have hint :
      ∫ t in (0 : ℝ)..δ, tangentSpaceCastModel I x (flowPushforward S hS hc t W x) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [h t ht, map_zero]
  rw [hint, map_zero, neg_zero]

/-- Support-vanishing helper: if `W (φ_{-t} x) = 0` for all `t ∈ Set.uIcc 0 δ`, then
`(A_δ W)(x) = 0`. -/
theorem flowTransportIntegral_eq_zero_of_forall_eq_zero
    {δ : ℝ} {W : Π y : M, TangentSpace I y} {x : M}
    (h : ∀ t ∈ Set.uIcc 0 δ, W (TauCeti.globalFlow S hS hc (-t) x) = 0) :
    flowTransportIntegral S hS hc δ W x = 0 :=
  flowTransportIntegral_eq_zero_of_forall_flowPushforward_eq_zero S hS hc fun t ht ↦
    flowPushforward_eq_zero_of_apply_eq_zero S hS hc (h t ht)

/-- At `δ = 0`, the transport integral vanishes. -/
@[simp]
theorem flowTransportIntegral_zero_time (W : Π x : M, TangentSpace I x) :
    flowTransportIntegral S hS hc 0 W = 0 := by
  ext x
  rw [flowTransportIntegral_apply, intervalIntegral.integral_same, map_zero, neg_zero,
    Pi.zero_apply]

/-- Transport integral of the zero vector field is zero. -/
@[simp]
theorem flowTransportIntegral_zero_vf (δ : ℝ) : flowTransportIntegral S hS hc δ 0 = 0 := by
  ext x
  exact flowTransportIntegral_eq_zero_of_forall_eq_zero S hS hc fun _ _ ↦ rfl

/-- Negation of `flowTransportIntegral` in the vector field. -/
@[simp]
theorem flowTransportIntegral_neg (δ : ℝ) (W : Π x : M, TangentSpace I x) :
    flowTransportIntegral S hS hc δ (-W) = -flowTransportIntegral S hS hc δ W := by
  ext x
  simp only [flowTransportIntegral_apply, flowPushforward_neg, Pi.neg_apply, map_neg,
    intervalIntegral.integral_neg, neg_neg]

/-- Real scalar homogeneity of `flowTransportIntegral` in the vector field. -/
@[simp]
theorem flowTransportIntegral_smul (δ c : ℝ) (W : Π x : M, TangentSpace I x) :
    flowTransportIntegral S hS hc δ (c • W) = c • flowTransportIntegral S hS hc δ W := by
  ext x
  simp only [flowTransportIntegral_apply, flowPushforward_smul, Pi.smul_apply, map_smul,
    intervalIntegral.integral_smul, smul_neg]

private theorem intervalIntegrable_flowPushforward_coord
    {W : Π y : M, TangentSpace I y} (hW : Continuous (fun y ↦ (⟨y, W y⟩ : TangentBundle I M)))
    (a b : ℝ) (x : M) :
    IntervalIntegrable
      (fun t ↦ tangentSpaceCastModel I x (flowPushforward S hS hc t W x)) volume a b := by
  have hW0 : ContMDiff I I.tangent (0 : ℕ∞) (fun y ↦ (⟨y, W y⟩ : TangentBundle I M)) :=
    contMDiff_zero_iff.2 hW
  have hP := contMDiff_flowPushforward_of_le (m := 0) (n := 1) le_rfl (by norm_num) S hS hc hW0
  have hcurve : Continuous (fun t : ℝ ↦
      (⟨x, flowPushforward S hS hc t W x⟩ : TangentBundle I M)) :=
    hP.continuous.comp (continuous_id.prodMk continuous_const)
  let e := trivializationAt E (TangentSpace I) x
  have he_src : ∀ t : ℝ, (⟨x, flowPushforward S hS hc t W x⟩ : TangentBundle I M) ∈ e.source :=
    fun _ ↦ e.mem_source.2 (FiberBundle.mem_baseSet_trivializationAt' x)
  have hcoord : Continuous (fun t : ℝ ↦ (e ⟨x, flowPushforward S hS hc t W x⟩).2) := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    have he_cont : ContinuousAt (fun p : TangentBundle I M ↦ (e p).2)
        (⟨x, flowPushforward S hS hc t W x⟩ : TangentBundle I M) :=
      continuousAt_snd.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds (he_src t)))
    exact ContinuousAt.comp
      (g := fun p : TangentBundle I M ↦ (e p).2)
      (f := fun s : ℝ ↦ (⟨x, flowPushforward S hS hc s W x⟩ : TangentBundle I M))
      he_cont hcurve.continuousAt
  have hEq : (fun t ↦ tangentSpaceCastModel I x (flowPushforward S hS hc t W x)) =
      fun t ↦ (e ⟨x, flowPushforward S hS hc t W x⟩).2 := by
    funext t
    rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt' x),
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H x)]
    exact ((tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x)
      (flowPushforward S hS hc t W x)).symm
  rw [hEq]
  exact hcoord.intervalIntegrable a b

/-- Additivity of `flowTransportIntegral` in continuous vector fields. -/
theorem flowTransportIntegral_add (δ : ℝ)
    {Y Z : Π x : M, TangentSpace I x}
    (hY : Continuous (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)))
    (hZ : Continuous (fun y ↦ (⟨y, Z y⟩ : TangentBundle I M))) :
    flowTransportIntegral S hS hc δ (Y + Z) =
      flowTransportIntegral S hS hc δ Y + flowTransportIntegral S hS hc δ Z := by
  ext x
  simp only [flowTransportIntegral_apply, flowPushforward_add, Pi.add_apply, map_add]
  rw [intervalIntegral.integral_add
    (intervalIntegrable_flowPushforward_coord S hS hc hY 0 δ x)
    (intervalIntegrable_flowPushforward_coord S hS hc hZ 0 δ x),
    map_add, neg_add]

/-- Subtraction of `flowTransportIntegral` in continuous vector fields. -/
theorem flowTransportIntegral_sub (δ : ℝ)
    {Y Z : Π x : M, TangentSpace I x}
    (hY : Continuous (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)))
    (hZ : Continuous (fun y ↦ (⟨y, Z y⟩ : TangentBundle I M))) :
    flowTransportIntegral S hS hc δ (Y - Z) =
      flowTransportIntegral S hS hc δ Y - flowTransportIntegral S hS hc δ Z := by
  have hZ0 : CMDiff 0 (T% Z) := contMDiff_zero_iff.2 hZ
  have hZneg : Continuous (fun y ↦ (⟨y, (-Z) y⟩ : TangentBundle I M)) :=
    (ContMDiff.neg_section hZ0).continuous
  rw [sub_eq_add_neg, flowTransportIntegral_add S hS hc δ hY hZneg,
    flowTransportIntegral_neg, ← sub_eq_add_neg]

end DefAndBasic

section TransportRegularity

private lemma contDiffOn_trivializationAt_flowPushforward
    {m n : ℕ∞} (hn : 1 ≤ n) (hmn : m + 1 ≤ n) [IsManifold I 1 M] [IsManifold I n M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent n (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    {W : Π x : M, TangentSpace I x}
    (hW : ContMDiff I I.tangent m (fun y ↦ (⟨y, W y⟩ : TangentBundle I M)))
    (x₀ : M) :
    ContDiffOn ℝ m
      (Function.uncurry fun (z : E) (t : ℝ) ↦
        (trivializationAt E (TangentSpace I) x₀
          ⟨(extChartAt I x₀).symm z,
            flowPushforward S (hS.of_le (by exact_mod_cast hn)) hc t W
              ((extChartAt I x₀).symm z)⟩).2)
      (interior (extChartAt I x₀).target ×ˢ Set.univ) := by
  have hmn' : ((m : ℕ∞ω) + 1) ≤ (n : ℕ∞ω) := by exact_mod_cast hmn
  have : IsManifold I ((m : ℕ∞ω) + 1) M := IsManifold.of_le hmn'
  have : ContMDiffVectorBundle m E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let c := extChartAt I x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let u := interior c.target
  have hP := contMDiff_flowPushforward_of_le hn hmn S hS hc hW
  have hm_le : (m : ℕ∞ω) ≤ (n : ℕ∞ω) := by
    have : m ≤ n := le_self_add.trans hmn
    exact_mod_cast this
  have hcsymm : ContMDiffOn 𝓘(ℝ, E) I m c.symm u :=
    ((contMDiffOn_extChartAt_symm x₀).mono interior_subset).of_le hm_le
  have hcomp : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I.tangent m
      (fun p : E × ℝ ↦
        (⟨c.symm p.1, flowPushforward S (hS.of_le (by exact_mod_cast hn)) hc p.2 W
          (c.symm p.1)⟩ : TangentBundle I M))
      (u ×ˢ Set.univ) := by
    have hmap : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) m
        (fun p : E × ℝ ↦ (p.2, c.symm p.1)) (u ×ˢ Set.univ) :=
      contMDiff_snd.contMDiffOn.prodMk (hcsymm.comp contMDiff_fst.contMDiffOn fun _ hp ↦ hp.1)
    exact hP.comp_contMDiffOn hmap
  have hmem : MapsTo
      (fun p : E × ℝ ↦
        (⟨c.symm p.1, flowPushforward S (hS.of_le (by exact_mod_cast hn)) hc p.2 W
          (c.symm p.1)⟩ : TangentBundle I M))
      (u ×ˢ Set.univ) e.source := by
    intro p hp
    rw [TangentBundle.trivializationAt_source]
    change c.symm p.1 ∈ (chartAt H x₀).source
    rw [← extChartAt_source I]
    exact c.map_target (interior_subset hp.1)
  have htriv : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) m
      (Function.uncurry fun (z : E) (t : ℝ) ↦
        (e ⟨c.symm z, flowPushforward S (hS.of_le (by exact_mod_cast hn)) hc t W
          (c.symm z)⟩).2)
      (u ×ˢ Set.univ) :=
    ((e.contMDiffOn_iff hmem).1 hcomp).2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn] at htriv
  exact htriv

/-- **Regularity of `flowTransportIntegral`**, general `C^m` version: if `S` is `C^n` (`1 ≤ n`,
`m + 1 ≤ n`) and `W` is `C^m`, then `A_δ W` is `C^m`. -/
theorem contMDiff_flowTransportIntegral_of_le
    {m n : ℕ∞} (hn : 1 ≤ n) (hmn : m + 1 ≤ n) [IsManifold I 1 M] [IsManifold I n M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent n (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S) (δ : ℝ)
    {W : Π x : M, TangentSpace I x}
    (hW : ContMDiff I I.tangent m (fun y ↦ (⟨y, W y⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent m
      (fun x ↦
        (⟨x, flowTransportIntegral S (hS.of_le (by exact_mod_cast hn)) hc δ W x⟩ :
          TangentBundle I M)) := by
  intro x₀
  let c := extChartAt I x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let u := interior c.target
  have hu : IsOpen u := isOpen_interior
  have hz₀ : c x₀ ∈ u := I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  let f : E → ℝ → E := fun z t ↦
    (e ⟨c.symm z, flowPushforward S (hS.of_le (by exact_mod_cast hn)) hc t W (c.symm z)⟩).2
  have hf : ContDiffOn ℝ m f.uncurry (u ×ˢ [[(0 : ℝ), δ]]) :=
    (contDiffOn_trivializationAt_flowPushforward hn hmn S hS hc hW x₀).mono
      (Set.prod_mono_right (Set.subset_univ _))
  have hint : ContDiffOn ℝ m (fun z ↦ -∫ t in (0 : ℝ)..δ, f z t) u :=
    (hf.parametric_intervalIntegral hu).neg
  have hcoord : ContMDiffAt I 𝓘(ℝ, E) m
      (fun x ↦ (e ⟨x, flowTransportIntegral S (hS.of_le (by exact_mod_cast hn)) hc δ W x⟩).2)
      x₀ := by
    have hdiff_at : ContDiffAt ℝ m (fun z ↦ -∫ t in (0 : ℝ)..δ, f z t) (c x₀) :=
      hint.contDiffAt (hu.mem_nhds hz₀)
    have heq_chart : (fun z ↦ (e ⟨c.symm z, flowTransportIntegral S
        (hS.of_le (by exact_mod_cast hn)) hc δ W (c.symm z)⟩).2) =ᶠ[𝓝 (c x₀)]
        fun z ↦ -∫ t in (0 : ℝ)..δ, f z t := by
      filter_upwards [hu.mem_nhds hz₀] with z hz
      have hmem : c.symm z ∈ (chartAt H x₀).source := by
        rw [← extChartAt_source I]
        exact c.map_target (interior_subset hz)
      exact trivializationAt_snd_flowTransportIntegral S (hS.of_le (by exact_mod_cast hn)) hc
        hmem δ W
    have hflat : ContDiffWithinAt ℝ m
        (fun z ↦ (e ⟨c.symm z,
          flowTransportIntegral S (hS.of_le (by exact_mod_cast hn)) hc δ W (c.symm z)⟩).2)
        (Set.range I) (c x₀) :=
      (hdiff_at.congr_of_eventuallyEq heq_chart).contDiffWithinAt
    exact contMDiffAt_iff_source.2 (contMDiffWithinAt_iff_contDiffWithinAt.2 hflat)
  exact contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, hcoord⟩

/-- **Smoothness of `flowTransportIntegral`**: if `S` and `W` are `C^∞`, then `A_δ W` is `C^∞`. -/
theorem contMDiff_flowTransportIntegral [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S) (δ : ℝ)
    {W : Π x : M, TangentSpace I x}
    (hW : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, W y⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent ∞
      (fun x ↦
        (⟨x, flowTransportIntegral S (hS.of_le (by simp)) hc δ W x⟩ : TangentBundle I M)) :=
  contMDiff_flowTransportIntegral_of_le (m := ⊤) (n := ⊤) le_top (by simp) S hS hc δ hW

end TransportRegularity

section TransportBracket

variable [IsManifold I 2 M]
  (S : Π x : M, TangentSpace I x)
  (hS : ContMDiff I I.tangent 2 (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
  (hc : TauCeti.IsCompleteVectorField S)

include hS hc

private lemma mpullbackWithin_flowTransportIntegral_chart
    (δ : ℝ) (W : Π x : M, TangentSpace I x) (x : M) :
    (fun z ↦ NormedSpace.fromTangentSpace z
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
        (flowTransportIntegral S (hS.of_le one_le_two) hc δ W) (Set.range I) z)) =ᶠ[𝓝
      (extChartAt I x x)]
      fun z ↦ -∫ t in (0 : ℝ)..δ,
        (trivializationAt E (TangentSpace I) x
          ⟨(extChartAt I x).symm z,
            flowPushforward S (hS.of_le one_le_two) hc t W ((extChartAt I x).symm z)⟩).2 := by
  let c := extChartAt I x
  filter_upwards [isOpen_interior.mem_nhds
    (I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)] with z hz
  have hmem : c.symm z ∈ c.source := c.map_target (interior_subset hz)
  have hmem' : c.symm z ∈ (chartAt H x).source := by simpa [c, extChartAt_source] using hmem
  have hmp := VectorField.mpullbackWithin_extChartAt_symm_apply
    (flowTransportIntegral S (hS.of_le one_le_two) hc δ W) hmem
  rw [c.right_inv (interior_subset hz)] at hmp
  change (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm
    (flowTransportIntegral S (hS.of_le one_le_two) hc δ W) (Set.range I) z : E) = _
  rw [hmp]
  exact trivializationAt_snd_flowTransportIntegral S (hS.of_le one_le_two) hc hmem' δ W

private lemma mpullbackWithin_flowPushforward_chart
    (t : ℝ) (W : Π x : M, TangentSpace I x) (x : M) :
    (fun z ↦ (trivializationAt E (TangentSpace I) x ⟨(extChartAt I x).symm z,
      flowPushforward S (hS.of_le one_le_two) hc t W ((extChartAt I x).symm z)⟩).2) =ᶠ[𝓝
      (extChartAt I x x)]
      fun z ↦ NormedSpace.fromTangentSpace z
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
          (flowPushforward S (hS.of_le one_le_two) hc t W) (Set.range I) z) := by
  filter_upwards [isOpen_interior.mem_nhds
    (I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)] with z hz
  have hmem : (extChartAt I x).symm z ∈ (extChartAt I x).source :=
    (extChartAt I x).map_target (interior_subset hz)
  have hmp := VectorField.mpullbackWithin_extChartAt_symm_apply
    (flowPushforward S (hS.of_le one_le_two) hc t W) hmem
  rw [(extChartAt I x).right_inv (interior_subset hz)] at hmp
  exact hmp.symm

private lemma lieBracket_flowPushforward_chart_eq (t : ℝ) (W : Π x : M, TangentSpace I x) (x : M) :
    fderiv ℝ (fun z ↦ NormedSpace.fromTangentSpace z
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm S (Set.range I) z))
        (extChartAt I x x)
        ((trivializationAt E (TangentSpace I) x ⟨(extChartAt I x).symm (extChartAt I x x),
          flowPushforward S (hS.of_le one_le_two) hc t W
            ((extChartAt I x).symm (extChartAt I x x))⟩).2) -
      fderiv ℝ (fun z ↦
        (trivializationAt E (TangentSpace I) x ⟨(extChartAt I x).symm z,
          flowPushforward S (hS.of_le one_le_two) hc t W ((extChartAt I x).symm z)⟩).2)
        (extChartAt I x x)
        (NormedSpace.fromTangentSpace (extChartAt I x x)
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm S (Set.range I)
            (extChartAt I x x))) =
      tangentSpaceCastModel I x
        (VectorField.mlieBracket I (flowPushforward S (hS.of_le one_le_two) hc t W) S x) := by
  have hslice := mpullbackWithin_flowPushforward_chart S hS hc t W x
  have h1 : (trivializationAt E (TangentSpace I) x ⟨(extChartAt I x).symm (extChartAt I x x),
      flowPushforward S (hS.of_le one_le_two) hc t W
        ((extChartAt I x).symm (extChartAt I x x))⟩).2 =
      NormedSpace.fromTangentSpace (extChartAt I x x)
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
          (flowPushforward S (hS.of_le one_le_two) hc t W) (Set.range I) (extChartAt I x x)) :=
    hslice.self_of_nhds
  rw [h1, hslice.fderiv_eq]
  exact (mlieBracket_eq_lieBracket_chart (flowPushforward S (hS.of_le one_le_two) hc t W) S x).symm

omit [T2Space M] [BoundarylessManifold I M] hS hc in
private lemma lieBracket_neg_intervalIntegral {A' S' : E → E} {g : E → ℝ → E}
    {u : Set E} {z₀ : E} {δ : ℝ} (hu : IsOpen u) (hz₀ : z₀ ∈ u)
    (hg : ContDiffOn ℝ 1 g.uncurry (u ×ˢ [[(0 : ℝ), δ]]))
    (hA' : A' =ᶠ[𝓝 z₀] fun z ↦ -∫ t in (0 : ℝ)..δ, g z t) :
    VectorField.lieBracket ℝ A' S' z₀ =
      -∫ t in (0 : ℝ)..δ,
        (fderiv ℝ S' z₀ (g z₀ t) - fderiv ℝ (fun z ↦ g z t) z₀ (S' z₀)) := by
  have hg_cont : ContinuousOn (fun t ↦ g z₀ t) [[(0 : ℝ), δ]] :=
    hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ ⟨hz₀, ht⟩
  have hfd_cont : ContinuousOn (fun p : E × ℝ ↦ fderiv ℝ (fun y ↦ g y p.2) p.1)
      (u ×ˢ [[(0 : ℝ), δ]]) :=
    (hg.fderiv_left hu (n := 0)).continuousOn
  have hfd_int : IntervalIntegrable (fun t ↦ fderiv ℝ (fun z ↦ g z t) z₀) volume 0 δ :=
    (hfd_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ ⟨hz₀, ht⟩).intervalIntegrable
  have hA'_deriv : HasFDerivAt (fun z ↦ -∫ t in (0 : ℝ)..δ, g z t)
      (-∫ t in (0 : ℝ)..δ, fderiv ℝ (fun z ↦ g z t) z₀) z₀ :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (hu.mem_nhds hz₀) hg).neg
  have hA'_fderiv : fderiv ℝ A' z₀ = -∫ t in (0 : ℝ)..δ, fderiv ℝ (fun z ↦ g z t) z₀ := by
    rw [hA'.fderiv_eq, hA'_deriv.fderiv]
  have hterm1 : fderiv ℝ S' z₀ (A' z₀) = -∫ t in (0 : ℝ)..δ, fderiv ℝ S' z₀ (g z₀ t) := by
    rw [hA'.self_of_nhds, map_neg,
      ← (fderiv ℝ S' z₀).intervalIntegral_comp_comm hg_cont.intervalIntegrable]
  have hterm2 : fderiv ℝ A' z₀ (S' z₀) =
      -∫ t in (0 : ℝ)..δ, fderiv ℝ (fun z ↦ g z t) z₀ (S' z₀) := by
    rw [hA'_fderiv, neg_apply]
    change -((ContinuousLinearMap.apply ℝ E (S' z₀))
      (∫ t in (0 : ℝ)..δ, fderiv ℝ (fun z ↦ g z t) z₀)) = _
    rw [← (ContinuousLinearMap.apply ℝ E (S' z₀)).intervalIntegral_comp_comm hfd_int]
    rfl
  have hI1 : IntervalIntegrable (fun t ↦ fderiv ℝ S' z₀ (g z₀ t)) volume 0 δ :=
    ((fderiv ℝ S' z₀).continuous.comp_continuousOn hg_cont).intervalIntegrable
  have hI2 : IntervalIntegrable (fun t ↦ fderiv ℝ (fun z ↦ g z t) z₀ (S' z₀)) volume 0 δ :=
    ((ContinuousLinearMap.apply ℝ E (S' z₀)).continuous.comp_continuousOn
      (hfd_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ ht ↦ ⟨hz₀, ht⟩)).intervalIntegrable
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [hterm1, hterm2, neg_sub_neg, ← neg_sub, ← intervalIntegral.integral_sub hI1 hI2]

private lemma lieBracket_flowTransportIntegral_chart (δ : ℝ)
    {W : Π x : M, TangentSpace I x}
    (hW : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, W y⟩ : TangentBundle I M))) (x : M) :
    VectorField.lieBracket ℝ
      (fun z ↦ NormedSpace.fromTangentSpace z
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
          (flowTransportIntegral S (hS.of_le one_le_two) hc δ W) (Set.range I) z))
      (fun z ↦ NormedSpace.fromTangentSpace z
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm S (Set.range I) z))
      (extChartAt I x x) =
      -∫ t in (0 : ℝ)..δ, tangentSpaceCastModel I x
        (VectorField.mlieBracket I (flowPushforward S (hS.of_le one_le_two) hc t W) S x) := by
  let g : E → ℝ → E := fun z t ↦
    (trivializationAt E (TangentSpace I) x ⟨(extChartAt I x).symm z,
      flowPushforward S (hS.of_le one_le_two) hc t W ((extChartAt I x).symm z)⟩).2
  have hg : ContDiffOn ℝ 1 g.uncurry (interior (extChartAt I x).target ×ˢ [[(0 : ℝ), δ]]) :=
    (contDiffOn_trivializationAt_flowPushforward (m := 1) (n := 2) one_le_two le_rfl
      S hS hc hW x).mono (Set.prod_mono_right (Set.subset_univ _))
  have hz₀ : extChartAt I x x ∈ interior (extChartAt I x).target :=
    I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  have h1 := lieBracket_neg_intervalIntegral
    (S' := fun z ↦ NormedSpace.fromTangentSpace z
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm S (Set.range I) z))
    isOpen_interior hz₀ hg (mpullbackWithin_flowTransportIntegral_chart S hS hc δ W x)
  rw [h1]
  refine congrArg Neg.neg (intervalIntegral.integral_congr fun t _ ↦ ?_)
  exact lieBracket_flowPushforward_chart_eq S hS hc t W x

/-- **Transport bracket identity**, pointwise form: `[A_δ W, S] x = W x - P_δ W x`. -/
theorem mlieBracket_flowTransportIntegral_apply (δ : ℝ)
    {W : Π x : M, TangentSpace I x}
    (hW : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, W y⟩ : TangentBundle I M))) (x : M) :
    VectorField.mlieBracket I
        (flowTransportIntegral S (hS.of_le one_le_two) hc δ W) S x =
      W x - flowPushforward S (hS.of_le one_le_two) hc δ W x := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  let hS1 := hS.of_le one_le_two
  have h_eq_lie := mlieBracket_eq_lieBracket_chart
    (flowTransportIntegral S hS1 hc δ W) S x
  have hlie_int := lieBracket_flowTransportIntegral_chart S hS hc δ hW x
  have hderiv_curve : ∀ t ∈ [[(0 : ℝ), δ]],
      HasDerivAt (fun s ↦ tangentSpaceCastModel I x (flowPushforward S hS1 hc s W x))
        (tangentSpaceCastModel I x (VectorField.mlieBracket I (flowPushforward S hS1 hc t W) S x))
        t := by
    intro t _
    have hW_at : MDiffAt (T% W) (TauCeti.globalFlow S hS1 hc (-t) x) :=
      hW.mdifferentiable one_ne_zero _
    exact hasDerivAt_clm_comp (tangentSpaceCastModel I x).toContinuousLinearMap
      (hasDerivAt_flowPushforward_eq_mlieBracket S hS hc hW_at)
  have hcont_deriv : IntervalIntegrable (fun t ↦
      tangentSpaceCastModel I x (VectorField.mlieBracket I (flowPushforward S hS1 hc t W) S x))
      volume 0 δ := by
    have hbr_cont :
        Continuous (fun y : M ↦ (⟨y, VectorField.mlieBracket I W S y⟩ : TangentBundle I M)) := by
      have : IsManifold I ((1 : ℕ∞) + 1 : ℕ∞ω) M := by
        change IsManifold I 2 M
        infer_instance
      have hbr : ContMDiff I I.tangent (0 : ℕ∞) (T% (VectorField.mlieBracket I W S)) :=
        ContDiff.mlieBracket_vectorField (m := (0 : ℕ∞)) (n := (1 : ℕ∞))
          hW (hS.of_le (by norm_num)) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
      exact hbr.continuous
    have h_eq_flow : ∀ t : ℝ,
        tangentSpaceCastModel I x (VectorField.mlieBracket I (flowPushforward S hS1 hc t W) S x) =
          tangentSpaceCastModel I x
            (flowPushforward S hS1 hc t (VectorField.mlieBracket I W S) x) :=
      fun t ↦ congrArg (tangentSpaceCastModel I x)
        (flowPushforward_mlieBracket_self_apply S hS hc t
          (hW.mdifferentiable one_ne_zero _)).symm
    simp_rw [h_eq_flow]
    exact intervalIntegrable_flowPushforward_coord S hS1 hc hbr_cont 0 δ x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_curve hcont_deriv
  have hfinal : tangentSpaceCastModel I x
      (VectorField.mlieBracket I (flowTransportIntegral S hS1 hc δ W) S x) =
      tangentSpaceCastModel I x (W x - flowPushforward S hS1 hc δ W x) := by
    rw [h_eq_lie, hlie_int, hftc, flowPushforward_zero, neg_sub, map_sub]
  exact (tangentSpaceCastModel I x).injective hfinal

/-- **Transport bracket identity**: `[A_δ W, S] = W - P_δ W`. -/
theorem mlieBracket_flowTransportIntegral (δ : ℝ)
    {W : Π x : M, TangentSpace I x}
    (hW : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, W y⟩ : TangentBundle I M))) :
    VectorField.mlieBracket I
        (flowTransportIntegral S (hS.of_le one_le_two) hc δ W) S =
      fun x ↦ W x - flowPushforward S (hS.of_le one_le_two) hc δ W x := by
  ext x
  exact mlieBracket_flowTransportIntegral_apply S hS hc δ hW x

end TransportBracket

end TransportIntegral

end FlowPushforward

end VectorField

end Papers.arxiv_2609_05958
