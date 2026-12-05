module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20935.Defs
public import Papers.arxiv_2603_20935.BCHDefs
public import Papers.arxiv_2603_20935.DynkinUniversal
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Geometry.ScatteringDiagram.TruncatedEnveloping
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Data.Finsupp.SMul
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Lie.Rat
import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Truncated Jet Algebras, Smooth Germs, and Pullback Composition

Algebraic jet-series rings (`TruncSeries`), `C^∞` function and vector-field germs (`SmoothFunAt`,
`SmoothVFGermAt`), formal polynomial Lie series (`PolyLie`), directional-derivative jet lifts
(`dirDerivJet`, `exp_dirDerivJet_bchMultiStepLie`), polynomial decomposition of `bchSwitchedVF`
(`bchSwitchedVF_poly_decomp`), and smooth pullback composition (`flowPullbackJet`,
`flowPullbackJet_comp`) supporting Theorem 1 of `arXiv:2603.20935v3`.
-/

public section

namespace Papers.arxiv_2603_20935

open Filter MeasureTheory Set
open scoped Asymptotics ContDiff Topology

noncomputable section

/-! ### 1. Truncated Power-Series Ring `TruncSeries` -/

section AlgebraicJet

private lemma sum_cauchy_left {M : Type*} [AddCommMonoid M] (k : ℕ) (F : ℕ → ℕ → ℕ → M) :
    (∑ m ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (m + 1), F i (m - i) (k - m)) =
      ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p ↦ p.1 + p.2 ≤ k),
        F p.1 p.2 (k - p.1 - p.2) := by
  rw [Finset.sum_sigma']; refine Finset.sum_nbij' (fun x ↦ (x.2, x.1 - x.2))
    (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ hx ↦ ?_)
    (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ ?_) <;>
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at * <;>
    try omega
  · ext <;> simp [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hx.2)]
  · congr 1; omega

private lemma sum_cauchy_right {M : Type*} [AddCommMonoid M] (k : ℕ) (F : ℕ → ℕ → ℕ → M) :
    (∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - i + 1), F i l (k - i - l)) =
      ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p ↦ p.1 + p.2 ≤ k),
        F p.1 p.2 (k - p.1 - p.2) := by
  rw [Finset.sum_sigma']; refine Finset.sum_nbij' (fun x ↦ (x.1, x.2)) (fun p ↦ ⟨p.1, p.2⟩)
    (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at * <;>
    omega

/-- Zero-extended coefficient lookup on `Fin K → A`. -/
def extCoeff {A : Type*} [Zero A] {K : ℕ} (a : Fin K → A) (i : ℕ) : A :=
  if h : i < K then a ⟨i, h⟩ else 0

/-- Definitional expansion of `extCoeff`. -/
theorem extCoeff_def {A : Type*} [Zero A] {K : ℕ} (a : Fin K → A) (i : ℕ) :
    extCoeff a i = if h : i < K then a ⟨i, h⟩ else 0 := by rfl

@[simp] theorem extCoeff_lt {A : Type*} [Zero A] {K : ℕ} (a : Fin K → A) {i : ℕ}
    (h : i < K) : extCoeff a i = a ⟨i, h⟩ := by simp [extCoeff, h]

private lemma extCoeff_add {A : Type*} [AddMonoid A] {K : ℕ} (a b : Fin K → A) (i : ℕ) :
    extCoeff (a + b) i = extCoeff a i + extCoeff b i := by
  by_cases h : i < K <;> simp [extCoeff, h]

/-- Formal truncated power series `A[t]/(t^K)` represented by coefficients `Fin K → A`. -/
@[ext]
structure TruncSeries (A : Type*) (K : ℕ) where
  /-- Degree-`i` coefficient (`i : Fin K`). -/
  coeff : Fin K → A

section TruncSeriesRing
variable {A : Type*} [Ring A] {K : ℕ}

private def tsConst (r : A) : TruncSeries A K := ⟨fun i ↦ if i.1 = 0 then r else 0⟩
private def tsMul (a b : TruncSeries A K) : TruncSeries A K :=
  ⟨fun k ↦ ∑ i ∈ Finset.range (k.1 + 1), extCoeff a.coeff i * extCoeff b.coeff (k.1 - i)⟩

private lemma tsMul_constL (r : A) (a : TruncSeries A K) (k : Fin K) :
    (tsMul (tsConst r) a).coeff k = r * a.coeff k := by
  dsimp only [tsMul, tsConst]; rw [Finset.sum_eq_single 0]
  · simp [extCoeff_lt _ k.pos]
  · intro i _ h0; by_cases h : i < K <;> simp [extCoeff, h, h0]
  · intro h; simp at h

private lemma tsMul_constR (a : TruncSeries A K) (r : A) (k : Fin K) :
    (tsMul a (tsConst r)).coeff k = a.coeff k * r := by
  dsimp only [tsMul, tsConst]; rw [Finset.sum_eq_single k.1]
  · simp [extCoeff_lt _ k.pos]
  · intro i hi _; have := Finset.mem_range.mp hi
    by_cases h : k.1 - i < K <;> simp [extCoeff, h, show k.1 - i ≠ 0 by omega]
  · intro h; simp at h

instance : Zero (TruncSeries A K) := ⟨⟨0⟩⟩
instance : One (TruncSeries A K) := ⟨⟨fun i ↦ if i.1 = 0 then 1 else 0⟩⟩
instance : Add (TruncSeries A K) := ⟨fun a b ↦ ⟨a.coeff + b.coeff⟩⟩
instance : Neg (TruncSeries A K) := ⟨fun a ↦ ⟨-a.coeff⟩⟩
instance : Sub (TruncSeries A K) := ⟨fun a b ↦ ⟨a.coeff - b.coeff⟩⟩
instance : Mul (TruncSeries A K) :=
  ⟨fun a b ↦ ⟨fun k ↦ ∑ i ∈ Finset.range (k.1 + 1),
    extCoeff a.coeff i * extCoeff b.coeff (k.1 - i)⟩⟩

instance : Ring (TruncSeries A K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by exact TruncSeries.ext (add_assoc _ _ _)
  zero_add _ := by exact TruncSeries.ext (zero_add _)
  add_zero _ := by exact TruncSeries.ext (add_zero _)
  neg_add_cancel _ := by exact TruncSeries.ext (neg_add_cancel _)
  add_comm _ _ := by exact TruncSeries.ext (add_comm _ _)
  sub_eq_add_neg _ _ := by exact TruncSeries.ext (sub_eq_add_neg _ _)
  left_distrib a b c := by
    refine TruncSeries.ext <| funext fun k ↦ ?_
    change (tsMul a ⟨b.coeff + c.coeff⟩).coeff k = (tsMul a b).coeff k + (tsMul a c).coeff k
    simp [tsMul, extCoeff_add, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    refine TruncSeries.ext <| funext fun k ↦ ?_
    change (tsMul ⟨a.coeff + b.coeff⟩ c).coeff k = (tsMul a c).coeff k + (tsMul b c).coeff k
    simp [tsMul, extCoeff_add, add_mul, Finset.sum_add_distrib]
  zero_mul a := by
    refine TruncSeries.ext <| funext fun k ↦ ?_
    change (tsMul ⟨0⟩ a).coeff k = 0; dsimp only [tsMul]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases h : i < K <;> simp [extCoeff, h]
  mul_zero a := by
    refine TruncSeries.ext <| funext fun k ↦ ?_
    change (tsMul a ⟨0⟩).coeff k = 0; dsimp only [tsMul]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases h : k.1 - i < K <;> simp [extCoeff, h]
  mul_assoc a b c := by
    refine TruncSeries.ext <| funext fun k ↦ ?_
    let F := fun i j l ↦ extCoeff a.coeff i * (extCoeff b.coeff j * extCoeff c.coeff l)
    have hL : (tsMul (tsMul a b) c).coeff k =
        ∑ m ∈ Finset.range (k.1 + 1), ∑ i ∈ Finset.range (m + 1), F i (m - i) (k.1 - m) := by
      dsimp only [tsMul]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [extCoeff_lt _ (by have := Finset.mem_range.mp hm; omega), Finset.sum_mul]
      simp_rw [mul_assoc]; rfl
    have hR : (tsMul a (tsMul b c)).coeff k = ∑ i ∈ Finset.range (k.1 + 1),
        ∑ l ∈ Finset.range (k.1 - i + 1), F i l (k.1 - i - l) := by
      dsimp only [tsMul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [extCoeff_lt _ (lt_of_le_of_lt (Nat.sub_le _ _) k.isLt), Finset.mul_sum]
    exact (hL.trans (sum_cauchy_left k.1 F)).trans ((sum_cauchy_right k.1 F).symm.trans hR.symm)
  one_mul a := by exact TruncSeries.ext <| funext fun k ↦ (tsMul_constL 1 a k).trans (one_mul _)
  mul_one a := by exact TruncSeries.ext <| funext fun k ↦ (tsMul_constR a 1 k).trans (mul_one _)

/-- Multiplicative identity coefficient of `TruncSeries A K`. -/
theorem ts_one_c (k : Fin K) :
    (1 : TruncSeries A K).coeff k = if k.1 = 0 then 1 else 0 := by rfl
/-- Addition coefficient of `TruncSeries A K`. -/
theorem ts_add_c (a b : TruncSeries A K) (k : Fin K) :
    (a + b).coeff k = a.coeff k + b.coeff k := by rfl
/-- Subtraction coefficient of `TruncSeries A K`. -/
theorem ts_sub_c (a b : TruncSeries A K) (k : Fin K) :
    (a - b).coeff k = a.coeff k - b.coeff k := by rfl
/-- Cauchy product coefficient of `TruncSeries A K`. -/
theorem ts_mul_c (a b : TruncSeries A K) (k : Fin K) : (a * b).coeff k =
    ∑ i ∈ Finset.range (k.1 + 1), extCoeff a.coeff i * extCoeff b.coeff (k.1 - i) := by rfl
/-- Finite sum coefficient of `TruncSeries A K`. -/
theorem ts_sum_c {ι : Type*} (s : Finset ι) (f : ι → TruncSeries A K) (k : Fin K) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  let := Classical.decEq ι; induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ts_add_c, ih]

instance {R : Type*} [CommRing R] [Algebra R A] : Algebra R (TruncSeries A K) where
  smul r a := ⟨fun i ↦ r • a.coeff i⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨fun i ↦ if i.1 = 0 then algebraMap R A r else 0⟩
      map_one' := by
        refine TruncSeries.ext <| funext fun _ ↦ ?_
        rw [ts_one_c]; dsimp only; rw [map_one]
      map_mul' r s := by
        refine TruncSeries.ext <| funext fun k ↦ ?_
        change (tsConst (algebraMap R A (r * s))).coeff k =
          (tsMul (tsConst (algebraMap R A r)) (tsConst (algebraMap R A s))).coeff k
        rw [tsMul_constL]; dsimp only [tsConst]; by_cases h : k.1 = 0 <;> simp [h]
      map_zero' := by
        refine TruncSeries.ext <| funext fun _ ↦ ?_
        change (tsConst (algebraMap R A 0)).coeff _ = 0; simp [tsConst]
      map_add' r s := by
        refine TruncSeries.ext <| funext fun k ↦ ?_
        rw [ts_add_c]; change (tsConst (algebraMap R A (r + s))).coeff k = _
        dsimp only [tsConst]; by_cases h : k.1 = 0 <;> simp [h] }
  smul_def' r a := by
    refine TruncSeries.ext <| funext fun k ↦ ?_
    change r • a.coeff k = (tsMul (tsConst (algebraMap R A r)) a).coeff k
    rw [tsMul_constL, Algebra.smul_def]
  commutes' r a := by
    refine TruncSeries.ext <| funext fun k ↦ ?_
    change (tsMul (tsConst (algebraMap R A r)) a).coeff k =
      (tsMul a (tsConst (algebraMap R A r))).coeff k
    rw [tsMul_constL, tsMul_constR, Algebra.commutes]

noncomputable instance [Algebra ℝ A] : Algebra ℚ (TruncSeries A K) :=
  Algebra.compHom (TruncSeries A K) (algebraMap ℚ ℝ)

private lemma ts_prod_zero {l : List (TruncSeries A K)}
    (hl : ∀ a ∈ l, ∀ i : Fin K, i.1 = 0 → a.coeff i = 0) :
    ∀ k : Fin K, k.1 < l.length → l.prod.coeff k = 0 := by
  induction l with
  | nil => intro k hk; simp at hk
  | cons a l ih =>
    intro k hk; rw [List.prod_cons, ts_mul_c]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi0 : i = 0
    · subst hi0; simp [extCoeff_lt _ k.pos, hl a List.mem_cons_self ⟨0, k.pos⟩ rfl]
    · have hki : k.1 - i < K := lt_of_le_of_lt (Nat.sub_le _ _) k.isLt
      simp [extCoeff_lt _ hki, ih (fun b hb ↦ hl b (List.mem_cons_of_mem a hb)) ⟨k.1 - i, hki⟩
        (by simp only [List.length_cons] at hk ⊢; omega)]

/-- Any `TruncSeries A K` with vanishing degree-`0` coefficient satisfies `a ^ K = 0`. -/
theorem ts_pow_zero {a : TruncSeries A K} (ha : ∀ i : Fin K, i.1 = 0 → a.coeff i = 0) :
    a ^ K = 0 := by
  rw [← List.prod_replicate (n := K) (a := a)]
  exact TruncSeries.ext <| funext fun k ↦
    ts_prod_zero (fun b hb ↦ (List.mem_replicate.mp hb).2 ▸ ha) k (by simp)
end TruncSeriesRing

/-! ### 2. Smooth Germs, Polynomial Lie Series, and Directional-Derivative Jets -/

section SmoothGermsAndJets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivalence relation identifying `C^∞` functions at `x₀` agreeing on a neighborhood. -/
@[expose] def smoothSetoid (x₀ : E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Setoid { φ : E → F // ContDiffAt ℝ ∞ φ x₀ } :=
  ⟨fun φ ψ ↦ φ.1 =ᶠ[𝓝 x₀] ψ.1,
    ⟨fun _ ↦ EventuallyEq.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩

/-- Definitional expansion of `smoothSetoid`. -/
theorem smoothSetoid_def (x₀ : E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    smoothSetoid x₀ F = ⟨fun φ ψ ↦ φ.1 =ᶠ[𝓝 x₀] ψ.1,
      ⟨fun _ ↦ EventuallyEq.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩ := by rfl

/-- Germ of a `C^∞` function at `x₀ : E` taking values in `F`. -/
@[ext]
structure SmoothGermAt (x₀ : E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- Underlying quotient class of `C^∞` germs. -/
  toQuot : Quotient (smoothSetoid x₀ F)

/-- Algebra/space of scalar `C^∞` function germs at `x₀ : E`. -/
abbrev SmoothFunAt (x₀ : E) := SmoothGermAt x₀ ℝ
/-- Lie algebra of `C^∞` vector-field germs at `x₀ : E`. -/
abbrev SmoothVFGermAt (x₀ : E) := SmoothGermAt x₀ E

section SmoothGermInstances
variable {x₀ : E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical smooth germ class of `φ` at `x₀`. -/
@[expose] def mkGermAt (φ : E → F) (hφ : ContDiffAt ℝ ∞ φ x₀) : SmoothGermAt x₀ F :=
  ⟨Quotient.mk (smoothSetoid x₀ F) ⟨φ, hφ⟩⟩

/-- Definitional expansion of `mkGermAt`. -/
theorem mkGermAt_def (φ : E → F) (hφ : ContDiffAt ℝ ∞ φ x₀) :
    mkGermAt φ hφ = ⟨Quotient.mk (smoothSetoid x₀ F) ⟨φ, hφ⟩⟩ := by rfl

/-- Induction principle for `SmoothGermAt x₀ F`. -/
theorem SmoothGermAt.inductionOn {motive : SmoothGermAt x₀ F → Prop} (u : SmoothGermAt x₀ F)
    (h : ∀ (φ : E → F) (hφ : ContDiffAt ℝ ∞ φ x₀), motive (mkGermAt φ hφ)) : motive u := by
  rcases u with ⟨q⟩
  exact Quotient.inductionOn q fun ⟨φ, hφ⟩ ↦ h φ hφ

/-- Two `C^∞` germs at `x₀` are equal whenever their representatives agree near `x₀`. -/
theorem mkGermAt_eq_of_eventuallyEq {φ ψ : E → F} {hφ : ContDiffAt ℝ ∞ φ x₀}
    {hψ : ContDiffAt ℝ ∞ ψ x₀} (h : φ =ᶠ[𝓝 x₀] ψ) :
    mkGermAt φ hφ = mkGermAt ψ hψ :=
  congrArg SmoothGermAt.mk (Quotient.sound h)

/-- Representative equality near `x₀` extracted from equality of germs. -/
theorem eventuallyEq_of_mkGermAt_eq {φ ψ : E → F} {hφ : ContDiffAt ℝ ∞ φ x₀}
    {hψ : ContDiffAt ℝ ∞ ψ x₀} (h : mkGermAt φ hφ = mkGermAt ψ hψ) :
    φ =ᶠ[𝓝 x₀] ψ :=
  Quotient.exact (congrArg SmoothGermAt.toQuot h)

/-- Pointwise everywhere equality implies equality of smooth germs at `x₀`. -/
theorem sg_eq {φ ψ : E → F} {hφ : ContDiffAt ℝ ∞ φ x₀} {hψ : ContDiffAt ℝ ∞ ψ x₀}
    (h : ∀ x, φ x = ψ x) : mkGermAt φ hφ = mkGermAt ψ hψ :=
  mkGermAt_eq_of_eventuallyEq (Eventually.of_forall h)

noncomputable instance : Zero (SmoothGermAt x₀ F) :=
  ⟨mkGermAt 0 contDiffAt_const⟩

noncomputable instance : Add (SmoothGermAt x₀ F) :=
  ⟨fun u v ↦ ⟨Quotient.liftOn₂ u.toQuot v.toQuot
    (fun a b ↦ Quotient.mk (smoothSetoid x₀ F) ⟨a.1 + b.1, a.2.add b.2⟩)
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (by exact h₁.add h₂))⟩⟩

noncomputable instance : Neg (SmoothGermAt x₀ F) :=
  ⟨fun u ↦ ⟨Quotient.liftOn u.toQuot
    (fun a ↦ Quotient.mk (smoothSetoid x₀ F) ⟨-a.1, a.2.neg⟩)
    (fun _ _ h ↦ Quotient.sound (by exact h.neg))⟩⟩

noncomputable instance : Sub (SmoothGermAt x₀ F) :=
  ⟨fun u v ↦ ⟨Quotient.liftOn₂ u.toQuot v.toQuot
    (fun a b ↦ Quotient.mk (smoothSetoid x₀ F) ⟨a.1 - b.1, a.2.sub b.2⟩)
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (by exact h₁.sub h₂))⟩⟩

noncomputable instance : SMul ℝ (SmoothGermAt x₀ F) :=
  ⟨fun c u ↦ ⟨Quotient.liftOn u.toQuot
    (fun a ↦ Quotient.mk (smoothSetoid x₀ F) ⟨fun x ↦ c • a.1 x, a.2.const_smul c⟩)
    (fun _ _ h ↦ Quotient.sound (by exact h.const_smul c))⟩⟩

noncomputable instance : AddCommGroup (SmoothGermAt x₀ F) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc u v w := by
    induction u using SmoothGermAt.inductionOn with | h a ha =>
    induction v using SmoothGermAt.inductionOn with | h b hb =>
    induction w using SmoothGermAt.inductionOn with | h c hc =>
    exact sg_eq fun _ ↦ add_assoc ..
  zero_add u := by
    induction u using SmoothGermAt.inductionOn with | h a ha =>
    exact sg_eq fun _ ↦ zero_add _
  add_zero u := by
    induction u using SmoothGermAt.inductionOn with | h a ha =>
    exact sg_eq fun _ ↦ add_zero _
  neg_add_cancel u := by
    induction u using SmoothGermAt.inductionOn with | h a ha =>
    exact sg_eq fun _ ↦ neg_add_cancel _
  add_comm u v := by
    induction u using SmoothGermAt.inductionOn with | h a ha =>
    induction v using SmoothGermAt.inductionOn with | h b hb =>
    exact sg_eq fun _ ↦ add_comm _ _
  sub_eq_add_neg u v := by
    induction u using SmoothGermAt.inductionOn with | h a ha =>
    induction v using SmoothGermAt.inductionOn with | h b hb =>
    exact sg_eq fun _ ↦ sub_eq_add_neg ..

noncomputable instance : Module ℝ (SmoothGermAt x₀ F) where
  one_smul u := by
    induction u using SmoothGermAt.inductionOn with | h a ha =>
    exact sg_eq fun _ ↦ one_smul _ _
  mul_smul c d u := by
    induction u using SmoothGermAt.inductionOn with | h a ha =>
    exact sg_eq fun _ ↦ mul_smul c d _
  smul_zero _ := by exact sg_eq fun _ ↦ smul_zero _
  zero_smul u := by
    induction u using SmoothGermAt.inductionOn with | h a ha =>
    exact sg_eq fun _ ↦ zero_smul _ _
  smul_add c u v := by
    induction u using SmoothGermAt.inductionOn with | h a ha =>
    induction v using SmoothGermAt.inductionOn with | h b hb =>
    exact sg_eq fun _ ↦ smul_add c _ _
  add_smul c d u := by
    induction u using SmoothGermAt.inductionOn with | h a ha =>
    exact sg_eq fun _ ↦ add_smul c d _

private lemma SmoothSub.ev2 (φ : { φ : E → F // ContDiffAt ℝ ∞ φ x₀ }) :
    ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 φ.1 x :=
  (φ.2.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)

/-- Finite sum of `mkGermAt` representatives commutes with `∑`. -/
theorem sum_mkGermAt {ι : Type*} (s : Finset ι) (f : ι → E → F)
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x₀) : (∑ i ∈ s, mkGermAt (f i) (hf i)) =
      mkGermAt (fun y ↦ ∑ i ∈ s, f i y) (ContDiffAt.sum fun i _ ↦ hf i) := by
  let := Classical.decEq ι; induction s using Finset.induction_on with
  | empty => exact sg_eq fun _ ↦ rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, ih]; exact sg_eq fun _ ↦ by simp [hi]
end SmoothGermInstances

section SmoothVFLie
variable {x₀ : E}

noncomputable instance : LieRing (SmoothVFGermAt x₀) where
  bracket u v := ⟨Quotient.liftOn₂ u.toQuot v.toQuot
    (fun V W ↦ Quotient.mk (smoothSetoid x₀ E)
      ⟨VectorField.lieBracket ℝ V.1 W.1, V.2.lieBracket_vectorField W.2 (by simp)⟩)
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (by exact h₁.lieBracket_vectorField h₂))⟩
  add_lie u v w := by
    induction u using SmoothGermAt.inductionOn with | h U hU =>
    induction v using SmoothGermAt.inductionOn with | h V hV =>
    induction w using SmoothGermAt.inductionOn with | h W hW =>
    exact mkGermAt_eq_of_eventuallyEq
      (((SmoothSub.ev2 ⟨U, hU⟩).and (SmoothSub.ev2 ⟨V, hV⟩)).mono fun _ ⟨h1, h2⟩ ↦
        VectorField.lieBracket_add_left
          (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)))
  lie_add u v w := by
    induction u using SmoothGermAt.inductionOn with | h U hU =>
    induction v using SmoothGermAt.inductionOn with | h V hV =>
    induction w using SmoothGermAt.inductionOn with | h W hW =>
    exact mkGermAt_eq_of_eventuallyEq
      (((SmoothSub.ev2 ⟨V, hV⟩).and (SmoothSub.ev2 ⟨W, hW⟩)).mono fun _ ⟨h1, h2⟩ ↦
        VectorField.lieBracket_add_right
          (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)))
  lie_self u := by
    induction u using SmoothGermAt.inductionOn with | h U hU =>
    exact sg_eq fun _ ↦ by simp
  leibniz_lie u v w := by
    induction u using SmoothGermAt.inductionOn with | h U hU =>
    induction v using SmoothGermAt.inductionOn with | h V hV =>
    induction w using SmoothGermAt.inductionOn with | h W hW =>
    exact mkGermAt_eq_of_eventuallyEq
      ((((SmoothSub.ev2 ⟨U, hU⟩).and (SmoothSub.ev2 ⟨V, hV⟩)).and (SmoothSub.ev2 ⟨W, hW⟩)).mono
        fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ VectorField.leibniz_identity_lieBracket (by simp) h1 h2 h3)

noncomputable instance : LieAlgebra ℝ (SmoothVFGermAt x₀) where
  lie_smul _ u v := by
    induction u using SmoothGermAt.inductionOn with | h U hU =>
    induction v using SmoothGermAt.inductionOn with | h W hW =>
    exact mkGermAt_eq_of_eventuallyEq
      ((SmoothSub.ev2 ⟨W, hW⟩).mono fun _ h ↦ VectorField.lieBracket_const_smul_right
        (h.differentiableAt (by simp)))

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Lie algebra homomorphism sending a vector-field germ at `x₀` to its directional derivative
operator on `SmoothFunAt x₀`. -/
noncomputable def dirDerivGerm : SmoothVFGermAt x₀ →ₗ⁅ℝ⁆ Module.End ℝ (SmoothFunAt x₀) :=
  { toFun := fun V ↦
      { toFun := fun φ ↦ ⟨Quotient.liftOn₂ V.toQuot φ.toQuot
          (fun V₀ ψ ↦ Quotient.mk (smoothSetoid x₀ ℝ)
            ⟨fun x ↦ fderiv ℝ ψ.1 x (V₀.1 x), (ψ.2.fderiv_right le_rfl).clm_apply V₀.2⟩)
          (fun _ _ _ _ hV hψ ↦ Quotient.sound (by
            exact (hV.and hψ.fderiv).mono fun _ ⟨hxV, hxψ⟩ ↦
              congrArg₂ (fun (L : E →L[ℝ] ℝ) v ↦ L v) hxψ hxV))⟩
        map_add' := fun φ ψ ↦ by
          induction φ using SmoothGermAt.inductionOn with | h φ hφ =>
          induction ψ using SmoothGermAt.inductionOn with | h ψ hψ =>
          induction V using SmoothGermAt.inductionOn with | h V₀ hV₀ =>
          exact mkGermAt_eq_of_eventuallyEq
            (((SmoothSub.ev2 ⟨φ, hφ⟩).and (SmoothSub.ev2 ⟨ψ, hψ⟩)).mono fun _ ⟨h1, h2⟩ ↦ by
              dsimp only
              rw [fderiv_add (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))]
              rfl)
        map_smul' := fun c φ ↦ by
          induction φ using SmoothGermAt.inductionOn with | h φ hφ =>
          induction V using SmoothGermAt.inductionOn with | h V₀ hV₀ =>
          exact mkGermAt_eq_of_eventuallyEq
            ((SmoothSub.ev2 ⟨φ, hφ⟩).mono fun _ hx ↦ by
              change fderiv ℝ (c • φ) _ _ = c • fderiv ℝ φ _ _
              rw [fderiv_const_smul (hx.differentiableAt (by simp))]; rfl) }
    map_add' := fun u v ↦ LinearMap.ext fun φ ↦ by
      induction u using SmoothGermAt.inductionOn with | h U hU =>
      induction v using SmoothGermAt.inductionOn with | h V hV =>
      induction φ using SmoothGermAt.inductionOn with | h φ hφ =>
      exact sg_eq fun _ ↦ by
        change fderiv ℝ φ _ (U _ + V _) = fderiv ℝ φ _ (U _) + fderiv ℝ φ _ (V _)
        rw [map_add]
    map_smul' := fun c u ↦ LinearMap.ext fun φ ↦ by
      induction u using SmoothGermAt.inductionOn with | h U hU =>
      induction φ using SmoothGermAt.inductionOn with | h φ hφ =>
      exact sg_eq fun _ ↦ by
        change fderiv ℝ φ _ (c • U _) = c • fderiv ℝ φ _ (U _)
        rw [map_smul]
    map_lie' := fun {u v} ↦ LinearMap.ext fun φ ↦ by
      induction u using SmoothGermAt.inductionOn with | h V hV =>
      induction v using SmoothGermAt.inductionOn with | h W hW =>
      induction φ using SmoothGermAt.inductionOn with | h φ hφ =>
      exact mkGermAt_eq_of_eventuallyEq
        ((((SmoothSub.ev2 ⟨V, hV⟩).and (SmoothSub.ev2 ⟨W, hW⟩)).and
          (SmoothSub.ev2 ⟨φ, hφ⟩)).mono fun _ ⟨⟨h1, h2⟩, h3⟩ ↦
            VectorField.fderiv_apply_lieBracket h3 (by simp)
              (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))) }

/-- Definitional expansion of `dirDerivGerm`. -/
theorem dirDerivGerm_def (V : SmoothVFGermAt x₀) (φ : SmoothFunAt x₀) :
    dirDerivGerm V φ = ⟨Quotient.liftOn₂ V.toQuot φ.toQuot
      (fun V₀ ψ ↦ Quotient.mk (smoothSetoid x₀ ℝ)
        ⟨fun x ↦ fderiv ℝ ψ.1 x (V₀.1 x), (ψ.2.fderiv_right le_rfl).clm_apply V₀.2⟩)
      (fun _ _ _ _ hV hψ ↦ Quotient.sound ((hV.and hψ.fderiv).mono fun _ ⟨hxV, hxψ⟩ ↦
        congrArg₂ (fun (L : E →L[ℝ] ℝ) v ↦ L v) hxψ hxV))⟩ := by rfl

/-- Evaluation of `dirDerivGerm` on explicit `mkGermAt` representatives. -/
theorem dirDerivGerm_mk {V : E → E} (hV : ContDiffAt ℝ ∞ V x₀) {φ : E → ℝ}
    (hφ : ContDiffAt ℝ ∞ φ x₀) :
    dirDerivGerm (mkGermAt V hV) (mkGermAt φ hφ) =
      mkGermAt (fun x ↦ fderiv ℝ φ x (V x)) ((hφ.fderiv_right le_rfl).clm_apply hV) := by
  rw [dirDerivGerm_def, mkGermAt_def]; rfl
end SmoothVFLie

section CauchySumOps
variable {L : Type*} [LieRing L]

private def cauchySum (a b : ℕ → L) (k : ℕ) : L :=
  ∑ i ∈ Finset.range (k + 1), ⁅a i, b (k - i)⁆

private lemma cauchySum_self [LieAlgebra ℝ L] (a : ℕ → L) (k : ℕ) : cauchySum a a k = 0 := by
  apply smul_right_injective L (by norm_num : (2 : ℝ) ≠ 0); dsimp only
  rw [smul_zero, ← one_add_one_eq_two, add_smul, one_smul, cauchySum]
  conv_lhs => rhs; rw [← Finset.sum_range_reflect (fun i ↦ ⁅a i, a (k - i)⁆) (k + 1)]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun i hi ↦ by
    have := Finset.mem_range.mp hi
    rw [show k + 1 - 1 - i = k - i by omega, show k - (k - i) = i by omega, ← lie_skew,
      neg_add_cancel]

private lemma cauchySum_leibniz (a b c : ℕ → L) (k : ℕ) : cauchySum a (cauchySum b c) k =
    cauchySum (cauchySum a b) c k + cauchySum b (cauchySum a c) k := by
  have hL : cauchySum a (cauchySum b c) k = ∑ i ∈ Finset.range (k + 1), ∑ l ∈
      Finset.range (k - i + 1), (⁅⁅a i, b l⁆, c (k - i - l)⁆ + ⁅b l, ⁅a i, c (k - i - l)⁆⁆) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [cauchySum, lie_sum]; exact Finset.sum_congr rfl fun _ _ ↦ leibniz_lie _ _ _
  have hR1 : cauchySum (cauchySum a b) c k =
      ∑ m ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (m + 1), ⁅⁅a i, b (m - i)⁆, c (k - m)⁆ :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [cauchySum, sum_lie]
  have hR2 : cauchySum b (cauchySum a c) k =
      ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1), ⁅b l, ⁅a i, c (k - l - i)⁆⁆ :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [cauchySum, lie_sum]
  rw [hL, hR1, hR2]; simp_rw [Finset.sum_add_distrib]
  rw [sum_cauchy_right k (fun i l m ↦ ⁅⁅a i, b l⁆, c m⁆), sum_cauchy_right k
    (fun i l m ↦ ⁅b l, ⁅a i, c m⁆⁆), sum_cauchy_left k (fun i j m ↦ ⁅⁅a i, b j⁆, c m⁆),
    sum_cauchy_right k (fun l i m ↦ ⁅b l, ⁅a i, c m⁆⁆)]
  congr 1; refine Finset.sum_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1)) (fun _ _ ↦ ?_)
    (fun _ _ ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun p _ ↦ ?_) <;>
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at * <;> try omega
  rw [show k - p.2 - p.1 = k - p.1 - p.2 by omega]
end CauchySumOps

/-- Formal polynomial Lie algebra `t L[t]` represented by finitely-supported `ℕ →₀ L` vanishing at
degree `0`. -/
@[ext]
structure PolyLie (L : Type*) [LieRing L] [LieAlgebra ℝ L] where
  /-- Underlying finitely-supported sequence `ℕ →₀ L`. -/
  toFinsupp : ℕ →₀ L
  /-- Vanishing degree-`0` constant term. -/
  coeff_zero : toFinsupp 0 = 0

section PolyLieInst
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private def finsuppBracket (a b : ℕ →₀ L) : ℕ →₀ L :=
  a.sum fun i x ↦ b.sum fun j y ↦ Finsupp.single (i + j) ⁅x, y⁆

omit [LieAlgebra ℝ L] in
private lemma finsuppBracket_zero {a b : ℕ →₀ L} (ha : a 0 = 0) : finsuppBracket a b 0 = 0 := by
  rw [finsuppBracket, Finsupp.sum_apply, Finsupp.sum]; refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi0 : i ≠ 0 := fun h ↦ by simp [h, ha] at hi
  rw [Finsupp.sum_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [Finsupp.single_apply, ite_eq_right_iff]; intro; omega

omit [LieAlgebra ℝ L] in
private lemma finsuppBracket_apply (a b : ℕ →₀ L) (k : ℕ) :
    finsuppBracket a b k = cauchySum a b k := by
  have hb (i : ℕ) : (b.sum fun j y ↦ Finsupp.single (i + j) ⁅a i, y⁆) k =
      if i ≤ k then ⁅a i, b (k - i)⁆ else 0 := by
    rw [Finsupp.sum_apply, Finsupp.sum]; simp_rw [Finsupp.single_apply]; split_ifs with hik
    · rw [Finset.sum_eq_single (k - i) (fun _ _ _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega)
        (fun h ↦ by simp [Finsupp.notMem_support_iff.mp h]), Nat.add_sub_cancel' hik,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun _ ↦ absurd (by omega) hik
  rw [finsuppBracket, Finsupp.sum_apply, Finsupp.sum]; simp_rw [hb]
  exact (Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.range (k + 1)))
    fun _ _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]).trans
    ((Finset.sum_subset (Finset.subset_union_right (s₁ := a.support))
      fun _ _ hi ↦ by simp [show ¬ _ ≤ k by simpa using hi]).symm.trans
      (Finset.sum_congr rfl fun _ hi ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) h))

noncomputable instance : Zero (PolyLie L) := ⟨⟨0, rfl⟩⟩
noncomputable instance : Add (PolyLie L) :=
  ⟨fun a b ↦ ⟨a.toFinsupp + b.toFinsupp, by simp [a.coeff_zero, b.coeff_zero]⟩⟩
noncomputable instance : Neg (PolyLie L) :=
  ⟨fun a ↦ ⟨-a.toFinsupp, by simp [a.coeff_zero]⟩⟩
noncomputable instance : Sub (PolyLie L) :=
  ⟨fun a b ↦ ⟨a.toFinsupp - b.toFinsupp, by simp [a.coeff_zero, b.coeff_zero]⟩⟩
noncomputable instance : SMul ℝ (PolyLie L) :=
  ⟨fun r a ↦ ⟨r • a.toFinsupp, by simp [a.coeff_zero]⟩⟩

noncomputable instance : AddCommGroup (PolyLie L) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by exact PolyLie.ext (add_assoc a.toFinsupp b.toFinsupp c.toFinsupp)
  zero_add a := by exact PolyLie.ext (zero_add a.toFinsupp)
  add_zero a := by exact PolyLie.ext (add_zero a.toFinsupp)
  neg_add_cancel a := by exact PolyLie.ext (neg_add_cancel a.toFinsupp)
  add_comm a b := by exact PolyLie.ext (add_comm a.toFinsupp b.toFinsupp)
  sub_eq_add_neg a b := by exact PolyLie.ext (sub_eq_add_neg a.toFinsupp b.toFinsupp)

noncomputable instance : Module ℝ (PolyLie L) where
  one_smul a := by exact PolyLie.ext (one_smul ℝ a.toFinsupp)
  mul_smul r s a := by exact PolyLie.ext (mul_smul r s a.toFinsupp)
  smul_zero r := by exact PolyLie.ext (smul_zero r)
  zero_smul a := by exact PolyLie.ext (zero_smul ℝ a.toFinsupp)
  smul_add r a b := by exact PolyLie.ext (smul_add r a.toFinsupp b.toFinsupp)
  add_smul r s a := by exact PolyLie.ext (add_smul r s a.toFinsupp)

noncomputable instance : Module ℚ (PolyLie L) := Module.compHom _ (algebraMap ℚ ℝ)
noncomputable instance : IsScalarTower ℚ ℝ (PolyLie L) :=
  ⟨fun q r x ↦ by exact mul_smul (algebraMap ℚ ℝ q) r x⟩

noncomputable instance : LieRing (PolyLie L) where
  bracket a b := ⟨a.toFinsupp.sum fun i x ↦ b.toFinsupp.sum fun j y ↦
    Finsupp.single (i + j) ⁅x, y⁆, by exact finsuppBracket_zero a.coeff_zero⟩
  add_lie a b c := by
    refine PolyLie.ext <| Finsupp.ext fun k ↦ ?_
    change finsuppBracket (a.toFinsupp + b.toFinsupp) c.toFinsupp k =
      finsuppBracket a.toFinsupp c.toFinsupp k + finsuppBracket b.toFinsupp c.toFinsupp k
    simp [finsuppBracket_apply, cauchySum, add_lie, Finset.sum_add_distrib]
  lie_add a b c := by
    refine PolyLie.ext <| Finsupp.ext fun k ↦ ?_
    change finsuppBracket a.toFinsupp (b.toFinsupp + c.toFinsupp) k =
      finsuppBracket a.toFinsupp b.toFinsupp k + finsuppBracket a.toFinsupp c.toFinsupp k
    simp [finsuppBracket_apply, cauchySum, lie_add, Finset.sum_add_distrib]
  lie_self a := by
    exact PolyLie.ext <| Finsupp.ext fun k ↦
      (finsuppBracket_apply a.toFinsupp a.toFinsupp k).trans (cauchySum_self _ _)
  leibniz_lie a b c := by
    refine PolyLie.ext <| Finsupp.ext fun k ↦ ?_
    change finsuppBracket a.toFinsupp (finsuppBracket b.toFinsupp c.toFinsupp) k =
      finsuppBracket (finsuppBracket a.toFinsupp b.toFinsupp) c.toFinsupp k +
      finsuppBracket b.toFinsupp (finsuppBracket a.toFinsupp c.toFinsupp) k
    simp only [finsuppBracket_apply]
    simp_rw [show ∀ u v : ℕ →₀ L, ⇑(finsuppBracket u v) = cauchySum u v from
      fun u v ↦ funext (finsuppBracket_apply u v)]
    exact cauchySum_leibniz a.toFinsupp b.toFinsupp c.toFinsupp k

noncomputable instance : LieAlgebra ℝ (PolyLie L) where
  lie_smul r a b := by
    refine PolyLie.ext <| Finsupp.ext fun k ↦ ?_
    change finsuppBracket a.toFinsupp (r • b.toFinsupp) k =
      r • finsuppBracket a.toFinsupp b.toFinsupp k
    simp [finsuppBracket_apply, cauchySum, lie_smul, Finset.smul_sum]

/-- Monomial `v t^k` (`k ≠ 0`) in `PolyLie L`. -/
def singlePoly {k : ℕ} (hk : k ≠ 0) (v : L) : PolyLie L :=
  ⟨Finsupp.single k v, Finsupp.single_eq_of_ne hk.symm⟩

/-- Definitional expansion of `singlePoly`. -/
theorem singlePoly_def {k : ℕ} (hk : k ≠ 0) (v : L) :
    singlePoly hk v = ⟨Finsupp.single k v, Finsupp.single_eq_of_ne hk.symm⟩ := by rfl

@[simp] theorem singlePoly_toFinsupp {k : ℕ} (hk : k ≠ 0) (v : L) :
    (singlePoly hk v).toFinsupp = Finsupp.single k v := by rfl

private noncomputable def evalPoly (τ : ℝ) : PolyLie L →ₗ⁅ℝ⁆ L where
  toFun p := p.toFinsupp.sum fun k v ↦ τ ^ k • v
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)
  map_smul' r a := by
    change (r • a.toFinsupp).sum _ = _; rw [Finsupp.sum_smul_index' (fun _ ↦ smul_zero _),
      Finsupp.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  map_lie' {a b} := by
    have hs1 (f : ℕ →₀ L) (g : ℕ → L → ℕ →₀ L) : (f.sum g).sum (fun k v ↦ τ ^ k • v) =
        f.sum fun i x ↦ (g i x).sum fun k v ↦ τ ^ k • v :=
      Finsupp.sum_sum_index (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)
    have hs2 (i j : ℕ) (z : L) : (Finsupp.single (i + j) z).sum (fun k v ↦ τ ^ k • v) =
        τ ^ (i + j) • z := Finsupp.sum_single_index (smul_zero _)
    have hL : (finsuppBracket a.toFinsupp b.toFinsupp).sum (fun k v ↦ τ ^ k • v) =
        ∑ i ∈ a.toFinsupp.support, ∑ j ∈ b.toFinsupp.support,
          τ ^ i • (τ ^ j • ⁅a.toFinsupp i, b.toFinsupp j⁆) := by
      rw [finsuppBracket, hs1]; simp_rw [hs1, hs2, pow_add, ← smul_smul]; rfl
    have hR : ⁅a.toFinsupp.sum fun k v ↦ τ ^ k • v,
        b.toFinsupp.sum fun k v ↦ τ ^ k • v⁆ =
        ∑ i ∈ a.toFinsupp.support, ∑ j ∈ b.toFinsupp.support,
          τ ^ i • (τ ^ j • ⁅a.toFinsupp i, b.toFinsupp j⁆) := by
      rw [Finsupp.sum, Finsupp.sum, sum_lie]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lie_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_lie, lie_smul]
    exact hL.trans hR.symm

private noncomputable def mapPolyLie {L₂ : Type*} [LieRing L₂] [LieAlgebra ℝ L₂]
    (φ : L →ₗ⁅ℝ⁆ L₂) : PolyLie L →ₗ⁅ℝ⁆ PolyLie L₂ where
  toFun p := ⟨p.toFinsupp.mapRange φ (map_zero φ),
    by change φ (p.toFinsupp 0) = 0; rw [p.coeff_zero, map_zero]⟩
  map_add' a b := PolyLie.ext <| Finsupp.ext fun k ↦ by
    change φ ((a.toFinsupp + b.toFinsupp) k) = φ (a.toFinsupp k) + φ (b.toFinsupp k); simp
  map_smul' r a := PolyLie.ext <| Finsupp.ext fun k ↦ by
    change φ ((r • a.toFinsupp) k) = r • φ (a.toFinsupp k); simp
  map_lie' {a b} := PolyLie.ext <| Finsupp.ext fun k ↦ by
    change φ (finsuppBracket a.toFinsupp b.toFinsupp k) =
      finsuppBracket (a.toFinsupp.mapRange φ (map_zero φ))
        (b.toFinsupp.mapRange φ (map_zero φ)) k
    simp only [finsuppBracket_apply, cauchySum, map_sum, φ.map_lie, Finsupp.mapRange_apply]
end PolyLieInst

section DirDerivJet
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Lie algebra homomorphism sending a formal vector-field jet series to its truncated
differential-operator series acting on `SmoothFunAt x₀`. -/
noncomputable def dirDerivJet {x₀ : E} (M : ℕ) :
    PolyLie (SmoothVFGermAt x₀) →ₗ⁅ℝ⁆ TruncSeries (Module.End ℝ (SmoothFunAt x₀)) (M + 1) where
  toFun v := ⟨fun k ↦ dirDerivGerm (v.toFinsupp k.1)⟩
  map_add' u v := TruncSeries.ext <| funext fun k ↦
    map_add dirDerivGerm (u.toFinsupp k.1) (v.toFinsupp k.1)
  map_smul' r v := TruncSeries.ext <| funext fun k ↦
    map_smul dirDerivGerm r (v.toFinsupp k.1)
  map_lie' {u v} := TruncSeries.ext <| funext fun k ↦ by
    change dirDerivGerm (finsuppBracket u.toFinsupp v.toFinsupp k.1) = _
    rw [finsuppBracket_apply, cauchySum, map_sum, LieRing.of_associative_ring_bracket,
      ts_sub_c, ts_mul_c, ts_mul_c]
    have href : (∑ i ∈ Finset.range (k.1 + 1),
        extCoeff (fun j : Fin (M + 1) ↦ dirDerivGerm (v.toFinsupp j.1)) i *
          extCoeff (fun j : Fin (M + 1) ↦ dirDerivGerm (u.toFinsupp j.1)) (k.1 - i)) =
        ∑ i ∈ Finset.range (k.1 + 1),
          dirDerivGerm (v.toFinsupp (k.1 - i)) * dirDerivGerm (u.toFinsupp i) := by
      rw [← Finset.sum_range_reflect (fun i ↦
        extCoeff (fun j : Fin (M + 1) ↦ dirDerivGerm (v.toFinsupp j.1)) i *
          extCoeff (fun j : Fin (M + 1) ↦ dirDerivGerm (u.toFinsupp j.1)) (k.1 - i)) (k.1 + 1)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_; have := Finset.mem_range.mp hi
      rw [show k.1 + 1 - 1 - i = k.1 - i by omega, show k.1 - (k.1 - i) = i by omega,
        extCoeff_lt _ (by omega), extCoeff_lt _ (by omega)]
    rw [href, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    rw [dirDerivGerm.map_lie, extCoeff_lt _ (by omega), extCoeff_lt _ (by omega)]; rfl

/-- Definitional expansion of `dirDerivJet`. -/
theorem dirDerivJet_def {x₀ : E} (M : ℕ) (v : PolyLie (SmoothVFGermAt x₀)) :
    dirDerivJet (x₀ := x₀) M v = ⟨fun k ↦ dirDerivGerm (v.toFinsupp k.1)⟩ := by rfl

@[simp] theorem dirDerivJet_coeff {x₀ : E} (M : ℕ) (v : PolyLie (SmoothVFGermAt x₀))
    (k : Fin (M + 1)) :
    (dirDerivJet (x₀ := x₀) M v).coeff k = dirDerivGerm (v.toFinsupp k.1) := by rfl

/-- Universal truncated enveloping theorem lifted to differential-operator jets:
`exp (dirDerivJet M (bchMultiStepLie M gs)) = ∏ exp (dirDerivJet M g)`. -/
theorem exp_dirDerivJet_bchMultiStepLie {x₀ : E} (M : ℕ)
    (gs : List (PolyLie (SmoothVFGermAt x₀))) :
    IsNilpotent.exp (dirDerivJet (x₀ := x₀) M (bchMultiStepLie M gs)) =
      (gs.map fun g ↦ IsNilpotent.exp (dirDerivJet (x₀ := x₀) M g)).prod := by
  let L := PolyLie (SmoothVFGermAt x₀); let ι := TauCeti.truncatedEnvelopingLieHom ℝ L (M + 1)
  let hlift := UniversalEnvelopingAlgebra.lift ℝ (dirDerivJet (x₀ := x₀) M)
  have hker : (TauCeti.envelopingAugIdeal ℝ L) ^ (M + 1) ≤ RingHom.ker hlift.toRingHom := by
    rw [TauCeti.envelopingAugIdeal_def,
      TauCeti.UniversalEnvelopingAlgebra.augmentation_toIdeal_pow_eq_span_range_ι_pow,
      Ideal.span_le]
    intro u hu; obtain ⟨f, rfl⟩ := Set.mem_pow.mp hu
    choose g hg using fun i : Fin (M + 1) ↦ (f i).property
    have hprod : hlift ((List.ofFn fun i : Fin (M + 1) ↦
        (f i : UniversalEnvelopingAlgebra ℝ L)).prod) =
        (List.ofFn fun i : Fin (M + 1) ↦ dirDerivJet (x₀ := x₀) M (g i)).prod := by
      rw [map_list_prod, List.map_ofFn]; refine congrArg List.prod (congrArg List.ofFn (funext
        fun i ↦ by dsimp only [Function.comp_def]; rw [← hg i]
                   exact UniversalEnvelopingAlgebra.lift_ι_apply ℝ _ _))
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hprod]
    exact TruncSeries.ext <| funext fun k ↦ ts_prod_zero (fun a ha i hi ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha; obtain rfl : i = 0 := Fin.ext hi
      exact (congrArg dirDerivGerm (g j).coeff_zero).trans (map_zero dirDerivGerm))
      k (by simpa using k.isLt)
  let ψ := TauCeti.truncatedEnvelopingLift ℝ L hlift hker
  have hψ_lie (z : L) : ψ (ι z) = dirDerivJet (x₀ := x₀) M z :=
    (TauCeti.truncatedEnvelopingLift_lieHom ℝ L hlift hker z).trans
      (UniversalEnvelopingAlgebra.lift_ι_apply ℝ _ z)
  have hsub_mem (l : List L) : (l.map fun z ↦ IsNilpotent.exp (ι z)).prod - 1 ∈
      TauCeti.truncatedAugIdeal ℝ L (M + 1) := by
    let I := TauCeti.truncatedAugIdeal ℝ L (M + 1)
    have hexp_sub (z : L) : IsNilpotent.exp (ι z) - 1 ∈ I := by
      rw [IsNilpotent.exp_eq_sum (TauCeti.pow_truncatedEnvelopingLieHom_eq_zero ℝ L (M + 1) z),
        Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
        add_sub_cancel_right]
      exact sum_mem fun i _ ↦ by
        rw [Algebra.smul_def, pow_succ']; exact I.mul_mem_left _ (I.mul_mem_right _
          (TauCeti.truncatedEnvelopingLieHom_mem_truncatedAugIdeal ℝ L (M + 1) z))
    induction l with
    | nil => simp
    | cons z _ ih =>
      rw [List.map_cons, List.prod_cons, show ∀ u v : TauCeti.TruncatedEnveloping ℝ L (M + 1),
        u * v - 1 = (u - 1) * v + (v - 1) from fun _ _ ↦ by noncomm_ring]
      exact add_mem (I.mul_mem_right _ (hexp_sub z)) ih
  have hnil : IsNilpotent ((gs.map fun z ↦ IsNilpotent.exp (ι z)).prod - 1) :=
    ⟨M + 1, TauCeti.pow_eq_zero_of_mem_truncatedAugIdeal ℝ L (hsub_mem gs)⟩
  have hmap := congrArg (fun x ↦ ψ.toRingHom (IsNilpotent.exp x))
    (truncatedEnvelopingLieHom_bchMultiStepLie ℝ M gs)
  rw [IsNilpotent.exp_log hnil, IsNilpotent.map_exp
    (TauCeti.isNilpotent_truncatedEnvelopingLieHom ℝ L (M + 1) _) ψ.toRingHom] at hmap
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hmap
  rw [show (TauCeti.truncatedEnvelopingLieHom ℝ L (M + 1)) (bchMultiStepLie M gs) =
    ι (bchMultiStepLie M gs) from rfl, hψ_lie] at hmap
  rw [hmap, map_list_prod, List.map_map]; refine congrArg List.prod (List.map_congr_left fun z _ ↦
    (IsNilpotent.map_exp (TauCeti.isNilpotent_truncatedEnvelopingLieHom ℝ L (M + 1) z)
      ψ.toRingHom).trans (by simp [hψ_lie, ι]))
end DirDerivJet
end SmoothGermsAndJets

section AnalyticAndPolyLie
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev AnalyticVF (D : Set E) := { V : E → E // AnalyticOnNhd ℝ V D }
private def analyticVFSetoid (D : Set E) : Setoid (AnalyticVF D) :=
  ⟨fun f g ↦ EqOn f.1 g.1 D,
    ⟨fun _ _ _ ↦ rfl, fun h _ hx ↦ (h hx).symm, fun h₁ h₂ _ hx ↦ (h₁ hx).trans (h₂ hx)⟩⟩
private abbrev AnalyticVFGerm {D : Set E} (_hD : IsOpen D) := Quotient (analyticVFSetoid D)

section AnalyticGermInst
variable {D : Set E} {hD : IsOpen D}

private noncomputable def mkAnalyticGerm (hD : IsOpen D) (f : AnalyticVF D) :
    AnalyticVFGerm hD := Quotient.mk (analyticVFSetoid D) f
private lemma ag_eq {a b : AnalyticVF D} (h : ∀ x ∈ D, a.1 x = b.1 x) :
    (⟦a⟧ : AnalyticVFGerm hD) = ⟦b⟧ := Quotient.sound h
private noncomputable instance : Zero (AnalyticVFGerm hD) :=
  ⟨mkAnalyticGerm hD ⟨0, analyticOnNhd_const⟩⟩
private noncomputable instance : Add (AnalyticVFGerm hD) :=
  ⟨Quotient.map₂ (fun f g ↦ ⟨f.1 + g.1, f.2.add g.2⟩)
    fun _ _ h₁ _ _ h₂ _ hx ↦ congrArg₂ (· + ·) (h₁ hx) (h₂ hx)⟩
private noncomputable instance : Neg (AnalyticVFGerm hD) :=
  ⟨Quotient.map (fun f ↦ ⟨-f.1, f.2.neg⟩) fun _ _ h _ hx ↦ congrArg Neg.neg (h hx)⟩
private noncomputable instance : Sub (AnalyticVFGerm hD) :=
  ⟨Quotient.map₂ (fun f g ↦ ⟨f.1 - g.1, f.2.sub g.2⟩)
    fun _ _ h₁ _ _ h₂ _ hx ↦ congrArg₂ (· - ·) (h₁ hx) (h₂ hx)⟩
private noncomputable instance : AddCommGroup (AnalyticVFGerm hD) :=
  { nsmul := nsmulRec, zsmul := zsmulRec
    add_assoc := fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ _ ↦ ag_eq fun _ _ ↦ add_assoc ..
    zero_add := fun a ↦ Quotient.inductionOn a fun _ ↦ ag_eq fun _ _ ↦ zero_add _
    add_zero := fun a ↦ Quotient.inductionOn a fun _ ↦ ag_eq fun _ _ ↦ add_zero _
    neg_add_cancel := fun a ↦ Quotient.inductionOn a fun _ ↦ ag_eq fun _ _ ↦ neg_add_cancel _
    add_comm := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ ag_eq fun _ _ ↦ add_comm _ _
    sub_eq_add_neg := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ ag_eq fun _ _ ↦
      sub_eq_add_neg .. }
private noncomputable instance : Module ℝ (AnalyticVFGerm hD) :=
  { smul := fun c ↦ Quotient.map (fun f ↦ ⟨fun x ↦ c • f.1 x, analyticOnNhd_const.smul f.2⟩)
      fun _ _ h _ hx ↦ congrArg (c • ·) (h hx)
    one_smul := fun a ↦ Quotient.inductionOn a fun _ ↦ ag_eq fun _ _ ↦ one_smul _ _
    mul_smul := fun c d a ↦ Quotient.inductionOn a fun _ ↦ ag_eq fun _ _ ↦ mul_smul c d _
    smul_zero := fun _ ↦ ag_eq fun _ _ ↦ smul_zero _
    zero_smul := fun a ↦ Quotient.inductionOn a fun _ ↦ ag_eq fun _ _ ↦ zero_smul _ _
    smul_add := fun c a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ ag_eq fun _ _ ↦ smul_add c _ _
    add_smul := fun c d a ↦ Quotient.inductionOn a fun _ ↦ ag_eq fun _ _ ↦ add_smul c d _ }
private noncomputable instance : Module ℚ (AnalyticVFGerm hD) := Module.compHom _ (algebraMap ℚ ℝ)
private noncomputable instance : IsScalarTower ℚ ℝ (AnalyticVFGerm hD) :=
  ⟨fun q r x ↦ mul_smul (algebraMap ℚ ℝ q) r x⟩
private noncomputable def anLB (hD : IsOpen D) (f g : AnalyticVF D) : AnalyticVF D :=
  ⟨VectorField.lieBracket ℝ f.1 g.1, by
    simpa only [vfIteratedBracketRight_cons_cons, vfIteratedBracketRight_singleton] using
      analyticOnNhd_vfIteratedBracketRight hD (fs := [f.1, g.1]) fun _ h ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> [exact f.2; exact g.2]⟩
private lemma AnalyticVF.cdAt (hD : IsOpen D) (f : AnalyticVF D) {x : E} (hx : x ∈ D) :
    ContDiffAt ℝ ω f.1 x := (f.2.contDiffOn hD.uniqueDiffOn).contDiffAt (hD.mem_nhds hx)
private noncomputable instance : LieRing (AnalyticVFGerm hD) :=
  { bracket := Quotient.map₂ (fun f g ↦ anLB hD f g) fun _ _ hf _ _ hg _ hx ↦
      Filter.EventuallyEq.lieBracket_vectorField_eq
        (eventuallyEq_of_mem (hD.mem_nhds hx) hf) (eventuallyEq_of_mem (hD.mem_nhds hx) hg)
    add_lie := fun u v w ↦ Quotient.inductionOn₃ u v w fun f g _ ↦ ag_eq fun _ hx ↦
      VectorField.lieBracket_add_left ((f.cdAt hD hx).differentiableAt (by simp))
        ((g.cdAt hD hx).differentiableAt (by simp))
    lie_add := fun u v w ↦ Quotient.inductionOn₃ u v w fun _ g h ↦ ag_eq fun _ hx ↦
      VectorField.lieBracket_add_right ((g.cdAt hD hx).differentiableAt (by simp))
        ((h.cdAt hD hx).differentiableAt (by simp))
    lie_self := fun u ↦ Quotient.inductionOn u fun _ ↦ ag_eq fun _ _ ↦ by simp [anLB]
    leibniz_lie := fun u v w ↦ Quotient.inductionOn₃ u v w fun f g h ↦ ag_eq fun _ hx ↦
      VectorField.leibniz_identity_lieBracket (by simp) (f.cdAt hD hx) (g.cdAt hD hx)
        (h.cdAt hD hx) }
private noncomputable instance : LieAlgebra ℝ (AnalyticVFGerm hD) :=
  { lie_smul := fun _ u v ↦ Quotient.inductionOn₂ u v fun _ g ↦ ag_eq fun _ hx ↦
      VectorField.lieBracket_const_smul_right ((g.cdAt hD hx).differentiableAt (by simp)) }
private noncomputable def evalAnalyticGerm {x : E} (hx : x ∈ D) : AnalyticVFGerm hD →ₗ[ℝ] E :=
  { toFun := Quotient.lift (fun f ↦ f.1 x) fun _ _ h ↦ h hx
    map_add' := fun u v ↦ Quotient.inductionOn₂ u v fun _ _ ↦ rfl
    map_smul' := fun _ u ↦ Quotient.inductionOn u fun _ ↦ rfl }
private lemma analyticVFGerm_ext {u v : AnalyticVFGerm hD} :
    (∀ ⦃x⦄ (hx : x ∈ D), evalAnalyticGerm (hD := hD) hx u = evalAnalyticGerm (hD := hD) hx v) →
      u = v := Quotient.inductionOn₂ u v fun _ _ h ↦ Quotient.sound h
private noncomputable def toSmoothGerm {x₀ : E} (hx₀ : x₀ ∈ D) :
    AnalyticVFGerm hD →ₗ⁅ℝ⁆ SmoothVFGermAt x₀ :=
  { toFun := Quotient.lift (fun V ↦ mkGermAt V.1 ((V.cdAt hD hx₀).of_le le_top))
      fun _ _ h ↦ mkGermAt_eq_of_eventuallyEq (eventuallyEq_of_mem (hD.mem_nhds hx₀) h)
    map_add' := fun u v ↦ Quotient.inductionOn₂ u v fun _ _ ↦ sg_eq fun _ ↦ rfl
    map_smul' := fun _ u ↦ Quotient.inductionOn u fun _ ↦ sg_eq fun _ ↦ rfl
    map_lie' := fun {u v} ↦ Quotient.inductionOn₂ u v fun _ _ ↦ sg_eq fun _ ↦ rfl }
private lemma iteratedLieBracketRight_analyticGerm (fs : List (AnalyticVF D)) :
    iteratedLieBracketRight (fs.map (mkAnalyticGerm hD)) =
      mkAnalyticGerm hD ⟨vfIteratedBracketRight (fs.map Subtype.val),
        analyticOnNhd_vfIteratedBracketRight hD fun _ hg ↦ by
          obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg; exact f.2⟩ := by
  induction fs with
  | nil =>
    refine analyticVFGerm_ext fun x _ ↦ ?_
    rw [List.map_nil, iteratedLieBracketRight_nil, map_zero]
    change (0 : E) = vfIteratedBracketRight [] x; rw [vfIteratedBracketRight_nil]; rfl
  | cons f rest ih =>
    cases rest with
    | nil =>
      refine analyticVFGerm_ext fun _ _ ↦ ?_
      rw [List.map_singleton, iteratedLieBracketRight_singleton]
      change f.1 _ = vfIteratedBracketRight [f.1] _
      rw [vfIteratedBracketRight_singleton]
    | cons _ _ =>
      simp only [List.map_cons, iteratedLieBracketRight_cons_cons,
        vfIteratedBracketRight_cons_cons] at ih ⊢; rw [ih]; rfl
private lemma bchDynkinHomog_analyticGerm (d : ℕ) (X Y : AnalyticVF D) :
    bchDynkinHomog d (mkAnalyticGerm hD X) (mkAnalyticGerm hD Y) =
      mkAnalyticGerm hD ⟨vfBchDynkinHomog d X.1 Y.1,
        analyticOnNhd_vfBchDynkinHomog hD d X.2 Y.2⟩ := by
  refine analyticVFGerm_ext fun x hx ↦ ?_
  have hsum (l : List (AnalyticVFGerm hD)) :
      evalAnalyticGerm (hD := hD) hx l.sum = (l.map (evalAnalyticGerm (hD := hD) hx)).sum := by
    induction l <;> simp [*]
  rw [bchDynkinHomog_def, hsum]; change _ = vfBchDynkinHomog d X.1 Y.1 x
  rw [vfBchDynkinHomog_apply]; congr 1; simp only [List.map_map, Function.comp_def]
  refine List.map_congr_left fun rs _ ↦ ?_
  rw [← algebraMap_smul (R := ℚ) ℝ, map_smul, ← map_dynkinWordList (mkAnalyticGerm hD),
    iteratedLieBracketRight_analyticGerm]
  change (algebraMap ℚ ℝ (dynkinTermCoeff rs)) • vfIteratedBracketRight _ x = _
  rw [map_dynkinWordList]; rfl
private lemma bchDynkinTrunc_analyticGerm (M : ℕ) (X Y : AnalyticVF D) :
    bchDynkinTrunc M (mkAnalyticGerm hD X) (mkAnalyticGerm hD Y) =
      mkAnalyticGerm hD ⟨bchStepVF M X.1 Y.1, analyticOnNhd_bchStepVF hD M X.2 Y.2⟩ := by
  refine analyticVFGerm_ext fun x hx ↦ ?_
  rw [bchDynkinTrunc_def, map_sum]; change _ = bchStepVF M X.1 Y.1 x; rw [bchStepVF_apply]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [bchDynkinHomog_analyticGerm]; rfl
private lemma foldl_bchDynkinTrunc_analyticGerm (M : ℕ) :
    ∀ (ys : List (AnalyticVF D)) (acc : AnalyticVF D),
      (ys.map (mkAnalyticGerm hD)).foldl (bchDynkinTrunc M) (mkAnalyticGerm hD acc) =
        mkAnalyticGerm hD ⟨(ys.map Subtype.val).foldl (bchStepVF M) acc.1, by
          induction ys generalizing acc with
          | nil => exact acc.2
          | cons y _ ih => exact ih ⟨_, analyticOnNhd_bchStepVF hD M acc.2 y.2⟩⟩
  | [], _ => rfl
  | y :: ys, acc => by
    simp only [List.map_cons, List.foldl_cons, bchDynkinTrunc_analyticGerm]
    exact foldl_bchDynkinTrunc_analyticGerm M ys ⟨_, analyticOnNhd_bchStepVF hD M acc.2 y.2⟩
private lemma bchMultiStepLie_analyticGerm (M : ℕ) (fs : List (AnalyticVF D)) :
    bchMultiStepLie M (fs.map (mkAnalyticGerm hD)) =
      mkAnalyticGerm hD ⟨bchMultiStepVF M (fs.map Subtype.val),
        analyticOnNhd_bchMultiStepVF hD M fun _ hg ↦ by
          obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg; exact f.2⟩ := by
  cases fs with
  | nil =>
    refine analyticVFGerm_ext fun _ _ ↦ ?_
    rw [List.map_nil, bchMultiStepLie_nil, map_zero]
    change (0 : E) = bchMultiStepVF M [] _; simp
  | cons f rest =>
    refine analyticVFGerm_ext fun x _ ↦ ?_
    rw [List.map_cons, bchMultiStepLie_def]; dsimp only
    rw [foldl_bchDynkinTrunc_analyticGerm]
    change (rest.map Subtype.val).foldl (bchStepVF M) f.1 x =
      bchMultiStepVF M (List.map Subtype.val (f :: rest)) x
    rw [List.map_cons, bchMultiStepVF_def]
end AnalyticGermInst

/-- Exact degree-`1` vector-field Dynkin term `vfBchDynkinHomog 1 X Y x = X x + Y x`. -/
theorem vfBchDynkinHomog_one {D : Set E} (hD : IsOpen D) {X Y : E → E}
    (hX : AnalyticOnNhd ℝ X D) (hY : AnalyticOnNhd ℝ Y D) {x : E} (hx : x ∈ D) :
    vfBchDynkinHomog 1 X Y x = X x + Y x :=
  (congrArg (evalAnalyticGerm (hD := hD) hx)
    ((bchDynkinHomog_analyticGerm (hD := hD) 1 ⟨X, hX⟩ ⟨Y, hY⟩).symm.trans
      (bchDynkinHomog_one _ _))).trans (map_add _ _ _)

/-- Exact degree-`2` vector-field Dynkin term `vfBchDynkinHomog 2 X Y x = (1/2) • [X, Y] x`. -/
theorem vfBchDynkinHomog_two {D : Set E} (hD : IsOpen D) {X Y : E → E}
    (hX : AnalyticOnNhd ℝ X D) (hY : AnalyticOnNhd ℝ Y D) {x : E} (hx : x ∈ D) :
    vfBchDynkinHomog 2 X Y x = (1 / 2 : ℝ) • VectorField.lieBracket ℝ X Y x := by
  have h := congrArg (evalAnalyticGerm (hD := hD) hx)
    ((bchDynkinHomog_analyticGerm (hD := hD) 2 ⟨X, hX⟩ ⟨Y, hY⟩).symm.trans
      (bchDynkinHomog_two _ _))
  rwa [← algebraMap_smul ℝ (1 / 2 : ℚ), map_smul,
    show algebraMap ℚ ℝ (1 / 2) = (1 / 2 : ℝ) by norm_num] at h

/-- Polynomial `τ`-decomposition of `bchSwitchedVF M α τ f` on an open set `D` with analytic
coefficients `W k` and matching formal Lie series `V : PolyLie (SmoothVFGermAt x₀)`. -/
theorem bchSwitchedVF_poly_decomp {D : Set E} (hD : IsOpen D) (M : ℕ) {N : ℕ}
    (α : Fin N → ℝ) {f : Fin N → E → E} (hf : ∀ k, AnalyticOnNhd ℝ (f k) D) {x₀ : E}
    (hx₀ : x₀ ∈ D) :
    ∃ (S : Finset ℕ) (W : ℕ → E → E) (hW : ∀ k, AnalyticOnNhd ℝ (W k) D)
      (V : PolyLie (SmoothVFGermAt x₀)),
      (∀ k ∈ S, 1 ≤ k) ∧ (∀ τ : ℝ, ∀ y ∈ D, bchSwitchedVF M α τ f y = ∑ k ∈ S, τ ^ k • W k y) ∧
      (∀ j : ℕ, V.toFinsupp j = if j ∈ S then mkGermAt (W j)
        (((hW j).contDiffOn hD.uniqueDiffOn).contDiffAt (hD.mem_nhds hx₀) |>.of_le le_top)
        else 0) ∧
      V = bchMultiStepLie M (List.ofFn fun k ↦ singlePoly one_ne_zero
        (α k • mkGermAt (f k) (((hf k).contDiffOn hD.uniqueDiffOn).contDiffAt
          (hD.mem_nhds hx₀) |>.of_le le_top))) := by
  let g : Fin N → AnalyticVF D := fun k ↦ ⟨f k, hf k⟩
  let P_an : PolyLie (AnalyticVFGerm hD) :=
    bchMultiStepLie M (List.ofFn fun k ↦ singlePoly one_ne_zero (α k • mkAnalyticGerm hD (g k)))
  let W : ℕ → E → E := fun k ↦ (Quotient.out (P_an.toFinsupp k)).1
  have hW : ∀ k, AnalyticOnNhd ℝ (W k) D := fun k ↦ (Quotient.out (P_an.toFinsupp k)).2
  let S := P_an.toFinsupp.support
  refine ⟨S, W, hW, mapPolyLie (toSmoothGerm hx₀) P_an,
    fun k hk ↦ Nat.pos_of_ne_zero fun hk0 ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only [S] at hk; rw [Finsupp.mem_support_iff, hk0] at hk; exact hk P_an.coeff_zero
  · intro τ y hy
    have heval : evalPoly τ P_an =
        bchMultiStepLie M (List.ofFn fun k ↦ (α k * τ) • mkAnalyticGerm hD (g k)) := by
      dsimp only [P_an]; rw [map_bchMultiStepLie (R := ℝ) (evalPoly τ), List.map_ofFn]
      refine congrArg (bchMultiStepLie M) (congrArg List.ofFn (funext fun k ↦ ?_))
      change (Finsupp.single 1 (α k • mkAnalyticGerm hD (g k))).sum (fun j v ↦ τ ^ j • v) = _
      rw [Finsupp.sum_single_index (h := fun j v ↦ τ ^ j • v) (smul_zero _), pow_one,
        smul_smul, mul_comm]
    let gτ : Fin N → AnalyticVF D :=
      fun k ↦ ⟨fun z ↦ (α k * τ) • f k z, analyticOnNhd_const.smul (hf k)⟩
    have hsw_germ : evalPoly τ P_an =
        mkAnalyticGerm hD ⟨bchSwitchedVF M α τ f, analyticOnNhd_bchSwitchedVF hD M α τ hf⟩ := by
      rw [heval, show (List.ofFn fun k : Fin N ↦ (α k * τ) • mkAnalyticGerm hD (g k)) =
          (List.ofFn gτ).map (mkAnalyticGerm hD) by rw [List.map_ofFn]; rfl,
        bchMultiStepLie_analyticGerm]
      refine analyticVFGerm_ext fun z _ ↦ ?_
      change bchMultiStepVF M (List.map Subtype.val (List.ofFn gτ)) z = bchSwitchedVF M α τ f z
      rw [List.map_ofFn, bchSwitchedVF_apply]; rfl
    have hev := congrArg (evalAnalyticGerm (hD := hD) hy) hsw_germ
    change evalAnalyticGerm (hD := hD) hy (∑ k ∈ S, τ ^ k • P_an.toFinsupp k) =
      bchSwitchedVF M α τ f y at hev
    rw [← hev, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul]; congr 1
    exact (congrArg (evalAnalyticGerm (hD := hD) hy) (Quotient.out_eq (P_an.toFinsupp k))).symm
  · intro j; change toSmoothGerm hx₀ (P_an.toFinsupp j) = _
    by_cases hj : j ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, ← Quotient.out_eq (P_an.toFinsupp j)]; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, Finsupp.notMem_support_iff.mp hj, map_zero]
  · dsimp only [P_an]
    rw [map_bchMultiStepLie (R := ℝ) (mapPolyLie (toSmoothGerm hx₀)), List.map_ofFn]
    refine congrArg (bchMultiStepLie M) (congrArg List.ofFn (funext fun k ↦ PolyLie.ext <|
      Finsupp.ext fun j ↦ ?_))
    change toSmoothGerm hx₀ ((singlePoly one_ne_zero (α k • mkAnalyticGerm hD (g k))).toFinsupp j) =
      (singlePoly one_ne_zero _).toFinsupp j
    dsimp only [singlePoly]; by_cases hj1 : j = 1
    · subst hj1; change toSmoothGerm hx₀ (Finsupp.single 1 _ 1) = Finsupp.single 1 _ 1
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same, map_smul]; rfl
    · change toSmoothGerm hx₀ (Finsupp.single 1 _ j) = Finsupp.single 1 _ j
      rw [Finsupp.single_eq_of_ne hj1, Finsupp.single_eq_of_ne hj1, map_zero]
end AnalyticAndPolyLie
end AlgebraicJet

/-! ### 3. Smooth Pullback Jets and Composition Theorem -/

section SmoothPullback

private lemma mem_nhds_prod_split {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {a : α} {b : β} {s : Set (α × β)} (hs : s ∈ 𝓝 (a, b)) :
    ∃ A ∈ 𝓝 a, ∃ B ∈ 𝓝 b, A ×ˢ B ⊆ s :=
  Filter.mem_prod_iff.mp (nhds_prod_eq (x := a) (y := b) ▸ hs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `γ x → y₀` and `y₀` maps `T` into open `U`, then `γ x` maps `T` into `U` near `x₀`. -/
private lemma eventually_forall_mem_cmap {X T F : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [CompactSpace T] [NormedAddCommGroup F] {γ : X → C(T, F)} {x₀ : X} {y₀ : C(T, F)}
    (hγ : Tendsto γ (𝓝 x₀) (𝓝 y₀)) {U : Set F} (hU : IsOpen U) (h0 : ∀ t, y₀ t ∈ U) :
    ∀ᶠ x in 𝓝 x₀, ∀ t : T, γ x t ∈ U :=
  (hγ.eventually (ContinuousMap.eventually_mapsTo isCompact_univ hU fun t _ ↦ h0 t)).mono
    fun _ hx t ↦ hx (mem_univ t)

private noncomputable def fstDerivStep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ × E → F) (p : ℝ × E) : F := fderiv ℝ h p ((1 : ℝ), (0 : E))

private lemma contDiffOn_fstDerivStep_iterate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} {U : Set E} (hU : IsOpen U) {h : ℝ × E → F} {n j : ℕ}
    (hh : ContDiffOn ℝ ((n + j : ℕ) : ℕ∞ω) h (Ioo (-r) r ×ˢ U)) :
    ContDiffOn ℝ (n : ℕ∞ω) (fstDerivStep^[j] h) (Ioo (-r) r ×ˢ U) ∧ ∀ p ∈ Ioo (-r) r ×ˢ U,
      iteratedDeriv j (fun σ ↦ h (σ, p.2)) p.1 = (fstDerivStep^[j] h) p := by
  induction j generalizing n with
  | zero => exact ⟨hh, fun _ _ ↦ by simp⟩
  | succ j ih =>
    obtain ⟨hH, hiter⟩ := ih (n := n + 1) (by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hh)
    set H := fstDerivStep^[j] h; rw [Function.iterate_succ_apply']
    refine ⟨(hH.fderiv_of_isOpen (isOpen_Ioo.prod hU) (m := (n : ℕ∞ω)) (by norm_cast)).clm_apply
      contDiffOn_const, fun p hp ↦ ?_⟩
    have hev : iteratedDeriv j (fun σ ↦ h (σ, p.2)) =ᶠ[𝓝 p.1] fun σ ↦ H (σ, p.2) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp.1) fun σ hσ ↦ hiter (σ, p.2) ⟨hσ, hp.2⟩
    have hda : HasDerivAt (fun σ ↦ H (σ, p.2)) (fderiv ℝ H p (1, 0)) p.1 :=
      ((hH.differentiableOn (by simp) p hp).differentiableAt ((isOpen_Ioo.prod hU).mem_nhds hp)
        ).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    rw [iteratedDeriv_succ, hev.deriv_eq, hda.deriv]; rfl

private lemma exists_rect_cd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : ℝ × E → F} {x₀ : E} {m : ℕ} (hh : ContDiffAt ℝ ∞ h (0, x₀)) :
    ∃ r > 0, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ (m : ℕ∞ω) h (Ioo (-r) r ×ˢ U) := by
  obtain ⟨_, hu_o, hp₀, hu_cd⟩ :=
    (hh.of_le (by simp : (m : ℕ∞ω) ≤ ∞)).contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ _), univ_inter] at hu_cd
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_split (hu_o.mem_nhds hp₀)
  obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨U, hUB, hUo, hx₀U⟩ := mem_nhds_iff.mp hB
  exact ⟨r, hr, U, hUo, hx₀U, hu_cd.mono (Subset.trans (prod_mono (fun t ht ↦ hrA
    (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht)) hUB) hAB)⟩

/-- Smoothness in `y` at `x₀` of the `j`-th `τ`-derivative at `τ = 0` of a `C^∞` map `h`. -/
theorem cd_iteratedDeriv_snd {x₀ : E} {h : ℝ × E → ℝ} (hh : ContDiffAt ℝ ∞ h (0, x₀))
    (j : ℕ) : ContDiffAt ℝ ∞ (fun y ↦ iteratedDeriv j (fun τ ↦ h (τ, y)) 0) x₀ := by
  rw [contDiffAt_infty]; intro n
  obtain ⟨r, hr, U, hU, hx₀U, hcd⟩ := exists_rect_cd (m := n + j) hh
  obtain ⟨hH, hiter⟩ := contDiffOn_fstDerivStep_iterate hU hcd
  exact ((hH.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨neg_lt_zero.mpr hr, hr⟩, hx₀U⟩)).comp
    x₀ (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hx₀U) fun y hy ↦
      hiter (0, y) ⟨⟨neg_lt_zero.mpr hr, hr⟩, hy⟩)

private lemma taylor_poly_sub_isBigO {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 < r) {K : ℕ} {f : ℝ → F} (hf : ContDiffOn ℝ (K + 1 : ℕ) f (Ioo (-r) r)) :
    (fun τ ↦ f τ - ∑ i ∈ Finset.range (K + 1),
        ((Nat.factorial i : ℝ)⁻¹ * τ ^ i) • iteratedDeriv i f 0) =O[𝓝[>] (0 : ℝ)]
      fun τ ↦ τ ^ (K + 1) := by
  let δ := r / 2; have hδ : 0 < δ := half_pos hr
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (a := 0) (b := δ) (hf.mono fun s hs ↦
    ⟨by linarith [hs.1, hr], hs.2.trans_lt (half_lt_self hr)⟩)
  refine Asymptotics.isBigO_iff.mpr ⟨|C| + 1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with τ hτ
  have hrem := hC τ (Ioo_subset_Icc_self hτ); rw [taylor_within_apply] at hrem
  have htay : (∑ i ∈ Finset.range (K + 1), ((Nat.factorial i : ℝ)⁻¹ * (τ - 0) ^ i) •
      iteratedDerivWithin i f (Icc 0 δ) 0) =
      ∑ i ∈ Finset.range (K + 1), ((Nat.factorial i : ℝ)⁻¹ * τ ^ i) • iteratedDeriv i f 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' : i ≤ K + 1 := by have := Finset.mem_range.mp hi; omega
      rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ)
        ((hf.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr, hr⟩)).of_le (by norm_cast))
        (left_mem_Icc.mpr hδ.le)]
  rw [htay, sub_zero] at hrem; rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτ.1.le _)]
  exact hrem.trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith))
    (pow_nonneg hτ.1.le _))

/-- Vanishing of right-sided `O(τ^{M+1})` remainder forces derivatives `0..M` at `0` to vanish. -/
theorem iteratedDeriv_eq_zero_of_isBigO_nhdsGT {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {M : ℕ} (hf : ContDiffAt ℝ (M + 1 : ℕ) f 0)
    (hO : f =O[𝓝[>] (0 : ℝ)] fun τ ↦ τ ^ (M + 1)) : ∀ j ≤ M, iteratedDeriv j f 0 = 0 := by
  intro j hj; induction j using Nat.strong_induction_on with
  | ind j ih =>
    obtain ⟨u, huo, h0u, hucd⟩ := (hf.of_le (by norm_cast; omega :
      ((j + 1 : ℕ) : ℕ∞ω) ≤ (M + 1 : ℕ))).contDiffOn' le_rfl (by simp)
    rw [insert_eq_of_mem (mem_univ _), univ_inter] at hucd
    obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp (huo.mem_nhds h0u)
    have hrem := taylor_poly_sub_isBigO hr (hucd.mono fun τ hτ ↦
      hru (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hτ))
    have hsum (τ : ℝ) : (∑ i ∈ Finset.range (j + 1),
        ((Nat.factorial i : ℝ)⁻¹ * τ ^ i) • iteratedDeriv i f 0) =
        ((Nat.factorial j : ℝ)⁻¹ * τ ^ j) • iteratedDeriv j f 0 := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ ?_, zero_add]
      have hij : i < j := Finset.mem_range.mp hi; rw [ih i hij (hij.le.trans hj), smul_zero]
    have hO_j : f =O[𝓝[>] (0 : ℝ)] fun τ ↦ τ ^ (j + 1) :=
      hO.trans (Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos)
        fun τ hτ ↦ by
          rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτ.1.le _),
            abs_of_nonneg (pow_nonneg hτ.1.le _)]
          exact pow_le_pow_of_le_one hτ.1.le hτ.2.le (by omega)⟩)
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp ((hO_j.sub (by simpa only [hsum] using hrem)).congr'
      (Eventually.of_forall fun _ ↦ sub_sub_cancel _ _) EventuallyEq.rfl)
    have hbd : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖(Nat.factorial j : ℝ)⁻¹ • iteratedDeriv j f 0‖ ≤ C * τ := by
      filter_upwards [hC, self_mem_nhdsWithin] with τ hτ (hτp : 0 < τ)
      have hp : 0 < τ ^ j := pow_pos hτp j
      rw [mul_comm, mul_smul, norm_smul, Real.norm_of_nonneg hp.le, pow_succ', Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hτp.le hp.le)] at hτ
      exact le_of_mul_le_mul_left (by linarith) hp
    have htend : Tendsto (fun τ : ℝ ↦ C * τ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ C) (𝓝 0) (𝓝 C)).mul
        continuousAt_id.tendsto).mono_left nhdsWithin_le_nhds
    exact (smul_eq_zero.mp (norm_le_zero_iff.mp
      (le_of_tendsto_of_tendsto tendsto_const_nhds htend hbd))).resolve_left (by positivity)

private lemma exists_uniform_taylor_bound {x₀ : E} {h : ℝ × E → ℝ}
    (hh : ContDiffAt ℝ ∞ h (0, x₀)) (M : ℕ) :
    ∃ δ > 0, ∃ ρ > 0, ∃ C : ℝ, ∀ y ∈ Metric.ball x₀ ρ, ∀ τ ∈ Icc 0 δ,
      ‖h (τ, y) - ∑ m ∈ Finset.range (M + 1),
        ((Nat.factorial m : ℝ)⁻¹ * τ ^ m) * iteratedDeriv m (fun σ ↦ h (σ, y)) 0‖ ≤
          C * τ ^ (M + 1) := by
  obtain ⟨r, hr, U, hU, hx₀U, hcd⟩ := exists_rect_cd (m := 0 + (M + 1)) hh
  obtain ⟨hH, hiter⟩ := contDiffOn_fstDerivStep_iterate hU hcd; set H := fstDerivStep^[M + 1] h
  have hp₀ : ((0 : ℝ), x₀) ∈ Ioo (-r) r ×ˢ U := ⟨⟨neg_lt_zero.mpr hr, hr⟩, hx₀U⟩
  have hH_bd : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ‖H p‖ ≤ ‖H (0, x₀)‖ + 1 :=
    (Metric.tendsto_nhds.mp (hH.continuousOn.continuousAt
      ((isOpen_Ioo.prod hU).mem_nhds hp₀)) 1 one_pos).mono fun p hp ↦ by
        rw [dist_eq_norm] at hp; have htri := norm_add_le (H (0, x₀)) (H p - H (0, x₀))
        rw [add_sub_cancel] at htri; linarith
  obtain ⟨A, hA, B, hB, hAB⟩ :=
    mem_nhds_prod_split (Filter.inter_mem hH_bd ((isOpen_Ioo.prod hU).mem_nhds hp₀))
  obtain ⟨δ₀, hδ₀, hδ₀A⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨ρ, hρ, hρB⟩ := Metric.mem_nhds_iff.mp hB
  let δ := min (r / 2) (δ₀ / 2); have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hδ₀)
  refine ⟨δ, hδ, ρ, hρ, (‖H (0, x₀)‖ + 1) / (Nat.factorial M : ℝ), fun y hy τ hτ ↦ ?_⟩
  have hyU : y ∈ U := (hAB (mk_mem_prod (hδ₀A (Metric.mem_ball_self hδ₀)) (hρB hy))).2.2
  have hsub : Icc 0 δ ⊆ Ioo (-r) r := fun σ hσ ↦
    ⟨by linarith [hσ.1, hr], hσ.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))⟩
  have hfy : ContDiffOn ℝ (M + 1 : ℕ) (fun s ↦ h (s, y)) (Ioo (-r) r) :=
    (hcd.of_le (by norm_cast; omega)).comp (contDiffOn_id.prodMk contDiffOn_const)
      fun s hs ↦ ⟨hs, hyU⟩
  have hC : ∀ σ ∈ Icc 0 δ, ‖iteratedDerivWithin (M + 1) (fun s ↦ h (s, y)) (Icc 0 δ) σ‖ ≤
      ‖H (0, x₀)‖ + 1 := fun σ hσ ↦ by
    have hσ_ball : σ ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hσ.1]
      exact hσ.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₀))
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ)
      (hfy.contDiffAt (isOpen_Ioo.mem_nhds (hsub hσ))) hσ, hiter (σ, y) ⟨hsub hσ, hyU⟩]
    exact (hAB (mk_mem_prod (hδ₀A hσ_ball) (hρB hy))).1
  have hrem := taylor_mean_remainder_bound (hfy.mono hsub) hτ hC
  rw [taylor_within_apply] at hrem
  have htay : (∑ m ∈ Finset.range (M + 1), ((Nat.factorial m : ℝ)⁻¹ * (τ - 0) ^ m) •
      iteratedDerivWithin m (fun s ↦ h (s, y)) (Icc 0 δ) 0) = ∑ m ∈ Finset.range (M + 1),
        ((Nat.factorial m : ℝ)⁻¹ * τ ^ m) * iteratedDeriv m (fun s ↦ h (s, y)) 0 :=
    Finset.sum_congr rfl fun m hm ↦ by
      have hm' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ)
        ((hfy.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr, hr⟩)).of_le
          (by norm_cast; omega)) (left_mem_Icc.mpr hδ.le), smul_eq_mul]
  rw [htay, sub_zero] at hrem; exact hrem.trans_eq (by ring)

/-- Smoothness of `fun p ↦ φ (g p)` at `(0, x₀)` when `g (0, x₀) = x₀`. -/
theorem cd_comp_pull {x₀ : E} {g : ℝ × E → E} (hg : ContDiffAt ℝ ∞ g (0, x₀))
    (hg₀ : g (0, x₀) = x₀) {φ : E → ℝ} (hφ : ContDiffAt ℝ ∞ φ x₀) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ φ (g p)) (0, x₀) :=
  (show ContDiffAt ℝ ∞ φ (g (0, x₀)) by rwa [hg₀]).comp (0, x₀) hg

private lemma contDiffAt_slice_comp {x₀ : E} {g : ℝ × E → E} (hg : ContDiffAt ℝ ∞ g (0, x₀))
    (hg₀ : g (0, x₀) = x₀) {φ : E → ℝ} (hφ : ContDiffAt ℝ ∞ φ x₀) (m : ℕ) :
    ∃ r > 0, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧
      ∀ y ∈ U, ContDiffOn ℝ (m : ℕ∞ω) (fun τ ↦ φ (g (τ, y))) (Ioo (-r) r) := by
  obtain ⟨r, hr, U, hU, hxU, hcd⟩ := exists_rect_cd (m := m) (cd_comp_pull hg hg₀ hφ)
  exact ⟨r, hr, U, hU, hxU, fun y hy ↦ hcd.comp (contDiffOn_id.prodMk contDiffOn_const)
    fun _ hτ ↦ ⟨hτ, hy⟩⟩

/-- Order-`M` Taylor pullback operator series associated to a smooth map `(τ, x) ↦ g(τ, x)`
fixing `(0, x₀) ↦ x₀`. -/
noncomputable def flowPullbackJet {x₀ : E} (M : ℕ) (g : ℝ × E → E)
    (hg : ContDiffAt ℝ ∞ g (0, x₀)) (hg₀ : g (0, x₀) = x₀) :
    TruncSeries (Module.End ℝ (SmoothFunAt x₀)) (M + 1) :=
  ⟨fun j ↦
    { toFun := fun φ ↦ ⟨@Quotient.lift _ _ (smoothSetoid x₀ ℝ) (fun φ ↦ (mkGermAt
        (fun y ↦ (Nat.factorial j.1 : ℝ)⁻¹ * iteratedDeriv j.1 (fun τ ↦ φ.1 (g (τ, y))) 0)
        (contDiffAt_const.mul (cd_iteratedDeriv_snd (cd_comp_pull hg hg₀ φ.2) j.1))).toQuot)
        (fun φ ψ hφψ ↦ by
          obtain ⟨W, hW, hWo, hx₀W⟩ := mem_nhds_iff.mp hφψ
          obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_split
            (hg.continuousAt.preimage_mem_nhds (by rw [hg₀]; exact hWo.mem_nhds hx₀W))
          exact Quotient.sound (Filter.eventually_of_mem hB fun y hy ↦ by
            have hev : (fun τ ↦ φ.1 (g (τ, y))) =ᶠ[𝓝 0] fun τ ↦ ψ.1 (g (τ, y)) :=
              Filter.eventually_of_mem hA fun τ hτ ↦ hW (hAB (mk_mem_prod hτ hy))
            dsimp only; rw [hev.iteratedDeriv_eq])) φ.toQuot⟩
      map_add' := fun φ ψ ↦ by
        induction φ using SmoothGermAt.inductionOn with | h φ hφ =>
        induction ψ using SmoothGermAt.inductionOn with | h ψ hψ =>
        obtain ⟨r₁, hr₁, U₁, hU₁, hx₁, hcd₁⟩ := contDiffAt_slice_comp hg hg₀ hφ j.1
        obtain ⟨r₂, hr₂, U₂, hU₂, hx₂, hcd₂⟩ := contDiffAt_slice_comp hg hg₀ hψ j.1
        refine mkGermAt_eq_of_eventuallyEq (Filter.eventually_of_mem
          (Filter.inter_mem (hU₁.mem_nhds hx₁) (hU₂.mem_nhds hx₂)) fun y ⟨hy₁, hy₂⟩ ↦ ?_)
        change _ * iteratedDeriv j.1 ((fun τ ↦ φ (g (τ, y))) + fun τ ↦ ψ (g (τ, y))) 0 = _
        rw [iteratedDeriv_add ((hcd₁ y hy₁).contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr₁,
          hr₁⟩)) ((hcd₂ y hy₂).contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr₂, hr₂⟩)),
          mul_add]; rfl
      map_smul' := fun c φ ↦ by
        induction φ using SmoothGermAt.inductionOn with | h φ hφ =>
        obtain ⟨r₁, hr₁, U₁, hU₁, hx₁, hcd₁⟩ := contDiffAt_slice_comp hg hg₀ hφ j.1
        refine mkGermAt_eq_of_eventuallyEq (Filter.eventually_of_mem (hU₁.mem_nhds hx₁)
          fun y hy₁ ↦ ?_)
        change _ * iteratedDeriv j.1 (c • fun τ ↦ φ (g (τ, y))) 0 = c • (_ * _)
        rw [iteratedDeriv_const_smul ((hcd₁ y hy₁).contDiffAt (isOpen_Ioo.mem_nhds
          ⟨neg_lt_zero.mpr hr₁, hr₁⟩)) c, smul_eq_mul, smul_eq_mul]; ring }⟩

/-- Definitional expansion of `flowPullbackJet` at degree `j` on `mkGermAt φ hφ`. -/
theorem fpj_mkGerm {x₀ : E} (M : ℕ) (g : ℝ × E → E) (hg : ContDiffAt ℝ ∞ g (0, x₀))
    (hg₀ : g (0, x₀) = x₀) (j : Fin (M + 1)) {φ : E → ℝ} (hφ : ContDiffAt ℝ ∞ φ x₀) :
    ((flowPullbackJet M g hg hg₀).coeff j) (mkGermAt φ hφ) =
      mkGermAt (fun y ↦ (Nat.factorial j.1 : ℝ)⁻¹ * iteratedDeriv j.1 (fun τ ↦ φ (g (τ, y))) 0)
        (contDiffAt_const.mul (cd_iteratedDeriv_snd (cd_comp_pull hg hg₀ hφ) j.1)) := by
  dsimp only [flowPullbackJet]; rfl

private lemma triangle_sum_reindex {M : ℕ} {A : Type*} [AddCommMonoid A] (N : ℕ) (F : ℕ → ℕ → A)
    (hMN : M = N) :
    (∑ m ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N - m + 1), F (m + i) i) =
      ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (k + 1), F k i := by
  subst hMN; rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.1 + x.2, x.2⟩) (fun p ↦ ⟨p.1 - p.2, p.2⟩) (fun _ _ ↦ ?_)
    (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ hp ↦ ?_) (fun _ _ ↦ rfl) <;>
    simp only [Finset.mem_sigma, Finset.mem_range] at * <;> try omega
  · ext <;> simp
  · ext <;> simp [Nat.sub_add_cancel (Nat.lt_succ_iff.mp hp.2)]

/-- Contravariant jet composition law for `flowPullbackJet`:
`flowPullbackJet M (g₂ ∘_τ g₁) = flowPullbackJet M g₁ * flowPullbackJet M g₂`. -/
theorem flowPullbackJet_comp {x₀ : E} (M : ℕ) {g₁ g₂ : ℝ × E → E}
    (hg₁ : ContDiffAt ℝ ∞ g₁ (0, x₀)) (hg₁₀ : g₁ (0, x₀) = x₀)
    (hg₂ : ContDiffAt ℝ ∞ g₂ (0, x₀)) (hg₂₀ : g₂ (0, x₀) = x₀) :
    flowPullbackJet M (fun p ↦ g₂ (p.1, g₁ p))
        ((show ContDiffAt ℝ ∞ g₂ (0, g₁ (0, x₀)) by rwa [hg₁₀]).comp (0, x₀)
          (contDiffAt_fst.prodMk hg₁)) (by simp [hg₁₀, hg₂₀]) =
      flowPullbackJet M g₁ hg₁ hg₁₀ * flowPullbackJet M g₂ hg₂ hg₂₀ := by
  refine TruncSeries.ext <| funext fun k ↦ LinearMap.ext fun φ ↦ ?_
  induction φ using SmoothGermAt.inductionOn with | h φ hφ =>
  have h2_cd := cd_comp_pull hg₂ hg₂₀ hφ
  obtain ⟨δ₂, hδ₂, ρ, hρ, C₂, hrem₂⟩ := exists_uniform_taylor_bound h2_cd M
  let ψ (m : ℕ) (y : E) : ℝ :=
    (Nat.factorial m : ℝ)⁻¹ * iteratedDeriv m (fun σ ↦ φ (g₂ (σ, y))) 0
  have hψ_at (m : ℕ) : ContDiffAt ℝ ∞ (ψ m) x₀ :=
    contDiffAt_const.mul (cd_iteratedDeriv_snd h2_cd m)
  have hψ_cd (m : ℕ) : ContDiffAt ℝ ∞ (fun p ↦ ψ m (g₁ p)) (0, x₀) :=
    cd_comp_pull hg₁ hg₁₀ (hψ_at m)
  have hg₁₂ : ContDiffAt ℝ ∞ (fun p ↦ g₂ (p.1, g₁ p)) (0, x₀) :=
    (show ContDiffAt ℝ ∞ g₂ (0, g₁ (0, x₀)) by rwa [hg₁₀]).comp (0, x₀)
      (contDiffAt_fst.prodMk hg₁)
  obtain ⟨r₀, hr₀, U₀, hU₀, hx₀U₀, hcd₀⟩ :=
    contDiffAt_slice_comp hg₁₂ (by simp [hg₁₀, hg₂₀]) hφ (M + 1)
  obtain ⟨r₁, hr₁, U₁, hU₁, hx₀U₁, hcd₁⟩ := exists_rect_cd (m := 0) hg₁
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_split
    (hg₁.continuousAt.preimage_mem_nhds (by rw [hg₁₀]; exact Metric.ball_mem_nhds x₀ hρ))
  choose rm hrm Um hUm hx₀Um hcdm using fun m : ℕ ↦
    contDiffAt_slice_comp hg₁ hg₁₀ (hψ_at m) (M + 1)
  have hV : U₀ ∩ U₁ ∩ B ∩ ⋂ m ∈ Finset.range (M + 1), Um m ∈ 𝓝 x₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hU₀.mem_nhds hx₀U₀)
      (hU₁.mem_nhds hx₀U₁)) hB) ((Filter.biInter_mem (Finset.finite_toSet
        (Finset.range (M + 1)))).mpr fun m _ ↦ (hUm m).mem_nhds (hx₀Um m))
  have hRHS : ((flowPullbackJet M g₁ hg₁ hg₁₀ * flowPullbackJet M g₂ hg₂ hg₂₀).coeff k)
      (mkGermAt φ hφ) = mkGermAt (fun y ↦ ∑ i ∈ Finset.range (k.1 + 1),
        (Nat.factorial i : ℝ)⁻¹ * iteratedDeriv i (fun τ ↦ ψ (k.1 - i) (g₁ (τ, y))) 0)
        (ContDiffAt.sum fun i _ ↦
          contDiffAt_const.mul (cd_iteratedDeriv_snd (hψ_cd (k.1 - i)) i)) := by
    rw [ts_mul_c, LinearMap.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) (sum_mkGermAt (Finset.range (k.1 + 1))
      (fun i y ↦ (Nat.factorial i : ℝ)⁻¹ * iteratedDeriv i (fun τ ↦ ψ (k.1 - i) (g₁ (τ, y))) 0)
      fun i ↦ contDiffAt_const.mul (cd_iteratedDeriv_snd (hψ_cd (k.1 - i)) i))
    have hi' : i < M + 1 := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) k.isLt
    have hki : k.1 - i < M + 1 := lt_of_le_of_lt (Nat.sub_le _ _) k.isLt
    rw [extCoeff_lt _ hi', extCoeff_lt _ hki, mul_apply_eq_comp, fpj_mkGerm, fpj_mkGerm]
  change ((flowPullbackJet M _ hg₁₂ _).coeff k) (mkGermAt φ hφ) =
    ((flowPullbackJet M g₁ hg₁ hg₁₀ * flowPullbackJet M g₂ hg₂ hg₂₀).coeff k) (mkGermAt φ hφ)
  rw [fpj_mkGerm, hRHS]
  refine mkGermAt_eq_of_eventuallyEq (Filter.eventually_of_mem hV
    fun x ⟨⟨⟨hxU₀, hxU₁⟩, hxB⟩, hxm⟩ ↦ ?_)
  dsimp only
  let d (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1),
    (Nat.factorial i : ℝ)⁻¹ * iteratedDeriv i (fun τ ↦ ψ (j - i) (g₁ (τ, x))) 0
  let P (τ : ℝ) : ℝ := ∑ j ∈ Finset.range (M + 1), τ ^ j * d j
  let F (τ : ℝ) : ℝ := φ (g₂ (τ, g₁ (τ, x))) - P τ
  let T (m : ℕ) (τ : ℝ) : ℝ := ∑ i ∈ Finset.range (M - m + 1),
    τ ^ (m + i) * ((Nat.factorial i : ℝ)⁻¹ * iteratedDeriv i (fun s ↦ ψ m (g₁ (s, x))) 0)
  have h1_cd : ContDiffAt ℝ (M + 1 : ℕ) (fun τ ↦ φ (g₂ (τ, g₁ (τ, x)))) 0 :=
    (hcd₀ x hxU₀).contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr₀, hr₀⟩)
  have hP_cd : ContDiffAt ℝ (M + 1 : ℕ) P 0 :=
    ContDiffAt.sum fun j _ ↦ (contDiffAt_id.pow j).mul contDiffAt_const
  have hF_O : F =O[𝓝[>] (0 : ℝ)] fun τ ↦ τ ^ (M + 1) := by
    have hg₁_cont : ContinuousAt (fun τ ↦ g₁ (τ, x)) 0 :=
      (hcd₁.comp (contDiffOn_id.prodMk contDiffOn_const) fun τ (hτ : τ ∈ Ioo (-r₁) r₁) ↦
        ⟨hτ, hxU₁⟩).continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr₁, hr₁⟩)
    have hrem_O : (fun τ ↦ φ (g₂ (τ, g₁ (τ, x))) -
        ∑ m ∈ Finset.range (M + 1), τ ^ m * ψ m (g₁ (τ, x))) =O[𝓝[>] (0 : ℝ)]
        fun τ ↦ τ ^ (M + 1) := by
      refine Asymptotics.isBigO_iff.mpr ⟨C₂, ?_⟩
      filter_upwards [(hg₁_cont.tendsto.eventually (Metric.isOpen_ball.mem_nhds
        (hAB (mk_mem_prod (mem_of_mem_nhds hA) hxB)))).filter_mono nhdsWithin_le_nhds,
        Ioo_mem_nhdsGT hδ₂] with τ hτ_ball hτδ
      have hle := hrem₂ (g₁ (τ, x)) hτ_ball τ (Ioo_subset_Icc_self hτδ)
      rw [show (∑ m ∈ Finset.range (M + 1), ((Nat.factorial m : ℝ)⁻¹ * τ ^ m) *
          iteratedDeriv m (fun σ ↦ φ (g₂ (σ, g₁ (τ, x)))) 0) =
          ∑ m ∈ Finset.range (M + 1), τ ^ m * ψ m (g₁ (τ, x)) from
        Finset.sum_congr rfl fun m _ ↦ by dsimp only [ψ]; ring] at hle
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτδ.1.le _)] using hle
    have hterm_O : ∀ m ∈ Finset.range (M + 1),
        (fun τ ↦ τ ^ m * ψ m (g₁ (τ, x)) - T m τ) =O[𝓝[>] 0] fun τ ↦ τ ^ (M + 1) := fun m hm ↦ by
      have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hfm : ContDiffOn ℝ ((M - m) + 1 : ℕ) (fun s ↦ ψ m (g₁ (s, x))) (Ioo (-rm m) (rm m)) :=
        (hcdm m x (by simp only [Set.mem_iInter] at hxm; exact hxm m hm)).of_le
          (by norm_cast; omega)
      refine ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ m) (𝓝[>] 0)).mul
        (taylor_poly_sub_isBigO (hrm m) hfm)).congr (fun τ ↦ ?_) fun τ ↦ ?_
      · rw [mul_sub, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_eq_mul, pow_add]; ring
      · rw [← pow_add, show m + (M - m + 1) = M + 1 by omega]
    have hre (τ : ℝ) : (∑ m ∈ Finset.range (M + 1), T m τ) = P τ := by
      let G (j i : ℕ) : ℝ := τ ^ j * ((Nat.factorial i : ℝ)⁻¹ *
        iteratedDeriv i (fun s ↦ ψ (j - i) (g₁ (s, x))) 0)
      have hG (m i : ℕ) : τ ^ (m + i) * ((Nat.factorial i : ℝ)⁻¹ *
          iteratedDeriv i (fun s ↦ ψ m (g₁ (s, x))) 0) = G (m + i) i := by
        dsimp [G]; rw [Nat.add_sub_cancel]
      simp_rw [T, hG, triangle_sum_reindex M G rfl]; dsimp [P, d, G]; simp_rw [Finset.mul_sum]
    have hF_eq : F = (fun τ ↦ φ (g₂ (τ, g₁ (τ, x))) -
        ∑ m ∈ Finset.range (M + 1), τ ^ m * ψ m (g₁ (τ, x))) +
        ∑ m ∈ Finset.range (M + 1), fun τ ↦ τ ^ m * ψ m (g₁ (τ, x)) - T m τ := by
      ext τ; simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_sub_distrib, hre]
      dsimp [F]; ring
    rw [hF_eq]; exact hrem_O.add (Asymptotics.IsBigO.sum hterm_O)
  have hk_zero :=
    iteratedDeriv_eq_zero_of_isBigO_nhdsGT (h1_cd.sub hP_cd) hF_O k.1 (Nat.lt_succ_iff.mp k.isLt)
  rw [iteratedDeriv_fun_sub (h1_cd.of_le (by norm_cast; exact k.isLt.le))
    (hP_cd.of_le (by norm_cast; exact k.isLt.le)), sub_eq_zero] at hk_zero
  have hPk : iteratedDeriv k.1 P 0 = (Nat.factorial k.1 : ℝ) * d k.1 := by
    rw [show P = fun τ ↦ ∑ j ∈ Finset.range (M + 1), τ ^ j * d j from rfl,
      iteratedDeriv_fun_sum fun j _ ↦ (contDiffAt_id.pow j).mul contDiffAt_const,
      Finset.sum_eq_single k.1]
    · rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro j _ hjk; rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk, Nat.cast_zero, zero_mul]
    · intro hc; exact absurd (Finset.mem_range.mpr k.isLt) hc
  rw [hk_zero, hPk, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end SmoothPullback

end

end Papers.arxiv_2603_20935
