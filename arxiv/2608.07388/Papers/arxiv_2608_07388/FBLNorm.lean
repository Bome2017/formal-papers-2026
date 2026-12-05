module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Muñoz-Lahoz,
   "The Banach lattice Lean library", arXiv:2608.07388 (2026-08-20),
   https://arxiv.org/abs/2608.07388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import Papers.arxiv_2608_07388.LLexpr

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Construction and Norm Completeness of $\mathrm{FBL}[E]$ (`arxiv-2608.07388`)

Formalization of the Avilés–Rodríguez–Tradacete construction of the extended free norm, the
function Banach lattice $C_0$, the canonical evaluation map $\delta$, and the free Banach lattice
$\mathrm{FBL}[E]$ from Section 2.1 (`\label{sec:fbl}`, lines 252–300) of David Muñoz-Lahoz,
*The Banach lattice Lean library* (`arXiv:2608.07388`, `2026-08-20`).

## Main declarations

- **Dual unit ball**: `BanachLattice.DualUnitBall`, `BanachLattice.DualUnitBall.toStrongDual`,
  `BanachLattice.DualUnitBall.instTopologicalSpace`,
  `BanachLattice.DualUnitBall.instT2Space`, `BanachLattice.DualUnitBall.instCompactSpace`.
- **Extended free norm**: `BanachLattice.freeNormExt`, `BanachLattice.freeNormExt_def`,
  `BanachLattice.norm_le_freeNormExt`, `BanachLattice.freeNormExt_abs`,
  `BanachLattice.freeNormExt_mono_abs`, `BanachLattice.freeNormExt_add_le`,
  `BanachLattice.freeNormExt_smul`, `BanachLattice.freeNormExt_eq_zero_iff`.
- **Function space $C_0$**: `BanachLattice.FreeFunctionSpace`,
  `BanachLattice.FreeFunctionSpace.instNormedAddCommGroup`,
  `BanachLattice.FreeFunctionSpace.instNormedSpace`, `BanachLattice.FreeFunctionSpace.instLattice`,
  `BanachLattice.FreeFunctionSpace.instIsOrderedAddMonoid`,
  `BanachLattice.FreeFunctionSpace.instPosSMulMono`,
  `BanachLattice.FreeFunctionSpace.instHasSolidNorm`,
  `BanachLattice.FreeFunctionSpace.instCompleteSpace`.
- **Canonical embedding and $\mathrm{FBL}[E]$**: `BanachLattice.dualEval`,
  `BanachLattice.norm_dualEval`, `BanachLattice.FBL`, `BanachLattice.FBL.instNormedAddCommGroup`,
  `BanachLattice.FBL.instNormedSpace`, `BanachLattice.FBL.instCompleteSpace`,
  `BanachLattice.FBL.instLattice`, `BanachLattice.FBL.instIsOrderedAddMonoid`,
  `BanachLattice.FBL.instPosSMulMono`, `BanachLattice.FBL.instHasSolidNorm`,
  `BanachLattice.FBL.of`.

## Source correspondence

- Section 2.1 (`\label{sec:fbl}`, `main.tex` lines 252–300):
  - `freeNormExt` (Definition, L265): `BanachLattice.freeNormExt`.
  - `instBanachLatticeFunctionSpace` (Proposition, L277): `BanachLattice.FreeFunctionSpace`
    and its Banach-lattice instances.
  - `dualEval` (L290): `BanachLattice.dualEval`.
  - `FBL`, `instBanachLatticeFBL` (L293–295): `BanachLattice.FBL` and its Banach-lattice
    instances.
  - `of`, `ofLinearIsometry` (L298–300): `BanachLattice.FBL.of`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_07388

namespace BanachLattice

/-! ### 1. The Weak-$*$ Compact Dual Unit Ball -/

section DualBall

/-- The closed unit ball $B_{E^*}$ in the dual of a real normed space `E`, endowed with the
weak-$*$ topology inherited from `WeakDual ℝ E`. -/
def DualUnitBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  { x' : WeakDual ℝ E // ‖WeakDual.toStrongDual x'‖ ≤ 1 }

namespace DualUnitBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extensionality for `DualUnitBall E`. -/
@[ext] theorem ext {x' y' : DualUnitBall E} (h : x'.1 = y'.1) : x' = y' := Subtype.ext h

/-- View an element of `DualUnitBall E` as a strong dual functional on `E`. -/
noncomputable def toStrongDual (x' : DualUnitBall E) : StrongDual ℝ E := WeakDual.toStrongDual x'.1

/-- Every element of `DualUnitBall E` has operator norm at most `1`. -/
theorem norm_toStrongDual_le (x' : DualUnitBall E) : ‖x'.toStrongDual‖ ≤ 1 := x'.2

/-- Weak-$*$ subspace topology on `DualUnitBall E`. -/
instance instTopologicalSpace : TopologicalSpace (DualUnitBall E) :=
  inferInstanceAs (TopologicalSpace { x' : WeakDual ℝ E // ‖WeakDual.toStrongDual x'‖ ≤ 1 })

/-- `DualUnitBall E` is Hausdorff. -/
instance instT2Space : T2Space (DualUnitBall E) :=
  inferInstanceAs (T2Space { x' : WeakDual ℝ E // ‖WeakDual.toStrongDual x'‖ ≤ 1 })

/-- By the Banach–Alaoglu theorem, `DualUnitBall E` is compact in the weak-$*$ topology. -/
instance instCompactSpace : CompactSpace (DualUnitBall E) := by
  have hcp := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
  rw [show (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1 : Set _) =
    { x' : WeakDual ℝ E | ‖WeakDual.toStrongDual x'‖ ≤ 1 } by ext; simp [dist_zero_right]] at hcp
  exact isCompact_iff_compactSpace.mp hcp

noncomputable instance instZero : Zero (DualUnitBall E) := ⟨⟨0, by simp⟩⟩
noncomputable instance instInhabited : Inhabited (DualUnitBall E) := ⟨0⟩

/-- Evaluation at any fixed `x : E` is continuous on `DualUnitBall E`. -/
@[continuity, fun_prop]
theorem continuous_eval (x : E) : Continuous fun x' : DualUnitBall E ↦ x'.1 x :=
  (WeakDual.eval_continuous x).comp continuous_subtype_val

/-- Pointwise bound `|x'.1 x| ≤ ‖x‖` for every `x' : DualUnitBall E` and `x : E`. -/
theorem abs_apply_le_norm (x' : DualUnitBall E) (x : E) : |x'.1 x| ≤ ‖x‖ :=
  (x'.toStrongDual.le_opNorm x).trans <|
    (mul_le_mul_of_nonneg_right x'.2 (norm_nonneg x)).trans_eq (one_mul _)

/-- On the unit ball `‖x‖ ≤ 1` of `E`, every `x' : DualUnitBall E` satisfies `|x'.1 x| ≤ 1`. -/
theorem abs_apply_le_one (x' : DualUnitBall E) {x : E} (hx : ‖x‖ ≤ 1) : |x'.1 x| ≤ 1 :=
  (abs_apply_le_norm x' x).trans hx

end DualUnitBall
end DualBall

/-! ### 2. The Extended Free Norm on $C(B_{E^*})$ -/

section ExtendedFreeNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **extended free norm** on `C(DualUnitBall E, ℝ)` taking values in `[0, ∞]`, defined as
`⨆ n x' (h : ∀ x, ‖x‖ ≤ 1 → ∑ k, |(x' k).1 x| ≤ 1), ∑ k, ENNReal.ofReal |f (x' k)|`. -/
noncomputable def freeNormExt (f : C(DualUnitBall E, ℝ)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x' : Fin n → DualUnitBall E)
    (_ : ∀ x : E, ‖x‖ ≤ 1 → ∑ k, |(x' k).1 x| ≤ 1), ∑ k, ENNReal.ofReal |f (x' k)|

/-- Definitional unfolding of `freeNormExt`. -/
theorem freeNormExt_def (f : C(DualUnitBall E, ℝ)) :
    freeNormExt f = ⨆ (n : ℕ) (x' : Fin n → DualUnitBall E)
      (_ : ∀ x : E, ‖x‖ ≤ 1 → ∑ k, |(x' k).1 x| ≤ 1), ∑ k, ENNReal.ofReal |f (x' k)| := rfl

private lemma le_freeNormExt_of_admissible {f : C(DualUnitBall E, ℝ)} {n : ℕ}
    {x' : Fin n → DualUnitBall E} (hx' : ∀ x : E, ‖x‖ ≤ 1 → ∑ k, |(x' k).1 x| ≤ 1) :
    ∑ k, ENNReal.ofReal |f (x' k)| ≤ freeNormExt f :=
  le_iSup_of_le n <| le_iSup_of_le x' <| le_iSup_of_le hx' le_rfl

/-- Every pointwise absolute value `|f x'|` (cast to `ℝ≥0∞`) is bounded above by `freeNormExt f`. -/
theorem ofReal_abs_apply_le_freeNormExt (f : C(DualUnitBall E, ℝ)) (x' : DualUnitBall E) :
    ENNReal.ofReal |f x'| ≤ freeNormExt f := by
  simpa using le_freeNormExt_of_admissible (f := f) (n := 1) (x' := fun _ ↦ x') fun _ hx ↦ by
    simpa using DualUnitBall.abs_apply_le_one x' hx

/-- The uniform norm `‖f‖` (cast to `ℝ≥0∞`) is bounded above by `freeNormExt f`. -/
theorem ofReal_norm_le_freeNormExt (f : C(DualUnitBall E, ℝ)) :
    ENNReal.ofReal ‖f‖ ≤ freeNormExt f := by
  by_cases htop : freeNormExt f = ⊤
  · simp [htop]
  · refine (ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_le f ENNReal.toReal_nonneg).mpr
      fun x' ↦ ?_)).trans_eq (ENNReal.ofReal_toReal htop)
    rw [Real.norm_eq_abs, ← ENNReal.toReal_ofReal (abs_nonneg (f x'))]
    exact ENNReal.toReal_mono htop (ofReal_abs_apply_le_freeNormExt f x')

/-- When `freeNormExt f < ⊤`, the uniform norm `‖f‖` is bounded by `(freeNormExt f).toReal`. -/
theorem norm_le_freeNormExt {f : C(DualUnitBall E, ℝ)} (hf : freeNormExt f < ⊤) :
    ‖f‖ ≤ (freeNormExt f).toReal := by
  simpa [ENNReal.toReal_ofReal (norm_nonneg f)] using
    ENNReal.toReal_mono hf.ne (ofReal_norm_le_freeNormExt f)

/-- `freeNormExt` respects absolute value: `freeNormExt |f| = freeNormExt f`. -/
@[simp, grind =] theorem freeNormExt_abs (f : C(DualUnitBall E, ℝ)) :
    freeNormExt |f| = freeNormExt f := by simp [freeNormExt_def]

/-- `freeNormExt` respects negation: `freeNormExt (-f) = freeNormExt f`. -/
@[simp, grind =] theorem freeNormExt_neg (f : C(DualUnitBall E, ℝ)) :
    freeNormExt (-f) = freeNormExt f := by simp [freeNormExt_def]

/-- `freeNormExt` is monotone with respect to pointwise dominance of absolute values. -/
theorem freeNormExt_mono_abs {f g : C(DualUnitBall E, ℝ)} (h : |f| ≤ |g|) :
    freeNormExt f ≤ freeNormExt g :=
  iSup_le fun _ ↦ iSup_le fun x' ↦ iSup_le fun hx' ↦
    (Finset.sum_le_sum fun k _ ↦ ENNReal.ofReal_le_ofReal (h (x' k))).trans
      (le_freeNormExt_of_admissible (f := g) hx')

/-- Subadditivity of `freeNormExt`. -/
theorem freeNormExt_add_le (f g : C(DualUnitBall E, ℝ)) :
    freeNormExt (f + g) ≤ freeNormExt f + freeNormExt g := by
  refine iSup_le fun _ ↦ iSup_le fun x' ↦ iSup_le fun hx' ↦ ?_
  refine (Finset.sum_le_sum fun k _ ↦ (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).symm ▸
    ENNReal.ofReal_le_ofReal (abs_add_le (f (x' k)) (g (x' k)))).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (le_freeNormExt_of_admissible hx') (le_freeNormExt_of_admissible hx')

/-- Positive homogeneity of `freeNormExt` in `ℝ≥0∞`:
`freeNormExt (c • f) = ENNReal.ofReal |c| * freeNormExt f`. -/
@[simp, grind =] theorem freeNormExt_smul (c : ℝ) (f : C(DualUnitBall E, ℝ)) :
    freeNormExt (c • f) = ENNReal.ofReal |c| * freeNormExt f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [freeNormExt_def]
  · rw [freeNormExt_def, freeNormExt_def, ENNReal.mul_iSup]
    refine iSup_congr fun n ↦ ?_; rw [ENNReal.mul_iSup]
    refine iSup_congr fun x' ↦ ?_; rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]

/-- `freeNormExt 0 = 0`. -/
@[simp, grind =] theorem freeNormExt_zero :
    freeNormExt (0 : C(DualUnitBall E, ℝ)) = 0 := by simp [freeNormExt_def]

/-- `freeNormExt f = 0` if and only if `f = 0`. -/
@[simp, grind =] theorem freeNormExt_eq_zero_iff (f : C(DualUnitBall E, ℝ)) :
    freeNormExt f = 0 ↔ f = 0 :=
  ⟨fun h0 ↦ ContinuousMap.ext fun x' ↦ abs_nonpos_iff.mp <| ENNReal.ofReal_eq_zero.mp <|
    le_antisymm (h0 ▸ ofReal_abs_apply_le_freeNormExt f x') zero_le, fun h ↦ by simp [h]⟩

private lemma freeNormExt_le_add_of_abs_le {h f g : C(DualUnitBall E, ℝ)}
    (habs : ∀ x', |h x'| ≤ |f x'| + |g x'|) :
    freeNormExt h ≤ freeNormExt f + freeNormExt g :=
  (freeNormExt_mono_abs fun x' ↦ by
    simpa [abs_of_nonneg (add_nonneg (abs_nonneg (f x')) (abs_nonneg (g x')))] using habs x').trans
    ((freeNormExt_add_le |f| |g|).trans_eq (by simp))

/-- Bound on `freeNormExt (f ⊔ g)` in terms of `freeNormExt f + freeNormExt g`. -/
theorem freeNormExt_sup_le (f g : C(DualUnitBall E, ℝ)) :
    freeNormExt (f ⊔ g) ≤ freeNormExt f + freeNormExt g :=
  freeNormExt_le_add_of_abs_le fun x' ↦ abs_le.mpr
    ⟨by rw [← neg_le_neg_iff, ContinuousMap.sup_apply, neg_sup, neg_neg]
        exact inf_le_left.trans ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))),
      sup_le ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩

/-- Bound on `freeNormExt (f ⊓ g)` in terms of `freeNormExt f + freeNormExt g`. -/
theorem freeNormExt_inf_le (f g : C(DualUnitBall E, ℝ)) :
    freeNormExt (f ⊓ g) ≤ freeNormExt f + freeNormExt g :=
  freeNormExt_le_add_of_abs_le fun x' ↦ abs_le.mpr
    ⟨by rw [← neg_le_neg_iff, ContinuousMap.inf_apply, neg_inf, neg_neg]
        exact sup_le ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _)))
          ((neg_le_abs _).trans (le_add_of_nonneg_left (abs_nonneg _))),
      inf_le_left.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩

end ExtendedFreeNorm

/-! ### 3. The Banach Lattice $C_0$ of Bounded Free-Norm Continuous Functions -/

section FreeFunctionSpaceSec

/-- The space $C_0$ of continuous functions `f : C(DualUnitBall E, ℝ)` with finite extended free
norm `freeNormExt f < ⊤`. -/
def FreeFunctionSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  { f : C(DualUnitBall E, ℝ) // freeNormExt f < ⊤ }

namespace FreeFunctionSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instFunLike : FunLike (FreeFunctionSpace E) (DualUnitBall E) ℝ where
  coe f x' := f.1 x'
  coe_injective _ _ h := Subtype.ext <| DFunLike.ext _ _ fun x' ↦ congrFun h x'

/-- Extensionality for `FreeFunctionSpace E`. -/
@[ext] theorem ext {f g : FreeFunctionSpace E} (h : ∀ x' : DualUnitBall E, f x' = g x') : f = g :=
  DFunLike.ext f g h

/-- Extensionality via equality of underlying `C(DualUnitBall E, ℝ)` maps. -/
theorem ext_val {f g : FreeFunctionSpace E} (h : f.1 = g.1) : f = g := Subtype.ext h

instance instZero : Zero (FreeFunctionSpace E) := ⟨⟨0, by simp⟩⟩
instance instAdd : Add (FreeFunctionSpace E) := ⟨fun f g ↦ ⟨f.1 + g.1,
  (freeNormExt_add_le f.1 g.1).trans_lt (ENNReal.add_lt_top.mpr ⟨f.2, g.2⟩)⟩⟩
instance instNeg : Neg (FreeFunctionSpace E) := ⟨fun f ↦ ⟨-f.1, by simpa using f.2⟩⟩
instance instSub : Sub (FreeFunctionSpace E) := ⟨fun f g ↦ ⟨f.1 - g.1, by
  rw [sub_eq_add_neg]
  exact (freeNormExt_add_le f.1 (-g.1)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨f.2, by simpa using g.2⟩)⟩⟩
instance instSMulReal : SMul ℝ (FreeFunctionSpace E) := ⟨fun c f ↦ ⟨c • f.1, by
  rw [freeNormExt_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.2⟩⟩
instance instSMulNat : SMul ℕ (FreeFunctionSpace E) := ⟨fun n f ↦ ⟨n • f.1, by
  rw [← Nat.cast_smul_eq_nsmul ℝ, freeNormExt_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.2⟩⟩
instance instSMulInt : SMul ℤ (FreeFunctionSpace E) := ⟨fun z f ↦ ⟨z • f.1, by
  rw [← Int.cast_smul_eq_zsmul ℝ, freeNormExt_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.2⟩⟩

instance instAddCommGroup : AddCommGroup (FreeFunctionSpace E) :=
  Subtype.coe_injective.addCommGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Canonical additive inclusion `FreeFunctionSpace E →+ C(DualUnitBall E, ℝ)`. -/
def valAddMonoidHom : FreeFunctionSpace E →+ C(DualUnitBall E, ℝ) where
  toFun := Subtype.val; map_zero' := rfl; map_add' _ _ := rfl

instance instModuleReal : Module ℝ (FreeFunctionSpace E) :=
  Function.Injective.module ℝ (valAddMonoidHom (E := E)) Subtype.coe_injective fun _ _ ↦ rfl

instance instLattice : Lattice (FreeFunctionSpace E) where
  le f g := f.1 ≤ g.1; lt f g := f.1 < g.1
  sup f g := ⟨f.1 ⊔ g.1,
    (freeNormExt_sup_le f.1 g.1).trans_lt (ENNReal.add_lt_top.mpr ⟨f.2, g.2⟩)⟩
  inf f g := ⟨f.1 ⊓ g.1,
    (freeNormExt_inf_le f.1 g.1).trans_lt (ENNReal.add_lt_top.mpr ⟨f.2, g.2⟩)⟩
  le_refl _ := le_rfl; le_trans _ _ _ := le_trans; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := ext_val (le_antisymm h1 h2)
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right; sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left; inf_le_right _ _ := inf_le_right; le_inf _ _ _ := le_inf

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (FreeFunctionSpace E) where
  add_le_add_left _ _ h c x' := add_le_add_left (h x') (c.1 x')

instance instPosSMulMono : PosSMulMono ℝ (FreeFunctionSpace E) where
  smul_le_smul_of_nonneg_left _ hr _ _ h x' := mul_le_mul_of_nonneg_left (h x') hr

@[simp] theorem val_zero : (0 : FreeFunctionSpace E).1 = 0 := rfl
@[simp] theorem val_add (f g : FreeFunctionSpace E) : (f + g).1 = f.1 + g.1 := rfl
@[simp] theorem val_neg (f : FreeFunctionSpace E) : (-f).1 = -f.1 := rfl
@[simp] theorem val_sub (f g : FreeFunctionSpace E) : (f - g).1 = f.1 - g.1 := rfl
@[simp] theorem val_smul (c : ℝ) (f : FreeFunctionSpace E) : (c • f).1 = c • f.1 := rfl
@[simp] theorem val_sup (f g : FreeFunctionSpace E) : (f ⊔ g).1 = f.1 ⊔ g.1 := rfl
@[simp] theorem val_inf (f g : FreeFunctionSpace E) : (f ⊓ g).1 = f.1 ⊓ g.1 := rfl
@[simp] theorem val_abs (f : FreeFunctionSpace E) : |f|.1 = |f.1| := rfl
@[simp] theorem val_posPart (f : FreeFunctionSpace E) : f⁺.1 = f.1⁺ := rfl
@[simp] theorem val_negPart (f : FreeFunctionSpace E) : f⁻.1 = f.1⁻ := rfl
@[simp] theorem le_iff {f g : FreeFunctionSpace E} : f ≤ g ↔ f.1 ≤ g.1 := Iff.rfl
@[simp] theorem lt_iff {f g : FreeFunctionSpace E} : f < g ↔ f.1 < g.1 := Iff.rfl
theorem nonneg_iff {f : FreeFunctionSpace E} : 0 ≤ f ↔ 0 ≤ f.1 := Iff.rfl

/-- The free norm on `FreeFunctionSpace E` packaged as an `AddGroupNorm`. -/
noncomputable def freeGroupNorm : AddGroupNorm (FreeFunctionSpace E) where
  toFun f := (freeNormExt f.1).toReal
  map_zero' := by simp
  add_le' f g := (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨f.2, g.2⟩).ne
    (freeNormExt_add_le f.1 g.1)).trans_eq (ENNReal.toReal_add f.2.ne g.2.ne)
  neg' f := by simp
  eq_zero_of_map_eq_zero' f hf := ext_val <| (freeNormExt_eq_zero_iff f.1).mp <|
    ((ENNReal.toReal_eq_zero_iff _).mp hf).resolve_right f.2.ne

/-- `NormedAddCommGroup` structure on `FreeFunctionSpace E`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (FreeFunctionSpace E) :=
  AddGroupNorm.toNormedAddCommGroup freeGroupNorm

/-- Definitional equation for the norm on `FreeFunctionSpace E`. -/
theorem norm_def (f : FreeFunctionSpace E) : ‖f‖ = (freeNormExt f.1).toReal := rfl
/-- Converting `‖f‖` back to `ℝ≥0∞` recovers `freeNormExt f.1`. -/
theorem ofReal_norm (f : FreeFunctionSpace E) :
    ENNReal.ofReal ‖f‖ = freeNormExt f.1 := ENNReal.ofReal_toReal f.2.ne
/-- Exact scalar homogeneity `‖c • f‖ = ‖c‖ * ‖f‖` on `FreeFunctionSpace E`. -/
theorem norm_smul_eq (c : ℝ) (f : FreeFunctionSpace E) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  simp [norm_def, Real.norm_eq_abs, ENNReal.toReal_mul]
/-- `NormedSpace ℝ` structure on `FreeFunctionSpace E`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (FreeFunctionSpace E) where
  norm_smul_le c f := (norm_smul_eq c f).le
/-- The norm on `FreeFunctionSpace E` is solid (`HasSolidNorm`). -/
instance instHasSolidNorm : HasSolidNorm (FreeFunctionSpace E) where
  solid _ g hfg := ENNReal.toReal_mono g.2.ne (freeNormExt_mono_abs (le_iff.mp hfg))
/-- The uniform norm `‖f.1‖` in `C(DualUnitBall E, ℝ)` is bounded by `‖f‖`. -/
theorem norm_val_le_norm (f : FreeFunctionSpace E) : ‖f.1‖ ≤ ‖f‖ := norm_le_freeNormExt f.2

/-- Every admissible finite evaluation sum `∑ k, |f (x' k)|` is bounded by `‖f‖`. -/
theorem sum_abs_apply_le_norm (f : FreeFunctionSpace E) {n : ℕ}
    {x' : Fin n → DualUnitBall E} (hx' : ∀ x : E, ‖x‖ ≤ 1 → ∑ k, |(x' k).1 x| ≤ 1) :
    ∑ k, |f (x' k)| ≤ ‖f‖ := by
  have hreal := ENNReal.toReal_mono f.2.ne (le_freeNormExt_of_admissible hx')
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top] at hreal
  change ∑ k, |f.1 (x' k)| ≤ ‖f‖
  simpa [norm_def, ENNReal.toReal_ofReal (abs_nonneg _)] using hreal

/-- Upper bound criterion for `‖f‖`: if `0 ≤ C` and every admissible finite sum
`∑ k, |f (x' k)|` is at most `C`, then `‖f‖ ≤ C`. -/
theorem norm_le_of_admissible {f : FreeFunctionSpace E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (x' : Fin n → DualUnitBall E),
      (∀ x : E, ‖x‖ ≤ 1 → ∑ k, |(x' k).1 x| ≤ 1) → ∑ k, |f (x' k)| ≤ C) :
    ‖f‖ ≤ C := by
  have hle : freeNormExt f.1 ≤ ENNReal.ofReal C := iSup_le fun n ↦ iSup_le fun x' ↦
    iSup_le fun hx' ↦ (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _).symm ▸
      ENNReal.ofReal_le_ofReal (h n x' hx')
  simpa [norm_def, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- `FreeFunctionSpace E` is norm-complete, hence a Banach lattice. -/
instance instCompleteSpace : CompleteSpace (FreeFunctionSpace E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
    exact ⟨N, fun m hm r hr ↦ (dist_eq_norm (f m).1 (f r).1).symm ▸
      (norm_val_le_norm (f m - f r)).trans_lt (by simpa [dist_eq_norm] using hN m hm r hr)⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ m : ℕ, ‖f m‖ ≤ B := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf 1 zero_lt_one
    refine ⟨max ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        fun m ↦ ‖f m‖) (‖f N‖ + 1), fun m ↦ ?_⟩
    rcases le_total m N with hm | hm
    · exact (Finset.le_sup' (fun i ↦ ‖f i‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_left _ _)
    · have hdist : ‖f m - f N‖ < 1 := by simpa [dist_eq_norm] using hN m hm N le_rfl
      have htri : ‖f m‖ ≤ ‖f m - f N‖ + ‖f N‖ := by
        simpa [sub_add_cancel] using norm_add_le (f m - f N) (f N)
      exact (htri.trans (by linarith)).trans (le_max_right _ _)
  have hpt : ∀ x' : DualUnitBall E, Tendsto (fun m ↦ (f m).1 x') atTop (𝓝 (g x')) := fun x' ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hg ε hε).mono fun _ hm ↦
      (ContinuousMap.dist_apply_le_dist x').trans_lt hm
  have hg_finite : freeNormExt g ≤ ENNReal.ofReal B := iSup_le fun _ ↦ iSup_le fun x' ↦
    iSup_le fun hx' ↦ (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _).symm ▸
      ENNReal.ofReal_le_ofReal (le_of_tendsto
        (tendsto_finsetSum Finset.univ fun k _ ↦ (hpt (x' k)).abs)
        (Eventually.of_forall fun m ↦ (sum_abs_apply_le_norm (f m) hx').trans (hB m)))
  let g' : FreeFunctionSpace E := ⟨g, hg_finite.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨g', Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [dist_eq_norm]
  refine (norm_le_of_admissible (half_pos hε).le fun n x' hx' ↦ le_of_tendsto
    (tendsto_finsetSum Finset.univ fun k _ ↦ (tendsto_const_nhds.sub (hpt (x' k))).abs) ?_).trans_lt
    (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N] with r hr
  exact (sum_abs_apply_le_norm (f m - f r) hx').trans
    (by simpa [dist_eq_norm] using (hN m hm r hr).le)

end FreeFunctionSpace
end FreeFunctionSpaceSec

/-! ### 4. Canonical Embedding $\delta$ and $\mathrm{FBL}[E]$ -/

section FBLConstruction
section DualEval
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous evaluation map `x' ↦ x'.1 x` on `DualUnitBall E`. -/
noncomputable def dualEvalMap (x : E) : C(DualUnitBall E, ℝ) where
  toFun x' := x'.1 x; continuous_toFun := DualUnitBall.continuous_eval x

variable {E}
@[simp] theorem dualEvalMap_apply (x : E) (x' : DualUnitBall E) :
    dualEvalMap E x x' = x'.1 x := rfl

/-- The extended free norm of `dualEvalMap E x` is bounded above by `‖x‖` in `ℝ≥0∞`. -/
theorem freeNormExt_dualEvalMap_le (x : E) :
    freeNormExt (dualEvalMap E x) ≤ ENNReal.ofReal ‖x‖ := by
  refine iSup_le fun n ↦ iSup_le fun x' ↦ iSup_le fun hx' ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu1 : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
    have hsum_x : ∑ k, |(x' k).1 x| ≤ ‖x‖ := by
      have hterm : ∀ k : Fin n, |(x' k).1 x| = ‖x‖ * |(x' k).1 (‖x‖⁻¹ • x)| := fun k ↦ by
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hxpos), ← mul_assoc,
          mul_inv_cancel₀ hxpos.ne', one_mul]
      simp_rw [hterm, ← Finset.mul_sum]; exact mul_le_of_le_one_right hxpos.le (hx' _ hu1)
    exact (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ abs_nonneg ((x' k).1 x)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hsum_x)

variable (E) in
/-- The canonical evaluation functional $\delta_x \in C_0$ sending `x' ↦ x'.1 x`. -/
noncomputable def dualEval (x : E) : FreeFunctionSpace E :=
  ⟨dualEvalMap E x, (freeNormExt_dualEvalMap_le x).trans_lt ENNReal.ofReal_lt_top⟩

@[simp] theorem dualEval_apply (x : E) (x' : DualUnitBall E) : dualEval E x x' = x'.1 x := rfl
@[simp] theorem dualEval_zero : dualEval E (0 : E) = 0 := FreeFunctionSpace.ext_val <|
  ContinuousMap.ext fun x' ↦ by change x'.1 0 = (0 : C(DualUnitBall E, ℝ)) x'; simp
@[simp] theorem dualEval_add (x y : E) : dualEval E (x + y) = dualEval E x + dualEval E y :=
  FreeFunctionSpace.ext_val <| ContinuousMap.ext fun x' ↦ by
    change x'.1 (x + y) = x'.1 x + x'.1 y; simp
@[simp] theorem dualEval_smul (c : ℝ) (x : E) : dualEval E (c • x) = c • dualEval E x :=
  FreeFunctionSpace.ext_val <| ContinuousMap.ext fun x' ↦ by
    change x'.1 (c • x) = c * x'.1 x; simp [smul_eq_mul]

/-- The extended free norm of `(dualEval E x).1` is at most `‖x‖` in `ℝ≥0∞`. -/
theorem freeNormExt_dualEval_le (x : E) :
    freeNormExt (dualEval E x).1 ≤ ENNReal.ofReal ‖x‖ := freeNormExt_dualEvalMap_le x

/-- The canonical evaluation `dualEval E` is norm-preserving: `‖dualEval E x‖ = ‖x‖`. -/
@[simp] theorem norm_dualEval (x : E) : ‖dualEval E x‖ = ‖x‖ := by
  refine le_antisymm ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (freeNormExt_dualEval_le x)).trans_eq (ENNReal.toReal_ofReal (norm_nonneg x))) ?_
  by_cases hx0 : x = 0
  · simp [hx0]
  · obtain ⟨g, hg1, hgx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx0)
    let x' : DualUnitBall E := ⟨StrongDual.toWeakDual g, by simpa using hg1.le⟩
    have h1 : |dualEval E x x'| = ‖x‖ := by
      change |g x| = ‖x‖; rw [hgx]; exact abs_of_nonneg (norm_nonneg x)
    exact h1.symm.trans_le (((Real.norm_eq_abs _).symm.le.trans
      ((dualEval E x).1.norm_coe_le_norm x')).trans (FreeFunctionSpace.norm_val_le_norm _))

end DualEval

private lemma binOp_mem_closure {X : Type*} [TopologicalSpace X] {s : Set X} {op : X → X → X}
    (hop : Continuous fun p : X × X ↦ op p.1 p.2) (hs : ∀ ⦃x y : X⦄, x ∈ s → y ∈ s → op x y ∈ s)
    {x y : X} (hx : x ∈ closure s) (hy : y ∈ closure s) : op x y ∈ closure s := by
  have hmem : (x, y) ∈ closure (s ×ˢ s) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
  have hmap : Set.MapsTo (fun p : X × X ↦ op p.1 p.2) (s ×ˢ s) s := fun p hp ↦ hs hp.1 hp.2
  exact hmap.closure hop hmem

private lemma unOp_mem_closure {X : Type*} [TopologicalSpace X] {s : Set X} {op : X → X}
    (hop : Continuous op) (hs : ∀ ⦃x : X⦄, x ∈ s → op x ∈ s) {x : X} (hx : x ∈ closure s) :
    op x ∈ closure s := by
  have hmap : Set.MapsTo op s s := fun _ h ↦ hs h
  exact hmap.closure hop hx

/-- The **free Banach lattice** $\mathrm{FBL}[E]$ generated by a real normed space `E`,
constructed as the norm closure of the vector sublattice generated by `Set.range (dualEval E)` in
`FreeFunctionSpace E`. -/
def FBL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  closure (VectorLattice.sublatticeClosure (Set.range (dualEval E)) : Set (FreeFunctionSpace E))

namespace FBL
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instFunLike : FunLike (FBL E) (DualUnitBall E) ℝ where
  coe f x' := f.1 x'
  coe_injective _ _ h := Subtype.ext <| FreeFunctionSpace.ext fun x' ↦ congrFun h x'

/-- Extensionality for `FBL E` by pointwise evaluation on `DualUnitBall E`. -/
@[ext] theorem ext {f g : FBL E} (h : ∀ x' : DualUnitBall E, f x' = g x') : f = g :=
  DFunLike.ext f g h
/-- Extensionality for `FBL E` via equality in `FreeFunctionSpace E`. -/
theorem ext_val {f g : FBL E} (h : f.1 = g.1) : f = g := Subtype.ext h

noncomputable instance instZero : Zero (FBL E) := ⟨⟨0, subset_closure (zero_mem _)⟩⟩
noncomputable instance instAdd : Add (FBL E) := ⟨fun f g ↦ ⟨f.1 + g.1, by
  exact binOp_mem_closure continuous_add (fun _ _ hx hy ↦ add_mem hx hy) f.2 g.2⟩⟩
noncomputable instance instNeg : Neg (FBL E) := ⟨fun f ↦ ⟨-f.1, by
  exact unOp_mem_closure continuous_neg (fun _ hx ↦ neg_mem hx) f.2⟩⟩
noncomputable instance instSub : Sub (FBL E) := ⟨fun f g ↦ ⟨f.1 - g.1, by
  exact binOp_mem_closure continuous_sub (fun _ _ hx hy ↦ sub_mem hx hy) f.2 g.2⟩⟩
noncomputable instance instSMulReal : SMul ℝ (FBL E) := ⟨fun c f ↦ ⟨c • f.1, by
  exact unOp_mem_closure (continuous_const_smul c)
    (fun _ hx ↦ SMulMemClass.smul_mem c hx) f.2⟩⟩
noncomputable instance instSMulNat : SMul ℕ (FBL E) := ⟨fun n f ↦ ⟨n • f.1, by
  exact unOp_mem_closure (continuous_nsmul n) (fun _ hx ↦ nsmul_mem hx n) f.2⟩⟩
noncomputable instance instSMulInt : SMul ℤ (FBL E) := ⟨fun z f ↦ ⟨z • f.1, by
  exact unOp_mem_closure (continuous_zsmul z) (fun _ hx ↦ zsmul_mem hx z) f.2⟩⟩
noncomputable instance instAddCommGroup : AddCommGroup (FBL E) :=
  Subtype.coe_injective.addCommGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Canonical additive inclusion `FBL E →+ FreeFunctionSpace E`. -/
noncomputable def valAddMonoidHom : FBL E →+ FreeFunctionSpace E where
  toFun := Subtype.val; map_zero' := rfl; map_add' _ _ := rfl
noncomputable instance instModuleReal : Module ℝ (FBL E) :=
  Function.Injective.module ℝ (valAddMonoidHom (E := E)) Subtype.coe_injective fun _ _ ↦ rfl

noncomputable instance instLattice : Lattice (FBL E) where
  le f g := f.1 ≤ g.1; lt f g := f.1 < g.1
  sup f g := ⟨f.1 ⊔ g.1, by
    exact binOp_mem_closure continuous_sup
      (fun _ _ hx hy ↦ VectorLattice.VectorSublattice.sup_mem hx hy) f.2 g.2⟩
  inf f g := ⟨f.1 ⊓ g.1, by
    exact binOp_mem_closure continuous_inf
      (fun _ _ hx hy ↦ VectorLattice.VectorSublattice.inf_mem hx hy) f.2 g.2⟩
  le_refl _ := le_rfl; le_trans _ _ _ := le_trans; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := ext_val (le_antisymm h1 h2)
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right; sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left; inf_le_right _ _ := inf_le_right; le_inf _ _ _ := le_inf

noncomputable instance instIsOrderedAddMonoid : IsOrderedAddMonoid (FBL E) where
  add_le_add_left _ _ h c := add_le_add_left (show (_ : FreeFunctionSpace E) ≤ _ from h) c.1
noncomputable instance instPosSMulMono : PosSMulMono ℝ (FBL E) where
  smul_le_smul_of_nonneg_left _ hr _ _ h :=
    smul_le_smul_of_nonneg_left (β := FreeFunctionSpace E) h hr

@[simp] theorem val_zero : (0 : FBL E).1 = 0 := rfl
@[simp] theorem val_add (f g : FBL E) : (f + g).1 = f.1 + g.1 := rfl
@[simp] theorem val_neg (f : FBL E) : (-f).1 = -f.1 := rfl
@[simp] theorem val_sub (f g : FBL E) : (f - g).1 = f.1 - g.1 := rfl
@[simp] theorem val_smul (c : ℝ) (f : FBL E) : (c • f).1 = c • f.1 := rfl
@[simp] theorem val_sup (f g : FBL E) : (f ⊔ g).1 = f.1 ⊔ g.1 := rfl
@[simp] theorem val_inf (f g : FBL E) : (f ⊓ g).1 = f.1 ⊓ g.1 := rfl
@[simp] theorem val_abs (f : FBL E) : |f|.1 = |f.1| := rfl
@[simp] theorem val_posPart (f : FBL E) : f⁺.1 = f.1⁺ := rfl
@[simp] theorem val_negPart (f : FBL E) : f⁻.1 = f.1⁻ := rfl
@[simp] theorem le_iff {f g : FBL E} : f ≤ g ↔ f.1 ≤ g.1 := Iff.rfl
@[simp] theorem lt_iff {f g : FBL E} : f < g ↔ f.1 < g.1 := Iff.rfl
theorem nonneg_iff {f : FBL E} : 0 ≤ f ↔ 0 ≤ f.1 := Iff.rfl

/-- `NormedAddCommGroup` structure on `FBL E` inherited from `FreeFunctionSpace E`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (FBL E) :=
  NormedAddCommGroup.induced (FBL E) (FreeFunctionSpace E) valAddMonoidHom Subtype.coe_injective
@[simp] theorem norm_val (f : FBL E) : ‖f.1‖ = ‖f‖ := rfl
/-- `NormedSpace ℝ` structure on `FBL E`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (FBL E) where
  norm_smul_le c f := by rw [← norm_val, val_smul, norm_smul, norm_val]
/-- Solid norm instance on `FBL E`. -/
instance instHasSolidNorm : HasSolidNorm (FBL E) where
  solid _ _ h := HasSolidNorm.solid (α := FreeFunctionSpace E) (le_iff.mp h)

/-- `FBL E` is norm-complete as a closed subspace of `FreeFunctionSpace E`, making it a Banach
lattice. -/
instance instCompleteSpace : CompleteSpace (FBL E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
    exact ⟨N, fun m hm r hr ↦ (dist_eq_norm (f m).1 (f r).1).symm ▸
      (dist_eq_norm (f m) (f r) ▸ hN m hm r hr)⟩
  refine ⟨⟨g, isClosed_closure.mem_of_tendsto hg (Eventually.of_forall fun m ↦ (f m).2)⟩,
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hg ε hε] with m hm
  exact (dist_eq_norm (f m).1 g).symm ▸ hm

variable (E) in
/-- The canonical linear isometric embedding $\delta : E \to \mathrm{FBL}[E]$ sending `x` to
`dualEval E x`. -/
noncomputable def of : E →ₗᵢ[ℝ] FBL E where
  toFun x := ⟨dualEval E x, subset_closure (VectorLattice.subset_sublatticeClosure _ ⟨x, rfl⟩)⟩
  map_add' x y := ext_val (dualEval_add x y)
  map_smul' c x := ext_val (dualEval_smul c x)
  norm_map' x := by change ‖dualEval E x‖ = ‖x‖; exact norm_dualEval x

@[simp] theorem val_of (x : E) : (FBL.of E x).1 = dualEval E x := rfl
@[simp] theorem of_apply (x : E) (x' : DualUnitBall E) : FBL.of E x x' = x'.1 x := rfl

end FBL
end FBLConstruction


end BanachLattice

end Papers.arxiv_2608_07388
