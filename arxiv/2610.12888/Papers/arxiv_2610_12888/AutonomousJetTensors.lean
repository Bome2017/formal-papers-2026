module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Sun, "Numerical Smoothness and Error
   Analysis for Evolution Equations", arXiv:2610.12888v1, https://arxiv.org/abs/2610.12888v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousJet
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# High-Order Autonomous Derivative Tensors and ODE Jet Formulas

This module formalizes Chapter 3, Section 3.1 of Tong Sun, *Numerical Smoothness and Error
Analysis for Evolution Equations* (`arXiv:2610.12888`).

## Main declarations

- `Papers.«arxiv-2610.12888».fTensor`, `fDeriv1`–`fDeriv5`: multilinear Fréchet derivative tensor
  evaluations on a real normed space `E`, together with Schwarz symmetries `fDeriv2_symm`–
  `fDeriv5_symm_34` and the coordinate contraction identity `fDeriv_coord_apply` on `Fin d → ℝ`.
- `Papers.«arxiv-2610.12888».autonomousJet_one_eq`–`autonomousJet_six_eq` and
  `iteratedDeriv_one_eq_on`–`iteratedDeriv_six_eq_on`: first through sixth autonomous jet and
  solution derivative formulas in symmetric tensor form.
- `Papers.«arxiv-2610.12888».autonomousJet_three_expanded`,
  `Papers.«arxiv-2610.12888».autonomousJet_four_expanded`: expanded order-3 and order-4
  autonomous jet formulas.

## Source correspondence

- Section 3.1 (`chapter03.tex`, lines 61–122): symmetric multilinear derivative tensors
  `f^{(k)}(u)`, coordinate contraction formula (line 99), tensor-form derivatives `u^{(1)}`
  through `u^{(6)}` (lines 73–95), and expanded `u^{(3)}`, `u^{(4)}` (lines 112–118).

-/

namespace Papers.arxiv_2610_12888

open Set Filter
open scoped ContDiff Topology

public section
noncomputable section

section TupleHelpers
variable {E : Type*}
private lemma upd2_0 (a b x : E) : Function.update (![a, b] : Fin 2 → E) 0 x = ![x, b] := by
  funext i; fin_cases i <;> rfl
private lemma upd2_1 (a b x : E) : Function.update (![a, b] : Fin 2 → E) 1 x = ![a, x] := by
  funext i; fin_cases i <;> rfl
private lemma upd3_0 (a b c x : E) : Function.update (![a, b, c] : Fin 3 → E) 0 x = ![x, b, c] := by
  funext i; fin_cases i <;> rfl
private lemma upd3_1 (a b c x : E) : Function.update (![a, b, c] : Fin 3 → E) 1 x = ![a, x, c] := by
  funext i; fin_cases i <;> rfl
private lemma upd3_2 (a b c x : E) : Function.update (![a, b, c] : Fin 3 → E) 2 x = ![a, b, x] := by
  funext i; fin_cases i <;> rfl
private lemma upd4_0 (a b c d x : E) :
    Function.update (![a, b, c, d] : Fin 4 → E) 0 x = ![x, b, c, d] := by
  funext i; fin_cases i <;> rfl
private lemma upd4_1 (a b c d x : E) :
    Function.update (![a, b, c, d] : Fin 4 → E) 1 x = ![a, x, c, d] := by
  funext i; fin_cases i <;> rfl
private lemma upd4_2 (a b c d x : E) :
    Function.update (![a, b, c, d] : Fin 4 → E) 2 x = ![a, b, x, d] := by
  funext i; fin_cases i <;> rfl
private lemma upd4_3 (a b c d x : E) :
    Function.update (![a, b, c, d] : Fin 4 → E) 3 x = ![a, b, c, x] := by
  funext i; fin_cases i <;> rfl
end TupleHelpers

section DerivativeTensors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `k`-th Fréchet derivative tensor `f^{(k)}(u) : E [×k]→L[ℝ] E` (`chapter03.tex`, line 72). -/
@[expose] def fTensor (f : E → E) (k : ℕ) (u : E) : E [×k]→L[ℝ] E := iteratedFDeriv ℝ k f u

/-- Definitional unfolding of `fTensor`. -/
lemma fTensor_def (f : E → E) (k : ℕ) (u : E) : fTensor f k u = iteratedFDeriv ℝ k f u := rfl

/-- Evaluation of the `0`-th derivative tensor `f^{(0)}(u) m = f u`. -/
@[simp] lemma fTensor_zero_apply (f : E → E) (u : E) (m : Fin 0 → E) :
    fTensor f 0 u m = f u := iteratedFDeriv_zero_apply m

/-- First derivative tensor evaluation `f'(u) v` (`chapter03.tex`, line 74). -/
@[expose] def fDeriv1 (f : E → E) (u v : E) : E := fTensor f 1 u ![v]

/-- Definitional unfolding of `fDeriv1`. -/
lemma fDeriv1_def (f : E → E) (u v : E) : fDeriv1 f u v = fTensor f 1 u ![v] := rfl

/-- Evaluation of `fDeriv1` as `fderiv ℝ f u v`. -/
@[simp] lemma fDeriv1_apply (f : E → E) (u v : E) :
    fDeriv1 f u v = fderiv ℝ f u v := iteratedFDeriv_one_apply ![v]

/-- Second derivative tensor evaluation `f''(u)(v, w)` (`chapter03.tex`, line 76). -/
@[expose] def fDeriv2 (f : E → E) (u v w : E) : E := fTensor f 2 u ![v, w]

/-- Definitional unfolding of `fDeriv2`. -/
lemma fDeriv2_def (f : E → E) (u v w : E) : fDeriv2 f u v w = fTensor f 2 u ![v, w] := rfl

/-- Evaluation of `fDeriv2` in terms of `fTensor`. -/
@[simp] lemma fDeriv2_apply (f : E → E) (u v w : E) : fDeriv2 f u v w = fTensor f 2 u ![v, w] := rfl

/-- Third derivative tensor evaluation `f'''(u)(v, w, z)` (`chapter03.tex`, line 77). -/
@[expose] def fDeriv3 (f : E → E) (u v w z : E) : E := fTensor f 3 u ![v, w, z]

/-- Definitional unfolding of `fDeriv3`. -/
lemma fDeriv3_def (f : E → E) (u v w z : E) : fDeriv3 f u v w z = fTensor f 3 u ![v, w, z] := rfl

/-- Evaluation of `fDeriv3` in terms of `fTensor`. -/
@[simp] lemma fDeriv3_apply (f : E → E) (u v w z : E) :
    fDeriv3 f u v w z = fTensor f 3 u ![v, w, z] := rfl

/-- Fourth derivative tensor evaluation `f^{(4)}(u)(v, w, z, y)` (`chapter03.tex`, line 80). -/
@[expose] def fDeriv4 (f : E → E) (u v w z y : E) : E := fTensor f 4 u ![v, w, z, y]

/-- Definitional unfolding of `fDeriv4`. -/
lemma fDeriv4_def (f : E → E) (u v w z y : E) :
    fDeriv4 f u v w z y = fTensor f 4 u ![v, w, z, y] := rfl

/-- Evaluation of `fDeriv4` in terms of `fTensor`. -/
@[simp] lemma fDeriv4_apply (f : E → E) (u v w z y : E) :
    fDeriv4 f u v w z y = fTensor f 4 u ![v, w, z, y] := rfl

/-- Fifth derivative tensor evaluation `f^{(5)}(u)(v, w, z, y, s)` (`chapter03.tex`, line 88). -/
@[expose] def fDeriv5 (f : E → E) (u v w z y s : E) : E := fTensor f 5 u ![v, w, z, y, s]

/-- Definitional unfolding of `fDeriv5`. -/
lemma fDeriv5_def (f : E → E) (u v w z y s : E) :
    fDeriv5 f u v w z y s = fTensor f 5 u ![v, w, z, y, s] := rfl

/-- Evaluation of `fDeriv5` in terms of `fTensor`. -/
@[simp] lemma fDeriv5_apply (f : E → E) (u v w z y s : E) :
    fDeriv5 f u v w z y s = fTensor f 5 u ![v, w, z, y, s] := rfl

/-- Additivity of `fDeriv1` in its direction argument. -/
lemma fDeriv1_add (f : E → E) (u v₁ v₂ : E) :
    fDeriv1 f u (v₁ + v₂) = fDeriv1 f u v₁ + fDeriv1 f u v₂ := by simp
/-- Subtraction compatibility of `fDeriv1` in its direction argument. -/
lemma fDeriv1_sub (f : E → E) (u v₁ v₂ : E) :
    fDeriv1 f u (v₁ - v₂) = fDeriv1 f u v₁ - fDeriv1 f u v₂ := by simp
/-- Homogeneity of `fDeriv1` in its direction argument. -/
lemma fDeriv1_smul (f : E → E) (u : E) (c : ℝ) (v : E) :
    fDeriv1 f u (c • v) = c • fDeriv1 f u v := by simp
/-- Left additivity of `fDeriv2`. -/
lemma fDeriv2_add_left (f : E → E) (u v₁ v₂ w : E) :
    fDeriv2 f u (v₁ + v₂) w = fDeriv2 f u v₁ w + fDeriv2 f u v₂ w := by
  simpa [upd2_0] using (fTensor f 2 u).map_update_add ![v₁, w] 0 v₁ v₂
/-- Right additivity of `fDeriv2`. -/
lemma fDeriv2_add_right (f : E → E) (u v w₁ w₂ : E) :
    fDeriv2 f u v (w₁ + w₂) = fDeriv2 f u v w₁ + fDeriv2 f u v w₂ := by
  simpa [upd2_1] using (fTensor f 2 u).map_update_add ![v, w₁] 1 w₁ w₂
/-- Left homogeneity of `fDeriv2`. -/
lemma fDeriv2_smul_left (f : E → E) (u : E) (c : ℝ) (v w : E) :
    fDeriv2 f u (c • v) w = c • fDeriv2 f u v w := by
  simpa [upd2_0] using (fTensor f 2 u).map_update_smul ![v, w] 0 c v
/-- Right homogeneity of `fDeriv2`. -/
lemma fDeriv2_smul_right (f : E → E) (u : E) (c : ℝ) (v w : E) :
    fDeriv2 f u v (c • w) = c • fDeriv2 f u v w := by
  simpa [upd2_1] using (fTensor f 2 u).map_update_smul ![v, w] 1 c w
/-- Left homogeneity of `fDeriv3`. -/
lemma fDeriv3_smul_left (f : E → E) (u : E) (c : ℝ) (v w z : E) :
    fDeriv3 f u (c • v) w z = c • fDeriv3 f u v w z := by
  simpa [upd3_0] using (fTensor f 3 u).map_update_smul ![v, w, z] 0 c v
/-- Middle homogeneity of `fDeriv3`. -/
lemma fDeriv3_smul_mid (f : E → E) (u : E) (c : ℝ) (v w z : E) :
    fDeriv3 f u v (c • w) z = c • fDeriv3 f u v w z := by
  simpa [upd3_1] using (fTensor f 3 u).map_update_smul ![v, w, z] 1 c w
/-- Right homogeneity of `fDeriv3`. -/
lemma fDeriv3_smul_right (f : E → E) (u : E) (c : ℝ) (v w z : E) :
    fDeriv3 f u v w (c • z) = c • fDeriv3 f u v w z := by
  simpa [upd3_2] using (fTensor f 3 u).map_update_smul ![v, w, z] 2 c z

/-! #### Schwarz Symmetry of `fTensor` and `fDeriv2`–`fDeriv5` -/

private lemma iteratedFDeriv_flip_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (k : ℕ) {L : E → E →L[ℝ] E →L[ℝ] F} {u : E},
      ContDiffAt ℝ (k : ℕ∞ω) L u → ∀ (v : Fin k → E) (a b : E),
        iteratedFDeriv ℝ k (fun y ↦ (L y).flip) u v a b = iteratedFDeriv ℝ k L u v b a
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, L, u, hL, v, a, b => by
    let Fflip : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] F) :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E F).toContinuousLinearEquiv.toContinuousLinearMap
    let w : Fin k → E := Fin.tail v
    obtain ⟨U, hU, hCU⟩ := hL.contDiffOn le_rfl (fun h ↦ by simp at h)
    have hev : (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ (L z).flip) y w) =ᶠ[𝓝 u]
        fun y ↦ Fflip (iteratedFDeriv ℝ k L y w) := by
      rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, huV⟩
      filter_upwards [hV_open.mem_nhds huV] with y hyV
      ext p q
      exact iteratedFDeriv_flip_apply k
        (((hCU.mono hVU y hyV).contDiffAt (hV_open.mem_nhds hyV)).of_le
          (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ k)))) w p q
    have hd_flip := (Fflip.contDiff.contDiffAt.comp u hL).differentiableAt_iteratedFDeriv
      (m := k) (by exact_mod_cast Nat.lt_succ_self k)
    have hd_L := hL.differentiableAt_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)
    have h1 := HasFDerivAt.continuousMultilinearMap_apply
      (f := iteratedFDeriv ℝ k (fun z ↦ (L z).flip))
      (f' := fderiv ℝ (iteratedFDeriv ℝ k (fun z ↦ (L z).flip)) u)
      (g := fun (i : Fin k) (_ : E) ↦ w i)
      hd_flip.hasFDerivAt (fun i : Fin k ↦ hasFDerivAt_const (w i) u)
    have h2 := Fflip.hasFDerivAt.comp u (HasFDerivAt.continuousMultilinearMap_apply
      (f := iteratedFDeriv ℝ k L) (f' := fderiv ℝ (iteratedFDeriv ℝ k L) u)
      (g := fun (i : Fin k) (_ : E) ↦ w i) hd_L.hasFDerivAt
      (fun i : Fin k ↦ hasFDerivAt_const (w i) u))
    have hfd := congrFun (congrArg DFunLike.coe (hev.fderiv_eq (𝕜 := ℝ))) (v 0)
    have hfd1 : fderiv ℝ (iteratedFDeriv ℝ k (fun z ↦ (L z).flip)) u (v 0) w =
        fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ (L z).flip) y w) u (v 0) := by
      simpa using (congrFun (congrArg DFunLike.coe h1.fderiv) (v 0)).symm
    have hfd2 : fderiv ℝ (fun y ↦ Fflip (iteratedFDeriv ℝ k L y w)) u (v 0) =
        Fflip (fderiv ℝ (iteratedFDeriv ℝ k L) u (v 0) w) := by
      simpa [Function.comp_def] using congrFun (congrArg DFunLike.coe h2.fderiv) (v 0)
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
    have hlhs : fderiv ℝ (iteratedFDeriv ℝ k (fun z ↦ (L z).flip)) u (v 0) w =
        Fflip (fderiv ℝ (iteratedFDeriv ℝ k L) u (v 0) w) :=
      hfd1.trans (hfd.trans hfd2)
    exact DFunLike.congr_fun (DFunLike.congr_fun hlhs a) b

private lemma iteratedFDeriv_swap_last_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {u : E} {k : ℕ} (hg : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) g u)
    (m : Fin (k + 2) → E) :
    iteratedFDeriv ℝ (k + 2) g u
      (m ∘ Equiv.swap (Fin.last (k + 1)) (Fin.last k).castSucc) =
      iteratedFDeriv ℝ (k + 2) g u m := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ g z) y) =ᶠ[𝓝 u]
      fun y ↦ (fderiv ℝ (fun z ↦ fderiv ℝ g z) y).flip := by
    obtain ⟨U, hU, hCU⟩ := hg.contDiffOn (m := 2) (by norm_num) (by simp)
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, huV⟩
    filter_upwards [hV_open.mem_nhds huV] with y hyV
    ext a b
    exact ((hCU.mono hVU y hyV).contDiffAt (hV_open.mem_nhds hyV)).isSymmSndFDerivAt
      (by simp) a b
  have hinit : Fin.init (Fin.init (m ∘ Equiv.swap (Fin.last (k + 1)) (Fin.last k).castSucc)) =
      Fin.init (Fin.init m) := by
    funext i; simp only [Fin.init, Function.comp_apply, Equiv.swap_apply_def]
    have h1 : i.castSucc.castSucc ≠ Fin.last (k + 1) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have h2 : i.castSucc.castSucc ≠ (Fin.last k).castSucc := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [h1, h2]
  have hlast1 : (m ∘ Equiv.swap (Fin.last (k + 1)) (Fin.last k).castSucc) (Fin.last (k + 1)) =
      m (Fin.last k).castSucc := by simp
  have hlast2 : Fin.init (m ∘ Equiv.swap (Fin.last (k + 1)) (Fin.last k).castSucc) (Fin.last k) =
      m (Fin.last (k + 1)) := by simp [Fin.init]
  have heq_univ : iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ g z) y) u =
      iteratedFDeriv ℝ k (fun y ↦ (fderiv ℝ (fun z ↦ fderiv ℝ g z) y).flip) u := by
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    exact Filter.EventuallyEq.iteratedFDerivWithin_eq (by simpa [nhdsWithin_univ] using hev)
      hev.self_of_nhds k
  have hL : ContDiffAt ℝ (k : ℕ∞ω) (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ g z) y) u := by
    have hg1 : ContDiffAt ℝ (((k + 1 : ℕ) : ℕ∞ω) + 1) g u := by convert hg using 2; push_cast; ring
    have hd1 : ContDiffAt ℝ ((k : ℕ∞ω) + 1) (fun z ↦ fderiv ℝ g z) u := by
      convert hg1.fderiv_right le_rfl using 2; push_cast; ring
    exact hd1.fderiv_right le_rfl
  conv_lhs => rw [hinit, hlast1, hlast2, heq_univ]
  exact iteratedFDeriv_flip_apply k hL (Fin.init (Fin.init m))
    (m (Fin.last (k + 1))) (m (Fin.last k).castSucc)

private lemma iteratedFDeriv_peel_last {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {u : E} {k : ℕ} {m₁ m₂ : Fin (k + 2) → E}
    (hlast : m₁ (Fin.last (k + 1)) = m₂ (Fin.last (k + 1)))
    (hinit : iteratedFDeriv ℝ (k + 1) (fun y ↦ fderiv ℝ g y) u (Fin.init m₁) =
      iteratedFDeriv ℝ (k + 1) (fun y ↦ fderiv ℝ g y) u (Fin.init m₂)) :
    iteratedFDeriv ℝ (k + 2) g u m₁ = iteratedFDeriv ℝ (k + 2) g u m₂ := by
  conv_lhs => rw [iteratedFDeriv_succ_apply_right]
  conv_rhs => rw [iteratedFDeriv_succ_apply_right]
  rw [hlast, hinit]

private lemma iteratedFDeriv_swap_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {u : E} {k : ℕ} (hg : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) g u)
    {m₁ m₂ : Fin (k + 2) → E}
    (hm : m₂ ∘ Equiv.swap (Fin.last (k + 1)) (Fin.last k).castSucc = m₁) :
    iteratedFDeriv ℝ (k + 2) g u m₁ = iteratedFDeriv ℝ (k + 2) g u m₂ := by
  rw [← hm]; exact iteratedFDeriv_swap_last_two hg m₂

/-- Symmetry of the second derivative tensor `f''(u)(v, w) = f''(u)(w, v)` for `C^2` maps. -/
theorem fDeriv2_symm {f : E → E} {u : E} (hf : ContDiffAt ℝ 2 f u) (v w : E) :
    fDeriv2 f u v w = fDeriv2 f u w v :=
  iteratedFDeriv_swap_eq (k := 0) (by simpa using hf) (by funext i; fin_cases i <;> rfl)

/-- Left transposition symmetry `f'''(u)(v, w, z) = f'''(u)(w, v, z)` for `C^3` maps. -/
theorem fDeriv3_symm_left {f : E → E} {u : E} (hf : ContDiffAt ℝ 3 f u) (v w z : E) :
    fDeriv3 f u v w z = fDeriv3 f u w v z :=
  iteratedFDeriv_peel_last rfl <|
    iteratedFDeriv_swap_eq (k := 0) (hf.fderiv_right (by norm_num))
      (by funext i; fin_cases i <;> rfl)

/-- Right transposition symmetry `f'''(u)(v, w, z) = f'''(u)(v, z, w)` for `C^3` maps. -/
theorem fDeriv3_symm_right {f : E → E} {u : E} (hf : ContDiffAt ℝ 3 f u) (v w z : E) :
    fDeriv3 f u v w z = fDeriv3 f u v z w :=
  iteratedFDeriv_swap_eq (k := 1) (by simpa using hf) (by funext i; fin_cases i <;> rfl)

/-- Outer transposition symmetry `f'''(u)(v, w, z) = f'''(u)(z, w, v)` for `C^3` maps. -/
theorem fDeriv3_symm_outer {f : E → E} {u : E} (hf : ContDiffAt ℝ 3 f u) (v w z : E) :
    fDeriv3 f u v w z = fDeriv3 f u z w v := by
  rw [fDeriv3_symm_left hf, fDeriv3_symm_right hf, fDeriv3_symm_left hf]

/-- Adjacent transposition `(0, 1)` symmetry for `f^{(4)}` of a `C^4` map. -/
theorem fDeriv4_symm_01 {f : E → E} {u : E} (hf : ContDiffAt ℝ 4 f u) (a b c d : E) :
    fDeriv4 f u a b c d = fDeriv4 f u b a c d :=
  iteratedFDeriv_peel_last rfl <| iteratedFDeriv_peel_last rfl <|
    iteratedFDeriv_swap_eq (k := 0)
      ((hf.fderiv_right (m := 3) (by norm_num)).fderiv_right (by norm_num))
      (by funext i; fin_cases i <;> rfl)

/-- Adjacent transposition `(1, 2)` symmetry for `f^{(4)}` of a `C^4` map. -/
theorem fDeriv4_symm_12 {f : E → E} {u : E} (hf : ContDiffAt ℝ 4 f u) (a b c d : E) :
    fDeriv4 f u a b c d = fDeriv4 f u a c b d :=
  iteratedFDeriv_peel_last rfl <|
    iteratedFDeriv_swap_eq (k := 1) (hf.fderiv_right (by norm_num))
      (by funext i; fin_cases i <;> rfl)

/-- Adjacent transposition `(2, 3)` symmetry for `f^{(4)}` of a `C^4` map. -/
theorem fDeriv4_symm_23 {f : E → E} {u : E} (hf : ContDiffAt ℝ 4 f u) (a b c d : E) :
    fDeriv4 f u a b c d = fDeriv4 f u a b d c :=
  iteratedFDeriv_swap_eq (k := 2) (by simpa using hf) (by funext i; fin_cases i <;> rfl)

/-- Adjacent transposition `(0, 1)` symmetry for `f^{(5)}` of a `C^5` map. -/
theorem fDeriv5_symm_01 {f : E → E} {u : E} (hf : ContDiffAt ℝ 5 f u) (a b c d e : E) :
    fDeriv5 f u a b c d e = fDeriv5 f u b a c d e :=
  iteratedFDeriv_peel_last rfl <| iteratedFDeriv_peel_last rfl <| iteratedFDeriv_peel_last rfl <|
    iteratedFDeriv_swap_eq (k := 0)
      (((hf.fderiv_right (m := 4) (by norm_num)).fderiv_right (m := 3)
        (by norm_num)).fderiv_right (by norm_num))
      (by funext i; fin_cases i <;> rfl)

/-- Adjacent transposition `(1, 2)` symmetry for `f^{(5)}` of a `C^5` map. -/
theorem fDeriv5_symm_12 {f : E → E} {u : E} (hf : ContDiffAt ℝ 5 f u) (a b c d e : E) :
    fDeriv5 f u a b c d e = fDeriv5 f u a c b d e :=
  iteratedFDeriv_peel_last rfl <| iteratedFDeriv_peel_last rfl <|
    iteratedFDeriv_swap_eq (k := 1)
      ((hf.fderiv_right (m := 4) (by norm_num)).fderiv_right (by norm_num))
      (by funext i; fin_cases i <;> rfl)

/-- Adjacent transposition `(2, 3)` symmetry for `f^{(5)}` of a `C^5` map. -/
theorem fDeriv5_symm_23 {f : E → E} {u : E} (hf : ContDiffAt ℝ 5 f u) (a b c d e : E) :
    fDeriv5 f u a b c d e = fDeriv5 f u a b d c e :=
  iteratedFDeriv_peel_last rfl <|
    iteratedFDeriv_swap_eq (k := 2) (hf.fderiv_right (by norm_num))
      (by funext i; fin_cases i <;> rfl)

/-- Adjacent transposition `(3, 4)` symmetry for `f^{(5)}` of a `C^5` map. -/
theorem fDeriv5_symm_34 {f : E → E} {u : E} (hf : ContDiffAt ℝ 5 f u) (a b c d e : E) :
    fDeriv5 f u a b c d e = fDeriv5 f u a b c e d :=
  iteratedFDeriv_swap_eq (k := 3) (by simpa using hf) (by funext i; fin_cases i <;> rfl)

/-! #### Coordinate Contraction Formula on `Fin d → ℝ` (`chapter03.tex`, line 99) -/

/-- Sequential coordinate partial derivative `∂_{j_0} ∂_{j_1} ⋯ ∂_{j_{k-1}} g` on `Fin d → ℝ`. -/
@[expose] def seqCoordDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    {k : ℕ} → (Fin k → Fin d) → ((Fin d → ℝ) → F) → (Fin d → ℝ) → F
  | 0, _, g => g
  | _ + 1, j, g => MultiIndex.coordDeriv ℝ (j 0) (seqCoordDeriv (Fin.tail j) g)

/-- Base case `k = 0` of `seqCoordDeriv`. -/
@[simp] lemma seqCoordDeriv_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 0 → Fin d) (g : (Fin d → ℝ) → F) :
    seqCoordDeriv j g = g := rfl

/-- Recursive step `k + 1` of `seqCoordDeriv`. -/
@[simp] lemma seqCoordDeriv_succ {d k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin (k + 1) → Fin d) (g : (Fin d → ℝ) → F) :
    seqCoordDeriv j g = MultiIndex.coordDeriv ℝ (j 0) (seqCoordDeriv (Fin.tail j) g) := rfl

private lemma contDiff_seqCoordDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ {k m : ℕ} {g : (Fin d → ℝ) → F},
      ContDiff ℝ (m : ℕ∞ω) g → k ≤ m → ∀ j : Fin k → Fin d,
        ContDiff ℝ ((m - k : ℕ) : ℕ∞ω) (seqCoordDeriv j g)
  | 0, _, _, hg, _, _ => by simpa using hg
  | k + 1, m, g, hg, hkm, j => by
    have ih := contDiff_seqCoordDeriv hg (by omega : k ≤ m) (Fin.tail j)
    have hstep : (((m - (k + 1) : ℕ) : ℕ∞ω) + 1) ≤ ((m - k : ℕ) : ℕ∞ω) := by
      norm_cast; omega
    exact ODE.contDiff_coordDeriv ih hstep (j 0)

private lemma iteratedFDeriv_proj {d : ℕ} :
    ∀ (k : ℕ) {f : (Fin d → ℝ) → (Fin d → ℝ)}, ContDiff ℝ (k : ℕ∞ω) f →
      ∀ (u : Fin d → ℝ) (a : Fin k → (Fin d → ℝ)) (i : Fin d),
        iteratedFDeriv ℝ k f u a i = iteratedFDeriv ℝ k (fun y ↦ f y i) u a
  | 0, _, _, _, _, _ => rfl
  | k + 1, f, hf, u, a, i => by
    let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    let L := ContinuousLinearMap.compContinuousMultilinearMapL
      ℝ (fun _ : Fin k ↦ (Fin d → ℝ)) (Fin d → ℝ) ℝ p
    have hfk : ContDiff ℝ (k : ℕ∞ω) f := hf.of_le (by norm_cast; omega)
    have hfun : iteratedFDeriv ℝ k (fun y ↦ f y i) = fun y ↦ L (iteratedFDeriv ℝ k f y) := by
      ext y m
      exact (iteratedFDeriv_proj k hfk y m i).symm
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) u :=
      hf.differentiable_iteratedFDeriv (by norm_cast; omega) u
    have hfderiv : fderiv ℝ (iteratedFDeriv ℝ k (fun y ↦ f y i)) u (a 0) =
        L (fderiv ℝ (iteratedFDeriv ℝ k f) u (a 0)) := by
      rw [hfun]
      exact congrFun (congrArg DFunLike.coe (L.hasFDerivAt.comp u hdiff.hasFDerivAt).fderiv) (a 0)
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, hfderiv]
    rfl

/-- Componentwise coordinate contraction formula for the `k`-th derivative tensor on `Fin d → ℝ`
(`chapter03.tex`, line 99):
`f^{(k)}(u)(a_1, ..., a_k)_i =
∑_{j_1,...,j_k} (∂^k f_i / ∂u_{j_1}⋯∂u_{j_k})(u) a_{1,j_1}⋯a_{k,j_k}`. -/
theorem fDeriv_coord_apply {d : ℕ} :
    ∀ {k : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}, ContDiff ℝ (k : ℕ∞ω) f →
      ∀ (u : Fin d → ℝ) (a : Fin k → (Fin d → ℝ)) (i : Fin d),
        fTensor f k u a i =
          ∑ j : Fin k → Fin d,
            seqCoordDeriv j (fun y ↦ f y i) u * ∏ m : Fin k, a m (j m)
  | 0, f, _, u, a, i => by
    simp [fTensor_def]
  | k + 1, f, hf, u, a, i => by
    have hfk : ContDiff ℝ (k : ℕ∞ω) f := hf.of_le (by norm_cast; omega)
    have hfi : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (fun y ↦ f y i) :=
      (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ).contDiff.comp hf
    have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun y ↦ f y i)) u :=
      hfi.differentiable_iteratedFDeriv (by norm_cast; omega) u
    have hdiff_seq : ∀ j' : Fin k → Fin d,
        DifferentiableAt ℝ (seqCoordDeriv j' (fun y ↦ f y i)) u := fun j' ↦ by
      have hc : ContDiff ℝ (1 : ℕ∞ω) (seqCoordDeriv j' (fun y ↦ f y i)) := by
        convert contDiff_seqCoordDeriv hfi (by omega) j'; norm_cast; omega
      exact hc.differentiable one_ne_zero u
    have hconst_deriv : fderiv ℝ (iteratedFDeriv ℝ k (fun y ↦ f y i)) u (a 0) (Fin.tail a) =
        fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ f z i) y (Fin.tail a)) u (a 0) := by
      have happ := HasFDerivAt.continuousMultilinearMap_apply hdiff_iter.hasFDerivAt
        (fun m : Fin k ↦ hasFDerivAt_const (Fin.tail a m) u)
      simpa using (congrFun (congrArg DFunLike.coe happ.fderiv) (a 0)).symm
    rw [fTensor_def, iteratedFDeriv_proj (k + 1) hf, iteratedFDeriv_succ_apply_left, hconst_deriv]
    have hfun : (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ f z i) y (Fin.tail a)) =
        fun y ↦ ∑ j' : Fin k → Fin d,
          seqCoordDeriv j' (fun z ↦ f z i) y * ∏ m : Fin k, Fin.tail a m (j' m) := by
      ext y; rw [← iteratedFDeriv_proj k hfk y (Fin.tail a) i]
      exact fDeriv_coord_apply hfk y (Fin.tail a) i
    rw [hfun, ODE.fderiv_apply_eq_sum_coordDeriv_real]
    have hterm : ∀ j₀ : Fin d, MultiIndex.coordDeriv ℝ j₀
          (fun y ↦ ∑ j' : Fin k → Fin d,
            seqCoordDeriv j' (fun z ↦ f z i) y * ∏ m : Fin k, Fin.tail a m (j' m)) u * a 0 j₀ =
        ∑ j' : Fin k → Fin d,
          seqCoordDeriv (Fin.cons j₀ j' : Fin (k + 1) → Fin d) (fun z ↦ f z i) u *
            ∏ m : Fin (k + 1), a m ((Fin.cons j₀ j' : Fin (k + 1) → Fin d) m) := by
      intro j₀
      rw [ODE.coordDeriv_sum_at Finset.univ (fun j' _ ↦ (hdiff_seq j').mul_const _), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [ODE.coordDeriv_mul (hdiff_seq j') (differentiableAt_const _),
        ODE.coordDeriv_const, mul_zero, add_zero, seqCoordDeriv_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, Fin.prod_univ_succ, Fin.tail]; ring
    simp_rw [hterm]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin d))
      (fun j : Fin (k + 1) → Fin d ↦
        seqCoordDeriv j (fun z ↦ f z i) u * ∏ m : Fin (k + 1), a m (j m)), Fintype.sum_prod_type]
    rfl

/-- First-order coordinate contraction `(f'(u) v)_i = ∑_j (∂_j f_i)(u) v_j`. -/
theorem fDeriv1_coord_apply {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {u : Fin d → ℝ} (hf : DifferentiableAt ℝ f u) (v : Fin d → ℝ) (i : Fin d) :
    fDeriv1 f u v i = ∑ j : Fin d, MultiIndex.coordDeriv ℝ j (fun y ↦ f y i) u * v j := by
  rw [fDeriv1_apply, ← ODE.fderiv_apply_eq_sum_coordDeriv_real]
  let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  exact (congrFun (congrArg DFunLike.coe (p.hasFDerivAt.comp u hf.hasFDerivAt).fderiv) v).symm

end DerivativeTensors

section AutonomousJetDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiability of a composition `y ↦ fTensor f k y (fun i ↦ g i y)` for `C^{k+1}` maps
`f` and differentiable arguments `g i`. -/
theorem differentiableAt_fTensor_comp {k : ℕ} {f : E → E}
    (hf : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) f)
    {g : Fin k → E → E} {u : E} (hg : ∀ i : Fin k, DifferentiableAt ℝ (g i) u) :
    DifferentiableAt ℝ (fun y ↦ fTensor f k y (fun i ↦ g i y)) u := by
  have hft : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) u :=
    hf.differentiable_iteratedFDeriv (by norm_cast; omega) u
  exact (HasFDerivAt.continuousMultilinearMap_apply hft.hasFDerivAt
    (fun i ↦ (hg i).hasFDerivAt)).differentiableAt

private lemma differentiableAt_fDeriv1_comp {f g₁ : E → E} (hf : ContDiff ℝ 2 f) {u : E}
    (hg₁ : DifferentiableAt ℝ g₁ u) :
    DifferentiableAt ℝ (fun y ↦ fDeriv1 f y (g₁ y)) u := by
  have h1 : (fun y ↦ fDeriv1 f y (g₁ y)) = fun y ↦ fTensor f 1 y (fun _ : Fin 1 ↦ g₁ y) := by
    funext y; simp only [fDeriv1_def]; congr 1; funext i; fin_cases i; rfl
  rw [h1]
  exact differentiableAt_fTensor_comp (by simpa using hf) (fun _ ↦ hg₁)

/-- Product-rule Fréchet derivative of `y ↦ fTensor f k y (fun i ↦ g i y)` applied to `h`. -/
theorem fderiv_fTensor_comp_apply {k : ℕ} {f : E → E}
    (hf : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) f)
    {g : Fin k → E → E} {u : E} (hg : ∀ i : Fin k, DifferentiableAt ℝ (g i) u) (h : E) :
    fderiv ℝ (fun y ↦ fTensor f k y (fun i ↦ g i y)) u h =
      fTensor f (k + 1) u (Fin.cons h (fun i ↦ g i u)) +
        ∑ i : Fin k, fTensor f k u (Function.update (fun j ↦ g j u) i (fderiv ℝ (g i) u h)) := by
  have hft : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) u :=
    hf.differentiable_iteratedFDeriv (by norm_cast; omega) u
  have happ := HasFDerivAt.continuousMultilinearMap_apply hft.hasFDerivAt
    (fun i ↦ (hg i).hasFDerivAt)
  have hcoe := congrFun (congrArg DFunLike.coe happ.fderiv) h
  simpa [fTensor_def, iteratedFDeriv_succ_apply_left] using hcoe

private lemma fderiv_fDeriv1_comp_apply {f g₁ : E → E} (hf : ContDiff ℝ 2 f) {u : E}
    (hg₁ : DifferentiableAt ℝ g₁ u) (h : E) :
    fderiv ℝ (fun y ↦ fDeriv1 f y (g₁ y)) u h =
      fDeriv2 f u h (g₁ u) + fDeriv1 f u (fderiv ℝ g₁ u h) := by
  have h1 : (fun y ↦ fDeriv1 f y (g₁ y)) = fun y ↦ fTensor f 1 y (fun _ : Fin 1 ↦ g₁ y) := by
    funext y; simp only [fDeriv1_def]; congr 1; funext i; fin_cases i; rfl
  rw [h1, fderiv_fTensor_comp_apply (k := 1) (by simpa using hf) (fun _ ↦ hg₁) h,
    Fin.sum_univ_one]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [fDeriv2_def]; congr 1; funext i; fin_cases i <;> rfl
  · simp only [fDeriv1_def]; congr 1; funext i; fin_cases i; rfl

private lemma fderiv_fDeriv2_comp_apply {f g₁ g₂ : E → E} (hf : ContDiff ℝ 3 f) {u : E}
    (hg₁ : DifferentiableAt ℝ g₁ u) (hg₂ : DifferentiableAt ℝ g₂ u) (h : E) :
    fderiv ℝ (fun y ↦ fDeriv2 f y (g₁ y) (g₂ y)) u h =
      fDeriv3 f u h (g₁ u) (g₂ u) +
        fDeriv2 f u (fderiv ℝ g₁ u h) (g₂ u) +
        fDeriv2 f u (g₁ u) (fderiv ℝ g₂ u h) := by
  have h1 : (fun y ↦ fDeriv2 f y (g₁ y) (g₂ y)) =
      fun y ↦ fTensor f 2 y (![g₁ y, g₂ y]) := rfl
  rw [h1, fderiv_fTensor_comp_apply (k := 2) (by simpa using hf)
    (fun i ↦ by fin_cases i <;> assumption) h, Fin.sum_univ_two, ← add_assoc]
  simp only [upd2_0, upd2_1, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl

private lemma fderiv_fDeriv3_comp_apply {f g₁ g₂ g₃ : E → E} (hf : ContDiff ℝ 4 f) {u : E}
    (hg₁ : DifferentiableAt ℝ g₁ u) (hg₂ : DifferentiableAt ℝ g₂ u)
    (hg₃ : DifferentiableAt ℝ g₃ u) (h : E) :
    fderiv ℝ (fun y ↦ fDeriv3 f y (g₁ y) (g₂ y) (g₃ y)) u h =
      fDeriv4 f u h (g₁ u) (g₂ u) (g₃ u) +
        fDeriv3 f u (fderiv ℝ g₁ u h) (g₂ u) (g₃ u) +
        fDeriv3 f u (g₁ u) (fderiv ℝ g₂ u h) (g₃ u) +
        fDeriv3 f u (g₁ u) (g₂ u) (fderiv ℝ g₃ u h) := by
  have h1 : (fun y ↦ fDeriv3 f y (g₁ y) (g₂ y) (g₃ y)) =
      fun y ↦ fTensor f 3 y (![g₁ y, g₂ y, g₃ y]) := rfl
  rw [h1, fderiv_fTensor_comp_apply (k := 3) (by simpa using hf)
    (fun i ↦ by fin_cases i <;> assumption) h, Fin.sum_univ_three, ← add_assoc, ← add_assoc]
  simp only [upd3_0, upd3_1, upd3_2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]; rfl

private lemma fderiv_fDeriv4_comp_apply {f g₁ g₂ g₃ g₄ : E → E} (hf : ContDiff ℝ 5 f) {u : E}
    (hg₁ : DifferentiableAt ℝ g₁ u) (hg₂ : DifferentiableAt ℝ g₂ u)
    (hg₃ : DifferentiableAt ℝ g₃ u) (hg₄ : DifferentiableAt ℝ g₄ u) (h : E) :
    fderiv ℝ (fun y ↦ fDeriv4 f y (g₁ y) (g₂ y) (g₃ y) (g₄ y)) u h =
      fDeriv5 f u h (g₁ u) (g₂ u) (g₃ u) (g₄ u) +
        fDeriv4 f u (fderiv ℝ g₁ u h) (g₂ u) (g₃ u) (g₄ u) +
        fDeriv4 f u (g₁ u) (fderiv ℝ g₂ u h) (g₃ u) (g₄ u) +
        fDeriv4 f u (g₁ u) (g₂ u) (fderiv ℝ g₃ u h) (g₄ u) +
        fDeriv4 f u (g₁ u) (g₂ u) (g₃ u) (fderiv ℝ g₄ u h) := by
  have h1 : (fun y ↦ fDeriv4 f y (g₁ y) (g₂ y) (g₃ y) (g₄ y)) =
      fun y ↦ fTensor f 4 y (![g₁ y, g₂ y, g₃ y, g₄ y]) := rfl
  rw [h1, fderiv_fTensor_comp_apply (k := 4) (by simpa using hf)
    (fun i ↦ by fin_cases i <;> assumption) h,
    Fin.sum_univ_four, ← add_assoc, ← add_assoc, ← add_assoc]
  simp only [upd4_0, upd4_1, upd4_2, upd4_3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]; rfl

private lemma differentiableAt_fDeriv2_comp {f g₁ g₂ : E → E} (hf : ContDiff ℝ 3 f) {u : E}
    (hg₁ : DifferentiableAt ℝ g₁ u) (hg₂ : DifferentiableAt ℝ g₂ u) :
    DifferentiableAt ℝ (fun y ↦ fDeriv2 f y (g₁ y) (g₂ y)) u := by
  have h1 : (fun y ↦ fDeriv2 f y (g₁ y) (g₂ y)) =
      fun y ↦ fTensor f 2 y (fun i : Fin 2 ↦ ![g₁, g₂] i y) := by
    funext y; simp only [fDeriv2_apply]; congr 1; funext i; fin_cases i <;> rfl
  rw [h1]; exact differentiableAt_fTensor_comp (k := 2) (by simpa using hf)
    (fun i ↦ by fin_cases i <;> assumption)

private lemma differentiableAt_fDeriv3_comp {f g₁ g₂ g₃ : E → E} (hf : ContDiff ℝ 4 f) {u : E}
    (hg₁ : DifferentiableAt ℝ g₁ u) (hg₂ : DifferentiableAt ℝ g₂ u)
    (hg₃ : DifferentiableAt ℝ g₃ u) :
    DifferentiableAt ℝ (fun y ↦ fDeriv3 f y (g₁ y) (g₂ y) (g₃ y)) u := by
  have h1 : (fun y ↦ fDeriv3 f y (g₁ y) (g₂ y) (g₃ y)) =
      fun y ↦ fTensor f 3 y (fun i : Fin 3 ↦ ![g₁, g₂, g₃] i y) := by
    funext y; simp only [fDeriv3_apply]; congr 1; funext i; fin_cases i <;> rfl
  rw [h1]; exact differentiableAt_fTensor_comp (k := 3) (by simpa using hf)
    (fun i ↦ by fin_cases i <;> assumption)

private lemma differentiableAt_fDeriv4_comp {f g₁ g₂ g₃ g₄ : E → E} (hf : ContDiff ℝ 5 f) {u : E}
    (hg₁ : DifferentiableAt ℝ g₁ u) (hg₂ : DifferentiableAt ℝ g₂ u)
    (hg₃ : DifferentiableAt ℝ g₃ u) (hg₄ : DifferentiableAt ℝ g₄ u) :
    DifferentiableAt ℝ (fun y ↦ fDeriv4 f y (g₁ y) (g₂ y) (g₃ y) (g₄ y)) u := by
  have h1 : (fun y ↦ fDeriv4 f y (g₁ y) (g₂ y) (g₃ y) (g₄ y)) =
      fun y ↦ fTensor f 4 y (fun i : Fin 4 ↦ ![g₁, g₂, g₃, g₄] i y) := by
    funext y; simp only [fDeriv4_apply]; congr 1; funext i; fin_cases i <;> rfl
  rw [h1]; exact differentiableAt_fTensor_comp (k := 4) (by simpa using hf)
    (fun i ↦ by fin_cases i <;> assumption)

/-- First-order autonomous jet `u^{(1)} = v = f(u)` (`chapter03.tex`, line 74). -/
theorem autonomousJet_one_eq (f : E → E) (u : E) : ODE.autonomousJet f 1 u = f u :=
  ODE.autonomousJet_one f u

/-- Second-order autonomous jet `u^{(2)} = w = f'(u) v` (`chapter03.tex`, line 75). -/
theorem autonomousJet_two_eq (f : E → E) (u : E) :
    ODE.autonomousJet f 2 u = fDeriv1 f u (ODE.autonomousJet f 1 u) := by
  rw [ODE.autonomousJet_two, fDeriv1_apply, ODE.autonomousJet_one]

/-- Third-order autonomous jet `u^{(3)} = p = f''(u)(v, v) + f'(u) w` (`chapter03.tex`, line 76). -/
theorem autonomousJet_three_eq {f : E → E} (hf : ContDiff ℝ 2 f) (u : E) :
    let v := ODE.autonomousJet f 1 u
    let w := ODE.autonomousJet f 2 u
    ODE.autonomousJet f 3 u = fDeriv2 f u v v + fDeriv1 f u w := by
  dsimp only
  have hj2 : ODE.autonomousJet f 2 = fun y ↦ fDeriv1 f y (ODE.autonomousJet f 1 y) :=
    funext (autonomousJet_two_eq f)
  have hd1 : DifferentiableAt ℝ (ODE.autonomousJet f 1) u :=
    (ODE.differentiable_autonomousJet (hf.of_le (by norm_num))) u
  rw [ODE.autonomousJet_succ (n := 2), hj2, fderiv_fDeriv1_comp_apply hf hd1 (f u),
    ← ODE.autonomousJet_succ (n := 1), ← ODE.autonomousJet_one f u]
  dsimp only; rw [← autonomousJet_two_eq f u]

/-- Fourth-order autonomous jet
`u^{(4)} = q = f'''(u)(v, v, v) + 3 f''(u)(v, w) + f'(u) p` (`chapter03.tex`, line 77). -/
theorem autonomousJet_four_eq {f : E → E} (hf : ContDiff ℝ 3 f) (u : E) :
    let v := ODE.autonomousJet f 1 u
    let w := ODE.autonomousJet f 2 u
    let p := ODE.autonomousJet f 3 u
    ODE.autonomousJet f 4 u =
      fDeriv3 f u v v v + (3 : ℝ) • fDeriv2 f u v w + fDeriv1 f u p := by
  dsimp only
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hj3 : ODE.autonomousJet f 3 = fun y ↦
      fDeriv2 f y (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 1 y) +
        fDeriv1 f y (ODE.autonomousJet f 2 y) := funext (autonomousJet_three_eq hf2)
  have hd : ∀ k ≤ 3, DifferentiableAt ℝ (ODE.autonomousJet f k) u := fun k hk ↦
    (ODE.differentiable_autonomousJet (hf.of_le (by norm_cast))) u
  have hsum := congrFun (congrArg DFunLike.coe
    ((differentiableAt_fDeriv2_comp hf (hd 1 (by norm_num)) (hd 1 (by norm_num))).hasFDerivAt.add
      (differentiableAt_fDeriv1_comp hf2 (hd 2 (by norm_num))).hasFDerivAt).fderiv) (f u)
  set v := ODE.autonomousJet f 1 u; set w := ODE.autonomousJet f 2 u
  set p := ODE.autonomousJet f 3 u
  rw [ODE.autonomousJet_succ (n := 3), hj3]
  change (fderiv ℝ ((fun y ↦ fDeriv2 f y (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 1 y)) +
    fun y ↦ fDeriv1 f y (ODE.autonomousJet f 2 y)) u) (f u) = _
  rw [hsum, add_apply, fderiv_fDeriv2_comp_apply hf (hd 1 (by norm_num)) (hd 1 (by norm_num)) (f u),
    fderiv_fDeriv1_comp_apply hf2 (hd 2 (by norm_num)) (f u), ← ODE.autonomousJet_succ (n := 1),
    ← ODE.autonomousJet_succ (n := 2), ← ODE.autonomousJet_one f u,
    fDeriv2_symm hf2.contDiffAt w v]
  module

/-- Fifth-order autonomous jet
`u^{(5)} = r = f^{(4)}(u)(v,v,v,v) + 6 f'''(u)(v,v,w) + 3 f''(u)(w,w) + 4 f''(u)(v,p) + f'(u) q`
(`chapter03.tex`, lines 80–84). -/
theorem autonomousJet_five_eq {f : E → E} (hf : ContDiff ℝ 4 f) (u : E) :
    let v := ODE.autonomousJet f 1 u
    let w := ODE.autonomousJet f 2 u
    let p := ODE.autonomousJet f 3 u
    let q := ODE.autonomousJet f 4 u
    ODE.autonomousJet f 5 u =
      fDeriv4 f u v v v v + (6 : ℝ) • fDeriv3 f u v v w + (3 : ℝ) • fDeriv2 f u w w +
        (4 : ℝ) • fDeriv2 f u v p + fDeriv1 f u q := by
  dsimp only
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hj4 : ODE.autonomousJet f 4 = fun y ↦
      fDeriv3 f y (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 1 y) +
        (3 : ℝ) • fDeriv2 f y (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 2 y) +
        fDeriv1 f y (ODE.autonomousJet f 3 y) := funext (autonomousJet_four_eq hf3)
  have hd : ∀ k ≤ 4, DifferentiableAt ℝ (ODE.autonomousJet f k) u := fun k hk ↦
    (ODE.differentiable_autonomousJet (hf.of_le (by norm_cast))) u
  have hd1 := hd 1 (by norm_num); have hd2 := hd 2 (by norm_num); have hd3 := hd 3 (by norm_num)
  have hsum := congrFun (congrArg DFunLike.coe
    (((differentiableAt_fDeriv3_comp hf hd1 hd1 hd1).hasFDerivAt.add
      ((differentiableAt_fDeriv2_comp hf3 hd1 hd2).hasFDerivAt.const_smul (3 : ℝ))).add
      (differentiableAt_fDeriv1_comp hf2 hd3).hasFDerivAt).fderiv) (f u)
  set v := ODE.autonomousJet f 1 u; set w := ODE.autonomousJet f 2 u
  set p := ODE.autonomousJet f 3 u; set q := ODE.autonomousJet f 4 u
  rw [ODE.autonomousJet_succ (n := 4), hj4]
  change (fderiv ℝ (((fun y ↦ fDeriv3 f y (ODE.autonomousJet f 1 y)
    (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 1 y)) +
    (3 : ℝ) • fun y ↦ fDeriv2 f y (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 2 y)) +
    fun y ↦ fDeriv1 f y (ODE.autonomousJet f 3 y)) u) (f u) = _
  rw [hsum, add_apply, add_apply, smul_apply, fderiv_fDeriv3_comp_apply hf hd1 hd1 hd1 (f u),
    fderiv_fDeriv2_comp_apply hf3 hd1 hd2 (f u), fderiv_fDeriv1_comp_apply hf2 hd3 (f u),
    ← ODE.autonomousJet_succ (n := 1), ← ODE.autonomousJet_succ (n := 2),
    ← ODE.autonomousJet_succ (n := 3), ← ODE.autonomousJet_one f u,
    fDeriv3_symm_left hf3.contDiffAt w v v, fDeriv3_symm_right hf3.contDiffAt v w v]
  module

/-- Sixth-order autonomous jet `u^{(6)} = r'` (`chapter03.tex`, lines 88–94). -/
theorem autonomousJet_six_eq {f : E → E} (hf : ContDiff ℝ 5 f) (u : E) :
    let v := ODE.autonomousJet f 1 u
    let w := ODE.autonomousJet f 2 u
    let p := ODE.autonomousJet f 3 u
    let q := ODE.autonomousJet f 4 u
    let r := ODE.autonomousJet f 5 u
    ODE.autonomousJet f 6 u =
      fDeriv5 f u v v v v v + (10 : ℝ) • fDeriv4 f u v v v w +
        (15 : ℝ) • fDeriv3 f u v w w + (10 : ℝ) • fDeriv3 f u v v p +
        (10 : ℝ) • fDeriv2 f u w p + (5 : ℝ) • fDeriv2 f u v q + fDeriv1 f u r := by
  dsimp only
  have hf4 : ContDiff ℝ 4 f := hf.of_le (by norm_num)
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hj5 : ODE.autonomousJet f 5 = fun y ↦
      fDeriv4 f y (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 1 y)
          (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 1 y) +
        (6 : ℝ) • fDeriv3 f y (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 1 y)
          (ODE.autonomousJet f 2 y) +
        (3 : ℝ) • fDeriv2 f y (ODE.autonomousJet f 2 y) (ODE.autonomousJet f 2 y) +
        (4 : ℝ) • fDeriv2 f y (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 3 y) +
        fDeriv1 f y (ODE.autonomousJet f 4 y) := funext (autonomousJet_five_eq hf4)
  have hd : ∀ k ≤ 5, DifferentiableAt ℝ (ODE.autonomousJet f k) u := fun k hk ↦
    (ODE.differentiable_autonomousJet (hf.of_le (by norm_cast))) u
  have hd1 := hd 1 (by norm_num); have hd2 := hd 2 (by norm_num)
  have hd3 := hd 3 (by norm_num); have hd4 := hd 4 (by norm_num)
  have hsum := congrFun (congrArg DFunLike.coe
    (((((differentiableAt_fDeriv4_comp hf hd1 hd1 hd1 hd1).hasFDerivAt.add
      ((differentiableAt_fDeriv3_comp hf4 hd1 hd1 hd2).hasFDerivAt.const_smul (6 : ℝ))).add
      ((differentiableAt_fDeriv2_comp hf3 hd2 hd2).hasFDerivAt.const_smul (3 : ℝ))).add
      ((differentiableAt_fDeriv2_comp hf3 hd1 hd3).hasFDerivAt.const_smul (4 : ℝ))).add
      (differentiableAt_fDeriv1_comp hf2 hd4).hasFDerivAt).fderiv) (f u)
  set v := ODE.autonomousJet f 1 u; set w := ODE.autonomousJet f 2 u
  set p := ODE.autonomousJet f 3 u; set q := ODE.autonomousJet f 4 u
  set r := ODE.autonomousJet f 5 u
  rw [ODE.autonomousJet_succ (n := 5), hj5]
  change (fderiv ℝ (((((fun y ↦ fDeriv4 f y (ODE.autonomousJet f 1 y)
    (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 1 y)) +
    (6 : ℝ) • fun y ↦ fDeriv3 f y (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 1 y)
      (ODE.autonomousJet f 2 y)) +
    (3 : ℝ) • fun y ↦ fDeriv2 f y (ODE.autonomousJet f 2 y) (ODE.autonomousJet f 2 y)) +
    (4 : ℝ) • fun y ↦ fDeriv2 f y (ODE.autonomousJet f 1 y) (ODE.autonomousJet f 3 y)) +
    fun y ↦ fDeriv1 f y (ODE.autonomousJet f 4 y)) u) (f u) = _
  rw [hsum, add_apply, add_apply, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    fderiv_fDeriv4_comp_apply hf hd1 hd1 hd1 hd1 (f u),
    fderiv_fDeriv3_comp_apply hf4 hd1 hd1 hd2 (f u), fderiv_fDeriv2_comp_apply hf3 hd2 hd2 (f u),
    fderiv_fDeriv2_comp_apply hf3 hd1 hd3 (f u), fderiv_fDeriv1_comp_apply hf2 hd4 (f u),
    ← ODE.autonomousJet_succ (n := 1), ← ODE.autonomousJet_succ (n := 2),
    ← ODE.autonomousJet_succ (n := 3), ← ODE.autonomousJet_succ (n := 4),
    ← ODE.autonomousJet_one f u, fDeriv4_symm_01 hf4.contDiffAt w v v v,
    fDeriv4_symm_12 hf4.contDiffAt v w v v, fDeriv4_symm_23 hf4.contDiffAt v v w v,
    fDeriv3_symm_left hf3.contDiffAt w v w, fDeriv2_symm hf2.contDiffAt p w]
  module

private lemma iteratedDeriv_jet_on {f : E → E} {u : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hu : ∀ t ∈ s, HasDerivAt u (f (u t)) t)
    {k : ℕ} (hf : ContDiff ℝ (k : ℕ∞ω) f) {t : ℝ} (ht : t ∈ s)
    (n : ℕ) (hn : n - 1 ≤ k) :
    iteratedDeriv n u t = ODE.autonomousJet f n (u t) :=
  ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by exact_mod_cast hn) ht

/-- First derivative along a solution `u' = f(u)` on an open set `s` (`chapter03.tex`, line 74). -/
theorem iteratedDeriv_one_eq_on {f : E → E} {u : ℝ → E} {s : Set ℝ}
    (hu : ∀ t ∈ s, HasDerivAt u (f (u t)) t) {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv 1 u t = f (u t) := by
  rw [iteratedDeriv_one]; exact (hu t ht).deriv

/-- Second derivative along a solution `u' = f(u)` on an open set `s` (`chapter03.tex`, line 75). -/
theorem iteratedDeriv_two_eq_on {f : E → E} {u : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hu : ∀ t ∈ s, HasDerivAt u (f (u t)) t)
    (hf : ContDiff ℝ 1 f) {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv 2 u t = fDeriv1 f (u t) (iteratedDeriv 1 u t) := by
  rw [iteratedDeriv_jet_on hs hu hf ht 2 (by norm_num),
    iteratedDeriv_jet_on hs hu hf ht 1 (by norm_num)]
  exact autonomousJet_two_eq f (u t)

/-- Third derivative along a solution `u' = f(u)` on an open set `s` (`chapter03.tex`, line 76). -/
theorem iteratedDeriv_three_eq_on {f : E → E} {u : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hu : ∀ t ∈ s, HasDerivAt u (f (u t)) t)
    (hf : ContDiff ℝ 2 f) {t : ℝ} (ht : t ∈ s) :
    let v := iteratedDeriv 1 u t; let w := iteratedDeriv 2 u t
    iteratedDeriv 3 u t = fDeriv2 f (u t) v v + fDeriv1 f (u t) w := by
  dsimp only
  rw [iteratedDeriv_jet_on hs hu hf ht 3 (by norm_num),
    iteratedDeriv_jet_on hs hu hf ht 2 (by norm_num),
    iteratedDeriv_jet_on hs hu hf ht 1 (by norm_num)]
  exact autonomousJet_three_eq hf (u t)

/-- Fourth derivative along a solution `u' = f(u)` on an open set `s` (`chapter03.tex`, line 77). -/
theorem iteratedDeriv_four_eq_on {f : E → E} {u : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hu : ∀ t ∈ s, HasDerivAt u (f (u t)) t)
    (hf : ContDiff ℝ 3 f) {t : ℝ} (ht : t ∈ s) :
    let v := iteratedDeriv 1 u t; let w := iteratedDeriv 2 u t; let p := iteratedDeriv 3 u t
    iteratedDeriv 4 u t =
      fDeriv3 f (u t) v v v + (3 : ℝ) • fDeriv2 f (u t) v w + fDeriv1 f (u t) p := by
  dsimp only
  have h := iteratedDeriv_jet_on hs hu hf ht
  rw [h 4 (by norm_num), h 3 (by norm_num), h 2 (by norm_num), h 1 (by norm_num)]
  exact autonomousJet_four_eq hf (u t)

/-- Fifth derivative along a solution `u' = f(u)` on an open set `s`
(`chapter03.tex`, lines 80–84). -/
theorem iteratedDeriv_five_eq_on {f : E → E} {u : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hu : ∀ t ∈ s, HasDerivAt u (f (u t)) t)
    (hf : ContDiff ℝ 4 f) {t : ℝ} (ht : t ∈ s) :
    let v := iteratedDeriv 1 u t; let w := iteratedDeriv 2 u t
    let p := iteratedDeriv 3 u t; let q := iteratedDeriv 4 u t
    iteratedDeriv 5 u t =
      fDeriv4 f (u t) v v v v + (6 : ℝ) • fDeriv3 f (u t) v v w + (3 : ℝ) • fDeriv2 f (u t) w w +
        (4 : ℝ) • fDeriv2 f (u t) v p + fDeriv1 f (u t) q := by
  dsimp only
  have h := iteratedDeriv_jet_on hs hu hf ht
  rw [h 5 (by norm_num), h 4 (by norm_num), h 3 (by norm_num), h 2 (by norm_num), h 1 (by norm_num)]
  exact autonomousJet_five_eq hf (u t)

/-- Sixth derivative along a solution `u' = f(u)` on an open set `s`
(`chapter03.tex`, lines 88–94). -/
theorem iteratedDeriv_six_eq_on {f : E → E} {u : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hu : ∀ t ∈ s, HasDerivAt u (f (u t)) t)
    (hf : ContDiff ℝ 5 f) {t : ℝ} (ht : t ∈ s) :
    let v := iteratedDeriv 1 u t; let w := iteratedDeriv 2 u t
    let p := iteratedDeriv 3 u t; let q := iteratedDeriv 4 u t; let r := iteratedDeriv 5 u t
    iteratedDeriv 6 u t =
      fDeriv5 f (u t) v v v v v + (10 : ℝ) • fDeriv4 f (u t) v v v w +
        (15 : ℝ) • fDeriv3 f (u t) v w w + (10 : ℝ) • fDeriv3 f (u t) v v p +
        (10 : ℝ) • fDeriv2 f (u t) w p + (5 : ℝ) • fDeriv2 f (u t) v q + fDeriv1 f (u t) r := by
  dsimp only
  have h := iteratedDeriv_jet_on hs hu hf ht
  rw [h 6 (by norm_num), h 5 (by norm_num), h 4 (by norm_num), h 3 (by norm_num), h 2 (by norm_num),
    h 1 (by norm_num)]
  exact autonomousJet_six_eq hf (u t)

/-! #### Expanded `u^{(3)}` and `u^{(4)}` (`chapter03.tex`, lines 112–118) -/

/-- Expanded third-order autonomous jet `u^{(3)} = f''(f, f) + f' f' f`
(`chapter03.tex`, line 113). -/
theorem autonomousJet_three_expanded {f : E → E} (hf : ContDiff ℝ 2 f) (u : E) :
    ODE.autonomousJet f 3 u =
      fDeriv2 f u (f u) (f u) + fDeriv1 f u (fDeriv1 f u (f u)) := by
  rw [autonomousJet_three_eq hf u, autonomousJet_two_eq f u, autonomousJet_one_eq f u]

/-- Expanded fourth-order autonomous jet
`u^{(4)} = f'''(f, f, f) + 3 f''(f, f' f) + f' f''(f, f) + f' f' f' f`
(`chapter03.tex`, line 117). -/
theorem autonomousJet_four_expanded {f : E → E} (hf : ContDiff ℝ 3 f) (u : E) :
    ODE.autonomousJet f 4 u =
      fDeriv3 f u (f u) (f u) (f u) +
        (3 : ℝ) • fDeriv2 f u (f u) (fDeriv1 f u (f u)) +
        fDeriv1 f u (fDeriv2 f u (f u) (f u)) +
        fDeriv1 f u (fDeriv1 f u (fDeriv1 f u (f u))) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  rw [autonomousJet_four_eq hf u, autonomousJet_three_expanded hf2 u,
    autonomousJet_two_eq f u, autonomousJet_one_eq f u, fDeriv1_add, ← add_assoc]

end AutonomousJetDerivatives

end
end
end Papers.arxiv_2610_12888
