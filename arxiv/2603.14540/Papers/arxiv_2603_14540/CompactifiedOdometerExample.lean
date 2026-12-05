module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Claramunt, "Combinatorial
   approximations of dynamical systems: a separated graph approach", arXiv:2603.14540v1,
   https://arxiv.org/abs/2603.14540v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2603_14540.EssentialMinimality

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Example: The Shift Map on the One-Point Compactification of the Integers

Formalizes Example 4 (`\label{example:compactified_odometer}`, and Section 4.2, Example 4.12) of
Joan Claramunt,
*Combinatorial approximations of dynamical systems: a separated graph approach*
(`arXiv:2603.14540v1`), under standard Lean axioms: clopen blocks and metric on
`OnePoint ℤ`, shift `compactifiedShiftHomeomorph`, `add`-refined partition sequence
`compactifiedPartition` ($\mathrm{diam}(V_n) = (2n + 2)/(2 + n)^2 \to 0$), `h`-diagram
cardinalities and routing, and essential minimality with unique minimal set `{∞}`.
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2603_14540

open Filter Function Set TopologicalSpace
open scoped Clopens Finset OnePoint Topology

/-! ### 1. Clopen basis blocks, metric, shift, and refined partition sequence -/

section BlocksAndMetric

/-- Clopen singleton `{(j : OnePoint ℤ)}` in `OnePoint ℤ`. -/
def compactifiedSingleton (j : ℤ) : TopologicalSpace.Clopens (OnePoint ℤ) where
  carrier := {(j : OnePoint ℤ)}
  isClopen' := ⟨isClosed_singleton, by
    rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete _⟩

@[simp] theorem coe_compactifiedSingleton (j : ℤ) :
    (compactifiedSingleton j : Set (OnePoint ℤ)) = {(j : OnePoint ℤ)} := by rfl

@[simp] theorem mem_compactifiedSingleton_iff {j : ℤ} {x : OnePoint ℤ} :
    x ∈ compactifiedSingleton j ↔ x = (j : OnePoint ℤ) := by
  change x ∈ (compactifiedSingleton j : Set (OnePoint ℤ)) ↔ _; simp

theorem compactifiedSingleton_ne_bot (j : ℤ) : compactifiedSingleton j ≠ ⊥ := fun h ↦
  (h ▸ mem_compactifiedSingleton_iff.mpr rfl : (j : OnePoint ℤ) ∈ (⊥ : _))

theorem compactifiedSingleton_injective : Function.Injective compactifiedSingleton := fun _ _ h ↦
  OnePoint.coe_injective
    (mem_compactifiedSingleton_iff.mp (h ▸ mem_compactifiedSingleton_iff.mpr rfl))

@[simp] theorem compactifiedSingleton_eq_iff {j₁ j₂ : ℤ} :
    compactifiedSingleton j₁ = compactifiedSingleton j₂ ↔ j₁ = j₂ :=
  compactifiedSingleton_injective.eq_iff

/-- Clopen neighborhood `V_F = (ℤ \ F) ∪ {∞}` in `OnePoint ℤ` for `F : Finset ℤ`. -/
def compactifiedComplFinset (F : Finset ℤ) : TopologicalSpace.Clopens (OnePoint ℤ) where
  carrier := ((↑) '' (F : Set ℤ))ᶜ
  isClopen' := isClopen_compl_iff.mpr
    ⟨OnePoint.isClosed_image_coe.mpr ⟨isClosed_discrete _, F.finite_toSet.isCompact⟩,
      OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)⟩

@[simp] theorem coe_compactifiedComplFinset (F : Finset ℤ) :
    (compactifiedComplFinset F : Set (OnePoint ℤ)) = ((↑) '' (F : Set ℤ))ᶜ := by rfl

@[simp] theorem mem_compactifiedComplFinset_coe_iff {F : Finset ℤ} {m : ℤ} :
    (m : OnePoint ℤ) ∈ compactifiedComplFinset F ↔ m ∉ F := by
  change (m : OnePoint ℤ) ∈ ((↑) '' (F : Set ℤ))ᶜ ↔ m ∉ F
  simp [OnePoint.coe_injective.mem_set_image]

@[simp] theorem infty_mem_compactifiedComplFinset (F : Finset ℤ) :
    (∞ : OnePoint ℤ) ∈ compactifiedComplFinset F := by
  change (∞ : OnePoint ℤ) ∈ ((↑) '' (F : Set ℤ))ᶜ; exact OnePoint.infty_notMem_image_coe

theorem compactifiedComplFinset_ne_bot (F : Finset ℤ) : compactifiedComplFinset F ≠ ⊥ := fun h ↦
  (h ▸ infty_mem_compactifiedComplFinset F : (∞ : OnePoint ℤ) ∈ (⊥ : _))

theorem compactifiedComplFinset_ne_singleton (F : Finset ℤ) (j : ℤ) :
    compactifiedComplFinset F ≠ compactifiedSingleton j := fun h ↦
  OnePoint.infty_ne_coe j
    (mem_compactifiedSingleton_iff.mp (h ▸ infty_mem_compactifiedComplFinset F))

@[simp] theorem compactifiedComplFinset_le_iff {F₁ F₂ : Finset ℤ} :
    compactifiedComplFinset F₁ ≤ compactifiedComplFinset F₂ ↔ F₂ ⊆ F₁ := by
  refine ⟨fun h m hm ↦ ?_, fun hsub x hx ↦ ?_⟩
  · by_contra hm1
    exact mem_compactifiedComplFinset_coe_iff.mp
      (h (mem_compactifiedComplFinset_coe_iff.mpr hm1)) hm
  · induction x using OnePoint.rec with
    | infty => exact infty_mem_compactifiedComplFinset F₂
    | coe m => exact mem_compactifiedComplFinset_coe_iff.mpr fun hm ↦
        mem_compactifiedComplFinset_coe_iff.mp hx (hsub hm)

@[simp] theorem compactifiedSingleton_le_complFinset_iff {j : ℤ} {F : Finset ℤ} :
    compactifiedSingleton j ≤ compactifiedComplFinset F ↔ j ∉ F := by
  refine ⟨fun h ↦ mem_compactifiedComplFinset_coe_iff.mp
      (h (mem_compactifiedSingleton_iff.mpr rfl)), fun hj x hx ↦ ?_⟩
  change x ∈ compactifiedSingleton j at hx; rw [mem_compactifiedSingleton_iff] at hx
  exact hx ▸ mem_compactifiedComplFinset_coe_iff.mpr hj

/-- Clopen tail neighborhood `V_n = (ℤ \ {-n, ..., n}) ∪ {∞}` in `OnePoint ℤ`. -/
def compactifiedTail (n : ℕ) : TopologicalSpace.Clopens (OnePoint ℤ) :=
  compactifiedComplFinset (Finset.Icc (-(n : ℤ)) n)

theorem compactifiedTail_def (n : ℕ) :
    compactifiedTail n = compactifiedComplFinset (Finset.Icc (-(n : ℤ)) n) := by rfl

@[simp] theorem mem_compactifiedTail_coe_iff {n : ℕ} {m : ℤ} :
    (m : OnePoint ℤ) ∈ compactifiedTail n ↔ (n : ℤ) < |m| := by
  rw [compactifiedTail_def, mem_compactifiedComplFinset_coe_iff, Finset.mem_Icc, ← abs_le, not_le]

@[simp] theorem infty_mem_compactifiedTail (n : ℕ) : (∞ : OnePoint ℤ) ∈ compactifiedTail n :=
  infty_mem_compactifiedComplFinset _

theorem compactifiedTail_ne_bot (n : ℕ) : compactifiedTail n ≠ ⊥ := compactifiedComplFinset_ne_bot _

theorem compactifiedTail_ne_singleton (n : ℕ) (j : ℤ) :
    compactifiedTail n ≠ compactifiedSingleton j := compactifiedComplFinset_ne_singleton _ j

@[simp] theorem compactifiedTail_le_iff {m n : ℕ} :
    compactifiedTail m ≤ compactifiedTail n ↔ n ≤ m := by
  rw [compactifiedTail_def, compactifiedTail_def, compactifiedComplFinset_le_iff]
  refine ⟨fun hsub ↦ ?_, fun hle j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega⟩
  have hn := Finset.mem_Icc.mp (hsub (Finset.mem_Icc.mpr (by omega : -(n : ℤ) ≤ n ∧ _))); omega

@[simp] theorem compactifiedSingleton_le_compactifiedTail_iff {j : ℤ} {n : ℕ} :
    compactifiedSingleton j ≤ compactifiedTail n ↔ (n : ℤ) < |j| := by
  rw [compactifiedTail_def, compactifiedSingleton_le_complFinset_iff,
    Finset.mem_Icc, ← abs_le, not_le]

/-- Distance function on `OnePoint ℤ`: `d(n, m) = |n - m| / ((1 + |n|) * (1 + |m|))` and
`d(n, ∞) = d(∞, n) = 1 / (1 + |n|)`. -/
noncomputable def compactifiedOdometerDist : OnePoint ℤ → OnePoint ℤ → ℝ
  | ∞, ∞ => 0
  | ∞, (m : ℤ) => 1 / (1 + |(m : ℝ)|)
  | (n : ℤ), ∞ => 1 / (1 + |(n : ℝ)|)
  | (n : ℤ), (m : ℤ) => |(n : ℝ) - (m : ℝ)| / ((1 + |(n : ℝ)|) * (1 + |(m : ℝ)|))

@[simp] theorem compactifiedOdometerDist_infty_infty : compactifiedOdometerDist ∞ ∞ = 0 := by rfl
@[simp] theorem compactifiedOdometerDist_infty_coe (m : ℤ) :
    compactifiedOdometerDist ∞ (m : OnePoint ℤ) = 1 / (1 + |(m : ℝ)|) := by rfl
@[simp] theorem compactifiedOdometerDist_coe_infty (n : ℤ) :
    compactifiedOdometerDist (n : OnePoint ℤ) ∞ = 1 / (1 + |(n : ℝ)|) := by rfl
@[simp] theorem compactifiedOdometerDist_coe_coe (n m : ℤ) :
    compactifiedOdometerDist (n : OnePoint ℤ) (m : OnePoint ℤ) =
      |(n : ℝ) - (m : ℝ)| / ((1 + |(n : ℝ)|) * (1 + |(m : ℝ)|)) := by rfl

theorem compactifiedOdometerDist_self (x : OnePoint ℤ) : compactifiedOdometerDist x x = 0 := by
  induction x using OnePoint.rec with | infty => rfl | coe n => simp

theorem compactifiedOdometerDist_comm (x y : OnePoint ℤ) :
    compactifiedOdometerDist x y = compactifiedOdometerDist y x := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp [abs_sub_comm, mul_comm]

theorem compactifiedOdometerDist_nonneg (x y : OnePoint ℤ) : 0 ≤ compactifiedOdometerDist x y := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp only [compactifiedOdometerDist_infty_infty, compactifiedOdometerDist_infty_coe,
      compactifiedOdometerDist_coe_infty, compactifiedOdometerDist_coe_coe] <;> positivity

private theorem real_compactified_tri (n k m : ℝ) :
    (1 + |k|) * |n - m| ≤ (1 + |m|) * |n - k| + (1 + |n|) * |k - m| := by
  wlog hnm : n ≤ m
  · have h := this m k n (le_of_not_ge hnm)
    rw [abs_sub_comm m n, abs_sub_comm m k, abs_sub_comm k n] at h; linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hnm)]
  (rcases le_total k n with hkn | hnk <;>
    [rw [abs_of_nonneg (sub_nonneg.mpr hkn), abs_of_nonpos (sub_nonpos.mpr (hkn.trans hnm))];
     (rcases le_total k m with hkm | hmk <;>
       [rw [abs_of_nonpos (sub_nonpos.mpr hnk), abs_of_nonpos (sub_nonpos.mpr hkm)];
        rw [abs_of_nonpos (sub_nonpos.mpr hnk), abs_of_nonneg (sub_nonneg.mpr hmk)]])]) <;>
    (rcases abs_cases k with ⟨hk, _⟩ | ⟨hk, _⟩ <;> rcases abs_cases n with ⟨hn, _⟩ | ⟨hn, _⟩ <;>
      rcases abs_cases m with ⟨hm, _⟩ | ⟨hm, _⟩ <;> (rw [hk, hn, hm]; nlinarith))

private theorem tri_infty_coe_coe (k m : ℤ) :
    compactifiedOdometerDist ∞ (m : OnePoint ℤ) ≤
      compactifiedOdometerDist ∞ k + compactifiedOdometerDist k m := by
  simp only [compactifiedOdometerDist_infty_coe, compactifiedOdometerDist_coe_coe]
  have hk : (0 : ℝ) < 1 + |(k : ℝ)| := by positivity
  have hm : (0 : ℝ) < 1 + |(m : ℝ)| := by positivity
  rw [div_add_div _ _ hk.ne' (mul_pos hk hm).ne', div_le_div_iff₀ hm (mul_pos hk (mul_pos hk hm))]
  have hnum := abs_sub_le (k : ℝ) (m : ℝ) 0; simp only [sub_zero] at hnum; nlinarith [mul_pos hk hm]

theorem compactifiedOdometerDist_triangle (x y z : OnePoint ℤ) :
    compactifiedOdometerDist x z ≤
      compactifiedOdometerDist x y + compactifiedOdometerDist y z := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    induction z using OnePoint.rec
  · simp
  · simp
  · exact (compactifiedOdometerDist_self ∞).le.trans
      (add_nonneg (compactifiedOdometerDist_nonneg _ _) (compactifiedOdometerDist_nonneg _ _))
  · exact tri_infty_coe_coe _ _
  · simp
  · rename_i n m
    simp only [compactifiedOdometerDist_coe_coe, compactifiedOdometerDist_coe_infty,
      compactifiedOdometerDist_infty_coe]
    have hn : (0 : ℝ) < 1 + |(n : ℝ)| := by positivity
    have hm : (0 : ℝ) < 1 + |(m : ℝ)| := by positivity
    rw [div_add_div _ _ hn.ne' hm.ne']
    exact div_le_div_of_nonneg_right (by linarith [abs_sub (n : ℝ) (m : ℝ)]) (mul_pos hn hm).le
  · rename_i n k
    rw [compactifiedOdometerDist_comm (n : OnePoint ℤ) ∞, compactifiedOdometerDist_comm
      (n : OnePoint ℤ) k, compactifiedOdometerDist_comm (k : OnePoint ℤ) ∞, add_comm]
    exact tri_infty_coe_coe k n
  · rename_i n k m
    simp only [compactifiedOdometerDist_coe_coe]
    have hn : (0 : ℝ) < 1 + |(n : ℝ)| := by positivity
    have hk : (0 : ℝ) < 1 + |(k : ℝ)| := by positivity
    have hm : (0 : ℝ) < 1 + |(m : ℝ)| := by positivity
    rw [div_add_div _ _ (mul_pos hn hk).ne' (mul_pos hk hm).ne',
      div_le_div_iff₀ (mul_pos hn hm) (mul_pos (mul_pos hn hk) (mul_pos hk hm))]
    nlinarith [real_compactified_tri (n : ℝ) (k : ℝ) (m : ℝ), mul_pos (mul_pos hn hk) hm]

theorem compactifiedOdometerDist_eq_zero {x y : OnePoint ℤ}
    (h : compactifiedOdometerDist x y = 0) : x = y := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · rfl
  · rename_i m; rw [compactifiedOdometerDist_infty_coe] at h
    exfalso; linarith [show (0 : ℝ) < 1 / (1 + |(m : ℝ)|) by positivity]
  · rename_i n; rw [compactifiedOdometerDist_coe_infty] at h
    exfalso; linarith [show (0 : ℝ) < 1 / (1 + |(n : ℝ)|) by positivity]
  · rename_i n m; rw [compactifiedOdometerDist_coe_coe] at h
    have hnum := (div_eq_zero_iff.mp h).resolve_right (by positivity)
    exact OnePoint.coe_eq_coe.mpr (Int.cast_injective (sub_eq_zero.mp (abs_eq_zero.mp hnum)))

private theorem compactifiedOdometerDist_coe_lb {n : ℤ} {y : OnePoint ℤ} (hne : y ≠ n) :
    1 / ((1 + |(n : ℝ)|) * (2 + |(n : ℝ)|)) ≤ compactifiedOdometerDist (n : OnePoint ℤ) y := by
  induction y using OnePoint.rec with
  | infty =>
    rw [compactifiedOdometerDist_coe_infty]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith [abs_nonneg (n : ℝ)])
  | coe m =>
    rw [compactifiedOdometerDist_coe_coe]
    have hge1 : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hne (OnePoint.coe_eq_coe.mpr h.symm))
    have hm_le := abs_sub_le (m : ℝ) (n : ℝ) 0
    simp only [sub_zero, abs_sub_comm (m : ℝ) (n : ℝ)] at hm_le
    have h1 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 1 + |(n : ℝ)|) hge1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < 1 + |(n : ℝ)| by positivity]

/-- Metric space on `OnePoint ℤ` inducing the one-point compactification topology via
`compactifiedOdometerDist`. Not registered as a global instance. -/
@[expose, instance_reducible]
noncomputable def compactifiedOdometerMetric : MetricSpace (OnePoint ℤ) :=
  MetricSpace.ofDistTopology compactifiedOdometerDist compactifiedOdometerDist_self
    compactifiedOdometerDist_comm compactifiedOdometerDist_triangle
    (fun s ↦ ⟨fun hs x hx ↦ by
      induction x using OnePoint.rec with
      | infty =>
        have hfin : (((↑) ⁻¹' s : Set ℤ)ᶜ).Finite :=
          ((OnePoint.isOpen_iff_of_mem hx).mp hs).2.finite_of_discrete
        let N : ℕ := hfin.toFinset.sup Int.natAbs + 1
        refine ⟨1 / (1 + (N : ℝ)), by positivity, fun y hy ↦ ?_⟩
        induction y using OnePoint.rec with
        | infty => exact hx
        | coe m =>
          rw [compactifiedOdometerDist_infty_coe, one_div, one_div,
            inv_lt_inv₀ (by positivity) (by positivity)] at hy
          have hlt : (N : ℤ) < |m| := (Int.cast_lt (R := ℝ)).mp
            (by rw [Int.cast_natCast, Int.cast_abs]; linarith)
          rw [← not_le, abs_le] at hlt; by_contra hms
          have hle := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hms)
          rcases Int.natAbs_eq m with hm | hm <;> omega
      | coe n =>
        refine ⟨1 / ((1 + |(n : ℝ)|) * (2 + |(n : ℝ)|)), by positivity, fun y hy ↦ ?_⟩
        by_cases hyn : y = n; · exact hyn ▸ hx
        · linarith [compactifiedOdometerDist_coe_lb hyn],
      fun hs ↦ by
        rw [OnePoint.isOpen_def]; refine ⟨fun hinf ↦ ?_, isOpen_discrete _⟩
        obtain ⟨ε, hε, hball⟩ := hs ∞ hinf; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ((Finset.Icc (-(N : ℤ)) N).finite_toSet.subset fun m hm ↦ ?_).isCompact
        rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot
        have hmN : (N : ℝ) < |(m : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast (by rw [← not_le, abs_le]; exact hnot : (N : ℤ) < |m|)
        have hd : compactifiedOdometerDist ∞ (m : OnePoint ℤ) < ε := by
          rw [compactifiedOdometerDist_infty_coe, one_div, inv_lt_comm₀ (by positivity) hε]
          rw [one_div] at hN; linarith
        exact hm (hball m hd)⟩)
    (fun _ _ h ↦ compactifiedOdometerDist_eq_zero h)

theorem compactifiedOdometerMetric_dist (x y : OnePoint ℤ) :
    (let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric; dist x y) =
      compactifiedOdometerDist x y := rfl

/-- The shift homeomorphism `add : OnePoint ℤ ≃ₜ OnePoint ℤ` sending `n ↦ n + 1` and `∞ ↦ ∞`. -/
def compactifiedShiftHomeomorph : OnePoint ℤ ≃ₜ OnePoint ℤ :=
  Homeomorph.onePointCongr (Homeomorph.addRight (1 : ℤ))

@[simp] theorem compactifiedShiftHomeomorph_apply_coe (n : ℤ) :
    compactifiedShiftHomeomorph (n : OnePoint ℤ) = ((n + 1 : ℤ) : OnePoint ℤ) := by rfl
@[simp] theorem compactifiedShiftHomeomorph_apply_infty :
    compactifiedShiftHomeomorph (∞ : OnePoint ℤ) = ∞ := by rfl
@[simp] theorem compactifiedShiftHomeomorph_symm_apply_coe (n : ℤ) :
    compactifiedShiftHomeomorph.symm (n : OnePoint ℤ) = ((n - 1 : ℤ) : OnePoint ℤ) := by
  change ((n + -1 : ℤ) : OnePoint ℤ) = ((n - 1 : ℤ) : OnePoint ℤ); rw [← sub_eq_add_neg]
@[simp] theorem compactifiedShiftHomeomorph_symm_apply_infty :
    compactifiedShiftHomeomorph.symm (∞ : OnePoint ℤ) = ∞ := by rfl

@[simp] theorem compactifiedShiftHomeomorph_zpow_coe (k n : ℤ) :
    (compactifiedShiftHomeomorph ^ k) (n : OnePoint ℤ) = ((n + k : ℤ) : OnePoint ℤ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih => rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, ih,
      compactifiedShiftHomeomorph_apply_coe]; ring_nf
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one]
    change compactifiedShiftHomeomorph.symm ((compactifiedShiftHomeomorph ^ (-(m : ℤ))) ↑n) = _
    rw [ih, compactifiedShiftHomeomorph_symm_apply_coe]; ring_nf

@[simp] theorem compactifiedShiftHomeomorph_zpow_infty (k : ℤ) :
    (compactifiedShiftHomeomorph ^ k) (∞ : OnePoint ℤ) = ∞ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih => rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, ih]; rfl
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one]
    change compactifiedShiftHomeomorph.symm ((compactifiedShiftHomeomorph ^ (-(m : ℤ))) ∞) = ∞
    rw [ih, compactifiedShiftHomeomorph_symm_apply_infty]

theorem compactifiedShiftHomeomorph_fix_iff (x : OnePoint ℤ) :
    compactifiedShiftHomeomorph x = x ↔ x = ∞ := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe n => simp only [compactifiedShiftHomeomorph_apply_coe, OnePoint.coe_eq_coe,
      OnePoint.coe_ne_infty, iff_false]; omega

end BlocksAndMetric

section PartitionsAndRefinement

private theorem disjoint_tail_singleton_of_mem {n : ℕ} {j : ℤ}
    (hj : j ∈ Finset.Icc (-(n : ℤ)) n) :
    Disjoint (compactifiedTail n) (compactifiedSingleton j) := by
  rw [disjoint_iff]; ext x
  simp only [TopologicalSpace.Clopens.coe_inf, TopologicalSpace.Clopens.coe_bot, Set.mem_inter_iff,
    SetLike.mem_coe, mem_compactifiedSingleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hx rfl; have h := mem_compactifiedTail_coe_iff.mp hx; rw [← not_le, abs_le] at h
  exact h (Finset.mem_Icc.mp hj)

private noncomputable def compactifiedPartitionSucc (n : ℕ) :
    Finpartition (⊤ : TopologicalSpace.Clopens (OnePoint ℤ)) := by
  classical
  let P0 : Finset (TopologicalSpace.Clopens (OnePoint ℤ)) :=
    insert (compactifiedTail n) ((Finset.Icc (-(n : ℤ)) n).image compactifiedSingleton)
  refine Finpartition.ofErase P0 (Set.PairwiseDisjoint.supIndep fun A hA B hB hAB ↦ ?_) ?_
  · simp only [P0, Finset.coe_insert, Finset.coe_image, Finset.coe_Icc, Set.mem_insert_iff,
      Set.mem_image, Set.mem_Icc] at hA hB; change Disjoint A B
    rcases hA with rfl | ⟨j₁, hj₁, rfl⟩ <;> rcases hB with rfl | ⟨j₂, hj₂, rfl⟩
    · exact (hAB rfl).elim
    · exact disjoint_tail_singleton_of_mem (Finset.mem_Icc.mpr hj₂)
    · exact (disjoint_tail_singleton_of_mem (Finset.mem_Icc.mpr hj₁)).symm
    · rw [disjoint_iff]; ext x; simp only [TopologicalSpace.Clopens.coe_inf,
        TopologicalSpace.Clopens.coe_bot, Set.mem_inter_iff, SetLike.mem_coe,
        mem_compactifiedSingleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl heq; exact hAB (congrArg compactifiedSingleton (OnePoint.coe_injective heq))
  · ext x; simp only [P0, TopologicalSpace.Clopens.coe_finset_sup, id_eq,
      TopologicalSpace.Clopens.coe_top, Set.mem_iUnion, Finset.mem_insert, Finset.mem_image,
      Finset.mem_Icc, SetLike.mem_coe, Set.mem_univ, iff_true]
    induction x using OnePoint.rec with
    | infty => exact ⟨compactifiedTail n, Or.inl rfl, infty_mem_compactifiedTail n⟩
    | coe m =>
      by_cases hm : -(n : ℤ) ≤ m ∧ m ≤ (n : ℤ)
      · exact ⟨compactifiedSingleton m, Or.inr ⟨m, hm, rfl⟩, mem_compactifiedSingleton_iff.mpr rfl⟩
      · exact ⟨compactifiedTail n, Or.inl rfl,
          mem_compactifiedTail_coe_iff.mpr (by rw [← not_le, abs_le]; exact hm)⟩

private theorem parts_compactifiedPartitionSucc (n : ℕ) :
    (compactifiedPartitionSucc n).parts = (by
      classical
      exact insert (compactifiedTail n)
        ((Finset.Icc (-(n : ℤ)) n).image compactifiedSingleton)) := by
  classical
  dsimp only [compactifiedPartitionSucc, Finpartition.ofErase_parts]
  refine Finset.erase_eq_of_notMem ?_
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
  exact ⟨(compactifiedTail_ne_bot n).symm, fun j _ hj ↦ compactifiedSingleton_ne_bot j hj⟩

/-- The canonical sequence of clopen partitions for `OnePoint ℤ`: `compactifiedPartition 0 = {X}`
and `compactifiedPartition (n + 1) = {{j} | j ∈ [-n, n]} ∪ {V_n}`. -/
noncomputable def compactifiedPartition :
    ℕ → Finpartition (⊤ : TopologicalSpace.Clopens (OnePoint ℤ))
  | 0 => Finpartition.indiscrete top_ne_bot
  | n + 1 => compactifiedPartitionSucc n

theorem compactifiedPartition_zero :
    compactifiedPartition 0 = Finpartition.indiscrete top_ne_bot := by rfl

theorem mem_compactifiedPartition_succ_iff {n : ℕ}
    {Z : TopologicalSpace.Clopens (OnePoint ℤ)} :
    Z ∈ (compactifiedPartition (n + 1)).parts ↔
      Z = compactifiedTail n ∨ ∃ j ∈ Finset.Icc (-(n : ℤ)) n, Z = compactifiedSingleton j := by
  classical
  change Z ∈ (compactifiedPartitionSucc n).parts ↔ _
  rw [parts_compactifiedPartitionSucc, Finset.mem_insert, Finset.mem_image]; simp only [eq_comm]

theorem card_compactifiedPartition_zero : #(compactifiedPartition 0).parts = 1 := by
  simp [compactifiedPartition_zero]

theorem card_compactifiedPartition_pos {n : ℕ} (hn : 1 ≤ n) :
    #(compactifiedPartition n).parts = 2 * n := by
  classical
  rcases n with _ | k; · omega
  change #(compactifiedPartitionSucc k).parts = 2 * (k + 1)
  rw [parts_compactifiedPartitionSucc, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ compactifiedSingleton_injective, Int.card_Icc]
  · omega
  · simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
    intro j _ hj; exact (compactifiedTail_ne_singleton k j).symm hj

@[simp] theorem partOf_compactifiedPartition_zero (x : OnePoint ℤ) :
    Clopens.partOf (compactifiedPartition 0) x = ⊤ :=
  (Clopens.partOf_eq_iff (by simp [compactifiedPartition_zero])).mpr trivial

theorem diam_compactifiedSingleton (j : ℤ) :
    (let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric
     Metric.diam (compactifiedSingleton j : Set (OnePoint ℤ)) = 0) := by
  let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric
  dsimp only; rw [coe_compactifiedSingleton, Metric.diam_singleton]

private theorem dist_infty_coe_le_tail_bound (n : ℕ) {b : ℤ} (hb : (n : ℤ) < |b|) :
    compactifiedOdometerDist ∞ (b : OnePoint ℤ) ≤
      (2 * (n : ℝ) + 2) / ((2 + (n : ℝ)) ^ 2) := by
  rw [compactifiedOdometerDist_infty_coe]
  have hb1 : (n : ℝ) + 1 ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.add_one_le_of_lt hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem diam_compactifiedTail (n : ℕ) :
    (let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric
     Metric.diam (compactifiedTail n : Set (OnePoint ℤ)) =
       (2 * (n : ℝ) + 2) / ((2 + (n : ℝ)) ^ 2)) := by
  let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric; dsimp only
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [compactifiedOdometerMetric_dist]
    induction x using OnePoint.rec <;> induction y using OnePoint.rec
    · simp only [compactifiedOdometerDist_infty_infty]; positivity
    · exact dist_infty_coe_le_tail_bound n (mem_compactifiedTail_coe_iff.mp hy)
    · rw [compactifiedOdometerDist_comm]
      exact dist_infty_coe_le_tail_bound n (mem_compactifiedTail_coe_iff.mp hx)
    · rename_i a b; rw [compactifiedOdometerDist_coe_coe]
      have ha1 : (n : ℝ) + 1 ≤ |(a : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.add_one_le_of_lt (mem_compactifiedTail_coe_iff.mp hx)
      have hb1 : (n : ℝ) + 1 ≤ |(b : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.add_one_le_of_lt (mem_compactifiedTail_coe_iff.mp hy)
      have hab := abs_sub (a : ℝ) (b : ℝ)
      have hp : 0 ≤ |(a : ℝ)| - ((n : ℝ) + 1) := sub_nonneg.mpr ha1
      have hq : 0 ≤ |(b : ℝ)| - ((n : ℝ) + 1) := sub_nonneg.mpr hb1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hq, mul_nonneg hp hq]
  · have hx : (((n : ℤ) + 1 : ℤ) : OnePoint ℤ) ∈ (compactifiedTail n : Set (OnePoint ℤ)) :=
      mem_compactifiedTail_coe_iff.mpr (by rw [← not_le, abs_le]; omega)
    have hy : ((-((n : ℤ) + 1) : ℤ) : OnePoint ℤ) ∈ (compactifiedTail n : Set (OnePoint ℤ)) :=
      mem_compactifiedTail_coe_iff.mpr (by rw [← not_le, abs_le]; omega)
    have hd : dist (((n : ℤ) + 1 : ℤ) : OnePoint ℤ) ((-((n : ℤ) + 1) : ℤ) : OnePoint ℤ) =
        (2 * (n : ℝ) + 2) / ((2 + (n : ℝ)) ^ 2) := by
      rw [compactifiedOdometerMetric_dist, compactifiedOdometerDist_coe_coe]; push_cast
      rw [show (n : ℝ) + 1 - -((n : ℝ) + 1) = 2 * (n : ℝ) + 2 by ring,
        abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by positivity)]; ring
    exact hd ▸ Metric.dist_le_diam_of_mem (compactifiedTail n).isClosed.isCompact.isBounded hx hy

theorem maxBlockDiam_compactifiedPartition_succ (n : ℕ) :
    (let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric
     Clopens.maxBlockDiam (compactifiedPartition (n + 1)) =
       (2 * (n : ℝ) + 2) / ((2 + (n : ℝ)) ^ 2)) := by
  let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric; dsimp only
  refine le_antisymm ?_ ?_
  · rw [Clopens.maxBlockDiam_def]; refine Finset.sup'_le _ _ fun Z hZ ↦ ?_
    rcases mem_compactifiedPartition_succ_iff.mp hZ with rfl | ⟨j, _, rfl⟩
    · exact (diam_compactifiedTail n).le
    · rw [diam_compactifiedSingleton j]; positivity
  · rw [← diam_compactifiedTail n]
    exact Clopens.diam_le_maxBlockDiam (mem_compactifiedPartition_succ_iff.mpr (Or.inl rfl))

theorem maxBlockDiam_compactifiedPartition_pos {n : ℕ} (hn : 1 ≤ n) :
    (let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric
     Clopens.maxBlockDiam (compactifiedPartition n) = 2 * (n : ℝ) / ((1 + (n : ℝ)) ^ 2)) := by
  let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric; dsimp only
  rcases n with _ | k; · omega
  rw [maxBlockDiam_compactifiedPartition_succ k]; push_cast; ring

theorem compactifiedPartition_step_le (n : ℕ) :
    compactifiedPartition (n + 1) ≤ compactifiedPartition n := by
  rcases n with _ | k
  · exact fun _ _ ↦ ⟨⊤, by simp [compactifiedPartition_zero], le_top⟩
  · intro Z hZ; rcases mem_compactifiedPartition_succ_iff.mp hZ with rfl | ⟨j, hj, rfl⟩
    · exact ⟨compactifiedTail k, mem_compactifiedPartition_succ_iff.mpr (Or.inl rfl),
        compactifiedTail_le_iff.mpr (Nat.le_succ k)⟩
    · rw [Finset.mem_Icc] at hj
      by_cases hjk : -(k : ℤ) ≤ j ∧ j ≤ (k : ℤ)
      · exact ⟨compactifiedSingleton j, mem_compactifiedPartition_succ_iff.mpr
          (Or.inr ⟨j, Finset.mem_Icc.mpr hjk, rfl⟩), le_rfl⟩
      · exact ⟨compactifiedTail k, mem_compactifiedPartition_succ_iff.mpr (Or.inl rfl),
          compactifiedSingleton_le_compactifiedTail_iff.mpr (by rw [← not_le, abs_le]; exact hjk)⟩

theorem isRefinedPartitionSeq_compactifiedPartition :
    let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric
    Clopens.IsRefinedPartitionSeq compactifiedPartition := by
  let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric; dsimp only
  refine Clopens.isRefinedPartitionSeq_iff.mpr ⟨compactifiedPartition_step_le,
    isTopologicalBasis_of_isOpen_of_nhds (by rintro _ ⟨_, ⟨_, rfl⟩, Z, _, rfl⟩; exact Z.isOpen)
      fun x V hxV hV ↦ ?_, ?_⟩
  · induction x using OnePoint.rec with
    | infty =>
      have hfin : (((↑) ⁻¹' V : Set ℤ)ᶜ).Finite :=
        ((OnePoint.isOpen_iff_of_mem hxV).mp hV).2.finite_of_discrete
      let N : ℕ := hfin.toFinset.sup Int.natAbs
      refine ⟨(compactifiedTail N : Set (OnePoint ℤ)), mem_iUnion.mpr ⟨N + 1, compactifiedTail N,
        mem_compactifiedPartition_succ_iff.mpr (Or.inl rfl), rfl⟩,
        infty_mem_compactifiedTail N, fun y hy ↦ ?_⟩
      induction y using OnePoint.rec with
      | infty => exact hxV
      | coe m =>
        have hlt := mem_compactifiedTail_coe_iff.mp hy; rw [← not_le, abs_le] at hlt
        by_contra hmV; have hle := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hmV)
        rcases Int.natAbs_eq m with hm | hm <;> omega
    | coe j =>
      refine ⟨(compactifiedSingleton j : Set (OnePoint ℤ)), mem_iUnion.mpr ⟨j.natAbs + 1,
        compactifiedSingleton j, mem_compactifiedPartition_succ_iff.mpr (Or.inr ⟨j,
          Finset.mem_Icc.mpr (by rcases Int.natAbs_eq j with h | h <;> omega), rfl⟩), rfl⟩,
        mem_compactifiedSingleton_iff.mpr rfl, by simpa using hxV⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun n ↦ Clopens.maxBlockDiam_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [maxBlockDiam_compactifiedPartition_pos hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith

@[simp] theorem clopensOrderIso_compactifiedShift_singleton (j : ℤ) :
    clopensOrderIso compactifiedShiftHomeomorph (compactifiedSingleton j) =
      compactifiedSingleton (j + 1) := by
  ext x; rw [SetLike.mem_coe, SetLike.mem_coe, mem_clopensOrderIso_iff]
  induction x using OnePoint.rec with
  | infty => simp
  | coe m => simp only [compactifiedShiftHomeomorph_symm_apply_coe,
      mem_compactifiedSingleton_iff, OnePoint.coe_eq_coe]; omega

@[simp] theorem clopensOrderIso_compactifiedShift_symm_singleton (j : ℤ) :
    clopensOrderIso compactifiedShiftHomeomorph.symm (compactifiedSingleton j) =
      compactifiedSingleton (j - 1) := by
  ext x; rw [SetLike.mem_coe, SetLike.mem_coe, mem_clopensOrderIso_iff, Homeomorph.symm_symm]
  induction x using OnePoint.rec with
  | infty => simp
  | coe m => simp only [compactifiedShiftHomeomorph_apply_coe,
      mem_compactifiedSingleton_iff, OnePoint.coe_eq_coe]; omega

@[simp] theorem clopensOrderIso_compactifiedShift_complFinset (F : Finset ℤ) :
    clopensOrderIso compactifiedShiftHomeomorph (compactifiedComplFinset F) =
      compactifiedComplFinset (F.image (· + 1)) := by
  ext x; rw [SetLike.mem_coe, SetLike.mem_coe, mem_clopensOrderIso_iff]
  induction x using OnePoint.rec with
  | infty => simp
  | coe m =>
    simp only [compactifiedShiftHomeomorph_symm_apply_coe, mem_compactifiedComplFinset_coe_iff,
      Finset.mem_image, not_exists, not_and]
    exact ⟨fun h a ha heq ↦ h (by rw [← heq]; ring_nf; exact ha),
      fun h hm ↦ h (m - 1) hm (sub_add_cancel m 1)⟩

@[simp] theorem clopensOrderIso_compactifiedShift_symm_complFinset (F : Finset ℤ) :
    clopensOrderIso compactifiedShiftHomeomorph.symm (compactifiedComplFinset F) =
      compactifiedComplFinset (F.image (· - 1)) := by
  ext x; rw [SetLike.mem_coe, SetLike.mem_coe, mem_clopensOrderIso_iff, Homeomorph.symm_symm]
  induction x using OnePoint.rec with
  | infty => simp
  | coe m =>
    simp only [compactifiedShiftHomeomorph_apply_coe, mem_compactifiedComplFinset_coe_iff,
      Finset.mem_image, not_exists, not_and]
    exact ⟨fun h a ha heq ↦ h (by rw [← heq]; ring_nf; exact ha),
      fun h hm ↦ h (m + 1) hm (add_sub_cancel_right m 1)⟩

private theorem image_add_one_Icc (a b : ℤ) :
    (Finset.Icc a b).image (· + 1) = Finset.Icc (a + 1) (b + 1) := by
  ext m; simp only [Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩, fun _ ↦ ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩⟩

private theorem image_sub_one_Icc (a b : ℤ) :
    (Finset.Icc a b).image (· - 1) = Finset.Icc (a - 1) (b - 1) := by
  ext m; simp only [Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩, fun _ ↦ ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩⟩

/-- Explicit pushforward formula `add(P_n)` for `n ≥ 1`. -/
theorem mem_parts_mapClopenPartition_compactifiedShift_iff {n : ℕ} (hn : 1 ≤ n)
    {Z : TopologicalSpace.Clopens (OnePoint ℤ)} :
    Z ∈ (mapClopenPartition compactifiedShiftHomeomorph (compactifiedPartition n)).parts ↔
      Z = compactifiedComplFinset (Finset.Icc (-(n : ℤ) + 2) n) ∨
        ∃ j ∈ Finset.Icc (-(n : ℤ) + 2) n, Z = compactifiedSingleton j := by
  rcases n with _ | k; · omega
  rw [mem_parts_mapClopenPartition_iff, mem_compactifiedPartition_succ_iff]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨j, hj, h⟩) <;> have hZ := congrArg (clopensOrderIso compactifiedShiftHomeomorph) h
    · rw [clopensOrderIso_apply_symm, compactifiedTail_def,
        clopensOrderIso_compactifiedShift_complFinset, image_add_one_Icc] at hZ
      exact Or.inl (hZ.trans (by congr 2; omega))
    · rw [clopensOrderIso_apply_symm, clopensOrderIso_compactifiedShift_singleton] at hZ
      rw [Finset.mem_Icc] at hj; exact Or.inr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hZ⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · rw [compactifiedTail_def, clopensOrderIso_compactifiedShift_symm_complFinset,
        image_sub_one_Icc]
      exact Or.inl (by congr 2 <;> omega)
    · rw [Finset.mem_Icc] at hj
      exact Or.inr ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        clopensOrderIso_compactifiedShift_symm_singleton j⟩

/-- Explicit pullback formula `add⁻¹(P_n)` for `n ≥ 1`. -/
theorem mem_parts_mapClopenPartition_compactifiedShift_symm_iff {n : ℕ} (hn : 1 ≤ n)
    {Z : TopologicalSpace.Clopens (OnePoint ℤ)} :
    Z ∈ (mapClopenPartition compactifiedShiftHomeomorph.symm (compactifiedPartition n)).parts ↔
      Z = compactifiedComplFinset (Finset.Icc (-(n : ℤ)) ((n : ℤ) - 2)) ∨
        ∃ j ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 2), Z = compactifiedSingleton j := by
  rcases n with _ | k; · omega
  rw [mem_parts_mapClopenPartition_iff, Homeomorph.symm_symm, mem_compactifiedPartition_succ_iff]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨j, hj, h⟩) <;>
      have hZ := congrArg (clopensOrderIso compactifiedShiftHomeomorph.symm) h
    · rw [clopensOrderIso_symm_apply, compactifiedTail_def,
        clopensOrderIso_compactifiedShift_symm_complFinset, image_sub_one_Icc] at hZ
      exact Or.inl (hZ.trans (by congr 2 <;> omega))
    · rw [clopensOrderIso_symm_apply, clopensOrderIso_compactifiedShift_symm_singleton] at hZ
      rw [Finset.mem_Icc] at hj; exact Or.inr ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hZ⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · rw [compactifiedTail_def, clopensOrderIso_compactifiedShift_complFinset, image_add_one_Icc]
      exact Or.inl (by congr 2 <;> (push_cast; omega))
    · rw [Finset.mem_Icc] at hj
      exact Or.inr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        clopensOrderIso_compactifiedShift_singleton j⟩

theorem compactifiedShift_le_wedge_map (n : ℕ) :
    compactifiedPartition (n + 1) ≤ Clopens.wedge
      (mapClopenPartition compactifiedShiftHomeomorph (compactifiedPartition n))
      (mapClopenPartition compactifiedShiftHomeomorph.symm (compactifiedPartition n)) := by
  rw [Clopens.le_wedge_iff]; rcases n with _ | k
  · refine ⟨fun Z _ ↦ ⟨⊤, ?_, le_top⟩, fun Z _ ↦ ⟨⊤, ?_, le_top⟩⟩ <;>
    · simp only [mem_parts_mapClopenPartition_iff, compactifiedPartition_zero,
        Finpartition.indiscrete_parts, Finset.mem_singleton]
      exact OrderIso.map_top _
  · let m1 {Z} :=
      (mem_parts_mapClopenPartition_compactifiedShift_iff (n := k + 1) (by omega) (Z := Z)).mpr
    let m2 {Z} :=
      (mem_parts_mapClopenPartition_compactifiedShift_symm_iff (n := k + 1) (by omega) (Z := Z)).mpr
    refine ⟨fun Z hZ ↦ ?_, fun Z hZ ↦ ?_⟩ <;>
      rcases mem_compactifiedPartition_succ_iff.mp hZ with rfl | ⟨j, hj, rfl⟩
    · refine ⟨_, m1 (Or.inl rfl), ?_⟩
      rw [compactifiedTail_def, compactifiedComplFinset_le_iff]
      intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    · rw [Finset.mem_Icc] at hj
      by_cases h_in : -((k + 1 : ℕ) : ℤ) + 2 ≤ j ∧ j ≤ (k + 1 : ℕ)
      · exact ⟨compactifiedSingleton j, m1 (Or.inr ⟨j, Finset.mem_Icc.mpr h_in, rfl⟩), le_rfl⟩
      · exact ⟨_, m1 (Or.inl rfl),
          compactifiedSingleton_le_complFinset_iff.mpr (by simpa [Finset.mem_Icc] using h_in)⟩
    · refine ⟨_, m2 (Or.inl rfl), ?_⟩
      rw [compactifiedTail_def, compactifiedComplFinset_le_iff]
      intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    · rw [Finset.mem_Icc] at hj
      by_cases h_in : -((k + 1 : ℕ) : ℤ) ≤ j ∧ j ≤ ((k + 1 : ℕ) : ℤ) - 2
      · exact ⟨compactifiedSingleton j, m2 (Or.inr ⟨j, Finset.mem_Icc.mpr h_in, rfl⟩), le_rfl⟩
      · exact ⟨_, m2 (Or.inl rfl),
          compactifiedSingleton_le_complFinset_iff.mpr (by simpa [Finset.mem_Icc] using h_in)⟩

theorem isHRefinedPartitionSeq_compactifiedShift :
    let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric
    IsHRefinedPartitionSeq compactifiedShiftHomeomorph compactifiedPartition := by
  let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric; dsimp only
  exact isHRefinedPartitionSeq_iff.mpr
    ⟨isRefinedPartitionSeq_compactifiedPartition, compactifiedShift_le_wedge_map⟩

end PartitionsAndRefinement

/-! ### 2. `h`-diagram cardinalities, blue/red edge routing, and fixed point -/

section HDiagramStructure

theorem card_hDiagramVertexLevel_compactified_zero :
    Nat.card (hDiagramVertexLevel compactifiedShiftHomeomorph compactifiedPartition 0) = 1 := by
  rw [card_hDiagramVertexLevel, card_compactifiedPartition_zero]

theorem card_hDiagramVertexLevel_compactified_pos {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (hDiagramVertexLevel compactifiedShiftHomeomorph compactifiedPartition n) =
      2 * n := by rw [card_hDiagramVertexLevel, card_compactifiedPartition_pos hn]

theorem card_blueLevelEdges_compactified (n : ℕ) :
    Nat.card (blueLevelEdges compactifiedShiftHomeomorph compactifiedPartition n) = 2 * n + 2 := by
  rw [card_blueLevelEdges compactifiedPartition_step_le, card_compactifiedPartition_pos (by omega)]
  omega

theorem card_redLevelEdges_compactified (n : ℕ) :
    Nat.card (redLevelEdges compactifiedShiftHomeomorph compactifiedPartition n) = 2 * n + 2 := by
  rw [card_redLevelEdges compactifiedShift_le_wedge_map, card_compactifiedPartition_pos (by omega)]
  omega

theorem card_hDiagramEdgeLevel_compactified (n : ℕ) :
    Nat.card (hDiagramEdgeLevel compactifiedShiftHomeomorph compactifiedPartition n) =
      2 * (2 * n + 2) := by
  rw [card_hDiagramEdgeLevel_eq_two_mul compactifiedPartition_step_le
    compactifiedShift_le_wedge_map, card_compactifiedPartition_pos (by omega)]; omega

private theorem blue_right_part_eq {n : ℕ}
    {w : HDiagramVertex compactifiedShiftHomeomorph compactifiedPartition}
    (hlvl : w.level = n + 1) {V : TopologicalSpace.Clopens (OnePoint ℤ)}
    (hV : V ∈ (compactifiedPartition n).parts) (hle : w.part ≤ V) :
    (uniqueBlueOutgoing compactifiedPartition_step_le (by omega : 1 ≤ w.level)).right.part = V :=
  (congrArg (fun g ↦ g.right.part) (eq_uniqueBlueOutgoing_of_blue compactifiedPartition_step_le
    (by omega : 1 ≤ w.level) (g := ⟨w, ⟨n, V, hV⟩, blueHom hlvl hle⟩) rfl
    (blueHom_color _ _))).symm

private theorem red_right_part_eq {n : ℕ}
    {w : HDiagramVertex compactifiedShiftHomeomorph compactifiedPartition}
    (hlvl : w.level = n + 1) {V : TopologicalSpace.Clopens (OnePoint ℤ)}
    (hV : V ∈ (compactifiedPartition n).parts)
    (hle : w.part ≤ clopensOrderIso (compactifiedShiftHomeomorph ^ ((-1 : ℤ) ^ n)) V) :
    (uniqueRedOutgoing compactifiedShift_le_wedge_map (by omega : 1 ≤ w.level)).right.part = V :=
  (congrArg (fun g ↦ g.right.part) (eq_uniqueRedOutgoing_of_red compactifiedShift_le_wedge_map
    (by omega : 1 ≤ w.level) (g := ⟨w, ⟨n, V, hV⟩, redHom hlvl hle⟩) rfl
    (redHom_color _ _))).symm

/-- Blue outgoing edge routing for `n ≥ 1`: `{j}` (`|j| ≤ n - 1`) maps to `{j}`, while
`{-n}`, `{n}`, and `V_n` map to `V_{n-1}`. -/
theorem uniqueBlueOutgoing_compactified_right_part {n : ℕ} (hn : 1 ≤ n)
    {w : HDiagramVertex compactifiedShiftHomeomorph compactifiedPartition}
    (hlvl : w.level = n + 1) :
    (∀ j : ℤ, |j| ≤ (n : ℤ) - 1 → w.part = compactifiedSingleton j →
      (uniqueBlueOutgoing compactifiedPartition_step_le (by omega : 1 ≤ w.level)).right.part =
        compactifiedSingleton j) ∧
    ((w.part = compactifiedSingleton (-(n : ℤ)) ∨
        w.part = compactifiedSingleton (n : ℤ) ∨ w.part = compactifiedTail n) →
      (uniqueBlueOutgoing compactifiedPartition_step_le (by omega : 1 ≤ w.level)).right.part =
        compactifiedTail (n - 1)) := by
  rcases n with _ | k; · omega
  refine ⟨fun j hj hw ↦ blue_right_part_eq hlvl (mem_compactifiedPartition_succ_iff.mpr
    (Or.inr ⟨j, Finset.mem_Icc.mpr (by rw [abs_le] at hj; omega), rfl⟩)) (by rw [hw]),
    fun h ↦ blue_right_part_eq hlvl (mem_compactifiedPartition_succ_iff.mpr (Or.inl rfl)) ?_⟩
  rcases h with hw | hw | hw
  · rw [hw, compactifiedSingleton_le_compactifiedTail_iff, ← not_le, abs_le]; omega
  · rw [hw, compactifiedSingleton_le_compactifiedTail_iff, ← not_le, abs_le]; omega
  · rw [hw, compactifiedTail_le_iff]; omega

/-- Red outgoing edge routing for even `n ≥ 1`: `{j}` (`-n + 2 ≤ j ≤ n`) maps to `{j - 1}`,
while `{-n}`, `{-n + 1}`, and `V_n` map to `V_{n-1}`. -/
theorem uniqueRedOutgoing_compactified_even_right_part {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    {w : HDiagramVertex compactifiedShiftHomeomorph compactifiedPartition}
    (hlvl : w.level = n + 1) :
    (∀ j : ℤ, -(n : ℤ) + 2 ≤ j → j ≤ n → w.part = compactifiedSingleton j →
      (uniqueRedOutgoing compactifiedShift_le_wedge_map (by omega : 1 ≤ w.level)).right.part =
        compactifiedSingleton (j - 1)) ∧
    ((w.part = compactifiedSingleton (-(n : ℤ)) ∨
        w.part = compactifiedSingleton (-(n : ℤ) + 1) ∨ w.part = compactifiedTail n) →
      (uniqueRedOutgoing compactifiedShift_le_wedge_map (by omega : 1 ≤ w.level)).right.part =
        compactifiedTail (n - 1)) := by
  rcases n with _ | k; · omega
  refine ⟨fun j hj₁ hj₂ hw ↦ ?_, fun h ↦ ?_⟩
  · refine red_right_part_eq hlvl (mem_compactifiedPartition_succ_iff.mpr
      (Or.inr ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)) ?_
    rw [heven.neg_one_pow, zpow_one, clopensOrderIso_compactifiedShift_singleton,
      hw, sub_add_cancel]
  · refine red_right_part_eq hlvl (mem_compactifiedPartition_succ_iff.mpr (Or.inl rfl)) ?_
    rw [heven.neg_one_pow, zpow_one, compactifiedTail_def,
      clopensOrderIso_compactifiedShift_complFinset, image_add_one_Icc]
    rcases h with hw | hw | hw
    · rw [hw, compactifiedSingleton_le_complFinset_iff, Finset.mem_Icc]; omega
    · rw [hw, compactifiedSingleton_le_complFinset_iff, Finset.mem_Icc]; omega
    · rw [hw, compactifiedTail_def, compactifiedComplFinset_le_iff]
      intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega

/-- Red outgoing edge routing for odd `n ≥ 1`: `{j}` (`-n ≤ j ≤ n - 2`) maps to `{j + 1}`,
while `{n - 1}`, `{n}`, and `V_n` map to `V_{n-1}`. -/
theorem uniqueRedOutgoing_compactified_odd_right_part {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n)
    {w : HDiagramVertex compactifiedShiftHomeomorph compactifiedPartition}
    (hlvl : w.level = n + 1) :
    (∀ j : ℤ, -(n : ℤ) ≤ j → j ≤ (n : ℤ) - 2 → w.part = compactifiedSingleton j →
      (uniqueRedOutgoing compactifiedShift_le_wedge_map (by omega : 1 ≤ w.level)).right.part =
        compactifiedSingleton (j + 1)) ∧
    ((w.part = compactifiedSingleton ((n : ℤ) - 1) ∨
        w.part = compactifiedSingleton (n : ℤ) ∨ w.part = compactifiedTail n) →
      (uniqueRedOutgoing compactifiedShift_le_wedge_map (by omega : 1 ≤ w.level)).right.part =
        compactifiedTail (n - 1)) := by
  rcases n with _ | k; · omega
  refine ⟨fun j hj₁ hj₂ hw ↦ ?_, fun h ↦ ?_⟩
  · refine red_right_part_eq hlvl (mem_compactifiedPartition_succ_iff.mpr
      (Or.inr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)) ?_
    rw [hodd.neg_one_pow, zpow_neg_one]
    change w.part ≤ clopensOrderIso compactifiedShiftHomeomorph.symm
      (compactifiedSingleton (j + 1))
    rw [clopensOrderIso_compactifiedShift_symm_singleton, hw, add_sub_cancel_right]
  · refine red_right_part_eq hlvl (mem_compactifiedPartition_succ_iff.mpr (Or.inl rfl)) ?_
    rw [hodd.neg_one_pow, zpow_neg_one]
    change w.part ≤ clopensOrderIso compactifiedShiftHomeomorph.symm (compactifiedTail k)
    rw [compactifiedTail_def, clopensOrderIso_compactifiedShift_symm_complFinset, image_sub_one_Icc]
    rcases h with hw | hw | hw
    · rw [hw, compactifiedSingleton_le_complFinset_iff, Finset.mem_Icc]; omega
    · rw [hw, compactifiedSingleton_le_complFinset_iff, Finset.mem_Icc]; omega
    · rw [hw, compactifiedTail_def, compactifiedComplFinset_le_iff]
      intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega

/-- Explicit `n = 1` blue outgoing edge checks (`P_2 -> P_1`). -/
theorem uniqueBlueOutgoing_compactified_level_one
    {w : HDiagramVertex compactifiedShiftHomeomorph compactifiedPartition} (hlvl : w.level = 2) :
    (w.part = compactifiedSingleton 0 → (uniqueBlueOutgoing compactifiedPartition_step_le
      (by omega : 1 ≤ w.level)).right.part = compactifiedSingleton 0) ∧
    (w.part = compactifiedSingleton (-1) → (uniqueBlueOutgoing compactifiedPartition_step_le
      (by omega : 1 ≤ w.level)).right.part = compactifiedTail 0) ∧
    (w.part = compactifiedSingleton 1 → (uniqueBlueOutgoing compactifiedPartition_step_le
      (by omega : 1 ≤ w.level)).right.part = compactifiedTail 0) ∧
    (w.part = compactifiedTail 1 → (uniqueBlueOutgoing compactifiedPartition_step_le
      (by omega : 1 ≤ w.level)).right.part = compactifiedTail 0) :=
  have hb := uniqueBlueOutgoing_compactified_right_part (n := 1) le_rfl hlvl
  ⟨fun h ↦ hb.1 0 (by norm_num) h, fun h ↦ hb.2 (Or.inl h),
   fun h ↦ hb.2 (Or.inr (Or.inl h)), fun h ↦ hb.2 (Or.inr (Or.inr h))⟩

/-- Explicit `n = 1` red outgoing edge checks (`P_2 -> P_1`). -/
theorem uniqueRedOutgoing_compactified_level_one
    {w : HDiagramVertex compactifiedShiftHomeomorph compactifiedPartition} (hlvl : w.level = 2) :
    (w.part = compactifiedSingleton (-1) → (uniqueRedOutgoing compactifiedShift_le_wedge_map
      (by omega : 1 ≤ w.level)).right.part = compactifiedSingleton 0) ∧
    (w.part = compactifiedSingleton 0 → (uniqueRedOutgoing compactifiedShift_le_wedge_map
      (by omega : 1 ≤ w.level)).right.part = compactifiedTail 0) ∧
    (w.part = compactifiedSingleton 1 → (uniqueRedOutgoing compactifiedShift_le_wedge_map
      (by omega : 1 ≤ w.level)).right.part = compactifiedTail 0) ∧
    (w.part = compactifiedTail 1 → (uniqueRedOutgoing compactifiedShift_le_wedge_map
      (by omega : 1 ≤ w.level)).right.part = compactifiedTail 0) :=
  have hr := uniqueRedOutgoing_compactified_odd_right_part (n := 1) le_rfl odd_one hlvl
  ⟨fun h ↦ hr.1 (-1) (by norm_num) (by norm_num) h, fun h ↦ hr.2 (Or.inl (by simpa using h)),
   fun h ↦ hr.2 (Or.inr (Or.inl (by simpa using h))), fun h ↦ hr.2 (Or.inr (Or.inr h))⟩

theorem iInter_compactifiedTail_eq_singleton_infty :
    (⋂ n : ℕ, (compactifiedTail n : Set (OnePoint ℤ))) = {(∞ : OnePoint ℤ)} := by
  ext x; simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_singleton_iff]
  induction x using OnePoint.rec with
  | infty => simp
  | coe m =>
    refine ⟨fun h ↦ ?_, fun h ↦ absurd h (OnePoint.coe_ne_infty m)⟩
    have hm := mem_compactifiedTail_coe_iff.mp (h m.natAbs)
    rw [← not_le, abs_le] at hm; rcases Int.natAbs_eq m with heq | heq <;> omega

end HDiagramStructure

/-! ### 3. Essential minimality, unique minimal set `{∞}`, and non-minimality -/

section EssentialMinimalityExample

private noncomputable def inftyBlueEdge :
    ℕ → Quiver.Total (HDiagramVertex compactifiedShiftHomeomorph compactifiedPartition)
  | 0 => blueEdge
      (w := ⟨1, compactifiedTail 0, mem_compactifiedPartition_succ_iff.mpr (Or.inl rfl)⟩)
      (v := ⟨0, ⊤, by simp [compactifiedPartition_zero]⟩) rfl le_top
  | k + 1 => blueEdge
      (w := ⟨k + 2, compactifiedTail (k + 1),
        mem_compactifiedPartition_succ_iff.mpr (Or.inl rfl)⟩)
      (v := ⟨k + 1, compactifiedTail k, mem_compactifiedPartition_succ_iff.mpr (Or.inl rfl)⟩)
      rfl (compactifiedTail_le_iff.mpr (Nat.le_succ k))

private theorem inftyBlueEdge_source_eq_range (i : ℕ) :
    (inftyBlueEdge i).left = (inftyBlueEdge (i + 1)).right := by cases i <;> rfl

/-- The canonical infinite blue path `γ = e_0 e_1 e_2 ⋯` along `X ← V_0 ← V_1 ← ⋯`. -/
noncomputable def inftyBlueInfPath :
    InfPath (HDiagramVertex compactifiedShiftHomeomorph compactifiedPartition) where
  edge := inftyBlueEdge; source_eq_range := inftyBlueEdge_source_eq_range

@[simp] theorem inftyBlueInfPath_edge_zero_right :
    (inftyBlueInfPath.edge 0).right = ⟨0, ⊤, by simp [compactifiedPartition_zero]⟩ := by rfl

@[simp] theorem inftyBlueInfPath_edge_succ_right (k : ℕ) :
    (inftyBlueInfPath.edge (k + 1)).right =
      ⟨k + 1, compactifiedTail k, mem_compactifiedPartition_succ_iff.mpr (Or.inl rfl)⟩ := by rfl

theorem isBlueInfPath_inftyBlueInfPath : IsBlueInfPath inftyBlueInfPath :=
  isBlueInfPath_iff.mpr fun i ↦ by cases i <;> simp [inftyBlueInfPath, inftyBlueEdge]

theorem blueInfPathLimit_inftyBlueInfPath :
    (let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric
     blueInfPathLimit isRefinedPartitionSeq_compactifiedPartition inftyBlueInfPath =
       (∞ : OnePoint ℤ)) := by
  let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric; dsimp only; symm
  refine eq_blueInfPathLimit_of_forall_mem isRefinedPartitionSeq_compactifiedPartition
    isBlueInfPath_inftyBlueInfPath fun i ↦ ?_
  cases i with
  | zero => rw [inftyBlueInfPath_edge_zero_right]; trivial
  | succ k => rw [inftyBlueInfPath_edge_succ_right]; exact infty_mem_compactifiedTail k

/-- `inftyBlueInfPath` satisfies property `(EM)` via `n_0 = 0` and `n_{k+1} = 3 * k + 3`. -/
theorem hasPropertyEM_inftyBlueInfPath : HasPropertyEM inftyBlueInfPath := by
  refine hasPropertyEM_iff.mpr ⟨isBlueInfPath_inftyBlueInfPath, fun i ↦ ?_⟩
  cases i with
  | zero =>
    refine ⟨0, fun v hv ↦ ?_⟩
    have hv_part : v.part = ⊤ := by
      have hmem := v.part_mem
      rw [hv, compactifiedPartition_zero, Finpartition.indiscrete_parts,
        Finset.mem_singleton] at hmem; exact hmem
    rw [(HDiagramVertex.ext hv hv_part : v = (inftyBlueInfPath.edge 0).right)]
  | succ k =>
    refine ⟨3 * k + 3, fun v hv ↦ ?_⟩
    have hZ₂ : v.part ∈ (compactifiedPartition ((k + 1) + 2 * (k + 1))).parts := by
      rw [show (k + 1) + 2 * (k + 1) = 3 * k + 3 by omega, ← hv]; exact v.part_mem
    have hZ₁ : compactifiedTail k ∈ (compactifiedPartition (k + 1)).parts :=
      mem_compactifiedPartition_succ_iff.mpr (Or.inl rfl)
    have hv_eq : v = ⟨(k + 1) + 2 * (k + 1), v.part, hZ₂⟩ :=
      HDiagramVertex.ext (show v.level = (k + 1) + 2 * (k + 1) by omega) rfl
    rw [hv_eq, inftyBlueInfPath_edge_succ_right]
    refine (reachable_iff_exists_zpow_subset compactifiedPartition_step_le
      compactifiedShift_le_wedge_map hZ₂ hZ₁).mpr ?_
    have hmem_succ : v.part ∈ (compactifiedPartition ((3 * k + 2) + 1)).parts := by
      rw [show (3 * k + 2) + 1 = (k + 1) + 2 * (k + 1) by omega]; exact hZ₂
    have himg : ((1 : OnePoint ℤ ≃ₜ OnePoint ℤ) : OnePoint ℤ → OnePoint ℤ) ''
        (compactifiedTail k : Set (OnePoint ℤ)) = (compactifiedTail k : Set (OnePoint ℤ)) := by
      ext; simp
    rcases mem_compactifiedPartition_succ_iff.mp hmem_succ with hv_tail | ⟨j, hj, hv_sing⟩
    · refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
      rw [hv_tail, zpow_zero, himg]; exact compactifiedTail_le_iff.mpr (by omega)
    · have hpt : ∀ s δ : ℤ, (k : ℤ) < |s| → s + δ = j → |δ| ≤ (k + 1 : ℕ) →
          ∃ d : ℤ, |d| ≤ (k + 1 : ℕ) ∧ (v.part : Set (OnePoint ℤ)) ⊆
            (compactifiedShiftHomeomorph ^ d) '' (compactifiedTail k : Set (OnePoint ℤ)) :=
        fun s δ hs heq hδ ↦ ⟨δ, hδ, by
          rw [hv_sing, coe_compactifiedSingleton, Set.singleton_subset_iff]
          exact ⟨(s : OnePoint ℤ), mem_compactifiedTail_coe_iff.mpr hs,
            by rw [compactifiedShiftHomeomorph_zpow_coe, heq]⟩⟩
      rw [Finset.mem_Icc] at hj
      by_cases hj_le : |j| ≤ (k : ℤ) + 1
      · rw [abs_le] at hj_le; by_cases hj0 : 0 ≤ j
        · exact hpt ((k : ℤ) + 1) (j - ((k : ℤ) + 1)) (by rw [← not_le, abs_le]; omega)
            (by omega) (abs_le.mpr ⟨by omega, by omega⟩)
        · exact hpt (-((k : ℤ) + 1)) (j + ((k : ℤ) + 1)) (by rw [← not_le, abs_le]; omega)
            (by omega) (abs_le.mpr ⟨by omega, by omega⟩)
      · refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
        rw [hv_sing, zpow_zero, himg]
        exact compactifiedSingleton_le_compactifiedTail_iff.mpr
          (by rw [← not_le, abs_le] at *; omega)

theorem isEssentiallyMinimalDiagram_compactifiedShift :
    IsEssentiallyMinimalDiagram compactifiedShiftHomeomorph compactifiedPartition :=
  isEssentiallyMinimalDiagram_iff.mpr ⟨inftyBlueInfPath, hasPropertyEM_inftyBlueInfPath⟩

theorem isEssentiallyMinimal_compactifiedShift :
    IsEssentiallyMinimal compactifiedShiftHomeomorph := by
  let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric
  exact (isEssentiallyMinimal_iff_isEssentiallyMinimalDiagram
    isHRefinedPartitionSeq_compactifiedShift).mpr isEssentiallyMinimalDiagram_compactifiedShift

theorem orbit_infty_compactifiedShift :
    compactifiedShiftHomeomorph.flow.orbit (∞ : OnePoint ℤ) = {(∞ : OnePoint ℤ)} := by
  ext x; rw [Flow.mem_orbit_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨0, by simp [hx]⟩⟩
  rw [Homeomorph.flow_apply, compactifiedShiftHomeomorph_zpow_infty] at hk; exact hk.symm

theorem uniqueMinimalSet_compactifiedShift :
    IsMinimalInvariantSet compactifiedShiftHomeomorph {(∞ : OnePoint ℤ)} ∧
      ∀ Y : Set (OnePoint ℤ),
        IsMinimalInvariantSet compactifiedShiftHomeomorph Y → Y = {(∞ : OnePoint ℤ)} := by
  let _ : MetricSpace (OnePoint ℤ) := compactifiedOdometerMetric
  obtain ⟨hmin, huniq, -⟩ := uniqueMinimalSet_eq_closure_orbit_of_hasPropertyEM
    isHRefinedPartitionSeq_compactifiedShift hasPropertyEM_inftyBlueInfPath
  have hcl : closure (compactifiedShiftHomeomorph.flow.orbit
      (blueInfPathLimit isRefinedPartitionSeq_compactifiedPartition inftyBlueInfPath)) =
      {(∞ : OnePoint ℤ)} := by
    rw [blueInfPathLimit_inftyBlueInfPath, orbit_infty_compactifiedShift,
      OnePoint.isClosed_infty.closure_eq]
  rw [hcl] at hmin huniq; exact ⟨hmin, huniq⟩

theorem not_isMinimalSystem_compactifiedShift :
    ¬ IsMinimalSystem compactifiedShiftHomeomorph := by
  intro hmin
  have huniv : (Set.univ : Set (OnePoint ℤ)) = {(∞ : OnePoint ℤ)} :=
    uniqueMinimalSet_compactifiedShift.2 Set.univ (isMinimalSystem_iff.mp hmin)
  have hmem : ((0 : ℤ) : OnePoint ℤ) ∈ ({(∞ : OnePoint ℤ)} : Set (OnePoint ℤ)) :=
    huniv ▸ Set.mem_univ ((0 : ℤ) : OnePoint ℤ)
  exact OnePoint.coe_ne_infty 0 (Set.mem_singleton_iff.mp hmem)

end EssentialMinimalityExample

end Papers.arxiv_2603_14540
