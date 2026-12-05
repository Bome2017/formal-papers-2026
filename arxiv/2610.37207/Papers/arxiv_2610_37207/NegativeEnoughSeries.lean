module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lydia Gösmann, "A nilpotent version of the
   first Kac conjecture", arXiv:2610.37207, https://arxiv.org/abs/2610.37207v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.StackVolume
public import PaperLib.RingTheory.PowerSeries.MvPlethystic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Papers.arxiv_2610_37207.Defs
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Nilpotent Kac Constant Terms for Quivers with Negative-Enough Euler Form

This module formalizes the generating-series and constant-term side of Section 4.2 of Lydia
Gösmann, *"A nilpotent version of the first Kac conjecture"* (`arXiv:2610.37207v1`):

1. **Regularity and $q = 0$ evaluations of nilpotent stack volumes**:
   Proves that under `IsNegativeEnoughEulerForm Q` (defined in `Papers.arxiv_2610_37207.Defs`),
   both `Quiver.nilpotentRepStackVol Q d` and `Quiver.nilpotentModuliStackVol Q d` have no negative
   powers of $q$ and constant term `1` at `d = 0` and `-1` for `d ≠ 0`, noting that the `d = 0`
   constant term is `1 ≠ 0` (`coeff_nilpotentRepStackVol_zero_at_zero`,
   `erratum_repStackVol_zero_ne_zero`).
2. **Generating series and Lemma 4.3**:
   Derives the multivariate plethystic-logarithm generating series identity
   `nilpotentKacZeroVal_generatingSeries` and proves **Lemma 4.3**
   (`lemma_4_3_nilpotentKacZeroVal_negativeEnough`), expressing $A_d^{\mathrm{nil}}(0)$ by the
   explicit Möbius--Lyndon binomial sum.
3. **Remark 4.4 sharpness witness and base cases**:
   Proves on `TauCeti.Quiver.OneLoop` (one loop, so not negative enough) that
   `(Quiver.nilpotentRepStackVol TauCeti.Quiver.OneLoop (fun _ ↦ 2)).coeff 0 = 0 ≠ -1`
   (`remark_4_4_oneLoop_not_negativeEnough`), and establishes the base cases at `d = 0` and simple
   dimension vectors `Pi.single i 1`.

## Main declarations

- `Papers.arxiv_2610_37207.coeff_nilpotentRepStackVol_neg`,
  `Papers.arxiv_2610_37207.coeff_nilpotentRepStackVol_zero_at_zero`,
  `Papers.arxiv_2610_37207.erratum_repStackVol_zero_ne_zero`,
  `Papers.arxiv_2610_37207.coeff_nilpotentRepStackVol_zero`,
  `Papers.arxiv_2610_37207.coeff_nilpotentRepStackVol_zero_of_ne_zero`: regularity and $q = 0$
  value of `Quiver.nilpotentRepStackVol`.
- `Papers.arxiv_2610_37207.coeff_nilpotentModuliStackVol_neg`,
  `Papers.arxiv_2610_37207.coeff_nilpotentModuliStackVol_zero`,
  `Papers.arxiv_2610_37207.coeff_nilpotentModuliStackVol_zero_of_ne_zero`: regularity and
  $q = 0$ value of `Quiver.nilpotentModuliStackVol`.
- `Papers.arxiv_2610_37207.nilpotentKacZeroVal_generatingSeries`: generating series identity
  for $A_d^{\mathrm{nil}}(0)$ via `MvPowerSeries.mvPlethysticLogWith`.
- `Papers.arxiv_2610_37207.lemma_4_3_nilpotentKacZeroVal_negativeEnough`: explicit
  Möbius--Lyndon binomial formula for $A_d^{\mathrm{nil}}(0)$ when $d \ne 0$.
- `Papers.arxiv_2610_37207.remark_4_4_oneLoop_not_negativeEnough`: sharpness witness on
  `TauCeti.Quiver.OneLoop`.
- `Papers.arxiv_2610_37207.nilpotentKacZeroVal_zero`,
  `Papers.arxiv_2610_37207.nilpotentKacLaurent_single`,
  `Papers.arxiv_2610_37207.nilpotentKacZeroVal_single`: base cases.

## Source correspondence

- `main.tex` (`arXiv:2610.37207v1`), Section 4.2 (lines 269--337):
  - Proof of Lemma 4.3 (lines 280--332): `coeff_nilpotentRepStackVol_zero`,
    `coeff_nilpotentModuliStackVol_zero`, `nilpotentKacZeroVal_generatingSeries`,
    `lemma_4_3_nilpotentKacZeroVal_negativeEnough`.
  - Remark 4.4 (lines 334--336): `remark_4_4_oneLoop_not_negativeEnough`.

## Formalization Notes

- In `arXiv:2610.37207v1` Section 4.2 (line 289), the proof of Lemma 4.3 briefly writes
  $[N_{\mathbf{d}}]/[G_{\mathbf{d}}] = 0$ for $\mathbf{d} = 0$ before immediately using the
  value $1$ in the constant term of line 292. The actual value at $\mathbf{d} = 0$ is `1 ≠ 0`
  (`coeff_nilpotentRepStackVol_zero_at_zero`, `erratum_repStackVol_zero_ne_zero`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_37207

/-! ### Negative-enough Euler form and $q = 0$ stack volumes -/

section NegativeEnough

private noncomputable def ofPowerSeriesHom : PowerSeries ℚ →+* LaurentSeries ℚ where
  toFun := HahnSeries.ofPowerSeries ℤ ℚ
  map_one' := PowerSeries.coe_one
  map_mul' := PowerSeries.coe_mul
  map_zero' := PowerSeries.coe_zero
  map_add' := PowerSeries.coe_add

private lemma single_zero_one : HahnSeries.single (0 : ℤ) (1 : ℚ) = 1 := by
  ext k; simp [HahnSeries.coeff_one]

private lemma single_mem_range {m : ℤ} (hm : 0 ≤ m) (c : ℚ) :
    HahnSeries.single m c ∈ ofPowerSeriesHom.range := by
  lift m to ℕ using hm
  refine ⟨PowerSeries.C c * PowerSeries.X ^ m, ?_⟩
  change HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C c * PowerSeries.X ^ m) =
    HahnSeries.single (m : ℤ) c
  rw [PowerSeries.coe_mul, PowerSeries.coe_C, HahnSeries.ofPowerSeries_X_pow,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

private lemma coeff_neg_of_mem_range {f : LaurentSeries ℚ}
    (hf : f ∈ ofPowerSeriesHom.range) {n : ℤ} (hn : n < 0) : f.coeff n = 0 := by
  obtain ⟨F, rfl⟩ := hf
  change (HahnSeries.ofPowerSeries ℤ ℚ F).coeff n = 0
  rw [PowerSeries.coeff_coe, ite_eq_left hn]

private lemma coeff_zero_mul_of_mem_range {f g : LaurentSeries ℚ}
    (hf : f ∈ ofPowerSeriesHom.range) (hg : g ∈ ofPowerSeriesHom.range) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  change (HahnSeries.ofPowerSeries ℤ ℚ F * HahnSeries.ofPowerSeries ℤ ℚ G).coeff 0 =
    (HahnSeries.ofPowerSeries ℤ ℚ F).coeff 0 * (HahnSeries.ofPowerSeries ℤ ℚ G).coeff 0
  rw [← PowerSeries.coe_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma coeff_sum_zero {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℚ) :
    (∑ x ∈ s, f x).coeff 0 = ∑ x ∈ s, (f x).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

private lemma vecInvQPochhammer_mem_range {Q : Type*} [Fintype Q] (d : Q → ℕ) :
    Quiver.vecInvQPochhammer d ∈ ofPowerSeriesHom.range :=
  TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mpr
    fun _ hn ↦ Quiver.coeff_vecInvQPochhammer_neg d hn

/-- For a quiver with negative-enough Euler form, `Quiver.nilpotentRepStackVol Q d` has no
negative powers of `q`. -/
theorem coeff_nilpotentRepStackVol_neg (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] (d : Q → ℕ)
    {n : ℤ} (hn : n < 0) : (Quiver.nilpotentRepStackVol Q d).coeff n = 0 := by
  classical
  refine coeff_neg_of_mem_range ?_ hn
  rw [Quiver.nilpotentRepStackVol_eq_sum]
  refine sum_mem fun ds _ ↦ mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_) ?_
  · refine single_mem_range ?_ 1
    rw [neg_nonneg, Quiver.pairEulerSum_def]
    refine Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun l _ ↦ ?_
    split_ifs
    · exact (IsNegativeEnoughEulerForm.eulerForm_nonpos ds[k] ds[l]).1
    · exact le_rfl
  · refine list_prod_mem fun y hy ↦ ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
    exact vecInvQPochhammer_mem_range e

private lemma nilpotentRepStackVol_mem_range (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] (d : Q → ℕ) :
    Quiver.nilpotentRepStackVol Q d ∈ ofPowerSeriesHom.range :=
  TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mpr
    fun _ hn ↦ coeff_nilpotentRepStackVol_neg Q d hn

private lemma fun_sub_zero {Q : Type*} (f : Q → ℕ) : f - 0 = f :=
  funext fun i ↦ Nat.sub_zero (f i)

/-- At `d = 0`, the constant term of `Quiver.nilpotentRepStackVol Q 0` at `q = 0` is `1`. -/
theorem coeff_nilpotentRepStackVol_zero_at_zero (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] :
    (Quiver.nilpotentRepStackVol Q 0).coeff 0 = 1 := by
  rw [Quiver.nilpotentRepStackVol_zero]; simp

/-- Correction to the brief typo in `arXiv:2610.37207v1` Section 4.2 (line 289) writing
$[N_0]/[G_0] = 0$: the constant term `(Quiver.nilpotentRepStackVol Q 0).coeff 0` equals `1 ≠ 0`
(consistent with the generating series `1 - ∑_{d > 0} z^d` immediately used on line 292). -/
theorem erratum_repStackVol_zero_ne_zero (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] :
    (Quiver.nilpotentRepStackVol Q 0).coeff 0 ≠ 0 := by
  rw [coeff_nilpotentRepStackVol_zero_at_zero]; norm_num

/-- For a quiver with negative-enough Euler form, the constant term of
`Quiver.nilpotentRepStackVol Q d` at `q = 0` is `1` if `d = 0` and `-1` if `d ≠ 0`. -/
theorem coeff_nilpotentRepStackVol_zero (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] (d : Q → ℕ) :
    (Quiver.nilpotentRepStackVol Q d).coeff 0 = if d = 0 then 1 else -1 := by
  classical
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [ite_eq_right hd]
    have hsum := congrArg (fun f : LaurentSeries ℚ ↦ f.coeff 0)
      (Quiver.sum_nilpotentRepStackVol_mul_vecInvQPochhammer Q d)
    rw [ite_eq_right hd, HahnSeries.coeff_zero, coeff_sum_zero] at hsum
    set E : Finset (Q → ℕ) := Fintype.piFinset fun i : Q ↦ Finset.Iic (d i)
    have hterm : ∀ e ∈ E,
        (Quiver.nilpotentRepStackVol Q (d - e) *
          HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - e)) (Nat.cast ∘ e)) 1 *
          Quiver.vecInvQPochhammer e).coeff 0 =
        if e = 0 then (Quiver.nilpotentRepStackVol Q d).coeff 0 else if e = d then 1 else 0 := by
      intro e he
      have h1 := nilpotentRepStackVol_mem_range Q (d - e)
      have h2 := single_mem_range
        (neg_nonneg.mpr (IsNegativeEnoughEulerForm.eulerForm_nonpos (d - e) e).1) 1
      have h3 := vecInvQPochhammer_mem_range e
      rw [coeff_zero_mul_of_mem_range (mul_mem h1 h2) h3,
        coeff_zero_mul_of_mem_range h1 h2, Quiver.coeff_vecInvQPochhammer_zero, mul_one,
        HahnSeries.coeff_single, eq_comm (a := (0 : ℤ)), neg_eq_zero,
        (IsNegativeEnoughEulerForm.eulerForm_nonpos (d - e) e).2]
      have hde_eq : d - e = 0 ↔ e = d := by
        have hed : ∀ i : Q, e i ≤ d i := fun i ↦ Finset.mem_Iic.mp (Fintype.mem_piFinset.mp he i)
        refine ⟨fun hsub ↦ funext fun i ↦ ?_, fun h ↦ by subst h; funext i; simp⟩
        have hi := congr_fun hsub i; rw [Pi.sub_apply, Pi.zero_apply] at hi; have := hed i; omega
      rw [hde_eq, or_comm]
      rcases eq_or_ne e 0 with rfl | he0
      · simp [fun_sub_zero]
      · rcases eq_or_ne e d with rfl | hed'
        · have hsub0 : e - e = 0 := funext fun i ↦ Nat.sub_self (e i)
          rw [ite_eq_right he0, ite_eq_left rfl, hsub0]; simp
        · simp [he0, hed']
    rw [Finset.sum_congr rfl hterm] at hsum
    have h0E : (0 : Q → ℕ) ∈ E := by simp [E]
    have hdE' : d ∈ E.erase 0 := Finset.mem_erase.mpr ⟨hd, by simp [E]⟩
    rw [← Finset.insert_erase h0E, Finset.sum_insert (Finset.notMem_erase _ _), ite_eq_left rfl,
      ← Finset.insert_erase hdE', Finset.sum_insert (Finset.notMem_erase _ _),
      ite_eq_right hd, ite_eq_left rfl] at hsum
    have hrest0 :
        (∑ x ∈ (E.erase 0).erase d,
          if x = 0 then (Quiver.nilpotentRepStackVol Q d).coeff 0
          else if x = d then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        rw [ite_eq_right hx.2.1, ite_eq_right hx.1]
    rw [hrest0, add_zero] at hsum
    linarith

/-- For a quiver with negative-enough Euler form and `d ≠ 0`,
`(Quiver.nilpotentRepStackVol Q d).coeff 0 = -1`. -/
theorem coeff_nilpotentRepStackVol_zero_of_ne_zero (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] {d : Q → ℕ} (hd : d ≠ 0) :
    (Quiver.nilpotentRepStackVol Q d).coeff 0 = -1 := by
  rw [coeff_nilpotentRepStackVol_zero, ite_eq_right hd]

private lemma list_sum_nonpos (l : List ℤ) (hl : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact add_nonpos (hl a (by simp)) (ih fun x hx ↦ hl x (by simp [hx]))

private lemma map_euler_sum_nonneg (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    (ps : List (ℕ × (Q → ℕ))) (hpos : ∀ p ∈ ps, 0 < p.1) :
    0 ≤ -(ps.map fun p ↦ ((p.1 : ℤ) - 1) *
      TauCeti.eulerForm Q (Nat.cast ∘ p.2) (Nat.cast ∘ p.2)).sum := by
  rw [neg_nonneg]
  refine list_sum_nonpos _ fun x hx ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have hp1 : (0 : ℤ) ≤ (p.1 : ℤ) - 1 := by have := hpos p hp; omega
  exact mul_nonpos_of_nonneg_of_nonpos hp1 (IsNegativeEnoughEulerForm.eulerForm_nonpos p.2 p.2).1

private lemma partitionShift_nonneg (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    (ps : List (ℕ × (Q → ℕ))) (hpos : ∀ p ∈ ps, 0 < p.1) :
    0 ≤ Quiver.partitionShift Q ps := by
  rw [Quiver.partitionShift_def, sub_eq_add_neg]
  refine add_nonneg (map_euler_sum_nonneg Q ps hpos) ?_
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b _ ↦ ?_
  split_ifs
  · refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
    rw [TauCeti.titsPolarForm_def]
    exact add_nonpos (IsNegativeEnoughEulerForm.eulerForm_nonpos ps[a].2 ps[b].2).1
      (IsNegativeEnoughEulerForm.eulerForm_nonpos ps[b].2 ps[a].2).1
  · exact le_rfl

private lemma partitionShift_pos_of_ne (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    {d : Q → ℕ} (hd : d ≠ 0) {ps : List (ℕ × (Q → ℕ))}
    (hps : ps ∈ Quiver.dimPartitions Q d) (hne : ps ≠ [(1, d)]) :
    0 < Quiver.partitionShift Q ps := by
  rw [Quiver.mem_dimPartitions] at hps
  obtain ⟨hpos, _, hsum⟩ := hps
  cases ps with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hsum
    exact False.elim (hd hsum.symm)
  | cons p rest =>
    cases rest with
    | nil =>
      obtain ⟨hp1, hp2⟩ := hpos p (by simp)
      have hsmul : p.1 • p.2 = d := by simpa using hsum
      have hp1_ne : p.1 ≠ 1 := fun h1 ↦
        hne (List.singleton_inj.mpr (Prod.ext h1 (by simpa [h1] using hsmul)))
      have hp1_gt : (1 : ℤ) ≤ (p.1 : ℤ) - 1 := by omega
      have heuler : TauCeti.eulerForm Q (Nat.cast ∘ p.2) (Nat.cast ∘ p.2) ≤ -1 := by
        have := eulerForm_neg_of_ne_zero hp2 hp2; omega
      rw [Quiver.partitionShift_def]
      simp only [List.map_singleton, List.sum_singleton, List.length_singleton]
      have h0 : (∑ a : Fin 1, ∑ b : Fin 1, if a < b then
          (([p][a]).1 : ℤ) * TauCeti.titsPolarForm Q (Nat.cast ∘ ([p][a]).2) (Nat.cast ∘ ([p][b]).2)
          else 0) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
          have hab : ¬ (a < b) := by rw [Fin.lt_def]; have := a.isLt; have := b.isLt; omega
          simp [hab]
      rw [h0, sub_zero]; nlinarith
    | cons q rest' =>
      set ps' := p :: q :: rest'
      have hterm1 := map_euler_sum_nonneg Q ps' fun r hr ↦ (hpos r hr).1
      let g : Fin ps'.length → Fin ps'.length → ℤ := fun a b ↦
        if a < b then
          -((ps'[a].1 : ℤ) * TauCeti.titsPolarForm Q (Nat.cast ∘ ps'[a].2) (Nat.cast ∘ ps'[b].2))
        else 0
      have hg_nonneg : ∀ a b : Fin ps'.length, 0 ≤ g a b := fun a b ↦ by
        dsimp only [g]; split_ifs
        · rw [neg_nonneg]
          refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
          rw [TauCeti.titsPolarForm_def]
          exact add_nonpos (IsNegativeEnoughEulerForm.eulerForm_nonpos ps'[a].2 ps'[b].2).1
            (IsNegativeEnoughEulerForm.eulerForm_nonpos ps'[b].2 ps'[a].2).1
        · exact le_rfl
      have hterm2_eq : -(∑ a : Fin ps'.length, ∑ b : Fin ps'.length, if a < b then
            (ps'[a].1 : ℤ) * TauCeti.titsPolarForm Q (Nat.cast ∘ ps'[a].2) (Nat.cast ∘ ps'[b].2)
            else 0) = ∑ a : Fin ps'.length, ∑ b : Fin ps'.length, g a b := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [g]; split_ifs <;> simp
      let a₀ : Fin ps'.length := ⟨0, by simp [ps']⟩
      let b₀ : Fin ps'.length := ⟨1, by simp [ps']⟩
      have ha₀b₀ : a₀ < b₀ := by rw [Fin.lt_def]; norm_num [a₀, b₀]
      have hg_pos : 0 < g a₀ b₀ := by
        have hga : g a₀ b₀ =
            -((p.1 : ℤ) * TauCeti.titsPolarForm Q (Nat.cast ∘ p.2) (Nat.cast ∘ q.2)) := by
          change (if a₀ < b₀ then _ else 0) = _; rw [ite_eq_left ha₀b₀]; rfl
        rw [hga]
        have hp1 : (1 : ℤ) ≤ (p.1 : ℤ) := by have := (hpos p List.mem_cons_self).1; omega
        have hp2 : p.2 ≠ 0 := (hpos p List.mem_cons_self).2
        have hq2 : q.2 ≠ 0 := (hpos q (List.mem_cons_of_mem p List.mem_cons_self)).2
        have h1 := eulerForm_neg_of_ne_zero hp2 hq2
        have h2 := eulerForm_neg_of_ne_zero hq2 hp2
        rw [TauCeti.titsPolarForm_def]; nlinarith
      have hterm2_pos : 0 < ∑ a : Fin ps'.length, ∑ b : Fin ps'.length, g a b :=
        lt_of_lt_of_le hg_pos (le_trans
          (Finset.single_le_sum (fun b _ ↦ hg_nonneg a₀ b) (Finset.mem_univ b₀))
          (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hg_nonneg a b)
            (Finset.mem_univ a₀)))
      rw [Quiver.partitionShift_def, sub_eq_add_neg, hterm2_eq]
      exact add_pos_of_nonneg_of_pos hterm1 hterm2_pos

/-- For a quiver with negative-enough Euler form, `Quiver.nilpotentModuliStackVol Q d` has no
negative powers of `q`. -/
theorem coeff_nilpotentModuliStackVol_neg (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] (d : Q → ℕ)
    {n : ℤ} (hn : n < 0) : (Quiver.nilpotentModuliStackVol Q d).coeff n = 0 := by
  classical
  refine coeff_neg_of_mem_range ?_ hn
  rw [Quiver.nilpotentModuliStackVol_eq_sum]
  refine sum_mem fun ps hps ↦ ?_
  rw [Quiver.mem_dimPartitions] at hps
  refine mul_mem (single_mem_range (partitionShift_nonneg Q ps fun p hp ↦ (hps.1 p hp).1) 1)
    (list_prod_mem fun y hy ↦ ?_)
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
  exact nilpotentRepStackVol_mem_range Q p.2

/-- For a quiver with negative-enough Euler form, the constant term of
`Quiver.nilpotentModuliStackVol Q d` at `q = 0` is `1` if `d = 0` and `-1` if `d ≠ 0`. -/
theorem coeff_nilpotentModuliStackVol_zero (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] (d : Q → ℕ) :
    (Quiver.nilpotentModuliStackVol Q d).coeff 0 = if d = 0 then 1 else -1 := by
  classical
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [ite_eq_right hd, Quiver.nilpotentModuliStackVol_eq_sum, coeff_sum_zero]
    have hmem1 : [(1, d)] ∈ Quiver.dimPartitions Q d := by
      rw [Quiver.mem_dimPartitions]
      refine ⟨fun p hp ↦ ?_, List.pairwise_singleton _ _, by simp⟩
      rw [List.mem_singleton] at hp; subst hp; exact ⟨Nat.one_pos, hd⟩
    rw [← Finset.insert_erase hmem1, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hmain : (HahnSeries.single (Quiver.partitionShift Q [(1, d)]) (1 : ℚ) *
        ([(1, d)].map fun p ↦ Quiver.nilpotentRepStackVol Q p.2).prod).coeff 0 = -1 := by
      simpa using coeff_nilpotentRepStackVol_zero_of_ne_zero Q hd
    have hrest : (∑ ps ∈ (Quiver.dimPartitions Q d).erase [(1, d)],
        (HahnSeries.single (Quiver.partitionShift Q ps) (1 : ℚ) *
          (ps.map fun p ↦ Quiver.nilpotentRepStackVol Q p.2).prod).coeff 0) = 0 := by
      refine Finset.sum_eq_zero fun ps hps ↦ ?_
      rw [Finset.mem_erase] at hps
      have hpos_shift := partitionShift_pos_of_ne Q hd hps.2 hps.1
      have h2 : (ps.map fun p ↦ Quiver.nilpotentRepStackVol Q p.2).prod ∈ ofPowerSeriesHom.range :=
        list_prod_mem fun y hy ↦ by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy; exact nilpotentRepStackVol_mem_range Q p.2
      rw [coeff_zero_mul_of_mem_range (single_mem_range hpos_shift.le 1) h2,
        HahnSeries.coeff_single, ite_eq_right hpos_shift.ne, zero_mul]
    rw [hmain, hrest, add_zero]

/-- For a quiver with negative-enough Euler form and `d ≠ 0`,
`(Quiver.nilpotentModuliStackVol Q d).coeff 0 = -1`. -/
theorem coeff_nilpotentModuliStackVol_zero_of_ne_zero (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] {d : Q → ℕ} (hd : d ≠ 0) :
    (Quiver.nilpotentModuliStackVol Q d).coeff 0 = -1 := by
  rw [coeff_nilpotentModuliStackVol_zero, ite_eq_right hd]

/-! ### Generating series identity for `Quiver.nilpotentKacZeroVal` -/

private noncomputable def adamsPS (j : ℕ) : PowerSeries ℚ →+* PowerSeries ℚ :=
  if hj : j = 0 then RingHom.id (PowerSeries ℚ)
  else (PowerSeries.expand j hj).toRingHom

private lemma adamsPS_zero : adamsPS 0 = RingHom.id (PowerSeries ℚ) := by simp [adamsPS]

private lemma adamsPS_of_ne_zero {j : ℕ} (hj : j ≠ 0) :
    adamsPS j = (PowerSeries.expand j hj).toRingHom := by simp [adamsPS, hj]

private lemma ofPowerSeriesHom_comp_adamsPS (j : ℕ) :
    ofPowerSeriesHom.comp (adamsPS j) = (LaurentSeries.laurentAdamsOp j).comp ofPowerSeriesHom := by
  refine RingHom.ext fun f ↦ ?_
  simp only [RingHom.comp_apply, ofPowerSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [adamsPS_zero]; simp
  · rw [adamsPS_of_ne_zero hj]; exact (LaurentSeries.laurentAdamsOp_ofPowerSeries hj f).symm

private lemma constantCoeff_comp_adamsPS (j : ℕ) :
    PowerSeries.constantCoeff.comp (adamsPS j) =
      (RingHom.id ℚ).comp PowerSeries.constantCoeff := by
  refine RingHom.ext fun f ↦ ?_
  simp only [RingHom.comp_apply, RingHom.id_apply]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [adamsPS_zero]; rfl
  · rw [adamsPS_of_ne_zero hj]; exact PowerSeries.constantCoeff_expand j hj f

private noncomputable def geomFinset (Q : Type*) [DecidableEq Q] (s : Finset Q) :
    MvPowerSeries Q ℚ :=
  fun n ↦ if n.support ⊆ s then 1 else 0

private lemma one_sub_X_mul_geomFinset {Q : Type*} [DecidableEq Q]
    {i : Q} {s : Finset Q} (hi : i ∉ s) :
    (1 - MvPowerSeries.X i) * geomFinset Q (insert i s) = geomFinset Q s := by
  refine MvPowerSeries.ext fun n ↦ ?_
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.X_def, mul_comm (MvPowerSeries.monomial _ _),
    MvPowerSeries.coeff_mul_monomial, mul_one]
  change (if n.support ⊆ insert i s then (1 : ℚ) else 0) -
      (if Finsupp.single i 1 ≤ n then
        (if (n - Finsupp.single i 1).support ⊆ insert i s then 1 else 0) else 0) =
    if n.support ⊆ s then 1 else 0
  have hle : Finsupp.single i 1 ≤ n ↔ i ∈ n.support := by
    rw [Finsupp.single_le_iff, Finsupp.mem_support_iff]; omega
  by_cases hin : i ∈ n.support
  · have hnot : ¬ (n.support ⊆ s) := fun hsub ↦ hi (hsub hin)
    have hsub_eq : (n - Finsupp.single i 1).support ⊆ insert i s ↔ n.support ⊆ insert i s := by
      simp only [Finset.subset_iff, Finsupp.mem_support_iff, Finset.mem_insert, Finsupp.tsub_apply,
        Finsupp.single_apply]
      constructor
      · intro h j hj
        rcases eq_or_ne j i with rfl | hji
        · exact Or.inl rfl
        · exact h (by simpa [hji.symm] using hj)
      · intro h j hj
        rcases eq_or_ne j i with rfl | hji
        · exact Or.inl rfl
        · exact h (by simpa [hji.symm] using hj)
    rw [ite_eq_left (hle.mpr hin), ite_eq_right hnot]
    simp only [hsub_eq, sub_self]
  · have hsub_eq : n.support ⊆ insert i s ↔ n.support ⊆ s := by
      simp only [Finset.subset_iff, Finset.mem_insert]
      exact ⟨fun h j hj ↦ (h hj).resolve_left (by rintro rfl; exact hin hj),
        fun h j hj ↦ Or.inr (h hj)⟩
    rw [ite_eq_right (fun h ↦ hin (hle.mp h)), sub_zero]
    simp only [hsub_eq]

private noncomputable def allOnesSeries (Q : Type*) : MvPowerSeries Q ℚ := fun _ ↦ 1

private lemma prod_one_sub_X_mul_geom {Q : Type*} [Fintype Q] :
    (∏ i : Q, (1 - MvPowerSeries.X i : MvPowerSeries Q ℚ)) * allOnesSeries Q = 1 := by
  classical
  have haux : ∀ s : Finset Q, (∏ i ∈ s, (1 - MvPowerSeries.X i)) * geomFinset Q s = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, one_mul]
      refine MvPowerSeries.ext fun n ↦ ?_
      change (if n.support ⊆ ∅ then (1 : ℚ) else 0) = (1 : MvPowerSeries Q ℚ).coeff n
      simp only [Finset.subset_empty, Finsupp.support_eq_empty, MvPowerSeries.coeff_one]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, mul_comm (1 - MvPowerSeries.X a), mul_assoc,
        one_sub_X_mul_geomFinset ha, ih]
  have huniv : geomFinset Q (Finset.univ : Finset Q) = allOnesSeries Q := by
    refine MvPowerSeries.ext fun n ↦ ?_
    change (if n.support ⊆ Finset.univ then (1 : ℚ) else 0) = 1
    simp
  rw [← huniv]
  exact haux Finset.univ

private lemma constantCoeff_prod_one_sub_X (Q : Type*) [Fintype Q] :
    MvPowerSeries.constantCoeff (∏ i : Q, (1 - MvPowerSeries.X i : MvPowerSeries Q ℚ)) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp

/-- **Generating series of `Quiver.nilpotentKacZeroVal` for negative-enough Euler form**:
$$\sum_{d \neq 0} A_d^{\mathrm{nil}}(0) \, X^d = \mathrm{PLog}_{\mathrm{id}}
\left(\frac{\prod_{i \in Q_0} (1 - X_i)}{2 \prod_{i \in Q_0} (1 - X_i) - 1}\right).$$ -/
theorem nilpotentKacZeroVal_generatingSeries
    (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsNegativeEnoughEulerForm Q] :
    (fun d : Q →₀ ℕ ↦ Quiver.nilpotentKacZeroVal Q d : MvPowerSeries Q ℚ) =
      MvPowerSeries.mvPlethysticLogWith (fun _ ↦ RingHom.id ℚ)
        ((∏ i : Q, (1 - MvPowerSeries.X i)) *
          (2 * ∏ i : Q, (1 - MvPowerSeries.X i) - 1)⁻¹) := by
  classical
  let G_LS : MvPowerSeries Q (LaurentSeries ℚ) := fun n ↦
    if n = 0 then (1 : LaurentSeries ℚ) else Quiver.nilpotentModuliStackVol Q n
  let G_PS : MvPowerSeries Q (PowerSeries ℚ) := fun n ↦
    if n = 0 then (1 : PowerSeries ℚ)
    else PowerSeries.mk fun k : ℕ ↦ (Quiver.nilpotentModuliStackVol Q n).coeff k
  have hG_PS0 : MvPowerSeries.constantCoeff G_PS = 1 := by change G_PS 0 = 1; simp [G_PS]
  have hmap1 : G_PS.map ofPowerSeriesHom = G_LS := by
    refine MvPowerSeries.ext fun n ↦ ?_
    change ofPowerSeriesHom (G_PS n) = G_LS n
    by_cases hn : n = 0
    · subst hn; simp [G_PS, G_LS]
    · simp only [G_PS, G_LS, ofPowerSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [ite_eq_right hn, ite_eq_right hn]
      ext m
      rw [PowerSeries.coeff_coe]
      split_ifs with hm
      · exact (coeff_nilpotentModuliStackVol_neg Q n hm).symm
      · rw [PowerSeries.coeff_mk, Int.ofNat_natAbs_of_nonneg (not_lt.mp hm)]
  let L_PS : MvPowerSeries Q (PowerSeries ℚ) := MvPowerSeries.mvPlethysticLogWith adamsPS G_PS
  have hL1 : L_PS.map ofPowerSeriesHom =
      MvPowerSeries.mvPlethysticLogWith LaurentSeries.laurentAdamsOp G_LS := by
    rw [← hmap1]
    exact MvPowerSeries.map_mvPlethysticLogWith ofPowerSeriesHom adamsPS
      LaurentSeries.laurentAdamsOp ofPowerSeriesHom_comp_adamsPS hG_PS0
  have hL2 : L_PS.map PowerSeries.constantCoeff =
      MvPowerSeries.mvPlethysticLogWith (fun _ ↦ RingHom.id ℚ)
        (G_PS.map PowerSeries.constantCoeff) :=
    MvPowerSeries.map_mvPlethysticLogWith PowerSeries.constantCoeff adamsPS
      (fun _ ↦ RingHom.id ℚ) constantCoeff_comp_adamsPS hG_PS0
  have hcoeff : ∀ d : Q →₀ ℕ,
      Quiver.nilpotentKacZeroVal Q d = -(L_PS.map PowerSeries.constantCoeff).coeff d := by
    intro d
    rw [Quiver.nilpotentKacZeroVal_def, Quiver.nilpotentKacLaurent_eq]
    have hsub_eq : (Finsupp.equivFunOnFinite.symm (⇑d) : Q →₀ ℕ) = d :=
      Finsupp.equivFunOnFinite.symm_apply_apply d
    have hGLS_eq :
        (fun n : Q →₀ ℕ ↦
          if n = 0 then (1 : LaurentSeries ℚ) else Quiver.nilpotentModuliStackVol Q n :
          MvPowerSeries Q (LaurentSeries ℚ)) = G_LS := rfl
    rw [hsub_eq, hGLS_eq, ← hL1, MvPowerSeries.coeff_map]
    have hsingle : (HahnSeries.single 1 (1 : ℚ) - 1) = ofPowerSeriesHom (PowerSeries.X - 1) := by
      simp [ofPowerSeriesHom, HahnSeries.ofPowerSeries_X]
    rw [hsingle, ← map_mul]
    have h0 : ¬ ((0 : ℤ) < 0) := by omega
    change (HahnSeries.ofPowerSeries ℤ ℚ ((PowerSeries.X - 1) * L_PS.coeff d)).coeff 0 =
      -(L_PS.map PowerSeries.constantCoeff).coeff d
    rw [PowerSeries.coeff_coe, ite_eq_right h0, Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub,
      PowerSeries.constantCoeff_X, map_one, zero_sub, neg_one_mul, MvPowerSeries.coeff_map]
  let C2 : MvPowerSeries Q ℚ := MvPowerSeries.C 2
  let S : MvPowerSeries Q ℚ := allOnesSeries Q
  have hG0 : G_PS.map PowerSeries.constantCoeff = C2 - S := by
    refine MvPowerSeries.ext fun n ↦ ?_
    rw [MvPowerSeries.coeff_map, map_sub]
    change PowerSeries.constantCoeff (G_PS n) = C2.coeff n - (1 : ℚ)
    by_cases hn : n = 0
    · subst hn; simp only [G_PS, ↓reduceIte, map_one, C2, MvPowerSeries.coeff_zero_C]; norm_num
    · have hn' : (⇑n : Q → ℕ) ≠ 0 := fun h ↦ hn (DFunLike.ext' h)
      simp only [G_PS, hn, ↓reduceIte, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_mk, Nat.cast_zero, C2, MvPowerSeries.coeff_C_of_ne_zero hn]
      rw [coeff_nilpotentModuliStackVol_zero_of_ne_zero Q hn']; norm_num
  set P : MvPowerSeries Q ℚ := ∏ i : Q, (1 - MvPowerSeries.X i)
  have hP0 : MvPowerSeries.constantCoeff P = 1 := constantCoeff_prod_one_sub_X Q
  have h2P0 : MvPowerSeries.constantCoeff (2 * P - 1) = 1 := by
    rw [map_sub, map_mul, map_ofNat, hP0, map_one]; norm_num
  have hPS : P * S = 1 := prod_one_sub_X_mul_geom
  have hG_eq : (G_PS.map PowerSeries.constantCoeff) * P = 2 * P - 1 := by
    have hC2_eq : C2 = (2 : MvPowerSeries Q ℚ) := rfl
    rw [hG0, sub_mul, mul_comm S P, hPS, hC2_eq]
  have hG_const : MvPowerSeries.constantCoeff (G_PS.map PowerSeries.constantCoeff) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, map_sub]
    change C2.coeff 0 - 1 = 1
    rw [MvPowerSeries.coeff_zero_C]; norm_num
  have hG_inv : (G_PS.map PowerSeries.constantCoeff)⁻¹ = P * (2 * P - 1)⁻¹ := by
    have hne0 : (G_PS.map PowerSeries.constantCoeff).coeff 0 ≠ 0 := by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hG_const]; exact one_ne_zero
    have hunit1 : IsUnit (G_PS.map PowerSeries.constantCoeff) :=
      MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hG_const]; exact isUnit_one)
    apply hunit1.mul_left_cancel
    rw [MvPowerSeries.mul_inv_cancel _ hne0]
    symm
    calc
      (G_PS.map PowerSeries.constantCoeff) * (P * (2 * P - 1)⁻¹)
        = ((G_PS.map PowerSeries.constantCoeff) * P) * (2 * P - 1)⁻¹ := by ring
      _ = (2 * P - 1) * (2 * P - 1)⁻¹ := by rw [hG_eq]
      _ = 1 := MvPowerSeries.mul_inv_cancel _ (by rw [h2P0]; exact one_ne_zero)
  refine MvPowerSeries.ext fun d ↦ ?_
  change Quiver.nilpotentKacZeroVal Q d = _
  rw [hcoeff d, ← map_neg, hL2,
    ← MvPowerSeries.mvPlethysticLogWith_inv_eq_neg (fun _ ↦ RingHom.id ℚ) hG_const, hG_inv]

end NegativeEnough

/-! ### Explicit Möbius--Lyndon formula, Remark 4.4 sharpness witness, and base cases -/

section ExplicitAndBaseCases

private lemma coeff_pow_eq_zero_of_degree_lt {σ A : Type*} [CommRing A]
    {h : MvPowerSeries σ A} (hh : MvPowerSeries.constantCoeff h = 0) :
    ∀ {n : ℕ} {d : σ →₀ ℕ}, d.degree < n → (h ^ n).coeff d = 0
  | 0, _, hd => by omega
  | n + 1, d, hd => by
    classical
    rw [pow_succ, MvPowerSeries.coeff_mul, Finset.sum_eq_zero]
    rintro ⟨u, v⟩ hp
    dsimp only
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases eq_or_ne v 0 with rfl | hv
    · have h0 : h.coeff 0 = 0 := by
        simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hh
      rw [h0, mul_zero]
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hv
      have hv_pos : 0 < v.degree :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
      have hdeg : u.degree + v.degree = d.degree := by rw [← hp, map_add]
      rw [coeff_pow_eq_zero_of_degree_lt hh (by omega), zero_mul]

private noncomputable def mvNegBinom (Q : Type*) [DecidableEq Q] (i : Q) (j : ℕ) :
    MvPowerSeries Q ℚ :=
  fun n ↦ if n.support ⊆ {i} then (Nat.choose (n i + j - 1) (j - 1) : ℚ) else 0

private lemma mvNegBinom_succ_mul {Q : Type*} [DecidableEq Q] (i : Q) (j : ℕ) :
    mvNegBinom Q i (j + 2) * (1 - MvPowerSeries.X i) = mvNegBinom Q i (j + 1) := by
  refine MvPowerSeries.ext fun n ↦ ?_
  rw [mul_sub, mul_one, map_sub, MvPowerSeries.X_def, MvPowerSeries.coeff_mul_monomial, mul_one]
  change mvNegBinom Q i (j + 2) n -
      (if Finsupp.single i 1 ≤ n then mvNegBinom Q i (j + 2) (n - Finsupp.single i 1) else 0) =
    mvNegBinom Q i (j + 1) n
  rcases Nat.eq_zero_or_pos (n i) with hni | hni
  · have hnotle : ¬ (Finsupp.single i 1 ≤ n) := by rw [Finsupp.single_le_iff]; omega
    rw [ite_eq_right hnotle, sub_zero]
    simp only [mvNegBinom, hni]
    split_ifs <;> simp
  · rw [ite_eq_left (Finsupp.single_le_iff.mpr hni)]
    have hsub_supp : (n - Finsupp.single i 1).support ⊆ {i} ↔ n.support ⊆ {i} := by
      simp only [Finset.subset_iff, Finsupp.mem_support_iff, Finset.mem_singleton,
        Finsupp.tsub_apply, Finsupp.single_apply]
      constructor
      · intro h k hk
        rcases eq_or_ne k i with rfl | hki
        · rfl
        · exact h (by simpa [hki.symm] using hk)
      · intro h k hk
        rcases eq_or_ne k i with rfl | hki
        · rfl
        · exact h (by simpa [hki.symm] using hk)
    simp only [mvNegBinom, hsub_supp]
    split_ifs with hsupp
    · rcases hni_eq : n i with _ | m
      · omega
      · have hsub_val : (n - Finsupp.single i 1 : Q →₀ ℕ) i = m := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hni_eq, Nat.add_sub_cancel]
        rw [hsub_val, show m + 1 + (j + 2) - 1 = (m + j + 1) + 1 by omega,
          show j + 2 - 1 = j + 1 by omega, show m + (j + 2) - 1 = m + j + 1 by omega,
          show m + 1 + (j + 1) - 1 = m + j + 1 by omega, show j + 1 - 1 = j by omega,
          Nat.choose_succ_succ (m + j + 1) j]
        push_cast; ring
    · ring

private lemma mvNegBinom_mul_one_sub_pow {Q : Type*} [DecidableEq Q] (i : Q) :
    ∀ j : ℕ, mvNegBinom Q i (j + 1) * (1 - MvPowerSeries.X i) ^ (j + 1) = 1
  | 0 => by
    rw [pow_one, mul_comm]
    have h1 : mvNegBinom Q i 1 = geomFinset Q {i} := by
      refine MvPowerSeries.ext fun n ↦ ?_
      change (if n.support ⊆ {i} then (Nat.choose (n i + 1 - 1) (1 - 1) : ℚ) else 0) =
        if n.support ⊆ {i} then 1 else 0
      simp
    have h0 : geomFinset Q (∅ : Finset Q) = 1 := by
      refine MvPowerSeries.ext fun n ↦ ?_
      change (if n.support ⊆ ∅ then (1 : ℚ) else 0) = (1 : MvPowerSeries Q ℚ).coeff n
      simp only [Finset.subset_empty, Finsupp.support_eq_empty, MvPowerSeries.coeff_one]
    simpa [h1, h0] using one_sub_X_mul_geomFinset (Finset.notMem_empty i)
  | j + 1 => by
    calc
      mvNegBinom Q i (j + 2) * (1 - MvPowerSeries.X i) ^ (j + 2)
        = (mvNegBinom Q i (j + 2) * (1 - MvPowerSeries.X i)) *
            (1 - MvPowerSeries.X i) ^ (j + 1) := by ring
      _ = mvNegBinom Q i (j + 1) * (1 - MvPowerSeries.X i) ^ (j + 1) := by
          rw [mvNegBinom_succ_mul]
      _ = 1 := mvNegBinom_mul_one_sub_pow i j

private lemma coeff_prod_mvNegBinom {Q : Type*} [DecidableEq Q] (s : Finset Q) (j : ℕ)
    (m : Q →₀ ℕ) :
    (∏ i ∈ s, mvNegBinom Q i j).coeff m =
      if m.support ⊆ s then ∏ i ∈ s, (Nat.choose (m i + j - 1) (j - 1) : ℚ) else 0 := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, MvPowerSeries.coeff_one]
    simp only [Finset.subset_empty, Finsupp.support_eq_empty]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
    let p₀ : (Q →₀ ℕ) × (Q →₀ ℕ) := (Finsupp.single a (m a), m - Finsupp.single a (m a))
    have hp₀ : p₀ ∈ Finset.HasAntidiagonal.antidiagonal m := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext x; by_cases hxa : x = a <;> simp [p₀, hxa]
    rw [Finset.sum_eq_single p₀]
    · rw [ih p₀.2]
      have hsupp_iff : p₀.2.support ⊆ s ↔ m.support ⊆ insert a s := by
        simp only [p₀, Finset.subset_iff, Finsupp.mem_support_iff, Finset.mem_insert,
          Finsupp.tsub_apply, Finsupp.single_apply]
        constructor
        · intro h x hx
          rcases eq_or_ne x a with rfl | hxa
          · exact Or.inl rfl
          · exact Or.inr (h (by simpa [hxa.symm] using hx))
        · intro h x hx
          rcases eq_or_ne x a with rfl | hxa
          · simp at hx
          · exact (h (by simpa [hxa.symm] using hx)).resolve_left hxa
      change (if p₀.1.support ⊆ {a} then (Nat.choose (p₀.1 a + j - 1) (j - 1) : ℚ) else 0) *
          (if p₀.2.support ⊆ s then
            ∏ i ∈ s, (Nat.choose (p₀.2 i + j - 1) (j - 1) : ℚ)
          else 0) =
        if m.support ⊆ insert a s then
          ∏ i ∈ insert a s, (Nat.choose (m i + j - 1) (j - 1) : ℚ)
        else 0
      rw [ite_eq_left Finsupp.support_single_subset, show p₀.1 a = m a from Finsupp.single_eq_same]
      simp only [hsupp_iff]
      split_ifs with hms
      · rw [Finset.prod_insert ha]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [p₀, ne_of_mem_of_not_mem hi ha]
      · rw [mul_zero]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [ih p.2]
      by_cases h1 : p.1.support ⊆ {a}
      · by_cases h2 : p.2.support ⊆ s
        · exfalso; apply hne
          ext x
          · by_cases hxa : x = a
            · subst hxa
              have hp2a : p.2 x = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ ha (h2 hmem)
              have hsumx : p.1 x + p.2 x = m x := DFunLike.congr_fun hp x
              simp [p₀, hp2a, ← hsumx]
            · have hp1x : p.1 x = 0 :=
                Finsupp.notMem_support_iff.mp fun hmem ↦ hxa (Finset.mem_singleton.mp (h1 hmem))
              simp [p₀, hxa, hp1x]
          · by_cases hxa : x = a
            · subst hxa
              have hp2a : p.2 x = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ ha (h2 hmem)
              simp [p₀, hp2a]
            · have hp1x : p.1 x = 0 :=
                Finsupp.notMem_support_iff.mp fun hmem ↦ hxa (Finset.mem_singleton.mp (h1 hmem))
              have hsumx : p.1 x + p.2 x = m x := DFunLike.congr_fun hp x
              simp [p₀, hxa, ← hsumx, hp1x]
        · change (mvNegBinom Q a j).coeff p.1 * (if p.2.support ⊆ s then _ else 0) = 0
          rw [ite_eq_right h2, mul_zero]
      · change (if p.1.support ⊆ {a} then _ else 0) * _ = 0
        rw [ite_eq_right h1, zero_mul]
    · exact fun hnot ↦ False.elim (hnot hp₀)

private lemma coeff_inv_prod_one_sub_X_pow {Q : Type*} [Fintype Q]
    {j : ℕ} (hj : 1 ≤ j) (m : Q →₀ ℕ) :
    (((∏ i : Q, (1 - MvPowerSeries.X i : MvPowerSeries Q ℚ))⁻¹) ^ j).coeff m =
      ∏ i : Q, (Nat.choose (m i + j - 1) (j - 1) : ℚ) := by
  classical
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  set P : MvPowerSeries Q ℚ := ∏ i : Q, (1 - MvPowerSeries.X i)
  have hP0 : MvPowerSeries.constantCoeff P = 1 := constantCoeff_prod_one_sub_X Q
  have hunit : IsUnit P :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hP0]; exact isUnit_one)
  have hmul : (∏ i : Q, mvNegBinom Q i (j' + 1)) * P ^ (j' + 1) = 1 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ mvNegBinom_mul_one_sub_pow i j'
  have heq : (P⁻¹) ^ (j' + 1) = ∏ i : Q, mvNegBinom Q i (j' + 1) := by
    apply (hunit.pow (j' + 1)).mul_right_cancel
    rw [← mul_pow, MvPowerSeries.inv_mul_cancel _ (by rw [hP0]; exact one_ne_zero), one_pow, hmul]
  rw [heq, coeff_prod_mvNegBinom, ite_eq_left (Finset.subset_univ _)]

private lemma subst_log_inv_one_sub {Q : Type*} {U : MvPowerSeries Q ℚ}
    (hU : MvPowerSeries.constantCoeff U = 0) :
    (PowerSeries.log ℚ).subst ((1 - U)⁻¹ - 1) =
      (PowerSeries.mk fun n : ℕ ↦ (n : ℚ)⁻¹).subst U := by
  let L₀ : PowerSeries ℚ := PowerSeries.mk fun n : ℕ ↦ (n : ℚ)⁻¹
  have hL₀_exp : (PowerSeries.exp ℚ).subst L₀ * (1 - PowerSeries.X) = 1 := by
    simpa [L₀] using PowerSeries.subst_exp_mul_one_sub_C_mul_X (1 : ℚ)
  have hsub_L₀ : PowerSeries.HasSubst L₀ :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [L₀])
  have hsub_U : PowerSeries.HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero hU
  have hV_exp : (PowerSeries.exp ℚ).subst (L₀.subst U) * (1 - U) = 1 := by
    have h1 := congrArg (PowerSeries.substAlgHom hsub_U) hL₀_exp
    rw [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom hsub_U,
      PowerSeries.subst_X hsub_U,
      PowerSeries.subst_comp_subst_apply hsub_L₀ hsub_U (PowerSeries.exp ℚ)] at h1
    exact h1
  have h1U_unit : IsUnit (1 - U) := MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hU])
  have hV_eq : (PowerSeries.exp ℚ).subst (L₀.subst U) = (1 - U)⁻¹ := by
    apply h1U_unit.mul_right_cancel
    rw [hV_exp, MvPowerSeries.inv_mul_cancel _ (by simp [hU])]
  have hV0 : MvPowerSeries.constantCoeff (L₀.subst U) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hU L₀ (by simp [L₀])
  have hsub_V : PowerSeries.HasSubst (L₀.subst U) := PowerSeries.HasSubst.of_constantCoeff_zero hV0
  rw [← hV_eq]
  have hsub_one : (PowerSeries.exp ℚ).subst (L₀.subst U) - 1 =
      (PowerSeries.exp ℚ - 1).subst (L₀.subst U) := by
    rw [PowerSeries.subst_sub hsub_V, ← PowerSeries.coe_substAlgHom hsub_V, map_one]
  rw [hsub_one, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hsub_V,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hsub_V]

/-- **Explicit Möbius--Lyndon binomial formula for negative-enough Euler form**: for a finite
quiver `Q` with negative-enough Euler form and any nonzero dimension vector `d ≠ 0`,
$$A_d^{\mathrm{nil}}(0) = \sum_{e \mid \gcd(d)} \frac{\mu(e)}{e}
\sum_{k = 1}^{|d|/e} \frac{1}{k} \sum_{j = 1}^k (-1)^{k - j} \binom{k}{j}
\prod_{i \in Q_0} \binom{d_i / e + j - 1}{j - 1}.$$ -/
theorem lemma_4_3_nilpotentKacZeroVal_negativeEnough
    (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsNegativeEnoughEulerForm Q] (d : Q → ℕ) (hd : d ≠ 0) :
    Quiver.nilpotentKacZeroVal Q d =
      ∑ e ∈ (Finset.univ.gcd d).divisors,
        ((ArithmeticFunction.moebius e : ℚ) / e) *
          ∑ k ∈ Finset.Icc 1 (∑ i, d i / e),
            (1 / (k : ℚ)) *
              ∑ j ∈ Finset.Icc 1 k,
                (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) *
                  ∏ i : Q, (Nat.choose (d i / e + j - 1) (j - 1) : ℚ) := by
  classical
  let n : Q →₀ ℕ := Finsupp.equivFunOnFinite.symm d
  have hn0 : n ≠ 0 := fun h ↦ hd (funext fun i ↦ by simpa [n] using DFunLike.congr_fun h i)
  have hgen := congrArg (MvPowerSeries.coeff n) (nilpotentKacZeroVal_generatingSeries Q)
  change Quiver.nilpotentKacZeroVal Q d = _ at hgen
  rw [hgen, MvPowerSeries.mvPlethysticLogWith_def,
    MvPowerSeries.coeff_mvPlethysticMoebiusTransform_of_ne_zero _ _ hn0]
  have hgcd : n.support.gcd n = Finset.univ.gcd d := by
    refine dvd_antisymm (Finset.dvd_gcd fun i _ ↦ ?_)
      (Finset.dvd_gcd fun i _ ↦ by simpa [n] using Finset.gcd_dvd (Finset.mem_univ i))
    by_cases hi : i ∈ n.support
    · simpa [n] using Finset.gcd_dvd hi
    · have hdi : d i = 0 := by simpa [n] using Finsupp.notMem_support_iff.mp hi
      simp [hdi]
  rw [hgcd]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  set P : MvPowerSeries Q ℚ := ∏ i : Q, (1 - MvPowerSeries.X i)
  set Y : MvPowerSeries Q ℚ := P⁻¹
  set U : MvPowerSeries Q ℚ := Y - 1
  have hP0 : MvPowerSeries.constantCoeff P = 1 := constantCoeff_prod_one_sub_X Q
  have hPY : P * Y = 1 := MvPowerSeries.mul_inv_cancel _ (by rw [hP0]; exact one_ne_zero)
  have hY0 : MvPowerSeries.constantCoeff Y = 1 := by
    have h := congrArg MvPowerSeries.constantCoeff hPY; rw [map_mul, hP0, one_mul, map_one] at h
    exact h
  have hU0 : MvPowerSeries.constantCoeff U = 0 := by simp [U, hY0]
  have h2P0 : MvPowerSeries.constantCoeff (2 * P - 1) = 1 := by
    rw [map_sub, map_mul, map_ofNat, hP0, map_one]; norm_num
  have harg : P * (2 * P - 1)⁻¹ = (1 - U)⁻¹ := by
    have h1U : 1 - U = (2 * P - 1) * Y := by
      calc 1 - U = 2 - Y := by simp [U]; ring
        _ = 2 * (P * Y) - Y := by rw [hPY, mul_one]
        _ = (2 * P - 1) * Y := by ring
    have hmul : (P * (2 * P - 1)⁻¹) * (1 - U) = 1 := by
      calc (P * (2 * P - 1)⁻¹) * (1 - U)
          = (P * Y) * ((2 * P - 1) * (2 * P - 1)⁻¹) := by rw [h1U]; ring
        _ = 1 := by
            rw [hPY, MvPowerSeries.mul_inv_cancel _ (by rw [h2P0]; exact one_ne_zero), one_mul]
    have h1U_unit : IsUnit (1 - U) := MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hU0])
    apply h1U_unit.mul_right_cancel
    rw [hmul, MvPowerSeries.inv_mul_cancel (1 - U) (by simp [hU0])]
  rw [harg, subst_log_inv_one_sub hU0]
  set m : Q →₀ ℕ := MvPowerSeries.divNat n e
  have hm_val : ∀ i : Q, m i = d i / e := fun i ↦ by rw [MvPowerSeries.divNat_apply]; simp [n]
  have hm_ne : m ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hn0
    have hni₀ : 0 < n i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
    have he_dvd : e ∣ n i₀ := dvd_trans (Nat.dvd_of_mem_divisors he) (hgcd ▸ Finset.gcd_dvd hi₀)
    have hmi₀ : 0 < m i₀ := by
      rw [hm_val i₀, show d i₀ = n i₀ by simp [n]]
      exact Nat.div_pos (Nat.le_of_dvd hni₀ he_dvd) (Nat.pos_of_dvd_of_pos he_dvd hni₀)
    intro hm0
    have hzero : m i₀ = 0 := by simp [hm0]
    omega
  have hdeg_m : m.degree = ∑ i : Q, d i / e := by
    change (m.sum fun _ x ↦ x) = ∑ i : Q, d i / e
    rw [Finsupp.sum_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ rfl)]
    simp_rw [hm_val]
  have hsubst_m :
      ((PowerSeries.mk fun k : ℕ ↦ (k : ℚ)⁻¹).subst U).coeff m =
        ∑ k ∈ Finset.Icc 1 (∑ i, d i / e), (1 / (k : ℚ)) * (U ^ k).coeff m := by
    rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hU0),
      finsum_eq_sum_of_support_subset (s := Finset.Icc 1 (∑ i, d i / e))]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [PowerSeries.coeff_mk, smul_eq_mul, one_div]
    · intro k hk
      simp only [Function.mem_support, ne_eq, Finset.coe_Icc, Set.mem_Icc] at hk ⊢
      by_contra! hnot
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hk
      · rw [coeff_pow_eq_zero_of_degree_lt hU0 (by rw [hdeg_m]; omega), smul_zero] at hk
        exact hk rfl
  rw [hsubst_m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hUk : U ^ k = ∑ j ∈ Finset.range (k + 1),
      MvPowerSeries.C ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) * Y ^ j := by
    rw [show U = Y - 1 from rfl, sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hj0 :
      (MvPowerSeries.C ((-1 : ℚ) ^ (k - 0) * (Nat.choose k 0 : ℚ)) * Y ^ 0).coeff m = 0 := by
    rw [pow_zero, mul_one, MvPowerSeries.coeff_C_of_ne_zero hm_ne]
  rw [hUk, map_sum, hrange, Finset.sum_insert (by simp), hj0, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [MvPowerSeries.coeff_C_mul, coeff_inv_prod_one_sub_X_pow (Finset.mem_Icc.mp hj).1 m]
  simp_rw [hm_val]

/-- **Sharpness witness for the negative-enough Euler form hypothesis**: on the one-loop quiver
`TauCeti.Quiver.OneLoop` (which has only one loop, so $\langle 1, 1 \rangle = 0$ and the Euler
form is not negative enough), the constant term of `Quiver.nilpotentRepStackVol` at dimension
vector `(2)` equals `0 ≠ -1`. -/
theorem remark_4_4_oneLoop_not_negativeEnough :
    let _ : ∀ a b : TauCeti.Quiver.OneLoop, Fintype (a ⟶ b) :=
      fun _ _ ↦ inferInstanceAs (Fintype PUnit)
    ¬ IsNegativeEnoughEulerForm TauCeti.Quiver.OneLoop ∧
      (Quiver.nilpotentRepStackVol TauCeti.Quiver.OneLoop (fun _ ↦ 2)).coeff 0 = 0 ∧
      (Quiver.nilpotentRepStackVol TauCeti.Quiver.OneLoop (fun _ ↦ 2)).coeff 0 ≠ -1 := by
  let instHom : ∀ a b : TauCeti.Quiver.OneLoop, Fintype (a ⟶ b) :=
    fun _ _ ↦ inferInstanceAs (Fintype PUnit)
  dsimp only
  have hcard :
      Fintype.card (TauCeti.Quiver.OneLoop.vertex ⟶ TauCeti.Quiver.OneLoop.vertex) = 1 :=
    Fintype.card_punit
  have hnot : ¬ IsNegativeEnoughEulerForm TauCeti.Quiver.OneLoop := by
    rw [isNegativeEnoughEulerForm_iff_card_hom]; intro h; have := h.1 .vertex; omega
  have hval : (Quiver.nilpotentRepStackVol TauCeti.Quiver.OneLoop (fun _ ↦ 2)).coeff 0 = 0 := by
    let e1 : TauCeti.Quiver.OneLoop → ℕ := fun _ ↦ 1
    let e2 : TauCeti.Quiver.OneLoop → ℕ := fun _ ↦ 2
    have hne_iff : ∀ a : TauCeti.Quiver.OneLoop → ℕ, a ≠ 0 ↔ a .vertex ≠ 0 := fun a ↦
      ⟨fun h h0 ↦ h (funext fun v ↦ by cases v; exact h0), fun h0 h ↦ h0 (congrFun h .vertex)⟩
    have hdecomps :
        Quiver.orderedDimDecomps TauCeti.Quiver.OneLoop (fun _ ↦ 2) = {[e2], [e1, e1]} := by
      ext ds; rw [Quiver.mem_orderedDimDecomps, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hne, hsum⟩ ↦ ?_, ?_⟩
      · have hne_v : ∀ x ∈ ds, x .vertex ≠ 0 := fun x hx ↦ (hne_iff x).mp (hne x hx)
        rcases ds with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
        · have := congrFun hsum .vertex; simp at this
        · exact Or.inl (congrArg (· :: [])
            (funext fun v ↦ by cases v; simpa [e2] using congrFun hsum .vertex))
        · have := hne_v a (by simp); have := hne_v b (by simp)
          have hab : a .vertex + b .vertex = 2 := by simpa using congrFun hsum .vertex
          rw [show a = e1 from funext fun v ↦ by cases v; dsimp [e1]; omega,
            show b = e1 from funext fun v ↦ by cases v; dsimp [e1]; omega]
          exact Or.inr rfl
        · have := hne_v a (by simp); have := hne_v b (by simp); have := hne_v c (by simp)
          have hs := congrFun hsum .vertex; simp at hs; omega
      · rintro (rfl | rfl)
        · exact ⟨fun f hf ↦ (List.mem_singleton.mp hf) ▸ (hne_iff e2).mpr (by decide),
            funext fun v ↦ by cases v; rfl⟩
        · exact ⟨fun f hf ↦ (List.mem_cons.mp hf).elim
              (fun h ↦ h ▸ (hne_iff e1).mpr (by decide))
              (fun h ↦ (List.mem_singleton.mp h) ▸ (hne_iff e1).mpr (by decide)),
            funext fun v ↦ by cases v; rfl⟩
    have hpair1 : Quiver.pairEulerSum TauCeti.Quiver.OneLoop [e2] = 0 := by
      rw [Quiver.pairEulerSum_def]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hab : ¬ (a < b) := by
        rw [Fin.lt_def]; have := a.isLt; have := b.isLt; simp at *
      rw [ite_eq_right hab]
    have hpair2 : Quiver.pairEulerSum TauCeti.Quiver.OneLoop [e1, e1] = 0 := by
      rw [Quiver.pairEulerSum_def]
      have he11 : TauCeti.eulerForm TauCeti.Quiver.OneLoop (Nat.cast ∘ e1) (Nat.cast ∘ e1) = 0 := by
        rw [TauCeti.eulerForm_eq_sum_card]; simp [e1, hcard]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs
      · fin_cases a <;> fin_cases b <;> simpa using he11
      · rfl
    rw [Quiver.nilpotentRepStackVol_eq_sum, hdecomps, Finset.sum_pair (by decide),
      HahnSeries.coeff_add, List.length_singleton, pow_one, hpair1, neg_zero, single_zero_one,
      mul_one, List.map_singleton, List.prod_singleton, neg_one_mul, HahnSeries.coeff_neg,
      Quiver.coeff_vecInvQPochhammer_zero, List.length_cons, List.length_singleton, hpair2,
      neg_zero, single_zero_one, mul_one, List.map_cons, List.map_singleton, List.prod_cons,
      List.prod_singleton]
    norm_num
    rw [coeff_zero_mul_of_mem_range (vecInvQPochhammer_mem_range e1)
        (vecInvQPochhammer_mem_range e1),
      Quiver.coeff_vecInvQPochhammer_zero]
    norm_num
  exact ⟨hnot, hval, by rw [hval]; norm_num⟩

/-- For any finite quiver `Q`, `Quiver.nilpotentKacZeroVal Q 0 = 0`. -/
theorem nilpotentKacZeroVal_zero (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] :
    Quiver.nilpotentKacZeroVal Q 0 = 0 := by
  classical
  rw [Quiver.nilpotentKacZeroVal_def, Quiver.nilpotentKacLaurent_eq,
    show (Finsupp.equivFunOnFinite.symm (0 : Q → ℕ) : Q →₀ ℕ) = 0 by ext i; simp]
  have hconst : MvPowerSeries.constantCoeff
      (MvPowerSeries.mvPlethysticLogWith LaurentSeries.laurentAdamsOp
        (fun n : Q →₀ ℕ ↦
          if n = 0 then (1 : LaurentSeries ℚ) else Quiver.nilpotentModuliStackVol Q n :
          MvPowerSeries Q (LaurentSeries ℚ))) = 0 :=
    MvPowerSeries.constantCoeff_mvPlethysticLogWith _ _
  change ((HahnSeries.single 1 1 - 1) *
    (MvPowerSeries.mvPlethysticLogWith LaurentSeries.laurentAdamsOp
      (fun n : Q →₀ ℕ ↦
        if n = 0 then (1 : LaurentSeries ℚ) else Quiver.nilpotentModuliStackVol Q n :
        MvPowerSeries Q (LaurentSeries ℚ))).coeff 0).coeff 0 = 0
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hconst, mul_zero, HahnSeries.coeff_zero]

/-- For any finite quiver `Q` and vertex `i : Q`, the nilpotent Kac Laurent series at the
simple dimension vector `Pi.single i 1` is `1`. -/
theorem nilpotentKacLaurent_single (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (i : Q) :
    Quiver.nilpotentKacLaurent Q (Pi.single i 1) = 1 := by
  set α : Q → ℕ := Pi.single i 1
  have hα_ne : α ≠ 0 := fun h ↦ by have hi := congr_fun h i; simp [α] at hi
  have hdecomp : Quiver.orderedDimDecomps Q α = {[α]} := by
    ext ds; rw [Quiver.mem_orderedDimDecomps, Finset.mem_singleton]
    refine ⟨fun ⟨h0, hsum⟩ ↦ ?_, by rintro rfl; exact ⟨fun x hx ↦ by simp_all, by simp⟩⟩
    have hother : ∀ x ∈ ds, ∀ j : Q, j ≠ i → x j = 0 := fun x hx j hji ↦ by
      have hle := Quiver.le_sum_of_mem ds hx j; rw [hsum] at hle
      have haj : α j = 0 := Pi.single_eq_of_ne hji 1; omega
    have hxi : ∀ x ∈ ds, 1 ≤ x i := fun x hx ↦ by
      by_contra! hlt
      exact h0 x hx (funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Pi.zero_apply]; omega
        · exact hother x hx j hji)
    cases ds with
    | nil => simp only [List.sum_nil] at hsum; exact False.elim (hα_ne hsum.symm)
    | cons x rest =>
      cases rest with
      | nil => simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; rw [hsum]
      | cons y rest' =>
        exfalso; have := hxi x (by simp); have := hxi y (by simp)
        have hsumi := congr_fun hsum i
        simp only [List.sum_cons, Pi.add_apply, α, Pi.single_eq_same] at hsumi; omega
  have hrep : Quiver.nilpotentRepStackVol Q α = -Quiver.invQPochhammer 1 := by
    rw [Quiver.nilpotentRepStackVol_eq_sum, hdecomp, Finset.sum_singleton]
    simp only [List.length_singleton, pow_one, List.map_singleton, List.prod_singleton]
    have hpair : Quiver.pairEulerSum Q [α] = 0 := by
      rw [Quiver.pairEulerSum_def]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hab : ¬ (a < b) := by
        rw [Fin.lt_def]; have := a.isLt; have := b.isLt; simp at *
      rw [ite_eq_right hab]
    have hvec : Quiver.vecInvQPochhammer α = Quiver.invQPochhammer 1 := by
      rw [Quiver.vecInvQPochhammer_def, ← show α i = 1 from Pi.single_eq_same i 1]
      exact Finset.prod_eq_single i (fun j _ hji ↦ by simp [α, Pi.single_eq_of_ne hji])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
    rw [hpair, neg_zero, single_zero_one, hvec]; ring
  have hpart : Quiver.dimPartitions Q α = {[(1, α)]} := by
    ext ps; rw [Quiver.mem_dimPartitions, Finset.mem_singleton]
    refine ⟨fun ⟨hpos, _, hsum⟩ ↦ ?_,
      by rintro rfl; exact ⟨fun p hp ↦ by simp_all, List.pairwise_singleton _ _, by simp⟩⟩
    have hother : ∀ p ∈ ps, ∀ j : Q, j ≠ i → p.2 j = 0 := fun p hp j hji ↦ by
      have hp1 := (hpos p hp).1
      have hle : p.1 * p.2 j ≤ (ps.map fun q ↦ q.1 • q.2).sum j := by
        simpa using Quiver.le_sum_of_mem (ps.map fun q ↦ q.1 • q.2) (List.mem_map_of_mem hp) j
      rw [hsum] at hle; have haj : α j = 0 := Pi.single_eq_of_ne hji 1; nlinarith
    have hpi : ∀ p ∈ ps, 1 ≤ p.1 * p.2 i := fun p hp ↦ by
      have hp2i : 1 ≤ p.2 i := by
        by_contra! hlt
        exact (hpos p hp).2 (funext fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp only [Pi.zero_apply]; omega
          · exact hother p hp j hji)
      exact Nat.mul_pos (hpos p hp).1 hp2i
    cases ps with
    | nil => simp only [List.map_nil, List.sum_nil] at hsum; exact False.elim (hα_ne hsum.symm)
    | cons p rest =>
      cases rest with
      | nil =>
        simp only [List.map_singleton, List.sum_singleton] at hsum
        have hsumi := congr_fun hsum i
        simp only [Pi.smul_apply, smul_eq_mul, α, Pi.single_eq_same] at hsumi
        have hp2i_pos : 1 ≤ p.2 i := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hsumi
        have hp1_pos : 1 ≤ p.1 := (hpos p (by simp)).1
        have hp1_eq : p.1 = 1 := by nlinarith
        have hp2i_eq : p.2 i = 1 := by simpa [hp1_eq] using hsumi
        have hp2_eq : p.2 = α := funext fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [α, hp2i_eq]
          · simp [α, Pi.single_eq_of_ne hji, hother p (by simp) j hji]
        exact List.singleton_inj.mpr (Prod.ext hp1_eq hp2_eq)
      | cons q rest' =>
        exfalso; have := hpi p (by simp); have := hpi q (by simp)
        have hsumi := congr_fun hsum i
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          α, Pi.single_eq_same] at hsumi; omega
  have hmod : Quiver.nilpotentModuliStackVol Q α = -Quiver.invQPochhammer 1 := by
    rw [Quiver.nilpotentModuliStackVol_eq_sum, hpart, Finset.sum_singleton,
      Quiver.partitionShift_singleton_one, single_zero_one, one_mul, List.map_singleton,
      List.prod_singleton, hrep]
  rw [Quiver.nilpotentKacLaurent_eq]
  set n₀ : Q →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  have hn₀_eq : n₀ = Finsupp.single i 1 := by
    ext j; by_cases hji : j = i <;> simp [n₀, α, hji]
  have hn₀_ne : n₀ ≠ 0 := by rw [hn₀_eq]; exact Finsupp.single_ne_zero.mpr one_ne_zero
  set G_LS : MvPowerSeries Q (LaurentSeries ℚ) := fun n ↦
    if n = 0 then (1 : LaurentSeries ℚ) else Quiver.nilpotentModuliStackVol Q n
  change (HahnSeries.single 1 1 - 1) *
    (MvPowerSeries.mvPlethysticLogWith LaurentSeries.laurentAdamsOp G_LS).coeff n₀ = 1
  rw [MvPowerSeries.mvPlethysticLogWith_def,
    MvPowerSeries.coeff_mvPlethysticMoebiusTransform_of_ne_zero _ _ hn₀_ne,
    show n₀.support.gcd n₀ = 1 by simp [hn₀_eq], Nat.divisors_one, Finset.sum_singleton]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, div_one,
    LaurentSeries.laurentAdamsOp_one, RingHom.id_apply, MvPowerSeries.divNat_one]
  have hG1 : MvPowerSeries.constantCoeff (G_LS - 1) = 0 := by change G_LS 0 - 1 = 0; simp [G_LS]
  have hdeg : n₀.degree = 1 := by rw [hn₀_eq, Finsupp.degree_single]
  have hlog_coeff :
      ((PowerSeries.log (LaurentSeries ℚ)).subst (G_LS - 1)).coeff n₀ =
        -Quiver.invQPochhammer 1 := by
    rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hG1),
      finsum_eq_sum_of_support_subset (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hc0 : (PowerSeries.log (LaurentSeries ℚ)).coeff 0 = 0 := by simp
      have hc1 : (PowerSeries.log (LaurentSeries ℚ)).coeff 1 = 1 := by simp
      rw [hc0, zero_smul, zero_add, hc1, one_smul, pow_one, map_sub, MvPowerSeries.coeff_one,
        ite_eq_right hn₀_ne, sub_zero]
      have hGLS_n₀ : G_LS.coeff n₀ = Quiver.nilpotentModuliStackVol Q α := by
        have hn₀_coe : (⇑n₀ : Q → ℕ) = α := Finsupp.equivFunOnFinite.apply_symm_apply α
        change (if n₀ = 0 then (1 : LaurentSeries ℚ) else Quiver.nilpotentModuliStackVol Q n₀) = _
        simp [hn₀_ne, hn₀_coe]
      rw [hGLS_n₀, hmod]
    · intro k hk
      simp only [Function.mem_support, ne_eq, Finset.coe_range, Set.mem_Iio] at hk ⊢
      by_contra! hle
      rw [coeff_pow_eq_zero_of_degree_lt hG1 (by omega), smul_zero] at hk; exact hk rfl
  have hmul : (HahnSeries.single (1 : ℤ) (1 : ℚ) - 1) * (-Quiver.invQPochhammer 1) =
      Quiver.invQPochhammer (0 + 1) * (1 - HahnSeries.single (((0 : ℕ) : ℤ) + 1) 1) := by
    simp only [Nat.cast_zero, zero_add]; ring
  rw [hlog_coeff, map_one (algebraMap ℚ (LaurentSeries ℚ)), one_mul, hmul,
    Quiver.invQPochhammer_mul_one_sub 0, Quiver.invQPochhammer_zero]

/-- For any finite quiver `Q` and vertex `i : Q`,
`Quiver.nilpotentKacZeroVal Q (Pi.single i 1) = 1`. -/
theorem nilpotentKacZeroVal_single (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (i : Q) :
    Quiver.nilpotentKacZeroVal Q (Pi.single i 1) = 1 := by
  rw [Quiver.nilpotentKacZeroVal_def, nilpotentKacLaurent_single]; simp

end ExplicitAndBaseCases

end Papers.arxiv_2610_37207
