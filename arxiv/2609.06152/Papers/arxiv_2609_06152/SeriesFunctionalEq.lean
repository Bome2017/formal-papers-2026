module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, "The Levin Method for the
   Summation of One-dimensional and Multidimensional Infinite Series", arXiv:2609.06152,
   https://arxiv.org/abs/2609.06152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Functional Equations for One-Dimensional and Multidimensional Infinite Series

Series tail embeddings, forward differences, Möbius coordinate maps, and functional equations
for 1D, 2D, and $d$-dimensional infinite oscillatory series under standard Lean axioms.
Formalizes Section 3 intro (`\label{Sec3}`, `\label{sumfeq}`--`\label{Svalue2}`), Section 4.2
intro (`\label{sum2feq}`--`\label{S2value2}`), and Section 4.4 intro (`\label{sumdfeq}`--
`\label{FEqud}`, with linear-phase factorization) of David Levin, `arXiv:2609.06152`.
-/

public section

namespace Papers.arxiv_2609_06152

open Filter Finset Function
open Complex (exp I)
open scoped Topology

/-! ## Möbius Coordinate Change Maps -/

/-- The Möbius shift map `T(t) = 1 / (2 - t)`. -/
noncomputable def levinT (t : ℝ) : ℝ := 1 / (2 - t)
/-- Unapplied definitional equation for `levinT`. -/
theorem levinT_def : levinT = fun t ↦ 1 / (2 - t) := by rfl
/-- Pointwise evaluation of `levinT`. -/
@[simp, grind =] theorem levinT_apply (t : ℝ) : levinT t = (2 - t)⁻¹ := by
  rw [levinT_def]; exact one_div _
/-- The upper coordinate map `A(t) = 1 / (1 - t)`. -/
noncomputable def levinA (t : ℝ) : ℝ := 1 / (1 - t)
/-- Unapplied definitional equation for `levinA`. -/
theorem levinA_def : levinA = fun t ↦ 1 / (1 - t) := by rfl
/-- Pointwise evaluation of `levinA`. -/
@[simp, grind =] theorem levinA_apply (t : ℝ) : levinA t = (1 - t)⁻¹ := by
  rw [levinA_def]; exact one_div _
/-- The Möbius coordinate map `B(t) = t / (1 - t)`. -/
noncomputable def levinB (t : ℝ) : ℝ := t / (1 - t)
/-- Unapplied definitional equation for `levinB`. -/
theorem levinB_def : levinB = fun t ↦ t / (1 - t) := by rfl
/-- Pointwise evaluation of `levinB`. -/
@[simp, grind =] theorem levinB_apply (t : ℝ) : levinB t = t / (1 - t) := by rfl
/-- The collocation lattice nodes `t_n = n / (n + 1)` in `[0, 1)`. -/
noncomputable def levinNode (n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) + 1)
/-- Unapplied definitional equation for `levinNode`. -/
theorem levinNode_def : levinNode = fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) := by rfl
/-- Pointwise evaluation of `levinNode`. -/
@[simp, grind =] theorem levinNode_apply (n : ℕ) : levinNode n = (n : ℝ) / ((n : ℝ) + 1) := by rfl
/-- Fixed point of `levinT` at `1`. -/
theorem levinT_one : levinT 1 = 1 := by simp; norm_num
/-- Initial collocation node `levinNode 0 = 0`. -/
theorem levinNode_zero : levinNode 0 = 0 := by simp
/-- `levinT` maps `[0, 1)` into itself. -/
theorem levinT_mapsTo_Ico : Set.MapsTo levinT (Set.Ico 0 1) (Set.Ico 0 1) := by
  intro t ⟨_, h⟩; have h2 : 0 < 2 - t := by linarith
  exact ⟨by rw [levinT_apply]; positivity, by rw [levinT_apply, ← one_div, div_lt_one h2]; linarith⟩
/-- `levinT` maps `[0, 1]` into itself. -/
theorem levinT_mapsTo_Icc : Set.MapsTo levinT (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro t ⟨_, h⟩; have h2 : 0 < 2 - t := by linarith
  exact ⟨by rw [levinT_apply]; positivity, by rw [levinT_apply, ← one_div, div_le_one h2]; linarith⟩
/-- Every node `levinNode n` lies in `[0, 1)`. -/
theorem levinNode_mem_Ico (n : ℕ) : levinNode n ∈ Set.Ico 0 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact ⟨by rw [levinNode_apply]; positivity, by rw [levinNode_apply, div_lt_one hn]; linarith⟩
/-- Successor recurrence `levinNode (n + 1) = levinT (levinNode n)`. -/
theorem levinNode_succ (n : ℕ) : levinNode (n + 1) = levinT (levinNode n) := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hs : 2 - (n : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by field_simp; ring
  rw [levinNode_apply, levinT_apply, levinNode_apply, ← one_div, hs, one_div_div]; push_cast; ring
/-- `levinB` maps `levinNode n` back to `n`. -/
theorem levinB_levinNode (n : ℕ) : levinB (levinNode n) = n := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 1 - (n : ℝ) / ((n : ℝ) + 1) ≠ 0 := sub_ne_zero.mpr (levinNode_mem_Ico n).2.ne'
  rw [levinB_apply, levinNode_apply]; field_simp; ring
/-- `levinA` maps `levinNode n` to `n + 1`. -/
theorem levinA_levinNode (n : ℕ) : levinA (levinNode n) = (n : ℝ) + 1 := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 1 - (n : ℝ) / ((n : ℝ) + 1) ≠ 0 := sub_ne_zero.mpr (levinNode_mem_Ico n).2.ne'
  rw [levinA_apply, levinNode_apply, ← one_div]; field_simp; ring
/-- Relation `levinA t = levinB t + 1` away from `t = 1`. -/
theorem levinA_eq_levinB_add_one {t : ℝ} (ht : t ≠ 1) : levinA t = levinB t + 1 := by
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [levinA_apply, levinB_apply, ← one_div]; field_simp; ring
/-- Closed-form expression for the `n`-th iterate of `levinT` on `t ≤ 1`. -/
theorem levinT_iterate (t : ℝ) (ht : t ≤ 1) (n : ℕ) :
    levinT^[n] t = 1 - (1 - t) / (1 + (n : ℝ) * (1 - t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : 0 ≤ 1 - t := sub_nonneg.mpr ht; have h1 : 1 + (n : ℝ) * (1 - t) ≠ 0 := by positivity
    have h2 : 1 + ((n : ℝ) + 1) * (1 - t) ≠ 0 := by positivity
    have hs : 2 - (1 - (1 - t) / (1 + (n : ℝ) * (1 - t))) =
        (1 + ((n : ℝ) + 1) * (1 - t)) / (1 + (n : ℝ) * (1 - t)) := by field_simp; ring
    rw [iterate_succ_apply', ih, levinT_apply, ← one_div, hs, one_div_div]
    push_cast; field_simp; ring
/-- Distance from `1` under `levinT^[n]` for `t ≤ 1`. -/
theorem one_sub_levinT_iterate (t : ℝ) (ht : t ≤ 1) (n : ℕ) :
    1 - levinT^[n] t = (1 - t) / (1 + (n : ℝ) * (1 - t)) := by rw [levinT_iterate t ht n]; ring
/-- The iterates starting from `0` reproduce the collocation nodes `levinNode n`. -/
theorem levinT_iterate_zero (n : ℕ) : levinT^[n] 0 = levinNode n := by
  have hd : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [levinT_iterate 0 (by norm_num) n, levinNode_apply]; field_simp; ring
/-- For every `t ≤ 1`, the iterates `levinT^[n] t` converge to `1`. -/
theorem tendsto_levinT_iterate (t : ℝ) (ht : t ≤ 1) :
    Tendsto (fun n : ℕ ↦ levinT^[n] t) atTop (𝓝 1) := by
  rcases ht.eq_or_lt with rfl | hlt
  · have hf (n : ℕ) : levinT^[n] 1 = 1 := by
      induction n with | zero => rfl | succ n ih => rw [iterate_succ_apply', ih, levinT_one]
    simpa only [hf] using tendsto_const_nhds
  · have hd : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ) * (1 - t)) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hlt))
    simpa only [sub_zero] using (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hd)).congr
      fun n ↦ (levinT_iterate t ht n).symm
/-- The collocation nodes `levinNode n` converge to `1`. -/
theorem tendsto_levinNode : Tendsto levinNode atTop (𝓝 1) :=
  (tendsto_levinT_iterate 0 (by norm_num)).congr levinT_iterate_zero
/-- `levinA t` diverges to `+∞` as `t → 1⁻`. -/
theorem tendsto_levinA_atTop : Tendsto levinA (𝓝[<] 1) atTop := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid)
      (eventually_mem_nhdsWithin.mono fun _ ht ↦ sub_pos.mpr ht)
  exact (tendsto_inv_nhdsGT_zero.comp hsub).congr fun t ↦ (levinA_apply t).symm
/-- `levinB t` diverges to `+∞` as `t → 1⁻`. -/
theorem tendsto_levinB_atTop : Tendsto levinB (𝓝[<] 1) atTop := by
  refine (tendsto_levinA_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
  rw [levinA_eq_levinB_add_one ht.ne]; ring

/-! ## Private Helpers -/

private theorem exp_neg_I_mul_cancel (x : ℝ) : exp (-(I * (x : ℂ))) * exp (I * (x : ℂ)) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private theorem tendsto_mul_cexp_iff {α : Type*} {l : Filter α} {g : α → ℂ} {r : α → ℝ} :
    Tendsto (fun a ↦ g a * exp (I * (r a : ℂ))) l (𝓝 0) ↔ Tendsto g l (𝓝 0) := by
  have h : (fun a ↦ ‖g a * exp (I * (r a : ℂ))‖) = fun a ↦ ‖g a‖ := funext fun a ↦ by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  rw [tendsto_zero_iff_norm_tendsto_zero, h, ← tendsto_zero_iff_norm_tendsto_zero]

private theorem tendsto_levinNode_Icc : Tendsto levinNode atTop (𝓝[Set.Icc 0 1] 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_levinNode
    (Eventually.of_forall fun n ↦ Set.Ico_subset_Icc_self (levinNode_mem_Ico n))

private theorem tendsto_levinNode_Iic : Tendsto levinNode atTop (𝓝[Set.Iic 1] 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_levinNode
    (Eventually.of_forall fun n ↦ le_of_lt (levinNode_mem_Ico n).2)

private theorem tendsto_fst_atTop {α β : Type*} [Preorder α] [Preorder β] :
    Tendsto (Prod.fst : α × β → α) atTop atTop := by
  rw [← Filter.prod_atTop_atTop_eq]; exact Filter.tendsto_fst

private theorem tendsto_snd_atTop {α β : Type*} [Preorder α] [Preorder β] :
    Tendsto (Prod.snd : α × β → β) atTop atTop := by
  rw [← Filter.prod_atTop_atTop_eq]; exact Filter.tendsto_snd

private theorem tsum_comp_mem_of_disjoint {α β : Type*} (T : α → ℂ) {g : β → α}
    (hginj : Injective g) {s : Finset α} {e : Set ℂ}
    (hs_van : ∀ t : Set α, Disjoint t ↑s → (∑' x : t, T x.1) ∈ e)
    (hdisj : ∀ k : β, g k ∉ s) : (∑' k : β, T (g k)) ∈ e := by
  classical
  let er : β ≃ Set.range g := Equiv.ofInjective g hginj
  rw [show (∑' k : β, T (g k)) = ∑' x : Set.range g, T x.1 by
    simpa only [er, Equiv.ofInjective_apply] using er.tsum_eq (fun x : Set.range g ↦ T x.1)]
  exact hs_van (Set.range g) (Set.disjoint_left.mpr fun _ ⟨k, hk⟩ hm ↦ hdisj k (hk ▸ hm))

private theorem fwdDiff_2D_tsum {T : ℕ × ℕ → ℂ} (hT : Summable T) (n₁ n₂ : ℕ) :
    fwdDiff 1 (fun m₂ ↦ fwdDiff 1 (fun m₁ ↦ ∑' k : ℕ × ℕ, T (m₁ + k.1, m₂ + k.2)) n₁) n₂ =
      T (n₁, n₂) := by
  have hrow : Summable fun k₂ : ℕ ↦ T (n₁, n₂ + k₂) :=
    hT.comp_injective fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; omega
  have hprod (m₁ m₂ : ℕ) : Summable fun k : ℕ × ℕ ↦ T (m₁ + k.1, m₂ + k.2) :=
    hT.comp_injective fun _ _ h ↦ by ext <;> simp only [Prod.mk.injEq] at h <;> omega
  have houter (m₂ : ℕ) : Summable fun k₁ : ℕ ↦ ∑' k₂ : ℕ, T (n₁ + k₁, m₂ + k₂) :=
    (hprod n₁ m₂).prod
  have hΔ₁ (m₂ : ℕ) : fwdDiff 1 (fun m₁ ↦ ∑' k : ℕ × ℕ, T (m₁ + k.1, m₂ + k.2)) n₁ =
      -∑' k₂ : ℕ, T (n₁, m₂ + k₂) := by
    rw [fwdDiff, (hprod (n₁ + 1) m₂).tsum_prod' fun _ ↦ (hprod _ _).prod_factor _,
      (hprod n₁ m₂).tsum_prod' fun _ ↦ (hprod _ _).prod_factor _,
      show (∑' k₁ : ℕ, ∑' k₂ : ℕ, T (n₁ + 1 + k₁, m₂ + k₂)) =
        ∑' k₁ : ℕ, ∑' k₂ : ℕ, T (n₁ + (k₁ + 1), m₂ + k₂) from
        tsum_congr fun k₁ ↦ tsum_congr fun _ ↦ by rw [Nat.add_assoc, Nat.add_comm 1 k₁],
      (houter m₂).tsum_eq_zero_add, add_zero, add_comm (∑' k₂ : ℕ, T (n₁, m₂ + k₂)),
      sub_add_eq_sub_sub, sub_self, zero_sub]
  rw [fwdDiff, hΔ₁ (n₂ + 1), hΔ₁ n₂,
    show (fun k₂ ↦ T (n₁, n₂ + 1 + k₂)) = fun k₂ ↦ T (n₁, n₂ + (k₂ + 1)) from
      funext fun k₂ ↦ by rw [Nat.add_assoc, Nat.add_comm 1 k₂],
    hrow.tsum_eq_zero_add, add_zero, neg_sub_neg, add_sub_cancel_right]

/-! ## 1D Infinite Series Tail & Functional Equation -/

/-- 1D series tail embedding `p(n)` with `p(n) e^{iq(n)} = -∑_{k=n}^∞ f(k) e^{iq(k)}`. -/
noncomputable def seriesTail1D (f : ℝ → ℂ) (q : ℝ → ℝ) (n : ℕ) : ℂ :=
  -exp (-I * (q (n : ℝ) : ℂ)) * ∑' k : ℕ, f ((n : ℝ) + k) * exp (I * (q ((n : ℝ) + k) : ℂ))
/-- Unapplied definitional equation for `seriesTail1D`. -/
theorem seriesTail1D_def (f : ℝ → ℂ) (q : ℝ → ℝ) : seriesTail1D f q = fun n : ℕ ↦
    -exp (-I * (q (n : ℝ) : ℂ)) * ∑' k : ℕ, f ((n : ℝ) + k) * exp (I * (q ((n : ℝ) + k) : ℂ)) :=
  by rfl
/-- Pointwise evaluation of `seriesTail1D`. -/
@[simp, grind =] theorem seriesTail1D_apply (f : ℝ → ℂ) (q : ℝ → ℝ) (n : ℕ) :
    seriesTail1D f q n = -(exp (-(I * (q (n : ℝ) : ℂ))) *
      ∑' k : ℕ, f ((n : ℝ) + k) * exp (I * (q ((n : ℝ) + k) : ℂ))) := by
  rw [seriesTail1D_def]; simp only [neg_mul]
/-- The tail product `p(n) e^{iq(n)}` equals the negated tail series starting at `n`. -/
theorem seriesTail1D_mul_cexp (f : ℝ → ℂ) (q : ℝ → ℝ) (n : ℕ) :
    seriesTail1D f q n * exp (I * (q (n : ℝ) : ℂ)) =
      -∑' k : ℕ, f ((n : ℝ) + k) * exp (I * (q ((n : ℝ) + k) : ℂ)) := by
  rw [seriesTail1D_apply, neg_mul, mul_assoc, mul_comm (∑' k : ℕ, _), ← mul_assoc,
    exp_neg_I_mul_cancel, one_mul]
/-- Forward difference identity `Δ[p(n) e^{iq(n)}] = f(n) e^{iq(n)}`. -/
theorem fwdDiff_seriesTail1D_mul_cexp {f : ℝ → ℂ} {q : ℝ → ℝ}
    (hs : Summable fun k : ℕ ↦ f k * exp (I * (q k : ℂ))) (n : ℕ) :
    fwdDiff 1 (fun m ↦ seriesTail1D f q m * exp (I * (q m : ℂ))) n = f n * exp (I * (q n : ℂ)) := by
  rw [fwdDiff]; simp only [seriesTail1D_mul_cexp]
  let g : ℕ → ℂ := fun k ↦ f k * exp (I * (q k : ℂ))
  rw [show (fun k : ℕ ↦ f ((n : ℝ) + k) * exp (I * (q ((n : ℝ) + k) : ℂ))) =
      fun k ↦ g (k + n) from funext fun k ↦ by simp only [g, Nat.cast_add, add_comm],
    show (fun k : ℕ ↦ f (((n + 1 : ℕ) : ℝ) + k) * exp (I * (q (((n + 1 : ℕ) : ℝ) + k) : ℂ))) =
      fun k ↦ g ((k + 1) + n) from funext fun k ↦ by
        simp only [g, Nat.cast_add, Nat.cast_one]; ring_nf,
    ((summable_nat_add_iff n).mpr hs).tsum_eq_zero_add]
  simp only [zero_add, g]; ring
/-- Partial-sum telescoping identity in terms of `seriesTail1D`. -/
theorem sum_range_eq_seriesTail1D_sub {f : ℝ → ℂ} {q : ℝ → ℝ}
    (hs : Summable fun k : ℕ ↦ f k * exp (I * (q k : ℂ))) (N : ℕ) :
    ∑ n ∈ range N, f n * exp (I * (q n : ℂ)) =
      seriesTail1D f q N * exp (I * (q N : ℂ)) - seriesTail1D f q 0 * exp (I * (q 0 : ℂ)) := by
  rw [sum_congr rfl fun (n : ℕ) _ ↦ by
      simpa only [fwdDiff] using (fwdDiff_seriesTail1D_mul_cexp hs n).symm,
    sum_range_sub (fun n ↦ seriesTail1D f q n * exp (I * (q n : ℂ))) N]; simp
/-- The tail product `p(n) e^{iq(n)}` tends to `0` as `n → ∞` for a summable series. -/
theorem tendsto_seriesTail1D_mul_cexp_zero {f : ℝ → ℂ} {q : ℝ → ℝ}
    (hs : Summable fun k : ℕ ↦ f k * exp (I * (q k : ℂ))) :
    Tendsto (fun n : ℕ ↦ seriesTail1D f q n * exp (I * (q n : ℂ))) atTop (𝓝 0) := by
  have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, f n * exp (I * (q n : ℂ)))
      atTop (𝓝 (∑' n : ℕ, f n * exp (I * (q n : ℂ)))) := hs.hasSum.tendsto_sum_nat
  have h0 := seriesTail1D_mul_cexp f q 0; simp only [Nat.cast_zero, zero_add] at h0
  have hlim := hsum.add (tendsto_const_nhds (x := seriesTail1D f q 0 * exp (I * (q 0 : ℂ))))
  rw [h0, add_neg_cancel] at hlim
  exact hlim.congr fun N ↦ by rw [sum_range_eq_seriesTail1D_sub hs N, h0, sub_add_cancel]
/-- The tail sequence `p(n)` tends to `0` as `n → ∞` for a summable series. -/
theorem tendsto_seriesTail1D_zero {f : ℝ → ℂ} {q : ℝ → ℝ}
    (hs : Summable fun k : ℕ ↦ f k * exp (I * (q k : ℂ))) :
    Tendsto (seriesTail1D f q) atTop (𝓝 0) :=
  tendsto_mul_cexp_iff.mp (tendsto_seriesTail1D_mul_cexp_zero hs)
/-- Exact infinite series value `S = -p(0) e^{iq(0)}` for a summable series. -/
theorem tsum_eq_neg_seriesTail1D_zero {f : ℝ → ℂ} {q : ℝ → ℝ}
    (hs : Summable fun k : ℕ ↦ f k * exp (I * (q k : ℂ))) :
    ∑' n : ℕ, f n * exp (I * (q n : ℂ)) = -seriesTail1D f q 0 * exp (I * (q 0 : ℂ)) := by
  refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ?_
  simpa only [zero_sub, neg_mul] using
    ((tendsto_seriesTail1D_mul_cexp_zero hs).sub
      (tendsto_const_nhds (x := seriesTail1D f q 0 * exp (I * (q 0 : ℂ))))).congr
      fun N ↦ (sum_range_eq_seriesTail1D_sub hs N).symm
/-- Discrete difference equation satisfied by `seriesTail1D`. -/
theorem seriesTail1D_diffeq {f : ℝ → ℂ} {q : ℝ → ℝ}
    (hs : Summable fun k : ℕ ↦ f k * exp (I * (q k : ℂ))) (n : ℕ) :
    seriesTail1D f q (n + 1) - seriesTail1D f q n + seriesTail1D f q (n + 1) *
      ((exp (I * (q ((n + 1 : ℕ) : ℝ) : ℂ)) - exp (I * (q n : ℂ))) / exp (I * (q n : ℂ))) =
      f n := by
  have hfd := fwdDiff_seriesTail1D_mul_cexp hs n; rw [fwdDiff] at hfd
  have hdiv := congrArg (· / exp (I * (q n : ℂ))) hfd
  rw [mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)] at hdiv; rw [← hdiv]; field_simp; ring
/-- Complex phase-difference factor `r(t) = exp(i(q(A(t)) - q(B(t))))`. -/
noncomputable def levinPhaseRatio1D (q : ℝ → ℝ) (t : ℝ) : ℂ :=
  exp (I * ((q (levinA t) : ℂ) - (q (levinB t) : ℂ)))
/-- Unapplied definitional equation for `levinPhaseRatio1D`. -/
theorem levinPhaseRatio1D_def (q : ℝ → ℝ) :
    levinPhaseRatio1D q = fun t ↦ exp (I * ((q (levinA t) : ℂ) - (q (levinB t) : ℂ))) := by rfl
/-- Pointwise evaluation of `levinPhaseRatio1D`. -/
@[simp, grind =] theorem levinPhaseRatio1D_apply (q : ℝ → ℝ) (t : ℝ) :
    levinPhaseRatio1D q t = exp (I * ((q (levinA t) : ℂ) - (q (levinB t) : ℂ))) := by rfl
/-- Evaluation of `levinPhaseRatio1D` at `levinNode n`. -/
theorem levinPhaseRatio1D_levinNode (q : ℝ → ℝ) (n : ℕ) :
    levinPhaseRatio1D q (levinNode n) =
      exp (I * (q ((n + 1 : ℕ) : ℝ) : ℂ)) / exp (I * (q n : ℂ)) := by
  rw [levinPhaseRatio1D_apply, levinA_levinNode, levinB_levinNode]; push_cast
  rw [mul_sub, Complex.exp_sub]
/-- Limit of `levinPhaseRatio1D q t` as `t → 1⁻` when `q(x + 1) - q(x) → θ`. -/
theorem tendsto_levinPhaseRatio1D {q : ℝ → ℝ} {θ : ℝ}
    (hq : Tendsto (fun x : ℝ ↦ q (x + 1) - q x) atTop (𝓝 θ)) :
    Tendsto (levinPhaseRatio1D q) (𝓝[<] 1) (𝓝 (exp (I * (θ : ℂ)))) := by
  have hd : Tendsto (fun t : ℝ ↦ q (levinA t) - q (levinB t)) (𝓝[<] 1) (𝓝 θ) :=
    (hq.comp tendsto_levinB_atTop).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      dsimp only [comp_def]; rw [levinA_eq_levinB_add_one ht.ne]
  have hc : Tendsto (fun t : ℝ ↦ I * (((q (levinA t) - q (levinB t) : ℝ) : ℂ)))
      (𝓝[<] 1) (𝓝 (I * (θ : ℂ))) :=
    tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hd)
  simp only [Complex.ofReal_sub] at hc
  exact (Complex.continuous_exp.continuousAt.tendsto.comp hc).congr fun t ↦
    (levinPhaseRatio1D_apply q t).symm
/-- Rewritten difference equation for `seriesTail1D` in terms of `levinPhaseRatio1D`. -/
theorem seriesTail1D_diffeq_ratio {f : ℝ → ℂ} {q : ℝ → ℝ}
    (hs : Summable fun k : ℕ ↦ f k * exp (I * (q k : ℂ))) (n : ℕ) :
    seriesTail1D f q (n + 1) * levinPhaseRatio1D q (levinNode n) - seriesTail1D f q n =
      f (levinB (levinNode n)) := by
  rw [levinPhaseRatio1D_levinNode, levinB_levinNode]
  have hd := seriesTail1D_diffeq hs n; have hexp : exp (I * (q n : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [← hd]; field_simp; ring
/-- An interpolant of `seriesTail1D` at `levinNode` solves the 1D functional equation at nodes. -/
theorem functionalEq1D_at_nodes {f : ℝ → ℂ} {q : ℝ → ℝ} {u : ℝ → ℂ}
    (hs : Summable fun k : ℕ ↦ f k * exp (I * (q k : ℂ)))
    (hu : ∀ n : ℕ, u (levinNode n) = seriesTail1D f q n) (n : ℕ) :
    u (levinT (levinNode n)) * levinPhaseRatio1D q (levinNode n) - u (levinNode n) =
      f (levinB (levinNode n)) := by
  rw [← levinNode_succ, hu (n + 1), hu n]; exact seriesTail1D_diffeq_ratio hs n
/-- Any continuous extension of the tail embedding to `1` vanishes at `1`. -/
theorem u_one_eq_zero_of_seriesTail1D {f : ℝ → ℂ} {q : ℝ → ℝ} {u : ℝ → ℂ}
    (hs : Summable fun k : ℕ ↦ f k * exp (I * (q k : ℂ)))
    (hu : ∀ n : ℕ, u (levinNode n) = seriesTail1D f q n)
    (hcont : ContinuousWithinAt u (Set.Icc 0 1) 1) : u 1 = 0 :=
  tendsto_nhds_unique (hcont.tendsto.comp tendsto_levinNode_Icc)
    ((tendsto_seriesTail1D_zero hs).congr fun n ↦ (hu n).symm)
/-- Recovery of the 1D infinite sum from `u 0` when `u` interpolates `seriesTail1D`. -/
theorem tsum_eq_neg_u_zero_of_seriesTail1D {f : ℝ → ℂ} {q : ℝ → ℝ} {u : ℝ → ℂ}
    (hs : Summable fun k : ℕ ↦ f k * exp (I * (q k : ℂ)))
    (hu : ∀ n : ℕ, u (levinNode n) = seriesTail1D f q n) :
    ∑' n : ℕ, f n * exp (I * (q n : ℂ)) = -u 0 * exp (I * (q 0 : ℂ)) := by
  rw [show u 0 = seriesTail1D f q 0 by simpa only [levinNode_zero] using hu 0,
    tsum_eq_neg_seriesTail1D_zero hs]
/-- Converse convergence theorem from `u(t_n) → 0`. -/
theorem tendsto_sum_range_of_functionalEq {f : ℝ → ℂ} {q : ℝ → ℝ} {u : ℝ → ℂ}
    (hu_eq : ∀ t ∈ Set.Ico 0 1, u (levinT t) * levinPhaseRatio1D q t - u t = f (levinB t))
    (hu_lim : Tendsto (fun n : ℕ ↦ u (levinNode n)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, f n * exp (I * (q n : ℂ)))
      atTop (𝓝 (-u 0 * exp (I * (q 0 : ℂ)))) := by
  have hs (n : ℕ) : f n * exp (I * (q n : ℂ)) =
      u (levinNode (n + 1)) * exp (I * (q ((n + 1 : ℕ) : ℝ) : ℂ)) -
        u (levinNode n) * exp (I * (q n : ℂ)) := by
    have hn := hu_eq (levinNode n) (levinNode_mem_Ico n)
    rw [← levinNode_succ, levinPhaseRatio1D_levinNode, levinB_levinNode] at hn
    have hm := congrArg (· * exp (I * (q n : ℂ))) hn
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ (Complex.exp_ne_zero _)] at hm; exact hm.symm
  have hsum (N : ℕ) : ∑ n ∈ range N, f n * exp (I * (q n : ℂ)) =
      u (levinNode N) * exp (I * (q N : ℂ)) - u 0 * exp (I * (q 0 : ℂ)) := by
    rw [sum_congr rfl fun (n : ℕ) _ ↦ hs n,
      sum_range_sub (fun n ↦ u (levinNode n) * exp (I * (q n : ℂ))) N]; simp
  have hres := (tendsto_mul_cexp_iff (r := fun N : ℕ ↦ q N).mpr hu_lim).sub
    (tendsto_const_nhds (x := u 0 * exp (I * (q 0 : ℂ))))
  rw [zero_sub, ← neg_mul] at hres; exact hres.congr fun N ↦ (hsum N).symm
/-- Converse convergence theorem assuming left-continuity at `1` with `u 1 = 0`. -/
theorem tendsto_sum_range_of_continuousWithinAt_zero {f : ℝ → ℂ} {q : ℝ → ℝ} {u : ℝ → ℂ}
    (hu_eq : ∀ t ∈ Set.Ico 0 1, u (levinT t) * levinPhaseRatio1D q t - u t = f (levinB t))
    (hu_cont : ContinuousWithinAt u (Set.Iic 1) 1) (hu_one : u 1 = 0) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, f n * exp (I * (q n : ℂ)))
      atTop (𝓝 (-u 0 * exp (I * (q 0 : ℂ)))) :=
  tendsto_sum_range_of_functionalEq hu_eq <| by
    have h := hu_cont.tendsto.comp tendsto_levinNode_Iic; rwa [hu_one] at h
/-- Converse convergence theorem when `u` is left-continuous at `1`, `r(t) → r₁ ≠ 1`, and
`f(B(t)) → 0` as `t → 1⁻`. -/
theorem tendsto_sum_range_of_continuousWithinAt_limit {f : ℝ → ℂ} {q : ℝ → ℝ} {u : ℝ → ℂ}
    {r₁ : ℂ}
    (hu_eq : ∀ t ∈ Set.Ico 0 1, u (levinT t) * levinPhaseRatio1D q t - u t = f (levinB t))
    (hu_cont : ContinuousWithinAt u (Set.Iic 1) 1)
    (hr_lim : Tendsto (levinPhaseRatio1D q) (𝓝[<] 1) (𝓝 r₁)) (hr₁ : r₁ ≠ 1)
    (hf_lim : Tendsto (fun t : ℝ ↦ f (levinB t)) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, f n * exp (I * (q n : ℂ)))
      atTop (𝓝 (-u 0 * exp (I * (q 0 : ℂ)))) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hT : Tendsto levinT (𝓝[<] 1) (𝓝[Set.Iic 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hd : Tendsto (fun t : ℝ ↦ 2 - t) (𝓝[<] 1) (𝓝 1) := by
          simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
            (tendsto_const_nhds (x := (2 : ℝ))).sub hid
        simpa only [inv_one] using (hd.inv₀ one_ne_zero).congr fun t ↦ (levinT_apply t).symm)
      (eventually_mem_nhdsWithin.mono fun t (ht : t < 1) ↦ by
        change levinT t ≤ 1; rw [levinT_apply, ← one_div, div_le_one (by linarith)]; linarith)
  have hL := ((hu_cont.tendsto.comp hT).mul hr_lim).sub
    (hu_cont.tendsto.comp (tendsto_nhdsWithin_mono_left Set.Iio_subset_Iic_self tendsto_id))
  have h0 : Tendsto (fun t : ℝ ↦ u (levinT t) * levinPhaseRatio1D q t - u t) (𝓝[<] 1) (𝓝 0) :=
    hf_lim.congr' <| by
      filter_upwards [hid.eventually (lt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t h0 h1
      exact (hu_eq t ⟨h0.le, h1⟩).symm
  exact tendsto_sum_range_of_continuousWithinAt_zero hu_eq hu_cont
    ((mul_eq_zero.mp (by linear_combination tendsto_nhds_unique hL h0)).resolve_right
      (sub_ne_zero.mpr hr₁))

/-! ## General $d$-Dimensional Series Tail & Hypercube Formula -/

/-- Iterated forward difference operator along a list of coordinate indices. -/
def iteratedFwdDiffList {d : ℕ} : List (Fin d) → ((Fin d → ℕ) → ℂ) → (Fin d → ℕ) → ℂ
  | [], F, n => F n
  | j :: js, F, n => fwdDiff 1 (fun m ↦ iteratedFwdDiffList js F (update n j m)) (n j)
/-- Base evaluation of `iteratedFwdDiffList` at the empty list. -/
@[simp, grind =] theorem iteratedFwdDiffList_nil {d : ℕ} (F : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) :
    iteratedFwdDiffList [] F n = F n := by rfl
/-- Step evaluation of `iteratedFwdDiffList` at `j :: js` via `fwdDiff`. -/
theorem iteratedFwdDiffList_cons_fwdDiff {d : ℕ} (j : Fin d) (js : List (Fin d))
    (F : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) : iteratedFwdDiffList (j :: js) F n =
      fwdDiff 1 (fun m ↦ iteratedFwdDiffList js F (update n j m)) (n j) := by rfl
/-- Expanded step evaluation of `iteratedFwdDiffList` at `j :: js`. -/
@[simp, grind =] theorem iteratedFwdDiffList_cons {d : ℕ} (j : Fin d) (js : List (Fin d))
    (F : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) : iteratedFwdDiffList (j :: js) F n =
      iteratedFwdDiffList js F (update n j (n j + 1)) - iteratedFwdDiffList js F n := by
  rw [iteratedFwdDiffList_cons_fwdDiff, fwdDiff, update_eq_self]
/-- Full $d$-dimensional iterated forward difference `Δ₁ ⋯ Δ_d`. -/
def iteratedFwdDiff (d : ℕ) (F : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) : ℂ :=
  iteratedFwdDiffList (List.finRange d) F n
/-- Unapplied definitional equation for `iteratedFwdDiff`. -/
theorem iteratedFwdDiff_def (d : ℕ) (F : (Fin d → ℕ) → ℂ) :
    iteratedFwdDiff d F = fun n ↦ iteratedFwdDiffList (List.finRange d) F n := by rfl
/-- Pointwise evaluation of `iteratedFwdDiff`. -/
@[simp, grind =] theorem iteratedFwdDiff_apply (d : ℕ) (F : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) :
    iteratedFwdDiff d F n = iteratedFwdDiffList (List.finRange d) F n := by rfl
/-- Scaling by a constant commutes with `iteratedFwdDiffList`. -/
theorem iteratedFwdDiffList_const_mul {d : ℕ} (l : List (Fin d)) (c : ℂ)
    (F : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) :
    iteratedFwdDiffList l (fun m ↦ c * F m) n = c * iteratedFwdDiffList l F n := by
  induction l generalizing n with
  | nil => simp
  | cons j js ih => simp only [iteratedFwdDiffList_cons, ih]; ring

private def coordDiffList {d : ℕ} {α : Type*} (w : Fin d → ℂ) (φ : Fin d → α → α) :
    List (Fin d) → ((Fin d → α) → ℂ) → (Fin d → α) → ℂ
  | [], u, x => u x
  | j :: js, u, x =>
      w j * coordDiffList w φ js u (update x j (φ j (x j))) - coordDiffList w φ js u x

private theorem coordDiffList_eq_sum_powerset {d : ℕ} {α : Type*} (w : Fin d → ℂ)
    (φ : Fin d → α → α) (l : List (Fin d)) (hl : l.Nodup) (u : (Fin d → α) → ℂ) (x : Fin d → α) :
    coordDiffList w φ l u x = ∑ A ∈ l.toFinset.powerset, (-1 : ℂ) ^ (l.length - A.card) *
      (∏ j ∈ A, w j) * u (fun j ↦ if j ∈ A then φ j (x j) else x j) := by
  classical
  induction l generalizing x with
  | nil => simp [coordDiffList]
  | cons j js ih =>
    rw [List.nodup_cons] at hl; have hjj : j ∉ js.toFinset := by simpa using hl.1
    rw [coordDiffList, ih hl.2 (update x j (φ j (x j))), ih hl.2 x, List.toFinset_cons,
      sum_powerset_insert hjj, mul_sum, sub_eq_add_neg, ← sum_neg_distrib, add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun A hA ↦ ?_) (sum_congr rfl fun A hA ↦ ?_)
    · have hle : A.card ≤ js.length := by
        simpa [List.toFinset_card_of_nodup hl.2] using card_le_card (mem_powerset.mp hA)
      rw [List.length_cons, Nat.succ_sub hle, pow_succ']; ring
    · have hjA : j ∉ A := fun h ↦ hjj (mem_powerset.mp hA h)
      have ha : (fun i ↦ if i ∈ A then φ i (update x j (φ j (x j)) i) else
          update x j (φ j (x j)) i) = fun i ↦ if i ∈ insert j A then φ i (x i) else x i := by
        ext i; by_cases hij : i = j <;> simp [hij, hjA]
      rw [card_insert_of_notMem hjA, List.length_cons, Nat.succ_sub_succ, prod_insert hjA, ha]; ring

private theorem coordDiffList_finRange_eq_sum {d : ℕ} {α : Type*} (w : Fin d → ℂ)
    (φ : Fin d → α → α) (u : (Fin d → α) → ℂ) (x : Fin d → α) :
    coordDiffList w φ (List.finRange d) u x = ∑ ε : Fin d → Bool,
      (-1 : ℂ) ^ (d - (univ.filter fun j ↦ ε j).card) * (∏ j : Fin d, if ε j then w j else 1) *
        u (fun j ↦ if ε j then φ j (x j) else x j) := by
  classical
  rw [coordDiffList_eq_sum_powerset w φ (List.finRange d) (List.nodup_finRange d) u x,
    show (List.finRange d).toFinset = univ by ext j; simp, powerset_univ, List.length_finRange]
  let e : (Fin d → Bool) ≃ Finset (Fin d) :=
    ⟨fun ε ↦ univ.filter fun j ↦ ε j = true, fun A j ↦ decide (j ∈ A),
      fun ε ↦ by ext j; simp, fun A ↦ by ext j; simp⟩
  refine (Fintype.sum_equiv e _ _ fun ε ↦ ?_).symm
  rw [show (∏ j ∈ e ε, w j) = ∏ j : Fin d, if ε j then w j else 1 by simp [e, prod_filter],
    show (fun j ↦ if ε j = true then φ j (x j) else x j) =
      fun j ↦ if j ∈ e ε then φ j (x j) else x j by ext j; simp [e]]; rfl

/-- Hypercube expansion `Δ₁ ⋯ Δ_d F(n) = ∑_{ε ∈ {0,1}^d} (-1)^{d - |ε|} F(n + ε)`. -/
theorem iteratedFwdDiff_eq_sum {d : ℕ} (F : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) :
    iteratedFwdDiff d F n = ∑ ε : Fin d → Bool,
      (-1 : ℂ) ^ (d - (univ.filter fun j ↦ ε j).card) * F (fun j ↦ n j + if ε j then 1 else 0) := by
  have hc : ∀ (l : List (Fin d)) (m : Fin d → ℕ),
      iteratedFwdDiffList l F m = coordDiffList (fun _ ↦ 1) (fun _ k ↦ k + 1) l F m := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons j js ih => intro m; rw [iteratedFwdDiffList_cons, coordDiffList, one_mul, ih, ih]
  rw [iteratedFwdDiff_apply, hc, coordDiffList_finRange_eq_sum]
  refine sum_congr rfl fun ε _ ↦ ?_
  rw [prod_eq_one fun j _ ↦ by cases ε j <;> rfl, mul_one,
    show (fun j ↦ if ε j then n j + 1 else n j) = fun j ↦ n j + if ε j then 1 else 0 by
      ext j; cases ε j <;> simp]

/-- General $d$-dimensional series tail embedding `p(n)`. -/
noncomputable def seriesTailMulti (d : ℕ) (f : (Fin d → ℝ) → ℂ) (q : (Fin d → ℝ) → ℝ)
    (n : Fin d → ℕ) : ℂ :=
  (-1 : ℂ) ^ d * exp (-I * (q (fun j ↦ (n j : ℝ)) : ℂ)) *
    ∑' k : Fin d → ℕ, f (fun j ↦ (n j : ℝ) + k j) * exp (I * (q (fun j ↦ (n j : ℝ) + k j) : ℂ))
/-- Unapplied definitional equation for `seriesTailMulti`. -/
theorem seriesTailMulti_def (d : ℕ) (f : (Fin d → ℝ) → ℂ) (q : (Fin d → ℝ) → ℝ) :
    seriesTailMulti d f q = fun n ↦ (-1 : ℂ) ^ d * exp (-I * (q (fun j ↦ (n j : ℝ)) : ℂ)) *
      ∑' k : Fin d → ℕ, f (fun j ↦ (n j : ℝ) + k j) *
        exp (I * (q (fun j ↦ (n j : ℝ) + k j) : ℂ)) := by rfl
/-- Pointwise evaluation of `seriesTailMulti`. -/
@[simp, grind =] theorem seriesTailMulti_apply (d : ℕ) (f : (Fin d → ℝ) → ℂ)
    (q : (Fin d → ℝ) → ℝ) (n : Fin d → ℕ) :
    seriesTailMulti d f q n = (-1 : ℂ) ^ d * exp (-(I * (q (fun j ↦ (n j : ℝ)) : ℂ))) *
      ∑' k : Fin d → ℕ, f (fun j ↦ (n j : ℝ) + k j) *
        exp (I * (q (fun j ↦ (n j : ℝ) + k j) : ℂ)) := by
  rw [seriesTailMulti_def]; simp only [neg_mul]
/-- The $d$-dimensional tail product `p(n) e^{iq(n)}`. -/
theorem seriesTailMulti_mul_cexp (d : ℕ) (f : (Fin d → ℝ) → ℂ) (q : (Fin d → ℝ) → ℝ)
    (n : Fin d → ℕ) :
    seriesTailMulti d f q n * exp (I * (q (fun j ↦ (n j : ℝ)) : ℂ)) =
      (-1 : ℂ) ^ d * ∑' k : Fin d → ℕ, f (fun j ↦ (n j : ℝ) + k j) *
        exp (I * (q (fun j ↦ (n j : ℝ) + k j) : ℂ)) := by
  rw [seriesTailMulti_apply, mul_assoc, mul_assoc, mul_comm (∑' k : Fin d → ℕ, _),
    ← mul_assoc _ _ (∑' k : Fin d → ℕ, _), exp_neg_I_mul_cancel, one_mul]

private noncomputable def tailSlice {d : ℕ} (T : (Fin d → ℕ) → ℂ) (S : Finset (Fin d))
    (n : Fin d → ℕ) : ℂ :=
  ∑' k : {k : Fin d → ℕ // ∀ i ∉ S, k i = 0}, T (n + k.1)

private theorem fwdDiff_tailSlice {d : ℕ} {T : (Fin d → ℕ) → ℂ} (hT : Summable T)
    {S : Finset (Fin d)} {j : Fin d} (hj : j ∈ S) (n : Fin d → ℕ) :
    fwdDiff 1 (fun m ↦ tailSlice T S (update n j m)) (n j) = -tailSlice T (S.erase j) n := by
  classical
  let A := {k : Fin d → ℕ // ∀ i ∉ S, k i = 0}
  let B := {k : Fin d → ℕ // ∀ i ∉ S.erase j, k i = 0}
  let e : ℕ × B ≃ A :=
    { toFun := fun ⟨m, k⟩ ↦ ⟨update k.1 j m, fun i hi ↦ by
        rw [update_of_ne (fun h ↦ hi (by subst h; exact hj))]
        exact k.2 i fun hm ↦ hi (erase_subset _ _ hm)⟩
      invFun := fun k ↦ (k.1 j, ⟨update k.1 j 0, fun i hi ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · rw [update_of_ne hij]; exact k.2 i fun hm ↦ hi (mem_erase.mpr ⟨hij, hm⟩)⟩)
      left_inv := fun ⟨m, k⟩ ↦ Prod.ext (by simp) (Subtype.ext (funext fun i ↦ by
        by_cases hij : i = j
        · subst hij; dsimp only; rw [update_self]; exact (k.2 i (notMem_erase i S)).symm
        · simp [hij]))
      right_inv := fun k ↦ Subtype.ext (funext fun i ↦ by by_cases hij : i = j <;> simp [hij]) }
  have hupd (m r : ℕ) (k : B) : update n j m + (e (r, k)).1 = update n j (m + r) + k.1 := by
    ext i; by_cases hij : i = j
    · subst hij; simp [e, k.2 i (notMem_erase i S)]
    · simp [e, hij]
  have hps (m : ℕ) : Summable fun p : ℕ × B ↦ T (update n j m + (e p).1) :=
    hT.comp_injective fun _ _ hp ↦ e.injective <| Subtype.ext <| funext fun i ↦
      Nat.add_left_cancel (congrFun hp i)
  have hsplit (m : ℕ) :
      tailSlice T S (update n j m) = ∑' r : ℕ, ∑' k : B, T (update n j (m + r) + k.1) := by
    rw [tailSlice, ← e.tsum_eq, (hps m).tsum_prod' fun r ↦ (hps m).prod_factor r]
    exact tsum_congr fun r ↦ tsum_congr fun k ↦ congrArg T (hupd m r k)
  have ho : Summable fun r : ℕ ↦ ∑' k : B, T (update n j (n j + r) + k.1) := by
    simpa only [← hupd (n j) _ _] using (hps (n j)).prod
  rw [fwdDiff, hsplit (n j + 1), hsplit (n j),
    show (fun r : ℕ ↦ ∑' k : B, T (update n j (n j + 1 + r) + k.1)) =
      fun r : ℕ ↦ ∑' k : B, T (update n j (n j + (r + 1)) + k.1) by ext r; ring_nf,
    ho.tsum_eq_zero_add,
    show ∑' k : B, T (update n j (n j + 0) + k.1) = tailSlice T (S.erase j) n by
      dsimp only [tailSlice, B]; simp only [add_zero, update_eq_self]]
  ring

private theorem iteratedFwdDiffList_tailSlice {d : ℕ} {T : (Fin d → ℕ) → ℂ} (hT : Summable T)
    (l : List (Fin d)) (hl : l.Nodup) (S : Finset (Fin d)) (hsub : l.toFinset ⊆ S) (n : Fin d → ℕ) :
    iteratedFwdDiffList l (tailSlice T S) n =
      (-1 : ℂ) ^ l.length * tailSlice T (S \ l.toFinset) n := by
  classical
  induction l generalizing n with
  | nil => simp
  | cons j js ih =>
    rw [List.nodup_cons] at hl
    have hj_mem : j ∈ S \ js.toFinset := mem_sdiff.mpr ⟨hsub (by simp), by simp [hl.1]⟩
    have hjs_sub : js.toFinset ⊆ S := fun x hx ↦ hsub (by simp [hx])
    rw [iteratedFwdDiffList_cons, ih hl.2 hjs_sub, ih hl.2 hjs_sub, ← mul_sub]
    have h := fwdDiff_tailSlice hT hj_mem n; rw [fwdDiff, update_eq_self] at h
    have hsd : (S \ js.toFinset).erase j = S \ (j :: js).toFinset := by
      ext i; simp only [Finset.mem_erase, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert]
      tauto
    rw [hsd] at h; rw [h, List.length_cons, pow_succ']; ring

/-- Higher-dimensional forward difference identity `Δ₁ ⋯ Δ_d [p(n) e^{iq(n)}] = f(n) e^{iq(n)}`. -/
theorem iteratedFwdDiff_seriesTailMulti_mul_cexp {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    {q : (Fin d → ℝ) → ℝ}
    (hs : Summable fun k : Fin d → ℕ ↦
      f (fun j ↦ (k j : ℝ)) * exp (I * (q (fun j ↦ (k j : ℝ)) : ℂ))) (n : Fin d → ℕ) :
    iteratedFwdDiff d
      (fun m ↦ seriesTailMulti d f q m * exp (I * (q (fun j ↦ (m j : ℝ)) : ℂ))) n =
      f (fun j ↦ (n j : ℝ)) * exp (I * (q (fun j ↦ (n j : ℝ)) : ℂ)) := by
  let T : (Fin d → ℕ) → ℂ := fun k ↦ f (fun j ↦ (k j : ℝ)) * exp (I * (q (fun j ↦ (k j : ℝ)) : ℂ))
  let eU : (Fin d → ℕ) ≃ {k : Fin d → ℕ // ∀ i ∉ (univ : Finset (Fin d)), k i = 0} :=
    ⟨fun k ↦ ⟨k, fun _ hi ↦ False.elim (hi (mem_univ _))⟩, fun k ↦ k.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hu : (fun m ↦ seriesTailMulti d f q m * exp (I * (q (fun j ↦ (m j : ℝ)) : ℂ))) =
      fun m ↦ (-1 : ℂ) ^ d * tailSlice T univ m := funext fun m ↦ by
    rw [seriesTailMulti_mul_cexp, tailSlice, ← eU.tsum_eq]
    congr 1; exact tsum_congr fun k ↦ by simp [eU, T, Nat.cast_add]
  let eE : Unit ≃ {k : Fin d → ℕ // ∀ i ∉ (∅ : Finset (Fin d)), k i = 0} :=
    ⟨fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩, fun _ ↦ (), fun _ ↦ rfl,
      fun k ↦ Subtype.ext <| funext fun i ↦ (k.2 i (notMem_empty i)).symm⟩
  have hz : tailSlice T ∅ n = T n := by
    rw [tailSlice, ← eE.tsum_eq, tsum_fintype, Fintype.sum_unique]; simp [eE]
  rw [iteratedFwdDiff_apply, hu, iteratedFwdDiffList_const_mul,
    iteratedFwdDiffList_tailSlice hs (List.finRange d) (List.nodup_finRange d) univ
      (fun _ _ ↦ mem_univ _) n, show univ \ (List.finRange d).toFinset = ∅ by ext i; simp,
    List.length_finRange, hz, ← mul_assoc, ← mul_pow]
  simp [T]

/-- Recovery of the $d$-dimensional infinite sum `S = (-1)^d p(0) e^{iq(0)}` for a summable
series. -/
theorem tsum_eq_seriesTailMulti_zero {d : ℕ} {f : (Fin d → ℝ) → ℂ} {q : (Fin d → ℝ) → ℝ}
    (hs : Summable fun k : Fin d → ℕ ↦
      f (fun j ↦ (k j : ℝ)) * exp (I * (q (fun j ↦ (k j : ℝ)) : ℂ))) :
    ∑' k : Fin d → ℕ, f (fun j ↦ (k j : ℝ)) * exp (I * (q (fun j ↦ (k j : ℝ)) : ℂ)) =
      (-1 : ℂ) ^ d * seriesTailMulti d f q 0 * exp (I * (q 0 : ℂ)) := by
  have h0 := seriesTailMulti_mul_cexp d f q 0
  have hz : (fun j : Fin d ↦ (((0 : Fin d → ℕ) j : ℝ))) = 0 := by ext j; simp
  have hza (k : Fin d → ℕ) : (fun j : Fin d ↦ (((0 : Fin d → ℕ) j : ℝ) + k j)) =
      fun j ↦ (k j : ℝ) := by ext j; simp
  simp only [hz, hza] at h0
  refine hs.hasSum.tsum_eq.trans ?_
  calc ∑' k : Fin d → ℕ, f (fun j ↦ (k j : ℝ)) * exp (I * (q (fun j ↦ (k j : ℝ)) : ℂ))
      = (-1 : ℂ) ^ d * ((-1 : ℂ) ^ d * ∑' k : Fin d → ℕ,
          f (fun j ↦ (k j : ℝ)) * exp (I * (q (fun j ↦ (k j : ℝ)) : ℂ))) := by
        rw [← mul_assoc, ← mul_pow]; simp
    _ = (-1 : ℂ) ^ d * seriesTailMulti d f q 0 * exp (I * (q 0 : ℂ)) := by rw [← h0]; ring

/-- Vanishing of `seriesTailMulti` along any coordinate axis `m → ∞`. -/
theorem tendsto_seriesTailMulti_coord_zero {d : ℕ} {f : (Fin d → ℝ) → ℂ} {q : (Fin d → ℝ) → ℝ}
    (hs : Summable fun k : Fin d → ℕ ↦
      f (fun j ↦ (k j : ℝ)) * exp (I * (q (fun j ↦ (k j : ℝ)) : ℂ)))
    (n : Fin d → ℕ) (j : Fin d) :
    Tendsto (fun m : ℕ ↦ seriesTailMulti d f q (update n j m)) atTop (𝓝 0) := by
  classical
  let T : (Fin d → ℕ) → ℂ := fun k ↦ f (fun j ↦ (k j : ℝ)) * exp (I * (q (fun j ↦ (k j : ℝ)) : ℂ))
  have hsum : Tendsto (fun m : ℕ ↦ ∑' k : Fin d → ℕ,
      f (fun i ↦ (update n j m i : ℝ) + k i) *
        exp (I * (q (fun i ↦ (update n j m i : ℝ) + k i) : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_iff_eventually]; intro p hp; obtain ⟨s, hs_van⟩ := hs.tsum_vanishing hp
    refine eventually_atTop.mpr ⟨s.sup (fun x ↦ x j) + 1, fun m hm ↦ ?_⟩
    let g : (Fin d → ℕ) → (Fin d → ℕ) := fun k ↦ update n j m + k
    rw [show (∑' k : Fin d → ℕ, f (fun i ↦ (update n j m i : ℝ) + k i) *
        exp (I * (q (fun i ↦ (update n j m i : ℝ) + k i) : ℂ))) = ∑' k : Fin d → ℕ, T (g k) from
      tsum_congr fun k ↦ by simp [T, g, Nat.cast_add]]
    refine tsum_comp_mem_of_disjoint T (g := g)
      (fun _ _ h ↦ funext fun i ↦ Nat.add_left_cancel (congrFun h i)) hs_van fun k hmem ↦ ?_
    have hle := Finset.le_sup (f := fun x : Fin d → ℕ ↦ x j) hmem
    have hc : g k j = m + k j := by simp [g]
    omega
  have hprod : Tendsto (fun m : ℕ ↦ seriesTailMulti d f q (update n j m) *
      exp (I * (q (fun i ↦ (update n j m i : ℝ)) : ℂ))) atTop (𝓝 0) := by
    rw [show (fun m : ℕ ↦ seriesTailMulti d f q (update n j m) *
        exp (I * (q (fun i ↦ (update n j m i : ℝ)) : ℂ))) =
        fun m ↦ (-1 : ℂ) ^ d * ∑' k : Fin d → ℕ, f (fun i ↦ (update n j m i : ℝ) + k i) *
          exp (I * (q (fun i ↦ (update n j m i : ℝ) + k i) : ℂ)) from
      funext fun m ↦ seriesTailMulti_mul_cexp d f q (update n j m)]
    simpa only [mul_zero] using (tendsto_const_nhds (x := (-1 : ℂ) ^ d)).mul hsum
  exact tendsto_mul_cexp_iff.mp hprod

/-! ## Vector Coordinate Maps & Hadamard Functional Equation -/

/-- Componentwise Möbius shift map `T(s)`. -/
noncomputable def levinTVec {d : ℕ} (s : Fin d → ℝ) : Fin d → ℝ := fun j ↦ levinT (s j)
/-- Unapplied definitional equation for `levinTVec`. -/
theorem levinTVec_def {d : ℕ} :
    (levinTVec : (Fin d → ℝ) → (Fin d → ℝ)) = fun s j ↦ levinT (s j) := by rfl
/-- Pointwise evaluation of `levinTVec`. -/
@[simp, grind =] theorem levinTVec_apply {d : ℕ} (s : Fin d → ℝ) (j : Fin d) :
    levinTVec s j = levinT (s j) := by rfl
/-- Componentwise upper coordinate map `A(s)`. -/
noncomputable def levinAVec {d : ℕ} (s : Fin d → ℝ) : Fin d → ℝ := fun j ↦ levinA (s j)
/-- Unapplied definitional equation for `levinAVec`. -/
theorem levinAVec_def {d : ℕ} :
    (levinAVec : (Fin d → ℝ) → (Fin d → ℝ)) = fun s j ↦ levinA (s j) := by rfl
/-- Pointwise evaluation of `levinAVec`. -/
@[simp, grind =] theorem levinAVec_apply {d : ℕ} (s : Fin d → ℝ) (j : Fin d) :
    levinAVec s j = levinA (s j) := by rfl
/-- Componentwise Möbius coordinate map `B(s)`. -/
noncomputable def levinBVec {d : ℕ} (s : Fin d → ℝ) : Fin d → ℝ := fun j ↦ levinB (s j)
/-- Unapplied definitional equation for `levinBVec`. -/
theorem levinBVec_def {d : ℕ} :
    (levinBVec : (Fin d → ℝ) → (Fin d → ℝ)) = fun s j ↦ levinB (s j) := by rfl
/-- Pointwise evaluation of `levinBVec`. -/
@[simp, grind =] theorem levinBVec_apply {d : ℕ} (s : Fin d → ℝ) (j : Fin d) :
    levinBVec s j = levinB (s j) := by rfl
/-- Collocation lattice vector `t_n = (n₁/(n₁ + 1), ..., n_d/(n_d + 1))`. -/
noncomputable def levinNodeVec {d : ℕ} (n : Fin d → ℕ) : Fin d → ℝ := fun j ↦ levinNode (n j)
/-- Unapplied definitional equation for `levinNodeVec`. -/
theorem levinNodeVec_def {d : ℕ} :
    (levinNodeVec : (Fin d → ℕ) → (Fin d → ℝ)) = fun n j ↦ levinNode (n j) := by rfl
/-- Pointwise evaluation of `levinNodeVec`. -/
@[simp, grind =] theorem levinNodeVec_apply {d : ℕ} (n : Fin d → ℕ) (j : Fin d) :
    levinNodeVec n j = levinNode (n j) := by rfl
/-- Hadamard convex selection `(1 - ε) ⊙ s + ε ⊙ T(s)` for `ε : Fin d → Bool`. -/
noncomputable def levinHadamardArg {d : ℕ} (ε : Fin d → Bool) (s : Fin d → ℝ) : Fin d → ℝ :=
  (1 - fun j ↦ if ε j then (1 : ℝ) else 0) * s + (fun j ↦ if ε j then (1 : ℝ) else 0) * levinTVec s
/-- Unapplied definitional equation for `levinHadamardArg`. -/
theorem levinHadamardArg_def {d : ℕ} (ε : Fin d → Bool) :
    levinHadamardArg ε = fun s ↦ (1 - fun j ↦ if ε j then (1 : ℝ) else 0) * s +
      (fun j ↦ if ε j then (1 : ℝ) else 0) * levinTVec s := by rfl
/-- Componentwise evaluation of `levinHadamardArg`. -/
@[simp, grind =] theorem levinHadamardArg_apply {d : ℕ} (ε : Fin d → Bool) (s : Fin d → ℝ)
    (j : Fin d) : levinHadamardArg ε s j = if ε j then levinT (s j) else s j := by
  rw [levinHadamardArg_def]; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
    levinTVec_apply]; cases ε j <;> simp
/-- Hadamard phase selection `(1 - ε) ⊙ B(s) + ε ⊙ A(s)` for `ε : Fin d → Bool`. -/
noncomputable def levinPhaseArg {d : ℕ} (ε : Fin d → Bool) (s : Fin d → ℝ) : Fin d → ℝ :=
  (1 - fun j ↦ if ε j then (1 : ℝ) else 0) * levinBVec s +
    (fun j ↦ if ε j then (1 : ℝ) else 0) * levinAVec s
/-- Unapplied definitional equation for `levinPhaseArg`. -/
theorem levinPhaseArg_def {d : ℕ} (ε : Fin d → Bool) :
    levinPhaseArg ε = fun s ↦ (1 - fun j ↦ if ε j then (1 : ℝ) else 0) * levinBVec s +
      (fun j ↦ if ε j then (1 : ℝ) else 0) * levinAVec s := by rfl
/-- Componentwise evaluation of `levinPhaseArg`. -/
@[simp, grind =] theorem levinPhaseArg_apply {d : ℕ} (ε : Fin d → Bool) (s : Fin d → ℝ)
    (j : Fin d) : levinPhaseArg ε s j = if ε j then levinA (s j) else levinB (s j) := by
  rw [levinPhaseArg_def]; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
    levinBVec_apply, levinAVec_apply]; cases ε j <;> simp
/-- The left-hand side of the $d$-dimensional Hadamard functional equation. -/
noncomputable def levinMultiLHS (d : ℕ) (q : (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℂ)
    (s : Fin d → ℝ) : ℂ :=
  ∑ ε : Fin d → Bool, (-1 : ℂ) ^ (d - (univ.filter fun j ↦ ε j).card) *
    u (levinHadamardArg ε s) *
    (exp (I * (q (levinPhaseArg ε s) : ℂ)) / exp (I * (q (levinBVec s) : ℂ)))
/-- Unapplied definitional equation for `levinMultiLHS`. -/
theorem levinMultiLHS_def (d : ℕ) (q : (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℂ) :
    levinMultiLHS d q u = fun s ↦ ∑ ε : Fin d → Bool,
      (-1 : ℂ) ^ (d - (univ.filter fun j ↦ ε j).card) * u (levinHadamardArg ε s) *
        (exp (I * (q (levinPhaseArg ε s) : ℂ)) / exp (I * (q (levinBVec s) : ℂ))) := by rfl
/-- Pointwise evaluation of `levinMultiLHS`. -/
@[simp, grind =] theorem levinMultiLHS_apply (d : ℕ) (q : (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℂ)
    (s : Fin d → ℝ) :
    levinMultiLHS d q u s = ∑ ε : Fin d → Bool,
      (-1 : ℂ) ^ (d - (univ.filter fun j ↦ ε j).card) * u (levinHadamardArg ε s) *
        (exp (I * (q (levinPhaseArg ε s) : ℂ)) / exp (I * (q (levinBVec s) : ℂ))) := by rfl
/-- Any function interpolating `seriesTailMulti` at `levinNodeVec n` satisfies the
$d$-dimensional functional equation at all nodes. -/
theorem levinMultiLHS_at_nodes {d : ℕ} {f : (Fin d → ℝ) → ℂ} {q : (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℂ}
    (hs : Summable fun k : Fin d → ℕ ↦
      f (fun j ↦ (k j : ℝ)) * exp (I * (q (fun j ↦ (k j : ℝ)) : ℂ)))
    (hu : ∀ n : Fin d → ℕ, u (levinNodeVec n) = seriesTailMulti d f q n) (n : Fin d → ℕ) :
    levinMultiLHS d q u (levinNodeVec n) = f (levinBVec (levinNodeVec n)) := by
  have hB : levinBVec (levinNodeVec n) = fun j ↦ (n j : ℝ) := by
    ext j; simp only [levinBVec_apply, levinNodeVec_apply, levinB_levinNode]
  have hH (ε : Fin d → Bool) :
      levinHadamardArg ε (levinNodeVec n) = levinNodeVec (fun j ↦ n j + if ε j then 1 else 0) := by
    ext j; simp only [levinHadamardArg_apply, levinNodeVec_apply]
    cases ε j <;> [simp; (simp only [ite_true]; rw [← levinNode_succ])]
  have hP (ε : Fin d → Bool) :
      levinPhaseArg ε (levinNodeVec n) = fun j ↦ ((n j + if ε j then 1 else 0 : ℕ) : ℝ) := by
    ext j; simp only [levinPhaseArg_apply, levinNodeVec_apply, levinA_levinNode, levinB_levinNode]
    cases ε j <;> simp
  rw [levinMultiLHS_apply, hB]
  let P : (Fin d → ℕ) → ℂ :=
    fun m ↦ seriesTailMulti d f q m * exp (I * (q (fun j ↦ (m j : ℝ)) : ℂ))
  have hsum :
      ∑ ε : Fin d → Bool, (-1 : ℂ) ^ (d - (univ.filter fun j ↦ ε j).card) *
          u (levinHadamardArg ε (levinNodeVec n)) *
          (exp (I * (q (levinPhaseArg ε (levinNodeVec n)) : ℂ)) /
            exp (I * (q (fun j ↦ (n j : ℝ)) : ℂ))) =
        (∑ ε : Fin d → Bool, (-1 : ℂ) ^ (d - (univ.filter fun j ↦ ε j).card) *
          P (fun j ↦ n j + if ε j then 1 else 0)) / exp (I * (q (fun j ↦ (n j : ℝ)) : ℂ)) := by
    rw [sum_div]; refine sum_congr rfl fun ε _ ↦ ?_; rw [hH ε, hP ε, hu]; dsimp only [P]; ring
  rw [hsum, ← iteratedFwdDiff_eq_sum P n, iteratedFwdDiff_seriesTailMulti_mul_cexp hs n]
  exact mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)
/-- Recovery of the $d$-dimensional infinite sum from `u 0` when `u` interpolates
`seriesTailMulti`. -/
theorem tsum_eq_u_zero_of_seriesTailMulti {d : ℕ} {f : (Fin d → ℝ) → ℂ} {q : (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℂ}
    (hs : Summable fun k : Fin d → ℕ ↦
      f (fun j ↦ (k j : ℝ)) * exp (I * (q (fun j ↦ (k j : ℝ)) : ℂ)))
    (hu : ∀ n : Fin d → ℕ, u (levinNodeVec n) = seriesTailMulti d f q n) :
    ∑' k : Fin d → ℕ, f (fun j ↦ (k j : ℝ)) * exp (I * (q (fun j ↦ (k j : ℝ)) : ℂ)) =
      (-1 : ℂ) ^ d * u 0 * exp (I * (q 0 : ℂ)) := by
  have hnode0 : levinNodeVec (0 : Fin d → ℕ) = 0 := by ext j; simp
  have hu0 : u 0 = seriesTailMulti d f q 0 := by simpa only [hnode0] using hu 0
  rw [hu0, tsum_eq_seriesTailMulti_zero hs]

/-! ## Linear-Phase Operator Factorization -/

/-- Coordinate difference operator `z_j u(s[j ↦ T(s_j)]) - u(s)` in the linear-phase case. -/
noncomputable def levinLinearStep (d : ℕ) (z : Fin d → ℂ) (j : Fin d) (u : (Fin d → ℝ) → ℂ)
    (s : Fin d → ℝ) : ℂ :=
  z j * u (update s j (levinT (s j))) - u s
/-- Unapplied definitional equation for `levinLinearStep`. -/
theorem levinLinearStep_def (d : ℕ) (z : Fin d → ℂ) (j : Fin d) (u : (Fin d → ℝ) → ℂ) :
    levinLinearStep d z j u = fun s ↦ z j * u (update s j (levinT (s j))) - u s := by rfl
/-- Pointwise evaluation of `levinLinearStep`. -/
@[simp, grind =] theorem levinLinearStep_apply (d : ℕ) (z : Fin d → ℂ) (j : Fin d)
    (u : (Fin d → ℝ) → ℂ) (s : Fin d → ℝ) :
    levinLinearStep d z j u s = z j * u (update s j (levinT (s j))) - u s := by rfl
/-- Coordinate difference operators `levinLinearStep` commute for distinct coordinates. -/
theorem levinLinearStep_comm (d : ℕ) (z : Fin d → ℂ) {i j : Fin d} (hij : i ≠ j)
    (u : (Fin d → ℝ) → ℂ) (s : Fin d → ℝ) :
    levinLinearStep d z i (levinLinearStep d z j u) s =
      levinLinearStep d z j (levinLinearStep d z i u) s := by
  simp only [levinLinearStep_apply]
  rw [update_of_ne hij.symm, update_of_ne hij, update_comm hij]; ring
/-- Expansion of the folded linear-phase operator into a Hadamard sum over `{0, 1}^d`. -/
theorem foldr_levinLinearStep_eq_sum (d : ℕ) (z : Fin d → ℂ) (u : (Fin d → ℝ) → ℂ)
    (s : Fin d → ℝ) :
    (List.finRange d).foldr (levinLinearStep d z) u s = ∑ ε : Fin d → Bool,
      (-1 : ℂ) ^ (d - (univ.filter fun j ↦ ε j).card) *
        (∏ j : Fin d, if ε j then z j else 1) * u (levinHadamardArg ε s) := by
  have hc : ∀ (l : List (Fin d)) (x : Fin d → ℝ),
      l.foldr (levinLinearStep d z) u x = coordDiffList z (fun _ ↦ levinT) l u x := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons j js ih => intro x; rw [List.foldr_cons, levinLinearStep_apply, coordDiffList, ih, ih]
  rw [hc, coordDiffList_finRange_eq_sum]
  refine sum_congr rfl fun ε _ ↦ ?_
  rw [show (fun j ↦ if ε j then levinT (s j) else s j) = levinHadamardArg ε s by ext j; simp]
/-- Factorization of `levinMultiLHS` for linear phase `q(x) = ∑ j, θ_j x_j` away from the
singular faces `s_j = 1`. -/
theorem levinMultiLHS_linearPhase (d : ℕ) (θ : Fin d → ℝ) (u : (Fin d → ℝ) → ℂ)
    {s : Fin d → ℝ} (hs : ∀ j : Fin d, s j ≠ 1) :
    levinMultiLHS d (fun x ↦ ∑ j : Fin d, θ j * x j) u s =
      (List.finRange d).foldr (levinLinearStep d (fun j ↦ exp (I * (θ j : ℂ)))) u s := by
  rw [levinMultiLHS_apply, foldr_levinLinearStep_eq_sum]
  refine sum_congr rfl fun ε _ ↦ ?_
  have hp : exp (I * ((∑ j : Fin d, θ j * levinPhaseArg ε s j : ℝ) : ℂ)) /
        exp (I * ((∑ j : Fin d, θ j * levinBVec s j : ℝ) : ℂ)) =
      ∏ j : Fin d, if ε j then exp (I * (θ j : ℂ)) else 1 := by
    rw [← Complex.exp_sub]
    have hd : I * ((∑ j : Fin d, θ j * levinPhaseArg ε s j : ℝ) : ℂ) -
        I * ((∑ j : Fin d, θ j * levinBVec s j : ℝ) : ℂ) =
        ∑ j : Fin d, if ε j then I * (θ j : ℂ) else 0 := by
      push_cast; rw [← mul_sub, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_; rw [levinPhaseArg_apply, levinBVec_apply]
      cases ε j
      · simp
      · have hAB : (levinA (s j) : ℂ) - (levinB (s j) : ℂ) = 1 := by
          exact_mod_cast (by rw [levinA_eq_levinB_add_one (hs j)]; ring :
            levinA (s j) - levinB (s j) = 1)
        simp only [ite_true]; linear_combination I * (θ j : ℂ) * hAB
    rw [hd, Complex.exp_sum]; exact prod_congr rfl fun j _ ↦ by cases ε j <;> simp
  rw [hp]; ring

/-! ## 2D Infinite Double Series Tail & Functional Equation -/

/-- Two-dimensional series tail embedding `p(n₁, n₂)`. -/
noncomputable def seriesTail2D (f : ℝ × ℝ → ℂ) (q : ℝ × ℝ → ℝ) (n₁ n₂ : ℕ) : ℂ :=
  exp (-I * (q ((n₁ : ℝ), (n₂ : ℝ)) : ℂ)) * ∑' k : ℕ × ℕ,
    f ((n₁ : ℝ) + k.1, (n₂ : ℝ) + k.2) * exp (I * (q ((n₁ : ℝ) + k.1, (n₂ : ℝ) + k.2) : ℂ))
/-- Unapplied definitional equation for `seriesTail2D`. -/
theorem seriesTail2D_def (f : ℝ × ℝ → ℂ) (q : ℝ × ℝ → ℝ) : seriesTail2D f q = fun n₁ n₂ : ℕ ↦
    exp (-I * (q ((n₁ : ℝ), (n₂ : ℝ)) : ℂ)) * ∑' k : ℕ × ℕ,
      f ((n₁ : ℝ) + k.1, (n₂ : ℝ) + k.2) * exp (I * (q ((n₁ : ℝ) + k.1, (n₂ : ℝ) + k.2) : ℂ)) :=
  by rfl
/-- Pointwise evaluation of `seriesTail2D`. -/
@[simp, grind =] theorem seriesTail2D_apply (f : ℝ × ℝ → ℂ) (q : ℝ × ℝ → ℝ) (n₁ n₂ : ℕ) :
    seriesTail2D f q n₁ n₂ = exp (-(I * (q ((n₁ : ℝ), (n₂ : ℝ)) : ℂ))) * ∑' k : ℕ × ℕ,
      f ((n₁ : ℝ) + k.1, (n₂ : ℝ) + k.2) * exp (I * (q ((n₁ : ℝ) + k.1, (n₂ : ℝ) + k.2) : ℂ)) := by
  rw [seriesTail2D_def]; simp only [neg_mul]
/-- The 2D tail product `p(n₁, n₂) e^{iq(n₁, n₂)}` equals the tail double sum. -/
theorem seriesTail2D_mul_cexp (f : ℝ × ℝ → ℂ) (q : ℝ × ℝ → ℝ) (n₁ n₂ : ℕ) :
    seriesTail2D f q n₁ n₂ * exp (I * (q ((n₁ : ℝ), (n₂ : ℝ)) : ℂ)) = ∑' k : ℕ × ℕ,
      f ((n₁ : ℝ) + k.1, (n₂ : ℝ) + k.2) * exp (I * (q ((n₁ : ℝ) + k.1, (n₂ : ℝ) + k.2) : ℂ)) := by
  rw [seriesTail2D_apply, mul_assoc, mul_comm (∑' k : ℕ × ℕ, _), ← mul_assoc,
    exp_neg_I_mul_cancel, one_mul]
/-- Mixed forward difference `Δ₂ Δ₁ [p(n₁, n₂) e^{iq(n₁, n₂)}] = f(n₁, n₂) e^{iq(n₁, n₂)}`. -/
theorem fwdDiff_2D_seriesTail2D {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ}
    (hs : Summable fun k : ℕ × ℕ ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ))) (n₁ n₂ : ℕ) :
    fwdDiff 1 (fun m₂ ↦ fwdDiff 1 (fun m₁ ↦
      seriesTail2D f q m₁ m₂ * exp (I * (q (m₁, m₂) : ℂ))) n₁) n₂ =
      f (n₁, n₂) * exp (I * (q (n₁, n₂) : ℂ)) := by
  let T : ℕ × ℕ → ℂ := fun k ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ))
  have h1 (m₂ : ℕ) : (fun m₁ ↦ seriesTail2D f q m₁ m₂ * exp (I * (q (m₁, m₂) : ℂ))) =
      fun m₁ ↦ ∑' k : ℕ × ℕ, T (m₁ + k.1, m₂ + k.2) := funext fun m₁ ↦ by
    rw [seriesTail2D_mul_cexp]; exact tsum_congr fun k ↦ by simp [T, Nat.cast_add]
  simp_rw [h1]; exact fwdDiff_2D_tsum hs n₁ n₂
/-- Four-term expansion of the 2D mixed forward difference identity. -/
theorem seriesTail2D_four_term {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ}
    (hs : Summable fun k : ℕ × ℕ ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ))) (n₁ n₂ : ℕ) :
    seriesTail2D f q (n₁ + 1) (n₂ + 1) * exp (I * (q ((n₁ + 1 : ℕ), (n₂ + 1 : ℕ)) : ℂ)) -
      seriesTail2D f q (n₁ + 1) n₂ * exp (I * (q ((n₁ + 1 : ℕ), n₂) : ℂ)) -
      seriesTail2D f q n₁ (n₂ + 1) * exp (I * (q (n₁, (n₂ + 1 : ℕ)) : ℂ)) +
      seriesTail2D f q n₁ n₂ * exp (I * (q (n₁, n₂) : ℂ)) =
      f (n₁, n₂) * exp (I * (q (n₁, n₂) : ℂ)) := by
  have h := fwdDiff_2D_seriesTail2D hs n₁ n₂; simp only [fwdDiff] at h; linear_combination h
/-- Rectangular partial-sum telescoping identity `c_{M,N} - c_{M,0} - c_{0,N} + c_{0,0}`. -/
theorem sum_range_2D_eq_seriesTail2D {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ}
    (hs : Summable fun k : ℕ × ℕ ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ))) (M N : ℕ) :
    ∑ n₁ ∈ range M, ∑ n₂ ∈ range N, f (n₁, n₂) * exp (I * (q (n₁, n₂) : ℂ)) =
      seriesTail2D f q M N * exp (I * (q (M, N) : ℂ)) -
        seriesTail2D f q M 0 * exp (I * (q (M, 0) : ℂ)) -
        seriesTail2D f q 0 N * exp (I * (q (0, N) : ℂ)) +
        seriesTail2D f q 0 0 * exp (I * (q (0, 0) : ℂ)) := by
  let P : ℕ → ℕ → ℂ := fun m₁ m₂ ↦ seriesTail2D f q m₁ m₂ * exp (I * (q (m₁, m₂) : ℂ))
  have hin (n₁ : ℕ) : ∑ n₂ ∈ range N, f (n₁, n₂) * exp (I * (q (n₁, n₂) : ℂ)) =
      (P (n₁ + 1) N - P n₁ N) - (P (n₁ + 1) 0 - P n₁ 0) := by
    rw [sum_congr rfl fun (n₂ : ℕ) _ ↦ show f (n₁, n₂) * exp (I * (q (n₁, n₂) : ℂ)) =
        (P (n₁ + 1) (n₂ + 1) - P n₁ (n₂ + 1)) - (P (n₁ + 1) n₂ - P n₁ n₂) from by
        have h4 := seriesTail2D_four_term hs n₁ n₂; dsimp only [P]; linear_combination -h4,
      sum_range_sub (fun m₂ ↦ P (n₁ + 1) m₂ - P n₁ m₂) N]
  rw [sum_congr rfl fun (n₁ : ℕ) _ ↦ hin n₁, sum_sub_distrib,
    sum_range_sub (fun m₁ ↦ P m₁ N) M, sum_range_sub (fun m₁ ↦ P m₁ 0) M]
  dsimp only [P]; simp only [Nat.cast_zero]; ring
/-- Uniform vanishing of `p(m, n) e^{iq(m, n)}` whenever `max m n → ∞`. -/
theorem seriesTail2D_mul_cexp_vanishing {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ}
    (hs : Summable fun k : ℕ × ℕ ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ)))
    {e : Set ℂ} (he : e ∈ 𝓝 (0 : ℂ)) :
    ∃ K : ℕ, ∀ m n : ℕ, K ≤ m ∨ K ≤ n →
      seriesTail2D f q m n * exp (I * (q (m, n) : ℂ)) ∈ e := by
  classical
  let T : ℕ × ℕ → ℂ := fun k ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ))
  obtain ⟨s, hs_van⟩ := hs.tsum_vanishing he
  refine ⟨s.sup (fun x ↦ max x.1 x.2) + 1, fun m n hmn ↦ ?_⟩
  let g : ℕ × ℕ → ℕ × ℕ := fun k ↦ (m + k.1, n + k.2)
  rw [show seriesTail2D f q m n * exp (I * (q (m, n) : ℂ)) = ∑' k : ℕ × ℕ, T (g k) from by
    rw [seriesTail2D_mul_cexp]; exact tsum_congr fun k ↦ by simp [T, g, Nat.cast_add]]
  refine tsum_comp_mem_of_disjoint T (g := g)
    (fun _ _ h ↦ by ext <;> simp only [g, Prod.mk.injEq] at h <;> omega) hs_van fun k hm ↦ ?_
  have hle := Finset.le_sup (f := fun x : ℕ × ℕ ↦ max x.1 x.2) hm; dsimp only [g] at hle
  rcases hmn with h | h <;> [have := le_trans (le_max_left _ _) hle;
    have := le_trans (le_max_right _ _) hle] <;> omega
/-- Boundary limit `c_{∞,∞} = 0` for the 2D tail product. -/
theorem tendsto_seriesTail2D_mul_cexp_atTop_prod {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ}
    (hs : Summable fun k : ℕ × ℕ ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ))) :
    Tendsto (fun mn : ℕ × ℕ ↦ seriesTail2D f q mn.1 mn.2 * exp (I * (q (mn.1, mn.2) : ℂ)))
      atTop (𝓝 0) :=
  tendsto_iff_eventually.mpr fun _ hp ↦ let ⟨K, hK⟩ := seriesTail2D_mul_cexp_vanishing hs hp
    eventually_atTop.mpr ⟨(K, K), fun mn h ↦ hK mn.1 mn.2 (Or.inl h.1)⟩
/-- Boundary limit `c_{∞,0} = 0` for the 2D tail product. -/
theorem tendsto_seriesTail2D_mul_cexp_left {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ}
    (hs : Summable fun k : ℕ × ℕ ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ))) :
    Tendsto (fun m : ℕ ↦ seriesTail2D f q m 0 * exp (I * (q (m, 0) : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_iff_eventually]; intro p hp; obtain ⟨K, hK⟩ := seriesTail2D_mul_cexp_vanishing hs hp
  exact eventually_atTop.mpr ⟨K, fun m hm ↦ by
    have h := hK m 0 (Or.inl hm); simp only [Nat.cast_zero] at h; exact h⟩
/-- Boundary limit `c_{0,∞} = 0` for the 2D tail product. -/
theorem tendsto_seriesTail2D_mul_cexp_right {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ}
    (hs : Summable fun k : ℕ × ℕ ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ))) :
    Tendsto (fun n : ℕ ↦ seriesTail2D f q 0 n * exp (I * (q (0, n) : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_iff_eventually]; intro p hp; obtain ⟨K, hK⟩ := seriesTail2D_mul_cexp_vanishing hs hp
  exact eventually_atTop.mpr ⟨K, fun n hn ↦ by
    have h := hK 0 n (Or.inr hn); simp only [Nat.cast_zero] at h; exact h⟩
/-- Exact 2D double-series sum recovery `S = p(0, 0) e^{iq(0, 0)}` for a summable series. -/
theorem tsum_eq_seriesTail2D_zero {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ}
    (hs : Summable fun k : ℕ × ℕ ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ))) :
    ∑' k : ℕ × ℕ, f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ)) =
      seriesTail2D f q 0 0 * exp (I * (q (0, 0) : ℂ)) :=
  hs.hasSum.tsum_eq.trans (by simpa only [Nat.cast_zero, zero_add] using
    (seriesTail2D_mul_cexp f q 0 0).symm)
/-- Rectangular partial sums converge to `p(0, 0) e^{iq(0, 0)}`. -/
theorem tendsto_rect_sum_2D {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ}
    (hs : Summable fun k : ℕ × ℕ ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ))) :
    Tendsto (fun MN : ℕ × ℕ ↦ ∑ n₁ ∈ range MN.1, ∑ n₂ ∈ range MN.2,
      f (n₁, n₂) * exp (I * (q (n₁, n₂) : ℂ)))
      atTop (𝓝 (seriesTail2D f q 0 0 * exp (I * (q (0, 0) : ℂ)))) := by
  have hc := (((tendsto_seriesTail2D_mul_cexp_atTop_prod hs).sub
    ((tendsto_seriesTail2D_mul_cexp_left hs).comp tendsto_fst_atTop)).sub
    ((tendsto_seriesTail2D_mul_cexp_right hs).comp tendsto_snd_atTop)).add
    (tendsto_const_nhds (x := seriesTail2D f q 0 0 * exp (I * (q (0, 0) : ℂ))))
  simp only [sub_zero, zero_add] at hc
  exact hc.congr fun MN ↦ (sum_range_2D_eq_seriesTail2D hs MN.1 MN.2).symm
/-- The left-hand side of the two-dimensional functional equation. -/
noncomputable def levin2DLHS (q : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℂ) (s t : ℝ) : ℂ :=
  u (levinT s, levinT t) *
    (exp (I * (q (levinA s, levinA t) : ℂ)) / exp (I * (q (levinB s, levinB t) : ℂ))) -
  u (levinT s, t) *
    (exp (I * (q (levinA s, levinB t) : ℂ)) / exp (I * (q (levinB s, levinB t) : ℂ))) -
  u (s, levinT t) *
    (exp (I * (q (levinB s, levinA t) : ℂ)) / exp (I * (q (levinB s, levinB t) : ℂ))) + u (s, t)
/-- Unapplied definitional equation for `levin2DLHS`. -/
theorem levin2DLHS_def (q : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℂ) : levin2DLHS q u = fun s t ↦
    u (levinT s, levinT t) *
      (exp (I * (q (levinA s, levinA t) : ℂ)) / exp (I * (q (levinB s, levinB t) : ℂ))) -
    u (levinT s, t) *
      (exp (I * (q (levinA s, levinB t) : ℂ)) / exp (I * (q (levinB s, levinB t) : ℂ))) -
    u (s, levinT t) *
      (exp (I * (q (levinB s, levinA t) : ℂ)) / exp (I * (q (levinB s, levinB t) : ℂ))) +
    u (s, t) := by rfl
/-- Pointwise evaluation of `levin2DLHS`. -/
@[simp, grind =] theorem levin2DLHS_apply (q : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℂ) (s t : ℝ) :
    levin2DLHS q u s t =
      u (levinT s, levinT t) *
        (exp (I * (q (levinA s, levinA t) : ℂ)) / exp (I * (q (levinB s, levinB t) : ℂ))) -
      u (levinT s, t) *
        (exp (I * (q (levinA s, levinB t) : ℂ)) / exp (I * (q (levinB s, levinB t) : ℂ))) -
      u (s, levinT t) *
        (exp (I * (q (levinB s, levinA t) : ℂ)) / exp (I * (q (levinB s, levinB t) : ℂ))) +
      u (s, t) := by rfl
/-- A function interpolating `seriesTail2D` at `(levinNode n₁, levinNode n₂)` satisfies the
2D functional equation at all collocation nodes. -/
theorem levin2DLHS_at_nodes {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    (hs : Summable fun k : ℕ × ℕ ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ)))
    (hu : ∀ n₁ n₂ : ℕ, u (levinNode n₁, levinNode n₂) = seriesTail2D f q n₁ n₂) (n₁ n₂ : ℕ) :
    levin2DLHS q u (levinNode n₁) (levinNode n₂) =
      f (levinB (levinNode n₁), levinB (levinNode n₂)) := by
  rw [levin2DLHS_apply, levinB_levinNode, levinB_levinNode, levinA_levinNode, levinA_levinNode,
    ← levinNode_succ, ← levinNode_succ, hu (n₁ + 1) (n₂ + 1), hu (n₁ + 1) n₂,
    hu n₁ (n₂ + 1), hu n₁ n₂]
  have hd := congrArg (· / exp (I * (q (n₁, n₂) : ℂ))) (seriesTail2D_four_term hs n₁ n₂)
  rw [mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)] at hd; rw [← hd]; push_cast; field_simp
/-- Boundary values `u (1, 1) = 0`, `u (1, 0) = 0`, `u (0, 1) = 0` for any continuous extension
of `seriesTail2D` to `[0, 1]^2`. -/
theorem seriesTail2D_boundary_zero_of_continuousWithinAt {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ → ℂ}
    (hs : Summable fun k : ℕ × ℕ ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ)))
    (hu : ∀ n₁ n₂ : ℕ, u (levinNode n₁, levinNode n₂) = seriesTail2D f q n₁ n₂)
    (hc11 : ContinuousWithinAt u (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (1, 1))
    (hc10 : ContinuousWithinAt u (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (1, 0))
    (hc01 : ContinuousWithinAt u (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (0, 1)) :
    u (1, 1) = 0 ∧ u (1, 0) = 0 ∧ u (0, 1) = 0 := by
  have hIcc (n : ℕ) : levinNode n ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ico_subset_Icc_self (levinNode_mem_Ico n)
  have h11 : Tendsto (fun mn : ℕ × ℕ ↦ (levinNode mn.1, levinNode mn.2)) atTop
      (𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] (1, 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_levinNode.comp tendsto_fst_atTop).prodMk_nhds
        (tendsto_levinNode.comp tendsto_snd_atTop))
      (Eventually.of_forall fun mn ↦ ⟨hIcc mn.1, hIcc mn.2⟩)
  have h10 : Tendsto (fun m : ℕ ↦ (levinNode m, (0 : ℝ))) atTop
      (𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] (1, 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_levinNode.prodMk_nhds tendsto_const_nhds)
      (Eventually.of_forall fun m ↦ ⟨hIcc m, le_rfl, zero_le_one⟩)
  have h01 : Tendsto (fun n : ℕ ↦ ((0 : ℝ), levinNode n)) atTop
      (𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] (0, 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.prodMk_nhds tendsto_levinNode)
      (Eventually.of_forall fun n ↦ ⟨⟨le_rfl, zero_le_one⟩, hIcc n⟩)
  refine ⟨tendsto_nhds_unique (hc11.tendsto.comp h11)
      ((tendsto_mul_cexp_iff.mp (tendsto_seriesTail2D_mul_cexp_atTop_prod hs)).congr
        fun mn ↦ (hu mn.1 mn.2).symm),
    tendsto_nhds_unique (hc10.tendsto.comp h10)
      ((tendsto_mul_cexp_iff.mp (tendsto_seriesTail2D_mul_cexp_left hs)).congr
        fun m ↦ by dsimp only [comp_def]; rw [← hu m 0, levinNode_zero]),
    tendsto_nhds_unique (hc01.tendsto.comp h01)
      ((tendsto_mul_cexp_iff.mp (tendsto_seriesTail2D_mul_cexp_right hs)).congr
        fun n ↦ by dsimp only [comp_def]; rw [← hu 0 n, levinNode_zero])⟩
/-- Recovery of the 2D double sum from `u (0, 0)` when `u` interpolates `seriesTail2D`. -/
theorem tsum_eq_u_zero_of_seriesTail2D {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    (hs : Summable fun k : ℕ × ℕ ↦ f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ)))
    (hu : ∀ n₁ n₂ : ℕ, u (levinNode n₁, levinNode n₂) = seriesTail2D f q n₁ n₂) :
    ∑' k : ℕ × ℕ, f (k.1, k.2) * exp (I * (q (k.1, k.2) : ℂ)) =
      u (0, 0) * exp (I * (q (0, 0) : ℂ)) := by
  rw [show u (0, 0) = seriesTail2D f q 0 0 by simpa only [levinNode_zero] using hu 0 0,
    tsum_eq_seriesTail2D_zero hs]
/-- Two-dimensional linear-phase factorization `L₁(L₂ u) = levin2DLHS q u` away from `{1}`. -/
theorem levin2DLHS_linearPhase (θ₁ θ₂ : ℝ) (u : ℝ × ℝ → ℂ) {s t : ℝ} (hs : s ≠ 1) (ht : t ≠ 1) :
    let L₁ : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ) := fun v p ↦ exp (I * (θ₁ : ℂ)) * v (levinT p.1, p.2) - v p
    let L₂ : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ) := fun v p ↦ exp (I * (θ₂ : ℂ)) * v (p.1, levinT p.2) - v p
    L₁ (L₂ u) (s, t) = levin2DLHS (fun x ↦ θ₁ * x.1 + θ₂ * x.2) u s t := by
  dsimp only; rw [levin2DLHS_apply]
  have hAB {x : ℝ} (hx : x ≠ 1) : (levinA x : ℂ) - (levinB x : ℂ) = 1 := by
    exact_mod_cast (by rw [levinA_eq_levinB_add_one hx]; ring : levinA x - levinB x = 1)
  have hr (a b c d u v : ℝ) (h1 : (a : ℂ) - c = u) (h2 : (b : ℂ) - d = v) :
      exp (I * ((θ₁ * a + θ₂ * b : ℝ) : ℂ)) / exp (I * ((θ₁ * c + θ₂ * d : ℝ) : ℂ)) =
        exp (I * (θ₁ * u : ℂ)) * exp (I * (θ₂ * v : ℂ)) := by
    rw [← Complex.exp_sub, ← Complex.exp_add]; congr 1; push_cast
    linear_combination I * (θ₁ : ℂ) * h1 + I * (θ₂ : ℂ) * h2
  rw [hr _ _ _ _ 1 1 (hAB hs) (hAB ht), hr _ _ _ _ 1 0 (hAB hs) (sub_self _),
    hr _ _ _ _ 0 1 (sub_self _) (hAB ht)]
  simp; ring

end Papers.arxiv_2609_06152
