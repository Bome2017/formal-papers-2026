module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14499.Unweighted

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Tightness of the Unweighted Analysis (Appendix B)

Formalizes the asymptotic tightness family from Appendix B (`app:unweighted-tightness`,
`main.tex:1255-1306`) of Rajiv Raman, Siddhartha Sarkar, and Jatin Yadav, "Hitting Axis-Parallel
Segments with Weighted Points" (`arXiv:2605.14499`).

## Main definitions

- `gridTightnessInstance`: the `k² × k²` grid instance with all length-`k` horizontal and
  vertical segments.

## Main results

- `opt1D_lengthK_unselected_eq`: exact 1D hitting-set cost of length-`k` unselected intervals.
- `gridTightnessInstance_opt_and_lpOpt`: `OPT = LP = k³`, attained by `x_p = 1 / k`.
- `gridTightnessInstance_phase2_bounds`: exact Phase I cost `k³` and Eq. `eq:tight` bounds.
- `gridTightnessInstance_phase2_tendsto`: `𝔼[cost(Phase II)] / OPT → 1 / (e - 1)` as `k → ∞`.
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set Filter Topology

/-! ### 3. Asymptotic Tightness of the Unweighted Analysis (Appendix B) -/

/-- Exact 1D hitting-set cost of all length-`k` unselected intervals on `Fin (k * k)`: equals
`∑_{a=1}^k #{r : maximal unselected run of length ≥ a*k starts at r}` (`main.tex:1289-1292`). -/
theorem opt1D_lengthK_unselected_eq {k : ℕ} (hk : 1 ≤ k) (sel : Fin (k * k) → Bool) :
    let n := k * k
    let segs : Finset (Fin n × Fin n) :=
      (Finset.univ.filter fun b : Fin n =>
        ∃ hbk : b.val + k ≤ n,
          ∀ d : ℕ, (hd : d < k) → sel ⟨b.val + d, by omega⟩ = false).image
        fun b => (b, ⟨min (b.val + k - 1) (n - 1), by
          have := b.isLt; omega⟩)
    opt1D segs (fun _ => 1) =
      ((∑ a ∈ Finset.Icc 1 k,
        (Finset.univ.filter fun r : Fin n =>
          ∃ hrn : r.val + a * k ≤ n,
            (∀ hpos : 0 < r.val, sel ⟨r.val - 1, by omega⟩ = true) ∧
            (∀ d : ℕ, (hd : d < a * k) → sel ⟨r.val + d, by omega⟩ = false)).card : ℕ) : ℝ) := by
  classical
  intro n segs
  let startEvt (a : ℕ) (r : Fin n) : Prop :=
    ∃ hrn : r.val + a * k ≤ n,
      (∀ hpos : 0 < r.val, sel ⟨r.val - 1, by omega⟩ = true) ∧
      (∀ d : ℕ, (hd : d < a * k) → sel ⟨r.val + d, by omega⟩ = false)
  let pairs : Finset (ℕ × Fin n) :=
    (Finset.Icc 1 k ×ˢ (Finset.univ : Finset (Fin n))).filter fun p => startEvt p.1 p.2
  have hpairs_card : pairs.card = ∑ a ∈ Finset.Icc 1 k,
      (Finset.univ.filter fun r : Fin n => startEvt a r).card := by
    rw [Finset.card_eq_sum_ones]
    simp only [pairs, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hvalid : ∀ s ∈ segs, s.1 ≤ s.2 := by
    intro s hs
    simp only [segs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨b, ⟨hbk, -⟩, rfl⟩ := hs
    simp only [Fin.le_iff_val_le_val]; omega
  refine le_antisymm ?_ ?_
  · let Q : Finset (Fin n) := pairs.image fun p =>
      ⟨min (p.2.val + p.1 * k - 1) (n - 1), by have := p.2.isLt; omega⟩
    have hhit : Is1DHittingSet segs Q := by
      rw [is1DHittingSet_iff]
      intro s hs
      simp only [segs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨b, ⟨hbk, hbun⟩, rfl⟩ := hs
      let before : Finset (Fin n) := Finset.univ.filter fun u => u < b ∧ sel u = true
      let rval : ℕ := if h : before.Nonempty then (before.max' h).val + 1 else 0
      have hr_le : rval ≤ b.val := by
        dsimp only [rval]; split_ifs with h
        · have hm := (Finset.mem_filter.mp (Finset.max'_mem before h)).2.1
          exact Fin.lt_def.mp hm
        · exact Nat.zero_le _
      have hr_lt : rval < n := lt_of_le_of_lt hr_le b.isLt
      let r : Fin n := ⟨rval, hr_lt⟩
      have hr_prev : ∀ hpos : 0 < r.val, sel ⟨r.val - 1, by omega⟩ = true := by
        intro hpos
        dsimp only [r, rval] at hpos ⊢
        split_ifs at hpos ⊢ with h
        · have hm := (Finset.mem_filter.mp (Finset.max'_mem before h)).2.2
          simpa using hm
        · omega
      have hrun_un : ∀ j : ℕ, r.val ≤ j → j < b.val + k →
          (hj : j < n) → sel ⟨j, hj⟩ = false := by
        intro j hrj hjb hj
        by_cases hjb0 : j < b.val
        · by_contra hne
          have hjt : sel ⟨j, hj⟩ = true := Bool.eq_true_of_not_eq_false hne
          have hj_mem : (⟨j, hj⟩ : Fin n) ∈ before :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hjb0, hjt⟩
          have hne_b : before.Nonempty := ⟨⟨j, hj⟩, hj_mem⟩
          have hle_max := Fin.le_iff_val_le_val.mp (Finset.le_max' before ⟨j, hj⟩ hj_mem)
          dsimp only at hle_max
          dsimp only [r, rval] at hrj
          rw [dite_eq_left hne_b] at hrj
          omega
        · have hd : j - b.val < k := by omega
          have hEq : (⟨j, hj⟩ : Fin n) = ⟨b.val + (j - b.val), by omega⟩ := by
            ext; dsimp only; omega
          rw [hEq]; exact hbun (j - b.val) hd
      let a : ℕ := (b.val - r.val) / k + 1
      have ha_pos : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le _)
      have hdiv_le : (b.val - r.val) / k * k ≤ b.val - r.val := Nat.div_mul_le_self _ k
      have hlt_div : b.val - r.val < a * k := by
        dsimp only [a]; rw [Nat.add_mul, one_mul]
        have := Nat.lt_div_mul_add (a := b.val - r.val) (b := k) (by omega : 0 < k)
        omega
      have ha_end : r.val + a * k ≤ b.val + k := by
        have hr_le' : r.val ≤ b.val := hr_le
        dsimp only [a]; rw [Nat.add_mul, one_mul]; omega
      have ha_n : r.val + a * k ≤ n := le_trans ha_end hbk
      have ha_le_k : a ≤ k := by
        have h1 : a * k ≤ k * k := by dsimp only [n] at ha_n; omega
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
      have hp_mem : (a, r) ∈ pairs := by
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_univ, and_true]
        refine ⟨⟨ha_pos, ha_le_k⟩, ⟨ha_n, hr_prev, fun d hd => ?_⟩⟩
        exact hrun_un (r.val + d) (by omega) (by omega) (by omega)
      let q : Fin n := ⟨min (r.val + a * k - 1) (n - 1), by have := r.isLt; omega⟩
      refine ⟨q, Finset.mem_image.mpr ⟨(a, r), hp_mem, rfl⟩, ?_, ?_⟩
      · simp only [q, Fin.le_iff_val_le_val]; omega
      · simp only [q, Fin.le_iff_val_le_val]; omega
    have hopt := opt1D_le_of_is1DHittingSet (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hhit
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hopt
    have hcard_le : Q.card ≤ pairs.card := Finset.card_image_le
    rw [hpairs_card] at hcard_le
    exact hopt.trans (by exact_mod_cast hcard_le)
  · obtain ⟨Q, hQ, hQval⟩ := exists_opt1D segs (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hvalid
    rw [← hQval, Finset.sum_const, nsmul_eq_mul, mul_one, ← hpairs_card]
    have hpick : ∀ p ∈ pairs, ∃ q ∈ Q,
        p.2.val + (p.1 - 1) * k ≤ q.val ∧ q.val ≤ p.2.val + p.1 * k - 1 := by
      intro ⟨a, r⟩ hp
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_univ, and_true] at hp
      obtain ⟨⟨ha1, _⟩, ⟨han, _, hrun⟩⟩ := hp
      let b : Fin n := ⟨r.val + (a - 1) * k, by
        have : (a - 1) * k + k = a * k := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega⟩
      have hb_mem : (b, ⟨min (b.val + k - 1) (n - 1), by have := b.isLt; omega⟩) ∈ segs := by
        simp only [segs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨b, ⟨?_, fun d hd => ?_⟩, rfl⟩
        · have : (a - 1) * k + k = a * k := by rw [← Nat.succ_mul]; congr 1; omega
          dsimp only [b]; omega
        · have hEq : (⟨b.val + d, by
              have : (a - 1) * k + k = a * k := by rw [← Nat.succ_mul]; congr 1; omega
              dsimp only [b]; omega⟩ : Fin n) =
              ⟨r.val + ((a - 1) * k + d), by
                have : (a - 1) * k + k = a * k := by rw [← Nat.succ_mul]; congr 1; omega
                omega⟩ := by ext; dsimp only [b]; omega
          rw [hEq]
          exact hrun ((a - 1) * k + d) (by
            have : (a - 1) * k + k = a * k := by rw [← Nat.succ_mul]; congr 1; omega
            omega)
      obtain ⟨q, hqQ, h1, h2⟩ := (is1DHittingSet_iff segs Q).mp hQ _ hb_mem
      have ha_mul : (a - 1) * k + k = a * k := by rw [← Nat.succ_mul]; congr 1; omega
      have h1' : r.val + (a - 1) * k ≤ q.val := Fin.le_iff_val_le_val.mp h1
      have h2' : q.val ≤ min (r.val + (a - 1) * k + k - 1) (n - 1) := Fin.le_iff_val_le_val.mp h2
      refine ⟨q, hqQ, h1', by dsimp only; omega⟩
    choose f hfQ hflo hfhi using fun p : {p // p ∈ pairs} => hpick p.1 p.2
    have hdisj : ∀ p₁ p₂ : {p // p ∈ pairs}, f p₁ = f p₂ → p₁ = p₂ := by
      intro ⟨⟨a₁, r₁⟩, hp₁⟩ ⟨⟨a₂, r₂⟩, hp₂⟩ heq
      obtain ⟨h1n, h1prev, h1run⟩ := (Finset.mem_filter.mp hp₁).2
      obtain ⟨h2n, h2prev, h2run⟩ := (Finset.mem_filter.mp hp₂).2
      dsimp only at h1n h2n
      have ha1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1
      have ha2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).1
      have hlo1 : r₁.val + (a₁ - 1) * k ≤ (f ⟨(a₁, r₁), hp₁⟩).val := hflo ⟨(a₁, r₁), hp₁⟩
      have hhi1 : (f ⟨(a₁, r₁), hp₁⟩).val ≤ r₁.val + a₁ * k - 1 := hfhi ⟨(a₁, r₁), hp₁⟩
      have hlo2 : r₂.val + (a₂ - 1) * k ≤ (f ⟨(a₂, r₂), hp₂⟩).val := hflo ⟨(a₂, r₂), hp₂⟩
      have hhi2 : (f ⟨(a₂, r₂), hp₂⟩).val ≤ r₂.val + a₂ * k - 1 := hfhi ⟨(a₂, r₂), hp₂⟩
      rw [heq] at hlo1 hhi1
      have hr_eq : r₁ = r₂ := by
        ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpos2 : 0 < r₂.val := by omega
          have hsel_true := h2prev hpos2
          have hd : r₂.val - 1 - r₁.val < a₁ * k := by omega
          have hsel_false := h1run (r₂.val - 1 - r₁.val) hd
          have hidx : (⟨r₁.val + (r₂.val - 1 - r₁.val), by omega⟩ : Fin n) =
              ⟨r₂.val - 1, by omega⟩ := by ext; dsimp only; omega
          rw [hidx, hsel_true] at hsel_false
          exact Bool.noConfusion hsel_false
        · have hpos1 : 0 < r₁.val := by omega
          have hsel_true := h1prev hpos1
          have hd : r₁.val - 1 - r₂.val < a₂ * k := by omega
          have hsel_false := h2run (r₁.val - 1 - r₂.val) hd
          have hidx : (⟨r₂.val + (r₁.val - 1 - r₂.val), by omega⟩ : Fin n) =
              ⟨r₁.val - 1, by omega⟩ := by ext; dsimp only; omega
          rw [hidx, hsel_true] at hsel_false
          exact Bool.noConfusion hsel_false
      subst hr_eq
      have ha_eq : a₁ = a₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : a₁ * k ≤ (a₂ - 1) * k := Nat.mul_le_mul_right k (by omega)
          have : 1 ≤ a₁ * k := Nat.mul_pos (by omega) (by omega)
          omega
        · have : a₂ * k ≤ (a₁ - 1) * k := Nat.mul_le_mul_right k (by omega)
          have : 1 ≤ a₂ * k := Nat.mul_pos (by omega) (by omega)
          omega
      subst ha_eq; rfl
    have hcard_le : pairs.card ≤ Q.card := by
      have h1 : pairs.attach.card ≤ Q.card := Finset.card_le_card_of_injOn f
        (fun p _ => hfQ p) (fun p₁ _ p₂ _ h => hdisj p₁ p₂ h)
      simpa using h1
    exact_mod_cast hcard_le

/-- The `k² × k²` grid tightness instance from Appendix B (`app:unweighted-tightness`,
`main.tex:1258-1261`). -/
noncomputable def gridTightnessInstance (k : ℕ) (hk : 1 ≤ k) : AxisParallelInstance := by
  classical
  let n := k * k
  let pts : Finset (ℝ × ℝ) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).image
      fun p => ((p.1.val : ℝ), (p.2.val : ℝ))
  let hSegs : Finset HorSeg :=
    ((Finset.univ : Finset (Fin n)) ×ˢ
      (Finset.univ.filter fun a : Fin n => a.val + k ≤ n)).image fun p =>
        ⟨(p.1.val : ℝ), (p.2.val : ℝ), ((p.2.val + k - 1 : ℕ) : ℝ), by
          exact_mod_cast (by omega : p.2.val ≤ p.2.val + k - 1)⟩
  let vSegs : Finset VertSeg :=
    ((Finset.univ : Finset (Fin n)) ×ˢ
      (Finset.univ.filter fun b : Fin n => b.val + k ≤ n)).image fun p =>
        ⟨(p.1.val : ℝ), (p.2.val : ℝ), ((p.2.val + k - 1 : ℕ) : ℝ), by
          exact_mod_cast (by omega : p.2.val ≤ p.2.val + k - 1)⟩
  refine
    { points := pts
      weight := fun _ => 1
      weight_nonneg := fun _ _ => zero_le_one
      horSegs := hSegs
      vertSegs := vSegs
      hor_nonempty := ?_
      vert_nonempty := ?_ }
  · intro s hs
    simp only [hSegs, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter] at hs
    obtain ⟨⟨y, a⟩, hak, rfl⟩ := hs
    refine ⟨((a.val : ℝ), (y.val : ℝ)), ?_, ?_⟩
    · simp only [pts, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨(a, y), rfl⟩
    · exact ⟨rfl, le_rfl, by dsimp only; exact_mod_cast (by omega : a.val ≤ a.val + k - 1)⟩
  · intro s hs
    simp only [vSegs, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter] at hs
    obtain ⟨⟨x, b⟩, hbk, rfl⟩ := hs
    refine ⟨((x.val : ℝ), (b.val : ℝ)), ?_, ?_⟩
    · simp only [pts, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨(x, b), rfl⟩
    · exact ⟨rfl, le_rfl, by dsimp only; exact_mod_cast (by omega : b.val ≤ b.val + k - 1)⟩

/-- Exact LP optimum and integral optimum of `gridTightnessInstance k hk`:
both equal `k³`, attained by the uniform LP solution `x_p = 1 / k` (`main.tex:1263-1274`). -/
theorem gridTightnessInstance_opt_and_lpOpt (k : ℕ) (hk : 1 ≤ k) :
    (gridTightnessInstance k hk).IsLPFeasible (fun _ => (1 : ℝ) / k) ∧
    (gridTightnessInstance k hk).lpOpt = (k : ℝ) ^ 3 ∧
    (gridTightnessInstance k hk).optCost = (k : ℝ) ^ 3 := by
  classical
  set inst := gridTightnessInstance k hk
  let n := k * k
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpts_card : inst.points.card = n * n := by
    simp only [inst, gridTightnessInstance]
    rw [Finset.card_image_of_injective]
    · simp [n]
    · intro p q hpq
      simp only [Prod.mk.injEq, Nat.cast_inj] at hpq
      exact Prod.ext (Fin.ext hpq.1) (Fin.ext hpq.2)
  have hLP_feas : inst.IsLPFeasible (fun _ => (1 : ℝ) / k) := by
    rw [AxisParallelInstance.isLPFeasible_iff]
    refine ⟨fun _ _ => ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hkpos.le⟩,
      fun s hs => ?_, fun s hs => ?_⟩
    · rw [segSum_eq_sum_filter]
      simp only [inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and, Finset.mem_filter] at hs
      obtain ⟨⟨y, a⟩, hak, rfl⟩ := hs
      dsimp only at hak
      let B : Finset (ℝ × ℝ) := (Finset.range k).image fun d => (((a.val + d : ℕ) : ℝ), (y.val : ℝ))
      have hBsub : B ⊆ inst.points.filter fun p => HorSeg.contains
          ⟨(y.val : ℝ), (a.val : ℝ), ((a.val + k - 1 : ℕ) : ℝ),
            by exact_mod_cast (by omega : a.val ≤ a.val + k - 1)⟩ p := by
        intro p hp
        simp only [B, Finset.mem_image, Finset.mem_range] at hp
        obtain ⟨d, hd, rfl⟩ := hp
        refine Finset.mem_filter.mpr ⟨?_, rfl,
          by dsimp only; exact_mod_cast (by omega : a.val ≤ a.val + d),
          by dsimp only; exact_mod_cast (by omega : a.val + d ≤ a.val + k - 1)⟩
        simp only [inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and]
        exact ⟨(⟨a.val + d, by omega⟩, y), rfl⟩
      have hBcard : B.card = k := by
        rw [Finset.card_image_of_injective, Finset.card_range]
        intro d₁ d₂ h; simp only [Prod.mk.injEq, Nat.cast_inj] at h; omega
      calc (1 : ℝ) = (k : ℝ) * ((1 : ℝ) / k) := by field_simp [hkpos.ne']
        _ = ∑ _p ∈ B, ((1 : ℝ) / k) := by rw [Finset.sum_const, hBcard, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hBsub fun _ _ _ => by positivity
    · rw [segSum_eq_sum_filter]
      simp only [inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and, Finset.mem_filter] at hs
      obtain ⟨⟨x, b⟩, hbk, rfl⟩ := hs
      dsimp only at hbk
      let B : Finset (ℝ × ℝ) := (Finset.range k).image fun d => ((x.val : ℝ), ((b.val + d : ℕ) : ℝ))
      have hBsub : B ⊆ inst.points.filter fun p => VertSeg.contains
          ⟨(x.val : ℝ), (b.val : ℝ), ((b.val + k - 1 : ℕ) : ℝ),
            by exact_mod_cast (by omega : b.val ≤ b.val + k - 1)⟩ p := by
        intro p hp
        simp only [B, Finset.mem_image, Finset.mem_range] at hp
        obtain ⟨d, hd, rfl⟩ := hp
        refine Finset.mem_filter.mpr ⟨?_, rfl,
          by dsimp only; exact_mod_cast (by omega : b.val ≤ b.val + d),
          by dsimp only; exact_mod_cast (by omega : b.val + d ≤ b.val + k - 1)⟩
        simp only [inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and]
        exact ⟨(x, ⟨b.val + d, by omega⟩), rfl⟩
      have hBcard : B.card = k := by
        rw [Finset.card_image_of_injective, Finset.card_range]
        intro d₁ d₂ h; simp only [Prod.mk.injEq, Nat.cast_inj] at h; omega
      calc (1 : ℝ) = (k : ℝ) * ((1 : ℝ) / k) := by field_simp [hkpos.ne']
        _ = ∑ _p ∈ B, ((1 : ℝ) / k) := by rw [Finset.sum_const, hBcard, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hBsub fun _ _ _ => by positivity
  have hLP_val : inst.lpValue (fun _ => (1 : ℝ) / k) = (k : ℝ) ^ 3 := by
    rw [AxisParallelInstance.lpValue_eq]
    have h1 : ∑ p ∈ inst.points, inst.weight p * ((1 : ℝ) / k) =
        ∑ _p ∈ inst.points, ((1 : ℝ) / k) :=
      Finset.sum_congr rfl fun _ _ => by simp [inst, gridTightnessInstance]
    rw [h1, Finset.sum_const, hpts_card, nsmul_eq_mul]
    push_cast [n]; field_simp [hkpos.ne']
  have hLP_ge : (k : ℝ) ^ 3 ≤ inst.lpOpt := by
    obtain ⟨x, hx, hxv⟩ := inst.exists_lpOpt
    rw [← hxv, AxisParallelInstance.lpValue_eq]
    have hx' := (AxisParallelInstance.isLPFeasible_iff inst x).mp hx
    let block (y : Fin n) (t : Fin k) : Finset (ℝ × ℝ) :=
      (Finset.range k).image fun d => (((t.val * k + d : ℕ) : ℝ), (y.val : ℝ))
    have hblock_ge1 (y : Fin n) (t : Fin k) : 1 ≤ ∑ p ∈ block y t, x p := by
      have htk : t.val * k + k ≤ n := by
        have ht := t.isLt
        calc t.val * k + k = (t.val + 1) * k := by ring
          _ ≤ k * k := Nat.mul_le_mul_right k ht
      let a : Fin n := ⟨t.val * k, by omega⟩
      let s : HorSeg := ⟨(y.val : ℝ), (a.val : ℝ), ((a.val + k - 1 : ℕ) : ℝ),
        by exact_mod_cast (by omega : a.val ≤ a.val + k - 1)⟩
      have hs : s ∈ inst.horSegs := by
        simp only [inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨(y, a), htk, rfl⟩
      have hfe := hx'.2.1 s hs
      rw [segSum_eq_sum_filter] at hfe
      have heq : inst.points.filter (fun p => s.contains p) = block y t := by
        ext p
        simp only [Finset.mem_filter, inst, gridTightnessInstance, Finset.mem_image,
          Finset.mem_product, Finset.mem_univ, true_and, block, Finset.mem_range, s, a]
        constructor
        · rintro ⟨⟨⟨px, py⟩, rfl⟩, ⟨hpy, hlo, hhi⟩⟩
          dsimp only at hpy hlo hhi
          have hpy' : py.val = y.val := by exact_mod_cast hpy
          have hlo' : t.val * k ≤ px.val := by exact_mod_cast hlo
          have hhi' : px.val ≤ t.val * k + k - 1 := by exact_mod_cast hhi
          refine ⟨px.val - t.val * k, by omega, Prod.ext ?_ ?_⟩
          · dsimp only; exact_mod_cast (by omega : t.val * k + (px.val - t.val * k) = px.val)
          · dsimp only; exact_mod_cast hpy'.symm
        · rintro ⟨d, hd, rfl⟩
          refine ⟨⟨(⟨t.val * k + d, by omega⟩, y), rfl⟩, ⟨rfl,
            by dsimp only; exact_mod_cast (by omega : t.val * k ≤ t.val * k + d),
            by dsimp only; exact_mod_cast (by omega : t.val * k + d ≤ t.val * k + k - 1)⟩⟩
      rwa [← heq]
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ : Finset (Fin n × Fin k)) : Set (Fin n × Fin k))
        (fun p => block p.1 p.2) := by
      intro ⟨y₁, t₁⟩ _ ⟨y₂, t₂⟩ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [block, Finset.mem_image, Finset.mem_range] at hq1 hq2
      obtain ⟨d₁, hd₁, rfl⟩ := hq1
      obtain ⟨d₂, hd₂, hEq⟩ := hq2
      simp only [Prod.mk.injEq, Nat.cast_inj] at hEq
      have hy : y₁ = y₂ := Fin.ext hEq.2.symm
      have ht : t₁ = t₂ := Fin.ext (by
        have h1 : (t₁.val * k + d₁) / k = t₁.val := by
          rw [mul_comm t₁.val k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd₁, add_zero]
        have h2 : (t₂.val * k + d₂) / k = t₂.val := by
          rw [mul_comm t₂.val k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd₂, add_zero]
        rw [← h1, ← h2, hEq.1])
      exact hne (Prod.ext hy ht)
    have hsub : (Finset.univ : Finset (Fin n × Fin k)).biUnion (fun p => block p.1 p.2) ⊆
        inst.points := by
      intro q hq
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, block, Finset.mem_image,
        Finset.mem_range] at hq
      obtain ⟨⟨y, t⟩, d, hd, rfl⟩ := hq
      have hlt : t.val * k + d < n := by
        have ht := t.isLt
        have : (t.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k ht
        dsimp only [n]; nlinarith
      simp only [inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and]
      exact ⟨(⟨t.val * k + d, hlt⟩, y), rfl⟩
    have hsum1 : ∑ p ∈ inst.points, inst.weight p * x p = ∑ p ∈ inst.points, x p :=
      Finset.sum_congr rfl fun _ _ => by simp [inst, gridTightnessInstance]
    rw [hsum1]
    calc (k : ℝ) ^ 3 = ∑ _p : Fin n × Fin k, (1 : ℝ) := by
          simp [n]; ring
      _ ≤ ∑ p : Fin n × Fin k, ∑ q ∈ block p.1 p.2, x q :=
          Finset.sum_le_sum fun p _ => hblock_ge1 p.1 p.2
      _ = ∑ q ∈ (Finset.univ : Finset (Fin n × Fin k)).biUnion (fun p => block p.1 p.2), x q :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ q ∈ inst.points, x q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => (hx'.1 q hq).1
  have hLP_eq : inst.lpOpt = (k : ℝ) ^ 3 :=
    le_antisymm ((inst.lpOpt_le_of_isLPFeasible hLP_feas).trans_eq hLP_val) hLP_ge
  let Qstar : Finset (ℝ × ℝ) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin k))).image fun p =>
      (((p.1.val : ℕ) : ℝ), (((p.2.val * k + p.1.val % k : ℕ) : ℝ)))
  have hQstar_hit : inst.IsHittingSet Qstar := by
    rw [AxisParallelInstance.isHittingSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      simp only [Qstar, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and] at hq
      obtain ⟨⟨i, t⟩, rfl⟩ := hq
      have hlt : t.val * k + i.val % k < n := by
        have ht := t.isLt
        have hm := Nat.mod_lt i.val (by omega : 0 < k)
        have : (t.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k ht
        dsimp only [n]; nlinarith
      simp only [inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and]
      exact ⟨(i, ⟨t.val * k + i.val % k, hlt⟩), rfl⟩
    · intro s hs
      simp only [inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and, Finset.mem_filter] at hs
      obtain ⟨⟨y, a⟩, hak, rfl⟩ := hs
      dsimp only at hak
      let r : ℕ := (y.val + k - a.val % k) % k
      have hr_lt : r < k := Nat.mod_lt _ (by omega)
      let i : Fin n := ⟨a.val + r, by omega⟩
      let t : Fin k := ⟨y.val / k, Nat.div_lt_of_lt_mul y.isLt⟩
      have hmod : i.val % k = y.val % k := by
        dsimp only [i, r]
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl k)]
        have hlt_a : a.val % k < k := Nat.mod_lt _ (by omega)
        have : a.val % k + (y.val + k - a.val % k) = y.val + k := by omega
        rw [← Nat.add_mod_right y.val k, ← this, Nat.add_mod]
        simp
      have hy_eq : t.val * k + i.val % k = y.val := by
        rw [hmod]; dsimp only [t]; linarith [Nat.div_add_mod' y.val k]
      refine ⟨((i.val : ℝ), (y.val : ℝ)), ?_, rfl,
        by dsimp only; exact_mod_cast (by dsimp only [i]; omega : a.val ≤ i.val),
        by dsimp only; exact_mod_cast (by dsimp only [i]; omega : i.val ≤ a.val + k - 1)⟩
      simp only [Qstar, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨(i, t), Prod.ext rfl (by dsimp only; exact_mod_cast hy_eq)⟩
    · intro s hs
      simp only [inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and, Finset.mem_filter] at hs
      obtain ⟨⟨i, b⟩, hbk, rfl⟩ := hs
      dsimp only at hbk
      let r : ℕ := (i.val + k - b.val % k) % k
      have hr_lt : r < k := Nat.mod_lt _ (by omega)
      let j : ℕ := b.val + r
      have hj_lt : j < n := by omega
      let t : Fin k := ⟨j / k, Nat.div_lt_of_lt_mul hj_lt⟩
      have hmod : j % k = i.val % k := by
        dsimp only [j, r]
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl k)]
        have hlt_b : b.val % k < k := Nat.mod_lt _ (by omega)
        have : b.val % k + (i.val + k - b.val % k) = i.val + k := by omega
        rw [← Nat.add_mod_right i.val k, ← this, Nat.add_mod]
        simp
      have hj_eq : t.val * k + i.val % k = j := by
        rw [← hmod]; dsimp only [t]; linarith [Nat.div_add_mod' j k]
      refine ⟨((i.val : ℝ), (j : ℝ)), ?_, rfl,
        by dsimp only; exact_mod_cast (by omega : b.val ≤ j),
        by dsimp only; exact_mod_cast (by omega : j ≤ b.val + k - 1)⟩
      simp only [Qstar, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨(i, t), Prod.ext rfl (by dsimp only; exact_mod_cast hj_eq)⟩
  have hQstar_val : inst.setWeight Qstar = (k : ℝ) ^ 3 := by
    rw [AxisParallelInstance.setWeight_eq]
    have h1 : ∑ p ∈ Qstar, inst.weight p = (Qstar.card : ℝ) := by
      have hconst : ∑ p ∈ Qstar, inst.weight p = ∑ _p ∈ Qstar, (1 : ℝ) :=
        Finset.sum_congr rfl fun _ _ => rfl
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    have hcard : Qstar.card = n * k := by
      rw [Finset.card_image_of_injective]
      · simp [n]
      · intro p q hpq
        simp only [Prod.mk.injEq, Nat.cast_inj] at hpq
        have hi : p.1 = q.1 := Fin.ext hpq.1
        rw [hi] at hpq
        have ht : p.2 = q.2 := Fin.ext (by
          have := hpq.2
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by omega))
        exact Prod.ext hi ht
    rw [hcard]; push_cast [n]; ring
  have hOPT_eq : inst.optCost = (k : ℝ) ^ 3 :=
    le_antisymm ((inst.optCost_le_of_isHittingSet hQstar_hit).trans_eq hQstar_val)
      (hLP_eq ▸ inst.lpOpt_le_optCost)
  exact ⟨hLP_feas, hLP_eq, hOPT_eq⟩

/-- Telescoping bound `∑_{a=1}^k (a - 1) α^a ≤ α / (1 - α)^2` for `α ∈ [0, 1)`
(`main.tex:1301`). -/
private lemma sum_pred_mul_pow_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 k, ((a - 1 : ℕ) : ℝ) * α ^ a ≤ α / (1 - α) ^ 2 := by
  have h1m : 0 < 1 - α := sub_pos.mpr h1
  have hsq : 0 < (1 - α) ^ 2 := sq_pos_of_pos h1m
  have hid : ∀ n : ℕ, (1 - α) ^ 2 * ∑ a ∈ Finset.Icc 1 n, (a : ℝ) * α ^ a =
      α - ((n + 1 : ℕ) : ℝ) * α ^ (n + 1) + (n : ℝ) * α ^ (n + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
      push_cast; ring
  have hle_a : ∑ a ∈ Finset.Icc 1 k, ((a - 1 : ℕ) : ℝ) * α ^ a ≤
      ∑ a ∈ Finset.Icc 1 k, (a : ℝ) * α ^ a := by
    refine Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le a 1) (pow_nonneg h0 a)
  have hbound : ∑ a ∈ Finset.Icc 1 k, (a : ℝ) * α ^ a ≤ α / (1 - α) ^ 2 := by
    rw [le_div_iff₀ hsq, mul_comm, hid k]
    have hpow : α ^ (k + 2) ≤ α ^ (k + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg h0 (k + 1)]
    have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * α ^ (k + 1) - (k : ℝ) * α ^ (k + 2) := by
      push_cast; nlinarith [pow_nonneg h0 (k + 1)]
    linarith
  exact hle_a.trans hbound

/-- **Appendix B (`app:unweighted-tightness`, Eq. `eq:tight`, `main.tex:1275-1306`)**:
on `gridTightnessInstance k hk` with uniform LP optimum `x_p = 1/k`, the expected Phase II repair
cost per `OPT = k³` satisfies Eq. `eq:tight` for every `k ≥ 2`, and tends to `1 / (e - 1)` as
`k → ∞`. -/
theorem gridTightnessInstance_phase2_bounds (k : ℕ) (hk : 2 ≤ k) :
    let inst := gridTightnessInstance k (by omega)
    let x : (ℝ × ℝ) → ℝ := fun _ => (1 : ℝ) / k
    let μ := piUnitUniform (horY inst.points)
    let α : ℝ := (1 - (1 : ℝ) / k) ^ k
    (∀ ω, inst.setWeight (phase1Select inst.points x ω) = inst.optCost) ∧
    α * (1 - α ^ k) / (1 - α) - (1 / (k : ℝ)) * (α / (1 - α) ^ 2) ≤
      (∫ ω, ∑ xv ∈ vertX inst.points,
          vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ∂μ) / inst.optCost ∧
    (∫ ω, ∑ xv ∈ vertX inst.points,
        vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ∂μ) / inst.optCost ≤
      1 / (Real.exp 1 - 1) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set inst := gridTightnessInstance k hk1
  let n := k * k
  let x : (ℝ × ℝ) → ℝ := fun _ => (1 : ℝ) / k
  let μ := piUnitUniform (horY inst.points)
  let α : ℝ := (1 - (1 : ℝ) / k) ^ k
  obtain ⟨hLP_feas, -, hOPT_eq⟩ := gridTightnessInstance_opt_and_lpOpt k hk1
  have hUnwt : ∀ p ∈ inst.points, inst.weight p = 1 := fun _ _ => rfl
  have hhorPts (y : Fin n) : horLinePts inst.points (y.val : ℝ) =
      (List.finRange n).map fun i => ((i.val : ℝ), (y.val : ℝ)) := by
    have hsort : (((inst.points.filter fun p => p.2 = (y.val : ℝ)).image Prod.fst).sort (· ≤ ·)) =
        (List.finRange n).map fun i => (i.val : ℝ) := by
      have heq_set : (inst.points.filter fun p => p.2 = (y.val : ℝ)).image Prod.fst =
          (Finset.univ : Finset (Fin n)).image fun i => (i.val : ℝ) := by
        ext x₀
        simp only [Finset.mem_image, Finset.mem_filter, inst, gridTightnessInstance,
          Finset.mem_product, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨⟨⟨i, j⟩, rfl⟩, hy⟩, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨((i.val : ℝ), (y.val : ℝ)), ⟨⟨(i, y), rfl⟩, rfl⟩, rfl⟩
      rw [heq_set]
      have hperm : List.Perm
          (((Finset.univ : Finset (Fin n)).image fun i => (i.val : ℝ)).sort (· ≤ ·))
          ((List.finRange n).map fun i => (i.val : ℝ)) := by
        have hnd1 := Finset.sort_nodup
          ((Finset.univ : Finset (Fin n)).image fun i => (i.val : ℝ)) (· ≤ ·)
        have hnd2 : ((List.finRange n).map fun i => (i.val : ℝ)).Nodup :=
          (List.nodup_finRange n).map fun i j h => Fin.ext (by exact_mod_cast h)
        exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun v => by simp
      have hpw2 : ((List.finRange n).map fun i => (i.val : ℝ)).Pairwise (· ≤ ·) :=
        List.pairwise_map.mpr ((List.pairwise_lt_finRange n).imp fun h => by
          exact_mod_cast (Fin.lt_def.mp h).le)
      exact List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ (· ≤ ·)) hpw2 hperm
    rw [horLinePts_eq, hsort, List.map_map]
    rfl
  have hhorY_eq : horY inst.points = (Finset.univ : Finset (Fin n)).image fun y => (y.val : ℝ) := by
    ext y₀
    simp only [mem_horY, inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨⟨_, y⟩, rfl⟩, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨((0 : ℕ), (y.val : ℝ)), ⟨(⟨0, by nlinarith⟩, y), rfl⟩, rfl⟩
  have hvertX_eq :
      vertX inst.points = (Finset.univ : Finset (Fin n)).image fun c => (c.val : ℝ) := by
    ext c₀
    simp only [mem_vertX, inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨⟨c, _⟩, rfl⟩, rfl⟩; exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨((c.val : ℝ), (0 : ℕ)), ⟨(c, ⟨0, by nlinarith⟩), rfl⟩, rfl⟩
  have hph1_exact : ∀ ω, inst.setWeight (phase1Select inst.points x ω) = inst.optCost := by
    intro ω
    rw [AxisParallelInstance.setWeight_eq, hOPT_eq]
    have hsum1 : ∑ p ∈ phase1Select inst.points x ω, inst.weight p =
        ((phase1Select inst.points x ω).card : ℝ) := by
      have hconst : ∑ p ∈ phase1Select inst.points x ω, inst.weight p =
          ∑ _p ∈ phase1Select inst.points x ω, (1 : ℝ) :=
        Finset.sum_congr rfl fun _ _ => rfl
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum1]
    have hrow_card (y : Fin n) (u : ℝ) :
        (horLineSelected inst.points x (y.val : ℝ) u).card = k := by
      rw [card_horLineSelected]
      have hlen : (horLinePts inst.points (y.val : ℝ)).length = n := by
        rw [hhorPts y, List.length_map, List.length_finRange]
      have hpref (j : ℕ) (hj : j ≤ (horLinePts inst.points (y.val : ℝ)).length) :
          linePrefix (horLineX inst.points x (y.val : ℝ)) j = (j : ℝ) / k := by
        induction j with
        | zero => simp
        | succ j ih =>
          have hj_lt : j < (horLinePts inst.points (y.val : ℝ)).length := Nat.lt_of_succ_le hj
          rw [linePrefix_succ (horLineX inst.points x (y.val : ℝ)) ⟨j, hj_lt⟩,
            ih (le_of_lt hj_lt), horLineX_apply]
          change (j : ℝ) / k + 1 / k = ((j + 1 : ℕ) : ℝ) / k
          push_cast; ring
      let r0 : ℕ := ⌊(Int.fract u) * k⌋₊
      have hr0_lt : r0 < k := by
        have h1 : Int.fract u * k < k := by
          have := Int.fract_lt_one u; nlinarith
        exact (Nat.floor_lt (mul_nonneg (Int.fract_nonneg u) hkpos.le)).mpr h1
      have hsel_eq : lineSelect (horLineX inst.points x (y.val : ℝ)) u =
          (Finset.range k).attach.image fun t =>
            ⟨t.1 * k + r0, by
              have ht := Finset.mem_range.mp t.2
              have : (t.1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k ht
              rw [hlen]; dsimp only [n]; nlinarith⟩ := by
        ext i
        rw [mem_lineSelect, inShiftedLattice_iff]
        simp only [Finset.mem_image, Finset.mem_attach, true_and]
        have hlo := hpref i.val (le_of_lt i.isLt)
        have hhi := hpref (i.val + 1) (Nat.succ_le_of_lt i.isLt)
        rw [hlo, hhi]
        constructor
        · rintro ⟨m, h1, h2⟩
          have hmf : u + m = (Int.fract u) + (⌊u⌋ + m : ℤ) := by
            have := Int.floor_add_fract u; push_cast; linarith
          set z : ℤ := ⌊u⌋ + m
          have hz_nonneg : 0 ≤ z := by
            have hf1 := Int.fract_lt_one u
            have : (0 : ℝ) ≤ (i.val : ℝ) / k := by positivity
            have : (-1 : ℝ) < (z : ℝ) := by linarith
            have : (-1 : ℤ) < z := by exact_mod_cast this
            omega
          have hz_lt : z < k := by
            have hf0 := Int.fract_nonneg u
            have hi_lt : (i.val + 1 : ℝ) / k ≤ k := by
              rw [div_le_iff₀ hkpos]
              have : i.val + 1 ≤ k * k := by omega
              exact_mod_cast this
            have : (z : ℝ) < k := by push_cast at h2; linarith
            exact_mod_cast this
          let t : ℕ := z.toNat
          have ht_lt : t < k := by omega
          have hzt : (t : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz_nonneg
          have hmul1 : (i.val : ℝ) ≤ Int.fract u * k + (t : ℝ) * k := by
            have := (div_le_iff₀ hkpos).mp (h1.trans_eq hmf)
            rw [← hzt] at this; linarith
          have hmul2 : Int.fract u * k + (t : ℝ) * k < (i.val : ℝ) + 1 := by
            have := (lt_div_iff₀ hkpos).mp (hmf.symm ▸ h2)
            rw [← hzt] at this; push_cast at this; linarith
          have hr0_lo : (r0 : ℝ) ≤ Int.fract u * k := Nat.floor_le (by positivity)
          have hr0_hi : Int.fract u * k < (r0 : ℝ) + 1 := Nat.lt_floor_add_one _
          have hi_eq : i.val = t * k + r0 := by
            have hlt1 : (i.val : ℝ) < (t * k + r0 : ℕ) + 1 := by push_cast; linarith
            have hlt2 : (t * k + r0 : ℕ) < (i.val : ℝ) + 1 := by push_cast; linarith
            have h1' : i.val < t * k + r0 + 1 := by exact_mod_cast hlt1
            have h2' : t * k + r0 < i.val + 1 := by exact_mod_cast hlt2
            omega
          exact ⟨⟨t, Finset.mem_range.mpr ht_lt⟩, Fin.ext hi_eq.symm⟩
        · rintro ⟨⟨t, ht⟩, rfl⟩
          have hr0_lo : (r0 : ℝ) ≤ Int.fract u * k := Nat.floor_le (by positivity)
          have hr0_hi : Int.fract u * k < (r0 : ℝ) + 1 := Nat.lt_floor_add_one _
          refine ⟨(t : ℤ) - ⌊u⌋, ?_, ?_⟩
          · rw [div_le_iff₀ hkpos]
            have := Int.floor_add_fract u; push_cast; nlinarith
          · rw [lt_div_iff₀ hkpos]
            have := Int.floor_add_fract u; push_cast; nlinarith
      rw [hsel_eq, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
      intro a b h
      have hv : a.1 * k + r0 = b.1 * k + r0 := Fin.mk.inj h
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by omega))
    have hcard : (phase1Select inst.points x ω).card = k ^ 3 := by
      rw [card_phase1Select]
      have hconst : ∀ y : horY inst.points,
          (horLineSelected inst.points x y.1 (ω y)).card = k := fun ⟨y₀, hy₀⟩ => by
        rw [hhorY_eq] at hy₀
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hy₀
        exact hrow_card y (ω ⟨(y.val : ℝ), _⟩)
      rw [Finset.sum_congr rfl fun y _ => hconst y, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, hhorY_eq,
        Finset.card_image_of_injective _ (fun a b h => Fin.ext (by exact_mod_cast h))]
      simp [n]; ring
    rw [hcard]; push_cast; rfl
  have hvertPts (c : Fin n) : vertLinePts inst.points (c.val : ℝ) =
      (List.finRange n).map fun j => ((c.val : ℝ), (j.val : ℝ)) := by
    have hsort : (((inst.points.filter fun p => p.1 = (c.val : ℝ)).image Prod.snd).sort (· ≤ ·)) =
        (List.finRange n).map fun j => (j.val : ℝ) := by
      have heq_set : (inst.points.filter fun p => p.1 = (c.val : ℝ)).image Prod.snd =
          (Finset.univ : Finset (Fin n)).image fun j => (j.val : ℝ) := by
        ext y₀
        simp only [Finset.mem_image, Finset.mem_filter, inst, gridTightnessInstance,
          Finset.mem_product, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨⟨⟨i, j⟩, rfl⟩, hc⟩, rfl⟩; exact ⟨j, rfl⟩
        · rintro ⟨j, rfl⟩; exact ⟨((c.val : ℝ), (j.val : ℝ)), ⟨⟨(c, j), rfl⟩, rfl⟩, rfl⟩
      rw [heq_set]
      have hperm : List.Perm
          (((Finset.univ : Finset (Fin n)).image fun j => (j.val : ℝ)).sort (· ≤ ·))
          ((List.finRange n).map fun j => (j.val : ℝ)) := by
        have hnd1 := Finset.sort_nodup
          ((Finset.univ : Finset (Fin n)).image fun j => (j.val : ℝ)) (· ≤ ·)
        have hnd2 : ((List.finRange n).map fun j => (j.val : ℝ)).Nodup :=
          (List.nodup_finRange n).map fun i j h => Fin.ext (by exact_mod_cast h)
        exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun v => by simp
      have hpw2 : ((List.finRange n).map fun j => (j.val : ℝ)).Pairwise (· ≤ ·) :=
        List.pairwise_map.mpr ((List.pairwise_lt_finRange n).imp fun h => by
          exact_mod_cast (Fin.lt_def.mp h).le)
      exact List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ (· ≤ ·)) hpw2 hperm
    rw [vertLinePts_eq, hsort, List.map_map]; rfl
  have hcol_exp (c : Fin n) :
      ∫ ω, vertLinePhase2Cost inst (phase1Select inst.points x ω) (c.val : ℝ) ∂μ =
        ∑ a ∈ Finset.Icc 1 k, ((k - a + 1 : ℕ) : ℝ) * α ^ a := by
    have hx' := (AxisParallelInstance.isLPFeasible_iff inst x).mp hLP_feas
    obtain ⟨hm, hind, hsurv⟩ := vertLine_phase1_indep inst.points hx'.1 (c.val : ℝ)
    set L := vertLinePts inst.points (c.val : ℝ)
    have hL_len : L.length = n := by
      dsimp only [L]; rw [hvertPts c, List.length_map, List.length_finRange]
    let e : Fin L.length ≃ Fin n := finCongr hL_len
    have hL_get (j : Fin n) : L[e.symm j] = ((c.val : ℝ), (j.val : ℝ)) := by
      simp [L, hvertPts c, e]
    let selN : Fin n → (horY inst.points → ℝ) → Bool :=
      fun j ω => decide (L[e.symm j] ∈ phase1Select inst.points x ω)
    have hmeasN : ∀ j : Fin n, Measurable (selN j) := fun j => hm (e.symm j)
    have hindN : iIndepFun selN μ := hind.precomp e.symm.injective
    have hsurvN : ∀ j : Fin n, μ.real {ω | selN j ω = false} = 1 - (1 : ℝ) / k := fun j =>
      hsurv (e.symm j)
    have hselN_true : ∀ j : Fin n, μ.real {ω | selN j ω = true} = (1 : ℝ) / k := fun j => by
      have hcompl : {ω | selN j ω = true} = {ω | selN j ω = false}ᶜ := by ext ω; simp
      have hm_f : MeasurableSet {ω | selN j ω = false} :=
        (hmeasN j) (measurableSet_singleton false)
      rw [hcompl, Measure.real, prob_compl_eq_one_sub hm_f,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      have hs := hsurvN j; rw [Measure.real] at hs; linarith
    have hpt_eq (ω : horY inst.points → ℝ) :
        vertLinePhase2Cost inst (phase1Select inst.points x ω) (c.val : ℝ) =
          ∑ a ∈ Finset.Icc 1 k, ∑ r : Fin n,
            if ∃ hrn : r.val + a * k ≤ n,
                 (∀ hpos : 0 < r.val, selN ⟨r.val - 1, by omega⟩ ω = true) ∧
                 (∀ d : ℕ, (hd : d < a * k) → selN ⟨r.val + d, by omega⟩ ω = false)
            then (1 : ℝ) else 0 := by
      let segsN : Finset (Fin n × Fin n) :=
        (Finset.univ.filter fun b : Fin n =>
          ∃ hbk : b.val + k ≤ n,
            ∀ d : ℕ, (hd : d < k) → selN ⟨b.val + d, by omega⟩ ω = false).image
          fun b => (b, ⟨min (b.val + k - 1) (n - 1), by have := b.isLt; omega⟩)
      have hopt_eq : vertLinePhase2Cost inst (phase1Select inst.points x ω) (c.val : ℝ) =
          opt1D segsN (fun _ => 1) := by
        have hsegs_map :
            (residualVertIntervals inst (phase1Select inst.points x ω) (c.val : ℝ)).image
              (fun iv => (e iv.1, e iv.2)) = segsN := by
          ext ⟨l, r⟩
          simp only [Finset.mem_image, segsN, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨iv, hiv, hlr_eq⟩
            obtain ⟨s, hsV, hsc, hsun, hSne, rfl⟩ :=
              (mem_residualVertIntervals inst (phase1Select inst.points x ω) (c.val : ℝ) iv).mp hiv
            simp only [inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
              Finset.mem_univ, true_and, Finset.mem_filter] at hsV
            obtain ⟨⟨c', b⟩, hbk, rfl⟩ := hsV
            dsimp only at hbk hsc
            have hc' : c' = c := Fin.ext (by exact_mod_cast hsc)
            subst c'
            let s0 : VertSeg := ⟨(c.val : ℝ), (b.val : ℝ), ((b.val + k - 1 : ℕ) : ℝ),
              by exact_mod_cast (by omega : b.val ≤ b.val + k - 1)⟩
            let S : Finset (Fin L.length) := Finset.univ.filter fun i => s0.contains L[i]
            have hS_eq : S = (Finset.Icc b ⟨min (b.val + k - 1) (n - 1), by
                have := b.isLt; omega⟩).image e.symm := by
              ext i
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              have hgi : L[i] = ((c.val : ℝ), ((e i).val : ℝ)) := by
                simpa using hL_get (e i)
              rw [hgi]
              simp only [s0, Finset.mem_image, Finset.mem_Icc]
              constructor
              · rintro ⟨-, h1, h2⟩
                dsimp only at h1 h2
                have h1' : b.val ≤ (e i).val := by exact_mod_cast h1
                have h2' : (e i).val ≤ b.val + k - 1 := by exact_mod_cast h2
                refine ⟨e i, ⟨Fin.le_iff_val_le_val.mpr h1',
                  Fin.le_iff_val_le_val.mpr (by have := (e i).isLt; dsimp only; omega)⟩,
                  e.symm_apply_apply i⟩
              · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
                simp only [Equiv.apply_symm_apply]
                refine ⟨rfl, by dsimp only; exact_mod_cast Fin.le_iff_val_le_val.mp h1, ?_⟩
                have h2' := Fin.le_iff_val_le_val.mp h2
                dsimp only at h2' ⊢
                exact_mod_cast (by omega : j.val ≤ b.val + k - 1)
            have hSne' : S.Nonempty := hSne
            have hmin : e (S.min' hSne') = b := by
              refine le_antisymm ?_ ?_
              · have hbS : e.symm b ∈ S := by
                  rw [hS_eq]; exact Finset.mem_image_of_mem _
                    (Finset.mem_Icc.mpr ⟨le_rfl, Fin.le_iff_val_le_val.mpr (by dsimp only; omega)⟩)
                have h1 := Finset.min'_le S (e.symm b) hbS
                exact Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp h1)
              · have hm := Finset.mem_of_subset hS_eq.subset (Finset.min'_mem S hSne')
                obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hm
                rw [← hje, Equiv.apply_symm_apply]
                exact (Finset.mem_Icc.mp hj).1
            have hmax : e (S.max' hSne') =
                ⟨min (b.val + k - 1) (n - 1), by have := b.isLt; omega⟩ := by
              refine le_antisymm ?_ ?_
              · have hm := Finset.mem_of_subset hS_eq.subset (Finset.max'_mem S hSne')
                obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hm
                rw [← hje, Equiv.apply_symm_apply]
                exact (Finset.mem_Icc.mp hj).2
              · let hi : Fin n := ⟨min (b.val + k - 1) (n - 1), by have := b.isLt; omega⟩
                have hhiS : e.symm hi ∈ S := by
                  rw [hS_eq]; exact Finset.mem_image_of_mem _
                    (Finset.mem_Icc.mpr ⟨Fin.le_iff_val_le_val.mpr (by dsimp only [hi]; omega),
                      le_rfl⟩)
                have h1 := Finset.le_max' S (e.symm hi) hhiS
                exact Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp h1)
            refine ⟨b, ⟨hbk, fun d hd => ?_⟩, ?_⟩
            · simp only [selN, decide_eq_false_iff_not]
              intro hmem
              refine hsun _ hmem ?_
              rw [hL_get]
              exact ⟨rfl, by dsimp only; exact_mod_cast (by omega : b.val ≤ b.val + d),
                by dsimp only; exact_mod_cast (by omega : b.val + d ≤ b.val + k - 1)⟩
            · rw [← hlr_eq, hmin, hmax]
          · rintro ⟨b, ⟨hbk, hbun⟩, hEq⟩
            let s : VertSeg := ⟨(c.val : ℝ), (b.val : ℝ), ((b.val + k - 1 : ℕ) : ℝ),
              by exact_mod_cast (by omega : b.val ≤ b.val + k - 1)⟩
            have hsV : s ∈ inst.vertSegs := by
              simp only [inst, gridTightnessInstance, Finset.mem_image, Finset.mem_product,
                Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨(c, b), hbk, rfl⟩
            have hsun : ∀ p ∈ phase1Select inst.points x ω, ¬ s.contains p := by
              intro p hp hps
              have hpP := phase1Select_subset inst.points x ω hp
              obtain ⟨i, hi, heq_p⟩ := List.mem_iff_getElem.mp (mem_vertLinePts.mpr ⟨hpP, hps.1⟩)
              let j : Fin n := e ⟨i, hi⟩
              have hj_eq : L[e.symm j] = p := by simpa [j, L] using heq_p
              have hgp : p = ((c.val : ℝ), (j.val : ℝ)) := hj_eq.symm.trans (hL_get j)
              rw [hgp] at hps
              have h1 : b.val ≤ j.val := by
                have h1' := hps.2.1; dsimp only [s] at h1'; exact_mod_cast h1'
              have h2 : j.val ≤ b.val + k - 1 := by
                have h2' := hps.2.2; dsimp only [s] at h2'; exact_mod_cast h2'
              have hd : j.val - b.val < k := by omega
              have hj_un := hbun (j.val - b.val) hd
              have hj_id : (⟨b.val + (j.val - b.val), by omega⟩ : Fin n) = j := by
                ext; dsimp only; omega
              rw [hj_id] at hj_un
              simp only [selN, decide_eq_false_iff_not] at hj_un
              rw [← hj_eq] at hp
              exact hj_un hp
            let S : Finset (Fin L.length) := Finset.univ.filter fun i => s.contains L[i]
            have hS_eq : S = (Finset.Icc b ⟨min (b.val + k - 1) (n - 1), by
                have := b.isLt; omega⟩).image e.symm := by
              ext i
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              have hgi : L[i] = ((c.val : ℝ), ((e i).val : ℝ)) := by
                simpa using hL_get (e i)
              rw [hgi]
              simp only [s, Finset.mem_image, Finset.mem_Icc]
              constructor
              · rintro ⟨-, h1, h2⟩
                dsimp only at h1 h2
                have h1' : b.val ≤ (e i).val := by exact_mod_cast h1
                have h2' : (e i).val ≤ b.val + k - 1 := by exact_mod_cast h2
                refine ⟨e i, ⟨Fin.le_iff_val_le_val.mpr h1',
                  Fin.le_iff_val_le_val.mpr (by have := (e i).isLt; dsimp only; omega)⟩,
                  e.symm_apply_apply i⟩
              · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
                simp only [Equiv.apply_symm_apply]
                refine ⟨rfl, by dsimp only; exact_mod_cast Fin.le_iff_val_le_val.mp h1, ?_⟩
                have h2' := Fin.le_iff_val_le_val.mp h2
                dsimp only at h2' ⊢
                exact_mod_cast (by omega : j.val ≤ b.val + k - 1)
            have hSne : S.Nonempty := by
              rw [hS_eq]; exact ⟨e.symm b, Finset.mem_image_of_mem _
                (Finset.mem_Icc.mpr ⟨le_rfl, Fin.le_iff_val_le_val.mpr (by dsimp only; omega)⟩)⟩
            have hmin : e (S.min' hSne) = b := by
              refine le_antisymm ?_ ?_
              · have hbS : e.symm b ∈ S := by
                  rw [hS_eq]; exact Finset.mem_image_of_mem _
                    (Finset.mem_Icc.mpr ⟨le_rfl, Fin.le_iff_val_le_val.mpr (by dsimp only; omega)⟩)
                have h1 := Finset.min'_le S (e.symm b) hbS
                exact Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp h1)
              · have hm := Finset.mem_of_subset hS_eq.subset (Finset.min'_mem S hSne)
                obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hm
                rw [← hje, Equiv.apply_symm_apply]
                exact (Finset.mem_Icc.mp hj).1
            have hmax : e (S.max' hSne) =
                ⟨min (b.val + k - 1) (n - 1), by have := b.isLt; omega⟩ := by
              refine le_antisymm ?_ ?_
              · have hm := Finset.mem_of_subset hS_eq.subset (Finset.max'_mem S hSne)
                obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hm
                rw [← hje, Equiv.apply_symm_apply]
                exact (Finset.mem_Icc.mp hj).2
              · let hi : Fin n := ⟨min (b.val + k - 1) (n - 1), by have := b.isLt; omega⟩
                have hhiS : e.symm hi ∈ S := by
                  rw [hS_eq]; exact Finset.mem_image_of_mem _
                    (Finset.mem_Icc.mpr ⟨Fin.le_iff_val_le_val.mpr (by dsimp only [hi]; omega),
                      le_rfl⟩)
                have h1 := Finset.le_max' S (e.symm hi) hhiS
                exact Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp h1)
            refine ⟨(S.min' hSne, S.max' hSne),
              (mem_residualVertIntervals inst (phase1Select inst.points x ω) (c.val : ℝ) _).mpr
                ⟨s, hsV, rfl, hsun, hSne, rfl⟩, ?_⟩
            rw [← hEq, hmin, hmax]
        have hval_segsN : ∀ iv ∈ segsN, iv.1 ≤ iv.2 := by
          intro iv hiv
          rw [← hsegs_map, Finset.mem_image] at hiv
          obtain ⟨iv', hiv', rfl⟩ := hiv
          exact Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp
            (residualVertIntervals_valid inst _ _ iv' hiv'))
        rw [vertLinePhase2Cost_eq]
        refine le_antisymm ?_ ?_
        · obtain ⟨Q, hQ, hQval⟩ := exists_opt1D segsN (fun _ => (1 : ℝ))
            (fun _ => zero_le_one) hval_segsN
          have hQ' : Is1DHittingSet
              (residualVertIntervals inst (phase1Select inst.points x ω) (c.val : ℝ))
              (Q.image e.symm) := by
            rw [is1DHittingSet_iff]
            intro iv hiv
            have hivN : (e iv.1, e iv.2) ∈ segsN :=
              hsegs_map ▸ Finset.mem_image_of_mem _ hiv
            obtain ⟨j, hjQ, h1, h2⟩ := (is1DHittingSet_iff _ _).mp hQ _ hivN
            exact ⟨e.symm j, Finset.mem_image_of_mem _ hjQ,
              Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp h1),
              Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp h2)⟩
          have hle := opt1D_le_of_is1DHittingSet (w := fun i => inst.weight L[i])
            (fun _ => zero_le_one) hQ'
          have hsum_eq : ∑ i ∈ Q.image e.symm, inst.weight L[i] = ∑ _j ∈ Q, (1 : ℝ) := by
            rw [Finset.sum_image (fun a _ b _ h => e.symm.injective h)]
            exact Finset.sum_congr rfl fun _ _ => rfl
          exact hle.trans (hsum_eq.trans hQval).le
        · obtain ⟨Q, hQ, hQval⟩ := exists_opt1D
            (residualVertIntervals inst (phase1Select inst.points x ω) (c.val : ℝ))
            (fun i => inst.weight L[i]) (fun _ => zero_le_one)
            (residualVertIntervals_valid inst _ _)
          have hQ' : Is1DHittingSet segsN (Q.image e) := by
            rw [is1DHittingSet_iff]
            intro iv hiv
            rw [← hsegs_map, Finset.mem_image] at hiv
            obtain ⟨iv', hiv', rfl⟩ := hiv
            obtain ⟨i, hiQ, h1, h2⟩ := (is1DHittingSet_iff _ _).mp hQ _ hiv'
            exact ⟨e i, Finset.mem_image_of_mem _ hiQ,
              Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp h1),
              Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp h2)⟩
          have hle := opt1D_le_of_is1DHittingSet (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hQ'
          have hsum_eq : ∑ _j ∈ Q.image e, (1 : ℝ) = ∑ i ∈ Q, inst.weight L[i] := by
            rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
            exact Finset.sum_congr rfl fun _ _ => rfl
          exact hle.trans (hsum_eq.trans hQval).le
      rw [hopt_eq, opt1D_lengthK_unselected_eq hk1 (fun j => selN j ω)]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    let ev (a : ℕ) (r : Fin n) (ω : horY inst.points → ℝ) : Prop :=
      ∃ hrn : r.val + a * k ≤ n,
        (∀ hpos : 0 < r.val, selN ⟨r.val - 1, by omega⟩ ω = true) ∧
        (∀ d : ℕ, (hd : d < a * k) → selN ⟨r.val + d, by omega⟩ ω = false)
    have hmeas_ev (a : ℕ) (r : Fin n) : MeasurableSet {ω | ev a r ω} := by
      have hm_b : Measurable (fun ω => decide (ev a r ω)) :=
        (measurable_of_finite (fun f : Fin n → Bool =>
          decide (∃ hrn : r.val + a * k ≤ n,
            (∀ hpos : 0 < r.val, f ⟨r.val - 1, by omega⟩ = true) ∧
            (∀ d : ℕ, (hd : d < a * k) → f ⟨r.val + d, by omega⟩ = false)))).comp
          (Measurable.of_eval hmeasN)
      have heq : {ω | ev a r ω} = (fun ω => decide (ev a r ω)) ⁻¹' {true} := by
        ext ω; simp
      rw [heq]; exact hm_b (measurableSet_singleton true)
    have hprob_ev (a : ℕ) (ha : a ∈ Finset.Icc 1 k) (r : Fin n) (hr : r.val + a * k ≤ n) :
        μ.real {ω | ev a r ω} = if r.val = 0 then α ^ a else ((1 : ℝ) / k) * α ^ a := by
      let J : Finset (Fin n) := (Finset.range (a * k)).attach.image fun d =>
        ⟨r.val + d.1, by have := Finset.mem_range.mp d.2; omega⟩
      have hJ_card : J.card = a * k := by
        rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
        intro d₁ d₂ h; exact Subtype.ext (by have := Fin.mk.inj h; omega)
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]
        have hset : {ω | ev a r ω} = ⋂ j ∈ J, selN j ⁻¹' {false} := by
          ext ω
          simp only [Set.mem_ofPred_eq, ev, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
            J, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨hrn, -, h⟩ _ ⟨⟨d, hd⟩, rfl⟩
            exact h d (Finset.mem_range.mp hd)
          · intro h
            refine ⟨hr, fun hpos => by omega, fun d hd => ?_⟩
            exact h ⟨r.val + d, by omega⟩ ⟨⟨d, Finset.mem_range.mpr hd⟩, rfl⟩
        have hfact := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindN) J
          (sets := fun _ => {false}) (fun _ _ => measurableSet_singleton false)
        rw [Measure.real, hset, hfact, ENNReal.toReal_prod]
        have hprod : ∏ j ∈ J, (μ (selN j ⁻¹' {false})).toReal =
            ∏ _j ∈ J, (1 - (1 : ℝ) / k) := Finset.prod_congr rfl fun j _ => hsurvN j
        rw [hprod, Finset.prod_const, hJ_card, mul_comm a k, pow_mul]
      · simp only [hr0, ↓reduceIte]
        have hrpos : 0 < r.val := Nat.pos_of_ne_zero hr0
        let prev : Fin n := ⟨r.val - 1, by omega⟩
        have hprev_not : prev ∉ J := by
          simp only [J, Finset.mem_image, Finset.mem_attach, true_and]
          rintro ⟨⟨d, _⟩, hEq⟩
          have := Fin.mk.inj hEq; dsimp only [prev] at this; omega
        let S : Finset (Fin n) := insert prev J
        let tgt : Fin n → Set Bool := fun j => if j = prev then {true} else {false}
        have hset : {ω | ev a r ω} = ⋂ j ∈ S, selN j ⁻¹' (tgt j) := by
          ext ω
          simp only [Set.mem_ofPred_eq, ev, Set.mem_iInter, Set.mem_preimage, S, Finset.mem_insert]
          constructor
          · rintro ⟨hrn, hp, hun⟩ j (rfl | hjJ)
            · simp [tgt, prev, hp hrpos]
            · have hne : j ≠ prev := fun h => hprev_not (h ▸ hjJ)
              simp only [tgt, hne, ↓reduceIte, Set.mem_singleton_iff]
              simp only [J, Finset.mem_image, Finset.mem_attach, true_and] at hjJ
              obtain ⟨⟨d, hd⟩, rfl⟩ := hjJ
              exact hun d (Finset.mem_range.mp hd)
          · intro h
            refine ⟨hr, fun _ => by simpa [tgt, prev] using h prev (Or.inl rfl), fun d hd => ?_⟩
            let j : Fin n := ⟨r.val + d, by omega⟩
            have hjJ : j ∈ J := by
              simp only [J, Finset.mem_image, Finset.mem_attach, true_and]
              exact ⟨⟨d, Finset.mem_range.mpr hd⟩, rfl⟩
            have hne : j ≠ prev := fun h => hprev_not (h ▸ hjJ)
            simpa [tgt, hne, j] using h j (Or.inr hjJ)
        have hfact := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindN) S (sets := tgt)
          (fun j _ => by dsimp only [tgt]; split_ifs <;> exact measurableSet_singleton _)
        rw [Measure.real, hset, hfact, ENNReal.toReal_prod, Finset.prod_insert hprev_not]
        have h1 : (μ (selN prev ⁻¹' tgt prev)).toReal = (1 : ℝ) / k := by
          simp only [tgt, ↓reduceIte]
          change (μ {ω | selN prev ω = true}).toReal = _
          exact hselN_true prev
        have h2 : ∏ j ∈ J, (μ (selN j ⁻¹' tgt j)).toReal = α ^ a := by
          have hc : ∏ j ∈ J, (μ (selN j ⁻¹' tgt j)).toReal = ∏ _j ∈ J, (1 - (1 : ℝ) / k) :=
            Finset.prod_congr rfl fun j hj => by
              have hne : j ≠ prev := fun h => hprev_not (h ▸ hj)
              simp only [tgt, hne, ↓reduceIte]
              change (μ {ω | selN j ω = false}).toReal = _
              exact hsurvN j
          rw [hc, Finset.prod_const, hJ_card, mul_comm a k, pow_mul]
        rw [h1, h2]
    have hfun : (fun ω => vertLinePhase2Cost inst (phase1Select inst.points x ω) (c.val : ℝ)) =
        fun ω => ∑ a ∈ Finset.Icc 1 k, ∑ r : Fin n, if ev a r ω then (1 : ℝ) else 0 :=
      funext hpt_eq
    rw [hfun, integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun r _ => integrable_ite_const (hmeas_ev a r) 1]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_finsetSum _ fun r _ => integrable_ite_const (hmeas_ev a r) 1]
    have hvalid_r : ∑ r : Fin n, ∫ ω, (if ev a r ω then (1 : ℝ) else 0) ∂μ =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val + a * k ≤ n),
          if r.val = 0 then α ^ a else ((1 : ℝ) / k) * α ^ a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_ite_const (hmeas_ev a r) 1, mul_one]
      by_cases hr : r.val + a * k ≤ n
      · simp only [hr, ↓reduceIte]; exact hprob_ev a ha r hr
      · simp only [hr, ↓reduceIte]
        have hemp : {ω | ev a r ω} = ∅ := by ext ω; simp [ev, hr]
        rw [hemp, measureReal_empty]
    rw [hvalid_r]
    have ha_le_k : a ≤ k := (Finset.mem_Icc.mp ha).2
    have hak_le : a * k ≤ n := Nat.mul_le_mul_right k ha_le_k
    let R := Finset.univ.filter fun r : Fin n => r.val + a * k ≤ n
    have hR0 : (⟨0, by dsimp only [n]; nlinarith⟩ : Fin n) ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hR_card : R.card = n - a * k + 1 := by
      have hak_pos : 1 ≤ a * k := Nat.mul_pos (Finset.mem_Icc.mp ha).1 (by omega)
      have hbi : R = (Finset.range (n - a * k + 1)).attach.image fun m =>
          ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩ := by
        ext r
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        constructor
        · intro hr; exact ⟨⟨r.val, Finset.mem_range.mpr (by omega)⟩, Fin.ext rfl⟩
        · rintro ⟨⟨m, hm⟩, rfl⟩; have := Finset.mem_range.mp hm; dsimp only; omega
      rw [hbi, Finset.card_image_of_injective _ (fun u v h => Subtype.ext (Fin.mk.inj h)),
        Finset.card_attach, Finset.card_range]
    have hsplit_R : ∑ r ∈ R, (if r.val = 0 then α ^ a else ((1 : ℝ) / k) * α ^ a) =
        α ^ a + ∑ _r ∈ R.erase ⟨0, by dsimp only [n]; nlinarith⟩, ((1 : ℝ) / k) * α ^ a := by
      rw [← Finset.add_sum_erase R _ hR0]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      simp [hne]
    rw [hsplit_R, Finset.sum_const, Finset.card_erase_of_mem hR0, hR_card, nsmul_eq_mul]
    have hsub_nat : n - a * k = (k - a) * k := by dsimp only [n]; rw [Nat.sub_mul]
    rw [Nat.add_sub_cancel, hsub_nat]
    have hka : ((k - a : ℕ) : ℝ) = (k : ℝ) - (a : ℝ) := Nat.cast_sub ha_le_k
    have hka1 : ((k - a + 1 : ℕ) : ℝ) = (k : ℝ) - (a : ℝ) + 1 := by push_cast [hka]; ring
    push_cast [hka, hka1]
    field_simp [hkpos.ne']
    ring
  have htotal_ph2 :
      ∫ ω, (∑ xv ∈ vertX inst.points,
          vertLinePhase2Cost inst (phase1Select inst.points x ω) xv) ∂μ =
        (k : ℝ) ^ 2 * ∑ a ∈ Finset.Icc 1 k, ((k - a + 1 : ℕ) : ℝ) * α ^ a := by
    have hint_xv (xv : ℝ) : Integrable
        (fun ω => vertLinePhase2Cost inst (phase1Select inst.points x ω) xv) μ := by
      have hml := measurable_comp_phase1Select inst.points x fun Q₁ => vertLinePhase2Cost inst Q₁ xv
      refine Integrable.of_bound hml.aestronglyMeasurable ((vertLinePts inst.points xv).length : ℝ)
        (Filter.Eventually.of_forall fun ω => ?_)
      have hnn : 0 ≤ vertLinePhase2Cost inst (phase1Select inst.points x ω) xv := by
        obtain ⟨Q, _, hQ⟩ := exists_opt1D
          (residualVertIntervals inst (phase1Select inst.points x ω) xv)
          (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (residualVertIntervals_valid inst _ xv)
        rw [vertLinePhase2Cost_eq]
        have h1 : (fun i : Fin (vertLinePts inst.points xv).length =>
            inst.weight (vertLinePts inst.points xv)[i]) = fun _ => (1 : ℝ) := rfl
        rw [h1, ← hQ]
        exact Finset.sum_nonneg fun _ _ => zero_le_one
      have hle_len : vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ≤
          ((vertLinePts inst.points xv).length : ℝ) := by
        have hhit : Is1DHittingSet (residualVertIntervals inst (phase1Select inst.points x ω) xv)
            Finset.univ := by
          rw [is1DHittingSet_iff]
          intro iv hiv; exact ⟨iv.1, Finset.mem_univ _, le_rfl,
            residualVertIntervals_valid inst _ xv iv hiv⟩
        rw [vertLinePhase2Cost_eq]
        have h1 : (fun i : Fin (vertLinePts inst.points xv).length =>
            inst.weight (vertLinePts inst.points xv)[i]) = fun _ => (1 : ℝ) := rfl
        rw [h1]
        have hle := opt1D_le_of_is1DHittingSet (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hhit
        simpa using hle
      rwa [Real.norm_of_nonneg hnn]
    rw [integral_finsetSum _ fun xv _ => hint_xv xv, hvertX_eq,
      Finset.sum_image (fun c₁ _ c₂ _ h => Fin.ext (by exact_mod_cast h))]
    rw [Finset.sum_congr rfl fun c _ => hcol_exp c, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast [n]; ring
  have hα_pos : 0 < α := pow_pos (by rw [sub_pos, div_lt_one hkpos]; linarith) k
  have hα_lt1 : α < 1 := pow_lt_one₀ (by rw [sub_nonneg, div_le_one hkpos]; linarith)
    (by rw [sub_lt_self_iff]; positivity) (by omega)
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_lt1
  have hgeom_α : ∑ a ∈ Finset.Icc 1 k, α ^ a = α * (1 - α ^ k) / (1 - α) := by
    have hgen : ∀ m : ℕ, ∑ a ∈ Finset.Icc 1 m, α ^ a = α * (1 - α ^ m) / (1 - α) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        have hne : 1 - α ≠ 0 := ne_of_gt h1mα
        field_simp [hne]; ring
    exact hgen k
  have hlow : α * (1 - α ^ k) / (1 - α) - (1 / (k : ℝ)) * (α / (1 - α) ^ 2) ≤
      (∫ ω, ∑ xv ∈ vertX inst.points,
          vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ∂μ) / inst.optCost := by
    rw [htotal_ph2, hOPT_eq]
    have hsum_split : ∑ a ∈ Finset.Icc 1 k, ((k - a + 1 : ℕ) : ℝ) * α ^ a =
        (k : ℝ) * ∑ a ∈ Finset.Icc 1 k, α ^ a -
          ∑ a ∈ Finset.Icc 1 k, ((a - 1 : ℕ) : ℝ) * α ^ a := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hak : a ≤ k := (Finset.mem_Icc.mp ha).2
      have h1 : ((k - a + 1 : ℕ) : ℝ) = (k : ℝ) - ((a - 1 : ℕ) : ℝ) := by
        have hka : ((k - a : ℕ) : ℝ) = (k : ℝ) - (a : ℝ) := Nat.cast_sub hak
        have ha1' : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
          simpa using (Nat.cast_sub (R := ℝ) ha1)
        push_cast; linarith
      rw [h1]; ring
    have hpred := sum_pred_mul_pow_le hα_pos.le hα_lt1 k
    have hge : (k : ℝ) * (α * (1 - α ^ k) / (1 - α)) - α / (1 - α) ^ 2 ≤
        ∑ a ∈ Finset.Icc 1 k, ((k - a + 1 : ℕ) : ℝ) * α ^ a := by
      rw [hsum_split, hgeom_α]; linarith
    have hdiv : ((k : ℝ) ^ 2 * ∑ a ∈ Finset.Icc 1 k, ((k - a + 1 : ℕ) : ℝ) * α ^ a) / (k : ℝ) ^ 3 =
        (1 / (k : ℝ)) * ∑ a ∈ Finset.Icc 1 k, ((k - a + 1 : ℕ) : ℝ) * α ^ a := by
      field_simp [hkpos.ne']
    rw [hdiv]
    have hm := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    refine le_trans ?_ hm
    have : (1 / (k : ℝ)) * ((k : ℝ) * (α * (1 - α ^ k) / (1 - α)) - α / (1 - α) ^ 2) =
        α * (1 - α ^ k) / (1 - α) - (1 / (k : ℝ)) * (α / (1 - α) ^ 2) := by
      field_simp [hkpos.ne']
    exact this.ge
  have hup : (∫ ω, ∑ xv ∈ vertX inst.points,
      vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ∂μ) / inst.optCost ≤
      1 / (Real.exp 1 - 1) := by
    have hint_xv (xv : ℝ) : Integrable
        (fun ω => vertLinePhase2Cost inst (phase1Select inst.points x ω) xv) μ := by
      have hml := measurable_comp_phase1Select inst.points x fun Q₁ => vertLinePhase2Cost inst Q₁ xv
      refine Integrable.of_bound hml.aestronglyMeasurable ((vertLinePts inst.points xv).length : ℝ)
        (Filter.Eventually.of_forall fun ω => ?_)
      have hnn : 0 ≤ vertLinePhase2Cost inst (phase1Select inst.points x ω) xv := by
        obtain ⟨Q, _, hQ⟩ := exists_opt1D
          (residualVertIntervals inst (phase1Select inst.points x ω) xv)
          (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (residualVertIntervals_valid inst _ xv)
        rw [vertLinePhase2Cost_eq]
        have h1 : (fun i : Fin (vertLinePts inst.points xv).length =>
            inst.weight (vertLinePts inst.points xv)[i]) = fun _ => (1 : ℝ) := rfl
        rw [h1, ← hQ]
        exact Finset.sum_nonneg fun _ _ => zero_le_one
      have hle_len : vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ≤
          ((vertLinePts inst.points xv).length : ℝ) := by
        have hhit : Is1DHittingSet (residualVertIntervals inst (phase1Select inst.points x ω) xv)
            Finset.univ := by
          rw [is1DHittingSet_iff]
          intro iv hiv; exact ⟨iv.1, Finset.mem_univ _, le_rfl,
            residualVertIntervals_valid inst _ xv iv hiv⟩
        rw [vertLinePhase2Cost_eq]
        have h1 : (fun i : Fin (vertLinePts inst.points xv).length =>
            inst.weight (vertLinePts inst.points xv)[i]) = fun _ => (1 : ℝ) := rfl
        rw [h1]
        have hle := opt1D_le_of_is1DHittingSet (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hhit
        simpa using hle
      rwa [Real.norm_of_nonneg hnn]
    rw [integral_finsetSum _ fun xv _ => hint_xv xv]
    have hsum_le : ∑ xv ∈ vertX inst.points,
        ∫ ω, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ∂μ ≤
        (1 / (Real.exp 1 - 1)) * inst.optCost := by
      calc ∑ xv ∈ vertX inst.points,
            ∫ ω, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ∂μ
          ≤ ∑ xv ∈ vertX inst.points,
              (1 / (Real.exp 1 - 1)) * ∑ p ∈ inst.points with p.1 = xv, x p :=
            Finset.sum_le_sum fun xv _ =>
              unweighted_line_phase2_expected_cost_le inst hUnwt hLP_feas xv
        _ = (1 / (Real.exp 1 - 1)) * ∑ p ∈ inst.points, x p := by
            rw [← Finset.mul_sum, sum_vertX_fiberwise]
        _ = (1 / (Real.exp 1 - 1)) * inst.optCost := by
            rw [hOPT_eq]
            have hpts_card : inst.points.card = n * n := by
              simp only [inst, gridTightnessInstance]
              rw [Finset.card_image_of_injective]
              · simp [n]
              · intro p q hpq; simp only [Prod.mk.injEq, Nat.cast_inj] at hpq
                exact Prod.ext (Fin.ext hpq.1) (Fin.ext hpq.2)
            rw [Finset.sum_const, hpts_card, nsmul_eq_mul]
            push_cast [n]; field_simp [hkpos.ne']
    rw [div_le_iff₀ (by rw [hOPT_eq]; positivity)]
    linarith
  exact ⟨hph1_exact, hlow, hup⟩

/-- **Asymptotic Tightness Limit (`main.tex:1306`)**: the normalized expected Phase II cost
`𝔼[cost(Phase II)] / OPT` on `gridTightnessInstance k` converges to `1 / (e - 1)` as `k → ∞`. -/
theorem gridTightnessInstance_phase2_tendsto :
    Tendsto (fun k : ℕ =>
      if hk : 2 ≤ k then
        let inst := gridTightnessInstance k (by omega)
        let x : (ℝ × ℝ) → ℝ := fun _ => (1 : ℝ) / k
        (∫ ω, ∑ xv ∈ vertX inst.points,
            vertLinePhase2Cost inst (phase1Select inst.points x ω) xv
            ∂(piUnitUniform (horY inst.points))) / inst.optCost
      else 0) atTop (𝓝 (1 / (Real.exp 1 - 1))) := by
  let α : ℕ → ℝ := fun k => (1 - (1 : ℝ) / k) ^ k
  have hα_lim : Tendsto α atTop (𝓝 (Real.exp (-1))) := by
    have h := Real.tendsto_one_add_div_pow_exp (-1 : ℝ)
    refine h.congr fun k => ?_
    dsimp only [α]; congr 1; ring
  have hα_pow_lim : Tendsto (fun k => α k ^ k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k : ℕ => (Real.exp (-1)) ^ k) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h0 : 0 ≤ 1 - (1 : ℝ) / k := by
        rw [sub_nonneg, div_le_one hkpos]; exact_mod_cast (by omega : 1 ≤ k)
      have hle_e : 1 - (1 : ℝ) / k ≤ Real.exp (-(1 / (k : ℝ))) := by
        linarith [Real.add_one_le_exp (-(1 / (k : ℝ)))]
      have hα_le : α k ≤ Real.exp (-1) := by
        calc α k = (1 - (1 : ℝ) / k) ^ k := rfl
          _ ≤ (Real.exp (-(1 / (k : ℝ)))) ^ k := pow_le_pow_left₀ h0 hle_e k
          _ = Real.exp ((k : ℝ) * -(1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
          _ = Real.exp (-1) := by congr 1; field_simp [hkpos.ne']
      rw [Real.norm_of_nonneg (pow_nonneg (pow_nonneg h0 k) k)]
      exact pow_le_pow_left₀ (pow_nonneg h0 k) hα_le k
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-1)).le
        (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1me_ne : 1 - Real.exp (-1) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  have hlhs_lim : Tendsto (fun k : ℕ =>
      α k * (1 - α k ^ k) / (1 - α k) - (1 / (k : ℝ)) * (α k / (1 - α k) ^ 2))
      atTop (𝓝 (1 / (Real.exp 1 - 1))) := by
    have hpart1 : Tendsto (fun k : ℕ => α k * (1 - α k ^ k) / (1 - α k)) atTop
        (𝓝 (Real.exp (-1) * (1 - 0) / (1 - Real.exp (-1)))) :=
      ((hα_lim.mul (tendsto_const_nhds.sub hα_pow_lim)).div
        (tendsto_const_nhds.sub hα_lim) h1me_ne)
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have hpart2 : Tendsto (fun k : ℕ => (1 / (k : ℝ)) * (α k / (1 - α k) ^ 2)) atTop
        (𝓝 (0 * (Real.exp (-1) / (1 - Real.exp (-1)) ^ 2))) :=
      hinv.mul (hα_lim.div ((tendsto_const_nhds.sub hα_lim).pow 2) (pow_ne_zero 2 h1me_ne))
    have hsub := hpart1.sub hpart2
    convert hsub using 2
    have he1 : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    have he1m : Real.exp 1 - 1 ≠ 0 := ne_of_gt (by linarith [Real.add_one_lt_exp (one_ne_zero)])
    have hprod : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have hkey : (Real.exp 1 - 1) * Real.exp (-1) = 1 - Real.exp (-1) := by linarith [hprod]
    field_simp [h1me_ne, he1m]
    rw [hkey]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlhs_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    simp only [hk, ↓reduceDIte]
    exact (gridTightnessInstance_phase2_bounds k hk).2.1
  · filter_upwards [eventually_ge_atTop 2] with k hk
    simp only [hk, ↓reduceDIte]
    exact (gridTightnessInstance_phase2_bounds k hk).2.2

end Papers.arxiv_2605_14499
