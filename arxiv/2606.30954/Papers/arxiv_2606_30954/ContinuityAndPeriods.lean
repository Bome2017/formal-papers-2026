module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mujahid Abbas, Alemayehu G. Negash, Meaza
   F. Bogale, "Perimetric Contractions and Their Iterates in Complete $b$-Metric Spaces",
   arXiv:2606.30954, https://arxiv.org/abs/2606.30954. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2606_30954.Definitions

import PaperLib.Topology.FixedPoint.Edelstein
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

/-!
# Continuity, Periodic Point Bounds, and 2-Cycle Dichotomy for MCPTs

Periodic-point structure and automatic continuity for mappings contracting perimeters of triangles
(MCPTs) on $b$-metric spaces from Abbas–Negash–Bogale (`arXiv:2606.30954`):

1. **No periodic points of prime period greater than $2$**: `minimalPeriod_le_two_of_isMCPT` and
   `minimalPeriod_eq_one_or_two_of_mem_periodicPts`.
2. **Automatic continuity**: sequential continuity `seqContinuous_of_isMCPT` and topological
   continuity `continuous_of_isMCPT` with respect to `BMetric.inducedTopology`.
3. **At most two fixed points and iterate fixed points**:
   `eq_or_eq_or_eq_of_isFixedPt_of_isMCPT`, `encard_fixedPoints_le_two_of_isMCPT`,
   `finite_fixedPoints_of_isMCPT`, `ncard_fixedPoints_le_two_of_isMCPT`, and
   `fixedPoints_iterate_eq_of_isMCPT`.
4. **Exclusion of coexisting fixed points and 2-cycles**:
   `not_isFixedPt_and_minimalPeriod_eq_two_of_isMCPT`,
   `not_isFixedPt_of_exists_minimalPeriod_eq_two`, `periodicPts_dichotomy_of_isMCPT`,
   `periodicPts_eq_pair_of_minimalPeriod_eq_two`,
   `encard_periodicPts_eq_two_of_minimalPeriod_eq_two`, and
   `ncard_periodicPts_eq_two_of_minimalPeriod_eq_two`.

## Main declarations

- `Papers.arxiv_2606_30954.minimalPeriod_le_two_of_isMCPT`,
  `Papers.arxiv_2606_30954.minimalPeriod_eq_one_or_two_of_mem_periodicPts`.
- `Papers.arxiv_2606_30954.seqContinuous_of_isMCPT`,
  `Papers.arxiv_2606_30954.continuous_of_isMCPT`.
- `Papers.arxiv_2606_30954.encard_fixedPoints_le_two_of_isMCPT`,
  `Papers.arxiv_2606_30954.ncard_fixedPoints_le_two_of_isMCPT`,
  `Papers.arxiv_2606_30954.fixedPoints_iterate_eq_of_isMCPT`.
- `Papers.arxiv_2606_30954.not_isFixedPt_and_minimalPeriod_eq_two_of_isMCPT`,
  `Papers.arxiv_2606_30954.periodicPts_dichotomy_of_isMCPT`,
  `Papers.arxiv_2606_30954.periodicPts_eq_pair_of_minimalPeriod_eq_two`,
  `Papers.arxiv_2606_30954.encard_periodicPts_eq_two_of_minimalPeriod_eq_two`,
  `Papers.arxiv_2606_30954.ncard_periodicPts_eq_two_of_minimalPeriod_eq_two`.

## Source correspondence

- `\label{lem:no_period_gt2}`: `minimalPeriod_le_two_of_isMCPT`,
  `minimalPeriod_eq_one_or_two_of_mem_periodicPts`.
- `\label{prop:continuity}`: `seqContinuous_of_isMCPT`, `continuous_of_isMCPT`.
- `\label{lem:atmost2fixed}`: `eq_or_eq_or_eq_of_isFixedPt_of_isMCPT`,
  `encard_fixedPoints_le_two_of_isMCPT`, `finite_fixedPoints_of_isMCPT`,
  `ncard_fixedPoints_le_two_of_isMCPT`.
- `\label{rem:fix_iter}`: `fixedPoints_iterate_eq_of_isMCPT`.
- `\label{thm:no_fixed_with_2cycle}`: `not_isFixedPt_and_minimalPeriod_eq_two_of_isMCPT`,
  `not_isFixedPt_of_exists_minimalPeriod_eq_two`.
- `\label{cor:dichotomy}`: `periodicPts_dichotomy_of_isMCPT`.
- `\label{cor:exactly_two_periodic}`: `periodicPts_eq_pair_of_minimalPeriod_eq_two`,
  `encard_periodicPts_eq_two_of_minimalPeriod_eq_two`,
  `ncard_periodicPts_eq_two_of_minimalPeriod_eq_two`.

## Formalization Notes

None in this module (`fixedPoints_iterate_eq_of_isMCPT` explicitly makes the standing positive
iterate convention $n \ge 1$ explicit).
-/

@[expose] public section

namespace Papers.arxiv_2606_30954

open BMetric Filter Function Set
open scoped Topology

section PeriodicUpperBounds

variable {X : Type*}

private lemma iterate_triple_pairwise_ne {f : X → X} {x : X} (hk : 2 < minimalPeriod f x)
    (n : ℕ) : f^[n] x ≠ f^[n + 1] x ∧ f^[n + 1] x ≠ f^[n + 2] x ∧ f^[n] x ≠ f^[n + 2] x := by
  have hx : x ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  let y := f^[n] x
  have hyk : minimalPeriod f y = minimalPeriod f x := minimalPeriod_apply_iterate hx n
  have hinj : (Iio (minimalPeriod f y)).InjOn (f^[·] y) := iterate_injOn_Iio_minimalPeriod
  have h0 : (0 : ℕ) ∈ Iio (minimalPeriod f y) := by rw [mem_Iio, hyk]; omega
  have h1 : (1 : ℕ) ∈ Iio (minimalPeriod f y) := by rw [mem_Iio, hyk]; omega
  have h2 : (2 : ℕ) ∈ Iio (minimalPeriod f y) := by rw [mem_Iio, hyk]; omega
  have hy01 : f^[0] y ≠ f^[1] y := fun heq ↦ by have := hinj h0 h1 heq; omega
  have hy12 : f^[1] y ≠ f^[2] y := fun heq ↦ by have := hinj h1 h2 heq; omega
  have hy02 : f^[0] y ≠ f^[2] y := fun heq ↦ by have := hinj h0 h2 heq; omega
  have heq0 : f^[0] y = f^[n] x := rfl
  have heq1 : f^[1] y = f^[n + 1] x := by
    simp only [y, iterate_succ_apply', iterate_zero_apply]
  have heq2 : f^[2] y = f^[n + 2] x := by
    simp only [y, iterate_succ_apply', iterate_zero_apply]
  rw [heq0] at hy01 hy02
  rw [heq1] at hy01 hy12
  rw [heq2] at hy12 hy02
  exact ⟨hy01, hy12, hy02⟩

private lemma bTrianglePerimeter_iterate_le_pow {d : X → X → ℝ} {q : ℝ} {f : X → X}
    (hq : IsMCPTWith d q f) {x : X} (hk : 2 < minimalPeriod f x) :
    ∀ n : ℕ, bTrianglePerimeter d (f^[n] x) (f^[n + 1] x) (f^[n + 2] x) ≤
      q ^ n * bTrianglePerimeter d x (f x) (f^[2] x)
  | 0 => by simp
  | n + 1 => by
      have ih := bTrianglePerimeter_iterate_le_pow hq hk n
      obtain ⟨h01, h12, h02⟩ := iterate_triple_pairwise_ne hk n
      have hstep :
          bTrianglePerimeter d (f^[n + 1] x) (f^[n + 2] x) (f^[n + 3] x) ≤
            q * bTrianglePerimeter d (f^[n] x) (f^[n + 1] x) (f^[n + 2] x) := by
        simpa only [iterate_succ_apply'] using hq.bound h01 h12 h02
      calc
        bTrianglePerimeter d (f^[n + 1] x) (f^[n + 2] x) (f^[n + 3] x)
          ≤ q * bTrianglePerimeter d (f^[n] x) (f^[n + 1] x) (f^[n + 2] x) := hstep
        _ ≤ q * (q ^ n * bTrianglePerimeter d x (f x) (f^[2] x)) :=
            mul_le_mul_of_nonneg_left ih hq.q_nonneg
        _ = q ^ (n + 1) * bTrianglePerimeter d x (f x) (f^[2] x) := by ring

/-- An MCPT on any $b$-metric space admits no periodic point of prime period greater than $2$:
every $x \in X$ satisfies `Function.minimalPeriod f x ≤ 2`. -/
theorem minimalPeriod_le_two_of_isMCPT {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {f : X → X}
    (hf : IsMCPT d f) (x : X) : minimalPeriod f x ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨q, hq⟩ := hf
  let k := minimalPeriod f x
  have hle := bTrianglePerimeter_iterate_le_pow hq hgt k
  have hk0 : f^[k] x = x := iterate_minimalPeriod
  have hk1 : f^[k + 1] x = f x := by rw [add_comm, iterate_add_apply, hk0]; rfl
  have hk2 : f^[k + 2] x = f^[2] x := by rw [add_comm, iterate_add_apply, hk0]
  rw [hk0, hk1, hk2] at hle
  obtain ⟨hx01, _, _⟩ := iterate_triple_pairwise_ne hgt 0
  simp only [iterate_zero_apply] at hx01
  have hpos : 0 < bTrianglePerimeter d x (f x) (f^[2] x) :=
    bTrianglePerimeter_pos_of_ne_left hd hx01
  have hqk_lt : q ^ k < 1 := pow_lt_one₀ hq.q_nonneg hq.q_lt_one (by omega)
  nlinarith

/-- Every periodic point of an MCPT on a $b$-metric space has prime period either $1$ (a fixed
point) or $2$ (a 2-cycle). -/
theorem minimalPeriod_eq_one_or_two_of_mem_periodicPts {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {f : X → X} (hf : IsMCPT d f) {x : X} (hx : x ∈ periodicPts f) :
    minimalPeriod f x = 1 ∨ minimalPeriod f x = 2 := by
  have hpos : 0 < minimalPeriod f x := minimalPeriod_pos_of_mem_periodicPts hx
  have hle : minimalPeriod f x ≤ 2 := minimalPeriod_le_two_of_isMCPT hd hf x
  omega

end PeriodicUpperBounds

section Continuity

variable {X : Type*}

private lemma exists_strictMono_subseq_of_forall_ge {P : ℕ → Prop}
    (h : ∀ N : ℕ, ∃ n ≥ N, P n) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, P (φ k) := by
  classical
  let seq : ℕ → ℕ := Nat.rec (h 0).choose fun _ prev ↦ (h (prev + 1)).choose
  have hspec : ∀ k : ℕ, P (seq k) := by
    intro k
    cases k with
    | zero => exact (h 0).choose_spec.2
    | succ k => exact (h (seq k + 1)).choose_spec.2
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun k ↦ by
    have hk := (h (seq k + 1)).choose_spec.1
    change seq k + 1 ≤ seq (k + 1) at hk
    omega
  exact ⟨seq, hmono, hspec⟩

private lemma exists_strictMono_injective_subseq {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {z : ℕ → X} {x : X} (hz : ConvergesTo d z x) (hne : ∀ k : ℕ, z k ≠ x) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Injective (fun k ↦ z (ψ k)) := by
  classical
  have hfib : ∀ a : X, ({k : ℕ | z k = a}).Finite := by
    intro a
    by_contra hinf
    change ({k : ℕ | z k = a}).Infinite at hinf
    have hinf' : ∀ N : ℕ, ∃ k ≥ N, z k = a := by
      intro N
      obtain ⟨k, hk_mem, hk_gt⟩ := hinf.exists_gt N
      exact ⟨k, hk_gt.le, hk_mem⟩
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := exists_strictMono_subseq_of_forall_ge hinf'
    have hconv_x : ConvergesTo d (fun m ↦ z (φ m)) x := hz.subseq hφ_mono.tendsto_atTop
    have hconv_a : ConvergesTo d (fun m ↦ z (φ m)) a := by
      have heq : (fun m ↦ z (φ m)) = fun _ ↦ a := funext hφ_eq
      rw [heq]
      exact hd.convergesTo_const a
    have hax : a = x := hd.convergesTo_unique hconv_a hconv_x
    exact hne (φ 0) (hax ▸ hφ_eq 0)
  have hfin_set : ∀ S : Finset X, ({k : ℕ | z k ∈ S}).Finite := by
    intro S
    have hsub : {k : ℕ | z k ∈ S} = ⋃ a ∈ (S : Set X), {k : ℕ | z k = a} := by
      ext k
      simp
    rw [hsub]
    exact S.finite_toSet.biUnion fun a _ ↦ hfib a
  have hnext : ∀ (S : Finset X) (N : ℕ), ∃ k ≥ N, z k ∉ S := by
    intro S N
    by_contra hno
    push Not at hno
    have hsub : Set.Ici N ⊆ {k : ℕ | z k ∈ S} := fun k hk ↦ hno k hk
    exact (Set.Ici_infinite N) ((hfin_set S).subset hsub)
  let state : ℕ → ℕ × Finset X :=
    Nat.rec (0, {z 0}) fun _ prev ↦
      let m := (hnext prev.2 (prev.1 + 1)).choose
      (m, insert (z m) prev.2)
  have hstep_lt : ∀ k : ℕ, (state k).1 < (state (k + 1)).1 := by
    intro k
    have hm := (hnext (state k).2 ((state k).1 + 1)).choose_spec.1
    change (state k).1 + 1 ≤ (state (k + 1)).1 at hm
    omega
  have hmono : StrictMono (fun k ↦ (state k).1) := strictMono_nat_of_lt_succ hstep_lt
  have hmem : ∀ j k : ℕ, j ≤ k → z (state j).1 ∈ (state k).2 := by
    intro j k hjk
    induction k with
    | zero =>
      have hj0 : j = 0 := by omega
      subst hj0
      simp [state]
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih (Nat.lt_succ_iff.mp hlt))
  have hnotmem : ∀ k : ℕ, z (state (k + 1)).1 ∉ (state k).2 := fun k ↦
    (hnext (state k).2 ((state k).1 + 1)).choose_spec.2
  refine ⟨fun k ↦ (state k).1, hmono, fun i j hij ↦ ?_⟩
  dsimp only at hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hm : z (state i).1 ∈ (state (j - 1)).2 := hmem i (j - 1) (by omega)
    have hnm : z (state j).1 ∉ (state (j - 1)).2 := by
      have hj : j = (j - 1) + 1 := by omega
      rw [hj]
      exact hnotmem (j - 1)
    rw [hij] at hm
    exact False.elim (hnm hm)
  · rfl
  · have hm : z (state j).1 ∈ (state (i - 1)).2 := hmem j (i - 1) (by omega)
    have hnm : z (state i).1 ∉ (state (i - 1)).2 := by
      have hi : i = (i - 1) + 1 := by omega
      rw [hi]
      exact hnotmem (i - 1)
    rw [← hij] at hm
    exact False.elim (hnm hm)

/-- Every MCPT on a $b$-metric space is sequentially continuous under `BMetric.ConvergesTo`. -/
theorem seqContinuous_of_isMCPT {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {f : X → X}
    (hf : IsMCPT d f) {x : X} {y : ℕ → X} (hy : ConvergesTo d y x) :
    ConvergesTo d (fun n ↦ f (y n)) (f x) := by
  by_contra hnot
  obtain ⟨q, hq⟩ := hf
  rw [hd.convergesTo_iff_eps] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hge⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := exists_strictMono_subseq_of_forall_ge hge
  let z : ℕ → X := fun k ↦ y (φ k)
  have hz_conv : ConvergesTo d z x := hy.subseq hφ_mono.tendsto_atTop
  have hzne : ∀ k : ℕ, z k ≠ x := by
    intro k heq
    have h0 := hφ_ge k
    change ε ≤ d (f (z k)) (f x) at h0
    rw [heq, hd.self (f x)] at h0
    linarith
  obtain ⟨ψ, hψ_mono, hw_inj⟩ := exists_strictMono_injective_subseq hd hz_conv hzne
  let w : ℕ → X := fun k ↦ z (ψ k)
  have hw_conv : ConvergesTo d w x := hz_conv.subseq hψ_mono.tendsto_atTop
  have hwne : ∀ k : ℕ, w k ≠ x := fun k ↦ hzne (ψ k)
  have hweps : ∀ k : ℕ, ε ≤ d (f (w k)) (f x) := fun k ↦ hφ_ge (ψ k)
  have hbound : ∀ k : ℕ, d (f x) (f (w k)) ≤ q * (s + 1) * d x (w k) := by
    intro k
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let C : ℝ := q * (s + 1) + 1
    have hC : 0 < C := by
      have hqs : 0 ≤ q * (s + 1) := mul_nonneg hq.q_nonneg (by linarith [hd.one_le])
      linarith
    obtain ⟨N, hN⟩ := (hd.convergesTo_iff_eps.mp hw_conv) (δ / C) (div_pos hδ hC)
    let l := max N (k + 1)
    have hkl : k ≠ l := by omega
    have hxk : x ≠ w k := (hwne k).symm
    have hwl : w k ≠ w l := fun heq ↦ hkl (hw_inj heq)
    have hxl : x ≠ w l := (hwne l).symm
    have hmcpt := hq.bound hxk hwl hxl
    have hper_lb : d (f x) (f (w k)) ≤ bTrianglePerimeter d (f x) (f (w k)) (f (w l)) := by
      rw [bTrianglePerimeter_apply]
      linarith [hd.nonneg (f (w k)) (f (w l)), hd.nonneg (f (w l)) (f x)]
    have hper_ub : bTrianglePerimeter d x (w k) (w l) ≤ (s + 1) * (d x (w k) + d x (w l)) := by
      rw [← bTrianglePerimeter_comm_left hd x (w k) (w l)]
      have hub := bTrianglePerimeter_le_mul_add hd (w k) x (w l)
      rwa [hd.symm (w k) x] at hub
    have hcomb : d (f x) (f (w k)) ≤ q * (s + 1) * (d x (w k) + d x (w l)) := by
      calc
        d (f x) (f (w k)) ≤ bTrianglePerimeter d (f x) (f (w k)) (f (w l)) := hper_lb
        _ ≤ q * bTrianglePerimeter d x (w k) (w l) := hmcpt
        _ ≤ q * ((s + 1) * (d x (w k) + d x (w l))) :=
            mul_le_mul_of_nonneg_left hper_ub hq.q_nonneg
        _ = q * (s + 1) * (d x (w k) + d x (w l)) := by ring
    have hwl_lt : d x (w l) < δ / C := by
      rw [hd.symm x (w l)]
      exact hN l (le_max_left N (k + 1))
    have hmul_lt : q * (s + 1) * d x (w l) ≤ δ := by
      have hqs0 : 0 ≤ q * (s + 1) := mul_nonneg hq.q_nonneg (by linarith [hd.one_le])
      calc
        q * (s + 1) * d x (w l) ≤ q * (s + 1) * (δ / C) :=
          mul_le_mul_of_nonneg_left hwl_lt.le hqs0
        _ ≤ C * (δ / C) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (div_pos hδ hC).le
        _ = δ := mul_div_cancel₀ δ hC.ne'
    linarith
  let M : ℝ := q * (s + 1) + 1
  have hM : 0 < M := by
    have hqs0 : 0 ≤ q * (s + 1) := mul_nonneg hq.q_nonneg (by linarith [hd.one_le])
    linarith
  obtain ⟨K, hK⟩ := (hd.convergesTo_iff_eps.mp hw_conv) (ε / M) (div_pos hε hM)
  have hwK : d x (w K) < ε / M := by
    rw [hd.symm x (w K)]
    exact hK K le_rfl
  have hqs0 : 0 ≤ q * (s + 1) := mul_nonneg hq.q_nonneg (by linarith [hd.one_le])
  have hfinal : d (f (w K)) (f x) < ε := by
    rw [hd.symm (f (w K)) (f x)]
    calc
      d (f x) (f (w K)) ≤ q * (s + 1) * d x (w K) := hbound K
      _ ≤ M * d x (w K) := mul_le_mul_of_nonneg_right (by linarith) (hd.nonneg x (w K))
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hwK hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  linarith [hweps K]

/-- Every MCPT on a $b$-metric space is continuous with respect to `BMetric.inducedTopology d`. -/
theorem continuous_of_isMCPT {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {f : X → X}
    (hf : IsMCPT d f) : @Continuous X X (inducedTopology d) (inducedTopology d) f :=
  (continuous_iff_convergesTo hd).mpr fun _ _ hy ↦ seqContinuous_of_isMCPT hd hf hy

end Continuity

section FixedPointsAndTwoCycles

variable {X : Type*}

/-- Among any three fixed points of an MCPT on a $b$-metric space, at least two coincide. -/
theorem eq_or_eq_or_eq_of_isFixedPt_of_isMCPT {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {f : X → X} (hf : IsMCPT d f) {x y z : X} (hx : IsFixedPt f x) (hy : IsFixedPt f y)
    (hz : IsFixedPt f z) : x = y ∨ y = z ∨ x = z := by
  by_contra h
  push Not at h
  obtain ⟨hxy, hyz, hxz⟩ := h
  obtain ⟨q, hq⟩ := hf
  have hle := hq.bound hxy hyz hxz
  rw [hx.eq, hy.eq, hz.eq] at hle
  have hpos := bTrianglePerimeter_pos_of_ne_left hd (z := z) hxy
  nlinarith [hq.q_lt_one]

/-- Every MCPT on a $b$-metric space has at most two fixed points (`encard ≤ 2`). -/
theorem encard_fixedPoints_le_two_of_isMCPT {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {f : X → X} (hf : IsMCPT d f) : (fixedPoints f).encard ≤ 2 :=
  encard_le_two_of_forall_eq_or_eq_or_eq fun _ _ _ hx hy hz ↦
    eq_or_eq_or_eq_of_isFixedPt_of_isMCPT hd hf hx hy hz

/-- The fixed-point set of an MCPT on any $b$-metric space is finite. -/
theorem finite_fixedPoints_of_isMCPT {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {f : X → X}
    (hf : IsMCPT d f) : (fixedPoints f).Finite :=
  Set.finite_of_encard_le_coe (encard_fixedPoints_le_two_of_isMCPT hd hf)

/-- Every MCPT on a $b$-metric space has at most two fixed points (`ncard ≤ 2`). -/
theorem ncard_fixedPoints_le_two_of_isMCPT {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {f : X → X} (hf : IsMCPT d f) : (fixedPoints f).ncard ≤ 2 := by
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast (encard_fixedPoints_le_two_of_isMCPT hd hf)

/-- If an MCPT on a $b$-metric space has no periodic point of prime period $2$, then
$\mathrm{Fix}(f^n) = \mathrm{Fix}(f)$ for every positive iterate index $n \ge 1$. -/
theorem fixedPoints_iterate_eq_of_isMCPT {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {f : X → X} (hf : IsMCPT d f) (hno2 : ∀ x : X, minimalPeriod f x ≠ 2) {n : ℕ}
    (hn : 0 < n) : fixedPoints (f^[n]) = fixedPoints f := by
  ext x
  constructor
  · intro hxn
    have hper : x ∈ periodicPts f := mk_mem_periodicPts hn hxn
    rcases minimalPeriod_eq_one_or_two_of_mem_periodicPts hd hf hper with h1 | h2
    · exact minimalPeriod_eq_one_iff_isFixedPt.mp h1
    · exact absurd h2 (hno2 x)
  · intro hx
    exact hx.iterate n

/-- An MCPT on a $b$-metric space cannot possess both a fixed point and a periodic point of prime
period $2$. -/
theorem not_isFixedPt_and_minimalPeriod_eq_two_of_isMCPT {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {f : X → X} (hf : IsMCPT d f) :
    ¬ ((∃ x : X, IsFixedPt f x) ∧ (∃ y : X, minimalPeriod f y = 2)) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  obtain ⟨q, hq⟩ := hf
  rw [Function.minimalPeriod_eq_two_iff] at hy
  obtain ⟨hy2, hy1⟩ := hy
  have hxy : x ≠ y := by
    rintro rfl
    exact hy1 hx.eq
  have hxfy : x ≠ f y := by
    intro heq
    have hfx : f x = f (f y) := congrArg f heq
    rw [hx.eq, hy2] at hfx
    exact hxy hfx
  have hfy : f y ≠ y := hy1
  have hbound := hq.bound hxy (Ne.symm hfy) hxfy
  have heq_perim :
      bTrianglePerimeter d (f x) (f y) (f (f y)) = bTrianglePerimeter d x y (f y) := by
    simp only [bTrianglePerimeter_apply, hx.eq, hy2, hd.symm (f y) y, hd.symm y x, hd.symm (f y) x]
    ring
  rw [heq_perim] at hbound
  have hpos : 0 < bTrianglePerimeter d x y (f y) := bTrianglePerimeter_pos_of_ne_left hd hxy
  nlinarith [hq.q_lt_one]

/-- If an MCPT on a $b$-metric space has a periodic point of prime period $2$, then it has no fixed
points. -/
theorem not_isFixedPt_of_exists_minimalPeriod_eq_two {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {f : X → X} (hf : IsMCPT d f) (h2 : ∃ y : X, minimalPeriod f y = 2)
    (x : X) : ¬ IsFixedPt f x :=
  fun hx ↦ not_isFixedPt_and_minimalPeriod_eq_two_of_isMCPT hd hf ⟨⟨x, hx⟩, h2⟩

/-- Dichotomy for periodic points of an MCPT on a $b$-metric space: either every periodic point of
$f$ is a fixed point, or every periodic point of $f$ has prime period $2$. -/
theorem periodicPts_dichotomy_of_isMCPT {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {f : X → X}
    (hf : IsMCPT d f) :
    (∀ x ∈ periodicPts f, IsFixedPt f x) ∨ (∀ x ∈ periodicPts f, minimalPeriod f x = 2) := by
  by_cases h2 : ∃ y : X, minimalPeriod f y = 2
  · right
    intro x hx
    rcases minimalPeriod_eq_one_or_two_of_mem_periodicPts hd hf hx with h1 | h2x
    · exact False.elim
        (not_isFixedPt_of_exists_minimalPeriod_eq_two hd hf h2 x
          (minimalPeriod_eq_one_iff_isFixedPt.mp h1))
    · exact h2x
  · left
    push Not at h2
    intro x hx
    rcases minimalPeriod_eq_one_or_two_of_mem_periodicPts hd hf hx with h1 | h2x
    · exact minimalPeriod_eq_one_iff_isFixedPt.mp h1
    · exact False.elim (h2 x h2x)

/-- If an MCPT $f$ on a $b$-metric space has a periodic point $x$ of prime period $2$, then
`periodicPts f = {x, f x}` with $x \ne f(x)$, and every periodic point of $f$ has prime period
$2$. -/
theorem periodicPts_eq_pair_of_minimalPeriod_eq_two {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {f : X → X} (hf : IsMCPT d f) {x : X} (hx : minimalPeriod f x = 2) :
    periodicPts f = {x, f x} ∧ x ≠ f x ∧ ∀ y ∈ periodicPts f, minimalPeriod f y = 2 := by
  obtain ⟨q, hq⟩ := hf
  have h2 := Function.minimalPeriod_eq_two_iff.mp hx
  have hne : x ≠ f x := h2.2.symm
  have hx_per : x ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  have hfx_min : minimalPeriod f (f x) = 2 := by rw [minimalPeriod_apply hx_per, hx]
  have hfx_per : f x ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  have hall2 : ∀ y ∈ periodicPts f, minimalPeriod f y = 2 := by
    intro y hy
    rcases periodicPts_dichotomy_of_isMCPT hd ⟨q, hq⟩ with hfix | h2all
    · exact False.elim
        (not_isFixedPt_of_exists_minimalPeriod_eq_two hd ⟨q, hq⟩ ⟨x, hx⟩ x (hfix x hx_per))
    · exact h2all y hy
  refine ⟨?_, hne, hall2⟩
  ext y
  constructor
  · intro hy
    by_contra hnot
    have hyx : y ≠ x := fun h ↦ hnot (by simp [h])
    have hyfx : y ≠ f x := fun h ↦ hnot (by simp [h])
    have hy_min : minimalPeriod f y = 2 := hall2 y hy
    have hy2 := (Function.minimalPeriod_eq_two_iff.mp hy_min).1
    have hfyx : f y ≠ x := by
      intro h
      apply hyfx
      have := congrArg f h
      rw [hy2] at this
      exact this
    have hfyfx : f y ≠ f x := by
      intro h
      apply hyx
      have := congrArg f h
      rw [hy2, h2.1] at this
      exact this
    have h1 := hq.bound hyx.symm hyfx hne
    rw [h2.1] at h1
    have h2' := hq.bound hfyfx.symm hfyx hne.symm
    rw [h2.1, hy2] at h2'
    have hpos : 0 < bTrianglePerimeter d x y (f x) := bTrianglePerimeter_pos_of_ne_left hd hyx.symm
    have hle : bTrianglePerimeter d x y (f x) ≤ q ^ 2 * bTrianglePerimeter d x y (f x) := by
      calc
        bTrianglePerimeter d x y (f x)
          ≤ q * bTrianglePerimeter d (f x) (f y) x := h2'
        _ ≤ q * (q * bTrianglePerimeter d x y (f x)) := mul_le_mul_of_nonneg_left h1 hq.q_nonneg
        _ = q ^ 2 * bTrianglePerimeter d x y (f x) := by ring
    have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq.q_nonneg hq.q_lt_one (by norm_num)
    nlinarith
  · rintro (rfl | rfl)
    · exact hx_per
    · exact hfx_per

/-- If an MCPT on a $b$-metric space admits a periodic point of prime period $2$, then it has
exactly two periodic points (`(periodicPts f).encard = 2`). -/
theorem encard_periodicPts_eq_two_of_minimalPeriod_eq_two {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {f : X → X} (hf : IsMCPT d f) {x : X} (hx : minimalPeriod f x = 2) :
    (periodicPts f).encard = 2 := by
  obtain ⟨hset, hne, _⟩ := periodicPts_eq_pair_of_minimalPeriod_eq_two hd hf hx
  rw [hset, Set.encard_pair hne]

/-- If an MCPT on a $b$-metric space admits a periodic point of prime period $2$, then it has
exactly two periodic points (`(periodicPts f).ncard = 2`). -/
theorem ncard_periodicPts_eq_two_of_minimalPeriod_eq_two {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {f : X → X} (hf : IsMCPT d f) {x : X} (hx : minimalPeriod f x = 2) :
    (periodicPts f).ncard = 2 := by
  rw [Set.ncard_def, encard_periodicPts_eq_two_of_minimalPeriod_eq_two hd hf hx]
  rfl

end FixedPointsAndTwoCycles

end Papers.arxiv_2606_30954
