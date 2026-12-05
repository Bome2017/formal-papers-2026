module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dev Raj Joshi, Sanjay Mishra, Piyush Kumar
   Tripathi, "Common Fixed Points of Co-Cyclic and Sub-Cyclic Mappings in Complete Metric
   Spaces", arXiv:2609.12492, https://arxiv.org/abs/2609.12492. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12492.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Main Fixed-Point Theorems for Co-Cyclic and Sub-Cyclic Mappings

This module formalizes the main theorems, lemmas, and propositions of Joshi, Mishra, and Tripathi
(`arXiv:2609.12492`), including the Kirk–Srinivasan–Veeramani cyclic fixed-point theorem,
convergence of equivalent Cauchy sequences on complete metric spaces, intersection invariance for
co-cyclic pairs, the paired-sequence repair and common fixed-point theorem for compatible co-cyclic
pairs, and the common fixed-point theorem for compatible sub-cyclic pairs.

## Main declarations

- `Papers.arxiv_2609_12492.kirk_cyclic_fixedPt`: existence and uniqueness of a fixed point in
  $V \cap W$ for a cyclic contraction on closed subsets $V, W$ of a complete metric space
  (Theorem 1.2).
- `Papers.arxiv_2609_12492.equivalent_cauchySeq_tendsto`: common convergence of equivalent
  Cauchy sequences in a complete metric space (Lemma 2.2).
- `Papers.arxiv_2609_12492.coCyclic_mapsTo_inter`: invariance of $V \cap W$ under co-cyclic
  mappings $f$ and $g$ (Proposition 2.8).
- `Papers.arxiv_2609_12492.coCyclic_pairedSeq`,
  `Papers.arxiv_2609_12492.coCyclic_commonFixedPt`: paired Jungck iteration sequences in
  $V \times W$ and existence and uniqueness of a common fixed point in $V \cap W$ for compatible
  continuous co-cyclic pairs (Theorem 2.9).
- `Papers.arxiv_2609_12492.subCyclic_commonFixedPt`: existence and uniqueness of a common fixed
  point in $V \cap W$ for compatible continuous sub-cyclic pairs (Theorem 2.10).

## Source correspondence

- `\label{thm:kirk-cyclic}`: `Papers.arxiv_2609_12492.kirk_cyclic_fixedPt`.
- `\label{lem:equivalent-cauchy-sequences}`:
  `Papers.arxiv_2609_12492.equivalent_cauchySeq_tendsto`.
- `\label{pro:intersection-invariance}`: `Papers.arxiv_2609_12492.coCyclic_mapsTo_inter`.
- `\label{thm:co-cyclic-common-fixed-point}`: `Papers.arxiv_2609_12492.coCyclic_pairedSeq`,
  `Papers.arxiv_2609_12492.coCyclic_commonFixedPt`.
- `\label{thm:sub-cyclic-common-fixed-point}`: `Papers.arxiv_2609_12492.subCyclic_commonFixedPt`.

## Formalization Notes

In the proof of Theorem 2.9 (`\label{thm:co-cyclic-common-fixed-point}`, line 379 of
`CoCyclicSubCyclicAndTheireCFPinCMS.tex`), the intermediate claim
$f(V \cap W) \subseteq g(V \cap W)$ does not follow from the co-cyclic hypotheses (see
`ExamplesAndErrata.lean` and `README.md#formalization-notes`). Here `coCyclic_pairedSeq` constructs
paired sequences
$(u_n)_{n \ge 0}$ in $V$ and $(v_n)_{n \ge 0}$ in $W$ satisfying
$g(u_{n+1}) = f(u_n) = f(v_n) = g(v_{n+1}) \in V \cap W$, establishing `coCyclic_commonFixedPt`
unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2609_12492

open Filter Set
open scoped Topology

private lemma cauchySeq_of_dist_succ_le_mul {Y : Type*} [PseudoMetricSpace Y] {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {y : ℕ → Y}
    (hstep : ∀ n, dist (y (n + 1)) (y (n + 2)) ≤ q * dist (y n) (y (n + 1))) :
    CauchySeq y := by
  have hpow : ∀ n, dist (y n) (y (n + 1)) ≤ dist (y 0) (y 1) * q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      calc dist (y (k + 1)) (y (k + 2))
          ≤ q * dist (y k) (y (k + 1)) := hstep k
        _ ≤ q * (dist (y 0) (y 1) * q ^ k) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = dist (y 0) (y 1) * q ^ (k + 1) := by ring
  exact cauchySeq_of_le_geometric q (dist (y 0) (y 1)) hq1 hpow

private lemma eq_of_dist_le_mul {Y : Type*} [MetricSpace Y] {q : ℝ} (hq1 : q < 1) {a b : Y}
    (hle : dist a b ≤ q * dist a b) : a = b := by
  have hzero : dist a b = 0 := by
    nlinarith [dist_nonneg (x := a) (y := b), hq1]
  exact dist_eq_zero.mp hzero

private lemma tendsto_even_mul_two : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩

private lemma tendsto_two_mul_add_one : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩

/-- **Kirk–Srinivasan–Veeramani Cyclic Fixed-Point Theorem**: let $V$ and $W$ be nonempty closed
subsets of a complete metric space $M$, and let $f : V \cup W \to V \cup W$ be a cyclic mapping
satisfying $d(fx, fy) \le q \, d(x, y)$ for all $x \in V$ and $y \in W$ with $q \in (0, 1)$. Then
$f$ has a unique fixed point in $V \cap W$. -/
theorem kirk_cyclic_fixedPt {M : Type*} [MetricSpace M] [CompleteSpace M]
    {V W : Set M} (hVc : IsClosed V) (hWc : IsClosed W)
    {f : ↥(V ∪ W) → ↥(V ∪ W)} (hf : IsCyclicOnUnion V W f)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hcontr : ∀ x y : ↥(V ∪ W), (x : M) ∈ V → (y : M) ∈ W →
      dist (f x) (f y) ≤ q * dist x y) :
    ∃! z : ↥(V ∪ W), (z : M) ∈ V ∩ W ∧ f z = z := by
  obtain ⟨x₀_val, hx₀V⟩ := hf.v_nonempty
  let x₀ : ↥(V ∪ W) := ⟨x₀_val, subset_union_left hx₀V⟩
  let x : ℕ → ↥(V ∪ W) := fun n ↦ f^[n] x₀
  have hparity : ∀ n : ℕ, (x (2 * n) : M) ∈ V ∧ (x (2 * n + 1) : M) ∈ W := by
    intro n
    induction n with
    | zero =>
      refine ⟨hx₀V, hf.mem_w_of_mem_v x₀ hx₀V⟩
    | succ k ih =>
      have h1 : x (2 * (k + 1)) = f (x (2 * k + 1)) := by
        simpa [x, Nat.mul_add] using Function.iterate_succ_apply' f (2 * k + 1) x₀
      have h2 : x (2 * (k + 1) + 1) = f (x (2 * (k + 1))) := by
        simpa [x] using Function.iterate_succ_apply' f (2 * (k + 1)) x₀
      have hkV : (x (2 * (k + 1)) : M) ∈ V := by
        rw [h1]
        exact hf.mem_v_of_mem_w _ ih.2
      refine ⟨hkV, ?_⟩
      rw [h2]
      exact hf.mem_w_of_mem_v _ hkV
  have hstep' : ∀ n : ℕ, dist (f (x n)) (f (x (n + 1))) ≤ q * dist (x n) (x (n + 1)) := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk' : n = 2 * k := by omega
      subst hk'
      exact hcontr _ _ (hparity k).1 (hparity k).2
    · subst hk
      have hV : (x (2 * k + 1 + 1) : M) ∈ V := by
        simpa [Nat.mul_add] using (hparity (k + 1)).1
      rw [dist_comm (f (x (2 * k + 1))) (f (x (2 * k + 1 + 1))),
        dist_comm (x (2 * k + 1)) (x (2 * k + 1 + 1))]
      exact hcontr _ _ hV (hparity k).2
  have hstep : ∀ n : ℕ, dist (x (n + 1)) (x (n + 2)) ≤ q * dist (x n) (x (n + 1)) := fun n ↦ by
    simpa [x, Function.iterate_succ_apply'] using hstep' n
  have hx_cauchy : CauchySeq x := cauchySeq_of_dist_succ_le_mul hq0 hq1 hstep
  have : CompleteSpace ↥(V ∪ W) := (hVc.union hWc).completeSpace_coe
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hzM : Tendsto (fun n ↦ (x n : M)) atTop (𝓝 (z : M)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hz
  have hzV : (z : M) ∈ V :=
    hVc.mem_of_tendsto (hzM.comp tendsto_even_mul_two)
      (Eventually.of_forall fun n ↦ (hparity n).1)
  have hzW : (z : M) ∈ W :=
    hWc.mem_of_tendsto (hzM.comp tendsto_two_mul_add_one)
      (Eventually.of_forall fun n ↦ (hparity n).2)
  have hfz : f z = z := by
    have h1 : Tendsto (fun n ↦ dist (x (2 * n + 1)) (f z)) atTop (𝓝 (dist z (f z))) :=
      (hz.comp tendsto_two_mul_add_one).dist tendsto_const_nhds
    have h2 : Tendsto (fun n ↦ q * dist (x (2 * n)) z) atTop (𝓝 (q * dist z z)) :=
      ((hz.comp tendsto_even_mul_two).dist tendsto_const_nhds).const_mul q
    have hle : dist z (f z) ≤ q * dist z z := by
      refine le_of_tendsto_of_tendsto' h1 h2 fun n ↦ ?_
      have hx2n1 : x (2 * n + 1) = f (x (2 * n)) :=
        Function.iterate_succ_apply' f (2 * n) x₀
      rw [hx2n1]
      exact hcontr _ _ (hparity n).1 hzW
    rw [dist_self, mul_zero] at hle
    exact (dist_le_zero.mp hle).symm
  refine ⟨z, ⟨⟨hzV, hzW⟩, hfz⟩, fun w ⟨hwVW, hfw⟩ ↦ ?_⟩
  refine eq_of_dist_le_mul hq1 ?_
  calc dist w z = dist (f w) (f z) := by rw [hfw, hfz]
    _ ≤ q * dist w z := hcontr w z hwVW.1 hzW

/-- On a complete metric space, any two equivalent Cauchy sequences converge to the same point. -/
theorem equivalent_cauchySeq_tendsto {M : Type*} [MetricSpace M] [CompleteSpace M]
    {x y : ℕ → M} (hx : CauchySeq x) (hy : CauchySeq y) (hxy : Metric.EquivSeq x y) :
    ∃ z : M, Tendsto x atTop (𝓝 z) ∧ Tendsto y atTop (𝓝 z) :=
  hxy.exists_tendsto_of_cauchySeq hx hy

/-- For any co-cyclic pair $(f, g)$ on $V \cup W$, both $f$ and $g$ map $V \cap W$ into
$V \cap W$. -/
theorem coCyclic_mapsTo_inter {M : Type*} {V W : Set M}
    {f g : ↥(V ∪ W) → ↥(V ∪ W)} (hfg : IsCoCyclic V W f g) :
    (∀ x : ↥(V ∪ W), (x : M) ∈ V ∩ W → (f x : M) ∈ V ∩ W) ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V ∩ W → (g x : M) ∈ V ∩ W) :=
  ⟨fun x hx ↦ ⟨hfg.f_mem_v_of_mem_w x hx.2, hfg.f_mem_w_of_mem_v x hx.1⟩,
   fun x hx ↦ ⟨hfg.g_mem_v_of_mem_w x hx.2, hfg.g_mem_w_of_mem_v x hx.1⟩⟩

/-- **Paired-Sequence Construction for Co-Cyclic Contractions**: under co-cyclicity of $(f, g)$,
nonemptiness of $V \cap W$, and the Jungck-type cross-contractive inequality on $V \times W$,
starting from any $x_0 \in V \cap W$ yields sequences $(u_n)_{n \ge 0}$ in $V$ and
$(v_n)_{n \ge 0}$ in $W$ satisfying $g(u_{n+1}) = f(u_n) = f(v_n) = g(v_{n+1})$ for every
$n \ge 0$. -/
theorem coCyclic_pairedSeq {M : Type*} [MetricSpace M] {V W : Set M}
    (hVW : (V ∩ W).Nonempty) {f g : ↥(V ∪ W) → ↥(V ∪ W)} (hfg : IsCoCyclic V W f g)
    {q : ℝ} (hcontr : ∀ x y : ↥(V ∪ W), (x : M) ∈ V → (y : M) ∈ W →
      dist (f x) (f y) ≤ q * dist (g x) (g y)) :
    ∃ u v : ℕ → ↥(V ∪ W), ∀ n : ℕ,
      (u n : M) ∈ V ∧ (v n : M) ∈ W ∧
        g (u (n + 1)) = f (u n) ∧ g (v (n + 1)) = f (v n) ∧
        f (u n) = f (v n) ∧ g (u n) = g (v n) := by
  classical
  obtain ⟨x₀_val, hx₀VW⟩ := hVW
  let x₀ : ↥(V ∪ W) := ⟨x₀_val, subset_union_left hx₀VW.1⟩
  let nextV (p : {x : ↥(V ∪ W) // (x : M) ∈ V}) :
      {y : ↥(V ∪ W) // (y : M) ∈ V ∧ g y = f p.1} :=
    ⟨Classical.choose (hfg.exists_v_eq_of_mem_v p.1 p.2),
      Classical.choose_spec (hfg.exists_v_eq_of_mem_v p.1 p.2)⟩
  let nextW (p : {x : ↥(V ∪ W) // (x : M) ∈ W}) :
      {y : ↥(V ∪ W) // (y : M) ∈ W ∧ g y = f p.1} :=
    ⟨Classical.choose (hfg.exists_w_eq_of_mem_w p.1 p.2),
      Classical.choose_spec (hfg.exists_w_eq_of_mem_w p.1 p.2)⟩
  let uSeq : ℕ → {x : ↥(V ∪ W) // (x : M) ∈ V} :=
    Nat.rec ⟨x₀, hx₀VW.1⟩ fun _ p ↦ ⟨(nextV p).1, (nextV p).2.1⟩
  let vSeq : ℕ → {x : ↥(V ∪ W) // (x : M) ∈ W} :=
    Nat.rec ⟨x₀, hx₀VW.2⟩ fun _ p ↦ ⟨(nextW p).1, (nextW p).2.1⟩
  let u : ℕ → ↥(V ∪ W) := fun n ↦ (uSeq n).1
  let v : ℕ → ↥(V ∪ W) := fun n ↦ (vSeq n).1
  have huV : ∀ n, (u n : M) ∈ V := fun n ↦ (uSeq n).2
  have hvW : ∀ n, (v n : M) ∈ W := fun n ↦ (vSeq n).2
  have hu_step : ∀ n, g (u (n + 1)) = f (u n) := fun n ↦ (nextV (uSeq n)).2.2
  have hv_step : ∀ n, g (v (n + 1)) = f (v n) := fun n ↦ (nextW (vSeq n)).2.2
  have hfeq : ∀ n, f (u n) = f (v n) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      have hle : dist (f (u (k + 1))) (f (v (k + 1))) ≤ 0 := by
        calc dist (f (u (k + 1))) (f (v (k + 1)))
            ≤ q * dist (g (u (k + 1))) (g (v (k + 1))) :=
              hcontr (u (k + 1)) (v (k + 1)) (huV (k + 1)) (hvW (k + 1))
          _ = q * dist (f (u k)) (f (v k)) := by rw [hu_step k, hv_step k]
          _ = 0 := by rw [ih, dist_self, mul_zero]
      exact dist_le_zero.mp hle
  have hgeq : ∀ n, g (u n) = g (v n) := by
    intro n
    cases n with
    | zero => rfl
    | succ k => rw [hu_step k, hv_step k, hfeq k]
  exact ⟨u, v, fun n ↦ ⟨huV n, hvW n, hu_step n, hv_step n, hfeq n, hgeq n⟩⟩

/-- **Common Fixed-Point Theorem for Co-Cyclic Mappings**: let $V$ and $W$ be closed subsets of a
complete metric space $M$ with $V \cap W \neq \emptyset$, and let $f, g : V \cup W \to V \cup W$
be continuous, compatible, co-cyclic mappings satisfying
$d(f(x), f(y)) \le q \, d(g(x), g(y))$ for all $x \in V$ and $y \in W$ with $q \in (0, 1)$. Then
$f$ and $g$ have a unique common fixed point in $V \cap W$. (Convexity of $V$ and $W$ is not needed
for the metric argument.) -/
theorem coCyclic_commonFixedPt {M : Type*} [MetricSpace M] [CompleteSpace M]
    {V W : Set M} (hVc : IsClosed V) (hWc : IsClosed W) (hVW : (V ∩ W).Nonempty)
    {f g : ↥(V ∪ W) → ↥(V ∪ W)} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hfg : IsCoCyclic V W f g) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hcontr : ∀ x y : ↥(V ∪ W), (x : M) ∈ V → (y : M) ∈ W →
      dist (f x) (f y) ≤ q * dist (g x) (g y))
    (hcompat : Function.MetricCompatible f g) :
    ∃! z : ↥(V ∪ W), (z : M) ∈ V ∩ W ∧ f z = z ∧ g z = z := by
  obtain ⟨u, v, huv⟩ := coCyclic_pairedSeq hVW hfg hcontr
  have hstep : ∀ n : ℕ,
      dist (g (u (n + 1))) (g (u (n + 2))) ≤ q * dist (g (u n)) (g (u (n + 1))) := by
    intro n
    calc dist (g (u (n + 1))) (g (u (n + 2)))
        = dist (f (u n)) (f (u (n + 1))) := by rw [(huv n).2.2.1, (huv (n + 1)).2.2.1]
      _ = dist (f (u n)) (f (v (n + 1))) := by rw [(huv (n + 1)).2.2.2.2.1]
      _ ≤ q * dist (g (u n)) (g (v (n + 1))) :=
          hcontr (u n) (v (n + 1)) (huv n).1 (huv (n + 1)).2.1
      _ = q * dist (g (u n)) (g (u (n + 1))) := by rw [(huv (n + 1)).2.2.2.2.2]
  have hgu_cauchy : CauchySeq (fun n ↦ g (u n)) :=
    cauchySeq_of_dist_succ_le_mul hq0 hq1 hstep
  have : CompleteSpace ↥(V ∪ W) := (hVc.union hWc).completeSpace_coe
  obtain ⟨z, hgu_tendsto⟩ := cauchySeq_tendsto_of_complete hgu_cauchy
  have hfu_tendsto : Tendsto (fun n ↦ f (u n)) atTop (𝓝 z) := by
    have heq : (fun n ↦ f (u n)) = fun n ↦ g (u (n + 1)) :=
      funext fun n ↦ (huv n).2.2.1.symm
    rw [heq]
    exact (tendsto_add_atTop_iff_nat 1).mpr hgu_tendsto
  have hguM : Tendsto (fun n ↦ (g (u n) : M)) atTop (𝓝 (z : M)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hgu_tendsto
  have hzW : (z : M) ∈ W :=
    hWc.mem_of_tendsto hguM (Eventually.of_forall fun n ↦ hfg.g_mem_w_of_mem_v (u n) (huv n).1)
  have hzV : (z : M) ∈ V :=
    hVc.mem_of_tendsto hguM (Eventually.of_forall fun n ↦ by
      rw [(huv n).2.2.2.2.2]
      exact hfg.g_mem_v_of_mem_w (v n) (huv n).2.1)
  have hfg_eq : f z = g z :=
    hcompat.apply_eq_of_tendsto hf_cont hg_cont hfu_tendsto hgu_tendsto
  have hfz : f z = z := by
    have h1 : Tendsto (fun n ↦ dist (f z) (f (v n))) atTop (𝓝 (dist (f z) z)) := by
      have hfv : Tendsto (fun n ↦ f (v n)) atTop (𝓝 z) := by
        simpa [fun n ↦ (huv n).2.2.2.2.1] using hfu_tendsto
      exact tendsto_const_nhds.dist hfv
    have h2 : Tendsto (fun n ↦ q * dist (g z) (g (v n))) atTop (𝓝 (q * dist (g z) z)) := by
      have hgv : Tendsto (fun n ↦ g (v n)) atTop (𝓝 z) := by
        simpa [fun n ↦ (huv n).2.2.2.2.2] using hgu_tendsto
      exact (tendsto_const_nhds.dist hgv).const_mul q
    have hle : dist (f z) z ≤ q * dist (f z) z := by
      have hle' := le_of_tendsto_of_tendsto' h1 h2 fun n ↦ hcontr z (v n) hzV (huv n).2.1
      rwa [← hfg_eq] at hle'
    exact eq_of_dist_le_mul hq1 hle
  have hgz : g z = z := hfg_eq.symm.trans hfz
  refine ⟨z, ⟨⟨hzV, hzW⟩, hfz, hgz⟩, fun w ⟨hwVW, hfw, hgw⟩ ↦ ?_⟩
  refine eq_of_dist_le_mul hq1 ?_
  calc dist w z = dist (f w) (f z) := by rw [hfw, hfz]
    _ ≤ q * dist (g w) (g z) := hcontr w z hwVW.1 hzW
    _ = q * dist w z := by rw [hgw, hgz]

private lemma subCyclic_altSeq {M : Type*} {V W : Set M}
    {f g : ↥(V ∪ W) → ↥(V ∪ W)} (hfg : IsSubCyclic V W f g) :
    ∃ x : ℕ → ↥(V ∪ W),
      (∀ n : ℕ, (x (2 * n) : M) ∈ V ∧ (x (2 * n + 1) : M) ∈ W) ∧
      (∀ n : ℕ, g (x (n + 1)) = f (x n)) := by
  classical
  obtain ⟨x₀_val, hx₀V⟩ := hfg.v_nonempty
  let x₀ : ↥(V ∪ W) := ⟨x₀_val, subset_union_left hx₀V⟩
  let nextW (p : {x : ↥(V ∪ W) // (x : M) ∈ V}) :
      {y : ↥(V ∪ W) // (y : M) ∈ W ∧ g y = f p.1} :=
    ⟨Classical.choose (hfg.exists_w_eq_of_mem_v p.1 p.2),
      Classical.choose_spec (hfg.exists_w_eq_of_mem_v p.1 p.2)⟩
  let nextV (p : {y : ↥(V ∪ W) // (y : M) ∈ W}) :
      {x : ↥(V ∪ W) // (x : M) ∈ V ∧ g x = f p.1} :=
    ⟨Classical.choose (hfg.exists_v_eq_of_mem_w p.1 p.2),
      Classical.choose_spec (hfg.exists_v_eq_of_mem_w p.1 p.2)⟩
  let Pair := {x : ↥(V ∪ W) // (x : M) ∈ V} × {y : ↥(V ∪ W) // (y : M) ∈ W}
  let y₀ := nextW ⟨x₀, hx₀V⟩
  let stepPair : Pair → Pair := fun (xn, yn) ↦
    let xn1 := nextV yn
    let yn1 := nextW ⟨xn1.1, xn1.2.1⟩
    (⟨xn1.1, xn1.2.1⟩, ⟨yn1.1, yn1.2.1⟩)
  let seq : ℕ → Pair := Nat.rec (⟨x₀, hx₀V⟩, ⟨y₀.1, y₀.2.1⟩) fun _ p ↦ stepPair p
  let x : ℕ → ↥(V ∪ W) := fun k ↦ if k % 2 = 0 then (seq (k / 2)).1.1 else (seq (k / 2)).2.1
  have hx_even : ∀ n : ℕ, x (2 * n) = (seq n).1.1 := fun n ↦ by
    simp [x]
  have hx_odd : ∀ n : ℕ, x (2 * n + 1) = (seq n).2.1 := fun n ↦ by
    have hdiv : (2 * n + 1) / 2 = n := by omega
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    simp [x, hdiv, hmod]
  have hpair_eq : ∀ n : ℕ,
      g (seq n).2.1 = f (seq n).1.1 ∧ g (seq (n + 1)).1.1 = f (seq n).2.1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨y₀.2.2, ?_⟩
      change g (nextV (seq 0).2).1 = f (seq 0).2.1
      exact (nextV (seq 0).2).2.2
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · change g (nextW ⟨(nextV (seq k).2).1, _⟩).1 = f (nextV (seq k).2).1
        exact (nextW ⟨(nextV (seq k).2).1, (nextV (seq k).2).2.1⟩).2.2
      · change g (nextV (seq (k + 1)).2).1 = f (seq (k + 1)).2.1
        exact (nextV (seq (k + 1)).2).2.2
  refine ⟨x, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [hx_even n, hx_odd n]
    exact ⟨(seq n).1.2, (seq n).2.2⟩
  · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk' : n = 2 * k := by omega
      subst hk'
      rw [hx_odd k, hx_even k]
      exact (hpair_eq k).1
    · subst hk
      have h2k2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h2k2, hx_even (k + 1), hx_odd k]
      exact (hpair_eq k).2

/-- **Common Fixed-Point Theorem for Sub-Cyclic Mappings**: let $V$ and $W$ be closed subsets of a
complete metric space $M$, and let $f, g : V \cup W \to V \cup W$ be continuous, compatible
mappings such that $f$ is sub-cyclic in $g$ and $d(f(x), f(y)) \le q \, d(g(x), g(y))$ for all
$x \in V$ and $y \in W$ with $q \in (0, 1)$. Then $f$ and $g$ have a unique common fixed point in
$V \cap W$. -/
theorem subCyclic_commonFixedPt {M : Type*} [MetricSpace M] [CompleteSpace M]
    {V W : Set M} (hVc : IsClosed V) (hWc : IsClosed W)
    {f g : ↥(V ∪ W) → ↥(V ∪ W)} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hfg : IsSubCyclic V W f g) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hcontr : ∀ x y : ↥(V ∪ W), (x : M) ∈ V → (y : M) ∈ W →
      dist (f x) (f y) ≤ q * dist (g x) (g y))
    (hcompat : Function.MetricCompatible f g) :
    ∃! z : ↥(V ∪ W), (z : M) ∈ V ∩ W ∧ f z = z ∧ g z = z := by
  obtain ⟨x, hx_mem, hx_eq⟩ := subCyclic_altSeq hfg
  have hstep' : ∀ n : ℕ,
      dist (f (x n)) (f (x (n + 1))) ≤ q * dist (g (x n)) (g (x (n + 1))) := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk' : n = 2 * k := by omega
      subst hk'
      exact hcontr _ _ (hx_mem k).1 (hx_mem k).2
    · subst hk
      have h2k2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h2k2]
      have h := hcontr _ _ (hx_mem (k + 1)).1 (hx_mem k).2
      rw [dist_comm (f (x (2 * (k + 1)))) (f (x (2 * k + 1))),
        dist_comm (g (x (2 * (k + 1)))) (g (x (2 * k + 1)))] at h
      exact h
  have hstep : ∀ n : ℕ,
      dist (g (x (n + 1))) (g (x (n + 2))) ≤ q * dist (g (x n)) (g (x (n + 1))) := fun n ↦ by
    calc dist (g (x (n + 1))) (g (x (n + 2)))
        = dist (f (x n)) (f (x (n + 1))) := by rw [hx_eq n, hx_eq (n + 1)]
      _ ≤ q * dist (g (x n)) (g (x (n + 1))) := hstep' n
  have hgx_cauchy : CauchySeq (fun n ↦ g (x n)) :=
    cauchySeq_of_dist_succ_le_mul hq0 hq1 hstep
  have : CompleteSpace ↥(V ∪ W) := (hVc.union hWc).completeSpace_coe
  obtain ⟨z, hgx_tendsto⟩ := cauchySeq_tendsto_of_complete hgx_cauchy
  have hfx_tendsto : Tendsto (fun n ↦ f (x n)) atTop (𝓝 z) := by
    have heq : (fun n ↦ f (x n)) = fun n ↦ g (x (n + 1)) := funext fun n ↦ (hx_eq n).symm
    rw [heq]
    exact (tendsto_add_atTop_iff_nat 1).mpr hgx_tendsto
  have hgxM : Tendsto (fun n ↦ (g (x n) : M)) atTop (𝓝 (z : M)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hgx_tendsto
  have hzV : (z : M) ∈ V :=
    hVc.mem_of_tendsto (hgxM.comp tendsto_even_mul_two)
      (Eventually.of_forall fun n ↦ hfg.g_mem_v_of_mem_v _ (hx_mem n).1)
  have hzW : (z : M) ∈ W :=
    hWc.mem_of_tendsto (hgxM.comp tendsto_two_mul_add_one)
      (Eventually.of_forall fun n ↦ hfg.g_mem_w_of_mem_w _ (hx_mem n).2)
  have hfg_eq : f z = g z :=
    hcompat.apply_eq_of_tendsto hf_cont hg_cont hfx_tendsto hgx_tendsto
  have hfz : f z = z := by
    have h1 : Tendsto (fun n ↦ dist (f z) (f (x n))) atTop (𝓝 (dist (f z) z)) :=
      tendsto_const_nhds.dist hfx_tendsto
    have h2 : Tendsto (fun n ↦ q * dist (g z) (g (x n))) atTop (𝓝 (q * dist (g z) z)) :=
      (tendsto_const_nhds.dist hgx_tendsto).const_mul q
    have hle : dist (f z) z ≤ q * dist (f z) z := by
      have hle' : ∀ n, dist (f z) (f (x n)) ≤ q * dist (g z) (g (x n)) := by
        intro n
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hk' : n = 2 * k := by omega
          subst hk'
          have h := hcontr _ _ (hx_mem k).1 hzW
          rw [dist_comm (f (x (2 * k))) (f z), dist_comm (g (x (2 * k))) (g z)] at h
          exact h
        · subst hk
          exact hcontr _ _ hzV (hx_mem k).2
      have hlim := le_of_tendsto_of_tendsto' h1 h2 hle'
      rwa [← hfg_eq] at hlim
    exact eq_of_dist_le_mul hq1 hle
  have hgz : g z = z := hfg_eq.symm.trans hfz
  refine ⟨z, ⟨⟨hzV, hzW⟩, hfz, hgz⟩, fun w ⟨hwVW, hfw, hgw⟩ ↦ ?_⟩
  refine eq_of_dist_le_mul hq1 ?_
  calc dist w z = dist (f w) (f z) := by rw [hfw, hfz]
    _ ≤ q * dist (g w) (g z) := hcontr w z hwVW.1 hzW
    _ = q * dist w z := by rw [hgw, hgz]

end Papers.arxiv_2609_12492
